-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Proofs.Replicas
public import SpinGlass.Proofs.Variance
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! Extend convergence of bounded continuous cylinder tests to tests
continuous almost everywhere under the target. The approximations are
bounded from below and use the metric on a finite block. -/
@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set Finset
namespace SpinGlass

variable {k : ℕ} {f : Block k → ℝ} {M : ℝ}

private def envelope (f : Block k → ℝ) (n : ℕ) (x : Block k) :=
  ⨅ y : Block k, f y + (n:ℝ) * dist x y

private theorem below (hf : ∀ x, |f x| ≤ M) (n : ℕ) (x : Block k) :
    BddBelow (Set.range fun y => f y + (n:ℝ) * dist x y) := by
  refine ⟨-M, ?_⟩
  rintro _ ⟨y,rfl⟩
  exact (abs_le.mp (hf y)).1.trans (le_add_of_nonneg_right (by positivity))

private theorem envelope_le (hf : ∀ x, |f x| ≤ M) (n : ℕ) (x : Block k) :
    envelope f n x ≤ f x := by
  exact (ciInf_le (below hf n x) x).trans_eq (by simp)

private theorem envelope_bound (hf : ∀ x, |f x| ≤ M) (n : ℕ) (x : Block k) :
    |envelope f n x| ≤ M := by
  refine abs_le.mpr ⟨le_ciInf fun y => ?_, (envelope_le hf n x).trans (abs_le.mp (hf x)).2⟩
  exact (abs_le.mp (hf y)).1.trans (le_add_of_nonneg_right (by positivity))

private theorem envelope_cont (hf : ∀ x, |f x| ≤ M) (n : ℕ) :
    Continuous (envelope f n) := by
  refine (LipschitzWith.of_le_add_mul (f := envelope f n) n ?_).continuous
  intro x y
  rw [← sub_le_iff_le_add]
  apply le_ciInf
  intro z
  rw [sub_le_iff_le_add]
  push_cast
  exact (ciInf_le (below hf n x) z).trans (by
    linarith only [mul_le_mul_of_nonneg_left (dist_triangle x y z) (Nat.cast_nonneg (α:=ℝ) n)])

private theorem envelope_limit (hf : ∀ x, |f x| ≤ M) {x : Block k} (hx : ContinuousAt f x) :
    Tendsto (fun n => envelope f n x) atTop (𝓝 (f x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hx (ε/2) (half_pos hε)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (2*M/δ))] with n hn
  have hlo : f x - ε/2 ≤ envelope f n x := by
    apply le_ciInf
    intro y
    rcases lt_or_ge (dist y x) δ with hy | hy
    · have h := hd hy
      rw [Real.dist_eq] at h
      exact le_add_of_le_of_nonneg (by linarith [(abs_lt.mp h).1]) (by positivity)
    · have hd' := (div_le_iff₀ hδ).mp hn
      have he := mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α:=ℝ) n)
      rw [dist_comm x y]
      linarith only [hd',he,(abs_le.mp (hf x)).2,(abs_le.mp (hf y)).1,hε]
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (envelope_le hf n x))]
  linarith

theorem root_mono (β : ℝ) (N : Network) {g : Block k → ℝ} (h : ∀ x, f x ≤ g x) :
    rootTest β N f ≤ rootTest β N g := by
  apply avg_mono
  intro x
  have calcOne (u : Block k → ℝ) : oneTest β N x u =
      sample β N (fun σ => u (localBlock N x σ)) := (sample_eq _ _).symm
  rw [calcOne,calcOne]
  exact sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (h _) (rep_nonneg β σ)

private theorem limit_lower {ν : Measure Arr} [IsProbabilityMeasure ν]
    {N : ℕ → Network} {β : ℝ} (hr : RootLimit β N ν)
    (hf : ∀ x, |f x| ≤ M) (h : ∀ᵐ r ∂ν, ContinuousAt f (crop k r)) :
    ∀ b < limitTest ν f, ∀ᶠ m in atTop, b < rootTest β (N m) f := by
  have hlim : Tendsto (fun n => limitTest ν (envelope f n)) atTop (𝓝 (limitTest ν f)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M) ?_
      (integrable_const M) ?_ ?_
    · intro n
      have hm : Measurable (crop k) := by
        apply Measurable.of_eval
        intro i
        apply Measurable.of_eval
        intro j
        by_cases hij : i < j
        · simp only [crop, ite_eq_left hij]
          fun_prop
        · simp [crop,hij]
      exact ((envelope_cont hf n).measurable.comp hm).aestronglyMeasurable
    · intro n
      exact Eventually.of_forall fun r => by rw [Real.norm_eq_abs]; exact envelope_bound hf n _
    · exact h.mono fun _ hx => envelope_limit hf hx
  intro b hb
  obtain ⟨n,hn⟩ := (hlim.eventually_const_lt hb).exists
  have hv := hr k _ ⟨envelope_cont hf n, M, envelope_bound hf n⟩
  exact (hv.eventually_const_lt hn).mono fun m hm =>
    hm.trans_le (root_mono β (N m) (envelope_le hf n))

theorem root_ae_test {ν : Measure Arr} [IsProbabilityMeasure ν]
    {N : ℕ → Network} {β : ℝ} (hr : RootLimit β N ν)
    (hf : ∀ x, |f x| ≤ M) (h : ∀ᵐ r ∂ν, ContinuousAt f (crop k r)) :
    Tendsto (fun m => rootTest β (N m) f) atTop (𝓝 (limitTest ν f)) := by
  apply tendsto_order.mpr
  refine ⟨limit_lower hr hf h,?_⟩
  intro b hb
  have hs : -b < limitTest ν (fun x => -f x) := by
    simpa [limitTest,integral_neg] using neg_lt_neg hb
  have hneg : ∀ x, |-f x| ≤ M := fun x => by simpa using hf x
  have hz := limit_lower hr (f := fun x => -f x) hneg (h.mono fun _ h' => h'.neg) _ hs
  filter_upwards [hz] with m hm
  have he (x : Site (N m)) : oneTest β (N m) x (fun z => -f z) = -oneTest β (N m) x f := by
    simp only [oneTest, mul_neg, sum_neg_distrib, integral_neg]
  have hh : rootTest β (N m) (fun z => -f z) = -rootTest β (N m) f := by
    simp only [rootTest,avg,he,sum_neg_distrib,neg_div]
  rw [hh] at hm
  exact neg_lt_neg_iff.mp hm

end SpinGlass
