-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Defs.Limits
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-! Concentration of the radius, uniqueness of subsequential limits,
and diagonal tests for the array and the random sampling law. -/
public section
noncomputable section
open Filter MeasureTheory Set Topology

namespace SpinGlass

theorem cavity_radius {C : Cascade} {ν : Measure Arr} (h : Cavity C ν) :
    ∀ᵐ r ∂ν, h.radius r = C.Q := by
  have hp : 0 ≤ᵐ[ν] (fun r => h.value - h.J (h.radius r)) := by
    filter_upwards [h.range] with r hr
    exact sub_nonneg.mpr (h.scalar _ hr)
  have he := (integral_eq_zero_iff_of_nonneg_ae hp h.integrable).mp h.balance
  filter_upwards [he, h.range] with r er hr
  change h.value - h.J (h.radius r) = 0 at er
  exact hr.2.eq_or_lt.resolve_right fun hlt =>
    (h.strict _ ⟨hr.1, hlt⟩).ne (sub_eq_zero.mp er).symm

theorem identify {C : Cascade} (hr : Reconstruction C) {ν : Measure Arr} (h : Cavity C ν) :
    ν = signed C := by
  obtain ⟨ha, hu, hg, hs⟩ := h.sphere (cavity_radius h)
  exact hr ν h ha hu hg hs

theorem cascade_cavity {C : Cascade} {N : ℕ → Network}
    (hc : Extraction C N) (hr : Reconstruction C) : Nonempty (Cavity C (signed C)) := by
  obtain ⟨_, ν, _, _, ⟨h⟩⟩ := hc id strictMono_id
  rw [← identify hr h]
  exact ⟨h⟩

theorem cascade_properties {C : Cascade} {N : ℕ → Network}
    (hc : Extraction C N) (hr : Reconstruction C) :
    absoluteLaw (signed C) = C.μ ∧ Ultra (signed C) ∧ GG C.μ (signed C) ∧ Coherent (signed C) := by
  obtain ⟨h⟩ := cascade_cavity hc hr
  exact h.sphere (cavity_radius h)

theorem root_convergence {C : Cascade} {N : ℕ → Network}
    (hc : Extraction C N) (hr : Reconstruction C) : RootLimit C.β N (signed C) := by
  intro k F hF
  apply tendsto_of_subseq_tendsto
  intro u hu
  obtain ⟨v, _, huv⟩ := strictMono_subseq_of_tendsto_atTop hu
  obtain ⟨w, ν, _, hw, ⟨h⟩⟩ := hc (u ∘ v) huv
  refine ⟨v ∘ w, ?_⟩
  rw [← identify hr h]
  exact hw k F hF

theorem joint_mixed_test {s k : ℕ} {F : Fin s → Block k → ℝ}
    (h : ∀ i, Test (F i)) : Test (jointMixed s k F) := by
  constructor
  · unfold jointMixed
    apply continuous_finsetProd
    intro i _
    apply (h i).1.comp
    fun_prop
  · choose B hB using fun i => (h i).2
    refine ⟨∏ i, B i, fun x => ?_⟩
    unfold jointMixed
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hB i _)

theorem diagonal_test {s k : ℕ} {F : (Fin s → Block k) → ℝ} (h : Test F) :
    Test (diagonal F) := by
  obtain ⟨hF, B, hB⟩ := h
  exact ⟨hF.comp (continuous_pi fun _ => continuous_id), B, fun x => hB (fun _ => x)⟩

theorem root_mixed {β : ℝ} {N : ℕ → Network} {ν : Measure Arr}
    (h : RootLimit β N ν) : RootLaws β N ν := by
  intro s k F hF
  exact h _ _ (diagonal_test (joint_mixed_test hF))

theorem joint_mixed {β : ℝ} {N : ℕ → Network} {s : ℕ} {w : ∀ m, Selection (N m) s}
    {ν : Measure Arr} (h : JointLimit β N w ν) : JointLaws β N w ν := by
  intro k F hF
  exact h _ _ (joint_mixed_test hF)

theorem test_transfer {u v δ : ℕ → ℝ} {L : ℝ} (hv : Tendsto v atTop (𝓝 L))
    (hs : Tendsto δ atTop (𝓝 0))
    (he : ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, ∀ m, |u m - v m| ≤ ε + A * δ m) :
    Tendsto u atTop (𝓝 L) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨A, hA⟩ := he (ε / 3) (by linarith)
  have ha : Tendsto (fun m => A * δ m) atTop (𝓝 0) := by
    simpa using hs.const_mul A
  filter_upwards [ha.eventually (gt_mem_nhds (show (0:ℝ) < ε / 3 by linarith)),
    Metric.tendsto_nhds.mp hv (ε / 3) (by linarith)] with m hm hn
  have ht := dist_triangle (u m) (v m) L
  rw [Real.dist_eq (u m) (v m)] at ht
  linarith [hA m]

theorem diagonal_transfer {β : ℝ} {N : ℕ → Network} {s : ℕ} {w : ∀ m, Selection (N m) s}
    {ν : Measure Arr} (hr : RootLimit β N ν) (hs : Sync β N)
    (he : Oscillation β N w (fun m => edgeError β (N m))) :
    JointLimit β N w ν ∧ JointLaws β N w ν := by
  have h : JointLimit β N w ν := by
    intro k F hF
    exact test_transfer (hr k _ (diagonal_test hF)) hs (he k F hF)
  exact ⟨h, joint_mixed h⟩

theorem torus_diffuse {N : ℕ → Network} {L : ℕ → ℕ} (h : TorusFamily N L) :
    diffuse N := by
  intro ε hε
  have lim : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [lim.eventually (gt_mem_nhds hε)] with m hm
  obtain ⟨_, _, e, he⟩ := h m
  intro x y
  rw [he x y]
  split
  · push_cast
    exact (one_div_le_one_div_of_le (by positivity : 0 < (m:ℝ)+1)
      (by linarith [Nat.cast_nonneg (α := ℝ) m] : (m:ℝ)+1 ≤ 2*((m:ℝ)+1))).trans hm.le
  · exact hε.le

theorem torus_transfer {C : Cascade} (hi : NetworkInputs C) (hr : Reconstruction C)
    (he : TorusEstimate C.β) {N : ℕ → Network} {L : ℕ → ℕ} (ht : TorusFamily N L)
    {s D : ℕ} {x : ∀ m, Fin s → Site (N m)} (hx : ∀ m, Near (N m) D (x m)) :
    JointLimit C.β N (fun m => fixed (N m) (x m)) (signed C) ∧
    JointLaws C.β N (fun m => fixed (N m) (x m)) (signed C) := by
  obtain ⟨hc, hs⟩ := hi N (torus_diffuse ht)
  exact diagonal_transfer (root_convergence hc hr) hs (he N L ht s D x hx)

/-- Choose a sufficiently large box separately for each dimension
and test, with error at most the reciprocal of the dimension. -/
theorem periodic_test {C : Cascade} (hi : NetworkInputs C) (hr : Reconstruction C)
    (he : TorusEstimate C.β) {s D : ℕ} {Z : ℕ → ∀ k, ((Fin s → Block k) → ℝ) → ℝ}
    (hz : Periodic C.β s D Z) (k : ℕ) (F : (Fin s → Block k) → ℝ) (hF : Test F) :
    Tendsto (fun d => Z d k F) atTop (𝓝 (limitTest (signed C) (diagonal F))) := by
  choose N L x hL ht hx hlim using hz
  have approx (d : ℕ) : ∃ m : ℕ,
      dist (jointTest C.β (N d m) (fixed (N d m) (x d m)) F) (Z d k F) < 1 / ((d:ℝ)+1) :=
    (Metric.tendsto_nhds.mp (hlim d k F hF) _ (by positivity)).exists
  choose m hm using approx
  have htor : TorusFamily (fun d => N d (m d)) (fun d => L d (m d)) :=
    fun d => ht d (m d)
  have hj := (torus_transfer hi hr he htor (x := fun d => x d (m d))
    (D := D) (fun d => hx d (m d))).1 k F hF
  refine test_transfer hj tendsto_one_div_add_atTop_nhds_zero_nat ?_
  intro ε hε
  refine ⟨1, fun d => ?_⟩
  have hd := hm d
  rw [dist_comm, Real.dist_eq] at hd
  exact hd.le.trans (by simpa using le_add_of_nonneg_left (a := 1 / ((d:ℝ)+1)) hε.le)

end SpinGlass
