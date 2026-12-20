-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Proofs.Gibbs
public import SpinGlass.Proofs.Limit
import Mathlib.Tactic.Positivity

/-! Exponential suppression of the high-residual classes yields edge
synchronization under the unperturbed Gibbs law. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Finset
namespace SpinGlass

/-- Single-event input from pressure convergence and Gaussian concentration.
The event is a fixed deterministic nonempty set of pairs. -/
def Concentration (β P : ℝ) (N : ℕ → Network) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ᶠ m in atTop,
    ∀ A : Finset (PairSpin (N m)), A.Nonempty →
      pressure β (N m) A ≤ 2 * P - δ →
      probability β (N m) A ≤ Real.exp (-c * (N m).n)

theorem diffuse_size {N : ℕ → Network} (h : diffuse N) :
    Tendsto (fun m => ((N m).n:ℝ)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  have hb : 0 < |b| + 1 := by positivity
  filter_upwards [h (1 / (|b|+1)) (by positivity)] with m hm
  let x : Site (N m) := ⟨0, (N m).positive⟩
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun y _ => hm x y)
  rw [(N m).row,Finset.sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
    ← mul_div_assoc,mul_one,le_div_iff₀ hb] at hsum
  linarith [le_abs_self b]

theorem count_decay {N : ℕ → Network} (h : diffuse N) {count : ℕ → ℕ}
    (hs : small N count) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun m => (count m:ℝ) * Real.exp (-c * (N m).n)) atTop (𝓝 0) := by
  have half : 0 < c / 2 := half_pos hc
  have hu : Tendsto (fun m => Real.exp (-(c/2) * (N m).n)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((diffuse_size h).const_mul_atTop_of_neg (neg_neg_of_pos half))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun m => by positivity) ?_
  filter_upwards [hs.eventually (gt_mem_nhds half)] with m hm
  have hn : (0:ℝ) < (N m).n := Nat.cast_pos.mpr (N m).positive
  have hh := (div_lt_iff₀ hn).mp hm
  calc
    _ ≤ ((count m:ℝ)+1) * Real.exp (-c * (N m).n) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ = Real.exp (Real.log ((count m:ℝ)+1) + -c * (N m).n) := by
      rw [Real.exp_add,Real.exp_log (by positivity)]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hh])

/-- A finite cover may overlap. Charge the excess above the good
threshold once to each covering class with high residual. -/
theorem class_union {N : Network} {β G q : ℝ} {l : ℕ}
    (classes : Fin l → Finset (PairSpin N)) (cover : ∀ σ, ∃ i, σ ∈ classes i)
    (hG : 0 ≤ G) (hq : 0 ≤ q)
    (split : ∀ i, (∀ σ ∈ classes i, fluctuation N σ ≤ G) ∨
      probability β N (classes i) ≤ q) :
    edgeError β N ≤ G + (l:ℝ) * (4 * q) := by
  let extra := fun σ => annealed β N σ * max (fluctuation N σ - G) 0
  have hp (σ) : 0 ≤ extra σ :=
    mul_nonneg (annealed_nonneg β N σ) (le_max_right _ _)
  have hi (i : Fin l) : ∑ σ ∈ classes i, extra σ ≤ 4*q := by
    rcases split i with hg | hb
    · have hz : ∑ σ ∈ classes i, extra σ = 0 :=
        sum_eq_zero fun σ hσ => by simp [extra,max_eq_right (sub_nonpos.mpr (hg σ hσ))]
      rw [hz]
      positivity
    · calc
        _ ≤ 4 * probability β N (classes i) := by
          unfold probability
          rw [mul_sum]
          refine sum_le_sum fun σ _ => ?_
          have hf : fluctuation N σ ≤ 4 :=
            edge_bound N _ (smooth_bound N _ (spin_product_abs N σ))
          rw [mul_comm (4:ℝ)]
          exact mul_le_mul_of_nonneg_left (max_le (by linarith) (by norm_num))
            (annealed_nonneg β N σ)
        _ ≤ _ := mul_le_mul_of_nonneg_left hb (by norm_num)
  have hu : (∑ σ, extra σ) ≤ ∑ i, ∑ σ ∈ classes i, extra σ := by
    have rewrite_class (i : Fin l) : (∑ σ ∈ classes i, extra σ) =
        ∑ σ, if σ ∈ classes i then extra σ else 0 := by
      rw [← sum_filter]
      simp
    simp_rw [rewrite_class]
    rw [sum_comm]
    refine sum_le_sum fun σ _ => ?_
    obtain ⟨i, hmem⟩ := cover σ
    have hnn : ∀ j ∈ (univ : Finset (Fin l)), 0 ≤ if σ ∈ classes j then extra σ else 0 :=
      fun _ _ => by split <;> simp [hp]
    simpa only [hmem,ite_true] using single_le_sum hnn (mem_univ i)
  rw [error_eq]
  calc
    _ ≤ ∑ σ, (annealed β N σ * G + extra σ) := by
      refine sum_le_sum fun σ _ => ?_
      unfold extra
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith [le_max_left (fluctuation N σ - G) 0])
        (annealed_nonneg β N σ)
    _ = G + ∑ σ, extra σ := by rw [sum_add_distrib,← sum_mul,annealed_sum,one_mul]
    _ ≤ G + ∑ _i : Fin l, 4 * q :=
      add_le_add_right (hu.trans (sum_le_sum fun i _ => hi i)) _
    _ = _ := by simp


theorem sync_of_pair_cover {β P a : ℝ} {N : ℕ → Network} (hd : diffuse N)
    (hc : Concentration β P N) (ha : 0 < a) {T : ∀ m, Kernel (N m)}
    {b : ∀ m, Bins (N m)} (cover : PairCover β P N T b (PairBound a)) :
    Sync β N := by
  obtain ⟨count,err,hcount,herr,hcover⟩ := cover
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hu : Tendsto (fun i : ℕ => 1 / ((i:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hpoly : Tendsto (fun i : ℕ => 6 * (1/((i:ℝ)+1)) + 24 * (1/((i:ℝ)+1))^2)
      atTop (𝓝 0) := by
    simpa using (hu.const_mul 6).add ((hu.pow 2).const_mul 24)
  obtain ⟨i,hi⟩ := (hpoly.eventually (gt_mem_nhds (half_pos hε))).exists
  let u := 1 / ((i:ℝ)+1)
  have hu0 : 0 < u := by unfold u; positivity
  change 6*u + 24*u^2 < ε / 2 at hi
  let δ := a*u^2 / 2
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨c,hc0,hprob⟩ := hc δ hδ
  have decay := count_decay hd hcount hc0
  filter_upwards [herr.eventually (gt_mem_nhds hu0), herr.eventually (gt_mem_nhds hδ), hprob,
    decay.eventually (gt_mem_nhds (show 0 < ε / 8 by positivity))] with m hm hm' hp hq
  obtain ⟨classes, bins, r, hcov, hall⟩ := hcover m
  have hsplit (j : Fin (count m)) :
      (∀ σ ∈ classes j, fluctuation (N m) σ ≤ 6*u + 24*u^2) ∨
      probability β (N m) (classes j) ≤ Real.exp (-c*(N m).n) := by
    obtain ⟨_, hmatch, hbound⟩ := hall j
    rcases le_or_gt (residual (N m) (r j)) (u^2) with hg | hb
    · left
      intro σ hσ
      obtain ⟨hproj, _, hmatch', _⟩ := hmatch σ hσ
      have hr : ∀ x, |r j x| ≤ 1 := by
        rw [hproj]
        exact project_contract _ _ _ (spin_product_abs _ σ)
      exact edge_small _ _ _ hr hu0 hm.le hmatch' hg
    · right
      by_cases hn : (classes j).Nonempty
      · apply hp (classes j) hn
        have h := hbound (classes j) hn (Finset.Subset.refl _)
        unfold PairBound at h
        unfold δ at hm' ⊢
        linarith only [h,hm',mul_lt_mul_of_pos_left hb ha]
      · rw [not_nonempty_iff_eq_empty.mp hn]
        simp [probability, (Real.exp_pos _).le]
  have hE := class_union classes hcov (by positivity) (Real.exp_pos _).le hsplit
  have hn : 0 ≤ edgeError β (N m) := by
    rw [error_eq]
    exact sum_nonneg fun σ _ => mul_nonneg (annealed_nonneg _ _ _) (edge_nonneg _ _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hn]
  linarith only [hE,hi,hq]

/-- The bounded walk theorem now takes uniform pressure suppression and
the change-of-slope cover in place of an assumed synchronization limit. -/
theorem walks_of_pressure {C : Cascade} {N : ℕ → Network}
    (hd : diffuse N) (hc : Extraction C N) (hr : Reconstruction C)
    (he : WalkEstimate C.β N) {P : ℝ} (hconc : Concentration C.β P N)
    (g : Gain) (hcoef : g.c = C.β^2/4)
    {T : ∀ m, Kernel (N m)} (hT : Aux N T)
    {b : ∀ m, Bins (N m)} (hb : ∃ M, ∀ m, few (N m) (b m) M)
    (hcvr : PairCover C.β P N T b (ShiftEstimate g))
    (s D : ℕ) (w : ∀ m, Selection (N m) s) (hw : ∀ m, Walks (N m) D (w m)) :
    JointLimit C.β N w (signed C) ∧ JointLaws C.β N w (signed C) := by
  obtain ⟨a,ha,covers⟩ := pair_pressure_proof C.β P C.lowTemp g hcoef
  have hs := sync_of_pair_cover hd hconc ha (covers N hd T hT b hb hcvr)
  exact diagonal_transfer (root_convergence hc hr) hs (he s D w hw)

end SpinGlass
