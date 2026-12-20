-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Defs.Pressure
import Mathlib.Tactic.Positivity

/-! Comparison by a backward variation and the quantitative gain on pair classes. -/
public section
noncomputable section
open Filter Set Topology
namespace SpinGlass

/-- Minimize the tilted profile for a penalty strictly above the drift.
The backward point rules out every positive minimizer. -/
theorem profile_bound {profile : ℝ → ℝ} {F H initial error : ℝ}
    (hm : MinComparison profile F H initial error) : AffineBound F H initial error := by
  obtain ⟨hcont, hin, hend, hvar⟩ := hm
  unfold AffineBound
  by_contra! hbad
  let δ := (H + initial - error - F) / 4
  have hδ : 0 < δ := by unfold δ; linarith
  let τ := error + 2 * δ
  let f := fun t => profile t - t * (H - τ)
  have hf : ContinuousOn f (Icc 0 1) :=
    hcont.sub (continuousOn_id.mul continuousOn_const)
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hf
  have ht0 : 0 < t := by
    refine ht.1.lt_of_ne ?_
    intro hzero
    have h := hmin (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
    rw [← hzero] at h
    dsimp [f, τ, δ] at h
    linarith
  obtain ⟨Hr, Ft, cross, hdrift, hcross, hv⟩ := hvar t ⟨ht0, ht.2⟩
  obtain ⟨s, hs, hmove⟩ := hv δ hδ
  have hst := hmin (show s ∈ Icc 0 1 from ⟨hs.1, hs.2.le.trans ht.2⟩)
  have hgap : -Ft + cross + δ < τ - H := by unfold τ; linarith
  have hlt := hmove.trans_lt (mul_lt_mul_of_pos_left hgap (sub_pos.mpr hs.2))
  dsimp [f] at hst
  linarith only [hlt,hst]

theorem smooth_bound (N : Network) (r : Site N → ℝ) (hr : ∀ x, |r x| ≤ 1)
    (x : Site N) : |smooth N r x| ≤ 1 := by
  unfold smooth
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← N.row x]
  apply Finset.sum_le_sum
  intro y _
  rw [abs_mul, abs_of_nonneg (N.nonneg x y)]
  exact mul_le_of_le_one_right (N.nonneg x y) (hr y)

private theorem residual_split (N : Network) (r : Site N → ℝ)
    (hr : ∀ x, |r x| ≤ 1) (v : ℝ) :
    residual N r ≤ avg N (fun x => if v < |r x| then 0 else (r x - smooth N r x)^2) +
      4 * avg N (fun x => if v < |r x| then (1:ℝ) else 0) := by
  unfold residual sq avg
  rw [← mul_div_assoc, ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Finset.sum_le_sum fun x _ => ?_
  split
  · have hx := abs_le.mp (hr x)
    have hs := abs_le.mp (smooth_bound N r hr x)
    have lower : 0 ≤ 2 + (r x - smooth N r x) := by linarith
    have upper : 0 ≤ 2 - (r x - smooth N r x) := by linarith
    nlinarith only [mul_nonneg lower upper]
  · simp

theorem gain_bound (g : Gain) (N : Network) (r : Site N → ℝ) (p P err : ℝ)
    (h : ShiftEstimate g N r p P err) :
    PairBound (min (g.c*g.ε) (g.η/8)) N r p P err := by
  let ρ := avg N fun x => if g.threshold < |r x| then (1:ℝ) else 0
  let W := avg N fun x => if g.threshold < |r x| then 0 else (r x - smooth N r x)^2
  let a := min (g.c*g.ε) (g.η/8)
  have hρ : 0 ≤ ρ := by
    unfold ρ avg
    exact div_nonneg (Finset.sum_nonneg fun x _ => by split <;> norm_num) (by positivity)
  have hW : 0 ≤ W := by
    unfold W avg
    exact div_nonneg (Finset.sum_nonneg fun x _ => by split <;> positivity) (by positivity)
  obtain ⟨hη, hc, hε⟩ := g.pos
  have ha : 0 < a := lt_min (mul_pos hc hε) (by positivity)
  have hD : residual N r ≤ W + 4 * ρ := residual_split N r h.1 g.threshold
  have hstep : -2*P + g.η*ρ + g.ε*(2*g.c*W - g.tail*ρ) - g.penalty*g.ε^2*W ≤ -p + err :=
    h.2 _ hε le_rfl
  have hgood := mul_le_mul_of_nonneg_right g.smallCost (mul_nonneg hε.le hW)
  have hbad := mul_le_mul_of_nonneg_right g.smallTail hρ
  have aW : a * W ≤ (g.c*g.ε)*W := mul_le_mul_of_nonneg_right (min_le_left _ _) hW
  have aρ : a * ρ ≤ (g.η/8)*ρ := mul_le_mul_of_nonneg_right (min_le_right _ _) hρ
  change p ≤ 2 * P - a * residual N r + err
  linarith only [hstep,hgood,hbad,aW,aρ,mul_le_mul_of_nonneg_left hD ha.le]


/-- Proposition 4.1. From fixed enriched comparison profiles for every
subset and slope, with the same class cover and errors. -/
theorem affine_pressure_proof {k l K j : ℕ} (β P B η C : ℝ) (E : Alphabet k l K)
    (_hP : 0 < P) (_hB : β^2/4 * (E.R + P) ≤ B) (_hK : 1 ≤ K) (_hη : 0 < η)
    (N : ℕ → Network) (_hd : diffuse N) (T : Fin j → ∀ m, Kernel (N m))
    (_ha : ∀ i, Aux N (T i)) (start : ∀ m, Finset (Bins (N m)))
    (_hb : ∃ M, ∀ m, ∀ u ∈ start m, few (N m) u M)
    (_hl : small N (fun m => (start m).card))
    (profile : ∀ m, Finset (Config (N m) l) → (Site (N m) → Grid k K) → ℝ → ℝ)
    (hin : AffineCover β P B η E N T start
      (fun m A p => MinComparison (profile m A p)) C) :
    AffineCover β P B η E N T start (fun _ _ _ => AffineBound) C := by
  obtain ⟨M, count, err, hcount, herr, h⟩ := hin
  refine ⟨M, count, err, hcount, herr, ?_⟩
  intro m b hmem
  obtain ⟨classes, u, ν, hcover, hall⟩ := h m b hmem
  refine ⟨classes, u, ν, hcover, fun i => ?_⟩
  obtain ⟨hfew, href, hmatch, hmin⟩ := hall i
  refine ⟨hfew, href, hmatch, ?_⟩
  intro A hn hsub p hgrid
  obtain ⟨hbdd,hcmp⟩ := hmin A hn hsub p hgrid
  exact ⟨hbdd,profile_bound hcmp⟩

/-- Proposition 5.1. The same positive coefficient for all networks
with the indicated uniform change-of-slope estimates. -/
theorem pair_pressure_proof (β P : ℝ) (_hβ : 1 < β) (g : Gain) (_hc : g.c = β^2 / 4) :
    ∃ a : ℝ, 0 < a ∧ ∀ N : ℕ → Network, diffuse N →
      ∀ T : ∀ m, Kernel (N m), Aux N T → ∀ b : ∀ m, Bins (N m),
      (∃ M, ∀ m, few (N m) (b m) M) → PairCover β P N T b (ShiftEstimate g) →
      PairCover β P N T b (PairBound a) := by
  obtain ⟨hη, hpos, hε⟩ := g.pos
  refine ⟨min (g.c*g.ε) (g.η/8), lt_min (mul_pos hpos hε) (by positivity), ?_⟩
  intro N _ T _ b _ cover
  obtain ⟨count, err, hcount, herr, h⟩ := cover
  refine ⟨count, err, hcount, herr, fun m => ?_⟩
  obtain ⟨classes,u,r,hcover,hall⟩ := h m
  refine ⟨classes,u,r,hcover,fun i => ?_⟩
  obtain ⟨href,hmatch,hs⟩ := hall i
  exact ⟨href,hmatch,fun A hn hsub => gain_bound g _ _ _ _ _ (hs A hn hsub)⟩

end SpinGlass
