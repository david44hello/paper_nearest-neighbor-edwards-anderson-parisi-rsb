-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.HopfMatrix

/-! Bounds for a smooth function of matrices on Frobenius balls. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass
variable {k : ℕ}

theorem gradSym_symm (ξ : Mat k → ℝ) (A : Mat k) : (gradSym ξ A).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, gradSym, Matrix.of_apply, add_comm]

/-- `ξ` as a function on a normed space. -/
def xiFun (ξ : Mat k → ℝ) (x : Fin k → Fin k → ℝ) : ℝ := ξ (Matrix.of x)

theorem frob_ball_convex (B : ℝ) :
    Convex ℝ {x : Fin k → Fin k → ℝ | frob (Matrix.of x) ≤ B} := by
  intro x hx y hy a b ha hb hab
  have he : Matrix.of (a • x + b • y) = a • Matrix.of x + b • Matrix.of y := rfl
  simp only [mem_ofPred_eq] at hx hy ⊢
  rw [he]
  refine (frob_add_le _ _).trans ?_
  rw [frob_smul, frob_smul, abs_of_nonneg ha, abs_of_nonneg hb]
  calc a * frob (Matrix.of x) + b * frob (Matrix.of y) ≤ a * B + b * B :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = B := by rw [← add_mul, hab, one_mul]

theorem norm_le_frob (x : Fin k → Fin k → ℝ) : ‖x‖ ≤ frob (Matrix.of x) := by
  refine (pi_norm_le_iff_of_nonneg (frob_nonneg _)).2 fun i =>
    (pi_norm_le_iff_of_nonneg (frob_nonneg _)).2 fun j => ?_
  exact abs_entry_le (Matrix.of x) i j

theorem frob_ball_compact (B : ℝ) :
    IsCompact {x : Fin k → Fin k → ℝ | frob (Matrix.of x) ≤ B} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact isClosed_le (frob_continuous.comp (continuous_id (X := Fin k → Fin k → ℝ)))
      continuous_const
  · exact isBounded_iff_forall_norm_le.2 ⟨B, fun x hx => (norm_le_frob x).trans hx⟩

theorem partialXi_eq {ξ : Mat k → ℝ} (h : XiGood ξ) (A : Mat k) (i j : Fin k) :
    partialXi ξ A i j = fderiv ℝ (xiFun ξ) (Matrix.of.symm A)
      (Matrix.of.symm (Matrix.single i j (1 : ℝ))) := by
  have hd : HasFDerivAt (xiFun ξ) (fderiv ℝ (xiFun ξ) (Matrix.of.symm A)) (Matrix.of.symm A) :=
    (h.smooth.differentiable (by simp) _).hasFDerivAt
  have hl : HasDerivAt (fun r : ℝ => Matrix.of.symm A + r • Matrix.of.symm (Matrix.single i j (1 : ℝ)))
      (Matrix.of.symm (Matrix.single i j (1 : ℝ))) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (Matrix.of.symm (Matrix.single i j (1 : ℝ)))).const_add (Matrix.of.symm A)
  exact (hd.comp_hasDerivAt_of_eq 0 hl (by simp)).deriv

/-- In a symmetric direction the derivative is the pairing with the symmetric gradient. -/
theorem fderiv_eq_dotM {ξ : Mat k → ℝ} (h : XiGood ξ) (A : Mat k) {D : Mat k} (hD : D.IsSymm) :
    fderiv ℝ (xiFun ξ) (Matrix.of.symm A) (Matrix.of.symm D) = dotM (gradSym ξ A) D := by
  have h1 : Matrix.of.symm D
      = ∑ i, ∑ j, D i j • Matrix.of.symm (Matrix.single i j (1 : ℝ)) := by
    have h0 : D = ∑ i, ∑ j, D i j • Matrix.single i j (1 : ℝ) := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single D]
      simp [Matrix.smul_single]
    exact h0
  rw [h1]
  simp only [map_sum, map_smul, smul_eq_mul, ← partialXi_eq h]
  have h2 : ∑ i, ∑ j, D i j * partialXi ξ A j i = ∑ i, ∑ j, D i j * partialXi ξ A i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hD.apply i j]
  have h3 : dotM (gradSym ξ A) D
      = (∑ i, ∑ j, D i j * partialXi ξ A i j + ∑ i, ∑ j, D i j * partialXi ξ A j i) / 2 := by
    simp only [dotM, gradSym, Matrix.of_apply, ← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h3, h2]; ring

theorem gradSym_continuous {ξ : Mat k → ℝ} (h : XiGood ξ) : Continuous (gradSym ξ) := by
  have hc : ∀ i j, Continuous fun A : Mat k => partialXi ξ A i j := fun i j => by
    simp only [partialXi_eq h]
    exact ((h.smooth.continuous_fderiv (by simp)).comp
      (continuous_id (X := Fin k → Fin k → ℝ))).clm_apply continuous_const
  refine continuous_matrix fun i j => ?_
  exact ((hc i j).add (hc j i)).div_const 2

theorem xi_continuous {ξ : Mat k → ℝ} (h : XiGood ξ) : Continuous ξ := h.smooth.continuous

theorem xi_lip {ξ : Mat k → ℝ} (h : XiGood ξ) (B : ℝ) :
    ∃ L, 0 ≤ L ∧ ∀ A A' : Mat k, frob A ≤ B → frob A' ≤ B →
      |ξ A - ξ A'| ≤ L * frob (A - A') := by
  obtain ⟨L, hL⟩ := h.smooth.contDiffOn.exists_lipschitzOnWith (by simp)
    (frob_ball_convex (k := k) B) (frob_ball_compact B)
  refine ⟨L, L.2, fun A A' hA hA' => ?_⟩
  have h1 := hL.dist_le_mul (Matrix.of.symm A) hA (Matrix.of.symm A') hA'
  rw [Real.dist_eq, dist_eq_norm] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (norm_le_frob _) L.2)

/-- The first order expansion, uniform on a ball, in symmetric directions. -/
theorem xi_taylor {ξ : Mat k → ℝ} (h : XiGood ξ) (B : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ A D : Mat k, D.IsSymm → frob A ≤ B → frob (A + D) ≤ B →
      |ξ (A + D) - ξ A - dotM (gradSym ξ A) D| ≤ M * dotM D D := by
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (xiFun ξ) := h.smooth
  have hd1 : ContDiff ℝ 1 (fderiv ℝ (xiFun ξ)) := hsm.fderiv_right (by norm_cast)
  obtain ⟨L, hL⟩ := hd1.contDiffOn.exists_lipschitzOnWith (by simp)
    (frob_ball_convex (k := k) B) (frob_ball_compact B)
  refine ⟨L, L.2, fun A D hD hA hAD => ?_⟩
  set a : Fin k → Fin k → ℝ := Matrix.of.symm A with ha
  set d : Fin k → Fin k → ℝ := Matrix.of.symm D with hd
  have ha' : a ∈ {x : Fin k → Fin k → ℝ | frob (Matrix.of x) ≤ B} := hA
  have hb' : a + d ∈ {x : Fin k → Fin k → ℝ | frob (Matrix.of x) ≤ B} := hAD
  have hseg := (frob_ball_convex (k := k) B).segment_subset ha' hb'
  have h1 := (convex_segment a (a + d)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := xiFun ξ) (f' := fderiv ℝ (xiFun ξ)) (φ := fderiv ℝ (xiFun ξ) a) (C := L * ‖d‖)
    (fun x _ => (hsm.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt)
    (fun x hx => ?_) (left_mem_segment ℝ a (a + d)) (right_mem_segment ℝ a (a + d))
  · rw [add_sub_cancel_left, fderiv_eq_dotM h A hD, Real.norm_eq_abs] at h1
    refine h1.trans ?_
    rw [mul_assoc, ← frob_sq, sq]
    have hn : ‖d‖ ≤ frob D := norm_le_frob d
    exact mul_le_mul_of_nonneg_left (mul_le_mul hn hn (norm_nonneg _) (frob_nonneg _)) L.2
  · have h2 := hL.dist_le_mul x (hseg hx) a ha'
    rw [dist_eq_norm, dist_eq_norm] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ L.2)
    simpa using norm_sub_le_of_mem_segment hx

end SpinGlass
