-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.GapLawFacts

/-! The root of the covariance of two spins. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass.Gap

private theorem form_eq {α β x y z : ℝ} :
    dotM (sym2 α β * !![x, z; z, y] * sym2 α β) (sym2 α β * !![x, z; z, y] * sym2 α β) =
      (α ^ 2 + β ^ 2 + 2 * α * β) ^ 2 * ((x + 2 * z + y) / 2) ^ 2 +
        2 * (α ^ 2 - β ^ 2) ^ 2 * ((x - y) / 2) ^ 2 +
        (α ^ 2 + β ^ 2 - 2 * α * β) ^ 2 * ((x - 2 * z + y) / 2) ^ 2 := by
  simp [dotM, sym2, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem exists_root {v : ℝ} (hv : |v| ≤ 1) : ∃ W : Mat 2, W.PosSemidef ∧
    W * W = (pairLaw v).cov ∧
    (∀ D : Mat 2, D.IsSymm → (1 - |v|) ^ 2 * dotM D D ≤ dotM (W * D * W) (W * D * W)) ∧
    ∀ D : Mat 2, D.IsSymm →
      ((1 + |v|) * ((D 0 0 + 2 * sg v * D 0 1 + D 1 1) / 2)) ^ 2 ≤
        dotM (W * D * W) (W * D * W) := by
  obtain ⟨h1, h2⟩ := abs_le.mp hv
  have hs1 := Real.mul_self_sqrt (show 0 ≤ 1 + v by linarith)
  have hs2 := Real.mul_self_sqrt (show 0 ≤ 1 - v by linarith)
  have hn1 := Real.sqrt_nonneg (1 + v)
  have hn2 := Real.sqrt_nonneg (1 - v)
  set i := Real.sqrt (1 + v)
  set j := Real.sqrt (1 - v)
  have hab : ((i + j) / 2) ^ 2 + ((i - j) / 2) ^ 2 = 1 := by nlinarith
  have hp : 2 * ((i + j) / 2) * ((i - j) / 2) = v := by nlinarith
  have hd : (((i + j) / 2) ^ 2 - ((i - j) / 2) ^ 2) ^ 2 = 1 - v ^ 2 := by
    have : ((i + j) / 2) ^ 2 - ((i - j) / 2) ^ 2 = i * j := by ring
    rw [this, mul_pow, sq, sq, hs1, hs2]; ring
  have hform : ∀ D : Mat 2, D.IsSymm →
      dotM (sym2 ((i + j) / 2) ((i - j) / 2) * D * sym2 ((i + j) / 2) ((i - j) / 2))
        (sym2 ((i + j) / 2) ((i - j) / 2) * D * sym2 ((i + j) / 2) ((i - j) / 2)) =
      (1 + v) ^ 2 * ((D 0 0 + 2 * D 0 1 + D 1 1) / 2) ^ 2 +
        2 * (1 - v ^ 2) * ((D 0 0 - D 1 1) / 2) ^ 2 +
        (1 - v) ^ 2 * ((D 0 0 - 2 * D 0 1 + D 1 1) / 2) ^ 2 := fun D hD => by
    have hD1 : D = !![D 0 0, D 0 1; D 0 1, D 1 1] := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [hD.apply 0 1]
    conv_lhs => rw [hD1]
    rw [form_eq, hab, hp, hd]
  refine ⟨sym2 ((i + j) / 2) ((i - j) / 2), ?_, ?_, fun D hD => ?_, fun D hD => ?_⟩
  · rw [psd_iff]
    refine ⟨by ext a b; fin_cases a <;> fin_cases b <;> rfl, fun x => ?_⟩
    have h3 : dotM (sym2 ((i + j) / 2) ((i - j) / 2)) (outer x x) =
        (i * (x 0 + x 1) ^ 2 + j * (x 0 - x 1) ^ 2) / 2 := by
      simp [dotM, sym2, outer, Fin.sum_univ_two]; ring
    rw [h3]; positivity
  · rw [pairLaw_cov hv]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [sym2, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith
  · rw [hform D hD]
    have hD2 : dotM D D = ((D 0 0 + 2 * D 0 1 + D 1 1) / 2) ^ 2 +
        2 * ((D 0 0 - D 1 1) / 2) ^ 2 + ((D 0 0 - 2 * D 0 1 + D 1 1) / 2) ^ 2 := by
      simp only [dotM, Fin.sum_univ_two, hD.apply 0 1]; ring
    have h3 : (1 - |v|) ^ 2 ≤ (1 + v) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith [neg_abs_le v]) 2
    have h4 : (1 - |v|) ^ 2 ≤ (1 - v) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith [le_abs_self v]) 2
    have h5 : (1 - |v|) ^ 2 ≤ 1 - v ^ 2 := by
      rw [← sq_abs v]; nlinarith [abs_nonneg v]
    rw [hD2]
    have h6 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ((D 0 0 + 2 * D 0 1 + D 1 1) / 2))
    have h7 := mul_le_mul_of_nonneg_right h4 (sq_nonneg ((D 0 0 - 2 * D 0 1 + D 1 1) / 2))
    have h8 := mul_le_mul_of_nonneg_right h5 (sq_nonneg ((D 0 0 - D 1 1) / 2))
    linarith
  · rw [hform D hD]
    have h5 : 0 ≤ 1 - v ^ 2 := by nlinarith
    have h6 := mul_nonneg h5 (sq_nonneg ((D 0 0 - D 1 1) / 2))
    have h7 := mul_nonneg (sq_nonneg (1 + v)) (sq_nonneg ((D 0 0 + 2 * D 0 1 + D 1 1) / 2))
    have h8 := mul_nonneg (sq_nonneg (1 - v)) (sq_nonneg ((D 0 0 - 2 * D 0 1 + D 1 1) / 2))
    by_cases hv0 : 0 ≤ v
    · rw [sg, ite_eq_left hv0, abs_of_nonneg hv0, mul_one, mul_pow]
      linarith
    · rw [sg, ite_eq_right hv0, abs_of_neg (not_le.mp hv0), mul_pow]
      have h9 : (D 0 0 + 2 * -1 * D 0 1 + D 1 1) / 2 = (D 0 0 - 2 * D 0 1 + D 1 1) / 2 := by ring
      rw [h9, ← sub_eq_add_neg]
      linarith

end SpinGlass.Gap
