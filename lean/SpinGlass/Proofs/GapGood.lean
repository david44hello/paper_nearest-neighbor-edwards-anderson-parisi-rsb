-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.GapRoot
public import SpinGlass.Proofs.GapDefs

/-! The lower bound (5.6) after a change of slope. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass.Gap

theorem modulus_pos {R b : ℝ} (hb : 0 ≤ b) : 0 < modulus R b := by
  unfold modulus; positivity

/-- The slopes are square-integrable. -/
theorem Convex.slope_l2 {k : ℕ} {ν : FiniteLaw k} {ψ : Path k → ℝ} {p : Path k → Path k}
    (hc : Convex ν ψ p) {q : Path k} (hq : Q2 q) : L2P (p q) :=
  (hc.slope q hq).1.l2_bdd (box_bound (hc.slope q hq).1 (hc.slope q hq).2)

/-- Products with constant matrices keep square integrability. -/
theorem l2_conj {k : ℕ} (W : Mat k) {D : Path k} (hD : L2P D) : L2P fun s => W * D s * W := by
  intro i j
  have h : (fun s => (W * D s * W) i j) = fun s => ∑ m, ∑ n, W i n * W m j * D s n m := by
    funext s
    simp only [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by ring
  rw [h]
  exact memLp_finsetSum _ fun m _ => memLp_finsetSum _ fun n _ => (hD n m).const_mul _

theorem good_gain {v₀ : ℝ} (h1 : v₀ < 1) (b : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ v : ℝ, |v| ≤ v₀ →
    ∀ (ψ : Path 2 → ℝ) (p : Path 2 → Path 2), Convex (pairLaw v) ψ p →
    ∀ y q h : Path 2, Q2 y → Q2 q → L2P h → TraceBound y b → TraceBound q b →
      ψ y - pair (p y) y - pair h y - K * pair h h ≤ ψ q - pair (p y + h) q := by
  set b' := max b 0
  have hb' : 0 ≤ b' := le_max_right _ _
  set m := modulus (Real.sqrt 2) b' * (1 - v₀) ^ 2
  have hm : 0 < m := mul_pos (modulus_pos hb') (pow_pos (by linarith) 2)
  refine ⟨1 / (4 * m), by positivity, fun v hv ψ p hc y q h hy hq hh hyb hqb => ?_⟩
  have hv1 : |v| ≤ 1 := by linarith
  obtain ⟨W, hW, hWW, h2, -⟩ := exists_root hv1
  have h3 := hc.lower y q hy hq b' (fun s hs => (hyb s hs).trans (le_max_left _ _))
    (fun s hs => (hqb s hs).trans (le_max_left _ _)) W hW hWW
  rw [pairLaw_radius] at h3
  have hd : L2P (q - y) := hq.l2.sub hy.l2
  have hp := hc.slope_l2 hy
  have h4 : (1 - v₀) ^ 2 * pair (q - y) (q - y) ≤ compressSq W (q - y) := by
    unfold pair compressSq
    rw [← integral_const_mul]
    refine integral_mono ((dotM_integrable hd hd).const_mul _)
      (dotM_integrable (l2_conj W hd) (l2_conj W hd)) fun s => ?_
    have hs : ((q - y) s).IsSymm := (hq.ordered.symm s).sub (hy.ordered.symm s)
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) 2)
      (dotM_self_nonneg _)).trans (h2 _ hs)
  have h5 : m * pair (q - y) (q - y) ≤
      modulus (Real.sqrt 2) b' * compressSq W (q - y) := by
    rw [show m * pair (q - y) (q - y) = modulus (Real.sqrt 2) b' *
      ((1 - v₀) ^ 2 * pair (q - y) (q - y)) by simp only [m]; ring]
    exact mul_le_mul_of_nonneg_left h4 (modulus_pos hb').le
  have h6 := pair_self_nonneg ((2 * m) • (q - y) - h)
  rw [pair_sub_left (hd.smul _) hh ((hd.smul _).sub hh), pair_sub_right (hd.smul _) (hd.smul _) hh,
    pair_sub_right hh (hd.smul _) hh, pair_smul_left, pair_smul_left, pair_smul_right,
    pair_smul_right, pair_comm (q - y) h] at h6
  have h7 : pair h (q - y) ≤ m * pair (q - y) (q - y) + 1 / (4 * m) * pair h h := by
    have h8 : 0 ≤ 1 / (4 * m) * (2 * m * (2 * m * pair (q - y) (q - y)) - 2 * m * pair h (q - y) -
      (2 * m * pair h (q - y) - pair h h)) := mul_nonneg (by positivity) (by linarith)
    have h9 : 1 / (4 * m) * (2 * m * (2 * m * pair (q - y) (q - y)) - 2 * m * pair h (q - y) -
      (2 * m * pair h (q - y) - pair h h)) =
        m * pair (q - y) (q - y) - pair h (q - y) + 1 / (4 * m) * pair h h := by
      field_simp; ring
    linarith
  rw [pair_add_left hp hh hq.l2]
  rw [pair_sub_right hp hq.l2 hy.l2] at h3
  rw [pair_sub_right hh hq.l2 hy.l2] at h7
  linarith

end SpinGlass.Gap
