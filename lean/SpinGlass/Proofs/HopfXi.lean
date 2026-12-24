-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.HopfMatrix

/-! The two monotonicities of `ξ`, from variances of the Hamiltonian. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass
variable {k : ℕ}

/-- The configuration on `3k` sites whose three blocks are the rows of three matrices. -/
def rowConfig (S : Fin 3 → Mat k) : Fin (3 * k) → Vec k := fun i =>
  Real.sqrt ((3 * k : ℕ) : ℝ) • WithLp.toLp 2
    (S (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)

theorem overlap_rowConfig (hk : 0 < k) (S S' : Fin 3 → Mat k) :
    overlap (rowConfig S) (rowConfig S') = ∑ a, (S a).conjTranspose * S' a := by
  have hN : (0 : ℝ) < ((3 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 3 * k)
  have hsq := Real.mul_self_sqrt hN.le
  ext x y
  simp only [overlap, Matrix.smul_apply, Matrix.sum_apply, outer, Matrix.of_apply, rowConfig,
    smul_eq_mul, PiLp.smul_apply]
  rw [Equiv.sum_comp finProdFinEquiv.symm (fun e : Fin 3 × Fin k =>
    Real.sqrt ((3 * k : ℕ) : ℝ) * S e.1 e.2 x * (Real.sqrt ((3 * k : ℕ) : ℝ) * S' e.1 e.2 y)),
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Matrix.conjTranspose_apply, star_trivial]
  calc ((3 * k : ℕ) : ℝ)⁻¹ * (Real.sqrt ((3 * k : ℕ) : ℝ) * S a m x *
        (Real.sqrt ((3 * k : ℕ) : ℝ) * S' a m y))
      = ((3 * k : ℕ) : ℝ)⁻¹ * (Real.sqrt ((3 * k : ℕ) : ℝ) * Real.sqrt ((3 * k : ℕ) : ℝ)) *
        (S a m x * S' a m y) := by ring
    _ = S a m x * S' a m y := by rw [hsq, inv_mul_cancel₀ hN.ne', one_mul]

theorem overlap_three (hk : 0 < k) (U V W U' V' W' : Mat k) :
    overlap (rowConfig ![U, V, W]) (rowConfig ![U', V', W'])
      = U.conjTranspose * U' + V.conjTranspose * V' + W.conjTranspose * W' := by
  rw [overlap_rowConfig hk, Fin.sum_univ_three]; rfl

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Mat k → ℝ}
  {X : ∀ N : ℕ, (Fin N → Vec k) → Ω → ℝ}

/-- The variance of a finite combination of values of the Hamiltonian. -/
theorem variance_nonneg_form (hξ : CovarianceAssumptions ξ X P) {n N : ℕ}
    (σ : Fin n → Fin N → Vec k) (w : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, w i * w j * (N * ξ (overlap (σ i) (σ j))) := by
  have hL : ∀ τ, MemLp (X N τ) 2 P := fun τ => ((hξ.gaussian N).hasGaussianLaw_eval τ).memLp_two
  have hI : ∀ i j, Integrable (fun ω => w i * w j * (X N (σ i) ω * X N (σ j) ω)) P := fun i j =>
    ((hL (σ i)).integrable_mul (hL (σ j))).const_mul _
  have h1 : ∑ i, ∑ j, w i * w j * (N * ξ (overlap (σ i) (σ j)))
      = ∫ ω, (∑ i, w i * X N (σ i) ω) ^ 2 ∂P := by
    have he : ∀ ω, (∑ i, w i * X N (σ i) ω) ^ 2
        = ∑ i, ∑ j, w i * w j * (X N (σ i) ω * X N (σ j) ω) := fun ω => by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp only [he]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hI i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, hξ.covariance]
  rw [h1]
  exact integral_nonneg fun ω => sq_nonneg _

/-- The covariance formula gives both monotonicities on positive semidefinite matrices. -/
theorem CovarianceAssumptions.good [IsProbabilityMeasure P]
    (hξ : CovarianceAssumptions ξ X P) : XiGood ξ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨hξ.smooth, fun A B _ _ => ?_, fun A B C _ _ _ => ?_⟩
    · rw [Subsingleton.elim (A + B) A]
    · rw [Subsingleton.elim (A + B) A, Subsingleton.elim (A + C) A]
  have hN : (0 : ℝ) < ((3 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 3 * k)
  refine ⟨hξ.smooth, fun A B hA hB => ?_, fun A B C hA hB hC => ?_⟩
  · obtain ⟨U, rfl⟩ := psd_factor hA
    obtain ⟨V, rfl⟩ := psd_factor hB
    have h := variance_nonneg_form hξ ![rowConfig ![U, V, 0], rowConfig ![U, 0, 0]] ![1, -1]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, overlap_three hk,
      Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero] at h
    have h2 : 0 ≤ ((3 * k : ℕ) : ℝ) *
        (ξ (U.conjTranspose * U + V.conjTranspose * V) - ξ (U.conjTranspose * U)) := by
      linarith
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h2 hN)
  · obtain ⟨U, rfl⟩ := psd_factor hA
    obtain ⟨V, rfl⟩ := psd_factor hB
    obtain ⟨W, rfl⟩ := psd_factor hC
    have h := variance_nonneg_form hξ ![rowConfig ![U, V, W], rowConfig ![U, V, 0],
      rowConfig ![U, 0, W], rowConfig ![U, 0, 0]] ![1, -1, -1, 1]
    simp only [Fin.sum_univ_four, Matrix.cons_val, overlap_three hk,
      Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero] at h
    set A := U.conjTranspose * U
    set B := V.conjTranspose * V
    set C := W.conjTranspose * W
    have h2 : 0 ≤ ((3 * k : ℕ) : ℝ) * ((ξ (A + B + C) + ξ A) - (ξ (A + B) + ξ (A + C))) := by
      linarith
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h2 hN)

end SpinGlass
