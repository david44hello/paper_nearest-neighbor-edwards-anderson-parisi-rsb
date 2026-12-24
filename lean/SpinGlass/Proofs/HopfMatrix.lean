-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.HopfBase

/-! Matrix facts for Section 3: the Frobenius pairing, its norm, and the Loewner order. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
namespace SpinGlass
variable {k : ℕ}

/-- The matrix as a vector of a Euclidean space. -/
def matVec (A : Mat k) : EuclideanSpace ℝ (Fin k × Fin k) := WithLp.toLp 2 fun e => A e.1 e.2

theorem matVec_inner (A B : Mat k) : inner ℝ (matVec A) (matVec B) = dotM A B := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp [matVec, dotM, mul_comm]

theorem frob_eq (A : Mat k) : frob A = ‖matVec A‖ := by
  rw [frob, ← matVec_inner, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem matVec_add (A B : Mat k) : matVec (A + B) = matVec A + matVec B := rfl
theorem matVec_sub (A B : Mat k) : matVec (A - B) = matVec A - matVec B := rfl
theorem matVec_smul (c : ℝ) (A : Mat k) : matVec (c • A) = c • matVec A := rfl

theorem matVec_continuous : Continuous (matVec (k := k)) := by
  unfold matVec
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun e => ?_)
  exact (continuous_apply_apply e.1 e.2)

theorem dotM_comm (A B : Mat k) : dotM A B = dotM B A := by simp [dotM, mul_comm]
theorem dotM_add_left (A B C : Mat k) : dotM (A + B) C = dotM A C + dotM B C := by
  simp [dotM, add_mul, Finset.sum_add_distrib]
theorem dotM_sub_left (A B C : Mat k) : dotM (A - B) C = dotM A C - dotM B C := by
  simp [dotM, sub_mul, Finset.sum_sub_distrib]
theorem dotM_smul_left (c : ℝ) (A B : Mat k) : dotM (c • A) B = c * dotM A B := by
  simp [dotM, Finset.mul_sum, mul_assoc]
theorem dotM_add_right (A B C : Mat k) : dotM A (B + C) = dotM A B + dotM A C := by
  simp [dotM, mul_add, Finset.sum_add_distrib]
theorem dotM_sub_right (A B C : Mat k) : dotM A (B - C) = dotM A B - dotM A C := by
  simp [dotM, mul_sub, Finset.sum_sub_distrib]
theorem dotM_smul_right (c : ℝ) (A B : Mat k) : dotM A (c • B) = c * dotM A B := by
  rw [dotM_comm, dotM_smul_left, dotM_comm]
@[simp] theorem dotM_zero_left (A : Mat k) : dotM 0 A = 0 := by simp [dotM]
@[simp] theorem dotM_zero_right (A : Mat k) : dotM A 0 = 0 := by simp [dotM]

theorem frob_nonneg (A : Mat k) : 0 ≤ frob A := Real.sqrt_nonneg _
theorem dotM_self_nonneg (A : Mat k) : 0 ≤ dotM A A := by
  rw [← matVec_inner]; exact real_inner_self_nonneg
theorem frob_sq (A : Mat k) : frob A ^ 2 = dotM A A := Real.sq_sqrt (dotM_self_nonneg A)
theorem abs_dotM_le (A B : Mat k) : |dotM A B| ≤ frob A * frob B := by
  rw [← matVec_inner, frob_eq, frob_eq]; exact abs_real_inner_le_norm _ _
theorem frob_add_le (A B : Mat k) : frob (A + B) ≤ frob A + frob B := by
  simp only [frob_eq, matVec_add]; exact norm_add_le _ _
theorem frob_sub_le (A B : Mat k) : frob (A - B) ≤ frob A + frob B := by
  simp only [frob_eq, matVec_sub]; exact norm_sub_le _ _
theorem frob_smul (c : ℝ) (A : Mat k) : frob (c • A) = |c| * frob A := by
  simp only [frob_eq, matVec_smul, norm_smul, Real.norm_eq_abs]
theorem frob_sub_comm (A B : Mat k) : frob (A - B) = frob (B - A) := by
  simp only [frob_eq, matVec_sub, norm_sub_rev]
@[simp] theorem frob_zero : frob (0 : Mat k) = 0 := by simp [frob]
theorem abs_entry_le (A : Mat k) (i j : Fin k) : |A i j| ≤ frob A := by
  rw [frob_eq]; exact PiLp.norm_apply_le (matVec A) (i, j)
theorem frob_eq_zero {A : Mat k} (h : frob A = 0) : A = 0 := by
  ext i j
  have := abs_entry_le A i j
  rw [h] at this
  simpa using this

theorem dotM_continuous : Continuous fun z : Mat k × Mat k => dotM z.1 z.2 := by
  unfold dotM; fun_prop
theorem dotM_left_continuous (B : Mat k) : Continuous fun A : Mat k => dotM A B := by
  unfold dotM; fun_prop
theorem frob_continuous : Continuous (frob (k := k)) := by
  have : (frob : Mat k → ℝ) = fun A => ‖matVec A‖ := funext frob_eq
  rw [this]; exact matVec_continuous.norm

/-- The quadratic form. -/
theorem dotM_outer (A : Mat k) (v : Vec k) :
    dotM A (outer v v) = v.ofLp ⬝ᵥ (A.mulVec v.ofLp) := by
  simp only [dotM, outer, Matrix.of_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem outer_posSemidef (v : Vec k) : (outer v v).PosSemidef := by
  have h := Matrix.posSemidef_vecMulVec_self_star (R := ℝ) v.ofLp
  have he : outer v v = Matrix.vecMulVec v.ofLp (star v.ofLp) := by
    ext i j; simp [outer, Matrix.vecMulVec_apply]
  rwa [he]

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem psd_factor {A : Mat k} (h : A.PosSemidef) : ∃ C : Mat k, A = C.conjTranspose * C := by
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  exact ⟨C, by rw [hC, Matrix.star_eq_conjTranspose]⟩

theorem psd_symm {A : Mat k} (h : A.PosSemidef) : A.IsSymm := by
  have := h.isHermitian
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this

/-- Test of positivity with rank-one matrices. -/
theorem psd_iff {A : Mat k} :
    A.PosSemidef ↔ A.IsSymm ∧ ∀ v : Vec k, 0 ≤ dotM A (outer v v) := by
  constructor
  · intro h
    refine ⟨psd_symm h, fun v => ?_⟩
    rw [dotM_outer]
    simpa using h.dotProduct_mulVec_nonneg v.ofLp
  · rintro ⟨h1, h2⟩
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    · have := h2 (WithLp.toLp 2 x)
      rw [dotM_outer] at this
      simpa using this

theorem dotM_eq_trace (A B : Mat k) : dotM A B = (Matrix.transpose A * B).trace := by
  simp only [dotM, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

/-- The Frobenius pairing of two positive semidefinite matrices is nonnegative. -/
theorem dotM_nonneg {A B : Mat k} (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ dotM A B := by
  obtain ⟨C, rfl⟩ := psd_factor hB
  rw [dotM_eq_trace, show Matrix.transpose A = A from psd_symm hA,
    ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact (hA.mul_mul_conjTranspose_same C).trace_nonneg

theorem trace_eq_dotM (A : Mat k) : A.trace = dotM A 1 := by
  simp [dotM, Matrix.trace, Matrix.one_apply]

theorem trace_mono {A B : Mat k} (h : (B - A).PosSemidef) : A.trace ≤ B.trace := by
  have := h.trace_nonneg
  rw [Matrix.trace_sub] at this
  linarith

/-- A positive semidefinite matrix is at most its trace times the identity. -/
theorem trace_sub_psd {A : Mat k} (hA : A.PosSemidef) :
    (A.trace • (1 : Mat k) - A).PosSemidef := by
  rw [psd_iff]
  refine ⟨?_, fun v => ?_⟩
  · have := psd_symm hA
    simp only [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one] at this ⊢
    rw [this]
  · obtain ⟨C, rfl⟩ := psd_factor hA
    rw [dotM_outer, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, sub_nonneg, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose]
    simp only [star_trivial]
    -- Cauchy-Schwarz in each row of `C`
    have hrow : ∀ i, (C.mulVec v.ofLp i) ^ 2 ≤ (∑ j, C i j ^ 2) * ∑ j, v.ofLp j ^ 2 := fun i => by
      simpa [Matrix.mulVec, dotProduct] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (C i) v.ofLp
    have htr : (C.conjTranspose * C).trace = ∑ i, ∑ j, C i j ^ 2 := by
      rw [Matrix.trace_mul_comm]
      simp [Matrix.trace, Matrix.mul_apply, sq]
    rw [htr]
    calc C.mulVec v.ofLp ⬝ᵥ C.mulVec v.ofLp = ∑ i, (C.mulVec v.ofLp i) ^ 2 := by
          simp [dotProduct, sq]
      _ ≤ ∑ i, (∑ j, C i j ^ 2) * ∑ j, v.ofLp j ^ 2 := Finset.sum_le_sum fun i _ => hrow i
      _ = _ := by rw [← Finset.sum_mul]; simp [dotProduct, sq]

/-- For a positive semidefinite matrix the norm is at most the trace. -/
theorem frob_le_trace {A : Mat k} (hA : A.PosSemidef) : frob A ≤ A.trace := by
  have h0 := hA.trace_nonneg
  have h2 := dotM_nonneg (trace_sub_psd hA) hA
  rw [dotM_sub_left, dotM_smul_left, dotM_comm 1 A, ← trace_eq_dotM, ← frob_sq] at h2
  have h3 : frob A ^ 2 ≤ A.trace ^ 2 := by nlinarith
  exact (sq_le_sq₀ (frob_nonneg A) h0).mp h3

/-- A bound in the Loewner order bounds the norm. -/
theorem frob_le_of_box {A D : Mat k} (hA : A.PosSemidef) (hD : (D - A).PosSemidef) :
    frob A ≤ D.trace := (frob_le_trace hA).trans (trace_mono hD)

theorem psd_isClosed : IsClosed {A : Mat k | A.PosSemidef} := Matrix.posSemidef_is_closed

/-- The entries of a symmetric matrix from the quadratic form. -/
theorem entry_polar {A : Mat k} (hA : A.IsSymm) (i j : Fin k) :
    A i j = (dotM A (outer (EuclideanSpace.single i 1 + EuclideanSpace.single j 1)
        (EuclideanSpace.single i 1 + EuclideanSpace.single j 1))
      - dotM A (outer (EuclideanSpace.single i 1) (EuclideanSpace.single i 1))
      - dotM A (outer (EuclideanSpace.single j 1) (EuclideanSpace.single j 1))) / 2 := by
  have h := hA.apply i j
  simp only [dotM_outer, WithLp.ofLp_add, Matrix.mulVec_add, dotProduct_add, add_dotProduct,
    PiLp.ofLp_single, Matrix.mulVec_single_one, single_one_dotProduct, Matrix.col_apply]
  linarith

end SpinGlass
