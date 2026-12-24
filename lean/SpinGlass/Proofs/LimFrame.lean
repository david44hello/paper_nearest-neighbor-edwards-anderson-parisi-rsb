-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimDefs

/-! Vectors with a given Gram matrix as a measurable function of the matrix. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Cav

private def col (R : Matrices) : ℕ → ℕ → ℕ → ℝ
  | 0 => fun _ _ => 0
  | n + 1 => fun i j => if j = n then
      (R i n - ∑ k ∈ Finset.range n, col R n i k * col R n n k) /
        √(R n n - ∑ k ∈ Finset.range n, col R n n k ^ 2) else col R n i j

private theorem col_meas (n i j : ℕ) : Measurable (fun R : Matrices => col R n i j) := by
  induction n generalizing i j with
  | zero => exact measurable_const
  | succ n ih =>
    have he : ∀ a b : ℕ, Measurable (fun R : Matrices => R a b) := fun a b =>
      (measurable_pi_apply b).comp (measurable_pi_apply a)
    simp only [col]
    by_cases hj : j = n
    · simp only [hj, if_true]
      refine Measurable.div ((he _ _).sub ?_) (((he _ _).sub ?_).sqrt)
      · exact Finset.measurable_sum _ fun k _ => (ih i k).mul (ih n k)
      · exact Finset.measurable_sum _ fun k _ => (ih n k).pow_const 2
    · simp only [hj, if_false]
      exact ih i j

private abbrev gw (h : ℕ → Hil) (n : ℕ) : Hil := InnerProductSpace.gramSchmidt ℝ h n
private abbrev ge (h : ℕ → Hil) (n : ℕ) : Hil := InnerProductSpace.gramSchmidtNormed ℝ h n

private theorem ge_eq (h : ℕ → Hil) (n : ℕ) : ge h n = ‖gw h n‖⁻¹ • gw h n := rfl

private theorem ge_inner (h : ℕ → Hil) (n : ℕ) (x : Hil) :
    inner ℝ (ge h n) x = ‖gw h n‖⁻¹ * inner ℝ (gw h n) x := by
  rw [ge_eq, real_inner_smul_left]

private theorem gw_orth (h : ℕ → Hil) {k n : ℕ} (hkn : k ≠ n) :
    inner ℝ (ge h k) (gw h n) = 0 := by
  rw [ge_inner, InnerProductSpace.gramSchmidt_orthogonal ℝ h hkn, mul_zero]

private theorem expand (h : ℕ → Hil) (n : ℕ) :
    h n = gw h n + ∑ k ∈ Finset.range n, (inner ℝ (ge h k) (h n) : ℝ) • ge h k := by
  have key := InnerProductSpace.gramSchmidt_def'' ℝ h n
  rw [Nat.Iio_eq_range] at key
  refine key.trans ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ge_inner, ge_eq, smul_smul]
  congr 1
  simp only [RCLike.ofReal_real_eq_id, id]
  rw [div_eq_mul_inv, ← inv_pow]
  ring

private theorem gw_inner (h : ℕ → Hil) (n : ℕ) (x : Hil) :
    inner ℝ (gw h n) x = inner ℝ (h n) x -
      ∑ k ∈ Finset.range n, inner ℝ (ge h k) (h n) * inner ℝ (ge h k) x := by
  have key := congrArg (fun z => (inner ℝ z x : ℝ)) (expand h n)
  simp only [inner_add_left, sum_inner, real_inner_smul_left] at key
  linarith

private theorem gw_sq (h : ℕ → Hil) (n : ℕ) : ‖gw h n‖ ^ 2 = inner ℝ (gw h n) (h n) := by
  have key := congrArg (fun z => (inner ℝ (gw h n) z : ℝ)) (expand h n)
  simp only [inner_add_right, inner_sum, real_inner_smul_right] at key
  rw [key, real_inner_self_eq_norm_sq, Finset.sum_eq_zero, add_zero]
  intro k hk
  rw [real_inner_comm (ge h k) (gw h n), gw_orth h (Finset.mem_range.1 hk).ne, mul_zero]

private theorem coef (h : ℕ → Hil) (n i : ℕ) :
    inner ℝ (ge h n) (h i) = (gram h i n -
      ∑ k ∈ Finset.range n, inner ℝ (ge h k) (h i) * inner ℝ (ge h k) (h n)) /
      √(gram h n n - ∑ k ∈ Finset.range n, inner ℝ (ge h k) (h n) ^ 2) := by
  have h1 : gram h n n - ∑ k ∈ Finset.range n, inner ℝ (ge h k) (h n) ^ 2 = ‖gw h n‖ ^ 2 := by
    rw [gw_sq, gw_inner]
    simp only [gram, sq]
  rw [h1, Real.sqrt_sq (norm_nonneg _), ge_inner, gw_inner, div_eq_inv_mul]
  congr 2
  · simp only [gram]
    exact real_inner_comm _ _
  · exact Finset.sum_congr rfl fun k _ => mul_comm _ _

private theorem col_eq (h : ℕ → Hil) (n i j : ℕ) (hj : j < n) :
    col (gram h) n i j = inner ℝ (ge h j) (h i) := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    simp only [col]
    by_cases hjn : j = n
    · subst hjn
      rw [if_pos rfl, coef h j i]
      congr 2
      · exact Finset.sum_congr rfl fun k hk => by
          rw [ih i k (Finset.mem_range.1 hk), ih j k (Finset.mem_range.1 hk)]
      · congr 1
        exact Finset.sum_congr rfl fun k hk => by rw [ih j k (Finset.mem_range.1 hk)]
    · rw [if_neg hjn]
      exact ih i j (by omega)

private theorem expand_full (h : ℕ → Hil) (n : ℕ) :
    h n = ∑ k ∈ Finset.range (n + 1), (inner ℝ (ge h k) (h n) : ℝ) • ge h k := by
  rw [Finset.sum_range_succ, add_comm]
  refine (expand h n).trans ?_
  congr 1
  rw [ge_inner, ← gw_sq, ge_eq, smul_smul]
  by_cases h0 : ‖gw h n‖ = 0
  · rw [norm_eq_zero.1 h0, smul_zero]
  · rw [show ‖gw h n‖⁻¹ * ‖gw h n‖ ^ 2 * ‖gw h n‖⁻¹ = 1 by field_simp, one_smul]

private theorem late (h : ℕ → Hil) {i j : ℕ} (hij : i < j) : inner ℝ (ge h j) (h i) = 0 := by
  rw [ge_inner, InnerProductSpace.gramSchmidt_inv_triangular ℝ h hij, mul_zero]

private theorem bessel (h : ℕ → Hil) (x : Hil) (s : Finset ℕ) :
    ∑ j ∈ s, (inner ℝ (ge h j) x : ℝ) ^ 2 ≤ ‖x‖ ^ 2 := by
  classical
  have ho := InnerProductSpace.gramSchmidtNormed_orthonormal' (𝕜 := ℝ) h
  have key := ho.sum_inner_products_le (s := s.subtype (· ∈ {i | ge h i ≠ 0})) x
  refine le_trans (le_of_eq ?_) key
  rw [Finset.sum_subtype_eq_sum_filter
    (f := fun j => ‖(inner ℝ (InnerProductSpace.gramSchmidtNormed ℝ h j) x : ℝ)‖ ^ 2),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h0 : ge h j = 0
  · simp [h0]
  · rw [if_pos (show j ∈ {i | ge h i ≠ 0} from h0), Real.norm_eq_abs, sq_abs]

private theorem mem (h : ℕ → Hil) (x : Hil) :
    Memℓp (fun j => (inner ℝ (ge h j) x : ℝ)) 2 := by
  refine memℓp_gen' (C := ‖x‖ ^ 2) fun s => ?_
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simp only [h2, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  exact bessel h x s

private def fr (h : ℕ → Hil) : Hil →L[ℝ] Hil :=
  LinearMap.mkContinuous
    { toFun := fun x => (⟨_, mem h x⟩ : lp (fun _ : ℕ => ℝ) 2)
      map_add' := fun x y => by
        ext j
        exact inner_add_right _ _ _
      map_smul' := fun c x => by
        ext j
        simp [real_inner_smul_right] } 1 (fun x => by
      rw [one_mul]
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      refine lp.norm_le_of_forall_sum_le (by rw [h2]; norm_num) (norm_nonneg x) fun s => ?_
      simp only [h2, Real.rpow_two, Real.norm_eq_abs, sq_abs]
      exact bessel h x s)

private theorem fr_apply (h : ℕ → Hil) (x : Hil) (j : ℕ) :
    (fr h x : ℕ → ℝ) j = inner ℝ (ge h j) x := rfl

private theorem fr_inner (h : ℕ → Hil) (i : ℕ) (y : Hil) :
    inner ℝ (fr h (h i)) (fr h y) = inner ℝ (h i) y := by
  rw [lp.inner_eq_tsum, tsum_eq_sum (s := Finset.range (i + 1))]
  · conv_rhs => rw [expand_full h i]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [fr_apply, fr_apply, real_inner_smul_left]
    exact mul_comm _ _
  · intro j hj
    rw [fr_apply, late h (by simpa using hj), inner_zero_left]

private def vec (R : Matrices) (i : ℕ) : Hil :=
  ∑ j ∈ Finset.range (i + 1), col R (i + 1) i j • (lp.single 2 j (1 : ℝ) : lp (fun _ : ℕ => ℝ) 2)

private theorem vec_meas : Measurable vec := by
  refine measurable_pi_iff.2 fun i => ?_
  exact Finset.measurable_sum _ fun j _ => (col_meas (i + 1) i j).smul_const _

theorem exists_frame : ∃ V : Matrices → ℕ → Hil, Measurable V ∧ ∀ h : ℕ → Hil,
    ∃ T : Hil →L[ℝ] Hil, (∀ i, T (h i) = V (gram h) i) ∧
      ∀ x ∈ closure (Set.range h), ∀ y ∈ closure (Set.range h),
        inner ℝ (T x) (T y) = inner ℝ x y := by
  refine ⟨vec, vec_meas, fun h => ⟨fr h, fun i => ?_, fun x hx y _ => ?_⟩⟩
  · ext j
    rw [fr_apply, vec, lp.coeFn_sum, Finset.sum_apply]
    simp only [lp.coeFn_smul, Pi.smul_apply, lp.single_apply, smul_eq_mul, Pi.single_apply,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    by_cases hj : j ∈ Finset.range (i + 1)
    · rw [if_pos hj, col_eq h _ _ _ (Finset.mem_range.1 hj)]
    · rw [if_neg hj, late h (by simpa using hj)]
  · have hc : IsClosed {x : Hil | (inner ℝ (fr h x) (fr h y) : ℝ) = inner ℝ x y} :=
      isClosed_eq ((fr h).continuous.inner continuous_const) (continuous_id.inner continuous_const)
    refine closure_minimal ?_ hc hx
    rintro _ ⟨i, rfl⟩
    exact fr_inner h i y

end SpinGlass.Cav
