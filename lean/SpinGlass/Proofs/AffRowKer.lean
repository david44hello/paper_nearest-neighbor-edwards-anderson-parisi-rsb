-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.AffField
public import SpinGlass.Proofs.AffSkew

/-! The monomials of the local observables at one site are covariances of fields on the tree,
and the arrays of the observables are Gram arrays. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open OAI.SphericalPerceptron
namespace SpinGlass.Aff
variable (N : Network) (c : FiniteLevels) {k : ℕ} {v : Fin k → Site N → Vec 2}
  (hv : ∀ i x, v i x ∈ spinPairs) (x : Site N)

/-- Trace and skew part of the local overlap matrix. -/
def rawOf (v : Fin k → Site N → Vec 2) (x : Site N) (s s' : Joint c k) : ℝ × ℝ :=
  (rowOver N c v x s s' 0 0 + rowOver N c v x s s' 1 1,
    rowOver N c v x s s' 0 1 - rowOver N c v x s s' 1 0)

private lemma over_apply (i j : Fin k) (a b : Fin 2) :
    actM N (ovl N v i j) x a b = ∑ y, N.S x y * (v i y a * v j y b) := by
  simp [actM, ovl, outer, Matrix.sum_apply]

private lemma row_eq (s s' : Joint c k) (a b : Fin 2) : rowOver N c v x s s' a b =
    if (c.meet s.1 s'.1 : ℕ) = 0 then 0 else ∑ y, N.S x y * (v s.2 y a * v s'.2 y b) := by
  unfold rowOver
  split_ifs
  · rfl
  · exact over_apply N x s.2 s'.2 a b

private lemma wsum_abs {f : Site N → ℝ} {K : ℝ} (hf : ∀ y, |f y| ≤ K) :
    |∑ y, N.S x y * f y| ≤ K := by
  calc |∑ y, N.S x y * f y| ≤ ∑ y, |N.S x y * f y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, N.S x y * K := Finset.sum_le_sum fun y _ => by
        rw [abs_mul, abs_of_nonneg (N.nonneg x y)]
        exact mul_le_mul_of_nonneg_left (hf y) (N.nonneg x y)
    _ = K := by rw [← Finset.sum_mul, N.row, one_mul]

private lemma wsum_sq (f g : Site N → ℝ) :
    (∑ y, N.S x y * f y) ^ 2 + (∑ y, N.S x y * g y) ^ 2 ≤
      ∑ y, N.S x y * (f y ^ 2 + g y ^ 2) := by
  have h1 := Real.pow_arith_mean_le_arith_mean_pow_of_even Finset.univ (N.S x) f
    (fun y _ => N.nonneg x y) (N.row x) even_two
  have h2 := Real.pow_arith_mean_le_arith_mean_pow_of_even Finset.univ (N.S x) g
    (fun y _ => N.nonneg x y) (N.row x) even_two
  simp only [mul_add, Finset.sum_add_distrib]
  exact add_le_add h1 h2

include hv in
private lemma sq_one (i : Fin k) (y : Site N) (a : Fin 2) : v i y a ^ 2 = 1 := by
  rcases hv i y a with h | h <;> rw [h] <;> norm_num

include hv in
private lemma abs_one' (i : Fin k) (y : Site N) (a : Fin 2) : |v i y a| = 1 := by
  rcases hv i y a with h | h <;> rw [h] <;> norm_num

include hv in
private lemma entry_abs (s s' : Joint c k) (a b : Fin 2) : |rowOver N c v x s s' a b| ≤ 1 := by
  rw [row_eq]
  split_ifs
  · simp
  · refine wsum_abs N x fun y => ?_
    rw [abs_mul, abs_one' N hv, abs_one' N hv, one_mul]

include hv in
private lemma trace_skew (s s' : Joint c k) :
    (rowOver N c v x s s' 0 0 + rowOver N c v x s s' 1 1) ^ 2 +
      (rowOver N c v x s s' 0 1 - rowOver N c v x s s' 1 0) ^ 2 ≤ 4 := by
  simp only [row_eq]
  split_ifs
  · norm_num
  · rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    simp only [← mul_add, ← mul_sub]
    refine (wsum_sq N x _ _).trans ?_
    have : ∀ y, (v s.2 y 0 * v s'.2 y 0 + v s.2 y 1 * v s'.2 y 1) ^ 2 +
        (v s.2 y 0 * v s'.2 y 1 - v s.2 y 1 * v s'.2 y 0) ^ 2 = 4 := fun y => by
      have e : (v s.2 y 0 * v s'.2 y 0 + v s.2 y 1 * v s'.2 y 1) ^ 2 +
        (v s.2 y 0 * v s'.2 y 1 - v s.2 y 1 * v s'.2 y 0) ^ 2 =
          (v s.2 y 0 ^ 2 + v s.2 y 1 ^ 2) * (v s'.2 y 0 ^ 2 + v s'.2 y 1 ^ 2) := by ring
      rw [e, sq_one N hv, sq_one N hv, sq_one N hv, sq_one N hv]
      norm_num
    simp only [this]
    rw [← Finset.sum_mul, N.row, one_mul]

private lemma depth_mem (s s' : Joint c k) (hc : 1 ≤ c.r) :
    0 ≤ ((c.meet s.1 s'.1 : ℕ) : ℝ) / c.r ∧ ((c.meet s.1 s'.1 : ℕ) : ℝ) / c.r ≤ 1 := by
  have hr : (0 : ℝ) < c.r := by exact_mod_cast hc
  refine ⟨by positivity, (div_le_one hr).mpr ?_⟩
  exact_mod_cast Nat.lt_succ_iff.mp (c.meet s.1 s'.1).2

theorem pairOf_three (s s' : Joint c k) : pairOf N c v x 3 s s' = skewPair (rawOf N c v x s s') := by
  simp [pairOf, rawOf, skewPair]

include hv in
theorem pairOf_abs_le (hc : 1 ≤ c.r) (g : Fin 4) (s s' : Joint c k) :
    |(pairOf N c v x g s s').1| ≤ 1 ∧ |(pairOf N c v x g s s').2| ≤ 1 := by
  have hd := depth_mem c s s' hc
  have hd' : |((c.meet s.1 s'.1 : ℕ) : ℝ) / c.r| ≤ 1 := abs_le.mpr ⟨by linarith [hd.1], hd.2⟩
  have e := fun a b => abs_le.mp (entry_abs N c hv x s s' a b)
  have ht := trace_skew N c hv x s s'
  by_cases h0 : g = 0
  · simp only [pairOf, h0, ↓reduceIte]
    exact ⟨entry_abs N c hv x s s' 0 0, hd'⟩
  by_cases h1 : g = 1
  · simp only [pairOf, h1, one_ne_zero, ↓reduceIte]
    exact ⟨entry_abs N c hv x s s' 1 1, hd'⟩
  by_cases h2 : g = 2
  · simp only [pairOf, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]
    refine ⟨?_, hd'⟩
    rw [abs_le]
    constructor <;> linarith [(e 0 0).1, (e 0 0).2, (e 0 1).1, (e 0 1).2, (e 1 0).1, (e 1 0).2,
      (e 1 1).1, (e 1 1).2]
  · simp only [pairOf, h0, h1, h2, ↓reduceIte]
    constructor
    · rw [abs_le]
      constructor <;> linarith [(e 0 0).1, (e 0 0).2, (e 1 1).1, (e 1 1).2]
    · rw [abs_of_nonneg (by positivity)]
      linarith

include hv in
theorem rawOf_abs_le (s s' : Joint c k) :
    |(rawOf N c v x s s').1| ≤ 2 ∧ |(rawOf N c v x s s').2| ≤ 2 := by
  have e := fun a b => abs_le.mp (entry_abs N c hv x s s' a b)
  simp only [rawOf]
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith [(e 0 0).1, (e 0 0).2, (e 0 1).1, (e 0 1).2, (e 1 0).1, (e 1 0).2,
      (e 1 1).1, (e 1 1).2]

theorem rawOf_swap (s s' : Joint c k) :
    (rawOf N c v x s' s).1 = (rawOf N c v x s s').1 ∧
      (rawOf N c v x s' s).2 = -(rawOf N c v x s s').2 := by
  have h : ∀ a b, rowOver N c v x s' s a b = rowOver N c v x s s' b a := fun a b => by
    rw [row_eq, row_eq, meet_comm c s'.1 s.1]
    simp only [mul_comm (v s'.2 _ a)]
  exact ⟨by simp only [rawOf, h], by simp only [rawOf, h]; ring⟩

private lemma gram_psd {ι : Type} (t : Finset ι) (w : ι → ℝ) (hw : ∀ y, 0 ≤ w y)
    (f : ι → Fin k → ℝ) :
    (Matrix.of fun i j => ∑ y ∈ t, w y * (f y i * f y j) : Mat k).PosSemidef := by
  have h := Matrix.posSemidef_sum t (x := fun y => w y • Matrix.vecMulVec (f y) (star (f y)))
    fun y _ => (Matrix.posSemidef_vecMulVec_self_star (f y)).smul (hw y)
  convert! h using 1
  ext i j
  simp [Matrix.sum_apply, Matrix.vecMulVec_apply]

private lemma pow_psd {M : Mat k} (hM : M.PosSemidef) (p : ℕ) :
    (Matrix.of fun i j => M i j ^ p : Mat k).PosSemidef := by
  induction p with
  | zero =>
    have h := Matrix.posSemidef_vecMulVec_self_star (R := ℝ) (fun _ : Fin k => (1 : ℝ))
    convert! h using 1
    ext i j
    simp [Matrix.vecMulVec_apply]
  | succ p ih =>
    have h := ih.hadamard hM
    have e : (Matrix.of fun i j => M i j ^ (p + 1) : Mat k) =
        Matrix.hadamard (Matrix.of fun i j => M i j ^ p) M := by
      ext i j
      simp only [Matrix.hadamard_apply, Matrix.of_apply, pow_succ]
    rw [e]
    exact h

/-- A kernel times an increasing function of the depth is a covariance on the tree. -/
private lemma kernel_build {κ : Mat k} (hκ : κ.PosSemidef) (h1 : ∀ i, κ i i ≤ 1) {φ : ℕ → ℝ}
    (hφ : Monotone φ) (h0 : φ 0 = 0) (hr : φ c.r = 1) :
    ∃ δ : ℕ → Mat k, (∀ m, (δ m).PosSemidef) ∧ (∀ i, tot δ c.r i i ≤ 1) ∧
      ∀ s s', treeCov c δ s s' = φ (c.meet s.1 s'.1) * κ s.2 s'.2 := by
  have ht : ∀ j i i', tot (fun m => (φ (m + 1) - φ m) • κ) j i i' = φ j * κ i i' := by
    intro j i i'
    rw [tot, ← Finset.sum_smul, Finset.sum_range_sub, h0, sub_zero]
    rfl
  refine ⟨fun m => (φ (m + 1) - φ m) • κ, fun m => hκ.smul (sub_nonneg.mpr (hφ m.le_succ)),
    fun i => ?_, fun s s' => ht _ _ _⟩
  rw [ht, hr, one_mul]
  exact h1 i

private lemma level_mono (r q : ℕ) :
    Monotone fun j : ℕ => if j = 0 then (0 : ℝ) else ((j : ℝ) / r) ^ q := by
  intro a b hab
  by_cases ha : a = 0
  · simp only [ha, ↓reduceIte]
    split_ifs
    · exact le_rfl
    · positivity
  · have hb : b ≠ 0 := by omega
    simp only [ha, hb, ↓reduceIte]
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    gcongr

private lemma mono_zero {p q : ℕ} (hpq : 1 ≤ p + q) : mono p q (0, 0) = 0 := by
  rcases Nat.eq_zero_or_pos p with h | h
  · have : q ≠ 0 := by omega
    simp [mono, this]
  · simp [mono, h.ne']

/-- The case of one quadratic form with the depth. -/
private lemma kernel_form (hc : 1 ≤ c.r) (f : Site N → Fin k → ℝ) (hf : ∀ y i, f y i ^ 2 ≤ 1)
    {p q : ℕ} (hpq : 1 ≤ p + q) :
    ∃ δ : ℕ → Mat k, (∀ m, (δ m).PosSemidef) ∧ (∀ i, tot δ c.r i i ≤ 1) ∧
      ∀ s s', treeCov c δ s s' = mono p q
        (if (c.meet s.1 s'.1 : ℕ) = 0 then 0 else ∑ y, N.S x y * (f y s.2 * f y s'.2),
          ((c.meet s.1 s'.1 : ℕ) : ℝ) / c.r) := by
  have hr : (c.r : ℝ) ≠ 0 := by
    have : c.r ≠ 0 := by omega
    exact_mod_cast this
  have hd : ∀ i, 0 ≤ ∑ y, N.S x y * (f y i * f y i) ∧ ∑ y, N.S x y * (f y i * f y i) ≤ 1 := by
    intro i
    have h1 := abs_le.mp (wsum_abs N x (f := fun y => f y i * f y i) (K := 1) fun y => by
      rw [abs_of_nonneg (mul_self_nonneg _), ← sq]
      exact hf y i)
    exact ⟨Finset.sum_nonneg fun y _ => mul_nonneg (N.nonneg x y) (mul_self_nonneg _), h1.2⟩
  obtain ⟨δ, h1, h2, h3⟩ := kernel_build c
    (pow_psd (gram_psd Finset.univ (N.S x) (N.nonneg x) f) p)
    (fun i => by
      simp only [Matrix.of_apply]
      exact pow_le_one₀ (hd i).1 (hd i).2) (level_mono c.r q) (by simp)
    (by
      have : c.r ≠ 0 := by omega
      simp [this, hr])
  refine ⟨δ, h1, h2, fun s s' => ?_⟩
  rw [h3]
  by_cases h0 : (c.meet s.1 s'.1 : ℕ) = 0
  · simp only [h0, ↓reduceIte, Nat.cast_zero, zero_div, mono_zero hpq, zero_mul]
  · simp only [h0, ↓reduceIte, mono, Matrix.of_apply]
    ring

/-- The case of the trace and the squared modulus. -/
private lemma kernel_trace (hv : ∀ i x, v i x ∈ spinPairs) (hc : 1 ≤ c.r) {p q : ℕ}
    (hpq : 1 ≤ p + q) :
    ∃ δ : ℕ → Mat k, (∀ m, (δ m).PosSemidef) ∧ (∀ i, tot δ c.r i i ≤ 1) ∧
      ∀ s s', treeCov c δ s s' = mono p q (pairOf N c v x 3 s s') := by
  let C : Mat k := Matrix.of fun i j => ∑ y, N.S x y / 2 * (v i y 0 * v j y 0) +
    ∑ y, N.S x y / 2 * (v i y 1 * v j y 1)
  let M : Mat k := Matrix.of fun i j =>
    ∑ z : Site N × Site N, N.S x z.1 * N.S x z.2 / 4 *
      ((v i z.1 0 * v i z.2 0 + v i z.1 1 * v i z.2 1) *
        (v j z.1 0 * v j z.2 0 + v j z.1 1 * v j z.2 1)) +
    ∑ z : Site N × Site N, N.S x z.1 * N.S x z.2 / 4 *
      ((v i z.1 0 * v i z.2 1 - v i z.1 1 * v i z.2 0) *
        (v j z.1 0 * v j z.2 1 - v j z.1 1 * v j z.2 0))
  have hC : C.PosSemidef :=
    (gram_psd Finset.univ (fun y => N.S x y / 2) (fun y => div_nonneg (N.nonneg x y) zero_le_two)
      fun y i => v i y 0).add
    (gram_psd Finset.univ (fun y => N.S x y / 2) (fun y => div_nonneg (N.nonneg x y) zero_le_two)
      fun y i => v i y 1)
  have hw : ∀ z : Site N × Site N, 0 ≤ N.S x z.1 * N.S x z.2 / 4 := fun z =>
    div_nonneg (mul_nonneg (N.nonneg _ _) (N.nonneg _ _)) (by norm_num)
  have hM : M.PosSemidef :=
    (gram_psd Finset.univ (fun z : Site N × Site N => N.S x z.1 * N.S x z.2 / 4) hw
      fun z i => v i z.1 0 * v i z.2 0 + v i z.1 1 * v i z.2 1).add
    (gram_psd Finset.univ (fun z : Site N × Site N => N.S x z.1 * N.S x z.2 / 4) hw
      fun z i => v i z.1 0 * v i z.2 1 - v i z.1 1 * v i z.2 0)
  let A : Fin k → Fin k → Fin 2 → Fin 2 → ℝ := fun i j a b => ∑ y, N.S x y * (v i y a * v j y b)
  have hCe : ∀ i j, C i j = (A i j 0 0 + A i j 1 1) / 2 := by
    intro i j
    simp only [C, A, Matrix.of_apply, ← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hMe : ∀ i j, M i j = ((A i j 0 0 + A i j 1 1) ^ 2 + (A i j 0 1 - A i j 1 0) ^ 2) / 4 := by
    intro i j
    have h1 : ∀ f : Site N → ℝ, (∑ y, N.S x y * f y) ^ 2 =
        ∑ z : Site N × Site N, N.S x z.1 * N.S x z.2 * (f z.1 * f z.2) := fun f => by
      rw [sq, Finset.sum_mul_sum, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
    have e1 : A i j 0 0 + A i j 1 1 =
        ∑ y, N.S x y * (v i y 0 * v j y 0 + v i y 1 * v j y 1) := by
      simp only [A, mul_add, Finset.sum_add_distrib]
    have e2 : A i j 0 1 - A i j 1 0 =
        ∑ y, N.S x y * (v i y 0 * v j y 1 - v i y 1 * v j y 0) := by
      simp only [A, mul_sub, Finset.sum_sub_distrib]
    rw [e1, e2, h1, h1]
    simp only [M, Matrix.of_apply]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun z _ => by ring
  have hAd : ∀ i a, A i i a a = 1 := fun i a => by
    simp only [A, ← sq, sq_one N hv, mul_one]
    exact N.row x
  have hAs : ∀ i, A i i 0 1 = A i i 1 0 := fun i => by
    simp only [A, mul_comm (v i _ 0)]
  have hr : c.r ≠ 0 := by omega
  obtain ⟨δ, h1, h2, h3⟩ := kernel_build c ((pow_psd hC p).hadamard (pow_psd hM q))
    (fun i => by
      simp only [Matrix.hadamard_apply, Matrix.of_apply]
      rw [hCe, hMe, hAd, hAd, hAs]
      norm_num) (level_mono 1 0) (by simp) (by simp [hr])
  refine ⟨δ, h1, h2, fun s s' => ?_⟩
  rw [h3]
  by_cases h0 : (c.meet s.1 s'.1 : ℕ) = 0
  · have hz : pairOf N c v x 3 s s' = (0, 0) := by
      rw [pairOf_three]
      simp [rawOf, skewPair, row_eq, h0]
    rw [hz, mono_zero hpq]
    simp [h0]
  · rw [pairOf_three]
    simp only [h0, ↓reduceIte, pow_zero, one_mul, Matrix.hadamard_apply, Matrix.of_apply, hCe, hMe,
      mono, skewPair, rawOf, row_eq, A]

include hv in
/-- Each monomial is the covariance of a field on the tree. -/
theorem row_kernel (hc : 1 ≤ c.r) (g : Fin 4) {p q : ℕ} (hpq : 1 ≤ p + q) :
    ∃ δ : ℕ → Mat k, (∀ m, (δ m).PosSemidef) ∧ (∀ i, tot δ c.r i i ≤ 1) ∧
      ∀ s s', treeCov c δ s s' = mono p q (pairOf N c v x g s s') := by
  have hf : ∀ (a : Fin 2) (y : Site N) (i : Fin k), v i y a ^ 2 ≤ 1 := fun a y i =>
    (sq_one N hv i y a).le
  by_cases h0 : g = 0
  · obtain ⟨δ, h1, h2, h3⟩ := kernel_form N c x hc (fun y i => v i y 0) (hf 0) hpq
    refine ⟨δ, h1, h2, fun s s' => ?_⟩
    rw [h3]
    simp only [pairOf, h0, ↓reduceIte, row_eq]
  by_cases h1 : g = 1
  · obtain ⟨δ, h1', h2, h3⟩ := kernel_form N c x hc (fun y i => v i y 1) (hf 1) hpq
    refine ⟨δ, h1', h2, fun s s' => ?_⟩
    rw [h3]
    simp only [pairOf, h1, one_ne_zero, ↓reduceIte, row_eq]
  by_cases h2 : g = 2
  · obtain ⟨δ, h1', h2', h3⟩ := kernel_form N c x hc (fun y i => (v i y 0 + v i y 1) / 2)
      (fun y i => by
        rcases hv i y 0 with h | h <;> rcases hv i y 1 with h' | h' <;> rw [h, h'] <;> norm_num) hpq
    refine ⟨δ, h1', h2', fun s s' => ?_⟩
    rw [h3]
    simp only [pairOf, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, row_eq]
    split_ifs
    · norm_num
    · congr 2
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        Finset.sum_div]
      exact Finset.sum_congr rfl fun y _ => by ring
  · have h3 : g = 3 := by omega
    rw [h3]
    exact kernel_trace N c x hv hc hpq

private lemma tree_psd {δ : ℕ → Mat k} (hδ : ∀ m, (δ m).PosSemidef) (s : ℕ → Joint c k) (n : ℕ) :
    Matrix.PosSemidef (Matrix.of fun a b : Fin n => treeCov c δ (s a) (s b)) := by
  classical
  have hg := field_gauss c hδ
  let t : Finset (Joint c k) := Finset.univ.image fun a : Fin n => s a
  have ht : Matrix.PosSemidef (Matrix.of fun a b : t => treeCov c δ (a : Joint c k) b) := by
    refine .of_dotProduct_mulVec_nonneg ?_ fun y => ?_
    · ext a b
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
      exact hg.symm _ _
    · let e : Joint c k → ℝ := fun σ => if h : σ ∈ t then y ⟨σ, h⟩ else 0
      have h1 := hg.psd t e
      rw [← Finset.sum_coe_sort t] at h1
      simp only [← Finset.sum_coe_sort t] at h1
      have he : ∀ a : t, e a = y a := fun a => by simp [e]
      simp only [he] at h1
      convert! h1 using 1
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Pi.star_apply,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  exact ht.submatrix fun a : Fin n => (⟨s a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩ : t)

include hv in
theorem row_psd (hc : 1 ≤ c.r) {g : Fin 4} (hg : g ≠ 3) (s : ℕ → Joint c k) (n : ℕ) :
    Matrix.PosSemidef (overlapBlock id n
        (scalarArray Prod.fst fun a b => pairOf N c v x g (s a) (s b))) ∧
      Matrix.PosSemidef (overlapBlock id n
        (scalarArray Prod.snd fun a b => pairOf N c v x g (s a) (s b))) := by
  constructor
  · obtain ⟨δ, h1, -, h3⟩ := row_kernel N c hv x hc g (p := 1) (q := 0) (by norm_num)
    have e : (overlapBlock id n (scalarArray Prod.fst fun a b => pairOf N c v x g (s a) (s b)) :
        Matrix (Fin n) (Fin n) ℝ) = Matrix.of fun a b : Fin n => treeCov c δ (s a) (s b) := by
      ext a b
      simp [overlapBlock, scalarArray, h3, mono]
    rw [e]
    exact tree_psd c h1 s n
  · obtain ⟨δ, h1, -, h3⟩ := row_kernel N c hv x hc g (p := 0) (q := 1) (by norm_num)
    have e : (overlapBlock id n (scalarArray Prod.snd fun a b => pairOf N c v x g (s a) (s b)) :
        Matrix (Fin n) (Fin n) ℝ) = Matrix.of fun a b : Fin n => treeCov c δ (s a) (s b) := by
      ext a b
      simp [overlapBlock, scalarArray, h3, mono]
    rw [e]
    exact tree_psd c h1 s n

private lemma class_sum {ι : Type} [Fintype ι] (f : ι → ℕ) (U : ι → ℝ) :
    0 ≤ ∑ a, ∑ b, if f a = f b then U a * U b else 0 := by
  have h : ∀ a b, (if f a = f b then U a * U b else 0) =
      ∑ l ∈ Finset.univ.image f, (if f a = l then U a else 0) * (if f b = l then U b else 0) := by
    intro a b
    rw [Finset.sum_eq_single_of_mem (f a) (Finset.mem_image_of_mem _ (Finset.mem_univ a))
      fun l _ hl => by simp [hl.symm]]
    by_cases hab : f a = f b
    · simp [hab]
    · have hba : ¬ f b = f a := fun h => hab h.symm
      simp [hab, hba]
  simp only [h]
  have h2 : ∑ a, ∑ b, ∑ l ∈ Finset.univ.image f,
      (if f a = l then U a else 0) * (if f b = l then U b else 0) =
      ∑ l ∈ Finset.univ.image f, (∑ a, if f a = l then U a else 0) ^ 2 := by
    simp only [sq, Finset.sum_mul_sum]
    exact (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm
  rw [h2]
  exact Finset.sum_nonneg fun l _ => sq_nonneg _

private lemma meet_first (hc : 1 ≤ c.r) (α γ : c.Leaf) :
    (c.meet α γ : ℕ) = 0 ↔ ¬ α ⟨0, hc⟩ = γ ⟨0, hc⟩ := by
  have h0 : (c.meet α γ : ℕ) =
      Nat.findGreatest (fun j => ∀ l : Fin c.r, l.val < j → α l = γ l) c.r := rfl
  rw [h0, Nat.findGreatest_eq_zero_iff]
  constructor
  · intro h h1
    refine h (n := 1) one_pos hc fun l hl => ?_
    have : l = ⟨0, hc⟩ := Fin.ext (by simpa using hl)
    rw [this]
    exact h1
  · intro h n hn _ h1
    exact h (h1 ⟨0, hc⟩ hn)

theorem raw_psd (hc : 1 ≤ c.r) (s : ℕ → Joint c k) (n : ℕ) (y z : Fin n → ℝ) :
    0 ≤ ∑ a : Fin n, ∑ b : Fin n,
      ((rawOf N c v x (s a) (s b)).1 * (y a * y b + z a * z b) +
        (rawOf N c v x (s a) (s b)).2 * (y a * z b - z a * y b)) := by
  let f : Fin n → ℕ := fun a => (s a).1 ⟨0, hc⟩
  let U : Site N → Fin n → ℝ := fun w a => y a * v (s a).2 w 0 + z a * v (s a).2 w 1
  let W : Site N → Fin n → ℝ := fun w a => -z a * v (s a).2 w 0 + y a * v (s a).2 w 1
  have h1 : ∀ a b : Fin n, (rawOf N c v x (s a) (s b)).1 * (y a * y b + z a * z b) +
      (rawOf N c v x (s a) (s b)).2 * (y a * z b - z a * y b) =
      ∑ w, N.S x w * ((if f a = f b then U w a * U w b else 0) +
        (if f a = f b then W w a * W w b else 0)) := by
    intro a b
    simp only [rawOf, row_eq]
    by_cases h : f a = f b
    · have h0 : ¬ (c.meet (s a).1 (s b).1 : ℕ) = 0 := fun h' => (meet_first c hc _ _).mp h' h
      simp only [h0, h, ↓reduceIte, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
        Finset.sum_mul, U, W]
      exact Finset.sum_congr rfl fun w _ => by ring
    · have h0 : (c.meet (s a).1 (s b).1 : ℕ) = 0 := (meet_first c hc _ _).mpr h
      simp [h0, h]
  simp only [h1]
  have h2 : ∑ a : Fin n, ∑ b : Fin n, ∑ w, N.S x w * ((if f a = f b then U w a * U w b else 0) +
        (if f a = f b then W w a * W w b else 0)) =
      ∑ w, N.S x w * ((∑ a, ∑ b, if f a = f b then U w a * U w b else 0) +
        ∑ a, ∑ b, if f a = f b then W w a * W w b else 0) := by
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    exact (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm
  rw [h2]
  exact Finset.sum_nonneg fun w _ => mul_nonneg (N.nonneg _ _)
    (add_nonneg (class_sum f (U w)) (class_sum f (W w)))

end SpinGlass.Aff
