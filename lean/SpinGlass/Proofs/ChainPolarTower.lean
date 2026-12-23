-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.ChainPolarKernel

/-! Positivity by conditional increments for an abstract tower of projections
on a commutative algebra. No measure theory enters here. -/
@[expose] public section
noncomputable section
open Finset
namespace SpinGlass

/-- Nested conditional expectations `P i` on an algebra `R` of random variables,
with the score `p` and the solution `B` of `B_i + P_i ∑ c_l B_l = Cov_i p`. -/
structure PolarTower (R ι : Type) [CommRing R] [Algebra ℝ R] [Fintype ι] extends PolarMasses where
  P : ℕ → R →ₗ[ℝ] R
  E : R →ₗ[ℝ] ℝ
  tower : ∀ i j x, P i (P j x) = P (min i j) x
  pull : ∀ i x y, P i (P i x * y) = P i x * P i y
  E_P : ∀ i x, E (P i x) = E x
  P_top : ∀ x, P L x = x
  square : ∀ i < L, ∀ f g : ι ⊕ ι → R,
    0 ≤ E (∑ r, ∑ r', P i (f r * f r') * P i (g r * g r'))
  lev : ι → ℕ
  p : ι → R
  B : ℕ → ι → ι → R
  B_cut : ∀ i < L, ∀ α β, ¬(lev α ≤ i ∧ lev β ≤ i) → B i α β = 0
  B_fix : ∀ i < L, ∀ α β, P i (B i α β) = B i α β
  score : ∀ i < L, ∀ α β, lev α ≤ i ∧ lev β ≤ i →
    P i (p α * p β) - P i (p α) * P i (p β) =
      B i α β + P i (∑ l ∈ range L, toPolarMasses.c l • B l α β)

namespace PolarTower
variable {R ι : Type} [CommRing R] [Algebra ℝ R] [Fintype ι] (A : PolarTower R ι)

/-- The increment between prefix `j` and prefix `j + 1`. -/
def dif (j : ℕ) (x : R) : R := A.P (j + 1) x - A.P j x

lemma P_P_le {i j : ℕ} (h : i ≤ j) (x : R) : A.P i (A.P j x) = A.P i x := by
  rw [A.tower, min_eq_left h]
lemma P_P_ge {i j : ℕ} (h : j ≤ i) (x : R) : A.P i (A.P j x) = A.P j x := by
  rw [A.tower, min_eq_right h]

lemma pull' (i : ℕ) (x y : R) : A.P i (y * A.P i x) = A.P i y * A.P i x := by
  rw [mul_comm, A.pull, mul_comm]

lemma E_P_mul (i : ℕ) (x y : R) : A.E (A.P i x * y) = A.E (A.P i x * A.P i y) := by
  rw [← A.pull, A.E_P]
lemma E_mul_P (i : ℕ) (x y : R) : A.E (x * A.P i y) = A.E (A.P i x * A.P i y) := by
  rw [← A.pull', A.E_P]

/-- A factor fixed by `P i` may be taken against `P i` of the other one. -/
lemma E_fix_mul {i : ℕ} {z : R} (hz : A.P i z = z) (x : R) : A.E (z * A.P i x) = A.E (z * x) := by
  rw [← hz, ← A.E_P_mul]

lemma P_dif_mul (j : ℕ) (x y : R) : A.P j (A.dif j x * A.dif j y) =
    A.P j (A.P (j + 1) x * A.P (j + 1) y) - A.P j x * A.P j y := by
  have h : A.dif j x * A.dif j y = A.P (j + 1) x * A.P (j + 1) y - A.P j x * A.P (j + 1) y -
      A.P j y * A.P (j + 1) x + A.P j x * A.P j y := by unfold dif; ring
  rw [h, map_add, map_sub, map_sub, A.pull, A.pull, A.pull, A.P_P_le j.le_succ, A.P_P_le j.le_succ,
    A.P_P_le le_rfl]
  ring

/-- The conditional covariance is the sum over the later increments. -/
lemma cov_sum {i : ℕ} (hi : i ≤ A.L) (x y : R) :
    A.P i (x * y) - A.P i x * A.P i y = ∑ j ∈ Ico i A.L, A.P i (A.dif j x * A.dif j y) := by
  have h : ∀ j ∈ Ico i A.L, A.P i (A.dif j x * A.dif j y) =
      A.P i (A.P (j + 1) x * A.P (j + 1) y) - A.P i (A.P j x * A.P j y) := by
    intro j hj
    have hij := (mem_Ico.mp hj).1
    rw [← A.P_P_le hij, A.P_dif_mul, map_sub, A.P_P_le hij]
  rw [sum_congr rfl h, sum_Ico_sub (fun j => A.P i (A.P j x * A.P j y)) hi, A.P_top, A.P_top, A.pull,
    A.P_P_le le_rfl]

/-- The second moments of the increments of the score. -/
def C (k : ℕ) (α β : ι) : R := A.dif k (A.p α) * A.dif k (A.p β)

/-- Both indices lie in prefix `i`. -/
def Cut (i : ℕ) (α β : ι) : Prop := A.lev α ≤ i ∧ A.lev β ≤ i
instance (i : ℕ) (α β : ι) : Decidable (A.Cut i α β) := inferInstanceAs (Decidable (_ ∧ _))

lemma score_sum {i : ℕ} (hi : i < A.L) {α β : ι} (h : A.Cut i α β) :
    ∑ k ∈ Ico i A.L, A.P i (A.C k α β) =
      A.B i α β + A.P i (∑ l ∈ range A.L, A.c l • A.B l α β) :=
  (A.cov_sum hi.le _ _).symm.trans (A.score i hi α β h)

lemma col_step {i : ℕ} (hi : i < A.L) {α β : ι} (h : A.Cut i α β) (x : R) :
    A.b i * A.E (A.B i α β * x) + ∑ l ∈ range i, A.c l * A.E (A.B l α β * x) =
      ∑ k ∈ Ico i A.L, A.b (k + 1) * A.E (A.P i x * A.P i (A.C k α β)) := by
  set H : R := ∑ l ∈ range A.L, A.c l • A.B l α β with hH
  set G : ℕ → ℝ := fun k => A.E (A.P i x * A.P i (A.C k α β)) with hG
  have eqn : ∀ l ∈ Ico i A.L, A.E (A.B l α β * A.P i x) = ∑ k ∈ Ico l A.L, G k - A.E (H * A.P i x) := by
    intro l hl
    obtain ⟨hil, hlL⟩ := mem_Ico.mp hl
    have hfix : A.P l (A.P i x) = A.P i x := A.P_P_ge hil x
    have key : ∀ z, A.E (A.P l z * A.P i x) = A.E (z * A.P i x) := by
      intro z
      rw [mul_comm, A.E_fix_mul hfix, mul_comm]
    have h1 : A.E ((∑ k ∈ Ico l A.L, A.P l (A.C k α β)) * A.P i x) =
        A.E ((A.B l α β + A.P l H) * A.P i x) := by
      rw [A.score_sum hlL (show A.Cut l α β from ⟨h.1.trans hil, h.2.trans hil⟩)]
    rw [add_mul, map_add, key, sum_mul, map_sum] at h1
    have h2 : ∑ k ∈ Ico l A.L, A.E (A.P l (A.C k α β) * A.P i x) = ∑ k ∈ Ico l A.L, G k := by
      refine sum_congr rfl fun k _ => ?_
      rw [key, A.E_mul_P, mul_comm]
    rw [h2] at h1
    linarith
  have early : ∀ l ∈ range i, A.E (A.B l α β * A.P i x) = A.E (A.B l α β * x) := by
    intro l hl
    have hl' := mem_range.mp hl
    refine A.E_fix_mul ?_ x
    rw [← A.B_fix l (hl'.trans hi), A.P_P_ge hl'.le]
  have hsplit : A.E (H * A.P i x) = ∑ l ∈ range i, A.c l * A.E (A.B l α β * x) +
      ∑ l ∈ Ico i A.L, A.c l * (∑ k ∈ Ico l A.L, G k - A.E (H * A.P i x)) := by
    have h0 : A.E (H * A.P i x) = ∑ l ∈ range A.L, A.c l * A.E (A.B l α β * A.P i x) := by
      rw [hH, sum_mul, map_sum]
      exact sum_congr rfl fun l _ => by rw [smul_mul_assoc, map_smul, smul_eq_mul]
    nth_rewrite 1 [h0]
    rw [← sum_range_add_sum_Ico _ hi.le]
    congr 1
    · exact sum_congr rfl fun l hl => by rw [early l hl]
    · exact sum_congr rfl fun l hl => by rw [eqn l hl]
  have hself : A.E (A.B i α β * x) = A.E (A.B i α β * A.P i x) :=
    (A.E_fix_mul (A.B_fix i hi α β) x).symm
  rw [hself, eqn i (left_mem_Ico.mpr hi)]
  simp only [mul_sub, sum_sub_distrib] at hsplit
  rw [A.sum_c_tail, ← sum_mul, A.sum_c hi.le, A.b_top] at hsplit
  simp only [sub_mul, sum_sub_distrib, ← mul_sum] at hsplit
  linear_combination -hsplit

/-- The partial sums `∑_{i<j} c_i B_i`, tested against `x`. -/
lemma col {j : ℕ} (hj : j ≤ A.L) (α β : ι) (x : R) :
    ∑ i ∈ range j, A.c i * A.E (A.B i α β * x) = A.b j * ∑ i ∈ range j, A.del i *
      if A.Cut i α β then ∑ k ∈ Ico i A.L, A.b (k + 1) * A.E (A.P i x * A.P i (A.C k α β)) else 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj' : j < A.L := hj
    have h0 := ih hj'.le
    rw [sum_range_succ, sum_range_succ]
    by_cases h : A.Cut j α β
    · rw [ite_eq_left h, ← A.col_step hj' h x]
      have h1 := A.c_mul_a hj'
      have h2 := A.a_mul_b hj'.le
      have h3 := A.a_mul_b hj
      set W := ∑ i ∈ range j, A.c i * A.E (A.B i α β * x)
      set D := ∑ i ∈ range j, A.del i *
        if A.Cut i α β then ∑ k ∈ Ico i A.L, A.b (k + 1) * A.E (A.P i x * A.P i (A.C k α β)) else 0
      have h4 : A.a j * W = D := by rw [h0, ← mul_assoc, h2, one_mul]
      have h5 : A.del j = A.a (j + 1) - A.a j := rfl
      rw [← h4]
      set e := A.E (A.B j α β * x)
      linear_combination (-W) * h3 + (A.b j * e) * h1 - (A.c j * e) * h2 - (A.b (j + 1) * W) * h5
    · rw [ite_eq_right h, A.B_cut j hj' α β h]
      have hz : ∀ i ∈ range j, A.del i * (if A.Cut i α β then
          ∑ k ∈ Ico i A.L, A.b (k + 1) * A.E (A.P i x * A.P i (A.C k α β)) else 0) = 0 := by
        intro i hi
        have hij := (mem_range.mp hi).le
        rw [ite_eq_right fun hc => h ⟨hc.1.trans hij, hc.2.trans hij⟩, mul_zero]
      rw [h0, sum_eq_zero hz]
      simp

/-- `B` against sums of later increments, in terms of the kernel weights. -/
lemma pair_B (α β : ι) (x : ℕ → R) :
    ∑ i ∈ range A.L, A.c i * ∑ j ∈ Ico i A.L, A.E (A.B i α β * x j) =
      A.ws fun i j k => if A.Cut i α β then A.E (A.P i (x j) * A.P i (A.C k α β)) else 0 := by
  have h1 : ∑ i ∈ range A.L, A.c i * ∑ j ∈ Ico i A.L, A.E (A.B i α β * x j) =
      ∑ j ∈ range A.L, ∑ i ∈ range (j + 1), A.c i * A.E (A.B i α β * x j) := by
    simp only [mul_sum]
    exact PolarMasses.sum_tri A.L fun i j => A.c i * A.E (A.B i α β * x j)
  have h2 : ∀ j ∈ range A.L, ∑ i ∈ range (j + 1), A.c i * A.E (A.B i α β * x j) =
      ∑ i ∈ range (j + 1), A.b (j + 1) * (A.del i * if A.Cut i α β then
        ∑ k ∈ Ico i A.L, A.b (k + 1) * A.E (A.P i (x j) * A.P i (A.C k α β)) else 0) := by
    intro j hj
    rw [A.col (Nat.succ_le_of_lt (mem_range.mp hj)), mul_sum]
  rw [h1, sum_congr rfl h2, ← PolarMasses.sum_tri A.L fun i j => A.b (j + 1) * (A.del i *
    if A.Cut i α β then
      ∑ k ∈ Ico i A.L, A.b (k + 1) * A.E (A.P i (x j) * A.P i (A.C k α β)) else 0)]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : A.Cut i α β
  · simp only [ite_eq_left h, mul_sum]
    exact sum_congr rfl fun k _ => by ring
  · simp [h]

lemma E_PP (i l : ℕ) (x y : R) :
    A.E (A.P i x * A.P l y) = A.E (A.P (min i l) x * A.P (min i l) y) := by
  rcases le_total i l with h | h
  · rw [min_eq_left h, A.E_fix_mul (A.P_P_ge h x), A.E_P_mul]
  · rw [min_eq_right h, mul_comm, A.E_fix_mul (A.P_P_ge h y), mul_comm, A.E_mul_P]

/-- The cut conditional moment `∑_{j ≥ i} P_i x_j`. -/
def tail (m : ℕ) (x : ℕ → R) (i : ℕ) : R := if m ≤ i then ∑ j ∈ Ico i A.L, A.P i (x j) else 0

lemma E_tail (m : ℕ) (x y : ℕ → R) (i l : ℕ) :
    A.E (A.tail m x i * A.tail m y l) = ∑ j ∈ Ico i A.L, ∑ k ∈ Ico l A.L,
      if m ≤ min i l then A.E (A.P (min i l) (x j) * A.P (min i l) (y k)) else 0 := by
  unfold tail
  by_cases h1 : m ≤ i
  · by_cases h2 : m ≤ l
    · simp only [ite_eq_left h1, ite_eq_left h2, ite_eq_left (le_min h1 h2), sum_mul_sum, map_sum]
      exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => A.E_PP i l _ _
    · have h3 : ¬ m ≤ min i l := fun h => h2 (h.trans (min_le_right _ _))
      simp [h2]
  · have h3 : ¬ m ≤ min i l := fun h => h1 (h.trans (min_le_left _ _))
    simp [h1]

lemma E_tail_P {m n : ℕ} (hn : m ≤ n) (x y : ℕ → R) (i l : ℕ) :
    A.E (A.tail m x i * A.P n (A.tail m y l)) = ∑ j ∈ Ico i A.L, ∑ k ∈ Ico l A.L,
      if m ≤ min n (min i l) then
        A.E (A.P (min n (min i l)) (x j) * A.P (min n (min i l)) (y k)) else 0 := by
  unfold tail
  by_cases h1 : m ≤ i
  · by_cases h2 : m ≤ l
    · simp only [ite_eq_left h1, ite_eq_left h2, ite_eq_left (le_min hn (le_min h1 h2)), map_sum,
        sum_mul_sum]
      refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
      rw [A.tower, A.E_PP, min_left_comm]
    · have h3 : ¬ m ≤ min n (min i l) := fun h => h2 (h.trans ((min_le_right _ _).trans (min_le_right _ _)))
      simp [h2]
  · have h3 : ¬ m ≤ min n (min i l) := fun h => h1 (h.trans ((min_le_right _ _).trans (min_le_left _ _)))
    simp [h1]

/-- The quadratic form of the inverse of `I + P P*` on two lists of tails. -/
lemma pair_T (m : ℕ) (x y : ℕ → R) :
    ∑ i ∈ range A.L, A.c i * A.E (A.tail m x i * A.tail m y i) -
      A.E ((∑ i ∈ range A.L, A.c i • A.tail m x i) * (∑ l ∈ range A.L, A.c l • A.tail m y l -
        ∑ n ∈ range A.L, A.del n •
          if m ≤ n then A.P n (∑ l ∈ range A.L, A.c l • A.tail m y l) else 0)) =
      A.ws fun i j k => if m ≤ i then A.E (A.P i (x j) * A.P i (y k)) else 0 := by
  rw [← PolarMasses.kernel_sum]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [A.E_tail, min_self]
  · have h1 : ∀ n, (if m ≤ n then A.P n (∑ l ∈ range A.L, A.c l • A.tail m y l) else 0) =
        ∑ l ∈ range A.L, A.c l • (if m ≤ n then A.P n (A.tail m y l) else 0) := by
      intro n
      split_ifs
      · rw [map_sum]; exact sum_congr rfl fun l _ => map_smul _ _ _
      · simp
    have h2 : ∑ n ∈ range A.L, A.del n • (if m ≤ n then
          A.P n (∑ l ∈ range A.L, A.c l • A.tail m y l) else 0) =
        ∑ l ∈ range A.L, A.c l • ∑ n ∈ range A.L, A.del n •
          (if m ≤ n then A.P n (A.tail m y l) else 0) := by
      simp only [h1, smul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun l _ => sum_congr rfl fun n _ => smul_comm _ _ _
    rw [h2, ← sum_sub_distrib, sum_mul_sum, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [← smul_sub, smul_mul_smul_comm, map_smul, smul_eq_mul, mul_sub, map_sub, A.E_tail, mul_sum,
      map_sum]
    congr 2
    refine sum_congr rfl fun n _ => ?_
    rw [mul_smul_comm, map_smul, smul_eq_mul]
    congr 1
    by_cases h : m ≤ n
    · rw [ite_eq_left h, A.E_tail_P h]
    · have h3 : ¬ m ≤ min n (min i l) := fun h' => h (h'.trans (min_le_left _ _))
      simp [h]

/-! ### Two copies -/

/-- `E ⟨∑ u_α ⊗ w_α, ∑ u'_β ⊗ w'_β⟩` over two samples that share prefix `i`. -/
def pr (i : ℕ) (u w u' w' : ι → R) : ℝ :=
  ∑ α, ∑ β, if A.Cut i α β then A.E (A.P i (u α * u' β) * A.P i (w α * w' β)) else 0

lemma pr_symm (i : ℕ) (u w u' w' : ι → R) : A.pr i u w u' w' = A.pr i u' w' u w := by
  unfold pr
  rw [sum_comm]
  refine sum_congr rfl fun α _ => sum_congr rfl fun β _ => ?_
  rw [mul_comm (u β), mul_comm (w β)]
  exact if_congr and_comm rfl rfl

lemma pr_flip (i : ℕ) (u w u' w' : ι → R) : A.pr i u w u' w' = A.pr i w u w' u' := by
  unfold pr
  refine sum_congr rfl fun α _ => sum_congr rfl fun β _ => ?_
  rw [mul_comm (A.P i _)]

lemma pr_add (i : ℕ) (u w u' w₁ w₂ : ι → R) (t : ℝ) :
    A.pr i u w u' (fun α => w₁ α + t • w₂ α) = A.pr i u w u' w₁ + t * A.pr i u w u' w₂ := by
  unfold pr
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun α _ => sum_congr rfl fun β _ => ?_
  split_ifs
  · rw [mul_add, mul_smul_comm, map_add, map_smul, mul_add, mul_smul_comm, map_add, map_smul,
      smul_eq_mul]
  · simp

/-- The square of `∑ u_α ⊗ w_α + ∑ u'_α ⊗ w'_α` has nonnegative expectation. -/
lemma pr_square {i : ℕ} (hi : i < A.L) (u w u' w' : ι → R) :
    0 ≤ A.pr i u w u w + 2 * A.pr i u w u' w' + A.pr i u' w' u' w' := by
  let f : ι ⊕ ι → R := Sum.elim (fun α => if A.lev α ≤ i then u α else 0)
    (fun α => if A.lev α ≤ i then u' α else 0)
  have h := A.square i hi f (Sum.elim w w')
  have e : ∀ u w u' w' : ι → R, ∑ α, ∑ β, A.E (A.P i ((if A.lev α ≤ i then u α else 0) *
      (if A.lev β ≤ i then u' β else 0)) * A.P i (w α * w' β)) = A.pr i u w u' w' := by
    intro u w u' w'
    refine sum_congr rfl fun α _ => sum_congr rfl fun β _ => ?_
    by_cases h1 : A.lev α ≤ i <;> by_cases h2 : A.lev β ≤ i <;> simp [Cut, h1, h2]
  simp only [f, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, map_add, map_sum,
    sum_add_distrib, e] at h
  rw [A.pr_symm i u' w' u w] at h
  linarith

end PolarTower
end SpinGlass
