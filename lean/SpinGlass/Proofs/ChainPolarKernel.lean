-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.Regular

/-! Finite sums with the masses `a 0 < ... < a L = 1`: the scalar kernel
identity behind the inverse of `I + P P*`. -/
@[expose] public section
noncomputable section
open Finset
namespace SpinGlass

/-- The masses alone. -/
structure PolarMasses where
  L : ℕ
  a : ℕ → ℝ
  pos : ∀ i ≤ L, 0 < a i
  inc : ∀ i < L, a i < a (i + 1)
  top : a L = 1

namespace PolarMasses
variable (A : PolarMasses)

def b (i : ℕ) : ℝ := (A.a i)⁻¹
def c (i : ℕ) : ℝ := (A.a i)⁻¹ - (A.a (i + 1))⁻¹
def del (i : ℕ) : ℝ := A.a (i + 1) - A.a i

lemma b_top : A.b A.L = 1 := by simp [b, A.top]

lemma a_mul_b {i : ℕ} (hi : i ≤ A.L) : A.a i * A.b i = 1 :=
  mul_inv_cancel₀ (A.pos i hi).ne'

lemma b_pos {i : ℕ} (hi : i ≤ A.L) : 0 < A.b i := inv_pos.mpr (A.pos i hi)

lemma c_eq (i : ℕ) : A.c i = A.b i - A.b (i + 1) := rfl

/-- `c_i a_i = δ_i / a_{i+1}`. -/
lemma c_mul_a {i : ℕ} (hi : i < A.L) : A.c i * A.a i = A.b (i + 1) * A.del i := by
  have h1 := A.a_mul_b hi.le
  have h2 := A.a_mul_b (Nat.succ_le_of_lt hi)
  simp only [c_eq, del]
  linear_combination h1 - h2

lemma sum_c {i j : ℕ} (hij : i ≤ j) : ∑ l ∈ Ico i j, A.c l = A.b i - A.b j := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ n hn ih => rw [sum_Ico_succ_top hn, ih, c_eq]; ring

lemma sum_c_tail (G : ℕ → ℝ) (i : ℕ) :
    ∑ l ∈ Ico i A.L, A.c l * ∑ k ∈ Ico l A.L, G k =
      ∑ k ∈ Ico i A.L, (A.b i - A.b (k + 1)) * G k := by
  simp only [mul_sum]
  rw [sum_Ico_Ico_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [← sum_mul, A.sum_c ((mem_Ico.mp hk).1.trans k.le_succ)]

variable (M : ℕ → ℝ)

def dsum (j : ℕ) : ℝ := ∑ n ∈ range j, A.del n * M n
/-- `a_l M_l - ∑_{n<l} δ_n M_n`. -/
def phi (l : ℕ) : ℝ := A.a l * M l - A.dsum M l

lemma dsum_succ (j : ℕ) : A.dsum M (j + 1) = A.dsum M j + A.del j * M j := sum_range_succ _ _

lemma sum_del_min {r : ℕ} (hr : r ≤ A.L) :
    M r - ∑ n ∈ range A.L, A.del n * M (min n r) = A.phi M r := by
  have h1 : ∑ n ∈ range r, A.del n * M (min n r) = A.dsum M r :=
    sum_congr rfl fun n hn => by rw [min_eq_left (mem_range.mp hn).le]
  have h2 : ∑ n ∈ Ico r A.L, A.del n * M (min n r) = (1 - A.a r) * M r := by
    rw [← A.top, ← sum_Ico_sub A.a hr, sum_mul]
    exact sum_congr rfl fun n hn => by rw [min_eq_right (mem_Ico.mp hn).1]; rfl
  rw [← sum_range_add_sum_Ico _ hr, h1, h2, phi]
  ring

lemma sum_c_phi {j : ℕ} (hj : j ≤ A.L) :
    ∑ l ∈ range j, A.c l * A.phi M l = A.b j * A.dsum M j := by
  induction j with
  | zero => simp [dsum]
  | succ j ih =>
    rw [sum_range_succ, ih (Nat.le_of_succ_le hj), dsum_succ, phi]
    have h := A.c_mul_a (Nat.lt_of_succ_le hj)
    rw [c_eq] at h ⊢
    linear_combination M j * h

lemma sum_c_phi_min {j k : ℕ} (hjk : j < k) (hk : k ≤ A.L) :
    ∑ l ∈ range k, A.c l * A.phi M (min j l) =
      A.b j * A.dsum M j + (A.b j - A.b k) * A.phi M j := by
  rw [← sum_range_add_sum_Ico _ hjk.le, ← A.sum_c_phi M (hjk.le.trans hk), ← A.sum_c hjk.le, sum_mul]
  congr 1
  · exact sum_congr rfl fun l hl => by rw [min_eq_right (mem_range.mp hl).le]
  · exact sum_congr rfl fun l hl => by rw [min_eq_left (mem_Ico.mp hl).1]

lemma kernel_le {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ A.L) :
    ∑ i ∈ range j, A.c i * M i -
      ∑ i ∈ range j, ∑ l ∈ range k, A.c i * A.c l * A.phi M (min i l) =
      A.b j * A.b k * A.dsum M j := by
  induction j with
  | zero => simp [dsum]
  | succ j ih =>
    have hj : j < k := hjk
    have h1 : ∑ l ∈ range k, A.c j * A.c l * A.phi M (min j l) =
        A.c j * (A.b j * A.dsum M j + (A.b j - A.b k) * A.phi M j) := by
      rw [← A.sum_c_phi_min M hj hk, mul_sum]
      exact sum_congr rfl fun l _ => by ring
    rw [sum_range_succ, sum_range_succ, h1, dsum_succ]
    have h2 := ih hj.le
    have h3 := A.c_mul_a (hj.trans_le hk)
    have h4 := A.a_mul_b (hj.le.trans hk)
    rw [phi]
    rw [c_eq] at h3 ⊢
    linear_combination h2 + (A.b k * M j) * h3 - ((A.b j - A.b (j + 1)) * M j) * h4

/-- The scalar kernel identity for any sequence `M`. -/
lemma kernel {j k : ℕ} (hj : j ≤ A.L) (hk : k ≤ A.L) :
    ∑ i ∈ range (min j k), A.c i * M i -
      ∑ i ∈ range j, ∑ l ∈ range k, A.c i * A.c l *
        (M (min i l) - ∑ n ∈ range A.L, A.del n * M (min n (min i l))) =
      A.b j * A.b k * ∑ i ∈ range (min j k), A.del i * M i := by
  have h0 : ∑ i ∈ range j, ∑ l ∈ range k, A.c i * A.c l *
        (M (min i l) - ∑ n ∈ range A.L, A.del n * M (min n (min i l))) =
      ∑ i ∈ range j, ∑ l ∈ range k, A.c i * A.c l * A.phi M (min i l) := by
    refine sum_congr rfl fun i hi => sum_congr rfl fun l _ => ?_
    rw [A.sum_del_min M ((min_le_left i l).trans ((mem_range.mp hi).le.trans hj))]
  rw [h0]
  rcases le_total j k with h | h
  · rw [min_eq_left h]; exact A.kernel_le M h hk
  · rw [min_eq_right h, sum_comm, mul_comm (A.b j)]
    rw [← dsum, ← A.kernel_le M h hj]
    congr 1
    refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
    rw [min_comm, mul_comm (A.c l)]

/-- Sum with the kernel weights `δ_i / (a_{j+1} a_{k+1})`, `i ≤ min j k`. -/
def ws (f : ℕ → ℕ → ℕ → ℝ) : ℝ := ∑ i ∈ range A.L, A.del i *
  ∑ j ∈ Ico i A.L, ∑ k ∈ Ico i A.L, A.b (j + 1) * A.b (k + 1) * f i j k

variable {A}

lemma ws_congr {f g : ℕ → ℕ → ℕ → ℝ}
    (h : ∀ i < A.L, ∀ j ∈ Ico i A.L, ∀ k ∈ Ico i A.L, f i j k = g i j k) : A.ws f = A.ws g := by
  refine sum_congr rfl fun i hi => ?_
  congr 1
  exact sum_congr rfl fun j hj => sum_congr rfl fun k hk => by rw [h i (mem_range.mp hi) j hj k hk]

lemma ws_add (f g : ℕ → ℕ → ℕ → ℝ) :
    A.ws (fun i j k => f i j k + g i j k) = A.ws f + A.ws g := by
  simp only [ws, mul_add, sum_add_distrib]

lemma ws_mul (t : ℝ) (f : ℕ → ℕ → ℕ → ℝ) :
    A.ws (fun i j k => t * f i j k) = t * A.ws f := by
  simp only [ws, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

lemma ws_sum {κ : Type} (s : Finset κ) (f : κ → ℕ → ℕ → ℕ → ℝ) :
    A.ws (fun i j k => ∑ x ∈ s, f x i j k) = ∑ x ∈ s, A.ws (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ws]
  | @insert x s hx ih => simp only [sum_insert hx, ws_add, ih]

lemma ws_swap (f : ℕ → ℕ → ℕ → ℝ) : A.ws (fun i j k => f i k j) = A.ws f := by
  refine sum_congr rfl fun i _ => ?_
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

lemma ws_nonneg {f : ℕ → ℕ → ℕ → ℝ}
    (h : ∀ i < A.L, ∀ j ∈ Ico i A.L, ∀ k ∈ Ico i A.L, 0 ≤ f i j k) : 0 ≤ A.ws f := by
  refine sum_nonneg fun i hi => mul_nonneg (sub_pos.mpr (A.inc i (mem_range.mp hi))).le ?_
  refine sum_nonneg fun j hj => sum_nonneg fun k hk => mul_nonneg (mul_nonneg ?_ ?_)
    (h i (mem_range.mp hi) j hj k hk)
  · exact (A.b_pos (Nat.succ_le_of_lt (mem_Ico.mp hj).2)).le
  · exact (A.b_pos (Nat.succ_le_of_lt (mem_Ico.mp hk).2)).le

lemma sum_tri (n : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ i ∈ range n, ∑ j ∈ Ico i n, f i j = ∑ j ∈ range n, ∑ i ∈ range (j + 1), f i j := by
  simp only [range_eq_Ico]
  exact sum_Ico_Ico_comm 0 n f

lemma sum_tri₂ (n : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    ∑ i ∈ range n, ∑ j ∈ Ico i n, ∑ k ∈ Ico i n, f i j k =
      ∑ j ∈ range n, ∑ k ∈ range n, ∑ i ∈ range (min (j + 1) (k + 1)), f i j k := by
  have h1 : ∀ i, ∀ g : ℕ → ℝ, ∑ j ∈ Ico i n, g j = ∑ j ∈ range n, if i ≤ j then g j else 0 := by
    intro i g
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext j; simp [and_comm]
  have h2 : ∀ j < n, ∀ k, ∀ g : ℕ → ℝ, ∑ i ∈ range (min (j + 1) (k + 1)), g i =
      ∑ i ∈ range n, if i ≤ j then (if i ≤ k then g i else 0) else 0 := by
    intro j hj k g
    simp only [← ite_and]
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [mem_range, mem_filter, lt_min_iff, Nat.lt_succ_iff]
    exact ⟨fun h => ⟨h.1.trans_lt hj, h⟩, fun h => h.2⟩
  have h3 : ∑ j ∈ range n, ∑ k ∈ range n, ∑ i ∈ range (min (j + 1) (k + 1)), f i j k =
      ∑ j ∈ range n, ∑ k ∈ range n, ∑ i ∈ range n,
        if i ≤ j then (if i ≤ k then f i j k else 0) else 0 :=
    sum_congr rfl fun j hj => sum_congr rfl fun k _ => h2 j (mem_range.mp hj) k _
  rw [h3]
  simp only [h1]
  have h4 : ∀ j, ∑ k ∈ range n, ∑ i ∈ range n,
      (if i ≤ j then (if i ≤ k then f i j k else 0) else 0) =
      ∑ i ∈ range n, if i ≤ j then ∑ k ∈ range n, (if i ≤ k then f i j k else 0) else 0 := by
    intro j
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  simp only [h4]
  exact sum_comm

lemma ws_eq (f : ℕ → ℕ → ℕ → ℝ) : A.ws f = ∑ j ∈ range A.L, ∑ k ∈ range A.L,
    A.b (j + 1) * A.b (k + 1) * ∑ i ∈ range (min (j + 1) (k + 1)), A.del i * f i j k := by
  simp only [ws, mul_sum]
  rw [sum_tri₂]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring

/-- The kernel identity summed over both increments. -/
lemma kernel_sum (f : ℕ → ℕ → ℕ → ℝ) :
    ∑ i ∈ range A.L, A.c i * ∑ j ∈ Ico i A.L, ∑ k ∈ Ico i A.L, f i j k -
      ∑ i ∈ range A.L, ∑ l ∈ range A.L, A.c i * A.c l *
        (∑ j ∈ Ico i A.L, ∑ k ∈ Ico l A.L, f (min i l) j k -
          ∑ n ∈ range A.L, A.del n *
            ∑ j ∈ Ico i A.L, ∑ k ∈ Ico l A.L, f (min n (min i l)) j k) = A.ws f := by
  have h1 : ∑ i ∈ range A.L, A.c i * ∑ j ∈ Ico i A.L, ∑ k ∈ Ico i A.L, f i j k =
      ∑ j ∈ range A.L, ∑ k ∈ range A.L,
        ∑ i ∈ range (min (j + 1) (k + 1)), A.c i * f i j k := by
    simp only [mul_sum]
    exact sum_tri₂ A.L fun i j k => A.c i * f i j k
  have h2 : ∑ i ∈ range A.L, ∑ l ∈ range A.L, A.c i * A.c l *
        (∑ j ∈ Ico i A.L, ∑ k ∈ Ico l A.L, f (min i l) j k -
          ∑ n ∈ range A.L, A.del n *
            ∑ j ∈ Ico i A.L, ∑ k ∈ Ico l A.L, f (min n (min i l)) j k) =
      ∑ j ∈ range A.L, ∑ k ∈ range A.L, ∑ i ∈ range (j + 1), ∑ l ∈ range (k + 1),
        A.c i * A.c l * (f (min i l) j k -
          ∑ n ∈ range A.L, A.del n * f (min n (min i l)) j k) := by
    set F : ℕ → ℕ → ℕ → ℕ → ℝ := fun i l j k => A.c i * A.c l * (f (min i l) j k -
          ∑ n ∈ range A.L, A.del n * f (min n (min i l)) j k) with hF
    have e1 : ∀ i l, A.c i * A.c l *
        (∑ j ∈ Ico i A.L, ∑ k ∈ Ico l A.L, f (min i l) j k -
          ∑ n ∈ range A.L, A.del n *
            ∑ j ∈ Ico i A.L, ∑ k ∈ Ico l A.L, f (min n (min i l)) j k) =
        ∑ j ∈ Ico i A.L, ∑ k ∈ Ico l A.L, F i l j k := by
      intro i l
      have e2 : ∑ n ∈ range A.L, A.del n *
            ∑ j ∈ Ico i A.L, ∑ k ∈ Ico l A.L, f (min n (min i l)) j k =
          ∑ j ∈ Ico i A.L, ∑ k ∈ Ico l A.L,
            ∑ n ∈ range A.L, A.del n * f (min n (min i l)) j k := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_comm
      rw [e2, ← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_sub_distrib, mul_sum]
    simp only [e1]
    have e3 : ∀ i, ∑ l ∈ range A.L, ∑ j ∈ Ico i A.L, ∑ k ∈ Ico l A.L, F i l j k =
        ∑ j ∈ Ico i A.L, ∑ k ∈ range A.L, ∑ l ∈ range (k + 1), F i l j k := by
      intro i
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_tri A.L fun l k => F i l j k
    simp only [e3]
    rw [sum_tri A.L fun i j => ∑ k ∈ range A.L, ∑ l ∈ range (k + 1), F i l j k]
    exact sum_congr rfl fun j _ => sum_comm
  rw [h1, h2, ws_eq, ← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun k hk => ?_
  exact A.kernel (fun i => f i j k) (Nat.succ_le_of_lt (mem_range.mp hj))
    (Nat.succ_le_of_lt (mem_range.mp hk))

end PolarMasses
end SpinGlass
