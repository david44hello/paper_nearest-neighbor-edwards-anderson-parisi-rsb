-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Proofs.Kernel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.BigOperators.Intervals
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set

namespace SpinGlass.Vector.Proofs


variable {E : Type} [AddCommGroup E] [Module ℝ E]

namespace FiltrationData
variable (A : FiltrationData E)

abbrev Triple := ℕ → ℕ → ℕ → ℝ

/-- Sum with the kernel coefficients. The outer ranges include the
last martingale increment. The inner range contains only old blocks. -/
def weightSum (f : Triple) : ℝ :=
  ∑ j ∈ Finset.range (A.n+1), ∑ k ∈ Finset.range (A.n+1),
    ∑ i ∈ Finset.range (min j k), ((A.a j)⁻¹ * (A.a k)⁻¹) * A.delta i * f j k i

theorem weightSum_nonneg {f : Triple}
    (hf : ∀ j ≤ A.n, ∀ k ≤ A.n, ∀ i < min j k, 0 ≤ f j k i) :
    0 ≤ A.weightSum f := by
  apply Finset.sum_nonneg
  intro j hj
  apply Finset.sum_nonneg
  intro k hk
  apply Finset.sum_nonneg
  intro i hi
  have hj' : j ≤ A.n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hk' : k ≤ A.n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hi' := Finset.mem_range.mp hi
  have hin := hi'.trans_le ((min_le_left j k).trans hj')
  have hδ : 0 < A.delta i := sub_pos.mpr (A.inc i hin)
  exact mul_nonneg (mul_nonneg (mul_nonneg
    (inv_nonneg.mpr (A.pos j hj').le) (inv_nonneg.mpr (A.pos k hk').le)) hδ.le)
    (hf j hj' k hk' i hi')

theorem weightSum_congr {f g : Triple}
    (h : ∀ j ≤ A.n, ∀ k ≤ A.n, ∀ i < min j k, f j k i = g j k i) :
    A.weightSum f = A.weightSum g := by
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro i hi
  rw [h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) k
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) i (Finset.mem_range.mp hi)]

theorem weightSum_swap (f : Triple) :
    A.weightSum (fun j k i => f k j i) = A.weightSum f := by
  unfold weightSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [min_comm k j, mul_comm (A.a k)⁻¹ (A.a j)⁻¹]

theorem weightSum_add (f g : Triple) :
    A.weightSum (fun j k i => f j k i + g j k i) = A.weightSum f + A.weightSum g := by
  simp only [weightSum, mul_add, Finset.sum_add_distrib]

theorem weightSum_sub (f g : Triple) :
    A.weightSum (fun j k i => f j k i - g j k i) = A.weightSum f - A.weightSum g := by
  simp only [weightSum, mul_sub, Finset.sum_sub_distrib]

theorem weightSum_mul (a : ℝ) (f : Triple) :
    A.weightSum (fun j k i => a * f j k i) = a * A.weightSum f := by
  simp only [weightSum, Finset.mul_sum, mul_left_comm a]

/-- Bilinear pairing against W* R⁻¹ W, defined from actual solutions
of the prefix equations, before expanding the kernel. -/
def kernelPair (u : ℕ → E →ₗ[ℝ] ℝ) (v : ℕ → E) :=
  ∑ j ∈ Finset.range (A.n+1), ∑ k ∈ Finset.range (A.n+1), u j (A.block j k (v k))

theorem expand_pair (u : ℕ → E →ₗ[ℝ] ℝ) (v : ℕ → E) :
    A.kernelPair u v = A.weightSum (fun j k i => u j (A.P i (v k))) := by
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  have hj' : j ≤ A.n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hk' : k ≤ A.n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [block, A.kernel_identity hj' hk' (A.column_solves hk' _)]
  simp only [accum, map_sum, map_smul, smul_eq_mul, Finset.mul_sum, mul_assoc]

end FiltrationData

end SpinGlass.Vector.Proofs
