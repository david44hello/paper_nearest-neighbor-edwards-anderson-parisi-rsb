-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Defs.Vector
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


/-! Prefix indices start at zero. Index i corresponds to mass a_{i+1}
in the one-site recursion. The increment with index j uses precisely
the first j coordinate blocks. The last increment includes the spin.
The index zero has no old coordinates and contributes zero. -/

variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- Nested conditional projections with truncation on both matrix indices.
Only the tower relation is needed for the operator calculation. -/
structure FiltrationData (E : Type) [AddCommGroup E] [Module ℝ E] where
  n : ℕ
  a : ℕ → ℝ
  pos : ∀ i ≤ n, 0 < a i
  inc : ∀ i < n, a i < a (i+1)
  terminal : a n = 1
  P : ℕ → E →ₗ[ℝ] E
  nested : ∀ i < n, ∀ j < n, ∀ x, P i (P j x) = P (min i j) x

namespace FiltrationData
variable (A : FiltrationData E)
def delta (i : ℕ) := A.a (i+1) - A.a i
def coeff (i : ℕ) := (A.a i)⁻¹ - (A.a (i+1))⁻¹

def accum (j : ℕ) (x : E) : E := ∑ i ∈ Finset.range j, A.delta i • A.P i x
def sweep (j : ℕ) (u : ℕ → E) : E := ∑ i ∈ Finset.range j, A.coeff i • u i

/-- Apply I + P P* to one column. -/
def applyR (u : ℕ → E) (i : ℕ) : E := u i + A.P i (A.sweep A.n u)

/-- Candidate solution for a column of the triangular operator W. -/
def column (k : ℕ) (x : E) (i : ℕ) : E :=
  (if i < k then A.P i x else 0) - A.P i ((A.a k)⁻¹ • A.accum k x)

def Solves (k : ℕ) (x : E) (u : ℕ → E) :=
  ∀ i < A.n, A.applyR u i = if i < k then A.P i x else 0

def block (j k : ℕ) (x : E) := A.sweep j (A.column k x)

private theorem projected_initial {j k : ℕ} (hj : j < A.n) (hk : k ≤ j) (x : E) :
    A.P j (A.accum k x) = A.accum k x := by
  unfold accum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hij := (Finset.mem_range.mp hi).trans_le hk
  rw [map_smul, A.nested j hj i (hij.trans hj), min_eq_right hij.le]

private theorem projected_later {j k : ℕ} (hjk : j < k) (hk : k ≤ A.n) (x : E) :
    A.P j (A.accum k x) = A.accum j x + (A.a k - A.a j) • A.P j x := by
  have hj := hjk.trans_le hk
  have split : A.accum k x = A.accum j x +
      ∑ i ∈ Finset.Ico j k, A.delta i • A.P i x :=
    (Finset.sum_range_add_sum_Ico (fun i => A.delta i • A.P i x) hjk.le).symm
  rw [split, map_add, A.projected_initial hj le_rfl, map_sum,
    ← Finset.sum_Ico_sub A.a hjk.le, Finset.sum_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hji,hik⟩ := Finset.mem_Ico.mp hi
  rw [map_smul, A.nested j hj i (hik.trans_le hk), min_eq_left hji]
  rfl

private theorem column_early {j k : ℕ} (hjk : j < k) (hk : k ≤ A.n) (x : E) :
    A.column k x j =
      (A.a k)⁻¹ • (A.a j • A.P j x - A.accum j x) := by
  have hk0 := (A.pos k hk).ne'
  rw [column, ite_eq_left hjk, map_smul, A.projected_later hjk hk, smul_add, sub_smul,
    smul_sub, smul_sub, inv_smul_smul₀ hk0]
  abel

/-- Prefix action of W* on the solution. The recursion handles the
two sides of the diagonal separately, without an order assumption on j,k. -/
theorem block_formula {j k : ℕ} (hj : j ≤ A.n) (hk : k ≤ A.n) (x : E) :
    A.block j k x = ((A.a j)⁻¹ * (A.a k)⁻¹) • A.accum (min j k) x := by
  induction j with
  | zero => simp [block, sweep, accum]
  | succ j ih =>
    have hj' : j < A.n := hj
    have hinv := (A.pos j hj'.le).ne'
    have hnext := (A.pos (j+1) hj).ne'
    have rec_step : A.block (j+1) k x =
        A.block j k x + A.coeff j • A.column k x j :=
      Finset.sum_range_succ _ _
    rw [rec_step, ih hj'.le]
    by_cases hjk : j < k
    · rw [min_eq_left hjk.le, min_eq_left (show j+1 ≤ k from hjk), A.column_early hjk hk]
      have hacc : A.accum (j+1) x = A.accum j x + A.delta j • A.P j x :=
        Finset.sum_range_succ _ _
      have halg : A.coeff j * A.a j = (A.a (j+1))⁻¹ * A.delta j := by
        unfold coeff delta
        field_simp
      rw [hacc, smul_comm (A.coeff j), smul_sub (A.coeff j),
        smul_smul (A.coeff j), halg]
      unfold coeff
      module
    · have hkj := le_of_not_gt hjk
      rw [min_eq_right hkj, min_eq_right (le_trans hkj j.le_succ), column,
        ite_eq_right hjk, map_smul, A.projected_initial hj' hkj]
      unfold coeff
      module

theorem column_solves {k : ℕ} (hk : k ≤ A.n) (x : E) :
    A.Solves k x (A.column k x) := by
  have ht : A.sweep A.n (A.column k x) = (A.a k)⁻¹ • A.accum k x := by
    change A.block A.n k x = _
    rw [A.block_formula le_rfl hk, A.terminal, inv_one, one_mul, min_eq_right hk]
  intro i hi
  rw [applyR, ht, column, sub_add_cancel]


private theorem null_column (u : ℕ → E) (hu : ∀ i < A.n, A.applyR u i = 0) :
    ∀ i < A.n, u i = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have heq : ∀ j < A.n, u j = -A.P j (A.sweep A.n u) :=
      fun j hj => eq_neg_of_add_eq_zero_left (hu j hj)
    have htail : ∀ j ∈ Finset.Ico i A.n, A.P i (u j) = u i := by
      intro j hj
      obtain ⟨hle,hlt⟩ := Finset.mem_Ico.mp hj
      rw [heq j hlt, map_neg, A.nested i hi j hlt, min_eq_left hle, ← heq i hi]
    have hc : (∑ j ∈ Finset.Ico i A.n, A.coeff j) = (A.a i)⁻¹ - 1 := by
      unfold coeff
      rw [Finset.sum_Ico_eq_sub _ hi.le, Finset.sum_range_sub' (fun j => (A.a j)⁻¹),
        Finset.sum_range_sub' (fun j => (A.a j)⁻¹), A.terminal, inv_one]
      ring
    have hp : A.P i (A.sweep A.n u) = ((A.a i)⁻¹ - 1) • u i := by
      rw [sweep, map_sum, ← Finset.sum_range_add_sum_Ico _ hi.le,
        ← hc, Finset.sum_smul]
      rw [Finset.sum_eq_zero (s := Finset.range i), zero_add]
      · apply Finset.sum_congr rfl
        intro j hj
        rw [map_smul, htail j hj]
      · intro j hj
        have hji := Finset.mem_range.mp hj
        rw [ih j hji (hji.trans hi), smul_zero, map_zero]
    have h0 := hu i hi
    rw [applyR, hp, sub_smul, one_smul, add_sub_cancel] at h0
    exact (smul_eq_zero_iff_right (inv_ne_zero (A.pos i hi.le).ne')).mp h0

/-- Every solution has the stated kernel block. The weighted prefix
operator is injective on the active indices by triangular elimination. -/
theorem kernel_identity {j k : ℕ} (hj : j ≤ A.n) (hk : k ≤ A.n) {x : E} {u : ℕ → E}
    (hu : A.Solves k x u) :
    A.sweep j u = ((A.a j)⁻¹ * (A.a k)⁻¹) • A.accum (min j k) x := by
  have hR : ∀ i < A.n, A.applyR (u - A.column k x) i = 0 := by
    intro i hi
    have he : A.applyR (u - A.column k x) i = A.applyR u i - A.applyR (A.column k x) i := by
      simp only [applyR, sweep, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib, map_sub]
      abel
    rw [he, hu i hi, A.column_solves hk x i hi, sub_self]
  rw [← A.block_formula hj hk, block, sweep, sweep]
  apply Finset.sum_congr rfl
  intro i hi
  have he := A.null_column _ hR i ((Finset.mem_range.mp hi).trans_le hj)
  rw [Pi.sub_apply, sub_eq_zero] at he
  rw [he]

end FiltrationData

end SpinGlass.Vector.Proofs
