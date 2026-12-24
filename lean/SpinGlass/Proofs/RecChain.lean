-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.RecTower
public import SpinGlass.Proofs.RecLaw
public import SpinGlass.Proofs.RecStep
public import SpinGlass.Proofs.ChainTower

/-! The tilted law of the increments of a recursion. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass

theorem Times.pos_all {L : ℕ} {a : ℕ → ℝ} (h : Times L a) : ∀ m ≤ L, 0 < a m := by
  intro m
  induction m with
  | zero => exact fun _ => h.pos
  | succ m ih => exact fun hm => (ih (by omega)).trans (h.inc m (by omega))

theorem Times.le_one {L : ℕ} {a : ℕ → ℝ} (h : Times L a) : ∀ m ≤ L, a m ≤ 1 := by
  have key : ∀ n m, m + n = L → a m ≤ 1 := by
    intro n
    induction n with
    | zero => intro m hm; rw [show m = L by omega, h.top]
    | succ n ih => exact fun m hm => (h.inc m (by omega)).le.trans (ih (m + 1) (by omega))
  exact fun m hm => key (L - m) m (by omega)

namespace Tower
variable {k : ℕ} {ν : FiniteLaw k} {L : ℕ} (W : Tower ν L)

theorem sum_del_le (j : ℕ) :
    ∑ i ∈ Finset.range j, (W.a (i + 1) - W.a i) ≤ W.a j := by
  rw [Finset.sum_range_sub]
  linarith [W.times.pos]

theorem total_nonneg : 0 ≤ W.total :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The tilted law of the increments and the spin. -/
def chain : Chain (Fin L × Fin k) ν.supp where
  L := L
  a := W.a
  pos := W.times.pos
  inc := W.times.inc
  top := W.times.top
  lev := fun α => α.1
  lev_lt := fun α => α.1.2
  g := W.g
  mild := fun _ hi => W.g_mild hi
  prefix_only := fun _ hi y z h => W.g_prefix hi y z h
  base := fun s => W.h s - W.F 0 0
  slope := fun s α => ∑ i, (s : Vec k) i * W.B α.1 i α.2
  J := W.J
  J_eq := W.J_split
  total := by
    have h := W.E_pull (φ := fun _ => 1) (reg_const 1) (Nat.zero_le L)
    simpa [pull] using h
  marginal := by
    intro i hi y
    have h := W.cond_pull (φ := fun _ => 1) (reg_const 1) (le_refl i) hi y
    simp only [Nat.sub_self, pull, mul_one] at h
    exact h.symm
  psd := by
    intro j hj y x
    rw [W.hess_split hj]
    refine mul_nonneg (inv_nonneg.mpr (W.times.pos_all j hj).le) (Finset.sum_nonneg fun i hi => ?_)
    have hi' : i < j := Finset.mem_range.mp hi
    exact mul_nonneg (sub_nonneg.mpr (W.times.inc i (by omega)).le)
      ((W.bound (i + 1) (by omega)).lower _ _)
  K := ν.radius ^ 2 * W.total
  K_nonneg := mul_nonneg (sq_nonneg _) W.total_nonneg
  upper := by
    intro j hj y x _
    rw [W.hess_split hj]
    have ha := W.times.pos_all j hj
    have hC : 0 ≤ ν.radius ^ 2 * W.total * ∑ α, x α ^ 2 :=
      mul_nonneg (mul_nonneg (sq_nonneg _) W.total_nonneg)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h1 : ∑ i ∈ Finset.range j, (W.a (i + 1) - W.a i) *
        hessForm (W.F (i + 1)) (W.S (i + 1) x) (W.S (i + 1) y) ≤
        ∑ i ∈ Finset.range j, (W.a (i + 1) - W.a i) * (ν.radius ^ 2 * W.total * ∑ α, x α ^ 2) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : i < j := Finset.mem_range.mp hi
      refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (W.times.inc i (by omega)).le)
      have h2 := (W.bound (i + 1) (by omega)).upper (W.S (i + 1) x) (W.S (i + 1) y)
      have h3 := mul_le_mul_of_nonneg_left (W.S_sq_le (i + 1) x) (sq_nonneg ν.radius)
      nlinarith [sq_nonneg (gradForm (W.F (i + 1)) (W.S (i + 1) x) (W.S (i + 1) y))]
    rw [← Finset.sum_mul] at h1
    have h4 := h1.trans (mul_le_mul_of_nonneg_right (W.sum_del_le j) hC)
    calc _ ≤ (W.a j)⁻¹ * (W.a j * (ν.radius ^ 2 * W.total * ∑ α, x α ^ 2)) :=
          mul_le_mul_of_nonneg_left h4 (inv_nonneg.mpr ha.le)
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]

theorem E_S {φ : (Fin k → ℝ) → ℝ} (hφ : Tame φ) {j : ℕ} (hj : j ≤ L) :
    W.chain.E (fun _ y => φ (W.S j y)) = W.pull φ j 0 0 := W.E_pull hφ hj

theorem cond_S {φ : (Fin k → ℝ) → ℝ} (hφ : Tame φ) {i j : ℕ} (hij : i ≤ j) (hj : j < L)
    (y : Fin L × Fin k → ℝ) :
    W.chain.cond i (fun _ y => φ (W.S (j + 1) y)) y =
      W.pull φ (j - i) (i + 1) (W.S (i + 1) y) := by
  have h := W.cond_pull hφ hij hj y
  change Real.exp (-W.g i y) * _ = _
  refine (congrArg (Real.exp (-W.g i y) * ·) h).trans ?_
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

end Tower
end SpinGlass
