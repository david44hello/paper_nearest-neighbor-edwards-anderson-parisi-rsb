-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.VarLine
public import SpinGlass.Proofs.SegCurve
public import SpinGlass.Proofs.LimMin

/-! Both sides of the supporting inequality on a segment of positive definite covariances. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open Set
namespace SpinGlass
variable {k L : ℕ}

/-- `ψ_ν` for numbered levels. -/
def FiniteLaw.psi (ν : FiniteLaw k) (a : ℕ → ℝ) (Q : ℕ → Mat k) (L : ℕ) : ℝ :=
  dotM (cum Q L) ν.second - ⨅ h, ν.obj a Q L h

/-- `exp (-16 R² B - 4 R √B) / (1 + 2 R² B)`. -/
def damp (R B : ℝ) : ℝ :=
  Real.exp (-(16 * R ^ 2 * B) - 4 * R * Real.sqrt B) / (1 + 2 * R ^ 2 * B)

theorem FiniteLaw.psi_eq (ν : FiniteLaw k) {a : ℕ → ℝ} {Q : ℕ → Mat k} {h : Vec k → ℝ}
    (hh : ν.IsMin a Q L h) : ν.psi a Q L = dotM (cum Q L) ν.second - ν.obj a Q L h := by
  have : ⨅ h', ν.obj a Q L h' = ν.obj a Q L h :=
    le_antisymm (ciInf_le ⟨_, by rintro _ ⟨h', rfl⟩; exact hh h'⟩ h) (le_ciInf hh)
  rw [psi, this]

theorem dotM_sub_left_h4 (A B C : Mat k) : dotM (A - B) C = dotM A C - dotM B C := by
  simp [dotM, sub_mul, Finset.sum_sub_distrib]
theorem dotM_add_left_h4 (A B C : Mat k) : dotM (A + B) C = dotM A C + dotM B C := by
  simp [dotM, add_mul, Finset.sum_add_distrib]
theorem dotM_smul_left_h4 (c : ℝ) (A C : Mat k) : dotM (c • A) C = c * dotM A C := by
  simp [dotM, Finset.mul_sum, mul_assoc]
theorem dotM_comm_h4 (A B : Mat k) : dotM A B = dotM B A := by simp [dotM, mul_comm]

theorem cum_segQ (Q₀ Q₁ : ℕ → Mat k) (t : ℝ) (j : ℕ) :
    cum (segQ Q₀ Q₁ t) j = cum Q₀ j + t • (cum Q₁ j - cum Q₀ j) := by
  simp only [cum, segQ, Finset.sum_add_distrib, ← Finset.smul_sum]
  module

theorem segment_bounds (ν : FiniteLaw k) {a : ℕ → ℝ} (ha : Times L a) {Q₀ Q₁ : ℕ → Mat k}
    (h₀ : ∀ m, (Q₀ m).PosDef) (h₁ : ∀ m, (Q₁ m).PosDef) {Z : Mat k} (hZ : Z.PosSemidef)
    (hZZ : Z * Z = ν.cov) {B : ℝ} (hB₀ : ∑ l ∈ Finset.range L, (Q₀ l).trace ≤ B)
    (hB₁ : ∑ l ∈ Finset.range L, (Q₁ l).trace ≤ B) {t u : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hu : u ∈ Ioo (0 : ℝ) 1) {h : Vec k → ℝ} (hh : ν.IsMin a (segQ Q₀ Q₁ t) L h) :
    damp ν.radius B * (timeSum a L fun i =>
        dotM (Z * dirAt Q₀ Q₁ i * Z) (Z * dirAt Q₀ Q₁ i * Z)) * (u - t) ^ 2 ≤
      ν.psi a (segQ Q₀ Q₁ u) L - ν.psi a (segQ Q₀ Q₁ t) L -
        (u - t) * (timeSum a L fun i =>
          dotM (ν.mom a (segQ Q₀ Q₁ t) L h (i + 1)) (dirAt Q₀ Q₁ i)) ∧
    ν.psi a (segQ Q₀ Q₁ u) L - ν.psi a (segQ Q₀ Q₁ t) L -
        (u - t) * (timeSum a L fun i =>
          dotM (ν.mom a (segQ Q₀ Q₁ t) L h (i + 1)) (dirAt Q₀ Q₁ i)) ≤
      ν.radius ^ 4 * (timeSum a L fun i => dotM (dirAt Q₀ Q₁ i) (dirAt Q₀ Q₁ i)) *
        (u - t) ^ 2 := by
  classical
  have hnn : ∀ m < L, 0 ≤ a m := fun m hm => (ha.pos_all m hm.le).le
  have hex : ∀ v, ∃ h', ν.IsMin a (segQ Q₀ Q₁ v) L h' := fun v => ν.exists_isMin hnn _
  choose sel hsel using hex
  let sel' : ℝ → Vec k → ℝ := fun v => if v = t then h else sel v
  have hsel' : ∀ v, ν.IsMin a (segQ Q₀ Q₁ v) L (sel' v) := by
    intro v
    by_cases hv : v = t
    · subst hv; simpa [sel'] using hh
    · simpa [sel', hv] using hsel v
  have htr : ∀ v ∈ Ioo (0 : ℝ) 1, ∑ l ∈ Finset.range L, (segQ Q₀ Q₁ v l).trace ≤ B := by
    intro v hv
    have : ∑ l ∈ Finset.range L, (segQ Q₀ Q₁ v l).trace =
        (1 - v) * ∑ l ∈ Finset.range L, (Q₀ l).trace +
          v * ∑ l ∈ Finset.range L, (Q₁ l).trace := by
      simp [segQ, Matrix.trace_add, Matrix.trace_smul, Finset.sum_add_distrib, Finset.mul_sum]
    rw [this]
    nlinarith [hv.1, hv.2]
  let l : ℝ → ℝ := fun v => ν.obj a (segQ Q₀ Q₁ v) L (sel' v)
  let s : ℝ → ℝ := fun v => dotM (cum Q₁ L - cum Q₀ L) ν.second -
    timeSum a L fun i => dotM (ν.mom a (segQ Q₀ Q₁ v) L (sel' v) (i + 1)) (dirAt Q₀ Q₁ i)
  have main := two_sided (f := fun v h => ν.obj a (segQ Q₀ Q₁ v) L h) (l := l) (s := s)
    (C := ν.radius ^ 4 * timeSum a L fun i => dotM (dirAt Q₀ Q₁ i) (dirAt Q₀ Q₁ i))
    (m := damp ν.radius B * timeSum a L fun i =>
        dotM (Z * dirAt Q₀ Q₁ i * Z) (Z * dirAt Q₀ Q₁ i * Z))
    (fun v hv => ⟨sel' v, rfl, line_first ν ha h₀ h₁ hv (hsel' v),
      line_key ν ha h₀ h₁ hv (hsel' v) hZ hZZ (htr v hv)⟩)
    (fun v _ h' => hsel' v h')
    (fun h' η => line_second ν ha h₀ h₁ h' η) t ht u hu
  have hst : sel' t = h := by simp [sel']
  have hpsi : ∀ v, ν.psi a (segQ Q₀ Q₁ v) L = dotM (cum (segQ Q₀ Q₁ v) L) ν.second - l v :=
    fun v => ν.psi_eq (hsel' v)
  have hs : s t = dotM (cum Q₁ L - cum Q₀ L) ν.second -
      timeSum a L fun i => dotM (ν.mom a (segQ Q₀ Q₁ t) L h (i + 1)) (dirAt Q₀ Q₁ i) := by
    simp only [s, hst]
  have hd : dotM (cum (segQ Q₀ Q₁ u) L) ν.second - dotM (cum (segQ Q₀ Q₁ t) L) ν.second =
      (u - t) * dotM (cum Q₁ L - cum Q₀ L) ν.second := by
    rw [cum_segQ, cum_segQ, dotM_add_left_h4, dotM_add_left_h4, dotM_smul_left_h4, dotM_smul_left_h4]
    ring
  rw [hs] at main
  rw [hpsi, hpsi]
  constructor
  · nlinarith [main.1, hd]
  · nlinarith [main.2, hd]

end SpinGlass
