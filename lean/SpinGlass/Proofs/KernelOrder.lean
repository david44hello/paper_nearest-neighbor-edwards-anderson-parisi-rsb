-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Proofs.KernelCopies
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.MeasureTheory.Measure.Prod
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set

namespace SpinGlass.Vector.Proofs


variable {E : Type} [AddCommGroup E] [Module ℝ E]

variable {Ω : Type} [MeasurableSpace Ω] {d : ℕ}

/-- The remaining probabilistic identities. C and D are conditional
second and mixed moments. The linear tests pair with the corresponding
old-block matrices for v,v and v,p and v,Ap and Ap,Ap. No comparison of
quadratic forms is imposed. -/
structure CopyEquations (A : FiltrationData E) (U : CopyFields Ω d) where
  C : ℕ → E
  D : ℕ → E
  vv : ℕ → E →ₗ[ℝ] ℝ
  vp : ℕ → E →ₗ[ℝ] ℝ
  va : ℕ → E →ₗ[ℝ] ℝ
  aa : ℕ → E →ₗ[ℝ] ℝ
  tracePairs : ∀ j ≤ A.n, ∀ k ≤ A.n, ∀ i < min j k,
    U.Products j k i ∧
    vv j (A.P i (C k)) = U.xx j k i ∧
    vp j (A.P i (D k)) = U.xy j k i ∧
    va j (A.P i (C k)) = U.xz j k i ∧
    aa j (A.P i (C k)) = U.zz j k i

namespace CopyEquations
variable {A : FiltrationData E} {U : CopyFields Ω d} (B : CopyEquations A U)

def energy := A.kernelPair B.vv B.C
def correction := A.kernelPair B.vp B.D
def cross := A.kernelPair B.va B.C
def traceValue := A.kernelPair B.aa B.C

theorem energy_eq : B.energy = A.weightSum U.xx := by
  rw [energy, A.expand_pair]
  exact A.weightSum_congr fun j hj k hk i hi => (B.tracePairs j hj k hk i hi).2.1

theorem correction_eq : B.correction = A.weightSum U.xy := by
  rw [correction, A.expand_pair]
  exact A.weightSum_congr fun j hj k hk i hi => (B.tracePairs j hj k hk i hi).2.2.1

theorem cross_eq : B.cross = A.weightSum U.xz := by
  rw [cross, A.expand_pair]
  exact A.weightSum_congr fun j hj k hk i hi => (B.tracePairs j hj k hk i hi).2.2.2.1

theorem trace_eq : B.traceValue = A.weightSum U.zz := by
  rw [traceValue, A.expand_pair]
  exact A.weightSum_congr fun j hj k hk i hi => (B.tracePairs j hj k hk i hi).2.2.2.2

theorem trace_nonneg : 0 ≤ B.traceValue := by
  rw [B.trace_eq]
  apply A.weightSum_nonneg
  intro j _ k _ i _
  exact integral_nonneg (fun _ => sq_nonneg _)

/-- Integrating the square of X+Y+2tZ gives the polarized estimate
at every real t, with the same cross and trace terms. -/
theorem polarized (t : ℝ) :
    0 ≤ B.energy + B.correction + 4*t*B.cross + 2*t^2*B.traceValue := by
  have hw := A.weightSum_nonneg
    (f := fun j k i => U.xx j k i + U.yy j k i + 2 * U.xy j k i +
      (4*t) * (U.xz j k i + U.yz j k i) + (4*t^2) * U.zz j k i)
    (fun j hj k hk i hi => U.plus_square (B.tracePairs j hj k hk i hi).1 t)
  have hy : A.weightSum U.yy = A.weightSum U.xx := by
    rw [show U.yy = (fun j k i => U.xx k j i) from funext fun j => funext fun k =>
      funext fun i => U.yy_swap j k i, A.weightSum_swap]
  have hz : A.weightSum U.yz = A.weightSum U.xz := by
    rw [show U.yz = (fun j k i => U.xz k j i) from funext fun j => funext fun k =>
      funext fun i => U.yz_swap j k i, A.weightSum_swap]
  rw [A.weightSum_add, A.weightSum_add, A.weightSum_add, A.weightSum_add,
    A.weightSum_mul, A.weightSum_mul, A.weightSum_add, A.weightSum_mul, hy, hz] at hw
  rw [B.energy_eq, B.correction_eq, B.cross_eq, B.trace_eq]
  linarith only [hw]

/-- The correction need not be positive. Its absolute value is bounded
by the energy, including for a terminal spin increment. -/
theorem abs_correction : |B.correction| ≤ B.energy := by
  refine abs_le.mpr ⟨by linarith only [B.polarized 0],?_⟩
  have hw := A.weightSum_nonneg
    (f := fun j k i => U.xx j k i + U.yy j k i - 2 * U.xy j k i)
    (fun j hj k hk i hi => U.minus_square (B.tracePairs j hj k hk i hi).1)
  have hy : A.weightSum U.yy = A.weightSum U.xx := by
    rw [show U.yy = (fun j k i => U.xx k j i) from funext fun j => funext fun k =>
      funext fun i => U.yy_swap j k i, A.weightSum_swap]
  rw [A.weightSum_sub, A.weightSum_add, A.weightSum_mul, hy] at hw
  rw [B.energy_eq, B.correction_eq]
  linarith only [hw]

end CopyEquations

end SpinGlass.Vector.Proofs
