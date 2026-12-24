-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Definitions
public import SpinGlass.Defs.OneSite

/-! The objects of Section 3: the covariance assumptions, the free energies, the
constrained one-site functional at a general law, the Hopf value, and the
Hamilton-Jacobi solution on uniform grids that defines `f^ν` in [CHI].

[CHI] is arXiv 2610.18744v1, [CX] is arXiv 2201.12732v5, [CXcones] is arXiv 2206.12537v4. -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Asymptotics
open scoped ENNReal
namespace SpinGlass
variable {k : ℕ}

/-! ### Paths -/

/-! ### The interaction and the Hamiltonian -/

/-! ### Laws -/

/-! ### Free energies at finite volume -/

/-- `F_N(t, 0)`, as displayed in the paper and in [CHI, (1.2)]. -/
def freeEnergyZero {Ω : Type} [MeasurableSpace Ω] (ξ : Mat k → ℝ)
    (X : ∀ N : ℕ, (Fin N → Vec k) → Ω → ℝ) (P : Measure Ω) (lam : Measure (Vec k))
    (N : ℕ) (t : ℝ) : ℝ :=
  -(N : ℝ)⁻¹ * ∫ ω, Real.log (∫ σ,
    Real.exp (Real.sqrt (2 * t) * X N σ ω - t * N * ξ (overlap σ σ))
      ∂Measure.pi fun _ : Fin N => lam) ∂P

/-- At the zero path the enriched free energy is the displayed one. -/
theorem stepFreeEnergy_nil {Ω : Type} [MeasurableSpace Ω] (ξ : Mat k → ℝ)
    (X : ∀ N : ℕ, (Fin N → Vec k) → Ω → ℝ) (P : Measure Ω) (lam : Measure (Vec k))
    (N : ℕ) (t : ℝ) :
    stepFreeEnergy ξ X P lam N t [] = freeEnergyZero ξ X P lam N t := by
  simp [stepFreeEnergy, freeEnergyZero, Grid.siteRecursion, siteTerminal, Grid.last, dotM]

/-! ### The constrained one-site functional -/

/-! ### Hamilton-Jacobi equations on cones of a finite-dimensional space -/

section Cones
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

end Cones

/-! ### Uniform grids and the solution `f^ν` -/

namespace UGrid
variable {K : ℕ}

/-- The inner product is the printed one. -/
theorem inner_eq (hK : 0 < K) (x y : UGrid k K) :
    inner ℝ x y = (K : ℝ)⁻¹ * ∑ j, dotM (block x j) (block y j) := by
  have hpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hsq : Real.sqrt K * Real.sqrt K = K := Real.mul_self_sqrt hpos.le
  have hterm : ∀ j, dotM (block x j) (block y j)
      = K * ∑ a, ∑ b, x.1 (j, a, b) * y.1 (j, a, b) := by
    intro j
    simp only [dotM, block, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    linear_combination (x.1 (j, a, b) * y.1 (j, a, b)) * hsq
  simp only [hterm, ← Finset.mul_sum]
  rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul, Submodule.coe_inner, PiLp.inner_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp [mul_comm]

end UGrid

/-! ### The gradient and the trial value of Proposition 3.2 -/

end SpinGlass
