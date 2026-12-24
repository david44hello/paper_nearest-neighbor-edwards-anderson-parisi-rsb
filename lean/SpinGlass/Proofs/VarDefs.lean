-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.Chain

/-! A family of tilted laws along a line of covariances. With `t = sin² θ` the covariance
`cos² θ Q⁰ + sin² θ Q¹` moves on a segment, and all coefficients are smooth in `θ`. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass

/-- The point with parameter `θ` and position `z`. -/
def pt {ι : Type} (θ : ℝ) (z : ι → ℝ) : Option ι → ℝ := fun o => o.elim θ z

/-- A Gaussian vector `z = M θ y`, `y` standard, of covariance
`cos² θ C₀ᵀ C₀ + sin² θ C₁ᵀ C₁`. The rows of the matrices belong to `y`. -/
structure Rot (ι : Type) [Fintype ι] [DecidableEq ι] where
  C₀ : ι → ι → ℝ
  C₁ : ι → ι → ℝ
  M : ℝ → ι → ι → ℝ
  cov : ∀ θ α α', ∑ β, M θ β α * M θ β α' =
    Real.cos θ ^ 2 * ∑ β, C₀ β α * C₀ β α' + Real.sin θ ^ 2 * ∑ β, C₁ β α * C₁ β α'

namespace Rot
variable {ι : Type} [Fintype ι] [DecidableEq ι] (R : Rot ι)

/-- The direction `C₁ᵀ C₁ - C₀ᵀ C₀` of the covariance. -/
def D (α α' : ι) : ℝ := ∑ β, R.C₁ β α * R.C₁ β α' - ∑ β, R.C₀ β α * R.C₀ β α'

/-- The point `(θ, M θ y)`. -/
def at' (θ : ℝ) (y : ι → ℝ) : Option ι → ℝ := pt θ (affine (R.M θ) 0 y)

/-- `sin θ cos θ`, half the speed of `t = sin² θ`. -/
def om (x : Option ι → ℝ) : ℝ := Real.sin (x none) * Real.cos (x none)

/-- `Duᵀ D Dv` for the derivatives in the position. -/
def dot (u v : (Option ι → ℝ) → ℝ) (x : Option ι → ℝ) : ℝ :=
  ∑ α, ∑ α', R.D α α' * pd (some α) u x * pd (some α') v x

/-- `D : D²u`. -/
def lap (u : (Option ι → ℝ) → ℝ) (x : Option ι → ℝ) : ℝ :=
  ∑ α, ∑ α', R.D α α' * pd (some α) (pd (some α') u) x

/-- `tr ((D D²u)²)`. -/
def tr2 (u : (Option ι → ℝ) → ℝ) (x : Option ι → ℝ) : ℝ :=
  ∑ α, ∑ β, ∑ α', ∑ β', R.D α β * pd (some β) (pd (some α') u) x *
    R.D α' β' * pd (some β') (pd (some α) u) x

/-- `∂_θ u + sin θ cos θ D : D²u`. -/
def heatOp (u : (Option ι → ℝ) → ℝ) (x : Option ι → ℝ) : ℝ := pd none u x + om x * R.lap u x

/-- The rate of the density `exp K`. -/
def rate (K : (Option ι → ℝ) → ℝ) (x : Option ι → ℝ) : ℝ := R.heatOp K x + om x * R.dot K K x

end Rot

/-- A family `X θ` of tilted laws in the coordinates `y`, whose log densities are smooth
functions `G i` and `J s` of `θ` and of the position `z = M θ y`. -/
structure Flow (ι σ : Type) [Fintype ι] [DecidableEq ι] [Fintype σ] extends Rot ι where
  X : ℝ → Chain ι σ
  L : ℕ
  a : ℕ → ℝ
  lev : ι → ℕ
  L_eq : ∀ θ, (X θ).L = L
  a_eq : ∀ θ, (X θ).a = a
  lev_eq : ∀ θ, (X θ).lev = lev
  N : ℝ → ι → ι → ℝ
  inv : ∀ θ γ β, ∑ α, M θ γ α * N θ α β = if γ = β then 1 else 0
  M_block : ∀ θ α β, lev α ≠ lev β → M θ α β = 0
  N_block : ∀ θ α β, lev α ≠ lev β → N θ α β = 0
  G : ℕ → (Option ι → ℝ) → ℝ
  G_mild : ∀ i < L, Mild ∅ (G i)
  φ : ℝ → ℝ
  φ_mild : Mild ∅ (fun x : Option ι → ℝ => φ (x none))
  h : σ → ℝ
  η : σ → ℝ
  slope : σ → ι → ℝ
  g_eq : ∀ θ, ∀ i < L, ∀ y, (X θ).g i y = G i (pt θ (affine (M θ) 0 y))
  base_eq : ∀ θ s, (X θ).base s = h s + Real.sin θ ^ 2 * η s - φ θ
  slope_eq : ∀ θ s β, (X θ).slope s β = ∑ α, M θ β α * slope s α
  dir : ∀ θ, (X θ).Direction
  dir_eq : ∀ θ α α', ∑ β, ∑ β', M θ β α * (dir θ).A β β' * M θ β' α' =
    ∑ β, C₁ β α * C₁ β α' - ∑ β, C₀ β α * C₀ β α'

namespace Flow
variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] (Y : Flow ι σ)

def c (i : ℕ) : ℝ := (Y.a i)⁻¹ - (Y.a (i + 1))⁻¹

/-- The log density of the whole law, as a function of `θ` and the position. -/
def J (s : σ) (x : Option ι → ℝ) : ℝ :=
  Y.h s + Real.sin (x none) ^ 2 * Y.η s - Y.φ (x none) + ∑ α, Y.slope s α * x (some α) -
    ∑ i ∈ Finset.range Y.L, Y.c i * Y.G i x

/-- `η + U` at the parameter `θ`. -/
def V (θ : ℝ) : Chain.Fn ι σ := fun s y => Y.η s + (Y.dir θ).U s y

end Flow
end SpinGlass
