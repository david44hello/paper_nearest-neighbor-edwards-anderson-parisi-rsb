-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Defs.OneSite

/-! Smooth functions of finitely many real coordinates, all of whose derivatives
grow at most exponentially in a chosen set `W` of coordinates and are bounded in
the others. With `W = univ` integrations by parts against a Gaussian are exact. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass

/-- The standard Gaussian law on `ι → ℝ`. -/
def stdG (ι : Type) [Fintype ι] : Measure (ι → ℝ) := Measure.pi fun _ => gaussianReal 0 1

instance (ι : Type) [Fintype ι] : IsProbabilityMeasure (stdG ι) := by
  unfold stdG; infer_instance

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The partial derivative in the coordinate `α`. -/
def pd (α : ι) (f : (ι → ℝ) → ℝ) (y : ι → ℝ) : ℝ := fderiv ℝ f y (Pi.single α 1)

def Grow (W : Finset ι) (f : (ι → ℝ) → ℝ) : Prop :=
  ∃ C : ℝ, ∀ y, |f y| ≤ C * Real.exp (C * ∑ α ∈ W, |y α|)

def RegN (W : Finset ι) : ℕ → ((ι → ℝ) → ℝ) → Prop
  | 0, f => Continuous f ∧ Grow W f
  | n + 1, f => ContDiff ℝ 1 f ∧ Grow W f ∧ ∀ α, RegN W n (pd α f)

/-- All derivatives of all orders exist and grow at most exponentially in `W`. -/
def Reg (W : Finset ι) (f : (ι → ℝ) → ℝ) : Prop := ∀ n, RegN W n f

/-- The derivatives of order at least one are regular. -/
def Mild (W : Finset ι) (f : (ι → ℝ) → ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ ∀ α, Reg W (pd α f)

/-- Tame functions: exponential growth in all coordinates. -/
abbrev Tame (f : (ι → ℝ) → ℝ) : Prop := Reg Finset.univ f

/-- The image point of an affine map given by a matrix. -/
def affine (A : κ → ι → ℝ) (b : ι → ℝ) (y : κ → ℝ) : ι → ℝ := fun α => b α + ∑ β, A β α * y β

end SpinGlass
