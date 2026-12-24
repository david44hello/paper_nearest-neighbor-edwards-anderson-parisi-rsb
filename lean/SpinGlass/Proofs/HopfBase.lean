-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Defs.HopfInputs

/-! Working definitions for the proofs of Section 3. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
namespace SpinGlass
variable {k : ℕ}

/-- Square-integrable matrix fields on the time interval. -/
def L2P (p : Path k) : Prop := ∀ i j, MemLp (fun s => p s i j) 2 (volume.restrict unitTime)

/-- The path with value `v vᵀ` from time `a` on, and `0` before. -/
def tailPath (v : Vec k) (a : ℝ) : Path k := (Ico a 1).indicator fun _ => outer v v

/-- The path `s ↦ s I`. -/
def rampPath (k : ℕ) : Path k := unitTime.indicator fun s => s • (1 : Mat k)

/-- The path `s ↦ ∇ξ(p(s))`. -/
def gradPath (ξ : Mat k → ℝ) (p : Path k) : Path k :=
  unitTime.indicator fun s => gradSym ξ (p s)

/-- `ξ` is smooth and has the two monotonicities on positive semidefinite matrices. -/
structure XiGood (ξ : Mat k → ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) fun x : Fin k → Fin k → ℝ => ξ (Matrix.of x)
  mono : ∀ A B : Mat k, A.PosSemidef → B.PosSemidef → ξ A ≤ ξ (A + B)
  super : ∀ A B C : Mat k, A.PosSemidef → B.PosSemidef → C.PosSemidef →
    ξ (A + B) + ξ (A + C) ≤ ξ (A + B + C) + ξ A

/-- What the later steps use about `φ_ν`. -/
structure PhiGood (ν : Measure (Vec k)) : Prop where
  zero : phi ν 0 = 0
  lip : ∀ q q', Q1 q → Q1 q' → |phi ν q - phi ν q'| ≤ normOne (q - q')
  mono : ∀ q q', Q2 q → Q2 q' → PathDual (q - q') → phi ν q' ≤ phi ν q
  slope : ∀ y, Q2 y → ∃ p, OrderedPath p ∧
    (∀ s ∈ unitTime, (secondMoment ν - p s).PosSemidef) ∧ IsSlope ν y p

/-- `V` is at most the inner infimum of the Hopf formula at `p`. -/
def InnerGE (ξ : Mat k → ℝ) (ν : Measure (Vec k)) (t : ℝ) (q : Path k) (V : ℝ)
    (p : Path k) : Prop :=
  ∀ y, Q2 y → V ≤ trialValue ξ ν t q y p

end SpinGlass
