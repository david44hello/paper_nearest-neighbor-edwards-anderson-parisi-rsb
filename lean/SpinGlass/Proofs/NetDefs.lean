-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Definitions
public import SpinGlass.Defs.NetworkInputs
public import SpinGlass.Defs.OneSite

/-! Working definitions for Sections 4 to 6: restricted pressures, kernels, norms over
the sites, spin pairs as points of the plane, and boxes of paths. -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass
variable {k : ℕ}

/-- The spins of `k` replicas at one site. -/
def spinVec (N : Network) (σ : Fin k → Spin N) (x : Site N) : Vec k :=
  WithLp.toLp 2 fun a => signVal (σ a x)

theorem Network.isKernel (N : Network) : IsKernel N.S := ⟨N.nonneg, N.symm, N.row⟩

/-- The four values of two Ising spins, as points of the plane. -/
def spinPairs : Set (Vec 2) := {v | ∀ a, v a = 1 ∨ v a = -1}

/-- The mass of a point, zero off the support. -/
def FiniteLaw.mass (ν : FiniteLaw k) (s : Vec k) : ℝ :=
  open Classical in if s ∈ ν.supp then ν.weight s else 0

/-- Increasing paths with values between `0` and `B I`. -/
def PathBox (B : ℝ) (q : Path k) : Prop :=
  OrderedPath q ∧ ∀ s ∈ unitTime, (B • (1 : Mat k) - q s).PosSemidef

/-- Increasing step paths with values between `0` and `B I`. -/
def GridBox (B : ℝ) (l : Grid k) : Prop :=
  l.Valid ∧ (B • (1 : Mat k) - Grid.last 0 l).PosSemidef

/-- `(d, S d)_n` for an array of matrices. -/
def matForm (N : Network) (d : Site N → Mat k) : ℝ :=
  avg N fun x => ∑ y, N.S x y * dotM (d x) (d y)

/-- `⟨p, S p⟩_n` for an array of paths. -/
def pathForm (N : Network) (p : Site N → Path k) : ℝ :=
  avg N fun x => ∑ y, N.S x y * pair (p x) (p y)

end SpinGlass
