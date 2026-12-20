-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Defs.Network

/-! Tests for the conditional identities, and the analytic inputs to the limit argument. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology

namespace SpinGlass

def absoluteLaw (ν : Measure Arr) := ν.map (fun r => |r 0 1|)

def Ultra (ν : Measure Arr) :=
  ∀ᵐ r ∂ν, ∀ i j k : ℕ, i ≠ j → j ≠ k → i ≠ k → min |r i j| |r j k| ≤ |r i k|

/-- Test form of conditioning on the full signed past. Indices start at zero. -/
def GG (μ : Measure ℝ) (ν : Measure Arr) :=
  ∀ (l : ℕ), 2 ≤ l → ∀ (F : Block l → ℝ) (f : ℝ → ℝ),
    boundedBorel F → boundedBorel f →
    (l : ℝ) * (∫ r, F (crop l r) * f |r 0 l| ∂ν) =
      (∫ r, F (crop l r) ∂ν) * (∫ x, f x ∂μ) +
      ∑ i ∈ Finset.range (l-1), ∫ r, F (crop l r) * f |r 0 (i+1)| ∂ν

def Coherent (ν : Measure Arr) :=
  ∀ᵐ r ∂ν, ∀ i j k : ℕ, i ≠ j → j ≠ k → i ≠ k → 0 ≤ r i j * r j k * r i k

def FlipInvariant (ν : Measure Arr) :=
  ∀ e : ℕ → Bool, ν.map (fun r i j => signVal (e i) * signVal (e j) * r i j) = ν

/-- The geometric and analytic part of the cavity argument left as inputs.
The last field requires sphere concentration before the sphere theorem applies. -/
structure Cavity (C : Cascade) (ν : Measure Arr) where
  prob : IsProbabilityMeasure ν
  gram : ∀ᵐ r ∂ν, (∀ i j, r i j = r j i) ∧ (∀ i, r i i = 1) ∧
    ∀ (k : ℕ) (v : Fin k → ℝ), 0 ≤ ∑ i, ∑ j, v i * v j * r i.val j.val
  exch : ∀ e : Equiv.Perm ℕ, ν.map (fun r i j => r (e i) (e j)) = ν
  flips : FlipInvariant ν
  radius : Arr → ℝ
  gramRadius : ∀ᵐ r ∂ν, IsLUB {u | ∃ (I : Finset ℕ) (v : ℕ → ℚ), 0 ∉ I ∧
    u = 2 * (∑ j ∈ I, (v j : ℝ) * r 0 j) -
      ∑ j ∈ I, ∑ k ∈ I, (v j : ℝ) * (v k : ℝ) * r j k} (radius r)
  range : ∀ᵐ r ∂ν, radius r ∈ Set.Icc 0 C.Q
  J : ℝ → ℝ
  value : ℝ
  scalar : ∀ s ∈ Set.Icc (0 : ℝ) C.Q, J s ≤ value
  strict : ∀ s ∈ Set.Ico (0 : ℝ) C.Q, J s < value
  integrable : Integrable (fun r => value - J (radius r)) ν
  balance : (∫ r, value - J (radius r) ∂ν) = 0
  sphere : (∀ᵐ r ∂ν, radius r = C.Q) →
    absoluteLaw ν = C.μ ∧ Ultra ν ∧ GG C.μ ν ∧ Coherent ν

/-- The extraction includes the unformalized network estimates and identification
of the conditional field laws. No convergence to a specified limit is assumed. -/
def Extraction (C : Cascade) (N : ℕ → Network) :=
  ∀ φ : ℕ → ℕ, StrictMono φ → ∃ (ψ : ℕ → ℕ) (ν : Measure Arr),
    StrictMono ψ ∧ RootLimit C.β (fun m => N (φ (ψ m))) ν ∧ Nonempty (Cavity C ν)

/-- Reconstruction on the sphere, including sign recovery. Unit diagonal
and symmetric coordinates are part of the convention for the cascade here. -/
def Reconstruction (C : Cascade) :=
  ∀ (ν : Measure Arr) (_ : Cavity C ν), absoluteLaw ν = C.μ → Ultra ν →
    GG C.μ ν → Coherent ν → ν = signed C

def FullSupport (C : Cascade) :=
  0 < C.Q ∧ C.Q < 1 ∧ C.μ.support = Set.Icc 0 C.Q

/-- For every tolerance, a continuous test can be controlled by the mean square
one-step error, plus the tolerance. The same test is used on the diagonal. -/
def Oscillation (β : ℝ) (N : ℕ → Network) {s : ℕ}
    (w : ∀ m, Selection (N m) s) (δ : ℕ → ℝ) :=
  ∀ (k : ℕ) (F : (Fin s → Block k) → ℝ), Test F →
    ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, ∀ m,
      |jointTest β (N m) (w m) F - rootTest β (N m) (diagonal F)| ≤ ε + A * δ m

def edgeError (β : ℝ) (N : Network) :=
  avg N fun x => ∑ y, N.S x y * ∫ g, ∑ σ : Spin N, ∑ τ : Spin N,
    gibbs β N g σ * gibbs β N g τ * (overlap N x σ τ - overlap N y σ τ)^2 ∂noiseLaw N

def Sync (β : ℝ) (N : ℕ → Network) :=
  Tendsto (fun m => edgeError β (N m)) atTop (𝓝 0)

def WalkEstimate (β : ℝ) (N : ℕ → Network) :=
  ∀ s D : ℕ, ∀ w : ∀ m, Selection (N m) s, (∀ m, Walks (N m) D (w m)) →
    Oscillation β N w (fun m => edgeError β (N m))

def TorusFamily (N : ℕ → Network) (L : ℕ → ℕ) :=
  ∀ m, Torus (N m) (m+1) (L m)

def TorusEstimate (β : ℝ) :=
  ∀ (N : ℕ → Network) (L : ℕ → ℕ), TorusFamily N L →
    ∀ (s D : ℕ) (x : ∀ m, Fin s → Site (N m)), (∀ m, Near (N m) D (x m)) →
      Oscillation β N (fun m => fixed (N m) (x m)) (fun m => edgeError β (N m))

def NetworkInputs (C : Cascade) :=
  ∀ N : ℕ → Network, diffuse N → Extraction C N ∧ Sync C.β N

/-- A subsequential periodic volume limit specified by all its cylinder
expectations. The subsequence may be chosen separately for each dimension. -/
def Periodic (β : ℝ) (s D : ℕ) (Z : ℕ → ∀ k, ((Fin s → Block k) → ℝ) → ℝ) :=
  ∀ d : ℕ, ∃ (N : ℕ → Network) (L : ℕ → ℕ) (x : ∀ m, Fin s → Site (N m)),
    Tendsto L atTop atTop ∧ (∀ m, Torus (N m) (d+1) (L m)) ∧
    (∀ m, Near (N m) D (x m)) ∧ ∀ (k : ℕ) (F : (Fin s → Block k) → ℝ), Test F →
      Tendsto (fun m => jointTest β (N m) (fixed (N m) (x m)) F) atTop (𝓝 (Z d k F))

def mean (C : Cascade) (f : ℝ → ℝ) := ∫ x, f x ∂C.μ
def second (C : Cascade) (f : ℝ → ℝ) := ∫ x, f x ^ 2 ∂C.μ
def shared (ν : Measure Arr) (f : ℝ → ℝ) := ∫ r, f |r 0 1| * f |r 0 2| ∂ν
def disjointPairs (ν : Measure Arr) (f : ℝ → ℝ) := ∫ r, f |r 0 1| * f |r 2 3| ∂ν

/-- The disjoint-replica test principle (including the a.e. continuity extension).
The limit on the right is a raw four-label moment. -/
def MomentTransfer (C : Cascade) :=
  ∀ (N : ℕ → Network) (f : ℝ → ℝ), admissible C f → RootLimit C.β N (signed C) →
    absoluteLaw (signed C) = C.μ →
    Tendsto (fun m => samplingMoment C.β (N m) f (uniform (N m)) 1) atTop (𝓝 (mean C f)) ∧
    Tendsto (fun m => samplingMoment C.β (N m) f (uniform (N m)) 2) atTop
      (𝓝 (disjointPairs (signed C) f))

def Translation (β : ℝ) :=
  ∀ (N : Network) (d L : ℕ), Torus N d L → ∀ (f : ℝ → ℝ), boundedBorel f →
    ∀ (x : Site N) (p : ℕ),
      samplingMoment β N f (atSite N x) p = samplingMoment β N f (uniform N) p

/-- Relabeling the three indices in the second application of the identities. -/
def Relabel (C : Cascade) :=
  ∀ f : ℝ → ℝ, boundedBorel f →
    (∫ r, f |r 0 1| ∂signed C) = mean C f ∧
    (∫ r, f |r 0 1| * f |r 0 1| ∂signed C) = second C f ∧
    (∫ r, f |r 1 2| ∂signed C) = mean C f ∧
    (∫ r, f |r 1 2| * f |r 0 3| ∂signed C) = disjointPairs (signed C) f ∧
    (∫ r, f |r 1 2| * f |r 0 1| ∂signed C) = shared (signed C) f ∧
    (∫ r, f |r 1 2| * f |r 0 2| ∂signed C) = shared (signed C) f

end SpinGlass
