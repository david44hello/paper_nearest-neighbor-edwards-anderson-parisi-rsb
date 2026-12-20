-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Symmetric stochastic variance profiles and finite, unperturbed Gibbs observations. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology

namespace SpinGlass

structure Network where
  n : ℕ
  positive : 0 < n
  S : Fin n → Fin n → ℝ
  nonneg : ∀ x y, 0 ≤ S x y
  symm : ∀ x y, S x y = S y x
  row : ∀ x, ∑ y, S x y = 1

abbrev Site (N : Network) := Fin N.n
abbrev Spin (N : Network) := Site N → Bool
abbrev Noise (N : Network) := Site N × Site N → ℝ

def diffuse (N : ℕ → Network) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ x y, (N m).S x y ≤ ε

def avg (N : Network) (v : Site N → ℝ) : ℝ := (∑ x, v x) / N.n

def smooth (N : Network) (v : Site N → ℝ) (x : Site N) := ∑ y, N.S x y * v y

def sq (N : Network) (v : Site N → ℝ) := avg N (fun x => v x ^ 2)

def noiseLaw (N : Network) : Measure (Noise N) :=
  Measure.pi (fun _ : Site N × Site N => gaussianReal 0 1)

def signVal (b : Bool) : ℝ := if b then 1 else -1

def energy (β : ℝ) (N : Network) (g : Noise N) (σ : Spin N) : ℝ :=
  β * ∑ x, ∑ y, if x < y then Real.sqrt (N.S x y) * g (x,y) *
    signVal (σ x) * signVal (σ y) else 0

def gibbs (β : ℝ) (N : Network) (g : Noise N) (σ : Spin N) : ℝ :=
  Real.exp (energy β N g σ) / ∑ τ : Spin N, Real.exp (energy β N g τ)

def overlap (N : Network) (x : Site N) (σ τ : Spin N) :=
  smooth N (fun y => signVal (σ y) * signVal (τ y)) x

abbrev Arr := ℕ → ℕ → ℝ
abbrev Block (k : ℕ) := Fin k → Fin k → ℝ

def crop (k : ℕ) (r : Arr) : Block k :=
  fun i j => if i < j then r i.val j.val else 0

def localBlock {k : ℕ} (N : Network) (x : Site N) (σ : Fin k → Spin N) : Block k :=
  fun i j => if i < j then overlap N x (σ i) (σ j) else 0

/-- Finite-dimensional law of a signed cascade, with a fresh sign per vertex. -/
structure Cascade where
  β : ℝ
  lowTemp : 1 < β
  μ : Measure ℝ
  prob : IsProbabilityMeasure μ
  Q : ℝ
  U : Measure Arr
  cascadeProb : IsProbabilityMeasure U
  nonnegative : ∀ᵐ r ∂U, ∀ i j, 0 ≤ r i j ∧ r i j ≤ 1
  marginal : U.map (fun r => r 0 1) = μ
  exchangeable : ∀ e : Equiv.Perm ℕ, U.map (fun r i j => r (e i) (e j)) = U
  /-- The scalar Parisi functional for the covariance β²s²/2 is an external input. -/
  parisi : ℝ → Measure ℝ → ℝ
  onUnit : μ (Set.Icc 0 1) = 1
  minimizing : ∀ π : Measure ℝ, IsProbabilityMeasure π → π (Set.Icc 0 1) = 1 →
    parisi β μ ≤ parisi β π
  signs : Measure (ℕ → Bool)
  fair : ∀ (k : ℕ) (e : Fin k → Bool),
    signs {w | ∀ i : Fin k, w i.val = e i} = (2 : ENNReal)⁻¹ ^ k

def signed (C : Cascade) : Measure Arr :=
  (C.U.prod C.signs).map fun z i j =>
    signVal (z.2 i) * signVal (z.2 j) * z.1 i j

def Test {A : Type} [TopologicalSpace A] (f : A → ℝ) :=
  Continuous f ∧ ∃ B : ℝ, ∀ x, |f x| ≤ B

def boundedBorel {A : Type} [MeasurableSpace A] (f : A → ℝ) :=
  Measurable f ∧ ∃ B : ℝ, ∀ x, |f x| ≤ B

def admissible (C : Cascade) (f : ℝ → ℝ) :=
  boundedBorel f ∧ ∀ᵐ x ∂C.μ, ContinuousAt f x

def oneTest (β : ℝ) (N : Network) {k : ℕ} (x : Site N) (F : Block k → ℝ) :=
  ∫ g, ∑ σ : Fin k → Spin N, (∏ i, gibbs β N g (σ i)) *
    F (localBlock N x σ) ∂noiseLaw N

def rootTest (β : ℝ) (N : Network) {k : ℕ} (F : Block k → ℝ) :=
  avg N (fun x => oneTest β N x F)

def limitTest (ν : Measure Arr) {k : ℕ} (F : Block k → ℝ) :=
  ∫ r, F (crop k r) ∂ν

def RootLimit (β : ℝ) (N : ℕ → Network) (ν : Measure Arr) : Prop :=
  ∀ (k : ℕ) (F : Block k → ℝ), Test F →
    Tendsto (fun m => rootTest β (N m) F) atTop (𝓝 (limitTest ν F))

/-- Products of conditional cylinder tests are tested on disjoint replica
blocks. A common block size suffices by ignoring unused coordinates. -/
def mixed (s k : ℕ) (F : Fin s → Block k → ℝ) (b : Block (s*k)) : ℝ :=
  ∏ i, F i (fun a d => b (finProdFinEquiv (i,a)) (finProdFinEquiv (i,d)))

def RootLaws (β : ℝ) (N : ℕ → Network) (ν : Measure Arr) : Prop :=
  ∀ (s k : ℕ) (F : Fin s → Block k → ℝ), (∀ i, Test (F i)) →
    Tendsto (fun m => rootTest β (N m) (mixed s k F)) atTop (𝓝 (limitTest ν (mixed s k F)))

/-- A law on finite lists of sites, sampled independently of replicas and disorder. -/
abbrev Selection (N : Network) (s : ℕ) := (Fin s → Site N) → ℝ

def jointTest (β : ℝ) (N : Network) {s k : ℕ} (w : Selection N s)
    (F : (Fin s → Block k) → ℝ) :=
  ∑ x : Fin s → Site N, w x * ∫ g, ∑ σ : Fin k → Spin N, (∏ i, gibbs β N g (σ i)) *
    F (fun j => localBlock N (x j) σ) ∂noiseLaw N

def diagonal {s k : ℕ} (F : (Fin s → Block k) → ℝ) (b : Block k) := F (fun _ => b)

def jointMixed (s k : ℕ) (F : Fin s → Block k → ℝ)
    (b : Fin s → Block (s*k)) : ℝ :=
  ∏ i, F i (fun a d => b i (finProdFinEquiv (i,a)) (finProdFinEquiv (i,d)))

def JointLimit (β : ℝ) (N : ℕ → Network) {s : ℕ}
    (w : ∀ m, Selection (N m) s) (ν : Measure Arr) : Prop :=
  ∀ (k : ℕ) (F : (Fin s → Block k) → ℝ), Test F →
    Tendsto (fun m => jointTest β (N m) (w m) F) atTop (𝓝 (limitTest ν (diagonal F)))

def JointLaws (β : ℝ) (N : ℕ → Network) {s : ℕ}
    (w : ∀ m, Selection (N m) s) (ν : Measure Arr) : Prop :=
  ∀ (k : ℕ) (F : Fin s → Block k → ℝ), (∀ i, Test (F i)) →
    Tendsto (fun m => jointTest β (N m) (w m) (jointMixed s k F)) atTop
      (𝓝 (limitTest ν (mixed s k F)))

def step (N : Network) : ℕ → Site N → Site N → ℝ
  | 0 => fun x y => if x = y then 1 else 0
  | t+1 => fun x y => ∑ z, step N t x z * N.S z y

def Walks (N : Network) {s : ℕ} (D : ℕ) (w : Selection N s) : Prop :=
  ∃ p : Site N → Selection N s, (∀ x y, 0 ≤ p x y) ∧
    (∀ x, ∑ y, p x y = 1) ∧ (∀ y, w y = avg N (fun x => p x y)) ∧
    ∀ (i : Fin s) x z,
      (∑ y, if y i = z then p x y else 0) ≤ ∑ t ∈ Finset.range (D+1), step N t x z

def Torus (N : Network) (d L : ℕ) : Prop :=
  0 < d ∧ 3 ≤ L ∧ ∃ e : Site N ≃ (Fin d → Fin L), ∀ x y,
    N.S x y = if (∃ i, (∀ j, j ≠ i → e x j = e y j) ∧
      (((e x i).val + 1) % L = (e y i).val ∨ ((e y i).val + 1) % L = (e x i).val))
    then 1 / (2 * (d : ℝ)) else 0

def Near (N : Network) {s : ℕ} (D : ℕ) (x : Fin s → Site N) : Prop :=
  ∀ i j, ∃ t ≤ D, 0 < step N t (x i) (x j)

open Classical in
def fixed (N : Network) {s : ℕ} (x : Fin s → Site N) : Selection N s :=
  fun y => if y = x then 1 else 0

def condMean (β : ℝ) (N : Network) (f : ℝ → ℝ) (x : Site N) (g : Noise N) : ℝ :=
  ∑ σ : Spin N, ∑ τ : Spin N, gibbs β N g σ * gibbs β N g τ * f |overlap N x σ τ|

def samplingMoment (β : ℝ) (N : Network) (f : ℝ → ℝ) (w : Site N → ℝ) (p : ℕ) :=
  ∑ x, w x * ∫ g, condMean β N f x g ^ p ∂noiseLaw N

def envVar (β : ℝ) (N : Network) (f : ℝ → ℝ) (w : Site N → ℝ) :=
  samplingMoment β N f w 2 - samplingMoment β N f w 1 ^ 2

def uniform (N : Network) : Site N → ℝ := fun _ => 1 / (N.n : ℝ)

def atSite (N : Network) (x : Site N) : Site N → ℝ := fun y => if y = x then 1 else 0

end SpinGlass
