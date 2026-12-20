-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.InformationTheory.KullbackLeibler.Basic

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
namespace SpinGlass.Vector

variable {k : ℕ}

abbrev Mat (k : ℕ) := Matrix (Fin k) (Fin k) ℝ
abbrev Spin (k : ℕ) := Fin k → ℝ
abbrev Path (k : ℕ) := ℝ → Mat k

def unitTime : Set ℝ := Ico 0 1
def dotM (A B : Mat k) : ℝ := ∑ i, ∑ j, A i j * B i j
def frob (A : Mat k) : ℝ := Real.sqrt (dotM A A)
def pair (q p : Path k) : ℝ := ∫ s in unitTime, dotM (q s) (p s)
def normOne (q : Path k) : ℝ := ∫ s in unitTime, frob (q s)
def normTwo (q : Path k) : ℝ := Real.sqrt (pair q q)
def normInf (q : Path k) : ℝ := sSup (frob ∘ q '' unitTime)

/-- Canonical right-continuous representatives, zero outside the time interval. -/
def OrderedPath (q : Path k) : Prop :=
  (∀ s ∉ unitTime, q s = 0) ∧
  (∀ s ∈ unitTime, ContinuousWithinAt q (Ici s) s ∧ (q s).PosSemidef) ∧
  ∀ s ∈ unitTime, ∀ r ∈ unitTime, s ≤ r → (q r - q s).PosSemidef

def Q1 (q : Path k) : Prop :=
  OrderedPath q ∧ Integrable (fun s => frob (q s)) (volume.restrict unitTime)
def Q2 (q : Path k) : Prop :=
  Q1 q ∧ Integrable (fun s => dotM (q s) (q s)) (volume.restrict unitTime)
def QInf (q : Path k) : Prop := Q2 q ∧ BddAbove (frob ∘ q '' unitTime)
def Step (q : Path k) : Prop := Q2 q ∧ (q '' unitTime).Finite
def TraceBound (q : Path k) (b : ℝ) : Prop := ∀ s ∈ unitTime, (q s).trace ≤ b
def Box (D : Mat k) (p : Path k) : Prop :=
  QInf p ∧ ∀ s ∈ unitTime, (D - p s).PosSemidef

def mix (a : ℝ) (q z : Path k) := (1-a) • q + a • z

def remAt (ψ : Path k → ℝ) (p : Path k → Path k) (q z : Path k) :=
  ψ z - ψ q - pair (z - q) (p q)

/-- Common arrays for a step path. At index i, mass i is its left endpoint,
hess i the expected spatial Hessian after that level, and moment i the
second moment of the conditional mean. The extra terminal index represents
the sampled spin. Heat terms are derivatives in increment coordinates. -/
structure StepGrid (k : ℕ) where
  levels : ℕ
  mass : ℕ → ℝ
  hess : ℕ → Mat k
  moment : ℕ → Mat k
  heatTerm : ℕ → Mat k
  start : mass 0 = 0
  finish : mass levels = 1
  increasing : ∀ i, i < levels → mass i < mass (i+1)

def StepGrid.onLevel (G : StepGrid k) (i : ℕ) (s : ℝ) : Prop :=
  i < G.levels ∧ s ∈ Ico (G.mass i) (G.mass (i+1))

/-- Input to the finite one-site recursion. The two stochastic routines are
the uncorrected root log recursion and the tilted prefix conditional mean
at the optimizing field (parameterized by a uniform random seed). -/
structure Site (k : ℕ) where
  n : ℕ
  spin : Fin n → Spin k
  distinct : Function.Injective spin
  weight : Fin n → ℝ
  pos : ∀ i, 0 < weight i
  mass : ∑ i, weight i = 1
  R : ℝ
  radius : IsGreatest (range fun i => Real.sqrt (∑ j, (spin i j)^2)) R
  root : Path k → (Fin n → ℝ) → ℝ
  last : Path k → Mat k
  last_spec : ∀ q, Step q → ∃ t ∈ unitTime, ∀ s ∈ unitTime, t ≤ s → q s = last q
  grid : Path k → StepGrid k
  mean : Path k → ℝ → ℝ → Spin k
  ψ : Path k → ℝ
  p : Path k → Path k

def Site.second (S : Site k) : Mat k :=
  ∑ i, S.weight i • Matrix.vecMulVec (S.spin i) (S.spin i)
def Site.centroid (S : Site k) : Spin k := ∑ i, S.weight i • S.spin i
def Site.cov (S : Site k) : Mat k :=
  S.second - Matrix.vecMulVec S.centroid S.centroid
def Site.stepValue (S : Site k) (q : Path k) :=
  dotM (S.last q) S.second - sInf (range fun h => S.root q h - ∑ i, S.weight i * h i)
def Site.moment (S : Site k) (q : Path k) (s : ℝ) : Mat k :=
  Matrix.of fun i j => ∫ u in unitTime, S.mean q s u i * S.mean q s u j

def compressSq (W : Mat k) (d : Path k) : ℝ :=
  ∫ s in unitTime, dotM (W * d s * W) (W * d s * W)

def damping (R b : ℝ) : ℝ := Real.exp (-32 * R^2 * b - 4 * R * Real.sqrt (2*b))
def modulus (R b : ℝ) : ℝ := damping R b / (1 + 4 * R^2 * b)

def ContinuousExtension (S : Site k) (f : Path k → ℝ) : Prop :=
  (∀ q, Step q → f q = S.stepValue q) ∧
  ∀ q, Q1 q → ∀ u : ℕ → Path k, (∀ i, Q1 (u i)) →
    Tendsto (fun i => normOne (u i - q)) atTop (𝓝 0) →
    Tendsto (fun i => f (u i)) atTop (𝓝 (f q))

/-- The trace form, the score form and the Hessian live on the same
space of directions. Only their restrictions to the finite grid are used. -/
abbrev Form (k : ℕ) := Path k →ₗ[ℝ] Path k →ₗ[ℝ] ℝ

structure SecondData (k : ℕ) where
  T : Form k
  score : Form k
  H : Form k
  symm : ∀ u v, H u v = H v u
  identity : ∀ v, H v v = T v v / 2 - score v v

/-- Quadratic estimates on a direction in the common grid. -/
def Variation (S : Site k) (b : ℝ) (J : SecondData k) (v : Path k) : Prop :=
  0 ≤ J.T v v ∧ 0 ≤ J.score v v ∧ J.T v v ≤ 4 * S.R^4 * normTwo v ^2 ∧
  (∀ W : Mat k, W.PosSemidef → W * W = S.cov →
    4 * damping S.R b * compressSq W v ≤ J.T v v) ∧
  ∃ precision energy correction : ℝ,
    0 ≤ precision ∧ precision + energy + correction ≤ J.score v v ∧
    |correction| ≤ energy ∧ energy ≤ 2 * S.R^2 * b * precision ∧
    ∀ x : ℝ, 0 ≤ energy + correction - 4*x*J.score v v + 2*x^2*J.T v v

/-- Only smooth pairs of step paths use the differentiations. All directional
tests on a segment use the same family. The two mean-value arguments may
evaluate that family at different points. -/
structure GridSegment (S : Site k) (q z : Path k) (b : ℝ) (J : ℝ → SecondData k) : Prop where
  grid : Step q ∧ Step z
  bound : 0 ≤ b ∧ TraceBound q b ∧ TraceBound z b
  valueDeriv : ∀ a ∈ Icc (0:ℝ) 1,
    HasDerivWithinAt (fun t => S.ψ (mix t q z))
      (pair (z-q) (S.p (mix a q z))) (Icc 0 1) a
  slopeDeriv : ∀ a ∈ Icc (0:ℝ) 1, ∀ x y : ℝ,
    let v := x • (z-q) + y • (S.p z - S.p q)
    HasDerivWithinAt (fun t => pair v (S.p (mix t q z)))
      ((J a).H (z-q) v) (Icc 0 1) a
  variation : ∀ a ∈ Ioo (0:ℝ) 1, ∀ x y : ℝ,
    Variation S b (J a) (x • (z-q) + y • (S.p z - S.p q))
  pairing : pair (S.p z - S.p q) (S.p z) - pair (S.p z - S.p q) (S.p q) =
    normTwo (S.p z - S.p q)^2

/-- No Hessian on singular or infinite paths is required. Only scalar
tests of values and gradients pass to their limits. -/
def GridLimit (S : Site k) (q z : Path k) (cap : Option ℝ) : Prop :=
  ∃ u v : ℕ → Path k, ∃ b : ℕ → ℝ,
    (∀ i, ∃ J, GridSegment S (u i) (v i) (b i) J) ∧
    Tendsto (fun i => normTwo (u i - q)) atTop (𝓝 0) ∧
    Tendsto (fun i => normTwo (v i - z)) atTop (𝓝 0) ∧
    Tendsto (fun i => normTwo (v i - u i)) atTop (𝓝 (normTwo (z-q))) ∧
    Tendsto (fun i => normTwo (S.p (v i) - S.p (u i))) atTop (𝓝 (normTwo (S.p z - S.p q))) ∧
    Tendsto (fun i => remAt S.ψ S.p (u i) (v i)) atTop (𝓝 (remAt S.ψ S.p q z)) ∧
    (∀ W : Mat k, Tendsto (fun i => compressSq W (v i - u i)) atTop (𝓝 (compressSq W (z-q)))) ∧
    ∀ B, cap = some B → Tendsto b atTop (𝓝 B)

def GramFactor (A : Mat k) : Prop := ∃ B : Mat k, A = B * B.conjTranspose

/-- Analytic inputs not provided by the finite-dimensional scalar argument.
The value and slope are supplied by grid limits. The step identity records
the heat differentiation and cancellation before the self-energy correction. -/
structure SiteAnalysis (S : Site k) : Prop where
  finiteInf : ∀ q, Step q → BddBelow (range fun h => S.root q h - ∑ i, S.weight i * h i)
  step : ∀ q, Step q → S.ψ q = S.stepValue q
  approx : ∀ q, Q1 q → ∃ u : ℕ → Path k, (∀ i, Step (u i)) ∧
    Tendsto (fun i => normOne (u i - q)) atTop (𝓝 0)
  first : ∀ q z, Q1 q → Q1 z →
    ∃ u : Path k, Box S.second u ∧ S.ψ z - S.ψ q = pair (z-q) u
  dual : ∀ d u : Path k, Integrable (fun s => frob (d s)) (volume.restrict unitTime) →
    Box S.second u → |pair d u| ≤ S.R^2 * normOne d
  diff : ∀ q z : Path k, Q1 q → Q1 z →
    Integrable (fun s => frob ((z-q) s)) (volume.restrict unitTime)
  rep : ∀ q, Q2 q → (∀ s ∉ unitTime, S.p q s = 0) ∧
    (∀ s ∈ unitTime, ContinuousWithinAt (S.p q) (Ici s) s ∧
      GramFactor (S.p q s) ∧ GramFactor (S.second - S.p q s)) ∧
    (∀ s ∈ unitTime, ∀ r ∈ unitTime, s ≤ r → GramFactor (S.p q r - S.p q s)) ∧
    Integrable (fun s => frob (S.p q s)) (volume.restrict unitTime) ∧
    Integrable (fun s => dotM (S.p q s) (S.p q s)) (volume.restrict unitTime) ∧
    BddAbove (frob ∘ S.p q '' unitTime)
  cover : ∀ q, Step q → ∀ s ∈ unitTime, ∃ i, (S.grid q).onLevel i s
  interval : ∀ q, Step q → ∀ i s, (S.grid q).onLevel i s →
    q s = q ((S.grid q).mass i) ∧ S.moment q s = (S.grid q).moment i
  terminal : ∀ q, Step q →
    let G := S.grid q
    G.hess G.levels = 0 ∧ G.moment G.levels = S.second
  hessian : ∀ q, Step q → ∀ i, i < (S.grid q).levels →
    let G := S.grid q
    G.hess i = G.hess (i+1) + G.mass (i+1) • (G.moment (i+1) - G.moment i)
  heat : ∀ q, Step q → ∀ i, i ≤ (S.grid q).levels →
    let G := S.grid q
    G.heatTerm i = G.hess i + G.mass i • G.moment i
  changeCoordinates : ∀ q, Step q → ∀ i s, (S.grid q).onLevel i s →
    let G := S.grid q
    (G.mass (i+1) - G.mass i) • S.p q s = G.heatTerm (i+1) - G.heatTerm i
  smoothApprox : ∀ q z, Q2 q → Q2 z → GridLimit S q z none
  boundedApprox : ∀ q z, Q2 q → Q2 z → ∀ b, TraceBound q b → TraceBound z b →
    GridLimit S q z (some b)

abbrev Law (k : ℕ) := Measure (Spin k)
def supported (μ ν : Law k) := IsProbabilityMeasure ν ∧ ν.support ⊆ μ.support
def secondLaw (ν : Law k) : Mat k :=
  Matrix.of fun i j => ∫ s, s i * s j ∂ν

/-- The free energies, reference-measure initial datum, HJ solution and
symmetric gradient of the Hamiltonian are inputs from the stochastic model.
The HJ solution is not defined by either of the variational formulas. -/
structure Flow (k : ℕ) where
  μ : Law k
  prob : IsProbabilityMeasure μ
  ball : ∀ s ∈ μ.support, ∑ i, (s i)^2 ≤ 1
  t : ℝ
  time : 0 ≤ t
  q : Path k
  path : Q2 q
  ξ : Mat k → ℝ
  grad : Mat k → Mat k
  φ : Law k → Path k → ℝ
  g : Law k → Path k → Path k
  energy : ℕ → ℝ
  solution : Law k → ℝ

def Flow.H (F : Flow k) (p : Path k) := ∫ s in unitTime, F.ξ (p s)

def Flow.pay (F : Flow k) (ν : Law k) (p z : Path k) : ℝ :=
  F.φ ν z + pair F.q p - pair z p + F.t * F.H p

/-- A lower bound is attached to a single p, uniformly over every y.
An inner infimum of minus infinity contributes no real bound. -/
def lowerSet (F : Flow k) (ν : Law k) (P Y : Path k → Prop) : Set ℝ :=
  {b | ∃ p, P p ∧ ∀ y, Y y → b ≤ F.pay ν p y}

def Hopf (F : Flow k) (ν : Law k) (v : ℝ) :=
  IsLUB (lowerSet F ν QInf QInf) v

def entropic (F : Flow k) (f : Law k → ℝ) : Set ℝ :=
  {a | ∃ ν, supported F.μ ν ∧ InformationTheory.klDiv ν F.μ ≠ ⊤ ∧
    a = (InformationTheory.klDiv ν F.μ).toReal + f ν}

def Outer (F : Flow k) : Prop :=
  ∃ f : Law k → ℝ, (∀ ν, supported F.μ ν → Hopf F ν (f ν)) ∧
    ∃ v : ℝ, Tendsto F.energy atTop (𝓝 v) ∧ IsLeast (entropic F f) v

def ProperCov (ξ : Mat k → ℝ) : Prop :=
  ∀ A B : Mat k, A.PosSemidef → B.PosSemidef →
    ξ A ≤ ξ (A+B) ∧ ∀ C : Mat k, C.PosSemidef →
      ξ (A+B) - ξ A ≤ ξ (A+C+B) - ξ (A+C)

def ConvexInitial (φ : Path k → ℝ) : Prop :=
  ∀ q z, Q2 q → Q2 z → ∀ a ∈ Icc (0:ℝ) 1,
    φ (mix a q z) ≤ (1-a) * φ q + a * φ z

/-- Unlike a path in the cone, a candidate ambient gradient need not
be monotone, positive, bounded or right-continuous. -/
def SymmetricL2 (p : Path k) : Prop :=
  AEStronglyMeasurable p (volume.restrict unitTime) ∧
  (∀ᵐ s ∂volume.restrict unitTime, (p s).IsHermitian) ∧
  Integrable (fun s => dotM (p s) (p s)) (volume.restrict unitTime)

def IsSlope (φ : Path k → ℝ) (y p : Path k) : Prop :=
  ∀ z, Q2 z → 0 ≤ φ z - φ y - (pair z p - pair y p) ∧
    φ z - φ y - (pair z p - pair y p) ≤ normTwo (z-y)^2

/-- Geometry and integrability for the cone, stated separately from
the Hamiltonian and single-site estimates. -/
structure ConeFacts (k : ℕ) : Prop where
  zero : Q2 (0 : Path k)
  mix2 : ∀ q z : Path k, Q2 q → Q2 z → ∀ a ∈ Icc (0:ℝ) 1, Q2 (mix a q z)
  mixInf : ∀ q z : Path k, QInf q → QInf z → ∀ a ∈ Icc (0:ℝ) 1, QInf (mix a q z)
  left : ∀ q z p : Path k, Q2 q → Q2 z → QInf p → ∀ a : ℝ,
    pair (mix a q z) p = (1-a)*pair q p + a*pair z p
  right : ∀ q p r : Path k, Q2 q → QInf p → QInf r → ∀ a : ℝ,
    pair q (mix a p r) = (1-a)*pair q p + a*pair q r
  segment : ∀ y z : Path k, Q2 y → Q2 z → ∀ a ∈ Icc (0:ℝ) 1,
    normTwo (mix a y z - y)^2 = a^2 * normTwo (z-y)^2
  scale : ∀ y : Path k, Q2 y → ∀ a : ℝ, 0 ≤ a → Q2 (a • y)
  scalePair : ∀ y p : Path k, Q2 y → QInf p → ∀ a : ℝ,
    pair (a • y) p = a * pair y p

/-- Inputs from the Gaussian covariance construction, finite-law
approximation, and the cited Chen–Ho–Issa and Chen–Xia results. -/
structure Evolution (F : Flow k) : Prop where
  cone : ConeFacts k
  firstVariance : ∀ A B : Mat k, A.PosSemidef → B.PosSemidef →
    ∃ V : ℝ, 0 ≤ V ∧ V = F.ξ (A+B) - F.ξ A
  mixedVariance : ∀ A B C : Mat k, A.PosSemidef → B.PosSemidef → C.PosSemidef →
    ∃ V : ℝ, 0 ≤ V ∧ V = F.ξ (A+C+B) - F.ξ (A+C) - F.ξ (A+B) + F.ξ A
  finiteApprox : ∀ ν, supported F.μ ν → ∃ S : ℕ → Site k, ∃ c : ℕ → ℝ,
    (∀ i, SiteAnalysis (S i)) ∧ ∀ q, Q2 q →
      Tendsto (fun i => (S i).ψ q - c i) atTop (𝓝 (F.φ ν q))
  chenXia : ∀ ν, supported F.μ ν → ProperCov F.ξ → ConvexInitial (F.φ ν) →
    IsLUB (lowerSet F ν QInf QInf) (F.solution ν)
  chenHoIssa : ∃ v : ℝ, Tendsto F.energy atTop (𝓝 v) ∧ IsLeast (entropic F F.solution) v

def Flow.trial (F : Flow k) (ν : Law k) (y : Path k) :=
  F.pay ν (F.g ν y) y

def Flow.gradPath (F : Flow k) (p : Path k) : Path k :=
  unitTime.indicator (fun s => F.grad (p s))
def Flow.shift (F : Flow k) (p : Path k) : Path k :=
  F.q + F.t • F.gradPath p

def Flow.gradBound (F : Flow k) (ν : Law k) :=
  sSup {r : ℝ | ∃ A : Mat k, A.PosSemidef ∧ (secondLaw ν - A).PosSemidef ∧ r = frob (F.grad A)}

def Fixed (F : Flow k) (ν : Law k) (y : Path k) :=
  y = F.shift (F.g ν y)
def Restricted (F : Flow k) (ν : Law k) (y : Path k) :=
  QInf (y - F.q) ∧ normInf (y - F.q) ≤ F.t * F.gradBound ν
def MaxOver (F : Flow k) (ν : Law k) (P : Path k → Prop) :=
  IsGreatest {a | ∃ y, Q2 y ∧ P y ∧ a = F.trial ν y} (F.solution ν)

def tie (p : Path k) := ∫ s in unitTime, s * (p s).trace
def dualLE (p r : Path k) := ∀ z, Q2 z → pair z p ≤ pair z r

/-- Analytic inputs for the single-path reduction. Compactness is stated
sequentially, together with continuity of its scalar tests. The last three
conditions are the first variation, preservation of the cone, and mean
value formula for the integrated Hamiltonian. -/
structure Selection (F : Flow k) (ν : Law k) : Prop where
  slopeLimits : ∀ y, Q2 y → Box (secondLaw ν) (F.g ν y) ∧
    ∃ S : ℕ → Site k, ∃ c : ℕ → ℝ,
      (∀ i, SiteAnalysis (S i) ∧ (S i).R^4 ≤ 1) ∧
      ∀ z, Q2 z → Tendsto (fun i => (S i).ψ z - c i) atTop (𝓝 (F.φ ν z)) ∧
        Tendsto (fun i => pair (z-y) ((S i).p y)) atTop
          (𝓝 (pair z (F.g ν y) - pair y (F.g ν y)))
  ambientLeft : ∀ q z p : Path k, Q2 q → Q2 z → SymmetricL2 p → ∀ a : ℝ,
    pair (mix a q z) p = (1-a)*pair q p + a*pair z p
  ambientScale : ∀ y p : Path k, Q2 y → SymmetricL2 p → ∀ a : ℝ,
    pair (a • y) p = a * pair y p
  separates : ∀ p r : Path k, SymmetricL2 p → QInf r →
    (∀ z, Q2 z → pair z p = pair z r) → p =ᵐ[volume.restrict unitTime] r
  density : ∀ p, QInf p → ∀ z, Q2 z →
    ∃ u : ℕ → Path k, (∀ i, QInf (u i)) ∧
      Tendsto (fun i => F.pay ν p (u i)) atTop (𝓝 (F.pay ν p z))
  rankOne : ∀ p, QInf p → ¬ Box (secondLaw ν) p →
    ∃ z, Q2 z ∧ ∃ b : ℝ, b < pair z p ∧ ∀ r, Box (secondLaw ν) r → pair z r ≤ b
  compact : ∀ u : ℕ → Path k, (∀ i, Box (secondLaw ν) (u i)) →
    ∃ p, Box (secondLaw ν) p ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun i => tie (u (σ i))) atTop (𝓝 (tie p)) ∧
      ∀ z, Q2 z → Tendsto (fun i => F.pay ν (u (σ i)) z) atTop (𝓝 (F.pay ν p z))
  strict : ∀ p r : Path k, QInf p → QInf r → dualLE p r → p ≠ r → tie p < tie r
  derivative : ∀ p r, Box (secondLaw ν) p → Box (secondLaw ν) r →
    HasDerivWithinAt (fun a => F.t * F.H (mix a p r))
      ((pair (F.shift p) r - pair F.q r) - (pair (F.shift p) p - pair F.q p)) (Ici 0) 0
  gradientMaximum : IsGreatest
    {r : ℝ | ∃ A : Mat k, A.PosSemidef ∧ (secondLaw ν - A).PosSemidef ∧ r = frob (F.grad A)}
    (F.gradBound ν)
  admissible : ProperCov F.ξ → ∀ p, Box (secondLaw ν) p →
    Q2 (F.shift p) ∧ Restricted F ν (F.shift p)
  mean : ProperCov F.ξ → ∀ p r, Box (secondLaw ν) p → Box (secondLaw ν) r →
    ∃ u, Q2 u ∧ F.H r - F.H p = pair u r - pair u p

end SpinGlass.Vector
