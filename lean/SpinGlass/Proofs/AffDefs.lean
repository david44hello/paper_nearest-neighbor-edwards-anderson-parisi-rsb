-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.NetDefs
public import SpinGlass.Proofs.RecDefs

/-! Definitions for Section 4: Gaussian fields on a countable set with a random weight, the
system enriched by a cascade, and the covariances of a network. Every Hamiltonian is
corrected by half of its variance. The states of the system without cascade are numbered
by `Fin k`. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Aff

/-! ### Gaussian fields on a countable set -/
section Fields
variable {S Ω : Type} [MeasurableSpace S] [MeasurableSpace Ω]

/-- A centered Gaussian family with covariance `D`. -/
structure GaussField (P : Measure Ω) (g : Ω → S → ℝ) (D : S → S → ℝ) : Prop where
  meas : ∀ s, Measurable fun ω => g ω s
  symm : ∀ s s', D s s' = D s' s
  psd : ∀ (t : Finset S) (a : S → ℝ), 0 ≤ ∑ s ∈ t, ∑ s' ∈ t, a s * a s' * D s s'
  law : ∀ (t : Finset S) (a : S → ℝ), P.map (fun ω => ∑ s ∈ t, a s * g ω s) =
    gaussianReal 0 (∑ s ∈ t, ∑ s' ∈ t, a s * a s' * D s s').toNNReal

/-- `y g_s - y² D_ss / 2`. -/
def wick (D : S → S → ℝ) (y : ℝ) (g : S → ℝ) (s : S) : ℝ := y * g s - y ^ 2 * D s s / 2

/-- `log ∫ exp h dμ`. -/
def logMean (μ : Measure S) (h : S → ℝ) : ℝ := Real.log (∫ s, Real.exp (h s) ∂μ)

open Classical in
/-- The law with density `exp h / ∫ exp h dμ`, and a point mass where this is not a probability. -/
def boost [Nonempty S] (μ : Measure S) (h : S → ℝ) : ProbabilityMeasure S :=
  if hp : IsProbabilityMeasure (μ.tilted h) then ⟨μ.tilted h, hp⟩
  else ⟨Measure.dirac (Classical.arbitrary S), inferInstance⟩

/-- The mean of `f` over `l` independent samples. -/
def samples (μ : Measure S) (l : ℕ) (f : (Fin l → S) → ℝ) : ℝ :=
  ∫ s, f s ∂Measure.pi fun _ : Fin l => μ

end Fields

/-! ### The enriched system -/

/-- The exponent `m + 1` of the cascade: the exponent of the points below depth `m`. -/
def times (c : FiniteLevels) (m : ℕ) : ℝ := if h : m + 1 < c.r + 2 then c.m ⟨m + 1, h⟩ else 1

/-- The mass `w_j` of the level `j`. -/
def mass (c : FiniteLevels) (j : ℕ) : ℝ := times c j - if j = 0 then 0 else times c (j - 1)

/-- The cascade of depth `r` with equal masses `1 / (r + 1)`. -/
def uniform (r : ℕ) : FiniteLevels where
  r := r
  m := fun j => (j : ℝ) / (r + 1)
  first := by simp
  last := by
    have : (r : ℝ) + 1 ≠ 0 := by positivity
    simp [this]
  mono := fun i j h => by
    have : (i : ℝ) < j := by exact_mod_cast h
    exact div_lt_div_of_pos_right this (by positivity)
  q := fun j => ⟨(j : ℝ) / (r + 1), by positivity, by
    have : (j : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp j.2
    rw [div_le_one (by positivity)]
    linarith⟩
  levels := fun i j h => by
    have : (i : ℝ) < j := by exact_mod_cast h
    exact Subtype.mk_lt_mk.mpr (div_lt_div_of_pos_right this (by positivity))

section Cascade
variable (c : FiniteLevels) {k : ℕ}

/-- One Gaussian vector for each vertex: a depth and a finite list of children. -/
abbrev Marks (c : FiniteLevels) (k : ℕ) := Fin c.r × List ℕ → Vec k
/-- The exponential variables of the cascade and the marks. -/
abbrev World (c : FiniteLevels) (k : ℕ) := FiniteLevels.Env × Marks c k
/-- A leaf of the cascade and a state. -/
abbrev Joint (c : FiniteLevels) (k : ℕ) := c.Leaf × Fin k

/-- Independent centered marks, with covariance `Q m` at depth `m + 1`. -/
def marksLaw (Q : ℕ → Mat k) : Measure (Marks c k) :=
  Measure.infinitePi fun z : Fin c.r × List ℕ => gauss (Q z.1)

def worldLaw (Q : ℕ → Mat k) : Measure (World c k) := FiniteLevels.envLaw.prod (marksLaw c Q)

/-- The sum of the marks on the way to the leaf, at the given state. -/
def field (ω : Marks c k) (s : Joint c k) : ℝ :=
  ∑ m : Fin c.r, ω (m, c.ancestor s.1 (m + 1)) s.2

/-- `Q_0 + ... + Q_{j-1}`. -/
def tot (Q : ℕ → Mat k) (j : ℕ) : Mat k := ∑ l ∈ Finset.range j, Q l

/-- The covariance of the field. -/
def treeCov (Q : ℕ → Mat k) (s s' : Joint c k) : ℝ := tot Q (c.meet s.1 s'.1) s.2 s'.2

/-- The Hamiltonian, corrected by half of its variance. -/
def ham (Q : ℕ → Mat k) (ω : Marks c k) (s : Joint c k) : ℝ :=
  field c ω s - tot Q c.r s.2 s.2 / 2

/-- The cascade weights times the counting measure on the states. -/
def leafBase (e : FiniteLevels.Env) : Measure (Joint c k) :=
  (c.leafLaw e : Measure c.Leaf).prod Measure.count

/-- The logarithm of the partition function. -/
def logPart (Q : ℕ → Mat k) (z : World c k) : ℝ := logMean (leafBase c z.1) (ham c Q z.2)

/-- `𝔼 log ∑ v_α exp H`. -/
def Phi (Q : ℕ → Mat k) : ℝ := ∫ z, logPart c Q z ∂worldLaw c Q

/-- The Gibbs measure. -/
def gibbsAt [NeZero k] (Q : ℕ → Mat k) (z : World c k) : ProbabilityMeasure (Joint c k) :=
  boost (leafBase c z.1) (ham c Q z.2)

/-- The law of a sequence of replicas, all randomness integrated. -/
def replicaLaw [NeZero k] (Q : ℕ → Mat k) : Measure (ℕ → Joint c k) :=
  (worldLaw c Q).bind fun z => Measure.infinitePi fun _ : ℕ => (gibbsAt c Q z : Measure (Joint c k))

/-- `P (J = j, σ⁰ = i, σ¹ = i')`, divided by the mass of the level `j`. -/
def pairMass [NeZero k] (Q : ℕ → Mat k) (j : ℕ) : Mat k := Matrix.of fun i i' =>
  (replicaLaw c Q).real {s | (c.meet (s 0).1 (s 1).1 : ℕ) = j ∧ (s 0).2 = i ∧ (s 1).2 = i'} /
    mass c j

/-- `log ∑ exp x_i`. -/
def lse (x : Vec k) : ℝ := Real.log (∑ i, Real.exp (x i))

/-- The function which the recursion starts with. -/
def start (Q : ℕ → Mat k) (x : Vec k) : ℝ := Real.log (∑ i, Real.exp (x i - tot Q c.r i i / 2))

end Cascade

/-! ### Step paths with numbered levels -/

/-- Increasing matrices `0 = u 0 ≤ u 1 ≤ ... ≤ u r ≤ B`, constant after `r`. -/
structure Steps (r : ℕ) (B : ℝ) (u : ℕ → Mat 2) : Prop where
  zero : u 0 = 0
  inc : ∀ m, (u (m + 1) - u m).PosSemidef
  rest : ∀ m, r ≤ m → u m = u r
  top : (B • (1 : Mat 2) - u r).PosSemidef

/-- The list of the step path with the value `u (m + 1)` from time `times c m` on. -/
def gridOf (c : FiniteLevels) (u : ℕ → Mat 2) : Grid 2 :=
  List.ofFn fun m : Fin c.r => (times c m, u (m + 1))

/-- `[p, q] = ∑ w_j p_j : q_j`. -/
def stepPair (c : FiniteLevels) (p q : ℕ → Mat 2) : ℝ :=
  ∑ j ∈ Finset.range (c.r + 1), mass c j * dotM (p j) (q j)

/-! ### Covariances of a network -/
section Network
variable (N : Network) {k : ℕ}

/-- `(S q)_x` for matrices at the sites. -/
def actM (q : Site N → Mat 2) (x : Site N) : Mat 2 := ∑ y, N.S x y • q y

/-- `(S u)_x` for step paths at the sites. -/
def actS (u : Site N → ℕ → Mat 2) (x : Site N) (m : ℕ) : Mat 2 := actM N (fun y => u y m) x

/-- The matrix `U_x = σ_x τ_xᵀ` of two states. -/
def ovl (v : Fin k → Site N → Vec 2) (i j : Fin k) (x : Site N) : Mat 2 := outer (v i x) (v j x)

/-- `2 n H(U)`, the covariance of the interaction, with the diagonal. -/
def timeKer (β : ℝ) (v : Fin k → Site N → Vec 2) : Mat k := Matrix.of fun i j =>
  β ^ 2 / 2 * ∑ x, dotM (ovl N v i j x) (actM N (ovl N v i j) x)

/-- `2 ∑ q_x : U_x`, the covariance of the independent fields at the sites. -/
def siteKer (v : Fin k → Site N → Vec 2) (q : Site N → Mat 2) : Mat k := Matrix.of fun i j =>
  2 * ∑ x, dotM (q x) (ovl N v i j x)

/-- The covariances at time `t` for the paths `S u`, without perturbation. -/
def netQ (β : ℝ) (v : Fin k → Site N → Vec 2) (t : ℝ) (u : Site N → ℕ → Mat 2) (m : ℕ) : Mat k :=
  (if m = 0 then t • timeKer N β v else 0) +
    siteKer N v fun x => actS N u x (m + 1) - actS N u x m

/-- The local overlap matrix `(S U^*)_x` of two states of the enriched system. -/
def rowOver (c : FiniteLevels) (v : Fin k → Site N → Vec 2) (x : Site N) (s s' : Joint c k) :
    Mat 2 :=
  if (c.meet s.1 s'.1 : ℕ) = 0 then 0 else actM N (ovl N v s.2 s'.2) x

/-- The four pairs of observables: three quadratic forms of the local overlap with the depth,
and for the skew part the trace with the squared modulus of `A₀₀ + A₁₁ + i (A₀₁ - A₁₀)`. -/
def pairOf (c : FiniteLevels) (v : Fin k → Site N → Vec 2) (x : Site N) (g : Fin 4)
    (s s' : Joint c k) : ℝ × ℝ :=
  let A := rowOver N c v x s s'
  let d : ℝ := (c.meet s.1 s'.1 : ℕ) / c.r
  if g = 0 then (A 0 0, d) else if g = 1 then (A 1 1, d) else
    if g = 2 then ((A 0 0 + A 0 1 + A 1 0 + A 1 1) / 4, d) else
      ((A 0 0 + A 1 1) / 2, ((A 0 0 + A 1 1) ^ 2 + (A 0 1 - A 1 0) ^ 2) / 4)

/-- `x^p y^q`. -/
def mono (p q : ℕ) (z : ℝ × ℝ) : ℝ := z.1 ^ p * z.2 ^ q

/-- The conditional mean of `U_x` given that two replicas meet at depth `j`, zero for `j = 0`. -/
def slopeAt (c : FiniteLevels) [NeZero k] (v : Fin k → Site N → Vec 2) (Q : ℕ → Mat k)
    (x : Site N) (j : ℕ) : Mat 2 :=
  if j = 0 then 0 else ∑ i, ∑ i', pairMass c Q (min j c.r) i i' • ovl N v i i' x

/-- `(p, S q)_n` for arrays of step paths. -/
def stepForm (c : FiniteLevels) (p q : Site N → ℕ → Mat 2) : ℝ :=
  avg N fun x => stepPair c (p x) (actS N q x)

end Network
end SpinGlass.Aff
