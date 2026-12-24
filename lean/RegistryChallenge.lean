-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import Mathlib

/-! # Parisi's replica symmetry breaking for nearest-neighbor Edwards--Anderson spin glasses in high dimension
The definitions, 18 compared theorems and seven short lemmas that the definitions need. This file imports Mathlib only and has open proofs, the library in `SpinGlass/` proves the theorems.
* **Theorem 1.1** is `cascade_exists`, `uniform_root`, `bounded_walks`, `torus_sites`, `volume_first`, `absolute_overlap`, `ultrametric`, `conditional_overlap`, `variance_root` and `variance_torus`. Its hypothesis `Cited` collects 13 public results of cited papers and no step of this paper. One of them, `ProfilePressure`, is [Goel, Theorem 2.1], from an earlier public paper of the same author.
* **Theorem 2.1** is `path_convexity` with `covariance_span`. It has no hypothesis from another paper.
* **Theorem 3.1** is `hopf_formula` and **Proposition 3.2** is `single_maximum`. Their hypotheses are public results of H.-B. Chen, F.-H. Ho and V. Issa (`CHI_...`) and of H.-B. Chen and J. Xia (`CX_...`), stated below. The limits that define their free energy and `φ_ν` exist by `step_limits`.
* Three sentences of the abstract are `regular_graphs`, `not_self_averaging` and `pair_estimate` (Proposition 5.1). -/
@[expose] public section

noncomputable section
open MeasureTheory Filter Topology Set
namespace SpinGlass
abbrev Mat (k : ℕ) := Matrix (Fin k) (Fin k) ℝ
abbrev Vec (k : ℕ) := EuclideanSpace ℝ (Fin k)
/-- Only the values on `[0,1)` matter. Paths of the cone vanish elsewhere. -/
abbrev Path (k : ℕ) := ℝ → Mat k
variable {k : ℕ}
def unitTime : Set ℝ := Ico 0 1
/-- The Frobenius pairing `A : B = tr (Aᵀ B)`. -/
def dotM (A B : Mat k) : ℝ := ∑ i, ∑ j, A i j * B i j
def frob (A : Mat k) : ℝ := Real.sqrt (dotM A A)
def pair (q p : Path k) : ℝ := ∫ s in unitTime, dotM (q s) (p s)
def normOne (q : Path k) : ℝ := ∫ s in unitTime, frob (q s)
def normTwo (q : Path k) : ℝ := Real.sqrt (pair q q)
/-- Nondecreasing right-continuous paths of positive semidefinite matrices, in the Loewner order. -/
def OrderedPath (q : Path k) : Prop := (∀ s ∉ unitTime, q s = 0) ∧ (∀ s ∈ unitTime, ContinuousWithinAt q (Ici s) s ∧ (q s).PosSemidef) ∧ ∀ s ∈ unitTime, ∀ r ∈ unitTime, s ≤ r → (q r - q s).PosSemidef
/-- Integrable paths of the cone. -/
def Q1 (q : Path k) : Prop := OrderedPath q ∧ IntegrableOn (fun s => frob (q s)) unitTime
/-- Square-integrable paths of the cone. -/
def Q2 (q : Path k) : Prop := Q1 q ∧ IntegrableOn (fun s => dotM (q s) (q s)) unitTime
def TraceBound (q : Path k) (b : ℝ) : Prop := ∀ s ∈ unitTime, (q s).trace ≤ b
/-- `∫ |W d(r) W|² dr`. -/
def compressSq (W : Mat k) (d : Path k) : ℝ := ∫ s in unitTime, dotM (W * d s * W) (W * d s * W)
/-- Matrix `x yᵀ` of two vectors. -/
def outer (x y : Vec k) : Mat k := Matrix.of fun i j => x i * y j
end SpinGlass
end

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass
variable {k : ℕ}
/-- A probability on a finite subset of `ℝ^k`, with its exact support. -/
structure FiniteLaw (k : ℕ) where
  supp : Finset (Vec k)
  weight : Vec k → ℝ
  pos : ∀ s ∈ supp, 0 < weight s
  total : ∑ s ∈ supp, weight s = 1
namespace FiniteLaw
variable (ν : FiniteLaw k)
theorem nonempty : ν.supp.Nonempty := by
  sorry
/-- The largest norm of a spin. -/
def radius : ℝ := ν.supp.sup' ν.nonempty fun s => ‖s‖
/-- The second moment `D_ν`. -/
def second : Mat k := ∑ s ∈ ν.supp, ν.weight s • outer s s
def centroid : Vec k := ∑ s ∈ ν.supp, ν.weight s • s
/-- The covariance `V`. -/
def cov : Mat k := ν.second - outer ν.centroid ν.centroid
/-- `ν h`. -/
def field (h : Vec k → ℝ) : ℝ := ∑ s ∈ ν.supp, ν.weight s * h s
/-- The terminal function `log ∑ exp (h_s + s · x)`, with counting measure. -/
def terminal (h : Vec k → ℝ) (x : Vec k) : ℝ := Real.log (∑ s ∈ ν.supp, Real.exp (h s + inner ℝ s x))
/-- The mean of the spin at terminal position `x`. -/
def spinMean (h : Vec k → ℝ) (x : Vec k) : Vec k := (∑ s ∈ ν.supp, Real.exp (h s + inner ℝ s x))⁻¹ • ∑ s ∈ ν.supp, Real.exp (h s + inner ℝ s x) • s
end FiniteLaw
/-- The centered Gaussian law of covariance `Q`, for positive semidefinite `Q`. -/
def gauss (Q : Mat k) : Measure (Vec k) := multivariateGaussian 0 Q
/-- One step of the recursion, with exponent `a` and increment covariance `Q`. At `a = 0` it is the ordinary mean. -/
def logStep (a : ℝ) (Q : Mat k) (f : Vec k → ℝ) (x : Vec k) : ℝ := if a = 0 then ∫ z, f (x + z) ∂gauss Q
  else a⁻¹ * Real.log (∫ z, Real.exp (a * f (x + z)) ∂gauss Q)
/-- The mean of `g` after one increment, under the law tilted by `exp (a f)`. -/
def tiltStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (Q : Mat k) (f : Vec k → ℝ) (g : Vec k → E) (x : Vec k) : E := (∫ z, Real.exp (a * f (x + z)) ∂gauss Q)⁻¹ • ∫ z, Real.exp (a * f (x + z)) • g (x + z) ∂gauss Q
/-- A step path is a list of pairs `(a_i, q_i)` with `Grid.Valid`: it has the value `q_i` from time `a_i` until the next time of the list, and it vanishes before the first. -/
abbrev Grid (k : ℕ) := List (ℝ × Mat k)
/-- Admissible lists after time `t` and value `p`. -/
def Grid.After : ℝ → Mat k → Grid k → Prop
  | _, _, [] => True
  | t, p, (a, q) :: l => t < a ∧ a < 1 ∧ (q - p).PosSemidef ∧ Grid.After a q l
/-- Times `0 ≤ a_1 < a_2 < ... < 1`, values `0 ≤ q_1 ≤ q_2 ≤ ...`. -/
def Grid.Valid : Grid k → Prop
  | [] => True
  | (a, q) :: l => 0 ≤ a ∧ a < 1 ∧ q.PosSemidef ∧ Grid.After a q l
/-- The value at time `s`, starting from the value `p`. -/
def Grid.valueAt : Mat k → Grid k → ℝ → Mat k
  | p, [], _ => p
  | p, (a, q) :: l, s => if s < a then p else Grid.valueAt q l s
def Grid.path (l : Grid k) : Path k := unitTime.indicator (Grid.valueAt 0 l)
/-- The last value `q_L`. -/
def Grid.last : Mat k → Grid k → Mat k
  | p, [] => p
  | _, (_, q) :: l => Grid.last q l
/-- The number of increments up to time `s`. -/
def Grid.index : Grid k → ℝ → ℕ
  | [], _ => 0
  | (a, _) :: l, s => if s < a then 0 else Grid.index l s + 1
/-- The recursion `F_L, ..., F_0`. The increment at `(a, q)` has exponent `a` and covariance twice the increment of the path. -/
def Grid.recursion (f : Vec k → ℝ) : Mat k → Grid k → Vec k → ℝ
  | _, [] => f
  | p, (a, q) :: l => logStep a ((2 : ℝ) • (q - p)) (Grid.recursion f q l)
/-- The conditional mean of the terminal vector `m`, given the position after the increments that precede the list. -/
def Grid.condMean (f : Vec k → ℝ) (m : Vec k → Vec k) : Mat k → Grid k → Vec k → Vec k
  | _, [] => m
  | p, (a, q) :: l => tiltStep a ((2 : ℝ) • (q - p)) (Grid.recursion f q l) (Grid.condMean f m q l)
/-- The second moment of the conditional mean after `i` more increments. -/
def Grid.moment (f : Vec k → ℝ) (m : Vec k → Vec k) : ℕ → Mat k → Grid k → Vec k → Vec k →L[ℝ] Vec k
  | i + 1, p, (a, q) :: l => tiltStep a ((2 : ℝ) • (q - p)) (Grid.recursion f q l) (Grid.moment f m i q l)
  | _, p, l => fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (outer (Grid.condMean f m p l x) (Grid.condMean f m p l x))
namespace FiniteLaw
variable (ν : FiniteLaw k)
/-- `F_0(0) - ν h`. -/
def objective (l : Grid k) (h : Vec k → ℝ) : ℝ := Grid.recursion (ν.terminal h) 0 l 0 - ν.field h
/-- `ψ_ν` on a step path: `q_L : D_ν - inf_h (F_0(0) - ν h)`. -/
def stepValue (l : Grid k) : ℝ := dotM (Grid.last 0 l) ν.second - ⨅ h : Vec k → ℝ, ν.objective l h
/-- The second moment of the conditional spin mean at time `s`, for the field `h`. -/
def spinMoment (l : Grid k) (h : Vec k → ℝ) (s : ℝ) : Mat k := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
    (Grid.moment (ν.terminal h) (ν.spinMean h) (Grid.index l s) 0 l 0)
/-- Continuity for the `L¹` norm on integrable paths. -/
def L1Continuous (f : Path k → ℝ) : Prop := ∀ q, Q1 q → ∀ u : ℕ → Path k, (∀ i, Q1 (u i)) → Tendsto (fun i => normOne (u i - q)) atTop (𝓝 0) → Tendsto (fun i => f (u i)) atTop (𝓝 (f q))
end FiniteLaw
/-- `ψ(q') - ψ(q) - ⟨p, q' - q⟩`. -/
def remainder (ψ : Path k → ℝ) (p : Path k) (q q' : Path k) : ℝ := ψ q' - ψ q - pair p (q' - q)
/-- The coefficient of the lower bound in Theorem 2.1. -/
def modulus (R b : ℝ) : ℝ := Real.exp (-32 * R ^ 2 * b - 4 * R * Real.sqrt (2 * b)) / (1 + 4 * R ^ 2 * b)
end SpinGlass
end

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
namespace SpinGlass
/-- A symmetric matrix `S` with nonnegative entries and row sums one on a finite nonempty set of sites. Diagonal entries are allowed. -/
structure Network where
  n : ℕ
  positive : 0 < n
  S : Fin n → Fin n → ℝ
  nonneg : ∀ x y, 0 ≤ S x y
  symm : ∀ x y, S x y = S y x
  row : ∀ x, ∑ y, S x y = 1
abbrev Site (N : Network) := Fin N.n
abbrev Spin (N : Network) := Site N → Bool
/-- One number per ordered pair. The energy uses only the pairs `x < y`. -/
abbrev Noise (N : Network) := Site N × Site N → ℝ
/-- The largest entry tends to zero along the sequence. -/
def diffuse (N : ℕ → Network) : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ x y, (N m).S x y ≤ ε
/-- Independent standard Gaussian variables. -/
def noiseLaw (N : Network) : Measure (Noise N) := Measure.pi (fun _ : Site N × Site N => gaussianReal 0 1)
def signVal (b : Bool) : ℝ := if b then 1 else -1
/-- `β ∑_{x<y} √S_xy g_xy σ_x σ_y`. The diagonal of `S` does not enter. -/
def energy (β : ℝ) (N : Network) (g : Noise N) (σ : Spin N) : ℝ := β * ∑ x, ∑ y, if x < y then Real.sqrt (N.S x y) * g (x,y) * signVal (σ x) * signVal (σ y) else 0
/-- The Gibbs weight of a configuration. -/
def gibbs (β : ℝ) (N : Network) (g : Noise N) (σ : Spin N) : ℝ := Real.exp (energy β N g σ) / ∑ τ : Spin N, Real.exp (energy β N g τ)
theorem gibbs_sum (β : ℝ) (N : Network) (g : Noise N) : ∑ σ, gibbs β N g σ = 1 := by
  sorry
/-- The Gibbs measure `G_S` for a given disorder. -/
def gibbsLaw (β : ℝ) (N : Network) (g : Noise N) : ProbabilityMeasure (Spin N) := ⟨∑ σ, ENNReal.ofReal (gibbs β N g σ) • Measure.dirac σ, ⟨by
    have h : ∀ σ ∈ Finset.univ, 0 ≤ gibbs β N g σ := fun σ _ =>
      div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
    simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg h, gibbs_sum, ENNReal.ofReal_one]⟩⟩
/-- Independent samples `σ⁰, σ¹, …` from the Gibbs measure in the same disorder. -/
def replicas (β : ℝ) (N : Network) (g : Noise N) : ProbabilityMeasure (ℕ → Spin N) := ⟨Measure.infinitePi fun _ => (gibbsLaw β N g : Measure (Spin N)), inferInstance⟩
/-- `R_x = ∑_y S_xy σ_y τ_y`. -/
def siteOverlap (N : Network) (x : Site N) (σ τ : Spin N) : ℝ := ∑ y, N.S x y * (signVal (σ y) * signVal (τ y))
theorem siteOverlap_mem (N : Network) (x : Site N) (σ τ : Spin N) : siteOverlap N x σ τ ∈ Set.Icc (-1 : ℝ) 1 := by
  sorry
/-- The pairs `a < b` of replica labels. -/
abbrev Pair := {p : ℕ × ℕ // p.1 < p.2}
/-- The compact product of the off-diagonal intervals `[-1,1]`. -/
abbrev Arr := Pair → Set.Icc (-1 : ℝ) 1
/-- The array `R_x = (R_x^{ab})_{a<b}` of a sequence of replicas. -/
def localArray (N : Network) (x : Site N) (σ : ℕ → Spin N) : Arr := fun p => ⟨siteOverlap N x (σ p.1.1) (σ p.1.2), siteOverlap_mem N x _ _⟩
/-- `𝒬_x`: the conditional law of `R_x` given the disorder and the site. -/
def samplingLaw (β : ℝ) (N : Network) (x : Site N) (g : Noise N) : ProbabilityMeasure Arr := (replicas β N g).map (localArray N x)
/-- `𝔼 F(R_{x_1}, …, R_{x_s})` at given sites, with the same replicas at each site. -/
def arrayMean (β : ℝ) (N : Network) {s : ℕ} (x : Fin s → Site N)
    (F : (Fin s → Arr) → ℝ) : ℝ := ∫ g, ∫ σ, F (fun i => localArray N (x i) σ) ∂(replicas β N g : Measure (ℕ → Spin N))
    ∂noiseLaw N
/-- `𝔼 Φ(𝒬_{x_1}, …, 𝒬_{x_s})` at given sites, in the same disorder. -/
def lawMean (β : ℝ) (N : Network) {s : ℕ} (x : Fin s → Site N)
    (Φ : (Fin s → ProbabilityMeasure Arr) → ℝ) : ℝ := ∫ g, Φ (fun i => samplingLaw β N (x i) g) ∂noiseLaw N
/-- `⟨f(|R_x^{12}|)⟩`, the mean over two independent samples for a given disorder. -/
def pairMean (β : ℝ) (N : Network) (f : ℝ → ℝ) (x : Site N) (g : Noise N) : ℝ := ∑ σ : Spin N, ∑ τ : Spin N, gibbs β N g σ * gibbs β N g τ * f |siteOverlap N x σ τ|
/-- Mean over a uniform root. -/
def avg (N : Network) (v : Site N → ℝ) : ℝ := (∑ x, v x) / N.n
/-- The law of the uniform root. -/
def rootLaw (N : Network) : Measure (Site N) := (N.n : ENNReal)⁻¹ • Measure.count
/-- `t` steps of the walk with transition matrix `S`. -/
def step (N : Network) : ℕ → Site N → Site N → ℝ
  | 0 => fun x y => if x = y then 1 else 0
  | t+1 => fun x y => ∑ z, step N t x z * N.S z y
/-- Weights of a random list of `s` sites, chosen without looking at disorder and spins. -/
abbrev Selection (N : Network) (s : ℕ) := (Fin s → Site N) → ℝ
/-- A condition on the law `w` of `s` sites that holds if they are reached from a uniform root by at most `D` steps of the `S`-walk. Given the root `x`, the list has a law `p x`, and the law of site number `i` is at most the sum of the laws of the walk from `x` at the times `0, …, D`. This holds however the walks depend on each other and however the times are chosen, and time 0 gives the root itself. -/
def Walks (N : Network) {s : ℕ} (D : ℕ) (w : Selection N s) : Prop := ∃ p : Site N → Selection N s, (∀ x y, 0 ≤ p x y) ∧ (∀ x, ∑ y, p x y = 1) ∧ (∀ y, w y = avg N (fun x => p x y)) ∧ ∀ (i : Fin s) x z,
      (∑ y, if y i = z then p x y else 0) ≤ ∑ t ∈ Finset.range (D+1), step N t x z
/-- Nearest neighbors on `(ℤ/Lℤ)^d`: one coordinate changes by one modulo `L`. -/
def TorusAdj {d L : ℕ} (p q : Fin d → Fin L) : Prop := ∃ i, (∀ j, j ≠ i → p j = q j) ∧ (((p i).val + 1) % L = (q i).val ∨ ((q i).val + 1) % L = (p i).val)
theorem TorusAdj.comm {d L : ℕ} (p q : Fin d → Fin L) : TorusAdj p q ↔ TorusAdj q p := by
  sorry
open Classical in
/-- Each site has `2d` neighbors when `L ≥ 3`. -/
theorem torus_degree {d L : ℕ} (hL : 3 ≤ L) (p : Fin d → Fin L) : (Finset.univ.filter fun q => TorusAdj p q).card = 2 * d := by
  sorry
/-- The coordinates of a site of the torus. -/
def coords (d L : ℕ) : Fin (L ^ d) ≃ (Fin d → Fin L) := finFunctionFinEquiv.symm
open Classical in
/-- The nearest-neighbor torus `(ℤ/Lℤ)^d`, `L ≥ 3`, with `S_xy = 1/(2d)` on each edge. -/
def torus (d L : ℕ) (hd : 0 < d) (hL : 3 ≤ L) : Network where
  n := L ^ d
  positive := pow_pos (Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL) d
  S x y := if TorusAdj (coords d L x) (coords d L y) then 1 / (2 * (d : ℝ)) else 0
  nonneg x y := by split_ifs <;> positivity
  symm x y := by simp only [TorusAdj.comm (coords d L x)]
  row x := by
    rw [(coords d L).sum_comp fun q => if TorusAdj (coords d L x) q then 1 / (2 * (d : ℝ)) else 0,
      ← Finset.sum_filter, Finset.sum_const, torus_degree hL, nsmul_eq_mul]
    have : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    push_cast
    field_simp
/-- Mutual graph distances at most `D`: a walk of `t ≤ D` steps leads from one site to the other. -/
def Near (N : Network) {s : ℕ} (D : ℕ) (x : Fin s → Site N) : Prop := ∀ i j, ∃ t ≤ D, 0 < step N t (x i) (x j)
end SpinGlass
end

/-! The Parisi measure of the zero-field SK model with covariance `ξ(s) = β²s²/2`, the Ruelle probability cascade of a probability on `[0,1]`, the signed array `R_*` and its random sampling law `𝒬_*`.
Sources. [ALoverlap] is Aronow and Lopatto, arXiv 2609.17442v1. The functional is (2.1) and (2.4) there, with `κ(q) = ξ'(q) = β²q` and field zero. The cascade is the construction at the start of Section 7.1 there: for a finitely supported measure by Poisson points on a tree, and "RPCs for general `μ` are obtained as limits of such finite-level cascades" (Section 1.1 there). -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace SpinGlass
/-- Overlap levels `q ∈ [0,1]`. -/
abbrev Level := Set.Icc (0 : ℝ) 1

/-! ### The Parisi functional -/
/-- The distribution function `α_ν(s) = ν([0,s])`. -/
def cdf (ν : ProbabilityMeasure Level) (s : ℝ) : ℝ := (ν : Measure Level).real {q | (q : ℝ) ≤ s}
/-- The Cole--Hopf step with exponent `m` over a time interval on which the Gaussian increment has variance `v ≥ 0`. At `m = 0` it is the ordinary mean. -/
def hopf (m v : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := if m = 0 then ∫ z, f (x + z) ∂gaussianReal 0 v.toNNReal
  else m⁻¹ * Real.log (∫ z, Real.exp (m * f (x + z)) ∂gaussianReal 0 v.toNNReal)
/-- The solution of the Parisi equation for a step function: start with `log (2 cosh x)` at time `s + k h` and go back to time `s` in `k` steps of length `h ≥ 0`, on each step with the exponent `α_ν` at its left end. -/
def stepSolution (β : ℝ) (ν : ProbabilityMeasure Level) (h : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, _ => fun x => Real.log (2 * Real.cosh x)
  | k+1, s => hopf (cdf ν s) (β ^ 2 * h) (stepSolution β ν h k (s + h))
/-- `Φ_ν(t,x)`, the solution of the Parisi equation `∂_t Φ = -(β²/2) (Φ_xx + α_ν Φ_x²)` (at jumps of `α_ν` with one-sided limits), `Φ(1,x) = log (2 cosh x)`, for `0 ≤ t ≤ 1`. It is the limit over the dyadic grids of `[t,1]`. The values increase with the grid, since the exponent at the left end is the smallest one, and they are at most `log (2 cosh x) + β²(1-t)/2`, so the limit is a finite supremum. -/
def Phi (β : ℝ) (ν : ProbabilityMeasure Level) (t x : ℝ) : ℝ := ⨆ n : ℕ, stepSolution β ν ((1 - t) / 2 ^ n) (2 ^ n) t x
/-- The Parisi functional `Φ_ν(0,0) - ½ ∫ q ξ''(q) α_ν(q) dq` with `ξ(q) = β²q²/2`. -/
def parisi (β : ℝ) (ν : ProbabilityMeasure Level) : ℝ := Phi β ν 0 0 - β ^ 2 / 2 * ∫ q in (0 : ℝ)..1, q * cdf ν q
/-- `μ` is the Parisi measure of the zero-field SK model at inverse temperature `β > 0`: it minimizes the functional over all probabilities on `[0,1]`. -/
def IsParisiMeasure (β : ℝ) (μ : ProbabilityMeasure Level) : Prop := ∀ ν : ProbabilityMeasure Level, parisi β μ ≤ parisi β ν

/-! ### Independent samples from a random law -/
/-- The law of `(x, v⁰, v¹, …)` when `x` has law `P` and, given `x`, the `vⁱ` are independent samples from `p x`, for measurable `p`. -/
def sampled {X E : Type*} [MeasurableSpace X] [MeasurableSpace E] (P : Measure X)
    (p : X → ProbabilityMeasure E) : Measure (X × (ℕ → E)) := P.bind fun x => (Measure.infinitePi fun _ : ℕ => (p x : Measure E)).map (Prod.mk x)

/-! ### Cascades with finitely many levels -/
/-- The data of a finitely supported probability `∑_j (m_{j+1} - m_j) δ_{q_j}`, `0 ≤ j ≤ r`, with `0 = m_0 < m_1 < ⋯ < m_{r+1} = 1` and `0 ≤ q_0 < ⋯ < q_r ≤ 1`. So `m_{j+1}` is the mass of `[0,q_j]`. -/
structure FiniteLevels where
  r : ℕ
  m : Fin (r + 2) → ℝ
  first : m 0 = 0
  last : m (Fin.last (r + 1)) = 1
  mono : StrictMono m
  q : Fin (r + 1) → Level
  levels : StrictMono q
namespace FiniteLevels
variable (c : FiniteLevels)
/-- The measure `∑_j (m_{j+1} - m_j) δ_{q_j}`. -/
def measure : ProbabilityMeasure Level := ⟨∑ j : Fin (c.r + 1), ENNReal.ofReal (c.m j.succ - c.m j.castSucc) • Measure.dirac (c.q j), ⟨by
    have h : ∀ j ∈ (Finset.univ : Finset (Fin (c.r + 1))), 0 ≤ c.m j.succ - c.m j.castSucc :=
      fun j _ => sub_nonneg.mpr (c.mono j.castSucc_lt_succ).le
    have hs : ∀ n (f : Fin (n + 1) → ℝ),
        ∑ j : Fin n, (f j.succ - f j.castSucc) = f (Fin.last n) - f 0 := by
      intro n
      induction n with
      | zero => intro f; simp
      | succ n ih =>
        intro f
        rw [Fin.sum_univ_castSucc]
        have := ih fun i => f i.castSucc
        simp only [Fin.succ_castSucc, Fin.succ_last, Fin.castSucc_zero] at this ⊢
        rw [this]
        ring
    simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg h, hs, c.first, c.last, sub_zero, ENNReal.ofReal_one]⟩⟩
/-- Leaves of the tree of depth `r` in which every vertex has the children `0, 1, 2, …`. -/
abbrev Leaf := Fin c.r → ℕ
/-- One number for each vertex, that is for each finite list of children. -/
abbrev Env := List ℕ → ℝ
/-- Independent exponential variables of mean one at the vertices. -/
def envLaw : Measure Env := Measure.infinitePi fun _ : List ℕ => expMeasure 1
/-- The ancestor of the leaf `α` at depth `j`. -/
def ancestor (α : c.Leaf) (j : ℕ) : List ℕ := (List.ofFn α).take j
/-- The point on the edge from depth `j` to depth `j+1` on the way to the leaf `α`. At each vertex of depth `j` the points on the edges to its children `0, 1, 2, …` are the points, in decreasing order, of a Poisson process on `(0,∞)` with intensity `m x^{-1-m} dx`, `m = m_{j+1}`. This process has `x^{-m}` points above `x` in the mean, so its points in decreasing order are `Γ_i^{-1/m}`, where `Γ_i` is the sum of the first `i+1` independent exponential variables. -/
def point (e : Env) (α : c.Leaf) (j : Fin c.r) : ℝ := (∑ k ∈ Finset.range (α j + 1), e (c.ancestor α j ++ [k])) ^ (-(c.m j.succ.castSucc)⁻¹)
/-- The weight `v_α` of a leaf before normalization: the product of the points on its path. -/
def rawWeight (e : Env) (α : c.Leaf) : ℝ≥0∞ := ENNReal.ofReal (∏ j, c.point e α j)
open Classical in
/-- The cascade weights `v_α / ∑_β v_β`, as a law on the leaves. The sum of all `v_α` is almost surely positive and finite; on the null set where this fails we put a point mass. -/
def leafLaw (e : Env) : ProbabilityMeasure c.Leaf := if h : IsProbabilityMeasure (Measure.sum fun α : c.Leaf => ((∑' γ, c.rawWeight e γ)⁻¹ * c.rawWeight e α) • Measure.dirac α) then ⟨_, h⟩
  else ⟨Measure.dirac fun _ => 0, inferInstance⟩
/-- `α ∧ β`, the length of the common initial segment of two leaves, at most `r`. -/
def meet (α γ : c.Leaf) : Fin (c.r + 1) := ⟨Nat.findGreatest (fun j => ∀ l : Fin c.r, l.val < j → α l = γ l) c.r, Nat.lt_succ_of_le (Nat.findGreatest_le c.r)⟩
/-- A level in `[0,1]` as a point of `[-1,1]`. -/
def embed (q : Level) : Set.Icc (-1 : ℝ) 1 := ⟨q, by linarith [q.2.1], q.2.2⟩
/-- The overlaps `U_ab = q_{α^a ∧ α^b}` of a sequence of leaves. -/
def leafArray (α : ℕ → c.Leaf) : Arr := fun p => embed (c.q (c.meet (α p.1.1) (α p.1.2)))
/-- The law of the overlap array of independent samples from a given cascade. -/
def quenched (e : Env) : ProbabilityMeasure Arr := ProbabilityMeasure.map ⟨Measure.infinitePi fun _ : ℕ => (c.leafLaw e : Measure c.Leaf), inferInstance⟩ c.leafArray
theorem measurable_quenched : Measurable fun e => (c.quenched e : Measure Arr) := by
  sorry
instance : IsProbabilityMeasure envLaw := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  unfold envLaw
  infer_instance
/-- The law of the overlap array `U` of the cascade with finitely many levels. -/
def law : ProbabilityMeasure Arr := ⟨envLaw.bind fun e => (c.quenched e : Measure Arr), isProbabilityMeasure_bind c.measurable_quenched.aemeasurable
      (Eventually.of_forall fun _ => inferInstance)⟩
end FiniteLevels

/-! ### General cascades and the signed array -/
/-- Cascades with finitely many levels whose measures tend weakly to `μ`. -/
def toward (μ : ProbabilityMeasure Level) : Filter FiniteLevels := comap FiniteLevels.measure (𝓝 μ)
instance : Nonempty (ProbabilityMeasure Arr) := ⟨⟨Measure.dirac fun _ => ⟨0, by norm_num, by norm_num⟩, inferInstance⟩⟩
/-- `ℒ_μ`, the law of the nonnegative overlap array `U` of the Ruelle probability cascade of `μ`: the weak limit of the laws of finite-level cascades as their measures tend weakly to `μ`. The limit exists and is `c.law` for `μ = c.measure`, see `cascade_exists` in `SpinGlass/Paper/Main.lean`. -/
def cascadeLaw (μ : ProbabilityMeasure Level) : ProbabilityMeasure Arr := limUnder (toward μ) FiniteLevels.law
def fairCoin : ProbabilityMeasure Bool := ⟨(2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false), ⟨by
    simp only [Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
    rw [one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩⟩
/-- Independent uniform signs, one for each replica. -/
def fairSigns : ProbabilityMeasure (ℕ → Bool) := ⟨Measure.infinitePi fun _ => (fairCoin : Measure Bool), inferInstance⟩
theorem sign_mul_mem (a b : Bool) (u : Set.Icc (-1 : ℝ) 1) : signVal a * signVal b * u ∈ Set.Icc (-1 : ℝ) 1 := by
  sorry
/-- The array `(ε_a ε_b r_ab)`. -/
def signFlip (ε : ℕ → Bool) (r : Arr) : Arr := fun p => ⟨signVal (ε p.1.1) * signVal (ε p.1.2) * r p, sign_mul_mem _ _ _⟩
/-- The law of `(ε_a ε_b r_ab)` when `r` has the law `L` and the signs `ε` are uniform and independent of each other and of `r`. -/
def addSigns (L : ProbabilityMeasure Arr) : ProbabilityMeasure Arr := (L.prod fairSigns).map fun z => signFlip z.2 z.1
/-- The law of `R_*`, with `R_*^{ab} = ε_a ε_b U_ab`. -/
def signedLaw (μ : ProbabilityMeasure Level) : ProbabilityMeasure Arr := addSigns (cascadeLaw μ)
/-- `𝔼 Φ(𝒬_*)` for continuous `Φ`, where `𝒬_*` is the random sampling law of `R_*` given the cascade, with fresh signs in each sample. For a cascade with finitely many levels `𝒬_*` is the law of `(ε_a ε_b U_ab)` when only the weights of the leaves are given. In general the law of `𝒬_*` on the space of probability laws is again the weak limit over finite-level cascades. This is the conditional law in Section 1.1 of [ALoverlap]: there `𝒬_*` is the law of the array of independent samples from the directing measure, so its law is determined by the mixed moments `𝔼 ∏ 𝒬_*(F_i)`, which are the means of `∏ F_i` on disjoint blocks of labels under the law of `R_*`, and these pass to the limit. -/
def samplingMean (μ : ProbabilityMeasure Level) (Φ : ProbabilityMeasure Arr → ℝ) : ℝ := limUnder (toward μ) fun c => ∫ e, Φ (addSigns (c.quenched e)) ∂FiniteLevels.envLaw

/-! ### Reading an array -/
/-- The absolute value of an overlap, as a level. -/
def magnitude (u : Set.Icc (-1 : ℝ) 1) : Level := ⟨|(u : ℝ)|, abs_nonneg _, abs_le.mpr u.2⟩
/-- The entry `r_ab` for all `a, b`, with `r_ab = r_ba` and `r_aa = 1`. -/
def entry (r : Arr) (a b : ℕ) : ℝ := if h : a < b then r ⟨(a, b), h⟩ else if h : b < a then r ⟨(b, a), h⟩ else 1
/-- The pair of the first replica and replica number `a + 2` of the paper, that is of the labels `0` and `a + 1` here. -/
def rowPair (a : ℕ) : Pair := ⟨(0, a + 1), a.succ_pos⟩
/-- The signed overlaps of the first `l` samples. -/
def past (l : ℕ) (r : Arr) : {p : Pair // p.1.2 < l} → Set.Icc (-1 : ℝ) 1 := fun p => r p

/-! ### The variance formula -/
/-- The limit `(1/3) (∫ f² dμ - (∫ f dμ)²)` in the variance formula. -/
def thirdVariance (μ : ProbabilityMeasure Level) (f : ℝ → ℝ) : ℝ := (∫ q, f q ^ 2 ∂(μ : Measure Level) - (∫ q, f q ∂(μ : Measure Level)) ^ 2) / 3
/-- Bounded Borel functions which are continuous on `[0,1]` at `μ`-almost every point. -/
def VarianceTest (μ : ProbabilityMeasure Level) (f : ℝ → ℝ) : Prop := Measurable f ∧ (∃ B, ∀ q, |f q| ≤ B) ∧ ∀ᵐ q : Level ∂(μ : Measure Level), ContinuousWithinAt f (Set.Icc 0 1) (q : ℝ)
end SpinGlass
end

/-! Results of other papers which the proof of Theorem 1.1 (Sections 4 to 6) cites and which
are hypotheses here, one proposition for each. No step of the proof of the paper itself is listed here.
[ALoverlap] P. M. Aronow, P. Lopatto, Overlap structure of mixed even p-spin models, arXiv 2609.17442v1. [ALgraph] P. M. Aronow, P. Lopatto, The Parisi formula for the Edwards--Anderson model in the high-dimensional limit, Hexagon 2610.00155v1. [DM] T. Dominguez, J.-C. Mourrat, Statistical mechanics of mean-field disordered systems, arXiv 2311.08976v2. [Lop] P. Lopatto, Full replica symmetry breaking in the Sherrington--Kirkpatrick model, arXiv 2607.11756v4. [PanDS] D. Panchenko, On the Dovbysh--Sudakov representation result, arXiv 0905.1524v1. [PanUltra] D. Panchenko, The Parisi ultrametricity conjecture, arXiv 1112.1003v2. [Goel] D. Goel, Parisi's replica symmetry breaking proved for fixed-range spin glasses in high dimensions, Hexagon 2612.03654. AN EARLIER PUBLIC PAPER OF THE SAME AUTHOR.
[ALoverlap] treats mixtures `ξ(q) = ∑ b_p² q^p` over even `p` and a field `h`. Only the case `ξ(q) = β²q²/2`, `h = 0` is used, and only this case is stated. Then `κ(q) = ξ'(q) = β²q`. The Hamiltonian there sums over ordered pairs with the diagonal. It differs from the energy of the profile `S_xy = 1/N` by a random constant with mean zero that does not depend on the spins, so Gibbs measure and mean pressure are the same.
Citations in Sections 4 to 6 without an entry here, because the paper repeats the argument for its own objects or uses only a construction: [ALgraph, Lemmas 4.9, 4.10, 4.12] for the enriched system, the synchronization of overlap matrices (Panchenko, arXiv 1512.04441v2 Theorem 4, 1512.00370v3 Section 6, 1310.6679v2 Lemma 2 and Theorem 4), [ALoverlap, Section 3.1 and Lemma 3.3] for the split paths, [ALoverlap, Lemmas 4.1 and 4.3 to 4.5, Proposition 4.6 and Section 8.2], [Goel, Lemmas 3.1 and 5.2 and Section 5.4]. They are
proved in this library. Three more results of these papers are not needed as hypotheses
here: [PanUltra, Theorem 1], [Lop, Lemma 2.3] and [ALgraph, (4.8)]. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass
/-- The order of differentiability of `C^∞` functions. -/
abbrev smooth : WithTop ℕ∞ := ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### Pressures -/
/-- `p_S(β,h) = n⁻¹ 𝔼 log ∑_σ exp (β H_S(σ) + h ∑_x σ_x)`. -/
def pressure (β h : ℝ) (N : Network) : ℝ := (∫ g, Real.log (∑ σ : Spin N, Real.exp (energy β N g σ + h * ∑ x, signVal (σ x)))
    ∂noiseLaw N) / N.n
/-- The profile `S_xy = 1/n` on `n` sites, the Sherrington--Kirkpatrick model. -/
def meanField (n : ℕ) (hn : 0 < n) : Network where
  n := n
  positive := hn
  S _ _ := 1 / (n : ℝ)
  nonneg _ _ := by positivity
  symm _ _ := rfl
  row _ := by
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp [this]
/-- [Goel, Theorem 2.1], an earlier public paper of the same author. "Write `P_SK` for the limiting pressure with `K_ij = 1/n`. Theorem 2.1. For every compact set of parameters `(β,h) ∈ [0,∞) × ℝ`, `lim_{b↓0} sup |p_K(β,h) - P_SK(β,h)| = 0` uniformly on that set", where the supremum is over `n ≥ 1`, `K = Kᵀ`, `K 1 = 1`, `0 ≤ K_ij ≤ b`. The two further sentences of that theorem, on regular graphs (a special case) and on ground-state energies, are not used and not stated. -/
def ProfilePressure : Prop := ∃ P : ℝ → ℝ → ℝ, (∀ β h, 0 ≤ β → Tendsto (fun n : ℕ => pressure β h (meanField (n + 1) n.succ_pos)) atTop (𝓝 (P β h))) ∧
    ∀ K : Set (ℝ × ℝ), IsCompact K → (∀ z ∈ K, 0 ≤ z.1) → ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, 0 < b ∧ ∀ N : Network, (∀ x y, N.S x y ≤ b) → ∀ z ∈ K, |pressure z.1 z.2 N - P z.1 z.2| ≤ ε
/-- [ALoverlap, Section 2.1, after (2.4)]: "It is known that `lim p_N = P` [Talagrand, Panchenko] and that the minimizer `μ` in the second expression of (2.4) is unique [Auffinger--Chen]", where `P` is the minimum of the Parisi functional over the probabilities on `[0,1]`. -/
def ParisiFormula : Prop := ∀ β : ℝ, 0 < β → (∃! μ, IsParisiMeasure β μ) ∧ ∀ μ, IsParisiMeasure β μ → Tendsto (fun n : ℕ => pressure β 0 (meanField (n + 1) n.succ_pos)) atTop (𝓝 (parisi β μ))
/-- [ALoverlap, Lemma B.1] for `ξ_a(q) = a²q²`: "Let `P(a)` be the limiting pressure at field `h`, and let `μ_a` be the Parisi minimizer for `ξ_a` and `h`. Then `P` is differentiable at `a₀`, with `P'(a₀) = a₀ (1 - ∫ q^p μ_{a₀}(dq))`." Here `a = β/√2`, so the derivative in `β` is `β (1 - ∫ q² dμ) / 2`. -/
def ActiveDerivative : Prop := ∀ P : ℝ → ℝ, (∀ b, 0 < b → Tendsto (fun n : ℕ => pressure b 0 (meanField (n + 1) n.succ_pos)) atTop (𝓝 (P b))) → ∀ β : ℝ, 0 < β → ∀ μ, IsParisiMeasure β μ →
    HasDerivAt P (β * (1 - ∫ q, (q : ℝ) ^ 2 ∂(μ : Measure Level)) / 2) β

/-! ### The Parisi measure -/
/-- [Lop, Theorem 1.1]: "For every `β > 1`, there exist `q_β ∈ (0,1)`, `c_β ∈ (0,1)`, and a nonnegative function `ρ_β ∈ C^∞([0,q_β])` such that `μ_β(ds) = ρ_β(s) 1_{[0,q_β)}(s) ds + c_β δ_{q_β}(ds)`. Moreover, `supp μ_β = [0,q_β]`." -/
def FullSupport : Prop := ∀ β : ℝ, 1 < β → ∀ μ, IsParisiMeasure β μ → ∃ (q : Level) (c : ℝ) (ρ : ℝ → ℝ), 0 < (q : ℝ) ∧ (q : ℝ) < 1 ∧ 0 < c ∧ c < 1 ∧
      (∀ s ∈ Set.Icc 0 (q : ℝ), 0 ≤ ρ s) ∧ ContDiffOn ℝ smooth ρ (Set.Icc 0 (q : ℝ)) ∧ (μ : Measure Level).map (Subtype.val : Level → ℝ) =
        (volume.restrict (Set.Ico 0 (q : ℝ))).withDensity (fun s => ENNReal.ofReal (ρ s)) + ENNReal.ofReal c • Measure.dirac (q : ℝ) ∧ (μ : Measure Level).support = {s : Level | (s : ℝ) ≤ q}

/-! ### The scalar process -/
/-- `u = ∂_x Φ_ν`. -/
def slopeU (β : ℝ) (ν : ProbabilityMeasure Level) (t x : ℝ) : ℝ := deriv (Phi β ν t) x
/-- `V = ∂_xx Φ_ν`. -/
def curveV (β : ℝ) (ν : ProbabilityMeasure Level) (t x : ℝ) : ℝ := deriv (slopeU β ν t) x
/-- `X` solves `dX_t = β² α_ν(t) u(t,X_t) dt + β dW_t`, `X_0 = 0`, on `[0,1]`, if `W` is a Brownian motion. This is [ALoverlap, (2.6)] and [Lop, (2.4)]. The noise is additive, so the equation holds path by path, and the drift is bounded and Lipschitz in space, so the solution is unique. -/
def Solves {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (β : ℝ)
    (ν : ProbabilityMeasure Level) (W : ℝ≥0 → Ω → ℝ) (X : ℝ → Ω → ℝ) : Prop := (∀ t, AEMeasurable (X t) P) ∧ ∀ᵐ ω ∂P, ContinuousOn (fun t => X t ω) (Set.Icc 0 1) ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, X t ω = β * W t.toNNReal ω +
      β ^ 2 * ∫ s in (0 : ℝ)..t, cdf ν s * slopeU β ν s (X s ω)
/-- Brownian motions `W_a` of which `W_a` and `W_b`, `a ≠ b`, coincide up to time `D a b` and have independent increments afterwards: a centered Gaussian family with covariance `min(s,t)` for one motion and `min(s, t, D a b)` for two. -/
structure Branching {Ω I : Type} [MeasurableSpace Ω] (P : Measure Ω) (D : I → I → ℝ)
    (W : I → ℝ≥0 → Ω → ℝ) : Prop where
  gauss : IsGaussianProcess (fun (z : I × ℝ≥0) ω => W z.1 z.2 ω) P
  mean : ∀ a t, ∫ ω, W a t ω ∂P = 0
  own : ∀ a (s t : ℝ≥0), ∫ ω, W a s ω * W a t ω ∂P = min (s : ℝ) t
  cross : ∀ a b, a ≠ b → ∀ s t : ℝ≥0, ∫ ω, W a s ω * W b t ω ∂P = min (min (s : ℝ) t) (D a b)
  cont : ∀ᵐ ω ∂P, ∀ a, Continuous fun t => W a t ω
/-- Solutions of the scalar equation driven by a branching family. -/
structure ScalarPaths {Ω I : Type} [MeasurableSpace Ω] (P : Measure Ω) (β : ℝ)
    (ν : ProbabilityMeasure Level) (D : I → I → ℝ) (W : I → ℝ≥0 → Ω → ℝ)
    (X : I → ℝ → Ω → ℝ) : Prop where
  driver : Branching P D W
  solves : ∀ a, Solves P β ν (W a) (X a)
/-- [ALoverlap, Section 2, (2.7), (2.9), (2.11), (2.13)] with `Q = max supp μ` and `Γ(q) = 𝔼 u(q,X_q)²`. (2.7): "`Γ(q) = q`, `Γ'(q) ≤ 1` (`q ∈ supp μ`), interpreted using one-sided derivatives at 0 and 1". (2.9): "For `q ≥ Q`, we have `α(q) = 1`, and direct computation gives `Φ(q,x) = log(2 cosh x) + (κ(1)-κ(q))/2`, `u(q,x) = tanh x`". The bound on `Γ'` in (2.7) is stated for its value in (2.13). (2.11): "`d u(q,X_q) = √κ'(q) V(q,X_q) dB_q`", stated through its use, that `u(q,X_q)` is a martingale for the driving motion. (2.13): "`Γ'(q) = κ'(q) 𝔼[V(q,X_q)²]`". -/
def ScalarIdentities : Prop := ∀ β : ℝ, 0 < β → ∀ μ, IsParisiMeasure β μ → ∀ Q : Level, IsGreatest (μ : Measure Level).support Q → (∀ q : ℝ, (Q : ℝ) ≤ q → q ≤ 1 → cdf μ q = 1 ∧ ∀ x,
    Phi β μ q x = Real.log (2 * Real.cosh x) + β ^ 2 * (1 - q) / 2 ∧ slopeU β μ q x = Real.tanh x) ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℝ≥0 → Ω → ℝ) (X : ℝ → Ω → ℝ), IsBrownianReal W P → (∀ t, Measurable (W t)) → Solves P β μ W X → (∀ q ∈ (μ : Measure Level).support, ∫ ω, slopeU β μ q (X q ω) ^ 2 ∂P = q ∧
      β ^ 2 * ∫ ω, curveV β μ q (X q ω) ^ 2 ∂P ≤ 1) ∧ (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → P[fun ω => slopeU β μ t (X t ω) | ⨆ r : {r : ℝ≥0 // (r : ℝ) ≤ s}, MeasurableSpace.comap (W r) inferInstance] =ᵐ[P]
          fun ω => slopeU β μ s (X s ω)) ∧ ∀ q ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => ∫ ω, slopeU β μ t (X t ω) ^ 2 ∂P)
        (β ^ 2 * ∫ ω, curveV β μ q (X q ω) ^ 2 ∂P) (Set.Icc 0 1) q
/-- [Lop, Proposition 2.1]: "For every `ν`, the solution `u_ν` is even in `x`, and all its positive-order spatial derivatives are jointly continuous on `[0,1] × ℝ`. For every `j ≥ 1`, there exists a constant `K_j > 0` depending only on `β` and `j` such that `|∂_x^j u_ν| ≤ K_j`. Moreover, `|u_{ν,x}| ≤ 1`, `0 < u_{ν,xx} ≤ 1`. If `ν_n ⇒ ν`, then for every `j ≥ 0`, `sup |∂_x^j u_{ν_n} - ∂_x^j u_ν| → 0`." The solution there is `Φ_ν - log 2`. The case `j = 0` of the convergence includes this constant on both sides. -/
def SolutionStability : Prop := ∀ β : ℝ, 0 < β → (∀ (ν : ProbabilityMeasure Level), ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ smooth (Phi β ν t) ∧ (∀ x, Phi β ν t (-x) = Phi β ν t x) ∧
    ∀ x, |slopeU β ν t x| ≤ 1 ∧ 0 < curveV β ν t x ∧ curveV β ν t x ≤ 1) ∧ (∀ (ν : ProbabilityMeasure Level) (j : ℕ), 1 ≤ j → ContinuousOn (fun z : ℝ × ℝ => iteratedDeriv j (Phi β ν z.1) z.2)
      (Set.Icc 0 1 ×ˢ Set.univ)) ∧ (∀ j : ℕ, 1 ≤ j → ∃ K : ℝ, 0 < K ∧ ∀ (ν : ProbabilityMeasure Level), ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, |iteratedDeriv j (Phi β ν t) x| ≤ K) ∧
  ∀ (ν : ProbabilityMeasure Level) (νs : ℕ → ProbabilityMeasure Level), Tendsto νs atTop (𝓝 ν) → ∀ (j : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x,
        |iteratedDeriv j (Phi β (νs n) t) x - iteratedDeriv j (Phi β ν t) x| ≤ ε
/-- [Lop, Proposition 4.1(a) and (4.1)]: "The law of `X_s^ν` has a smooth, strictly positive density `p(s,·)`. Define `V(s,x) = α_ν(s) u_ν(s,x) - log p(s,x)`. The potentials are smooth and even in `x`. (a) On `ℝ`, `λ_s ≤ V(s)_xx ≤ λ_s + α_ν(s)`, while `V(s)_xxx ≤ 0` on `[0,∞)`", with `s ∈ (0,1]` and `λ_s = 1/(β²s)`. The paper cites it for the density of `X_Q` and says that this also follows directly. -/
def ForwardDensity : Prop := ∀ β : ℝ, 0 < β → ∀ (ν : ProbabilityMeasure Level) (s : ℝ), 0 < s → s ≤ 1 → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℝ≥0 → Ω → ℝ) (X : ℝ → Ω → ℝ), IsBrownianReal W P → Solves P β ν W X → ∃ p : ℝ → ℝ, ContDiff ℝ smooth p ∧ (∀ x, 0 < p x) ∧ P.map (X s) = volume.withDensity (fun x => ENNReal.ofReal (p x)) ∧
      ∀ U : ℝ → ℝ, (∀ x, U x = cdf ν s * Phi β ν s x - Real.log (p x)) → ContDiff ℝ smooth U ∧ (∀ x, U (-x) = U x) ∧ (∀ x, 1 / (β ^ 2 * s) ≤ iteratedDeriv 2 U x ∧ iteratedDeriv 2 U x ≤ 1 / (β ^ 2 * s) + cdf ν s) ∧
        ∀ x, 0 ≤ x → iteratedDeriv 3 U x ≤ 0
/-- [ALoverlap, Lemma 5.3]: "For `q ∈ [0,1]`, put `M_q = u(q,X_q)` and define `𝒥_h(q) = κ(q) - 𝔼[M_q (arctanh M_q - h)]`, `B_μ = ∫ t κ(t) μ(dt)`. Then `𝒥_h` is absolutely continuous on `[0,1]`, and for almost every `q`, `𝒥_h'(q) = κ'(q) [1 - 𝔼 (V(q,X_q)/(1-M_q²))²]`. Moreover, `𝒥_h` is strictly increasing on `[0,Q]`, and `𝒥_h(q) < B_μ` (`0 ≤ q < Q`), `𝒥_h(q) = B_μ` (`Q ≤ q ≤ 1`)." The proof uses the last sentence. The source assumes `Q > 0` in that section. -/
def RadialIdentity : Prop := ∀ β : ℝ, 0 < β → ∀ μ, IsParisiMeasure β μ → ∀ Q : Level, IsGreatest (μ : Measure Level).support Q → 0 < (Q : ℝ) → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℝ≥0 → Ω → ℝ) (X : ℝ → Ω → ℝ), IsBrownianReal W P → Solves P β μ W X → ∀ J : ℝ → ℝ, (∀ q, J q = β ^ 2 * q - ∫ ω, slopeU β μ q (X q ω) * Real.artanh (slopeU β μ q (X q ω)) ∂P) →
    AbsolutelyContinuousOnInterval J 0 1 ∧ (∀ᵐ q ∂volume.restrict (Set.Icc (0 : ℝ) 1), HasDerivAt J (β ^ 2 * (1 - ∫ ω, (curveV β μ q (X q ω) / (1 - slopeU β μ q (X q ω) ^ 2)) ^ 2 ∂P)) q) ∧
    StrictMonoOn J (Set.Icc 0 (Q : ℝ)) ∧ (∀ q, 0 ≤ q → q < (Q : ℝ) → J q < β ^ 2 * ∫ t, (t : ℝ) ^ 2 ∂(μ : Measure Level)) ∧ ∀ q, (Q : ℝ) ≤ q → q ≤ 1 → J q = β ^ 2 * ∫ t, (t : ℝ) ^ 2 ∂(μ : Measure Level)

/-! ### Groups of replicas -/
/-- One group of `k ≥ 1` replicas or two groups of `k` replicas each. The labels in `I` with `γ a = false` form the first group. -/
def Groups {I : Type} [Fintype I] (γ : I → Bool) (k : ℕ) : Prop := 1 ≤ k ∧ (Finset.univ.filter fun a => γ a = false).card = k ∧ ((Finset.univ.filter fun a => γ a = true).card = k ∨ ∀ a, γ a = false)
/-- The matrix `D`: one on the diagonal, `S` within a group, `r` between the groups. -/
def groupMatrix {I : Type} [DecidableEq I] (γ : I → Bool) (r S : ℝ) (a b : I) : ℝ := if a = b then 1 else if γ a = γ b then S else r
/-- The reflection of the second group when `r < 0`. -/
def groupSign {I : Type} (γ : I → Bool) (r : ℝ) (a : I) : ℝ := if γ a = true ∧ r < 0 then -1 else 1
/-- The coefficient `c(P₀;r,S) = 𝔼_sc P₀(ε)` of [ALoverlap, (3.4)] for `P₀ = ∏_{a ∈ A} ε_a`, for given scalar paths: the terminal signs are independent given the paths and have the means `tanh X_1^a`, see (3.3) there. For `r < 0` the second group is reflected. -/
def signMoment {Ω I : Type} [MeasurableSpace Ω] (P : Measure Ω) (X : I → ℝ → Ω → ℝ)
    (γ : I → Bool) (r : ℝ) (A : Finset I) : ℝ := ∫ ω, ∏ a ∈ A, groupSign γ r a * Real.tanh (X a 1 ω) ∂P
/-- [ALoverlap, Lemma 3.2]: "`c(P₀;r,S) = ν_r^{S,h}(z₁^a z₂^b)`, `c(P₀;S) = ν_{S,h}(z^a)`. For fixed `ξ`, `h`, group size, and monomial `P₀`, the two-group map `(r,S) ↦ c(P₀;r,S)` is continuous on `{0 ≤ r ≤ S ≤ 1}`, and the one-group map `S ↦ c(P₀;S)` is continuous on `[0,1]`. At zero field the two-group coefficient extends continuously to `-S ≤ r < 0` by reflection of the second group's terminal signs." Here `ν_r^S` is the law of `(u(S,X_S¹), u(S,X_S²))` for paths which agree up to time `|r|`, so the first two formulas say that the terminal values `tanh X_1^a` may be replaced by `u(S,X_S^a)`. -/
def ReplicaCoefficient : Prop := ∀ β : ℝ, 0 < β → ∀ μ, IsParisiMeasure β μ → ∀ (I : Type) [Fintype I] [DecidableEq I] (γ : I → Bool) (k : ℕ), Groups γ k → ∀ A : Finset I, A.Nonempty → ∃ c : ℝ × ℝ → ℝ,
    ContinuousOn c {z | |z.1| ≤ z.2 ∧ z.2 ≤ 1} ∧ ∀ r S : ℝ, |r| ≤ S → S ≤ 1 → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : I → ℝ≥0 → Ω → ℝ) (X : I → ℝ → Ω → ℝ), ScalarPaths P β μ (groupMatrix γ |r| S) W X → signMoment P X γ r A = c (r, S) ∧ ∫ ω, ∏ a ∈ A, groupSign γ r a * slopeU β μ S (X a S ω) ∂P = c (r, S)
/-- [ALoverlap, Lemma 3.4]: "Fix the one-group or two-group construction, with `d` replicas, and let `δ > 0`. There are `η₀, C, c₀ > 0` and `N₀` such that `𝔼 G_{N,h}^{⊗d}(𝒞_η(D) ∩ {|A_N - c| > δ}) ≤ C e^{-c₀N}` for every `N ≥ N₀`, every `0 < η ≤ η₀`, and every monomial `P₀` from the chosen construction. The bound is uniform over deterministic `S ∈ [0,1]` in the one-group case and `0 ≤ r ≤ S ≤ 1` in the two-group case. At `h = 0`, the latter range extends to `|r| ≤ S ≤ 1`." The constraint `𝒞_η(D)` is `|R_ab - D_ab| < η` for every `a < b`, and `A_N` is the mean over the sites of `P₀(σ_i¹,…,σ_i^d)`. For `S_xy = 1/N` the local overlap is the overlap of the whole system. -/
def SourceSuppression : Prop := ∀ β : ℝ, 0 < β → ∀ μ, IsParisiMeasure β μ → ∀ (I : Type) [Fintype I] [DecidableEq I] (γ : I → Bool) (k : ℕ), Groups γ k →
  ∀ δ : ℝ, 0 < δ → ∃ (η₀ C c₀ : ℝ) (N₀ : ℕ), 0 < η₀ ∧ 0 < C ∧ 0 < c₀ ∧ ∀ n (hn : 0 < n), N₀ ≤ n → ∀ η : ℝ, 0 < η → η ≤ η₀ → ∀ A : Finset I, A.Nonempty → ∀ r S : ℝ, |r| ≤ S → S ≤ 1 →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : I → ℝ≥0 → Ω → ℝ) (X : I → ℝ → Ω → ℝ), ScalarPaths P β μ (groupMatrix γ |r| S) W X → ∫ g, (Measure.pi fun _ : I => (gibbsLaw β (meanField n hn) g : Measure _)).real
        {σ | (∀ a b, a ≠ b → ∀ x, |siteOverlap (meanField n hn) x (σ a) (σ b) - groupMatrix γ r S a b| < η) ∧ δ < |avg (meanField n hn) (fun x => ∏ a ∈ A, signVal (σ a x)) - signMoment P X γ r A|}
        ∂noiseLaw (meanField n hn) ≤ C * Real.exp (-c₀ * n)

/-! ### Gram arrays and the Ghirlanda--Guerra identities -/
/-- The Hilbert space `ℓ²` with its Borel sets. -/
abbrev Hil := lp (fun _ : ℕ => ℝ) 2
instance : MeasurableSpace Hil := borel Hil
instance : BorelSpace Hil := ⟨rfl⟩
/-- Infinite matrices, with the diagonal. -/
abbrev Matrices := ℕ → ℕ → ℝ
def boundedBorel {E : Type*} [MeasurableSpace E] (f : E → ℝ) : Prop := Measurable f ∧ ∃ B, ∀ x, |f x| ≤ B
/-- The scalar products of a sequence of vectors. -/
def gram (v : ℕ → Hil) : Matrices := fun i j => inner ℝ (v i) (v j)
/-- The Ghirlanda--Guerra identities [PanUltra, (1.1)]: "for any `n ≥ 2`, any bounded measurable function `f` of the overlaps `(R_{l,l'})_{l,l' ≤ n}` and any bounded measurable function `ψ` of one overlap, `𝔼⟨f ψ(R_{1,n+1})⟩ = (1/n) 𝔼⟨f⟩ 𝔼⟨ψ(R_{1,2})⟩ + (1/n) ∑_{l=2}^n 𝔼⟨f ψ(R_{1,l})⟩`." -/
def GhirlandaGuerra (L : Measure Matrices) : Prop := ∀ n : ℕ, 2 ≤ n → ∀ (f : (Fin n → Fin n → ℝ) → ℝ) (ψ : ℝ → ℝ), boundedBorel f → boundedBorel ψ → ∫ R, f (fun i j => R i j) * ψ (R 0 n) ∂L =
      1 / (n : ℝ) * ((∫ R, f (fun i j => R i j) ∂L) * ∫ R, ψ (R 0 1) ∂L) + 1 / (n : ℝ) * ∑ l ∈ Finset.Ico 1 n, ∫ R, f (fun i j => R i j) * ψ (R 0 l) ∂L
/-- A Gram--de Finetti matrix [PanDS, Section 1]: symmetric, nonnegative definite and weakly exchangeable, "which means that for any `n ≥ 1` and for any permutation `ρ` of `{1,…,n}` the matrix `(R_{ρ(l),ρ(l')})_{l,l' ≤ n}` has the same distribution as `(R_{l,l'})_{l,l' ≤ n}`". -/
def GramDeFinetti (L : Measure Matrices) : Prop := (∀ᵐ R ∂L, (∀ i j, R i j = R j i) ∧ ∀ (n : ℕ) (c : Fin n → ℝ), 0 ≤ ∑ i, ∑ j, c i * c j * R i j) ∧ ∀ (n : ℕ) (ρ : Equiv.Perm (Fin n)),
    L.map (fun R (i j : Fin n) => R (ρ i) (ρ j)) = L.map fun R (i j : Fin n) => R i j
/-- [PanDS, Proposition 1], the theorem of Dovbysh and Sudakov: "A law `ℙ` of any Gram--de Finetti matrix is a mixture (1.1) of laws such that for all `u ∈ Ω`, `Q(u,·)` is generated by an i.i.d. sample", that is `Q(u,·)` is the law of `(h_l · h_{l'} + a_l δ_{l,l'})` where `(h_l, a_l)` is an i.i.d. sequence from a probability measure `η` on `ℓ² × ℝ₊`. -/
def DovbyshSudakov : Prop := ∀ (L : Measure Matrices) [IsProbabilityMeasure L], GramDeFinetti L → ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (K : Kernel Ω Matrices), L = P.bind K ∧ ∀ u, ∃ η : ProbabilityMeasure (Hil × ℝ≥0), K u = (Measure.infinitePi fun _ : ℕ => (η : Measure (Hil × ℝ≥0))).map
          fun h i j => gram (fun l => (h l).1) i j + if i = j then ((h i).2 : ℝ) else 0
/-- [ALoverlap, Section 7.1 and Proposition 7.1]: "For a general probability measure `ν` on `[0,1]`, the RPC array law is the weak limit of the finite-level cascade laws associated with finitely supported measures converging weakly to `ν`. This limit exists and is independent of the approximation; we denote it by `ℒ_ν`. Proposition 7.1. Let `(R_ij)_{i,j≥1}` be a weakly exchangeable Gram array with constant diagonal and off-diagonal marginal `ν`. If the array satisfies the full Ghirlanda--Guerra identities, then `(R_ij)_{i<j}` has law `ℒ_ν`." -/
def CascadeReconstruction : Prop := ∀ ν : ProbabilityMeasure Level, Tendsto FiniteLevels.law (toward ν) (𝓝 (cascadeLaw ν)) ∧ ∀ (L : Measure Matrices) [IsProbabilityMeasure L], GramDeFinetti L →
      (∃ a : ℝ, ∀ᵐ R ∂L, ∀ i, R i i = a) → L.map (fun R => R 0 1) = (ν : Measure Level).map (Subtype.val : Level → ℝ) → GhirlandaGuerra L → L.map (fun R (p : Pair) => R p.1.1 p.1.2) =
        (cascadeLaw ν : Measure Arr).map fun r p => (r p : ℝ)

/-! ### Sums over a cascade -/
section Marks
variable (c : FiniteLevels) {E : Fin c.r → Type} [∀ k, MeasurableSpace (E k)]
/-- One step `X_{k} = ζ_k⁻¹ log 𝔼 exp (ζ_k X_{k+1})` of the recursion, integrating the mark at depth `k + 1`. The exponent is the one of the points at depth `k`. -/
def markStep (p : ∀ k, Measure (E k)) (k : Fin c.r) (f : (∀ k, E k) → ℝ) (w : ∀ k, E k) : ℝ := (c.m k.succ.castSucc)⁻¹ * Real.log (∫ y, Real.exp (c.m k.succ.castSucc * f (Function.update w k y)) ∂p k)
/-- `X_0`, all marks integrated, the deepest one first. -/
def markRecursion (p : ∀ k, Measure (E k)) (f : (∀ k, E k) → ℝ) : (∀ k, E k) → ℝ := (List.finRange c.r).foldr (markStep c p) f
/-- The marks on the way to the leaf `α`. A vertex is a depth and a finite list of children. -/
def marksAt (ω : ∀ z : Fin c.r × List ℕ, E z.1) (α : c.Leaf) : ∀ k, E k := fun k => ω (k, c.ancestor α (k + 1))
end Marks
/-- [ALgraph, Theorem 4.7] (from [DM, Theorems 5.25 and 5.28 and Section 6.4]): "Let `(ω_γ)` be independent random elements, independent of `(u_{γi})`, such that `ω_γ` has law `ℙ_k` if `γ ∈ ℕ^k`. Let `X : Ω_1 × ⋯ × Ω_K → ℝ` be measurable with `𝔼 exp(c|X|) < ∞` for every `c > 0`, set `X_K = X` and `X_{k-1} = ζ_{k-1}⁻¹ log 𝔼_{ω_k} exp(ζ_{k-1} X_k)`. Then `𝔼 log ∑_α v_α exp X(ω_{α|1},…,ω_{α|K}) = X_0`. Moreover, if `⟨·⟩` denotes the random probability measure on `ℕ^K` with weights proportional to `v_α exp X(ω_{α|1},…,ω_{α|K})`, and `α¹, α²` are independent samples from it, then `𝔼⟨1{α¹∧α²=j}⟩ = w_j` (`0 ≤ j ≤ K`)." Here `v_α` are the normalized weights, as in `leafLaw`. -/
def CascadeRecursion : Prop := ∀ (c : FiniteLevels), 1 ≤ c.r → ∀ (E : Fin c.r → Type) [∀ k, MeasurableSpace (E k)]
    (p : ∀ k, Measure (E k)) [∀ k, IsProbabilityMeasure (p k)] (f : (∀ k, E k) → ℝ), Measurable f → (∀ b : ℝ, 0 < b → Integrable (fun w => Real.exp (b * |f w|)) (Measure.pi p)) →
  ∀ M : Measure (FiniteLevels.Env × ∀ z : Fin c.r × List ℕ, E z.1), M = FiniteLevels.envLaw.prod (Measure.infinitePi fun z : Fin c.r × List ℕ => p z.1) →
    (∀ᵐ w ∂Measure.pi p, ∫ z, Real.log (∫ α, Real.exp (f (marksAt c z.2 α))
      ∂(c.leafLaw z.1 : Measure c.Leaf)) ∂M = markRecursion c p f w) ∧ ∀ j : Fin (c.r + 1), ∫ z, (∫ α, ∫ α', Real.exp (f (marksAt c z.2 α)) * Real.exp (f (marksAt c z.2 α')) * (if c.meet α α' = j then 1 else 0)
          ∂(c.leafLaw z.1 : Measure c.Leaf) ∂(c.leafLaw z.1 : Measure c.Leaf)) / (∫ α, Real.exp (f (marksAt c z.2 α)) ∂(c.leafLaw z.1 : Measure c.Leaf)) ^ 2 ∂M = c.m j.succ - c.m j.castSucc
/-! ### The list -/
/-- The cited results, and nothing else. Each field is one of the propositions above. -/
structure Cited : Prop where
  /-- [Goel, Theorem 2.1], an earlier paper of the same author -/
  profilePressure : ProfilePressure
  /-- [ALoverlap, Section 2.1] -/
  parisiFormula : ParisiFormula
  /-- [ALoverlap, Lemma B.1] -/
  activeDerivative : ActiveDerivative
  /-- [Lop, Theorem 1.1] -/
  fullSupport : FullSupport
  /-- [ALoverlap, (2.7), (2.9), (2.11), (2.13)] -/
  scalarIdentities : ScalarIdentities
  /-- [Lop, Proposition 2.1] -/
  solutionStability : SolutionStability
  /-- [Lop, Proposition 4.1(a)] -/
  forwardDensity : ForwardDensity
  /-- [ALoverlap, Lemma 5.3] -/
  radialIdentity : RadialIdentity
  /-- [ALoverlap, Lemma 3.2] -/
  replicaCoefficient : ReplicaCoefficient
  /-- [ALoverlap, Lemma 3.4] -/
  sourceSuppression : SourceSuppression
  /-- [PanDS, Proposition 1] -/
  dovbyshSudakov : DovbyshSudakov
  /-- [ALoverlap, Proposition 7.1] -/
  cascadeReconstruction : CascadeReconstruction
  /-- [ALgraph, Theorem 4.7] -/
  cascadeRecursion : CascadeRecursion
end SpinGlass
end

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass
variable {k : ℕ}
/-- `n⁻¹ 𝔼 log` of the partition sum of `k` replicas in one disorder, restricted to a nonempty set `A`. -/
def pressureOn (β : ℝ) (N : Network) (A : Finset (Fin k → Spin N)) : ℝ := (∫ g, Real.log (∑ σ ∈ A, Real.exp (∑ a, energy β N g (σ a))) ∂noiseLaw N) / N.n
/-- A symmetric stochastic matrix with nonnegative entries. -/
structure IsKernel {n : ℕ} (T : Fin n → Fin n → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ T x y
  symm : ∀ x y, T x y = T y x
  row : ∀ x, ∑ y, T x y = 1
/-- `(T v)_x`. -/
def act {n : ℕ} (T : Fin n → Fin n → ℝ) (v : Fin n → ℝ) (x : Fin n) : ℝ := ∑ y, T x y * v y
/-- `‖v‖²_{2,n}`, the mean of `v_x²` over the sites. -/
def sqNorm (N : Network) (v : Site N → ℝ) : ℝ := avg N fun x => v x ^ 2
/-- `z_x = σ_x¹ σ_x²`. -/
def prodSpin (N : Network) (σ : Fin 2 → Spin N) (x : Site N) : ℝ := signVal (σ 0 x) * signVal (σ 1 x)
end SpinGlass
end

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Asymptotics
open scoped ENNReal
namespace SpinGlass
variable {k : ℕ}
/-- Bounded paths of the cone, `𝒬_∞`. -/
def Qinf (q : Path k) : Prop := OrderedPath q ∧ ∃ B, ∀ s ∈ unitTime, frob (q s) ≤ B
/-- The limit of `S` on step paths that tend to `q` in `L¹`. This is the extension by `L¹` continuity. On integrable paths `q` of the cone the filter is not trivial. The value has a meaning only where the limit exists. -/
def stepLimit (S : Grid k → ℝ) (q : Path k) : ℝ := limUnder (comap (fun l : {l : Grid k // l.Valid} => normOne (l.1.path - q)) (𝓝 0))
    fun l => S l.1
/-- `r` is in the dual cone of `𝒬₂`. Used for differences of paths in `𝒬₂`. -/
def PathDual (r : Path k) : Prop := ∀ q, Q2 q → 0 ≤ pair r q
/-- A field of symmetric matrices in `L²`. -/
def SymL2 (p : Path k) : Prop := (∀ᵐ s ∂volume.restrict unitTime, (p s).IsSymm) ∧ ∀ i j, MemLp (fun s => p s i j) 2 (volume.restrict unitTime)
/-- The overlap `R_N(σ, τ) = N⁻¹ ∑ σ_i τ_iᵀ`. -/
def overlap {N : ℕ} (σ τ : Fin N → Vec k) : Mat k := (N : ℝ)⁻¹ • ∑ i, outer (σ i) (τ i)
/-- The covariance assumptions of [CHI, Section 1] on `ξ`, together with the Hamiltonians `X_N`, which are defined on all real configurations. The last field is tacit in print: without it the integral over `σ` in `F_N` has no meaning. The two monotonicities of `ξ` on positive semidefinite matrices are not assumed. -/
structure CovarianceAssumptions {Ω : Type} [MeasurableSpace Ω] (ξ : Mat k → ℝ)
    (X : ∀ N : ℕ, (Fin N → Vec k) → Ω → ℝ) (P : Measure Ω) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) fun x : Fin k → Fin k → ℝ => ξ (Matrix.of x)
  /-- One power series in the entries, absolutely convergent at every matrix. -/
  series : ∃ c : (Fin k × Fin k →₀ ℕ) → ℝ, ∀ A : Mat k, HasSum (fun m => c m * m.prod fun e n => A e.1 e.2 ^ n) (ξ A)
  zero : ξ 0 = 0
  gaussian : ∀ N, IsGaussianProcess (X N) P
  centered : ∀ N σ, ∫ ω, X N σ ω ∂P = 0
  covariance : ∀ N σ τ, ∫ ω, X N σ ω * X N τ ω ∂P = N * ξ (overlap σ τ)
  measurable : ∀ N, Measurable fun z : (Fin N → Vec k) × Ω => X N z.1 z.2
/-- The partial derivative of `ξ` in the entry `(i, j)`. -/
def partialXi (ξ : Mat k → ℝ) (A : Mat k) (i j : Fin k) : ℝ := deriv (fun r : ℝ => ξ (A + r • Matrix.single i j 1)) 0
/-- The gradient of `ξ` on all real matrices. -/
def gradFull (ξ : Mat k → ℝ) (A : Mat k) : Mat k := Matrix.of fun i j => partialXi ξ A i j
/-- The gradient of the restriction of `ξ` to symmetric matrices, for the Frobenius pairing: the symmetric part of the full gradient. -/
def gradSym (ξ : Mat k → ℝ) (A : Mat k) : Mat k := Matrix.of fun i j => (partialXi ξ A i j + partialXi ξ A j i) / 2
/-- `H(p) = ∫₀¹ ξ(p(s)) ds`. -/
def pathEnergy (ξ : Mat k → ℝ) (p : Path k) : ℝ := ∫ s in unitTime, ξ (p s)
/-- `lam` is supported in the unit ball. -/
def InUnitBall (lam : Measure (Vec k)) : Prop := lam (Metric.closedBall 0 1)ᶜ = 0
/-- `𝒫(supp λ)`. -/
def LawsOn (lam : Measure (Vec k)) : Set (Measure (Vec k)) := {ν | IsProbabilityMeasure ν ∧ ν lam.supportᶜ = 0}
/-- `D_ν = ∫ s sᵀ dν(s)`. -/
def secondMoment (ν : Measure (Vec k)) : Mat k := Matrix.of fun i j => ∫ s, s i * s j ∂ν
/-- The entropy `Ent(ν | λ)`, infinite without absolute continuity. -/
def entropy (ν lam : Measure (Vec k)) : EReal := ((InformationTheory.klDiv ν lam : ℝ≥0∞) : EReal)
/-- The distance `W₁`. For laws on a bounded set the infimum is over a nonempty set of nonnegative numbers. -/
def wasserstein (ν ν' : Measure (Vec k)) : ℝ := sInf {c | ∃ π : Measure (Vec k × Vec k), IsProbabilityMeasure π ∧ π.map Prod.fst = ν ∧ π.map Prod.snd = ν' ∧ c = ∫ z, ‖z.1 - z.2‖ ∂π}
/-- One step of the recursion on `N` sites, with independent increments of covariance `Q` at the sites. For `N = 1` it is `logStep`. -/
def siteStep {N : ℕ} (a : ℝ) (Q : Mat k) (f : (Fin N → Vec k) → ℝ) (x : Fin N → Vec k) : ℝ := if a = 0 then ∫ z, f (x + z) ∂Measure.pi fun _ : Fin N => gauss Q
  else a⁻¹ * Real.log (∫ z, Real.exp (a * f (x + z)) ∂Measure.pi fun _ : Fin N => gauss Q)
/-- The recursion of Section 2 on `N` sites. -/
def Grid.siteRecursion {N : ℕ} (f : (Fin N → Vec k) → ℝ) : Mat k → Grid k → (Fin N → Vec k) → ℝ
  | _, [] => f
  | p, (a, q) :: l => siteStep a ((2 : ℝ) • (q - p)) (Grid.siteRecursion f q l)
/-- The terminal log integral at a fixed Hamiltonian `V`, with external fields `x`. The self-overlap term `t N ξ(R(σ,σ))` and the terminal self-energy `∑ σ_iᵀ q(1-) σ_i` are subtracted. -/
def siteTerminal {N : ℕ} (ξ : Mat k → ℝ) (V : (Fin N → Vec k) → ℝ) (lam : Measure (Vec k))
    (t : ℝ) (qL : Mat k) (x : Fin N → Vec k) : ℝ := Real.log (∫ σ, Real.exp (Real.sqrt (2 * t) * V σ - t * N * ξ (overlap σ σ)
    + ∑ i, inner ℝ (σ i) (x i) - ∑ i, dotM qL (outer (σ i) (σ i)))
      ∂Measure.pi fun _ : Fin N => lam)
/-- `F_N(t, q)` on a step path: `-1/N` times the mean over the disorder of the recursion conditional on `X_N`. -/
def stepFreeEnergy {Ω : Type} [MeasurableSpace Ω] (ξ : Mat k → ℝ)
    (X : ∀ N : ℕ, (Fin N → Vec k) → Ω → ℝ) (P : Measure Ω) (lam : Measure (Vec k))
    (N : ℕ) (t : ℝ) (l : Grid k) : ℝ := -(N : ℝ)⁻¹ * ∫ ω, Grid.siteRecursion
    (siteTerminal ξ (fun σ => X N σ ω) lam t (Grid.last 0 l)) 0 l 0 ∂P
/-- The enriched free energy `F_N(t, q)`, extended from step paths by `L¹` continuity. Under the hypotheses of Theorem 3.1 the limit exists for `t ≥ 0` and integrable `q`, see `step_limits`. -/
def freeEnergy {Ω : Type} [MeasurableSpace Ω] (ξ : Mat k → ℝ)
    (X : ∀ N : ℕ, (Fin N → Vec k) → Ω → ℝ) (P : Measure Ω) (lam : Measure (Vec k))
    (N : ℕ) (t : ℝ) (q : Path k) : ℝ := stepLimit (stepFreeEnergy ξ X P lam N t) q
def BoundedBorel (h : Vec k → ℝ) : Prop := Measurable h ∧ ∃ B, ∀ s, |h s| ≤ B
/-- The terminal function `log ∫ exp (h(s) + s · x - sᵀ q(1-) s) dν(s)`. -/
def lawTerminal (ν : Measure (Vec k)) (h : Vec k → ℝ) (qL : Mat k) (x : Vec k) : ℝ := Real.log (∫ s, Real.exp (h s + inner ℝ s x - dotM qL (outer s s)) ∂ν)
/-- `ν h` minus the one-site recursion. -/
def lawObjective (ν : Measure (Vec k)) (l : Grid k) (h : Vec k → ℝ) : ℝ := ∫ s, h s ∂ν - Grid.recursion (lawTerminal ν h (Grid.last 0 l)) 0 l 0
/-- `φ_ν` on a step path, the supremum over bounded Borel `h`. For a law on the closed unit ball it is a true supremum: at `h` the objective is at most `|q|_{L¹}`, see `CHI_Lemma_2_2`. -/
def stepPhi (ν : Measure (Vec k)) (l : Grid k) : ℝ := ⨆ h : {h : Vec k → ℝ // BoundedBorel h}, lawObjective ν l h.1
/-- `φ_ν`, extended from step paths by `L¹` continuity. For `ν` on the support of a probability on the closed unit ball the limit exists for integrable `q`, see `step_limits`. -/
def phi (ν : Measure (Vec k)) (q : Path k) : ℝ := stepLimit (stepPhi ν) q
/-- The right side of (3.1). The supremum and the infimum are taken in the extended reals, so no boundedness is hidden. -/
def hopfValue (ξ : Mat k → ℝ) (ν : Measure (Vec k)) (t : ℝ) (q : Path k) : EReal := ⨆ p : {p : Path k // Qinf p}, ⨅ y : {y : Path k // Qinf y}, ((phi ν y.1 + pair (q - y.1) p.1 + t * pathEnergy ξ p.1 : ℝ) : EReal)
section Cones
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- A nonempty closed convex cone. -/
def ClosedCone (C : Set E) : Prop := C.Nonempty ∧ IsClosed C ∧ ∀ x ∈ C, ∀ y ∈ C, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a • x + b • y ∈ C
def Pointed (C : Set E) : Prop := ∀ x ∈ C, -x ∈ C → x = 0
/-- [CX, (1.3)]: the closure of `C - C` is the whole space. -/
def Generating (C : Set E) : Prop := closure {z | ∃ x ∈ C, ∃ y ∈ C, z = x - y} = univ
/-- The dual cone `C^*`. -/
def dualCone (C : Set E) : Set E := {x | ∀ y ∈ C, 0 ≤ inner ℝ x y}
/-- `g` is `C^*`-increasing on `C`. -/
def DualIncreasing {α : Type*} [LE α] (C : Set E) (g : E → α) : Prop := ∀ x ∈ C, ∀ y ∈ C, x - y ∈ dualCone C → g y ≤ g x
def LipOn (C : Set E) (g : E → ℝ) : Prop := ∃ L : ℝ, ∀ x ∈ C, ∀ y ∈ C, |g x - g y| ≤ L * ‖x - y‖
/-- The first order remainder of `φ` at `p`, with differential `(φt, φx)`. -/
def testRemainder (φ φt : ℝ × E → ℝ) (φx : ℝ × E → E) (p r : ℝ × E) : ℝ := φ r - φ p - (φt p * (r.1 - p.1) + inner ℝ (φx p) (r.2 - p.2))
/-- Test functions of [CHI, Definition 5.1]: `φ` is `C¹` on the open set `(0,∞) × D`, with differential `(φt, φx)`. -/
def TestC1 (D : Set E) (φ φt : ℝ × E → ℝ) (φx : ℝ × E → E) : Prop := ContinuousOn φt (Ioi 0 ×ˢ D) ∧ ContinuousOn φx (Ioi 0 ×ˢ D) ∧ ∀ p ∈ Ioi (0 : ℝ) ×ˢ D, testRemainder φ φt φx p =o[𝓝[Ioi 0 ×ˢ D] p]
    fun r => |r.1 - p.1| + ‖r.2 - p.2‖
/-- Test functions of [CX, Definition 1.2 (2)], "smooth": the differential is continuous and the remainder is quadratic. Used for open `D`, where the differential is unique. -/
def TestSmooth (D : Set E) (φ φt : ℝ × E → ℝ) (φx : ℝ × E → E) : Prop := ContinuousOn φt (Ioi 0 ×ˢ D) ∧ ContinuousOn φx (Ioi 0 ×ˢ D) ∧ ∀ p ∈ Ioi (0 : ℝ) ×ˢ D, testRemainder φ φt φx p =O[𝓝[Ioi 0 ×ˢ D] p]
    fun r => |r.1 - p.1| ^ 2 + ‖r.2 - p.2‖ ^ 2
/-- The viscosity inequalities for `∂_t u - H(∇u) = 0` on `(0,∞) × D`, for a given class of test functions. -/
def Viscosity (Test : (ℝ × E → ℝ) → (ℝ × E → ℝ) → (ℝ × E → E) → Prop)
    (D : Set E) (H : E → ℝ) (u : ℝ → E → ℝ) : Prop := ∀ φ φt φx, Test φ φt φx → ∀ p ∈ Ioi (0 : ℝ) ×ˢ D, (IsLocalMaxOn (fun r => u r.1 r.2 - φ r) (Ioi 0 ×ˢ D) p → φt p - H (φx p) ≤ 0) ∧
    (IsLocalMinOn (fun r => u r.1 r.2 - φ r) (Ioi 0 ×ˢ D) p → 0 ≤ φt p - H (φx p))
/-- A viscosity solution in the sense of [CHI, Definition 5.1], on `(0,∞) × D`. -/
def SolvesCHI (D : Set E) (H : E → ℝ) (u : ℝ → E → ℝ) : Prop := ContinuousOn (fun r : ℝ × E => u r.1 r.2) (Ioi 0 ×ˢ D) ∧ Viscosity (TestC1 D) D H u
/-- A viscosity solution in the sense of [CX, Definition 1.4], on `ℝ₊ × D`. -/
def SolvesCX (D : Set E) (H : E → ℝ) (u : ℝ → E → ℝ) : Prop := ContinuousOn (fun r : ℝ × E => u r.1 r.2) (Ici 0 ×ˢ D) ∧ Viscosity (TestSmooth D) D H u
/-- The class (2.1) of [CX]. -/
def ClassCX (C : Set E) (f : ℝ → E → ℝ) : Prop := (∃ L : ℝ, ∀ t, 0 ≤ t → ∀ x ∈ C, ∀ y ∈ C, |f t x - f t y| ≤ L * ‖x - y‖) ∧ (∃ M : ℝ, ∀ t, 0 < t → ∀ x ∈ C, |f t x - f 0 x| ≤ M * t) ∧ ∀ t, 0 ≤ t → DualIncreasing C (f t)
/-- Lipschitz on `ℝ₊ × C`. -/
def JointLip (C : Set E) (f : ℝ → E → ℝ) : Prop := ∃ L : ℝ, ∀ t t', 0 ≤ t → 0 ≤ t' → ∀ x ∈ C, ∀ y ∈ C,
    |f t x - f t' y| ≤ L * (|t - t'| + ‖x - y‖)
/-- The Hopf formula on a cone, [CX, (2.4)], in the extended reals. -/
def coneHopf (C : Set E) (H ψ : E → ℝ) (t : ℝ) (x : E) : EReal := ⨆ z : C, ⨅ y : C, ((ψ y + inner ℝ (x - (y : E)) (z : E) + t * H z : ℝ) : EReal)
/-- The monotone conjugate over `C`, [CX, (2.2)]. -/
def coneConj (C : Set E) (g : E → EReal) (y : E) : EReal := ⨆ x : C, ((inner ℝ (x : E) y : ℝ) : EReal) - g x
/-- Convexity of a function with values in `(-∞, ∞]`. -/
def ConvexExt (C : Set E) (g : E → EReal) : Prop := ∀ x ∈ C, ∀ y ∈ C, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 → g (a • x + b • y) ≤ (a : EReal) * g x + (b : EReal) * g y
/-- The Fenchel-Moreau property, [CX, Definition 2.1]. -/
def FenchelMoreau (C : Set E) : Prop := ∀ g : E → EReal, (∀ x ∈ C, g x ≠ ⊥) → (∃ x ∈ C, g x ≠ ⊤) → ((∀ x ∈ C, coneConj C (coneConj C g) x = g x) ↔ ConvexExt C g ∧ LowerSemicontinuousOn g C ∧ DualIncreasing C g)
end Cones
/-- The space `E_K = (S^k)^K` of [CHI, Section 5.1] with the inner product `K⁻¹ ∑_j a_j · b_j`. A point is stored in the coordinates `a_j / √K`, which are orthonormal for the usual inner product, see `UGrid.inner_eq`. -/
def UGrid (k K : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin K × Fin k × Fin k)) where
  carrier := {x | ∀ j a b, x (j, a, b) = x (j, b, a)}
  zero_mem' := by intro j a b; simp
  add_mem' := by intro x y hx hy j a b; simp [hx j a b, hy j a b]
  smul_mem' := by intro c x hx j a b; simp [hx j a b]
namespace UGrid
variable {K : ℕ}
/-- The matrix `a_j`. -/
def block (x : UGrid k K) (j : Fin K) : Mat k := Matrix.of fun a b => Real.sqrt K * x.1 (j, a, b)
/-- The cone `𝒬^K = {0 ≤ a_1 ≤ ... ≤ a_K}`. -/
def cone (k K : ℕ) : Set (UGrid k K) := {x | (∀ j, (block x j).PosSemidef) ∧ ∀ i j, i ≤ j → (block x j - block x i).PosSemidef}
/-- The interval `[j/K, (j+1)/K)`, with `j` from `0` to `K - 1`. -/
def cell (K : ℕ) (j : Fin K) : Set ℝ := Ico ((j : ℝ) / K) (((j : ℝ) + 1) / K)
/-- The lift `L_K`. -/
def lift (x : UGrid k K) : Path k := fun s => ∑ j, (cell K j).indicator (fun _ => block x j) s
/-- The projection `P_K`: the block `j` is `K ∫ q` over the cell `j`. The symmetric part is taken so that the value is in the space for every `q`. It changes nothing on paths of symmetric matrices. -/
def proj (K : ℕ) (q : Path k) : UGrid k K := ⟨WithLp.toLp 2 fun e => Real.sqrt K * ∫ s in cell K e.1, (q s e.2.1 e.2.2 + q s e.2.2 e.2.1) / 2, by
    intro j a b
    simp only [add_comm]⟩
/-- `ξ_K(p) = K⁻¹ ∑ ξ(p_j)`, [CHI, (5.2)]. -/
def energy (ξ : Mat k → ℝ) (K : ℕ) (p : UGrid k K) : ℝ := (K : ℝ)⁻¹ * ∑ j, ξ (block p j)
end UGrid
/-- `u` is the function `f^{ν,K}` of [CHI, (5.3)]: a Lipschitz, `(𝒬^K)^*`-increasing viscosity solution on `(0,∞) × int 𝒬^K`, with initial value `φ_ν ∘ L_K` on `𝒬^K`. -/
def IsGridSolution (ξ : Mat k → ℝ) (ν : Measure (Vec k)) (K : ℕ)
    (u : ℝ → UGrid k K → ℝ) : Prop := JointLip (UGrid.cone k K) u ∧ (∀ t, 0 ≤ t → DualIncreasing (UGrid.cone k K) (u t)) ∧ SolvesCHI (interior (UGrid.cone k K)) (UGrid.energy ξ K) u ∧
  ∀ a ∈ UGrid.cone k K, u 0 a = phi ν (UGrid.lift a)
/-- `f` is the solution `f^ν` of [CHI, Definition 5.2]: the limit of `f^{ν,K}(t, P_K q)` as `K → ∞`. -/
def IsHJSolution (ξ : Mat k → ℝ) (ν : Measure (Vec k)) (f : ℝ → Path k → ℝ) : Prop := ∃ u : ∀ K : ℕ, ℝ → UGrid k K → ℝ, (∀ K, 0 < K → IsGridSolution ξ ν K (u K)) ∧
    ∀ t, 0 ≤ t → ∀ q, Q2 q → Tendsto (fun K => u K t (UGrid.proj K q)) atTop (𝓝 (f t q))
/-- `p` satisfies (3.2) at `y`: `0 ≤ φ_ν(z) - φ_ν(y) - ⟨z - y, p⟩ ≤ ‖z - y‖₂²`. -/
def IsSlope (ν : Measure (Vec k)) (y p : Path k) : Prop := ∀ z, Q2 z → 0 ≤ remainder (phi ν) p y z ∧ remainder (phi ν) p y z ≤ normTwo (z - y) ^ 2
/-- `φ_ν(y) + ⟨q - y, p⟩ + t H(p)`. -/
def trialValue (ξ : Mat k → ℝ) (ν : Measure (Vec k)) (t : ℝ) (q y p : Path k) : ℝ := phi ν y + pair (q - y) p + t * pathEnergy ξ p
end SpinGlass
end

/-! The results of others that the proofs of Theorem 3.1, Proposition 3.2 and `step_limits` cite. Each one is a closed proposition: it speaks about all data of its source, not about the data of our theorem. Page numbers are those of the arXiv PDF.
The dimension `k` is positive in all these sources.
Not here, because the paper proves it: convexity of `φ_ν`, the approximation of `ν` by finite laws, the two monotonicities of `ξ`, the inequality `C(P_j p) ≤ C(p)`, the value of `φ_ν` on step paths for finite `ν`, the passage from grids to paths. For the last reason [CX, Theorem 4.7 (3), (4.17)] is not an input, although the paper names it. It reads (p. 33):
"if ψ is convex, then f is given by the Hopf formula f(t,μ) = sup_{ρ ∈ C∩L^∞} inf_{ν ∈ C∩L^∞} { ψ(ν) + ⟨μ − ν, ρ⟩_H + t∫_0^1 ξ(ρ(s)) ds }, ∀(t,μ) ∈ R_+ × C."
Example for all inputs from [CHI]: `λ = δ_0` and `ξ = 0`, with `X_N = 0`. Then `δ_0` is the only law on the support, `φ_ν = 0`, `f^{ν,K} = 0`, `f^ν = 0` and `F_N = 0`. That the covariance assumptions hold for `ξ = 0`, `X_N = 0` is checked in `Proofs/HopfChecks.lean`. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass
/-- [CHI], Theorem 1.1, p. 2:
"For every t ∈ R_+ and q ∈ Q_2, we have lim_{N→∞} F̄_{N,μ^{⊗N}}(t,q) = min_{ν ∈ P(supp μ)} { Ent(ν | μ) + f^ν(t,q) }. The minimum is attained. For every T,Q ∈ R_+, the convergence in (1.6) is uniform over t ∈ [0,T] and q ∈ Q_∞ with |q|_{L^∞} ≤ Q."
Here `f^ν` is the solution of Definition 5.2. The uniformity is not used by the paper and is left out. The sum is in the extended reals, `f^ν` is real, and `IsLeast` says that the minimum is attained.
Example: `ξ = 0`, `λ = δ_0`. Both sides are `0`, the minimum is at `ν = δ_0`. With `ξ = 0` and `λ` general it is the Gibbs variational principle at one site: at `q = 0` both sides are `0`, with the minimum at `ν = λ`. -/
def CHI_Theorem_1_1 : Prop := ∀ (k : ℕ), 0 < k → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : Mat k → ℝ) (X : ∀ N : ℕ, (Fin N → Vec k) → Ω → ℝ)
    (lam : Measure (Vec k)) [IsProbabilityMeasure lam], CovarianceAssumptions ξ X P → InUnitBall lam → ∀ f : Measure (Vec k) → ℝ → Path k → ℝ, (∀ ν ∈ LawsOn lam, IsHJSolution ξ ν (f ν)) →
    ∀ t, 0 ≤ t → ∀ q, Q2 q → ∃ m : ℝ, IsLeast {v : EReal | ∃ ν ∈ LawsOn lam, v = entropy ν lam + (f ν t q : ℝ)} (m : EReal) ∧ Tendsto (fun N => freeEnergy ξ X P lam N t q) atTop (𝓝 m)
/-- [CHI], Lemma 2.1, p. 5, (2.4): "For every nonzero finite measure λ_N supported on B_N and all (t,q), (t',q') ∈ R_+ × Q_1, we have |F_{N,λ_N}(t,q) − F_{N,λ_N}(t',q')| ≤ M_0 |t − t'| + |q − q'|_{L^1}."
Only product measures, equal times and step paths are stated, so the input is weaker than the print, and no limit over step paths appears in it. Example: `λ = δ_0`, `ξ = 0`, `X_N = 0`, where `F_N = 0`. -/
def CHI_Lemma_2_1 : Prop := ∀ (k : ℕ), 0 < k → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : Mat k → ℝ) (X : ∀ N : ℕ, (Fin N → Vec k) → Ω → ℝ)
    (lam : Measure (Vec k)) [IsProbabilityMeasure lam], CovarianceAssumptions ξ X P → InUnitBall lam → ∀ N, ∀ t, 0 ≤ t → ∀ l l' : Grid k, l.Valid → l'.Valid →
      |stepFreeEnergy ξ X P lam N t l - stepFreeEnergy ξ X P lam N t l'| ≤ normOne (l.path - l'.path)
/-- [CHI], Lemma 2.2, p. 5: "For every ν ∈ P(supp μ), we have φ^ν(0) = 0 and 0 ≤ φ^ν(q) ≤ |q|_{L^1}, |φ^ν(q) − φ^ν(q')| ≤ |q − q'|_{L^1}, q,q' ∈ Q_1. Its restriction to Q_2 is Q_2^*-increasing." The last two parts are for step paths, where `φ_ν` is the supremum (1.3): it is `1`-Lipschitz, and by the printed proof each function under the supremum is at most `|q|_{L^1}`. Example: `λ = δ_0`, so `ν = δ_0` and `φ_ν = 0`. -/
def CHI_Lemma_2_2 : Prop := ∀ (k : ℕ), 0 < k → ∀ (lam : Measure (Vec k)) [IsProbabilityMeasure lam], InUnitBall lam → ∀ ν ∈ LawsOn lam, phi ν 0 = 0 ∧ (∀ q, Q1 q → 0 ≤ phi ν q ∧ phi ν q ≤ normOne q) ∧
      (∀ q q', Q1 q → Q1 q' → |phi ν q - phi ν q'| ≤ normOne (q - q')) ∧ (∀ q q', Q2 q → Q2 q' → PathDual (q - q') → phi ν q' ≤ phi ν q) ∧
      (∀ l l' : Grid k, l.Valid → l'.Valid → |stepPhi ν l - stepPhi ν l'| ≤ normOne (l.path - l'.path)) ∧ ∀ h, BoundedBorel h → ∀ l : Grid k, l.Valid → lawObjective ν l h ≤ normOne l.path
/-- [CHI], Definition 5.2 with the text around (5.3), pp. 18-19:
"let f^{ν,K} : R_+ × Q^K → R be the unique Lipschitz, (Q^K)^*-increasing viscosity solution, in the sense of Definition 5.1 on (0,∞) × int Q^K, of ∂_t f^{ν,K} − ξ_K(∇_K f^{ν,K}) = 0 on (0,∞) × int Q^K, f^{ν,K}(0,·) = φ^ν(L_K ·) on Q^K."
"For ν ∈ P(supp μ), define f^ν : R_+ × Q_2 → R by f^ν(t,q) := lim_{K→∞} f^{ν,K}(t, P_K q), (t,q) ∈ R_+ × Q_2. The limit in (5.4) exists locally uniformly."
This input is only the existence and the uniqueness that the definition needs. Pointwise existence of the limit is stated.
Example: `ξ = 0`, `λ = δ_0`. The constant `0` solves the equation: at an interior extremum of `0 - φ` the differential of `φ` is zero. So `f^ν = 0`. -/
def CHI_Definition_5_2 : Prop := ∀ (k : ℕ), 0 < k → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : Mat k → ℝ) (X : ∀ N : ℕ, (Fin N → Vec k) → Ω → ℝ)
    (lam : Measure (Vec k)) [IsProbabilityMeasure lam], CovarianceAssumptions ξ X P → InUnitBall lam → ∀ ν ∈ LawsOn lam, (∀ K, 0 < K → ∃ u, IsGridSolution ξ ν K u ∧ ∀ u', IsGridSolution ξ ν K u' →
        ∀ t, 0 ≤ t → ∀ a ∈ UGrid.cone k K, u' t a = u t a) ∧ ∃ f, IsHJSolution ξ ν f
/-- [CHI], Proposition 6.1, p. 23:
"For every ν,ν' ∈ P(supp μ), t ∈ R_+, and q ∈ Q_∞, the solutions of Definition 5.2 satisfy |f^ν(t,q) − f^{ν'}(t,q)| ≤ 2(tM_1 + |q|_{L^∞}) W_1(ν,ν'). In addition, for every (t,q) ∈ R_+ × Q_2, the map ν ↦ f^ν(t,q) is continuous in W_1."
with (2.3): "M_1 := sup_{a ∈ R^{D×D} : |a| ≤ 1} |∇ξ(a)|". The bound is stated for every upper bound `M` of `|∇ξ|` on the unit ball and every bound `B` of `|q|`. That is the same, since the two suprema are finite. The paper uses the second sentence at `t = 0`.
Example: `ξ = 0`, `λ = δ_0`. Only `ν = ν' = δ_0` occurs and both sides are `0`. -/
def CHI_Proposition_6_1 : Prop := ∀ (k : ℕ), 0 < k → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : Mat k → ℝ) (X : ∀ N : ℕ, (Fin N → Vec k) → Ω → ℝ)
    (lam : Measure (Vec k)) [IsProbabilityMeasure lam], CovarianceAssumptions ξ X P → InUnitBall lam → ∀ f : Measure (Vec k) → ℝ → Path k → ℝ, (∀ ν ∈ LawsOn lam, IsHJSolution ξ ν (f ν)) →
      (∀ ν ∈ LawsOn lam, ∀ ν' ∈ LawsOn lam, ∀ t, 0 ≤ t → ∀ q, Qinf q → ∀ M B : ℝ, (∀ a, frob a ≤ 1 → frob (gradFull ξ a) ≤ M) → (∀ s ∈ unitTime, frob (q s) ≤ B) →
          |f ν t q - f ν' t q| ≤ 2 * (t * M + B) * wasserstein ν ν') ∧ ∀ t, 0 ≤ t → ∀ q, Q2 q → ∀ ν ∈ LawsOn lam, ∀ η : ℕ → Measure (Vec k), (∀ i, η i ∈ LawsOn lam) → Tendsto (fun i => wasserstein (η i) ν) atTop (𝓝 0) →
          Tendsto (fun i => f (η i) t q) atTop (𝓝 (f ν t q))
/-- [CX], Theorem 2.2, the first sentence of part (2) and the Hopf formula of part (2d), pp. 7-8:
"Let H : H → R satisfy that H⌊_C is locally Lipschitz and C^*-increasing. Then, the following holds: [...] For every Lipschitz and C^*-increasing ψ : C → R, there is a viscosity solution f : R_+ × C → R of HJ(H, C̊, H; ψ) unique in the class (2.1). In addition, f satisfies the following: [...] Under an additional assumption that C has the Fenchel–Moreau property, [...] if ψ is convex, then f(t,x) = sup_{z∈C} inf_{y∈C} { ψ(y) + ⟨x − y, z⟩_H + tH(z) }, ∀(t,x) ∈ R_+ × C."
Standing assumptions of [CX, Sections 1.2 and 2]: `H` is a finite-dimensional Hilbert space, `C` a closed convex cone with `cl(C - C)` the whole space, `H` continuous. The theorem is quoted there from [CXcones, Theorem 1.2], which also asks that `C` is pointed. [CX] does not repeat this. We ask it, so the input is weaker than the print. Parts (1), (2a), (2b), (2c) and the Hopf-Lax formula are not used and are left out. By [CX, p. 8] the initial value is asked on the interior only.
Example: `E = ℝ`, `C = [0,∞)`, `H = 0`, `ψ = 0`. Then `f = 0`, and the formula gives `sup_z inf_y (x - y) z = 0`, attained at `z = 0`. -/
def CX_Theorem_2_2 : Prop := ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (C : Set E) (H ψ : E → ℝ), ClosedCone C → Pointed C → Generating C → Continuous H → LocallyLipschitzOn C H → DualIncreasing C H → LipOn C ψ → DualIncreasing C ψ → ∃ f : ℝ → E → ℝ,
      (SolvesCX (interior C) H f ∧ (∀ x ∈ interior C, f 0 x = ψ x) ∧ ClassCX C f) ∧ (∀ f' : ℝ → E → ℝ, SolvesCX (interior C) H f' → (∀ x ∈ interior C, f' 0 x = ψ x) →
        ClassCX C f' → ∀ t, 0 ≤ t → ∀ x ∈ C, f' t x = f t x) ∧ (FenchelMoreau C → ConvexOn ℝ C ψ → ∀ t, 0 ≤ t → ∀ x ∈ C, (f t x : EReal) = coneHopf C H ψ t x)
/-- [CX], Appendix B, Proposition B.1, p. 39:
"For every j ∈ J, the closed convex cone C^j possesses the Fenchel–Moreau property: for g : C^j → (−∞,∞] not identically equal to ∞, we have g^{**} = g if and only if g is convex, lower semicontinuous and (C^j)^*-increasing."
Here `J` is the set of all partitions of `[0,1)` and `C^j` the cone of nondecreasing positive semidefinite vectors on `j`. Only uniform partitions are stated, the paper uses no others, so the input is weaker than the print.
Example: `k = K = 1`. The cone is `[0,∞)` in `ℝ`, and this is the classical theorem for nondecreasing convex functions on a half line. -/
def CX_Proposition_B_1 : Prop := ∀ k K : ℕ, 0 < k → 0 < K → FenchelMoreau (UGrid.cone k K)
end SpinGlass
end

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass

/-- Theorem 2.1, for a probability `ν` on a finite subset of `ℝ^k`, where `R` is the largest norm of its points. The functional `ψ_ν`, given on step paths by the one-site recursion, has a unique continuous extension to integrable paths. It is Lipschitz with constant `R²`. On square-integrable paths there is a slope `p_ν(q)` in the cone, below `D_ν`, with the stated Lipschitz bound, the upper bound for the quadratic remainder and, for two paths with trace at most `b`, the lower bound, and on a step path it is the second moment of the conditional spin mean at a minimizing field. -/
theorem path_convexity {k : ℕ} (ν : FiniteLaw k) : ∃ (ψ : Path k → ℝ) (p : Path k → Path k),
      -- the value on step paths, with a true and attained infimum
      (∀ l : Grid k, l.Valid → (∃ h, ∀ h', ν.objective l h ≤ ν.objective l h') ∧ ψ l.path = ν.stepValue l) ∧
      -- the extension and its uniqueness
      (∀ q q', Q1 q → Q1 q' → |ψ q' - ψ q| ≤ ν.radius ^ 2 * normOne (q' - q)) ∧ (∀ f : Path k → ℝ, (∀ l : Grid k, l.Valid → f l.path = ν.stepValue l) → FiniteLaw.L1Continuous f → ∀ q, Q1 q → f q = ψ q) ∧
      -- the slope
      (∀ q, Q2 q → OrderedPath (p q) ∧ ∀ s ∈ unitTime, (ν.second - p q s).PosSemidef) ∧ (∀ q q', Q2 q → Q2 q' → normTwo (p q' - p q) ≤ 2 * ν.radius ^ 4 * normTwo (q' - q)) ∧
      -- both sides of the supporting inequality
      (∀ q q', Q2 q → Q2 q' → 0 ≤ remainder ψ (p q) q q' ∧ remainder ψ (p q) q q' ≤ ν.radius ^ 4 * normTwo (q' - q) ^ 2) ∧
      -- the lower modulus, with `W` the positive root of the covariance
      (∀ q q', Q2 q → Q2 q' → ∀ b, TraceBound q b → TraceBound q' b → ∀ W : Mat k, W.PosSemidef → W * W = ν.cov → modulus ν.radius b * compressSq W (q' - q) ≤ remainder ψ (p q) q q') ∧
      -- the slope on each interval of a step path
      (∀ l : Grid k, l.Valid → ∀ h, (∀ h', ν.objective l h ≤ ν.objective l h') → ∀ s ∈ unitTime, p l.path s = ν.spinMoment l h s) := by
  sorry

/-- Theorem 2.1, last part. The range of the covariance is the span of the spin differences, and the covariance is positive definite there. -/
theorem covariance_span {k : ℕ} (ν : FiniteLaw k) : LinearMap.range (Matrix.toEuclideanLin ν.cov) = Submodule.span ℝ {v | ∃ s ∈ ν.supp, ∃ t ∈ ν.supp, v = s - t} ∧
    ∀ v ∈ Submodule.span ℝ {v | ∃ s ∈ ν.supp, ∃ t ∈ ν.supp, v = s - t}, v ≠ 0 → 0 < inner ℝ v (Matrix.toEuclideanLin ν.cov v) := by
  sorry
end SpinGlass
end

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass

/-- The limits over step paths in `freeEnergy` and `phi` exist, for `k ≥ 1`, the covariance assumptions and a probability `λ` on the closed unit ball. Let `q` be an integrable path of the cone. (1) The filter of the step paths that tend to `q` in `L¹` is not trivial. (2) Along it `stepFreeEnergy` converges to `freeEnergy`, for every `N` and `t ≥ 0`. (3) Along it `stepPhi` converges to `phi`, for every law `ν` on the support of `λ`. (4) For such `ν` the supremum in `stepPhi` is, on every step path, over a set that is bounded above. Hypotheses of the whole statement: `CHI_Lemma_2_1`, used for (2), and `CHI_Lemma_2_2`, used for (3). Its last part gives (4) directly. -/
theorem step_limits
    (chi21 : CHI_Lemma_2_1) (chi22 : CHI_Lemma_2_2)
    {k : ℕ} (hk : 0 < k) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Mat k → ℝ} {X : ∀ N : ℕ, (Fin N → Vec k) → Ω → ℝ} (hξ : CovarianceAssumptions ξ X P)
    {lam : Measure (Vec k)} [IsProbabilityMeasure lam] (hlam : InUnitBall lam) : (∀ q : Path k, Q1 q → (comap (fun l : {l : Grid k // l.Valid} => normOne (l.1.path - q)) (𝓝 0)).NeBot) ∧
    (∀ N, ∀ t, 0 ≤ t → ∀ q, Q1 q → Tendsto (fun l : {l : Grid k // l.Valid} => stepFreeEnergy ξ X P lam N t l.1) (comap (fun l : {l : Grid k // l.Valid} => normOne (l.1.path - q)) (𝓝 0)) (𝓝 (freeEnergy ξ X P lam N t q))) ∧
    (∀ ν ∈ LawsOn lam, ∀ q, Q1 q → Tendsto (fun l : {l : Grid k // l.Valid} => stepPhi ν l.1) (comap (fun l : {l : Grid k // l.Valid} => normOne (l.1.path - q)) (𝓝 0)) (𝓝 (phi ν q))) ∧
    (∀ ν ∈ LawsOn lam, ∀ l : Grid k, l.Valid → BddAbove (Set.range fun h : {h : Vec k → ℝ // BoundedBorel h} => lawObjective ν l h.1)) := by
  sorry

/-- Theorem 3.1. For every `t ≥ 0` and `q ∈ 𝒬₂` the self-overlap-corrected enriched free energy converges to `min_ν {Ent(ν | λ) + f^ν(t, q)}` over the laws on the support of `λ`, where `f^ν(t, q)` is the Hopf value (3.1). The value `f^ν(t, q)` is a real number and the minimum is attained. Hypotheses: `k ≥ 1`, the covariance assumptions on `ξ` and `X_N`, `λ` is a probability on the closed unit ball, and six public results of others (`CHI_...`, `CX_...`). -/
theorem hopf_formula
    (chi11 : CHI_Theorem_1_1) (chi22 : CHI_Lemma_2_2)
    (chi52 : CHI_Definition_5_2) (chi61 : CHI_Proposition_6_1) (cx22 : CX_Theorem_2_2) (cxB1 : CX_Proposition_B_1)
    {k : ℕ} (hk : 0 < k) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Mat k → ℝ} {X : ∀ N : ℕ, (Fin N → Vec k) → Ω → ℝ} (hξ : CovarianceAssumptions ξ X P)
    {lam : Measure (Vec k)} [IsProbabilityMeasure lam] (hlam : InUnitBall lam)
    {t : ℝ} (ht : 0 ≤ t) {q : Path k} (hq : Q2 q) : (∀ ν ∈ LawsOn lam, hopfValue ξ ν t q ≠ ⊥ ∧ hopfValue ξ ν t q ≠ ⊤) ∧ ∃ m : ℝ, IsLeast {v : EReal | ∃ ν ∈ LawsOn lam, v = entropy ν lam + hopfValue ξ ν t q} (m : EReal) ∧
      Tendsto (fun N => freeEnergy ξ X P lam N t q) atTop (𝓝 m) := by
  sorry

/-- Proposition 3.2, with the gradient `g_ν` defined before it. For a law `ν` on the support of `λ` there is a map `g` on `𝒬₂` that satisfies (3.2), has values in `𝒬_∞` between `0` and `D_ν`, and is unique almost everywhere among the fields of symmetric matrices in `L²`. For every `t ≥ 0` and `q ∈ 𝒬₂` the Hopf value is the attained maximum of `φ_ν(y) + ⟨q - y, g(y)⟩ + t H(g(y))` over `y ∈ 𝒬₂`. The maximum is also attained among the `y` that solve the fixed-point equation (3.4), have `y - q ∈ 𝒬_∞`, and satisfy the stated bound. Hypotheses: as in Theorem 3.1, but only the three results `CHI_Lemma_2_2`, `CHI_Definition_5_2` and `CHI_Proposition_6_1`. -/
theorem single_maximum
    (chi22 : CHI_Lemma_2_2) (chi52 : CHI_Definition_5_2)
    (chi61 : CHI_Proposition_6_1)
    {k : ℕ} (hk : 0 < k) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Mat k → ℝ} {X : ∀ N : ℕ, (Fin N → Vec k) → Ω → ℝ} (hξ : CovarianceAssumptions ξ X P)
    {lam : Measure (Vec k)} [IsProbabilityMeasure lam] (hlam : InUnitBall lam)
    {ν : Measure (Vec k)} (hν : ν ∈ LawsOn lam) : ∃ g : Path k → Path k,
      -- the gradient (3.2), its bounds and its uniqueness
      (∀ y, Q2 y → IsSlope ν y (g y) ∧ Qinf (g y) ∧ (∀ s ∈ unitTime, (secondMoment ν - g y s).PosSemidef) ∧ ∀ p, SymL2 p → IsSlope ν y p → p =ᵐ[volume.restrict unitTime] g y) ∧ ∀ t, 0 ≤ t → ∀ q, Q2 q →
        -- the attained maximum (3.3)
        IsGreatest {v : EReal | ∃ y, Q2 y ∧ v = (trialValue ξ ν t q y (g y) : ℝ)}
          (hopfValue ξ ν t q) ∧
        -- a maximizer with (3.4) and with the bound on `y - q`
        IsGreatest {v : EReal | ∃ y, Q2 y ∧ (∀ s ∈ unitTime, y s = q s + t • gradSym ξ (g y s)) ∧ Qinf (y - q) ∧ (∃ M, IsGreatest {m | ∃ A : Mat k, A.PosSemidef ∧ (secondMoment ν - A).PosSemidef ∧
                m = frob (gradSym ξ A)} M ∧ ∀ s ∈ unitTime, frob (y s - q s) ≤ t * M) ∧ v = (trialValue ξ ν t q y (g y) : ℝ)}
          (hopfValue ξ ν t q) := by
  sorry
end SpinGlass
end

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace SpinGlass
/-- The objects of Theorem 1.1 exist. For every `β > 0` there is exactly one Parisi measure. For every probability `ν` on `[0,1]` there are finite-level cascades whose measures tend to `ν`, the laws of their arrays and of their random sampling laws converge, and for a measure with finitely many levels the limit is its own cascade. So `cascadeLaw` and `samplingMean` are the limits which their definitions name. The uniqueness and the limit of the laws of the arrays are themselves parts of `Cited`. Hypotheses: `Cited` (13 public results, one of them from an earlier paper of the same author). -/
theorem cascade_exists (C : Cited) : (∀ β : ℝ, 0 < β → ∃! μ, IsParisiMeasure β μ) ∧ ∀ ν : ProbabilityMeasure Level, (toward ν).NeBot ∧ Tendsto FiniteLevels.law (toward ν) (𝓝 (cascadeLaw ν)) ∧
      (∀ Φ : ProbabilityMeasure Arr → ℝ, Continuous Φ → Tendsto (fun c : FiniteLevels => ∫ e, Φ (addSigns (c.quenched e)) ∂FiniteLevels.envLaw)
          (toward ν) (𝓝 (samplingMean ν Φ))) ∧ ∀ c : FiniteLevels, c.measure = ν → cascadeLaw ν = c.law := by
  sorry
section
variable {β : ℝ} {μ : ProbabilityMeasure Level}

/-- Theorem 1.1, first sentence. At a uniform root `o`, `R_o` converges in law to `R_*` and `𝒬_o` converges in distribution to `𝒬_*`. Hypotheses: `1 < β`, `μ` is the Parisi measure, the largest entry of `S` tends to zero along the networks, and `Cited` (13 public results, one of them from an earlier paper of the same author). -/
theorem uniform_root (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ)
    (N : ℕ → Network) (hN : diffuse N) : (∀ F : Arr → ℝ, Continuous F → Tendsto (fun m => avg (N m) fun o => arrayMean β (N m) ![o] fun R => F (R 0)) atTop
        (𝓝 (∫ r, F r ∂(signedLaw μ : Measure Arr)))) ∧ ∀ Φ : ProbabilityMeasure Arr → ℝ, Continuous Φ → Tendsto (fun m => avg (N m) fun o => lawMean β (N m) ![o] fun q => Φ (q 0)) atTop
        (𝓝 (samplingMean μ Φ)) := by
  sorry

/-- Theorem 1.1, second sentence. At `s` sites reached from a uniform root by at most `D` steps of the `S`-walk, the arrays converge jointly to copies of the same array, and the conditional laws converge jointly to copies of the same random law. Hypotheses: `1 < β`, `μ` is the Parisi measure, the largest entry of `S` tends to zero along the networks, and `Cited` (13 public results, one of them from an earlier paper of the same author). -/
theorem bounded_walks (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ)
    (N : ℕ → Network) (hN : diffuse N) (s D : ℕ)
    (w : ∀ m, Selection (N m) s) (hw : ∀ m, Walks (N m) D (w m)) : (∀ F : (Fin s → Arr) → ℝ, Continuous F → Tendsto (fun m => ∑ x, w m x * arrayMean β (N m) x F) atTop
        (𝓝 (∫ r, F (fun _ => r) ∂(signedLaw μ : Measure Arr)))) ∧ ∀ Φ : (Fin s → ProbabilityMeasure Arr) → ℝ, Continuous Φ → Tendsto (fun m => ∑ x, w m x * lawMean β (N m) x Φ) atTop
        (𝓝 (samplingMean μ fun q => Φ fun _ => q)) := by
  sorry

/-- Theorem 1.1, tori. The same at deterministic sites with mutual graph distances at most `D`, uniformly in the side length `L ≥ 3` and in the sites, as `d → ∞`. Hypotheses: `1 < β`, `μ` is the Parisi measure, and `Cited` (13 public results, one of them from an earlier paper of the same author). -/
theorem torus_sites (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ) (s D : ℕ) : (∀ F : (Fin s → Arr) → ℝ, Continuous F → ∀ ε : ℝ, 0 < ε → ∃ d₀ : ℕ, ∀ d (hd : 0 < d) L (hL : 3 ≤ L), d₀ ≤ d →
        ∀ x : Fin s → Site (torus d L hd hL), Near (torus d L hd hL) D x →
          |arrayMean β (torus d L hd hL) x F - ∫ r, F (fun _ => r) ∂(signedLaw μ : Measure Arr)| ≤ ε) ∧ ∀ Φ : (Fin s → ProbabilityMeasure Arr) → ℝ, Continuous Φ → ∀ ε : ℝ, 0 < ε → ∃ d₀ : ℕ,
      ∀ d (hd : 0 < d) L (hL : 3 ≤ L), d₀ ≤ d → ∀ x : Fin s → Site (torus d L hd hL), Near (torus d L hd hL) D x →
          |lawMean β (torus d L hd hL) x Φ - samplingMean μ fun q => Φ fun _ => q| ≤ ε := by
  sorry

/-- Theorem 1.1, tori, infinite volume first. For each `i` let the side lengths `L i j ≥ 3` of boxes of dimension `d i` tend to infinity along a sequence on which the laws at the sites `x i j`, with mutual graph distances at most `D`, converge, `z i` being the mean of the test function in the limit. Then `z i` tends to the mean under the cascade as `d i → ∞`. This holds along any such subsequences. Hypotheses: `1 < β`, `μ` is the Parisi measure, and `Cited` (13 public results, one of them from an earlier paper of the same author). -/
theorem volume_first (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ) (s D : ℕ)
    (d : ℕ → ℕ) (hd : ∀ i, 0 < d i) (hlim : Tendsto d atTop atTop)
    (L : ℕ → ℕ → ℕ) (hL : ∀ i j, 3 ≤ L i j) (hvol : ∀ i, Tendsto (L i) atTop atTop)
    (x : ∀ i j, Fin s → Site (torus (d i) (L i j) (hd i) (hL i j)))
    (hx : ∀ i j, Near (torus (d i) (L i j) (hd i) (hL i j)) D (x i j)) : (∀ F : (Fin s → Arr) → ℝ, Continuous F → ∀ z : ℕ → ℝ, (∀ i, Tendsto (fun j => arrayMean β (torus (d i) (L i j) (hd i) (hL i j)) (x i j) F)
        atTop (𝓝 (z i))) → Tendsto z atTop (𝓝 (∫ r, F (fun _ => r) ∂(signedLaw μ : Measure Arr)))) ∧ ∀ Φ : (Fin s → ProbabilityMeasure Arr) → ℝ, Continuous Φ → ∀ z : ℕ → ℝ,
      (∀ i, Tendsto (fun j => lawMean β (torus (d i) (L i j) (hd i) (hL i j)) (x i j) Φ)
        atTop (𝓝 (z i))) → Tendsto z atTop (𝓝 (samplingMean μ fun q => Φ fun _ => q)) := by
  sorry

/-- Theorem 1.1, the limiting absolute overlap. Its law is `μ`, with support `[0,Q]` and `0 < Q < 1`. The support is itself a part of `Cited`, `FullSupport`. Hypotheses: `1 < β`, `μ` is the Parisi measure, and `Cited` (13 public results, one of them from an earlier paper of the same author). -/
theorem absolute_overlap (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ) : (signedLaw μ : Measure Arr).map (fun r => magnitude (r (rowPair 0))) = (μ : Measure Level) ∧ ∃ Q : Level, 0 < (Q : ℝ) ∧ (Q : ℝ) < 1 ∧
      (μ : Measure Level).support = {q : Level | (q : ℝ) ∈ Set.Icc 0 (Q : ℝ)} := by
  sorry

/-- Theorem 1.1, ultrametricity: `|R_*^{ac}| ≥ min (|R_*^{ab}|, |R_*^{bc}|)` for all triples of different replicas at once, almost surely. Hypotheses: `1 < β`, `μ` is the Parisi measure, and `Cited` (13 public results, one of them from an earlier paper of the same author). -/
theorem ultrametric (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ) : ∀ᵐ r ∂(signedLaw μ : Measure Arr), ∀ a b c : ℕ, a ≠ b → b ≠ c → a ≠ c → min |entry r a b| |entry r b c| ≤ |entry r a c| := by
  sorry

/-- Theorem 1.1, the conditional law. Given the signed array on the first `l ≥ 2` samples, the law of `|R_*^{1,l+1}|` is `(1/l) μ + (1/l) ∑_{a=2}^l δ_{|R_*^{1a}|}`. The pair of samples `1` and `l+1` is `rowPair (l-1)`, the pairs of samples `1` and `a`, `2 ≤ a ≤ l`, are `rowPair 0, …, rowPair (l-2)`. Hypotheses: `1 < β`, `μ` is the Parisi measure, and `Cited` (13 public results, one of them from an earlier paper of the same author). -/
theorem conditional_overlap (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ)
    (l : ℕ) (hl : 2 ≤ l) : ∀ᵐ r ∂(signedLaw μ : Measure Arr), condDistrib (fun r : Arr => magnitude (r (rowPair (l - 1)))) (past l)
          (signedLaw μ : Measure Arr) (past l r) = (l : ℝ≥0∞)⁻¹ • ((μ : Measure Level) + ∑ a ∈ Finset.range (l - 1), Measure.dirac (magnitude (r (rowPair a)))) := by
  sorry

/-- Theorem 1.1, the variance over a uniform root and the disorder, for a bounded Borel function `f` that is continuous on `[0,1]` at `μ`-almost every point (`VarianceTest`). The limit is `Var_μ(f) / 3`. Hypotheses: `1 < β`, `μ` is the Parisi measure, the largest entry of `S` tends to zero along the networks, and `Cited` (13 public results, one of them from an earlier paper of the same author). -/
theorem variance_root (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ)
    (N : ℕ → Network) (hN : diffuse N) (f : ℝ → ℝ) (hf : VarianceTest μ f) : Tendsto (fun m => variance (fun z : Site (N m) × Noise (N m) => pairMean β (N m) f z.1 z.2)
      ((rootLaw (N m)).prod (noiseLaw (N m)))) atTop (𝓝 (thirdVariance μ f)) := by
  sorry

/-- Theorem 1.1, last sentence. On tori the root is fixed and the variance is over the disorder alone, for the same functions `f` (`VarianceTest`). For `d → ∞` the limit is again `Var_μ(f) / 3`, uniformly in the side length `L ≥ 3` and the root. Hypotheses: `1 < β`, `μ` is the Parisi measure, and `Cited` (13 public results, one of them from an earlier paper of the same author). -/
theorem variance_torus (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ)
    (f : ℝ → ℝ) (hf : VarianceTest μ f) (ε : ℝ) (hε : 0 < ε) : ∃ d₀ : ℕ, ∀ d (hd : 0 < d) L (hL : 3 ≤ L), d₀ ≤ d → ∀ x : Site (torus d L hd hL),
      |variance (pairMean β (torus d L hd hL) f x) (noiseLaw (torus d L hd hL)) - thirdVariance μ f| ≤ ε := by
  sorry
end
end SpinGlass
end

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace SpinGlass
section
variable {β : ℝ} {μ : ProbabilityMeasure Level}
/-- Regular graphs of diverging degree. Theorem 1.1, first sentence, holds along every sequence of simple graphs in which every site has `D m ≥ 1` neighbors, if `D m → ∞`. Apart from being positive, nothing is assumed about the number of sites, and nothing about the geometry. `N m` is the network of the graph `G m`: the two clauses give all its entries. Hypotheses: `1 < β`, `μ` is the Parisi measure, and `Cited` (13 public results, one of them from an earlier paper of the same author). -/
theorem regular_graphs (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ)
    (n D : ℕ → ℕ) (hn : ∀ m, 0 < n m) (hD : ∀ m, 0 < D m) (hlim : Tendsto D atTop atTop)
    (G : ∀ m, SimpleGraph (Fin (n m)))
    (hG : ∀ m x, ({y | (G m).Adj x y} : Set (Fin (n m))).ncard = D m) : ∃ N : ℕ → Network, (∀ m, ∃ h : (N m).n = n m, ∀ x y, ((G m).Adj (Fin.cast h x) (Fin.cast h y) → (N m).S x y = 1 / (D m : ℝ)) ∧
        (¬(G m).Adj (Fin.cast h x) (Fin.cast h y) → (N m).S x y = 0)) ∧ diffuse N ∧ (∀ F : Arr → ℝ, Continuous F → Tendsto (fun m => avg (N m) fun o => arrayMean β (N m) ![o] fun R => F (R 0)) atTop
          (𝓝 (∫ r, F r ∂(signedLaw μ : Measure Arr)))) ∧ ∀ Φ : ProbabilityMeasure Arr → ℝ, Continuous Φ → Tendsto (fun m => avg (N m) fun o => lawMean β (N m) ![o] fun q => Φ (q 0)) atTop
          (𝓝 (samplingMean μ Φ)) := by
  sorry
/-- The disorder does not average out. The variance, over a uniform root and the disorder, of the mean `⟨|R^{12}|⟩` of the absolute overlap over two independent samples tends to `Var_μ / 3`, and this is positive. The limit is along networks for which the largest entry of `S` tends to zero. Hypotheses: `1 < β`, `μ` is the Parisi measure, and `Cited` (13 public results, one of them from an earlier paper of the same author). -/
theorem not_self_averaging (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ) : 0 < thirdVariance μ (fun s => s) ∧ ∀ N : ℕ → Network, diffuse N → Tendsto (fun m => variance (fun z : Site (N m) × Noise (N m) =>
          pairMean β (N m) (fun s => s) z.1 z.2)
        ((rootLaw (N m)).prod (noiseLaw (N m)))) atTop (𝓝 (thirdVariance μ fun s => s)) := by
  sorry

/-- Proposition 5.1, the pair estimate: the pressure cost of a spatial variation of the overlap. The constant `a` depends on `β` alone. For every number `m` of parts and every tolerance `ε` there is a bound `b` such that, for all symmetric stochastic `S` and `T` with entries at most `b` and every partition into `m` parts, the pairs are covered by at most `exp (ε n)` classes with profiles `r`. On a class `z - r` vanishes in the mean on each part and is small under `S` and `T`, and the pressure on every nonempty subset is at most `2 P - a ‖(I - S) r‖²_{2,n} + ε`, with the mean over the sites in this norm. No sign is assumed for the matrix `S`: it may have negative eigenvalues. That `r` consists of bin averages of `z`, as in the paper, is not stated here. Hypotheses: `1 < β`, `μ` is the Parisi measure, and `Cited` (13 public results, one of them from an earlier paper of the same author). -/
theorem pair_estimate (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ) : ∃ a : ℝ, 0 < a ∧ ∀ (m : ℕ) (ε : ℝ), 0 < ε → ∃ b : ℝ, 0 < b ∧ ∀ N : Network, (∀ x y, N.S x y ≤ b) →
      ∀ T : Site N → Site N → ℝ, IsKernel T → (∀ x y, T x y ≤ b) → ∀ part : Site N → Fin m, ∃ (ι : Type) (_ : Fintype ι) (cls : ι → Finset (Fin 2 → Spin N)) (r : ι → Site N → ℝ),
        (Fintype.card ι : ℝ) ≤ Real.exp (ε * N.n) ∧ (∀ σ, ∃ i, σ ∈ cls i) ∧ ∀ i, (∀ x, |r i x| ≤ 1) ∧ (∀ σ ∈ cls i, (∀ j, ∑ x ∈ Finset.univ.filter (fun x => part x = j), (prodSpin N σ x - r i x) = 0) ∧
            sqNorm N (act N.S fun x => prodSpin N σ x - r i x) ≤ ε ∧ sqNorm N (act T fun x => prodSpin N σ x - r i x) ≤ ε) ∧ ∀ A ⊆ cls i, A.Nonempty → pressureOn β N A ≤
              2 * parisi β μ - a * sqNorm N (fun x => r i x - act N.S (r i) x) + ε := by
  sorry
end
end SpinGlass
end
