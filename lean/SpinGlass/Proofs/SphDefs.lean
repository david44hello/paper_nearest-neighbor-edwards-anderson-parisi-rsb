-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Defs.NetworkInputs

/-! Working definitions for the overlap law on a sphere: the two hypotheses of the theorem,
the abstract overlap array with its cross identities, and the scalar equation path by path. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass

/-- `p r` is the joint law of two scalar fields at time `Q` whose paths agree up to time `|r|`
and are independent afterwards, the second one reflected if `r < 0`. -/
def IsFieldLaw (β : ℝ) (μ : ProbabilityMeasure Level) (Q : ℝ) (p : ℝ → Measure (ℝ × ℝ)) :
    Prop :=
  Measurable p ∧ (∀ r, IsProbabilityMeasure (p r)) ∧ ∀ r : ℝ, |r| ≤ Q →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Bool → ℝ≥0 → Ω → ℝ) (X : Bool → ℝ → Ω → ℝ),
      ScalarPaths P β μ (fun _ _ => |r|) W X →
        p r = P.map fun ω => (X false Q ω, (if r < 0 then -1 else 1) * X true Q ω)

/-- A random measure `G` on the sphere `‖v‖² = Q`, a Gaussian field `Y` independent of it
with covariance `β² v·w`, and the reweighted measure `G'(dv) ∝ cosh (Y v) G(dv)`. Replicas
are independent samples from `G'`. `field` says that, given all signed overlaps, the fields
at two replicas have the law `p` at their overlap, and `flip` is the invariance of the
signed overlaps under a change of sign of single replicas. -/
structure SphereModel (β : ℝ) (Q : ℝ) (p : ℝ → Measure (ℝ × ℝ)) {Ω₁ Ω₂ : Type}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (P₁ : Measure Ω₁) (P₂ : Measure Ω₂)
    (G : Ω₁ → ProbabilityMeasure Hil) (Y : Ω₂ → Hil → ℝ)
    (G' : Ω₁ × Ω₂ → ProbabilityMeasure Hil) : Prop where
  measG : Measurable G
  sphere : ∀ᵐ ω ∂P₁, ∀ᵐ v ∂(G ω : Measure Hil), ‖v‖ ^ 2 = Q
  measY : Measurable (Function.uncurry Y)
  gauss : ∀ (s : Finset Hil) (c : Hil → ℝ), P₂.map (fun ω => ∑ v ∈ s, c v * Y ω v) =
    gaussianReal 0 (β ^ 2 * ‖∑ v ∈ s, c v • v‖ ^ 2).toNNReal
  measG' : Measurable G'
  cavity : ∀ᵐ z ∂P₁.prod P₂, (G' z : Measure Hil) =
    (G z.1 : Measure Hil).withDensity fun v =>
      ENNReal.ofReal (Real.cosh (Y z.2 v) / ∫ w, Real.cosh (Y z.2 w) ∂(G z.1 : Measure Hil))
  field : ∀ i j : ℕ, i ≠ j → ∀ (F : (Pair → ℝ) → ℝ) (ψ : ℝ × ℝ → ℝ),
    boundedBorel F → boundedBorel ψ →
    ∫ z, F (fun a => gram z.2 a.1.1 a.1.2) * ψ (Y z.1.2 (z.2 i), Y z.1.2 (z.2 j))
        ∂sampled (P₁.prod P₂) G' =
      ∫ z, F (fun a => gram z.2 a.1.1 a.1.2) * ∫ w, ψ w ∂p (gram z.2 i j)
        ∂sampled (P₁.prod P₂) G'
  flip : ∀ ε : ℕ → Bool,
    (sampled (P₁.prod P₂) G').map (fun z (a : Pair) =>
      signVal (ε a.1.1) * signVal (ε a.1.2) * gram z.2 a.1.1 a.1.2) =
    (sampled (P₁.prod P₂) G').map fun z (a : Pair) => gram z.2 a.1.1 a.1.2

namespace Sph

/-! ### The space `ℓ²` is separable -/

theorem separableSpace_hil : TopologicalSpace.SeparableSpace Hil := by
  have hc : (Set.range fun n : ℕ => lp.single (E := fun _ : ℕ => ℝ) 2 n (1 : ℝ)).Countable :=
    Set.countable_range _
  have hs := (hc.isSeparable.span (R := ℝ)).closure
  refine TopologicalSpace.isSeparable_univ_iff.mp (hs.mono fun x _ => ?_)
  have hx := lp.hasSum_single (p := 2) (by norm_num) x
  refine mem_closure_of_tendsto hx (Filter.Eventually.of_forall fun s => ?_)
  refine Submodule.sum_mem _ fun n _ => ?_
  have h : lp.single (E := fun _ : ℕ => ℝ) 2 n (x n) =
      x n • lp.single (E := fun _ : ℕ => ℝ) 2 n (1 : ℝ) := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)

instance secondCountable_hil : SecondCountableTopology Hil :=
  have := separableSpace_hil
  UniformSpace.secondCountable_of_separable Hil

theorem measurable_gram : Measurable gram := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  exact (measurable_pi_apply i).inner (measurable_pi_apply j)

/-! ### The overlap array -/

/-- A bounded Borel function of the entries with both labels below `n`. -/
def Old (n : ℕ) (F : Matrices → ℝ) : Prop :=
  boundedBorel F ∧ ∀ R R' : Matrices, (∀ a < n, ∀ b < n, R a b = R' a b) → F R = F R'

/-- The law of the signed overlaps of exchangeable vectors on the sphere `‖v‖² = Q`. -/
structure Overlaps (Q : ℝ) (L : Measure Matrices) : Prop where
  prob : IsProbabilityMeasure L
  symm : ∀ᵐ R ∂L, ∀ i j, R i j = R j i
  diag : ∀ᵐ R ∂L, ∀ i, R i i = Q
  bound : ∀ᵐ R ∂L, ∀ i j, |R i j| ≤ Q
  /-- Two vectors with extreme overlap are equal or opposite. -/
  top : ∀ᵐ R ∂L, ∀ i j k, |R i j| = Q → |R i k| = |R j k|
  perm : ∀ σ : Equiv.Perm ℕ, L.map (fun R i j => R (σ i) (σ j)) = L

/-- The cross identity for a pair of odd functions: a new label `n` is integrated out. -/
structure Cross (Q : ℝ) (L : Measure Matrices) (H K : ℝ → ℝ) : Prop where
  measH : Measurable H
  measK : Measurable K
  oddH : ∀ r ∈ Set.Icc 0 Q, H (-r) = -H r
  oddK : ∀ r ∈ Set.Icc 0 Q, K (-r) = -K r
  bdd : ∃ B, ∀ r ∈ Set.Icc (-Q) Q, |H r| ≤ B ∧ |K r| ≤ B
  cross : ∀ n i j : ℕ, i < n → j < n → ∀ F : Matrices → ℝ, Old n F →
    (n : ℝ) * ∫ R, F R * (R i n * H (R j n)) ∂L =
      ∫ R, F R * (∑ l ∈ Finset.range n, R i l * H (R j l) - K (R i j)) ∂L

/-- The difference between the diagonal and the off-diagonal right sides. -/
def defect (Q : ℝ) (H K : ℝ → ℝ) (r : ℝ) : ℝ := (Q - r) * (H Q - H r) - (K Q - K r)

/-- A sequence of test pairs which separates the levels: `1 - H m r` tends to zero, faster for
larger `r`, and the defect divided by it has the limit `g r`. -/
structure Profile (Q : ℝ) (g : ℝ → ℝ) (H K : ℕ → ℝ → ℝ) : Prop where
  top : ∀ m, H m Q = 1
  mono : ∀ m, MonotoneOn (H m) (Set.Icc 0 Q)
  one : ∀ t, 0 < t → t ≤ Q → Tendsto (fun m => H m t) atTop (𝓝 1)
  below : ∀ t, 0 ≤ t → t < Q → ∀ᶠ m in atTop, H m t < 1
  ratio : ∀ t s, 0 < t → t < s → s ≤ Q →
    Tendsto (fun m => (1 - H m s) / (1 - H m t)) atTop (𝓝 0)
  defect_lim : ∀ r, 0 ≤ r → r < Q →
    Tendsto (fun m => defect Q (H m) (K m) r / (1 - H m r)) atTop (𝓝 (g r))
  defect_bdd : ∃ B, ∀ m, ∀ r ∈ Set.Icc 0 Q, |defect Q (H m) (K m) r| ≤ B
  defect_le : ∀ c, c < Q → ∃ B, ∀ᶠ m in atTop, ∀ r ∈ Set.Icc 0 c,
    |defect Q (H m) (K m) r| ≤ B * (1 - H m r)

/-- `∫ (q - x)₊ μ(dq)`. -/
def excess (μ : ProbabilityMeasure Level) (x : ℝ) : ℝ :=
  ∫ q, max ((q : ℝ) - x) 0 ∂(μ : Measure Level)

/-! ### Test functions of the field and the pair law -/

/-- Odd `C¹` functions which grow at most exponentially together with the derivative. -/
def Test (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ (∀ x, f (-x) = -f x) ∧
    ∃ C : ℝ, ∀ x, |f x| ≤ C * Real.exp (C * |x|) ∧ |deriv f x| ≤ C * Real.exp (C * |x|)

/-- `∫ tanh x₁ f(x₂) p_r(dx)`. -/
def crossMean (p : ℝ → Measure (ℝ × ℝ)) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ z, Real.tanh z.1 * f z.2 ∂p r

/-- `β⁻² ∫ x₁ f(x₂) p_r(dx) - r ∫ f'(x₂) p_r(dx)`. -/
def fieldMean (β : ℝ) (p : ℝ → Measure (ℝ × ℝ)) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  (β ^ 2)⁻¹ * ∫ z, z.1 * f z.2 ∂p r - r * ∫ z, deriv f z.2 ∂p r

/-- Marginals, moments and reflection of the pair law. -/
structure PairFacts (Q : ℝ) (p : ℝ → Measure (ℝ × ℝ)) (lam : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure lam
  moment : ∀ c : ℝ, Integrable (fun x => Real.exp (c * |x|)) lam
  fst : ∀ r : ℝ, |r| ≤ Q → (p r).map Prod.fst = lam
  snd : ∀ r : ℝ, |r| ≤ Q → (p r).map Prod.snd = lam
  top : p Q = lam.map fun x => (x, x)
  neg : ∀ r ∈ Set.Icc 0 Q, p (-r) = (p r).map fun z => (z.1, -z.2)

/-! ### The scalar equation, path by path -/

/-- A bounded drift, nondecreasing and Lipschitz in space. -/
structure Drift (b : ℝ → ℝ → ℝ) (K : ℝ) : Prop where
  bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x, |b s x| ≤ K
  slope : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x y, x ≤ y → 0 ≤ b s y - b s x ∧ b s y - b s x ≤ K * (y - x)
  meas : ∀ x : ℝ → ℝ, ContinuousOn x (Set.Icc 0 1) →
    AEStronglyMeasurable (fun s => b s (x s)) (volume.restrict (Set.Icc 0 1))

/-- `x` solves `x_t = z_t + ∫_0^t b(s,x_s) ds` on `[0,1]`. -/
def Flow (b : ℝ → ℝ → ℝ) (z x : ℝ → ℝ) : Prop :=
  ContinuousOn x (Set.Icc 0 1) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, x t = z t + ∫ s in (0 : ℝ)..t, b s (x s)

/-- The drift `β² α_μ(s) u(s,x)`. -/
def drift (β : ℝ) (μ : ProbabilityMeasure Level) (s x : ℝ) : ℝ :=
  β ^ 2 * (cdf μ s * slopeU β μ s x)

/-- The past of a process up to time `s`. -/
@[instance_reducible] def hist {Ω : Type} (W : ℝ≥0 → Ω → ℝ) (s : ℝ) : MeasurableSpace Ω :=
  ⨆ r : {r : ℝ≥0 // (r : ℝ) ≤ s}, MeasurableSpace.comap (W r) inferInstance

/-- A Brownian motion and the solution that it drives, with everything measurable and all
paths continuous. -/
structure Model (β : ℝ) (μ : ProbabilityMeasure Level) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ) (X : ℝ → Ω → ℝ) : Prop where
  brown : IsBrownianReal W P
  measW : ∀ t, Measurable (W t)
  contW : ∀ ω, Continuous fun t => W t ω
  measX : ∀ t, Measurable (X t)
  adapted : ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable[hist W t] (X t)
  flow : ∀ ω, Flow (drift β μ) (fun t => β * W t.toNNReal ω) (fun t => X t ω)

/-- `𝔼 u(r,X_r) f(X_Q)`. -/
def corr (β : ℝ) (μ : ProbabilityMeasure Level) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ → Ω → ℝ) (Q : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ ω, slopeU β μ r (X r ω) * f (X Q ω) ∂P

/-- The size of `𝔼 exp (θ X_Q)`. -/
def amp (β : ℝ) (μ : ProbabilityMeasure Level) (Q θ : ℝ) : ℝ :=
  Real.exp (θ ^ 2 * β ^ 2 * Q / 2 + θ * β ^ 2 * ∫ s in (0 : ℝ)..Q, cdf μ s)

/-! ### The Gaussian field -/

/-- A jointly measurable centered Gaussian field on `ℓ²` with covariance `β² v·w`. -/
structure IsField (β : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → Hil → ℝ) :
    Prop where
  meas : Measurable (Function.uncurry Y)
  gauss : ∀ (s : Finset Hil) (c : Hil → ℝ), P.map (fun ω => ∑ v ∈ s, c v * Y ω v) =
    gaussianReal 0 (β ^ 2 * ‖∑ v ∈ s, c v • v‖ ^ 2).toNNReal

/-- The density `∏ cosh y(v_k) / (∫ cosh y dG)ⁿ` of `n` samples from the reweighted measure. -/
def boostDensity (G : Measure Hil) (y : Hil → ℝ) {n : ℕ} (v : Fin n → Hil) : ℝ :=
  (∏ k, Real.cosh (y (v k))) / (∫ w, Real.cosh (y w) ∂G) ^ n

end Sph
end SpinGlass
