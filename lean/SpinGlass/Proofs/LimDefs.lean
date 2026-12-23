-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.MomLink
public import SpinGlass.Proofs.SphDefs

/-! Working definitions for Section 6.4: the measure without the couplings at one site and
the field at this site, Gaussian means as functions of the covariance, arrays of vectors in
`ℓ²`, the limit model with its reweighted measure, and the identities of the limit. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Cav

/-! ### One site is cut off -/

/-- The noise with all couplings at `u` set to zero. -/
def mask (N : Network) (u : Site N) (g : Noise N) : Noise N :=
  fun e => if e.1 = u ∨ e.2 = u then 0 else g e

/-- The field at `u`: the part of the energy with couplings at `u`, without the spin `σ_u`. -/
def fieldAt (β : ℝ) (N : Network) (u : Site N) (g : Noise N) (σ : Spin N) : ℝ :=
  signVal (σ u) * (energy β N g σ - energy β N (mask N u g) σ)

/-- The mean of `cosh` of the field under the measure without the couplings at `u`. -/
def partZ (β : ℝ) (N : Network) (u : Site N) (g : Noise N) : ℝ :=
  ∑ σ, gibbs β N (mask N u g) σ * Real.cosh (fieldAt β N u g σ)

/-- Mean over a uniform root `o`, a step `u` from `o` and the noise. -/
def rootMean (N : Network) (f : Site N → Site N → Noise N → ℝ) : ℝ :=
  avg N fun o => ∑ u, N.S o u * ∫ g, f o u g ∂noiseLaw N

/-- The matrix of the local overlaps at `o`, with ones on the diagonal. -/
def ov (N : Network) (o : Site N) {ι : Type} (σ : ι → Spin N) (i j : ι) : ℝ :=
  siteOverlap N o (σ i) (σ j)

/-- The covariance of the fields at `u` of given configurations. -/
def covAt (β : ℝ) (N : Network) (u : Site N) {ι : Type} (σ : ι → Spin N) : Matrix ι ι ℝ :=
  fun i j => β ^ 2 * (siteOverlap N u (σ i) (σ j) -
    N.S u u * (signVal (σ i u) * signVal (σ j u)))

/-- `K` is the law of the local array at a uniform root under the measure without the
couplings at a random neighbor of the root. -/
def IsFreeLaw (β : ℝ) (N : Network) (K : ProbabilityMeasure Arr) : Prop :=
  ∀ F : Arr → ℝ, boundedBorel F → ∫ r, F r ∂(K : Measure Arr) = rootMean N fun o u g =>
    ∫ σ, F (localArray N o σ) ∂(replicas β N (mask N u g) : Measure (ℕ → Spin N))

/-! ### Gaussian means and quotients -/

section gaussian
variable {ι : Type} [Fintype ι]

/-- The mean of `Φ` under the centered Gaussian law with covariance `Q`. -/
def gaussMean [DecidableEq ι] (Q : Matrix ι ι ℝ) (Φ : (ι → ℝ) → ℝ) : ℝ :=
  ∫ z, Φ (fun i => z i) ∂multivariateGaussian (0 : EuclideanSpace ℝ ι) Q

/-- At most exponential growth. -/
def Tail (Φ : (ι → ℝ) → ℝ) : Prop := ∃ D : ℝ, ∀ z, |Φ z| ≤ D * Real.exp (D * ∑ i, |z i|)

end gaussian

/-- Continuous functions of one variable with exponential growth at the rate `D`. -/
def Growth (D : ℝ) (φ : ℝ → ℝ) : Prop := Continuous φ ∧ ∀ x, |φ x| ≤ D * Real.exp (D * |x|)

/-- `n` replicas and `M` more for the normalizer. -/
abbrev Rep (n M : ℕ) := Fin n ⊕ Fin M

/-- The label of a replica. -/
def lab {n M : ℕ} : Rep n M → ℕ
  | .inl a => a
  | .inr j => n + j

/-- `∏ φ_a(z_a)` divided by the power `n` of the mean of `cosh` over the other replicas. -/
def quot {n M : ℕ} (φ : Fin n → ℝ → ℝ) (z : Rep n M → ℝ) : ℝ :=
  (∏ a, φ a (z (.inl a))) / ((∑ j, Real.cosh (z (.inr j))) / M) ^ n

/-! ### Vectors in `ℓ²` -/

/-- The array of the scalar products, cut off to `[-1,1]`. -/
def arrOf (v : ℕ → Hil) : Arr :=
  fun p => Set.projIcc (-1 : ℝ) 1 (by norm_num) (inner ℝ (v p.1.1) (v p.1.2))

theorem measurable_arrOf : Measurable arrOf := by
  refine Measurable.of_eval fun p => ?_
  exact continuous_projIcc.measurable.comp
    ((measurable_pi_apply p.1.1).inner (measurable_pi_apply p.1.2))

theorem arrOf_apply {v : ℕ → Hil} (hv : ∀ i, ‖v i‖ ≤ 1) (p : Pair) :
    (arrOf v p : ℝ) = inner ℝ (v p.1.1) (v p.1.2) := by
  have h : |inner ℝ (v p.1.1) (v p.1.2)| ≤ 1 := (abs_real_inner_le_norm _ _).trans
    (by nlinarith [hv p.1.1, hv p.1.2, norm_nonneg (v p.1.1), norm_nonneg (v p.1.2)])
  unfold arrOf
  rw [Set.projIcc_of_mem (by norm_num) (abs_le.mp h)]

/-- The Gram matrix with the diagonal replaced by one. -/
def full {ι : Type} [DecidableEq ι] (v : ι → Hil) (i j : ι) : ℝ :=
  if i = j then 1 else inner ℝ (v i) (v j)

/-- The mean of the first `n + 1` point masses. -/
def emp (n : ℕ) (h : ℕ → Hil) : ProbabilityMeasure Hil :=
  ⟨((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (n + 1), Measure.dirac (h i), ⟨by
    simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, measure_univ,
      Finset.sum_const, Finset.card_range, smul_eq_mul, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _)⟩⟩

/-- All finite quadratic forms of the array with unit diagonal are nonnegative. -/
def Psd (r : Arr) : Prop :=
  ∀ (n : ℕ) (c : Fin n → ℝ), 0 ≤ ∑ i, ∑ j, c i * c j * entry r i j

/-! ### The limit model -/

/-- The weight `exp (β² (1 - ‖v‖²) / 2) cosh (y v)`. -/
def weight (β : ℝ) (y : Hil → ℝ) (v : Hil) : ℝ :=
  Real.exp (β ^ 2 * (1 - ‖v‖ ^ 2) / 2) * Real.cosh (y v)

/-- The mean of `φ (y v + z)` over a Gaussian variable `z` of variance `β² (1 - ‖v‖²)`. -/
def smear (β : ℝ) (y : Hil → ℝ) (φ : ℝ → ℝ) (v : Hil) : ℝ :=
  ∫ x, φ (y v + β * Real.sqrt (1 - ‖v‖ ^ 2) * x) ∂gaussianReal 0 1

section model
variable {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]

/-- A random measure `G` on the unit ball, an independent Gaussian field `Y` with covariance
`β² v·w`, and the reweighted measure `G'`. -/
structure Cavity (β : ℝ) (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) (G : Ω₁ → ProbabilityMeasure Hil)
    (Y : Ω₂ → Hil → ℝ) (G' : Ω₁ × Ω₂ → ProbabilityMeasure Hil) : Prop where
  measG : Measurable G
  ball : ∀ᵐ ω ∂P₁, ∀ᵐ v ∂(G ω : Measure Hil), ‖v‖ ≤ 1
  field : Sph.IsField β P₂ Y
  measG' : Measurable G'
  cavity : ∀ᵐ z ∂P₁.prod P₂, (G' z : Measure Hil) =
    (G z.1 : Measure Hil).withDensity fun v =>
      ENNReal.ofReal (weight β (Y z.2) v / ∫ w, weight β (Y z.2) w ∂(G z.1 : Measure Hil))

/-- The cavity formula along a sequence of networks: `n` replicas, a continuous function of
their overlaps at the root, and a function of the field at the neighbor for each replica. -/
def CavityLimit (β : ℝ) (N : ℕ → Network) (P₁ : Measure Ω₁) (P₂ : Measure Ω₂)
    (G : Ω₁ → ProbabilityMeasure Hil) (Y : Ω₂ → Hil → ℝ) : Prop :=
  ∀ (n : ℕ) (D B : ℝ), 0 ≤ D → ∀ φ : Fin n → ℝ → ℝ, (∀ a, Growth D (φ a)) →
    ∀ T : (Fin n → Fin n → ℝ) → ℝ, Continuous T → (∀ m, |T m| ≤ B) →
    Tendsto (fun m => rootMean (N m) fun o u g => (∑ σ : Fin n → Spin (N m),
        gibbsN β (N m) (mask (N m) u g) σ * (T (ov (N m) o σ) *
          ∏ a, φ a (fieldAt β (N m) u g (σ a)))) / partZ β (N m) u g ^ n) atTop
      (𝓝 (∫ w, (∫ v : Fin n → Hil, T (full v) * ∏ a, smear β (Y w.2) (φ a) (v a)
        ∂Measure.pi fun _ => (G w.1 : Measure Hil)) /
          (∫ v, weight β (Y w.2) v ∂(G w.1 : Measure Hil)) ^ n ∂P₁.prod P₂))

/-- The conditional mean `tanh (Y v_a)` of the spin of replica `a`. -/
def mag (Y : Ω₂ → Hil → ℝ) (z : (Ω₁ × Ω₂) × (ℕ → Hil)) (a : ℕ) : ℝ := Real.tanh (Y z.1.2 (z.2 a))

/-- The arrays at the root and the spins at a neighbor converge to those of the model. -/
def SpinLimit (β : ℝ) (N : ℕ → Network) (P₁ : Measure Ω₁) (P₂ : Measure Ω₂)
    (Y : Ω₂ → Hil → ℝ) (G' : Ω₁ × Ω₂ → ProbabilityMeasure Hil) : Prop :=
  ∀ F : Arr → ℝ, Continuous F → ∀ A : Finset ℕ,
    Tendsto (fun m => rootMean (N m) fun o u g => ∫ σ, F (localArray (N m) o σ) *
        ∏ a ∈ A, signVal (σ a u) ∂(replicas β (N m) g : Measure (ℕ → Spin (N m)))) atTop
      (𝓝 (∫ z, F (arrOf z.2) * ∏ a ∈ A, mag Y z a ∂sampled (P₁.prod P₂) G'))

/-- The identities which the limit model inherits from the networks. -/
structure Identities (β : ℝ) (μ : ProbabilityMeasure Level) (P₁ : Measure Ω₁) (P₂ : Measure Ω₂)
    (G : Ω₁ → ProbabilityMeasure Hil) (Y : Ω₂ → Hil → ℝ)
    (G' : Ω₁ × Ω₂ → ProbabilityMeasure Hil) : Prop extends Cavity β P₁ P₂ G Y G' where
  energy : ∫ z, (arrOf z.2 (rowPair 0) : ℝ) ^ 2 ∂sampled (P₁.prod P₂) G' =
    ∫ q, (q : ℝ) ^ 2 ∂(μ : Measure Level)
  site : ∀ (i j : ℕ) (hij : i < j) (F : Arr → ℝ), Measurable F →
    Integrable (fun z => F (arrOf z.2)) (sampled (P₁.prod P₂) G') →
    ∫ z, F (arrOf z.2) * (mag Y z i * mag Y z j) ∂sampled (P₁.prod P₂) G' =
      ∫ z, F (arrOf z.2) * (arrOf z.2 ⟨(i, j), hij⟩ : ℝ) ∂sampled (P₁.prod P₂) G'
  moments : ∀ (I : Type) [Fintype I] [DecidableEq I] (γ : I → Bool) (k : ℕ), Groups γ k →
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ A : Finset I, A.Nonempty → ∀ r s : ℝ, |r| ≤ s → s ≤ 1 →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : I → ℝ≥0 → Ω → ℝ) (X : I → ℝ → Ω → ℝ),
      ScalarPaths P β μ (groupMatrix γ |r| s) W X →
    ∀ (ι : I ↪ ℕ) (F : Arr → ℝ), Measurable F → (∀ x, 0 ≤ F x) →
      Integrable (fun z => F (arrOf z.2)) (sampled (P₁.prod P₂) G') →
      (∀ x, F x ≠ 0 → ∀ a b, a ≠ b → |entry x (ι a) (ι b) - groupMatrix γ r s a b| < η) →
      |∫ z, F (arrOf z.2) * (∏ a ∈ A, mag Y z (ι a) - signMoment P X γ r A)
          ∂sampled (P₁.prod P₂) G'| ≤ ε * ∫ z, F (arrOf z.2) ∂sampled (P₁.prod P₂) G'
  mean : ∫ z, Y z.1.2 (z.2 0) * mag Y z 0 ∂sampled (P₁.prod P₂) G' =
    β ^ 2 * (∫ z, ‖z.2 0‖ ^ 2 ∂sampled (P₁.prod P₂) G' - ∫ q, (q : ℝ) ^ 2 ∂(μ : Measure Level))
  flip : ∀ ε : ℕ → Bool, (sampled (P₁.prod P₂) G').map (fun z => signFlip ε (arrOf z.2)) =
    (sampled (P₁.prod P₂) G').map fun z => arrOf z.2

/-- The indicator of `v_j` in the ball of radius `δ` about `v_i`, divided by the mass of the
ball under the law of the replicas. -/
def near {X : Type*} (p : X → ProbabilityMeasure Hil) (δ : ℝ) (z : X × (ℕ → Hil)) (i j : ℕ) : ℝ :=
  open Classical in
  if dist (z.2 j) (z.2 i) < δ then ((p z.1 : Measure Hil).real (Metric.ball (z.2 i) δ))⁻¹ else 0

end model

/-! ### Squares and absolute values of the entries -/

/-- The entries `r_ab²`. -/
def sqArr (r : Arr) : Arr := fun p => ⟨(r p : ℝ) ^ 2, by
  obtain ⟨h₁, h₂⟩ := (r p).2; constructor <;> nlinarith⟩

/-- The squares of the levels. -/
def sqLevel (q : Level) : Level := ⟨(q : ℝ) ^ 2, by
  obtain ⟨h₁, h₂⟩ := q.2; constructor <;> nlinarith⟩

/-- The entries `|r_ab|`. -/
def absArr (r : Arr) : Arr := fun p => FiniteLevels.embed (magnitude (r p))

end SpinGlass.Cav
