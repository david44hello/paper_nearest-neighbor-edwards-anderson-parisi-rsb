-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimDefs
public import SpinGlass.Proofs.SphSample

/-! Almost sure properties of independent samples from a random law. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Cav

/-- Almost sure properties of the samples, one law at a time. -/
theorem ae_sampled {X E : Type*} [MeasurableSpace X] [MeasurableSpace E] {P : Measure X}
    {p : X → ProbabilityMeasure E} (hp : Measurable p) {A : Set (X × (ℕ → E))}
    (hA : MeasurableSet A)
    (h : ∀ᵐ x ∂P, ∀ᵐ v ∂Measure.infinitePi (fun _ : ℕ => (p x : Measure E)), (x, v) ∈ A) :
    ∀ᵐ z ∂sampled P p, z ∈ A := by
  let κ : Kernel X (ℕ → E) := ⟨_, measurable_iid hp⟩
  haveI : IsMarkovKernel κ := ⟨fun x => by
    change IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ => (p x : Measure E)); infer_instance⟩
  have hm : Measurable fun x =>
      (Measure.infinitePi fun _ : ℕ => (p x : Measure E)).map (Prod.mk x) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp_rw [Measure.map_apply measurable_prodMk_left hs]
    exact Kernel.measurable_kernel_prodMk_left (κ := κ) hs
  rw [ae_iff, show {z | ¬ z ∈ A} = Aᶜ from rfl, sampled, Measure.bind_apply hA.compl hm.aemeasurable,
    lintegral_eq_zero_iff (Measure.measurable_measure.mp hm _ hA.compl)]
  filter_upwards [h] with x hx
  rw [Measure.map_apply measurable_prodMk_left hA.compl]
  exact hx

/-- The samples of the limit model lie in the unit ball. -/
theorem cavity_ball {β : ℝ} {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {G : Ω₁ → ProbabilityMeasure Hil} {Y : Ω₂ → Hil → ℝ}
    {G' : Ω₁ × Ω₂ → ProbabilityMeasure Hil} (hc : Cavity β P₁ P₂ G Y G') :
    ∀ᵐ z ∂sampled (P₁.prod P₂) G', ∀ i, ‖z.2 i‖ ≤ 1 := by
  have h1 : ∀ᵐ z ∂P₁.prod P₂, ∀ᵐ v ∂(G' z : Measure Hil), ‖v‖ ≤ 1 := by
    filter_upwards [hc.cavity, Measure.quasiMeasurePreserving_fst.ae hc.ball] with z hz hs
    rw [hz]
    exact (withDensity_absolutelyContinuous _ _).ae_le hs
  have hset : MeasurableSet {z : (Ω₁ × Ω₂) × (ℕ → Hil) | ∀ i, ‖z.2 i‖ ≤ 1} := by
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => measurableSet_le ?_ measurable_const
    exact ((measurable_pi_apply i).comp measurable_snd).norm
  refine ae_sampled hc.measG' hset ?_
  filter_upwards [h1] with z hz
  refine ae_all_iff.mpr fun i => ?_
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => (G' z : Measure Hil))
    i).quasiMeasurePreserving.ae hz

/-! ### The replicas as a measurable function of the noise -/

theorem measurable_replicas (β : ℝ) (N : Network) :
    Measurable fun g => (replicas β N g : Measure (ℕ → Spin N)) := by
  have h : Measurable (gibbsLaw β N) := by
    unfold gibbsLaw
    refine Measurable.subtype_mk (Measure.measurable_of_measurable_coe _ fun s _ => ?_)
    simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
    exact Finset.measurable_sum _ fun σ _ =>
      ((continuous_gibbs β N σ).measurable.ennreal_ofReal).mul measurable_const
  exact measurable_iid h

/-- Means over the replicas are integrable in the noise. -/
theorem integrable_replicas (β : ℝ) (N : Network) {f : (ℕ → Spin N) → ℝ} (hf : boundedBorel f) :
    Integrable (fun g => ∫ σ, f σ ∂(replicas β N g : Measure (ℕ → Spin N))) (noiseLaw N) := by
  obtain ⟨B, hB⟩ := hf.2
  let κ : Kernel (Noise N) (ℕ → Spin N) := ⟨_, measurable_replicas β N⟩
  have hκ : IsMarkovKernel κ := ⟨fun g => by
    change IsProbabilityMeasure (replicas β N g : Measure (ℕ → Spin N)); infer_instance⟩
  have h1 : StronglyMeasurable fun g => ∫ σ, f σ ∂κ g :=
    hf.1.stronglyMeasurable.integral_kernel (κ := κ)
  refine Integrable.of_bound h1.aestronglyMeasurable B (Eventually.of_forall fun g => ?_)
  have h2 := norm_integral_le_of_norm_le_const (μ := (replicas β N g : Measure (ℕ → Spin N)))
    (f := f) (C := B) (Eventually.of_forall fun σ => hB σ)
  rwa [probReal_univ, mul_one] at h2

end SpinGlass.Cav
