-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.MomEnergy

/-! The means over replicas used in the statements as finite sums, and marginals. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass

variable {I : Type} [Fintype I] [DecidableEq I] (β : ℝ) (N : Network)

theorem gibbsLaw_real (g : Noise N) (σ : Spin N) :
    (gibbsLaw β N g : Measure (Spin N)).real {σ} = gibbs β N g σ := by
  have h : (gibbsLaw β N g : Measure (Spin N)) {σ} = ENNReal.ofReal (gibbs β N g σ) := by
    change (∑ τ, ENNReal.ofReal (gibbs β N g τ) • Measure.dirac τ) {σ} = _
    simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply, Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Measure.real, h, ENNReal.toReal_ofReal (gibbs_nonneg β N g σ)]

theorem pi_gibbs_singleton (g : Noise N) (σ : I → Spin N) :
    (Measure.pi fun _ : I => (gibbsLaw β N g : Measure (Spin N))).real {σ} = gibbsN β N g σ := by
  rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun a _ => gibbsLaw_real β N g (σ a)

theorem integral_pi_gibbs (g : Noise N) (F : (I → Spin N) → ℝ) :
    ∫ σ, F σ ∂(Measure.pi fun _ : I => (gibbsLaw β N g : Measure (Spin N))) =
      ∑ σ, gibbsN β N g σ * F σ := by
  rw [integral_fintype Integrable.of_finite]
  exact Finset.sum_congr rfl fun σ _ => by rw [pi_gibbs_singleton, smul_eq_mul]

/-- Finitely many of the replicas. -/
theorem replicas_mean (g : Noise N) (φ : I ↪ ℕ) (F : (I → Spin N) → ℝ) :
    ∫ σ, F (fun a => σ (φ a)) ∂(replicas β N g : Measure (ℕ → Spin N)) =
      ∑ σ, gibbsN β N g σ * F σ := by
  classical
  have hm : Measurable fun (σ : ℕ → Spin N) (a : I) => σ (φ a) :=
    Measurable.of_eval fun a => measurable_pi_apply (φ a)
  -- the law of the chosen replicas is the finite product
  have hlaw : (replicas β N g : Measure (ℕ → Spin N)).map (fun σ a => σ (φ a)) =
      Measure.pi fun _ : I => (gibbsLaw β N g : Measure (Spin N)) := by
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
    let t : ℕ → Set (Spin N) := fun b => if h : ∃ a, φ a = b then s h.choose else Set.univ
    have ht : ∀ a, t (φ a) = s a := by
      intro a
      have h : ∃ a', φ a' = φ a := ⟨a, rfl⟩
      simp only [t, h, dite_true]
      rw [φ.injective h.choose_spec]
    have hset : (fun (σ : ℕ → Spin N) (a : I) => σ (φ a)) ⁻¹' Set.univ.pi s =
        Set.pi (Finset.univ.map φ) t := by
      ext σ
      simp [Set.mem_pi, ht]
    rw [hset]
    change (Measure.infinitePi fun _ : ℕ => (gibbsLaw β N g : Measure (Spin N))) _ = _
    rw [Measure.infinitePi_pi _ fun b _ => (Set.toFinite _).measurableSet, Finset.prod_map]
    exact Finset.prod_congr rfl fun a _ => by rw [ht]
  rw [← integral_pi_gibbs, ← hlaw,
    integral_map hm.aemeasurable (measurable_of_finite F).aestronglyMeasurable]

theorem pi_gibbs_real (g : Noise N) (A : Set (I → Spin N)) :
    (Measure.pi fun _ : I => (gibbsLaw β N g : Measure (Spin N))).real A =
      ∑ σ, gibbsN β N g σ * A.indicator (fun _ => 1) σ := by
  rw [← integral_pi_gibbs, integral_indicator_const _ (Set.toFinite A).measurableSet]
  simp

/-- The law of two different replicas among those of `I`. -/
theorem annMean_pair {i j : I} (h : i ≠ j) (F : Spin N → Spin N → ℝ) :
    annMean β N (fun σ : I → Spin N => F (σ i) (σ j)) =
      annMean β N fun ρ : Fin 2 → Spin N => F (ρ 0) (ρ 1) := by
  let φ : I ↪ ℕ := (Fintype.equivFin I).toEmbedding.trans Fin.valEmbedding
  let ψ : Fin 2 ↪ ℕ := ⟨![φ i, φ j], by
    have h' : φ i ≠ φ j := fun h' => h (φ.injective h')
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩
  unfold annMean
  congr 1; funext g
  rw [← replicas_mean β N g φ, ← replicas_mean β N g ψ]
  rfl

end SpinGlass
