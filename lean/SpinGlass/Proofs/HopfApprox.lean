-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.HopfFinite

/-! Finite laws approximate a law on a compact support. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass
variable {k : ℕ}

/-- The support of `λ` lies in the unit ball. -/
theorem norm_le_of_support {lam : Measure (Vec k)} (hlam : InUnitBall lam) {s : Vec k}
    (hs : s ∈ lam.support) : ‖s‖ ≤ 1 := by
  have h := Measure.support_subset_of_isClosed Metric.isClosed_closedBall (mem_ae_iff.2 hlam) hs
  simpa using h

open Classical in
/-- The law of a simple function, as a finite law. -/
def simpleLaw (ν : Measure (Vec k)) [IsProbabilityMeasure ν] (f : SimpleFunc (Vec k) (Vec k)) :
    FiniteLaw k where
  supp := f.range.filter fun c => 0 < ν (f ⁻¹' {c})
  weight c := (ν (f ⁻¹' {c})).toReal
  pos c hc := ENNReal.toReal_pos (Finset.mem_filter.1 hc).2.ne' (measure_ne_top _ _)
  total := by
    rw [Finset.sum_filter_of_ne fun c _ h => pos_iff_ne_zero.2 fun h0 =>
      h (by rw [h0, ENNReal.toReal_zero]), ← ENNReal.toReal_sum fun c _ => measure_ne_top _ _, f.sum_measure_preimage_singleton]
    have : f ⁻¹' (f.range : Set (Vec k)) = univ := by ext x; simp
    rw [this, measure_univ, ENNReal.toReal_one]

theorem simpleLaw_toMeasure (ν : Measure (Vec k)) [IsProbabilityMeasure ν]
    (f : SimpleFunc (Vec k) (Vec k)) : (simpleLaw ν f).toMeasure = ν.map f := by
  classical
  ext A hA
  rw [Measure.map_apply f.measurable hA]
  simp only [FiniteLaw.toMeasure, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
    simpleLaw, ENNReal.ofReal_toReal (measure_ne_top _ _), Measure.dirac_apply' _ hA]
  have h1 : f ⁻¹' A = f ⁻¹' ((f.range.filter (· ∈ A) : Finset (Vec k)) : Set (Vec k)) := by
    ext x; simp
  rw [h1, ← f.sum_measure_preimage_singleton, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : c ∈ A
  · by_cases h0 : ν (f ⁻¹' {c}) = 0 <;> simp [hc, h0]
  · simp [hc]

theorem wasserstein_nonneg (ν ν' : Measure (Vec k)) : 0 ≤ wasserstein ν ν' := by
  refine Real.sInf_nonneg ?_
  rintro c ⟨π, -, -, -, rfl⟩
  exact integral_nonneg fun _ => norm_nonneg _

/-- The coupling of a law with its image. -/
theorem wasserstein_map_le (ν : Measure (Vec k)) [IsProbabilityMeasure ν]
    (f : SimpleFunc (Vec k) (Vec k)) : wasserstein (ν.map f) ν ≤ ∫ s, ‖f s - s‖ ∂ν := by
  have hm : Measurable fun s : Vec k => (f s, s) := f.measurable.prodMk measurable_id
  refine csInf_le ⟨0, ?_⟩ ⟨ν.map fun s => (f s, s),
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance,
    ?_, ?_, ?_⟩
  · rintro c ⟨π, -, -, -, rfl⟩
    exact integral_nonneg fun _ => norm_nonneg _
  · rw [Measure.map_map measurable_fst hm]; rfl
  · rw [Measure.map_map measurable_snd hm]; exact Measure.map_id
  · rw [integral_map hm.aemeasurable
      (by fun_prop : Continuous fun z : Vec k × Vec k => ‖z.1 - z.2‖).aestronglyMeasurable]

theorem finite_approx {lam : Measure (Vec k)} [IsProbabilityMeasure lam] (hlam : InUnitBall lam)
    {ν : Measure (Vec k)} (hν : ν ∈ LawsOn lam) :
    ∃ η : ℕ → FiniteLaw k, (∀ i, ∀ s ∈ (η i).supp, s ∈ lam.support) ∧
      Tendsto (fun i => wasserstein (η i).toMeasure ν) atTop (𝓝 0) ∧
      Tendsto (fun i => secondMoment (η i).toMeasure) atTop (𝓝 (secondMoment ν)) := by
  haveI := hν.1
  obtain ⟨y₀, h₀⟩ := Measure.nonempty_support (IsProbabilityMeasure.ne_zero lam)
  let f : ℕ → SimpleFunc (Vec k) (Vec k) :=
    SimpleFunc.approxOn id measurable_id lam.support y₀ h₀
  have hmem : ∀ n x, f n x ∈ lam.support := SimpleFunc.approxOn_mem measurable_id h₀
  have hf1 : ∀ n x, ‖f n x‖ ≤ 1 := fun n x => norm_le_of_support hlam (hmem n x)
  have hae : ∀ᵐ x ∂ν, x ∈ lam.support := mem_ae_iff.2 hν.2
  have hlim : ∀ᵐ x ∂ν, Tendsto (fun n => f n x) atTop (𝓝 x) := hae.mono fun x hx =>
    SimpleFunc.tendsto_approxOn measurable_id h₀ (subset_closure hx)
  refine ⟨fun n => simpleLaw ν (f n), fun n s hs => ?_, ?_, ?_⟩
  · classical
    obtain ⟨x, rfl⟩ := SimpleFunc.mem_range.1 (Finset.mem_filter.1 hs).1
    exact hmem n x
  · simp only [simpleLaw_toMeasure]
    have h1 : Tendsto (fun n => ∫ s, ‖f n s - s‖ ∂ν) atTop (𝓝 (∫ _, (0 : ℝ) ∂ν)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 2)
        (fun n => ((f n).measurable.sub measurable_id).norm.aestronglyMeasurable)
        (integrable_const _) (fun n => ?_) (hlim.mono fun x hx => ?_)
      · filter_upwards [hae] with x hx
        rw [norm_norm]
        linarith [norm_sub_le (f n x) x, hf1 n x, norm_le_of_support hlam hx]
      · simpa using (hx.sub_const x).norm
    rw [integral_zero] at h1
    exact squeeze_zero (fun n => wasserstein_nonneg _ _) (fun n => wasserstein_map_le ν (f n)) h1
  · simp only [simpleLaw_toMeasure]
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    have hc : ∀ i : Fin k, Continuous fun x : Vec k => x i := fun i => by fun_prop
    have h1 : ∀ n, secondMoment (ν.map (f n)) i j = ∫ x, f n x i * f n x j ∂ν := fun n =>
      integral_map (f n).measurable.aemeasurable ((hc i).mul (hc j)).aestronglyMeasurable
    simp only [h1]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (((hc i).measurable.comp (f n).measurable).mul
        ((hc j).measurable.comp (f n).measurable)).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun x => ?_) (hlim.mono fun x hx =>
        (((hc i).tendsto x).comp hx).mul (((hc j).tendsto x).comp hx))
    rw [norm_mul]
    exact mul_le_one₀ ((PiLp.norm_apply_le (f n x) i).trans (hf1 n x)) (norm_nonneg _)
      ((PiLp.norm_apply_le (f n x) j).trans (hf1 n x))

end SpinGlass
