-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimEmp

/-! The weak limit of empirical measures as a measurable function of the samples. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Cav

/-- A compact metrizable space that contains the unit ball. -/
private abbrev Cube := ℕ → Set.Icc (-1 : ℝ) 1

private def toCube (x : Hil) : Cube := fun j => Set.projIcc (-1 : ℝ) 1 (by norm_num) (x j)

private theorem toCube_cont : Continuous toCube :=
  continuous_pi fun j => continuous_projIcc.comp
    ((continuous_apply j).comp (lp.uniformContinuous_coe (p := 2)).continuous)

/-- A measurable inverse on the unit ball, by the theorem of Lusin and Souslin. -/
private theorem exists_inverse : ∃ b : Cube → Hil, Measurable b ∧
    ∀ x : Hil, ‖x‖ ≤ 1 → b (toCube x) = x := by
  let s : Set Hil := {x | ‖x‖ ≤ 1}
  have hs : MeasurableSet s := (isClosed_le continuous_norm continuous_const).measurableSet
  have hst : StandardBorelSpace s := hs.standardBorel
  let f : s → Cube := fun x => toCube x
  have hf : Measurable f := toCube_cont.measurable.comp measurable_subtype_coe
  have hinj : Function.Injective f := by
    intro x y hxy
    refine Subtype.ext (lp.ext (funext fun j => ?_))
    have hc : ∀ z : s, (z : Hil) j ∈ Set.Icc (-1 : ℝ) 1 := fun z =>
      abs_le.mp ((lp.norm_apply_le_norm (by norm_num) (z : Hil) j).trans z.2)
    have h1 := congrArg Subtype.val (congrFun hxy j)
    simp only [f, toCube] at h1
    rwa [Set.projIcc_of_mem _ (hc x), Set.projIcc_of_mem _ (hc y)] at h1
  obtain ⟨b, hb, hbf⟩ := (hf.measurableEmbedding hinj).exists_measurable_extend
    (g := fun x : s => (x : Hil)) measurable_subtype_coe fun _ => ⟨0⟩
  exact ⟨b, hb, fun x hx => congrFun hbf ⟨x, hx⟩⟩

private theorem strong_open {X Z : Type} [MeasurableSpace X] [TopologicalSpace Z]
    [TopologicalSpace.PseudoMetrizableSpace Z] {L : X → Z} (hL : StronglyMeasurable L)
    {U : Set Z} (hU : IsOpen U) : MeasurableSet (L ⁻¹' U) := by
  borelize Z
  exact hL.measurable hU.measurableSet

/-- A strongly measurable function to the probability measures makes the masses measurable. -/
private theorem masses_meas {X : Type} [MeasurableSpace X] {L : X → ProbabilityMeasure Cube}
    (hL : StronglyMeasurable L) : Measurable fun x => (L x : Measure Cube) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (S := {O : Set Cube | IsOpen O}) BorelSpace.measurable_eq isPiSystem_isOpen fun O hO => ?_
  refine measurable_of_Ioi fun y => ?_
  have hlsc : LowerSemicontinuous fun p : ProbabilityMeasure Cube => (p : Measure Cube) O :=
    lowerSemicontinuous_iff_le_liminf.mpr fun p =>
      ProbabilityMeasure.le_liminf_measure_open_of_tendsto (L := 𝓝 p) (μs := id) tendsto_id hO
  exact strong_open hL (hlsc.isOpen_preimage y)

theorem exists_limit : ∃ Φ : (ℕ → Hil) → ProbabilityMeasure Hil, Measurable Φ ∧
    ∀ (h : ℕ → Hil) (G₀ : ProbabilityMeasure Hil), (∀ᵐ v ∂(G₀ : Measure Hil), ‖v‖ ≤ 1) →
      Tendsto (fun n => emp n h) atTop (𝓝 G₀) → Φ h = G₀ := by
  obtain ⟨b, hb, hbc⟩ := exists_inverse
  have hpol : TopologicalSpace.IsCompletelyMetrizableSpace (ProbabilityMeasure Cube) := by
    letI := TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure Cube)
    infer_instance
  have hne : Nonempty (ProbabilityMeasure Cube) := ⟨(emp 0 0).map toCube⟩
  let L : (ℕ → Hil) → ProbabilityMeasure Cube := fun h =>
    limUnder atTop fun n => (emp n h).map toCube
  have hL : StronglyMeasurable L := StronglyMeasurable.limUnder fun n =>
    ((ProbabilityMeasure.continuous_map toCube_cont).comp (continuous_emp n)).stronglyMeasurable
  refine ⟨fun h => (L h).map b, ?_, fun h G₀ hG hlim => ?_⟩
  · exact ((Measure.measurable_map b hb).comp (masses_meas hL)).subtype_mk
  · have h1 : L h = G₀.map toCube := (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
      _ _ hlim toCube_cont).limUnder_eq
    refine Subtype.ext ?_
    change Measure.map b (L h : Measure Cube) = G₀
    rw [h1, ProbabilityMeasure.toMeasure_map, Measure.map_map hb toCube_cont.measurable]
    have h2 : b ∘ toCube =ᵐ[(G₀ : Measure Hil)] id := by
      filter_upwards [hG] with v hv using hbc v hv
    rw [Measure.map_congr h2, Measure.map_id]

end SpinGlass.Cav
