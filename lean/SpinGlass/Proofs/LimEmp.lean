-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimDefs

/-! Empirical measures of independent samples converge weakly. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Cav

private theorem emp_integral (n : ℕ) (h : ℕ → Hil) (f : BoundedContinuousFunction Hil ℝ) :
    ∫ x, f x ∂(emp n h : Measure Hil) =
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), f (h i) := by
  change ∫ x, f x ∂(((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (n + 1), Measure.dirac (h i)) = _
  rw [integral_smul_measure, integral_finsetSum_measure fun i _ => f.integrable _]
  simp only [integral_dirac, smul_eq_mul]
  congr 1
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- The mass of a set is the mean of its indicator. -/
private theorem emp_mass (n : ℕ) (h : ℕ → Hil) {U : Set Hil} (hU : MeasurableSet U) :
    (emp n h : Measure Hil) U = ENNReal.ofReal
      ((∑ i ∈ Finset.range (n + 1), U.indicator (fun _ => (1 : ℝ)) (h i)) / ((n + 1 : ℕ) : ℝ)) := by
  change (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (n + 1), Measure.dirac (h i)) U = _
  rw [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul,
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.div_eq_inv_mul, ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.dirac_apply' _ hU]
  by_cases hi : h i ∈ U <;> simp [hi]

private theorem mass_tendsto (ν : ProbabilityMeasure Hil) {U : Set Hil} (hU : MeasurableSet U) :
    ∀ᵐ h ∂Measure.infinitePi (fun _ : ℕ => (ν : Measure Hil)),
      Tendsto (fun n => (emp n h : Measure Hil) U) atTop (𝓝 ((ν : Measure Hil) U)) := by
  let P := Measure.infinitePi (fun _ : ℕ => (ν : Measure Hil))
  have hmp := fun i => measurePreserving_eval_infinitePi (fun _ : ℕ => (ν : Measure Hil)) i
  let g : Hil → ℝ := U.indicator fun _ => (1 : ℝ)
  have hg : Measurable g := measurable_const.indicator hU
  have hgi : Integrable g (ν : Measure Hil) := (integrable_const (1 : ℝ)).indicator hU
  let X : ℕ → (ℕ → Hil) → ℝ := fun i h => g (h i)
  have hind : iIndepFun X P := iIndepFun_infinitePi (P := fun _ : ℕ => (ν : Measure Hil))
    (X := fun _ x => g x) fun _ => hg
  have hmap : ∀ i, P.map (X i) = (ν : Measure Hil).map g := fun i => by
    rw [← (hmp i).map_eq, Measure.map_map hg (hmp i).measurable]
    rfl
  have hX : ∀ i, Measurable (X i) := fun i => hg.comp (measurable_pi_apply i)
  have hlaw := strong_law_ae_real (μ := P) X ((hmp 0).integrable_comp_of_integrable hgi)
    (fun i j hij => hind.indepFun hij)
    fun i => ⟨(hX i).aemeasurable, (hX 0).aemeasurable, by rw [hmap, hmap]⟩
  have hmean : ∫ h, X 0 h ∂P = (ν : Measure Hil).real U := by
    have h1 := integral_map (hX 0).aemeasurable (f := fun x : ℝ => x) (μ := P)
      aestronglyMeasurable_id
    rw [← h1, hmap, integral_map hg.aemeasurable (f := fun x : ℝ => x) aestronglyMeasurable_id]
    exact integral_indicator_one hU
  rw [hmean] at hlaw
  filter_upwards [hlaw] with h hh
  have h2 := (tendsto_add_atTop_iff_nat 1).mpr hh
  have h3 := (ENNReal.continuous_ofReal.tendsto _).comp h2
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h3
  refine h3.congr fun n => ?_
  rw [emp_mass n h hU]
  rfl

private theorem open_sup {X : Type} [TopologicalSpace X] [MeasurableSpace X] {B : Set (Set X)}
    (hB : TopologicalSpace.IsTopologicalBasis B) [Countable B] (μ : Measure X) {O : Set X}
    (hO : IsOpen O) : μ O = ⨆ s : {s : Finset B // ⋃ b ∈ s, (b : Set X) ⊆ O},
      μ (⋃ b ∈ s.1, (b : Set X)) := by
  classical
  have hdir : Directed (· ⊆ ·) fun s : {s : Finset B // ⋃ b ∈ s, (b : Set X) ⊆ O} =>
      ⋃ b ∈ s.1, (b : Set X) := by
    intro s t
    refine ⟨⟨s.1 ∪ t.1, ?_⟩, ?_, ?_⟩
    · rw [Finset.set_biUnion_union]
      exact Set.union_subset s.2 t.2
    · exact Set.biUnion_mono (fun b hb => Finset.mem_union_left _ hb) fun _ _ => le_rfl
    · exact Set.biUnion_mono (fun b hb => Finset.mem_union_right _ hb) fun _ _ => le_rfl
  rw [← hdir.measure_iUnion]
  congr 1
  refine Set.Subset.antisymm (fun x hx => ?_) (Set.iUnion_subset fun s => s.2)
  obtain ⟨b, hb, hxb, hbO⟩ := hB.isOpen_iff.mp hO x hx
  have h1 : ⋃ c ∈ ({⟨b, hb⟩} : Finset B), (c : Set X) = b := by
    rw [Finset.set_biUnion_singleton]
  refine Set.mem_iUnion.mpr ⟨⟨{⟨b, hb⟩}, by rw [h1]; exact hbO⟩, ?_⟩
  rw [h1]
  exact hxb

theorem emp_tendsto (ν : ProbabilityMeasure Hil) :
    ∀ᵐ h ∂Measure.infinitePi (fun _ : ℕ => (ν : Measure Hil)),
      Tendsto (fun n => emp n h) atTop (𝓝 ν) := by
  obtain ⟨B, hBc, -, hB⟩ := TopologicalSpace.exists_countable_basis Hil
  have hBc' : Countable B := hBc.to_subtype
  have hall : ∀ᵐ h ∂Measure.infinitePi (fun _ : ℕ => (ν : Measure Hil)), ∀ s : Finset B,
      Tendsto (fun n => (emp n h : Measure Hil) (⋃ b ∈ s, (b : Set Hil))) atTop
        (𝓝 ((ν : Measure Hil) (⋃ b ∈ s, (b : Set Hil)))) :=
    ae_all_iff.mpr fun s => mass_tendsto ν
      (isOpen_biUnion fun b _ => hB.isOpen b.2).measurableSet
  filter_upwards [hall] with h hh
  refine tendsto_of_forall_isOpen_le_liminf_nat' fun O hO => ?_
  rw [open_sup hB _ hO]
  refine iSup_le fun s => ?_
  rw [← (hh s.1).liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun n => measure_mono s.2)

theorem continuous_emp (n : ℕ) : Continuous (emp n) := by
  refine continuous_iff_continuousAt.mpr fun h => ?_
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f => ?_
  simp only [emp_integral]
  have hc : Continuous fun h : ℕ → Hil => ((n + 1 : ℕ) : ℝ)⁻¹ *
      ∑ i ∈ Finset.range (n + 1), f (h i) :=
    continuous_const.mul (continuous_finsetSum _ fun i _ => f.continuous.comp (continuous_apply i))
  exact hc.tendsto h

private theorem masses_aux {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (f : X → Measure Hil) [∀ x, IsProbabilityMeasure (f x)]
    (h : ∀ O, IsOpen O → LowerSemicontinuous fun x => f x O) : Measurable f :=
  Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (S := {O | IsOpen O}) (BorelSpace.measurable_eq) isPiSystem_isOpen
    fun O hO => (h O hO).measurable

/-- The Borel sets of the weak topology contain the sets that make all masses measurable. -/
theorem measurable_masses : Measurable[borel (ProbabilityMeasure Hil)]
    fun p : ProbabilityMeasure Hil => (p : Measure Hil) := by
  refine @masses_aux (ProbabilityMeasure Hil) _ (borel _)
    (@BorelSpace.mk _ _ (borel _) rfl) _ (fun p => inferInstance)
    fun O hO => ?_
  refine lowerSemicontinuous_iff_le_liminf.mpr fun p => ?_
  exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto (L := 𝓝 p) (μs := id) tendsto_id hO

end SpinGlass.Cav
