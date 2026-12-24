-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimDefs
public import SpinGlass.Proofs.FinToward

/-! Squares of the entries of a cascade. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Cav

theorem continuous_sqArr : Continuous sqArr :=
  continuous_pi fun p => Continuous.subtype_mk
    ((continuous_subtype_val.comp (continuous_apply p)).pow 2) _

private theorem continuous_sqLevel : Continuous sqLevel :=
  Continuous.subtype_mk (continuous_subtype_val.pow 2) _

/-- The same cascade with the squares of the levels. -/
private def sqF (c : FiniteLevels) : FiniteLevels where
  r := c.r
  m := c.m
  first := c.first
  last := c.last
  mono := c.mono
  q j := sqLevel (c.q j)
  levels i j h := by
    have h1 : (c.q i : ℝ) < c.q j := c.levels h
    have h2 := (c.q i).2.1
    change ((c.q i : ℝ) ^ 2) < (c.q j : ℝ) ^ 2
    nlinarith

private theorem sqF_measure (c : FiniteLevels) : (sqF c).measure = c.measure.map sqLevel := by
  refine ProbabilityMeasure.toMeasure_injective (Measure.ext fun s hs => ?_)
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply continuous_sqLevel.measurable hs]
  change (∑ j : Fin (c.r + 1), ENNReal.ofReal (c.m j.succ - c.m j.castSucc) •
    Measure.dirac (sqLevel (c.q j))) s = (∑ j : Fin (c.r + 1),
      ENNReal.ofReal (c.m j.succ - c.m j.castSucc) • Measure.dirac (c.q j)) (sqLevel ⁻¹' s)
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ (continuous_sqLevel.measurable hs)]
  rfl

private theorem sqF_law (c : FiniteLevels) : (sqF c).law = c.law.map sqArr := by
  refine ProbabilityMeasure.toMeasure_injective (Measure.ext fun s hs => ?_)
  have hsq := continuous_sqArr.measurable
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hsq hs]
  change (FiniteLevels.envLaw.bind fun e => ((sqF c).quenched e : Measure Arr)) s =
    (FiniteLevels.envLaw.bind fun e => (c.quenched e : Measure Arr)) (sqArr ⁻¹' s)
  rw [Measure.bind_apply hs (sqF c).measurable_quenched.aemeasurable,
    Measure.bind_apply (hsq hs) c.measurable_quenched.aemeasurable]
  refine lintegral_congr fun e => ?_
  change ((Measure.infinitePi fun _ : ℕ => (c.leafLaw e : Measure c.Leaf)).map
    fun α : ℕ → c.Leaf => sqArr (c.leafArray α)) s =
      ((Measure.infinitePi fun _ : ℕ => (c.leafLaw e : Measure c.Leaf)).map c.leafArray)
        (sqArr ⁻¹' s)
  exact (Measure.map_apply (hsq.comp c.measurable_leafArray) hs).trans
    (Measure.map_apply c.measurable_leafArray (hsq hs)).symm

theorem cascade_square (C : Cited) (μ : ProbabilityMeasure Level) :
    cascadeLaw (μ.map sqLevel) = (cascadeLaw μ).map sqArr := by
  haveI := toward_neBot μ
  have h1 : Tendsto sqF (toward μ) (toward (μ.map sqLevel)) := by
    refine tendsto_comap_iff.mpr ?_
    have h2 : FiniteLevels.measure ∘ sqF = fun c => c.measure.map sqLevel := funext sqF_measure
    rw [h2]
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ tendsto_comap
      continuous_sqLevel
  have h3 := (C.cascadeReconstruction (μ.map sqLevel)).1.comp h1
  have h4 : FiniteLevels.law ∘ sqF = fun c => c.law.map sqArr := funext sqF_law
  rw [h4] at h3
  exact tendsto_nhds_unique h3 (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (C.cascadeReconstruction μ).1 continuous_sqArr)

theorem cascade_nonneg (C : Cited) (μ : ProbabilityMeasure Level) :
    ∀ᵐ r ∂(cascadeLaw μ : Measure Arr), ∀ p, 0 ≤ (r p : ℝ) := by
  haveI := toward_neBot μ
  refine ae_all_iff.mpr fun p => ?_
  -- the negative part of the entry has mean zero
  let f : BoundedContinuousFunction Arr ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun r => max (-(r p : ℝ)) 0,
      ((continuous_subtype_val.comp (continuous_apply p)).neg).max continuous_const⟩
  have hf : ∀ r, f r = max (-(r p : ℝ)) 0 := fun r => rfl
  have h1 : ∀ c : FiniteLevels, ∫ r, f r ∂(c.law : Measure Arr) = 0 := fun c => by
    have h2 : ∀ᵐ r ∂(c.law : Measure Arr), f r = 0 := by
      have hs : MeasurableSet {r : Arr | f r = 0} := f.continuous.measurable (measurableSet_singleton 0)
      change ∀ᵐ r ∂(FiniteLevels.envLaw.bind fun e => (c.quenched e : Measure Arr)), f r = 0
      rw [ae_iff, show {r | ¬ f r = 0} = {r : Arr | f r = 0}ᶜ from rfl,
        Measure.bind_apply hs.compl c.measurable_quenched.aemeasurable]
      refine (lintegral_congr fun e => ?_).trans lintegral_zero
      change ((Measure.infinitePi fun _ : ℕ => (c.leafLaw e : Measure c.Leaf)).map
        c.leafArray) _ = 0
      rw [Measure.map_apply c.measurable_leafArray hs.compl]
      convert measure_empty (μ := Measure.infinitePi fun _ : ℕ => (c.leafLaw e : Measure c.Leaf))
      ext α
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_not, hf]
      have h3 : (0 : ℝ) ≤ c.leafArray α p := (c.q _).2.1
      exact max_eq_right (by linarith)
    rw [integral_congr_ae h2, integral_zero]
  have h4 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (C.cascadeReconstruction μ).1 f
  simp only [h1] at h4
  have h5 := (tendsto_nhds_unique h4 tendsto_const_nhds)
  have h6 := (integral_eq_zero_iff_of_nonneg (fun r => (le_max_right _ _ : 0 ≤ f r))
    (f.integrable _)).mp h5
  filter_upwards [h6] with r hr
  have h7 : max (-(r p : ℝ)) 0 = 0 := hr
  linarith [le_max_left (-(r p : ℝ)) 0]

end SpinGlass.Cav
