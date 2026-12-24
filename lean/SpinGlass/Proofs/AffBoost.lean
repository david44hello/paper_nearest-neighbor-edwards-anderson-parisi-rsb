-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.AffDefs

/-! Gibbs measures on a countable set as measurable functions of their data. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass.Aff

section Countable
variable {X S : Type} [MeasurableSpace X] [MeasurableSpace S] [Countable S]
  [MeasurableSingletonClass S]

private lemma tilted_value (μ : Measure S) (h : S → ℝ) (A : Set S) :
    μ.tilted h A = ∑' s, A.indicator (fun s => ENNReal.ofReal (Real.exp (h s) /
      (∑' t, ENNReal.ofReal (Real.exp (h t)) * μ {t}).toReal)) s * μ {s} := by
  have hA : MeasurableSet A := A.to_countable.measurableSet
  have hZ : ∫ s, Real.exp (h s) ∂μ =
      (∑' t, ENNReal.ofReal (Real.exp (h t)) * μ {t}).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun s => (Real.exp_pos _).le)
      (measurable_of_countable _).aestronglyMeasurable, lintegral_countable']
  rw [tilted_apply' _ _ hA, ← lintegral_indicator hA, lintegral_countable', hZ]

theorem boost_measurable [Nonempty S] {μ : X → Measure S} {h : X → S → ℝ}
    (hμ : ∀ s, Measurable fun x => μ x {s}) (hh : ∀ s, Measurable fun x => h x s) :
    Measurable fun x => boost (μ x) (h x) := by
  classical
  have hT : Measurable fun x => (μ x).tilted (h x) := by
    refine Measure.measurable_of_measurable_coe _ fun A _ => ?_
    simp only [tilted_value]
    refine Measurable.tsum fun s => Measurable.mul ?_ (hμ s)
    by_cases hs : s ∈ A
    · simp only [Set.indicator_of_mem hs]
      refine ((Real.measurable_exp.comp (hh s)).div ?_).ennreal_ofReal
      exact (Measurable.tsum fun t =>
        (Real.measurable_exp.comp (hh t)).ennreal_ofReal.mul (hμ t)).ennreal_toReal
    · simp only [Set.indicator_of_notMem hs]
      exact measurable_const
  have hset : MeasurableSet {x | IsProbabilityMeasure ((μ x).tilted (h x))} :=
    hT ProbabilityMeasure.measurableSet_isProbabilityMeasure
  have hval : (fun x => (boost (μ x) (h x) : Measure S)) =
      fun x => if IsProbabilityMeasure ((μ x).tilted (h x)) then (μ x).tilted (h x) else
        Measure.dirac (Classical.arbitrary S) := by
    funext x
    by_cases hx : IsProbabilityMeasure ((μ x).tilted (h x))
    · rw [ite_eq_left hx]
      exact congrArg Subtype.val (dite_eq_left hx)
    · rw [ite_eq_right hx]
      exact congrArg Subtype.val (dite_eq_right hx)
  have h2 : Measurable fun x => (boost (μ x) (h x) : Measure S) := by
    rw [hval]
    exact Measurable.ite hset hT measurable_const
  exact h2.subtype_mk

theorem boost_congr [Nonempty S] {μ ν : Measure S} {g h : S → ℝ}
    (he : μ.tilted g = ν.tilted h) : boost μ g = boost ν h := by
  unfold boost
  generalize μ.tilted g = ρ at he ⊢
  subst he
  rfl

theorem boost_tilted [Nonempty S] {μ : Measure S} [NeZero μ] {h : S → ℝ}
    (hi : Integrable (fun s => Real.exp (h s)) μ) : (boost μ h : Measure S) = μ.tilted h :=
  congrArg Subtype.val (dite_eq_left (isProbabilityMeasure_tilted hi))

theorem pi_measurable {ν : X → ProbabilityMeasure S} (hν : Measurable ν) (n : ℕ) :
    Measurable fun x => Measure.pi fun _ : Fin n => (ν x : Measure S) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm
    isPiSystem_pi ?_
  rintro _ ⟨t, ht, rfl⟩
  simp_rw [Measure.pi_pi]
  exact Finset.measurable_prod _ fun i _ =>
    (Measure.measurable_coe (ht i (Set.mem_univ i))).comp (measurable_subtype_coe.comp hν)

theorem integral_measurable {ν : X → Measure S} [∀ x, IsProbabilityMeasure (ν x)]
    (hν : Measurable ν) {u : X → S → ℝ} (hu : ∀ s, Measurable fun x => u x s) :
    Measurable fun x => ∫ s, u x s ∂ν x := by
  let κ : Kernel X S := ⟨ν, hν⟩
  have hκ : IsMarkovKernel κ := ⟨fun x => inferInstanceAs (IsProbabilityMeasure (ν x))⟩
  have hf : Measurable fun z : X × S => u z.1 z.2 :=
    measurable_from_prod_countable_left hu
  exact (hf.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable

/-- A function of one of the samples. -/
theorem marginal (ν : Measure S) [IsProbabilityMeasure ν] {n : ℕ} (i : Fin n) (φ : S → ℝ) :
    ∫ s, φ (s i) ∂(Measure.pi fun _ : Fin n => ν) = ∫ s, φ s ∂ν := by
  have h := measurePreserving_eval (fun _ : Fin n => ν) i
  have h2 := integral_map (μ := Measure.pi fun _ : Fin n => ν) (φ := Function.eval i) (f := φ)
    h.measurable.aemeasurable (measurable_of_countable φ).aestronglyMeasurable
  rw [h.map_eq] at h2
  exact h2.symm

theorem marginal_int (ν : Measure S) [IsProbabilityMeasure ν] {n : ℕ} (i : Fin n) {φ : S → ℝ}
    (hφ : Integrable φ ν) :
    Integrable (fun s : Fin n → S => φ (s i)) (Measure.pi fun _ : Fin n => ν) :=
  (measurePreserving_eval (fun _ : Fin n => ν) i).integrable_comp_of_integrable hφ

end Countable

end SpinGlass.Aff
