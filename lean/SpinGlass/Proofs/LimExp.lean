-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimPass
public import SpinGlass.Proofs.LimWeight

/-! Exponential moments of the field at a sample of the limit model. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Cav

variable {β : ℝ} {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁]
  [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁]
  [IsProbabilityMeasure P₂] {G : Ω₁ → ProbabilityMeasure Hil} {Y : Ω₂ → Hil → ℝ}
  {G' : Ω₁ × Ω₂ → ProbabilityMeasure Hil}

/-- The exponential function of the field, as an extended number. -/
def fexp (Y : Ω₂ → Hil → ℝ) (t : ℝ) (ω : Ω₂) (v : Hil) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (t * |Y ω v|))

theorem measurable_fexp (hY : Measurable (Function.uncurry Y)) (t : ℝ) :
    Measurable (Function.uncurry (fexp Y t)) :=
  (Real.continuous_exp.measurable.comp
    (measurable_const.mul (measurable_abs.comp hY))).ennreal_ofReal

theorem measurable_kernel_mean (hG : Measurable G) {f : Ω₂ → Hil → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) :
    Measurable fun w : Ω₁ × Ω₂ => ∫⁻ v, f w.2 v ∂(G w.1 : Measure Hil) := by
  let κ : Kernel (Ω₁ × Ω₂) Hil :=
    ⟨fun w => (G w.1 : Measure Hil), (measurable_subtype_coe.comp hG).comp measurable_fst⟩
  have hκ : IsMarkovKernel κ := ⟨fun w => by
    change IsProbabilityMeasure (G w.1 : Measure Hil); infer_instance⟩
  have h : Measurable fun x : (Ω₁ × Ω₂) × Hil => f x.1.2 x.2 :=
    hf.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  exact h.lintegral_kernel_prod_right' (κ := κ)

/-- Under the original random measure the field has the moments of one Gaussian variable. -/
theorem base_exp (hG : Measurable G) (hb : ∀ᵐ ω ∂P₁, ∀ᵐ v ∂(G ω : Measure Hil), ‖v‖ ≤ 1)
    (hY : Sph.IsField β P₂ Y) (t : ℝ) :
    ∫⁻ w, ∫⁻ v, fexp Y t w.2 v ∂(G w.1 : Measure Hil) ∂P₁.prod P₂ ≤
      ENNReal.ofReal (2 * Real.exp (t ^ 2 * β ^ 2 / 2)) := by
  have hm := measurable_fexp hY.meas t
  rw [lintegral_prod _ (measurable_kernel_mean hG hm).aemeasurable]
  have h1 : ∀ᵐ ω₁ ∂P₁, ∫⁻ ω₂, ∫⁻ v, fexp Y t ω₂ v ∂(G ω₁ : Measure Hil) ∂P₂ ≤
      ENNReal.ofReal (2 * Real.exp (t ^ 2 * β ^ 2 / 2)) := by
    filter_upwards [hb] with ω₁ hω
    rw [lintegral_lintegral_swap hm.aemeasurable]
    calc _ ≤ ∫⁻ _v, ENNReal.ofReal (2 * Real.exp (t ^ 2 * β ^ 2 / 2)) ∂(G ω₁ : Measure Hil) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hω] with v hv
          have h8 := Sph.field_exp hY t v
          unfold fexp
          rw [← ofReal_integral_eq_lintegral_ofReal h8.1
            (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
          refine ENNReal.ofReal_le_ofReal (h8.2.trans ?_)
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) two_pos.le
          have h9 : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
          have h10 : 0 ≤ t ^ 2 * β ^ 2 := by positivity
          nlinarith
      _ = _ := by simp
  refine (lintegral_mono_ae h1).trans ?_
  simp

theorem weight_le (y : Hil → ℝ) (v : Hil) :
    weight β y v ≤ Real.exp (β ^ 2 / 2) * Real.exp |y v| := by
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) ?_ (Real.cosh_pos _).le (Real.exp_pos _).le
  · have := mul_nonneg (sq_nonneg β) (sq_nonneg ‖v‖)
    linarith
  · rw [Real.cosh_eq]
    have h7 := Real.exp_le_exp.mpr (le_abs_self (y v))
    have h8 := Real.exp_le_exp.mpr (neg_le_abs (y v))
    linarith

/-- The reweighting costs at most a constant and one exponential factor. -/
theorem tilt_exp (hc : Cavity β P₁ P₂ G Y G') (c : ℝ) :
    ∀ᵐ w ∂P₁.prod P₂, ∫⁻ v, fexp Y c w.2 v ∂(G' w : Measure Hil) ≤
      ENNReal.ofReal (Real.exp (β ^ 2 / 2)) *
        ∫⁻ v, fexp Y (c + 1) w.2 v ∂(G w.1 : Measure Hil) := by
  filter_upwards [hc.cavity, weight_integrable hc.measG hc.ball hc.field 1] with w hw hwi
  have hwm : Measurable (weight β (Y w.2)) := by
    have h := (measurable_weight (β := β) hc.field.meas).comp (measurable_prodMk_left (x := w.2))
    exact h
  have hem : Measurable (fexp Y c w.2) := by
    have h := (measurable_fexp hc.field.meas c).comp (measurable_prodMk_left (x := w.2))
    exact h
  set Z := ∫ v, weight β (Y w.2) v ∂(G w.1 : Measure Hil)
  have hZ : 1 ≤ Z := hwi.2.2
  rw [hw, lintegral_withDensity_eq_lintegral_mul _ (hwm.div_const Z).ennreal_ofReal hem,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun v => ?_
  rw [Pi.mul_apply, fexp, fexp,
    ← ENNReal.ofReal_mul (div_nonneg (weight_pos _ _).le (zero_le_one.trans hZ)),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h5 : weight β (Y w.2) v / Z ≤ weight β (Y w.2) v := div_le_self (weight_pos _ _).le hZ
  calc _ ≤ Real.exp (β ^ 2 / 2) * Real.exp |Y w.2 v| * Real.exp (c * |Y w.2 v|) :=
        mul_le_mul_of_nonneg_right (h5.trans (weight_le _ v)) (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf

/-- The field at a sample of the limit model has all exponential moments. -/
theorem sample_exp (hc : Cavity β P₁ P₂ G Y G') (c : ℝ) :
    Integrable (fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => Real.exp (c * |Y z.1.2 (z.2 0)|))
      (sampled (P₁.prod P₂) G') := by
  have hprob := Sph.sampled_prob (P := P₁.prod P₂) hc.measG'
  have hm : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => Real.exp (c * |Y z.1.2 (z.2 0)|) := by
    refine Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_abs.comp ?_))
    exact hc.field.meas.comp ((measurable_snd.comp measurable_fst).prodMk
      ((measurable_pi_apply 0).comp measurable_snd))
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => (Real.exp_pos _).le)]
  let Φ : Ω₁ × Ω₂ → (Fin 1 → Hil) → ℝ≥0∞ := fun w v => fexp Y c w.2 (v 0)
  have hΦ : Measurable (Function.uncurry Φ) := (measurable_fexp hc.field.meas c).comp
    ((measurable_snd.comp measurable_fst).prodMk ((measurable_pi_apply 0).comp measurable_snd))
  have h1 := Sph.lintegral_sampled (P := P₁.prod P₂) hc.measG' 1 hΦ
  have h2 : ∀ w, ∫⁻ v, Φ w v ∂Measure.pi (fun _ : Fin 1 => (G' w : Measure Hil)) =
      ∫⁻ v, fexp Y c w.2 v ∂(G' w : Measure Hil) := fun w => by
    have h3 := measurePreserving_eval (fun _ : Fin 1 => (G' w : Measure Hil)) 0
    have h4 : Measurable (fexp Y c w.2) := by
      have h := (measurable_fexp hc.field.meas c).comp (measurable_prodMk_left (x := w.2))
      exact h
    exact h3.lintegral_comp h4
  simp only [h2] at h1
  refine (le_of_eq h1).trans_lt ((lintegral_mono_ae (tilt_exp hc c)).trans_lt ?_)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((base_exp hc.measG hc.ball hc.field (c + 1)).trans_lt ENNReal.ofReal_lt_top)

end SpinGlass.Cav
