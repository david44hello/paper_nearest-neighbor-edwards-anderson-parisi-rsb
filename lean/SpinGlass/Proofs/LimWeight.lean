-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimDefs
public import SpinGlass.Proofs.SphStein

/-! The reweighted measure of the limit model. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Cav

theorem measurable_weight {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {Y : Ω → Hil → ℝ}
    (hY : Measurable (Function.uncurry Y)) :
    Measurable fun x : Ω × Hil => weight β (Y x.1) x.2 := by
  unfold weight
  refine Measurable.mul ?_ ?_
  · exact Real.measurable_exp.comp ((measurable_const.mul
      (measurable_const.sub (measurable_snd.norm.pow_const 2))).div_const 2)
  · exact Real.measurable_cosh.comp hY

private theorem cosh_le (x : ℝ) : Real.cosh x ≤ Real.exp |x| := by
  rw [Real.cosh_eq]
  have h1 := Real.exp_le_exp.mpr (le_abs_self x)
  have h2 := Real.exp_le_exp.mpr (neg_le_abs x)
  linarith

/-- A random measure as a kernel. -/
private def ker {Ω₁ : Type} [MeasurableSpace Ω₁] {G : Ω₁ → ProbabilityMeasure Hil}
    (hG : Measurable G) : Kernel Ω₁ Hil := ⟨fun ω => G ω, measurable_subtype_coe.comp hG⟩

private instance {Ω₁ : Type} [MeasurableSpace Ω₁] {G : Ω₁ → ProbabilityMeasure Hil}
    (hG : Measurable G) : IsMarkovKernel (ker hG) :=
  ⟨fun ω => inferInstanceAs (IsProbabilityMeasure (G ω : Measure Hil))⟩

private theorem exp_int {β : ℝ} {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {G : Ω₁ → ProbabilityMeasure Hil} {Y : Ω₂ → Hil → ℝ} (hG : Measurable G)
    (hb : ∀ᵐ ω ∂P₁, ∀ᵐ v ∂(G ω : Measure Hil), ‖v‖ ≤ 1) (hY : Sph.IsField β P₂ Y) (c : ℝ) :
    ∀ᵐ z ∂P₁.prod P₂, Integrable (fun v => Real.exp (c * |Y z.2 v|)) (G z.1 : Measure Hil) := by
  let f : Ω₂ × Hil → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (c * |Y x.1 x.2|))
  have hYm : Measurable fun x : Ω₂ × Hil => Y x.1 x.2 := hY.meas
  have hf : Measurable f := ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp (measurable_const.mul hYm.norm))
  let κ : Kernel (Ω₁ × Ω₂) Hil := (ker hG).comap Prod.fst measurable_fst
  have hin : Measurable fun z : Ω₁ × Ω₂ => ∫⁻ v, f (z.2, v) ∂(G z.1 : Measure Hil) :=
    Measurable.lintegral_kernel_prod_right' (κ := κ)
      (f := fun x : (Ω₁ × Ω₂) × Hil => f (x.1.2, x.2))
      (hf.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  set C : ℝ := 2 * Real.exp (c ^ 2 * β ^ 2 * 1 ^ 2 / 2) with hC
  have hmain : ∫⁻ z, ∫⁻ v, f (z.2, v) ∂(G z.1 : Measure Hil) ∂P₁.prod P₂ ≤ ENNReal.ofReal C := by
    rw [lintegral_prod _ hin.aemeasurable]
    calc ∫⁻ ω₁, ∫⁻ ω₂, ∫⁻ v, f (ω₂, v) ∂(G ω₁ : Measure Hil) ∂P₂ ∂P₁
        ≤ ∫⁻ _ω₁, ENNReal.ofReal C ∂P₁ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hb] with ω hω
          rw [lintegral_lintegral_swap (f := fun ω₂ v => f (ω₂, v)) hf.aemeasurable]
          calc ∫⁻ v, ∫⁻ ω₂, f (ω₂, v) ∂P₂ ∂(G ω : Measure Hil)
              ≤ ∫⁻ _v, ENNReal.ofReal C ∂(G ω : Measure Hil) := by
                refine lintegral_mono_ae ?_
                filter_upwards [hω] with v hv
                obtain ⟨h1, h2⟩ := Sph.field_exp hY c v
                change ∫⁻ ω₂, ENNReal.ofReal (Real.exp (c * |Y ω₂ v|)) ∂P₂ ≤ _
                rw [← ofReal_integral_eq_lintegral_ofReal h1
                  (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
                refine ENNReal.ofReal_le_ofReal (h2.trans ?_)
                have h3 : ‖v‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
                rw [hC]
                gcongr
            _ = ENNReal.ofReal C := by simp
      _ = ENNReal.ofReal C := by simp
  have hfin := ae_lt_top hin (hmain.trans_lt ENNReal.ofReal_lt_top).ne
  filter_upwards [hfin] with z hz
  have hm : Measurable fun v => Real.exp (c * |Y z.2 v|) :=
    Real.measurable_exp.comp (measurable_const.mul (hYm.comp measurable_prodMk_left).norm)
  exact ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)).mpr hz⟩

theorem weight_integrable {β : ℝ} {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {G : Ω₁ → ProbabilityMeasure Hil} {Y : Ω₂ → Hil → ℝ} (hG : Measurable G)
    (hb : ∀ᵐ ω ∂P₁, ∀ᵐ v ∂(G ω : Measure Hil), ‖v‖ ≤ 1) (hY : Sph.IsField β P₂ Y) (c : ℝ) :
    ∀ᵐ z ∂P₁.prod P₂, Integrable (fun v => Real.exp (c * |Y z.2 v|)) (G z.1 : Measure Hil) ∧
      Integrable (weight β (Y z.2)) (G z.1 : Measure Hil) ∧
      1 ≤ ∫ v, weight β (Y z.2) v ∂(G z.1 : Measure Hil) := by
  have hball : ∀ᵐ z ∂P₁.prod P₂, ∀ᵐ v ∂(G z.1 : Measure Hil), ‖v‖ ≤ 1 :=
    Measure.quasiMeasurePreserving_fst.ae hb
  filter_upwards [exp_int hG hb hY c, exp_int hG hb hY 1, hball] with z h1 h2 h3
  have hm0 := (measurable_weight (β := β) hY.meas).comp (measurable_prodMk_left (x := z.2))
  have hm : Measurable (weight β (Y z.2)) := hm0
  have hw : Integrable (weight β (Y z.2)) (G z.1 : Measure Hil) := by
    refine (h2.const_mul (Real.exp (β ^ 2 / 2))).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    unfold weight
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le),
      one_mul]
    refine mul_le_mul (Real.exp_le_exp.mpr ?_) (cosh_le _) (Real.cosh_pos _).le (Real.exp_pos _).le
    nlinarith [mul_nonneg (sq_nonneg β) (sq_nonneg ‖v‖)]
  refine ⟨h1, hw, ?_⟩
  calc (1 : ℝ) = ∫ _v, (1 : ℝ) ∂(G z.1 : Measure Hil) := by simp
    _ ≤ _ := by
      refine integral_mono_ae (integrable_const _) hw ?_
      filter_upwards [h3] with v hv
      have h4 : 0 ≤ β ^ 2 * (1 - ‖v‖ ^ 2) / 2 := by
        have : ‖v‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hv
        have : 0 ≤ β ^ 2 * (1 - ‖v‖ ^ 2) := mul_nonneg (sq_nonneg β) (by linarith)
        linarith
      exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp h4) (Real.one_le_cosh _)

theorem exists_cavity {β : ℝ} {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {G : Ω₁ → ProbabilityMeasure Hil} {Y : Ω₂ → Hil → ℝ} (hG : Measurable G)
    (hb : ∀ᵐ ω ∂P₁, ∀ᵐ v ∂(G ω : Measure Hil), ‖v‖ ≤ 1) (hY : Sph.IsField β P₂ Y) :
    ∃ G' : Ω₁ × Ω₂ → ProbabilityMeasure Hil, Cavity β P₁ P₂ G Y G' := by
  classical
  let κ : Kernel (Ω₁ × Ω₂) Hil := (ker hG).comap Prod.fst measurable_fst
  have hpr : Measurable fun x : (Ω₁ × Ω₂) × Hil => (x.1.2, x.2) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hwm0 := (measurable_weight (β := β) hY.meas).comp hpr
  have hwm : Measurable fun x : (Ω₁ × Ω₂) × Hil => weight β (Y x.1.2) x.2 := hwm0
  have hI : Measurable fun z : Ω₁ × Ω₂ => ∫ w, weight β (Y z.2) w ∂(G z.1 : Measure Hil) :=
    (StronglyMeasurable.integral_kernel_prod_right' (κ := κ) hwm.stronglyMeasurable).measurable
  let W : Ω₁ × Ω₂ → Hil → ℝ≥0∞ := fun z v =>
    ENNReal.ofReal (weight β (Y z.2) v / ∫ w, weight β (Y z.2) w ∂(G z.1 : Measure Hil))
  have hW : Measurable (Function.uncurry W) :=
    ENNReal.measurable_ofReal.comp (hwm.div (hI.comp measurable_fst))
  have hT : Measurable fun z : Ω₁ × Ω₂ => ∫⁻ v, W z v ∂(G z.1 : Measure Hil) :=
    Measurable.lintegral_kernel_prod_right' (κ := κ) hW
  let s : Set (Ω₁ × Ω₂) := {z | ∫⁻ v, W z v ∂(G z.1 : Measure Hil) = 1}
  have hs : MeasurableSet s := hT (measurableSet_singleton 1)
  let η : Kernel (Ω₁ × Ω₂) Hil := Kernel.piecewise hs (Kernel.withDensity κ W) κ
  have hη : ∀ z, η z = if z ∈ s then (G z.1 : Measure Hil).withDensity (W z) else G z.1 := by
    intro z
    simp only [η, Kernel.piecewise_apply, Kernel.withDensity_apply κ hW]
    rfl
  have hp : ∀ z, IsProbabilityMeasure (η z) := by
    intro z
    rw [hη]
    split_ifs with hz
    · exact ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hz⟩
    · infer_instance
  refine ⟨fun z => ⟨η z, hp z⟩, hG, hb, hY, η.measurable.subtype_mk, ?_⟩
  filter_upwards [weight_integrable hG hb hY 0] with z hz
  obtain ⟨-, h1, h2⟩ := hz
  have hpos : 0 < ∫ v, weight β (Y z.2) v ∂(G z.1 : Measure Hil) := zero_lt_one.trans_le h2
  have hzs : z ∈ s := by
    change ∫⁻ v, ENNReal.ofReal (weight β (Y z.2) v / _) ∂(G z.1 : Measure Hil) = 1
    rw [← ofReal_integral_eq_lintegral_ofReal (h1.div_const _) (Eventually.of_forall fun v =>
      div_nonneg (mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le) hpos.le),
      integral_div, div_self hpos.ne', ENNReal.ofReal_one]
  change η z = _
  rw [hη, ite_eq_left hzs]

end SpinGlass.Cav
