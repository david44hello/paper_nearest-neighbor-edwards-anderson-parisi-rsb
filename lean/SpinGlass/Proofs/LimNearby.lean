-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimBall
public import SpinGlass.Proofs.LimExp

/-! Magnetizations of nearby samples are close. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Cav

/-! ### The field at two vectors -/

section field
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : Ω → Hil → ℝ}

private theorem measurable_at (hY : Sph.IsField β P Y) (v : Hil) : Measurable fun ω => Y ω v := by
  have h := hY.meas.comp (measurable_prodMk_right (y := v))
  exact h

/-- The square of an increment of the field. -/
private theorem increment (hY : Sph.IsField β P Y) (a b : Hil) :
    Integrable (fun ω => (Y ω b - Y ω a) ^ 2) P ∧
      ∫ ω, (Y ω b - Y ω a) ^ 2 ∂P = β ^ 2 * ‖b - a‖ ^ 2 := by
  classical
  by_cases hab : a = b
  · subst hab; simp
  have h := hY.gauss {a, b} fun v => if v = b then 1 else -1
  have h1 : ∀ ω, ∑ v ∈ ({a, b} : Finset Hil), (if v = b then (1 : ℝ) else -1) * Y ω v =
      Y ω b - Y ω a := fun ω => by
    rw [Finset.sum_pair hab, ite_eq_right hab, ite_eq_left rfl]; ring
  have h2 : ∑ v ∈ ({a, b} : Finset Hil), (if v = b then (1 : ℝ) else -1) • v = b - a := by
    rw [Finset.sum_pair hab, ite_eq_right hab, ite_eq_left rfl, one_smul, neg_one_smul]
    abel
  simp only [h1, h2] at h
  set s : ℝ≥0 := (β ^ 2 * ‖b - a‖ ^ 2).toNNReal with hs
  have hm : Measurable fun ω => Y ω b - Y ω a := (measurable_at hY b).sub (measurable_at hY a)
  have hsq : Measurable fun x : ℝ => x ^ 2 := measurable_id.pow_const 2
  have hi : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 s) :=
    (memLp_id_gaussianReal (μ := 0) (v := s) 2).integrable_sq
  have hv : ∫ x, x ^ 2 ∂gaussianReal 0 s = s := by
    have h3 := variance_id_gaussianReal (μ := 0) (v := s)
    rw [variance_eq_integral measurable_id.aemeasurable] at h3
    simpa using h3
  rw [← h] at hi hv
  constructor
  · exact (integrable_map_measure hsq.aestronglyMeasurable hm.aemeasurable).mp hi
  · rw [integral_map hm.aemeasurable hsq.aestronglyMeasurable] at hv
    rw [hv, hs, Real.coe_toNNReal _ (by positivity)]

/-- The constant of the estimate. -/
private def kon (β : ℝ) : ℝ := Real.sqrt (2 * Real.exp (8 * β ^ 2)) * |β|

/-- The mean of the increment against the weights. -/
private theorem weighted_increment (hY : Sph.IsField β P Y) {a b : Hil} (ha : ‖a‖ ≤ 1)
    (hb : ‖b‖ ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) (hab : dist b a ≤ δ) :
    ∫⁻ ω, ENNReal.ofReal (Real.cosh (Y ω a) * Real.cosh (Y ω b) * |Y ω b - Y ω a|) ∂P ≤
      ENNReal.ofReal (kon β * δ) := by
  have hma := measurable_at hY a
  have hmb := measurable_at hY b
  have hch := Real.continuous_cosh.measurable
  let u : Ω → ℝ := fun ω => Real.cosh (Y ω a) * Real.cosh (Y ω b)
  let w : Ω → ℝ := fun ω => |Y ω b - Y ω a|
  have hum : Measurable u := (hch.comp hma).mul (hch.comp hmb)
  have hwm : Measurable w := measurable_abs.comp (hmb.sub hma)
  have hu0 : ∀ ω, 0 ≤ u ω := fun ω => mul_nonneg (Real.cosh_pos _).le (Real.cosh_pos _).le
  have hw0 : ∀ ω, 0 ≤ w ω := fun ω => abs_nonneg _
  -- fourth moments of cosh
  have hcosh : ∀ x : ℝ, Real.cosh x ^ 4 ≤ Real.exp (4 * |x|) := fun x => by
    have h1 : Real.cosh x ≤ Real.exp |x| := by
      rw [← Real.cosh_abs, Real.cosh_eq]
      have : Real.exp (-|x|) ≤ Real.exp |x| := Real.exp_le_exp.mpr (by linarith [abs_nonneg x])
      linarith
    calc _ ≤ Real.exp |x| ^ 4 := pow_le_pow_left₀ (Real.cosh_pos _).le h1 4
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hexp : ∀ v : Hil, ‖v‖ ≤ 1 → Integrable (fun ω => Real.exp (4 * |Y ω v|)) P ∧
      ∫ ω, Real.exp (4 * |Y ω v|) ∂P ≤ 2 * Real.exp (8 * β ^ 2) := fun v hv => by
    have h1 := Sph.field_exp hY 4 v
    refine ⟨h1.1, h1.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) two_pos.le)⟩
    have h2 : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
    nlinarith [sq_nonneg β]
  have hub : ∀ ω, u ω ^ 2 ≤ (Real.exp (4 * |Y ω a|) + Real.exp (4 * |Y ω b|)) / 2 := fun ω => by
    have h1 := hcosh (Y ω a)
    have h2 := hcosh (Y ω b)
    simp only [u]
    nlinarith [sq_nonneg (Real.cosh (Y ω a) ^ 2 - Real.cosh (Y ω b) ^ 2)]
  have hsum := ((hexp a ha).1.add (hexp b hb).1).div_const 2
  have hu2 : Integrable (fun ω => u ω ^ 2) P := by
    refine hsum.mono' (hum.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hub ω
  have hu2' : ∫ ω, u ω ^ 2 ∂P ≤ 2 * Real.exp (8 * β ^ 2) := by
    refine (integral_mono hu2 hsum hub).trans ?_
    have h1 := integral_add (hexp a ha).1 (hexp b hb).1
    simp only [Pi.add_apply]
    rw [integral_div, h1]
    linarith [(hexp a ha).2, (hexp b hb).2]
  obtain ⟨hw2, hw2'⟩ := increment hY a b
  have hw2s : ∀ ω, w ω ^ 2 = (Y ω b - Y ω a) ^ 2 := fun ω => sq_abs _
  have hwi : Integrable (fun ω => w ω ^ 2) P := by simpa only [hw2s] using hw2
  have hwe : ∫ ω, w ω ^ 2 ∂P ≤ (|β| * δ) ^ 2 := by
    simp only [hw2s]
    rw [hw2', mul_pow, sq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg β)
    rw [dist_eq_norm] at hab
    exact pow_le_pow_left₀ (norm_nonneg _) hab 2
  have huL : MemLp u 2 P := (memLp_two_iff_integrable_sq hum.aestronglyMeasurable).mpr hu2
  have hwL : MemLp w 2 P := (memLp_two_iff_integrable_sq hwm.aestronglyMeasurable).mpr hwi
  have hi : Integrable (fun ω => u ω * w ω) P := huL.integrable_mul hwL
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := P) Real.HolderConjugate.two_two
    (f := u) (g := w) (Eventually.of_forall hu0) (Eventually.of_forall hw0)
    (by simpa using huL) (by simpa using hwL)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun ω => mul_nonneg (hu0 ω) (hw0 ω))]
  refine ENNReal.ofReal_le_ofReal (hcs.trans ?_)
  have h1 : Real.sqrt (∫ ω, w ω ^ 2 ∂P) ≤ |β| * δ :=
    (Real.sqrt_le_sqrt hwe).trans (Real.sqrt_sq (by positivity)).le
  calc _ ≤ Real.sqrt (2 * Real.exp (8 * β ^ 2)) * (|β| * δ) :=
        mul_le_mul (Real.sqrt_le_sqrt hu2') h1 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by unfold kon; ring

end field

private theorem tanh_lip (s t : ℝ) : |Real.tanh s - Real.tanh t| ≤ |s - t| := by
  have hd : ∀ x : ℝ, HasDerivAt Real.tanh ((Real.cosh x ^ 2)⁻¹) x := fun x => by
    have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
    have h1 : Real.tanh = fun x => Real.sinh x / Real.cosh x :=
      funext fun x => Real.tanh_eq_sinh_div_cosh x
    rw [h1]
    refine h.congr_deriv ?_
    have := (Real.cosh_pos x).ne'
    have h2 := Real.cosh_sq x
    field_simp
    linarith
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.tanh) (s := Set.univ)
    (C := 1) (fun x _ => (hd x).hasDerivWithinAt) (fun x _ => ?_) convex_univ
    (Set.mem_univ t) (Set.mem_univ s)
  · simpa only [Real.norm_eq_abs, one_mul] using h
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (Real.one_le_cosh x))

variable {β : ℝ} {μ : ProbabilityMeasure Level} {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁]
  [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁]
  [IsProbabilityMeasure P₂] {G : Ω₁ → ProbabilityMeasure Hil} {Y : Ω₂ → Hil → ℝ}
  {G' : Ω₁ × Ω₂ → ProbabilityMeasure Hil}

/-- The integrand with respect to the original measure. -/
private def core (Y : Ω₂ → Hil → ℝ) (ω : Ω₂) (a b : Hil) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.cosh (Y ω a) * Real.cosh (Y ω b) * |Y ω b - Y ω a|)

/-- The mass of a ball. -/
private def bm (ν : ProbabilityMeasure Hil) (δ : ℝ) (a : Hil) : ℝ≥0∞ :=
  (ν : Measure Hil) (Metric.ball a δ)

private theorem measurable_bm (ν : ProbabilityMeasure Hil) (δ : ℝ) : Measurable (bm ν δ) := by
  have ht : MeasurableSet {y : Hil × Hil | dist y.2 y.1 < δ} :=
    measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const
  exact measurable_measure_prodMk_left (ν := (ν : Measure Hil)) ht

/-- One noise: the reweighted measure against the original one. -/
private theorem tilt_step (hc : Cavity β P₁ P₂ G Y G') {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ w ∂P₁.prod P₂, ∫⁻ a, ∫⁻ b, (Metric.ball a δ).indicator (fun b =>
        ENNReal.ofReal ((G' w : Measure Hil).real (Metric.ball a δ))⁻¹ *
          ENNReal.ofReal |Real.tanh (Y w.2 b) - Real.tanh (Y w.2 a)|) b
        ∂(G' w : Measure Hil) ∂(G' w : Measure Hil) ≤
      ENNReal.ofReal (Real.exp (β ^ 2)) * ∫⁻ a, (bm (G w.1) δ a)⁻¹ *
        ∫⁻ b, (Metric.ball a δ).indicator (fun b => core Y w.2 a b) b
          ∂(G w.1 : Measure Hil) ∂(G w.1 : Measure Hil) := by
  filter_upwards [hc.cavity, weight_integrable hc.measG hc.ball hc.field 1,
    Measure.quasiMeasurePreserving_fst.ae hc.ball] with w hw hwi hball
  set ν : Measure Hil := (G w.1 : Measure Hil) with hν
  have hYw : Measurable (Y w.2) := by
    have h := hc.field.meas.comp (measurable_prodMk_left (x := w.2)); exact h
  have hwm : Measurable (weight β (Y w.2)) := by
    have h := (measurable_weight (β := β) hc.field.meas).comp (measurable_prodMk_left (x := w.2))
    exact h
  set W := weight β (Y w.2) with hW
  set Z := ∫ v, W v ∂ν with hZ
  have hZ1 : 1 ≤ Z := hwi.2.2
  have hZ0 : 0 < Z := one_pos.trans_le hZ1
  have hWm : Measurable fun v => ENNReal.ofReal (W v / Z) := (hwm.div_const Z).ennreal_ofReal
  have htm : Measurable fun v => Real.tanh (Y w.2 v) := continuous_tanh.measurable.comp hYw
  have hBm : ∀ a : Hil, MeasurableSet (Metric.ball a δ) := fun a => Metric.isOpen_ball.measurableSet
  have hW1 : ∀ᵐ v ∂ν, 1 ≤ W v ∧ W v ≤ Real.exp (β ^ 2 / 2) * Real.cosh (Y w.2 v) := by
    filter_upwards [hball] with v hv
    have h1 : 0 ≤ β ^ 2 * (1 - ‖v‖ ^ 2) / 2 := by
      have : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
      have := mul_nonneg (sq_nonneg β) (sub_nonneg.mpr this)
      linarith
    constructor
    · rw [hW, weight]
      calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
        _ ≤ _ := mul_le_mul (Real.one_le_exp h1) (Real.one_le_cosh _) zero_le_one (Real.exp_pos _).le
    · rw [hW, weight]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.cosh_pos _).le
      nlinarith [mul_nonneg (sq_nonneg β) (sq_nonneg ‖v‖)]
  -- the masses of the balls
  have hmass : ∀ a, bm (G w.1) δ a ≤ ENNReal.ofReal Z * (G' w : Measure Hil) (Metric.ball a δ) :=
    fun a => by
      rw [hw, withDensity_apply _ (hBm a), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc bm (G w.1) δ a = ∫⁻ _v in Metric.ball a δ, 1 ∂ν := by simp [bm, hν]
        _ ≤ _ := by
          refine lintegral_mono_ae (ae_restrict_of_ae ?_)
          filter_upwards [hW1] with v hv
          rw [← ENNReal.ofReal_mul hZ0.le, mul_div_cancel₀ _ hZ0.ne']
          exact ENNReal.one_le_ofReal.mpr hv.1
  have hpos := ball_pos ν hδ
  -- the inner integral
  have hinner : ∀ᵐ a ∂ν, ∫⁻ b, (Metric.ball a δ).indicator (fun b =>
        ENNReal.ofReal ((G' w : Measure Hil).real (Metric.ball a δ))⁻¹ *
          ENNReal.ofReal |Real.tanh (Y w.2 b) - Real.tanh (Y w.2 a)|) b ∂(G' w : Measure Hil) ≤
      (bm (G w.1) δ a)⁻¹ * ∫⁻ b, (Metric.ball a δ).indicator (fun b =>
        ENNReal.ofReal (W b) * ENNReal.ofReal |Y w.2 b - Y w.2 a|) b ∂ν := by
    filter_upwards [hpos] with a ha
    have hB0 : bm (G w.1) δ a ≠ 0 := ha.ne'
    have hBt : bm (G w.1) δ a ≠ ⊤ := measure_ne_top _ _
    have hG0 : (G' w : Measure Hil) (Metric.ball a δ) ≠ 0 := fun h0 => by
      have h1 := hmass a
      rw [h0, mul_zero] at h1
      exact hB0 (le_antisymm h1 bot_le)
    have hinv : ENNReal.ofReal ((G' w : Measure Hil).real (Metric.ball a δ))⁻¹ ≤
        ENNReal.ofReal Z * (bm (G w.1) δ a)⁻¹ := by
      change ENNReal.ofReal ((G' w : Measure Hil) (Metric.ball a δ)).toReal⁻¹ ≤ _
      rw [ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hG0 (measure_ne_top _ _)),
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
      refine ENNReal.inv_le_iff_inv_le.mpr ?_
      rw [ENNReal.mul_inv (Or.inr (ENNReal.inv_ne_top.mpr hB0))
        (Or.inr (ENNReal.inv_ne_zero.mpr hBt)), inv_inv]
      calc _ ≤ (ENNReal.ofReal Z)⁻¹ * (ENNReal.ofReal Z * (G' w : Measure Hil) (Metric.ball a δ)) :=
            mul_le_mul_right (hmass a) _
        _ = _ := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hZ0).ne'
              ENNReal.ofReal_ne_top, one_mul]
    have hgm : Measurable ((Metric.ball a δ).indicator fun b =>
        ENNReal.ofReal ((G' w : Measure Hil).real (Metric.ball a δ))⁻¹ *
          ENNReal.ofReal |Real.tanh (Y w.2 b) - Real.tanh (Y w.2 a)|) :=
      (((measurable_abs.comp (htm.sub_const _)).ennreal_ofReal).const_mul _).indicator (hBm a)
    have hkm : Measurable ((Metric.ball a δ).indicator fun b =>
        ENNReal.ofReal (W b) * ENNReal.ofReal |Y w.2 b - Y w.2 a|) :=
      (hwm.ennreal_ofReal.mul (measurable_abs.comp (hYw.sub_const _)).ennreal_ofReal).indicator (hBm a)
    rw [hw, lintegral_withDensity_eq_lintegral_mul _ hWm (by rw [← hw]; exact hgm),
      ← lintegral_const_mul _ hkm]
    refine lintegral_mono fun b => ?_
    rw [Pi.mul_apply, ← hw]
    by_cases hb : b ∈ Metric.ball a δ
    · rw [Set.indicator_of_mem hb, Set.indicator_of_mem hb]
      have h1 : ENNReal.ofReal |Real.tanh (Y w.2 b) - Real.tanh (Y w.2 a)| ≤
          ENNReal.ofReal |Y w.2 b - Y w.2 a| := ENNReal.ofReal_le_ofReal (tanh_lip _ _)
      calc _ ≤ ENNReal.ofReal (W b / Z) * ((ENNReal.ofReal Z * (bm (G w.1) δ a)⁻¹) *
            ENNReal.ofReal |Y w.2 b - Y w.2 a|) :=
            mul_le_mul_right (mul_le_mul' hinv h1) _
        _ = (ENNReal.ofReal (W b / Z) * ENNReal.ofReal Z) * ((bm (G w.1) δ a)⁻¹ *
            ENNReal.ofReal |Y w.2 b - Y w.2 a|) := by ring
        _ = _ := by
            rw [← ENNReal.ofReal_mul (div_nonneg (weight_pos _ _).le hZ0.le),
              div_mul_cancel₀ _ hZ0.ne']
            ring
    · rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem hb, mul_zero, mul_zero]
  -- the outer integral
  have hν' : (G' w : Measure Hil) = ν.withDensity fun v => ENNReal.ofReal (W v / Z) := hw
  calc _ ≤ ∫⁻ a, ENNReal.ofReal (W a / Z) * ∫⁻ b, (Metric.ball a δ).indicator (fun b =>
        ENNReal.ofReal ((G' w : Measure Hil).real (Metric.ball a δ))⁻¹ *
          ENNReal.ofReal |Real.tanh (Y w.2 b) - Real.tanh (Y w.2 a)|) b ∂(G' w : Measure Hil) ∂ν := by
        conv_lhs => rw [hν']
        refine (lintegral_withDensity_le_lintegral_mul _ hWm _).trans (le_of_eq ?_)
        rw [← hν']; rfl
    _ ≤ ∫⁻ a, ENNReal.ofReal (Real.exp (β ^ 2)) * ((bm (G w.1) δ a)⁻¹ *
        ∫⁻ b, (Metric.ball a δ).indicator (fun b => core Y w.2 a b) b ∂ν) ∂ν := by
        refine lintegral_mono_ae ?_
        filter_upwards [hinner, hW1] with a h1 h2
        have h3 : ENNReal.ofReal (W a / Z) ≤
            ENNReal.ofReal (Real.exp (β ^ 2 / 2)) * ENNReal.ofReal (Real.cosh (Y w.2 a)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          exact ENNReal.ofReal_le_ofReal ((div_le_self (weight_pos _ _).le hZ1).trans h2.2)
        have h4 : ENNReal.ofReal (Real.cosh (Y w.2 a)) * ∫⁻ b, (Metric.ball a δ).indicator (fun b =>
            ENNReal.ofReal (W b) * ENNReal.ofReal |Y w.2 b - Y w.2 a|) b ∂ν ≤
            ENNReal.ofReal (Real.exp (β ^ 2 / 2)) *
              ∫⁻ b, (Metric.ball a δ).indicator (fun b => core Y w.2 a b) b ∂ν := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_mono_ae ?_
          filter_upwards [hW1] with b h5
          by_cases hb : b ∈ Metric.ball a δ
          · rw [Set.indicator_of_mem hb, Set.indicator_of_mem hb, core,
              ← ENNReal.ofReal_mul (zero_le_one.trans h5.1), ← ENNReal.ofReal_mul (Real.cosh_pos _).le,
              ← ENNReal.ofReal_mul (Real.exp_pos _).le]
            refine ENNReal.ofReal_le_ofReal ?_
            have h6 : 0 ≤ Real.cosh (Y w.2 a) * |Y w.2 b - Y w.2 a| :=
              mul_nonneg (Real.cosh_pos _).le (abs_nonneg _)
            calc _ = W b * (Real.cosh (Y w.2 a) * |Y w.2 b - Y w.2 a|) := by ring
              _ ≤ Real.exp (β ^ 2 / 2) * Real.cosh (Y w.2 b) *
                  (Real.cosh (Y w.2 a) * |Y w.2 b - Y w.2 a|) := mul_le_mul_of_nonneg_right h5.2 h6
              _ = _ := by ring
          · rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem hb, mul_zero, mul_zero]
        have h7 : ENNReal.ofReal (Real.exp (β ^ 2)) =
            ENNReal.ofReal (Real.exp (β ^ 2 / 2)) * ENNReal.ofReal (Real.exp (β ^ 2 / 2)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; ring_nf
        calc _ ≤ (ENNReal.ofReal (Real.exp (β ^ 2 / 2)) * ENNReal.ofReal (Real.cosh (Y w.2 a))) *
              ((bm (G w.1) δ a)⁻¹ * ∫⁻ b, (Metric.ball a δ).indicator (fun b =>
                ENNReal.ofReal (W b) * ENNReal.ofReal |Y w.2 b - Y w.2 a|) b ∂ν) := mul_le_mul' h3 h1
          _ = ENNReal.ofReal (Real.exp (β ^ 2 / 2)) * (bm (G w.1) δ a)⁻¹ *
              (ENNReal.ofReal (Real.cosh (Y w.2 a)) * ∫⁻ b, (Metric.ball a δ).indicator (fun b =>
                ENNReal.ofReal (W b) * ENNReal.ofReal |Y w.2 b - Y w.2 a|) b ∂ν) := by ring
          _ ≤ ENNReal.ofReal (Real.exp (β ^ 2 / 2)) * (bm (G w.1) δ a)⁻¹ *
              (ENNReal.ofReal (Real.exp (β ^ 2 / 2)) *
                ∫⁻ b, (Metric.ball a δ).indicator (fun b => core Y w.2 a b) b ∂ν) :=
              mul_le_mul_right h4 _
          _ = _ := by rw [h7]; ring
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- One random measure: the mean over the field. -/
private theorem field_step (hY : Sph.IsField β P₂ Y) (ν : ProbabilityMeasure Hil)
    (hν : ∀ᵐ v ∂(ν : Measure Hil), ‖v‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ ω, ∫⁻ a, (bm ν δ a)⁻¹ * ∫⁻ b, (Metric.ball a δ).indicator (fun b => core Y ω a b) b
      ∂(ν : Measure Hil) ∂(ν : Measure Hil) ∂P₂ ≤ ENNReal.ofReal (kon β * δ) := by
  have hYa : Measurable fun x : (Ω₂ × Hil) × Hil => Y x.1.1 x.1.2 := by
    have h : Measurable fun x : (Ω₂ × Hil) × Hil => Function.uncurry Y x.1 :=
      hY.meas.comp measurable_fst
    exact h
  have hYb : Measurable fun x : (Ω₂ × Hil) × Hil => Y x.1.1 x.2 := by
    have h : Measurable fun x : (Ω₂ × Hil) × Hil => Function.uncurry Y (x.1.1, x.2) :=
      hY.meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    exact h
  have hch := Real.continuous_cosh.measurable
  have hcore : Measurable fun x : (Ω₂ × Hil) × Hil => core Y x.1.1 x.1.2 x.2 :=
    (((hch.comp hYa).mul (hch.comp hYb)).mul (measurable_abs.comp (hYb.sub hYa))).ennreal_ofReal
  have hset : MeasurableSet {x : (Ω₂ × Hil) × Hil | dist x.2 x.1.2 < δ} :=
    measurableSet_lt (measurable_snd.dist (measurable_snd.comp measurable_fst)) measurable_const
  let K : (Ω₂ × Hil) × Hil → ℝ≥0∞ :=
    {x : (Ω₂ × Hil) × Hil | dist x.2 x.1.2 < δ}.indicator fun x => core Y x.1.1 x.1.2 x.2
  have hK : Measurable K := hcore.indicator hset
  have hKe : ∀ ω a b, (Metric.ball a δ).indicator (fun b => core Y ω a b) b = K ((ω, a), b) :=
    fun ω a b => by
      change _ = {x : (Ω₂ × Hil) × Hil | dist x.2 x.1.2 < δ}.indicator
        (fun x => core Y x.1.1 x.1.2 x.2) ((ω, a), b)
      by_cases hb : dist b a < δ
      · rw [Set.indicator_of_mem (show b ∈ Metric.ball a δ from hb),
          Set.indicator_of_mem (show ((ω, a), b) ∈ {x : (Ω₂ × Hil) × Hil |
            dist x.2 x.1.2 < δ} from hb)]
      · rw [Set.indicator_of_notMem (show b ∉ Metric.ball a δ from hb),
          Set.indicator_of_notMem (show ((ω, a), b) ∉ {x : (Ω₂ × Hil) × Hil |
            dist x.2 x.1.2 < δ} from hb)]
  simp only [hKe]
  have hI : Measurable fun x : Ω₂ × Hil => ∫⁻ b, K (x, b) ∂(ν : Measure Hil) := hK.lintegral_prod_right'
  have hJ : Measurable fun x : Ω₂ × Hil =>
      (bm ν δ x.2)⁻¹ * ∫⁻ b, K (x, b) ∂(ν : Measure Hil) :=
    ((measurable_bm ν δ).comp measurable_snd).inv.mul hI
  rw [lintegral_lintegral_swap hJ.aemeasurable]
  have hpos := ball_pos (ν : Measure Hil) hδ
  calc _ ≤ ∫⁻ _a, ENNReal.ofReal (kon β * δ) ∂(ν : Measure Hil) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hν, hpos] with a ha hp
        have hKa : Measurable fun x : Ω₂ × Hil => K ((x.1, a), x.2) :=
          hK.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
        have hin : Measurable fun ω => ∫⁻ b, K ((ω, a), b) ∂(ν : Measure Hil) :=
          hI.comp (measurable_id.prodMk measurable_const)
        rw [lintegral_const_mul _ hin, lintegral_lintegral_swap hKa.aemeasurable]
        have h1 : ∫⁻ b, ∫⁻ ω, K ((ω, a), b) ∂P₂ ∂(ν : Measure Hil) ≤
            ∫⁻ b, (Metric.ball a δ).indicator (fun _ => ENNReal.ofReal (kon β * δ)) b
              ∂(ν : Measure Hil) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hν] with b hb
          by_cases hd : dist b a < δ
          · rw [Set.indicator_of_mem (show b ∈ Metric.ball a δ from hd)]
            refine le_trans (le_of_eq ?_) (weighted_increment hY ha hb hδ.le hd.le)
            refine lintegral_congr fun ω => ?_
            rw [← hKe, Set.indicator_of_mem (show b ∈ Metric.ball a δ from hd)]
            rfl
          · refine le_of_eq_of_le ?_ bot_le
            refine (lintegral_congr fun ω => ?_).trans lintegral_zero
            rw [← hKe, Set.indicator_of_notMem (show b ∉ Metric.ball a δ from hd)]
        refine (mul_le_mul_right h1 _).trans ?_
        rw [lintegral_indicator_const Metric.isOpen_ball.measurableSet]
        change (bm ν δ a)⁻¹ * (ENNReal.ofReal (kon β * δ) * bm ν δ a) ≤ _
        rw [mul_comm (ENNReal.ofReal _), ← mul_assoc,
          ENNReal.inv_mul_cancel (a := bm ν δ a) hp.ne' (measure_ne_top _ _), one_mul]
    _ = _ := by simp

theorem near_error (hc : Cavity β P₁ P₂ G Y G') : ∃ C : ℝ, ∀ δ : ℝ, 0 < δ → ∀ i j : ℕ, i ≠ j →
    Integrable (fun z => near G' δ z i j * |mag Y z j - mag Y z i|) (sampled (P₁.prod P₂) G') ∧
    ∫ z, near G' δ z i j * |mag Y z j - mag Y z i| ∂sampled (P₁.prod P₂) G' ≤ C * δ := by
  refine ⟨Real.exp (β ^ 2) * kon β, fun δ hδ i j hij => ?_⟩
  have hkon : 0 ≤ kon β := mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
  let f : (Ω₁ × Ω₂) × (ℕ → Hil) → ℝ := fun z => near G' δ z i j * |mag Y z j - mag Y z i|
  have hf0 : ∀ z, 0 ≤ f z := fun z => mul_nonneg (near_nonneg _ _ _ _) (abs_nonneg _)
  have hfm : Measurable f := (measurable_near hc.measG' δ i j).mul (measurable_abs.comp
    ((measurable_mag hc.field.meas j).sub (measurable_mag hc.field.meas i)))
  have hbound : ∫⁻ z, ENNReal.ofReal (f z) ∂sampled (P₁.prod P₂) G' ≤
      ENNReal.ofReal (Real.exp (β ^ 2) * kon β * δ) := by
    rw [lintegral_sampled_eq hc.measG' hfm.ennreal_ofReal]
    -- two samples
    have h1 : ∀ w : Ω₁ × Ω₂, ∫⁻ v, ENNReal.ofReal (f (w, v))
        ∂Measure.infinitePi (fun _ : ℕ => (G' w : Measure Hil)) =
        ∫⁻ a, ∫⁻ b, (Metric.ball a δ).indicator (fun b =>
          ENNReal.ofReal ((G' w : Measure Hil).real (Metric.ball a δ))⁻¹ *
            ENNReal.ofReal |Real.tanh (Y w.2 b) - Real.tanh (Y w.2 a)|) b
          ∂(G' w : Measure Hil) ∂(G' w : Measure Hil) := fun w => by
      let F : Hil → Hil → ℝ≥0∞ := fun a b => (Metric.ball a δ).indicator (fun b =>
        ENNReal.ofReal ((G' w : Measure Hil).real (Metric.ball a δ))⁻¹ *
          ENNReal.ofReal |Real.tanh (Y w.2 b) - Real.tanh (Y w.2 a)|) b
      have hYw : Measurable (Y w.2) := by
        have h := hc.field.meas.comp (measurable_prodMk_left (x := w.2)); exact h
      have htm : Measurable fun v => Real.tanh (Y w.2 v) := continuous_tanh.measurable.comp hYw
      have hset : MeasurableSet {x : Hil × Hil | dist x.2 x.1 < δ} :=
        measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const
      have hF : Measurable (Function.uncurry F) := by
        have h2 : Function.uncurry F = {x : Hil × Hil | dist x.2 x.1 < δ}.indicator fun x =>
            ENNReal.ofReal ((G' w : Measure Hil).real (Metric.ball x.1 δ))⁻¹ *
              ENNReal.ofReal |Real.tanh (Y w.2 x.2) - Real.tanh (Y w.2 x.1)| := by
          funext x
          simp only [Function.uncurry, F]
          by_cases hx : dist x.2 x.1 < δ
          · rw [Set.indicator_of_mem (show x ∈ {x : Hil × Hil | dist x.2 x.1 < δ} from hx),
              Set.indicator_of_mem (show x.2 ∈ Metric.ball x.1 δ from hx)]
          · rw [Set.indicator_of_notMem (show x ∉ {x : Hil × Hil | dist x.2 x.1 < δ} from hx),
              Set.indicator_of_notMem (show x.2 ∉ Metric.ball x.1 δ from hx)]
        rw [h2]
        have a1 : Measurable fun x : Hil × Hil =>
            ENNReal.ofReal ((G' w : Measure Hil).real (Metric.ball x.1 δ))⁻¹ :=
          (((measurable_bm (G' w) δ).comp measurable_fst).ennreal_toReal.inv).ennreal_ofReal
        have a2 : Measurable fun x : Hil × Hil =>
            ENNReal.ofReal |Real.tanh (Y w.2 x.2) - Real.tanh (Y w.2 x.1)| :=
          (measurable_abs.comp ((htm.comp measurable_snd).sub
            (htm.comp measurable_fst))).ennreal_ofReal
        exact (a1.mul a2).indicator hset
      rw [← lintegral_two (G' w : Measure Hil) hij hF]
      refine lintegral_congr fun v => ?_
      simp only [f, F, near, mag]
      by_cases hv : dist (v j) (v i) < δ
      · rw [ite_eq_left hv, Set.indicator_of_mem (show v j ∈ Metric.ball (v i) δ from hv),
          ENNReal.ofReal_mul (inv_nonneg.mpr measureReal_nonneg)]
      · rw [ite_eq_right hv, Set.indicator_of_notMem (show v j ∉ Metric.ball (v i) δ from hv),
          zero_mul, ENNReal.ofReal_zero]
    simp only [h1]
    refine (lintegral_mono_ae (tilt_step hc hδ)).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc (Real.exp _),
      ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine mul_le_mul_right ?_ _
    refine (lintegral_prod_le _).trans ?_
    calc _ ≤ ∫⁻ _ω, ENNReal.ofReal (kon β * δ) ∂P₁ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hc.ball] with ω hω
          exact field_step hc.field (G ω) hω hδ
      _ = _ := by simp
  have hi : Integrable f (sampled (P₁.prod P₂) G') := by
    refine ⟨hfm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hf0)]
    exact hbound.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hf0)] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbound

end SpinGlass.Cav
