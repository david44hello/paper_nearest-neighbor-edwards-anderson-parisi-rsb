-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.GapBump

/-! Convexity along the heat flow of a symmetric unimodal law. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass.Gap

private lemma inv_le_inv_of_pos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : b⁻¹ ≤ a⁻¹ := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hmul : b⁻¹ * (a * b) ≤ a⁻¹ * (a * b) := by
    have h1 : b⁻¹ * (a * b) = a := by rw [mul_left_comm, inv_mul_cancel₀ hb.ne', mul_one]
    have h2 : a⁻¹ * (a * b) = b := by rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
    linarith
  exact le_of_mul_le_mul_right hmul (mul_pos ha hb)

private lemma pow_le_pow_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    a ^ n ≤ b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact mul_le_mul ih hab ha (pow_nonneg (le_trans ha hab) n)

private lemma cosh_mono_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.cosh x ≤ Real.cosh y := by
  rw [Real.cosh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg]
  have ha0 : 0 < Real.exp x := Real.exp_pos x
  have hb0 : 0 < Real.exp y := Real.exp_pos y
  have ha1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have hab : Real.exp x ≤ Real.exp y := Real.exp_le_exp.mpr hxy
  have hmul : (Real.exp x + (Real.exp x)⁻¹) * (Real.exp x * Real.exp y) ≤
      (Real.exp y + (Real.exp y)⁻¹) * (Real.exp x * Real.exp y) := by
    have h1 : (Real.exp x + (Real.exp x)⁻¹) * (Real.exp x * Real.exp y) =
        Real.exp x ^ 2 * Real.exp y + Real.exp y := by
      rw [add_mul, ← mul_assoc (Real.exp x)⁻¹, inv_mul_cancel₀ ha0.ne', one_mul]
      ring
    have h2 : (Real.exp y + (Real.exp y)⁻¹) * (Real.exp x * Real.exp y) =
        Real.exp x * Real.exp y ^ 2 + Real.exp x := by
      rw [add_mul, mul_left_comm (Real.exp y)⁻¹, inv_mul_cancel₀ hb0.ne', mul_one]
      ring
    have hdiff : (Real.exp x * Real.exp y ^ 2 + Real.exp x) -
        (Real.exp x ^ 2 * Real.exp y + Real.exp y) =
        (Real.exp y - Real.exp x) * (Real.exp x * Real.exp y - 1) := by ring
    have hnonneg : 0 ≤ (Real.exp y - Real.exp x) * (Real.exp x * Real.exp y - 1) :=
      mul_nonneg (by linarith) (by nlinarith)
    linarith
  have hle : Real.exp x + (Real.exp x)⁻¹ ≤ Real.exp y + (Real.exp y)⁻¹ :=
    le_of_mul_le_mul_right hmul (mul_pos ha0 hb0)
  linarith

theorem sech_bump (n : ℕ) : Bump fun x => (Real.cosh x)⁻¹ ^ n := by
  refine ⟨(Real.continuous_cosh.inv₀ fun x => (Real.cosh_pos x).ne').pow n,
    fun x => by simp [Real.cosh_neg], ?_, fun x => pow_nonneg (inv_nonneg.mpr (Real.cosh_pos x).le) n⟩
  intro x hx y _ hxy
  exact pow_le_pow_of_nonneg (inv_nonneg.mpr (Real.cosh_pos y).le)
    (inv_le_inv_of_pos (Real.cosh_pos x) (cosh_mono_nonneg hx hxy)) n

private lemma sech_pos (u : ℝ) : 0 < (Real.cosh u)⁻¹ :=
  inv_pos.mpr (Real.cosh_pos u)

private lemma sech_le_one (u : ℝ) : (Real.cosh u)⁻¹ ≤ 1 := by
  have hc : 1 ≤ Real.cosh u := by nlinarith [Real.cosh_sq_sub_sinh_sq u, Real.cosh_pos u]
  simpa only [inv_one] using inv_le_inv_of_pos zero_lt_one hc

private lemma sech_pow_le_one (n : ℕ) (u : ℝ) : (Real.cosh u)⁻¹ ^ n ≤ 1 := by
  simpa only [one_pow] using pow_le_pow_of_nonneg (sech_pos u).le (sech_le_one u) n

private lemma continuous_sech : Continuous fun u : ℝ => (Real.cosh u)⁻¹ :=
  Real.continuous_cosh.inv₀ fun u => (Real.cosh_pos u).ne'

private def sechDeriv (u : ℝ) : ℝ := -Real.sinh u / Real.cosh u ^ 2

private lemma continuous_sechDeriv : Continuous sechDeriv :=
  Real.continuous_sinh.neg.div (Real.continuous_cosh.pow 2) fun u =>
    pow_ne_zero 2 (Real.cosh_pos u).ne'

private lemma hasDerivAt_sech (u : ℝ) :
    HasDerivAt (fun t => (Real.cosh t)⁻¹) (sechDeriv u) u :=
  ((Real.hasDerivAt_cosh u).inv (Real.cosh_pos u).ne').congr_deriv (by unfold sechDeriv; ring)

private lemma abs_sechDeriv_le (u : ℝ) : |sechDeriv u| ≤ 1 := by
  rw [sechDeriv, abs_div, abs_neg, abs_of_pos (pow_pos (Real.cosh_pos u) 2)]
  have hc : 1 ≤ Real.cosh u := by nlinarith [Real.cosh_sq_sub_sinh_sq u, Real.cosh_pos u]
  have hs : |Real.sinh u| ≤ Real.cosh u := by
    rw [abs_le]
    constructor <;> nlinarith [Real.cosh_sq_sub_sinh_sq u, Real.cosh_pos u]
  have hle : |Real.sinh u| ≤ Real.cosh u ^ 2 := by nlinarith
  exact (div_le_one (pow_pos (Real.cosh_pos u) 2)).mpr hle

private lemma hasDerivAt_sechDeriv (u : ℝ) :
    HasDerivAt sechDeriv ((Real.cosh u)⁻¹ - 2 * (Real.cosh u)⁻¹ ^ 3) u := by
  have h := (Real.hasDerivAt_sinh u).neg.div ((Real.hasDerivAt_cosh u).pow 2)
    (pow_ne_zero 2 (Real.cosh_pos u).ne')
  refine h.congr_deriv ?_
  simp only [Pi.pow_apply, Pi.neg_apply, Nat.cast_ofNat]
  rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  have hc : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have h4 : (Real.cosh u ^ 2) ^ 2 = Real.cosh u ^ 4 := by ring
  rw [h4]
  apply mul_right_cancel₀ (pow_ne_zero 4 hc)
  rw [div_mul_cancel₀ _ (pow_ne_zero 4 hc)]
  have hinv1 : (Real.cosh u)⁻¹ * Real.cosh u ^ 4 = Real.cosh u ^ 3 := by
    have : Real.cosh u ^ 4 = Real.cosh u * Real.cosh u ^ 3 := by ring
    rw [this, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  have hinv3 : (Real.cosh u)⁻¹ ^ 3 * Real.cosh u ^ 4 = Real.cosh u := by
    rw [inv_pow]
    have : Real.cosh u ^ 4 = Real.cosh u ^ 3 * Real.cosh u := by ring
    rw [this, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 3 hc), one_mul]
  have hrhs : ((Real.cosh u)⁻¹ - 2 * (Real.cosh u)⁻¹ ^ 3) * Real.cosh u ^ 4 =
      Real.cosh u ^ 3 - 2 * Real.cosh u := by
    rw [sub_mul, mul_assoc (2 : ℝ), hinv1, hinv3]
  rw [hrhs]
  linear_combination -2 * Real.cosh u * Real.cosh_sq_sub_sinh_sq u

private lemma abs_sechDeriv2_le (u : ℝ) :
    |(Real.cosh u)⁻¹ - 2 * (Real.cosh u)⁻¹ ^ 3| ≤ 3 := by
  have h1 : 0 < (Real.cosh u)⁻¹ := sech_pos u
  have h2 : (Real.cosh u)⁻¹ ≤ 1 := sech_le_one u
  have h3 : (Real.cosh u)⁻¹ ^ 3 ≤ 1 := sech_pow_le_one 3 u
  have h4 : 0 ≤ (Real.cosh u)⁻¹ ^ 3 := pow_nonneg h1.le 3
  rw [abs_le]
  constructor <;> linarith

private lemma hasDerivAt_sqrt' {u : ℝ} (hu : 0 < u) :
    HasDerivAt Real.sqrt (2 * Real.sqrt u)⁻¹ u :=
  (Real.hasDerivAt_sqrt hu.ne').congr_deriv (by first | rfl | rw [one_div])

private lemma gaussianReal_zero_one_eq :
    gaussianReal 0 1 = volume.withDensity (gaussianPDF 0 1) := by
  simp [gaussianReal]

private lemma gaussianPDFReal_zero_one (z : ℝ) :
    gaussianPDFReal 0 1 z = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2)) := by
  simp [gaussianPDFReal, neg_div]

private lemma gaussianPDFReal_zero_one_nonneg (z : ℝ) : 0 ≤ gaussianPDFReal 0 1 z := by
  rw [gaussianPDFReal_zero_one]
  exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le

private lemma gaussianPDF_zero_one_toReal (z : ℝ) :
    (gaussianPDF 0 1 z).toReal = gaussianPDFReal 0 1 z := by
  rw [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_zero_one_nonneg z)]

private lemma gaussianPDF_zero_one_lt_top (z : ℝ) : gaussianPDF 0 1 z < ⊤ := by
  rw [gaussianPDF]
  exact ENNReal.ofReal_lt_top

private lemma continuous_gaussianPDFReal_zero_one : Continuous (gaussianPDFReal 0 1) := by
  have h : gaussianPDFReal 0 1 =
      fun z => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2)) :=
    funext gaussianPDFReal_zero_one
  rw [h]
  exact continuous_const.mul (Real.continuous_exp.comp (((continuous_pow 2).div_const 2).neg))

private lemma measurable_gaussianPDF_zero_one : Measurable (gaussianPDF 0 1) := by
  have h : gaussianPDF 0 1 = fun z => ENNReal.ofReal (gaussianPDFReal 0 1 z) := rfl
  rw [h]
  exact ENNReal.continuous_ofReal.measurable.comp continuous_gaussianPDFReal_zero_one.measurable

private lemma hasDerivAt_gaussianPDFReal_zero_one (z : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-z * gaussianPDFReal 0 1 z) z := by
  have h : gaussianPDFReal 0 1 =
      fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) :=
    funext gaussianPDFReal_zero_one
  rw [h]
  have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-z) z := by
    refine (((hasDerivAt_pow 2 z).div_const 2).neg).congr_deriv ?_
    simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    ring
  exact (h1.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr_deriv (by ring)

private lemma tendsto_neg_sq_div_two_atTop :
    Tendsto (fun z : ℝ => -(z ^ 2 / 2)) atTop atBot := by
  rw [tendsto_atBot]
  intro b
  filter_upwards [eventually_ge_atTop (max 1 (2 * |b|))] with z hz
  have h1 : 1 ≤ z := le_trans (le_max_left _ _) hz
  have h2 : 2 * |b| ≤ z := le_trans (le_max_right _ _) hz
  have h3 : z ≤ z ^ 2 := by nlinarith
  have h4 : -b ≤ |b| := neg_le_abs b
  linarith

private lemma tendsto_neg_sq_div_two_atBot :
    Tendsto (fun z : ℝ => -(z ^ 2 / 2)) atBot atBot := by
  have h : (fun z : ℝ => -(z ^ 2 / 2)) = (fun z : ℝ => -((-z) ^ 2 / 2)) := by
    ext z; ring
  rw [h]
  exact tendsto_neg_sq_div_two_atTop.comp tendsto_neg_atBot_atTop

private lemma tendsto_gaussianPDFReal_zero_one_atTop :
    Tendsto (gaussianPDFReal 0 1) atTop (𝓝 0) := by
  have h : gaussianPDFReal 0 1 =
      fun z => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2)) :=
    funext gaussianPDFReal_zero_one
  rw [h]
  simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_sq_div_two_atTop).const_mul
    (Real.sqrt (2 * Real.pi))⁻¹

private lemma tendsto_gaussianPDFReal_zero_one_atBot :
    Tendsto (gaussianPDFReal 0 1) atBot (𝓝 0) := by
  have h : gaussianPDFReal 0 1 =
      fun z => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2)) :=
    funext gaussianPDFReal_zero_one
  rw [h]
  simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_sq_div_two_atBot).const_mul
    (Real.sqrt (2 * Real.pi))⁻¹

private lemma integrable_gaussianPDFReal_zero_one :
    Integrable (gaussianPDFReal 0 1) := by
  have h : gaussianPDFReal 0 1 =
      fun z => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * z ^ 2) := by
    ext z
    rw [gaussianPDFReal_zero_one]
    exact congrArg (fun t => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp t) (by ring)
  rw [h]
  exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _

private lemma integrable_abs_mul_gaussianPDFReal_zero_one :
    Integrable (fun z => |z| * gaussianPDFReal 0 1 z) := by
  have hdom : Integrable (fun z : ℝ =>
      (Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.exp (-(1 / 4 : ℝ) * z ^ 2))) :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul 2).const_mul _
  refine hdom.mono' (continuous_abs.mul continuous_gaussianPDFReal_zero_one).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_abs,
    abs_of_nonneg (gaussianPDFReal_zero_one_nonneg z), gaussianPDFReal_zero_one]
  have h1 : z ^ 2 / 4 + 1 ≤ Real.exp (z ^ 2 / 4) := Real.add_one_le_exp (z ^ 2 / 4)
  have h2 : |z| ≤ 2 * Real.exp (z ^ 2 / 4) := by
    nlinarith [sq_abs z, sq_nonneg (|z| - 1)]
  have h3 : |z| * Real.exp (-(z ^ 2 / 2)) ≤ 2 * Real.exp (-(1 / 4 : ℝ) * z ^ 2) := by
    calc |z| * Real.exp (-(z ^ 2 / 2))
        ≤ 2 * Real.exp (z ^ 2 / 4) * Real.exp (-(z ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = 2 * Real.exp (z ^ 2 / 4 + -(z ^ 2 / 2)) := by
          rw [mul_assoc, ← Real.exp_add]
      _ = 2 * Real.exp (-(1 / 4 : ℝ) * z ^ 2) :=
          congrArg (fun t => 2 * Real.exp t) (by ring)
  have hpi : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  calc |z| * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2)))
      = (Real.sqrt (2 * Real.pi))⁻¹ * (|z| * Real.exp (-(z ^ 2 / 2))) := by ring
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.exp (-(1 / 4 : ℝ) * z ^ 2)) :=
        mul_le_mul_of_nonneg_left h3 hpi

private lemma integrable_abs_gaussian :
    Integrable (fun z : ℝ => |z|) (gaussianReal 0 1) := by
  rw [gaussianReal_zero_one_eq,
    integrable_withDensity_iff measurable_gaussianPDF_zero_one
      (Eventually.of_forall gaussianPDF_zero_one_lt_top)]
  simp_rw [gaussianPDF_zero_one_toReal]
  exact integrable_abs_mul_gaussianPDFReal_zero_one

private lemma gaussian_ibp {g g' : ℝ → ℝ} (hg : ∀ z, HasDerivAt g (g' z) z)
    (hg_cont : Continuous g) (hg'_cont : Continuous g')
    {C₁ C₂ : ℝ} (hC₁ : ∀ z, |g z| ≤ C₁) (hC₂ : ∀ z, |g' z| ≤ C₂) :
    ∫ z, z * g z ∂gaussianReal 0 1 = ∫ z, g' z ∂gaussianReal 0 1 := by
  rw [gaussianReal_zero_one_eq,
    integral_withDensity_eq_integral_toReal_smul measurable_gaussianPDF_zero_one
      (Eventually.of_forall gaussianPDF_zero_one_lt_top),
    integral_withDensity_eq_integral_toReal_smul measurable_gaussianPDF_zero_one
      (Eventually.of_forall gaussianPDF_zero_one_lt_top)]
  simp_rw [smul_eq_mul, gaussianPDF_zero_one_toReal]
  have hf₁ : Integrable (fun z => g' z * gaussianPDFReal 0 1 z) := by
    refine (integrable_gaussianPDFReal_zero_one.const_mul C₂).mono'
      (hg'_cont.mul continuous_gaussianPDFReal_zero_one).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_zero_one_nonneg z)]
    exact mul_le_mul_of_nonneg_right (hC₂ z) (gaussianPDFReal_zero_one_nonneg z)
  have hf₂ : Integrable (fun z => g z * (-z * gaussianPDFReal 0 1 z)) := by
    refine (integrable_abs_mul_gaussianPDFReal_zero_one.const_mul C₁).mono'
      (hg_cont.mul (continuous_id.neg.mul continuous_gaussianPDFReal_zero_one)).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg (gaussianPDFReal_zero_one_nonneg z)]
    exact mul_le_mul_of_nonneg_right (hC₁ z)
      (mul_nonneg (abs_nonneg z) (gaussianPDFReal_zero_one_nonneg z))
  have hbound : ∀ z, ‖g z * gaussianPDFReal 0 1 z‖ ≤ C₁ * gaussianPDFReal 0 1 z := fun z => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_zero_one_nonneg z)]
    exact mul_le_mul_of_nonneg_right (hC₁ z) (gaussianPDFReal_zero_one_nonneg z)
  have hbot : Tendsto (fun z => g z * gaussianPDFReal 0 1 z) atBot (𝓝 0) :=
    squeeze_zero_norm hbound (by simpa using tendsto_gaussianPDFReal_zero_one_atBot.const_mul C₁)
  have htop : Tendsto (fun z => g z * gaussianPDFReal 0 1 z) atTop (𝓝 0) :=
    squeeze_zero_norm hbound (by simpa using tendsto_gaussianPDFReal_zero_one_atTop.const_mul C₁)
  have hzero : ∫ z, (g' z * gaussianPDFReal 0 1 z + g z * (-z * gaussianPDFReal 0 1 z)) = 0 - 0 :=
    integral_of_hasDerivAt_of_tendsto
      (fun z => (hg z).mul (hasDerivAt_gaussianPDFReal_zero_one z))
      (hf₁.add hf₂) hbot htop
  rw [sub_self, integral_add hf₁ hf₂] at hzero
  have heq1 : (fun z => g' z * gaussianPDFReal 0 1 z) =
      fun z => gaussianPDFReal 0 1 z * g' z := by ext z; ring
  have heq2 : (fun z => g z * (-z * gaussianPDFReal 0 1 z)) =
      fun z => -(gaussianPDFReal 0 1 z * (z * g z)) := by ext z; ring
  rw [heq1, heq2, integral_neg] at hzero
  linarith

private lemma integrable_sech_pow (n : ℕ) (w x : ℝ) :
    Integrable (fun z => (Real.cosh (x + Real.sqrt w * z))⁻¹ ^ n) (gaussianReal 0 1) := by
  refine (integrable_const (1 : ℝ)).mono'
    ((continuous_sech.pow n).comp
      (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sech_pos _).le n)]
  exact sech_pow_le_one n _

private lemma norm_integral_sech_pow_le_one (n : ℕ) (w x : ℝ) :
    ‖∫ z, (Real.cosh (x + Real.sqrt w * z))⁻¹ ^ n ∂gaussianReal 0 1‖ ≤ 1 := by
  calc ‖∫ z, (Real.cosh (x + Real.sqrt w * z))⁻¹ ^ n ∂gaussianReal 0 1‖
      ≤ ∫ z, ‖(Real.cosh (x + Real.sqrt w * z))⁻¹ ^ n‖ ∂gaussianReal 0 1 :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _z, (1 : ℝ) ∂gaussianReal 0 1 := by
        refine integral_mono (integrable_sech_pow n w x).norm (integrable_const 1) fun z => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sech_pos _).le n)]
        exact sech_pow_le_one n _
    _ = 1 := by simp [integral_const]

private lemma continuous_integral_sech_pow_x (n : ℕ) (w : ℝ) :
    Continuous fun x => ∫ z, (Real.cosh (x + Real.sqrt w * z))⁻¹ ^ n ∂gaussianReal 0 1 := by
  refine continuous_of_dominated (bound := fun _ => (1 : ℝ))
    (fun x => ((continuous_sech.pow n).comp
      (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable)
    (fun x => Eventually.of_forall fun z => ?_)
    (integrable_const (1 : ℝ))
    (Eventually.of_forall fun z =>
      (continuous_sech.pow n).comp (continuous_id.add continuous_const))
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sech_pos _).le n)]
  exact sech_pow_le_one n _

private lemma continuous_integral_sech_pow_w (n : ℕ) (x : ℝ) :
    Continuous fun w => ∫ z, (Real.cosh (x + Real.sqrt w * z))⁻¹ ^ n ∂gaussianReal 0 1 := by
  refine continuous_of_dominated (bound := fun _ => (1 : ℝ))
    (fun w => ((continuous_sech.pow n).comp
      (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable)
    (fun w => Eventually.of_forall fun z => ?_)
    (integrable_const (1 : ℝ))
    (Eventually.of_forall fun z =>
      (continuous_sech.pow n).comp (continuous_const.add (Real.continuous_sqrt.mul continuous_const)))
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sech_pos _).le n)]
  exact sech_pow_le_one n _

private lemma hasDerivAt_integral_sech {w : ℝ} (hw : 0 < w) (x : ℝ) :
    HasDerivAt (fun w => ∫ z, (Real.cosh (x + Real.sqrt w * z))⁻¹ ∂gaussianReal 0 1)
      ((1 / 2) * ∫ z, (Real.cosh (x + Real.sqrt w * z))⁻¹ ∂gaussianReal 0 1 -
        ∫ z, (Real.cosh (x + Real.sqrt w * z))⁻¹ ^ 3 ∂gaussianReal 0 1) w := by
  let F : ℝ → ℝ → ℝ := fun u z => (Real.cosh (x + Real.sqrt u * z))⁻¹
  let F' : ℝ → ℝ → ℝ := fun u z => sechDeriv (x + Real.sqrt u * z) * ((2 * Real.sqrt u)⁻¹ * z)
  let bound : ℝ → ℝ := fun z => (2 * Real.sqrt (w / 2))⁻¹ * |z|
  have hs : Metric.ball w (w / 2) ∈ 𝓝 w := Metric.ball_mem_nhds w (half_pos hw)
  have hF_meas : ∀ᶠ u in 𝓝 w, AEStronglyMeasurable (F u) (gaussianReal 0 1) :=
    Eventually.of_forall fun u =>
      (continuous_sech.comp
        (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable
  have hF_int : Integrable (F w) (gaussianReal 0 1) := by
    simpa only [pow_one] using integrable_sech_pow 1 w x
  have hF'_meas : AEStronglyMeasurable (F' w) (gaussianReal 0 1) :=
    ((continuous_sechDeriv.comp
      (continuous_const.add (continuous_const.mul continuous_id))).mul
      (continuous_const.mul continuous_id)).aestronglyMeasurable
  have h_bound : ∀ᵐ z ∂gaussianReal 0 1, ∀ u ∈ Metric.ball w (w / 2), ‖F' u z‖ ≤ bound z := by
    refine Eventually.of_forall fun z u hu => ?_
    have hu_gt : w / 2 < u := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu
      linarith
    have hsq_pos : 0 < 2 * Real.sqrt (w / 2) := mul_pos two_pos (Real.sqrt_pos.mpr (half_pos hw))
    have hsq_le : 2 * Real.sqrt (w / 2) ≤ 2 * Real.sqrt u :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu_gt.le) zero_le_two
    have hinv : (2 * Real.sqrt u)⁻¹ ≤ (2 * Real.sqrt (w / 2))⁻¹ :=
      inv_le_inv_of_pos hsq_pos hsq_le
    have hinv_nn : 0 ≤ (2 * Real.sqrt u)⁻¹ :=
      inv_nonneg.mpr (mul_nonneg zero_le_two (Real.sqrt_nonneg u))
    change ‖sechDeriv (x + Real.sqrt u * z) * ((2 * Real.sqrt u)⁻¹ * z)‖ ≤
      (2 * Real.sqrt (w / 2))⁻¹ * |z|
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hinv_nn]
    calc |sechDeriv (x + Real.sqrt u * z)| * ((2 * Real.sqrt u)⁻¹ * |z|)
        ≤ 1 * ((2 * Real.sqrt (w / 2))⁻¹ * |z|) :=
          mul_le_mul (abs_sechDeriv_le _)
            (mul_le_mul_of_nonneg_right hinv (abs_nonneg z))
            (mul_nonneg hinv_nn (abs_nonneg z)) zero_le_one
      _ = (2 * Real.sqrt (w / 2))⁻¹ * |z| := one_mul _
  have h_bound_int : Integrable bound (gaussianReal 0 1) :=
    integrable_abs_gaussian.const_mul _
  have h_diff : ∀ᵐ z ∂gaussianReal 0 1, ∀ u ∈ Metric.ball w (w / 2),
      HasDerivAt (fun u => F u z) (F' u z) u := by
    refine Eventually.of_forall fun z u hu => ?_
    have hu_pos : 0 < u := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu
      linarith
    have h1 : HasDerivAt (fun u => x + Real.sqrt u * z) ((2 * Real.sqrt u)⁻¹ * z) u :=
      ((hasDerivAt_sqrt' hu_pos).mul_const z).const_add x
    have h2 := (hasDerivAt_sech (x + Real.sqrt u * z)).comp u h1
    exact h2
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs hF_meas hF_int hF'_meas h_bound h_bound_int h_diff).2
  refine hderiv.congr_deriv ?_
  have hF'_eq : F' w = fun z => (2 * Real.sqrt w)⁻¹ * (z * sechDeriv (x + Real.sqrt w * z)) := by
    ext z; dsimp only [F']; ring
  rw [hF'_eq, integral_const_mul]
  have hibp : ∫ z, z * sechDeriv (x + Real.sqrt w * z) ∂gaussianReal 0 1 =
      ∫ z, ((Real.cosh (x + Real.sqrt w * z))⁻¹ -
        2 * (Real.cosh (x + Real.sqrt w * z))⁻¹ ^ 3) * Real.sqrt w ∂gaussianReal 0 1 := by
    refine gaussian_ibp (C₁ := 1) (C₂ := 3 * Real.sqrt w) ?_ ?_ ?_ ?_ ?_
    · intro z
      have hin : HasDerivAt (fun t => x + Real.sqrt w * t) (Real.sqrt w) z := by
        simpa using ((hasDerivAt_id z).const_mul (Real.sqrt w)).const_add x
      exact (hasDerivAt_sechDeriv (x + Real.sqrt w * z)).comp z hin
    · exact continuous_sechDeriv.comp (continuous_const.add (continuous_const.mul continuous_id))
    · exact ((continuous_sech.comp
        (continuous_const.add (continuous_const.mul continuous_id))).sub
        (continuous_const.mul ((continuous_sech.pow 3).comp
          (continuous_const.add (continuous_const.mul continuous_id))))).mul continuous_const
    · intro z
      exact abs_sechDeriv_le _
    · intro z
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg w)]
      exact mul_le_mul_of_nonneg_right (abs_sechDeriv2_le _) (Real.sqrt_nonneg w)
  rw [hibp]
  have hmul : (fun z => ((Real.cosh (x + Real.sqrt w * z))⁻¹ -
      2 * (Real.cosh (x + Real.sqrt w * z))⁻¹ ^ 3) * Real.sqrt w) =
      fun z => Real.sqrt w * ((Real.cosh (x + Real.sqrt w * z))⁻¹ -
        2 * (Real.cosh (x + Real.sqrt w * z))⁻¹ ^ 3) := by
    ext z; ring
  rw [hmul, integral_const_mul]
  have hint1 : Integrable (fun z => (Real.cosh (x + Real.sqrt w * z))⁻¹) (gaussianReal 0 1) := by
    simpa only [pow_one] using integrable_sech_pow 1 w x
  have hint3 : Integrable (fun z => 2 * (Real.cosh (x + Real.sqrt w * z))⁻¹ ^ 3)
      (gaussianReal 0 1) :=
    (integrable_sech_pow 3 w x).const_mul 2
  rw [integral_sub hint1 hint3, integral_const_mul]
  have hsw : Real.sqrt w ≠ 0 := (Real.sqrt_pos.mpr hw).ne'
  have hcoef : (2 * Real.sqrt w)⁻¹ * Real.sqrt w = 1 / 2 := by
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ hsw, mul_one, one_div]
  rw [← mul_assoc, hcoef]
  ring

/-- The heat equation for `1 / cosh`. -/
theorem heat_sech {w : ℝ} (hw : 0 < w) (x : ℝ) :
    HasDerivAt (fun w => Real.exp (-(w / 2)) *
        ∫ z, (Real.cosh (x + Real.sqrt w * z))⁻¹ ∂gaussianReal 0 1)
      (-(Real.exp (-(w / 2)) *
        ∫ z, (Real.cosh (x + Real.sqrt w * z))⁻¹ ^ 3 ∂gaussianReal 0 1)) w := by
  have hexp : HasDerivAt (fun u => Real.exp (-(u / 2))) (Real.exp (-(w / 2)) * -(1 / 2)) w :=
    ((hasDerivAt_id w).div_const 2).neg.exp
  exact (hexp.mul (hasDerivAt_integral_sech hw x)).congr_deriv (by ring)

private lemma Bump.anti_abs {φ : ℝ → ℝ} (h : Bump φ) {u v : ℝ} (huv : |u| ≤ |v|) :
    φ v ≤ φ u := by
  have heq : ∀ t, φ t = φ |t| := fun t => by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht, h.even]
  rw [heq u, heq v]
  exact h.anti (abs_nonneg u) (abs_nonneg v) huv

theorem heat_convex {ρ : Measure ℝ} (h : Uni ρ) :
    ConvexOn ℝ (Ici 0) fun w => Real.exp (-(w / 2)) *
      ∫ x, ∫ z, (Real.cosh (x + Real.sqrt w * z))⁻¹ ∂gaussianReal 0 1 ∂ρ := by
  haveI : IsFiniteMeasure ρ := h.1
  let S : ℝ → ℝ := fun w => Real.exp (-(w / 2)) *
    ∫ x, ∫ z, (Real.cosh (x + Real.sqrt w * z))⁻¹ ∂gaussianReal 0 1 ∂ρ
  let T : ℝ → ℝ := fun w => Real.exp (-(w / 2)) *
    ∫ x, ∫ z, (Real.cosh (x + Real.sqrt w * z))⁻¹ ^ 3 ∂gaussianReal 0 1 ∂ρ
  have hS_cont : Continuous S := by
    have hI_cont : Continuous fun w =>
        ∫ x, ∫ z, (Real.cosh (x + Real.sqrt w * z))⁻¹ ∂gaussianReal 0 1 ∂ρ := by
      refine continuous_of_dominated (bound := fun _ => (1 : ℝ))
        (fun w => by
          simpa only [pow_one] using (continuous_integral_sech_pow_x 1 w).aestronglyMeasurable)
        (fun w => Eventually.of_forall fun x => by
          simpa only [pow_one] using norm_integral_sech_pow_le_one 1 w x)
        (integrable_const (1 : ℝ))
        (Eventually.of_forall fun x => by
          simpa only [pow_one] using continuous_integral_sech_pow_w 1 x)
    exact (Real.continuous_exp.comp ((continuous_id.div_const 2).neg)).mul hI_cont
  have hS_deriv : ∀ {w : ℝ}, 0 < w → HasDerivAt S (-T w) w := by
    intro w hw
    let G : ℝ → ℝ → ℝ := fun u x => Real.exp (-(u / 2)) *
      ∫ z, (Real.cosh (x + Real.sqrt u * z))⁻¹ ∂gaussianReal 0 1
    let G' : ℝ → ℝ → ℝ := fun u x => -(Real.exp (-(u / 2)) *
      ∫ z, (Real.cosh (x + Real.sqrt u * z))⁻¹ ^ 3 ∂gaussianReal 0 1)
    have hS_eq : S = fun u => ∫ x, G u x ∂ρ := by
      ext u
      exact (integral_const_mul _ _).symm
    have hs : Metric.ball w (w / 2) ∈ 𝓝 w := Metric.ball_mem_nhds w (half_pos hw)
    have hG_meas : ∀ᶠ u in 𝓝 w, AEStronglyMeasurable (G u) ρ :=
      Eventually.of_forall fun u =>
        (continuous_const.mul (by simpa only [pow_one] using
          continuous_integral_sech_pow_x 1 u)).aestronglyMeasurable
    have hG_int : Integrable (G w) ρ := by
      refine (integrable_const (Real.exp (-(w / 2)))).mono'
        (continuous_const.mul (by simpa only [pow_one] using
          continuous_integral_sech_pow_x 1 w)).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      change ‖Real.exp (-(w / 2)) *
        ∫ z, (Real.cosh (x + Real.sqrt w * z))⁻¹ ∂gaussianReal 0 1‖ ≤ Real.exp (-(w / 2))
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have h1 : ‖∫ z, (Real.cosh (x + Real.sqrt w * z))⁻¹ ∂gaussianReal 0 1‖ ≤ 1 := by
        simpa only [pow_one] using norm_integral_sech_pow_le_one 1 w x
      calc Real.exp (-(w / 2)) *
            ‖∫ z, (Real.cosh (x + Real.sqrt w * z))⁻¹ ∂gaussianReal 0 1‖
          ≤ Real.exp (-(w / 2)) * 1 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = Real.exp (-(w / 2)) := mul_one _
    have hG'_meas : AEStronglyMeasurable (G' w) ρ :=
      (continuous_const.mul (continuous_integral_sech_pow_x 3 w)).neg.aestronglyMeasurable
    have h_bound : ∀ᵐ x ∂ρ, ∀ u ∈ Metric.ball w (w / 2), ‖G' u x‖ ≤ (1 : ℝ) := by
      refine Eventually.of_forall fun x u hu => ?_
      have hu_pos : 0 < u := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu
        linarith
      change ‖-(Real.exp (-(u / 2)) *
        ∫ z, (Real.cosh (x + Real.sqrt u * z))⁻¹ ^ 3 ∂gaussianReal 0 1)‖ ≤ 1
      rw [norm_neg, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-(u / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      calc Real.exp (-(u / 2)) *
            ‖∫ z, (Real.cosh (x + Real.sqrt u * z))⁻¹ ^ 3 ∂gaussianReal 0 1‖
          ≤ 1 * 1 := mul_le_mul hexp (norm_integral_sech_pow_le_one 3 u x)
            (norm_nonneg _) zero_le_one
        _ = 1 := mul_one 1
    have h_diff : ∀ᵐ x ∂ρ, ∀ u ∈ Metric.ball w (w / 2),
        HasDerivAt (fun u => G u x) (G' u x) u := by
      refine Eventually.of_forall fun x u hu => ?_
      have hu_pos : 0 < u := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu
        linarith
      exact heat_sech hu_pos x
    have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      hs hG_meas hG_int hG'_meas h_bound (integrable_const (1 : ℝ)) h_diff).2
    rw [hS_eq]
    refine hderiv.congr_deriv ?_
    change ∫ x, -(Real.exp (-(w / 2)) *
      ∫ z, (Real.cosh (x + Real.sqrt w * z))⁻¹ ^ 3 ∂gaussianReal 0 1) ∂ρ = -T w
    rw [integral_neg, integral_const_mul]
  let H : ℝ → ℝ := fun y => ∫ x, (Real.cosh (x + y))⁻¹ ^ 3 ∂ρ
  have h1 : Bump fun _ : ℝ => (1 : ℝ) :=
    ⟨continuous_const, fun _ => rfl, fun _ _ _ _ _ => le_rfl, fun _ => zero_le_one⟩
  have hH : Bump H := by
    simpa only [mul_one] using h.2 _ _ (sech_bump 3) h1
  have hT_eq : ∀ w : ℝ, T w = Real.exp (-(w / 2)) *
      ∫ z, H (Real.sqrt w * z) ∂gaussianReal 0 1 := by
    intro w
    dsimp only [T, H]
    congr 1
    apply integral_integral_swap
    have hcont : Continuous (Function.uncurry fun x z : ℝ =>
        (Real.cosh (x + Real.sqrt w * z))⁻¹ ^ 3) := by
      change Continuous fun p : ℝ × ℝ => (Real.cosh (p.1 + Real.sqrt w * p.2))⁻¹ ^ 3
      exact ((continuous_sech.pow 3).comp
        (continuous_fst.add (continuous_const.mul continuous_snd)))
    refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    change ‖(Real.cosh (p.1 + Real.sqrt w * p.2))⁻¹ ^ 3‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sech_pos _).le 3)]
    exact sech_pow_le_one 3 _
  have hH_int : ∀ w : ℝ, Integrable (fun z => H (Real.sqrt w * z)) (gaussianReal 0 1) := by
    intro w
    refine (integrable_const (H 0)).mono'
      (hH.cont.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hH.nonneg _)]
    exact hH.le_zero _
  have hT_anti : AntitoneOn T (Ioi 0) := by
    intro w₁ _ w₂ _ hle
    rw [hT_eq w₁, hT_eq w₂]
    have hInt_le : ∫ z, H (Real.sqrt w₂ * z) ∂gaussianReal 0 1 ≤
        ∫ z, H (Real.sqrt w₁ * z) ∂gaussianReal 0 1 := by
      refine integral_mono (hH_int w₂) (hH_int w₁) fun z => ?_
      apply hH.anti_abs
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle) (abs_nonneg z)
    have hInt_nn : 0 ≤ ∫ z, H (Real.sqrt w₂ * z) ∂gaussianReal 0 1 :=
      integral_nonneg fun z => hH.nonneg _
    have hexp_le : Real.exp (-(w₂ / 2)) ≤ Real.exp (-(w₁ / 2)) :=
      Real.exp_le_exp.mpr (by linarith)
    exact mul_le_mul hexp_le hInt_le hInt_nn (Real.exp_pos _).le
  have hS_diff : DifferentiableOn ℝ S (interior (Ici (0 : ℝ))) := by
    rw [interior_Ici]
    intro w hw
    exact (hS_deriv hw).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn (deriv S) (interior (Ici (0 : ℝ))) := by
    rw [interior_Ici]
    intro w₁ hw₁ w₂ hw₂ hle
    rw [(hS_deriv hw₁).deriv, (hS_deriv hw₂).deriv]
    linarith [hT_anti hw₁ hw₂ hle]
  exact hmono.convexOn_of_deriv (convex_Ici 0) hS_cont.continuousOn hS_diff

end SpinGlass.Gap
