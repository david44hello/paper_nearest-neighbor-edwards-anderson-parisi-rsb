-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.GapStep

/-! Tilted means of bounded continuous functions. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

namespace SpinGlass.Gap

variable {m v : ℝ} {f g h : ℝ → ℝ} {C D : ℝ}

private lemma lip1_continuous_aux (hf : Lip1 f) : Continuous f := by
  have hl : LipschitzWith (1 : ℝ≥0) f := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simpa [Real.dist_eq] using hf x y
  exact hl.continuous

private lemma tilt_weight_pos (m v : ℝ) (hf : Lip1 f) (x : ℝ) :
    0 < ∫ z, Real.exp (m * f (x + z)) ∂gaussianReal 0 v.toNNReal := by
  by_cases hm : m = 0
  · subst m
    simp
  · rw [← exp_hopf hm v hf x]
    exact Real.exp_pos _

private lemma tilt_integrable_mul (m v : ℝ) (hf : Lip1 f)
    (hg : Continuous g) (hb : ∀ x, |g x| ≤ C) (x : ℝ) :
    Integrable (fun z => Real.exp (m * f (x + z)) * g (x + z))
      (gaussianReal 0 v.toNNReal) := by
  have hw := hf.integrable_exp m v x
  have hc : Continuous (fun z : ℝ => Real.exp (m * f (x + z)) * g (x + z)) :=
    (Real.continuous_exp.comp
      (continuous_const.mul
        ((lip1_continuous_aux hf).comp (continuous_const.add continuous_id)))).mul
      (hg.comp (continuous_const.add continuous_id))
  refine (hw.const_mul C).mono' hc.aestronglyMeasurable ?_
  filter_upwards [] with z
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp (m * f (x + z)) * |g (x + z)| ≤
        Real.exp (m * f (x + z)) * C :=
      mul_le_mul_of_nonneg_left (hb _) (Real.exp_pos _).le
    _ = C * Real.exp (m * f (x + z)) := mul_comm _ _

private lemma bounded_square_aux (hb : ∀ x, |g x| ≤ C) :
    ∀ x, |g x ^ 2| ≤ C ^ 2 := by
  intro x
  have hC : 0 ≤ C := (abs_nonneg (g x)).trans (hb x)
  have hp := mul_nonneg (sub_nonneg.mpr (hb x))
    (add_nonneg hC (abs_nonneg (g x)))
  rw [abs_of_nonneg (sq_nonneg _)]
  nlinarith [sq_abs (g x)]

private lemma tilt_numerator_continuous_aux (m v : ℝ) (hf : Lip1 f)
    (hg : Continuous g) (hb : ∀ x, |g x| ≤ C) :
    Continuous (fun x =>
      ∫ z, Real.exp (m * f (x + z)) * g (x + z) ∂gaussianReal 0 v.toNNReal) := by
  have hC : 0 ≤ C := (abs_nonneg (g 0)).trans (hb 0)
  rw [continuous_iff_continuousAt]
  intro x₀
  refine continuousAt_of_dominated
    (bound := fun z => (C * Real.exp |m|) * Real.exp (m * f (x₀ + z)))
    (Eventually.of_forall fun x =>
      (tilt_integrable_mul m v hf hg hb x).aestronglyMeasurable)
    ?_ ((hf.integrable_exp m v x₀).const_mul (C * Real.exp |m|)) ?_
  · have hnear : ∀ᶠ y : ℝ in 𝓝 x₀, |y - x₀| < 1 := by
      filter_upwards
        [Metric.ball_mem_nhds x₀ (by norm_num : (0 : ℝ) < 1)] with y hy
      change dist y x₀ < (1 : ℝ) at hy
      simpa only [Real.dist_eq] using hy
    filter_upwards [hnear] with y hy
    filter_upwards [] with z
    have hdiff : |f (y + z) - f (x₀ + z)| ≤ |y - x₀| := by
      have ht : (y + z) - (x₀ + z) = y - x₀ := by ring
      simpa only [ht] using hf (y + z) (x₀ + z)
    have hmf : m * (f (y + z) - f (x₀ + z)) ≤ |m| := by
      calc
        m * (f (y + z) - f (x₀ + z)) ≤
            |m * (f (y + z) - f (x₀ + z))| := le_abs_self _
        _ = |m| * |f (y + z) - f (x₀ + z)| := abs_mul _ _
        _ ≤ |m| * 1 :=
          mul_le_mul_of_nonneg_left (hdiff.trans hy.le) (abs_nonneg _)
        _ = |m| := mul_one _
    have hW :
        Real.exp (m * f (y + z)) ≤
          Real.exp |m| * Real.exp (m * f (x₀ + z)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith only [hmf]
    change |Real.exp (m * f (y + z)) * g (y + z)| ≤
      (C * Real.exp |m|) * Real.exp (m * f (x₀ + z))
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (m * f (y + z)) * |g (y + z)| ≤
          Real.exp (m * f (y + z)) * C :=
        mul_le_mul_of_nonneg_left (hb _) (Real.exp_pos _).le
      _ ≤ (Real.exp |m| * Real.exp (m * f (x₀ + z))) * C :=
        mul_le_mul_of_nonneg_right hW hC
      _ = (C * Real.exp |m|) * Real.exp (m * f (x₀ + z)) := by ring
  · filter_upwards [] with z
    exact ((Real.continuous_exp.comp
      (continuous_const.mul
        ((lip1_continuous_aux hf).comp (continuous_id.add continuous_const)))).mul
      (hg.comp (continuous_id.add continuous_const))).continuousAt

private lemma tilt_continuous_aux (m v : ℝ) (hf : Lip1 f)
    (hg : Continuous g) (hb : ∀ x, |g x| ≤ C) :
    Continuous (tilt m v f g) := by
  have hden : Continuous (fun x =>
      ∫ z, Real.exp (m * f (x + z)) ∂gaussianReal 0 v.toNNReal) := by
    simpa only [mul_one] using
      (tilt_numerator_continuous_aux (g := fun _ => (1 : ℝ)) (C := 1)
        m v hf continuous_const (by intro x; norm_num))
  have hnum := tilt_numerator_continuous_aux m v hf hg hb
  unfold tilt
  exact (hden.inv₀ (fun x => ne_of_gt (tilt_weight_pos m v hf x))).mul hnum

theorem tilt_bounded (m v : ℝ) (hf : Lip1 f) (hg : Continuous g) (hb : ∀ x, |g x| ≤ C) :
    Continuous (tilt m v f g) ∧ ∀ x, |tilt m v f g x| ≤ C := by
  refine ⟨tilt_continuous_aux m v hf hg hb, ?_⟩
  intro x
  let μ := gaussianReal 0 v.toNNReal
  let W : ℝ → ℝ := fun z => Real.exp (m * f (x + z))
  have hw : Integrable W μ := hf.integrable_exp m v x
  have hp : 0 < ∫ z, W z ∂μ := tilt_weight_pos m v hf x
  have hnum : Integrable (fun z => W z * g (x + z)) μ :=
    tilt_integrable_mul m v hf hg hb x
  have hn :
      |∫ z, W z * g (x + z) ∂μ| ≤ C * ∫ z, W z ∂μ := by
    calc
      |∫ z, W z * g (x + z) ∂μ| ≤ ∫ z, |W z * g (x + z)| ∂μ := by
        simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm
            (fun z => W z * g (x + z)) (μ := μ))
      _ ≤ ∫ z, C * W z ∂μ := by
        apply integral_mono
          (by simpa only [Real.norm_eq_abs] using hnum.norm)
          (hw.const_mul C)
        intro z
        change |W z * g (x + z)| ≤ C * W z
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        calc
          W z * |g (x + z)| ≤ W z * C :=
            mul_le_mul_of_nonneg_left (hb _) (Real.exp_pos _).le
          _ = C * W z := mul_comm _ _
      _ = C * ∫ z, W z ∂μ := integral_const_mul _ _
  change |(∫ z, W z ∂μ)⁻¹ * ∫ z, W z * g (x + z) ∂μ| ≤ C
  rw [abs_mul, abs_of_pos (inv_pos.mpr hp)]
  calc
    (∫ z, W z ∂μ)⁻¹ * |∫ z, W z * g (x + z) ∂μ| ≤
        (∫ z, W z ∂μ)⁻¹ * (C * ∫ z, W z ∂μ) :=
      mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hp.le)
    _ = C := by
      rw [mul_left_comm, inv_mul_cancel₀ (ne_of_gt hp), mul_one]

theorem tilt_mono (m v : ℝ) (hf : Lip1 f) (hg : Continuous g) (hb : ∀ x, |g x| ≤ C)
    (hh : Continuous h) (hd : ∀ x, |h x| ≤ D) (hgh : ∀ x, g x ≤ h x) (x : ℝ) :
    tilt m v f g x ≤ tilt m v f h x := by
  unfold tilt
  apply mul_le_mul_of_nonneg_left ?_
    (inv_nonneg.mpr (tilt_weight_pos m v hf x).le)
  apply integral_mono
    (tilt_integrable_mul m v hf hg hb x)
    (tilt_integrable_mul m v hf hh hd x)
  intro z
  exact mul_le_mul_of_nonneg_left (hgh _) (Real.exp_pos _).le

theorem tilt_const (m v : ℝ) (hf : Lip1 f) (k x : ℝ) : tilt m v f (fun _ => k) x = k := by
  rw [tilt, integral_mul_const, ← mul_assoc,
    inv_mul_cancel₀ (ne_of_gt (tilt_weight_pos m v hf x)), one_mul]

theorem tilt_linear (m v : ℝ) (hf : Lip1 f) (hg : Continuous g) (hb : ∀ x, |g x| ≤ C)
    (hh : Continuous h) (hd : ∀ x, |h x| ≤ D) (i j x : ℝ) :
    tilt m v f (fun y => i * g y + j * h y) x = i * tilt m v f g x + j * tilt m v f h x := by
  have hgi := (tilt_integrable_mul m v hf hg hb x).const_mul i
  have hhj := (tilt_integrable_mul m v hf hh hd x).const_mul j
  have heq :
      (fun z => Real.exp (m * f (x + z)) * (i * g (x + z) + j * h (x + z))) =
        (fun z => i * (Real.exp (m * f (x + z)) * g (x + z)) +
          j * (Real.exp (m * f (x + z)) * h (x + z))) := by
    funext z
    ring
  unfold tilt
  rw [heq, integral_add hgi hhj, integral_const_mul, integral_const_mul]
  ring

theorem tilt_sq_le (m v : ℝ) (hf : Lip1 f) (hg : Continuous g) (hb : ∀ x, |g x| ≤ C) (x : ℝ) :
    tilt m v f g x ^ 2 ≤ tilt m v f (fun y => g y ^ 2) x := by
  let μ := gaussianReal 0 v.toNNReal
  let W : ℝ → ℝ := fun z => Real.exp (m * f (x + z))
  let Z : ℝ := ∫ z, W z ∂μ
  let N : ℝ := ∫ z, W z * g (x + z) ∂μ
  let S : ℝ := ∫ z, W z * g (x + z) ^ 2 ∂μ
  let t : ℝ := tilt m v f g x
  have hZ : 0 < Z := tilt_weight_pos m v hf x
  have hw : Integrable W μ := hf.integrable_exp m v x
  have hwg : Integrable (fun z => W z * g (x + z)) μ :=
    tilt_integrable_mul m v hf hg hb x
  have hws : Integrable (fun z => W z * g (x + z) ^ 2) μ :=
    tilt_integrable_mul m v hf (hg.pow 2) (bounded_square_aux hb) x
  have ht : t = Z⁻¹ * N := rfl
  have hN : N = t * Z := by
    rw [ht]
    field_simp [ne_of_gt hZ]
  have heq :
      (fun z => W z * (g (x + z) - t) ^ 2) =
        (fun z => (W z * g (x + z) ^ 2 +
          (-2 * t) * (W z * g (x + z))) + t ^ 2 * W z) := by
    funext z
    ring
  have hexpand :
      (∫ z, W z * (g (x + z) - t) ^ 2 ∂μ) =
        S + (-2 * t) * N + t ^ 2 * Z := by
    rw [heq]
    calc
      (∫ z, (W z * g (x + z) ^ 2 +
          (-2 * t) * (W z * g (x + z))) + t ^ 2 * W z ∂μ) =
          (∫ z, W z * g (x + z) ^ 2 +
            (-2 * t) * (W z * g (x + z)) ∂μ) +
            ∫ z, t ^ 2 * W z ∂μ :=
        integral_add (hws.add (hwg.const_mul (-2 * t))) (hw.const_mul (t ^ 2))
      _ = ((∫ z, W z * g (x + z) ^ 2 ∂μ) +
          ∫ z, (-2 * t) * (W z * g (x + z)) ∂μ) +
          ∫ z, t ^ 2 * W z ∂μ :=
        congrArg (fun a : ℝ => a + ∫ z, t ^ 2 * W z ∂μ)
          (integral_add hws (hwg.const_mul (-2 * t)))
      _ = S + (-2 * t) * N + t ^ 2 * Z := by
        rw [integral_const_mul, integral_const_mul]
  have hnon : 0 ≤ ∫ z, W z * (g (x + z) - t) ^ 2 ∂μ := by
    apply integral_nonneg
    intro z
    exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  rw [hexpand, hN] at hnon
  have hineq : Z * t ^ 2 ≤ S := by
    nlinarith
  change t ^ 2 ≤ Z⁻¹ * S
  calc
    t ^ 2 = Z⁻¹ * (Z * t ^ 2) := by
      rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hZ), one_mul]
    _ ≤ Z⁻¹ * S :=
      mul_le_mul_of_nonneg_left hineq (inv_nonneg.mpr hZ.le)

theorem tilt_zero_var (m : ℝ) (f g : ℝ → ℝ) (x : ℝ) : tilt m 0 f g x = g x := by
  simp [tilt, gaussianReal_zero_var, ← mul_assoc, Real.exp_ne_zero]

private lemma cancel_scale_aux (a b c : ℝ) (ha : a ≠ 0) :
    (a * b)⁻¹ * (a * c) = b⁻¹ * c := by
  rw [mul_inv_rev]
  calc
    b⁻¹ * a⁻¹ * (a * c) = (a⁻¹ * a) * (b⁻¹ * c) := by ring
    _ = b⁻¹ * c := by rw [inv_mul_cancel₀ ha, one_mul]

/-- A constant in the exponent cancels. -/
theorem tilt_add_const (m v : ℝ) (f g : ℝ → ℝ) (k x : ℝ) :
    tilt m v (fun y => f y + k) g x = tilt m v f g x := by
  let μ := gaussianReal 0 v.toNNReal
  have hw (y : ℝ) :
      Real.exp (m * (f y + k)) = Real.exp (m * k) * Real.exp (m * f y) := by
    rw [mul_add, Real.exp_add, mul_comm]
  have hden :
      (∫ z, Real.exp (m * (f (x + z) + k)) ∂μ) =
        Real.exp (m * k) * ∫ z, Real.exp (m * f (x + z)) ∂μ := by
    simp_rw [hw]
    exact integral_const_mul _ _
  have hnum :
      (∫ z, Real.exp (m * (f (x + z) + k)) * g (x + z) ∂μ) =
        Real.exp (m * k) *
          ∫ z, Real.exp (m * f (x + z)) * g (x + z) ∂μ := by
    simp_rw [hw, mul_assoc]
    exact integral_const_mul _ _
  unfold tilt
  rw [hden, hnum]
  exact cancel_scale_aux _ _ _ (Real.exp_ne_zero _)

private lemma gaussian_integral_add_aux {v w : ℝ}
    (hv : 0 ≤ v) (hw : 0 ≤ w) (F : ℝ → ℝ) (hF : Continuous F)
    (hi : Integrable F (gaussianReal 0 (v + w).toNNReal)) :
    (∫ y, ∫ z, F (y + z) ∂gaussianReal 0 w.toNNReal
      ∂gaussianReal 0 v.toNNReal) =
        ∫ u, F u ∂gaussianReal 0 (v + w).toNNReal := by
  have hconv :
      Measure.conv (gaussianReal 0 v.toNNReal) (gaussianReal 0 w.toNNReal) =
        gaussianReal 0 (v + w).toNNReal := by
    simp only [gaussianReal_conv_gaussianReal, zero_add, Real.toNNReal_add hv hw]
  have hi' : Integrable F
      (Measure.conv (gaussianReal 0 v.toNNReal) (gaussianReal 0 w.toNNReal)) := by
    rw [hconv]
    exact hi
  calc
    (∫ y, ∫ z, F (y + z) ∂gaussianReal 0 w.toNNReal
      ∂gaussianReal 0 v.toNNReal) =
        ∫ u, F u ∂(Measure.conv
          (gaussianReal 0 v.toNNReal) (gaussianReal 0 w.toNNReal)) :=
      (integral_conv hi').symm
    _ = ∫ u, F u ∂gaussianReal 0 (v + w).toNNReal := by
      rw [hconv]

private lemma exp_hopf_all_aux (m v : ℝ) (hf : Lip1 f) (x : ℝ) :
    Real.exp (m * hopf m v f x) =
      ∫ z, Real.exp (m * f (x + z)) ∂gaussianReal 0 v.toNNReal := by
  by_cases hm : m = 0
  · simp [hm]
  · exact exp_hopf hm v hf x

private lemma tilt_tilt_aux (hm : 0 ≤ m) {w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hf : Lip1 f) (hg : Continuous g) (hb : ∀ x, |g x| ≤ C) :
    tilt m v (hopf m w f) (tilt m w f g) = tilt m (v + w) f g := by
  funext x
  have hfc : Continuous (fun u : ℝ => Real.exp (m * f (x + u))) :=
    Real.continuous_exp.comp
      (continuous_const.mul
        ((lip1_continuous_aux hf).comp (continuous_const.add continuous_id)))
  have hden :
      (∫ y, Real.exp (m * hopf m w f (x + y)) ∂gaussianReal 0 v.toNNReal) =
        ∫ u, Real.exp (m * f (x + u)) ∂gaussianReal 0 (v + w).toNNReal := by
    simp_rw [exp_hopf_all_aux m w hf, add_assoc]
    exact gaussian_integral_add_aux hv hw _ hfc (hf.integrable_exp m (v + w) x)
  have hcancel (y : ℝ) :
      Real.exp (m * hopf m w f (x + y)) * tilt m w f g (x + y) =
        ∫ z, Real.exp (m * f (x + y + z)) * g (x + y + z)
          ∂gaussianReal 0 w.toNNReal := by
    rw [exp_hopf_all_aux m w hf]
    unfold tilt
    rw [← mul_assoc,
      mul_inv_cancel₀ (ne_of_gt (tilt_weight_pos m w hf (x + y))), one_mul]
  have hnum :
      (∫ y, Real.exp (m * hopf m w f (x + y)) * tilt m w f g (x + y)
        ∂gaussianReal 0 v.toNNReal) =
        ∫ u, Real.exp (m * f (x + u)) * g (x + u)
          ∂gaussianReal 0 (v + w).toNNReal := by
    simp_rw [hcancel, add_assoc]
    exact gaussian_integral_add_aux hv hw _
      (hfc.mul (hg.comp (continuous_const.add continuous_id)))
      (tilt_integrable_mul m (v + w) hf hg hb x)
  change
    (∫ y, Real.exp (m * hopf m w f (x + y)) ∂gaussianReal 0 v.toNNReal)⁻¹ *
      (∫ y, Real.exp (m * hopf m w f (x + y)) * tilt m w f g (x + y)
        ∂gaussianReal 0 v.toNNReal) =
      tilt m (v + w) f g x
  rw [hden, hnum]
  rfl

/-- The semigroup property. -/
theorem tilt_tilt (hm : 0 ≤ m) {w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) (hf : Lip1 f)
    (hg : Continuous g) (hb : ∀ x, |g x| ≤ C) :
    tilt m v (hopf m w f) (tilt m w f g) = tilt m (v + w) f g := by
  exact tilt_tilt_aux hm hv hw hf hg hb

private lemma gaussian_integral_neg_aux (v : ℝ) (F : ℝ → ℝ) :
    (∫ z, F (-z) ∂gaussianReal 0 v.toNNReal) =
      ∫ z, F z ∂gaussianReal 0 v.toNNReal := by
  have hmap :
      (gaussianReal 0 v.toNNReal).map (MeasurableEquiv.neg ℝ) =
        gaussianReal 0 v.toNNReal := by
    change (gaussianReal 0 v.toNNReal).map (fun z : ℝ => -z) = _
    rw [gaussianReal_map_neg, neg_zero]
  calc
    (∫ z, F (-z) ∂gaussianReal 0 v.toNNReal) =
        ∫ z, F z ∂(gaussianReal 0 v.toNNReal).map (MeasurableEquiv.neg ℝ) := by
      exact (integral_map_equiv (μ := gaussianReal 0 v.toNNReal)
        (MeasurableEquiv.neg ℝ) F).symm
    _ = ∫ z, F z ∂gaussianReal 0 v.toNNReal := by rw [hmap]

private lemma gaussian_reflect_shift_aux (v x : ℝ) (F : ℝ → ℝ) :
    (∫ z, F (-x + z) ∂gaussianReal 0 v.toNNReal) =
      ∫ z, F (-(x + z)) ∂gaussianReal 0 v.toNNReal := by
  calc
    (∫ z, F (-x + z) ∂gaussianReal 0 v.toNNReal) =
        ∫ z, F (-x + -z) ∂gaussianReal 0 v.toNNReal :=
      (gaussian_integral_neg_aux v (fun z => F (-x + z))).symm
    _ = ∫ z, F (-(x + z)) ∂gaussianReal 0 v.toNNReal := by
      apply integral_congr_ae
      filter_upwards [] with z
      congr 1
      ring

theorem tilt_odd (m v : ℝ) (he : ∀ x, f (-x) = f x) (ho : ∀ x, g (-x) = -g x) (x : ℝ) :
    tilt m v f g (-x) = -tilt m v f g x := by
  unfold tilt
  rw [gaussian_reflect_shift_aux v x (fun y => Real.exp (m * f y)),
    gaussian_reflect_shift_aux v x (fun y => Real.exp (m * f y) * g y)]
  simp only [he, ho, mul_neg, integral_neg]

theorem tilt_even (m v : ℝ) (he : ∀ x, f (-x) = f x) (ho : ∀ x, g (-x) = g x) (x : ℝ) :
    tilt m v f g (-x) = tilt m v f g x := by
  unfold tilt
  rw [gaussian_reflect_shift_aux v x (fun y => Real.exp (m * f y)),
    gaussian_reflect_shift_aux v x (fun y => Real.exp (m * f y) * g y)]
  simp only [he, ho]

private lemma tilt_tanh_aux (hv : 0 ≤ v) (x : ℝ) :
    tilt 1 v lcosh Real.tanh x = Real.tanh x := by
  let μ := gaussianReal 0 v.toNNReal
  have hid : Lip1 (fun y : ℝ => y) := by
    intro a b
    exact le_rfl
  have hp : Integrable (fun z : ℝ => Real.exp z) μ := by
    simpa only [zero_add, one_mul] using hid.integrable_exp 1 v 0
  have hn : Integrable (fun z : ℝ => Real.exp (-z)) μ := by
    simpa only [zero_add, neg_one_mul] using hid.integrable_exp (-1) v 0
  let A : ℝ := ∫ z, Real.exp z ∂μ
  have hApos : 0 < A := by
    simpa only [zero_add, one_mul] using tilt_weight_pos 1 v hid 0
  have hA : A ≠ 0 := ne_of_gt hApos
  have heq : (∫ z, Real.exp (-z) ∂μ) = A :=
    gaussian_integral_neg_aux v Real.exp
  have hneg (z : ℝ) : -(x + z) = -x + -z := by ring
  have hp' : Integrable (fun z : ℝ => Real.exp (x + z)) μ := by
    simpa only [Real.exp_add] using hp.const_mul (Real.exp x)
  have hn' : Integrable (fun z : ℝ => Real.exp (-(x + z))) μ := by
    simpa only [hneg, Real.exp_add] using hn.const_mul (Real.exp (-x))
  have hpint :
      (∫ z, Real.exp (x + z) ∂μ) = Real.exp x * A := by
    simp_rw [Real.exp_add]
    exact integral_const_mul _ _
  have hnint :
      (∫ z, Real.exp (-(x + z)) ∂μ) = Real.exp (-x) * A := by
    simp_rw [hneg, Real.exp_add]
    rw [integral_const_mul, heq]
  have hweight (y : ℝ) :
      Real.exp (1 * lcosh y) = Real.exp y + Real.exp (-y) := by
    have hpos : 0 < 2 * Real.cosh y :=
      mul_pos (by norm_num) (Real.cosh_pos y)
    rw [one_mul, lcosh, Real.exp_log hpos, Real.cosh_eq]
    ring
  have hweighted (y : ℝ) :
      Real.exp (1 * lcosh y) * Real.tanh y = Real.exp y - Real.exp (-y) := by
    have hpos : 0 < 2 * Real.cosh y :=
      mul_pos (by norm_num) (Real.cosh_pos y)
    rw [one_mul, lcosh, Real.exp_log hpos, Real.tanh_eq_sinh_div_cosh]
    calc
      (2 * Real.cosh y) * (Real.sinh y / Real.cosh y) = 2 * Real.sinh y := by
        field_simp [ne_of_gt (Real.cosh_pos y)] <;> ring
      _ = Real.exp y - Real.exp (-y) := by
        rw [Real.sinh_eq]
        ring
  have hden :
      (∫ z, Real.exp (1 * lcosh (x + z)) ∂μ) =
        (Real.exp x + Real.exp (-x)) * A := by
    simp_rw [hweight]
    calc
      (∫ z, Real.exp (x + z) + Real.exp (-(x + z)) ∂μ) =
          (∫ z, Real.exp (x + z) ∂μ) + ∫ z, Real.exp (-(x + z)) ∂μ :=
        integral_add hp' hn'
      _ = (Real.exp x + Real.exp (-x)) * A := by
        rw [hpint, hnint]
        ring
  have hnum :
      (∫ z, Real.exp (1 * lcosh (x + z)) * Real.tanh (x + z) ∂μ) =
        (Real.exp x - Real.exp (-x)) * A := by
    simp_rw [hweighted]
    calc
      (∫ z, Real.exp (x + z) - Real.exp (-(x + z)) ∂μ) =
          (∫ z, Real.exp (x + z) ∂μ) - ∫ z, Real.exp (-(x + z)) ∂μ :=
        integral_sub hp' hn'
      _ = (Real.exp x - Real.exp (-x)) * A := by
        rw [hpint, hnint]
        ring
  have hx :
      (Real.exp x + Real.exp (-x)) * Real.tanh x =
        Real.exp x - Real.exp (-x) := by
    rw [← hweight x]
    exact hweighted x
  have hE : Real.exp x + Real.exp (-x) ≠ 0 :=
    ne_of_gt (add_pos (Real.exp_pos _) (Real.exp_pos _))
  change
    (∫ z, Real.exp (1 * lcosh (x + z)) ∂μ)⁻¹ *
      (∫ z, Real.exp (1 * lcosh (x + z)) * Real.tanh (x + z) ∂μ) =
      Real.tanh x
  rw [hden, hnum, ← hx]
  calc
    _ = ((Real.exp x + Real.exp (-x)) * A)⁻¹ *
        (((Real.exp x + Real.exp (-x)) * A) * Real.tanh x) := by ring
    _ = Real.tanh x := by
      rw [← mul_assoc, inv_mul_cancel₀ (mul_ne_zero hE hA), one_mul]

/-- With exponent one `tanh` is a martingale. -/
theorem tilt_tanh (hv : 0 ≤ v) (x : ℝ) : tilt 1 v lcosh Real.tanh x = Real.tanh x := by
  exact tilt_tanh_aux hv x

end SpinGlass.Gap
