-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.GapDefs

/-! One step of the scalar recursion. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass.Gap

private lemma lip1_continuous {f : ℝ → ℝ} (hf : Lip1 f) : Continuous f := by
  have h : LipschitzWith 1 f := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hf x y
  exact h.continuous

private lemma lcosh_sub_le (x y : ℝ) : lcosh x - lcosh y ≤ |x - y| := by
  have h₁ : Real.exp x ≤ Real.exp y * Real.exp |x - y| := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith [le_abs_self (x - y)]
  have h₂ : Real.exp (-x) ≤ Real.exp (-y) * Real.exp |x - y| := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith [neg_abs_le (x - y)]
  have hc : 2 * Real.cosh x ≤ (2 * Real.cosh y) * Real.exp |x - y| := by
    simp only [Real.cosh_eq]
    nlinarith only [h₁, h₂]
  have hx : 0 < 2 * Real.cosh x := mul_pos (by norm_num) (Real.cosh_pos x)
  have hy : 0 < 2 * Real.cosh y := mul_pos (by norm_num) (Real.cosh_pos y)
  have hlog := Real.log_le_log hx hc
  rw [Real.log_mul (ne_of_gt hy) (Real.exp_ne_zero _), Real.log_exp] at hlog
  dsimp [lcosh]
  linarith

theorem lcosh_lip : Lip1 lcosh := by
  intro x y
  refine abs_le.mpr ⟨?_, lcosh_sub_le x y⟩
  have h := lcosh_sub_le y x
  rw [abs_sub_comm y x] at h
  linarith

theorem lcosh_even (x : ℝ) : lcosh (-x) = lcosh x := by
  simp [lcosh, Real.cosh_neg]

private lemma gaussian_exp_integrable (v t : ℝ) :
    Integrable (fun z : ℝ => Real.exp (t * z)) (gaussianReal 0 v.toNNReal) := by
  apply integrable_exp_mul_gaussianReal

private lemma lip1_growth {f : ℝ → ℝ} (hf : Lip1 f) (x z : ℝ) :
    |f (x + z)| ≤ |f x| + |z| := by
  calc
    |f (x + z)| = |(f (x + z) - f x) + f x| := by
      congr 1
      ring
    _ ≤ |f (x + z) - f x| + |f x| := abs_add_le _ _
    _ ≤ |z| + |f x| := by
      have h : |f (x + z) - f x| ≤ |z| := by
        simpa using hf (x + z) x
      linarith
    _ = |f x| + |z| := add_comm _ _

theorem Lip1.integrable_exp {f : ℝ → ℝ} (hf : Lip1 f) (m v x : ℝ) :
    Integrable (fun z => Real.exp (m * f (x + z))) (gaussianReal 0 v.toNNReal) := by
  have hg :
      Integrable
        (fun z : ℝ =>
          Real.exp (|m| * |f x|) *
            (Real.exp (|m| * z) + Real.exp (-|m| * z)))
        (gaussianReal 0 v.toNNReal) :=
    ((gaussian_exp_integrable v |m|).add
      (gaussian_exp_integrable v (-|m|))).const_mul _
  have hmeas :
      AEStronglyMeasurable (fun z : ℝ => Real.exp (m * f (x + z)))
        (gaussianReal 0 v.toNNReal) :=
    (Real.continuous_exp.comp
      (continuous_const.mul
        ((lip1_continuous hf).comp (continuous_const.add continuous_id)))).aestronglyMeasurable
  have he (z : ℝ) :
      Real.exp (|m| * |z|) ≤ Real.exp (|m| * z) + Real.exp (-|m| * z) := by
    rcases le_total 0 z with hz | hz
    · rw [abs_of_nonneg hz]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos hz]
      have hn : |m| * -z = -|m| * z := by ring
      rw [hn]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  refine hg.mono' hmeas (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp (m * f (x + z)) ≤ Real.exp (|m| * (|f x| + |z|)) := by
      apply Real.exp_le_exp.mpr
      calc
        m * f (x + z) ≤ |m * f (x + z)| := le_abs_self _
        _ = |m| * |f (x + z)| := abs_mul _ _
        _ ≤ |m| * (|f x| + |z|) :=
          mul_le_mul_of_nonneg_left (lip1_growth hf x z) (abs_nonneg _)
    _ = Real.exp (|m| * |f x|) * Real.exp (|m| * |z|) := by
      rw [mul_add, Real.exp_add]
    _ ≤ Real.exp (|m| * |f x|) *
        (Real.exp (|m| * z) + Real.exp (-|m| * z)) :=
      mul_le_mul_of_nonneg_left (he z) (Real.exp_pos _).le

theorem Lip1.integrable {f : ℝ → ℝ} (hf : Lip1 f) (v x : ℝ) :
    Integrable (fun z => f (x + z)) (gaussianReal 0 v.toNNReal) := by
  have hi := (hf.integrable_exp 1 v x).add (hf.integrable_exp (-1) v x)
  simp only [one_mul, neg_one_mul] at hi
  have hmeas :
      AEStronglyMeasurable (fun z : ℝ => f (x + z))
        (gaussianReal 0 v.toNNReal) :=
    ((lip1_continuous hf).comp (continuous_const.add continuous_id)).aestronglyMeasurable
  refine hi.mono' hmeas (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  change |f (x + z)| ≤ Real.exp (f (x + z)) + Real.exp (-f (x + z))
  apply abs_le.mpr
  constructor
  · linarith [Real.add_one_le_exp (-f (x + z)), Real.exp_pos (f (x + z))]
  · linarith [Real.add_one_le_exp (f (x + z)), Real.exp_pos (-f (x + z))]

private lemma exp_integral_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {g : ℝ → ℝ} (hi : Integrable (fun z => Real.exp (g z)) μ) :
    0 < ∫ z, Real.exp (g z) ∂μ := by
  apply (integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun z => (Real.exp_pos (g z)).le) hi).2
  simp [Function.support]

/-- The definition of the step, for a nonzero exponent. -/
theorem exp_hopf {m : ℝ} (hm : m ≠ 0) (v : ℝ) {f : ℝ → ℝ} (hf : Lip1 f) (x : ℝ) :
    Real.exp (m * hopf m v f x) =
      ∫ z, Real.exp (m * f (x + z)) ∂gaussianReal 0 v.toNNReal := by
  have hp := exp_integral_pos (hf.integrable_exp m v x)
  unfold hopf
  rw [if_neg hm, ← mul_assoc, mul_inv_cancel₀ hm, one_mul]
  exact Real.exp_log hp

private lemma hopf_sub_le {m : ℝ} (hm : 0 ≤ m) (v : ℝ)
    {f : ℝ → ℝ} (hf : Lip1 f) (x y : ℝ) :
    hopf m v f x - hopf m v f y ≤ |x - y| := by
  have hxy (z : ℝ) : f (x + z) - f (y + z) ≤ |x - y| := by
    have h := hf (x + z) (y + z)
    have heq : x + z - (y + z) = x - y := by ring
    rw [heq] at h
    exact (le_abs_self _).trans h
  by_cases hm0 : m = 0
  · subst m
    simp only [hopf, if_pos rfl]
    calc
      (∫ z, f (x + z) ∂gaussianReal 0 v.toNNReal) -
          (∫ z, f (y + z) ∂gaussianReal 0 v.toNNReal) =
          ∫ z, (f (x + z) - f (y + z)) ∂gaussianReal 0 v.toNNReal :=
        (integral_sub (hf.integrable v x) (hf.integrable v y)).symm
      _ ≤ ∫ _ : ℝ, |x - y| ∂gaussianReal 0 v.toNNReal :=
        integral_mono ((hf.integrable v x).sub (hf.integrable v y))
          (integrable_const _) hxy
      _ = |x - y| := by simp
  · let Z : ℝ → ℝ :=
      fun a => ∫ z, Real.exp (m * f (a + z)) ∂gaussianReal 0 v.toNNReal
    have hZ (a : ℝ) : 0 < Z a :=
      exp_integral_pos (hf.integrable_exp m v a)
    have hZxy : Z x ≤ Real.exp (m * |x - y|) * Z y := by
      calc
        Z x ≤
            ∫ z, Real.exp (m * |x - y|) * Real.exp (m * f (y + z))
              ∂gaussianReal 0 v.toNNReal := by
          apply integral_mono (hf.integrable_exp m v x)
            ((hf.integrable_exp m v y).const_mul _)
          intro z
          change Real.exp (m * f (x + z)) ≤
            Real.exp (m * |x - y|) * Real.exp (m * f (y + z))
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          nlinarith only [mul_le_mul_of_nonneg_left (hxy z) hm]
        _ = Real.exp (m * |x - y|) * Z y := by
          rw [integral_const_mul]
    have hlog := Real.log_le_log (hZ x) hZxy
    rw [Real.log_mul (Real.exp_ne_zero _) (ne_of_gt (hZ y)), Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hm)
    have hs :
        m⁻¹ * (m * |x - y| + Real.log (Z y)) =
          |x - y| + m⁻¹ * Real.log (Z y) := by
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hm0, one_mul]
    rw [hs] at hmul
    simp only [hopf, if_neg hm0]
    change m⁻¹ * Real.log (Z x) - m⁻¹ * Real.log (Z y) ≤ |x - y|
    linarith

theorem hopf_lip {m : ℝ} (hm : 0 ≤ m) (v : ℝ) {f : ℝ → ℝ} (hf : Lip1 f) :
    Lip1 (hopf m v f) := by
  intro x y
  refine abs_le.mpr ⟨?_, hopf_sub_le hm v hf x y⟩
  have h := hopf_sub_le hm v hf y x
  rw [abs_sub_comm y x] at h
  linarith

private lemma gaussian_integral_neg (v : ℝ) (G : ℝ → ℝ) :
    (∫ z, G (-z) ∂gaussianReal 0 v.toNNReal) =
      ∫ z, G z ∂gaussianReal 0 v.toNNReal := by
  calc
    (∫ z, G (-z) ∂gaussianReal 0 v.toNNReal) =
        ∫ z, G z ∂((gaussianReal 0 v.toNNReal).map (fun z : ℝ => -z)) :=
      (integral_map_equiv (MeasurableEquiv.neg ℝ) G).symm
    _ = ∫ z, G z ∂gaussianReal 0 v.toNNReal := by
      rw [gaussianReal_map_neg, neg_zero]

theorem hopf_even (m v : ℝ) {f : ℝ → ℝ} (he : ∀ x, f (-x) = f x) (x : ℝ) :
    hopf m v f (-x) = hopf m v f x := by
  have heven (G : ℝ → ℝ) (hG : ∀ y, G (-y) = G y) :
      (∫ z, G (-x + z) ∂gaussianReal 0 v.toNNReal) =
        ∫ z, G (x + z) ∂gaussianReal 0 v.toNNReal := by
    calc
      (∫ z, G (-x + z) ∂gaussianReal 0 v.toNNReal) =
          ∫ z, G (-x + -z) ∂gaussianReal 0 v.toNNReal :=
        (gaussian_integral_neg v (fun z => G (-x + z))).symm
      _ = ∫ z, G (x + z) ∂gaussianReal 0 v.toNNReal := by
        apply integral_congr_ae
        filter_upwards [] with z
        rw [show -x + -z = -(x + z) by ring, hG]
  by_cases hm : m = 0
  · simpa only [hopf, if_pos hm] using heven f he
  · have he' (y : ℝ) :
        Real.exp (m * f (-y)) = Real.exp (m * f y) := by
      rw [he]
    simpa only [hopf, if_neg hm] using
      congrArg (fun a : ℝ => m⁻¹ * Real.log a)
        (heven (fun y => Real.exp (m * f y)) he')

theorem hopf_zero_var (m : ℝ) (f : ℝ → ℝ) (x : ℝ) : hopf m 0 f x = f x := by
  by_cases hm : m = 0 <;>
    simp [hopf, hm, gaussianReal_zero_var, ← mul_assoc]

theorem hopf_add_const (m v : ℝ) {f : ℝ → ℝ} (hf : Lip1 f) (k x : ℝ) :
    hopf m v (fun y => f y + k) x = hopf m v f x + k := by
  by_cases hm : m = 0
  · subst m
    simp only [hopf, if_pos rfl]
    rw [integral_add (hf.integrable v x) (integrable_const k)]
    simp
  · have hp := exp_integral_pos (hf.integrable_exp m v x)
    have hI :
        (∫ z, Real.exp (m * (f (x + z) + k)) ∂gaussianReal 0 v.toNNReal) =
          Real.exp (m * k) *
            ∫ z, Real.exp (m * f (x + z)) ∂gaussianReal 0 v.toNNReal := by
      calc
        (∫ z, Real.exp (m * (f (x + z) + k)) ∂gaussianReal 0 v.toNNReal) =
            ∫ z, Real.exp (m * k) * Real.exp (m * f (x + z))
              ∂gaussianReal 0 v.toNNReal := by
          apply integral_congr_ae
          filter_upwards [] with z
          rw [mul_add, Real.exp_add]
          exact mul_comm _ _
        _ = _ := by rw [integral_const_mul]
    simp only [hopf, if_neg hm]
    rw [hI, Real.log_mul (Real.exp_ne_zero _) (ne_of_gt hp), Real.log_exp, mul_add]
    have hcancel : m⁻¹ * (m * k) = k := by
      rw [← mul_assoc, inv_mul_cancel₀ hm, one_mul]
    rw [hcancel]
    ring

open scoped Convolution in
private lemma gaussian_add_integral {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w)
    (G : ℝ → ℝ) (hG : Integrable G (gaussianReal 0 (v + w).toNNReal)) :
    (∫ y, (∫ z, G (y + z) ∂gaussianReal 0 w.toNNReal)
      ∂gaussianReal 0 v.toNNReal) =
        ∫ u, G u ∂gaussianReal 0 (v + w).toNNReal := by
  have hc :
      (gaussianReal 0 v.toNNReal) ∗ (gaussianReal 0 w.toNNReal) =
        gaussianReal 0 (v + w).toNNReal := by
    simp only [gaussianReal_conv_gaussianReal, zero_add, Real.toNNReal_add hv hw]
  rw [← hc] at hG ⊢
  exact (integral_conv hG).symm

/-- The semigroup property. -/
theorem hopf_hopf {m : ℝ} (hm : 0 ≤ m) {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) {f : ℝ → ℝ}
    (hf : Lip1 f) : hopf m v (hopf m w f) = hopf m (v + w) f := by
  funext x
  by_cases hm0 : m = 0
  · subst m
    have hconv := gaussian_add_integral hv hw
      (fun u => f (x + u)) (hf.integrable (v + w) x)
    simpa [hopf, add_assoc] using hconv
  · have hconv := gaussian_add_integral hv hw
      (fun u => Real.exp (m * f (x + u))) (hf.integrable_exp m (v + w) x)
    have hI :
        (∫ y, Real.exp (m * hopf m w f (x + y)) ∂gaussianReal 0 v.toNNReal) =
          ∫ u, Real.exp (m * f (x + u)) ∂gaussianReal 0 (v + w).toNNReal := by
      simp_rw [exp_hopf hm0 w hf]
      simpa only [add_assoc] using hconv
    simpa only [hopf, if_neg hm0] using
      congrArg (fun a : ℝ => m⁻¹ * Real.log a) hI

private lemma gaussian_exp_moment (v t : ℝ) (hv : 0 ≤ v) :
    (∫ z, Real.exp (t * z) ∂gaussianReal 0 v.toNNReal) =
      Real.exp (v * t ^ 2 / 2) := by
  simpa [mgf, hv] using
    congrFun (mgf_id_gaussianReal (μ := (0 : ℝ)) (v := v.toNNReal)) t

/-- With exponent one the terminal function only changes by a constant. -/
theorem hopf_one_lcosh {v : ℝ} (hv : 0 ≤ v) (x : ℝ) : hopf 1 v lcosh x = lcosh x + v / 2 := by
  have hterm (y : ℝ) :
      Real.exp (lcosh y) = Real.exp y + Real.exp (-y) := by
    unfold lcosh
    rw [Real.exp_log (mul_pos (by norm_num) (Real.cosh_pos y)), Real.cosh_eq]
    ring
  have hiPlus :
      Integrable (fun z : ℝ => Real.exp x * Real.exp (1 * z))
        (gaussianReal 0 v.toNNReal) :=
    (gaussian_exp_integrable v 1).const_mul _
  have hiMinus :
      Integrable (fun z : ℝ => Real.exp (-x) * Real.exp ((-1) * z))
        (gaussianReal 0 v.toNNReal) :=
    (gaussian_exp_integrable v (-1)).const_mul _
  have hI :
      (∫ z, Real.exp (lcosh (x + z)) ∂gaussianReal 0 v.toNNReal) =
        Real.exp (v / 2) * (2 * Real.cosh x) := by
    calc
      (∫ z, Real.exp (lcosh (x + z)) ∂gaussianReal 0 v.toNNReal) =
          ∫ z, (Real.exp x * Real.exp (1 * z) +
            Real.exp (-x) * Real.exp ((-1) * z))
            ∂gaussianReal 0 v.toNNReal := by
        apply integral_congr_ae
        filter_upwards [] with z
        rw [hterm, show -(x + z) = -x + -z by ring,
          Real.exp_add, Real.exp_add]
        simp only [one_mul, neg_one_mul]
      _ = Real.exp x *
            (∫ z, Real.exp (1 * z) ∂gaussianReal 0 v.toNNReal) +
          Real.exp (-x) *
            (∫ z, Real.exp ((-1) * z) ∂gaussianReal 0 v.toNNReal) := by
        rw [integral_add hiPlus hiMinus, integral_const_mul, integral_const_mul]
      _ = Real.exp (v / 2) * (2 * Real.cosh x) := by
        rw [gaussian_exp_moment v 1 hv, gaussian_exp_moment v (-1) hv]
        norm_num [Real.cosh_eq] <;> ring
  calc
    hopf 1 v lcosh x =
        Real.log (∫ z, Real.exp (lcosh (x + z)) ∂gaussianReal 0 v.toNNReal) := by
      simp [hopf]
    _ = Real.log (Real.exp (v / 2) * (2 * Real.cosh x)) :=
      congrArg Real.log hI
    _ = lcosh x + v / 2 := by
      rw [Real.log_mul (Real.exp_ne_zero _)
        (ne_of_gt (mul_pos (by norm_num) (Real.cosh_pos x))), Real.log_exp]
      dsimp [lcosh]
      ring

end SpinGlass.Gap
