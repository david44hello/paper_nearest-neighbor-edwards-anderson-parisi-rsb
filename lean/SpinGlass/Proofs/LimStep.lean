-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.RecDefs
public import SpinGlass.Proofs.RecGauss

/-! The step of the recursion on Lipschitz functions, for all exponents `0 ≤ a` and all
covariances, also singular ones. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass
variable {k : ℕ} {R a : ℝ} {f g : Vec k → ℝ}

def LipW (R : ℝ) (f : Vec k → ℝ) : Prop := ∀ x y, |f x - f y| ≤ R * ‖x - y‖

private lemma isGaussian_gauss (Q : Mat k) : IsGaussian (gauss Q) := by
  unfold gauss; infer_instance

private lemma isProbabilityMeasure_gauss (Q : Mat k) : IsProbabilityMeasure (gauss Q) := by
  unfold gauss; infer_instance

private lemma LipW.abs_sub_le_abs (hf : LipW R f) (x y : Vec k) :
    |f x - f y| ≤ |R| * ‖x - y‖ :=
  (hf x y).trans (mul_le_mul_of_nonneg_right (le_abs_self R) (norm_nonneg _))

private lemma LipW.continuous (hf : LipW R f) : Continuous f := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / (|R| + 1), div_pos hε (by positivity), fun y hy => ?_⟩
  rw [Real.dist_eq]
  have h1 : |f y - f x| ≤ |R| * ‖y - x‖ := hf.abs_sub_le_abs y x
  have h2 : ‖y - x‖ = dist y x := (dist_eq_norm y x).symm
  have hpos : (0 : ℝ) < |R| + 1 := by positivity
  have h3 : |R| * dist y x < (|R| + 1) * (ε / (|R| + 1)) := by
    calc |R| * dist y x ≤ (|R| + 1) * dist y x := by nlinarith [dist_nonneg (x := y) (y := x)]
      _ < (|R| + 1) * (ε / (|R| + 1)) := mul_lt_mul_of_pos_left hy hpos
  rw [mul_div_cancel₀ _ (ne_of_gt hpos)] at h3
  rw [h2] at h1
  exact h1.trans_lt h3

private lemma LipW.midpoint (hf : LipW R f) (hg : LipW R g) :
    LipW R (fun x => (f x + g x) / 2) := by
  intro x y
  have h1 := abs_le.mp (hf x y)
  have h2 := abs_le.mp (hg x y)
  rw [abs_le]
  constructor <;> linarith

private lemma integrable_exp_norm (c : ℝ) (Q : Mat k) :
    Integrable (fun z : Vec k => Real.exp (c * ‖z‖)) (gauss Q) := by
  haveI := isGaussian_gauss Q
  have ⟨C, hC, hInt⟩ : ∃ C > 0, Integrable (fun z : Vec k => Real.exp (C * ‖z‖ ^ 2)) (gauss Q) := by
    first
    | exact IsGaussian.exists_integrable_exp_sq
    | exact IsGaussian.exists_integrable_exp_sq (gauss Q)
  have hcont : Continuous (fun z : Vec k => Real.exp (c * ‖z‖)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_norm)
  refine (hInt.mul_const (Real.exp (c ^ 2 / (4 * C)))).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h4C : (0 : ℝ) < 4 * C := by linarith
  have hmul : 4 * C * (c * ‖z‖) ≤ 4 * C * (C * ‖z‖ ^ 2 + c ^ 2 / (4 * C)) := by
    rw [mul_add, mul_div_cancel₀ _ (ne_of_gt h4C)]
    nlinarith [sq_nonneg (2 * C * ‖z‖ - c)]
  exact le_of_mul_le_mul_left hmul h4C

theorem LipW.integrable_exp (hf : LipW R f) (a : ℝ) (Q : Mat k) (x : Vec k) :
    Integrable (fun z => Real.exp (a * f (x + z))) (gauss Q) := by
  have hcont : Continuous (fun z : Vec k => Real.exp (a * f (x + z))) :=
    Real.continuous_exp.comp
      (continuous_const.mul (hf.continuous.comp (continuous_const.add continuous_id)))
  refine ((integrable_exp_norm (|a| * |R|) Q).const_mul (Real.exp (|a| * |f x|))).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : |f (x + z) - f x| ≤ |R| * ‖z‖ := by
    simpa [add_sub_cancel_left] using hf.abs_sub_le_abs (x + z) x
  have h2 : |f (x + z)| ≤ |f x| + |R| * ‖z‖ := by
    linarith [abs_sub_abs_le_abs_sub (f (x + z)) (f x)]
  have h3 : a * f (x + z) ≤ |a| * |f (x + z)| := by
    rw [← abs_mul]
    exact le_abs_self _
  have h4 : |a| * |f (x + z)| ≤ |a| * (|f x| + |R| * ‖z‖) :=
    mul_le_mul_of_nonneg_left h2 (abs_nonneg a)
  rw [mul_add, ← mul_assoc] at h4
  linarith

theorem LipW.integrable (hf : LipW R f) (Q : Mat k) (x : Vec k) :
    Integrable (fun z => f (x + z)) (gauss Q) := by
  have hcont : Continuous (fun z : Vec k => f (x + z)) :=
    hf.continuous.comp (continuous_const.add continuous_id)
  refine ((integrable_exp_norm 1 Q).const_mul (|f x| + |R|)).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, one_mul]
  have h1 : |f (x + z) - f x| ≤ |R| * ‖z‖ := by
    simpa [add_sub_cancel_left] using hf.abs_sub_le_abs (x + z) x
  have h2 : |f (x + z)| ≤ |f x| + |R| * ‖z‖ := by
    linarith [abs_sub_abs_le_abs_sub (f (x + z)) (f x)]
  have hexp1 : 1 ≤ Real.exp ‖z‖ := Real.one_le_exp (norm_nonneg z)
  have hexp2 : ‖z‖ ≤ Real.exp ‖z‖ := by linarith [Real.add_one_le_exp ‖z‖]
  have h3 : |f x| ≤ |f x| * Real.exp ‖z‖ := le_mul_of_one_le_right (abs_nonneg _) hexp1
  have h4 : |R| * ‖z‖ ≤ |R| * Real.exp ‖z‖ := mul_le_mul_of_nonneg_left hexp2 (abs_nonneg _)
  rw [add_mul]
  linarith

private lemma integral_pos_of_pos {μ : Measure (Vec k)} [IsProbabilityMeasure μ]
    {h : Vec k → ℝ} (hpos : ∀ z, 0 < h z) (hint : Integrable h μ) :
    0 < ∫ z, h z ∂μ := by
  rw [integral_pos_iff_support_of_nonneg (fun z => le_of_lt (hpos z)) hint]
  have hsupp : Function.support h = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun z => ne_of_gt (hpos z)
  rw [hsupp, measure_univ]
  exact zero_lt_one

private lemma integral_exp_pos (hf : LipW R f) (a : ℝ) (Q : Mat k) (x : Vec k) :
    0 < ∫ z, Real.exp (a * f (x + z)) ∂gauss Q := by
  haveI := isProbabilityMeasure_gauss Q
  exact integral_pos_of_pos (fun z => Real.exp_pos _) (hf.integrable_exp a Q x)

private lemma logStep_sub_le (ha : 0 ≤ a) (Q : Mat k) (hf : LipW R f) (x y : Vec k) :
    logStep a Q f x - logStep a Q f y ≤ R * ‖x - y‖ := by
  haveI := isProbabilityMeasure_gauss Q
  have hdiff : ∀ z : Vec k, f (x + z) - f (y + z) ≤ R * ‖x - y‖ := fun z => by
    have h1 := hf (x + z) (y + z)
    have hsub : (x + z) - (y + z) = x - y := by abel
    rw [hsub] at h1
    exact (le_abs_self _).trans h1
  unfold logStep
  split_ifs with ha0
  · rw [← integral_sub (hf.integrable Q x) (hf.integrable Q y)]
    calc ∫ z, (f (x + z) - f (y + z)) ∂gauss Q
        ≤ ∫ _ : Vec k, (R * ‖x - y‖) ∂gauss Q :=
          integral_mono ((hf.integrable Q x).sub (hf.integrable Q y))
            (integrable_const _) hdiff
      _ = R * ‖x - y‖ := by simp
  · have hIx : 0 < ∫ z, Real.exp (a * f (x + z)) ∂gauss Q := integral_exp_pos hf a Q x
    have hIy : 0 < ∫ z, Real.exp (a * f (y + z)) ∂gauss Q := integral_exp_pos hf a Q y
    have hI_le : ∫ z, Real.exp (a * f (x + z)) ∂gauss Q ≤
        Real.exp (a * (R * ‖x - y‖)) * ∫ z, Real.exp (a * f (y + z)) ∂gauss Q := by
      rw [← integral_const_mul]
      refine integral_mono (hf.integrable_exp a Q x)
        ((hf.integrable_exp a Q y).const_mul _) fun z => ?_
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : f (x + z) ≤ R * ‖x - y‖ + f (y + z) := by linarith [hdiff z]
      have h2 : a * f (x + z) ≤ a * (R * ‖x - y‖ + f (y + z)) :=
        mul_le_mul_of_nonneg_left h1 ha
      linarith [show a * (R * ‖x - y‖ + f (y + z)) = a * (R * ‖x - y‖) + a * f (y + z) by ring]
    have hlog : Real.log (∫ z, Real.exp (a * f (x + z)) ∂gauss Q) ≤
        a * (R * ‖x - y‖) + Real.log (∫ z, Real.exp (a * f (y + z)) ∂gauss Q) := by
      calc Real.log (∫ z, Real.exp (a * f (x + z)) ∂gauss Q)
          ≤ Real.log (Real.exp (a * (R * ‖x - y‖)) *
              ∫ z, Real.exp (a * f (y + z)) ∂gauss Q) :=
            Real.log_le_log hIx hI_le
        _ = a * (R * ‖x - y‖) + Real.log (∫ z, Real.exp (a * f (y + z)) ∂gauss Q) := by
            rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hIy), Real.log_exp]
    have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr ha)
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ ha0, one_mul] at hmul
    linarith

theorem logStep_lip (ha : 0 ≤ a) (Q : Mat k) (hf : LipW R f) : LipW R (logStep a Q f) := by
  intro x y
  rw [abs_le]
  constructor
  · have h := logStep_sub_le ha Q hf y x
    rw [norm_sub_rev] at h
    linarith
  · exact logStep_sub_le ha Q hf x y

theorem logStep_add_const (ha : 0 ≤ a) (Q : Mat k) (hf : LipW R f) (c : ℝ) (x : Vec k) :
    logStep a Q (fun x => f x + c) x = logStep a Q f x + c := by
  haveI := isProbabilityMeasure_gauss Q
  unfold logStep
  split_ifs with ha0
  · rw [integral_add (hf.integrable Q x) (integrable_const c)]
    simp
  · have hfn : (fun z : Vec k => Real.exp (a * (f (x + z) + c))) =
        fun z => Real.exp (a * c) * Real.exp (a * f (x + z)) := by
      funext z
      rw [mul_add, Real.exp_add, mul_comm]
    rw [hfn, integral_const_mul,
      Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt (integral_exp_pos hf a Q x)),
      Real.log_exp, mul_add, ← mul_assoc, inv_mul_cancel₀ ha0, one_mul, add_comm]

theorem logStep_mono (ha : 0 ≤ a) (Q : Mat k) (hf : LipW R f) (hg : LipW R g)
    (h : ∀ x, f x ≤ g x) (x : Vec k) : logStep a Q f x ≤ logStep a Q g x := by
  unfold logStep
  split_ifs with ha0
  · exact integral_mono (hf.integrable Q x) (hg.integrable Q x) fun z => h (x + z)
  · refine mul_le_mul_of_nonneg_left
      (Real.log_le_log (integral_exp_pos hf a Q x) ?_) (inv_nonneg.mpr ha)
    exact integral_mono (hf.integrable_exp a Q x) (hg.integrable_exp a Q x) fun z =>
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h (x + z)) ha)

theorem logStep_lt (ha : 0 ≤ a) (Q : Mat k) (hf : LipW R f) (hg : LipW R g)
    (h : ∀ x, f x < g x) (x : Vec k) : logStep a Q f x < logStep a Q g x := by
  haveI := isProbabilityMeasure_gauss Q
  unfold logStep
  split_ifs with ha0
  · apply sub_pos.mp
    rw [← integral_sub (hg.integrable Q x) (hf.integrable Q x)]
    exact integral_pos_of_pos (fun z => sub_pos.mpr (h (x + z)))
      ((hg.integrable Q x).sub (hf.integrable Q x))
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    refine mul_lt_mul_of_pos_left
      (Real.log_lt_log (integral_exp_pos hf a Q x) ?_) (inv_pos.mpr ha_pos)
    apply sub_pos.mp
    rw [← integral_sub (hg.integrable_exp a Q x) (hf.integrable_exp a Q x)]
    exact integral_pos_of_pos
      (fun z => sub_pos.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (h (x + z)) ha_pos)))
      ((hg.integrable_exp a Q x).sub (hf.integrable_exp a Q x))

/-- Hölder's inequality. -/
theorem logStep_midpoint (ha : 0 ≤ a) (Q : Mat k) (hf : LipW R f) (hg : LipW R g) (x : Vec k) :
    logStep a Q (fun x => (f x + g x) / 2) x ≤ (logStep a Q f x + logStep a Q g x) / 2 := by
  haveI := isProbabilityMeasure_gauss Q
  have hf_mid : LipW R (fun y => (f y + g y) / 2) := hf.midpoint hg
  unfold logStep
  split_ifs with ha0
  · simp only [div_eq_mul_inv]
    rw [integral_mul_const, integral_add (hf.integrable Q x) (hg.integrable Q x)]
  · set Iu := ∫ z, Real.exp (a * f (x + z)) ∂gauss Q
    set Iv := ∫ z, Real.exp (a * g (x + z)) ∂gauss Q
    set Im := ∫ z, Real.exp (a * ((f (x + z) + g (x + z)) / 2)) ∂gauss Q
    have hIu : 0 < Iu := integral_exp_pos hf a Q x
    have hIv : 0 < Iv := integral_exp_pos hg a Q x
    have hIm : 0 < Im := integral_exp_pos hf_mid a Q x
    set c := Real.sqrt (Iv / Iu)
    have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hIv hIu)
    have hc2 : c ^ 2 = Iv / Iu := Real.sq_sqrt (le_of_lt (div_pos hIv hIu))
    have hc2_mul : c ^ 2 * Iu = Iv := by rw [hc2, div_mul_cancel₀ _ (ne_of_gt hIu)]
    have hpq : ∀ z : Vec k, Real.exp (a * ((f (x + z) + g (x + z)) / 2)) ≤
        (c / 2) * Real.exp (a * f (x + z)) + (2 * c)⁻¹ * Real.exp (a * g (x + z)) := by
      intro z
      set p := Real.exp (a * f (x + z) / 2)
      set q := Real.exp (a * g (x + z) / 2)
      have hpm : p * q = Real.exp (a * ((f (x + z) + g (x + z)) / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hp2 : p * p = Real.exp (a * f (x + z)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hq2 : q * q = Real.exp (a * g (x + z)) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2c : (0 : ℝ) < 2 * c := by linarith
      have hmul : 2 * c * (p * q) ≤ 2 * c * ((c / 2) * (p * p) + (2 * c)⁻¹ * (q * q)) := by
        have h1 : 2 * c * ((c / 2) * (p * p)) = c ^ 2 * (p * p) := by ring
        have h2 : 2 * c * ((2 * c)⁻¹ * (q * q)) = q * q := by
          rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt h2c), one_mul]
        rw [mul_add, h1, h2]
        nlinarith [sq_nonneg (c * p - q)]
      rw [← hpm, ← hp2, ← hq2]
      exact le_of_mul_le_mul_left hmul h2c
    have hint_rhs : Integrable (fun z : Vec k => (c / 2) * Real.exp (a * f (x + z)) +
        (2 * c)⁻¹ * Real.exp (a * g (x + z))) (gauss Q) :=
      ((hf.integrable_exp a Q x).const_mul _).add ((hg.integrable_exp a Q x).const_mul _)
    have hIm_le : Im ≤ (c / 2) * Iu + (2 * c)⁻¹ * Iv := by
      calc Im ≤ ∫ z, ((c / 2) * Real.exp (a * f (x + z)) +
            (2 * c)⁻¹ * Real.exp (a * g (x + z))) ∂gauss Q :=
            integral_mono (hf_mid.integrable_exp a Q x) hint_rhs hpq
        _ = (c / 2) * Iu + (2 * c)⁻¹ * Iv := by
            rw [integral_add ((hf.integrable_exp a Q x).const_mul _)
              ((hg.integrable_exp a Q x).const_mul _),
              integral_const_mul, integral_const_mul]
    have hrhs_eq : (c / 2) * Iu + (2 * c)⁻¹ * Iv = c * Iu := by
      have h2c : (2 * c : ℝ) ≠ 0 := by positivity
      apply mul_left_cancel₀ h2c
      have h1 : 2 * c * ((c / 2) * Iu) = c ^ 2 * Iu := by ring
      have h2 : 2 * c * ((2 * c)⁻¹ * Iv) = Iv := by
        rw [← mul_assoc, mul_inv_cancel₀ h2c, one_mul]
      have h3 : 2 * c * (c * Iu) = 2 * (c ^ 2 * Iu) := by ring
      rw [mul_add, h1, h2, h3, hc2_mul]
      ring
    have hsq : Im * Im ≤ Iu * Iv := by
      have h1 : Im ≤ c * Iu := hrhs_eq ▸ hIm_le
      have h2 : Im * Im ≤ (c * Iu) * (c * Iu) := by nlinarith
      have h3 : (c * Iu) * (c * Iu) = Iu * Iv := by
        calc (c * Iu) * (c * Iu) = Iu * (c ^ 2 * Iu) := by ring
          _ = Iu * Iv := by rw [hc2_mul]
      linarith
    have hlog : Real.log (Im * Im) ≤ Real.log (Iu * Iv) :=
      Real.log_le_log (mul_pos hIm hIm) hsq
    rw [Real.log_mul (ne_of_gt hIm) (ne_of_gt hIm),
      Real.log_mul (ne_of_gt hIu) (ne_of_gt hIv)] at hlog
    have hlog2 : Real.log Im ≤ (Real.log Iu + Real.log Iv) / 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hlog2 (inv_nonneg.mpr ha)
    linarith [show a⁻¹ * ((Real.log Iu + Real.log Iv) / 2) =
      (a⁻¹ * Real.log Iu + a⁻¹ * Real.log Iv) / 2 by ring]

private lemma integrable_id_gauss (Q : Mat k) :
    Integrable (fun z : Vec k => z) (gauss Q) := by
  refine (integrable_exp_norm 1 Q).mono' continuous_id.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  simp only [one_mul]
  linarith [Real.add_one_le_exp ‖z‖]

private lemma integral_id_gauss (Q : Mat k) : ∫ z, z ∂gauss Q = 0 := by
  first
  | (simp only [gauss, integral_id_multivariateGaussian]; done)
  | (rw [gauss]; exact integral_id_multivariateGaussian)
  | (rw [gauss]; exact integral_id_multivariateGaussian _ _)

private def innerCLM (s : Vec k) : Vec k →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun z => inner ℝ s z
      map_add' := fun u v => inner_add_right s u v
      map_smul' := fun r u => by simp [inner_smul_right] }
    ‖s‖
    (fun z => norm_inner_le_norm s z)

private lemma integrable_inner_gauss (Q : Mat k) (s : Vec k) :
    Integrable (fun z : Vec k => inner ℝ s z) (gauss Q) :=
  (innerCLM s).integrable_comp (integrable_id_gauss Q)

private lemma integral_inner_gauss (Q : Mat k) (s : Vec k) :
    ∫ z, inner ℝ s z ∂gauss Q = 0 := by
  have h : ∫ z, innerCLM s z ∂gauss Q = innerCLM s (∫ z, z ∂gauss Q) :=
    (innerCLM s).integral_comp_comm (integrable_id_gauss Q)
  rw [integral_id_gauss, map_zero] at h
  exact h

/-- Jensen's inequality for an affine minorant. -/
theorem logStep_ge (ha : 0 ≤ a) (Q : Mat k) (hf : LipW R f) (c : ℝ) (s : Vec k)
    (h : ∀ x, c + inner ℝ s x ≤ f x) (x : Vec k) : c + inner ℝ s x ≤ logStep a Q f x := by
  haveI := isProbabilityMeasure_gauss Q
  unfold logStep
  split_ifs with ha0
  · calc c + inner ℝ s x
        = (c + inner ℝ s x) + 0 := (add_zero _).symm
      _ = (∫ _ : Vec k, (c + inner ℝ s x) ∂gauss Q) + ∫ z, inner ℝ s z ∂gauss Q := by
          rw [integral_inner_gauss]; simp
      _ = ∫ z, (c + inner ℝ s x + inner ℝ s z) ∂gauss Q :=
          (integral_add (integrable_const _) (integrable_inner_gauss Q s)).symm
      _ ≤ ∫ z, f (x + z) ∂gauss Q :=
          integral_mono ((integrable_const _).add (integrable_inner_gauss Q s))
            (hf.integrable Q x) fun z => by
              rw [add_assoc, ← inner_add_right]
              exact h (x + z)
  · set B := a * (c + inner ℝ s x)
    have hint_lin : Integrable (fun z : Vec k => Real.exp B * (1 + a * inner ℝ s z)) (gauss Q) :=
      ((integrable_const (1 : ℝ)).add ((integrable_inner_gauss Q s).const_mul a)).const_mul _
    have hI_ge : Real.exp B ≤ ∫ z, Real.exp (a * f (x + z)) ∂gauss Q := by
      calc Real.exp B
          = Real.exp B * ((1 : ℝ) + a * 0) := by ring
        _ = Real.exp B * ((∫ _ : Vec k, (1 : ℝ) ∂gauss Q) + a * ∫ z, inner ℝ s z ∂gauss Q) := by
            rw [integral_inner_gauss]; simp
        _ = ∫ z, Real.exp B * (1 + a * inner ℝ s z) ∂gauss Q := by
            rw [← integral_const_mul,
              ← integral_add (integrable_const (1 : ℝ)) ((integrable_inner_gauss Q s).const_mul a),
              ← integral_const_mul]
        _ ≤ ∫ z, Real.exp (a * f (x + z)) ∂gauss Q :=
            integral_mono hint_lin (hf.integrable_exp a Q x) fun z => by
              calc Real.exp B * (1 + a * inner ℝ s z)
                  ≤ Real.exp B * Real.exp (a * inner ℝ s z) :=
                    mul_le_mul_of_nonneg_left
                      (by linarith [Real.add_one_le_exp (a * inner ℝ s z)])
                      (le_of_lt (Real.exp_pos _))
                _ = Real.exp (a * (c + inner ℝ s (x + z))) := by
                    rw [← Real.exp_add]
                    congr 1
                    rw [inner_add_right]
                    dsimp only [B]
                    ring
                _ ≤ Real.exp (a * f (x + z)) :=
                    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h (x + z)) ha)
    have hlog : B ≤ Real.log (∫ z, Real.exp (a * f (x + z)) ∂gauss Q) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos B) hI_ge
    have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr ha)
    dsimp only [B] at hmul
    rw [← mul_assoc, inv_mul_cancel₀ ha0, one_mul] at hmul
    exact hmul

private lemma gauss_zero : gauss (0 : Mat k) = Measure.dirac (0 : Vec k) := by
  have h := map_affine_stdG (fun (_ _ : Fin k) => (0 : ℝ)) (0 : Mat k) (by simp)
  have hfn : (fun y : Fin k → ℝ => WithLp.toLp 2 (affine (fun (_ _ : Fin k) => (0 : ℝ)) 0 y)) =
      fun _ => (0 : Vec k) := by
    funext y
    have h0 : affine (fun (_ _ : Fin k) => (0 : ℝ)) 0 y = 0 := by
      funext i
      simp [affine]
    rw [h0]
    simp
  rw [gauss, ← h, hfn, Measure.map_const, measure_univ, one_smul]

/-- A zero increment changes nothing. -/
theorem logStep_zero (f : Vec k → ℝ) (x : Vec k) : logStep a 0 f x = f x := by
  unfold logStep
  rw [gauss_zero]
  split_ifs with ha0
  · simp only [integral_dirac, add_zero]
  · simp only [integral_dirac, add_zero, Real.log_exp]
    rw [← mul_assoc, inv_mul_cancel₀ ha0, one_mul]

theorem tiltStep_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Vec k → ℝ) (G : Vec k → E) (x : Vec k) : tiltStep a 0 f G x = G x := by
  unfold tiltStep
  rw [gauss_zero]
  simp only [integral_dirac, add_zero, smul_smul, inv_mul_cancel₀ (ne_of_gt (Real.exp_pos _)),
    one_smul]

end SpinGlass
