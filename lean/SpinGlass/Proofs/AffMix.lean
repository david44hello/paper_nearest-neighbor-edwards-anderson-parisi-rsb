-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.AffDefs

/-! The logarithm of a mixture `∫ exp (y g_s - y² D_ss / 2) dμ(s)` for a Gaussian field `g`
and a fixed probability `μ` on a countable set. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass.Aff
variable {S Ω : Type} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
  [Nonempty S] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω → S → ℝ}
  {D : S → S → ℝ} {V : ℝ} (μ : Measure S) [IsProbabilityMeasure μ]

/-- Exponential moments of two values of the field. -/
theorem exp_pair (hg : GaussField P g D) (a b : ℝ) (s t : S) :
    Integrable (fun ω => Real.exp (a * g ω s + b * g ω t)) P ∧
      ∫ ω, Real.exp (a * g ω s + b * g ω t) ∂P =
        Real.exp ((a ^ 2 * D s s + 2 * a * b * D s t + b ^ 2 * D t t) / 2) := by
  classical
  obtain ⟨hv, hm, hl⟩ : 0 ≤ a ^ 2 * D s s + 2 * a * b * D s t + b ^ 2 * D t t ∧
      Measurable (fun ω => a * g ω s + b * g ω t) ∧ P.map (fun ω => a * g ω s + b * g ω t) =
        gaussianReal 0 (a ^ 2 * D s s + 2 * a * b * D s t + b ^ 2 * D t t).toNNReal := by
    refine ⟨?_, ((hg.meas s).const_mul a).add ((hg.meas t).const_mul b), ?_⟩
    · by_cases hst : s = t
      · subst hst
        have h := hg.psd {s} fun _ => a + b
        simp only [Finset.sum_singleton] at h
        linarith
      · have h := hg.psd {s, t} fun r => if r = s then a else b
        simp only [Finset.sum_pair hst, if_true, if_neg (Ne.symm hst)] at h
        rw [hg.symm t s] at h
        linarith
    · by_cases hst : s = t
      · subst hst
        have h := hg.law {s} fun _ => a + b
        simp only [Finset.sum_singleton] at h
        rw [show (a + b) * (a + b) * D s s = a ^ 2 * D s s + 2 * a * b * D s s + b ^ 2 * D s s by
          ring] at h
        rw [← h]
        congr 1
        funext ω
        ring
      · have h := hg.law {s, t} fun r => if r = s then a else b
        simp only [Finset.sum_pair hst, if_true, if_neg (Ne.symm hst)] at h
        rw [hg.symm t s, show a * a * D s s + a * b * D s t + (b * a * D s t + b * b * D t t) =
          a ^ 2 * D s s + 2 * a * b * D s t + b ^ 2 * D t t by ring] at h
        exact h
  have h1 := mgf_gaussianReal ⟨hm.aemeasurable, hl⟩ 1
  rw [Real.coe_toNNReal _ hv] at h1
  simp only [mgf, one_mul, zero_mul, zero_add, one_pow, mul_one] at h1
  refine ⟨?_, h1⟩
  by_contra h
  rw [integral_undef h] at h1
  exact (Real.exp_pos _).ne h1

private lemma exp_single (hg : GaussField P g D) (a : ℝ) (s : S) :
    Integrable (fun ω => Real.exp (a * g ω s)) P ∧
      ∫ ω, Real.exp (a * g ω s) ∂P = Real.exp (a ^ 2 * D s s / 2) := by
  simpa using exp_pair hg a 0 s s

private lemma mean_zero (hg : GaussField P g D) (s : S) : ∫ ω, g ω s ∂P = 0 := by
  have h := hg.law {s} fun _ => 1
  simp only [Finset.sum_singleton, one_mul] at h
  have h1 : HasLaw (fun ω => g ω s) (gaussianReal 0 (D s s).toNNReal) P :=
    ⟨(hg.meas s).aemeasurable, h⟩
  rw [h1.integral_eq]
  exact integral_id_gaussianReal

private lemma meas_prod {f : Ω × S → ℝ} (hf : ∀ s, Measurable fun ω => f (ω, s)) :
    Measurable f := measurable_from_prod_countable_left hf

/-- The exponentials are integrable on the product. -/
private lemma exp_prod (hg : GaussField P g D) (hD : ∀ s t, |D s t| ≤ V) (p : ℝ) :
    Integrable (fun z : Ω × S => Real.exp (p * g z.1 z.2)) (P.prod μ) := by
  have hm : Measurable fun z : Ω × S => Real.exp (p * g z.1 z.2) :=
    meas_prod fun s => ((hg.meas s).const_mul p).exp
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun s => (exp_single hg p s).1, ?_⟩
  simp only [Real.norm_eq_abs, Real.abs_exp, (exp_single hg p _).2]
  refine (integrable_const (Real.exp (p ^ 2 * V / 2))).mono'
    (measurable_of_countable _).aestronglyMeasurable (Filter.Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp]
  have h := (abs_le.mp (hD s s)).2
  have h1 := mul_le_mul_of_nonneg_left h (sq_nonneg p)
  exact Real.exp_le_exp.mpr (by linarith)

private lemma weight_prod (hg : GaussField P g D) (hD : ∀ s t, |D s t| ≤ V) (p y : ℝ) :
    Integrable (fun z : Ω × S => Real.exp (-(y ^ 2 * D z.2 z.2 / 2)) *
      Real.exp (p * g z.1 z.2)) (P.prod μ) := by
  refine (exp_prod μ hg hD p).bdd_mul (c := Real.exp (y ^ 2 * V / 2))
    ((measurable_of_countable fun s : S => Real.exp (-(y ^ 2 * D s s / 2))).comp
      measurable_snd).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp]
  have h := (abs_le.mp (hD z.2 z.2)).1
  have h1 := mul_le_mul_of_nonneg_left h (sq_nonneg y)
  exact Real.exp_le_exp.mpr (by linarith)

private lemma wick_exp (y : ℝ) (ω : Ω) (s : S) : Real.exp (wick D y (g ω) s) =
    Real.exp (-(y ^ 2 * D s s / 2)) * Real.exp (y * g ω s) := by
  rw [wick, ← Real.exp_add]
  congr 1
  ring

/-- Almost surely the weights are summable, also with one more factor. -/
theorem mix_integrable (hg : GaussField P g D) (hD : ∀ s t, |D s t| ≤ V) (y a : ℝ) :
    ∀ᵐ ω ∂P, Integrable (fun s => Real.exp (wick D y (g ω) s)) μ ∧
      Integrable (fun s => Real.exp (a * |g ω s|) * Real.exp (wick D y (g ω) s)) μ ∧
      0 < ∫ s, Real.exp (wick D y (g ω) s) ∂μ := by
  filter_upwards [(weight_prod μ hg hD y y).prod_right_ae,
    (weight_prod μ hg hD (y + a) y).prod_right_ae,
    (weight_prod μ hg hD (y - a) y).prod_right_ae] with ω h1 h2 h3
  have h0 : Integrable (fun s => Real.exp (wick D y (g ω) s)) μ := by
    simpa only [wick_exp] using h1
  refine ⟨h0, ?_, integral_exp_pos h0⟩
  refine (h2.add h3).mono' (measurable_of_countable _).aestronglyMeasurable
    (Filter.Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (by positivity), wick_exp, mul_left_comm]
  simp only [Pi.add_apply]
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [← Real.exp_add]
  rcases abs_cases (g ω s) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · rw [show a * g ω s + y * g ω s = (y + a) * g ω s by ring]
    linarith [Real.exp_pos ((y - a) * g ω s)]
  · rw [show a * -g ω s + y * g ω s = (y - a) * g ω s by ring]
    linarith [Real.exp_pos ((y + a) * g ω s)]

/-- The mean of the logarithm lies between `-y² V / 2` and `0`. -/
theorem mix_log (hg : GaussField P g D) (hD : ∀ s t, |D s t| ≤ V) (y : ℝ) :
    Integrable (fun ω => logMean μ (wick D y (g ω))) P ∧
      ∫ ω, logMean μ (wick D y (g ω)) ∂P ≤ 0 ∧
      -(y ^ 2 * V / 2) ≤ ∫ ω, logMean μ (wick D y (g ω)) ∂P := by
  set Z : Ω → ℝ := fun ω => ∫ s, Real.exp (wick D y (g ω) s) ∂μ
  set I : Ω → ℝ := fun ω => ∫ s, wick D y (g ω) s ∂μ
  have hE : Integrable (fun z : Ω × S => Real.exp (wick D y (g z.1) z.2)) (P.prod μ) := by
    simpa only [wick_exp] using weight_prod μ hg hD y y
  have hgi : Integrable (fun z : Ω × S => g z.1 z.2) (P.prod μ) := by
    refine ((exp_prod μ hg hD 1).add (exp_prod μ hg hD (-1))).mono'
      (meas_prod fun s => hg.meas s).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    have e1 := Real.add_one_le_exp (1 * g z.1 z.2)
    have e2 := Real.add_one_le_exp (-1 * g z.1 z.2)
    have e3 := Real.exp_pos (1 * g z.1 z.2)
    have e4 := Real.exp_pos (-1 * g z.1 z.2)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rcases abs_cases (g z.1 z.2) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  have hDi : Integrable (fun s => y ^ 2 * D s s / 2) μ := by
    refine (integrable_const (y ^ 2 * V / 2)).mono' (measurable_of_countable _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun s => ?_)
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (sq_nonneg y), abs_two]
    have := mul_le_mul_of_nonneg_left (hD s s) (sq_nonneg y)
    linarith
  have hW : Integrable (fun z : Ω × S => wick D y (g z.1) z.2) (P.prod μ) :=
    (hgi.const_mul y).sub (hDi.comp_snd P)
  have hZi : Integrable Z P := hE.integral_prod_left
  have hIi : Integrable I P := hW.integral_prod_left
  have hZ1 : ∫ ω, Z ω ∂P = 1 := by
    simp only [Z]
    rw [integral_integral_swap hE]
    have h : ∀ s, ∫ ω, Real.exp (wick D y (g ω) s) ∂P = 1 := fun s => by
      simp only [wick_exp]
      rw [integral_const_mul, (exp_single hg y s).2, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    simp only [h]
    simp
  have hI1 : -(y ^ 2 * V / 2) ≤ ∫ ω, I ω ∂P := by
    simp only [I]
    rw [integral_integral_swap hW]
    have h : ∀ s, ∫ ω, wick D y (g ω) s ∂P = -(y ^ 2 * D s s / 2) := fun s => by
      have hi : Integrable (fun ω => g ω s) P := by
        have h := hg.law {s} fun _ => 1
        simp only [Finset.sum_singleton, one_mul] at h
        have h2 : Integrable (fun x : ℝ => x) (P.map fun ω => g ω s) := by
          rw [h]; exact IsGaussian.integrable_id
        exact (integrable_map_measure (by fun_prop) (hg.meas s).aemeasurable).mp h2
      simp only [wick]
      rw [integral_sub (hi.const_mul y) (integrable_const _), integral_const_mul, mean_zero hg s]
      simp
    simp only [h]
    have h2 : ∫ _s : S, -(y ^ 2 * V / 2) ∂μ = -(y ^ 2 * V / 2) := by simp
    rw [← h2]
    refine integral_mono (integrable_const _) hDi.neg fun s => ?_
    have := mul_le_mul_of_nonneg_left (abs_le.mp (hD s s)).2 (sq_nonneg y)
    simp only [Pi.neg_apply]
    linarith
  have hae : ∀ᵐ ω ∂P, I ω ≤ Real.log (Z ω) ∧ Real.log (Z ω) ≤ Z ω - 1 := by
    filter_upwards [hE.prod_right_ae, hW.prod_right_ae] with ω h1 h2
    have hp : 0 < Z ω := integral_exp_pos h1
    refine ⟨?_, Real.log_le_sub_one_of_pos hp⟩
    rw [Real.le_log_iff_exp_le hp]
    have h3 : 1 ≤ ∫ s, Real.exp (wick D y (g ω) s) * Real.exp (-I ω) ∂μ := by
      have e : ∫ s, (1 + (wick D y (g ω) s - I ω)) ∂μ = 1 := by
        have e1 : Integrable (fun s => wick D y (g ω) s - I ω) μ := h2.sub (integrable_const _)
        rw [integral_add (integrable_const _) e1, integral_sub h2 (integrable_const _)]
        simp [I]
      rw [← e]
      refine integral_mono ((integrable_const _).add (h2.sub (integrable_const _)))
        (h1.mul_const _) fun s => ?_
      simp only
      rw [← Real.exp_add]
      have := Real.add_one_le_exp (wick D y (g ω) s + -I ω)
      linarith
    rwa [integral_mul_const, Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos _)] at h3
  have hL : Integrable (fun ω => Real.log (Z ω)) P := by
    refine (hIi.abs.add hZi.abs).mono'
      (Real.measurable_log.comp_aemeasurable hZi.aemeasurable).aestronglyMeasurable ?_
    filter_upwards [hae] with ω h
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (I ω), abs_nonneg (Z ω), h.1]
    · linarith [abs_nonneg (I ω), le_abs_self (Z ω), h.2]
  refine ⟨hL, ?_, hI1.trans (integral_mono_ae hIi hL (hae.mono fun ω h => h.1))⟩
  have h2 : ∫ ω, (Z ω - 1) ∂P = 0 := by
    rw [integral_sub hZi (integrable_const _), hZ1]
    simp
  have h3 : Integrable (fun ω => Z ω - 1) P := hZi.sub (integrable_const _)
  exact (integral_mono_ae hL h3 (hae.mono fun ω h => h.2)).trans h2.le

end SpinGlass.Aff
