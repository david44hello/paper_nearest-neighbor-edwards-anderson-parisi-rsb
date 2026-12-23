-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.GapVal

/-! The second moment beyond the last level. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass.Gap

private theorem from_lip {f : ℝ → ℝ} (hf : Lip1 f) {l : Levels} (h0 : ∀ e ∈ l, 0 ≤ e.1) (p : ℝ) :
    Lip1 (valFrom f p l) := by
  induction l generalizing p with
  | nil => exact hf
  | cons e l ih =>
    exact hopf_lip (h0 e (by simp)) _ (ih (fun e' he => h0 e' (by simp [he])) _)

theorem carry_bounded {f : ℝ → ℝ} (hf : Lip1 f) {l : Levels} (h0 : ∀ e ∈ l, 0 ≤ e.1) (p : ℝ)
    {g : ℝ → ℝ} (hg : Continuous g) {C : ℝ} (hb : ∀ x, |g x| ≤ C) :
    Continuous (carry f p l g) ∧ ∀ x, |carry f p l g x| ≤ C := by
  induction l generalizing p with
  | nil => exact ⟨hg, hb⟩
  | cons e l ih =>
    have h1 : ∀ e' ∈ l, 0 ≤ e'.1 := fun e' he => h0 e' (by simp [he])
    exact tilt_bounded _ _ (from_lip hf h1 _) (ih h1 _).1 (ih h1 _).2

theorem carry_mono {f : ℝ → ℝ} (hf : Lip1 f) {l : Levels} (h0 : ∀ e ∈ l, 0 ≤ e.1) (p : ℝ)
    {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h) {C : ℝ} (hb : ∀ x, |g x| ≤ C)
    (hd : ∀ x, |h x| ≤ C) (hgh : ∀ x, g x ≤ h x) (x : ℝ) :
    carry f p l g x ≤ carry f p l h x := by
  induction l generalizing p x with
  | nil => exact hgh x
  | cons e l ih =>
    have h1 : ∀ e' ∈ l, 0 ≤ e'.1 := fun e' he => h0 e' (by simp [he])
    have h2 := carry_bounded hf h1 e.2 hg hb
    have h3 := carry_bounded hf h1 e.2 hh hd
    exact tilt_mono _ _ (from_lip hf h1 _) h2.1 h2.2 h3.1 h3.2 (fun y => ih h1 _ y) x

/-- `carry` of `i - j g`. -/
theorem carry_affine {f : ℝ → ℝ} (hf : Lip1 f) {l : Levels} (h0 : ∀ e ∈ l, 0 ≤ e.1) (p : ℝ)
    {g : ℝ → ℝ} (hg : Continuous g) {C : ℝ} (hb : ∀ x, |g x| ≤ C) (i j x : ℝ) :
    carry f p l (fun y => i - j * g y) x = i - j * carry f p l g x := by
  induction l generalizing p x with
  | nil => rfl
  | cons e l ih =>
    have h1 : ∀ e' ∈ l, 0 ≤ e'.1 := fun e' he => h0 e' (by simp [he])
    have h2 := carry_bounded hf h1 e.2 hg hb
    simp only [carry]
    have h3 : carry f e.2 l (fun y => i - j * g y) =
        fun y => i * (fun _ => (1 : ℝ)) y + (-j) * carry f e.2 l g y := funext fun y => by
      rw [ih h1 _ y]; ring
    rw [h3, tilt_linear _ _ (from_lip hf h1 _) continuous_const (C := 1) (by simp) h2.1 h2.2,
      tilt_const _ _ (from_lip hf h1 _)]
    ring

theorem tanh_sq_bounded : Continuous (fun y => Real.tanh y ^ 2) ∧ ∀ y, |Real.tanh y ^ 2| ≤ 1 := by
  constructor
  · have h : Real.tanh = fun y => Real.sinh y / Real.cosh y := funext Real.tanh_eq_sinh_div_cosh
    rw [h]
    exact (Real.continuous_sinh.div Real.continuous_cosh fun y => (Real.cosh_pos y).ne').pow 2
  · intro y
    rw [abs_pow, sq_le_one_iff₀ (abs_nonneg _)]
    exact (Real.abs_tanh_lt_one y).le

theorem gam_beyond {a p : ℝ} {l : Levels} (hl : Ok a p l) {V : ℝ} (hV : top p l ≤ V) (x : ℝ) :
    gam p l V x = carry lcosh p l (tilt 1 (V - top p l) lcosh fun y => Real.tanh y ^ 2) x := by
  induction l generalizing a p x with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨m, q⟩ := e
    have h1 : q ≤ V := hl.2.2.2.top_le.trans hV
    rw [gam_cons hl h1]
    simp only [carry, top]
    rw [val_eq, show gam q l V = carry lcosh q l (tilt 1 (V - top q l) lcosh fun y =>
      Real.tanh y ^ 2) from funext fun y => ih hl.2.2.2 hV y]

/-- `1 - tanh²` after a step of variance `w` with exponent one. -/
theorem sech_step {w : ℝ} (hw : 0 ≤ w) (x : ℝ) :
    1 - tilt 1 w lcosh (fun y => Real.tanh y ^ 2) x = Real.exp (-(w / 2)) * (Real.cosh x)⁻¹ *
      ∫ z, (Real.cosh (x + z))⁻¹ ∂gaussianReal 0 w.toNNReal := by
  have hc : ∀ y, Real.cosh y ≠ 0 := fun y => (Real.cosh_pos y).ne'
  have hexp : ∀ y, Real.exp (1 * lcosh y) = 2 * Real.cosh y := fun y => by
    rw [one_mul, lcosh, Real.exp_log (by have := Real.cosh_pos y; positivity)]
  have h2 := tilt_linear 1 w lcosh_lip (g := fun _ => 1) continuous_const (C := 1) (by simp)
    tanh_sq_bounded.1 tanh_sq_bounded.2 1 (-1) x
  rw [tilt_const 1 w lcosh_lip] at h2
  have h3 : (fun y => 1 * (1 : ℝ) + -1 * Real.tanh y ^ 2) = fun y => (Real.cosh y)⁻¹ ^ 2 := by
    funext y
    rw [Real.tanh_eq_sinh_div_cosh]
    have := hc y
    field_simp
    linarith [Real.cosh_sq y]
  rw [h3] at h2
  have h4 : 1 - tilt 1 w lcosh (fun y => Real.tanh y ^ 2) x =
      tilt 1 w lcosh (fun y => (Real.cosh y)⁻¹ ^ 2) x := by rw [h2]; ring
  rw [h4, tilt]
  have h5 : ∫ z, Real.exp (1 * lcosh (x + z)) ∂gaussianReal 0 w.toNNReal =
      2 * Real.cosh x * Real.exp (w / 2) := by
    rw [← exp_hopf one_ne_zero w lcosh_lip x, hopf_one_lcosh hw, one_mul, Real.exp_add,
      ← hexp x, one_mul]
  have h6 : ∀ z, Real.exp (1 * lcosh (x + z)) * (Real.cosh (x + z))⁻¹ ^ 2 =
      2 * (Real.cosh (x + z))⁻¹ := fun z => by
    rw [hexp]; have := hc (x + z); field_simp
  rw [h5]
  simp only [h6]
  rw [integral_const_mul, Real.exp_neg]
  have h7 := hc x
  have h8 := (Real.exp_pos (w / 2)).ne'
  field_simp

private theorem sech_integrable (w x : ℝ) :
    Integrable (fun z => (Real.cosh (x + z))⁻¹) (gaussianReal 0 w.toNNReal) := by
  refine Integrable.of_bound ((Real.continuous_cosh.comp (continuous_const.add
    continuous_id)).inv₀ fun z => (Real.cosh_pos _).ne').aestronglyMeasurable 1
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.cosh_pos _))]
  exact inv_le_one_of_one_le₀ (Real.one_le_cosh _)

/-- `1 - gam` beyond the last level. -/
private theorem one_sub_gam {l : Levels} (hl : Ok 0 0 l) {V : ℝ} (hV : top 0 l ≤ V) :
    1 - gam 0 l V 0 = carry lcosh 0 l
      (fun y => 1 - 1 * tilt 1 (V - top 0 l) lcosh (fun y => Real.tanh y ^ 2) y) 0 := by
  have ht := tilt_bounded 1 (V - top 0 l) lcosh_lip tanh_sq_bounded.1 tanh_sq_bounded.2
  rw [carry_affine lcosh_lip (hl.nonneg le_rfl) 0 ht.1 ht.2, gam_beyond hl hV]
  ring

theorem gam_tail_ge {l : Levels} (hl : Ok 0 0 l) {V : ℝ} (hV : top 0 l ≤ V) :
    1 - Real.exp (-((V - top 0 l) / 2)) ≤ gam 0 l V 0 := by
  have hw : 0 ≤ V - top 0 l := sub_nonneg.mpr hV
  have hnn := hl.nonneg le_rfl
  have ht := tilt_bounded 1 (V - top 0 l) lcosh_lip tanh_sq_bounded.1 tanh_sq_bounded.2
  set E := Real.exp (-((V - top 0 l) / 2))
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h1 := one_sub_gam hl hV
  have h2 := carry_mono lcosh_lip hnn 0 (C := 2)
    (g := fun y => 1 - 1 * tilt 1 (V - top 0 l) lcosh (fun y => Real.tanh y ^ 2) y)
    (h := fun y => E - 0 * (0 : ℝ))
    (continuous_const.sub (continuous_const.mul ht.1)) (by fun_prop) (fun y => by
      have := abs_le.mp (ht.2 y)
      rw [abs_le]; constructor <;> linarith) (fun y => by
      rw [abs_le]; constructor <;> linarith) (fun y => ?_) 0
  · rw [carry_affine lcosh_lip hnn 0 (g := fun _ => (0 : ℝ)) continuous_const (C := 0) (by simp),
      ← h1] at h2
    linarith
  · rw [one_mul, sech_step hw, zero_mul, sub_zero]
    have h3 : (Real.cosh y)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh _)
    have h4 : 0 ≤ (Real.cosh y)⁻¹ := (inv_pos.mpr (Real.cosh_pos _)).le
    have h5 : ∫ z, (Real.cosh (y + z))⁻¹ ∂gaussianReal 0 (V - top 0 l).toNNReal ≤ 1 := by
      have := integral_mono (sech_integrable (V - top 0 l) y) (integrable_const (1 : ℝ))
        fun z => inv_le_one_of_one_le₀ (Real.one_le_cosh _)
      simpa using this
    calc E * (Real.cosh y)⁻¹ * _ ≤ E * 1 * 1 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left h3 hE) h5 ?_ (by linarith)
          exact integral_nonneg fun z => (inv_pos.mpr (Real.cosh_pos _)).le
      _ = E := by ring

theorem gam_tail_le {w : ℝ} (hw : 0 ≤ w) : ∃ k : ℝ, 0 < k ∧ ∀ l : Levels, Ok 0 0 l →
    k * (1 - gam 0 l (top 0 l) 0) ≤ 1 - gam 0 l (top 0 l + w) 0 := by
  have hint : Integrable (fun z => Real.exp (-|z|)) (gaussianReal 0 w.toNNReal) := by
    refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith [abs_nonneg z])
  set I := ∫ z, Real.exp (-|z|) ∂gaussianReal 0 w.toNNReal with hI
  have hI0 : 0 < I := integral_exp_pos hint
  refine ⟨Real.exp (-(w / 2)) * I, by positivity, fun l hl => ?_⟩
  have hnn := hl.nonneg le_rfl
  have hkey : ∀ y, Real.exp (-(w / 2)) * I * (1 - Real.tanh y ^ 2) ≤
      1 - tilt 1 w lcosh (fun y => Real.tanh y ^ 2) y := fun y => by
    rw [sech_step hw]
    have hc := Real.cosh_pos y
    have h1 : 1 - Real.tanh y ^ 2 = (Real.cosh y)⁻¹ * (Real.cosh y)⁻¹ := by
      rw [Real.tanh_eq_sinh_div_cosh]
      field_simp
      linarith [Real.cosh_sq y]
    have h2 : (Real.cosh y)⁻¹ * I ≤ ∫ z, (Real.cosh (y + z))⁻¹ ∂gaussianReal 0 w.toNNReal := by
      rw [hI, ← integral_const_mul]
      refine integral_mono (hint.const_mul _) (sech_integrable w y) fun z => ?_
      simp only
      rw [Real.exp_neg, ← mul_inv]
      refine inv_anti₀ (Real.cosh_pos _) ?_
      have h3 : Real.exp z ≤ Real.exp |z| := Real.exp_le_exp.mpr (le_abs_self z)
      have h4 : Real.exp (-z) ≤ Real.exp |z| := Real.exp_le_exp.mpr (neg_le_abs z)
      rw [Real.cosh_eq, Real.cosh_eq, neg_add, Real.exp_add, Real.exp_add]
      have h5 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos y).le
      have h6 := mul_le_mul_of_nonneg_left h4 (Real.exp_pos (-y)).le
      linarith
    rw [h1]
    calc Real.exp (-(w / 2)) * I * ((Real.cosh y)⁻¹ * (Real.cosh y)⁻¹) =
        Real.exp (-(w / 2)) * (Real.cosh y)⁻¹ * ((Real.cosh y)⁻¹ * I) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  set k := Real.exp (-(w / 2)) * I
  have hk0 : 0 ≤ k := by positivity
  have h1 := one_sub_gam hl (le_refl (top 0 l))
  have h2 := one_sub_gam hl (V := top 0 l + w) (by linarith)
  rw [add_sub_cancel_left] at h2
  have hz : (fun y => 1 - 1 * tilt 1 (top 0 l - top 0 l) lcosh (fun y => Real.tanh y ^ 2) y) =
      fun y => 1 - 1 * Real.tanh y ^ 2 := funext fun y => by rw [sub_self, tilt_zero_var]
  rw [hz] at h1
  have ht := tilt_bounded 1 w lcosh_lip tanh_sq_bounded.1 tanh_sq_bounded.2
  have h3 := carry_mono lcosh_lip hnn 0 (C := max k 2) (g := fun y => k - k * Real.tanh y ^ 2)
    (h := fun y => 1 - 1 * tilt 1 w lcosh (fun y => Real.tanh y ^ 2) y)
    (continuous_const.sub (continuous_const.mul tanh_sq_bounded.1))
    (continuous_const.sub (continuous_const.mul ht.1)) (fun y => by
      have h4 := (abs_le.mp (tanh_sq_bounded.2 y)).2
      have h5 : 0 ≤ Real.tanh y ^ 2 := sq_nonneg _
      rw [abs_le]
      constructor <;> nlinarith [le_max_left k 2, le_max_right k 2]) (fun y => by
      have := abs_le.mp (ht.2 y)
      rw [abs_le]; constructor <;> linarith [le_max_right k 2]) (fun y => by
      have := hkey y
      linarith) 0
  rw [← h2, carry_affine lcosh_lip hnn 0 tanh_sq_bounded.1 tanh_sq_bounded.2] at h3
  rw [carry_affine lcosh_lip hnn 0 tanh_sq_bounded.1 tanh_sq_bounded.2] at h1
  rw [h1]
  linarith

end SpinGlass.Gap
