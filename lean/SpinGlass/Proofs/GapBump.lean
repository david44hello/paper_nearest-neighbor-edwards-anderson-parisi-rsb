-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.GapDefs

/-! Symmetric unimodal functions and measures. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
namespace SpinGlass.Gap

/-- A finite measure whose products with bumps have only bumps as convolutions. -/
def Uni (ρ : Measure ℝ) : Prop :=
  IsFiniteMeasure ρ ∧ ∀ φ w : ℝ → ℝ, Bump φ → Bump w → Bump fun z => ∫ x, φ (x + z) * w x ∂ρ

private lemma bump_abs_eq {φ : ℝ → ℝ} (h : Bump φ) (x : ℝ) :
    φ |x| = φ x := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, h.even]

private lemma bump_le_of_abs_le {φ : ℝ → ℝ} (h : Bump φ) {x y : ℝ}
    (hxy : |x| ≤ |y|) : φ y ≤ φ x := by
  calc
    φ y = φ |y| := (bump_abs_eq h y).symm
    _ ≤ φ |x| := h.anti (abs_nonneg x) (abs_nonneg y) hxy
    _ = φ x := bump_abs_eq h x

theorem Bump.le_zero {φ : ℝ → ℝ} (h : Bump φ) (x : ℝ) : φ x ≤ φ 0 := by
  exact bump_le_of_abs_le h (x := 0) (y := x) (by simpa using abs_nonneg x)

theorem Bump.mul {φ w : ℝ → ℝ} (h : Bump φ) (h' : Bump w) :
    Bump fun x => φ x * w x := by
  refine ⟨h.cont.mul h'.cont, ?_, ?_, ?_⟩
  · intro x
    rw [h.even, h'.even]
  · intro x hx y hy hxy
    exact mul_le_mul (h.anti hx hy hxy) (h'.anti hx hy hxy)
      (h'.nonneg y) (h.nonneg x)
  · intro x
    exact mul_nonneg (h.nonneg x) (h'.nonneg x)

private lemma bump_product_integrable {φ w : ℝ → ℝ} {μ : Measure ℝ}
    (h : Bump φ) (h' : Bump w) (hw : Integrable w μ) (z : ℝ) :
    Integrable (fun x => φ (x + z) * w x) μ := by
  refine (hw.const_mul (φ 0)).mono' ?_ ?_
  · exact ((h.cont.comp (continuous_id.add continuous_const)).mul
      h'.cont).aestronglyMeasurable
  · filter_upwards [] with x
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (h.nonneg (x + z)) (h'.nonneg x))]
    exact mul_le_mul_of_nonneg_right (h.le_zero (x + z)) (h'.nonneg x)

private lemma abs_le_of_sq_le_aux {a b : ℝ} (hab : a ^ 2 ≤ b ^ 2) :
    |a| ≤ |b| := by
  exact sq_le_sq.mp hab

private lemma bump_reflection_nonneg {φ w : ℝ → ℝ}
    (h : Bump φ) (h' : Bump w) {z z' : ℝ}
    (hz : 0 ≤ z) (hzz' : z ≤ z') (x : ℝ) :
    0 ≤ (φ (x + z) - φ (x + z')) *
      (w x - w (x + (z + z'))) := by
  have hs : 0 ≤ z + z' := by linarith
  by_cases hx : 0 ≤ 2 * x + z + z'
  · have hp : 0 ≤ (z' - z) * (2 * x + z + z') :=
      mul_nonneg (sub_nonneg.mpr hzz') hx
    have hp' : 0 ≤ (z + z') * (2 * x + z + z') :=
      mul_nonneg hs hx
    have ha : |x + z| ≤ |x + z'| :=
      abs_le_of_sq_le_aux (by nlinarith [hp])
    have hb : |x| ≤ |x + (z + z')| :=
      abs_le_of_sq_le_aux (by nlinarith [hp'])
    exact mul_nonneg
      (sub_nonneg.mpr (bump_le_of_abs_le h ha))
      (sub_nonneg.mpr (bump_le_of_abs_le h' hb))
  · have hx' : 2 * x + z + z' ≤ 0 := le_of_lt (lt_of_not_ge hx)
    have hp : (z' - z) * (2 * x + z + z') ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hzz') hx'
    have hp' : (z + z') * (2 * x + z + z') ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hs hx'
    have ha : |x + z'| ≤ |x + z| :=
      abs_le_of_sq_le_aux (by nlinarith [hp])
    have hb : |x + (z + z')| ≤ |x| :=
      abs_le_of_sq_le_aux (by nlinarith [hp'])
    exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (bump_le_of_abs_le h ha))
      (sub_nonpos.mpr (bump_le_of_abs_le h' hb))

private lemma bump_conv_reflection_identity {φ w : ℝ → ℝ}
    (h : Bump φ) (h' : Bump w) (hw : Integrable w) (z z' : ℝ) :
    2 * ((∫ x, φ (x + z) * w x) - (∫ x, φ (x + z') * w x)) =
      ∫ x, (φ (x + z) - φ (x + z')) *
        (w x - w (x + (z + z'))) := by
  let f : ℝ → ℝ := fun x => (φ (x + z) - φ (x + z')) * w x
  let a : ℝ := -(z + z')
  have hf : Integrable f := by
    refine ((bump_product_integrable h h' hw z).sub
      (bump_product_integrable h h' hw z')).congr ?_
    filter_upwards [] with x
    change φ (x + z) * w x - φ (x + z') * w x =
      (φ (x + z) - φ (x + z')) * w x
    exact (sub_mul _ _ _).symm
  have hfr : Integrable (fun x : ℝ => f (a - x)) := by
    exact (integrable_comp_sub_left f a).2 hf
  have href : (∫ x : ℝ, f (a - x)) = ∫ x : ℝ, f x := by
    exact integral_sub_left_eq_self f volume a
  have hpoint (x : ℝ) :
      f (a - x) =
        -(φ (x + z) - φ (x + z')) * w (x + (z + z')) := by
    have he₁ : a - x + z = -(x + z') := by
      dsimp [a]
      ring
    have he₂ : a - x + z' = -(x + z) := by
      dsimp [a]
      ring
    have he₃ : a - x = -(x + (z + z')) := by
      dsimp [a]
      ring
    dsimp only [f]
    rw [he₁, he₂, he₃, h.even, h.even, h'.even]
    ring
  have hadd :
      (∫ x, (φ (x + z) - φ (x + z')) *
        (w x - w (x + (z + z')))) =
      (∫ x, f x) + ∫ x, f (a - x) := by
    rw [← integral_add hf hfr]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [hpoint x]
    dsimp only [f]
    ring
  have hval :
      (∫ x, f x) =
        (∫ x, φ (x + z) * w x) - ∫ x, φ (x + z') * w x := by
    simpa only [f, sub_mul, Pi.sub_apply] using
      (integral_sub (bump_product_integrable h h' hw z)
        (bump_product_integrable h h' hw z'))
  calc
    2 * ((∫ x, φ (x + z) * w x) - (∫ x, φ (x + z') * w x)) =
        2 * (∫ x, f x) := by rw [hval]
    _ = (∫ x, f x) + ∫ x, f (a - x) := by
      rw [href]
      ring
    _ = _ := hadd.symm

/-- The convolution of two bumps is a bump. -/
theorem Bump.conv {φ w : ℝ → ℝ} (h : Bump φ) (h' : Bump w) (hw : Integrable w) :
    Bump fun z => ∫ x, φ (x + z) * w x := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply continuous_of_dominated (bound := fun x => φ 0 * w x)
    · intro z
      exact (bump_product_integrable h h' hw z).aestronglyMeasurable
    · intro z
      filter_upwards [] with x
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (h.nonneg (x + z)) (h'.nonneg x))]
      exact mul_le_mul_of_nonneg_right (h.le_zero (x + z)) (h'.nonneg x)
    · exact hw.const_mul (φ 0)
    · filter_upwards [] with x
      exact (h.cont.comp (continuous_const.add continuous_id)).mul continuous_const
  · intro z
    calc
      (∫ x, φ (x + -z) * w x) =
          ∫ x, φ (-x + -z) * w (-x) := by
            simpa only using
              (integral_neg_eq_self
                (fun x : ℝ => φ (x + -z) * w x) volume).symm
      _ = ∫ x, φ (x + z) * w x := by
        apply integral_congr_ae
        filter_upwards [] with x
        rw [← neg_add, h.even, h'.even]
  · intro z hz z' hz' hzz'
    have hi :
        0 ≤ ∫ x : ℝ, (φ (x + z) - φ (x + z')) *
          (w x - w (x + (z + z'))) :=
      integral_nonneg (fun x => bump_reflection_nonneg h h' hz hzz' x)
    have hid := bump_conv_reflection_identity h h' hw z z'
    linarith
  · intro z
    exact integral_nonneg (fun x => mul_nonneg (h.nonneg (x + z)) (h'.nonneg x))

theorem uni_dirac : Uni (Measure.dirac 0) := by
  refine ⟨inferInstance, ?_⟩
  intro φ w hφ hw
  have hc : Bump (fun _ : ℝ => w 0) := by
    refine ⟨continuous_const, ?_, ?_, ?_⟩
    · intro x
      rfl
    · intro x hx y hy hxy
      exact le_rfl
    · intro x
      exact hw.nonneg 0
  simpa only [integral_dirac, zero_add] using hφ.mul hc

private lemma bump_withDensity_integral {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    {w : ℝ → ℝ} (hw : Bump w) (F : ℝ → ℝ) :
    (∫ x, F x ∂ρ.withDensity (fun x => ENNReal.ofReal (w x))) =
      ∫ x, F x * w x ∂ρ := by
  rw [integral_withDensity_eq_integral_toReal_smul
    hw.cont.measurable.ennreal_ofReal (by simp)]
  apply integral_congr_ae
  filter_upwards [] with x
  simp [ENNReal.toReal_ofReal (hw.nonneg x), smul_eq_mul, mul_comm]

theorem Uni.weight {ρ : Measure ℝ} (h : Uni ρ) {w : ℝ → ℝ} (hw : Bump w) :
    Uni (ρ.withDensity fun x => ENNReal.ofReal (w x)) := by
  letI : IsFiniteMeasure ρ := h.1
  refine ⟨?_, ?_⟩
  · refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ]
    simp only [Measure.restrict_univ]
    calc
      (∫⁻ x : ℝ, ENNReal.ofReal (w x) ∂ρ) ≤
          ∫⁻ _ : ℝ, ENNReal.ofReal (w 0) ∂ρ :=
        lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (hw.le_zero x))
      _ < ⊤ := by
        rw [lintegral_const]
        exact ENNReal.mul_lt_top (by simp) (measure_lt_top ρ Set.univ)
  · intro φ u hφ hu
    have heq :
        (fun z : ℝ =>
          ∫ x, φ (x + z) * u x ∂ρ.withDensity (fun x => ENNReal.ofReal (w x))) =
        (fun z : ℝ => ∫ x, φ (x + z) * (u x * w x) ∂ρ) := by
      funext z
      calc
        _ = ∫ x, (φ (x + z) * u x) * w x ∂ρ :=
          bump_withDensity_integral hw _
        _ = ∫ x, φ (x + z) * (u x * w x) ∂ρ := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall (fun x => mul_assoc _ _ _)
    rw [heq]
    exact h.2 φ (fun x => u x * w x) hφ (hu.mul hw)

private lemma gaussian_pdf_bump (v : ℝ≥0) :
    Bump (gaussianPDFReal 0 v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold gaussianPDFReal
    fun_prop
  · intro x
    simp only [gaussianPDFReal, sub_zero, neg_sq]
  · intro x hx y hy hxy
    change 0 ≤ x at hx
    change 0 ≤ y at hy
    simp only [gaussianPDFReal, sub_zero]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    apply Real.exp_le_exp.mpr
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [mul_le_mul hxy hxy hx hy]
  · intro x
    unfold gaussianPDFReal
    positivity

private lemma bump_one : Bump (fun _ : ℝ => (1 : ℝ)) := by
  refine ⟨continuous_const, ?_, ?_, ?_⟩
  · intro x
    rfl
  · intro x hx y hy hxy
    exact le_rfl
  · intro x
    exact zero_le_one

private lemma gaussian_conv_kernel_formula {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    {v : ℝ} (hv : 0 < v) :
    Integrable (fun u : ℝ => ∫ x : ℝ, gaussianPDFReal 0 v.toNNReal (x + u) ∂ρ) ∧
      ∀ F : ℝ → ℝ,
        (∫ u, F u ∂(ρ.conv (gaussianReal 0 v.toNNReal))) =
          ∫ u, F u * (∫ x, gaussianPDFReal 0 v.toNNReal (x - u) ∂ρ) := by
  have hv' : v.toNNReal ≠ 0 := by simpa using hv
  set g : ℝ → ℝ := gaussianPDFReal 0 v.toNNReal with hg
  have hgc : Continuous g := by
    rw [hg, gaussianPDFReal_def]; fun_prop
  have hg0 : ∀ y, 0 ≤ g y := gaussianPDFReal_nonneg 0 _
  have hge : ∀ y, g (-y) = g y := fun y => by simp [hg, gaussianPDFReal]
  have hgi : Integrable g := integrable_gaussianPDFReal 0 _
  have hgg : ∀ x u, g (x - u) = g (u - x) := fun x u => by rw [← hge, neg_sub]
  -- the density of the convolution
  set k : ℝ → ℝ := fun u => ∫ x, g (x - u) ∂ρ with hk
  have hprod : Integrable (fun z : ℝ × ℝ => g (z.1 - z.2)) (ρ.prod volume) := by
    rw [integrable_prod_iff (by fun_prop)]
    have h1 : ∀ x : ℝ, Integrable fun u => g (x - u) := fun x => hgi.comp_sub_left x
    refine ⟨Eventually.of_forall h1, ?_⟩
    have h2 : ∀ x : ℝ, ∫ u, ‖g (x - u)‖ = ∫ u, ‖g u‖ := fun x =>
      integral_sub_left_eq_self (fun u => ‖g u‖) volume x
    simp only [h2]
    exact integrable_const _
  have hki : Integrable k := hprod.integral_prod_right
  have hk0 : ∀ u, 0 ≤ k u := fun u => integral_nonneg fun x => hg0 _
  have hkm : AEMeasurable k := hki.aemeasurable
  have hbound : ∃ D, ∀ y, g y ≤ D := by
    refine ⟨g 0, fun y => ?_⟩
    simp only [hg, gaussianPDFReal]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have h1 : 0 ≤ (y - 0) ^ 2 / (2 * (v.toNNReal : ℝ)) := by positivity
    have h2 : -(0 - 0 : ℝ) ^ 2 / (2 * (v.toNNReal : ℝ)) = 0 := by simp
    rw [h2, neg_div]
    linarith
  obtain ⟨D, hD⟩ := hbound
  have hρi : ∀ u, Integrable (fun x => g (x - u)) ρ := fun u =>
    Integrable.of_bound (by fun_prop) D (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg0 _)]; exact hD _)
  have hkl : ∀ u, ENNReal.ofReal (k u) = ∫⁻ x, ENNReal.ofReal (g (x - u)) ∂ρ := fun u =>
    ofReal_integral_eq_lintegral_ofReal (hρi u) (Eventually.of_forall fun x => hg0 _)
  have hgam : gaussianReal 0 v.toNNReal = volume.withDensity fun y => ENNReal.ofReal (g y) := by
    rw [gaussianReal_of_var_ne_zero 0 hv']; rfl
  have hmeas : ρ.conv (gaussianReal 0 v.toNNReal) =
      volume.withDensity fun u => ENNReal.ofReal (k u) := by
    refine Measure.ext_of_lintegral _ fun F hF => ?_
    rw [Measure.lintegral_conv hF, lintegral_withDensity_eq_lintegral_mul₀ hkm.ennreal_ofReal
      hF.aemeasurable]
    have h1 : ∀ x : ℝ, ∫⁻ y, F (x + y) ∂gaussianReal 0 v.toNNReal =
        ∫⁻ u, ENNReal.ofReal (g (x - u)) * F u := fun x => by
      rw [hgam, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
      have h2 := lintegral_add_left_eq_self (μ := volume)
        (fun u => ENNReal.ofReal (g (x - u)) * F u) x
      rw [← h2]
      refine lintegral_congr fun y => ?_
      simp only [Pi.mul_apply]
      rw [hgg x (x + y), add_sub_cancel_left]
    simp only [h1]
    rw [lintegral_lintegral_swap (by fun_prop)]
    refine lintegral_congr fun u => ?_
    simp only [Pi.mul_apply]
    rw [lintegral_mul_const _ (by fun_prop), hkl u]
  constructor
  · have h1 := hki.comp_neg
    refine h1.congr (Eventually.of_forall fun u => ?_)
    simp only [hk, sub_neg_eq_add]
  · intro F
    rw [hmeas, integral_withDensity_eq_integral_toReal_smul₀ hkm.ennreal_ofReal
      (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [ENNReal.toReal_ofReal (hk0 u), smul_eq_mul]
    exact mul_comm _ _

private lemma uni_gaussian_conv_bump {ρ : Measure ℝ} (h : Uni ρ)
    {v : ℝ} (hv : 0 < v) {φ w : ℝ → ℝ} (hφ : Bump φ) (hw : Bump w) :
    Bump fun z => ∫ x, φ (x + z) * w x ∂(ρ.conv (gaussianReal 0 v.toNNReal)) := by
  letI : IsFiniteMeasure ρ := h.1
  let g : ℝ → ℝ := gaussianPDFReal 0 v.toNNReal
  let k : ℝ → ℝ := fun z => ∫ x, g (x + z) ∂ρ
  have hg : Bump g := gaussian_pdf_bump v.toNNReal
  have hk : Bump k := by
    simpa only [k, mul_one] using h.2 g (fun _ => 1) hg bump_one
  obtain ⟨hki₀, hrep⟩ := gaussian_conv_kernel_formula (ρ := ρ) hv
  have hki : Integrable k := hki₀
  have hwki : Integrable (fun x => w x * k x) := by
    simpa only [add_zero] using bump_product_integrable hw hk hki 0
  have heq :
      (fun z : ℝ =>
        ∫ x, φ (x + z) * w x ∂(ρ.conv (gaussianReal 0 v.toNNReal))) =
      (fun z : ℝ => ∫ x, φ (x + z) * (w x * k x)) := by
    funext z
    rw [hrep (fun x => φ (x + z) * w x)]
    apply integral_congr_ae
    filter_upwards [] with x
    have he :
        (∫ y, gaussianPDFReal 0 v.toNNReal (y - x) ∂ρ) = k x := by
      simpa only [k, g, sub_eq_add_neg] using hk.even x
    rw [he]
    exact mul_assoc _ _ _
  rw [heq]
  exact hφ.conv (hw.mul hk) hwki

theorem Uni.conv {ρ : Measure ℝ} (h : Uni ρ) (v : ℝ) :
    Uni (ρ.conv (gaussianReal 0 v.toNNReal)) := by
  letI : IsFiniteMeasure ρ := h.1
  by_cases hv : v ≤ 0
  · simpa only [Real.toNNReal_of_nonpos hv, gaussianReal_zero_var,
      Measure.conv_dirac_zero] using h
  · refine ⟨inferInstance, ?_⟩
    intro φ w hφ hw
    exact uni_gaussian_conv_bump h (lt_of_not_ge hv) hφ hw

end SpinGlass.Gap
