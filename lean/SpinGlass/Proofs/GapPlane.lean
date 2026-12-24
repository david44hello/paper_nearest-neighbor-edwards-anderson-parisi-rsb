-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.GapTilt
public import SpinGlass.Proofs.LimConv

set_option backward.isDefEq.respectTransparency false

/-! Steps of the recursion with increments on a line, and with two independent coordinates. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal
namespace SpinGlass.Gap

variable {k : ℕ}

private lemma real_inner_eq_mul_local (a b : ℝ) :
    inner ℝ a b = a * b := by
  simp [mul_comm]

private def planeLinear : (ℝ × ℝ) →ₗ[ℝ] Vec 2 where
  toFun z := WithLp.toLp 2 ![z.1, z.2]
  map_add' z u := by
    ext i
    fin_cases i <;> rfl
  map_smul' c z := by
    ext i
    fin_cases i <;> rfl

private lemma plane_embedding_continuous :
    Continuous (fun z : ℝ × ℝ => WithLp.toLp 2 ![z.1, z.2]) :=
  planeLinear.toContinuousLinearMap.continuous

private lemma gauss_line_identity (w : Vec k) {v : ℝ} (hv : 0 ≤ v) :
    gauss (v • outer w w) =
      (gaussianReal 0 v.toNNReal).map fun z => z • w := by
  have hS : (v • outer w w).PosSemidef := by
    have he :
        v • outer w w = outer (Real.sqrt v • w) (Real.sqrt v • w) := by
      ext i j
      change v * (w i * w j) =
        (Real.sqrt v * w i) * (Real.sqrt v * w j)
      calc
        v * (w i * w j) =
            Real.sqrt v ^ 2 * (w i * w j) := by rw [Real.sq_sqrt hv]
        _ = _ := by ring
    rw [he]
    exact outer_posSemidef _
  have hvC : (v.toNNReal : ℂ) = (v : ℂ) := by
    exact_mod_cast (Real.coe_toNNReal v hv)
  change multivariateGaussian (0 : Vec k) (v • outer w w) =
    (gaussianReal 0 v.toNNReal).map (fun z => z • w)
  apply Measure.ext_of_charFun
  funext t
  have hquad :
      t.ofLp ⬝ᵥ (v • outer w w).mulVec t.ofLp =
        v * (inner ℝ w t) ^ 2 := by
    have hi : inner ℝ w t = ∑ i, w i * t i := by
      simp only [PiLp.inner_apply, real_inner_eq_mul_local]
    change (∑ i, t i * ∑ j, (v * (w i * w j)) * t j) =
      v * (inner ℝ w t) ^ 2
    rw [hi]
    simp only [pow_two, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by ring
  have hchar :
      charFun ((gaussianReal 0 v.toNNReal).map (fun z => z • w)) t =
        charFun (gaussianReal 0 v.toNNReal) (inner ℝ w t) := by
    have hmap : Continuous (fun z : ℝ => z • w) :=
      continuous_id.smul continuous_const
    have hexp : Continuous
        (fun y : Vec k => Complex.exp ((inner ℝ y t : ℝ) * Complex.I)) := by
      fun_prop
    rw [charFun_apply,
      integral_map hmap.aemeasurable hexp.aestronglyMeasurable,
      charFun_apply_real]
    apply integral_congr_ae
    filter_upwards [] with z
    simp [inner_smul_left, mul_comm]
  rw [charFun_multivariateGaussian (hS := hS), hchar, charFun_gaussianReal]
  simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, zero_mul,
    zero_sub, hquad, Complex.ofReal_mul, Complex.ofReal_pow, hvC]

theorem gauss_line (w : Vec k) {v : ℝ} (hv : 0 ≤ v) :
    gauss (v • outer w w) = (gaussianReal 0 v.toNNReal).map fun z => z • w := by
  exact gauss_line_identity w hv

private lemma gauss_plane_identity {v : ℝ} (hv : 0 ≤ v) :
    gauss (v • (1 : Mat 2)) =
      ((gaussianReal 0 v.toNNReal).prod (gaussianReal 0 v.toNNReal)).map
        fun z => WithLp.toLp 2 ![z.1, z.2] := by
  have hS : (v • (1 : Mat 2)).PosSemidef := by
    have he :
        v • (1 : Mat 2) =
          (Real.sqrt v • (1 : Mat 2)).conjTranspose *
            (Real.sqrt v • (1 : Mat 2)) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
          smul_eq_mul, ← pow_two, Real.sq_sqrt hv]
    rw [he]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hvC : (v.toNNReal : ℂ) = (v : ℂ) := by
    exact_mod_cast (Real.coe_toNNReal v hv)
  change multivariateGaussian (0 : Vec 2) (v • (1 : Mat 2)) =
    ((gaussianReal 0 v.toNNReal).prod (gaussianReal 0 v.toNNReal)).map
      (fun z => WithLp.toLp 2 ![z.1, z.2])
  apply Measure.ext_of_charFun
  funext t
  have hquad :
      t.ofLp ⬝ᵥ (v • (1 : Mat 2)).mulVec t.ofLp =
        v * ((t 0) ^ 2 + (t 1) ^ 2) := by
    change (∑ i : Fin 2, t i * ∑ j : Fin 2,
      (v * (1 : Mat 2) i j) * t j) =
        v * ((t 0) ^ 2 + (t 1) ^ 2)
    simp [Fin.sum_univ_two] <;> ring
  have hchar :
      charFun
        (((gaussianReal 0 v.toNNReal).prod (gaussianReal 0 v.toNNReal)).map
          (fun z => WithLp.toLp 2 ![z.1, z.2])) t =
        charFun (gaussianReal 0 v.toNNReal) (t 0) *
          charFun (gaussianReal 0 v.toNNReal) (t 1) := by
    rw [charFun_apply,
      integral_map plane_embedding_continuous.aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop))]
    simp only [charFun_apply_real]
    have hprod (z : ℝ × ℝ) :
        Complex.exp
            ((inner ℝ (WithLp.toLp 2 ![z.1, z.2] : Vec 2) t : ℝ) * Complex.I) =
          Complex.exp ((t 0 : ℂ) * z.1 * Complex.I) *
            Complex.exp ((t 1 : ℂ) * z.2 * Complex.I) := by
      have hin :
          inner ℝ (WithLp.toLp 2 ![z.1, z.2] : Vec 2) t =
            t 0 * z.1 + t 1 * z.2 := by
        simp [PiLp.inner_apply, Fin.sum_univ_two,
          real_inner_eq_mul_local, mul_comm]
      rw [hin, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp_rw [hprod]
    exact integral_prod_mul (L := ℂ)
      (fun z : ℝ => Complex.exp ((t 0 : ℂ) * z * Complex.I))
      (fun z : ℝ => Complex.exp ((t 1 : ℂ) * z * Complex.I))
  rw [charFun_multivariateGaussian (hS := hS), hchar,
    charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
  congr 1
  simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, zero_mul,
    zero_sub, hquad, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_pow, hvC]
  ring

theorem gauss_plane {v : ℝ} (hv : 0 ≤ v) :
    gauss (v • (1 : Mat 2)) = ((gaussianReal 0 v.toNNReal).prod (gaussianReal 0 v.toNNReal)).map
      fun z => WithLp.toLp 2 ![z.1, z.2] := by
  exact gauss_plane_identity hv

private lemma lip1_continuous_local {f : ℝ → ℝ} (hf : Lip1 f) :
    Continuous f := by
  have hl : LipschitzWith 1 f := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hf x y
  exact hl.continuous

private def coordinateLinear (i : Fin k) : Vec k →ₗ[ℝ] ℝ where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma coordinate_continuous (i : Fin k) :
    Continuous (fun x : Vec k => x i) :=
  (coordinateLinear i).toContinuousLinearMap.continuous

private lemma integral_line (w : Vec k) {v : ℝ} (hv : 0 ≤ v)
    {H : Vec k → ℝ} (hH : Continuous H) :
    (∫ z, H z ∂gauss (v • outer w w)) =
      ∫ z, H (z • w) ∂gaussianReal 0 v.toNNReal := by
  rw [gauss_line w hv]
  exact integral_map (continuous_id.smul continuous_const).aemeasurable
    hH.aestronglyMeasurable

private lemma integral_line_shift (w : Vec k) {v : ℝ} (hv : 0 ≤ v)
    {H : Vec k → ℝ} (hH : Continuous H) (x : ℝ) :
    (∫ z, H (x • w + z) ∂gauss (v • outer w w)) =
      ∫ z, H ((x + z) • w) ∂gaussianReal 0 v.toNNReal := by
  simpa only [add_smul] using
    (integral_line w hv
      (H := fun z : Vec k => H (x • w + z))
      (hH.comp (continuous_const.add continuous_id)))

private lemma integral_plane_mul {v : ℝ} (hv : 0 ≤ v)
    {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) (x : Vec 2) :
    (∫ z, a ((x + z) 0) * b ((x + z) 1) ∂gauss (v • (1 : Mat 2))) =
      (∫ z, a (x 0 + z) ∂gaussianReal 0 v.toNNReal) *
        ∫ z, b (x 1 + z) ∂gaussianReal 0 v.toNNReal := by
  have hx₀ : Continuous (fun z : Vec 2 => (x + z) 0) :=
    (coordinate_continuous 0).comp (continuous_const.add continuous_id)
  have hx₁ : Continuous (fun z : Vec 2 => (x + z) 1) :=
    (coordinate_continuous 1).comp (continuous_const.add continuous_id)
  have hH : Continuous (fun z : Vec 2 => a ((x + z) 0) * b ((x + z) 1)) :=
    (ha.comp hx₀).mul (hb.comp hx₁)
  rw [gauss_plane hv]
  rw [integral_map plane_embedding_continuous.aemeasurable hH.aestronglyMeasurable]
  change
    (∫ z : ℝ × ℝ, a (x 0 + z.1) * b (x 1 + z.2)
      ∂((gaussianReal 0 v.toNNReal).prod (gaussianReal 0 v.toNNReal))) =
      (∫ z, a (x 0 + z) ∂gaussianReal 0 v.toNNReal) *
        ∫ z, b (x 1 + z) ∂gaussianReal 0 v.toNNReal
  first
  | exact integral_prod_mul
      (fun z : ℝ => a (x 0 + z)) (fun z : ℝ => b (x 1 + z))
  | exact integral_prod_mul (L := ℝ) _ _
  | apply integral_prod_mul

private lemma integral_plane_exp (m : ℝ) {v : ℝ} (hv : 0 ≤ v)
    {F : Vec 2 → ℝ} {f : ℝ → ℝ} (hf : Lip1 f)
    (h : ∀ x, F x = f (x 0) + f (x 1)) (x : Vec 2) :
    (∫ z, Real.exp (m * F (x + z)) ∂gauss (v • (1 : Mat 2))) =
      (∫ z, Real.exp (m * f (x 0 + z)) ∂gaussianReal 0 v.toNNReal) *
        ∫ z, Real.exp (m * f (x 1 + z)) ∂gaussianReal 0 v.toNNReal := by
  have he : Continuous (fun y => Real.exp (m * f y)) :=
    Real.continuous_exp.comp (continuous_const.mul (lip1_continuous_local hf))
  calc
    _ = ∫ z, Real.exp (m * f ((x + z) 0)) *
          Real.exp (m * f ((x + z) 1)) ∂gauss (v • (1 : Mat 2)) := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [h (x + z), mul_add, Real.exp_add]
    _ = _ := integral_plane_mul hv he he x

/-- On the line the step with exponent `m` acts as `κ` times the scalar step with exponent
`m κ`. -/
theorem logStep_line (w : Vec k) {m κ v : ℝ} (hm : 0 ≤ m) (hκ : 0 < κ) (hv : 0 ≤ v)
    {F : Vec k → ℝ} (hF : Continuous F) {f : ℝ → ℝ} (hf : Lip1 f)
    (h : ∀ y : ℝ, F (y • w) = κ * f y) (x : ℝ) :
    logStep m (v • outer w w) F (x • w) = κ * hopf (m * κ) v f x := by
  have he : Continuous (fun y : Vec k => Real.exp (m * F y)) :=
    Real.continuous_exp.comp (continuous_const.mul hF)
  have hd :
      (∫ z, Real.exp (m * F (x • w + z)) ∂gauss (v • outer w w)) =
        ∫ z, Real.exp ((m * κ) * f (x + z)) ∂gaussianReal 0 v.toNNReal := by
    rw [integral_line_shift w hv he x]
    simp only [h, mul_assoc]
  by_cases hm0 : m = 0
  · subst m
    simp only [logStep, hopf, zero_mul, if_pos rfl]
    rw [integral_line_shift w hv hF x]
    simp_rw [h]
    rw [integral_const_mul]
    simp
  · have hmk : m * κ ≠ 0 := mul_ne_zero hm0 (ne_of_gt hκ)
    simp only [logStep, hopf, hm0, hmk, if_false]
    rw [hd]
    simp [mul_inv_rev, ← mul_assoc, ne_of_gt hκ]

theorem tiltStep_line (w : Vec k) (m κ : ℝ) {v : ℝ} (hv : 0 ≤ v)
    {F : Vec k → ℝ} (hF : Continuous F) {f : ℝ → ℝ} (h : ∀ y : ℝ, F (y • w) = κ * f y)
    {G : Vec k → ℝ} (hG : Continuous G) (x : ℝ) :
    tiltStep m (v • outer w w) F G (x • w) = tilt (m * κ) v f (fun y => G (y • w)) x := by
  have he : Continuous (fun y : Vec k => Real.exp (m * F y)) :=
    Real.continuous_exp.comp (continuous_const.mul hF)
  have hd := integral_line_shift w hv he x
  have hn := integral_line_shift w hv
    (H := fun y : Vec k => Real.exp (m * F y) * G y) (he.mul hG) x
  simp only [tiltStep, tilt, smul_eq_mul]
  rw [hd, hn]
  simp only [h, mul_assoc]

theorem logStep_plane {m v : ℝ} (hm : 0 < m) (hv : 0 ≤ v) {F : Vec 2 → ℝ} {f : ℝ → ℝ}
    (hf : Lip1 f) (h : ∀ x, F x = f (x 0) + f (x 1)) (x : Vec 2) :
    logStep m (v • (1 : Mat 2)) F x = hopf m v f (x 0) + hopf m v f (x 1) := by
  have hd := integral_plane_exp m hv hf h x
  have hp₀ :
      0 < ∫ z, Real.exp (m * f (x 0 + z)) ∂gaussianReal 0 v.toNNReal := by
    rw [← exp_hopf (ne_of_gt hm) v hf (x 0)]
    exact Real.exp_pos _
  have hp₁ :
      0 < ∫ z, Real.exp (m * f (x 1 + z)) ∂gaussianReal 0 v.toNNReal := by
    rw [← exp_hopf (ne_of_gt hm) v hf (x 1)]
    exact Real.exp_pos _
  simp only [logStep, hopf, ne_of_gt hm, if_false]
  rw [hd, Real.log_mul (ne_of_gt hp₀) (ne_of_gt hp₁), mul_add]

theorem tiltStep_plane (m : ℝ) {v : ℝ} (hv : 0 ≤ v) {F : Vec 2 → ℝ} {f : ℝ → ℝ}
    (hf : Lip1 f) (h : ∀ x, F x = f (x 0) + f (x 1)) {G : Vec 2 → ℝ} {g₀ g₁ : ℝ → ℝ}
    (h₀ : Continuous g₀) (h₁ : Continuous g₁) (hG : ∀ x, G x = g₀ (x 0) * g₁ (x 1)) (x : Vec 2) :
    tiltStep m (v • (1 : Mat 2)) F G x = tilt m v f g₀ (x 0) * tilt m v f g₁ (x 1) := by
  have he : Continuous (fun y => Real.exp (m * f y)) :=
    Real.continuous_exp.comp (continuous_const.mul (lip1_continuous_local hf))
  have hd := integral_plane_exp m hv hf h x
  have hn :
      (∫ z, Real.exp (m * F (x + z)) * G (x + z)
        ∂gauss (v • (1 : Mat 2))) =
        (∫ z, Real.exp (m * f (x 0 + z)) * g₀ (x 0 + z)
          ∂gaussianReal 0 v.toNNReal) *
        ∫ z, Real.exp (m * f (x 1 + z)) * g₁ (x 1 + z)
          ∂gaussianReal 0 v.toNNReal := by
    calc
      _ = ∫ z,
          (Real.exp (m * f ((x + z) 0)) * g₀ ((x + z) 0)) *
          (Real.exp (m * f ((x + z) 1)) * g₁ ((x + z) 1))
          ∂gauss (v • (1 : Mat 2)) := by
        apply integral_congr_ae
        filter_upwards [] with z
        rw [h (x + z), hG (x + z), mul_add, Real.exp_add]
        ring
      _ = _ := integral_plane_mul hv (he.mul h₀) (he.mul h₁) x
  simp only [tiltStep, tilt, smul_eq_mul]
  rw [hd, hn]
  simp only [mul_inv_rev]
  ring

private lemma lipW_continuous_local {R : ℝ} {F : Vec k → ℝ} (hF : LipW R F) :
    Continuous F := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hpos : 0 < |R| + 1 := by positivity
  refine ⟨ε / (|R| + 1), div_pos hε hpos, ?_⟩
  intro y hy
  have hy' : ‖y - x‖ < ε / (|R| + 1) := by
    simpa only [dist_eq_norm] using hy
  have hy'' : ‖y - x‖ * (|R| + 1) < ε :=
    (lt_div_iff₀ hpos).mp hy'
  calc
    dist (F y) (F x) = |F y - F x| := Real.dist_eq _ _
    _ ≤ R * ‖y - x‖ := hF y x
    _ ≤ |R| * ‖y - x‖ :=
      mul_le_mul_of_nonneg_right (le_abs_self R) (norm_nonneg (y - x))
    _ ≤ ‖y - x‖ * (|R| + 1) := by nlinarith [norm_nonneg (y - x)]
    _ < ε := hy''

/-- Continuous linear maps pass through a tilted mean. -/
theorem tiltStep_clm {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] (L : E →L[ℝ] E')
    {R C : ℝ} {F : Vec k → ℝ} (hF : LipW R F) {G : Vec k → E} (hG : Continuous G)
    (hb : ∀ x, ‖G x‖ ≤ C) (m : ℝ) (Q : Mat k) (x : Vec k) :
    L (tiltStep m Q F G x) = tiltStep m Q F (fun y => L (G y)) x := by
  have he : Continuous (fun z : Vec k => Real.exp (m * F (x + z))) :=
    Real.continuous_exp.comp
      (continuous_const.mul
        ((lipW_continuous_local hF).comp (continuous_const.add continuous_id)))
  have hGc : Continuous (fun z : Vec k => G (x + z)) :=
    hG.comp (continuous_const.add continuous_id)
  have hi :
      Integrable (fun z => Real.exp (m * F (x + z)) • G (x + z)) (gauss Q) := by
    refine ((hF.integrable_exp m Q x).mul_const C).mono'
      (he.smul hGc).aestronglyMeasurable ?_
    filter_upwards [] with z
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hb (x + z)) (Real.exp_pos _).le
  unfold tiltStep
  rw [map_smul]
  congr 1
  first
  | simpa only [map_smul] using L.integral_comp_comm hi
  | simpa only [map_smul] using (L.integral_comp_comm hi).symm

end SpinGlass.Gap
