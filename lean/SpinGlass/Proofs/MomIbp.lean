-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.MomLogSum

/-! Gaussian integration by parts for log-sums and the derivatives of the mean log-sum in a
common factor and in the variances. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass

variable {C E : Type} [Fintype E] [DecidableEq E]

/-! ### Integration by parts for bounded functions -/

theorem gaussPdf_deriv (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  have hdef : gaussianPDFReal 0 1 = fun t : ℝ => (√(2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) := by
    funext t; simp [gaussianPDFReal]
  have h1 : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-x) x := by
    have h2 := ((hasDerivAt_pow 2 x).neg).div_const 2
    convert h2 using 1
    simp
    ring
  rw [hdef]
  convert h1.exp.const_mul (√(2 * Real.pi))⁻¹ using 1
  ring

theorem gauss_ibp_one {f f' : ℝ → ℝ} {C : ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (hc : Continuous f') (hf : ∀ x, |f x| ≤ C) (hf' : ∀ x, |f' x| ≤ C) :
    ∫ x, x * f x ∂gaussianReal 0 1 = ∫ x, f' x ∂gaussianReal 0 1 := by
  have hcf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hp : Integrable (gaussianPDFReal 0 1) volume := integrable_gaussianPDFReal 0 1
  have hpc : Continuous (gaussianPDFReal 0 1) :=
    continuous_iff_continuousAt.mpr fun x => (gaussPdf_deriv x).continuousAt
  have hxp : Integrable (fun x : ℝ => x * gaussianPDFReal 0 1 x) volume := by
    have h1 : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff_integrable_smul₀' (measurable_gaussianPDF 0 1).aemeasurable
        (ae_of_all _ fun _ => gaussianPDF_lt_top)] at h1
    simpa [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 _), mul_comm] using h1
  have hb : ∀ {φ ψ : ℝ → ℝ}, Continuous φ → (∀ x, |φ x| ≤ C) → Integrable ψ volume →
      Continuous ψ → Integrable (fun x => φ x * ψ x) volume := by
    intro φ ψ hφ hφC hψ hψc
    refine (hψ.norm.const_mul C).mono' (hφ.mul hψc).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hφC x) (norm_nonneg _)
  have h1 := integral_mul_deriv_eq_deriv_mul_of_integrable (u := f) (u' := f')
    (v := gaussianPDFReal 0 1) (v' := fun x => -x * gaussianPDFReal 0 1 x) (fun x _ => hd x)
    (fun x _ => gaussPdf_deriv x)
    (by
      have h2 := (hb hcf hf hxp (continuous_id.mul hpc)).neg
      refine h2.congr (ae_of_all _ fun x => ?_)
      simp only [Pi.neg_apply, Pi.mul_apply]; ring)
    (hb hc hf' hp hpc) (hb hcf hf hp hpc)
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  have e1 : ∫ x, gaussianPDFReal 0 1 x * (x * f x) = -∫ x, f x * (-x * gaussianPDFReal 0 1 x) := by
    rw [← integral_neg]; congr 1; funext x; ring
  rw [e1, h1, neg_neg]
  congr 1; funext x; ring

/-- A new value for one coordinate, independent of the others. -/
theorem stdG_update (e : E) : MeasurePreserving
    (fun p : (E → ℝ) × ℝ => Function.update p.1 e p.2) ((stdG E).prod (gaussianReal 0 1)) (stdG E) := by
  have hm : Measurable fun p : (E → ℝ) × ℝ => Function.update p.1 e p.2 := by
    refine Measurable.of_eval fun i => ?_
    by_cases h : i = e
    · subst h; simpa using measurable_snd
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply i).comp measurable_fst
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hset : (fun p : (E → ℝ) × ℝ => Function.update p.1 e p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi (Function.update s e Set.univ)) ×ˢ s e := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, by simpa using h e⟩
      by_cases hi : i = e
      · subst hi; simp
      · simpa [Function.update_of_ne hi] using h i
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i = e
      · subst hi; simpa using h2
      · simpa [Function.update_of_ne hi] using h1 i
  rw [hset, Measure.prod_prod]
  unfold stdG
  rw [Measure.pi_pi, ← Finset.mul_prod_erase Finset.univ (fun i => (gaussianReal 0 1) (s i))
    (Finset.mem_univ e), ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e)]
  simp only [Function.update_self, measure_univ, one_mul]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

theorem integrable_coord (e : E) : Integrable (fun g : E → ℝ => |g e|) (stdG E) := by
  have h : MeasurePreserving (Function.eval e) (stdG E) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : E => gaussianReal 0 1) e
  have h1 : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).abs
  exact h.integrable_comp_of_integrable h1

/-- Integration by parts in one coordinate. -/
theorem gauss_ibp (e : E) {F F' : (E → ℝ) → ℝ} {C : ℝ} (hc : Continuous F) (hc' : Continuous F')
    (hF : ∀ g, |F g| ≤ C) (hF' : ∀ g, |F' g| ≤ C)
    (hd : ∀ g u, HasDerivAt (fun u => F (Function.update g e u)) (F' (Function.update g e u)) u) :
    ∫ g, g e * F g ∂stdG E = ∫ g, F' g ∂stdG E := by
  have hmp := stdG_update e
  have hi1 : Integrable (fun g : E → ℝ => g e * F g) (stdG E) := by
    refine ((integrable_coord e).mul_const C).mono'
      ((continuous_apply e).mul hc).aestronglyMeasurable (ae_of_all _ fun g => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hF g) (abs_nonneg _)
  have hi2 : Integrable F' (stdG E) :=
    (integrable_const C).mono' hc'.aestronglyMeasurable (ae_of_all _ hF')
  have hit : ∀ {G : (E → ℝ) → ℝ}, Integrable G (stdG E) → ∫ g, G g ∂stdG E =
      ∫ g, ∫ u, G (Function.update g e u) ∂gaussianReal 0 1 ∂stdG E := by
    intro G hG
    have h1 := hmp.integrable_comp_of_integrable hG
    rw [← integral_prod (fun p : (E → ℝ) × ℝ => G (Function.update p.1 e p.2)) h1]
    conv_lhs => rw [← hmp.map_eq]
    exact integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hG.aestronglyMeasurable)
  rw [hit hi1, hit hi2]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  have hcu : Continuous fun u : ℝ => Function.update g e u := by fun_prop
  have h1 := gauss_ibp_one (hd g) (hc'.comp hcu) (fun u => hF _) fun u => hF' _
  simpa using h1

/-! ### Bounds and derivatives of tilted means -/

theorem continuous_wt (s : C → E → ℝ) (b : C → ℝ) (c : C) : Continuous fun g => wt s b g c := by
  unfold wt; fun_prop

theorem continuous_tilt {A : Finset C} (hA : A.Nonempty) (s : C → E → ℝ) (b f : C → ℝ) :
    Continuous (tilt A s b f) := by
  unfold tilt
  exact (continuous_finsetSum _ fun c _ => (continuous_wt s b c).mul continuous_const).div
    (continuous_finsetSum _ fun c _ => continuous_wt s b c) fun g => (sum_wt_pos hA s b g).ne'

theorem continuous_tilt2 {A : Finset C} (hA : A.Nonempty) (s : C → E → ℝ) (b : C → ℝ)
    (f : C → C → ℝ) : Continuous (tilt2 A s b f) := by
  unfold tilt2
  exact (continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun d _ =>
    ((continuous_wt s b c).mul (continuous_wt s b d)).mul continuous_const).div
    ((continuous_finsetSum _ fun c _ => continuous_wt s b c).pow 2) fun g =>
      (pow_pos (sum_wt_pos hA s b g) 2).ne'

theorem abs_tilt_le {A : Finset C} (hA : A.Nonempty) (s : C → E → ℝ) (b f : C → ℝ) (g : E → ℝ) :
    |tilt A s b f g| ≤ ∑ c ∈ A, |f c| := by
  have hZ := sum_wt_pos hA s b g
  unfold tilt
  rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c hc => ?_)
  rw [abs_mul, abs_of_pos (wt_pos s b g c), mul_comm]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun c => wt s b g c)
    (fun c _ => (wt_pos s b g c).le) hc) (abs_nonneg _)

theorem abs_tilt2_le {A : Finset C} (hA : A.Nonempty) (s : C → E → ℝ) (b : C → ℝ) (f : C → C → ℝ)
    (g : E → ℝ) : |tilt2 A s b f g| ≤ ∑ c ∈ A, ∑ d ∈ A, |f c d| := by
  have hZ := sum_wt_pos hA s b g
  unfold tilt2
  rw [abs_div, abs_of_pos (pow_pos hZ 2), div_le_iff₀ (pow_pos hZ 2), Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c hc => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  have hle : ∀ c ∈ A, wt s b g c ≤ ∑ c ∈ A, wt s b g c := fun c hc =>
    Finset.single_le_sum (f := fun c => wt s b g c) (fun c _ => (wt_pos s b g c).le) hc
  rw [abs_mul, abs_of_pos (mul_pos (wt_pos s b g c) (wt_pos s b g d)), mul_comm, sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hle c hc) (hle d hd) (wt_pos s b g d).le hZ.le)
    (abs_nonneg _)

theorem tilt2_integrable {A : Finset C} (hA : A.Nonempty) (s : C → E → ℝ) (b : C → ℝ)
    (f : C → C → ℝ) : Integrable (tilt2 A s b f) (stdG E) :=
  (integrable_const _).mono' (continuous_tilt2 hA s b f).aestronglyMeasurable
    (ae_of_all _ (abs_tilt2_le hA s b f))

theorem tilt2_sum {A : Finset C} (s : C → E → ℝ) (b : C → ℝ) {J : Type} (S : Finset J)
    (f : J → C → C → ℝ) (g : E → ℝ) :
    tilt2 A s b (fun c d => ∑ i ∈ S, f i c d) g = ∑ i ∈ S, tilt2 A s b (f i) g := by
  unfold tilt2
  rw [← Finset.sum_div]
  congr 1
  simp only [Finset.mul_sum]
  exact (Finset.sum_comm.trans (Finset.sum_congr rfl fun c _ => Finset.sum_comm)).symm

theorem tilt2_mul {A : Finset C} (s : C → E → ℝ) (b : C → ℝ) (r : ℝ) (f : C → C → ℝ) (g : E → ℝ) :
    tilt2 A s b (fun c d => r * f c d) g = r * tilt2 A s b f g := by
  unfold tilt2
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => by ring

/-- The variance of `f` as a mean over two samples. -/
theorem tilt2_var {A : Finset C} (hA : A.Nonempty) (s : C → E → ℝ) (b f : C → ℝ) (g : E → ℝ) :
    tilt2 A s b (fun c d => f c * (f c - f d)) g =
      tilt A s b (fun c => f c ^ 2) g - tilt A s b f g ^ 2 := by
  have hZ := (sum_wt_pos hA s b g).ne'
  unfold tilt2 tilt
  set Z := ∑ c ∈ A, wt s b g c with hZd
  have h1 : ∑ c ∈ A, ∑ d ∈ A, wt s b g c * wt s b g d * (f c * (f c - f d)) =
      (∑ c ∈ A, wt s b g c * f c ^ 2) * Z - (∑ c ∈ A, wt s b g c * f c) ^ 2 := by
    rw [hZd, sq (∑ c ∈ A, wt s b g c * f c), Finset.sum_mul_sum, Finset.sum_mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun d _ => by ring
  rw [h1]
  field_simp

/-- A tilted mean along a curve on which each weight has a logarithmic derivative. -/
theorem weights_deriv {A : Finset C} (hA : A.Nonempty) {W : ℝ → C → ℝ} {X : C → ℝ} (f : C → ℝ) {u : ℝ}
    (hW : ∀ c, 0 < W u c) (hd : ∀ c, HasDerivAt (fun u => W u c) (W u c * X c) u) :
    HasDerivAt (fun u => (∑ c ∈ A, W u c * f c) / ∑ c ∈ A, W u c)
      (((∑ c ∈ A, W u c * X c * f c) * ∑ c ∈ A, W u c -
        (∑ c ∈ A, W u c * f c) * ∑ c ∈ A, W u c * X c) / (∑ c ∈ A, W u c) ^ 2) u :=
  (HasDerivAt.fun_sum fun c _ => (hd c).mul_const (f c)).div (HasDerivAt.fun_sum fun c _ => hd c)
    (Finset.sum_pos (fun c _ => hW c) hA).ne'

/-- `𝔼 g_e ⟨s_e⟩ = 𝔼 (⟨s_e²⟩ - ⟨s_e⟩²)`, with a factor `v_e` in the energy. -/
theorem logSum_ibp {A : Finset C} (hA : A.Nonempty) (s : C → E → ℝ) (v : E → ℝ) (b : C → ℝ) (e : E) :
    ∫ g, g e * tilt A (fun c e => v e * s c e) b (fun c => s c e) g ∂stdG E =
      v e * ∫ g, tilt2 A (fun c e => v e * s c e) b (fun c d => s c e * (s c e - s d e)) g
        ∂stdG E := by
  set r : C → E → ℝ := fun c e => v e * s c e with hr
  set F' : (E → ℝ) → ℝ := fun g => v e * tilt2 A r b (fun c d => s c e * (s c e - s d e)) g with hF'
  rw [← integral_const_mul]
  refine gauss_ibp e (F := tilt A r b fun c => s c e) (F' := F')
    (C := max (∑ c ∈ A, |s c e|) (|v e| * ∑ c ∈ A, ∑ d ∈ A, |s c e * (s c e - s d e)|))
    (continuous_tilt hA r b _) (continuous_const.mul (continuous_tilt2 hA r b _))
    (fun g => (abs_tilt_le hA r b _ g).trans (le_max_left _ _)) (fun g => ?_) (fun g u => ?_)
  · rw [hF', abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_tilt2_le hA r b _ g) (abs_nonneg _)).trans (le_max_right _ _)
  · -- one coordinate enters each weight through `exp (v_e s_c,e u)`
    have h1 : ∀ c, HasDerivAt (fun u => wt r b (Function.update g e u) c)
        (wt r b (Function.update g e u) c * (v e * s c e)) u := by
      intro c
      have h2 : HasDerivAt (fun u => b c + ∑ e', r c e' * Function.update g e u e') (r c e) u := by
        have h3 : HasDerivAt (fun u => ∑ e', r c e' * Function.update g e u e')
            (∑ e', r c e' * (Pi.single e (1 : ℝ) : E → ℝ) e') u :=
          HasDerivAt.fun_sum fun e' _ => (hasDerivAt_pi.mp (hasDerivAt_update g e u) e').const_mul _
        have h4 : ∑ e', r c e' * (Pi.single e (1 : ℝ) : E → ℝ) e' = r c e := by
          simp [Pi.single_apply]
        rw [h4] at h3
        exact h3.const_add (b c)
      exact h2.exp
    have h2 := weights_deriv hA (fun c => s c e) (fun c => wt_pos r b _ c) h1
    refine h2.congr_deriv ?_
    rw [hF']
    simp only
    rw [tilt2_var hA]
    unfold tilt
    have hZ := (sum_wt_pos hA r b (Function.update g e u)).ne'
    have e1 : ∑ c ∈ A, wt r b (Function.update g e u) c * (v e * s c e) * s c e =
        v e * ∑ c ∈ A, wt r b (Function.update g e u) c * s c e ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
    have e2 : ∑ c ∈ A, wt r b (Function.update g e u) c * (v e * s c e) =
        v e * ∑ c ∈ A, wt r b (Function.update g e u) c * s c e := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
    rw [e1, e2]
    field_simp

/-- The derivative of a log-sum in the factors of the Gaussian variables. -/
theorem logSum_curve_deriv {A : Finset C} (hA : A.Nonempty) (s : C → E → ℝ) (b : C → ℝ)
    {r : ℝ → E → ℝ} {q : E → ℝ} {t : ℝ} (hr : ∀ e, HasDerivAt (fun t => r t e) (q e) t) (g : E → ℝ) :
    HasDerivAt (fun t => logSum A (fun c e => r t e * s c e) b g)
      (∑ e, q e * (g e * tilt A (fun c e => r t e * s c e) b (fun c => s c e) g)) t := by
  have h1 : ∀ c, HasDerivAt (fun t => wt (fun c e => r t e * s c e) b g c)
      (wt (fun c e => r t e * s c e) b g c * ∑ e, q e * s c e * g e) t := by
    intro c
    exact ((HasDerivAt.fun_sum fun e _ => ((hr e).mul_const (s c e)).mul_const (g e)).const_add
      (b c)).exp
  have h2 := (HasDerivAt.fun_sum fun c (_ : c ∈ A) => h1 c).log
    (sum_wt_pos hA (fun c e => r t e * s c e) b g).ne'
  refine h2.congr_deriv ?_
  unfold tilt
  rw [Finset.sum_div]
  have e1 : ∀ e, q e * (g e * ((∑ c ∈ A, wt (fun c e => r t e * s c e) b g c * s c e) /
      ∑ c ∈ A, wt (fun c e => r t e * s c e) b g c)) =
      ∑ c ∈ A, q e * (g e * (wt (fun c e => r t e * s c e) b g c * s c e)) /
        ∑ c ∈ A, wt (fun c e => r t e * s c e) b g c := by
    intro e
    rw [← mul_div_assoc, ← mul_div_assoc, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
  simp only [e1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_div, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun e _ => by ring

/-- The integral of this derivative, by integration by parts. -/
theorem curve_integral {A : Finset C} (hA : A.Nonempty) (s : C → E → ℝ) (b : C → ℝ) (r q : E → ℝ) :
    Integrable (fun g => ∑ e, q e * (g e * tilt A (fun c e => r e * s c e) b (fun c => s c e) g))
      (stdG E) ∧
    ∫ g, ∑ e, q e * (g e * tilt A (fun c e => r e * s c e) b (fun c => s c e) g) ∂stdG E =
      ∫ g, tilt2 A (fun c e => r e * s c e) b
        (fun c d => ∑ e, q e * r e * (s c e * (s c e - s d e))) g ∂stdG E := by
  have hi : ∀ e, Integrable (fun g : E → ℝ =>
      q e * (g e * tilt A (fun c e => r e * s c e) b (fun c => s c e) g)) (stdG E) := by
    intro e
    refine Integrable.const_mul ?_ _
    refine ((integrable_coord e).mul_const (∑ c ∈ A, |s c e|)).mono'
      ((continuous_apply e).mul (continuous_tilt hA _ b _)).aestronglyMeasurable
      (ae_of_all _ fun g => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (abs_tilt_le hA _ b _ g) (abs_nonneg _)
  refine ⟨integrable_finsetSum _ fun e _ => hi e, ?_⟩
  rw [integral_finsetSum _ fun e _ => hi e]
  simp only [tilt2_sum, tilt2_mul]
  rw [integral_finsetSum _ fun e _ => (tilt2_integrable hA _ b _).const_mul _]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [integral_const_mul, integral_const_mul, logSum_ibp hA s r b e, mul_assoc]

/-- The derivative in the parameter passes under the integral. -/
theorem curve_mean_deriv {A : Finset C} (hA : A.Nonempty) (s : C → E → ℝ) (b : C → ℝ)
    {r q : ℝ → E → ℝ} {Q : E → ℝ} {t : ℝ} {S : Set ℝ} (hS : S ∈ 𝓝 t)
    (hr : ∀ u ∈ S, ∀ e, HasDerivAt (fun t => r t e) (q u e) u) (hq : ∀ u ∈ S, ∀ e, |q u e| ≤ Q e) :
    HasDerivAt (fun t => ∫ g, logSum A (fun c e => r t e * s c e) b g ∂stdG E)
      (∫ g, tilt2 A (fun c e => r t e * s c e) b
        (fun c d => ∑ e, q t e * r t e * (s c e * (s c e - s d e))) g ∂stdG E) t := by
  rw [← (curve_integral hA s b (r t) (q t)).2]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := stdG E) (𝕜 := ℝ) (s := S)
    (F := fun t g => logSum A (fun c e => r t e * s c e) b g)
    (F' := fun t g => ∑ e, q t e * (g e * tilt A (fun c e => r t e * s c e) b (fun c => s c e) g))
    (bound := fun g => ∑ e, Q e * (|g e| * ∑ c ∈ A, |s c e|)) hS
    (Eventually.of_forall fun u => (logSum_contDiff hA _ b).continuous.aestronglyMeasurable)
    (logSum_integrable hA _ b) (curve_integral hA s b (r t) (q t)).1.aestronglyMeasurable
    (ae_of_all _ fun g u hu => ?_)
    (integrable_finsetSum _ fun e _ => ((integrable_coord e).mul_const _).const_mul _)
    (ae_of_all _ fun g u hu => logSum_curve_deriv hA s b (hr u hu) g)).2
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [abs_mul, abs_mul]
  exact mul_le_mul (hq u hu e) (mul_le_mul_of_nonneg_left (abs_tilt_le hA _ b _ g) (abs_nonneg _))
    (by positivity) ((abs_nonneg _).trans (hq u hu e))

/-- The derivative in a common factor `u` of the energies, and convexity. -/
theorem logSum_factor_deriv {A : Finset C} (hA : A.Nonempty) (s : C → E → ℝ) :
    ConvexOn ℝ Set.univ (fun u : ℝ => ∫ g, logSum A (fun c e => u * s c e) 0 g ∂stdG E) ∧
    ∀ u : ℝ, HasDerivAt (fun u : ℝ => ∫ g, logSum A (fun c e => u * s c e) 0 g ∂stdG E)
      (u * ∫ g, tilt2 A (fun c e => u * s c e) 0 (fun c d => ∑ e, s c e * (s c e - s d e)) g
        ∂stdG E) u := by
  constructor
  · -- each log-sum lies above its tangents
    have htan : ∀ (g : E → ℝ) (x y : ℝ), logSum A (fun c e => x * s c e) 0 g +
        (y - x) * tilt A (fun c e => x * s c e) 0 (fun c => ∑ e, s c e * g e) g ≤
          logSum A (fun c e => y * s c e) 0 g := by
      intro g x y
      have hZ := sum_wt_pos hA (fun c e => x * s c e) 0 g
      set Z := ∑ c ∈ A, wt (fun c e => x * s c e) 0 g c with hZd
      have hJ := convexOn_exp.map_sum_le (t := A) (w := fun c => wt (fun c e => x * s c e) 0 g c / Z)
        (p := fun c => (y - x) * ∑ e, s c e * g e)
        (fun c _ => div_nonneg (wt_pos _ _ g c).le hZ.le)
        (by rw [← Finset.sum_div]; exact div_self hZ.ne') fun _ _ => Set.mem_univ _
      simp only [smul_eq_mul] at hJ
      have e1 : ∑ c ∈ A, wt (fun c e => x * s c e) 0 g c / Z * ((y - x) * ∑ e, s c e * g e) =
          (y - x) * tilt A (fun c e => x * s c e) 0 (fun c => ∑ e, s c e * g e) g := by
        unfold tilt
        rw [Finset.sum_div, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by ring
      have e2 : ∑ c ∈ A, wt (fun c e => x * s c e) 0 g c / Z * Real.exp ((y - x) * ∑ e, s c e * g e) =
          (∑ c ∈ A, wt (fun c e => y * s c e) 0 g c) / Z := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [div_mul_eq_mul_div]
        congr 1
        unfold wt
        rw [← Real.exp_add]
        congr 1
        have h1 : ∀ z : ℝ, ∑ e, z * s c e * g e = z * ∑ e, s c e * g e := fun z => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by ring
        rw [h1, h1]; ring
      rw [e1, e2] at hJ
      have h2 := Real.log_le_log (Real.exp_pos _) hJ
      rw [Real.log_exp, Real.log_div (sum_wt_pos hA _ _ g).ne' hZ.ne'] at h2
      unfold logSum
      linarith
    have hi : ∀ u : ℝ, Integrable (fun g => logSum A (fun c e => u * s c e) 0 g) (stdG E) :=
      fun u => logSum_integrable hA _ 0
    refine ⟨convex_univ, fun x _ y _ α γ hα hγ hαγ => ?_⟩
    simp only [smul_eq_mul]
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hi x).const_mul α) ((hi y).const_mul γ)]
    refine integral_mono (hi _) (((hi x).const_mul α).add ((hi y).const_mul γ)) fun g => ?_
    have h1 := mul_le_mul_of_nonneg_left (htan g (α * x + γ * y) x) hα
    have h2 := mul_le_mul_of_nonneg_left (htan g (α * x + γ * y) y) hγ
    simp only
    set L := logSum A (fun c e => (α * x + γ * y) * s c e) 0 g
    set T := tilt A (fun c e => (α * x + γ * y) * s c e) 0 (fun c => ∑ e, s c e * g e) g
    have h3 : α * (L + (x - (α * x + γ * y)) * T) + γ * (L + (y - (α * x + γ * y)) * T) =
        (α + γ) * L + (α * x + γ * y) * (1 - (α + γ)) * T := by ring
    rw [hαγ] at h3
    linarith
  · intro u
    have h := curve_mean_deriv hA s 0 (r := fun t _ => t) (q := fun _ _ => 1) (Q := fun _ => 1)
      (t := u) (S := Set.univ) Filter.univ_mem (fun u _ _ => hasDerivAt_id u) fun _ _ _ => by simp
    refine h.congr_deriv ?_
    rw [← integral_const_mul]
    congr 1; funext g
    rw [← tilt2_mul]
    congr 1; funext c d
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring

/-- Interpolation of the variances of the independent Gaussian variables. -/
theorem logSum_weight_deriv {A : Finset C} (hA : A.Nonempty) (s : C → E → ℝ) (b : C → ℝ)
    (w₀ w₁ : E → ℝ) (h₀ : ∀ e, 0 ≤ w₀ e) (h₁ : ∀ e, 0 ≤ w₁ e) :
    ContinuousOn (fun t : ℝ => ∫ g, logSum A
      (fun c e => Real.sqrt ((1 - t) * w₀ e + t * w₁ e) * s c e) b g ∂stdG E) (Set.Icc 0 1) ∧
    ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun t : ℝ => ∫ g, logSum A
        (fun c e => Real.sqrt ((1 - t) * w₀ e + t * w₁ e) * s c e) b g ∂stdG E)
      (1 / 2 * ∫ g, tilt2 A (fun c e => Real.sqrt ((1 - t) * w₀ e + t * w₁ e) * s c e) b
        (fun c d => ∑ e, (w₁ e - w₀ e) * (s c e * (s c e - s d e))) g ∂stdG E) t := by
  let w : ℝ → E → ℝ := fun t e => (1 - t) * w₀ e + t * w₁ e
  have hw : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e, 0 ≤ w t e := fun t ht e =>
    add_nonneg (mul_nonneg (by linarith [ht.2]) (h₀ e)) (mul_nonneg ht.1 (h₁ e))
  constructor
  · -- continuity by domination
    have hle : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e, Real.sqrt (w t e) ≤ Real.sqrt (w₀ e + w₁ e) := by
      intro t ht e
      refine Real.sqrt_le_sqrt ?_
      have h1 := mul_nonneg ht.1 (h₀ e)
      have h2 := mul_nonneg (show 0 ≤ 1 - t by linarith [ht.2]) (h₁ e)
      simp only [w]; linarith
    have hlog : ∀ (r : C → E → ℝ) (g : E → ℝ), |logSum A r b g| ≤
        Real.log A.card + ∑ c ∈ A, |b c + ∑ e, r c e * g e| := by
      intro r g
      set X : C → ℝ := fun c => b c + ∑ e, r c e * g e
      have hZ := sum_wt_pos hA r b g
      have hcard : (1 : ℝ) ≤ A.card := by exact_mod_cast hA.card_pos
      have hS : ∀ c ∈ A, |X c| ≤ ∑ c ∈ A, |X c| := fun c hc =>
        Finset.single_le_sum (f := fun c => |X c|) (fun _ _ => abs_nonneg _) hc
      rw [abs_le]
      constructor
      · obtain ⟨c, hc⟩ := hA
        have h1 : X c ≤ logSum A r b g := by
          unfold logSum
          rw [← Real.log_exp (X c)]
          exact Real.log_le_log (Real.exp_pos _) (Finset.single_le_sum (f := fun c => wt r b g c)
            (fun c _ => (wt_pos r b g c).le) hc)
        have h2 := neg_abs_le (X c)
        have h3 := Real.log_nonneg hcard
        linarith [hS c hc]
      · unfold logSum
        have h1 : ∑ c ∈ A, wt r b g c ≤ A.card * Real.exp (∑ c ∈ A, |X c|) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum fun c hc => Real.exp_le_exp.mpr ((le_abs_self _).trans (hS c hc))
        refine (Real.log_le_log hZ h1).trans (le_of_eq ?_)
        rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]
    refine continuousOn_of_dominated (bound := fun g => Real.log A.card + ∑ c ∈ A,
        (|b c| + ∑ e, Real.sqrt (w₀ e + w₁ e) * |s c e| * |g e|))
      (fun t _ => (logSum_contDiff hA _ b).continuous.aestronglyMeasurable)
      (fun t ht => ae_of_all _ fun g => ?_) ?_ (ae_of_all _ fun g => ?_)
    · refine (hlog _ g).trans (add_le_add_right (Finset.sum_le_sum fun c _ => ?_) _)
      refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hle t ht e) (abs_nonneg _))
        (abs_nonneg _)
    · exact (integrable_const _).add (integrable_finsetSum _ fun c _ => (integrable_const _).add
        (integrable_finsetSum _ fun e _ => (integrable_coord e).const_mul _))
    · refine Continuous.continuousOn ?_
      unfold logSum
      refine Continuous.log ?_ fun t => (sum_wt_pos hA _ b g).ne'
      unfold wt
      fun_prop
  · intro t ht
    let q : ℝ → E → ℝ := fun u e => (w₁ e - w₀ e) / (2 * Real.sqrt (w u e))
    -- at an inner time a variance vanishes only if both ends vanish
    have hzero : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ e, w u e = 0 → w₀ e = 0 ∧ w₁ e = 0 := by
      intro u hu e h
      have h1 := mul_nonneg (show 0 ≤ 1 - u by linarith [hu.2]) (h₀ e)
      have h2 := mul_nonneg hu.1.le (h₁ e)
      simp only [w] at h
      have h3 : (1 - u) * w₀ e = 0 := by linarith
      have h4 : u * w₁ e = 0 := by linarith
      exact ⟨(mul_eq_zero.mp h3).resolve_left (by linarith [hu.2]),
        (mul_eq_zero.mp h4).resolve_left hu.1.ne'⟩
    set m : ℝ := min (t / 2) ((1 - t) / 2) with hm
    have hm0 : 0 < m := lt_min (by linarith [ht.1]) (by linarith [ht.2])
    set S : Set ℝ := Set.Ioo (t / 2) ((1 + t) / 2) with hS
    have hSn : S ∈ 𝓝 t := Ioo_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
    have hS1 : ∀ u ∈ S, u ∈ Set.Ioo (0 : ℝ) 1 := fun u hu =>
      ⟨by linarith [hu.1, ht.1], by linarith [hu.2, ht.2]⟩
    have h := curve_mean_deriv hA s b (r := fun t e => Real.sqrt ((1 - t) * w₀ e + t * w₁ e)) (q := q)
      (Q := fun e => |w₁ e - w₀ e| / (2 * Real.sqrt (m * (w₀ e + w₁ e)))) hSn
      (fun u hu e => ?_) fun u hu e => ?_
    · refine h.congr_deriv ?_
      rw [← integral_const_mul]
      congr 1; funext g
      rw [← tilt2_mul]
      congr 1; funext c d
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      have h1 : q t e * Real.sqrt (w t e) = 1 / 2 * (w₁ e - w₀ e) := by
        by_cases hz : w t e = 0
        · obtain ⟨h2, h3⟩ := hzero t ht e hz
          simp [q, h2, h3]
        · have h2 : Real.sqrt (w t e) ≠ 0 :=
            (Real.sqrt_pos.mpr ((hw t ⟨ht.1.le, ht.2.le⟩ e).lt_of_ne' hz)).ne'
          simp only [q]; field_simp
      change q t e * Real.sqrt (w t e) * _ = _
      rw [h1]; ring
    · by_cases hz : w u e = 0
      · obtain ⟨h2, h3⟩ := hzero u (hS1 u hu) e hz
        have h4 : (fun t : ℝ => Real.sqrt ((1 - t) * w₀ e + t * w₁ e)) = fun _ => 0 := by
          funext t; simp [h2, h3]
        rw [h4]
        simpa [q, h2, h3] using hasDerivAt_const u (0 : ℝ)
      · have h2 : HasDerivAt (fun t : ℝ => (1 - t) * w₀ e + t * w₁ e) (w₁ e - w₀ e) u := by
          have h3 := (((hasDerivAt_id u).const_sub 1).mul_const (w₀ e)).add
            ((hasDerivAt_id u).mul_const (w₁ e))
          refine h3.congr_deriv ?_
          ring
        exact h2.sqrt hz
    · simp only [q]
      rw [abs_div, abs_of_nonneg (show 0 ≤ 2 * Real.sqrt (w u e) by positivity)]
      by_cases hz : w₀ e + w₁ e = 0
      · have h2 : w₀ e = 0 := by linarith [h₀ e, h₁ e]
        have h3 : w₁ e = 0 := by linarith [h₀ e, h₁ e]
        simp [h2, h3]
      · have h2 : 0 < w₀ e + w₁ e := (add_nonneg (h₀ e) (h₁ e)).lt_of_ne' hz
        have h3 : m * (w₀ e + w₁ e) ≤ w u e := by
          have h4 : m ≤ 1 - u := (min_le_right _ _).trans (by linarith [hu.2])
          have h5 : m ≤ u := (min_le_left _ _).trans hu.1.le
          have h6 := mul_le_mul_of_nonneg_right h4 (h₀ e)
          have h7 := mul_le_mul_of_nonneg_right h5 (h₁ e)
          simp only [w]; linarith
        have h4 : 0 < Real.sqrt (m * (w₀ e + w₁ e)) := Real.sqrt_pos.mpr (by positivity)
        gcongr

end SpinGlass
