-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.MomCov

/-! Concentration of functions with bounded gradient under the standard Gaussian law. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass

namespace MomConc
variable {E : Type} [Fintype E]

/-- Exponential moments of the sum of the absolute values. -/
theorem integrable_exp_abs (c : ℝ) : Integrable (fun g : E → ℝ => Real.exp (c * ∑ e, |g e|)) (stdG E) := by
  have h1 : Integrable (fun x : ℝ => Real.exp (c * |x|)) (gaussianReal 0 1) :=
    integrable_exp_mul_abs (X := fun x : ℝ => x) (integrable_exp_mul_gaussianReal c)
      (integrable_exp_mul_gaussianReal (-c))
  have h2 := Integrable.fintype_prod (μ := fun _ : E => gaussianReal 0 1)
    (f := fun _ (x : ℝ) => Real.exp (c * |x|)) fun _ => h1
  refine h2.congr (ae_of_all _ fun g => ?_)
  simp only
  rw [← Real.exp_sum, Finset.mul_sum]

/-- The exponential moment of a linear function. -/
theorem integral_exp_linear (c : E → ℝ) :
    ∫ g, Real.exp (∑ e, c e * g e) ∂stdG E = Real.exp (∑ e, c e ^ 2 / 2) := by
  simp only [Real.exp_sum]
  have h1 := integral_fintype_prod_eq_prod (μ := fun _ : E => gaussianReal 0 1)
    fun e (x : ℝ) => Real.exp (c e * x)
  have h2 : ∀ e, ∫ x : ℝ, Real.exp (c e * x) ∂gaussianReal 0 1 = Real.exp (c e ^ 2 / 2) := by
    intro e
    have h3 := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (c e)
    simpa [mgf] using h3
  simp only [h2] at h1
  exact h1

variable [DecidableEq E]

/-- The rotated first and second halves of a Gaussian vector of double length. -/
def rotL (θ : ℝ) (z : E ⊕ E → ℝ) (e : E) : ℝ := Real.cos θ * z (.inl e) + Real.sin θ * z (.inr e)
def rotR (θ : ℝ) (z : E ⊕ E → ℝ) (e : E) : ℝ := -Real.sin θ * z (.inl e) + Real.cos θ * z (.inr e)

/-- Rotations keep the standard Gaussian law. -/
theorem rot_law (θ : ℝ) :
    (stdG (E ⊕ E)).map (fun z => Sum.elim (rotL θ z) (rotR θ z)) = stdG (E ⊕ E) := by
  let s : E ⊕ E → E ⊕ E → ℝ := Sum.elim
    (fun e => Sum.elim (fun e' => if e = e' then Real.cos θ else 0) fun e' => if e = e' then Real.sin θ else 0)
    (fun e => Sum.elim (fun e' => if e = e' then -Real.sin θ else 0) fun e' => if e = e' then Real.cos θ else 0)
  let s' : E ⊕ E → E ⊕ E → ℝ := fun k k' => if k = k' then 1 else 0
  have hcov : ∀ c d, ∑ k, s c k * s d k = ∑ k, s' c k * s' d k := by
    have hcs := Real.cos_sq_add_sin_sq θ
    rintro (c | c) (d | d) <;>
      simp only [s, s', Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul, mul_ite,
        mul_zero, one_mul, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ite_false, Finset.sum_const_zero, add_zero,
        zero_add] <;>
      by_cases h : c = d <;> simp [h, eq_comm] <;> nlinarith
  have h := gauss_cov_law s s' hcov
  have e1 : (fun (z : E ⊕ E → ℝ) k => ∑ k', s k k' * z k') =
      fun z => Sum.elim (rotL θ z) (rotR θ z) := by
    funext z k
    rcases k with e | e <;> simp [s, rotL, rotR, Fintype.sum_sum_type]
  have e2 : (fun (z : E ⊕ E → ℝ) k => ∑ k', s' k k' * z k') = id := by
    funext z k; simp [s']
  rw [e1, e2, Measure.map_id] at h
  exact h

/-- Iterated integration over the two halves. -/
theorem integral_halves {Φ : (E → ℝ) → (E → ℝ) → ℝ}
    (hΦ : Integrable (fun p : (E → ℝ) × (E → ℝ) => Φ p.1 p.2) ((stdG E).prod (stdG E))) :
    ∫ z, Φ (fun e => z (.inl e)) (fun e => z (.inr e)) ∂stdG (E ⊕ E) =
      ∫ x, ∫ y, Φ x y ∂stdG E ∂stdG E := by
  have h := measurePreserving_sumPiEquivProdPi (X := fun _ : E ⊕ E => ℝ) fun _ => gaussianReal 0 1
  have h1 := h.integral_comp' (g := fun p : (E → ℝ) × (E → ℝ) => Φ p.1 p.2)
  rw [← integral_prod _ hΦ]
  exact h1

theorem fderiv_eq_sum (F : (E → ℝ) → ℝ) (x v : E → ℝ) : fderiv ℝ F x v = ∑ e, pd e F x * v e := by
  have h : v = ∑ e, v e • (Pi.single e (1 : ℝ) : E → ℝ) := by
    funext e; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h]
  rw [map_sum]
  exact Finset.sum_congr rfl fun e _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl

/-! ### Functions with bounded partial derivatives -/

variable {F : (E → ℝ) → ℝ} {B : ℝ}

theorem continuous_pd (hF : ContDiff ℝ 1 F) (e : E) : Continuous (pd e F) :=
  (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem abs_grad_le (hpd : ∀ e g, |pd e F g| ≤ B) (x v : E → ℝ) :
    |∑ e, pd e F x * v e| ≤ B * ∑ e, |v e| := by
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hpd e x) (abs_nonneg _)

theorem linear_growth (hF : ContDiff ℝ 1 F) (hpd : ∀ e g, |pd e F g| ≤ B) (g : E → ℝ) :
    |F g| ≤ |F 0| + B * ∑ e, |g e| := by
  have hd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun s : ℝ => F (s • g))
      (∑ e, pd e F (s • g) * g e) (Set.Icc 0 1) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ => s • g) g s := by
      simpa using (hasDerivAt_id s).smul_const g
    have h2 := (hF.differentiable one_ne_zero (s • g)).hasFDerivAt.comp_hasDerivAt s h1
    rw [fderiv_eq_sum] at h2
    exact h2.hasDerivWithinAt
  have h3 := norm_image_sub_le_of_norm_deriv_le_segment_01' hd fun s _ => abs_grad_le hpd _ g
  simp only [one_smul, zero_smul, Real.norm_eq_abs] at h3
  linarith [abs_sub_abs_le_abs_sub (F g) (F 0)]

theorem exp_integrable (hF : ContDiff ℝ 1 F) (hpd : ∀ e g, |pd e F g| ≤ B) (t : ℝ) :
    Integrable (fun g => Real.exp (t * F g)) (stdG E) := by
  refine ((integrable_exp_abs (E := E) (|t| * B)).const_mul (Real.exp (|t| * |F 0|))).mono'
    (Real.continuous_exp.comp (continuous_const.mul hF.continuous)).aestronglyMeasurable
    (ae_of_all _ fun g => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
  rw [abs_mul]
  have := mul_le_mul_of_nonneg_left (linear_growth hF hpd g) (abs_nonneg t)
  linarith

theorem self_integrable (hF : ContDiff ℝ 1 F) (hpd : ∀ e g, |pd e F g| ≤ B) :
    Integrable F (stdG E) := by
  refine ((integrable_const |F 0|).add (integrable_exp_abs (E := E) B)).mono'
    hF.continuous.aestronglyMeasurable (ae_of_all _ fun g => ?_)
  have h1 := Real.add_one_le_exp (B * ∑ e, |g e|)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  linarith [linear_growth hF hpd g]

/-! ### The rotation path from one half to the other -/

/-- The derivative of `F` along the rotation. -/
def rotG (F : (E → ℝ) → ℝ) (θ : ℝ) (z : E ⊕ E → ℝ) : ℝ := ∑ e, pd e F (rotL θ z) * rotR θ z e

theorem continuous_rotG (hF : ContDiff ℝ 1 F) {X : Type} [TopologicalSpace X] {θ : X → ℝ}
    {z : X → E ⊕ E → ℝ} (hθ : Continuous θ) (hz : Continuous z) :
    Continuous fun x => rotG F (θ x) (z x) := by
  have hz' : ∀ k, Continuous fun x => z x k := fun k => (continuous_apply k).comp hz
  have hL : Continuous fun x => rotL (θ x) (z x) := by
    refine continuous_pi fun e => ?_
    unfold rotL
    exact ((Real.continuous_cos.comp hθ).mul (hz' _)).add ((Real.continuous_sin.comp hθ).mul (hz' _))
  have hR : ∀ e, Continuous fun x => rotR (θ x) (z x) e := by
    intro e
    unfold rotR
    exact ((Real.continuous_sin.comp hθ).neg.mul (hz' _)).add
      ((Real.continuous_cos.comp hθ).mul (hz' _))
  unfold rotG
  exact continuous_finsetSum _ fun e _ => ((continuous_pd hF e).comp hL).mul (hR e)

/-- The exponent on the unit interval. -/
theorem continuous_rotExp (hF : ContDiff ℝ 1 F) (t : ℝ) {X : Type} [TopologicalSpace X] {s : X → ℝ}
    {z : X → E ⊕ E → ℝ} (hs : Continuous s) (hz : Continuous z) :
    Continuous fun x => t * (Real.pi / 2 * rotG F (Real.pi / 2 * s x) (z x)) :=
  continuous_const.mul (continuous_const.mul (continuous_rotG hF (continuous_const.mul hs) hz))

theorem abs_rotG_le (hB : 0 ≤ B) (hpd : ∀ e g, |pd e F g| ≤ B) (θ : ℝ) (z : E ⊕ E → ℝ) :
    |rotG F θ z| ≤ B * ∑ k, |z k| := by
  refine (abs_grad_le hpd _ _).trans (mul_le_mul_of_nonneg_left ?_ hB)
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  unfold rotR
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_neg]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one θ)
  · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one θ)

/-- The uniform law on the unit interval. -/
def unitLaw : Measure ℝ := volume.restrict (Set.Ioc 0 1)

instance : IsProbabilityMeasure unitLaw := ⟨by simp [unitLaw]⟩

theorem rot_path (hF : ContDiff ℝ 1 F) (z : E ⊕ E → ℝ) :
    F (fun e => z (.inr e)) - F (fun e => z (.inl e)) =
      ∫ s, Real.pi / 2 * rotG F (Real.pi / 2 * s) z ∂unitLaw := by
  set a : ℝ := Real.pi / 2 with ha
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s => F (rotL (a * s) z)) (a * rotG F (a * s) z) s := by
    intro s _
    have h0 : HasDerivAt (fun s : ℝ => a * s) a s := by
      simpa using (hasDerivAt_id s).const_mul a
    have h1 : HasDerivAt (fun s => rotL (a * s) z) (fun e => a * rotR (a * s) z e) s := by
      refine hasDerivAt_pi.mpr fun e => ?_
      have h2 := (h0.cos.mul_const (z (.inl e))).add (h0.sin.mul_const (z (.inr e)))
      refine h2.congr_deriv ?_
      unfold rotR; ring
    have h3 := (hF.differentiable one_ne_zero (rotL (a * s) z)).hasFDerivAt.comp_hasDerivAt s h1
    rw [fderiv_eq_sum] at h3
    refine h3.congr_deriv ?_
    unfold rotG
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  have hc : Continuous fun s => a * rotG F (a * s) z := continuous_const.mul
    (continuous_rotG hF (continuous_const.mul continuous_id) continuous_const)
  have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one] at h4
  have e1 : rotL (a * 1) z = fun e => z (.inr e) := by funext e; simp [rotL, ha]
  have e0 : rotL (a * 0) z = fun e => z (.inl e) := by funext e; simp [rotL]
  rw [e1, e0] at h4
  exact h4.symm

/-- Jensen's inequality along the path. -/
theorem rot_jensen (hF : ContDiff ℝ 1 F) (t : ℝ) (z : E ⊕ E → ℝ) :
    Real.exp (t * (F (fun e => z (.inr e)) - F (fun e => z (.inl e)))) ≤
      ∫ s, Real.exp (t * (Real.pi / 2 * rotG F (Real.pi / 2 * s) z)) ∂unitLaw := by
  have hc : Continuous fun s : ℝ => t * (Real.pi / 2 * rotG F (Real.pi / 2 * s) z) :=
    continuous_rotExp hF t continuous_id continuous_const
  have hi : ∀ {f : ℝ → ℝ}, Continuous f → Integrable f unitLaw := fun hf =>
    (hf.integrableOn_Icc (a := 0) (b := 1)).mono_set Set.Ioc_subset_Icc_self
  have h1 := convexOn_exp.map_integral_le (μ := unitLaw) Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun s => Set.mem_univ _) (hi hc) (hi (Real.continuous_exp.comp hc))
  rw [integral_const_mul, ← rot_path hF] at h1
  exact h1

theorem exp_rotG_le (hB : 0 ≤ B) (hpd : ∀ e g, |pd e F g| ≤ B) (t θ : ℝ) (z : E ⊕ E → ℝ) :
    Real.exp (t * (Real.pi / 2 * rotG F θ z)) ≤
      Real.exp (|t| * (Real.pi / 2) * B * ∑ k, |z k|) := by
  have ha0 : 0 < Real.pi / 2 := by positivity
  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
  rw [abs_mul, abs_mul, abs_of_pos ha0]
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_rotG_le hB hpd θ z) ha0.le)
    (abs_nonneg t)
  linarith

/-- The weight of a pair of independent copies at one time of the path. -/
def rotE (F : (E → ℝ) → ℝ) (r : ℝ) (x y : E → ℝ) : ℝ := Real.exp (∑ e, (r * pd e F x) * y e)

theorem continuous_rotE (hF : ContDiff ℝ 1 F) (r : ℝ) {X : Type} [TopologicalSpace X]
    {x y : X → E → ℝ} (hx : Continuous x) (hy : Continuous y) :
    Continuous fun w => rotE F r (x w) (y w) := by
  unfold rotE
  exact Real.continuous_exp.comp (continuous_finsetSum _ fun e _ => (continuous_const.mul
    ((continuous_pd hF e).comp hx)).mul ((continuous_apply e).comp hy))

theorem rotE_integrable (hF : ContDiff ℝ 1 F) (hpd : ∀ e g, |pd e F g| ≤ B) (r : ℝ) :
    Integrable (fun p : (E → ℝ) × (E → ℝ) => rotE F r p.1 p.2) ((stdG E).prod (stdG E)) := by
  refine ((integrable_exp_abs (E := E) (|r| * B)).comp_snd (stdG E)).mono'
    (continuous_rotE hF r continuous_fst continuous_snd).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  unfold rotE
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
  have h3 : ∑ e, r * pd e F p.1 * p.2 e = r * ∑ e, pd e F p.1 * p.2 e := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by ring
  rw [h3, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_grad_le hpd _ _) (abs_nonneg _)

/-- One time of the path: by rotation invariance the law does not depend on it. -/
theorem rot_time (hF : ContDiff ℝ 1 F) {V : ℝ} (hV : ∀ g, ∑ e, pd e F g ^ 2 ≤ V) (hV0 : 0 ≤ V)
    (hpd : ∀ e g, |pd e F g| ≤ B) (t θ : ℝ) :
    ∫ z, Real.exp (t * (Real.pi / 2 * rotG F θ z)) ∂stdG (E ⊕ E) ≤ Real.exp (2 * t ^ 2 * V) := by
  set r : ℝ := t * (Real.pi / 2) with hr
  have h1 : ∀ z, Real.exp (t * (Real.pi / 2 * rotG F θ z)) = rotE F r (rotL θ z) (rotR θ z) := by
    intro z
    unfold rotE rotG
    rw [Finset.mul_sum, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun e _ => by rw [hr]; ring
  have hmeas : Measurable fun z : E ⊕ E → ℝ => Sum.elim (rotL θ z) (rotR θ z) := by
    refine Measurable.of_eval fun k => ?_
    rcases k with e | e
    · exact ((measurable_const.mul (measurable_pi_apply _)).add
        (measurable_const.mul (measurable_pi_apply _)))
    · exact ((measurable_const.mul (measurable_pi_apply _)).add
        (measurable_const.mul (measurable_pi_apply _)))
  have hc : Continuous fun z : E ⊕ E → ℝ => rotE F r (fun e => z (.inl e)) (fun e => z (.inr e)) :=
    continuous_rotE hF r (continuous_pi fun e => continuous_apply _)
      (continuous_pi fun e => continuous_apply _)
  have h2 : ∫ z, rotE F r (rotL θ z) (rotR θ z) ∂stdG (E ⊕ E) =
      ∫ z, rotE F r (fun e => z (.inl e)) (fun e => z (.inr e)) ∂stdG (E ⊕ E) := by
    conv_rhs => rw [← rot_law θ]
    rw [integral_map hmeas.aemeasurable hc.aestronglyMeasurable]
    rfl
  have hi := rotE_integrable hF hpd r
  simp only [h1]
  rw [h2, integral_halves hi]
  have h4 : ∀ x, ∫ y, rotE F r x y ∂stdG E ≤ Real.exp (2 * t ^ 2 * V) := by
    intro x
    unfold rotE
    rw [integral_exp_linear]
    refine Real.exp_le_exp.mpr ?_
    have h5 : ∑ e, (r * pd e F x) ^ 2 / 2 = r ^ 2 / 2 * ∑ e, pd e F x ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by ring
    have h6 : r ^ 2 ≤ t ^ 2 * 4 := by
      have h7 : (Real.pi / 2) ^ 2 ≤ 4 := by nlinarith [Real.pi_le_four, Real.pi_pos]
      rw [hr, mul_pow]
      exact mul_le_mul_of_nonneg_left h7 (sq_nonneg _)
    rw [h5]
    calc _ ≤ r ^ 2 / 2 * V := mul_le_mul_of_nonneg_left (hV x) (by positivity)
      _ ≤ t ^ 2 * 4 / 2 * V := mul_le_mul_of_nonneg_right (by linarith) hV0
      _ = _ := by ring
  calc _ ≤ ∫ _x : E → ℝ, Real.exp (2 * t ^ 2 * V) ∂stdG E :=
        integral_mono hi.integral_prod_left (integrable_const _) h4
    _ = _ := by simp

theorem rot_integrable (hF : ContDiff ℝ 1 F) (hB : 0 ≤ B) (hpd : ∀ e g, |pd e F g| ≤ B) (t : ℝ) :
    Integrable (fun p : (E ⊕ E → ℝ) × ℝ =>
      Real.exp (t * (Real.pi / 2 * rotG F (Real.pi / 2 * p.2) p.1))) ((stdG (E ⊕ E)).prod unitLaw) := by
  have hc : Continuous fun p : (E ⊕ E → ℝ) × ℝ =>
      t * (Real.pi / 2 * rotG F (Real.pi / 2 * p.2) p.1) :=
    continuous_rotExp hF t continuous_snd continuous_fst
  have hd : Integrable (fun p : (E ⊕ E → ℝ) × ℝ =>
      Real.exp (|t| * (Real.pi / 2) * B * ∑ k, |p.1 k|)) ((stdG (E ⊕ E)).prod unitLaw) :=
    (integrable_exp_abs (E := E ⊕ E) (|t| * (Real.pi / 2) * B)).comp_fst unitLaw
  refine hd.mono' (Real.continuous_exp.comp hc).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact exp_rotG_le hB hpd t _ p.1

/-- The exponential moment of the difference of two independent copies. -/
theorem two_copies (hF : ContDiff ℝ 1 F) {V : ℝ} (hV : ∀ g, ∑ e, pd e F g ^ 2 ≤ V) (hV0 : 0 ≤ V)
    (hB : 0 ≤ B) (hpd : ∀ e g, |pd e F g| ≤ B) (t : ℝ) :
    ∫ z : E ⊕ E → ℝ, Real.exp (t * (F (fun e => z (.inr e)) - F (fun e => z (.inl e))))
      ∂stdG (E ⊕ E) ≤ Real.exp (2 * t ^ 2 * V) := by
  have hprod := rot_integrable hF hB hpd t
  calc _ ≤ ∫ z, ∫ s, Real.exp (t * (Real.pi / 2 * rotG F (Real.pi / 2 * s) z)) ∂unitLaw
          ∂stdG (E ⊕ E) :=
        integral_mono_of_nonneg (ae_of_all _ fun z => (Real.exp_pos _).le)
          hprod.integral_prod_left (ae_of_all _ (rot_jensen hF t))
    _ = ∫ s, ∫ z, Real.exp (t * (Real.pi / 2 * rotG F (Real.pi / 2 * s) z)) ∂stdG (E ⊕ E)
          ∂unitLaw := integral_integral_swap hprod
    _ ≤ ∫ _s, Real.exp (2 * t ^ 2 * V) ∂unitLaw :=
        integral_mono hprod.integral_prod_right (integrable_const _)
          fun s => rot_time hF hV hV0 hpd t _
    _ = _ := by simp

end MomConc

open MomConc in
/-- A `C¹` function whose gradient has square at most `V` is sub-Gaussian. -/
theorem gauss_conc {E : Type} [Fintype E] [DecidableEq E] {F : (E → ℝ) → ℝ} {V : ℝ}
    (hF : ContDiff ℝ 1 F) (hV : ∀ g, ∑ e, pd e F g ^ 2 ≤ V) :
    Integrable F (stdG E) ∧ ∀ t : ℝ, Integrable (fun g => Real.exp (t * F g)) (stdG E) ∧
      ∫ g, Real.exp (t * (F g - ∫ g', F g' ∂stdG E)) ∂stdG E ≤ Real.exp (2 * t ^ 2 * V) := by
  have hV0 : 0 ≤ V := (Finset.sum_nonneg fun e _ => sq_nonneg _).trans (hV 0)
  have hpd : ∀ e g, |pd e F g| ≤ Real.sqrt V := fun e g => by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ((Finset.single_le_sum (f := fun e => pd e F g ^ 2)
      (fun e _ => sq_nonneg _) (Finset.mem_univ e)).trans (hV g))
  have hexp := exp_integrable hF hpd
  have hint := self_integrable hF hpd
  refine ⟨hint, fun t => ⟨hexp t, ?_⟩⟩
  have htwo := two_copies hF hV hV0 (Real.sqrt_nonneg V) hpd t
  have hpairi : Integrable (fun p : (E → ℝ) × (E → ℝ) => Real.exp (t * (F p.2 - F p.1)))
      ((stdG E).prod (stdG E)) := by
    refine ((hexp (-t)).mul_prod (hexp t)).congr (ae_of_all _ fun p => ?_)
    simp only
    rw [← Real.exp_add]; congr 1; ring
  rw [integral_halves (Φ := fun x y => Real.exp (t * (F y - F x))) hpairi] at htwo
  refine le_trans ?_ htwo
  rw [integral_integral_swap hpairi]
  -- Jensen's inequality in the copy
  have hside : ∀ y, Integrable (fun x => Real.exp (t * (F y - F x))) (stdG E) := by
    intro y
    refine ((hexp (-t)).const_mul (Real.exp (t * F y))).congr (ae_of_all _ fun x => ?_)
    simp only
    rw [← Real.exp_add]; congr 1; ring
  refine integral_mono ?_ hpairi.integral_prod_right fun y => ?_
  · refine ((hexp t).const_mul (Real.exp (-(t * ∫ g, F g ∂stdG E)))).congr (ae_of_all _ fun x => ?_)
    simp only
    rw [← Real.exp_add]; congr 1; ring
  · have h1 := convexOn_exp.map_integral_le (μ := stdG E) Real.continuous_exp.continuousOn
      isClosed_univ (ae_of_all _ fun x => Set.mem_univ _)
      (((integrable_const (F y)).sub hint).const_mul t) (hside y)
    have h2 : ∫ x, t * (F y - F x) ∂stdG E = t * (F y - ∫ g, F g ∂stdG E) := by
      rw [integral_const_mul, integral_sub (integrable_const _) hint]; simp
    simp only [Pi.sub_apply] at h1
    rw [h2] at h1
    exact h1

end SpinGlass
