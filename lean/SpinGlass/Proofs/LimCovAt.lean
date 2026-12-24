-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimDefs
public import SpinGlass.Proofs.MomCov

/-! The fields at one site are Gaussian and independent of the other couplings. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Cav

variable (β : ℝ) (N : Network) (u : Site N)

/-- The covariance without the entry at `u`. -/
private theorem covAt_eq {ι : Type} (σ : ι → Spin N) (i j : ι) :
    covAt β N u σ i j = β ^ 2 * ∑ y, (if y = u then 0 else N.S u y) *
      (signVal (σ i y) * signVal (σ j y)) := by
  unfold covAt siteOverlap
  have h : ∀ y, N.S u y * (signVal (σ i y) * signVal (σ j y)) =
      (if y = u then 0 else N.S u y) * (signVal (σ i y) * signVal (σ j y)) +
        if y = u then N.S u u * (signVal (σ i u) * signVal (σ j u)) else 0 := by
    intro y
    by_cases h : y = u
    · subst h; simp
    · simp [h]
  rw [Finset.sum_congr rfl fun y _ => h y, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

private theorem cut_nonneg (y : Site N) : 0 ≤ if y = u then 0 else N.S u y := by
  split_ifs
  exacts [le_rfl, N.nonneg _ _]

theorem covAt_posSemidef {ι : Type} [Fintype ι] (σ : ι → Spin N) :
    (covAt β N u σ).PosSemidef := by
  classical
  let A : Matrix ι (Site N) ℝ := fun i y => β * (Real.sqrt (if y = u then 0 else N.S u y) *
    signVal (σ i y))
  have h : covAt β N u σ = A * A.conjTranspose := by
    ext i j
    rw [covAt_eq, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hs := Real.mul_self_sqrt (cut_nonneg N u y)
    rw [Matrix.conjTranspose_apply, star_trivial]
    simp only [A]
    linear_combination (-(β ^ 2 * (signVal (σ i y) * signVal (σ j y)))) * hs
  rw [h]
  exact Matrix.posSemidef_self_mul_conjTranspose A

theorem abs_covAt_le {ι : Type} (σ : ι → Spin N) (i j : ι) : |covAt β N u σ i j| ≤ β ^ 2 := by
  rw [covAt_eq, abs_mul, abs_of_nonneg (sq_nonneg β)]
  refine mul_le_of_le_one_right (sq_nonneg β) ?_
  rw [← N.row u]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [abs_mul, abs_mul, abs_signVal, abs_signVal, mul_one, mul_one,
    abs_of_nonneg (cut_nonneg N u y)]
  split_ifs
  exacts [N.nonneg _ _, le_rfl]

/-- The coefficients of the field at `u`. -/
private def fc (τ : Spin N) (e : Site N × Site N) : ℝ :=
  if e.1 = u ∨ e.2 = u then signVal (τ u) * coef (I := Unit) β N (fun _ => τ) e else 0

private theorem fieldAt_eq (g : Noise N) (τ : Spin N) :
    fieldAt β N u g τ = ∑ e, fc β N u τ e * g e := by
  unfold fieldAt
  rw [energy_eq_coef, energy_eq_coef, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold mask fc
  split_ifs <;> ring

private theorem fc_cov {ι : Type} (σ : ι → Spin N) (i j : ι) :
    ∑ e, fc β N u (σ i) e * fc β N u (σ j) e = covAt β N u σ i j := by
  let p : Site N → ℝ := fun y => β ^ 2 * (N.S u y * (signVal (σ i y) * signVal (σ j y)))
  have hf : ∀ (τ : Spin N) (x y : Site N), coef (I := Unit) β N (fun _ => τ) (x, y) =
      if x < y then Real.sqrt (N.S x y) * (β * (signVal (τ x) * signVal (τ y))) else 0 := by
    intro τ x y
    unfold coef pairSum
    split_ifs <;> simp
  have key : ∀ x y : Site N, fc β N u (σ i) (x, y) * fc β N u (σ j) (x, y) =
      (if x = u then (if u < y then p y else 0) else 0) +
        (if y = u then (if x < u then p x else 0) else 0) := by
    intro x y
    simp only [fc, hf]
    have hi := signVal_sq (σ i u)
    have hj := signVal_sq (σ j u)
    by_cases hx : x = u
    · subst hx
      by_cases hy : x < y
      · have hs := Real.mul_self_sqrt (N.nonneg x y)
        simp only [true_or, ite_true, hy, hy.ne', ite_false, add_zero, p]
        calc _ = β ^ 2 * (signVal (σ i x) * signVal (σ i x)) * (signVal (σ j x) * signVal (σ j x)) *
              (Real.sqrt (N.S x y) * Real.sqrt (N.S x y)) *
                (signVal (σ i y) * signVal (σ j y)) := by ring
          _ = _ := by rw [hi, hj, hs]; ring
      · simp [hy]
    · by_cases hy : y = u
      · subst hy
        by_cases hxy : x < y
        · have hs := Real.mul_self_sqrt (N.nonneg x y)
          simp only [or_true, ite_true, hxy, hx, ite_false, zero_add, p]
          rw [N.symm y x]
          calc _ = β ^ 2 * (signVal (σ i y) * signVal (σ i y)) *
                (signVal (σ j y) * signVal (σ j y)) *
                (Real.sqrt (N.S x y) * Real.sqrt (N.S x y)) *
                  (signVal (σ i x) * signVal (σ j x)) := by ring
            _ = _ := by rw [hi, hj, hs]; ring
        · simp [hxy, hx]
      · simp [hx, hy]
  rw [Fintype.sum_prod_type]
  simp only [key, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun x y => if x = u then (if u < y then p y else 0) else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← Finset.sum_add_distrib, covAt_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rcases lt_trichotomy y u with h | h | h
  · simp [h, h.not_gt, h.ne, p]
  · subst h; simp
  · simp [h, h.not_gt, h.ne', p]

private theorem int_exp_abs {E : Type} [Fintype E] (c : ℝ) :
    Integrable (fun g : E → ℝ => Real.exp (c * ∑ e, |g e|)) (stdG E) := by
  have h : ∀ e : E, Integrable (fun x : ℝ => Real.exp (c * |x|)) (gaussianReal 0 1) := fun _ =>
    integrable_exp_mul_abs (integrable_exp_mul_gaussianReal c)
      (integrable_exp_mul_gaussianReal (-c))
  have h2 := Integrable.fintype_prod (μ := fun _ : E => gaussianReal 0 1) h
  refine h2.congr (Eventually.of_forall fun g => ?_)
  simp only [Finset.mul_sum, Real.exp_sum]

/-- A function with exponential growth of linear functions of Gaussian variables. -/
private theorem int_tail {ι E : Type} [Fintype ι] [Fintype E] (R : ι → E → ℝ)
    {Φ : (ι → ℝ) → ℝ} (hΦ : Continuous Φ) (hb : Tail Φ) :
    Integrable (fun x : E → ℝ => Φ fun i => ∑ e, R i e * x e) (stdG E) := by
  obtain ⟨D, hD⟩ := hb
  have hc : Continuous fun x : E → ℝ => Φ fun i => ∑ e, R i e * x e :=
    hΦ.comp (continuous_pi fun i => continuous_finsetSum _ fun e _ =>
      continuous_const.mul (continuous_apply e))
  have hD0 : 0 ≤ D := by
    have := (abs_nonneg _).trans (hD 0)
    simpa using this
  set B : ℝ := ∑ i, ∑ e, |R i e| with hB
  refine ((int_exp_abs (E := E) (D * B)).const_mul D).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  refine (hD _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hD0)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hD0
  rw [hB, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun e => |x e|) (fun e _ => abs_nonneg _) (Finset.mem_univ e))
    (abs_nonneg _)

open scoped MatrixOrder in
/-- A Gaussian vector as a linear function of independent variables. -/
private theorem gaussMean_eq {ι : Type} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) : ∃ R : ι → ι → ℝ, (∀ i j, ∑ k, R i k * R j k = Q i j) ∧
      ∀ Φ : (ι → ℝ) → ℝ, Continuous Φ →
        gaussMean Q Φ = ∫ x, Φ (fun i => ∑ j, R i j * x j) ∂stdG ι := by
  refine ⟨fun i j => CFC.sqrt Q i j, fun i j => ?_, fun Φ hΦ => ?_⟩
  · have h1 : CFC.sqrt Q * CFC.sqrt Q = Q := CFC.sqrt_mul_sqrt_self Q hQ.nonneg
    have h2 : (CFC.sqrt Q).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian
    have h3 := congrFun (congrFun h1 i) j
    rw [Matrix.mul_apply] at h3
    rw [← h3]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := h2.apply j k
    simp only [star_trivial] at this
    rw [this]
  · have hc : Continuous fun z : EuclideanSpace ℝ ι => Φ fun i => z i :=
      hΦ.comp (continuous_pi fun i => by fun_prop)
    have hm : Measurable fun x : EuclideanSpace ℝ ι =>
        (0 : EuclideanSpace ℝ ι) + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Q) x := by fun_prop
    unfold gaussMean multivariateGaussian
    refine (integral_map hm.aemeasurable hc.aestronglyMeasurable).trans ?_
    rw [← map_pi_eq_stdGaussian]
    have ht : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) := by fun_prop
    refine (integral_map ht.aemeasurable (hc.measurable.comp hm).aestronglyMeasurable).trans ?_
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    refine congrArg Φ (funext fun i => ?_)
    have h1 : (0 : EuclideanSpace ℝ ι) + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Q)
        (WithLp.toLp 2 x) = WithLp.toLp 2 ((CFC.sqrt Q).mulVec x) := by
      rw [zero_add, Matrix.toEuclideanCLM_toLp]
    exact congrArg (fun z : EuclideanSpace ℝ ι => z i) h1

theorem noise_split {ι : Type} [Fintype ι] [DecidableEq ι] (σ : ι → Spin N) {H : Noise N → ℝ}
    (hH : boundedBorel H) {Φ : (ι → ℝ) → ℝ} (hΦ : Continuous Φ) (hb : Tail Φ) :
    Integrable (fun g => H (mask N u g) * Φ fun i => fieldAt β N u g (σ i)) (noiseLaw N) ∧
    ∫ g, H (mask N u g) * Φ (fun i => fieldAt β N u g (σ i)) ∂noiseLaw N =
      (∫ g, H (mask N u g) ∂noiseLaw N) * gaussMean (covAt β N u σ) Φ := by
  obtain ⟨R, hR, hG⟩ := gaussMean_eq (covAt_posSemidef β N u σ)
  rw [hG Φ hΦ]
  let E := Site N × Site N
  -- the coefficients of the masked noise
  let m : E → E → ℝ := fun e f => if e = f then (if e.1 = u ∨ e.2 = u then 0 else 1) else 0
  have hm : ∀ (g : Noise N) e, ∑ f, m e f * g f = mask N u g e := by
    intro g e
    simp only [m, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rfl
  let s : E ⊕ ι → E → ℝ := Sum.elim m fun i => fc β N u (σ i)
  let s' : E ⊕ ι → E ⊕ ι → ℝ := Sum.elim (fun e => Sum.elim (m e) fun _ => 0)
    fun i => Sum.elim (fun _ => 0) (R i)
  have hcross : ∀ e i, ∑ f, m e f * fc β N u (σ i) f = 0 := by
    intro e i
    refine Finset.sum_eq_zero fun f _ => ?_
    simp only [m, fc]
    by_cases h : e = f
    · subst h; split_ifs <;> simp
    · simp [h]
  have hlaw := gauss_cov_law s s' (by
    rintro (e | i) (f | j)
    · simp [s, s']
    · simp [s, s', hcross]
    · simp only [s, s', Sum.elim_inl, Sum.elim_inr, Fintype.sum_sum_type, zero_mul, mul_zero,
        Finset.sum_const_zero, add_zero]
      rw [← hcross f i]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · simp only [s, s', Sum.elim_inl, Sum.elim_inr, Fintype.sum_sum_type, zero_mul,
        Finset.sum_const_zero, zero_add]
      rw [fc_cov, hR])
  let K : (E ⊕ ι → ℝ) → ℝ := fun z => H (fun e => z (.inl e)) * Φ fun i => z (.inr i)
  have hK : Measurable K :=
    (hH.1.comp (Measurable.of_eval fun e => measurable_pi_apply _)).mul
      (hΦ.measurable.comp (Measurable.of_eval fun i => measurable_pi_apply _))
  have hmeas : ∀ {F : Type} [Fintype F] (r : E ⊕ ι → F → ℝ),
      Measurable fun (g : F → ℝ) c => ∑ e, r c e * g e := fun r =>
    Measurable.of_eval fun c => (continuous_finsetSum _ fun e _ =>
      continuous_const.mul (continuous_apply e)).measurable
  have hl : (fun g : Noise N => H (mask N u g) * Φ fun i => fieldAt β N u g (σ i)) =
      fun g => K fun c => ∑ e, s c e * g e := by
    funext g
    simp only [K, s, Sum.elim_inl, Sum.elim_inr, hm, fieldAt_eq]
    rfl
  have hmp := measurePreserving_sumPiEquivProdPi (X := fun _ : E ⊕ ι => ℝ)
    fun _ => gaussianReal 0 1
  let J : (E → ℝ) × (ι → ℝ) → ℝ := fun z => H (mask N u z.1) * Φ fun i => ∑ j, R i j * z.2 j
  have hr : (fun g : E ⊕ ι → ℝ => K fun c => ∑ e, s' c e * g e) =
      fun g => J (MeasurableEquiv.sumPiEquivProdPi (fun _ : E ⊕ ι => ℝ) g) := by
    funext g
    have h1 := hm fun e => g (.inl e)
    simp only [K, J, s', Sum.elim_inl, Sum.elim_inr, Fintype.sum_sum_type, zero_mul,
      Finset.sum_const_zero, zero_add, add_zero, h1]
    rfl
  have hmask : Measurable (mask N u) := Measurable.of_eval fun e => by
    unfold mask
    split_ifs
    exacts [measurable_const, measurable_pi_apply e]
  obtain ⟨B, hB⟩ := hH.2
  have hI1 : Integrable (fun g => H (mask N u g)) (stdG E) :=
    Integrable.of_bound (hH.1.comp hmask).aestronglyMeasurable B
      (Eventually.of_forall fun g => hB _)
  have hI2 := int_tail R hΦ hb
  have hJ : Integrable J ((stdG E).prod (stdG ι)) := hI1.mul_prod hI2
  have hJi : ∫ z, J z ∂(stdG E).prod (stdG ι) =
      (∫ g, H (mask N u g) ∂stdG E) * ∫ x, Φ (fun i => ∑ j, R i j * x j) ∂stdG ι :=
    integral_prod_mul (fun g => H (mask N u g)) fun x : ι → ℝ => Φ fun i => ∑ j, R i j * x j
  have hsum : Integrable (fun g : E ⊕ ι → ℝ => K fun c => ∑ e, s' c e * g e) (stdG (E ⊕ ι)) := by
    rw [hr]
    exact hmp.integrable_comp_of_integrable hJ
  rw [hl, noiseLaw_eq]
  constructor
  · have h1 : Integrable K ((stdG (E ⊕ ι)).map fun g c => ∑ e, s' c e * g e) :=
      (integrable_map_measure hK.aestronglyMeasurable (hmeas s').aemeasurable).mpr hsum
    rw [← hlaw] at h1
    exact (integrable_map_measure hK.aestronglyMeasurable (hmeas s).aemeasurable).mp h1
  · have h1 : ∫ g, K (fun c => ∑ e, s c e * g e) ∂stdG E =
        ∫ z, K z ∂(stdG E).map fun g c => ∑ e, s c e * g e :=
      (integral_map (hmeas s).aemeasurable hK.aestronglyMeasurable).symm
    have h2 : ∫ g, K (fun c => ∑ e, s' c e * g e) ∂stdG (E ⊕ ι) =
        ∫ z, K z ∂(stdG (E ⊕ ι)).map fun g c => ∑ e, s' c e * g e :=
      (integral_map (hmeas s').aemeasurable hK.aestronglyMeasurable).symm
    refine h1.trans ?_
    rw [hlaw, ← h2, hr, ← hJi]
    exact hmp.integral_comp' (g := J)

end SpinGlass.Cav
