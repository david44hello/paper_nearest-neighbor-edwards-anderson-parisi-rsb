-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimDefs
public import SpinGlass.Proofs.SphStein

/-! The field at given vectors with independent noise added is Gaussian with unit diagonal. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Cav

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma full_form (v : ι → Hil) (t : ι → ℝ) :
    ∑ i, ∑ j, t i * t j * full v i j =
      ‖∑ i, t i • v i‖ ^ 2 + ∑ i, t i ^ 2 * (1 - ‖v i‖ ^ 2) := by
  have h1 : ‖∑ i, t i • v i‖ ^ 2 = ∑ i, ∑ j, t i * t j * inner ℝ (v i) (v j) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  have h2 : ∀ i j, t i * t j * full v i j = t i * t j * inner ℝ (v i) (v j) +
      if i = j then t i ^ 2 * (1 - ‖v i‖ ^ 2) else 0 := fun i j => by
    unfold full
    split_ifs with h
    · subst h
      rw [real_inner_self_eq_norm_sq]
      ring
    · ring
  simp only [h1, h2, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]

private lemma one_sub_nonneg {v : ι → Hil} (hv : ∀ i, ‖v i‖ ≤ 1) (i : ι) :
    0 ≤ 1 - ‖v i‖ ^ 2 := by
  nlinarith [hv i, norm_nonneg (v i)]

private lemma full_nonneg {v : ι → Hil} (hv : ∀ i, ‖v i‖ ≤ 1) (t : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, t i * t j * full v i j := by
  rw [full_form]
  exact add_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (one_sub_nonneg hv i))

theorem full_posSemidef {v : ι → Hil} (hv : ∀ i, ‖v i‖ ≤ 1) :
    (Matrix.of (full v)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun t => ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, full]
    by_cases h : i = j
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h), real_inner_comm]
  · refine (full_nonneg hv t).trans (le_of_eq ?_)
    simp only [dotProduct, Matrix.mulVec, star_trivial, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The law of a linear form of standard Gaussian variables. -/
private theorem std_lin {E : Type} [Fintype E] (w : E → ℝ) :
    (stdG E).map (fun g => ∑ i, w i * g i) = gaussianReal 0 (∑ i, w i ^ 2).toNNReal := by
  have h0 : 0 ≤ ∑ i, w i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h := gauss_cov_law (C := Unit) (E := E) (E' := Unit) (fun _ i => w i)
    (fun _ _ => Real.sqrt (∑ i, w i ^ 2)) (fun _ _ => by
      simp only [Finset.univ_unique, Finset.sum_singleton, Real.mul_self_sqrt h0]
      exact Finset.sum_congr rfl fun i _ => by ring)
  have h1 := congrArg (fun m => m.map (Function.eval ())) h
  rw [Measure.map_map (measurable_pi_apply _) (by fun_prop),
    Measure.map_map (measurable_pi_apply _) (by fun_prop)] at h1
  have h2 : (Function.eval () ∘ fun (g : E → ℝ) (_ : Unit) => ∑ i, w i * g i) =
      fun g => ∑ i, w i * g i := rfl
  have h3 : (Function.eval () ∘ fun (g : Unit → ℝ) (_ : Unit) =>
      ∑ i : Unit, Real.sqrt (∑ i, w i ^ 2) * g i) =
      (fun x => Real.sqrt (∑ i, w i ^ 2) * x) ∘ Function.eval () := by
    funext g; simp
  have h4 : (stdG Unit).map ((fun x : ℝ => Real.sqrt (∑ i, w i ^ 2) * x) ∘ Function.eval ()) =
      ((stdG Unit).map (Function.eval ())).map fun x : ℝ => Real.sqrt (∑ i, w i ^ 2) * x :=
    (Measure.map_map (by fun_prop) (measurable_pi_apply ())).symm
  have h5 : (stdG Unit).map (Function.eval ()) = gaussianReal 0 1 :=
    (measurePreserving_eval (fun _ : Unit => gaussianReal 0 1) ()).map_eq
  rw [h2, h3, h4, h5, gaussianReal_map_const_mul] at h1
  rw [h1]
  congr 1
  · simp
  · ext
    simp [Real.sq_sqrt h0, Real.coe_toNNReal _ h0]

section
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : Ω → Hil → ℝ}

private lemma field_at (hY : Sph.IsField β P Y) (v : Hil) : Measurable fun ω => Y ω v :=
  hY.meas.comp measurable_prodMk_right

private lemma field_lin (hY : Sph.IsField β P Y) (v : ι → Hil) (t : ι → ℝ) :
    HasLaw (fun ω => ∑ i, t i * Y ω (v i))
      (gaussianReal 0 (β ^ 2 * ‖∑ i, t i • v i‖ ^ 2).toNNReal) P := by
  classical
  have h1 : (fun ω => ∑ i, t i * Y ω (v i)) =
      fun ω => ∑ w ∈ Finset.univ.image v, (∑ i ∈ Finset.univ.filter (fun i => v i = w), t i) *
        Y ω w := by
    funext ω
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image v) (g := v)
      fun j _ => Finset.mem_image_of_mem v (Finset.mem_univ j)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2]
  have h2 : ∑ w ∈ Finset.univ.image v, (∑ i ∈ Finset.univ.filter (fun i => v i = w), t i) • w =
      ∑ i, t i • v i := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image v) (g := v)
      fun j _ => Finset.mem_image_of_mem v (Finset.mem_univ j)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2]
  refine ⟨(Finset.measurable_sum _ fun i _ => (field_at hY (v i)).const_mul _).aemeasurable, ?_⟩
  rw [h1, hY.gauss, h2]

omit [DecidableEq ι] in
private lemma lin_meas (w : ι → ℝ) : Measurable fun y : ι → ℝ => ∑ i, w i * y i :=
  Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).const_mul _

/-- The law of a linear form of the field with noise. -/
private lemma sum_law (hY : Sph.IsField β P Y) {v : ι → Hil} (hv : ∀ i, ‖v i‖ ≤ 1) (t : ι → ℝ) :
    (P.prod (stdG ι)).map (fun x => ∑ i, t i *
      (Y x.1 (v i) + β * Real.sqrt (1 - ‖v i‖ ^ 2) * x.2 i)) =
      gaussianReal 0 (β ^ 2 * ∑ i, ∑ j, t i * t j * full v i j).toNNReal := by
  have h1 : HasLaw (fun x : Ω × (ι → ℝ) => ∑ i, t i * Y x.1 (v i)) _ (P.prod (stdG ι)) :=
    (field_lin hY v t).comp measurePreserving_fst.hasLaw
  have h2 : HasLaw (fun x : Ω × (ι → ℝ) =>
      ∑ i, (t i * (β * Real.sqrt (1 - ‖v i‖ ^ 2))) * x.2 i) _ (P.prod (stdG ι)) :=
    (HasLaw.mk (lin_meas _).aemeasurable (std_lin fun i => t i * (β * Real.sqrt (1 - ‖v i‖ ^ 2)))).comp
      measurePreserving_snd.hasLaw
  have hind : IndepFun (fun x : Ω × (ι → ℝ) => ∑ i, t i * Y x.1 (v i))
      (fun x : Ω × (ι → ℝ) => ∑ i, (t i * (β * Real.sqrt (1 - ‖v i‖ ^ 2))) * x.2 i)
      (P.prod (stdG ι)) :=
    indepFun_prod (X := fun ω => ∑ i, t i * Y ω (v i))
      (Y := fun y : ι → ℝ => ∑ i, (t i * (β * Real.sqrt (1 - ‖v i‖ ^ 2))) * y i)
      (Finset.measurable_sum _ fun i _ => (field_at hY (v i)).const_mul _) (lin_meas _)
  have h3 := gaussianReal_add_gaussianReal_of_indepFun hind h1 h2
  rw [← Real.toNNReal_add (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _), add_zero] at h3
  have h4 : β ^ 2 * ‖∑ i, t i • v i‖ ^ 2 +
      ∑ i, (t i * (β * Real.sqrt (1 - ‖v i‖ ^ 2))) ^ 2 =
      β ^ 2 * ∑ i, ∑ j, t i * t j * full v i j := by
    rw [full_form, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (one_sub_nonneg hv i)]
    ring
  rw [h4] at h3
  rw [← h3]
  congr 1
  funext x
  simp only [Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma noisy_meas (hY : Sph.IsField β P Y) (v : ι → Hil) :
    Measurable fun (x : Ω × (ι → ℝ)) i => Y x.1 (v i) + β * Real.sqrt (1 - ‖v i‖ ^ 2) * x.2 i := by
  refine Measurable.of_eval fun i => ?_
  exact ((field_at hY (v i)).comp measurable_fst).add
    (((measurable_pi_apply i).comp measurable_snd).const_mul _)

private lemma noisy_law (hY : Sph.IsField β P Y) {v : ι → Hil} (hv : ∀ i, ‖v i‖ ≤ 1)
    (S : Matrix ι ι ℝ) (hS' : S = β ^ 2 • Matrix.of (full v)) :
    (P.prod (stdG ι)).map (fun x => WithLp.toLp 2 fun i =>
      Y x.1 (v i) + β * Real.sqrt (1 - ‖v i‖ ^ 2) * x.2 i) =
      multivariateGaussian (0 : EuclideanSpace ℝ ι) S := by
  have hS : S.PosSemidef := by
    rw [hS']
    exact (full_posSemidef hv).smul (sq_nonneg β)
  have hm : Measurable fun x : Ω × (ι → ℝ) => (WithLp.toLp 2 fun i =>
      Y x.1 (v i) + β * Real.sqrt (1 - ‖v i‖ ^ 2) * x.2 i : EuclideanSpace ℝ ι) :=
    (by fun_prop : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι)).comp
      (noisy_meas hY v)
  have hp := (Measure.isProbabilityMeasure_map_iff (μ := P.prod (stdG ι)) hm.aemeasurable).mpr
    inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_multivariateGaussian hS, charFun_apply, integral_map hm.aemeasurable
    (by fun_prop : Continuous fun y : EuclideanSpace ℝ ι =>
      Complex.exp (inner ℝ y t * Complex.I)).aestronglyMeasurable]
  have hsum : Measurable fun x : Ω × (ι → ℝ) => ∑ i, t i *
      (Y x.1 (v i) + β * Real.sqrt (1 - ‖v i‖ ^ 2) * x.2 i) :=
    Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).comp (noisy_meas hY v)).const_mul _
  have h1 := charFun_gaussianReal (μ := 0)
    (v := (β ^ 2 * ∑ i, ∑ j, t i * t j * full v i j).toNNReal) 1
  rw [← sum_law hY hv t, charFun_apply_real, integral_map hsum.aemeasurable
    (by fun_prop : Continuous fun y : ℝ =>
      Complex.exp ((1 : ℝ) * y * Complex.I)).aestronglyMeasurable,
    Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) (full_nonneg hv t))] at h1
  have h2 : ∀ x : Ω × (ι → ℝ), inner ℝ (WithLp.toLp 2 fun i =>
      Y x.1 (v i) + β * Real.sqrt (1 - ‖v i‖ ^ 2) * x.2 i : EuclideanSpace ℝ ι) t =
      ∑ i, t i * (Y x.1 (v i) + β * Real.sqrt (1 - ‖v i‖ ^ 2) * x.2 i) := fun x => by
    simp [PiLp.inner_apply]
  have h3 : (t.ofLp ⬝ᵥ S.mulVec t.ofLp : ℝ) =
      β ^ 2 * ∑ i, ∑ j, t i * t j * full v i j := by
    simp only [hS', dotProduct, Matrix.mulVec, Finset.mul_sum, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [h2]
  rw [h3]
  simp only [Complex.ofReal_one, one_mul] at h1
  rw [h1, inner_zero_right]
  congr 1
  push_cast
  ring

private lemma exp_abs_std (c : ℝ) (i : ι) :
    Integrable (fun y : ι → ℝ => Real.exp (c * |y i|)) (stdG ι) := by
  have h : Integrable (fun x : ℝ => Real.exp (c * |x|)) (gaussianReal 0 1) := by
    refine ((integrable_exp_mul_gaussianReal c).add (integrable_exp_mul_gaussianReal (-c))).mono'
      (by fun_prop) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp]
    simp only [Pi.add_apply]
    rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · linarith [Real.exp_pos (-c * x)]
    · rw [mul_neg, ← neg_mul]
      linarith [Real.exp_pos (c * x)]
  have hmp : MeasurePreserving (fun y : ι → ℝ => y i) (stdG ι) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ => gaussianReal 0 1) i
  exact hmp.integrable_comp_of_integrable h

private lemma exp_sum_le (D : ℝ) (hD : 0 ≤ D) (u : ι → ℝ) :
    Real.exp (D * ∑ i, u i) ≤ 1 + ∑ i, Real.exp (Fintype.card ι * D * u i) := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp
  · obtain ⟨i₀, -, hi⟩ := Finset.exists_max_image Finset.univ u Finset.univ_nonempty
    have h1 : ∑ i, u i ≤ Fintype.card ι * u i₀ := by
      have := Finset.sum_le_card_nsmul Finset.univ u (u i₀) hi
      simpa using this
    have h2 : Real.exp (D * ∑ i, u i) ≤ Real.exp (Fintype.card ι * D * u i₀) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left h1 hD])
    have h3 := Finset.single_le_sum (f := fun i => Real.exp (Fintype.card ι * D * u i))
      (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ i₀)
    linarith

end

theorem smear_law {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → Hil → ℝ} (hY : Sph.IsField β P Y) {v : ι → Hil} (hv : ∀ i, ‖v i‖ ≤ 1)
    {Φ : (ι → ℝ) → ℝ} (hΦ : Continuous Φ) (hb : Tail Φ) :
    Integrable (fun x : Ω × (ι → ℝ) =>
      Φ fun i => Y x.1 (v i) + β * Real.sqrt (1 - ‖v i‖ ^ 2) * x.2 i) (P.prod (stdG ι)) ∧
    ∫ x, Φ (fun i => Y x.1 (v i) + β * Real.sqrt (1 - ‖v i‖ ^ 2) * x.2 i) ∂P.prod (stdG ι) =
      gaussMean (fun i j => β ^ 2 * full v i j) Φ := by
  constructor
  · obtain ⟨D, hD⟩ := hb
    set c : ℝ := Fintype.card ι * |D|
    have hc : 0 ≤ c := by positivity
    have hi : ∀ i, Integrable (fun x : Ω × (ι → ℝ) => Real.exp (c * |Y x.1 (v i)|) *
        Real.exp (c * |β * Real.sqrt (1 - ‖v i‖ ^ 2)| * |x.2 i|)) (P.prod (stdG ι)) := fun i =>
      (Sph.field_exp hY c (v i)).1.mul_prod (exp_abs_std _ i)
    refine (((integrable_const (1 : ℝ)).add (integrable_finset_sum Finset.univ
      fun i _ => hi i)).const_mul |D|).mono'
      (hΦ.measurable.comp (noisy_meas hY v)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    set u : ι → ℝ := fun i => Y x.1 (v i) + β * Real.sqrt (1 - ‖v i‖ ^ 2) * x.2 i
    have h0 : 0 ≤ ∑ i, |u i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h1 : |Φ u| ≤ |D| * Real.exp (|D| * ∑ i, |u i|) := by
      refine (hD u).trans (mul_le_mul (le_abs_self D) (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (le_abs_self D) h0)) (Real.exp_pos _).le (abs_nonneg D))
    refine h1.trans (mul_le_mul_of_nonneg_left ((exp_sum_le |D| (abs_nonneg D) _).trans ?_)
      (abs_nonneg D))
    simp only [Pi.add_apply, Finset.sum_apply]
    refine add_le_add_right (Finset.sum_le_sum fun i _ => ?_) _
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h2 : |u i| ≤ |Y x.1 (v i)| + |β * Real.sqrt (1 - ‖v i‖ ^ 2)| * |x.2 i| :=
      (abs_add_le _ _).trans (by rw [abs_mul (β * _)])
    have h3 := mul_le_mul_of_nonneg_left h2 hc
    linarith
  · have e : ∫ x, Φ (fun i => Y x.1 (v i) + β * Real.sqrt (1 - ‖v i‖ ^ 2) * x.2 i)
        ∂P.prod (stdG ι) = ∫ z : EuclideanSpace ℝ ι, Φ (fun i => z i)
          ∂multivariateGaussian 0 (β ^ 2 • Matrix.of (full v)) := by
      rw [← noisy_law hY hv _ rfl, integral_map]
      · have hm : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) := by fun_prop
        exact (hm.comp (noisy_meas hY v)).aemeasurable
      · exact (hΦ.comp (by fun_prop : Continuous fun (z : EuclideanSpace ℝ ι) i =>
          z i)).aestronglyMeasurable
    exact e

end SpinGlass.Cav
