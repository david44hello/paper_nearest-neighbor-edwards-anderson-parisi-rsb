-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.SphModel

/-! The tails of `u` along the process. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Sph

variable {β : ℝ} {μ : ProbabilityMeasure Level} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} {X : ℝ → Ω → ℝ}

private lemma continuous_tanh : Continuous Real.tanh := by
  have : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [this]
  exact Real.continuous_sinh.div Real.continuous_cosh fun x => (Real.cosh_pos x).ne'

private lemma hist_le (hm : ∀ t, Measurable (W t)) (s : ℝ) : hist W s ≤ ‹MeasurableSpace Ω› :=
  iSup_le fun r => (hm r).comap_le

private lemma drift_integrable (C : Cited) (hβ : 0 < β) (M : Model β μ P W X) (ω : Ω) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun s => drift β μ s (X s ω)) volume a b := by
  have hd := drift_ok C hβ μ
  have hI : IntegrableOn (fun s => drift β μ s (X s ω)) (Set.Icc 0 1) :=
    Integrable.of_bound (hd.meas _ (M.flow ω).1) (β ^ 2)
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun s hs => hd.bound s hs _))
  exact (hI.mono_set (Set.uIcc_subset_Icc ha hb)).intervalIntegrable

/-- The solution at two times. -/
private lemma step (C : Cited) (hβ : 0 < β) (M : Model β μ P W X) (ω : Ω) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    X b ω = X a ω + β * (W b.toNNReal ω - W a.toNNReal ω) +
      ∫ s in a..b, drift β μ s (X s ω) := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 := (M.flow ω).2 a ha
  have h2 := (M.flow ω).2 b hb
  have h3 := intervalIntegral.integral_interval_sub_left (drift_integrable C hβ M ω h0 hb)
    (drift_integrable C hβ M ω h0 ha)
  simp only at h1 h2
  rw [← h3, h1, h2]
  ring

private lemma growth (C : Cited) (hβ : 0 < β) (M : Model β μ P W X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (ω : Ω) : |X t ω| ≤ β * |W t.toNNReal ω| + β ^ 2 := by
  have h2 := (M.flow ω).2 t ht
  have h3 : ‖∫ s in (0 : ℝ)..t, drift β μ s (X s ω)‖ ≤ β ^ 2 * |t - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [Set.uIoc_of_le ht.1] at hs
    exact (drift_ok C hβ μ).bound s ⟨hs.1.le, hs.2.trans ht.2⟩ _
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at h3
  simp only at h2
  rw [h2]
  refine (abs_add_le _ _).trans (add_le_add ?_ (h3.trans ?_))
  · rw [abs_mul, abs_of_pos hβ]
  · exact mul_le_of_le_one_right (sq_nonneg β) ht.2

private lemma exp_noise (hW : IsBrownianReal W P) (t : ℝ≥0) (c : ℝ) :
    Integrable (fun ω => Real.exp (c * W t ω)) P := by
  have h := integrable_exp_mul_gaussianReal (μ := 0) (v := t) c
  rw [← (hW.hasLaw_eval t).map_eq] at h
  exact h.comp_aemeasurable (hW.hasLaw_eval t).aemeasurable

private lemma exp_moment (C : Cited) (hβ : 0 < β) (M : Model β μ P W X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (c : ℝ) : Integrable (fun ω => Real.exp (c * |X t ω|)) P := by
  have h1 := exp_noise M.brown t.toNNReal (|c| * β)
  have h2 := exp_noise M.brown t.toNNReal (-(|c| * β))
  refine ((h1.add h2).const_mul (Real.exp (|c| * β ^ 2))).mono'
    (Real.measurable_exp.comp ((continuous_abs.measurable.comp (M.measX t)).const_mul c)).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp]
  have hg := growth C hβ M ht ω
  have hc : c * |X t ω| ≤ |c| * β ^ 2 + |c| * β * |W t.toNNReal ω| := by
    calc c * |X t ω| ≤ |c| * |X t ω| := mul_le_mul_of_nonneg_right (le_abs_self c) (abs_nonneg _)
      _ ≤ |c| * (β * |W t.toNNReal ω| + β ^ 2) := mul_le_mul_of_nonneg_left hg (abs_nonneg c)
      _ = _ := by ring
  refine (Real.exp_le_exp.mpr hc).trans ?_
  rw [Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  simp only [Pi.add_apply]
  rcases abs_cases (W t.toNNReal ω) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [mul_neg, ← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

/-- An increment of the noise is independent of the past. -/
private lemma incr_indep (hW : IsBrownianReal W P) {r q : ℝ≥0} (hrq : r ≤ q) :
    Indep (MeasurableSpace.comap (fun ω => W q ω - W r ω) inferInstance) (hist W r) P := by
  have hi := hW.toIsPreBrownianReal.indepFun_shift r
  have hev : Measurable fun x : ℝ≥0 → ℝ => x (q - r) := measurable_pi_apply _
  have hi2 := hi.comp hev measurable_id
  rw [IndepFun_iff_Indep] at hi2
  have hle : hist W r ≤
      MeasurableSpace.comap (id ∘ fun ω (t : Set.Iic r) => W t ω) inferInstance := by
    refine iSup_le fun t => ?_
    refine Measurable.comap_le ?_
    have ht : t.1 ≤ r := by exact_mod_cast t.2
    have he : Measurable fun x : Set.Iic r → ℝ => x ⟨t.1, ht⟩ := measurable_pi_apply _
    exact he.comp (comap_measurable (id ∘ fun ω (t : Set.Iic r) => W t ω))
  refine indep_of_indep_of_le_right ?_ hle
  convert hi2 using 2
  funext ω
  simp [add_tsub_cancel_of_le hrq]

/-- A factor from the past and an independent factor. -/
private lemma condExp_split {m m₀ : MeasurableSpace Ω} {P : @Measure Ω m₀} [IsProbabilityMeasure P]
    (hle : m ≤ m₀) {D : Ω → ℝ} (hD : Measurable[m₀] D)
    (hind : @Indep Ω (MeasurableSpace.comap D inferInstance) m m₀ P)
    {A : Ω → ℝ} (hA : Measurable[m] A) (hAi : Integrable A P) {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hφi : Integrable (fun ω => φ (D ω)) P) :
    Integrable (fun ω => A ω * φ (D ω)) P ∧
      P[fun ω => A ω * φ (D ω) | m] =ᵐ[P] fun ω => A ω * ∫ ω', φ (D ω') ∂P := by
  have hφm : Measurable[MeasurableSpace.comap D inferInstance] fun ω => φ (D ω) :=
    hφ.comp (comap_measurable D)
  have hif : IndepFun A (fun ω => φ (D ω)) P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le hind.symm hA.comap_le hφm.comap_le
  have hprod : Integrable (A * fun ω => φ (D ω)) P := hif.integrable_mul hAi hφi
  refine ⟨hprod, ?_⟩
  have h1 := condExp_mul_of_stronglyMeasurable_left (m := m) hA.stronglyMeasurable hprod hφi
  have h2 := condExp_indep_eq hD.comap_le hle hφm.stronglyMeasurable hind
  filter_upwards [h1, h2] with ω e1 e2
  rw [Pi.mul_apply, e2] at e1
  exact e1

private lemma one_sub_tanh (x : ℝ) : 1 - Real.tanh x = 2 * Real.exp (-x) / (Real.exp x + Real.exp (-x)) := by
  have h : Real.exp x + Real.exp (-x) ≠ 0 := by positivity
  rw [Real.tanh_eq]
  field_simp
  ring

private lemma tanh_upper (x : ℝ) : 1 - Real.tanh x ≤ 2 * Real.exp (-2 * x) := by
  have h : 0 < Real.exp x + Real.exp (-x) := by positivity
  rw [one_sub_tanh, div_le_iff₀ h]
  have h1 : Real.exp (-2 * x) * Real.exp x = Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : 0 ≤ Real.exp (-2 * x) * Real.exp (-x) := by positivity
  nlinarith

private lemma tanh_lower (x : ℝ) : min 1 (Real.exp (-2 * x)) ≤ 1 - Real.tanh x := by
  have h : 0 < Real.exp x + Real.exp (-x) := by positivity
  rw [one_sub_tanh, le_div_iff₀ h]
  rcases le_total x 0 with hx | hx
  · have h1 : Real.exp x ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
    have h2 := mul_le_mul_of_nonneg_right (min_le_left 1 (Real.exp (-2 * x))) h.le
    linarith
  · have h1 : Real.exp (-2 * x) * Real.exp x = Real.exp (-x) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-2 * x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h3 := mul_le_mul_of_nonneg_right (min_le_right 1 (Real.exp (-2 * x))) h.le
    have h4 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-x)).le
    rw [mul_add] at h3
    linarith

/-- Half of the mass of a centered Gaussian law lies on each side. -/
private lemma gauss_half (v : ℝ≥0) : 1 / 2 ≤ (gaussianReal 0 v).real (Set.Iic 0) := by
  have h1 : (gaussianReal 0 v).real (Set.Ici 0) = (gaussianReal 0 v).real (Set.Iic 0) := by
    have h := gaussianReal_map_neg (μ := 0) (v := v)
    rw [neg_zero] at h
    conv_lhs => rw [← h]
    rw [map_measureReal_apply measurable_neg measurableSet_Ici]
    congr 1
    ext x
    simp
  have h2 : (1 : ℝ) ≤ (gaussianReal 0 v).real (Set.Iic 0) + (gaussianReal 0 v).real (Set.Ici 0) := by
    have h3 := measureReal_union_le (μ := gaussianReal 0 v) (Set.Iic (0 : ℝ)) (Set.Ici 0)
    rwa [Set.Iic_union_Ici, probReal_univ] at h3
  linarith

variable {Q : Level}

theorem tail_bounds (C : Cited) (hβ : 0 < β) (hμ : IsParisiMeasure β μ)
    (hQ : IsGreatest (μ : Measure Level).support Q) (M : Model β μ P W X) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ ∀ t ∈ Set.Icc 0 (Q : ℝ), ∀ᵐ ω ∂P,
      c₀ * min 1 (Real.exp (-2 * X t ω)) ≤ 1 - slopeU β μ t (X t ω) ∧
      1 - slopeU β μ t (X t ω) ≤ C₀ * Real.exp (-2 * X t ω) := by
  refine ⟨Real.exp (-(2 * β ^ 2)) * (1 / 2), 2 * Real.exp (2 * β ^ 2) * Real.exp (2 * β ^ 2),
    by positivity, by positivity, fun t ht => ?_⟩
  have hQI : (Q : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Q.2
  have htI : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hQI.2⟩
  have hTK : t.toNNReal ≤ (Q : ℝ).toNNReal := Real.toNNReal_le_toNNReal ht.2
  have hle : hist W t ≤ ‹MeasurableSpace Ω› := hist_le M.measW t
  let D : Ω → ℝ := fun ω => W (Q : ℝ).toNNReal ω - W t.toNNReal ω
  have hDm : Measurable D := (M.measW _).sub (M.measW _)
  have hind : Indep (MeasurableSpace.comap D inferInstance) (hist W t) P := by
    have h := incr_indep M.brown hTK
    rwa [Real.coe_toNNReal t ht.1] at h
  have hlaw : HasLaw D (gaussianReal 0 (nndist ((Q : ℝ).toNNReal : ℝ) (t.toNNReal : ℝ))) P :=
    M.brown.hasLaw_sub (Q : ℝ).toNNReal t.toNNReal
  set v : ℝ≥0 := nndist ((Q : ℝ).toNNReal : ℝ) (t.toNNReal : ℝ) with hv
  have hv1 : (v : ℝ) ≤ 1 := by
    rw [hv, coe_nndist, Real.dist_eq, Real.coe_toNNReal _ hQI.1, Real.coe_toNNReal _ ht.1, abs_le]
    constructor <;> linarith [ht.1, ht.2, hQI.2]
  -- the martingale property
  have hsc := C.scalarIdentities β hβ μ hμ Q hQ
  have hcond := (hsc.2 Ω P W X M.brown M.measW M.solves).2.1 t Q ht.1 ht.2 hQI.2
  simp only [(hsc.1 Q le_rfl hQI.2).2 _ |>.2] at hcond
  have htm : Measurable fun ω => Real.tanh (X Q ω) := continuous_tanh.measurable.comp (M.measX _)
  have hti : Integrable (fun ω => Real.tanh (X Q ω)) P :=
    Integrable.of_bound htm.aestronglyMeasurable 1
      (Eventually.of_forall fun ω => (Real.abs_tanh_lt_one _).le)
  have hsub : P[(fun _ => (1 : ℝ)) - fun ω => Real.tanh (X Q ω) | hist W t] =ᵐ[P]
      fun ω => 1 - slopeU β μ t (X t ω) := by
    filter_upwards [condExp_sub (integrable_const (1 : ℝ)) hti (hist W t), hcond] with ω h1 h2
    rw [h1, Pi.sub_apply, condExp_const hle]
    exact congrArg (fun x => 1 - x) h2
  have hsi : Integrable ((fun _ => (1 : ℝ)) - fun ω => Real.tanh (X Q ω)) P :=
    (integrable_const _).sub hti
  -- the path between `t` and `Q`
  have hstep (ω : Ω) : |X Q ω - X t ω - β * D ω| ≤ β ^ 2 := by
    rw [step C hβ M ω htI hQI]
    have h3 : ‖∫ s in t..Q, drift β μ s (X s ω)‖ ≤ β ^ 2 * |Q - t| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
      rw [Set.uIoc_of_le ht.2] at hs
      exact (drift_ok C hβ μ).bound s ⟨ht.1.trans hs.1.le, hs.2.trans hQI.2⟩ _
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)] at h3
    rw [show X t ω + β * (W (Q : ℝ).toNNReal ω - W t.toNNReal ω) +
        (∫ s in t..Q, drift β μ s (X s ω)) - X t ω - β * D ω =
        ∫ s in t..Q, drift β μ s (X s ω) from by simp only [D]; ring]
    refine h3.trans (mul_le_of_le_one_right (sq_nonneg β) ?_)
    linarith [ht.1, hQI.2]
  have hXt : Measurable[hist W t] (X t) := M.adapted t htI
  have hei : Integrable (fun ω => Real.exp (-2 * X t ω)) P := by
    refine (exp_moment C hβ M htI 2).mono'
      (Real.measurable_exp.comp ((M.measX t).const_mul _)).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
    have := neg_abs_le (X t ω)
    linarith
  -- upper bound
  have up : ∀ᵐ ω ∂P, 1 - slopeU β μ t (X t ω) ≤
      2 * Real.exp (2 * β ^ 2) * Real.exp (2 * β ^ 2) * Real.exp (-2 * X t ω) := by
    have hG : ∫ ω, Real.exp (-(2 * β) * D ω) ∂P ≤ Real.exp (2 * β ^ 2) := by
      have h := mgf_gaussianReal hlaw (-(2 * β))
      rw [mgf] at h
      rw [h, Real.exp_le_exp]
      nlinarith [sq_nonneg β]
    have hGi : Integrable (fun ω => Real.exp (-(2 * β) * D ω)) P := by
      have h := integrable_exp_mul_gaussianReal (μ := 0) (v := v) (-(2 * β))
      rw [← hlaw.map_eq] at h
      exact h.comp_aemeasurable hDm.aemeasurable
    obtain ⟨h1, h2⟩ := condExp_split hle hDm hind
      (A := fun ω => 2 * Real.exp (2 * β ^ 2) * Real.exp (-2 * X t ω))
      ((Real.measurable_exp.comp (hXt.const_mul _)).const_mul _) (hei.const_mul _)
      (φ := fun x => Real.exp (-(2 * β) * x)) (Real.measurable_exp.comp (measurable_id.const_mul _))
      hGi
    have h3 := condExp_mono (m := hist W t) hsi h1 (Eventually.of_forall fun ω => by
      simp only [Pi.sub_apply]
      refine (tanh_upper _).trans ?_
      have h4 := (abs_le.mp (hstep ω)).1
      rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
      linarith)
    filter_upwards [h2, h3, hsub] with ω e2 e3 e4
    rw [e2, e4] at e3
    refine e3.trans ?_
    have := mul_le_mul_of_nonneg_left hG
      (by positivity : 0 ≤ 2 * Real.exp (2 * β ^ 2) * Real.exp (-2 * X t ω))
    linarith
  -- lower bound
  have lo : ∀ᵐ ω ∂P, Real.exp (-(2 * β ^ 2)) * (1 / 2) * min 1 (Real.exp (-2 * X t ω)) ≤
      1 - slopeU β μ t (X t ω) := by
    let φ : ℝ → ℝ := (Set.Iic (0 : ℝ)).indicator fun _ => 1
    have hφ : Measurable φ := measurable_const.indicator measurableSet_Iic
    have hφ01 (x : ℝ) : 0 ≤ φ x ∧ φ x ≤ 1 := by
      by_cases h : x ∈ Set.Iic (0 : ℝ)
      · simp [φ, h]
      · simp [φ, h]
    have hφi : Integrable (fun ω => φ (D ω)) P :=
      Integrable.of_bound (hφ.comp hDm).aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hφ01 _).1]; exact (hφ01 _).2)
    have hG : 1 / 2 ≤ ∫ ω, φ (D ω) ∂P := by
      have h : ∫ ω, φ (D ω) ∂P = ∫ x, φ x ∂gaussianReal 0 v := by
        rw [← hlaw.map_eq]
        exact (integral_map hDm.aemeasurable hφ.aestronglyMeasurable).symm
      rw [h, integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one]
      exact gauss_half v
    have hAm : Measurable[hist W t] fun ω =>
        Real.exp (-(2 * β ^ 2)) * min 1 (Real.exp (-2 * X t ω)) :=
      (measurable_const.min (Real.measurable_exp.comp (hXt.const_mul _))).const_mul _
    have hA0 (ω : Ω) : 0 ≤ min 1 (Real.exp (-2 * X t ω)) := le_min zero_le_one (Real.exp_pos _).le
    have hAi : Integrable (fun ω => Real.exp (-(2 * β ^ 2)) * min 1 (Real.exp (-2 * X t ω))) P := by
      refine Integrable.of_bound (hAm.mono hle le_rfl).aestronglyMeasurable
        (Real.exp (-(2 * β ^ 2)) * 1) (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hA0 ω))]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.exp_pos _).le
    obtain ⟨h1, h2⟩ := condExp_split hle hDm hind hAm hAi hφ hφi
    have h3 := condExp_mono (m := hist W t) h1 hsi (Eventually.of_forall fun ω => by
      simp only [Pi.sub_apply]
      refine le_trans ?_ (tanh_lower _)
      by_cases h : D ω ∈ Set.Iic (0 : ℝ)
      · simp only [φ, Set.indicator_of_mem h, mul_one]
        have h4 := (abs_le.mp (hstep ω)).2
        have h5 : β * D ω ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ.le h
        have h6 : Real.exp (-(2 * β ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by
          have := sq_nonneg β; linarith)
        refine le_min ?_ ?_
        · calc _ ≤ (1 : ℝ) * 1 := mul_le_mul h6 (min_le_left _ _) (hA0 ω) zero_le_one
            _ = 1 := one_mul 1
        · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.exp_pos _).le).trans ?_
          rw [← Real.exp_add, Real.exp_le_exp]
          linarith
      · simp only [φ, Set.indicator_of_notMem h, mul_zero]
        exact le_min zero_le_one (Real.exp_pos _).le)
    filter_upwards [h2, h3, hsub] with ω e2 e3 e4
    rw [e2, e4] at e3
    refine le_trans ?_ e3
    have := mul_le_mul_of_nonneg_left hG (mul_nonneg (Real.exp_pos (-(2 * β ^ 2))).le (hA0 ω))
    linarith
  filter_upwards [lo, up] with ω h1 h2 using ⟨h1, h2⟩

end SpinGlass.Sph
