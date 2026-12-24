-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.SphTail
public import SpinGlass.Proofs.SphTilt
public import SpinGlass.Proofs.SphDecay

/-! The correlation of a late increment of the noise with the exponential weight. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace SpinGlass.Sph

variable {β : ℝ} {μ : ProbabilityMeasure Level} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} {X : ℝ → Ω → ℝ}


variable {Q : Level}

open Weight

/-! ### Brownian increments and the past -/

private lemma hist_le (hm : ∀ t, Measurable (W t)) (s : ℝ) : hist W s ≤ ‹MeasurableSpace Ω› :=
  iSup_le fun r => (hm r).comap_le

private lemma hist_mono {s t : ℝ} (h : s ≤ t) : hist W s ≤ hist W t :=
  iSup_le fun r => le_iSup (fun r : {r : ℝ≥0 // (r : ℝ) ≤ t} =>
    MeasurableSpace.comap (W r) inferInstance) ⟨r.1, r.2.trans h⟩

private lemma hist_noise (θ s : ℝ) : hist W s ≤ hist (noise W β Q θ) s := by
  refine iSup_mono fun r => ?_
  refine Measurable.comap_le ?_
  have h := (comap_measurable (noise W β Q θ r)).add_const
    (θ * β * (min r.1 (Q : ℝ).toNNReal : ℝ≥0))
  have e : W r = fun ω => noise W β Q θ r ω + θ * β * (min r.1 (Q : ℝ).toNNReal : ℝ≥0) := by
    funext ω; simp [noise]
  rw [e]
  exact h

/-- An increment of the noise is orthogonal to the past. -/
private lemma noise_orth (hW : IsBrownianReal W P) (hm : ∀ t, Measurable (W t)) {r q : ℝ≥0}
    (hrq : r ≤ q) {G : Ω → ℝ} (hG : Measurable[hist W r] G) :
    ∫ ω, (W q ω - W r ω) * G ω ∂P = 0 := by
  have hi := hW.toIsPreBrownianReal.indepFun_shift r
  have hev : Measurable fun x : ℝ≥0 → ℝ => x (q - r) := measurable_pi_apply _
  have hi2 := hi.comp hev measurable_id
  rw [IndepFun_iff_Indep] at hi2
  have hle : MeasurableSpace.comap G inferInstance ≤
      MeasurableSpace.comap (id ∘ fun ω (t : Set.Iic r) => W t ω) inferInstance := by
    refine hG.comap_le.trans (iSup_le fun t => ?_)
    refine Measurable.comap_le ?_
    have ht : t.1 ≤ r := by exact_mod_cast t.2
    have he : Measurable fun x : Set.Iic r → ℝ => x ⟨t.1, ht⟩ := measurable_pi_apply _
    exact he.comp (comap_measurable (id ∘ fun ω (t : Set.Iic r) => W t ω))
  have hi3 : IndepFun (fun ω => W q ω - W r ω) G P := by
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le_right ?_ hle
    convert hi2 using 2
    funext ω
    simp [add_tsub_cancel_of_le hrq]
  rw [hi3.integral_fun_mul_eq_mul_integral ((hm q).sub (hm r)).aestronglyMeasurable
    ((hG.mono (hist_le hm r) le_rfl).aestronglyMeasurable)]
  have h0 : ∫ ω, (W q ω - W r ω) ∂P = 0 := by
    rw [integral_sub (hW.integrable_eval q) (hW.integrable_eval r), hW.integral_eval,
      hW.integral_eval, sub_zero]
  rw [h0, zero_mul]

private lemma noise_memLp (hW : IsBrownianReal W P) (t s : ℝ≥0) :
    MemLp (fun ω => W t ω - W s ω) 2 P :=
  hW.isGaussianProcess.hasGaussianLaw_fun_sub.memLp_two

private lemma noise_square (hW : IsBrownianReal W P) {r s : ℝ≥0} (hrs : r ≤ s) :
    ∫ ω, (W s ω - W r ω) ^ 2 ∂P = (s : ℝ) - r := by
  have h := (hW.hasLaw_sub s r).variance_eq
  rw [variance_id_gaussianReal] at h
  have h0 : ∫ ω, (W s - W r) ω ∂P = 0 := by
    simp only [Pi.sub_apply]
    rw [integral_sub (hW.integrable_eval s) (hW.integrable_eval r), hW.integral_eval,
      hW.integral_eval, sub_zero]
  rw [variance_of_integral_eq_zero (hW.hasLaw_sub s r).aemeasurable h0] at h
  have hd : ((nndist s.1 r.1 : ℝ≥0) : ℝ) = (s : ℝ) - r := by
    rw [coe_nndist, Real.dist_eq]
    exact abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hrs))
  rw [← hd, ← h]
  rfl

/-! ### The loss depends on the past -/

private lemma rate_gen {Ω' : Type} {m : MeasurableSpace Ω'} {u : ℝ → Ω' → ℝ}
    (hc : ∀ ω, Continuous fun v => u v ω) (hm : ∀ v, Measurable (u v)) (c : ℝ) :
    Measurable (Function.uncurry fun v ω => c * (cdf μ v * (1 - u v ω))) := by
  have h := measurable_uncurry_of_continuous_of_measurable hc hm
  exact ((cdf_meas.comp measurable_fst).mul (measurable_const.sub h)).const_mul _

private lemma slope_hist (C : Cited) (hβ : 0 < β) (M : Model β μ P W X) {s t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hts : t ≤ s) :
    Measurable[hist W s] fun ω => slopeU β μ t (X t ω) :=
  (slope_cont C hβ ht).measurable.comp ((M.adapted t ht).mono (hist_mono hts) le_rfl)

private lemma loss_hist (C : Cited) (hβ : 0 < β) (M : Model β μ P W X) (θ : ℝ) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : Measurable[hist W s] (loss β μ X θ s) := by
  have hle (v : ℝ) : clamp (min v s) ≤ s := by
    rw [clamp, Set.coe_projIcc]
    exact max_le hs.1 ((min_le_right _ _).trans (min_le_right _ _))
  have h1 := rate_gen (μ := μ) (m := hist W s)
    (u := fun v ω => slopeU β μ (clamp (min v s)) (X (clamp (min v s)) ω))
    (fun ω => (slope_path C hβ M ω).comp (continuous_id.min continuous_const))
    (fun v => slope_hist C hβ M (clamp_mem _) (hle v)) (θ * β ^ 2)
  have h2 := interval_meas (m := hist W s) h1 0 s
  have e : loss β μ X θ s = fun ω => ∫ v in (0 : ℝ)..s, θ * β ^ 2 *
      (cdf μ v * (1 - slopeU β μ (clamp (min v s)) (X (clamp (min v s)) ω))) := by
    funext ω
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le hs.1] at hv
    simp only [rate, min_eq_left hv.2]
  rw [e]
  exact h2

private lemma rate_hist (C : Cited) (hβ : 0 < β) (M : Model β μ P W X) (θ : ℝ) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : Measurable[hist W s] (rate β μ X θ s) := by
  have h := slope_hist C hβ M (s := s) (clamp_mem s) (clamp_eq hs).le
  exact ((measurable_const.sub h).const_mul _).const_mul _

/-! ### The weight as an integral -/

private lemma loss_cont (C : Cited) (hβ : 0 < β) (M : Model β μ P W X) {θ : ℝ} (hθ : 0 ≤ θ)
    (ω : Ω) : Continuous fun s => loss β μ X θ s ω :=
  intervalIntegral.continuous_primitive (fun a b => rate_interval C hβ M hθ ω a b) 0

private lemma weight_ftc (C : Cited) (hβ : 0 < β) (hα : ContinuousOn (cdf μ) (Set.Ico 0 (Q : ℝ)))
    (M : Model β μ P W X) {θ : ℝ} (hθ : 0 ≤ θ) {r : ℝ} (hr : r ∈ Set.Icc 0 (Q : ℝ)) (ω : Ω) :
    ∫ s in r..Q, rate β μ X θ s ω * Real.exp (-loss β μ X θ s ω) =
      Real.exp (-loss β μ X θ r ω) - Real.exp (-loss β μ X θ Q ω) := by
  have hc : Continuous fun s => Real.exp (-loss β μ X θ s ω) :=
    Real.continuous_exp.comp (loss_cont C hβ M hθ ω).neg
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.2
    (f := fun s => -Real.exp (-loss β μ X θ s ω))
    (f' := fun s => rate β μ X θ s ω * Real.exp (-loss β μ X θ s ω)) hc.neg.continuousOn
    (fun s hs => ?_) ((rate_interval C hβ M hθ ω r Q).mul_continuousOn hc.continuousOn)
  · rw [h]; ring
  · have hs0 : 0 < s := hr.1.trans_lt hs.1
    have hca : ContinuousAt (fun s => rate β μ X θ s ω) s := by
      have h1 : ContinuousAt (cdf μ) s := hα.continuousAt (Ico_mem_nhds hs0 hs.2)
      exact continuousAt_const.mul (h1.mul (continuousAt_const.sub (slope_path C hβ M ω).continuousAt))
    have hd : HasDerivAt (fun s => loss β μ X θ s ω) (rate β μ X θ s ω) s :=
      intervalIntegral.integral_hasDerivAt_right (rate_interval C hβ M hθ ω 0 s)
        (((rate_meas C hβ M θ).comp
          measurable_prodMk_right).stronglyMeasurable.stronglyMeasurableAtFilter) hca
    refine hd.neg.exp.neg.congr_deriv ?_
    simp only [Pi.neg_apply]
    ring

/-! ### One time -/

private lemma young {θ : ℝ} (hθ : 0 < θ) (x y : ℝ) :
    |x| * y ≤ Real.sqrt θ / 2 * x ^ 2 + (Real.sqrt θ)⁻¹ / 2 * y ^ 2 := by
  have hs : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθ
  have h : 0 ≤ (Real.sqrt θ)⁻¹ / 2 * (Real.sqrt θ * |x| - y) ^ 2 := by positivity
  have e : (Real.sqrt θ)⁻¹ / 2 * (Real.sqrt θ * |x| - y) ^ 2 =
      Real.sqrt θ / 2 * |x| ^ 2 + (Real.sqrt θ)⁻¹ / 2 * y ^ 2 - |x| * y := by
    field_simp
    ring
  rw [e, sq_abs] at h
  linarith

private lemma one_time (C : Cited) (hβ : 0 < β) (M : Model β μ P W X) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hu : ∀ t ∈ Set.Icc 0 (Q : ℝ), ∀ᵐ ω ∂P, 1 - slopeU β μ t (X t ω) ≤ C₀ * Real.exp (-2 * X t ω))
    {θ : ℝ} (hθ : 0 < θ) {r s : ℝ} (hr : r ∈ Set.Icc 0 (Q : ℝ)) (hs : s ∈ Set.Icc r (Q : ℝ)) :
    |∫ ω, (noise W β Q θ (Q : ℝ).toNNReal ω - noise W β Q θ r.toNNReal ω) *
        (rate β μ X θ s ω * Real.exp (-loss β μ X θ s ω)) ∂tilt P W β Q θ| ≤
      θ * β ^ 2 * C₀ * Real.exp (2 * β ^ 2) * (Real.exp (-(2 * β ^ 2 * θ * s)) *
        (Real.sqrt θ / 2 * (s - r) + (Real.sqrt θ)⁻¹ / 2 * Real.exp (8 * β ^ 2))) := by
  have hp := tilt_prob (Q := Q) M θ
  have hB := noise_brownian (Q := Q) M θ
  have hBm : ∀ t, Measurable (noise W β Q θ t) := fun t => (M.measW t).sub_const _
  have hs0 : 0 ≤ s := hr.1.trans hs.1
  have hsQ : s ∈ Set.Icc 0 (Q : ℝ) := ⟨hs0, hs.2⟩
  have hs1 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0, hs.2.trans Q.2.2⟩
  let k : Ω → ℝ := fun ω => rate β μ X θ s ω * Real.exp (-loss β μ X θ s ω)
  have hkh : Measurable[hist W s] k :=
    (rate_hist C hβ M θ hs1).mul (Real.measurable_exp.comp (loss_hist C hβ M θ hs1).neg)
  have hkm : Measurable k := hkh.mono (hist_le M.measW s) le_rfl
  have hk0 (ω : Ω) : 0 ≤ k ω := mul_nonneg (rate_nonneg C hβ hθ.le s ω) (Real.exp_pos _).le
  have hkr (ω : Ω) : k ω ≤ rate β μ X θ s ω :=
    mul_le_of_le_one_right (rate_nonneg C hβ hθ.le s ω)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (loss_nonneg C hβ hθ.le hs0 ω)))
  have hkb (ω : Ω) : ‖k ω‖ ≤ θ * β ^ 2 * 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hk0 ω)]
    exact (hkr ω).trans ((le_abs_self _).trans (rate_bdd C hβ hθ.le s ω))
  have hi (a b : ℝ≥0) : Integrable (fun ω => (noise W β Q θ a ω - noise W β Q θ b ω) * k ω)
      (tilt P W β Q θ) :=
    ((noise_memLp hB a b).integrable one_le_two).mul_bdd hkm.aestronglyMeasurable
      (Eventually.of_forall hkb)
  have horth : ∫ ω, (noise W β Q θ (Q : ℝ).toNNReal ω - noise W β Q θ s.toNNReal ω) * k ω
      ∂tilt P W β Q θ = 0 := by
    refine noise_orth hB hBm (Real.toNNReal_le_toNNReal hs.2) ?_
    rw [Real.coe_toNNReal s hs0]
    exact hkh.mono (hist_noise θ s) le_rfl
  have hsplit : ∫ ω, (noise W β Q θ (Q : ℝ).toNNReal ω - noise W β Q θ r.toNNReal ω) * k ω
      ∂tilt P W β Q θ = ∫ ω, (noise W β Q θ s.toNNReal ω - noise W β Q θ r.toNNReal ω) * k ω
      ∂tilt P W β Q θ := by
    rw [← zero_add (∫ ω, (noise W β Q θ s.toNNReal ω - noise W β Q θ r.toNNReal ω) * k ω
      ∂tilt P W β Q θ), ← horth, ← integral_add (hi _ _) (hi _ _)]
    exact integral_congr_ae (Eventually.of_forall fun ω => by ring)
  change |∫ ω, (noise W β Q θ (Q : ℝ).toNNReal ω - noise W β Q θ r.toNNReal ω) * k ω
      ∂tilt P W β Q θ| ≤ _
  rw [hsplit]
  let c : ℝ := θ * β ^ 2 * C₀ * Real.exp (2 * β ^ 2) * Real.exp (-(2 * β ^ 2 * θ * s))
  have hc : 0 ≤ c := by positivity
  have hsq := ((memLp_two_iff_integrable_sq
    (noise_memLp hB s.toNNReal r.toNNReal).aestronglyMeasurable).mp
    (noise_memLp hB s.toNNReal r.toNNReal)).const_mul (Real.sqrt θ / 2)
  have hex := (exp_noise hB s.toNNReal (-4 * β)).const_mul ((Real.sqrt θ)⁻¹ / 2)
  have hmain : ∫ ω, |noise W β Q θ s.toNNReal ω - noise W β Q θ r.toNNReal ω| * k ω
      ∂tilt P W β Q θ ≤ ∫ ω, c * (Real.sqrt θ / 2 *
        (noise W β Q θ s.toNNReal ω - noise W β Q θ r.toNNReal ω) ^ 2 + (Real.sqrt θ)⁻¹ / 2 *
          Real.exp (-4 * β * noise W β Q θ s.toNNReal ω)) ∂tilt P W β Q θ := by
    refine integral_mono_ae ?_ ((hsq.add hex).const_mul c) ?_
    · refine (hi s.toNNReal r.toNNReal).abs.congr (Eventually.of_forall fun ω => ?_)
      simp only [abs_mul, abs_of_nonneg (hk0 ω)]
    · filter_upwards [tilt_ae (W := W) (β := β) (Q := Q) (hu s hsQ) θ] with ω hω
      have h1 := rate_le_slope (μ := μ) (X := X) C hβ hθ.le s ω
      rw [clamp_eq hs1] at h1
      have h2 : k ω ≤ c * Real.exp (-2 * β * noise W β Q θ s.toNNReal ω) := by
        calc k ω ≤ θ * β ^ 2 * (C₀ * Real.exp (-2 * X s ω)) := (hkr ω).trans
              (h1.trans (mul_le_mul_of_nonneg_left hω (by positivity)))
          _ ≤ θ * β ^ 2 * (C₀ * (Real.exp (2 * β ^ 2) * Real.exp (-(2 * β ^ 2 * θ * s)) *
              Real.exp (-2 * β * noise W β Q θ s.toNNReal ω))) := by
              gcongr
              exact exp_X_le C hβ M θ hsQ ω
          _ = _ := by simp only [c]; ring
      have h3 := young hθ (noise W β Q θ s.toNNReal ω - noise W β Q θ r.toNNReal ω)
        (Real.exp (-2 * β * noise W β Q θ s.toNNReal ω))
      have h4 : Real.exp (-2 * β * noise W β Q θ s.toNNReal ω) ^ 2 =
          Real.exp (-4 * β * noise W β Q θ s.toNNReal ω) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [h4] at h3
      calc _ ≤ |noise W β Q θ s.toNNReal ω - noise W β Q θ r.toNNReal ω| *
            (c * Real.exp (-2 * β * noise W β Q θ s.toNNReal ω)) :=
            mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        _ = c * (|noise W β Q θ s.toNNReal ω - noise W β Q θ r.toNNReal ω| *
            Real.exp (-2 * β * noise W β Q θ s.toNNReal ω)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 hc
  rw [integral_const_mul, integral_add hsq hex, integral_const_mul, integral_const_mul,
    noise_square hB (Real.toNNReal_le_toNNReal hs.1), exp_noise_mean hB,
    Real.coe_toNNReal s hs0, Real.coe_toNNReal r hr.1] at hmain
  have hE : Real.exp ((-4 * β) ^ 2 * s / 2) ≤ Real.exp (8 * β ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    have : β ^ 2 * s ≤ β ^ 2 := mul_le_of_le_one_right (sq_nonneg β) hs1.2
    nlinarith
  calc |∫ ω, (noise W β Q θ s.toNNReal ω - noise W β Q θ r.toNNReal ω) * k ω ∂tilt P W β Q θ|
      ≤ ∫ ω, |noise W β Q θ s.toNNReal ω - noise W β Q θ r.toNNReal ω| * k ω ∂tilt P W β Q θ := by
        refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
        exact integral_congr_ae (Eventually.of_forall fun ω => by
          simp only [abs_mul, abs_of_nonneg (hk0 ω)])
    _ ≤ c * (Real.sqrt θ / 2 * (s - r) + (Real.sqrt θ)⁻¹ / 2 * Real.exp (8 * β ^ 2)) := by
        refine hmain.trans (mul_le_mul_of_nonneg_left ?_ hc)
        gcongr
    _ = _ := by simp only [c]; ring

/-! ### The mean under the changed law -/

private lemma tilt_bound (C : Cited) (hβ : 0 < β) (hα : ContinuousOn (cdf μ) (Set.Ico 0 (Q : ℝ)))
    (M : Model β μ P W X) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hu : ∀ t ∈ Set.Icc 0 (Q : ℝ), ∀ᵐ ω ∂P, 1 - slopeU β μ t (X t ω) ≤ C₀ * Real.exp (-2 * X t ω))
    {θ : ℝ} (hθ : 0 < θ) {r : ℝ} (hr : r ∈ Set.Icc 0 (Q : ℝ)) :
    |∫ ω, (noise W β Q θ (Q : ℝ).toNNReal ω - noise W β Q θ r.toNNReal ω) *
        Real.exp (-loss β μ X θ Q ω) ∂tilt P W β Q θ| ≤
      C₀ * Real.exp (2 * β ^ 2) * (Real.exp (8 * β ^ 2) / 4 + 1 / (8 * β ^ 2)) *
        (Real.sqrt θ)⁻¹ * Real.exp (-(2 * β ^ 2 * θ * r)) := by
  have hp := tilt_prob (Q := Q) M θ
  have hB := noise_brownian (Q := Q) M θ
  have hBm : ∀ t, Measurable (noise W β Q θ t) := fun t => (M.measW t).sub_const _
  have hr1 : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.trans Q.2.2⟩
  let D : Ω → ℝ := fun ω => noise W β Q θ (Q : ℝ).toNNReal ω - noise W β Q θ r.toNNReal ω
  have hD : Integrable D (tilt P W β Q θ) := (noise_memLp hB _ _).integrable one_le_two
  let k : ℝ × Ω → ℝ := fun z =>
    rate β μ X θ z.1 z.2 * Real.exp (-loss β μ X θ (max z.1 0) z.2)
  have hkm : Measurable k := by
    have h := measurable_uncurry_of_continuous_of_measurable
      (u := fun s ω => loss β μ X θ (max s 0) ω)
      (fun ω => (loss_cont C hβ M hθ.le ω).comp (continuous_id.max continuous_const))
      (fun s => loss_meas C hβ M θ _)
    exact (rate_meas C hβ M θ).mul (Real.measurable_exp.comp h.neg)
  have hkb (z : ℝ × Ω) : ‖k z‖ ≤ θ * β ^ 2 * 2 := by
    rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (rate_bdd C hβ hθ.le z.1 z.2)
    rw [Real.norm_eq_abs, Real.abs_exp]
    exact Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (loss_nonneg C hβ hθ.le (le_max_right _ _) z.2))
  have : IsFiniteMeasure (volume.restrict (Set.uIoc r (Q : ℝ))) := by
    rw [Set.uIoc_of_le hr.2]; infer_instance
  have hint : Integrable (Function.uncurry fun s ω => D ω * k (s, ω))
      ((volume.restrict (Set.uIoc r (Q : ℝ))).prod (tilt P W β Q θ)) :=
    (hD.comp_snd (volume.restrict (Set.uIoc r (Q : ℝ)))).mul_bdd hkm.aestronglyMeasurable
      (Eventually.of_forall hkb)
  have hexp (s : ℝ) (hs : 0 ≤ s) : Integrable
      (fun ω => D ω * Real.exp (-loss β μ X θ s ω)) (tilt P W β Q θ) := by
    refine hD.mul_bdd (c := 1)
      (Real.measurable_exp.comp (loss_meas C hβ M θ s).neg).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (loss_nonneg C hβ hθ.le hs ω))
  have horth : ∫ ω, D ω * Real.exp (-loss β μ X θ r ω) ∂tilt P W β Q θ = 0 := by
    refine noise_orth hB hBm (Real.toNNReal_le_toNNReal hr.2) ?_
    rw [Real.coe_toNNReal r hr.1]
    exact (Real.measurable_exp.comp (loss_hist C hβ M θ hr1).neg).mono (hist_noise θ r) le_rfl
  have hks {s : ℝ} (hs : s ∈ Set.uIcc r (Q : ℝ)) (ω : Ω) :
      k (s, ω) = rate β μ X θ s ω * Real.exp (-loss β μ X θ s ω) := by
    rw [Set.uIcc_of_le hr.2] at hs
    simp only [k, max_eq_left (hr.1.trans hs.1)]
  have hI : ∫ ω, D ω * Real.exp (-loss β μ X θ Q ω) ∂tilt P W β Q θ =
      -∫ s in r..Q, ∫ ω, D ω * k (s, ω) ∂tilt P W β Q θ := by
    rw [intervalIntegral_integral_swap hint, eq_neg_iff_add_eq_zero, ← horth]
    have e (ω : Ω) : (∫ s in r..Q, D ω * k (s, ω)) =
        D ω * Real.exp (-loss β μ X θ r ω) - D ω * Real.exp (-loss β μ X θ Q ω) := by
      rw [intervalIntegral.integral_const_mul, ← mul_sub, ← weight_ftc C hβ hα M hθ.le hr ω]
      congr 1
      exact intervalIntegral.integral_congr fun s hs => hks hs ω
    simp only [e]
    rw [integral_sub (hexp r hr.1) (hexp Q Q.2.1)]
    ring
  have hκ : 0 < 2 * β ^ 2 * θ := by positivity
  have hsq : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθ
  let K : ℝ := θ * β ^ 2 * C₀ * Real.exp (2 * β ^ 2)
  have hK : 0 ≤ K := by positivity
  have hc : Continuous fun s : ℝ => K * (Real.exp (-(2 * β ^ 2 * θ * s)) *
      (Real.sqrt θ / 2 * (s - r) + (Real.sqrt θ)⁻¹ / 2 * Real.exp (8 * β ^ 2))) := by fun_prop
  change |∫ ω, D ω * Real.exp (-loss β μ X θ Q ω) ∂tilt P W β Q θ| ≤ _
  rw [hI, abs_neg]
  calc |∫ s in r..Q, ∫ ω, D ω * k (s, ω) ∂tilt P W β Q θ|
      ≤ ∫ s in r..Q, K * (Real.exp (-(2 * β ^ 2 * θ * s)) *
          (Real.sqrt θ / 2 * (s - r) + (Real.sqrt θ)⁻¹ / 2 * Real.exp (8 * β ^ 2))) := by
        rw [← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le hr.2 (Eventually.of_forall
          fun s hs => ?_) (hc.intervalIntegrable _ _)
        have hs' : s ∈ Set.Icc r (Q : ℝ) := ⟨hs.1.le, hs.2⟩
        simp only [hks (Set.uIcc_of_le hr.2 ▸ hs')]
        exact one_time C hβ M hC₀ hu hθ hr hs'
    _ ≤ K * (Real.exp (-(2 * β ^ 2 * θ * r)) *
          ((Real.sqrt θ)⁻¹ / 2 * Real.exp (8 * β ^ 2) / (2 * β ^ 2 * θ) +
            Real.sqrt θ / 2 / (2 * β ^ 2 * θ) ^ 2)) := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (exp_tail hκ (by positivity) (by positivity) hr.2) hK
    _ = _ := by
        have hθ2 : θ = Real.sqrt θ ^ 2 := (Real.sq_sqrt hθ.le).symm
        have e : K * ((Real.sqrt θ)⁻¹ / 2 * Real.exp (8 * β ^ 2) / (2 * β ^ 2 * θ) +
            Real.sqrt θ / 2 / (2 * β ^ 2 * θ) ^ 2) =
            C₀ * Real.exp (2 * β ^ 2) * (Real.exp (8 * β ^ 2) / 4 + 1 / (8 * β ^ 2)) *
              (Real.sqrt θ)⁻¹ := by
          simp only [K]
          generalize Real.exp (2 * β ^ 2) = a
          generalize Real.exp (8 * β ^ 2) = b
          generalize Real.sqrt θ = x at hθ2 hsq ⊢
          subst hθ2
          field_simp
          ring
        rw [← e]
        ring

/-! ### Back to the original law -/

private lemma exp_end (C : Cited) (hβ : 0 < β) (M : Model β μ P W X) {θ : ℝ} (hθ : 0 ≤ θ) :
    Integrable (fun ω => Real.exp (θ * X Q ω)) P := by
  refine ((exp_noise M.brown (Q : ℝ).toNNReal (θ * β)).const_mul
    (Real.exp (θ * β ^ 2 * ∫ s in (0 : ℝ)..Q, cdf μ s))).mono'
    (Real.measurable_exp.comp ((M.measX Q).const_mul θ)).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp, ← Real.exp_add, endpoint C hβ M θ ω]
  exact Real.exp_le_exp.mpr (by linarith [loss_nonneg (μ := μ) (X := X) C hβ hθ Q.2.1 ω])

theorem noise_bound (C : Cited) (hβ : 0 < β) (hμ : IsParisiMeasure β μ)
    (hQ : IsGreatest (μ : Measure Level).support Q)
    (hα : ContinuousOn (cdf μ) (Set.Ico 0 (Q : ℝ))) (M : Model β μ P W X) :
    ∃ D : ℝ, 0 < D ∧ ∀ θ : ℝ, 1 ≤ θ → ∀ r ∈ Set.Icc 0 (Q : ℝ),
      |∫ ω, (W (Q : ℝ).toNNReal ω - W r.toNNReal ω) * Real.exp (θ * X Q ω) ∂P -
          θ * β * (Q - r) * ∫ ω, Real.exp (θ * X Q ω) ∂P| ≤
        D * amp β μ Q θ * (Real.sqrt θ)⁻¹ * Real.exp (-(2 * β ^ 2 * θ * r)) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, ht⟩ := tail_bounds C hβ hμ hQ M
  have hu : ∀ t ∈ Set.Icc 0 (Q : ℝ), ∀ᵐ ω ∂P,
      1 - slopeU β μ t (X t ω) ≤ C₀ * Real.exp (-2 * X t ω) :=
    fun t h => (ht t h).mono fun ω h => h.2
  refine ⟨C₀ * Real.exp (2 * β ^ 2) * (Real.exp (8 * β ^ 2) / 4 + 1 / (8 * β ^ 2)),
    by positivity, fun θ hθ r hr => ?_⟩
  have hθ0 : 0 < θ := one_pos.trans_le hθ
  have hamp : 0 < amp β μ Q θ := Real.exp_pos _
  have hE := exp_end (Q := Q) C hβ M hθ0.le
  have hE2 : MemLp (fun ω => Real.exp (θ * X Q ω)) 2 P := by
    refine (memLp_two_iff_integrable_sq hE.aestronglyMeasurable).mpr
      ((exp_end (Q := Q) C hβ M (θ := 2 * θ) (by positivity)).congr
        (Eventually.of_forall fun ω => ?_))
    simp only
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hi : Integrable (fun ω => (W (Q : ℝ).toNNReal ω - W r.toNNReal ω) * Real.exp (θ * X Q ω)) P :=
    (noise_memLp M.brown _ _).integrable_mul hE2
  have hn (ω : Ω) : noise W β Q θ (Q : ℝ).toNNReal ω - noise W β Q θ r.toNNReal ω =
      W (Q : ℝ).toNNReal ω - W r.toNNReal ω - θ * β * (Q - r) := by
    rw [noise, noise, min_self, min_eq_left (Real.toNNReal_le_toNNReal hr.2),
      Real.coe_toNNReal _ Q.2.1, Real.coe_toNNReal _ hr.1]
    ring
  have e : ∫ ω, (W (Q : ℝ).toNNReal ω - W r.toNNReal ω) * Real.exp (θ * X Q ω) ∂P -
      θ * β * (Q - r) * ∫ ω, Real.exp (θ * X Q ω) ∂P =
      amp β μ Q θ * ∫ ω, (noise W β Q θ (Q : ℝ).toNNReal ω - noise W β Q θ r.toNNReal ω) *
        Real.exp (-loss β μ X θ Q ω) ∂tilt P W β Q θ := by
    rw [← weight_eq C hβ M θ, ← integral_const_mul, ← integral_sub hi (hE.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [hn]
    ring
  rw [e, abs_mul, abs_of_pos hamp]
  refine (mul_le_mul_of_nonneg_left (tilt_bound C hβ hα M hC₀ hu hθ0 hr) hamp.le).trans
    (le_of_eq ?_)
  ring

end SpinGlass.Sph
