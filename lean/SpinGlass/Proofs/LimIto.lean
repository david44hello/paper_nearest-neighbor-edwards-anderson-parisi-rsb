-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.SphDecay

/-! One small time step of the scalar equation beyond the top of the support. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Cav

variable {β : ℝ} {μ : ProbabilityMeasure Level} {Ω₀ : Type} [MeasurableSpace Ω₀]
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {W₀ : ℝ≥0 → Ω₀ → ℝ} {X₀ : ℝ → Ω₀ → ℝ}

private theorem mvt {f f' : ℝ → ℝ} {L r : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hb : ∀ x, |x| ≤ r → |f' x| ≤ L) {u : ℝ} (hu : |u| ≤ r) : |f u - f 0| ≤ L * |u| := by
  have hr : 0 ≤ r := (abs_nonneg u).trans hu
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.Icc (-r) r) (f := f)
    (f' := f') (C := L) (x := 0) (y := u) (fun x _ => (hf x).hasDerivWithinAt)
    (fun x hx => by rw [Real.norm_eq_abs]; exact hb x (abs_le.2 hx)) (convex_Icc _ _)
    ⟨by linarith, hr⟩ (abs_le.1 hu)
  simpa [Real.norm_eq_abs] using h

private theorem taylor {φ φ₁ φ₂ : ℝ → ℝ} {K : ℝ} (hK0 : 0 ≤ K) (h₁ : ∀ x, HasDerivAt φ (φ₁ x) x)
    (h₂ : ∀ x, HasDerivAt φ₁ (φ₂ x) x) (hL : ∀ x y, |φ₂ x - φ₂ y| ≤ K * |x - y|) (x u : ℝ) :
    |φ (x + u) - φ x - φ₁ x * u - φ₂ x * u ^ 2 / 2| ≤ K * |u| ^ 3 := by
  have s1 : ∀ v, |v| ≤ |u| → |φ₁ (x + v) - φ₁ x - φ₂ x * v| ≤ K * |u| * |v| := fun v hv => by
    have h := mvt (f := fun v => φ₁ (x + v) - φ₂ x * v) (f' := fun v => φ₂ (x + v) - φ₂ x)
      (L := K * |u|) (r := |u|) (fun y => by
        exact (HasDerivAt.fun_sub ((h₂ (x + y)).comp_const_add x y)
          ((hasDerivAt_id y).const_mul (φ₂ x))).congr_deriv (by simp))
      (fun y hy => by
        have h := hL (x + y) x
        rw [add_sub_cancel_left] at h
        exact h.trans (mul_le_mul_of_nonneg_left hy hK0)) hv
    simp only [add_zero, mul_zero, sub_zero] at h
    rwa [show φ₁ (x + v) - φ₁ x - φ₂ x * v = φ₁ (x + v) - φ₂ x * v - φ₁ x by ring]
  have h := mvt (f := fun v => φ (x + v) - φ₁ x * v - φ₂ x * (v ^ 2 / 2))
    (f' := fun v => φ₁ (x + v) - φ₁ x - φ₂ x * v) (L := K * |u| * |u|) (r := |u|) (fun y => by
      have h3 := (((hasDerivAt_id y).pow 2).div_const 2).const_mul (φ₂ x)
      have h4 := (((h₁ (x + y)).comp_const_add x y).sub
        ((hasDerivAt_id y).const_mul (φ₁ x))).sub h3
      refine h4.congr_deriv ?_
      simp) (fun y hy => (s1 y hy).trans
        (mul_le_mul_of_nonneg_left hy (mul_nonneg hK0 (abs_nonneg _)))) le_rfl
  simp only [add_zero, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div] at h
  rw [show φ (x + u) - φ x - φ₁ x * u - φ₂ x * u ^ 2 / 2 =
    φ (x + u) - φ₁ x * u - φ₂ x * (u ^ 2 / 2) - φ x by ring]
  exact h.trans (le_of_eq (by ring))

private theorem tanh_deriv (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have he : (fun y => Real.sinh y / Real.cosh y) = Real.tanh :=
    funext fun y => (Real.tanh_eq_sinh_div_cosh y).symm
  rw [← he]
  refine (HasDerivAt.fun_div (Real.hasDerivAt_sinh x) (Real.hasDerivAt_cosh x)
    (Real.cosh_pos x).ne').congr_deriv ?_
  rw [show Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 by
    nlinarith [Real.cosh_sq x]]

private theorem tanh_lip (x y : ℝ) : |Real.tanh x - Real.tanh y| ≤ |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ) (f := Real.tanh)
    (f' := fun x => 1 / Real.cosh x ^ 2) (C := 1) (x := y) (y := x)
    (fun x _ => (tanh_deriv x).hasDerivWithinAt)
    (fun x _ => by
      have h1 : (1 : ℝ) ≤ Real.cosh x ^ 2 := one_le_pow₀ (Real.one_le_cosh x)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ h1 (by positivity)) convex_univ (Set.mem_univ _) (Set.mem_univ _)
  simpa [Real.norm_eq_abs] using h

private theorem tanh_cts : Continuous Real.tanh :=
  continuous_iff_continuousAt.2 fun x => (tanh_deriv x).continuousAt

private theorem tanh_one (x : ℝ) : |Real.tanh x| ≤ 1 :=
  abs_le.2 ⟨(Real.neg_one_lt_tanh x).le, (Real.tanh_lt_one x).le⟩

private theorem noise_law (hW : IsBrownianReal W₀ P₀) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    P₀.map (fun ω => W₀ t.toNNReal ω - W₀ s.toNNReal ω) =
      (gaussianReal 0 1).map (fun x => √(t - s) * x) := by
  have h : P₀.map (fun ω => W₀ t.toNNReal ω - W₀ s.toNNReal ω) = _ :=
    (hW.toIsPreBrownianReal.hasLaw_sub t.toNNReal s.toNNReal).map_eq
  rw [h, gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  ext
  change dist (t.toNNReal : ℝ) (s.toNNReal : ℝ) = √(t - s) ^ 2
  rw [Real.sq_sqrt (sub_nonneg.2 hst), Real.coe_toNNReal _ hs, Real.coe_toNNReal _ (hs.trans hst),
    Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hst)]

private theorem noise_mean (hW : IsBrownianReal W₀ P₀) (hm : ∀ t, Measurable (W₀ t)) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) {F : ℝ → ℝ} (hF : Continuous F) :
    ∫ ω, F (W₀ t.toNNReal ω - W₀ s.toNNReal ω) ∂P₀ =
      ∫ x, F (√(t - s) * x) ∂gaussianReal 0 1 := by
  have h1 := integral_map (μ := P₀) (φ := fun ω => W₀ t.toNNReal ω - W₀ s.toNNReal ω) (f := F)
    ((hm _).sub (hm _)).aemeasurable hF.aestronglyMeasurable
  rw [noise_law hW hs hst] at h1
  rw [← h1, integral_map (by fun_prop) hF.aestronglyMeasurable]

private theorem noise_int (hW : IsBrownianReal W₀ P₀) (hm : ∀ t, Measurable (W₀ t)) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) {F : ℝ → ℝ} (hF : Continuous F)
    (hi : Integrable (fun x => F (√(t - s) * x)) (gaussianReal 0 1)) :
    Integrable (fun ω => F (W₀ t.toNNReal ω - W₀ s.toNNReal ω)) P₀ := by
  have h1 : Integrable F ((gaussianReal 0 1).map (fun x => √(t - s) * x)) :=
    (integrable_map_measure hF.aestronglyMeasurable (by fun_prop)).2 hi
  rw [← noise_law hW hs hst] at h1
  exact (integrable_map_measure hF.aestronglyMeasurable
    ((hm _).sub (hm _)).aemeasurable).1 h1

private theorem mom_int (nn : ℕ) (hn : nn ≠ 0) :
    Integrable (fun x : ℝ => |x| ^ nn) (gaussianReal 0 1) := by
  have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) (nn : ℝ≥0∞) (by simp)).integrable_norm_pow hn
  simpa [Real.norm_eq_abs] using h

private theorem abs_scale {c : ℝ} (hc : 0 ≤ c) (x : ℝ) (nn : ℕ) :
    |c * x| ^ nn = c ^ nn * |x| ^ nn := by rw [abs_mul, abs_of_nonneg hc, mul_pow]

private theorem noise_abs (hW : IsBrownianReal W₀ P₀) (hm : ∀ t, Measurable (W₀ t)) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) {nn : ℕ} (hn : nn ≠ 0) :
    Integrable (fun ω => |W₀ t.toNNReal ω - W₀ s.toNNReal ω| ^ nn) P₀ ∧
    ∫ ω, |W₀ t.toNNReal ω - W₀ s.toNNReal ω| ^ nn ∂P₀ =
      √(t - s) ^ nn * ∫ x, |x| ^ nn ∂gaussianReal 0 1 := by
  have hF : Continuous fun x : ℝ => |x| ^ nn := by fun_prop
  constructor
  · refine noise_int hW hm hs hst hF ?_
    simp only [abs_scale (Real.sqrt_nonneg _)]
    exact (mom_int nn hn).const_mul _
  · rw [noise_mean hW hm hs hst hF]
    simp only [abs_scale (Real.sqrt_nonneg _)]
    exact integral_const_mul _ _

private theorem noise_zero (hW : IsBrownianReal W₀ P₀) (s t : ℝ) :
    ∫ ω, (W₀ t.toNNReal ω - W₀ s.toNNReal ω) ∂P₀ = 0 := by
  rw [integral_sub (hW.integrable_eval _) (hW.integrable_eval _), hW.integral_eval,
    hW.integral_eval, sub_zero]

private theorem noise_sq (hW : IsBrownianReal W₀ P₀) (hm : ∀ t, Measurable (W₀ t)) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) :
    ∫ ω, (W₀ t.toNNReal ω - W₀ s.toNNReal ω) ^ 2 ∂P₀ = t - s := by
  have h := (noise_abs hW hm hs hst (nn := 2) two_ne_zero).2
  simp only [sq_abs] at h
  rw [h, Real.sq_sqrt (sub_nonneg.2 hst)]
  have h2 : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    have h3 := variance_of_integral_eq_zero (μ := gaussianReal 0 1) (X := fun x : ℝ => x)
      measurable_id'.aemeasurable (by simp)
    rw [variance_fun_id_gaussianReal] at h3
    simpa using h3.symm
  rw [h2, mul_one]

private theorem noise_indep (hW : IsBrownianReal W₀ P₀) {r q : ℝ≥0} (hrq : r ≤ q) {F : Ω₀ → ℝ}
    (hF : Measurable[Sph.hist W₀ r] F) : IndepFun F (fun ω => W₀ q ω - W₀ r ω) P₀ := by
  have hi := hW.toIsPreBrownianReal.indepFun_shift r
  have hev : Measurable fun x : ℝ≥0 → ℝ => x (q - r) := measurable_pi_apply _
  have hi2 := hi.comp hev measurable_id
  rw [IndepFun_iff_Indep] at hi2
  have hle : MeasurableSpace.comap F inferInstance ≤
      MeasurableSpace.comap (id ∘ fun ω (t : Set.Iic r) => W₀ t ω) inferInstance := by
    refine hF.comap_le.trans (iSup_le fun t => ?_)
    refine Measurable.comap_le ?_
    have ht : t.1 ≤ r := by exact_mod_cast t.2
    have he : Measurable fun x : Set.Iic r → ℝ => x ⟨t.1, ht⟩ := measurable_pi_apply _
    exact he.comp (comap_measurable (id ∘ fun ω (t : Set.Iic r) => W₀ t ω))
  refine IndepFun.symm ?_
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le_right ?_ hle
  convert hi2 using 2
  funext ω
  simp [add_tsub_cancel_of_le hrq]

/-- The mean of the time integral of the increments. -/
private theorem noise_avg (hW : IsBrownianReal W₀ P₀) (hm : ∀ t, Measurable (W₀ t))
    (hc : ∀ ω, Continuous fun t => W₀ t ω) {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) :
    Integrable (fun ω => ∫ s in t..t + h, |W₀ s.toNNReal ω - W₀ t.toNNReal ω|) P₀ ∧
    ∫ ω, (∫ s in t..t + h, |W₀ s.toNNReal ω - W₀ t.toNNReal ω|) ∂P₀ ≤
      h * (√h * ∫ x, |x| ^ 1 ∂gaussianReal 0 1) := by
  set c₁ := ∫ x, |x| ^ 1 ∂gaussianReal 0 1 with hc₁
  have hc0 : 0 ≤ c₁ := integral_nonneg fun x => by positivity
  set ν : Measure ℝ := volume.restrict (Set.Ioc t (t + h)) with hν
  have hle : t ≤ t + h := by linarith
  have hj : Measurable (Function.uncurry fun (s : ℝ) ω => |W₀ s.toNNReal ω - W₀ t.toNNReal ω|) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω => (((hc ω).comp continuous_real_toNNReal).sub continuous_const).abs)
      (fun s => ((hm _).sub (hm _)).norm)
  have hj2 : Measurable (Function.uncurry fun ω (s : ℝ) =>
      |W₀ s.toNNReal ω - W₀ t.toNNReal ω|) := hj.comp measurable_swap
  have hmem : ∀ᵐ s ∂ν, s ∈ Set.Ioc t (t + h) := ae_restrict_mem measurableSet_Ioc
  have hval : ∀ s ∈ Set.Ioc t (t + h),
      ∫ ω, |W₀ s.toNNReal ω - W₀ t.toNNReal ω| ∂P₀ = √(s - t) * c₁ := fun s hs => by
    have := (noise_abs hW hm ht hs.1.le (nn := 1) one_ne_zero).2
    rw [pow_one] at this
    simp only [pow_one] at this hc₁
    rw [hc₁]
    exact this
  have hsi : Integrable (fun s => √(s - t) * c₁) ν := by
    have : Continuous fun s => √(s - t) * c₁ := by fun_prop
    exact (this.integrableOn_Icc (a := t) (b := t + h)).mono_set Set.Ioc_subset_Icc_self
  have hint : Integrable (Function.uncurry fun ω (s : ℝ) =>
      |W₀ s.toNNReal ω - W₀ t.toNNReal ω|) (P₀.prod ν) := by
    refine (integrable_prod_iff' hj2.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [hmem] with s hs
      have := (noise_abs hW hm ht hs.1.le (nn := 1) one_ne_zero).1
      simp only [pow_one] at this
      exact this
    · refine hsi.congr ?_
      filter_upwards [hmem] with s hs
      rw [← hval s hs]
      simp [Function.uncurry]
  have hco : ∀ ω, ∫ s in t..t + h, |W₀ s.toNNReal ω - W₀ t.toNNReal ω| =
      ∫ s, |W₀ s.toNNReal ω - W₀ t.toNNReal ω| ∂ν := fun ω =>
    intervalIntegral.integral_of_le hle
  simp only [hco]
  refine ⟨hint.integral_prod_left, ?_⟩
  rw [integral_integral_swap hint, integral_congr_ae (hmem.mono hval)]
  calc ∫ s, √(s - t) * c₁ ∂ν ≤ ∫ _, √h * c₁ ∂ν := by
        refine integral_mono_ae hsi (integrable_const _) (hmem.mono fun s hs => ?_)
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith [hs.2])) hc0
    _ = h * (√h * c₁) := by
        rw [integral_const, smul_eq_mul]
        congr 1
        simp [hν, Measure.real, hh]

/-- The increment of the path beyond `Q`. -/
private theorem path_step (C : Cited) (hβ : 0 < β) {Q : ℝ} (hQ : 0 ≤ Q)
    (hT : ∀ t ∈ Set.Icc Q 1, ∀ x, cdf μ t = 1 ∧ slopeU β μ t x = Real.tanh x)
    (M : Sph.Model β μ P₀ W₀ X₀) (ω : Ω₀) {t s : ℝ} (ht : Q ≤ t) (hts : t ≤ s) (hs : s ≤ 1) :
    X₀ s ω - X₀ t ω = β * (W₀ s.toNNReal ω - W₀ t.toNNReal ω) +
      β ^ 2 * ∫ v in t..s, Real.tanh (X₀ v ω) := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have ht1 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨hQ.trans ht, hts.trans hs⟩
  have hs1 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨ht1.1.trans hts, hs⟩
  have e1 := (M.flow ω).2 s hs1
  have e2 := (M.flow ω).2 t ht1
  simp only at e1 e2
  have h3 := intervalIntegral.integral_interval_sub_left (Sph.Weight.drift_interval C hβ M ω h0 hs1)
    (Sph.Weight.drift_interval C hβ M ω h0 ht1)
  have h4 : ∫ v in t..s, Sph.drift β μ v (X₀ v ω) = β ^ 2 * ∫ v in t..s, Real.tanh (X₀ v ω) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le hts] at hv
    have := hT v ⟨ht.trans hv.1, hv.2.trans hs⟩ (X₀ v ω)
    simp only [Sph.drift]
    rw [this.1, this.2, one_mul]
  rw [h4] at h3
  linarith

private theorem time_abs (x : ℝ → ℝ) {t s : ℝ} (hts : t ≤ s) :
    |∫ v in t..s, Real.tanh (x v)| ≤ s - t := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := s) (C := 1)
    (f := fun v => Real.tanh (x v)) (fun v _ => tanh_one _)
  rwa [one_mul, abs_of_nonneg (sub_nonneg.2 hts), Real.norm_eq_abs] at h

theorem step_expand (C : Cited) (hβ : 0 < β) {Q : ℝ} (hQ : 0 ≤ Q)
    (hT : ∀ t ∈ Set.Icc Q 1, ∀ x, cdf μ t = 1 ∧ slopeU β μ t x = Real.tanh x)
    (M : Sph.Model β μ P₀ W₀ X₀) {φ φ₁ φ₂ : ℝ → ℝ} {K : ℝ} (h₁ : ∀ x, HasDerivAt φ (φ₁ x) x)
    (h₂ : ∀ x, HasDerivAt φ₁ (φ₂ x) x) (hK : ∀ x, |φ x| ≤ K ∧ |φ₁ x| ≤ K ∧ |φ₂ x| ≤ K)
    (hL : ∀ x y, |φ₂ x - φ₂ y| ≤ K * |x - y|) :
    ∃ B : ℝ, ∀ t h : ℝ, Q ≤ t → 0 ≤ h → t + h ≤ 1 →
      |∫ ω, φ (X₀ (t + h) ω) ∂P₀ - ∫ ω, φ (X₀ t ω) ∂P₀ - h * (β ^ 2 *
        ∫ ω, (φ₂ (X₀ t ω) / 2 + Real.tanh (X₀ t ω) * φ₁ (X₀ t ω)) ∂P₀)| ≤
          B * (h * Real.sqrt h) := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0).1
  have cφ : Continuous φ := continuous_iff_continuousAt.2 fun x => (h₁ x).continuousAt
  have cφ₁ : Continuous φ₁ := continuous_iff_continuousAt.2 fun x => (h₂ x).continuousAt
  have cφ₂ : Continuous φ₂ := by
    have : LipschitzWith K.toNNReal φ₂ := LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hK0]; exact hL x y
    exact this.continuous
  set c₁ := ∫ x, |x| ^ 1 ∂gaussianReal 0 1 with hc₁
  set c₃ := ∫ x, |x| ^ 3 ∂gaussianReal 0 1 with hc₃
  have hc1 : 0 ≤ c₁ := integral_nonneg fun x => by positivity
  have hc3 : 0 ≤ c₃ := integral_nonneg fun x => by positivity
  refine ⟨K * β ^ 2 * (β * c₁ + β ^ 2) + K * (β ^ 3 * c₁ + β ^ 4) +
    K * (4 * (β ^ 3 * c₃ + β ^ 6)), fun t h ht hh hth => ?_⟩
  have ht0 : 0 ≤ t := hQ.trans ht
  have hle : t ≤ t + h := by linarith
  have ht1 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0, hle.trans hth⟩
  have hh1 : h ≤ 1 := by linarith
  have hW := M.brown
  have hm := M.measW
  set X := X₀ t with hX
  have mX : Measurable X := M.measX t
  set Δ : Ω₀ → ℝ := fun ω => W₀ (t + h).toNNReal ω - W₀ t.toNNReal ω with hΔ
  have mΔ : Measurable Δ := (hm _).sub (hm _)
  set I : Ω₀ → ℝ := fun ω => ∫ v in t..t + h, Real.tanh (X₀ v ω) with hI
  set A : Ω₀ → ℝ := fun ω => ∫ s in t..t + h, |W₀ s.toNNReal ω - W₀ t.toNNReal ω| with hA
  have hU : ∀ ω, X₀ (t + h) ω = X ω + (β * Δ ω + β ^ 2 * I ω) := fun ω => by
    rw [← path_step C hβ hQ hT M ω ht hle hth]; ring
  have hI1 : ∀ ω, |I ω| ≤ h := fun ω => by
    have := time_abs (fun v => X₀ v ω) hle
    rwa [add_sub_cancel_left] at this
  have cX : ∀ ω, ContinuousOn (fun v => X₀ v ω) (Set.uIcc t (t + h)) := fun ω =>
    (M.flow ω).1.mono (by rw [Set.uIcc_of_le hle]; exact Set.Icc_subset_Icc ht0 hth)
  have hJ : ∀ ω, |I ω - h * Real.tanh (X ω)| ≤ β * A ω + β ^ 2 * h ^ 2 := fun ω => by
    have e1 : I ω - h * Real.tanh (X ω) =
        ∫ v in t..t + h, (Real.tanh (X₀ v ω) - Real.tanh (X ω)) := by
      have hti : IntervalIntegrable (fun v => Real.tanh (X₀ v ω)) volume t (t + h) :=
        (tanh_cts.comp_continuousOn (cX ω)).intervalIntegrable
      rw [intervalIntegral.integral_sub hti intervalIntegrable_const, intervalIntegral.integral_const, add_sub_cancel_left,
        smul_eq_mul]
    have cW : Continuous fun s : ℝ => |W₀ s.toNNReal ω - W₀ t.toNNReal ω| :=
      (((M.contW ω).comp continuous_real_toNNReal).sub continuous_const).abs
    have hb : ∀ᵐ v ∂volume, v ∈ Set.Ioc t (t + h) →
        ‖Real.tanh (X₀ v ω) - Real.tanh (X ω)‖ ≤
          β * |W₀ v.toNNReal ω - W₀ t.toNNReal ω| + β ^ 2 * h := by
      refine Eventually.of_forall fun v hv => ?_
      rw [Real.norm_eq_abs]
      refine (tanh_lip _ _).trans ?_
      rw [path_step C hβ hQ hT M ω ht hv.1.le (hv.2.trans hth)]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos hβ]
      · rw [abs_mul, abs_of_nonneg (sq_nonneg β)]
        exact mul_le_mul_of_nonneg_left
          ((time_abs (fun v => X₀ v ω) hv.1.le).trans (by linarith [hv.2])) (sq_nonneg β)
    have hi1 : IntervalIntegrable (fun v : ℝ => β * |W₀ v.toNNReal ω - W₀ t.toNNReal ω|)
        volume t (t + h) := (continuous_const.mul cW).intervalIntegrable _ _
    have h3 := intervalIntegral.norm_integral_le_of_norm_le hle hb
      (hi1.add intervalIntegrable_const)
    rw [e1]
    rw [Real.norm_eq_abs] at h3
    refine h3.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_add hi1 intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, add_sub_cancel_left,
      smul_eq_mul]
    ring
  -- moments
  have hA1 := noise_avg hW hm M.contW ht0 hh
  have hd : t + h - t = h := by ring
  have hΔ1 := noise_abs hW hm ht0 hle (nn := 1) one_ne_zero
  have hΔ3 := noise_abs hW hm ht0 hle (nn := 3) three_ne_zero
  have hΔ2 := noise_abs hW hm ht0 hle (nn := 2) two_ne_zero
  have hΔ0 := noise_zero hW t (t + h)
  have hΔs := noise_sq hW hm ht0 hle
  rw [hd] at hΔ1 hΔ3 hΔ2 hΔs
  have hhist : Measurable[Sph.hist W₀ (t.toNNReal : ℝ)] X := by
    rw [Real.coe_toNNReal _ ht0]; exact M.adapted t ht1
  have hind : IndepFun X Δ P₀ := noise_indep hW (Real.toNNReal_le_toNNReal hle) hhist
  have bdd : ∀ {ψ : ℝ → ℝ} {Z : Ω₀ → ℝ}, Continuous ψ → (∀ x, |ψ x| ≤ K) → Measurable Z →
      Integrable (fun ω => ψ (Z ω)) P₀ := fun hc hb hz =>
    Integrable.of_bound (hc.measurable.comp hz).aestronglyMeasurable K
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hb _)
  have i1 := bdd cφ (fun x => (hK x).1) (M.measX (t + h))
  have i2 := bdd cφ (fun x => (hK x).1) mX
  have i3 := bdd cφ₁ (fun x => (hK x).2.1) mX
  have i4 := bdd cφ₂ (fun x => (hK x).2.2) mX
  have i5 : Integrable (fun ω => Real.tanh (X ω) * φ₁ (X ω)) P₀ :=
    i3.bdd_mul (c := 1) (tanh_cts.measurable.comp mX).aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact tanh_one _)
  have i6 : Integrable (fun ω => φ₂ (X ω) / 2 + Real.tanh (X ω) * φ₁ (X ω)) P₀ :=
    (i4.div_const 2).add i5
  have iΔ : Integrable Δ P₀ := (hW.integrable_eval _).sub (hW.integrable_eval _)
  have iΔ2 : Integrable (fun ω => Δ ω ^ 2 - h) P₀ := by
    have := hΔ2.1
    simp only [sq_abs] at this
    exact this.sub (integrable_const _)
  have m1i : Integrable (fun ω => φ₁ (X ω) * Δ ω) P₀ :=
    (hind.comp cφ₁.measurable measurable_id).integrable_mul i3 iΔ
  have m2i : Integrable (fun ω => φ₂ (X ω) * (Δ ω ^ 2 - h)) P₀ :=
    (hind.comp cφ₂.measurable
      ((measurable_id.pow_const 2).sub_const h)).integrable_mul i4 iΔ2
  have m1 : ∫ ω, φ₁ (X ω) * Δ ω ∂P₀ = 0 := by
    have := (hind.comp cφ₁.measurable measurable_id).integral_fun_mul_eq_mul_integral
      i3.aestronglyMeasurable iΔ.aestronglyMeasurable
    refine this.trans ?_
    rw [show ∫ ω, (id ∘ Δ) ω ∂P₀ = 0 from hΔ0, mul_zero]
  have m2 : ∫ ω, φ₂ (X ω) * (Δ ω ^ 2 - h) ∂P₀ = 0 := by
    have := (hind.comp cφ₂.measurable
      ((measurable_id.pow_const 2).sub_const h)).integral_fun_mul_eq_mul_integral
      i4.aestronglyMeasurable iΔ2.aestronglyMeasurable
    refine this.trans ?_
    have h0 : ∫ ω, (Δ ω ^ 2 - h) ∂P₀ = 0 := by
      have i7 := hΔ2.1
      simp only [sq_abs] at i7
      rw [integral_sub i7 (integrable_const _), hΔs]
      simp
    rw [show ∫ ω, ((fun x => id x ^ 2 - h) ∘ Δ) ω ∂P₀ = 0 from h0, mul_zero]
  -- the rest, path by path
  set R : Ω₀ → ℝ := fun ω => φ (X₀ (t + h) ω) - φ (X ω) -
    h * (β ^ 2 * (φ₂ (X ω) / 2 + Real.tanh (X ω) * φ₁ (X ω))) - β * (φ₁ (X ω) * Δ ω) -
      β ^ 2 / 2 * (φ₂ (X ω) * (Δ ω ^ 2 - h)) with hR
  have hRi : ∫ ω, R ω ∂P₀ = ∫ ω, φ (X₀ (t + h) ω) ∂P₀ - ∫ ω, φ (X ω) ∂P₀ - h * (β ^ 2 *
      ∫ ω, (φ₂ (X ω) / 2 + Real.tanh (X ω) * φ₁ (X ω)) ∂P₀) := by
    have j1 : Integrable (fun ω => φ (X₀ (t + h) ω) - φ (X ω)) P₀ := i1.sub i2
    have j2 := (i6.const_mul (β ^ 2)).const_mul h
    have j3 := m1i.const_mul β
    have j4 := m2i.const_mul (β ^ 2 / 2)
    have j5 : Integrable (fun ω => φ (X₀ (t + h) ω) - φ (X ω) -
        h * (β ^ 2 * (φ₂ (X ω) / 2 + Real.tanh (X ω) * φ₁ (X ω)))) P₀ := j1.sub j2
    have j6 : Integrable (fun ω => φ (X₀ (t + h) ω) - φ (X ω) -
        h * (β ^ 2 * (φ₂ (X ω) / 2 + Real.tanh (X ω) * φ₁ (X ω))) -
          β * (φ₁ (X ω) * Δ ω)) P₀ := j5.sub j3
    simp only [hR]
    rw [integral_sub j6 j4, integral_sub j5 j3, integral_sub j1 j2,
      integral_sub i1 i2, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, m1, m2, mul_zero, mul_zero, sub_zero, sub_zero]
  set D : Ω₀ → ℝ := fun ω => K * β ^ 2 * (β * A ω + β ^ 2 * h ^ 2) +
    K * (β ^ 3 * h * |Δ ω| ^ 1 + β ^ 4 * h ^ 2) +
      K * (4 * (β ^ 3 * |Δ ω| ^ 3 + β ^ 6 * h ^ 3)) with hD
  have hRD : ∀ ω, ‖R ω‖ ≤ D ω := fun ω => by
    have e : R ω = (φ (X ω + (β * Δ ω + β ^ 2 * I ω)) - φ (X ω) -
        φ₁ (X ω) * (β * Δ ω + β ^ 2 * I ω) - φ₂ (X ω) * (β * Δ ω + β ^ 2 * I ω) ^ 2 / 2) +
        φ₁ (X ω) * (β ^ 2 * (I ω - h * Real.tanh (X ω))) +
        φ₂ (X ω) * (β ^ 3 * Δ ω * I ω + β ^ 4 * I ω ^ 2 / 2) := by
      rw [hR]
      simp only [hU ω]
      ring
    have b1 := taylor hK0 h₁ h₂ hL (X ω) (β * Δ ω + β ^ 2 * I ω)
    have b2 : |β * Δ ω + β ^ 2 * I ω| ^ 3 ≤ 4 * (β ^ 3 * |Δ ω| ^ 3 + β ^ 6 * h ^ 3) := by
      have c1 : |β * Δ ω + β ^ 2 * I ω| ≤ β * |Δ ω| + β ^ 2 * h := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_pos hβ]
        · rw [abs_mul, abs_of_nonneg (sq_nonneg β)]
          exact mul_le_mul_of_nonneg_left (hI1 ω) (sq_nonneg β)
      have c2 := pow_le_pow_left₀ (abs_nonneg _) c1 3
      have c3 := add_pow_le (mul_nonneg hβ.le (abs_nonneg (Δ ω)))
        (mul_nonneg (sq_nonneg β) hh) 3
      refine c2.trans (c3.trans (le_of_eq ?_))
      norm_num
      ring
    have b3 : |φ₁ (X ω) * (β ^ 2 * (I ω - h * Real.tanh (X ω)))| ≤
        K * β ^ 2 * (β * A ω + β ^ 2 * h ^ 2) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg β), mul_assoc K]
      exact mul_le_mul (hK _).2.1 (mul_le_mul_of_nonneg_left (hJ ω) (sq_nonneg β))
        (by positivity) hK0
    have b4 : |φ₂ (X ω) * (β ^ 3 * Δ ω * I ω + β ^ 4 * I ω ^ 2 / 2)| ≤
        K * (β ^ 3 * h * |Δ ω| ^ 1 + β ^ 4 * h ^ 2) := by
      rw [abs_mul]
      refine mul_le_mul (hK _).2.2 ((abs_add_le _ _).trans (add_le_add ?_ ?_))
        (abs_nonneg _) hK0
      · rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hβ.le 3), pow_one]
        have := mul_le_mul_of_nonneg_left (hI1 ω)
          (mul_nonneg (pow_nonneg hβ.le 3) (abs_nonneg (Δ ω)))
        linarith
      · have c1 : I ω ^ 2 ≤ h ^ 2 := by
          rw [← sq_abs (I ω)]; exact pow_le_pow_left₀ (abs_nonneg _) (hI1 ω) 2
        rw [abs_of_nonneg (by positivity)]
        have := mul_le_mul_of_nonneg_left c1 (pow_nonneg hβ.le 4)
        have h5 : 0 ≤ β ^ 4 * h ^ 2 := by positivity
        linarith
    rw [Real.norm_eq_abs, e]
    refine (abs_add_le _ _).trans ?_
    have b5 := (abs_add_le (φ (X ω + (β * Δ ω + β ^ 2 * I ω)) - φ (X ω) -
        φ₁ (X ω) * (β * Δ ω + β ^ 2 * I ω) - φ₂ (X ω) * (β * Δ ω + β ^ 2 * I ω) ^ 2 / 2)
        (φ₁ (X ω) * (β ^ 2 * (I ω - h * Real.tanh (X ω)))))
    have b6 := b1.trans (mul_le_mul_of_nonneg_left b2 hK0)
    simp only [hD]
    linarith
  have iD1 : Integrable (fun ω => K * β ^ 2 * (β * A ω + β ^ 2 * h ^ 2)) P₀ :=
    ((hA1.1.const_mul β).add (integrable_const _)).const_mul _
  have iD2 : Integrable (fun ω => K * (β ^ 3 * h * |Δ ω| ^ 1 + β ^ 4 * h ^ 2)) P₀ :=
    ((hΔ1.1.const_mul _).add (integrable_const _)).const_mul _
  have iD3 : Integrable (fun ω => K * (4 * (β ^ 3 * |Δ ω| ^ 3 + β ^ 6 * h ^ 3))) P₀ :=
    (((hΔ3.1.const_mul _).add (integrable_const _)).const_mul _).const_mul _
  have hfin := norm_integral_le_of_norm_le ((iD1.add iD2).add iD3) (Eventually.of_forall hRD)
  rw [hRi, Real.norm_eq_abs] at hfin
  refine hfin.trans ?_
  have hDv : ∫ ω, D ω ∂P₀ = K * β ^ 2 * (β * ∫ ω, A ω ∂P₀ + β ^ 2 * h ^ 2) +
      K * (β ^ 3 * h * (√h ^ 1 * c₁) + β ^ 4 * h ^ 2) +
      K * (4 * (β ^ 3 * (√h ^ 3 * c₃) + β ^ 6 * h ^ 3)) := by
    have iD12 : Integrable (fun ω => K * β ^ 2 * (β * A ω + β ^ 2 * h ^ 2) +
        K * (β ^ 3 * h * |Δ ω| ^ 1 + β ^ 4 * h ^ 2)) P₀ := iD1.add iD2
    simp only [hD]
    rw [integral_add iD12 iD3, integral_add iD1 iD2]
    simp only [integral_const_mul]
    rw [integral_add (hA1.1.const_mul β) (integrable_const _),
      integral_add (hΔ1.1.const_mul _) (integrable_const _),
      integral_add (hΔ3.1.const_mul _) (integrable_const _)]
    simp only [integral_const_mul, hΔ1.2, hΔ3.2, integral_const, probReal_univ, smul_eq_mul,
      one_mul]
    try rfl
  refine (le_of_eq hDv).trans ?_
  have q0 : 0 ≤ √h := Real.sqrt_nonneg h
  have q1 : √h * √h = h := Real.mul_self_sqrt hh
  have q2 : √h ≤ 1 := Real.sqrt_le_one.2 hh1
  have q3 : h ^ 2 ≤ h * √h := by
    rw [sq]
    refine mul_le_mul_of_nonneg_left ?_ hh
    nlinarith
  have q4 : h ^ 3 ≤ h * √h := by
    refine le_trans ?_ q3
    exact pow_le_pow_of_le_one hh hh1 (by norm_num)
  have q5 : √h ^ 3 = h * √h := by rw [pow_succ, sq, q1]
  have r1 : β * ∫ ω, A ω ∂P₀ + β ^ 2 * h ^ 2 ≤ (β * c₁ + β ^ 2) * (h * √h) := by
    have := mul_le_mul_of_nonneg_left hA1.2 hβ.le
    have := mul_le_mul_of_nonneg_left q3 (sq_nonneg β)
    linarith
  have r2 : β ^ 3 * h * (√h ^ 1 * c₁) + β ^ 4 * h ^ 2 ≤ (β ^ 3 * c₁ + β ^ 4) * (h * √h) := by
    have := mul_le_mul_of_nonneg_left q3 (pow_nonneg hβ.le 4)
    rw [pow_one]
    linarith
  have r3 : 4 * (β ^ 3 * (√h ^ 3 * c₃) + β ^ 6 * h ^ 3) ≤
      4 * (β ^ 3 * c₃ + β ^ 6) * (h * √h) := by
    have := mul_le_mul_of_nonneg_left q4 (pow_nonneg hβ.le 6)
    rw [q5]
    linarith
  have s1 := mul_le_mul_of_nonneg_left r1 (mul_nonneg hK0 (sq_nonneg β))
  have s2 := mul_le_mul_of_nonneg_left r2 hK0
  have s3 := mul_le_mul_of_nonneg_left r3 hK0
  linarith

end SpinGlass.Cav
