-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimCavity
public import SpinGlass.Proofs.LimRemove
public import SpinGlass.Proofs.LimCyl
public import SpinGlass.Proofs.LimAe

/-! Convergence of the arrays together with the spins at a neighbor of the root. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Cav

variable {β : ℝ} {μ : ProbabilityMeasure Level} {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁]
  [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁]
  [IsProbabilityMeasure P₂] {G : Ω₁ → ProbabilityMeasure Hil} {Y : Ω₂ → Hil → ℝ}
  {G' : Ω₁ × Ω₂ → ProbabilityMeasure Hil}

theorem continuous_tanh : Continuous Real.tanh := by
  have h : Real.tanh = fun x => Real.sinh x / Real.cosh x :=
    funext fun x => Real.tanh_eq_sinh_div_cosh x
  rw [h]
  exact Real.continuous_sinh.div Real.continuous_cosh fun x => (Real.cosh_pos x).ne'

/-! ### Integration over the added noise -/

private theorem exp_smear (y s : ℝ) (e : ℝ) :
    Integrable (fun x => Real.exp (e * (y + s * x))) (gaussianReal 0 1) ∧
    ∫ x, Real.exp (e * (y + s * x)) ∂gaussianReal 0 1 =
      Real.exp (e * y) * Real.exp ((e * s) ^ 2 / 2) := by
  have h0 : ∀ x, Real.exp (e * (y + s * x)) = Real.exp (e * y) * Real.exp (e * s * x) := fun x => by
    rw [← Real.exp_add]; ring_nf
  have h1 := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (e * s)
  simp only [h0]
  refine ⟨(integrable_exp_mul_gaussianReal (e * s)).const_mul _, ?_⟩
  rw [integral_const_mul]
  congr 1
  simpa [mgf] using h1

private theorem root_sq {v : Hil} (hv : ‖v‖ ≤ 1) :
    (β * Real.sqrt (1 - ‖v‖ ^ 2)) ^ 2 = β ^ 2 * (1 - ‖v‖ ^ 2) := by
  rw [mul_pow, Real.sq_sqrt (by nlinarith [norm_nonneg v])]

theorem smear_cosh (y : Hil → ℝ) {v : Hil} (hv : ‖v‖ ≤ 1) :
    smear β y Real.cosh v = weight β y v := by
  set s := β * Real.sqrt (1 - ‖v‖ ^ 2) with hs
  have h1 := exp_smear (y v) s 1
  have h2 := exp_smear (y v) s (-1)
  unfold smear weight
  rw [← hs]
  have h3 : ∀ x, Real.cosh (y v + s * x) =
      (Real.exp (1 * (y v + s * x)) + Real.exp (-1 * (y v + s * x))) / 2 := fun x => by
    rw [Real.cosh_eq]; ring_nf
  simp only [h3]
  rw [integral_div, integral_add h1.1 h2.1, h1.2, h2.2, Real.cosh_eq, ← root_sq (β := β) hv, ← hs]
  ring_nf

theorem smear_sinh (y : Hil → ℝ) {v : Hil} (hv : ‖v‖ ≤ 1) :
    smear β y Real.sinh v = weight β y v * Real.tanh (y v) := by
  set s := β * Real.sqrt (1 - ‖v‖ ^ 2) with hs
  have h1 := exp_smear (y v) s 1
  have h2 := exp_smear (y v) s (-1)
  have h0 : weight β y v * Real.tanh (y v) =
      Real.exp (β ^ 2 * (1 - ‖v‖ ^ 2) / 2) * Real.sinh (y v) := by
    rw [weight, Real.tanh_eq_sinh_div_cosh]
    have := (Real.cosh_pos (y v)).ne'
    field_simp
  rw [h0]
  unfold smear
  rw [← hs]
  have h3 : ∀ x, Real.sinh (y v + s * x) =
      (Real.exp (1 * (y v + s * x)) - Real.exp (-1 * (y v + s * x))) / 2 := fun x => by
    rw [Real.sinh_eq]; ring_nf
  simp only [h3]
  rw [integral_div, integral_sub h1.1 h2.1, h1.2, h2.2, Real.sinh_eq, ← root_sq (β := β) hv, ← hs]
  ring_nf

/-! ### Integrals over samples from the reweighted measure -/

/-- A finite product of a measure with a density. -/
theorem pi_density {ν : ProbabilityMeasure Hil} {f : Hil → ℝ} (hf : Measurable f)
    (h0 : ∀ v, 0 ≤ f v) {ν' : ProbabilityMeasure Hil}
    (h : (ν' : Measure Hil) = (ν : Measure Hil).withDensity fun v => ENNReal.ofReal (f v)) (n : ℕ)
    {F : (Fin n → Hil) → ℝ} :
    ∫ v, F v ∂Measure.pi (fun _ : Fin n => (ν' : Measure Hil)) =
      ∫ v, (∏ a, f (v a)) * F v ∂Measure.pi fun _ : Fin n => (ν : Measure Hil) := by
  have hm : Measurable fun v : Fin n → Hil => ∏ a, ENNReal.ofReal (f (v a)) :=
    Finset.measurable_prod _ fun a _ => (hf.comp (measurable_pi_apply a)).ennreal_ofReal
  have hfi : Integrable f (ν : Measure Hil) := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall h0)]
    have h2 : ∫⁻ v, ENNReal.ofReal (f v) ∂(ν : Measure Hil) = (ν' : Measure Hil) Set.univ := by
      rw [h, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [h2, measure_univ]
    exact ENNReal.one_lt_top
  have h1 : Measure.pi (fun _ : Fin n => (ν' : Measure Hil)) =
      (Measure.pi fun _ : Fin n => (ν : Measure Hil)).withDensity
        fun v => ∏ a, ENNReal.ofReal (f (v a)) := by
    refine Measure.pi_eq (μ := fun _ : Fin n => (ν' : Measure Hil)) fun s hs => ?_
    let k : Fin n → Hil → ℝ := fun a => (s a).indicator f
    have hk0 : ∀ a v, 0 ≤ k a v := fun a v => Set.indicator_nonneg (fun w _ => h0 w) v
    have hki : ∀ a, Integrable (k a) (ν : Measure Hil) := fun a => hfi.indicator (hs a)
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
    have h2 : ∀ v : Fin n → Hil, (Set.univ.pi s).indicator
        (fun v => ∏ a, ENNReal.ofReal (f (v a))) v = ENNReal.ofReal (∏ a, k a (v a)) := fun v => by
      rw [ENNReal.ofReal_prod_of_nonneg fun a _ => hk0 a (v a)]
      by_cases hv : v ∈ Set.univ.pi s
      · rw [Set.indicator_of_mem hv]
        exact Finset.prod_congr rfl fun a _ => by
          simp only [k]; rw [Set.indicator_of_mem (hv a (Set.mem_univ a))]
      · rw [Set.indicator_of_notMem hv]
        obtain ⟨a, ha⟩ : ∃ a, v a ∉ s a := by simpa [Set.mem_univ_pi] using hv
        refine (Finset.prod_eq_zero (Finset.mem_univ a) ?_).symm
        simp only [k]
        rw [Set.indicator_of_notMem ha, ENNReal.ofReal_zero]
    simp only [h2]
    have h5 : Integrable (fun v : Fin n → Hil => ∏ a, k a (v a))
        (Measure.pi fun _ : Fin n => (ν : Measure Hil)) := Integrable.fintype_prod hki
    rw [← ofReal_integral_eq_lintegral_ofReal h5
      (Eventually.of_forall fun v => Finset.prod_nonneg fun a _ => hk0 a (v a)),
      integral_fintype_prod_eq_prod k,
      ENNReal.ofReal_prod_of_nonneg fun a _ => integral_nonneg (hk0 a)]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [ofReal_integral_eq_lintegral_ofReal (hki a) (Eventually.of_forall (hk0 a)), h,
      withDensity_apply _ (hs a), ← lintegral_indicator (hs a)]
    refine lintegral_congr fun v => ?_
    simp only [k]
    by_cases hv : v ∈ s a <;> simp [hv]
  rw [h1, integral_withDensity_eq_integral_toReal_smul hm (Eventually.of_forall fun v =>
    ENNReal.prod_lt_top fun a _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_prod]
  exact congrArg (· * F v) (Finset.prod_congr rfl fun a _ => ENNReal.toReal_ofReal (h0 _))

theorem weight_pos (y : Hil → ℝ) (v : Hil) : 0 < weight β y v :=
  mul_pos (Real.exp_pos _) (Real.cosh_pos _)

/-- Means over the samples of the limit model as quotients of means over samples from `G`. -/
theorem sampled_eq (hc : Cavity β P₁ P₂ G Y G') {n : ℕ} {F : Ω₁ × Ω₂ → (Fin n → Hil) → ℝ}
    (hF : Measurable (Function.uncurry F))
    (hi : Integrable (fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => F z.1 fun k => z.2 k)
      (sampled (P₁.prod P₂) G')) :
    ∫ z, F z.1 (fun k => z.2 k) ∂sampled (P₁.prod P₂) G' =
      ∫ w, (∫ v : Fin n → Hil, (∏ a, weight β (Y w.2) (v a)) * F w v
        ∂Measure.pi fun _ => (G w.1 : Measure Hil)) /
          (∫ v, weight β (Y w.2) v ∂(G w.1 : Measure Hil)) ^ n ∂P₁.prod P₂ := by
  rw [Sph.integral_sampled hc.measG' n hF hi]
  refine integral_congr_ae ?_
  have hY : ∀ ω, Measurable (Y ω) := fun ω => hc.field.meas.comp measurable_prodMk_left
  have hw : ∀ ω, Measurable (weight β (Y ω)) := fun ω => by
    unfold weight
    exact (Real.continuous_exp.measurable.comp ((measurable_const.mul
      (measurable_const.sub (measurable_norm.pow_const 2))).div_const 2)).mul
        (Real.continuous_cosh.measurable.comp (hY ω))
  filter_upwards [hc.cavity] with w hcw
  set Z := ∫ v, weight β (Y w.2) v ∂(G w.1 : Measure Hil)
  have hZ : 0 ≤ Z := integral_nonneg fun v => (weight_pos _ _).le
  rw [pi_density ((hw w.2).div_const Z) (fun v => div_nonneg (weight_pos _ _).le hZ) hcw n,
    ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

theorem abs_mag_le (z : (Ω₁ × Ω₂) × (ℕ → Hil)) (a : ℕ) : |mag Y z a| ≤ 1 :=
  (Real.abs_tanh_lt_one _).le

theorem measurable_mag (hY : Measurable (Function.uncurry Y)) (a : ℕ) :
    Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => mag Y z a :=
  continuous_tanh.measurable.comp (hY.comp ((measurable_snd.comp measurable_fst).prodMk
    ((measurable_pi_apply a).comp measurable_snd)))

/-- The entries of the array of samples in the unit ball. -/
theorem entry_full {v : ℕ → Hil} (hv : ∀ i, ‖v i‖ ≤ 1) {n : ℕ} :
    (fun a b : Fin n => entry (arrOf v) a b) = full fun a : Fin n => v a := by
  funext a b
  unfold entry full
  rcases lt_trichotomy a b with h | h | h
  · rw [dite_eq_left (show (a : ℕ) < b from h), ite_eq_right h.ne, arrOf_apply hv]
  · subst h; simp
  · rw [dite_eq_right (show ¬ (a : ℕ) < b from h.not_gt), dite_eq_left (show (b : ℕ) < a from h),
      ite_eq_right h.ne', arrOf_apply hv, real_inner_comm]

theorem continuous_full {n : ℕ} : Continuous (full (ι := Fin n)) := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  unfold full
  split_ifs
  · exact continuous_const
  · exact (continuous_apply a).inner (continuous_apply b)

/-- The reweighted measure turns into quotients. -/
theorem sampled_quotient (hc : Cavity β P₁ P₂ G Y G') {n : ℕ} {T : (Fin n → Fin n → ℝ) → ℝ}
    (hT : Continuous T) {B : ℝ} (hB : ∀ m, |T m| ≤ B) (A : Finset (Fin n)) :
    ∫ z, T (fun a b => entry (arrOf z.2) a b) * ∏ a ∈ A, mag Y z a ∂sampled (P₁.prod P₂) G' =
      ∫ w, (∫ v : Fin n → Hil, T (full v) *
        ∏ a, smear β (Y w.2) (if a ∈ A then Real.sinh else Real.cosh) (v a)
          ∂Measure.pi fun _ => (G w.1 : Measure Hil)) /
          (∫ v, weight β (Y w.2) v ∂(G w.1 : Measure Hil)) ^ n ∂P₁.prod P₂ := by
  haveI := Sph.sampled_prob (P := P₁.prod P₂) hc.measG'
  let F : Ω₁ × Ω₂ → (Fin n → Hil) → ℝ := fun w v => T (full v) * ∏ a ∈ A, Real.tanh (Y w.2 (v a))
  have hF : Measurable (Function.uncurry F) := by
    refine ((hT.comp continuous_full).measurable.comp measurable_snd).mul
      (Finset.measurable_prod _ fun a _ => continuous_tanh.measurable.comp ?_)
    exact hc.field.meas.comp ((measurable_snd.comp measurable_fst).prodMk
      ((measurable_pi_apply a).comp measurable_snd))
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hFb : ∀ w v, |F w v| ≤ B := fun w v => by
    rw [abs_mul, Finset.abs_prod]
    calc _ ≤ B * 1 := mul_le_mul (hB _) (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun a _ =>
          (Real.abs_tanh_lt_one _).le) (Finset.prod_nonneg fun _ _ => abs_nonneg _) hB0
      _ = B := mul_one B
  have hi : Integrable (fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => F z.1 fun k => z.2 k)
      (sampled (P₁.prod P₂) G') := by
    refine Integrable.of_bound (hF.comp (measurable_fst.prodMk (Measurable.of_eval fun k =>
      (measurable_pi_apply _).comp measurable_snd))).aestronglyMeasurable B
        (Eventually.of_forall fun z => hFb _ _)
  have h1 : ∫ z, T (fun a b => entry (arrOf z.2) a b) * ∏ a ∈ A, mag Y z a
      ∂sampled (P₁.prod P₂) G' = ∫ z, F z.1 (fun k => z.2 k) ∂sampled (P₁.prod P₂) G' := by
    refine integral_congr_ae ?_
    filter_upwards [cavity_ball hc] with z hz
    rw [entry_full hz]
    rfl
  rw [h1, sampled_eq hc hF hi]
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hc.ball] with w hw
  congr 1
  refine integral_congr_ae ?_
  have h2 : ∀ᵐ v ∂Measure.pi (fun _ : Fin n => (G w.1 : Measure Hil)), ∀ a, ‖v a‖ ≤ 1 :=
    ae_all_iff.mpr fun a => (measurePreserving_eval (fun _ : Fin n => (G w.1 : Measure Hil))
      a).quasiMeasurePreserving.ae hw
  filter_upwards [h2] with v hv
  have h3 : ∀ a, smear β (Y w.2) (if a ∈ A then Real.sinh else Real.cosh) (v a) =
      weight β (Y w.2) (v a) * if a ∈ A then Real.tanh (Y w.2 (v a)) else 1 := fun a => by
    split_ifs
    · exact smear_sinh _ (hv a)
    · rw [smear_cosh _ (hv a), mul_one]
  simp only [h3]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]
  simp only [F]
  ring

/-! ### Convergence -/

private theorem growth_sinh : Growth 1 Real.sinh := by
  refine ⟨Real.continuous_sinh, fun x => ?_⟩
  rw [one_mul, one_mul, Real.sinh_eq, abs_le]
  have h1 := Real.exp_le_exp.mpr (le_abs_self x)
  have h2 := Real.exp_le_exp.mpr (neg_le_abs x)
  constructor <;> linarith [Real.exp_pos x, Real.exp_pos (-x)]

private theorem growth_cosh : Growth 1 Real.cosh := by
  refine ⟨Real.continuous_cosh, fun x => ?_⟩
  rw [one_mul, one_mul, abs_of_pos (Real.cosh_pos x), Real.cosh_eq]
  have h1 := Real.exp_le_exp.mpr (le_abs_self x)
  have h2 := Real.exp_le_exp.mpr (neg_le_abs x)
  linarith

private theorem overlap_update (N : Network) (o u : Site N) (σ τ : Spin N) (b c : Bool) :
    |siteOverlap N o (Function.update σ u b) (Function.update τ u c) - siteOverlap N o σ τ| ≤
      2 * N.S o u := by
  unfold siteOverlap
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single u]
  · rw [← mul_sub, abs_mul, abs_of_nonneg (N.nonneg o u), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (N.nonneg o u)
    simp only [Function.update_self]
    cases b <;> cases c <;> cases σ u <;> cases τ u <;> norm_num [signVal]
  · intro y _ hy
    rw [Function.update_of_ne hy, Function.update_of_ne hy, sub_self]
  · intro h; exact absurd (Finset.mem_univ u) h

/-- Functions of the overlaps change little with the spins at one site. -/
private theorem small_change {N : ℕ → Network} (hN : diffuse N) {n : ℕ}
    {T : (Fin n → Fin n → ℝ) → ℝ} (hT : Continuous T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ (o u : Site (N m)) (σ : Fin n → Spin (N m)) (s : Fin n → Bool),
      |T (ov (N m) o fun a => Function.update (σ a) u (s a)) - T (ov (N m) o σ)| ≤ ε := by
  have hcomp : IsCompact (Metric.closedBall (0 : Fin n → Fin n → ℝ) 1) := isCompact_closedBall _ _
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp
    (hcomp.uniformContinuousOn_of_continuous hT.continuousOn) ε hε
  have hball : ∀ (N : Network) (o : Site N) (σ : Fin n → Spin N),
      ov N o σ ∈ Metric.closedBall (0 : Fin n → Fin n → ℝ) 1 := fun N o σ => by
    rw [Metric.mem_closedBall, dist_pi_le_iff zero_le_one]
    refine fun a => (dist_pi_le_iff zero_le_one).mpr fun b => ?_
    rw [Pi.zero_apply, Pi.zero_apply, Real.dist_eq, sub_zero]
    exact abs_le.mpr (siteOverlap_mem N o _ _)
  filter_upwards [hN (δ / 4) (by positivity)] with m hm o u σ s
  refine (h _ (hball _ _ _) _ (hball _ _ _) ?_).le
  refine (dist_pi_lt_iff hδ).mpr fun a => (dist_pi_lt_iff hδ).mpr fun b => ?_
  rw [Real.dist_eq]
  refine (overlap_update (N m) o u (σ a) (σ b) (s a) (s b)).trans_lt ?_
  linarith [hm o u]

/-- The case of a function of finitely many entries. -/
private theorem spin_cylinder {N : ℕ → Network} (hN : diffuse N) (hc : Cavity β P₁ P₂ G Y G')
    (h : CavityLimit β N P₁ P₂ G Y) {n : ℕ} {T : (Fin n → Fin n → ℝ) → ℝ} (hT : Continuous T)
    {B : ℝ} (hB : ∀ m, |T m| ≤ B) (A : Finset (Fin n)) :
    Tendsto (fun m => rootMean (N m) fun o u g => ∑ σ : Fin n → Spin (N m),
        gibbsN β (N m) g σ * (T (ov (N m) o σ) * ∏ a ∈ A, signVal (σ a u))) atTop
      (𝓝 (∫ z, T (fun a b => entry (arrOf z.2) a b) * ∏ a ∈ A, mag Y z a
        ∂sampled (P₁.prod P₂) G')) := by
  let φ : Fin n → ℝ → ℝ := fun a => if a ∈ A then Real.sinh else Real.cosh
  have hφ : ∀ a, Growth 1 (φ a) := fun a => by
    simp only [φ]; split_ifs
    · exact growth_sinh
    · exact growth_cosh
  have h1 := h n 1 B zero_le_one φ hφ T hT hB
  rw [sampled_quotient hc hT hB A]
  let q : ∀ N : Network, Site N → Site N → Noise N → ℝ := fun N o u g => (∑ σ : Fin n → Spin N,
    gibbsN β N (mask N u g) σ * (T (ov N o σ) * ∏ a, φ a (fieldAt β N u g (σ a)))) /
      partZ β N u g ^ n
  let p : ∀ N : Network, Site N → Site N → Noise N → ℝ := fun N o u g => ∑ σ : Fin n → Spin N,
    gibbsN β N g σ * (T (ov N o σ) * ∏ a ∈ A, signVal (σ a u))
  have hqc : ∀ N o u, Continuous (q N o u) := fun N o u => by
    refine (continuous_finsetSum _ fun σ _ => ((continuous_gibbsN β N σ).comp
      (continuous_mask N u)).mul (continuous_const.mul (continuous_finsetProd _ fun a _ =>
        (hφ a).1.comp (continuous_fieldAt β N u (σ a))))).div ((continuous_partZ β N u).pow n) ?_
    exact fun g => (pow_pos (one_pos.trans_le (one_le_partZ β N u g)) n).ne'
  have hpi : ∀ N o u, Integrable (p N o u) (noiseLaw N) := fun N o u => integrable_gibbsN β N _
  have hdiff : Tendsto (fun m => rootMean (N m) (p (N m)) - rootMean (N m) (q (N m))) atTop
      (𝓝 0) := by
    refine Metric.tendsto_atTop'.mpr fun ε hε => ?_
    obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (small_change hN hT (half_pos hε))
    refine ⟨m₀, fun m hm => ?_⟩
    have hpt : ∀ o u g, |p (N m) o u g - q (N m) o u g| ≤ ε / 2 := fun o u g => by
      have h2 := remove_sites β (N m) u g A (fun σ => T (ov (N m) o σ))
        (fun σ s => hm₀ m hm.le o u σ s)
      rw [Fintype.card_fin] at h2
      have hq : q (N m) o u g = (∑ σ, gibbsN β (N m) (mask (N m) u g) σ * (T (ov (N m) o σ) *
          ∏ a, if a ∈ A then Real.sinh (fieldAt β (N m) u g (σ a)) else
            Real.cosh (fieldAt β (N m) u g (σ a)))) / partZ β (N m) u g ^ n := by
        simp only [q, φ]
        refine congrArg (· / _) (Finset.sum_congr rfl fun σ _ => ?_)
        refine congrArg (fun x => _ * (_ * x)) (Finset.prod_congr rfl fun a _ => ?_)
        split_ifs <;> rfl
      rw [hq]
      exact h2
    have hqi : ∀ o u, Integrable (q (N m) o u) (noiseLaw (N m)) := fun o u => by
      refine ((hpi (N m) o u).abs.add (integrable_const (ε / 2))).mono'
        (hqc _ o u).aestronglyMeasurable (Eventually.of_forall fun g => ?_)
      have h2 := hpt o u g
      rw [abs_sub_comm] at h2
      have h3 := abs_sub_abs_le_abs_sub (q (N m) o u g) (p (N m) o u g)
      rw [Real.norm_eq_abs, Pi.add_apply]
      linarith
    rw [dist_zero_right, Real.norm_eq_abs]
    refine (rootMean_abs_le (N m) (hpi _) hqi (c := ε / 2) fun o u => ?_).trans_lt (half_lt_self hε)
    calc _ ≤ ∫ _g, ε / 2 ∂noiseLaw (N m) :=
          integral_mono ((hpi _ o u).sub (hqi o u)).abs (integrable_const _) (hpt o u)
      _ = ε / 2 := by simp
  have h4 := hdiff.add h1
  simp only [zero_add] at h4
  exact h4.congr fun m => by simp only [q, sub_add_cancel]; rfl

theorem spin_limit {N : ℕ → Network} (hN : diffuse N) (hc : Cavity β P₁ P₂ G Y G')
    (h : CavityLimit β N P₁ P₂ G Y) : SpinLimit β N P₁ P₂ Y G' := by
  haveI := Sph.sampled_prob (P := P₁.prod P₂) hc.measG'
  intro F hF A
  refine Metric.tendsto_atTop'.mpr fun ε hε => ?_
  obtain ⟨n₀, T₀, hT₀, ⟨B, hB⟩, happ⟩ := uniform_cylinder hF (ε := ε / 4) (by positivity)
  -- enough labels for the entries and for the spins
  obtain ⟨n, hn₀, hA⟩ : ∃ n, n₀ ≤ n ∧ ∀ a ∈ A, a < n :=
    ⟨max n₀ (A.sup id + 1), le_max_left _ _, fun a ha => lt_of_lt_of_le
      (Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)) (le_max_right _ _)⟩
  let T : (Fin n → Fin n → ℝ) → ℝ := fun m => T₀ fun a b => m (Fin.castLE hn₀ a) (Fin.castLE hn₀ b)
  have hT : Continuous T := hT₀.comp (continuous_pi fun a => continuous_pi fun b =>
    (continuous_apply _).comp (continuous_apply _))
  have hTB : ∀ m, |T m| ≤ B := fun m => hB _
  have hTF : ∀ r : Arr, |F r - T fun a b => entry r a b| ≤ ε / 4 := fun r => happ r
  clear_value T
  let A' : Finset (Fin n) := Finset.univ.filter fun a => (a : ℕ) ∈ A
  have hprod : ∀ f : ℕ → ℝ, ∏ a ∈ A', f a = ∏ a ∈ A, f a := fun f => by
    refine Finset.prod_bij (fun a _ => (a : ℕ)) (fun a ha => (Finset.mem_filter.mp ha).2)
      (fun a _ b _ hab => Fin.ext hab) (fun a ha => ⟨⟨a, hA a ha⟩, by simp [A', ha], rfl⟩)
      fun a _ => rfl
  have hlim := spin_cylinder hN hc h hT hTB A'
  obtain ⟨m₀, hm₀⟩ := Metric.tendsto_atTop'.mp hlim (ε / 4) (by positivity)
  refine ⟨m₀, fun m hm => ?_⟩
  have h1 := hm₀ m hm
  -- the limit side
  have hFm : Measurable F := hF.measurable
  obtain ⟨BF, hBF⟩ : ∃ B, ∀ r, |F r| ≤ B := by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
    exact ⟨B, fun r => hB r (Set.mem_univ r)⟩
  have hmagm : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => ∏ a ∈ A, mag Y z a :=
    Finset.measurable_prod _ fun a _ => measurable_mag hc.field.meas a
  have hmagb : ∀ z : (Ω₁ × Ω₂) × (ℕ → Hil), |∏ a ∈ A, mag Y z a| ≤ 1 := fun z => by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun a _ => abs_mag_le z a
  have harr : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => arrOf z.2 :=
    measurable_arrOf.comp measurable_snd
  have hent : Measurable fun (r : Arr) (a b : Fin n) => entry r a b :=
    (continuous_pi fun a => continuous_pi fun b => continuous_entry _ _).measurable
  have h2 : |∫ z, F (arrOf z.2) * ∏ a ∈ A, mag Y z a ∂sampled (P₁.prod P₂) G' -
      ∫ z, T (fun a b => entry (arrOf z.2) a b) * ∏ a ∈ A', mag Y z a
        ∂sampled (P₁.prod P₂) G'| ≤ ε / 4 := by
    have hpm : ∀ z : (Ω₁ × Ω₂) × (ℕ → Hil), ∏ a ∈ A', mag Y z a = ∏ a ∈ A, mag Y z a :=
      fun z => hprod (mag Y z)
    simp only [hpm]
    have hi1 : Integrable (fun z => F (arrOf z.2) * ∏ a ∈ A, mag Y z a)
        (sampled (P₁.prod P₂) G') := by
      refine Integrable.of_bound ((hFm.comp harr).mul hmagm).aestronglyMeasurable BF
        (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      calc _ ≤ BF * 1 := mul_le_mul (hBF _) (hmagb z) (abs_nonneg _)
            ((abs_nonneg _).trans (hBF (arrOf z.2)))
        _ = BF := mul_one _
    have hi2 : Integrable (fun z => T (fun a b => entry (arrOf z.2) a b) * ∏ a ∈ A, mag Y z a)
        (sampled (P₁.prod P₂) G') := by
      refine Integrable.of_bound (((hT.measurable.comp hent).comp harr).mul
        hmagm).aestronglyMeasurable B (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hTB _) (hmagb z) (abs_nonneg _)
        ((abs_nonneg _).trans (hTB 0))).trans (mul_one B).le
    rw [← integral_sub hi1 hi2]
    refine abs_integral_le_integral_abs.trans ?_
    calc _ ≤ ∫ _z, ε / 4 ∂sampled (P₁.prod P₂) G' := by
          refine integral_mono (hi1.sub hi2).abs (integrable_const _) fun z => ?_
          beta_reduce
          rw [← sub_mul, abs_mul]
          calc _ ≤ ε / 4 * 1 := mul_le_mul (hTF _) (hmagb z) (abs_nonneg _) (by positivity)
            _ = ε / 4 := mul_one _
      _ = ε / 4 := by simp
  -- the finite side
  have h3 : |rootMean (N m) (fun o u g => ∫ σ, F (localArray (N m) o σ) *
        ∏ a ∈ A, signVal (σ a u) ∂(replicas β (N m) g : Measure (ℕ → Spin (N m)))) -
      rootMean (N m) fun o u g => ∑ σ : Fin n → Spin (N m),
        gibbsN β (N m) g σ * (T (ov (N m) o σ) * ∏ a ∈ A', signVal (σ a u))| ≤ ε / 4 := by
    have hsb : ∀ (u : Site (N m)) (σ : ℕ → Spin (N m)), |∏ a ∈ A, signVal (σ a u)| ≤ 1 :=
      fun u σ => by
        rw [Finset.abs_prod]
        exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun a _ => (abs_signVal _).le
    have hsm : ∀ u : Site (N m), Measurable fun σ : ℕ → Spin (N m) => ∏ a ∈ A, signVal (σ a u) :=
      fun u => Finset.measurable_prod _ fun a _ =>
        (measurable_of_countable fun τ : Spin (N m) => signVal (τ u)).comp (measurable_pi_apply a)
    -- the finite sum as an integral over all replicas
    have hsum : ∀ (o u : Site (N m)) (g : Noise (N m)), ∑ σ : Fin n → Spin (N m),
        gibbsN β (N m) g σ * (T (ov (N m) o σ) * ∏ a ∈ A', signVal (σ a u)) =
        ∫ σ, T (fun a b => entry (localArray (N m) o σ) a b) * ∏ a ∈ A, signVal (σ a u)
          ∂(replicas β (N m) g : Measure (ℕ → Spin (N m))) := fun o u g => by
      refine (replicas_mean β (N m) g Fin.valEmbedding fun σ : Fin n → Spin (N m) =>
        T (ov (N m) o σ) * ∏ a ∈ A', signVal (σ a u)).symm.trans ?_
      refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
      have h4 : (fun a b : Fin n => entry (localArray (N m) o σ) a b) =
          ov (N m) o fun a : Fin n => σ a := by
        funext a b; exact entry_local (N m) o σ a b
      beta_reduce
      rw [h4, ← hprod fun a => signVal (σ a u)]
      rfl
    have hpt : ∀ (o u : Site (N m)) (g : Noise (N m)), |∫ σ, F (localArray (N m) o σ) *
        ∏ a ∈ A, signVal (σ a u) ∂(replicas β (N m) g : Measure (ℕ → Spin (N m))) -
        ∑ σ : Fin n → Spin (N m), gibbsN β (N m) g σ *
          (T (ov (N m) o σ) * ∏ a ∈ A', signVal (σ a u))| ≤ ε / 4 := fun o u g => by
      rw [hsum]
      have hi1 : Integrable (fun σ => F (localArray (N m) o σ) * ∏ a ∈ A, signVal (σ a u))
          (replicas β (N m) g : Measure (ℕ → Spin (N m))) := by
        refine Integrable.of_bound ((hFm.comp (measurable_localArray _ o)).mul
          (hsm u)).aestronglyMeasurable BF (Eventually.of_forall fun σ => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        calc _ ≤ BF * 1 := mul_le_mul (hBF _) (hsb u σ) (abs_nonneg _)
              ((abs_nonneg _).trans (hBF (localArray (N m) o σ)))
          _ = BF := mul_one _
      have hi2 : Integrable (fun σ => T (fun a b => entry (localArray (N m) o σ) a b) *
          ∏ a ∈ A, signVal (σ a u)) (replicas β (N m) g : Measure (ℕ → Spin (N m))) := by
        refine Integrable.of_bound (((hT.measurable.comp hent).comp
          (measurable_localArray _ o)).mul (hsm u)).aestronglyMeasurable B
            (Eventually.of_forall fun σ => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hTB _) (hsb u σ) (abs_nonneg _)
          ((abs_nonneg _).trans (hTB 0))).trans (mul_one B).le
      rw [← integral_sub hi1 hi2]
      refine abs_integral_le_integral_abs.trans ?_
      calc _ ≤ ∫ _σ, ε / 4 ∂(replicas β (N m) g : Measure (ℕ → Spin (N m))) := by
            refine integral_mono (hi1.sub hi2).abs (integrable_const _) fun σ => ?_
            beta_reduce
            rw [← sub_mul, abs_mul]
            calc _ ≤ ε / 4 * 1 := mul_le_mul (hTF _) (hsb u σ) (abs_nonneg _) (by positivity)
              _ = ε / 4 := mul_one _
        _ = ε / 4 := by simp
    refine rootMean_abs_le (N m) (fun o u => integrable_replicas β (N m) ⟨(hFm.comp
      (measurable_localArray _ o)).mul (hsm u), BF, fun σ => ?_⟩)
      (fun o u => integrable_gibbsN β (N m) _) fun o u => ?_
    · rw [abs_mul]
      calc _ ≤ BF * 1 := mul_le_mul (hBF _) (hsb u σ) (abs_nonneg _)
            ((abs_nonneg _).trans (hBF (localArray (N m) o σ)))
        _ = BF := mul_one _
    · calc _ ≤ ∫ _g, ε / 4 ∂noiseLaw (N m) := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun g => abs_nonneg _)
              (integrable_const _) (Eventually.of_forall fun g => hpt o u g)
        _ = ε / 4 := by simp
  rw [Real.dist_eq] at h1 ⊢
  have h5 := abs_le.mp h2
  have h6 := abs_le.mp h3
  have h7 := abs_lt.mp h1
  rw [abs_lt]
  constructor <;> linarith [h5.1, h5.2, h6.1, h6.2, h7.1, h7.2]

end SpinGlass.Cav
