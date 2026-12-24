-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.SphModel

/-! The pair law in terms of one scalar process. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace SpinGlass.Sph

variable {β : ℝ} {μ : ProbabilityMeasure Level} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} {X : ℝ → Ω → ℝ}

/-! ### One process -/

private lemma continuous_tanh : Continuous Real.tanh := by
  have : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [this]
  exact Real.continuous_sinh.div Real.continuous_cosh fun x => (Real.cosh_pos x).ne'

private lemma slope_cont (C : Cited) (hβ : 0 < β) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Continuous (slopeU β μ t) :=
  (contDiff_infty.mp ((C.solutionStability β hβ).1 μ t ht).1 1).continuous_deriv le_rfl

private lemma slope_abs (C : Cited) (hβ : 0 < β) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    |slopeU β μ t x| ≤ 1 := (((C.solutionStability β hβ).1 μ t ht).2.2 x).1

private lemma cdf_abs (s : ℝ) : |cdf μ s| ≤ 1 := by
  unfold cdf; rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one

private lemma cdf_meas : Measurable (cdf μ) :=
  Monotone.measurable fun _ _ h => measureReal_mono fun _ hq => le_trans hq h

private lemma hist_le (hm : ∀ t, Measurable (W t)) (s : ℝ) : hist W s ≤ ‹MeasurableSpace Ω› :=
  iSup_le fun r => (hm r).comap_le

private lemma hist_meas {t : ℝ≥0} {s : ℝ} (h : (t : ℝ) ≤ s) : Measurable[hist W s] (W t) :=
  (comap_measurable (W t)).mono
    (le_iSup (fun r : {r : ℝ≥0 // (r : ℝ) ≤ s} => MeasurableSpace.comap (W r) inferInstance)
      ⟨t, h⟩) le_rfl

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

private lemma test_memLp (C : Cited) (hβ : 0 < β) (M : Model β μ P W X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) {f : ℝ → ℝ} (hf : Test f) : MemLp (fun ω => f (X t ω)) 2 P := by
  obtain ⟨hc, -, D, hD⟩ := hf
  have hm := (hc.continuous.measurable.comp (M.measX t)).aestronglyMeasurable (μ := P)
  refine (memLp_two_iff_integrable_sq hm).mpr ?_
  refine ((exp_moment C hβ M ht (2 * D)).const_mul (D ^ 2)).mono' (hm.pow 2)
    (Eventually.of_forall fun ω => ?_)
  have h := (hD (X t ω)).1
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  calc |f (X t ω)| ^ 2 ≤ (D * Real.exp (D * |X t ω|)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = D ^ 2 * Real.exp (2 * D * |X t ω|) := by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring

private lemma X_memLp (C : Cited) (hβ : 0 < β) (M : Model β μ P W X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : MemLp (X t) 2 P := by
  refine test_memLp C hβ M ht (f := fun x => x) ⟨contDiff_id, fun _ => rfl, 1, fun x => ?_⟩
  have h1 : (1 : ℝ) ≤ Real.exp (1 * |x|) := Real.one_le_exp (by positivity)
  have h2 : |x| ≤ Real.exp (1 * |x|) := by
    rw [one_mul]; linarith [Real.add_one_le_exp |x|]
  exact ⟨by simpa using h2, by simp⟩

private lemma noise_memLp (hW : IsBrownianReal W P) (t s : ℝ≥0) :
    MemLp (fun ω => W t ω - W s ω) 2 P :=
  hW.isGaussianProcess.hasGaussianLaw_fun_sub.memLp_two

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

/-- The martingale property of `u`, tested against the past. -/
private lemma slope_mart (C : Cited) (hβ : 0 < β) (hμ : IsParisiMeasure β μ) {Q : Level}
    (hQ : IsGreatest (μ : Measure Level).support Q) (M : Model β μ P W X) {s t : ℝ} (h0 : 0 ≤ s)
    (hst : s ≤ t) (h1 : t ≤ 1) {G : Ω → ℝ} (hG : Measurable[hist W s] G) (hGi : Integrable G P) :
    ∫ ω, slopeU β μ t (X t ω) * G ω ∂P = ∫ ω, slopeU β μ s (X s ω) * G ω ∂P := by
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨h0.trans hst, h1⟩
  have hc := ((C.scalarIdentities β hβ μ hμ Q hQ).2 Ω P W X M.brown M.measW M.solves).2.1 s t h0
    hst h1
  have hum := ((slope_cont (μ := μ) C hβ ht).measurable.comp (M.measX t)).aestronglyMeasurable
    (μ := P)
  have hub : ∀ᵐ ω ∂P, ‖slopeU β μ t (X t ω)‖ ≤ 1 :=
    Eventually.of_forall fun ω => slope_abs C hβ ht _
  have hi : Integrable (fun ω => slopeU β μ t (X t ω)) P := Integrable.of_bound hum 1 hub
  have hig : Integrable ((fun ω => slopeU β μ t (X t ω)) * G) P := hGi.bdd_mul hum hub
  have hle := hist_le M.measW s
  have h2 := condExp_mul_of_stronglyMeasurable_right (m := hist W s) (μ := P)
    hG.stronglyMeasurable hig hi
  have h3 : ∫ ω, (P[(fun ω => slopeU β μ t (X t ω)) * G | hist W s]) ω ∂P =
      ∫ ω, ((fun ω => slopeU β μ t (X t ω)) * G) ω ∂P := integral_condExp hle
  calc ∫ ω, slopeU β μ t (X t ω) * G ω ∂P
      = ∫ ω, (P[(fun ω => slopeU β μ t (X t ω)) * G | hist W s]) ω ∂P := h3.symm
    _ = ∫ ω, slopeU β μ s (X s ω) * G ω ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [h2, hc] with ω e1 e2
        rw [e1, Pi.mul_apply]
        exact congrArg (· * G ω) e2

/-! ### Uniqueness in law -/

private lemma noise_cov (hW : IsBrownianReal W P) (s t : ℝ≥0) :
    ∫ ω, W s ω * W t ω ∂P = (min s t : ℝ≥0) := by
  have h := hW.covariance_eval s t
  rw [covariance_eq_sub (hW.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
    (hW.isGaussianProcess.hasGaussianLaw_eval t).memLp_two, hW.integral_eval, zero_mul,
    sub_zero] at h
  exact h

private lemma same_pair (C : Cited) (hβ : 0 < β) (M : Model β μ P W X) {Ω' : Type}
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {W' : ℝ≥0 → Ω' → ℝ}
    {X' : ℝ → Ω' → ℝ} (M' : Model β μ P' W' X') {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    P.map (fun ω => (X s ω, X t ω)) = P'.map fun ω => (X' s ω, X' t ω) := by
  have hg (S : Finset (Unit × ℝ≥0)) : P.map (fun ω (z : S) => W z.1.2 ω) =
      P'.map fun ω (z : S) => W' z.1.2 ω :=
    gauss_same_law (T := Unit × ℝ≥0) (Z := fun z => W z.2) (Z' := fun z => W' z.2)
      (M.brown.isGaussianProcess.comp_right fun z : Unit × ℝ≥0 => z.2)
      (M'.brown.isGaussianProcess.comp_right fun z : Unit × ℝ≥0 => z.2)
      (fun z => M.brown.integral_eval z.2) (fun z => M'.brown.integral_eval z.2)
      (fun y z => by rw [noise_cov M.brown, noise_cov M'.brown]) S
  have h := solution_same_law C hβ (μ := μ) (I := Unit) (J := Fin 2) (W := fun _ => W)
    (W' := fun _ => W') (fun _ t => (M.measW t).aemeasurable) (fun _ t => (M'.measW t).aemeasurable)
    (fun _ => Eventually.of_forall M.contW) (fun _ => Eventually.of_forall M'.contW) hg
    (X := fun _ => X) (X' := fun _ => X') (fun _ => M.solves) (fun _ => M'.solves)
    ![((), s), ((), t)] (fun j => by fin_cases j <;> simpa)
  have hm : Measurable fun v : Fin 2 → ℝ => (v 0, v 1) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have h' := congrArg (Measure.map fun v : Fin 2 → ℝ => (v 0, v 1)) h
  rw [Measure.map_map hm (Measurable.of_eval fun j => M.measX _),
    Measure.map_map hm (Measurable.of_eval fun j => M'.measX _)] at h'
  exact h'

/-! ### Two processes -/

/-- The noise of the second process: the same as the first up to time `r`, then independent. -/
private def twin (W : ℝ≥0 → Ω → ℝ) (r : ℝ) : ℝ≥0 → (Fin 3 → Ω) → ℝ :=
  glue W r.toNNReal r.toNNReal (0, 0, 1)

private lemma twin_apply (r : ℝ) (t : ℝ≥0) (ω : Fin 3 → Ω) :
    twin W r t ω = W (min t r.toNNReal) (ω 0) + (W t (ω 1) - W (min t r.toNNReal) (ω 1)) := by
  simp [twin, glue]

private lemma glue_first (r : ℝ) (t : ℝ≥0) (ω : Fin 3 → Ω) :
    glue W r.toNNReal r.toNNReal (0, 0, 0) t ω = W t (ω 0) := by
  simp [glue]

private lemma exists_twin (C : Cited) (hβ : 0 < β) (M : Model β μ P W X) (r : ℝ) :
    ∃ X₂, Model β μ (Measure.pi fun _ : Fin 3 => P) (twin W r) X₂ := by
  obtain ⟨h1, h2, h3⟩ := glue_brownian M.brown M.measW M.contW (le_refl r.toNNReal) (0, 0, 1)
  exact exists_flow C hβ μ h1 h2 h3

/-- Before time `r` the two solutions agree. -/
private lemma twin_eq (C : Cited) (hβ : 0 < β) (M : Model β μ P W X) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) {X₂ : ℝ → (Fin 3 → Ω) → ℝ}
    (M₂ : Model β μ (Measure.pi fun _ : Fin 3 => P) (twin W r) X₂) (ω : Fin 3 → Ω) :
    X₂ r ω = X r (ω 0) := by
  have h := flow_dist (drift_ok C hβ μ) (M₂.flow ω) (M.flow (ω 0)) hr (ε := 0) fun s hs => by
    have : min s.toNNReal r.toNNReal = s.toNNReal := min_eq_left (Real.toNNReal_le_toNNReal hs.2)
    simp [twin_apply, this]
  have := h r ⟨hr.1, le_rfl⟩
  rw [zero_mul] at this
  exact sub_eq_zero.mp (abs_nonpos_iff.mp this)

private lemma twin_scalar (C : Cited) (hβ : 0 < β) (M : Model β μ P W X) {r : ℝ} (hr : 0 ≤ r)
    {X₂ : ℝ → (Fin 3 → Ω) → ℝ} (M₂ : Model β μ (Measure.pi fun _ : Fin 3 => P) (twin W r) X₂)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1 ∧ r = 0) :
    ScalarPaths (Measure.pi fun _ : Fin 3 => P) β μ (fun _ _ : Bool => |r|)
      (fun b t ω => bif b then σ * twin W r t ω else W t (ω 0))
      (fun b t ω => bif b then σ * X₂ t ω else X t (ω 0)) := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | ⟨rfl, -⟩ <;> norm_num
  let c : Bool → Fin 3 × Fin 3 × Fin 3 := fun b => bif b then (0, 0, 1) else (0, 0, 0)
  have hfun : (fun (z : Bool × ℝ≥0) (ω : Fin 3 → Ω) =>
      bif z.1 then σ * twin W r z.2 ω else W z.2 (ω 0)) =
      fun z ω => (bif z.1 then σ else 1) * glue W r.toNNReal r.toNNReal (c z.1) z.2 ω := by
    funext ⟨b, t⟩ ω
    cases b
    · simp [c, glue_first]
    · simp [c, twin]
  have hrr : ((r.toNNReal : ℝ≥0) : ℝ) = |r| := by rw [Real.coe_toNNReal r hr, abs_of_nonneg hr]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have h1 := (glue_gaussian M.brown r.toNNReal r.toNNReal).comp_right
      fun z : Bool × ℝ≥0 => (c z.1, z.2)
    have h2 := h1.smul fun z : Bool × ℝ≥0 => (bif z.1 then σ else 1 : ℝ)
    change IsGaussianProcess (fun (z : Bool × ℝ≥0) (ω : Fin 3 → Ω) =>
      bif z.1 then σ * twin W r z.2 ω else W z.2 (ω 0)) _
    rw [hfun]
    exact h2
  · intro b t
    have := glue_mean M.brown r.toNNReal r.toNNReal (c b) t
    calc ∫ ω, (bif b then σ * twin W r t ω else W t (ω 0)) ∂(Measure.pi fun _ : Fin 3 => P)
        = ∫ ω, (bif b then σ else 1) * glue W r.toNNReal r.toNNReal (c b) t ω
          ∂(Measure.pi fun _ : Fin 3 => P) :=
          integral_congr_ae (Eventually.of_forall fun ω => congrFun (congrFun hfun (b, t)) ω)
      _ = 0 := by rw [integral_const_mul, this, mul_zero]
  · intro b s t
    have := glue_cov M.brown (le_refl r.toNNReal) (c b) (c b) s t
    calc ∫ ω, (bif b then σ * twin W r s ω else W s (ω 0)) *
          (bif b then σ * twin W r t ω else W t (ω 0)) ∂(Measure.pi fun _ : Fin 3 => P)
        = ∫ ω, (glue W r.toNNReal r.toNNReal (c b) s ω *
            glue W r.toNNReal r.toNNReal (c b) t ω) ∂(Measure.pi fun _ : Fin 3 => P) := by
          refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
          have e1 := congrFun (congrFun hfun (b, s)) ω
          have e2 := congrFun (congrFun hfun (b, t)) ω
          simp only at e1 e2 ⊢
          rw [e1, e2]
          cases b
          · simp
          · simp only [Bool.cond_true]
            linear_combination (glue W r.toNNReal r.toNNReal (c true) s ω *
              glue W r.toNNReal r.toNNReal (c true) t ω) * hσ2
      _ = min (s : ℝ) t := by rw [this]; simp
  · have key (s t : ℝ≥0) : ∫ ω, W s (ω 0) * (σ * twin W r t ω) ∂(Measure.pi fun _ : Fin 3 => P) =
        min (min (s : ℝ) t) |r| := by
      have := glue_cov M.brown (le_refl r.toNNReal) (0, 0, 0) (0, 0, 1) s t
      calc ∫ ω, W s (ω 0) * (σ * twin W r t ω) ∂(Measure.pi fun _ : Fin 3 => P)
          = ∫ ω, σ * (glue W r.toNNReal r.toNNReal (0, 0, 0) s ω *
            glue W r.toNNReal r.toNNReal (0, 0, 1) t ω) ∂(Measure.pi fun _ : Fin 3 => P) := by
            refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
            simp only [glue_first, twin]
            ring
        _ = min (min (s : ℝ) t) |r| := by
            rw [integral_const_mul, this]
            rcases hσ with rfl | ⟨rfl, rfl⟩
            · simp [hrr]
            · simp
    intro a b hab s t
    cases a <;> cases b
    · exact absurd rfl hab
    · exact key s t
    · have := key t s
      simp only [Bool.cond_true, Bool.cond_false]
      rw [min_comm (s : ℝ) t, ← this]
      exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)
    · exact absurd rfl hab
  · refine Eventually.of_forall fun ω b => ?_
    cases b
    · exact M.contW (ω 0)
    · exact continuous_const.mul (M₂.contW ω)
  · intro b
    cases b
    · exact solves_iff.mpr ⟨fun t => ((M.measX t).comp (measurable_pi_apply 0)).aemeasurable,
        Eventually.of_forall fun ω => M.flow (ω 0)⟩
    · rcases hσ with rfl | ⟨rfl, -⟩
      · simpa using M₂.solves
      · simpa using (Model.neg C hβ M₂).solves

/-! ### Fubini in the first coordinate -/

private def ins (a : Ω) (b : Fin 2 → Ω) : Fin 3 → Ω :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => Ω) 0).symm (a, b)

private lemma ins_zero (a : Ω) (b : Fin 2 → Ω) : ins a b 0 = a := by
  simp [ins]

private lemma ins_one (a : Ω) (b : Fin 2 → Ω) : ins a b 1 = b 0 := by
  simp only [ins, MeasurableEquiv.piFinSuccAbove_symm_apply]
  exact Fin.insertNth_apply_succAbove (α := fun _ : Fin 3 => Ω) 0 a b 0

private lemma ins_preserving : MeasurePreserving (fun z : Ω × (Fin 2 → Ω) => ins z.1 z.2)
    (P.prod (Measure.pi fun _ : Fin 2 => P)) (Measure.pi fun _ : Fin 3 => P) :=
  (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => P) 0).symm _

private lemma swap_first {A B : Ω → ℝ} {G : (Fin 3 → Ω) → ℝ}
    (hA : Integrable (fun ω => A (ω 0) * G ω) (Measure.pi fun _ : Fin 3 => P))
    (hB : Integrable (fun ω => B (ω 0) * G ω) (Measure.pi fun _ : Fin 3 => P))
    (hG : Integrable G (Measure.pi fun _ : Fin 3 => P))
    (h : ∀ b, Integrable (fun a => G (ins a b)) P →
      ∫ a, A a * G (ins a b) ∂P = ∫ a, B a * G (ins a b) ∂P) :
    ∫ ω, A (ω 0) * G ω ∂(Measure.pi fun _ : Fin 3 => P) =
      ∫ ω, B (ω 0) * G ω ∂(Measure.pi fun _ : Fin 3 => P) := by
  have he : MeasurableEmbedding fun z : Ω × (Fin 2 → Ω) => ins z.1 z.2 :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => Ω) 0).symm.measurableEmbedding
  have hp := ins_preserving (P := P)
  have kA : Integrable (fun z : Ω × (Fin 2 → Ω) => A (ins z.1 z.2 0) * G (ins z.1 z.2))
      (P.prod (Measure.pi fun _ : Fin 2 => P)) := (hp.integrable_comp_emb he).mpr hA
  have kB : Integrable (fun z : Ω × (Fin 2 → Ω) => B (ins z.1 z.2 0) * G (ins z.1 z.2))
      (P.prod (Measure.pi fun _ : Fin 2 => P)) := (hp.integrable_comp_emb he).mpr hB
  rw [← hp.integral_comp he fun ω => A (ω 0) * G ω, ← hp.integral_comp he fun ω => B (ω 0) * G ω,
    integral_prod_symm _ kA, integral_prod_symm _ kB]
  refine integral_congr_ae ?_
  filter_upwards [((hp.integrable_comp_emb he).mpr hG).prod_left_ae] with b hb
  simp only [ins_zero]
  exact h b hb

/-- For fixed other coordinates the second solution depends on the past up to `r` only. -/
private lemma twin_section (C : Cited) (hβ : 0 < β) {r : ℝ} (hr : 0 ≤ r)
    {X₂ : ℝ → (Fin 3 → Ω) → ℝ} (M₂ : Model β μ (Measure.pi fun _ : Fin 3 => P) (twin W r) X₂)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (b : Fin 2 → Ω) :
    Measurable[hist W r] fun a => X₂ t (ins a b) := by
  obtain ⟨g, hg, hlim⟩ := flow_approx (drift_ok C hβ μ) ht
  have hl := fun a => hlim _ _ (continuousOn_const.mul
    ((M₂.contW (ins a b)).comp continuous_real_toNNReal).continuousOn) (M₂.flow (ins a b))
  refine @measurable_of_tendsto_metrizable Ω ℝ (hist W r) _ _ _ _ _ _ (fun N => ?_)
    (tendsto_pi_nhds.mpr hl)
  refine (hg N).measurable.comp ?_
  refine @Measurable.of_eval _ _ _ (hist W r) _ _ fun k => ?_
  simp only [twin_apply, ins_zero, ins_one]
  refine Measurable.const_mul ?_ β
  refine Measurable.add_const (hist_meas ?_) _
  calc ((min _ r.toNNReal : ℝ≥0) : ℝ) ≤ (r.toNNReal : ℝ≥0) := by exact_mod_cast min_le_right _ _
    _ = r := Real.coe_toNNReal r hr

variable {Q : Level} {p : ℝ → Measure (ℝ × ℝ)}

private lemma level_mem {r : ℝ} (hr : r ∈ Set.Icc 0 (Q : ℝ)) : r ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hr.1, hr.2.trans Q.2.2⟩

private lemma law_twin (C : Cited) (hβ : 0 < β) (hp : IsFieldLaw β μ Q p) (M : Model β μ P W X)
    {r : ℝ} (hr : r ∈ Set.Icc 0 (Q : ℝ)) {X₂ : ℝ → (Fin 3 → Ω) → ℝ}
    (M₂ : Model β μ (Measure.pi fun _ : Fin 3 => P) (twin W r) X₂) :
    p r = (Measure.pi fun _ : Fin 3 => P).map fun ω => (X Q (ω 0), X₂ Q ω) := by
  have h := hp.2.2 r (by rw [abs_of_nonneg hr.1]; exact hr.2) _ _ _ _
    (twin_scalar C hβ M hr.1 M₂ (σ := 1) (Or.inl rfl))
  simpa [not_lt.mpr hr.1] using h

private lemma law_neg (C : Cited) (hβ : 0 < β) (hp : IsFieldLaw β μ Q p) (M : Model β μ P W X)
    {r : ℝ} (hr : r ∈ Set.Icc 0 (Q : ℝ)) {X₂ : ℝ → (Fin 3 → Ω) → ℝ}
    (M₂ : Model β μ (Measure.pi fun _ : Fin 3 => P) (twin W r) X₂) :
    p (-r) = (Measure.pi fun _ : Fin 3 => P).map fun ω => (X Q (ω 0), -X₂ Q ω) := by
  rcases hr.1.eq_or_lt with h0 | h0
  · have hs := twin_scalar C hβ M hr.1 M₂ (σ := -1) (Or.inr ⟨rfl, h0.symm⟩)
    have h := hp.2.2 r (by rw [abs_of_nonneg hr.1]; exact hr.2) _ _ _ _ hs
    have e : -r = r := by rw [← h0, neg_zero]
    rw [e]
    simpa [not_lt.mpr hr.1] using h
  · have hs := twin_scalar C hβ M hr.1 M₂ (σ := 1) (Or.inl rfl)
    rw [← abs_neg r] at hs
    have h := hp.2.2 (-r) (by rw [abs_neg, abs_of_nonneg hr.1]; exact hr.2) _ _ _ _ hs
    simpa [h0] using h

theorem pair_facts (C : Cited) (hβ : 0 < β) (hp : IsFieldLaw β μ Q p) (M : Model β μ P W X) :
    PairFacts Q p (P.map (X Q)) := by
  have hQ1 : (Q : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Q.2
  have m1 : Measurable fun ω : Fin 3 → Ω => X Q (ω 0) := (M.measX Q).comp (measurable_pi_apply 0)
  have l1 : (Measure.pi fun _ : Fin 3 => P).map (fun ω => X Q (ω 0)) = P.map (X Q) := by
    conv_rhs => rw [← (measurePreserving_eval (fun _ : Fin 3 => P) 0).map_eq]
    rw [Measure.map_map (M.measX Q) (measurable_pi_apply 0)]
    rfl
  have l2 {W₂ : ℝ≥0 → (Fin 3 → Ω) → ℝ} {X₂ : ℝ → (Fin 3 → Ω) → ℝ}
      (M₂ : Model β μ (Measure.pi fun _ : Fin 3 => P) W₂ X₂) :
      (Measure.pi fun _ : Fin 3 => P).map (X₂ Q) = P.map (X Q) := by
    have h := congrArg (Measure.map Prod.fst) (same_pair C hβ M₂ M hQ1 hQ1)
    rw [Measure.map_map measurable_fst ((M₂.measX Q).prodMk (M₂.measX Q)),
      Measure.map_map measurable_fst ((M.measX Q).prodMk (M.measX Q))] at h
    exact h
  have n1 {W₂ : ℝ≥0 → (Fin 3 → Ω) → ℝ} {X₂ : ℝ → (Fin 3 → Ω) → ℝ}
      (M₂ : Model β μ (Measure.pi fun _ : Fin 3 => P) W₂ X₂) : Measurable fun ω => -X₂ Q ω :=
    (M₂.measX Q).neg
  have split {r : ℝ} (hr : |r| ≤ Q) : (r ∈ Set.Icc 0 (Q : ℝ)) ∨
      ∃ s ∈ Set.Icc 0 (Q : ℝ), r = -s := by
    rcases le_total 0 r with h | h
    · exact Or.inl ⟨h, (le_abs_self r).trans hr⟩
    · exact Or.inr ⟨-r, ⟨by linarith, (neg_le_abs r).trans hr⟩, (neg_neg r).symm⟩
  refine ⟨(Measure.isProbabilityMeasure_map_iff (M.measX Q).aemeasurable).mpr inferInstance, fun c => ?_, fun r hr => ?_,
    fun r hr => ?_, ?_, fun r hr => ?_⟩
  · refine (integrable_map_measure ?_ (M.measX Q).aemeasurable).mpr (exp_moment C hβ M hQ1 c)
    exact (Real.measurable_exp.comp (continuous_abs.measurable.const_mul c)).aestronglyMeasurable
  · rcases split hr with h | ⟨s, h, rfl⟩
    · obtain ⟨X₂, M₂⟩ := exists_twin C hβ M r
      rw [law_twin C hβ hp M h M₂, Measure.map_map measurable_fst (m1.prodMk (M₂.measX Q))]
      exact l1
    · obtain ⟨X₂, M₂⟩ := exists_twin C hβ M s
      rw [law_neg C hβ hp M h M₂, Measure.map_map measurable_fst (m1.prodMk (n1 M₂))]
      exact l1
  · rcases split hr with h | ⟨s, h, rfl⟩
    · obtain ⟨X₂, M₂⟩ := exists_twin C hβ M r
      rw [law_twin C hβ hp M h M₂, Measure.map_map measurable_snd (m1.prodMk (M₂.measX Q))]
      exact l2 M₂
    · obtain ⟨X₂, M₂⟩ := exists_twin C hβ M s
      rw [law_neg C hβ hp M h M₂, Measure.map_map measurable_snd (m1.prodMk (n1 M₂))]
      exact l2 (Model.neg C hβ M₂)
  · obtain ⟨X₂, M₂⟩ := exists_twin C hβ M Q
    rw [law_twin C hβ hp M ⟨hQ1.1, le_rfl⟩ M₂, ← l1,
      Measure.map_map (measurable_id'.prodMk measurable_id') m1]
    congr 1
    funext ω
    simp only [Function.comp_apply, twin_eq C hβ M hQ1 M₂ ω]
  · obtain ⟨X₂, M₂⟩ := exists_twin C hβ M r
    rw [law_twin C hβ hp M hr M₂, law_neg C hβ hp M hr M₂,
      Measure.map_map (by fun_prop : Measurable fun z : ℝ × ℝ => (z.1, -z.2)) (m1.prodMk (M₂.measX Q))]
    rfl

/-- Both the correlation at a later time and the final answer. -/
private lemma late_corr (C : Cited) (hβ : 0 < β) (hμ : IsParisiMeasure β μ)
    (hQ : IsGreatest (μ : Measure Level).support Q) (M : Model β μ P W X) {r : ℝ}
    (hr : r ∈ Set.Icc 0 (Q : ℝ)) {f : ℝ → ℝ} (hf : Test f) {X₂ : ℝ → (Fin 3 → Ω) → ℝ}
    (M₂ : Model β μ (Measure.pi fun _ : Fin 3 => P) (twin W r) X₂) {s : ℝ}
    (hs : s ∈ Set.Icc r (Q : ℝ)) :
    ∫ ω, slopeU β μ s (X s (ω 0)) * f (X₂ Q ω) ∂(Measure.pi fun _ : Fin 3 => P) =
      corr β μ P X Q f r := by
  have hQ1 : (Q : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Q.2
  have hr1 := level_mem hr
  have hs1 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1.trans hs.1, hs.2.trans hQ1.2⟩
  have hG := (test_memLp C hβ M₂ hQ1 hf).integrable (by norm_num)
  have hu {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      Integrable (fun ω : Fin 3 → Ω => slopeU β μ t (X t (ω 0)) * f (X₂ Q ω))
        (Measure.pi fun _ : Fin 3 => P) :=
    hG.bdd_mul (c := 1) (((slope_cont C hβ ht).measurable.comp (M.measX t)).comp
      (measurable_pi_apply 0)).aestronglyMeasurable
      (Eventually.of_forall fun ω => slope_abs C hβ ht _)
  have h1 := swap_first (P := P) (A := fun a => slopeU β μ s (X s a))
    (B := fun a => slopeU β μ r (X r a)) (G := fun ω => f (X₂ Q ω)) (hu hs1) (hu hr1) hG
    fun b hb => slope_mart C hβ hμ hQ M hr.1 hs.1 hs1.2
      (hf.1.continuous.measurable.comp (twin_section C hβ hr.1 M₂ hQ1 b)) hb
  rw [h1]
  simp only [← twin_eq C hβ M hr1 M₂]
  have hm : Measurable fun z : ℝ × ℝ => slopeU β μ r z.1 * f z.2 :=
    ((slope_cont C hβ hr1).measurable.comp measurable_fst).mul
      (hf.1.continuous.measurable.comp measurable_snd)
  have h2 := same_pair C hβ M₂ M hr1 hQ1
  have h3 := integral_map ((M₂.measX r).prodMk (M₂.measX Q)).aemeasurable (f := fun z : ℝ × ℝ =>
    slopeU β μ r z.1 * f z.2) (hm.aestronglyMeasurable) (μ := Measure.pi fun _ : Fin 3 => P)
  have h4 := integral_map ((M.measX r).prodMk (M.measX Q)).aemeasurable (f := fun z : ℝ × ℝ =>
    slopeU β μ r z.1 * f z.2) (hm.aestronglyMeasurable) (μ := P)
  rw [corr, ← h4, ← h2, h3]

theorem cross_eq (C : Cited) (hβ : 0 < β) (hμ : IsParisiMeasure β μ)
    (hQ : IsGreatest (μ : Measure Level).support Q) (hp : IsFieldLaw β μ Q p)
    (M : Model β μ P W X) {r : ℝ} (hr : r ∈ Set.Icc 0 (Q : ℝ)) {f : ℝ → ℝ} (hf : Test f) :
    crossMean p f r = corr β μ P X Q f r := by
  obtain ⟨X₂, M₂⟩ := exists_twin C hβ M r
  have m1 : Measurable fun ω : Fin 3 → Ω => X Q (ω 0) := (M.measX Q).comp (measurable_pi_apply 0)
  have hm : Measurable fun z : ℝ × ℝ => Real.tanh z.1 * f z.2 :=
    (continuous_tanh.measurable.comp measurable_fst).mul
      (hf.1.continuous.measurable.comp measurable_snd)
  have ht := fun x => (((C.scalarIdentities β hβ μ hμ Q hQ).1 Q le_rfl Q.2.2).2 x).2
  rw [crossMean, law_twin C hβ hp M hr M₂, integral_map (m1.prodMk (M₂.measX Q)).aemeasurable hm.aestronglyMeasurable,
    ← late_corr C hβ hμ hQ M hr hf M₂ ⟨hr.2, le_rfl⟩]
  simp only [ht]

private def clamp (s : ℝ) : ℝ := Set.projIcc (0 : ℝ) 1 zero_le_one s

private lemma clamp_mem (s : ℝ) : clamp s ∈ Set.Icc (0 : ℝ) 1 := (Set.projIcc _ _ _ s).2

private lemma clamp_eq {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : clamp s = s := by
  rw [clamp, Set.projIcc_of_mem _ hs]

private lemma clamp_cont : Continuous clamp := continuous_subtype_val.comp continuous_projIcc

private lemma slope_joint (C : Cited) (hβ : 0 < β) (M : Model β μ P W X) :
    Measurable fun z : ℝ × Ω => slopeU β μ (clamp z.1) (X (clamp z.1) z.2) := by
  refine measurable_uncurry_of_continuous_of_measurable
    (u := fun s ω => slopeU β μ (clamp s) (X (clamp s) ω)) (fun ω => ?_) fun s => ?_
  · have hX : Continuous fun s => X (clamp s) ω :=
      (M.flow ω).1.comp_continuous clamp_cont clamp_mem
    have := ((C.solutionStability β hβ).2.1 μ 1 le_rfl).comp_continuous (clamp_cont.prodMk hX)
      fun s => ⟨clamp_mem s, Set.mem_univ _⟩
    refine this.congr fun s => ?_
    simp only [Function.comp_apply, iteratedDeriv_one, slopeU]
  · exact (slope_cont C hβ (clamp_mem s)).measurable.comp (M.measX _)

/-- The drift part, by Fubini in time. -/
private lemma drift_part (C : Cited) (hβ : 0 < β) (hμ : IsParisiMeasure β μ)
    (hQ : IsGreatest (μ : Measure Level).support Q) (M : Model β μ P W X) {r : ℝ}
    (hr : r ∈ Set.Icc 0 (Q : ℝ)) {f : ℝ → ℝ} (hf : Test f) {X₂ : ℝ → (Fin 3 → Ω) → ℝ}
    (M₂ : Model β μ (Measure.pi fun _ : Fin 3 => P) (twin W r) X₂) :
    ∫ ω, (∫ s in r..Q, drift β μ s (X s (ω 0))) * f (X₂ Q ω) ∂(Measure.pi fun _ : Fin 3 => P) =
      β ^ 2 * (∫ s in r..Q, cdf μ s) * corr β μ P X Q f r := by
  have hQ1 : (Q : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Q.2
  have hG := (test_memLp C hβ M₂ hQ1 hf).integrable (by norm_num)
  have hsub : ∀ s ∈ Set.uIcc r (Q : ℝ), s ∈ Set.Icc r (Q : ℝ) ∧ s ∈ Set.Icc (0 : ℝ) 1 :=
    fun s hs => by
      rw [Set.uIcc_of_le hr.2] at hs
      exact ⟨hs, hr.1.trans hs.1, hs.2.trans hQ1.2⟩
  have : IsFiniteMeasure (volume.restrict (Set.uIoc r (Q : ℝ))) := by
    rw [Set.uIoc_of_le hr.2]; infer_instance
  let q : ℝ × (Fin 3 → Ω) → ℝ := fun z =>
    β ^ 2 * (cdf μ z.1 * slopeU β μ (clamp z.1) (X (clamp z.1) (z.2 0)))
  have hq : Measurable q := by
    have h1 : Measurable fun z : ℝ × (Fin 3 → Ω) => (z.1, z.2 0) :=
      measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)
    exact ((cdf_meas.comp measurable_fst).mul ((slope_joint C hβ M).comp h1)).const_mul _
  have hqb (z) : ‖q z‖ ≤ β ^ 2 := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg β)]
    refine mul_le_of_le_one_right (sq_nonneg β) ?_
    exact (mul_le_mul (cdf_abs _) (slope_abs C hβ (clamp_mem _) _) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
  let k : ℝ → (Fin 3 → Ω) → ℝ := fun s ω => q (s, ω) * f (X₂ Q ω)
  have hk : Integrable (Function.uncurry k)
      ((volume.restrict (Set.uIoc r (Q : ℝ))).prod (Measure.pi fun _ : Fin 3 => P)) := by
    have hG2 := hG.comp_snd (volume.restrict (Set.uIoc r (Q : ℝ)))
    exact hG2.bdd_mul hq.aestronglyMeasurable (Eventually.of_forall hqb)
  calc ∫ ω, (∫ s in r..Q, drift β μ s (X s (ω 0))) * f (X₂ Q ω) ∂(Measure.pi fun _ : Fin 3 => P)
      = ∫ ω, (∫ s in r..Q, k s ω) ∂(Measure.pi fun _ : Fin 3 => P) := by
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        simp only [← intervalIntegral.integral_mul_const]
        refine intervalIntegral.integral_congr fun s hs => ?_
        simp only [k, q, drift, clamp_eq (hsub s hs).2]
    _ = ∫ s in r..Q, (∫ ω, k s ω ∂(Measure.pi fun _ : Fin 3 => P)) :=
        (intervalIntegral_integral_swap hk).symm
    _ = ∫ s in r..Q, β ^ 2 * corr β μ P X Q f r * cdf μ s := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        simp only [k, q, clamp_eq (hsub s hs).2, ← late_corr C hβ hμ hQ M hr hf M₂ (hsub s hs).1]
        rw [mul_assoc, mul_comm _ (cdf μ s), ← integral_const_mul, ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun ω => by ring)
    _ = _ := by rw [intervalIntegral.integral_const_mul]; ring

theorem field_eq (C : Cited) (hβ : 0 < β) (hμ : IsParisiMeasure β μ)
    (hQ : IsGreatest (μ : Measure Level).support Q) (hp : IsFieldLaw β μ Q p)
    (M : Model β μ P W X) {r : ℝ} (hr : r ∈ Set.Icc 0 (Q : ℝ)) {f : ℝ → ℝ} (hf : Test f) :
    ∫ z, z.1 * f z.2 ∂p r = ∫ ω, X r ω * f (X Q ω) ∂P +
      β ^ 2 * (∫ s in r..Q, cdf μ s) * corr β μ P X Q f r := by
  have hQ1 : (Q : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Q.2
  have hr1 := level_mem hr
  obtain ⟨X₂, M₂⟩ := exists_twin C hβ M r
  have m1 : Measurable fun ω : Fin 3 → Ω => X Q (ω 0) := (M.measX Q).comp (measurable_pi_apply 0)
  have hm : Measurable fun z : ℝ × ℝ => z.1 * f z.2 :=
    measurable_fst.mul (hf.1.continuous.measurable.comp measurable_snd)
  have hG := test_memLp C hβ M₂ hQ1 hf
  have lift {φ : Ω → ℝ} (h : MemLp φ 2 P) :
      Integrable (fun ω : Fin 3 → Ω => φ (ω 0) * f (X₂ Q ω)) (Measure.pi fun _ : Fin 3 => P) :=
    (h.comp_measurePreserving (measurePreserving_eval (fun _ : Fin 3 => P) 0)).integrable_mul hG
  have i1 := lift (X_memLp C hβ M hr1)
  have i2 := lift (noise_memLp M.brown (Q : ℝ).toNNReal r.toNNReal)
  have i3 := lift (X_memLp C hβ M hQ1)
  have e (ω : Fin 3 → Ω) : (∫ s in r..Q, drift β μ s (X s (ω 0))) * f (X₂ Q ω) =
      X Q (ω 0) * f (X₂ Q ω) - X r (ω 0) * f (X₂ Q ω) -
        β * ((W (Q : ℝ).toNNReal (ω 0) - W r.toNNReal (ω 0)) * f (X₂ Q ω)) := by
    rw [step C hβ M (ω 0) hr1 hQ1]; ring
  have h0 := drift_part C hβ hμ hQ M hr hf M₂
  simp only [e] at h0
  have i13 := i3.sub i1
  simp only [Pi.sub_def] at i13
  rw [integral_sub i13 (i2.const_mul β), integral_sub i3 i1, integral_const_mul] at h0
  have hn : ∫ ω, (W (Q : ℝ).toNNReal (ω 0) - W r.toNNReal (ω 0)) * f (X₂ Q ω)
      ∂(Measure.pi fun _ : Fin 3 => P) = 0 := by
    have h1 := swap_first (P := P) (A := fun a => W (Q : ℝ).toNNReal a - W r.toNNReal a)
      (B := fun _ => 0) (G := fun ω => f (X₂ Q ω)) i2 (by simp) (hG.integrable (by norm_num))
      fun b _ => by
        have hrr : ((r.toNNReal : ℝ≥0) : ℝ) = r := Real.coe_toNNReal r hr.1
        rw [noise_orth M.brown M.measW (Real.toNNReal_le_toNNReal hr.2) (by
          rw [hrr]
          exact hf.1.continuous.measurable.comp (twin_section C hβ hr.1 M₂ hQ1 b))]
        simp
    simpa using h1
  have hx : ∫ ω, X r (ω 0) * f (X₂ Q ω) ∂(Measure.pi fun _ : Fin 3 => P) =
      ∫ ω, X r ω * f (X Q ω) ∂P := by
    simp only [← twin_eq C hβ M hr1 M₂]
    have h3 := integral_map ((M₂.measX r).prodMk (M₂.measX Q)).aemeasurable
      (f := fun z : ℝ × ℝ => z.1 * f z.2) (hm.aestronglyMeasurable)
      (μ := Measure.pi fun _ : Fin 3 => P)
    have h4 := integral_map ((M.measX r).prodMk (M.measX Q)).aemeasurable
      (f := fun z : ℝ × ℝ => z.1 * f z.2) (hm.aestronglyMeasurable) (μ := P)
    rw [← h4, ← same_pair C hβ M₂ M hr1 hQ1, h3]
  rw [law_twin C hβ hp M hr M₂, integral_map (m1.prodMk (M₂.measX Q)).aemeasurable hm.aestronglyMeasurable]
  rw [hn, hx] at h0
  linarith

end SpinGlass.Sph
