-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.FinDense
public import SpinGlass.Proofs.FinNet
public import SpinGlass.Proofs.FinCascade
public import SpinGlass.Proofs.FinToward

/-! Convergence of the random sampling laws follows from convergence of the mean arrays. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass

private theorem polishSpace_arr : PolishSpace Arr := by
  haveI : PolishSpace (Set.Icc (-1 : ℝ) 1) := isClosed_Icc.polishSpace
  infer_instance

private theorem compactSpace_probArr : CompactSpace (ProbabilityMeasure Arr) := by
  haveI := polishSpace_arr
  infer_instance

private theorem isProbabilityMeasure_noiseLaw (N : Network) :
    IsProbabilityMeasure (noiseLaw N) := by
  unfold noiseLaw
  infer_instance

private theorem continuousMap_prod_apply {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → C(X, ℝ)) (x : X) :
    (∏ i ∈ s, f i) x = ∏ i ∈ s, f i x := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih => simp [Finset.prod_cons, ih]

private theorem continuous_integral_continuousMap (F : C(Arr, ℝ)) :
    Continuous fun μ : ProbabilityMeasure Arr => ∫ r, F r ∂(μ : Measure Arr) := by
  rw [continuous_iff_continuousAt]
  intro μ
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp tendsto_id)
    (BoundedContinuousFunction.mkOfCompact F)

private def evalFun (s : ℕ) (a : Fin s × C(Arr, ℝ)) :
    C(Fin s → ProbabilityMeasure Arr, ℝ) :=
  ⟨fun q => ∫ r, a.2 r ∂(q a.1 : Measure Arr),
    (continuous_integral_continuousMap a.2).comp (continuous_apply a.1)⟩

private theorem evalFun_separates (s : ℕ) (q₁ q₂ : Fin s → ProbabilityMeasure Arr)
    (hq : q₁ ≠ q₂) : ∃ a : Fin s × C(Arr, ℝ), evalFun s a q₁ ≠ evalFun s a q₂ := by
  haveI := polishSpace_arr
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hq
  by_contra h
  push_neg at h
  apply hj
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  exact h (j, ⟨f, f.continuous⟩)

private theorem measurable_toMeasure_probArr :
    Measurable fun μ : ProbabilityMeasure Arr => (μ : Measure Arr) :=
  measurable_iff_comap_le.mpr le_rfl

private theorem measurable_integral_continuousMap (F : C(Arr, ℝ)) :
    Measurable fun μ : ProbabilityMeasure Arr => ∫ r, F r ∂(μ : Measure Arr) := by
  have hnonneg : ∀ r : Arr, 0 ≤ F r + ‖F‖ := fun r => by
    have h : |F r| ≤ ‖F‖ := by simpa [Real.norm_eq_abs] using F.norm_coe_le_norm r
    linarith [(abs_le.mp h).1]
  have hF_int : ∀ μ : ProbabilityMeasure Arr, Integrable F (μ : Measure Arr) := fun μ =>
    Integrable.of_bound F.continuous.measurable.aestronglyMeasurable ‖F‖
      (Eventually.of_forall fun r => F.norm_coe_le_norm r)
  have heq : (fun μ : ProbabilityMeasure Arr => ∫ r, F r ∂(μ : Measure Arr)) =
      fun μ : ProbabilityMeasure Arr =>
        (∫⁻ r, ENNReal.ofReal (F r + ‖F‖) ∂(μ : Measure Arr)).toReal - ‖F‖ := by
    ext μ
    have hadd : ∫ r, (F r + ‖F‖) ∂(μ : Measure Arr) = (∫ r, F r ∂(μ : Measure Arr)) + ‖F‖ := by
      rw [integral_add (hF_int μ) (integrable_const _)]
      simp [integral_const, Measure.real]
    have hlin : ∫ r, (F r + ‖F‖) ∂(μ : Measure Arr) =
        (∫⁻ r, ENNReal.ofReal (F r + ‖F‖) ∂(μ : Measure Arr)).toReal :=
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnonneg)
        (F.continuous.measurable.add measurable_const).aestronglyMeasurable
    linarith
  rw [heq]
  have hmeas_ofReal : Measurable fun r : Arr => ENNReal.ofReal (F r + ‖F‖) :=
    ENNReal.continuous_ofReal.measurable.comp (F.continuous.measurable.add measurable_const)
  have hmeas_lint : Measurable fun μ : ProbabilityMeasure Arr =>
      ∫⁻ r, ENNReal.ofReal (F r + ‖F‖) ∂(μ : Measure Arr) :=
    (Measure.measurable_lintegral hmeas_ofReal).comp measurable_toMeasure_probArr
  exact (ENNReal.measurable_toReal.comp hmeas_lint).sub measurable_const

private theorem measurable_evalFun (s : ℕ) (a : Fin s × C(Arr, ℝ)) :
    Measurable (evalFun s a) :=
  (measurable_integral_continuousMap a.2).comp (measurable_pi_apply a.1)

private theorem measurable_continuousMap (s : ℕ)
    (f : C(Fin s → ProbabilityMeasure Arr, ℝ)) : Measurable f := by
  haveI := polishSpace_arr
  haveI := compactSpace_probArr
  let A : Subalgebra ℝ C(Fin s → ProbabilityMeasure Arr, ℝ) :=
    { carrier := {g : C(Fin s → ProbabilityMeasure Arr, ℝ) | Measurable g}
      mul_mem' := fun {g₁ g₂} h₁ h₂ => h₁.mul h₂
      one_mem' := measurable_const
      add_mem' := fun {g₁ g₂} h₁ h₂ => h₁.add h₂
      zero_mem' := measurable_const
      algebraMap_mem' := fun r => by
        have h : (⇑(algebraMap ℝ C(Fin s → ProbabilityMeasure Arr, ℝ) r) :
            (Fin s → ProbabilityMeasure Arr) → ℝ) = fun _ => r := by
          ext x
          simp
        change Measurable (⇑(algebraMap ℝ C(Fin s → ProbabilityMeasure Arr, ℝ) r))
        rw [h]
        exact measurable_const }
  have hsep : A.SeparatesPoints := by
    intro q₁ q₂ hq
    obtain ⟨a, ha⟩ := evalFun_separates s q₁ q₂ hq
    exact ⟨evalFun s a, ⟨evalFun s a, measurable_evalFun s a, rfl⟩, ha⟩
  have htop : A.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hf_mem : f ∈ closure (A : Set C(Fin s → ProbabilityMeasure Arr, ℝ)) := by
    have : f ∈ A.topologicalClosure := by rw [htop]; trivial
    exact this
  obtain ⟨u, hu_mem, hu_tendsto⟩ := mem_closure_iff_seq_limit.mp hf_mem
  have hpt : ∀ q : Fin s → ProbabilityMeasure Arr,
      Tendsto (fun n => u n q) atTop (𝓝 (f q)) := by
    intro q
    rw [Metric.tendsto_atTop] at hu_tendsto ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu_tendsto ε hε
    refine ⟨N, fun n hn => ?_⟩
    calc dist (u n q) (f q) = ‖(u n - f) q‖ := by simp [Real.dist_eq, Real.norm_eq_abs]
      _ ≤ ‖u n - f‖ := (u n - f).norm_coe_le_norm q
      _ = dist (u n) f := (dist_eq_norm _ _).symm
      _ < ε := hN n hn
  exact measurable_of_tendsto_metrizable (f := fun n q => u n q) hu_mem (tendsto_pi_nhds.mpr hpt)

private theorem integrable_cascade (s : ℕ) (c : FiniteLevels)
    (f : C(Fin s → ProbabilityMeasure Arr, ℝ)) :
    Integrable (fun e => f (fun _ => addSigns (c.quenched e))) FiniteLevels.envLaw := by
  haveI := polishSpace_arr
  haveI := compactSpace_probArr
  have hq : Measurable fun e (_ : Fin s) => addSigns (c.quenched e) :=
    measurable_pi_lambda fun _ => measurable_signedQuenched c
  have hm : Measurable fun e => f (fun _ => addSigns (c.quenched e)) :=
    (measurable_continuousMap s f).comp hq
  exact Integrable.of_bound hm.aestronglyMeasurable ‖f‖
    (Eventually.of_forall fun e => f.norm_coe_le_norm _)

private theorem integrable_net (β : ℝ) (N : Network) {s : ℕ} (x : Fin s → Site N)
    (f : C(Fin s → ProbabilityMeasure Arr, ℝ)) :
    Integrable (fun g => f (fun i => samplingLaw β N (x i) g)) (noiseLaw N) := by
  haveI := polishSpace_arr
  haveI := compactSpace_probArr
  haveI := isProbabilityMeasure_noiseLaw N
  have hq : Measurable fun g (i : Fin s) => samplingLaw β N (x i) g :=
    measurable_pi_lambda fun i => measurable_samplingLaw β N (x i)
  have hm : Measurable fun g => f (fun i => samplingLaw β N (x i) g) :=
    (measurable_continuousMap s f).comp hq
  exact Integrable.of_bound hm.aestronglyMeasurable ‖f‖
    (Eventually.of_forall fun g => f.norm_coe_le_norm _)

private def cascadeMean (s : ℕ) (c : FiniteLevels) :
    C(Fin s → ProbabilityMeasure Arr, ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ e, f (fun _ => addSigns (c.quenched e)) ∂FiniteLevels.envLaw
  map_add' f g := integral_add (integrable_cascade s c f) (integrable_cascade s c g)
  map_smul' r f := by
    simpa only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply] using
      integral_const_mul r fun e => f (fun _ => addSigns (c.quenched e))

private theorem cascadeMean_bound [CompactSpace (ProbabilityMeasure Arr)] (s : ℕ)
    (c : FiniteLevels) (f : C(Fin s → ProbabilityMeasure Arr, ℝ)) :
    |cascadeMean s c f| ≤ ‖f‖ := by
  change |∫ e, f (fun _ => addSigns (c.quenched e)) ∂FiniteLevels.envLaw| ≤ ‖f‖
  calc |∫ e, f (fun _ => addSigns (c.quenched e)) ∂FiniteLevels.envLaw|
      = ‖∫ e, f (fun _ => addSigns (c.quenched e)) ∂FiniteLevels.envLaw‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ e, ‖f (fun _ => addSigns (c.quenched e))‖ ∂FiniteLevels.envLaw :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _e, ‖f‖ ∂FiniteLevels.envLaw :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          (integrable_const _) (Eventually.of_forall fun e => f.norm_coe_le_norm _)
    _ = ‖f‖ := by simp [integral_const, Measure.real]

private def netMean (β : ℝ) (N : Network) {s : ℕ} (w : Selection N s) :
    C(Fin s → ProbabilityMeasure Arr, ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ x, w x * lawMean β N x f
  map_add' f g := by
    have h : ∀ x, lawMean β N x (f + g) = lawMean β N x f + lawMean β N x g := fun x =>
      integral_add (integrable_net β N x f) (integrable_net β N x g)
    simp_rw [h, mul_add, Finset.sum_add_distrib]
  map_smul' r f := by
    have h : ∀ x, lawMean β N x (r • f) = r * lawMean β N x f := fun x => by
      unfold lawMean
      simpa only [ContinuousMap.smul_apply, smul_eq_mul] using
        integral_const_mul r fun g => f (fun i => samplingLaw β N (x i) g)
    simp only [h, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring

private theorem netMean_bound [CompactSpace (ProbabilityMeasure Arr)] (β : ℝ) (N : Network)
    {s : ℕ} (w : Selection N s) (h0 : ∀ y, 0 ≤ w y) (h1 : ∑ y, w y = 1)
    (f : C(Fin s → ProbabilityMeasure Arr, ℝ)) :
    |netMean β N w f| ≤ ‖f‖ := by
  haveI := isProbabilityMeasure_noiseLaw N
  have hlaw : ∀ x, |lawMean β N x f| ≤ ‖f‖ := fun x => by
    change |∫ g, f (fun i => samplingLaw β N (x i) g) ∂noiseLaw N| ≤ ‖f‖
    calc |∫ g, f (fun i => samplingLaw β N (x i) g) ∂noiseLaw N|
        = ‖∫ g, f (fun i => samplingLaw β N (x i) g) ∂noiseLaw N‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ g, ‖f (fun i => samplingLaw β N (x i) g)‖ ∂noiseLaw N :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _g, ‖f‖ ∂noiseLaw N :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (integrable_const _) (Eventually.of_forall fun g => f.norm_coe_le_norm _)
      _ = ‖f‖ := by simp [integral_const, Measure.real]
  change |∑ x, w x * lawMean β N x f| ≤ ‖f‖
  calc |∑ x, w x * lawMean β N x f|
      ≤ ∑ x, |w x * lawMean β N x f| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x, w x * |lawMean β N x f| := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [abs_mul, abs_of_nonneg (h0 x)]
    _ ≤ ∑ x, w x * ‖f‖ :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hlaw x) (h0 x)
    _ = (∑ x, w x) * ‖f‖ := (Finset.sum_mul _ _ _).symm
    _ = ‖f‖ := by rw [h1, one_mul]

private theorem cascadeMean_prod_tendsto (C : Cited) (ν : ProbabilityMeasure Level) {s m' : ℕ}
    (a : Fin m' → Fin s × C(Arr, ℝ)) :
    Tendsto (fun c : FiniteLevels => cascadeMean s c (∏ i, evalFun s (a i))) (toward ν)
      (𝓝 (∫ r, ∏ i, (a i).2 (block m' i r) ∂(signedLaw ν : Measure Arr))) := by
  let G : C(Arr, ℝ) :=
    ⟨fun r => ∏ i, (a i).2 (block m' i r),
      continuous_finset_prod _ fun i _ => (a i).2.continuous.comp (continuous_block m' i)⟩
  have hval : ∀ c : FiniteLevels,
      cascadeMean s c (∏ i, evalFun s (a i)) = ∫ r, G r ∂(addSigns c.law : Measure Arr) := by
    intro c
    change ∫ e, (∏ i, evalFun s (a i)) (fun _ => addSigns (c.quenched e)) ∂FiniteLevels.envLaw = _
    simp_rw [continuousMap_prod_apply]
    exact cascade_moments c fun i => (a i).2
  simp_rw [hval]
  exact ((continuous_integral_continuousMap G).continuousAt.tendsto.comp
    continuous_addSigns.continuousAt.tendsto).comp (C.cascadeReconstruction ν).1

private theorem netMean_prod (β : ℝ) (N : Network) {s m' : ℕ} (w : Selection N s)
    (a : Fin m' → Fin s × C(Arr, ℝ)) :
    netMean β N w (∏ i, evalFun s (a i)) =
      ∑ x, w x * arrayMean β N x fun R => ∏ i, (a i).2 (block m' i (R (a i).1)) := by
  change ∑ x, w x * lawMean β N x (fun q => (∏ i, evalFun s (a i)) q) = _
  refine Finset.sum_congr rfl fun x _ => congrArg (w x * ·) ?_
  have hfun : (fun q : Fin s → ProbabilityMeasure Arr => (∏ i, evalFun s (a i)) q) =
      fun q => ∏ i, ∫ r, (a i).2 r ∂(q (a i).1 : Measure Arr) := by
    ext q
    exact continuousMap_prod_apply _ _ q
  rw [hfun]
  exact net_moments β N x (fun i => (a i).1) (fun i => (a i).2)

/-- `samplingMean` is a true limit. -/
theorem sampling_limit (C : Cited) (ν : ProbabilityMeasure Level)
    (Φ : ProbabilityMeasure Arr → ℝ) (hΦ : Continuous Φ) :
    Tendsto (fun c : FiniteLevels => ∫ e, Φ (addSigns (c.quenched e)) ∂FiniteLevels.envLaw)
      (toward ν) (𝓝 (samplingMean ν Φ)) := by
  haveI := polishSpace_arr
  haveI := compactSpace_probArr
  let f : C(Fin 1 → ProbabilityMeasure Arr, ℝ) :=
    ⟨fun q => Φ (q 0), hΦ.comp (continuous_apply 0)⟩
  obtain ⟨z, hz, _⟩ := same_limit (evalFun 1) (evalFun_separates 1)
    (cascadeMean 1) (cascadeMean 1)
    (cascadeMean_bound 1) (cascadeMean_bound 1)
    (fun m' a => ⟨_, cascadeMean_prod_tendsto C ν a, cascadeMean_prod_tendsto C ν a⟩) f
  exact tendsto_nhds_limUnder ⟨z, hz⟩

theorem law_limit (C : Cited) {β : ℝ} {μ : ProbabilityMeasure Level} (N : ℕ → Network) {s : ℕ}
    (w : ∀ m, Selection (N m) s) (h0 : ∀ m y, 0 ≤ w m y) (h1 : ∀ m, ∑ y, w m y = 1)
    (h : ∀ F : (Fin s → Arr) → ℝ, Continuous F →
      Tendsto (fun m => ∑ x, w m x * arrayMean β (N m) x F) atTop
        (𝓝 (∫ r, F (fun _ => r) ∂(signedLaw μ : Measure Arr))))
    (Φ : (Fin s → ProbabilityMeasure Arr) → ℝ) (hΦ : Continuous Φ) :
    Tendsto (fun m => ∑ x, w m x * lawMean β (N m) x Φ) atTop
      (𝓝 (samplingMean μ fun q => Φ fun _ => q)) := by
  haveI := polishSpace_arr
  haveI := compactSpace_probArr
  haveI := toward_neBot μ
  obtain ⟨z, hz_net, hz_casc⟩ := same_limit (evalFun s) (evalFun_separates s)
    (fun m => netMean β (N m) (w m)) (cascadeMean s)
    (fun m => netMean_bound β (N m) (w m) (h0 m) (h1 m))
    (cascadeMean_bound s)
    (fun m' a => by
      refine ⟨∫ r, ∏ i, (a i).2 (block m' i r) ∂(signedLaw μ : Measure Arr), ?_,
        cascadeMean_prod_tendsto C μ a⟩
      have hF : Continuous fun R : Fin s → Arr => ∏ i, (a i).2 (block m' i (R (a i).1)) :=
        continuous_finset_prod _ fun i _ =>
          ((a i).2.continuous.comp (continuous_block m' i)).comp (continuous_apply (a i).1)
      simp_rw [netMean_prod]
      exact h _ hF)
    ⟨Φ, hΦ⟩
  have hz_samp :
      Tendsto (fun c : FiniteLevels =>
        ∫ e, Φ (fun _ => addSigns (c.quenched e)) ∂FiniteLevels.envLaw)
      (toward μ) (𝓝 (samplingMean μ fun q => Φ fun _ => q)) :=
    sampling_limit C μ (fun q => Φ fun _ => q) (hΦ.comp (continuous_pi fun _ => continuous_id))
  have hz_eq : z = samplingMean μ fun q => Φ fun _ => q :=
    tendsto_nhds_unique hz_casc hz_samp
  rwa [hz_eq] at hz_net

end SpinGlass
