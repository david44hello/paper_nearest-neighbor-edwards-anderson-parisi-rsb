-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.GapDefs

/-! Quantile functions. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace SpinGlass.Gap

private lemma quant_volume_le_one (ν : ProbabilityMeasure Level) (s : ℝ) :
    volume {t : ℝ | t ∈ Ico (0 : ℝ) 1 ∧ cdf ν t ≤ s} ≤ 1 := by
  calc
    volume {t : ℝ | t ∈ Ico (0 : ℝ) 1 ∧ cdf ν t ≤ s}
        ≤ volume (Ico (0 : ℝ) 1) :=
      measure_mono (fun _ ht => ht.1)
    _ = 1 := by norm_num

private lemma quant_monotone (ν : ProbabilityMeasure Level) :
    Monotone (quant ν) := by
  intro s r hsr
  change
    (volume {t : ℝ | t ∈ Ico (0 : ℝ) 1 ∧ cdf ν t ≤ s}).toReal ≤
      (volume {t : ℝ | t ∈ Ico (0 : ℝ) 1 ∧ cdf ν t ≤ r}).toReal
  apply ENNReal.toReal_mono
  · exact (lt_of_le_of_lt (quant_volume_le_one ν r) (by simp)).ne
  · exact measure_mono (fun _ ht => ⟨ht.1, ht.2.trans hsr⟩)

private lemma quant_mem (ν : ProbabilityMeasure Level) (s : ℝ) :
    quant ν s ∈ Icc (0 : ℝ) 1 := by
  change
    0 ≤ (volume {t : ℝ | t ∈ Ico (0 : ℝ) 1 ∧ cdf ν t ≤ s}).toReal ∧
      (volume {t : ℝ | t ∈ Ico (0 : ℝ) 1 ∧ cdf ν t ≤ s}).toReal ≤ 1
  constructor
  · exact ENNReal.toReal_nonneg
  · have h :=
      ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤)
        (quant_volume_le_one ν s)
    simpa using h

private lemma cdf_monotone_aux (ν : ProbabilityMeasure Level) :
    Monotone (cdf ν) := by
  intro x y hxy
  change
    ((ν : Measure Level) {q | (q : ℝ) ≤ x}).toReal ≤
      ((ν : Measure Level) {q | (q : ℝ) ≤ y}).toReal
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono (fun _ hq => hq.trans hxy))

private lemma quant_set_measurable (ν : ProbabilityMeasure Level) (s : ℝ) :
    MeasurableSet {t : ℝ | t ∈ Ico (0 : ℝ) 1 ∧ cdf ν t ≤ s} := by
  exact measurableSet_Ico.inter
    (measurableSet_le (cdf_monotone_aux ν).measurable measurable_const)

private lemma quant_measurable (ν : ProbabilityMeasure Level) :
    Measurable (quant ν) :=
  (quant_monotone ν).measurable

private lemma sublevel_mass_right (μ : Measure ℝ) [IsFiniteMeasure μ]
    (f : ℝ → ℝ) (hf : Measurable f) (s : ℝ) :
    ContinuousWithinAt (fun r => μ.real {t | f t ≤ r}) (Ici s) s := by
  classical
  have hmeas (r : ℝ) : MeasurableSet {t : ℝ | f t ≤ r} :=
    measurableSet_le hf measurable_const
  have heq (r : ℝ) :
      (∫ t, (if f t ≤ r then (1 : ℝ) else 0) ∂μ) =
        μ.real {t | f t ≤ r} := by
    change
      (∫ t, ({t : ℝ | f t ≤ r}.indicator (fun _ => (1 : ℝ))) t ∂μ) =
        μ.real {t | f t ≤ r}
    rw [integral_indicator (hmeas r)]
    simp
  have hc :
      ContinuousWithinAt
        (fun r => ∫ t, (if f t ≤ r then (1 : ℝ) else 0) ∂μ)
        (Ici s) s := by
    apply continuousWithinAt_of_dominated (bound := fun _ : ℝ => (1 : ℝ))
    · refine Filter.Eventually.of_forall (fun r => ?_)
      change
        AEStronglyMeasurable
          ({t : ℝ | f t ≤ r}.indicator (fun _ => (1 : ℝ))) μ
      exact
        ((measurable_const : Measurable (fun _ : ℝ => (1 : ℝ))).indicator
          (hmeas r)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall (fun r => ?_)
      refine ae_of_all μ (fun t => ?_)
      split_ifs <;> norm_num
    · exact integrable_const 1
    · refine ae_of_all μ (fun t => ?_)
      change
        Tendsto (fun r => if f t ≤ r then (1 : ℝ) else 0)
          (𝓝[Ici s] s) (𝓝 (if f t ≤ s then (1 : ℝ) else 0))
      by_cases ht : f t ≤ s
      · rw [if_pos ht]
        have hconst :
            Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[Ici s] s) (𝓝 (1 : ℝ)) :=
          tendsto_const_nhds
        apply hconst.congr'
        filter_upwards [self_mem_nhdsWithin] with r hr
        simp only [if_pos (ht.trans hr)]
      · rw [if_neg ht]
        have hconst :
            Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[Ici s] s) (𝓝 (0 : ℝ)) :=
          tendsto_const_nhds
        apply hconst.congr'
        have hlt : ∀ᶠ r in 𝓝[Ici s] s, r < f t :=
          nhdsWithin_le_nhds (Iio_mem_nhds (lt_of_not_ge ht))
        filter_upwards [hlt] with r hr
        simp only [if_neg (not_le.mpr hr)]
  simpa only [heq] using hc

private lemma quant_right (ν : ProbabilityMeasure Level) (s : ℝ) :
    ContinuousWithinAt (quant ν) (Ici s) s := by
  have hr :=
    sublevel_mass_right (volume.restrict unitTime) (cdf ν)
      (cdf_monotone_aux ν).measurable s
  have hfun :
      (fun r => (volume.restrict unitTime).real {t | cdf ν t ≤ r}) =
        quant ν := by
    funext r
    have hset :
        {t : ℝ | cdf ν t ≤ r} ∩ unitTime =
          {t : ℝ | t ∈ Ico (0 : ℝ) 1 ∧ cdf ν t ≤ r} := by
      ext t
      change
        (cdf ν t ≤ r ∧ t ∈ Ico (0 : ℝ) 1) ↔
          (t ∈ Ico (0 : ℝ) 1 ∧ cdf ν t ≤ r)
      exact and_comm
    change
      ((volume.restrict unitTime) {t : ℝ | cdf ν t ≤ r}).toReal =
        (volume {t : ℝ | t ∈ Ico (0 : ℝ) 1 ∧ cdf ν t ≤ r}).toReal
    rw [Measure.restrict_apply
      (measurableSet_le (cdf_monotone_aux ν).measurable measurable_const), hset]
  rw [hfun] at hr
  exact hr

theorem quant_isQuant (ν : ProbabilityMeasure Level) : IsQuant (quant ν) := by
  constructor
  · intro s hs r hr hsr
    exact quant_monotone ν hsr
  · intro s hs
    exact quant_right ν s
  · intro s hs
    exact quant_mem ν s

private lemma quant_integral_aux (ν : ProbabilityMeasure Level) :
    ∫ q in (0 : ℝ)..1, q * cdf ν q = 1 / 2 - sqInt (quant ν) / 2 := by
  have hα := (cdf_monotone_aux ν).measurable
  have hα0 : ∀ t, 0 ≤ cdf ν t := fun t => ENNReal.toReal_nonneg
  have hα1 : ∀ t, cdf ν t ≤ 1 := fun t => measureReal_le_one
  set lam := volume.restrict unitTime with hlam
  -- the integrand of the double integral
  set f : ℝ → ℝ → ℝ := fun t s => if cdf ν t ≤ s then t else 0 with hf
  have hfm : Measurable (Function.uncurry f) := by
    refine Measurable.ite (measurableSet_le (hα.comp measurable_fst) measurable_snd)
      measurable_fst measurable_const
  have hprod : lam.prod lam = (volume.prod volume).restrict (unitTime ×ˢ unitTime) :=
    Measure.prod_restrict _ _
  have hfi : Integrable (Function.uncurry f) (lam.prod lam) := by
    refine Integrable.of_bound hfm.aestronglyMeasurable 1 ?_
    rw [hprod]
    filter_upwards [ae_restrict_mem (unitTime_meas.prod unitTime_meas)] with z hz
    simp only [Function.uncurry, hf, Real.norm_eq_abs]
    split_ifs
    · rw [abs_of_nonneg hz.1.1]; exact hz.1.2.le
    · simp
  -- integration over `s`
  have h1 : ∀ t ∈ unitTime, ∫ s, f t s ∂lam = t * (1 - cdf ν t) := fun t _ => by
    have h2 : (fun s => f t s) = (Ici (cdf ν t)).indicator fun _ => t := by
      funext s
      by_cases h : cdf ν t ≤ s
      · rw [indicator_of_mem (mem_Ici.mpr h)]; simp only [hf, ite_eq_left h]
      · rw [indicator_of_notMem fun h' => h (mem_Ici.mp h')]; simp only [hf, ite_eq_right h]
    rw [h2, integral_indicator measurableSet_Ici, hlam, Measure.restrict_restrict measurableSet_Ici]
    have h3 : Ici (cdf ν t) ∩ unitTime = Ico (cdf ν t) 1 := by
      ext s
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (hα0 t).trans h.1, h.2⟩⟩
    rw [h3, setIntegral_const, Real.volume_real_Ico_of_le (hα1 t), smul_eq_mul, mul_comm]
  -- integration over `t`
  have h2 : ∀ s ∈ unitTime, ∫ t, f t s ∂lam = quant ν s ^ 2 / 2 := fun s _ => by
    set q := quant ν s with hq
    have hqm := quant_mem ν s
    have hfin : ∀ {S : Set ℝ}, S ⊆ Ico (0 : ℝ) 1 → volume S ≠ ⊤ := fun hS =>
      ((measure_mono hS).trans_lt measure_Ico_lt_top).ne
    -- the sublevel set is the interval up to `q`
    have hin : ∀ t ∈ unitTime, cdf ν t ≤ s → t ≤ q := fun t ht hts => by
      have hsub : Ico 0 t ⊆ {t : ℝ | t ∈ Ico (0 : ℝ) 1 ∧ cdf ν t ≤ s} := fun r hr =>
        ⟨⟨hr.1, hr.2.trans ht.2⟩, (cdf_monotone_aux ν hr.2.le).trans hts⟩
      have h3 := measureReal_mono (μ := volume) hsub (hfin fun _ h => h.1)
      rwa [Real.volume_real_Ico_of_le ht.1, sub_zero] at h3
    have hout : ∀ t ∈ unitTime, t < q → cdf ν t ≤ s := fun t ht htq => by
      by_contra hcon
      have hsub : {t : ℝ | t ∈ Ico (0 : ℝ) 1 ∧ cdf ν t ≤ s} ⊆ Ico 0 t := fun r hr => by
        refine ⟨hr.1.1, ?_⟩
        by_contra h3
        exact hcon ((cdf_monotone_aux ν (not_lt.mp h3)).trans hr.2)
      have h3 := measureReal_mono (μ := volume) hsub measure_Ico_lt_top.ne
      rw [Real.volume_real_Ico_of_le ht.1, sub_zero] at h3
      exact absurd (htq.trans_le h3) (lt_irrefl _)
    have h3 : ∫ t, f t s ∂lam = ∫ t, (Ico 0 q).indicator (fun t => t) t ∂lam := by
      refine integral_congr_ae ?_
      have hne : ∀ᵐ t ∂lam, t ≠ q :=
        ae_restrict_of_ae ((Set.countable_singleton q).ae_notMem volume)
      filter_upwards [hne, ae_restrict_mem unitTime_meas] with t htq ht
      by_cases h : cdf ν t ≤ s
      · rw [indicator_of_mem (show t ∈ Ico 0 q from
          ⟨ht.1, lt_of_le_of_ne (hin t ht h) htq⟩)]
        simp only [hf, ite_eq_left h]
      · rw [indicator_of_notMem fun h' => h (hout t ht h'.2)]
        simp only [hf, ite_eq_right h]
    have h4 : Ico 0 q ∩ unitTime = Ico 0 q :=
      inter_eq_left.mpr fun t ht => ⟨ht.1, ht.2.trans_le hqm.2⟩
    rw [h3, integral_indicator measurableSet_Ico, hlam,
      Measure.restrict_restrict measurableSet_Ico, h4, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hqm.1, integral_id]
    ring
  have h3 := integral_integral_swap hfi
  rw [setIntegral_congr_fun unitTime_meas h1, setIntegral_congr_fun unitTime_meas h2] at h3
  have hti : IntegrableOn (fun t : ℝ => t) unitTime := by
    refine Integrable.of_bound measurable_id.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem unitTime_meas] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2.le
  have htα : IntegrableOn (fun t : ℝ => t * cdf ν t) unitTime := by
    refine Integrable.of_bound (measurable_id.mul hα).aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem unitTime_meas] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht.1 (hα0 t))]
    exact mul_le_one₀ ht.2.le (hα0 t) (hα1 t)
  have h4 : ∫ t in unitTime, t * (1 - cdf ν t) =
      (∫ t in unitTime, t) - ∫ t in unitTime, t * cdf ν t := by
    rw [← integral_sub hti htα]
    exact integral_congr_ae (Eventually.of_forall fun t => by ring)
  have h5 : ∫ t in unitTime, t = (1 : ℝ) / 2 := by
    rw [unitTime, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      integral_id]
    norm_num
  have h6 : ∫ t in (0 : ℝ)..1, t * cdf ν t = ∫ t in unitTime, t * cdf ν t := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc]
    rfl
  have h7 : ∫ s in unitTime, quant ν s ^ 2 / 2 = sqInt (quant ν) / 2 := by
    rw [integral_div]; rfl
  rw [h4, h5, h7] at h3
  rw [h6]
  linarith

theorem quant_integral (ν : ProbabilityMeasure Level) :
    ∫ q in (0 : ℝ)..1, q * cdf ν q = 1 / 2 - sqInt (quant ν) / 2 := by
  exact quant_integral_aux ν

private lemma real_volume_Ico_zero {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Ico (0 : ℝ) r) = r := by
  change (volume (Ico (0 : ℝ) r)).toReal = r
  rw [Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hr]

private lemma real_volume_Icc_zero {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Icc (0 : ℝ) r) = r := by
  change (volume (Icc (0 : ℝ) r)).toReal = r
  rw [Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hr]

private lemma volume_ne_top_of_subset_unitTime {S : Set ℝ}
    (hS : S ⊆ unitTime) : volume S ≠ ⊤ := by
  have hle : volume S ≤ 1 := by
    calc
      volume S ≤ volume unitTime := measure_mono hS
      _ = 1 := by simp [unitTime]
  exact (lt_of_le_of_lt hle (by simp)).ne

private def quantLift {g : ℝ → ℝ} (hg : IsQuant g) (s : ℝ) : Level :=
  if h0 : 0 ≤ s then
    if h1 : s < 1 then
      ⟨g s, hg.mem s ⟨h0, h1⟩⟩
    else
      ⟨1, by norm_num⟩
  else
    ⟨0, by norm_num⟩

private lemma quantLift_coe {g : ℝ → ℝ} (hg : IsQuant g)
    {s : ℝ} (hs : s ∈ unitTime) :
    (quantLift hg s : ℝ) = g s := by
  have hs0 : 0 ≤ s := hs.1
  have hs1 : s < 1 := hs.2
  simp [quantLift, hs0, hs1]

private lemma quantLift_mono {g : ℝ → ℝ} (hg : IsQuant g) :
    Monotone (quantLift hg) := by
  intro x y hxy
  change (quantLift hg x : ℝ) ≤ (quantLift hg y : ℝ)
  by_cases hx0 : 0 ≤ x
  · have hy0 : 0 ≤ y := hx0.trans hxy
    by_cases hy1 : y < 1
    · have hx1 : x < 1 := hxy.trans_lt hy1
      simpa [quantLift, hx0, hy0, hx1, hy1] using
        hg.mono (show x ∈ unitTime from ⟨hx0, hx1⟩)
          (show y ∈ unitTime from ⟨hy0, hy1⟩) hxy
    · by_cases hx1 : x < 1
      · simpa [quantLift, hx0, hy0, hx1, hy1] using
          (hg.mem x (show x ∈ unitTime from ⟨hx0, hx1⟩)).2
      · simp [quantLift, hx0, hy0, hx1, hy1]
  · calc
      (quantLift hg x : ℝ) = 0 := by simp [quantLift, hx0]
      _ ≤ (quantLift hg y : ℝ) := (quantLift hg y).property.1

private lemma exists_quant_cdf {g : ℝ → ℝ} (hg : IsQuant g) :
    ∃ ν : ProbabilityMeasure Level,
      ∀ t : ℝ, cdf ν t = volume.real {r : ℝ | r ∈ unitTime ∧ g r ≤ t} := by
  let μ : Measure ℝ := volume.restrict unitTime
  let G : ℝ → Level := quantLift hg
  have hG : Measurable G := (quantLift_mono hg).measurable
  have hprob : IsProbabilityMeasure (μ.map G) := by
    constructor
    rw [Measure.map_apply_of_aemeasurable hG.aemeasurable MeasurableSet.univ]
    simpa using (measure_univ : μ univ = 1)
  refine ⟨⟨μ.map G, hprob⟩, ?_⟩
  intro t
  have hset : MeasurableSet {q : Level | (q : ℝ) ≤ t} :=
    measurableSet_le continuous_subtype_val.measurable measurable_const
  have heq :
      (G ⁻¹' {q : Level | (q : ℝ) ≤ t}) ∩ unitTime =
        {r : ℝ | r ∈ unitTime ∧ g r ≤ t} := by
    ext r
    constructor
    · rintro ⟨hr, hrU⟩
      refine ⟨hrU, ?_⟩
      change (G r : ℝ) ≤ t at hr
      have hval : (G r : ℝ) = g r := quantLift_coe hg hrU
      rwa [hval] at hr
    · rintro ⟨hrU, hr⟩
      refine ⟨?_, hrU⟩
      change (G r : ℝ) ≤ t
      rw [show (G r : ℝ) = g r from quantLift_coe hg hrU]
      exact hr
  change
    ((μ.map G) {q : Level | (q : ℝ) ≤ t}).toReal =
      (volume {r : ℝ | r ∈ unitTime ∧ g r ≤ t}).toReal
  rw [Measure.map_apply_of_aemeasurable hG.aemeasurable hset]
  change
    ((volume.restrict unitTime) (G ⁻¹' {q : Level | (q : ℝ) ≤ t})).toReal =
      (volume {r : ℝ | r ∈ unitTime ∧ g r ≤ t}).toReal
  rw [Measure.restrict_apply (hG hset), heq]

private lemma quant_exists_right_bound {g : ℝ → ℝ} (hg : IsQuant g)
    {s t : ℝ} (hs : s ∈ unitTime) (ht : g s < t) :
    ∃ r : ℝ, s < r ∧ r < 1 ∧ ∀ x ∈ Ico (0 : ℝ) r, g x ≤ t := by
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.continuousWithinAt_iff.mp (hg.right s hs) (t - g s) (sub_pos.mpr ht)
  let d : ℝ := min (δ / 2) ((1 - s) / 2)
  have hs1 : s < 1 := hs.2
  have hd0 : 0 < d := by
    dsimp [d]
    exact lt_min (by linarith) (by linarith)
  have hdδ : d < δ := by
    have hdle : d ≤ δ / 2 := min_le_left _ _
    linarith
  have hd1 : s + d < 1 := by
    have hdle : d ≤ (1 - s) / 2 := min_le_right _ _
    linarith
  refine ⟨s + d, by linarith, hd1, ?_⟩
  intro x hx
  have hxU : x ∈ unitTime := ⟨hx.1, hx.2.trans hd1⟩
  by_cases hxs : x ≤ s
  · exact (hg.mono hxU hs hxs).trans ht.le
  · have hsx : s ≤ x := (lt_of_not_ge hxs).le
    have hxmem : x ∈ Ici s := hsx
    have hdist : dist x s < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hsx)]
      have hxlt : x < s + d := hx.2
      linarith
    have hgr : dist (g x) (g s) < t - g s := by
      apply hclose <;> assumption
    rw [Real.dist_eq] at hgr
    have habs : g x - g s ≤ |g x - g s| := le_abs_self _
    linarith

private lemma quant_sublevel_mass_le {g : ℝ → ℝ} (hg : IsQuant g)
    {s t : ℝ} (hs : s ∈ unitTime) (ht : t < g s) :
    volume.real {r : ℝ | r ∈ unitTime ∧ g r ≤ t} ≤ s := by
  have hsub :
      {r : ℝ | r ∈ unitTime ∧ g r ≤ t} ⊆ Ico (0 : ℝ) s := by
    intro r hr
    refine ⟨hr.1.1, ?_⟩
    by_contra hnot
    have hsr : s ≤ r := le_of_not_gt hnot
    have hmono : g s ≤ g r := hg.mono hs hr.1 hsr
    linarith [hr.2]
  calc
    volume.real {r : ℝ | r ∈ unitTime ∧ g r ≤ t}
        ≤ volume.real (Ico (0 : ℝ) s) :=
      measureReal_mono hsub (by simp)
    _ = s := real_volume_Ico_zero hs.1

private lemma quant_sublevel_mass_gt {g : ℝ → ℝ} (hg : IsQuant g)
    {s t : ℝ} (hs : s ∈ unitTime) (ht : g s < t) :
    s < volume.real {r : ℝ | r ∈ unitTime ∧ g r ≤ t} := by
  obtain ⟨r, hsr, hr1, hgr⟩ := quant_exists_right_bound hg hs ht
  have hr0 : 0 ≤ r := hs.1.trans hsr.le
  have hsub :
      Ico (0 : ℝ) r ⊆ {x : ℝ | x ∈ unitTime ∧ g x ≤ t} := by
    intro x hx
    exact ⟨⟨hx.1, hx.2.trans hr1⟩, hgr x hx⟩
  have hfin : volume {x : ℝ | x ∈ unitTime ∧ g x ≤ t} ≠ ⊤ :=
    volume_ne_top_of_subset_unitTime (fun _ hx => hx.1)
  have hmass : r ≤ volume.real {x : ℝ | x ∈ unitTime ∧ g x ≤ t} := by
    calc
      r = volume.real (Ico (0 : ℝ) r) := (real_volume_Ico_zero hr0).symm
      _ ≤ volume.real {x : ℝ | x ∈ unitTime ∧ g x ≤ t} :=
        measureReal_mono hsub hfin
  exact hsr.trans_le hmass

private lemma exists_quant_aux {g : ℝ → ℝ} (hg : IsQuant g) :
    ∃ ν : ProbabilityMeasure Level, ∀ s ∈ unitTime, quant ν s = g s := by
  obtain ⟨ν, hν⟩ := exists_quant_cdf hg
  refine ⟨ν, ?_⟩
  intro s hs
  have hgs : g s ∈ Icc (0 : ℝ) 1 := hg.mem s hs
  have hlow :
      Ico (0 : ℝ) (g s) ⊆
        {t : ℝ | t ∈ Ico (0 : ℝ) 1 ∧ cdf ν t ≤ s} := by
    intro t ht
    refine ⟨⟨ht.1, ht.2.trans_le hgs.2⟩, ?_⟩
    rw [hν t]
    exact quant_sublevel_mass_le hg hs ht.2
  have hupp :
      {t : ℝ | t ∈ Ico (0 : ℝ) 1 ∧ cdf ν t ≤ s} ⊆
        Icc (0 : ℝ) (g s) := by
    intro t ht
    refine ⟨ht.1.1, ?_⟩
    by_contra hnot
    have hgt : g s < t := lt_of_not_ge hnot
    have hmass : s < cdf ν t := by
      rw [hν t]
      exact quant_sublevel_mass_gt hg hs hgt
    exact (not_lt_of_ge ht.2) hmass
  apply le_antisymm
  · calc
      quant ν s ≤ volume.real (Icc (0 : ℝ) (g s)) :=
        measureReal_mono hupp (by simp)
      _ = g s := real_volume_Icc_zero hgs.1
  · calc
      g s = volume.real (Ico (0 : ℝ) (g s)) :=
        (real_volume_Ico_zero hgs.1).symm
      _ ≤ quant ν s :=
        measureReal_mono hlow
          (lt_of_le_of_lt (quant_volume_le_one ν s) (by simp)).ne

theorem exists_quant {g : ℝ → ℝ} (hg : IsQuant g) :
    ∃ ν : ProbabilityMeasure Level, ∀ s ∈ unitTime, quant ν s = g s := by
  exact exists_quant_aux hg

end SpinGlass.Gap
