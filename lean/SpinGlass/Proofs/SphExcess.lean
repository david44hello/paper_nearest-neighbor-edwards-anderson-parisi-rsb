-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.SphDefs

/-! The function `x ↦ ∫ (q - x)₊` of a finite measure on an interval. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Sph

private lemma pos_part_bound {Q t x : ℝ} (ht : t ∈ Set.Icc 0 Q) : |max (t - x) 0| ≤ Q + |x| := by
  rw [abs_of_nonneg (le_max_right _ _)]
  have := neg_abs_le x
  exact max_le (by linarith [ht.2]) (by linarith [ht.1, ht.2, abs_nonneg x])

private lemma measurable_pos_part (x : ℝ) : Measurable fun t : ℝ => max (t - x) 0 :=
  (measurable_id.sub_const x).max measurable_const

private lemma integrable_pos_part {ν : Measure ℝ} [IsFiniteMeasure ν] {Q : ℝ}
    (h : ∀ᵐ t ∂ν, t ∈ Set.Icc 0 Q) (x : ℝ) : Integrable (fun t => max (t - x) 0) ν :=
  Integrable.of_bound (measurable_pos_part x).aestronglyMeasurable (Q + |x|)
    (h.mono fun _ ht => by simpa only [Real.norm_eq_abs] using pos_part_bound ht)

private lemma ae_id_integrable {ν : Measure ℝ} [IsFiniteMeasure ν] {Q : ℝ}
    (h : ∀ᵐ t ∂ν, t ∈ Set.Icc 0 Q) : Integrable (fun t : ℝ => t) ν :=
  Integrable.of_bound measurable_id.aestronglyMeasurable Q (h.mono fun t ht => by
    rw [Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2)

/-- The mass above `x` is a limit of difference quotients. -/
private lemma tail_limit {ν : Measure ℝ} [IsFiniteMeasure ν] {Q : ℝ}
    (h : ∀ᵐ t ∂ν, t ∈ Set.Icc 0 Q) (x : ℝ) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (∫ t, max (t - x) 0 ∂ν -
      ∫ t, max (t - (x + 1 / ((n : ℝ) + 1))) 0 ∂ν)) atTop (𝓝 (ν.real (Set.Ioi x))) := by
  have hf (n : ℕ) : ((n : ℝ) + 1) * (∫ t, max (t - x) 0 ∂ν -
      ∫ t, max (t - (x + 1 / ((n : ℝ) + 1))) 0 ∂ν) =
      ∫ t, ((n : ℝ) + 1) * (max (t - x) 0 - max (t - (x + 1 / ((n : ℝ) + 1))) 0) ∂ν := by
    rw [integral_const_mul, integral_sub (integrable_pos_part h _) (integrable_pos_part h _)]
  have hi : ν.real (Set.Ioi x) = ∫ t, (Set.Ioi x).indicator (fun _ => (1 : ℝ)) t ∂ν := by
    rw [integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_one]
  simp only [hf]
  rw [hi]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun n => ?_)
    (integrable_const _) (fun n => ?_) ?_
  · exact (((measurable_pos_part x).sub (measurable_pos_part _)).const_mul _).aestronglyMeasurable
  · refine Eventually.of_forall fun t => ?_
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : 0 ≤ max (t - x) 0 - max (t - (x + 1 / ((n : ℝ) + 1))) 0 := by
      have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      exact sub_nonneg.mpr (max_le_max_right 0 (by linarith))
    have h2 : max (t - x) 0 - max (t - (x + 1 / ((n : ℝ) + 1))) 0 ≤ 1 / ((n : ℝ) + 1) := by
      have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      rw [sub_le_iff_le_add]
      refine max_le ?_ (by positivity)
      have := le_max_left (t - (x + 1 / ((n : ℝ) + 1))) 0
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hn.le h1)]
    calc _ ≤ ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) := mul_le_mul_of_nonneg_left h2 hn.le
      _ = 1 := by field_simp
  · refine Eventually.of_forall fun t => ?_
    by_cases ht : t ≤ x
    · have h0 : (Set.Ioi x).indicator (fun _ => (1 : ℝ)) t = 0 :=
        Set.indicator_of_notMem (by simpa using ht) _
      rw [h0]
      refine tendsto_const_nhds.congr fun n => ?_
      have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      rw [max_eq_right (by linarith), max_eq_right (by linarith), sub_zero, mul_zero]
    · have ht' : x < t := not_le.mp ht
      have h1 : (Set.Ioi x).indicator (fun _ => (1 : ℝ)) t = 1 :=
        Set.indicator_of_mem ht' _
      rw [h1]
      refine tendsto_const_nhds.congr' ?_
      have he := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (gt_mem_nhds (sub_pos.mpr ht'))
      filter_upwards [he] with n hn
      have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      field_simp
      ring

/-- It determines the measure. -/
theorem eq_of_excess {ν₁ ν₂ : Measure ℝ} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] {Q : ℝ}
    (h₁ : ∀ᵐ t ∂ν₁, t ∈ Set.Icc 0 Q) (h₂ : ∀ᵐ t ∂ν₂, t ∈ Set.Icc 0 Q)
    (h : ν₁ Set.univ = ν₂ Set.univ)
    (he : ∀ x ∈ Set.Ico 0 Q, ∫ t, max (t - x) 0 ∂ν₁ = ∫ t, max (t - x) 0 ∂ν₂) : ν₁ = ν₂ := by
  have hu : ν₁.real Set.univ = ν₂.real Set.univ := congrArg ENNReal.toReal h
  have high {ν : Measure ℝ} (hν : ∀ᵐ t ∂ν, t ∈ Set.Icc 0 Q) {x : ℝ} (hx : Q ≤ x) :
      ∫ t, max (t - x) 0 ∂ν = 0 :=
    integral_eq_zero_of_ae (hν.mono fun t ht => max_eq_right (by linarith [ht.2]))
  have low {ν : Measure ℝ} [IsFiniteMeasure ν] (hν : ∀ᵐ t ∂ν, t ∈ Set.Icc 0 Q) {x : ℝ}
      (hx : x ≤ 0) : ∫ t, max (t - x) 0 ∂ν = ∫ t, max (t - 0) 0 ∂ν - x * ν.real Set.univ := by
    have e1 : ∫ t, max (t - x) 0 ∂ν = ∫ t, (t - x) ∂ν :=
      integral_congr_ae (hν.mono fun t ht => max_eq_left (by linarith [ht.1]))
    have e2 : ∫ t, max (t - 0) 0 ∂ν = ∫ t, t ∂ν :=
      integral_congr_ae (hν.mono fun t ht => by
        simp only [sub_zero]; exact max_eq_left ht.1)
    rw [e1, e2, integral_sub (ae_id_integrable hν) (integrable_const _), integral_const,
      smul_eq_mul, mul_comm x]
  have h0 : ∫ t, max (t - 0) 0 ∂ν₁ = ∫ t, max (t - 0) 0 ∂ν₂ := by
    by_cases hQ : 0 < Q
    · exact he 0 ⟨le_rfl, hQ⟩
    · rw [high h₁ (not_lt.mp hQ), high h₂ (not_lt.mp hQ)]
  have hall (x : ℝ) : ∫ t, max (t - x) 0 ∂ν₁ = ∫ t, max (t - x) 0 ∂ν₂ := by
    rcases le_total x 0 with hx | hx
    · rw [low h₁ hx, low h₂ hx, h0, hu]
    · by_cases hQ : x < Q
      · exact he x ⟨hx, hQ⟩
      · rw [high h₁ (not_lt.mp hQ), high h₂ (not_lt.mp hQ)]
  have htail (x : ℝ) : ν₁.real (Set.Ioi x) = ν₂.real (Set.Ioi x) := by
    refine tendsto_nhds_unique (tail_limit h₁ x) ?_
    simp only [hall]
    exact tail_limit h₂ x
  refine Measure.ext_of_Iic _ _ fun x => ?_
  have hc (ν : Measure ℝ) [IsFiniteMeasure ν] :
      ν.real (Set.Iic x) = ν.real Set.univ - ν.real (Set.Ioi x) := by
    rw [← Set.compl_Iic, measureReal_compl measurableSet_Iic]; ring
  have := (hc ν₁).trans ((by rw [hu, htail x] : _ = _).trans (hc ν₂).symm)
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp this

variable {μ : ProbabilityMeasure Level} {Q : ℝ}

private lemma measurable_level (x : ℝ) : Measurable fun q : Level => max ((q : ℝ) - x) 0 :=
  (measurable_pos_part x).comp measurable_subtype_coe

private lemma integrable_level (μ : ProbabilityMeasure Level) (x : ℝ) :
    Integrable (fun q : Level => max ((q : ℝ) - x) 0) (μ : Measure Level) :=
  Integrable.of_bound (measurable_level x).aestronglyMeasurable (1 + |x|)
    (Eventually.of_forall fun q => by simpa only [Real.norm_eq_abs] using pos_part_bound q.2)

theorem excess_continuous (μ : ProbabilityMeasure Level) : Continuous (excess μ) := by
  have h : LipschitzWith 1 (excess μ) := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    unfold excess
    rw [← integral_sub (integrable_level μ x) (integrable_level μ y), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := |x - y|)
      (Eventually.of_forall fun q => ?_)).trans_eq (by simp)
    rw [Real.norm_eq_abs]
    refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
    rw [abs_sub_comm x y]
    congr 1
    ring
  exact h.continuous

theorem excess_convex (μ : ProbabilityMeasure Level) : ConvexOn ℝ Set.univ (excess μ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  unfold excess
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_level μ x).const_mul a) ((integrable_level μ y).const_mul b)]
  refine integral_mono (integrable_level μ _)
    (((integrable_level μ x).const_mul a).add ((integrable_level μ y).const_mul b)) fun q => ?_
  have h1 := mul_le_mul_of_nonneg_left (le_max_left ((q : ℝ) - x) 0) ha
  have h2 := mul_le_mul_of_nonneg_left (le_max_left ((q : ℝ) - y) 0) hb
  have h3 := mul_nonneg ha (le_max_right ((q : ℝ) - x) 0)
  have h4 := mul_nonneg hb (le_max_right ((q : ℝ) - y) 0)
  have h5 : (q : ℝ) = a * q + b * q := by rw [← add_mul, hab, one_mul]
  exact max_le (by simp only; linarith) (by simp only; linarith)

theorem excess_top (hQ : ∀ᵐ q : Level ∂(μ : Measure Level), (q : ℝ) ≤ Q) : excess μ Q = 0 :=
  integral_eq_zero_of_ae (hQ.mono fun _ hq => max_eq_right (sub_nonpos.mpr hq))

/-- `(q - r)₊` as an integral over the levels between. -/
private lemma pos_part_eq {q r Q : ℝ} (hq : q ≤ Q) (hr : r ≤ Q) :
    max (q - r) 0 = ∫ s in r..Q, (Set.Iio q).indicator (fun _ => (1 : ℝ)) s := by
  rw [intervalIntegral.integral_of_le hr, integral_indicator_const _ measurableSet_Iio,
    smul_eq_mul, mul_one, measureReal_restrict_apply measurableSet_Iio, Measure.real]
  rcases le_total q r with h | h
  · have : Set.Iio q ∩ Set.Ioc r Q = ∅ := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_empty_iff_false]
      constructor
      · rintro ⟨h1, h2, _⟩; linarith
      · exact False.elim
    rw [this, measure_empty, ENNReal.toReal_zero, max_eq_right (by linarith)]
  · have : Set.Iio q ∩ Set.Ioc r Q = Set.Ioo r q := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
    rw [this, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith), max_eq_left (by linarith)]

theorem integral_excess (h0 : 0 ≤ Q) (hQ : ∀ᵐ q : Level ∂(μ : Measure Level), (q : ℝ) ≤ Q) :
    ∫ x in (0 : ℝ)..Q, excess μ x = 1 / 2 * ∫ q, (q : ℝ) ^ 2 ∂(μ : Measure Level) := by
  have hint : Integrable (Function.uncurry fun (x : ℝ) (q : Level) => max ((q : ℝ) - x) 0)
      ((volume.restrict (Set.Ioc 0 Q)).prod (μ : Measure Level)) := by
    have hm : Measurable (Function.uncurry fun (x : ℝ) (q : Level) => max ((q : ℝ) - x) 0) :=
      ((measurable_subtype_coe.comp measurable_snd).sub measurable_fst).max measurable_const
    refine Integrable.of_bound hm.aestronglyMeasurable (1 + Q) ?_
    have h1 : ∀ᵐ x ∂volume.restrict (Set.Ioc 0 Q), x ∈ Set.Ioc 0 Q :=
      ae_restrict_mem measurableSet_Ioc
    have h2 := Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Set.Ioc 0 Q))
      (ν := (μ : Measure Level)) |>.ae h1
    filter_upwards [h2] with z hz
    have := pos_part_bound (x := z.1) z.2.2
    rw [abs_of_nonneg hz.1.le] at this
    simpa only [Real.norm_eq_abs, Function.uncurry] using this.trans (by linarith [hz.2])
  rw [intervalIntegral.integral_of_le h0]
  unfold excess
  rw [integral_integral_swap hint, ← integral_const_mul]
  refine integral_congr_ae (hQ.mono fun q hq => ?_)
  have hq0 : (0 : ℝ) ≤ q := q.2.1
  simp only
  have hcont : Continuous fun x : ℝ => max ((q : ℝ) - x) 0 := by fun_prop
  rw [← intervalIntegral.integral_of_le h0,
    ← intervalIntegral.integral_add_adjacent_intervals (b := (q : ℝ))
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have e1 : ∫ x in (0 : ℝ)..q, max ((q : ℝ) - x) 0 = ∫ x in (0 : ℝ)..q, ((q : ℝ) - x) :=
    intervalIntegral.integral_congr fun x hx => by
      rw [Set.uIcc_of_le hq0] at hx
      exact max_eq_left (by linarith [hx.2])
  have e2 : ∫ x in (q : ℝ)..Q, max ((q : ℝ) - x) 0 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun x hx => by
      rw [Set.uIcc_of_le hq] at hx
      exact max_eq_right (by linarith [hx.1])]
    simp
  rw [e1, e2, add_zero, intervalIntegral.integral_sub (by simp) (by simp)]
  simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul, sub_zero]
  ring

/-- In terms of the distribution function. -/
theorem excess_eq (hQ : ∀ᵐ q : Level ∂(μ : Measure Level), (q : ℝ) ≤ Q) {r : ℝ} (hr : r ≤ Q) :
    excess μ r = (Q - r) - ∫ s in r..Q, cdf μ s := by
  have hmono : Monotone (cdf μ) := fun _ _ h => measureReal_mono fun _ hq => le_trans hq h
  have hint : Integrable (Function.uncurry fun (s : ℝ) (q : Level) =>
      (Set.Iio (q : ℝ)).indicator (fun _ => (1 : ℝ)) s)
      ((volume.restrict (Set.Ioc r Q)).prod (μ : Measure Level)) := by
    have hs : MeasurableSet {z : ℝ × Level | z.1 < z.2} :=
      measurableSet_lt measurable_fst (measurable_subtype_coe.comp measurable_snd)
    have he : (Function.uncurry fun (s : ℝ) (q : Level) =>
        (Set.Iio (q : ℝ)).indicator (fun _ => (1 : ℝ)) s) =
        {z : ℝ × Level | z.1 < z.2}.indicator fun _ => (1 : ℝ) := by
      ext z; simp only [Function.uncurry, Set.indicator, Set.mem_Iio, Set.mem_ofPred_eq]
    rw [he]
    exact (integrable_const (1 : ℝ)).indicator hs
  have h1 : excess μ r = ∫ q : Level, (∫ s : ℝ in Set.Ioc r Q,
      (Set.Iio (q : ℝ)).indicator (fun _ => (1 : ℝ)) s) ∂(μ : Measure Level) :=
    integral_congr_ae (hQ.mono fun q hq =>
      (pos_part_eq hq hr).trans (intervalIntegral.integral_of_le hr))
  have h2 (s : ℝ) : ∫ q : Level, (Set.Iio (q : ℝ)).indicator (fun _ => (1 : ℝ)) s
      ∂(μ : Measure Level) = 1 - cdf μ s := by
    have he : (fun q : Level => (Set.Iio (q : ℝ)).indicator (fun _ => (1 : ℝ)) s) =
        ({q : Level | (q : ℝ) ≤ s}ᶜ).indicator fun _ => (1 : ℝ) := by
      ext q
      simp only [Set.indicator, Set.mem_Iio, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    have hm : MeasurableSet {q : Level | (q : ℝ) ≤ s} :=
      measurableSet_le measurable_subtype_coe measurable_const
    rw [he, integral_indicator_const _ hm.compl, smul_eq_mul, mul_one,
      probReal_compl_eq_one_sub hm]
    rfl
  rw [h1, ← integral_integral_swap hint]
  simp only [h2]
  rw [← intervalIntegral.integral_of_le hr,
    intervalIntegral.integral_sub (by simp) hmono.intervalIntegrable]
  simp

end SpinGlass.Sph
