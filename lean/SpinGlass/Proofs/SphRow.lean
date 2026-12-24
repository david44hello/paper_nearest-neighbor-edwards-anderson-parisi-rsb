-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.SphLower
public import SpinGlass.Proofs.SphExcess

/-! The conditional law of a new absolute overlap. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Sph

variable {Q : ℝ} {L : Measure Matrices} {μ : ProbabilityMeasure Level}

private lemma measurable_absEntry (i j : ℕ) : Measurable fun R : Matrices => |R i j| :=
  measurable_abs.comp ((measurable_pi_apply j).comp (measurable_pi_apply i))

private lemma int_mul [IsProbabilityMeasure L] {F G : Matrices → ℝ} (hF : boundedBorel F)
    (hG : Measurable G) {C : ℝ} (hb : ∀ᵐ R ∂L, |G R| ≤ C) : Integrable (fun R => F R * G R) L := by
  obtain ⟨B, hB⟩ := hF.2
  refine Integrable.of_bound (hF.1.mul hG).aestronglyMeasurable (B * C) (hb.mono fun R hR => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hB R) hR (abs_nonneg _) ((abs_nonneg _).trans (hB R))

private lemma split_sum [IsProbabilityMeasure L] {F : Matrices → ℝ} (hF : boundedBorel F) (c : ℝ)
    (s : Finset ℕ) (G : ℕ → Matrices → ℝ) (hG : ∀ k, Integrable (fun R => F R * G k R) L) :
    ∫ R, F R * (c + ∑ k ∈ s, G k R) ∂L = (∫ R, F R ∂L) * c + ∑ k ∈ s, ∫ R, F R * G k R ∂L := by
  obtain ⟨B, hB⟩ := hF.2
  have iF : Integrable F L := Integrable.of_bound hF.1.aestronglyMeasurable B (Eventually.of_forall hB)
  rw [← integral_mul_const, ← integral_finsetSum _ fun l _ => hG l,
    ← integral_add (iF.mul_const _) (integrable_finsetSum _ fun l _ => hG l)]
  exact integral_congr_ae (Eventually.of_forall fun R => by simp only [mul_add, Finset.mul_sum])

private lemma pos_meas (k : ℕ) (x : ℝ) : Measurable fun R : Matrices => max (|R 0 k| - x) 0 :=
  ((measurable_absEntry 0 k).sub_const x).max measurable_const

private lemma pos_int [IsProbabilityMeasure L] (hL : Overlaps Q L) {F : Matrices → ℝ}
    (hF : boundedBorel F) (k : ℕ) (x : ℝ) :
    Integrable (fun R => F R * max (|R 0 k| - x) 0) L := by
  refine int_mul hF (pos_meas k x) (C := Q + |x|) (hL.bound.mono fun R hR => ?_)
  rw [abs_of_nonneg (le_max_right _ _)]
  have h1 := hR 0 k
  have h2 := neg_abs_le x
  exact max_le (by linarith) (by linarith [abs_nonneg (R 0 k), abs_nonneg x])

/-- The mean of the part above `x` is continuous in `x`. -/
private lemma pos_cont [IsProbabilityMeasure L] (hL : Overlaps Q L) {F : Matrices → ℝ}
    (hF : boundedBorel F) (k : ℕ) :
    Continuous fun x : ℝ => ∫ R, F R * max (|R 0 k| - x) 0 ∂L := by
  obtain ⟨B, hB⟩ := hF.2
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  refine (LipschitzWith.of_dist_le_mul (K := B.toNNReal) fun x y => ?_).continuous
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal B hB0,
    ← integral_sub (pos_int hL hF k x) (pos_int hL hF k y), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := B * |x - y|)
    (Eventually.of_forall fun R => ?_)).trans_eq (by simp)
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
  refine mul_le_mul (hB R) ((abs_max_sub_max_le_abs _ _ _).trans_eq ?_) (abs_nonneg _) hB0
  rw [sub_sub_sub_cancel_left, abs_sub_comm]

private lemma inner_eq {s : ℝ} (h0 : 0 ≤ s) (hs : s ≤ Q) :
    ∫ x in (0 : ℝ)..Q, max (s - x) 0 = 1 / 2 * s ^ 2 := by
  have hcont : Continuous fun x : ℝ => max (s - x) 0 := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := s)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have e1 : ∫ x in (0 : ℝ)..s, max (s - x) 0 = ∫ x in (0 : ℝ)..s, (s - x) :=
    intervalIntegral.integral_congr fun x hx => by
      rw [Set.uIcc_of_le h0] at hx
      exact max_eq_left (by linarith [hx.2])
  have e2 : ∫ x in s..Q, max (s - x) 0 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun x hx => by
      rw [Set.uIcc_of_le hs] at hx
      exact max_eq_right (by linarith [hx.1])]
    simp
  rw [e1, e2, add_zero, intervalIntegral.integral_sub (by simp) (by simp)]
  simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul, sub_zero]
  ring

/-- Integration over the level gives half the second moment. -/
private lemma pos_integral [IsProbabilityMeasure L] (hQ : 0 ≤ Q) (hL : Overlaps Q L)
    {F : Matrices → ℝ} (hF : boundedBorel F) (k : ℕ) :
    ∫ x in (0 : ℝ)..Q, ∫ R, F R * max (|R 0 k| - x) 0 ∂L = 1 / 2 * ∫ R, F R * R 0 k ^ 2 ∂L := by
  obtain ⟨B, hB⟩ := hF.2
  have hint : Integrable (Function.uncurry fun (x : ℝ) (R : Matrices) => F R * max (|R 0 k| - x) 0)
      ((volume.restrict (Set.Ioc 0 Q)).prod L) := by
    have hm : Measurable (Function.uncurry fun (x : ℝ) (R : Matrices) =>
        F R * max (|R 0 k| - x) 0) :=
      (hF.1.comp measurable_snd).mul
        ((((measurable_absEntry 0 k).comp measurable_snd).sub measurable_fst).max measurable_const)
    refine Integrable.of_bound hm.aestronglyMeasurable (B * Q) ?_
    have h1 : ∀ᵐ x ∂volume.restrict (Set.Ioc 0 Q), x ∈ Set.Ioc 0 Q :=
      ae_restrict_mem measurableSet_Ioc
    have h2 := Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Set.Ioc 0 Q))
      (ν := L) |>.ae h1
    have h3 := Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Set.Ioc 0 Q))
      (ν := L) |>.ae hL.bound
    filter_upwards [h2, h3] with z hz hb
    simp only [Function.uncurry]
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul (hB _) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hB z.2))
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [hz.1, hb 0 k]) hQ
  rw [intervalIntegral.integral_of_le hQ, integral_integral_swap hint, ← integral_const_mul]
  refine integral_congr_ae (hL.bound.mono fun R hR => ?_)
  simp only []
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hQ, inner_eq (abs_nonneg _) (hR 0 k),
    sq_abs]
  ring

/-- With the identity for the second moment both halves are equal at every level. -/
theorem level_eq (hQ : 0 < Q) (hμ : ∀ᵐ q : Level ∂(μ : Measure Level), (q : ℝ) ≤ Q)
    (hL : Overlaps Q L) (hR : RowIdentities L (excess μ))
    (h2 : ∀ n : ℕ, 1 ≤ n → ∀ F : Matrices → ℝ, Old n F →
      (n : ℝ) * ∫ R, F R * R 0 n ^ 2 ∂L =
        ∫ R, F R * (∫ q, (q : ℝ) ^ 2 ∂(μ : Measure Level) + ∑ k ∈ Finset.Ico 1 n, R 0 k ^ 2) ∂L)
    {n : ℕ} (hn : 1 ≤ n) {F : Matrices → ℝ} (hF : Old n F) (h0 : ∀ R, 0 ≤ F R) {x : ℝ}
    (hx : x ∈ Set.Ico 0 Q) :
    (n : ℝ) * ∫ R, F R * max (|R 0 n| - x) 0 ∂L =
      ∫ R, F R * (excess μ x + ∑ k ∈ Finset.Ico 1 n, max (|R 0 k| - x) 0) ∂L := by
  have hprob := hL.prob
  have hsplit (y : ℝ) := split_sum (L := L) hF.1 (excess μ y) (Finset.Ico 1 n)
    (fun k R => max (|R 0 k| - y) 0) fun k => pos_int hL hF.1 k y
  let D (y : ℝ) : ℝ := (n : ℝ) * ∫ R, F R * max (|R 0 n| - y) 0 ∂L -
    ((∫ R, F R ∂L) * excess μ y + ∑ k ∈ Finset.Ico 1 n, ∫ R, F R * max (|R 0 k| - y) 0 ∂L)
  have c1 : Continuous fun y : ℝ => (n : ℝ) * ∫ R, F R * max (|R 0 n| - y) 0 ∂L :=
    continuous_const.mul (pos_cont hL hF.1 n)
  have c2 : Continuous fun y : ℝ => (∫ R, F R ∂L) * excess μ y :=
    continuous_const.mul (excess_continuous μ)
  have c3 : Continuous fun y : ℝ => ∑ k ∈ Finset.Ico 1 n, ∫ R, F R * max (|R 0 k| - y) 0 ∂L :=
    continuous_finsetSum _ fun k _ => pos_cont hL hF.1 k
  have c4 : Continuous fun y : ℝ => (∫ R, F R ∂L) * excess μ y +
      ∑ k ∈ Finset.Ico 1 n, ∫ R, F R * max (|R 0 k| - y) 0 ∂L := c2.add c3
  have hDc : Continuous D := c1.sub c4
  have hD0 : ∀ y ∈ Set.Ioc 0 Q, 0 ≤ D y := by
    intro y hy
    rcases hy.2.eq_or_lt with h | h
    · have hz (k : ℕ) : ∫ R, F R * max (|R 0 k| - y) 0 ∂L = 0 :=
        integral_eq_zero_of_ae (hL.bound.mono fun R hb => by
          have := hb 0 k
          simp [max_eq_right (by linarith : |R 0 k| - y ≤ 0)])
      simp only [D, hz]
      rw [h, excess_top hμ]
      simp
    · have := level_le hQ hL (excess_continuous μ)
        ((excess_convex μ).subset (Set.subset_univ _) (convex_Icc 0 Q)) (excess_top hμ) hR hn hF h0
        ⟨hy.1.le, h⟩
      rw [hsplit] at this
      exact sub_nonneg.mpr this
  have hsq (k : ℕ) : Integrable (fun R => F R * R 0 k ^ 2) L :=
    int_mul hF.1 (((measurable_pi_apply k).comp (measurable_pi_apply 0)).pow_const 2) (C := Q ^ 2)
      (hL.bound.mono fun R hb => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb 0 k) 2)
  have hint : ∫ y in (0 : ℝ)..Q, D y = 0 := by
    have h3 := h2 n hn F hF
    rw [split_sum (L := L) hF.1 _ (Finset.Ico 1 n) (fun k R => R 0 k ^ 2) hsq] at h3
    simp only [D]
    rw [intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c4.intervalIntegrable _ _),
      intervalIntegral.integral_add (c2.intervalIntegrable _ _) (c3.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum fun k _ => (pos_cont hL hF.1 k).intervalIntegrable _ _,
      integral_excess hQ.le hμ, pos_integral hQ.le hL hF.1,
      Finset.sum_congr rfl fun k _ => pos_integral hQ.le hL hF.1 k, ← Finset.mul_sum]
    linarith
  have hge : 0 ≤ D x := by
    have := level_le hQ hL (excess_continuous μ)
      ((excess_convex μ).subset (Set.subset_univ _) (convex_Icc 0 Q)) (excess_top hμ) hR hn hF h0 hx
    rw [hsplit] at this
    exact sub_nonneg.mpr this
  have hzero : D x = 0 := by
    by_contra hne
    have := intervalIntegral.integral_pos hQ hDc.continuousOn hD0
      ⟨x, ⟨hx.1, hx.2.le⟩, lt_of_le_of_ne hge (Ne.symm hne)⟩
    exact this.ne' hint
  rw [hsplit]
  exact sub_eq_zero.mp hzero

/-- The law for nonnegative multipliers. -/
private lemma row_law_nonneg (hQ : 0 < Q) (hμ : ∀ᵐ q : Level ∂(μ : Measure Level), (q : ℝ) ≤ Q)
    (hL : Overlaps Q L) (hR : RowIdentities L (excess μ))
    (h2 : ∀ n : ℕ, 1 ≤ n → ∀ F : Matrices → ℝ, Old n F →
      (n : ℝ) * ∫ R, F R * R 0 n ^ 2 ∂L =
        ∫ R, F R * (∫ q, (q : ℝ) ^ 2 ∂(μ : Measure Level) + ∑ k ∈ Finset.Ico 1 n, R 0 k ^ 2) ∂L)
    {n : ℕ} (hn : 1 ≤ n) {F : Matrices → ℝ} (hF : Old n F) (h0 : ∀ R, 0 ≤ F R) {ψ : ℝ → ℝ}
    (hψ : boundedBorel ψ) :
    (n : ℝ) * ∫ R, F R * ψ |R 0 n| ∂L =
      (∫ R, F R ∂L) * ∫ q, ψ q ∂(μ : Measure Level) +
        ∑ k ∈ Finset.Ico 1 n, ∫ R, F R * ψ |R 0 k| ∂L := by
  have hprob := hL.prob
  obtain ⟨B, hB⟩ := hF.1.2
  have iF : Integrable F L := Integrable.of_bound hF.1.1.aestronglyMeasurable B (Eventually.of_forall hB)
  have hd : Measurable fun R => ENNReal.ofReal (F R) := hF.1.1.ennreal_ofReal
  let κ : Measure Matrices := L.withDensity fun R => ENNReal.ofReal (F R)
  have hκ : IsFiniteMeasure κ := isFiniteMeasure_withDensity_ofReal iF.2
  let ρ (k : ℕ) : Measure ℝ := κ.map fun R => |R 0 k|
  have hρf (k : ℕ) : IsFiniteMeasure (ρ k) := Measure.isFiniteMeasure_map _ _
  have hρ (k : ℕ) {φ : ℝ → ℝ} (hφ : Measurable φ) : ∫ t, φ t ∂ρ k = ∫ R, F R * φ |R 0 k| ∂L := by
    rw [integral_map (measurable_absEntry 0 k).aemeasurable hφ.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hd (Eventually.of_forall fun R => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (Eventually.of_forall fun R => by
      simp only [ENNReal.toReal_ofReal (h0 R), smul_eq_mul])
  have hρI (k : ℕ) : ∀ᵐ t ∂ρ k, t ∈ Set.Icc 0 Q := by
    refine (ae_map_iff (measurable_absEntry 0 k).aemeasurable measurableSet_Icc).mpr ?_
    exact (withDensity_absolutelyContinuous L _).ae_le
      (hL.bound.mono fun R hb => ⟨abs_nonneg _, hb 0 k⟩)
  let lam : Measure ℝ := (μ : Measure Level).map fun q : Level => (q : ℝ)
  have hlamf : IsFiniteMeasure lam := Measure.isFiniteMeasure_map _ _
  have hlam {φ : ℝ → ℝ} (hφ : Measurable φ) : ∫ t, φ t ∂lam = ∫ q, φ q ∂(μ : Measure Level) :=
    integral_map measurable_subtype_coe.aemeasurable hφ.aestronglyMeasurable
  have hlamI : ∀ᵐ t ∂lam, t ∈ Set.Icc 0 Q :=
    (ae_map_iff measurable_subtype_coe.aemeasurable measurableSet_Icc).mpr
      (hμ.mono fun q hq => ⟨q.2.1, hq⟩)
  have hF0 : 0 ≤ ∫ R, F R ∂L := integral_nonneg h0
  let c : ℝ≥0 := (∫ R, F R ∂L).toNNReal
  let ν₁ : Measure ℝ := (n : ℝ≥0) • ρ n
  let ν₂ : Measure ℝ := c • lam + ∑ k ∈ Finset.Ico 1 n, ρ k
  -- integrals against the two measures
  have hν₁ {φ : ℝ → ℝ} (hφ : Measurable φ) :
      ∫ t, φ t ∂ν₁ = (n : ℝ) * ∫ R, F R * φ |R 0 n| ∂L := by
    rw [integral_smul_nnreal_measure, hρ n hφ, NNReal.smul_def, smul_eq_mul, NNReal.coe_natCast]
  have hν₂ {φ : ℝ → ℝ} (hφ : Measurable φ) (hb : ∃ C, ∀ t ∈ Set.Icc 0 Q, |φ t| ≤ C) :
      ∫ t, φ t ∂ν₂ = (∫ R, F R ∂L) * ∫ q, φ q ∂(μ : Measure Level) +
        ∑ k ∈ Finset.Ico 1 n, ∫ R, F R * φ |R 0 k| ∂L := by
    obtain ⟨C, hC⟩ := hb
    have i1 (k : ℕ) : Integrable φ (ρ k) :=
      Integrable.of_bound hφ.aestronglyMeasurable C ((hρI k).mono fun t ht => hC t ht)
    have i2 : Integrable φ lam :=
      Integrable.of_bound hφ.aestronglyMeasurable C (hlamI.mono fun t ht => hC t ht)
    rw [integral_add_measure (i2.smul_measure_nnreal) (integrable_finsetSum_measure.mpr fun k _ => i1 k),
      integral_smul_nnreal_measure, integral_finsetSum_measure fun k _ => i1 k, hlam hφ,
      Finset.sum_congr rfl fun k _ => hρ k hφ, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ hF0]
  have h₁ : ∀ᵐ t ∂ν₁, t ∈ Set.Icc 0 Q := Measure.ae_smul_measure (hρI n) _
  have h₂ : ∀ᵐ t ∂ν₂, t ∈ Set.Icc 0 Q := by
    refine ae_add_measure_iff.mpr ⟨Measure.ae_smul_measure hlamI _, ?_⟩
    rw [ae_iff, Measure.finsetSum_apply]
    exact Finset.sum_eq_zero fun k _ => ae_iff.mp (hρI k)
  have hmass : ν₁ Set.univ = ν₂ Set.univ := by
    have e1 := hν₁ (φ := fun _ => 1) measurable_const
    have e2 := hν₂ (φ := fun _ => 1) measurable_const ⟨1, fun _ _ => by simp⟩
    have e3 : ∫ _t : ℝ, (1 : ℝ) ∂ν₁ = ∫ _t : ℝ, (1 : ℝ) ∂ν₂ := by
      rw [e1, e2]
      simp only [mul_one, integral_const, probReal_univ, smul_eq_mul, Finset.sum_const,
        Nat.card_Ico, nsmul_eq_mul]
      rw [Nat.cast_sub hn]
      push_cast
      ring
    simp only [integral_const, smul_eq_mul, mul_one] at e3
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp e3
  have heq : ν₁ = ν₂ := by
    refine eq_of_excess h₁ h₂ hmass fun x hx => ?_
    have hm : Measurable fun t : ℝ => max (t - x) 0 := (measurable_id.sub_const x).max measurable_const
    rw [hν₁ hm, hν₂ hm ⟨Q, fun t ht => by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [ht.2, hx.1]) hQ.le⟩, level_eq hQ hμ hL hR h2 hn hF h0 hx,
      split_sum (L := L) hF.1 (excess μ x) (Finset.Ico 1 n) (fun k R => max (|R 0 k| - x) 0)
        fun k => pos_int hL hF.1 k x]
    rfl
  obtain ⟨C, hC⟩ := hψ.2
  rw [← hν₁ hψ.1, heq, hν₂ hψ.1 ⟨C, fun t _ => hC t⟩]

theorem row_law (hQ : 0 < Q) (hμ : ∀ᵐ q : Level ∂(μ : Measure Level), (q : ℝ) ≤ Q)
    (hL : Overlaps Q L) (hR : RowIdentities L (excess μ))
    (h2 : ∀ n : ℕ, 1 ≤ n → ∀ F : Matrices → ℝ, Old n F →
      (n : ℝ) * ∫ R, F R * R 0 n ^ 2 ∂L =
        ∫ R, F R * (∫ q, (q : ℝ) ^ 2 ∂(μ : Measure Level) + ∑ k ∈ Finset.Ico 1 n, R 0 k ^ 2) ∂L)
    {n : ℕ} (hn : 1 ≤ n) {F : Matrices → ℝ} (hF : Old n F) {ψ : ℝ → ℝ} (hψ : boundedBorel ψ) :
    (n : ℝ) * ∫ R, F R * ψ |R 0 n| ∂L =
      (∫ R, F R ∂L) * ∫ q, ψ q ∂(μ : Measure Level) +
        ∑ k ∈ Finset.Ico 1 n, ∫ R, F R * ψ |R 0 k| ∂L := by
  have hprob := hL.prob
  obtain ⟨B, hB⟩ := hF.1.2
  obtain ⟨C, hC⟩ := hψ.2
  have hp : Old n fun R => max (F R) 0 :=
    ⟨⟨hF.1.1.max measurable_const, B, fun R => by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le ((le_abs_self _).trans (hB R)) ((abs_nonneg _).trans (hB R))⟩,
      fun R R' h => by simp only [hF.2 R R' h]⟩
  have hm : Old n fun R => max (-F R) 0 :=
    ⟨⟨hF.1.1.neg.max measurable_const, B, fun R => by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le ((neg_le_abs _).trans (hB R)) ((abs_nonneg _).trans (hB R))⟩,
      fun R R' h => by simp only [hF.2 R R' h]⟩
  have e (R : Matrices) : F R = max (F R) 0 - max (-F R) 0 := by
    rcases le_total 0 (F R) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have i {G : Matrices → ℝ} (hG : boundedBorel G) (k : ℕ) :
      Integrable (fun R => G R * ψ |R 0 k|) L :=
    int_mul hG (hψ.1.comp (measurable_absEntry 0 k)) (C := C) (Eventually.of_forall fun R => hC _)
  have i1 {G : Matrices → ℝ} (hG : boundedBorel G) : Integrable G L := by
    obtain ⟨D, hD⟩ := hG.2
    exact Integrable.of_bound hG.1.aestronglyMeasurable D (Eventually.of_forall hD)
  have e1 (k : ℕ) : ∫ R, F R * ψ |R 0 k| ∂L = ∫ R, max (F R) 0 * ψ |R 0 k| ∂L -
      ∫ R, max (-F R) 0 * ψ |R 0 k| ∂L := by
    rw [← integral_sub (i hp.1 k) (i hm.1 k)]
    exact integral_congr_ae (Eventually.of_forall fun R => by
      simp only []; rw [← sub_mul, ← e R])
  have e2 : ∫ R, F R ∂L = ∫ R, max (F R) 0 ∂L - ∫ R, max (-F R) 0 ∂L := by
    rw [← integral_sub (i1 hp.1) (i1 hm.1)]
    exact integral_congr_ae (Eventually.of_forall e)
  have h3 := row_law_nonneg hQ hμ hL hR h2 hn hp (fun R => le_max_right _ _) hψ
  have h4 := row_law_nonneg hQ hμ hL hR h2 hn hm (fun R => le_max_right _ _) hψ
  rw [e1 n, e2, Finset.sum_congr rfl fun k _ => e1 k, Finset.sum_sub_distrib]
  linear_combination h3 - h4

end SpinGlass.Sph
