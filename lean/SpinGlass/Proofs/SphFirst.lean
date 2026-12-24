-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.SphDefs

/-! The diagonal identities and the first moment of a new absolute overlap. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Sph

variable {Q : ℝ} {L : Measure Matrices}

private lemma measurable_absEntry (i j : ℕ) : Measurable fun R : Matrices => |R i j| :=
  measurable_abs.comp ((measurable_pi_apply j).comp (measurable_pi_apply i))

private lemma measurable_entry (i j : ℕ) : Measurable fun R : Matrices => R i j :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

private lemma int_mul [IsProbabilityMeasure L] {F G : Matrices → ℝ} (hF : boundedBorel F)
    (hG : Measurable G) {C : ℝ} (hb : ∀ᵐ R ∂L, |G R| ≤ C) : Integrable (fun R => F R * G R) L := by
  obtain ⟨B, hB⟩ := hF.2
  refine Integrable.of_bound (hF.1.mul hG).aestronglyMeasurable (B * C) (hb.mono fun R hR => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hB R) hR (abs_nonneg _) ((abs_nonneg _).trans (hB R))

private lemma odd_zero (hQ : 0 < Q) {H : ℝ → ℝ} (h : ∀ r ∈ Set.Icc 0 Q, H (-r) = -H r) : H 0 = 0 := by
  have := h 0 ⟨le_rfl, hQ.le⟩
  rw [neg_zero] at this
  linarith

/-- The first functions of a profile have values in `[0,1]`. -/
private lemma prof_mem (hQ : 0 < Q) {g : ℝ → ℝ} {H K : ℕ → ℝ → ℝ} (hP : Profile Q g H K)
    (hC : ∀ m, Cross Q L (H m) (K m)) (m : ℕ) {t : ℝ} (ht : t ∈ Set.Icc 0 Q) :
    0 ≤ H m t ∧ H m t ≤ 1 := by
  have h0 := odd_zero hQ (hC m).oddH
  have h1 := hP.mono m ⟨le_rfl, hQ.le⟩ ht ht.1
  have h2 := hP.mono m ht ⟨hQ.le, le_rfl⟩ ht.2
  rw [h0] at h1
  rw [hP.top m] at h2
  exact ⟨h1, h2⟩

private lemma mul_abs_eq {H : ℝ → ℝ} (h : ∀ r ∈ Set.Icc 0 Q, H (-r) = -H r) {x : ℝ} (hx : |x| ≤ Q) :
    x * H x = |x| * H |x| := by
  rcases le_total 0 x with h0 | h0
  · rw [abs_of_nonneg h0]
  · have h1 := h |x| ⟨abs_nonneg x, hx⟩
    rw [abs_of_nonpos h0, neg_neg] at h1
    rw [abs_of_nonpos h0, h1]
    ring

/-- The cross identity for `i = j`. -/
theorem diag_identity (hQ : 0 < Q) (hL : Overlaps Q L) {H K : ℝ → ℝ} (hC : Cross Q L H K)
    {n i : ℕ} (hi : i < n) {F : Matrices → ℝ} (hF : Old n F) :
    (n : ℝ) * ∫ R, F R * (|R i n| * H |R i n|) ∂L =
      ∫ R, F R * (Q * H Q - K Q + ∑ l ∈ (Finset.range n).erase i, |R i l| * H |R i l|) ∂L := by
  have h := hC.cross n i i hi hi F hF
  have h1 : ∫ R, F R * (R i n * H (R i n)) ∂L = ∫ R, F R * (|R i n| * H |R i n|) ∂L :=
    integral_congr_ae (hL.bound.mono fun R hR => by
      simp only []; rw [mul_abs_eq hC.oddH (hR i n)])
  rw [← h1, h]
  refine integral_congr_ae ?_
  filter_upwards [hL.bound, hL.diag] with R hR hd
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hi), hd i,
    Finset.sum_congr rfl fun l _ => mul_abs_eq hC.oddH (hR i l)]
  ring

/-- The limit for one entry. -/
private lemma entry_lim (hQ : 0 < Q) (hL : Overlaps Q L) {g : ℝ → ℝ} {H K : ℕ → ℝ → ℝ}
    (hP : Profile Q g H K) (hC : ∀ m, Cross Q L (H m) (K m)) (i l : ℕ)
    {F : Matrices → ℝ} (hF : boundedBorel F) :
    Tendsto (fun m => ∫ R, F R * (|R i l| * H m |R i l|) ∂L) atTop (𝓝 (∫ R, F R * |R i l| ∂L)) := by
  have hprob := hL.prob
  obtain ⟨B, hB⟩ := hF.2
  refine tendsto_integral_of_dominated_convergence (fun _ => B * Q) (fun m => ?_)
    (integrable_const _) (fun m => hL.bound.mono fun R hR => ?_) (hL.bound.mono fun R hR => ?_)
  · exact (hF.1.mul ((measurable_absEntry i l).mul
      ((hC m).measH.comp (measurable_absEntry i l)))).aestronglyMeasurable
  · obtain ⟨h1, h2⟩ := prof_mem hQ hP hC m ⟨abs_nonneg _, hR i l⟩
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul (hB R) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hB R))
    rw [abs_mul, abs_abs, abs_of_nonneg h1]
    calc _ ≤ Q * 1 := mul_le_mul (hR i l) h2 h1 hQ.le
      _ = Q := mul_one Q
  · refine Tendsto.const_mul _ ?_
    rcases (abs_nonneg (R i l)).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · simpa using (hP.one _ h0 (hR i l)).const_mul |R i l|

/-- The limit along a profile. -/
theorem first_moment (hQ : 0 < Q) (hL : Overlaps Q L) {g : ℝ → ℝ} {H K : ℕ → ℝ → ℝ}
    (hP : Profile Q g H K) (hC : ∀ m, Cross Q L (H m) (K m)) {n i : ℕ} (hi : i < n)
    {F : Matrices → ℝ} (hF : Old n F) :
    (n : ℝ) * ∫ R, F R * |R i n| ∂L =
      ∫ R, F R * (g 0 + ∑ l ∈ (Finset.range n).erase i, |R i l|) ∂L := by
  have hprob := hL.prob
  obtain ⟨B, hB⟩ := hF.1.2
  have iF : Integrable F L := Integrable.of_bound hF.1.1.aestronglyMeasurable B (Eventually.of_forall hB)
  have i1 (l : ℕ) : Integrable (fun R => F R * |R i l|) L :=
    int_mul hF.1 (measurable_absEntry i l) (C := Q) (hL.bound.mono fun R hR => by
      rw [abs_abs]; exact hR i l)
  have i2 (m l : ℕ) : Integrable (fun R => F R * (|R i l| * H m |R i l|)) L :=
    int_mul hF.1 ((measurable_absEntry i l).mul ((hC m).measH.comp (measurable_absEntry i l)))
      (C := Q * 1) (hL.bound.mono fun R hR => by
        obtain ⟨h1, h2⟩ := prof_mem hQ hP hC m ⟨abs_nonneg _, hR i l⟩
        rw [abs_mul, abs_abs, abs_of_nonneg h1]
        exact mul_le_mul (hR i l) h2 h1 hQ.le)
  have hc : Tendsto (fun m => Q * H m Q - K m Q) atTop (𝓝 (g 0)) := by
    refine (hP.defect_lim 0 le_rfl hQ).congr fun m => ?_
    rw [defect, odd_zero hQ (hC m).oddH, odd_zero hQ (hC m).oddK]
    ring
  have h1 := (entry_lim hQ hL hP hC i n hF.1).const_mul (n : ℝ)
  have h2 : Tendsto (fun m => (∫ R, F R ∂L) * (Q * H m Q - K m Q) +
      ∑ l ∈ (Finset.range n).erase i, ∫ R, F R * (|R i l| * H m |R i l|) ∂L) atTop
      (𝓝 ((∫ R, F R ∂L) * g 0 + ∑ l ∈ (Finset.range n).erase i, ∫ R, F R * |R i l| ∂L)) :=
    (hc.const_mul _).add (tendsto_finsetSum _ fun l _ => entry_lim hQ hL hP hC i l hF.1)
  have e1 (m : ℕ) : (n : ℝ) * ∫ R, F R * (|R i n| * H m |R i n|) ∂L =
      (∫ R, F R ∂L) * (Q * H m Q - K m Q) +
      ∑ l ∈ (Finset.range n).erase i, ∫ R, F R * (|R i l| * H m |R i l|) ∂L := by
    rw [diag_identity hQ hL (hC m) hi hF, ← integral_mul_const, ← integral_finsetSum _ fun l _ => i2 m l,
      ← integral_add (iF.mul_const _) (integrable_finsetSum _ fun l _ => i2 m l)]
    exact integral_congr_ae (Eventually.of_forall fun R => by simp only [mul_add, Finset.mul_sum])
  have e2 : ∫ R, F R * (g 0 + ∑ l ∈ (Finset.range n).erase i, |R i l|) ∂L =
      (∫ R, F R ∂L) * g 0 + ∑ l ∈ (Finset.range n).erase i, ∫ R, F R * |R i l| ∂L := by
    rw [← integral_mul_const, ← integral_finsetSum _ fun l _ => i1 l,
      ← integral_add (iF.mul_const _) (integrable_finsetSum _ fun l _ => i1 l)]
    exact integral_congr_ae (Eventually.of_forall fun R => by simp only [mul_add, Finset.mul_sum])
  rw [e2]
  exact tendsto_nhds_unique h1 (h2.congr fun m => (e1 m).symm)

end SpinGlass.Sph
