-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.SphPerm
public import SpinGlass.Proofs.SphFirst

/-! The sign rule for three overlaps. -/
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

/-- The sign as a real number. -/
private def sg (x : ℝ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0

private lemma sg_pos {x : ℝ} (h : 0 < x) : sg x = 1 := by simp [sg, h]
private lemma sg_neg {x : ℝ} (h : x < 0) : sg x = -1 := by simp [sg, h, h.le]
private lemma sg_zero : sg 0 = 0 := by simp [sg]

private lemma measurable_sg : Measurable sg :=
  Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

private lemma sg_abs_le (x : ℝ) : |sg x| ≤ 1 := by
  rcases lt_trichotomy x 0 with h | h | h
  · simp [sg_neg h]
  · simp [h, sg_zero]
  · simp [sg_pos h]

private lemma sg_mul_self (x : ℝ) : sg x * x = |x| := by
  rcases lt_trichotomy x 0 with h | h | h
  · simp [sg_neg h, abs_of_neg h]
  · simp [h]
  · simp [sg_pos h, abs_of_pos h]

private lemma sg_sq {x : ℝ} (h : x ≠ 0) : sg x * sg x = 1 := by
  rcases lt_or_gt_of_ne h with h | h
  · simp [sg_neg h]
  · simp [sg_pos h]

private lemma odd_sg (hQ : 0 < Q) {H : ℝ → ℝ} (h : ∀ r ∈ Set.Icc 0 Q, H (-r) = -H r) {x : ℝ}
    (hx : |x| ≤ Q) : H x = sg x * H |x| := by
  rcases lt_trichotomy x 0 with h0 | h0 | h0
  · have h1 := h |x| ⟨abs_nonneg x, hx⟩
    rw [abs_of_neg h0, neg_neg] at h1
    rw [sg_neg h0, abs_of_neg h0, h1]
    ring
  · rw [h0, sg_zero, zero_mul, odd_zero hQ h]
  · rw [sg_pos h0, abs_of_pos h0, one_mul]

/-- The right side of the cross identity for two labels, multiplied by the sign. -/
private lemma right_eq (hQ : 0 < Q) {H K : ℝ → ℝ} (hH : ∀ r ∈ Set.Icc 0 Q, H (-r) = -H r)
    (hK : ∀ r ∈ Set.Icc 0 Q, K (-r) = -K r) (h1 : H Q = 1) {x : ℝ} (hx : |x| ≤ Q) :
    sg x * (Q * H x + x * H Q - K x) =
      sg x * sg x * ((Q - K Q) + |x| * H |x| - defect Q H K |x|) := by
  by_cases h0 : x = 0
  · simp [h0, sg_zero]
  · have h2 := sg_sq h0
    rw [odd_sg hQ hH hx, odd_sg hQ hK hx, defect, h1]
    have h3 := sg_mul_self x
    linear_combination (Q * H |x| - K |x|) * h2 - (Q * H |x| - K |x|) * h2 + h3 -
      |x| * h2 

private lemma hF1_bound (x : ℝ) : |sg x * sg x| ≤ 1 := by
  rw [abs_mul]; exact (mul_le_mul (sg_abs_le _) (sg_abs_le _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- The limit for the second function of a profile. -/
private lemma defect_zero (hQ : 0 < Q) {g : ℝ → ℝ} {H K : ℕ → ℝ → ℝ} (hP : Profile Q g H K)
    {r : ℝ} (hr0 : 0 < r) (hr : r ≤ Q) :
    Tendsto (fun m => defect Q (H m) (K m) r) atTop (𝓝 0) := by
  rcases hr.eq_or_lt with h | h
  · subst h
    simp [defect]
  · have h1 := (hP.defect_lim r hr0.le h).mul ((hP.one r hr0 hr).const_sub 1)
    rw [sub_self, mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hP.below r hr0.le h] with m hm
    exact div_mul_cancel₀ _ (sub_pos.mpr hm).ne'

theorem sign_rule (hQ : 0 < Q) (hL : Overlaps Q L) {g : ℝ → ℝ} {H K : ℕ → ℝ → ℝ}
    (hP : Profile Q g H K) (hC : ∀ m, Cross Q L (H m) (K m)) :
    ∀ᵐ R ∂L, ∀ i j k : ℕ, i ≠ j → i ≠ k → j ≠ k → R i j ≠ 0 → R i k ≠ 0 →
      R j k ≠ 0 ∧ SignType.sign (R j k) = SignType.sign (R i j) * SignType.sign (R i k) := by
  have hprob := hL.prob
  have m01 := measurable_entry 0 1
  have m02 := measurable_entry 0 2
  have m12 := measurable_entry 1 2
  have h01 (R R' : Matrices) (h : ∀ a < 2, ∀ b < 2, R a b = R' a b) : R 0 1 = R' 0 1 :=
    h 0 (by omega) 1 (by omega)
  have hF : Old 2 fun R => sg (R 0 1) :=
    ⟨⟨measurable_sg.comp m01, 1, fun R => sg_abs_le _⟩, fun R R' h => by simp only [h01 R R' h]⟩
  have hF1 : Old 2 fun R => sg (R 0 1) * sg (R 0 1) :=
    ⟨⟨(measurable_sg.comp m01).mul (measurable_sg.comp m01), 1, fun R => by
      rw [abs_mul]; exact (mul_le_mul (sg_abs_le _) (sg_abs_le _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)⟩,
      fun R R' h => by simp only [h01 R R' h]⟩
  -- the cross identity
  have e1 (m : ℕ) : (2 : ℝ) * ∫ R, sg (R 0 1) * (R 0 2 * H m (R 1 2)) ∂L =
      ∫ R, sg (R 0 1) * sg (R 0 1) * ((Q - K m Q) + |R 0 1| * H m |R 0 1| -
        defect Q (H m) (K m) |R 0 1|) ∂L := by
    have h := (hC m).cross 2 0 1 (by omega) (by omega) _ hF
    rw [Nat.cast_ofNat] at h
    rw [h]
    refine integral_congr_ae ?_
    filter_upwards [hL.bound, hL.diag, hL.symm] with R hb hd hs
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hd 0, hd 1, hs 1 0]
    exact right_eq hQ (hC m).oddH (hC m).oddK (hP.top m) (hb 0 1)
  obtain ⟨B, hB⟩ := hP.defect_bdd
  have hK (m : ℕ) : Q - K m Q = defect Q (H m) (K m) 0 := by
    rw [defect, odd_zero hQ (hC m).oddH, odd_zero hQ (hC m).oddK, hP.top m]
    ring
  have hK0 : Tendsto (fun m => Q - K m Q) atTop (𝓝 (g 0)) := by
    refine (hP.defect_lim 0 le_rfl hQ).congr fun m => ?_
    rw [hK, odd_zero hQ (hC m).oddH, sub_zero, div_one]
  -- the limits of both sides
  have l1 : Tendsto (fun m => ∫ R, sg (R 0 1) * (R 0 2 * H m (R 1 2)) ∂L) atTop
      (𝓝 (∫ R, sg (R 0 1) * (R 0 2 * sg (R 1 2)) ∂L)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1 * (Q * 1)) (fun m => ?_)
      (integrable_const _) (fun m => hL.bound.mono fun R hR => ?_) (hL.bound.mono fun R hR => ?_)
    · exact ((measurable_sg.comp m01).mul (m02.mul ((hC m).measH.comp m12))).aestronglyMeasurable
    · obtain ⟨h1, h2⟩ := prof_mem hQ hP hC m ⟨abs_nonneg _, hR 1 2⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul, odd_sg hQ (hC m).oddH (hR 1 2), abs_mul,
        abs_of_nonneg h1]
      refine mul_le_mul (sg_abs_le _) (mul_le_mul (hR 0 2) ?_ (by positivity) hQ.le)
        (by positivity) zero_le_one
      exact (mul_le_mul (sg_abs_le _) h2 h1 zero_le_one).trans_eq (one_mul 1)
    · refine Tendsto.const_mul _ (Tendsto.const_mul _ ?_)
      simp only [fun m => odd_sg hQ (hC m).oddH (hR 1 2)]
      rcases (abs_nonneg (R 1 2)).eq_or_lt with h0 | h0
      · rw [abs_eq_zero.mp h0.symm]; simp [sg_zero]
      · simpa using (hP.one _ h0 (hR 1 2)).const_mul (sg (R 1 2))
  have l2 : Tendsto (fun m => ∫ R, sg (R 0 1) * sg (R 0 1) * ((Q - K m Q) + |R 0 1| * H m |R 0 1| -
        defect Q (H m) (K m) |R 0 1|) ∂L) atTop
      (𝓝 (∫ R, sg (R 0 1) * sg (R 0 1) * (g 0 + |R 0 1|) ∂L)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1 * (B + Q * 1 + B)) (fun m => ?_)
      (integrable_const _) (fun m => hL.bound.mono fun R hR => ?_) (hL.bound.mono fun R hR => ?_)
    · have ma := measurable_abs.comp m01
      have mH := (hC m).measH
      have mK := (hC m).measK
      have md : Measurable (defect Q (H m) (K m)) :=
        ((measurable_const.sub measurable_id).mul (measurable_const.sub mH)).sub
          (measurable_const.sub mK)
      exact (hF1.1.1.mul ((measurable_const.add (ma.mul (mH.comp ma))).sub
        (md.comp ma))).aestronglyMeasurable
    · have hI : |R 0 1| ∈ Set.Icc 0 Q := ⟨abs_nonneg _, hR 0 1⟩
      obtain ⟨h1, h2⟩ := prof_mem hQ hP hC m hI
      have h3 := hB m 0 ⟨le_rfl, hQ.le⟩
      have h4 := hB m _ hI
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul (hF1_bound (R 0 1)) ?_ (abs_nonneg _) zero_le_one
      refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) h4)
      · rw [hK]; exact h3
      · rw [abs_mul, abs_abs, abs_of_nonneg h1]
        exact mul_le_mul (hR 0 1) h2 h1 hQ.le
    · by_cases h0 : R 0 1 = 0
      · simp [h0, sg_zero]
      · have h1 : 0 < |R 0 1| := abs_pos.mpr h0
        refine Tendsto.const_mul _ ?_
        have := (hK0.add ((hP.one _ h1 (hR 0 1)).const_mul |R 0 1|)).sub (defect_zero hQ hP h1 (hR 0 1))
        simpa using this
  have h1 := tendsto_nhds_unique (l1.const_mul 2) (l2.congr fun m => (e1 m).symm)
  have h2 := first_moment hQ hL hP hC (by omega : 0 < 2) hF1
  rw [show (Finset.range 2).erase 0 = {1} from by decide, Nat.cast_ofNat] at h2
  simp only [Finset.sum_singleton] at h2
  have i1 : Integrable (fun R => sg (R 0 1) * sg (R 0 1) * |R 0 2|) L :=
    int_mul hF1.1 (measurable_absEntry 0 2) (C := Q) (hL.bound.mono fun R hR => by
      rw [abs_abs]; exact hR 0 2)
  have i2 : Integrable (fun R => sg (R 0 1) * (R 0 2 * sg (R 1 2))) L :=
    int_mul hF.1 (m02.mul (measurable_sg.comp m12)) (C := Q * 1) (hL.bound.mono fun R hR => by
      rw [abs_mul]; exact mul_le_mul (hR 0 2) (sg_abs_le _) (abs_nonneg _) hQ.le)
  have h3 : ∫ R, (sg (R 0 1) * sg (R 0 1) * |R 0 2| - sg (R 0 1) * (R 0 2 * sg (R 1 2))) ∂L = 0 := by
    rw [integral_sub i1 i2]
    linarith
  have hpos (x y z : ℝ) : 0 ≤ sg x * sg x * |y| - sg x * (y * sg z) := by
    by_cases h : x = 0
    · simp [h, sg_zero]
    · rw [sg_sq h, one_mul, sub_nonneg]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul]
      have a1 := sg_abs_le x
      have a2 := sg_abs_le z
      calc |sg x| * (|y| * |sg z|) ≤ 1 * (|y| * 1) := by gcongr
        _ = |y| := by ring
  have h4 := (integral_eq_zero_iff_of_nonneg (fun R => hpos _ _ _) (i1.sub i2)).mp h3
  -- the statement for the first triple, as a set
  have hS : MeasurableSet {z : ℝ × ℝ × ℝ | z.1 = 0 ∨ z.2.1 = 0 ∨ 0 < z.1 * z.2.1 * z.2.2} := by
    refine (measurableSet_eq_fun measurable_fst measurable_const).union
      ((measurableSet_eq_fun measurable_snd.fst measurable_const).union ?_)
    exact measurableSet_lt measurable_const
      ((measurable_fst.mul measurable_snd.fst).mul measurable_snd.snd)
  have h5 : ∀ᵐ R ∂L, (R 0 1, R 0 2, R 1 2) ∈
      {z : ℝ × ℝ × ℝ | z.1 = 0 ∨ z.2.1 = 0 ∨ 0 < z.1 * z.2.1 * z.2.2} := by
    filter_upwards [h4] with R hR
    change R 0 1 = 0 ∨ R 0 2 = 0 ∨ 0 < R 0 1 * R 0 2 * R 1 2
    simp only [Pi.zero_apply] at hR
    generalize R 0 1 = x at *
    generalize R 0 2 = y at *
    generalize R 1 2 = z at *
    by_cases hx : x = 0
    · exact Or.inl hx
    by_cases hy : y = 0
    · exact Or.inr (Or.inl hy)
    refine Or.inr (Or.inr ?_)
    rw [sg_sq hx, one_mul, sub_eq_zero] at hR
    have hy' : 0 < |y| := abs_pos.mpr hy
    have hx' : 0 < |x| := abs_pos.mpr hx
    have hz : z ≠ 0 := fun h => by simp [h, sg_zero] at hR; exact hy hR
    have hz' : 0 < |z| := abs_pos.mpr hz
    have h6 : x * y * z = |x| * |y| * |z| := by
      rw [← sg_mul_self x, ← sg_mul_self z, hR]
      linear_combination -(x * y * z) * sg_sq hx + -(x * y * z) * sg x * sg x * sg_sq hz
    rw [h6]
    positivity
  filter_upwards [ae_triple hL hS h5] with R hR i j k hij hik hjk h1 h2
  rcases hR i j k hij hik hjk with h | h | h
  · exact absurd h h1
  · exact absurd h h2
  · refine ⟨fun h0 => by simp [h0] at h, ?_⟩
    have h6 : SignType.sign (R i j) * SignType.sign (R i k) * SignType.sign (R j k) = 1 := by
      rw [← sign_mul, ← sign_mul]
      exact sign_pos h
    revert h6
    generalize SignType.sign (R i j) = a
    generalize SignType.sign (R i k) = b
    generalize SignType.sign (R j k) = c
    revert a b c
    decide

end SpinGlass.Sph
