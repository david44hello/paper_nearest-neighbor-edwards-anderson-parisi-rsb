-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.SphSign

/-! Ultrametricity of the absolute overlaps. -/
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
    (hK : ∀ r ∈ Set.Icc 0 Q, K (-r) = -K r) (h1 : H Q = 1) {x : ℝ} (hx : |x| ≤ Q) (h0 : x ≠ 0) :
    sg x * (Q * H x + x * H Q - K x) = (Q - K Q) + |x| * H |x| - defect Q H K |x| := by
  have h2 := sg_sq h0
  rw [odd_sg hQ hH hx, odd_sg hQ hK hx, defect, h1]
  have h3 := sg_mul_self x
  linear_combination (Q * H |x| - K |x|) * h2 + h3

/-- The sign rule as a positive product. -/
private lemma prod_pos {x y z : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : z ≠ 0 ∧ SignType.sign z = SignType.sign x * SignType.sign y) : 0 < x * y * z := by
  refine sign_eq_one_iff.mp ?_
  rw [sign_mul, sign_mul, ← h.2]
  rcases lt_or_gt_of_ne h.1 with h0 | h0
  · rw [sign_neg h0]; rfl
  · rw [sign_pos h0]; rfl

private lemma left_eq (hQ : 0 < Q) {H : ℝ → ℝ} (hH : ∀ r ∈ Set.Icc 0 Q, H (-r) = -H r) {x y z : ℝ}
    (hz : |z| ≤ Q) (h : (y = 0 ∧ z = 0) ∨ 0 < x * y * z) : sg x * (y * H z) = |y| * H |z| := by
  rcases h with ⟨h1, -⟩ | h
  · simp [h1]
  · rw [odd_sg hQ hH hz]
    have h2 : sg x * sg z * y = |y| := by
      rcases lt_trichotomy x 0 with hx | hx | hx
      · rcases lt_trichotomy z 0 with hz | hz | hz
        · have : 0 < y := by
            by_contra hy
            nlinarith [mul_nonneg (mul_pos_of_neg_of_neg hx hz).le (not_lt.mp hy |> neg_nonneg.mpr)]
          rw [sg_neg hx, sg_neg hz, abs_of_pos this]; ring
        · simp [hz] at h
        · have : y < 0 := by
            by_contra hy
            nlinarith [mul_nonneg (mul_pos (neg_pos.mpr hx) hz).le (not_lt.mp hy)]
          rw [sg_neg hx, sg_pos hz, abs_of_neg this]; ring
      · simp [hx] at h
      · rcases lt_trichotomy z 0 with hz | hz | hz
        · have : y < 0 := by
            by_contra hy
            nlinarith [mul_nonneg (mul_pos hx (neg_pos.mpr hz)).le (not_lt.mp hy)]
          rw [sg_pos hx, sg_neg hz, abs_of_neg this]; ring
        · simp [hz] at h
        · have : 0 < y := by
            by_contra hy
            nlinarith [mul_nonneg (mul_pos hx hz).le (not_lt.mp hy |> neg_nonneg.mpr)]
          rw [sg_pos hx, sg_pos hz, abs_of_pos this]; ring
    linear_combination H |z| * h2

/-- The two cross identities against the two diagonal ones. -/
theorem dissipation (hQ : 0 < Q) (hL : Overlaps Q L) {g : ℝ → ℝ} {H K : ℕ → ℝ → ℝ}
    (hP : Profile Q g H K) (hC : ∀ m, Cross Q L (H m) (K m)) (m : ℕ) {F : Matrices → ℝ}
    (hF : Old 2 F) (h0 : ∀ R : Matrices, R 0 1 = 0 → F R = 0) :
    ∫ R, F R * ((|R 0 2| - |R 1 2|) * (H m |R 0 2| - H m |R 1 2|)) ∂L =
      ∫ R, F R * defect Q (H m) (K m) |R 0 1| ∂L := by
  have hprob := hL.prob
  have mH := (hC m).measH
  have hsg : Old 2 fun R => F R * sg (R 0 1) := by
    obtain ⟨B, hB⟩ := hF.1.2
    refine ⟨⟨hF.1.1.mul (measurable_sg.comp (measurable_entry 0 1)), B, fun R => ?_⟩, fun R R' h => ?_⟩
    · rw [abs_mul]
      have := mul_le_mul (hB R) (sg_abs_le (R 0 1)) (abs_nonneg _) ((abs_nonneg _).trans (hB R))
      linarith
    · simp only [hF.2 R R' h, h 0 (by omega) 1 (by omega)]
  -- the sign rule for the labels `0, 1, 2`, in both orders
  have hs : ∀ᵐ R ∂L, R 0 1 ≠ 0 → ((R 0 2 = 0 ∧ R 1 2 = 0) ∨ 0 < R 0 1 * R 0 2 * R 1 2) := by
    filter_upwards [sign_rule hQ hL hP hC, hL.symm] with R hR hsy h1
    by_cases h2 : R 0 2 = 0
    · left
      refine ⟨h2, ?_⟩
      by_contra h3
      exact (hR 1 0 2 (by omega) (by omega) (by omega) (by rwa [hsy 1 0]) h3).1 h2
    · exact Or.inr (prod_pos h1 h2 (hR 0 1 2 (by omega) (by omega) (by omega) h1 h2))
  have bH (i j : ℕ) : ∀ᵐ R ∂L, |(|R i 2| * H m |R j 2|)| ≤ Q * 1 := hL.bound.mono fun R hR => by
    obtain ⟨h1, h2⟩ := prof_mem hQ hP hC m ⟨abs_nonneg _, hR j 2⟩
    rw [abs_mul, abs_abs, abs_of_nonneg h1]
    exact mul_le_mul (hR i 2) h2 h1 hQ.le
  have iH (i j : ℕ) : Integrable (fun R => F R * (|R i 2| * H m |R j 2|)) L :=
    int_mul hF.1 ((measurable_absEntry i 2).mul (mH.comp (measurable_absEntry j 2))) (bH i j)
  set w := Q - K m Q with hw
  have d0 : (2 : ℝ) * ∫ R, F R * (|R 0 2| * H m |R 0 2|) ∂L =
      ∫ R, F R * (w + |R 0 1| * H m |R 0 1|) ∂L := by
    have h := diag_identity hQ hL (hC m) (by omega : 0 < 2) hF
    rw [show (Finset.range 2).erase 0 = {1} from by decide, Nat.cast_ofNat, hP.top m, mul_one] at h
    simpa only [Finset.sum_singleton] using h
  have d1 : (2 : ℝ) * ∫ R, F R * (|R 1 2| * H m |R 1 2|) ∂L =
      ∫ R, F R * (w + |R 0 1| * H m |R 0 1|) ∂L := by
    have h := diag_identity hQ hL (hC m) (by omega : 1 < 2) hF
    rw [show (Finset.range 2).erase 1 = {0} from by decide, Nat.cast_ofNat, hP.top m, mul_one] at h
    simp only [Finset.sum_singleton] at h
    rw [h]
    exact integral_congr_ae (hL.symm.mono fun R hR => by simp only [hR 1 0, hw])
  have c0 : (2 : ℝ) * ∫ R, F R * (|R 0 2| * H m |R 1 2|) ∂L =
      ∫ R, F R * (w + |R 0 1| * H m |R 0 1| - defect Q (H m) (K m) |R 0 1|) ∂L := by
    have h := (hC m).cross 2 0 1 (by omega) (by omega) _ hsg
    rw [Nat.cast_ofNat] at h
    have e1 : ∫ R, F R * sg (R 0 1) * (R 0 2 * H m (R 1 2)) ∂L =
        ∫ R, F R * (|R 0 2| * H m |R 1 2|) ∂L := by
      refine integral_congr_ae ?_
      filter_upwards [hL.bound, hs] with R hb hR
      by_cases h1 : R 0 1 = 0
      · simp [h0 R h1]
      · rw [mul_assoc, left_eq hQ (hC m).oddH (hb 1 2) (hR h1)]
    rw [← e1, h]
    refine integral_congr_ae ?_
    filter_upwards [hL.bound, hL.diag, hL.symm] with R hb hd hsy
    by_cases h1 : R 0 1 = 0
    · simp [h0 R h1]
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rw [hd 0, hd 1, hsy 1 0, mul_assoc, right_eq hQ (hC m).oddH (hC m).oddK (hP.top m) (hb 0 1) h1]
  have c1 : (2 : ℝ) * ∫ R, F R * (|R 1 2| * H m |R 0 2|) ∂L =
      ∫ R, F R * (w + |R 0 1| * H m |R 0 1| - defect Q (H m) (K m) |R 0 1|) ∂L := by
    have h := (hC m).cross 2 1 0 (by omega) (by omega) _ hsg
    rw [Nat.cast_ofNat] at h
    have e1 : ∫ R, F R * sg (R 0 1) * (R 1 2 * H m (R 0 2)) ∂L =
        ∫ R, F R * (|R 1 2| * H m |R 0 2|) ∂L := by
      refine integral_congr_ae ?_
      filter_upwards [hL.bound, hs] with R hb hR
      by_cases h1 : R 0 1 = 0
      · simp [h0 R h1]
      · rw [mul_assoc, left_eq hQ (hC m).oddH (hb 0 2) ((hR h1).imp And.symm fun h => by linarith)]
    rw [← e1, h]
    refine integral_congr_ae ?_
    filter_upwards [hL.bound, hL.diag, hL.symm] with R hb hd hsy
    by_cases h1 : R 0 1 = 0
    · simp [h0 R h1]
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rw [hd 0, hd 1, hsy 1 0, mul_assoc, add_comm (R 0 1 * H m Q) (Q * H m (R 0 1)),
        right_eq hQ (hC m).oddH (hC m).oddK (hP.top m) (hb 0 1) h1]
  obtain ⟨B, hB⟩ := hP.defect_bdd
  have mW : Measurable (defect Q (H m) (K m)) :=
    ((measurable_const.sub measurable_id).mul (measurable_const.sub mH)).sub
      (measurable_const.sub (hC m).measK)
  have iW : Integrable (fun R => F R * defect Q (H m) (K m) |R 0 1|) L :=
    int_mul hF.1 (mW.comp (measurable_absEntry 0 1)) (C := B)
      (hL.bound.mono fun R hR => hB m _ ⟨abs_nonneg _, hR 0 1⟩)
  have iV : Integrable (fun R => F R * (w + |R 0 1| * H m |R 0 1|)) L :=
    int_mul hF.1 (measurable_const.add ((measurable_absEntry 0 1).mul
      (mH.comp (measurable_absEntry 0 1)))) (C := |w| + Q * 1) (hL.bound.mono fun R hR => by
        obtain ⟨h1, h2⟩ := prof_mem hQ hP hC m ⟨abs_nonneg _, hR 0 1⟩
        refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [abs_mul, abs_abs, abs_of_nonneg h1]
        exact mul_le_mul (hR 0 1) h2 h1 hQ.le)
  have c2 : ∫ R, F R * (w + |R 0 1| * H m |R 0 1| - defect Q (H m) (K m) |R 0 1|) ∂L =
      ∫ R, F R * (w + |R 0 1| * H m |R 0 1|) ∂L - ∫ R, F R * defect Q (H m) (K m) |R 0 1| ∂L := by
    rw [← integral_sub iV iW]
    exact integral_congr_ae (Eventually.of_forall fun R => by simp only [mul_sub])
  have e : ∫ R, F R * ((|R 0 2| - |R 1 2|) * (H m |R 0 2| - H m |R 1 2|)) ∂L =
      (∫ R, F R * (|R 0 2| * H m |R 0 2|) ∂L - ∫ R, F R * (|R 0 2| * H m |R 1 2|) ∂L) +
      (∫ R, F R * (|R 1 2| * H m |R 1 2|) ∂L - ∫ R, F R * (|R 1 2| * H m |R 0 2|) ∂L) := by
    rw [← integral_sub (iH 0 0) (iH 0 1), ← integral_sub (iH 1 1) (iH 1 0)]
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun R => ?_))
      (integral_add ((iH 0 0).sub (iH 0 1)) ((iH 1 1).sub (iH 1 0)))
    simp only [Pi.sub_apply]
    ring
  rw [e]
  linarith

/-- The ratio of the profile at two levels, the lower one possibly `0`. -/
private lemma ratio_zero (hQ : 0 < Q) {g : ℝ → ℝ} {H K : ℕ → ℝ → ℝ} (hP : Profile Q g H K)
    (hC : ∀ m, Cross Q L (H m) (K m)) {t s : ℝ} (h0 : 0 ≤ t) (hts : t < s) (hs : s ≤ Q) :
    Tendsto (fun m => (1 - H m s) / (1 - H m t)) atTop (𝓝 0) := by
  rcases h0.eq_or_lt with h | h
  · subst h
    have h1 := (hP.one s hts hs).const_sub 1
    rw [sub_self] at h1
    refine h1.congr fun m => ?_
    rw [odd_zero hQ (hC m).oddH, sub_zero, div_one]
  · exact hP.ratio t s h hts hs

/-- Where ultrametricity fails the dissipation explodes. -/
private lemma blow_up (hQ : 0 < Q) {g : ℝ → ℝ} {H K : ℕ → ℝ → ℝ} (hP : Profile Q g H K)
    (hC : ∀ m, Cross Q L (H m) (K m)) {z w r : ℝ} (h0 : 0 ≤ z) (hzr : z < r) (hr : r < Q)
    (hzw : z < w) (hw : w ≤ Q) :
    Tendsto (fun m => (1 - H m r)⁻¹ * ((w - z) * (H m w - H m z))) atTop atTop := by
  have hz := hP.below z h0 (hzr.trans hr)
  have hr' := hP.below r (h0.trans hzr.le) hr
  have h1 : Tendsto (fun m => ((1 - H m r) / (1 - H m z))⁻¹) atTop atTop := by
    refine Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr
      ⟨ratio_zero hQ hP hC h0 hzr hr.le, ?_⟩)
    filter_upwards [hz, hr'] with m h2 h3
    exact div_pos (by linarith) (by linarith)
  have h2 : Tendsto (fun m => 1 - (1 - H m w) / (1 - H m z)) atTop (𝓝 1) := by
    simpa using (ratio_zero hQ hP hC h0 hzw hw).const_sub 1
  have h3 := (h1.atTop_mul_pos zero_lt_one h2).const_mul_atTop (sub_pos.mpr hzw)
  refine h3.congr' ?_
  filter_upwards [hz, hr'] with m h4 h5
  have h6 : (1 - H m z) ≠ 0 := by linarith
  have h7 : (1 - H m r) ≠ 0 := by linarith
  field_simp
  ring

/-- No violation with a first overlap in `(0,c]`. -/
private lemma no_violation (hQ : 0 < Q) (hL : Overlaps Q L) {g : ℝ → ℝ} {H K : ℕ → ℝ → ℝ}
    (hP : Profile Q g H K) (hC : ∀ m, Cross Q L (H m) (K m)) {c : ℝ} (hc0 : 0 ≤ c) (hc : c < Q) :
    ∀ᵐ R ∂L, 0 < |R 0 1| → |R 0 1| ≤ c →
      ¬(|R 0 2| ≠ |R 1 2| ∧ min |R 0 2| |R 1 2| < |R 0 1|) := by
  have hprob := hL.prob
  obtain ⟨B, hB⟩ := hP.defect_le c hc
  have hcI : c ∈ Set.Icc 0 Q := ⟨hc0, hc.le⟩
  have mr := measurable_absEntry 0 1
  let F (m : ℕ) (R : Matrices) : ℝ := if 0 < |R 0 1| ∧ |R 0 1| ≤ c then (1 - H m |R 0 1|)⁻¹ else 0
  let G (m : ℕ) (R : Matrices) : ℝ :=
    F m R * ((|R 0 2| - |R 1 2|) * (H m |R 0 2| - H m |R 1 2|))
  have hset : MeasurableSet {R : Matrices | 0 < |R 0 1| ∧ |R 0 1| ≤ c} :=
    (measurableSet_lt measurable_const mr).inter (measurableSet_le mr measurable_const)
  have mF (m : ℕ) : Measurable (F m) := Measurable.ite hset
    (measurable_const.sub ((hC m).measH.comp mr)).inv measurable_const
  have mG (m : ℕ) : Measurable (G m) := (mF m).mul
    (((measurable_absEntry 0 2).sub (measurable_absEntry 1 2)).mul
      (((hC m).measH.comp (measurable_absEntry 0 2)).sub ((hC m).measH.comp (measurable_absEntry 1 2))))
  have hint : ∀ᶠ m in atTop, ∫⁻ R, ENNReal.ofReal (G m R) ∂L ≤ ENNReal.ofReal B := by
    filter_upwards [hB, hP.below c hc0 hc] with m h1 h2
    have hd (r : ℝ) (h3 : 0 < r ∧ r ≤ c) : 1 - H m c ≤ 1 - H m r := by
      have := hP.mono m ⟨h3.1.le, h3.2.trans hc.le⟩ hcI h3.2
      linarith
    have hpos : 0 < 1 - H m c := by linarith
    have hF0 (R : Matrices) : 0 ≤ F m R := by
      simp only [F]
      split_ifs with h3
      · exact inv_nonneg.mpr (hpos.le.trans (hd _ h3))
      · exact le_rfl
    have hF : Old 2 (F m) := by
      refine ⟨⟨mF m, (1 - H m c)⁻¹, fun R => ?_⟩, fun R R' h => ?_⟩
      · rw [abs_of_nonneg (hF0 R)]
        simp only [F]
        split_ifs with h3
        · exact inv_anti₀ hpos (hd _ h3)
        · exact inv_nonneg.mpr hpos.le
      · simp only [F, h 0 (by omega) 1 (by omega)]
    have hd2 := dissipation hQ hL hP hC m hF fun R h => by simp [F, h]
    have hB0 : 0 ≤ B := by
      have := (abs_nonneg _).trans (h1 c ⟨hc0, le_rfl⟩)
      exact nonneg_of_mul_nonneg_left this hpos
    have hle : ∫ R, G m R ∂L ≤ B := by
      change ∫ R, F m R * ((|R 0 2| - |R 1 2|) * (H m |R 0 2| - H m |R 1 2|)) ∂L ≤ B
      rw [hd2]
      have h4 := norm_integral_le_of_norm_le_const (μ := L)
        (f := fun R => F m R * defect Q (H m) (K m) |R 0 1|) (C := B)
        (Eventually.of_forall fun R => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF0 R)]
          simp only [F]
          split_ifs with h3
          · have h5 := hpos.trans_le (hd _ h3)
            rw [inv_mul_le_iff₀ h5, mul_comm]
            exact h1 _ ⟨h3.1.le, h3.2⟩
          · simpa using hB0)
      simp only [probReal_univ, mul_one] at h4
      exact (le_abs_self _).trans h4
    have hG0 : 0 ≤ᵐ[L] G m := hL.bound.mono fun R hR => by
      refine mul_nonneg (hF0 R) ?_
      have h4 : |R 0 2| ∈ Set.Icc 0 Q := ⟨abs_nonneg _, hR 0 2⟩
      have h5 : |R 1 2| ∈ Set.Icc 0 Q := ⟨abs_nonneg _, hR 1 2⟩
      rcases le_total |R 0 2| |R 1 2| with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (hP.mono m h4 h5 h))
      · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hP.mono m h5 h4 h))
    have hGi : Integrable (G m) L := by
      refine int_mul hF.1 (((measurable_absEntry 0 2).sub (measurable_absEntry 1 2)).mul
        (((hC m).measH.comp (measurable_absEntry 0 2)).sub
          ((hC m).measH.comp (measurable_absEntry 1 2)))) (C := (Q + Q) * (1 + 1))
        (hL.bound.mono fun R hR => ?_)
      obtain ⟨a1, a2⟩ := prof_mem hQ hP hC m ⟨abs_nonneg _, hR 0 2⟩
      obtain ⟨b1, b2⟩ := prof_mem hQ hP hC m ⟨abs_nonneg _, hR 1 2⟩
      rw [abs_mul]
      refine mul_le_mul ((abs_sub _ _).trans ?_) ((abs_sub _ _).trans ?_) (abs_nonneg _) (by positivity)
      · rw [abs_abs, abs_abs]; exact add_le_add (hR 0 2) (hR 1 2)
      · rw [abs_of_nonneg a1, abs_of_nonneg b1]
        exact add_le_add a2 b2
    rw [← ofReal_integral_eq_lintegral_ofReal hGi hG0]
    exact ENNReal.ofReal_le_ofReal hle
  have hfatou : ∫⁻ R, liminf (fun m => ENNReal.ofReal (G m R)) atTop ∂L ≤ ENNReal.ofReal B :=
    (lintegral_liminf_le fun m => (mG m).ennreal_ofReal).trans
      ((liminf_le_liminf hint).trans_eq (liminf_const _))
  have hfin := ae_lt_top (Measurable.liminf fun m => (mG m).ennreal_ofReal)
    (hfatou.trans_lt ENNReal.ofReal_lt_top).ne
  filter_upwards [hfin, hL.bound] with R hR hb h1 h2 h3
  refine hR.ne (Tendsto.liminf_eq (ENNReal.tendsto_ofReal_atTop.comp ?_))
  have hF (m : ℕ) : F m R = (1 - H m |R 0 1|)⁻¹ := by simp only [F, h1, h2, and_self, ite_true]
  simp only [G, hF]
  have hr : |R 0 1| < Q := h2.trans_lt hc
  rcases lt_or_gt_of_ne h3.1 with h | h
  · refine (blow_up hQ hP hC (abs_nonneg _) ?_ hr h (hb 1 2)).congr fun m => by ring
    rw [min_eq_left h.le] at h3
    exact h3.2
  · refine blow_up hQ hP hC (abs_nonneg _) ?_ hr h (hb 0 2)
    rw [min_eq_right h.le] at h3
    exact h3.2

theorem ultrametric (hQ : 0 < Q) (hL : Overlaps Q L) {g : ℝ → ℝ} {H K : ℕ → ℝ → ℝ}
    (hP : Profile Q g H K) (hC : ∀ m, Cross Q L (H m) (K m)) :
    ∀ᵐ R ∂L, ∀ i j k : ℕ, i ≠ j → i ≠ k → j ≠ k → min |R i j| |R i k| ≤ |R j k| := by
  let S : Set (ℝ × ℝ × ℝ) := {z | ¬(|z.2.1| ≠ |z.2.2| ∧ min |z.2.1| |z.2.2| < |z.1|)}
  have hS : MeasurableSet S := by
    have m1 : Measurable fun z : ℝ × ℝ × ℝ => |z.1| := measurable_abs.comp measurable_fst
    have m2 : Measurable fun z : ℝ × ℝ × ℝ => |z.2.1| := measurable_abs.comp measurable_snd.fst
    have m3 : Measurable fun z : ℝ × ℝ × ℝ => |z.2.2| := measurable_abs.comp measurable_snd.snd
    exact ((measurableSet_eq_fun m2 m3).compl.inter (measurableSet_lt (m2.min m3) m1)).compl
  have h : ∀ᵐ R ∂L, (R 0 1, R 0 2, R 1 2) ∈ S := by
    have hc (k : ℕ) : 0 ≤ Q - Q / (k + 2) ∧ Q - Q / (k + 2) < Q := by
      have h1 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have h2 : 0 < Q / (k + 2) := div_pos hQ h1
      have h3 : Q / (k + 2) ≤ Q := div_le_self hQ.le (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
      constructor <;> linarith
    have h1 := ae_all_iff.mpr fun k => no_violation hQ hL hP hC (hc k).1 (hc k).2
    filter_upwards [h1, hL.top, hL.bound] with R hR ht hb hv
    have hr0 : 0 < |R 0 1| := (le_min (abs_nonneg _) (abs_nonneg _)).trans_lt hv.2
    rcases (hb 0 1).eq_or_lt with h2 | h2
    · exact hv.1 (ht 0 1 2 h2)
    · obtain ⟨k, hk⟩ := exists_nat_gt (Q / (Q - |R 0 1|))
      refine hR k hr0 ?_ hv
      have h3 : 0 < Q - |R 0 1| := sub_pos.mpr h2
      rw [div_lt_iff₀ h3] at hk
      have h4 : Q / (k + 2) ≤ Q - |R 0 1| := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      linarith
  filter_upwards [ae_triple hL hS h] with R hR i j k hij hik hjk
  by_contra hlt
  have h1 := lt_min_iff.mp (not_le.mp hlt)
  exact hR i j k hij hik hjk ⟨h1.2.ne', by rw [min_eq_right h1.2.le]; exact h1.1⟩

end SpinGlass.Sph
