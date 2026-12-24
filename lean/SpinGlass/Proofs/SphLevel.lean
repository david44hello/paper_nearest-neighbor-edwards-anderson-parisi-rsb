-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.SphUltra

/-! The law of a new absolute overlap above the level of an old one. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Sph

variable {Q : ℝ} {L : Measure Matrices}

/-! ### Almost surely bounded functions of the matrix -/

private def Good (L : Measure Matrices) (φ : Matrices → ℝ) : Prop :=
  Measurable φ ∧ ∃ B, ∀ᵐ R ∂L, |φ R| ≤ B

private lemma Good.const (c : ℝ) : Good L fun _ => c :=
  ⟨measurable_const, |c|, Eventually.of_forall fun _ => le_rfl⟩

private lemma Good.add {φ ψ : Matrices → ℝ} (h : Good L φ) (k : Good L ψ) :
    Good L fun R => φ R + ψ R := by
  obtain ⟨h, B, hB⟩ := h
  obtain ⟨k, D, hD⟩ := k
  exact ⟨h.add k, B + D, by
    filter_upwards [hB, hD] with R h1 h2 using (abs_add_le _ _).trans (add_le_add h1 h2)⟩

private lemma Good.sub {φ ψ : Matrices → ℝ} (h : Good L φ) (k : Good L ψ) :
    Good L fun R => φ R - ψ R := by
  obtain ⟨h, B, hB⟩ := h
  obtain ⟨k, D, hD⟩ := k
  exact ⟨h.sub k, B + D, by
    filter_upwards [hB, hD] with R h1 h2 using (abs_sub _ _).trans (add_le_add h1 h2)⟩

private lemma Good.mul {φ ψ : Matrices → ℝ} (h : Good L φ) (k : Good L ψ) :
    Good L fun R => φ R * ψ R := by
  obtain ⟨h, B, hB⟩ := h
  obtain ⟨k, D, hD⟩ := k
  exact ⟨h.mul k, B * D, by
    filter_upwards [hB, hD] with R h1 h2
    rw [abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)⟩

private lemma Good.sum {s : Finset ℕ} {φ : ℕ → Matrices → ℝ} (h : ∀ l ∈ s, Good L (φ l)) :
    Good L fun R => ∑ l ∈ s, φ l R := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Good.const (L := L) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

private lemma Good.max_zero {φ : Matrices → ℝ} (h : Good L φ) :
    Good L fun R => max (φ R) 0 := by
  obtain ⟨h, B, hB⟩ := h
  exact ⟨h.max measurable_const, B, by
    filter_upwards [hB] with R h1
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans h1) ((abs_nonneg _).trans h1)⟩

private lemma Good.integrable (hL : Overlaps Q L) {φ : Matrices → ℝ} (h : Good L φ) :
    Integrable φ L := by
  have := hL.prob
  obtain ⟨h, B, hB⟩ := h
  exact Integrable.of_bound h.aestronglyMeasurable B (by simpa only [Real.norm_eq_abs] using hB)

private lemma integral_four {a b c d : Matrices → ℝ} (ia : Integrable a L) (ib : Integrable b L)
    (ic : Integrable c L) (id : Integrable d L) :
    ∫ R, a R ∂L - ∫ R, b R ∂L - ∫ R, c R ∂L + ∫ R, d R ∂L =
      ∫ R, (a R - b R - c R + d R) ∂L := by
  rw [integral_add (f := fun R => a R - b R - c R) ((ia.sub ib).sub ic) id,
    integral_sub (f := fun R => a R - b R) (ia.sub ib) ic, integral_sub ia ib]

private lemma measurable_entry (i j : ℕ) : Measurable fun R : Matrices => R i j :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

private lemma measurable_abs_entry (i j : ℕ) : Measurable fun R : Matrices => |R i j| :=
  continuous_abs.measurable.comp (measurable_entry i j)

private lemma good_old {n : ℕ} {F : Matrices → ℝ} (hF : Old n F) : Good L F :=
  ⟨hF.1.1, hF.1.2.imp fun _ h => Eventually.of_forall h⟩

private lemma good_abs (hL : Overlaps Q L) (i j : ℕ) : Good L fun R => |R i j| :=
  ⟨measurable_abs_entry i j, Q, hL.bound.mono fun R hR => by simpa only [abs_abs] using hR i j⟩

private lemma good_comp (hL : Overlaps Q L) {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hb : ∃ B, ∀ x ∈ Set.Icc 0 Q, |φ x| ≤ B) (i j : ℕ) : Good L fun R => φ |R i j| :=
  ⟨hφ.comp (measurable_abs_entry i j), hb.imp fun _ hB => hL.bound.mono fun _ hR =>
    hB _ ⟨abs_nonneg _, hR i j⟩⟩

private lemma good_H (hL : Overlaps Q L) {H K : ℝ → ℝ} (hC : Cross Q L H K) (i j : ℕ) :
    Good L fun R => H |R i j| := by
  obtain ⟨B, hB⟩ := hC.bdd
  refine good_comp hL hC.measH ⟨B, fun x hx => (hB x ⟨?_, hx.2⟩).1⟩ i j
  linarith [hx.1, hx.2]

private lemma good_K (hL : Overlaps Q L) {H K : ℝ → ℝ} (hC : Cross Q L H K) (i j : ℕ) :
    Good L fun R => K |R i j| := by
  obtain ⟨B, hB⟩ := hC.bdd
  refine good_comp hL hC.measK ⟨B, fun x hx => (hB x ⟨?_, hx.2⟩).2⟩ i j
  linarith [hx.1, hx.2]

/-! ### The sign -/

private def sg (x : ℝ) : ℝ := if x < 0 then -1 else 1

private lemma measurable_sg : Measurable sg :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const

private lemma abs_sg (x : ℝ) : |sg x| ≤ 1 := by
  unfold sg; split_ifs <;> simp

private lemma sg_mul_self (x : ℝ) : sg x * x = |x| := by
  unfold sg; split_ifs with h
  · rw [abs_of_neg h]; ring
  · rw [abs_of_nonneg (not_lt.mp h)]; ring

private lemma sg_odd {H : ℝ → ℝ} {x : ℝ} (h : H (-|x|) = -H |x|) : sg x * H x = H |x| := by
  unfold sg; split_ifs with hx
  · have : H x = -H |x| := by rw [← h, abs_of_neg hx, neg_neg]
    rw [this]; ring
  · rw [abs_of_nonneg (not_lt.mp hx)]; ring

private lemma sg_triple {a b c : ℝ} {H : ℝ → ℝ} (hH : H (-|c|) = -H |c|) (ha : a ≠ 0)
    (h : b ≠ 0 → c ≠ 0 ∧ SignType.sign c = SignType.sign a * SignType.sign b) :
    sg a * (b * H c) = |b| * H |c| := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  have hs : sg a = sg b * sg c := by
    obtain ⟨hc, hs⟩ := h hb
    rcases lt_or_gt_of_ne ha with ha | ha <;> rcases lt_or_gt_of_ne hb with hb | hb <;>
      rcases lt_or_gt_of_ne hc with hc | hc <;>
      simp [sg, ha, hb, hc, sign_neg, sign_pos, not_lt.mpr, ha.le, hb.le, hc.le] at hs ⊢
  rw [hs]
  calc sg b * sg c * (b * H c) = (sg b * b) * (sg c * H c) := by ring
    _ = _ := by rw [sg_mul_self, sg_odd hH]

private lemma old_weight {n i j : ℕ} (hi : i < n) (hj : j < n) {F : Matrices → ℝ} (hF : Old n F)
    {χ : ℝ → ℝ} (hχ : Measurable χ) (hb : ∃ B, ∀ R, |χ (R i j) * F R| ≤ B) :
    Old n fun R => χ (R i j) * F R :=
  ⟨⟨(hχ.comp (measurable_entry i j)).mul hF.1.1, hb⟩, fun R R' h => by
    simp only [h i hi j hj, hF.2 R R' h]⟩

private lemma old_weight_one {n i j : ℕ} (hi : i < n) (hj : j < n) {F : Matrices → ℝ}
    (hF : Old n F) {χ : ℝ → ℝ} (hχ : Measurable χ) (hb : ∀ x, |χ x| ≤ 1) :
    Old n fun R => χ (R i j) * F R := by
  refine old_weight hi hj hF hχ ?_
  obtain ⟨B, hB⟩ := hF.1.2
  exact ⟨B, fun R => by
    rw [abs_mul]
    calc |χ (R i j)| * |F R| ≤ 1 * |F R| := mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _)
      _ ≤ B := by rw [one_mul]; exact hB R⟩

/-! ### The identity before the limit -/

/-- The cross identity after multiplication with the sign of the old overlap. -/
private lemma cross_abs (hQ : 0 < Q) (hL : Overlaps Q L) {g : ℝ → ℝ} {H K : ℕ → ℝ → ℝ}
    (hP : Profile Q g H K) (hC : ∀ m, Cross Q L (H m) (K m)) (m : ℕ) {n i j : ℕ} (hi : i < n)
    (hj : j < n) (hij : i ≠ j) {F : Matrices → ℝ} (hF : Old n F)
    (h0 : ∀ R : Matrices, R i j = 0 → F R = 0) :
    (n : ℝ) * ∫ R, F R * (|R i n| * H m |R j n|) ∂L =
      ∫ R, F R * (Q * H m |R i j| + |R i j| - K m |R i j| +
        ∑ l ∈ ((Finset.range n).erase i).erase j, |R i l| * H m |R j l|) ∂L := by
  have hF' := old_weight_one hi hj hF measurable_sg abs_sg
  have hc := (hC m).cross n i j hi hj _ hF'
  have hs := sign_rule hQ hL hP hC
  have hji : j ∈ (Finset.range n).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_range.mpr hj⟩
  have hodd (R : Matrices) (hR : ∀ i j, |R i j| ≤ Q) (a b : ℕ) :
      H m (-|R a b|) = -H m |R a b| := (hC m).oddH _ ⟨abs_nonneg _, hR a b⟩
  have hoddK (R : Matrices) (hR : ∀ i j, |R i j| ≤ Q) (a b : ℕ) :
      K m (-|R a b|) = -K m |R a b| := (hC m).oddK _ ⟨abs_nonneg _, hR a b⟩
  have h1 : ∫ R, sg (R i j) * F R * (R i n * H m (R j n)) ∂L =
      ∫ R, F R * (|R i n| * H m |R j n|) ∂L := by
    refine integral_congr_ae ?_
    filter_upwards [hs, hL.bound] with R hs hR
    by_cases h : R i j = 0
    · simp [h0 R h]
    · rw [← sg_triple (hodd R hR j n) h
        (hs i j n hij (by omega) (by omega) h)]
      ring
  have h2 : ∫ R, sg (R i j) * F R *
      (∑ l ∈ Finset.range n, R i l * H m (R j l) - K m (R i j)) ∂L =
      ∫ R, F R * (Q * H m |R i j| + |R i j| - K m |R i j| +
        ∑ l ∈ ((Finset.range n).erase i).erase j, |R i l| * H m |R j l|) ∂L := by
    refine integral_congr_ae ?_
    filter_upwards [hs, hL.bound, hL.symm, hL.diag] with R hs hR hsym hd
    by_cases h : R i j = 0
    · simp [h0 R h]
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hi), ← Finset.add_sum_erase _ _ hji,
        hd i, hd j, hsym j i, hP.top m]
      have e1 : sg (R i j) * H m (R i j) = H m |R i j| := sg_odd (hodd R hR i j)
      have e2 : sg (R i j) * K m (R i j) = K m |R i j| := sg_odd (hoddK R hR i j)
      have e3 : sg (R i j) * R i j = |R i j| := sg_mul_self _
      have e4 : sg (R i j) * ∑ l ∈ ((Finset.range n).erase i).erase j, R i l * H m (R j l) =
          ∑ l ∈ ((Finset.range n).erase i).erase j, |R i l| * H m |R j l| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl => ?_
        simp only [Finset.mem_erase, Finset.mem_range] at hl
        exact sg_triple (hodd R hR j l) h (hs i j l hij (by omega) (by omega) h)
      rw [← e1, ← e2, ← e4, ← e3]
      ring
  rw [h1, h2] at hc
  exact hc

/-- The identity before the limit. -/
theorem level_identity (hQ : 0 < Q) (hL : Overlaps Q L) {g : ℝ → ℝ} {H K : ℕ → ℝ → ℝ}
    (hP : Profile Q g H K) (hC : ∀ m, Cross Q L (H m) (K m)) (m : ℕ) {n i j : ℕ} (hi : i < n)
    (hj : j < n) (hij : i ≠ j) {F : Matrices → ℝ} (hF : Old n F)
    (h0 : ∀ R : Matrices, R i j = 0 → F R = 0) :
    (n : ℝ) * ∫ R, F R * ((|R i n| - |R j n|) * (1 - H m |R j n|)) ∂L =
      ∫ R, F R * (defect Q (H m) (K m) |R i j| + ∑ l ∈ ((Finset.range n).erase i).erase j,
        (|R i l| - |R j l|) * (1 - H m |R j l|)) ∂L := by
  have hx := cross_abs hQ hL hP hC m hi hj hij hF h0
  have hy := diag_identity hQ hL (hC m) hj hF
  have hu := first_moment hQ hL hP hC hi hF
  have hv := first_moment hQ hL hP hC hj hF
  have gF : Good L F := good_old hF
  have gU := fun a b => good_abs hL a b
  have gH := fun a b => good_H hL (hC m) a b
  have gK := fun a b => good_K hL (hC m) a b
  have hji : j ∈ (Finset.range n).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_range.mpr hj⟩
  have hijm : i ∈ (Finset.range n).erase j :=
    Finset.mem_erase.mpr ⟨hij, Finset.mem_range.mpr hi⟩
  have i1 := (gF.mul (gU i n)).integrable hL
  have i2 := (gF.mul (gU j n)).integrable hL
  have i3 := (gF.mul ((gU i n).mul (gH j n))).integrable hL
  have i4 := (gF.mul ((gU j n).mul (gH j n))).integrable hL
  have j1 := (gF.mul ((Good.const (g 0)).add
    (Good.sum (s := (Finset.range n).erase i) fun l _ => gU i l))).integrable hL
  have j2 := (gF.mul ((Good.const (g 0)).add
    (Good.sum (s := (Finset.range n).erase j) fun l _ => gU j l))).integrable hL
  have j3 := (gF.mul (((((Good.const Q).mul (gH i j)).add (gU i j)).sub (gK i j)).add
    (Good.sum (s := ((Finset.range n).erase i).erase j)
      fun l _ => (gU i l).mul (gH j l)))).integrable hL
  have j4 := (gF.mul ((Good.const (Q * H m Q - K m Q)).add
    (Good.sum (s := (Finset.range n).erase j) fun l _ => (gU j l).mul (gH j l)))).integrable hL
  have hl : ∫ R, F R * ((|R i n| - |R j n|) * (1 - H m |R j n|)) ∂L =
      ∫ R, F R * |R i n| ∂L - ∫ R, F R * |R j n| ∂L -
        ∫ R, F R * (|R i n| * H m |R j n|) ∂L + ∫ R, F R * (|R j n| * H m |R j n|) ∂L := by
    rw [integral_four i1 i2 i3 i4]
    exact integral_congr_ae (Eventually.of_forall fun R => by ring)
  rw [hl, mul_add, mul_sub, mul_sub, hu, hv, hx, hy, integral_four j1 j2 j3 j4]
  refine integral_congr_ae ?_
  filter_upwards [hL.symm] with R hsym
  have e1 : ∑ l ∈ ((Finset.range n).erase i).erase j, (|R i l| - |R j l|) * (1 - H m |R j l|) =
      ∑ l ∈ ((Finset.range n).erase i).erase j, |R i l| -
        ∑ l ∈ ((Finset.range n).erase i).erase j, |R j l| -
        ∑ l ∈ ((Finset.range n).erase i).erase j, |R i l| * H m |R j l| +
        ∑ l ∈ ((Finset.range n).erase i).erase j, |R j l| * H m |R j l| := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [e1, ← Finset.add_sum_erase _ (fun l => |R i l|) hji,
    ← Finset.add_sum_erase _ (fun l => |R j l|) hijm,
    ← Finset.add_sum_erase _ (fun l => |R j l| * H m |R j l|) hijm,
    Finset.erase_right_comm (a := j) (b := i), hsym j i, defect, hP.top m]
  ring

/-! ### The limit -/

private lemma point_lim {g : ℝ → ℝ} {H K : ℕ → ℝ → ℝ} (hP : Profile Q g H K) {x y r : ℝ}
    (hy : y ∈ Set.Icc 0 Q) (h0 : 0 < r) (hr : r < Q) (u1 : min x y ≤ r)
    (u2 : min x r ≤ y) (u3 : min y r ≤ x) :
    Tendsto (fun m => (x - y) * (1 - H m y) / (1 - H m r)) atTop (𝓝 (max (x - r) 0)) := by
  rcases lt_trichotomy x y with h | rfl | h
  · have hxr : x = r := by
      rw [min_eq_left h.le] at u1
      rcases le_total y r with h' | h'
      · rw [min_eq_left h'] at u3; linarith
      · rw [min_eq_right h'] at u3; linarith
    subst hxr
    have := (hP.ratio x y h0 h hy.2).const_mul (x - y)
    simpa [mul_div_assoc] using this
  · rw [min_self] at u1
    simp [max_eq_right (sub_nonpos.mpr u1)]
  · have hyr : y = r := by
      rw [min_eq_right h.le] at u1
      rcases le_total x r with h' | h'
      · rw [min_eq_left h'] at u2; linarith
      · rw [min_eq_right h'] at u2; linarith
    subst hyr
    rw [max_eq_left (by linarith)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hP.below y h0.le hr] with m hm
    rw [mul_div_cancel_right₀ _ (by linarith : (1 - H m y) ≠ 0)]

private lemma point_bdd {g : ℝ → ℝ} {H K : ℕ → ℝ → ℝ} (hP : Profile Q g H K) {x y r : ℝ}
    (hx : x ∈ Set.Icc 0 Q) (hy : y ∈ Set.Icc 0 Q) (h0 : 0 < r) (hr : r < Q) (u1 : min x y ≤ r)
    (u2 : min x r ≤ y) (u3 : min y r ≤ x) {m : ℕ} (hm : H m r < 1) :
    |(x - y) * (1 - H m y) / (1 - H m r)| ≤ Q := by
  have hd : 0 < 1 - H m r := by linarith
  have hy1 : H m y ≤ 1 := by
    rw [← hP.top m]
    exact hP.mono m hy ⟨hy.1.trans hy.2, le_rfl⟩ hy.2
  have hq : x = y ∨ (1 - H m y) / (1 - H m r) ≤ 1 := by
    by_cases hxy : x = y
    · exact Or.inl hxy
    right
    rw [div_le_one hd]
    have hry : r ≤ y := by
      rcases lt_or_gt_of_ne hxy with h | h
      · rcases le_total y r with h' | h'
        · rw [min_eq_left h'] at u3; linarith
        · exact h'
      · rcases le_total x r with h' | h'
        · rw [min_eq_left h'] at u2; linarith
        · rwa [min_eq_right h'] at u2
    linarith [hP.mono m ⟨h0.le, hr.le⟩ hy hry]
  rcases hq with rfl | hq
  · simpa using hx.1.trans hx.2
  · rw [mul_div_assoc, abs_mul, abs_of_nonneg (div_nonneg (by linarith : 0 ≤ 1 - H m y) hd.le)]
    have : |x - y| ≤ Q := abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    calc |x - y| * ((1 - H m y) / (1 - H m r)) ≤ |x - y| * 1 :=
          mul_le_mul_of_nonneg_left hq (abs_nonneg _)
      _ ≤ Q := by rwa [mul_one]

/-- The claim for functions that live where the old overlap is in `(0, c]`. -/
private lemma level_mid (hQ : 0 < Q) (hL : Overlaps Q L) {g : ℝ → ℝ} {H K : ℕ → ℝ → ℝ}
    (hP : Profile Q g H K) (hC : ∀ m, Cross Q L (H m) (K m)) {n i j : ℕ} (hi : i < n)
    (hj : j < n) (hij : i ≠ j) {c : ℝ} (hc0 : 0 ≤ c) (hc : c < Q) {F : Matrices → ℝ}
    (hF : Old n F) (h0 : ∀ R : Matrices, F R ≠ 0 → 0 < |R i j| ∧ |R i j| ≤ c) :
    (n : ℝ) * ∫ R, F R * max (|R i n| - |R i j|) 0 ∂L =
      ∫ R, F R * (g |R i j| + ∑ l ∈ ((Finset.range n).erase i).erase j,
        max (|R i l| - |R i j|) 0) ∂L := by
  have := hL.prob
  obtain ⟨BF, hBF⟩ := hF.1.2
  have hBF0 : 0 ≤ BF := (abs_nonneg _).trans (hBF 0)
  obtain ⟨B, hB⟩ := hP.defect_le c hc
  have hult := ultrametric hQ hL hP hC
  -- the quotients
  let T : ℕ → ℕ → Matrices → ℝ := fun m l R =>
    (|R i l| - |R j l|) * (1 - H m |R j l|) / (1 - H m |R i j|)
  have hTlim : ∀ᵐ R ∂L, ∀ l, l ≠ i → l ≠ j → F R ≠ 0 →
      Tendsto (fun m => T m l R) atTop (𝓝 (max (|R i l| - |R i j|) 0)) ∧
        ∀ m, H m c < 1 → |T m l R| ≤ Q := by
    filter_upwards [hult, hL.bound, hL.symm] with R hu hb hs l hli hlj hFR
    obtain ⟨r0, rc⟩ := h0 R hFR
    have u1 : min |R i l| |R j l| ≤ |R i j| := by
      have := hu l i j hli hlj hij
      rwa [hs l i, hs l j] at this
    have u2 : min |R i l| |R i j| ≤ |R j l| := by
      have := hu i l j hli.symm hij hlj
      rwa [hs l j] at this
    have u3 : min |R j l| |R i j| ≤ |R i l| := by
      have := hu j l i hlj.symm hij.symm hli
      rwa [hs l i, hs j i] at this
    refine ⟨point_lim hP ⟨abs_nonneg _, hb j l⟩ r0 (rc.trans_lt hc) u1 u2 u3, fun m hm =>
      point_bdd hP ⟨abs_nonneg _, hb i l⟩ ⟨abs_nonneg _, hb j l⟩ r0 (rc.trans_lt hc) u1 u2 u3 ?_⟩
    exact (hP.mono m ⟨abs_nonneg _, hb i j⟩ ⟨hc0, hc.le⟩ rc).trans_lt hm
  have hTmeas (m l : ℕ) : Measurable (T m l) :=
    (((measurable_abs_entry i l).sub (measurable_abs_entry j l)).mul
      (measurable_const.sub ((hC m).measH.comp (measurable_abs_entry j l)))).div
      (measurable_const.sub ((hC m).measH.comp (measurable_abs_entry i j)))
  let W : ℕ → Matrices → ℝ := fun m R => defect Q (H m) (K m) |R i j| / (1 - H m |R i j|)
  have hWmeas (m : ℕ) : Measurable (W m) := by
    have h1 := (hC m).measH.comp (measurable_abs_entry i j)
    have h2 := (hC m).measK.comp (measurable_abs_entry i j)
    exact (((measurable_const.sub (measurable_abs_entry i j)).mul
      (measurable_const.sub h1)).sub (measurable_const.sub h2)).div (measurable_const.sub h1)
  have hWbdd : ∀ᶠ m in atTop, H m c < 1 ∧ ∀ R, F R ≠ 0 → |W m R| ≤ |B| := by
    filter_upwards [hB, hP.below c hc0 hc] with m hm hmc
    refine ⟨hmc, fun R hFR => ?_⟩
    obtain ⟨r0, rc⟩ := h0 R hFR
    have hd : 0 < 1 - H m |R i j| := by
      linarith [hP.mono m ⟨abs_nonneg _, rc.trans hc.le⟩ ⟨hc0, hc.le⟩ rc]
    rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
    exact (hm _ ⟨abs_nonneg _, rc⟩).trans
      (mul_le_mul_of_nonneg_right (le_abs_self B) hd.le)
  -- the identities
  have hid : ∀ᶠ m in atTop, (n : ℝ) * ∫ R, F R * T m n R ∂L =
      ∫ R, F R * (W m R + ∑ l ∈ ((Finset.range n).erase i).erase j, T m l R) ∂L := by
    filter_upwards [hP.below c hc0 hc] with m hm
    have hpos : ∀ R, F R ≠ 0 → 1 - H m c ≤ 1 - H m |R i j| := fun R hFR => by
      obtain ⟨r0, rc⟩ := h0 R hFR
      linarith [hP.mono m ⟨abs_nonneg _, rc.trans hc.le⟩ ⟨hc0, hc.le⟩ rc]
    have hFm : Old n fun R => (1 - H m |R i j|)⁻¹ * F R := by
      refine old_weight (χ := fun x => (1 - H m |x|)⁻¹) hi hj hF
        ((measurable_const.sub ((hC m).measH.comp continuous_abs.measurable)).inv)
        ⟨(1 - H m c)⁻¹ * BF, fun R => ?_⟩
      have hcp : 0 < 1 - H m c := by linarith
      by_cases hFR : F R = 0
      · rw [hFR, mul_zero, abs_zero]
        positivity
      · have h1 := hpos R hFR
        rw [abs_mul, abs_of_pos (inv_pos.mpr (hcp.trans_le h1))]
        exact mul_le_mul (inv_anti₀ hcp h1) (hBF R) (abs_nonneg _) (by positivity)
    have h := level_identity hQ hL hP hC m hi hj hij hFm fun R hR => by
      have : F R = 0 := by
        by_contra hFR
        simpa [hR] using (h0 R hFR).1
      simp [this]
    have e1 : ∀ R, (1 - H m |R i j|)⁻¹ * F R * ((|R i n| - |R j n|) * (1 - H m |R j n|)) =
        F R * T m n R := fun R => by simp only [T, div_eq_mul_inv]; ring
    have e2 : ∀ R, (1 - H m |R i j|)⁻¹ * F R * (defect Q (H m) (K m) |R i j| +
        ∑ l ∈ ((Finset.range n).erase i).erase j, (|R i l| - |R j l|) * (1 - H m |R j l|)) =
        F R * (W m R + ∑ l ∈ ((Finset.range n).erase i).erase j, T m l R) := fun R => by
      simp only [T, W, div_eq_mul_inv, ← Finset.sum_mul]; ring
    simpa only [e1, e2] using h
  have hl : Tendsto (fun m => (n : ℝ) * ∫ R, F R * T m n R ∂L) atTop
      (𝓝 ((n : ℝ) * ∫ R, F R * max (|R i n| - |R i j|) 0 ∂L)) := by
    refine Tendsto.const_mul _ (tendsto_integral_filter_of_dominated_convergence
      (fun _ => BF * Q) ?_ ?_ (integrable_const _) ?_)
    · exact Eventually.of_forall fun m => (hF.1.1.mul (hTmeas m n)).aestronglyMeasurable
    · filter_upwards [hP.below c hc0 hc] with m hm
      filter_upwards [hTlim] with R hR
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hFR : F R = 0
      · rw [hFR, abs_zero, zero_mul]; positivity
      · exact mul_le_mul (hBF R) ((hR n (by omega) (by omega) hFR).2 m hm) (abs_nonneg _) hBF0
    · filter_upwards [hTlim] with R hR
      by_cases hFR : F R = 0
      · simp [hFR]
      · exact (hR n (by omega) (by omega) hFR).1.const_mul _
  have hr : Tendsto (fun m => ∫ R, F R * (W m R +
      ∑ l ∈ ((Finset.range n).erase i).erase j, T m l R) ∂L) atTop
      (𝓝 (∫ R, F R * (g |R i j| + ∑ l ∈ ((Finset.range n).erase i).erase j,
        max (|R i l| - |R i j|) 0) ∂L)) := by
    have hmem : ∀ l ∈ ((Finset.range n).erase i).erase j, l ≠ i ∧ l ≠ j := fun l hl => by
      simp only [Finset.mem_erase] at hl
      exact ⟨hl.2.1, hl.1⟩
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ => BF * (|B| + ∑ l ∈ ((Finset.range n).erase i).erase j, Q)) ?_ ?_
      (integrable_const _) ?_
    · exact Eventually.of_forall fun m => (hF.1.1.mul ((hWmeas m).add
        (Finset.measurable_fun_sum _ fun l _ => hTmeas m l))).aestronglyMeasurable
    · filter_upwards [hWbdd] with m hm
      filter_upwards [hTlim] with R hR
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hFR : F R = 0
      · rw [hFR, abs_zero, zero_mul]
        exact mul_nonneg hBF0 (add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => hQ.le))
      · refine mul_le_mul (hBF R) ((abs_add_le _ _).trans (add_le_add (hm.2 R hFR)
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl => ?_))))
          (abs_nonneg _) hBF0
        exact (hR l (hmem l hl).1 (hmem l hl).2 hFR).2 m hm.1
    · filter_upwards [hTlim] with R hR
      by_cases hFR : F R = 0
      · simp [hFR]
      · refine Tendsto.const_mul _ (Tendsto.add ?_ (tendsto_finsetSum _ fun l hl =>
          (hR l (hmem l hl).1 (hmem l hl).2 hFR).1))
        exact hP.defect_lim _ (abs_nonneg _) ((h0 R hFR).2.trans_lt hc)
  exact tendsto_nhds_unique hl (hr.congr' (hid.mono fun m hm => hm.symm))

/-- The limit along the profile. -/
theorem level_limit (hQ : 0 < Q) (hL : Overlaps Q L) {g : ℝ → ℝ} (hg : Measurable g)
    (hgb : ∃ B, ∀ x ∈ Set.Icc 0 Q, |g x| ≤ B) (hgQ : g Q = 0) {H K : ℕ → ℝ → ℝ}
    (hP : Profile Q g H K) (hC : ∀ m, Cross Q L (H m) (K m)) {n i j : ℕ} (hi : i < n)
    (hj : j < n) (hij : i ≠ j) {F : Matrices → ℝ} (hF : Old n F) :
    (n : ℝ) * ∫ R, F R * max (|R i n| - |R i j|) 0 ∂L =
      ∫ R, F R * (g |R i j| + ∑ l ∈ (Finset.range n).erase i, max (|R i l| - |R i j|) 0) ∂L := by
  have := hL.prob
  -- the difference of the two sides
  let D : Matrices → ℝ := fun R => n * max (|R i n| - |R i j|) 0 -
    (g |R i j| + ∑ l ∈ (Finset.range n).erase i, max (|R i l| - |R i j|) 0)
  have gpos (l : ℕ) : Good L fun R => max (|R i l| - |R i j|) 0 :=
    ((good_abs hL i l).sub (good_abs hL i j)).max_zero
  have gR : Good L fun R => g |R i j| + ∑ l ∈ (Finset.range n).erase i,
      max (|R i l| - |R i j|) 0 :=
    (good_comp hL hg hgb i j).add (Good.sum fun l _ => gpos l)
  have gD : Good L D := ((Good.const (n : ℝ)).mul (gpos n)).sub gR
  have key {E : Matrices → ℝ} (gE : Good L E) :
      ∫ R, E R * D R ∂L = (n : ℝ) * ∫ R, E R * max (|R i n| - |R i j|) 0 ∂L -
        ∫ R, E R * (g |R i j| + ∑ l ∈ (Finset.range n).erase i,
          max (|R i l| - |R i j|) 0) ∂L := by
    rw [← integral_const_mul, ← integral_sub (((gE.mul (gpos n)).integrable hL).const_mul _)
      ((gE.mul gR).integrable hL)]
    exact integral_congr_ae (Eventually.of_forall fun R => by simp only [D]; ring)
  -- the three parts
  let χ₀ : ℝ → ℝ := fun x => if x = 0 then 1 else 0
  let χ : ℝ → ℝ → ℝ := fun c x => if 0 < |x| ∧ |x| ≤ c then 1 else 0
  have mχ₀ : Measurable χ₀ :=
    Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const
  have mχ (c : ℝ) : Measurable (χ c) := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_lt measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const)
  have bχ₀ (x : ℝ) : |χ₀ x| ≤ 1 := by simp only [χ₀]; split_ifs <;> simp
  have bχ (c x : ℝ) : |χ c x| ≤ 1 := by simp only [χ]; split_ifs <;> simp
  have hji : j ∈ (Finset.range n).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_range.mpr hj⟩
  have h0 : ∫ R, χ₀ (R i j) * F R * D R ∂L = 0 := by
    have hF0 := old_weight_one hi hj hF mχ₀ bχ₀
    rw [key (good_old hF0), sub_eq_zero]
    have h := first_moment hQ hL hP hC hi hF0
    have e1 : ∀ R : Matrices, χ₀ (R i j) * F R * max (|R i n| - |R i j|) 0 =
        χ₀ (R i j) * F R * |R i n| := fun R => by
      by_cases hz : R i j = 0
      · simp [hz]
      · simp [χ₀, hz]
    have e2 : ∀ R : Matrices, χ₀ (R i j) * F R * (g |R i j| +
        ∑ l ∈ (Finset.range n).erase i, max (|R i l| - |R i j|) 0) =
        χ₀ (R i j) * F R * (g 0 + ∑ l ∈ (Finset.range n).erase i, |R i l|) := fun R => by
      by_cases hz : R i j = 0
      · simp [hz]
      · simp [χ₀, hz]
    simpa only [e1, e2] using h
  have hmid (c : ℝ) (hc0 : 0 ≤ c) (hc : c < Q) : ∫ R, χ c (R i j) * F R * D R ∂L = 0 := by
    have hFc := old_weight_one hi hj hF (mχ c) (bχ c)
    rw [key (good_old hFc), sub_eq_zero,
      level_mid hQ hL hP hC hi hj hij hc0 hc hFc fun R hR => by
        by_contra h
        exact hR (by simp only [χ]; rw [ite_eq_right h, zero_mul])]
    refine integral_congr_ae (Eventually.of_forall fun R => ?_)
    simp only [← Finset.add_sum_erase _ (fun l => max (|R i l| - |R i j|) 0) hji, sub_self,
      max_self, zero_add]
  let c : ℕ → ℝ := fun k => Q - Q / (k + 2)
  have hck (k : ℕ) : 0 ≤ c k ∧ c k < Q := by
    have h2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have : Q / ((k : ℝ) + 2) ≤ Q := div_le_self hQ.le (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
    have h3 : 0 < Q / ((k : ℝ) + 2) := by positivity
    exact ⟨by simp only [c]; linarith, by simp only [c]; linarith⟩
  have hclim : Tendsto c atTop (𝓝 Q) := by
    have h1 : Tendsto (fun k : ℕ => (k : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa using (tendsto_const_nhds (x := Q)).sub (h1.const_div_atTop Q)
  have hlim : Tendsto (fun k => ∫ R, χ (c k) (R i j) * F R * D R ∂L) atTop
      (𝓝 (∫ R, (1 - χ₀ (R i j)) * F R * D R ∂L)) := by
    have gFD : Good L fun R => F R * D R := (good_old hF).mul gD
    refine tendsto_integral_of_dominated_convergence (fun R => |F R * D R|)
      (fun k => ((((mχ (c k)).comp (measurable_entry i j)).mul hF.1.1).mul
        gD.1).aestronglyMeasurable) (gFD.integrable hL).abs ?_ ?_
    · refine fun k => Eventually.of_forall fun R => ?_
      rw [Real.norm_eq_abs, mul_assoc, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (bχ _ _)
    · filter_upwards [hL.bound] with R hb
      rcases eq_or_ne (R i j) 0 with hz | hz
      · simp [χ, χ₀, hz]
      rcases (hb i j).lt_or_eq with hlt | heq
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [hclim.eventually (lt_mem_nhds hlt)] with k hk
        have : χ (c k) (R i j) = 1 := by
          simp only [χ]; rw [ite_eq_left ⟨abs_pos.mpr hz, hk.le⟩]
        simp [this, χ₀, hz]
      · have hD : D R = 0 := by
          have hm (l : ℕ) : max (|R i l| - Q) 0 = 0 :=
            max_eq_right (by linarith [hb i l])
          simp [D, hm, heq, hgQ]
        simp [hD]
  have h1 : ∫ R, (1 - χ₀ (R i j)) * F R * D R ∂L = 0 := by
    refine tendsto_nhds_unique hlim ?_
    simp only [fun k => hmid (c k) (hck k).1 (hck k).2]
    exact tendsto_const_nhds
  have gF0 : Good L fun R => χ₀ (R i j) * F R := good_old (old_weight_one hi hj hF mχ₀ bχ₀)
  have gF1 : Good L fun R => (1 - χ₀ (R i j)) * F R := by
    have h := (good_old (L := L) hF).sub gF0
    have e : (fun R => (1 - χ₀ (R i j)) * F R) = fun R => F R - χ₀ (R i j) * F R := by
      funext R; ring
    rwa [e]
  have hsum : ∫ R, F R * D R ∂L = 0 := by
    have e : ∀ R, F R * D R = χ₀ (R i j) * F R * D R + (1 - χ₀ (R i j)) * F R * D R :=
      fun R => by ring
    simp only [e]
    rw [integral_add ((gF0.mul gD).integrable hL) ((gF1.mul gD).integrable hL), h0, h1, add_zero]
  rw [key (good_old hF)] at hsum
  exact sub_eq_zero.mp hsum

end SpinGlass.Sph
