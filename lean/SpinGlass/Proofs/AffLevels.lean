-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import OAI.Probability.SphericalField.Positivity.JointLaw

/-! For exact Ghirlanda--Guerra identities the ranges of the first entry on the levels of the
second entry are ordered. Hence the conditional variances are small when there are many
levels of equal mass. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open OAI.SphericalPerceptron
namespace SpinGlass.Aff
variable {μ : Measure PairedOverlapArray} [IsProbabilityMeasure μ] {r : ℕ} {θ : ℕ → ℝ}

theorem level_order (hs : PairedSwapInvariant μ) (hGG : JointGhirlandaGuerra μ)
    (hX : ∀ᵐ Q ∂μ, ∀ n, Matrix.PosSemidef (overlapBlock id n (scalarArray Prod.fst Q)))
    (hT : ∀ᵐ Q ∂μ, ∀ n, Matrix.PosSemidef (overlapBlock id n (scalarArray Prod.snd Q)))
    (hd : ∀ᵐ Q ∂μ, ∀ i, (Q i i).1 ≤ 1 ∧ (Q i i).2 ≤ 1) (hθ : StrictMono θ)
    (hb : ∀ᵐ Q ∂μ, |(Q 0 1).1| ≤ 1) :
    ∃ t : ℕ → ℝ, Monotone t ∧ t 0 = -1 ∧ (∀ j, t j ≤ 1) ∧
      ∀ j ≤ r, ∀ᵐ Q ∂μ, (Q 0 1).2 = θ j → t j ≤ (Q 0 1).1 ∧ (Q 0 1).1 ≤ t (j + 1) := by
  have hNo := joint_gg_no_crossing μ hs hGG hX hT (hd.mono fun Q h i => (h i).1)
    (hd.mono fun Q h i => (h i).2)
  have hstar : ∀ i j, j < i → ∀ x : ℝ, (∀ᵐ Q ∂μ, (Q 0 1).2 = θ i → x ≤ (Q 0 1).1) ∨
      ∀ᵐ Q ∂μ, (Q 0 1).2 = θ j → (Q 0 1).1 < x := by
    intro i j hij x
    have h := joint_gg_crossed_regions_null μ hGG hNo {u | u.2 = θ i ∧ u.1 < x}
      {u | u.2 = θ j ∧ x ≤ u.1}
      ((measurable_snd (measurableSet_singleton (θ i))).inter
        (measurable_fst measurableSet_Iio))
      ((measurable_snd (measurableSet_singleton (θ j))).inter
        (measurable_fst measurableSet_Ici))
      (fun u hu w hw => ⟨lt_of_lt_of_le hu.2 hw.2, by
        have h1 : u.2 = θ i := hu.1
        have h2 : w.2 = θ j := hw.1
        rw [h1, h2]
        exact hθ hij⟩)
    rcases h with h | h
    · left
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with Q hQ h1
      by_contra h2
      exact hQ ⟨h1, not_le.mp h2⟩
    · right
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with Q hQ h1
      by_contra h2
      exact hQ ⟨h1, not_lt.mp h2⟩
  let E : ℕ → Set ℝ := fun j => {x | (-1 ≤ x ∧ x ≤ 1) ∧
    ∀ i, j ≤ i → i ≤ r → ∀ᵐ Q ∂μ, (Q 0 1).2 = θ i → x ≤ (Q 0 1).1}
  have hE : ∀ j, (-1 : ℝ) ∈ E j := fun j => ⟨⟨le_rfl, by norm_num⟩, fun i _ _ =>
    hb.mono fun Q h _ => (abs_le.mp h).1⟩
  have hB : ∀ j, BddAbove (E j) := fun j => ⟨1, fun x hx => hx.1.2⟩
  have hl : ∀ j, -1 ≤ sSup (E j) := fun j => le_csSup (hB j) (hE j)
  have hu : ∀ j, sSup (E j) ≤ 1 := fun j => csSup_le ⟨_, hE j⟩ fun x hx => hx.1.2
  let t : ℕ → ℝ := fun j => if j = 0 then -1 else if r < j then 1 else sSup (E j)
  have t0 : t 0 = -1 := by simp [t]
  have tbig : ∀ j, r < j → t j = 1 := fun j h => by
    have : j ≠ 0 := by omega
    simp [t, this, h]
  have tmid : ∀ j, 1 ≤ j → j ≤ r → t j = sSup (E j) := fun j h h' => by
    have h1 : j ≠ 0 := by omega
    have h2 : ¬ r < j := by omega
    simp only [t, h1, h2, if_false]
  have tl : ∀ j, -1 ≤ t j := fun j => by
    rcases Nat.eq_zero_or_pos j with h | h
    · rw [h, t0]
    · rcases lt_or_ge r j with h' | h'
      · rw [tbig j h']; norm_num
      · rw [tmid j h h']; exact hl j
  have tu : ∀ j, t j ≤ 1 := fun j => by
    rcases Nat.eq_zero_or_pos j with h | h
    · rw [h, t0]; norm_num
    · rcases lt_or_ge r j with h' | h'
      · rw [tbig j h']
      · rw [tmid j h h']; exact hu j
  refine ⟨t, monotone_nat_of_le_succ fun j => ?_, t0, tu, fun j hj => ?_⟩
  · rcases Nat.eq_zero_or_pos j with h | h
    · rw [h, t0]; exact tl _
    · rcases lt_or_ge r (j + 1) with h' | h'
      · rw [tbig _ h']; exact tu j
      · rw [tmid j h (by omega), tmid (j + 1) (by omega) h']
        exact csSup_le_csSup (hB _) ⟨_, hE j⟩ fun x hx =>
          ⟨hx.1, fun i h1 h2 => hx.2 i (by omega) h2⟩
  · have hlow : ∀ᵐ Q ∂μ, (Q 0 1).2 = θ j → t j ≤ (Q 0 1).1 := by
      rcases Nat.eq_zero_or_pos j with h | h
      · rw [h, t0]
        exact hb.mono fun Q h _ => (abs_le.mp h).1
      · have h1 : ∀ n : ℕ, ∀ᵐ Q ∂μ, (Q 0 1).2 = θ j → t j - 1 / ((n : ℝ) + 1) ≤ (Q 0 1).1 := by
          intro n
          have hn : 0 < 1 / ((n : ℝ) + 1) := by positivity
          obtain ⟨x, hx, hlt⟩ := exists_lt_of_lt_csSup ⟨_, hE j⟩
            (show t j - 1 / ((n : ℝ) + 1) < sSup (E j) by rw [← tmid j h hj]; linarith)
          exact (hx.2 j le_rfl hj).mono fun Q h2 h3 => hlt.le.trans (h2 h3)
        filter_upwards [ae_all_iff.mpr h1] with Q hQ h2
        by_contra h3
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (not_le.mp h3))
        linarith [hQ n h2]
    have hupp : ∀ᵐ Q ∂μ, (Q 0 1).2 = θ j → (Q 0 1).1 ≤ t (j + 1) := by
      rcases lt_or_ge r (j + 1) with h | h
      · rw [tbig _ h]
        exact hb.mono fun Q h _ => (abs_le.mp h).2
      · have h1 : ∀ n : ℕ, ∀ᵐ Q ∂μ, (Q 0 1).2 = θ j →
            (Q 0 1).1 ≤ t (j + 1) + 1 / ((n : ℝ) + 1) := by
          intro n
          have hn : 0 < 1 / ((n : ℝ) + 1) := by positivity
          rcases lt_or_ge 1 (t (j + 1) + 1 / ((n : ℝ) + 1)) with h2 | h2
          · exact hb.mono fun Q h _ => (abs_le.mp h).2.trans h2.le
          · have h3 : t (j + 1) + 1 / ((n : ℝ) + 1) ∉ E (j + 1) := fun h4 => by
              have := le_csSup (hB _) h4
              rw [← tmid (j + 1) (by omega) h] at this
              linarith
            have h4 : ∃ i, j + 1 ≤ i ∧ i ≤ r ∧ ¬ ∀ᵐ Q ∂μ, (Q 0 1).2 = θ i →
                t (j + 1) + 1 / ((n : ℝ) + 1) ≤ (Q 0 1).1 := by
              by_contra h5
              push Not at h5
              exact h3 ⟨⟨by linarith [tl (j + 1)], h2⟩, h5⟩
            obtain ⟨i, hi, _, h5⟩ := h4
            exact ((hstar i j (by omega) _).resolve_left h5).mono fun Q h6 h7 => (h6 h7).le
        filter_upwards [ae_all_iff.mpr h1] with Q hQ h2
        by_contra h3
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (not_le.mp h3))
        linarith [hQ n h2]
    filter_upwards [hlow, hupp] with Q h1 h2 h3
    exact ⟨h1 h3, h2 h3⟩

/-- The variance on one level. -/
private lemma one_level {a b y : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hmass : μ.real {Q | (Q 0 1).2 = y} = 1 / ((r : ℝ) + 1))
    (h : ∀ᵐ Q ∂μ, (Q 0 1).2 = y → a ≤ (Q 0 1).1 ∧ (Q 0 1).1 ≤ b) :
    ∫ Q, (if (Q 0 1).2 = y then (Q 0 1).1 ^ 2 else 0) ∂μ -
      (r + 1) * (∫ Q, (if (Q 0 1).2 = y then (Q 0 1).1 else 0) ∂μ) ^ 2 ≤
      (b - a) / 2 * (1 / ((r : ℝ) + 1)) := by
  have hm1 : Measurable fun Q : PairedOverlapArray => (Q 0 1).1 :=
    measurable_fst.comp ((measurable_pi_apply 1).comp (measurable_pi_apply 0))
  have hm2 : Measurable fun Q : PairedOverlapArray => (Q 0 1).2 :=
    measurable_snd.comp ((measurable_pi_apply 1).comp (measurable_pi_apply 0))
  have hA : MeasurableSet {Q : PairedOverlapArray | (Q 0 1).2 = y} :=
    hm2 (measurableSet_singleton y)
  have hint : ∀ f : ℝ → ℝ, Measurable f → (∀ x, -1 ≤ x → x ≤ 1 → |f x| ≤ 1) →
      Integrable (fun Q : PairedOverlapArray => if (Q 0 1).2 = y then f (Q 0 1).1 else 0) μ := by
    intro f hf hf1
    refine Integrable.of_bound (C := 1)
      (Measurable.ite hA (hf.comp hm1) measurable_const).aestronglyMeasurable ?_
    filter_upwards [h] with Q hQ
    split_ifs with h1
    · exact hf1 _ (ha.trans (hQ h1).1) ((hQ h1).2.trans hb)
    · simp
  have i0 := hint (fun _ => 1) measurable_const (fun _ _ _ => by simp)
  have i1 := hint (fun x => x) measurable_id (fun x h1 h2 => abs_le.mpr ⟨h1, h2⟩)
  have i2 := hint (fun x => x ^ 2) (by fun_prop) (fun x h1 h2 => by
    rw [abs_of_nonneg (sq_nonneg x)]; nlinarith)
  have e0 : ∫ Q : PairedOverlapArray, (if (Q 0 1).2 = y then (1 : ℝ) else 0) ∂μ =
      1 / ((r : ℝ) + 1) := by
    rw [← hmass, ← integral_indicator_one hA]
    exact integral_congr_ae (Filter.Eventually.of_forall fun Q => by
      by_cases h1 : (Q 0 1).2 = y <;> simp [Set.indicator, h1])
  set z := (a + b) / 2 with hz
  have key : ∫ Q : PairedOverlapArray, ((if (Q 0 1).2 = y then (Q 0 1).1 ^ 2 else 0) -
      2 * z * (if (Q 0 1).2 = y then (Q 0 1).1 else 0) +
      z ^ 2 * (if (Q 0 1).2 = y then (1 : ℝ) else 0)) ∂μ ≤
      ∫ Q : PairedOverlapArray, (b - a) / 2 * (if (Q 0 1).2 = y then (1 : ℝ) else 0) ∂μ := by
    refine integral_mono_ae ((i2.sub (i1.const_mul _)).add (i0.const_mul _)) (i0.const_mul _) ?_
    filter_upwards [h] with Q hQ
    split_ifs with h1
    · obtain ⟨h2, h3⟩ := hQ h1
      have h4 : (b - a) / 2 ≤ 1 := by linarith
      have h5 : 0 ≤ (b - a) / 2 := by linarith
      have h6 : ((Q 0 1).1 - z) ^ 2 ≤ ((b - a) / 2) ^ 2 := by
        apply sq_le_sq'
        · rw [hz]; linarith
        · rw [hz]; linarith
      nlinarith
    · simp
  have i21 : Integrable (fun Q : PairedOverlapArray => (if (Q 0 1).2 = y then (Q 0 1).1 ^ 2 else 0) -
      2 * z * (if (Q 0 1).2 = y then (Q 0 1).1 else 0)) μ := i2.sub (i1.const_mul _)
  rw [integral_add i21 (i0.const_mul _), integral_sub i2 (i1.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, e0] at key
  generalize (∫ Q : PairedOverlapArray, (if (Q 0 1).2 = y then (Q 0 1).1 else 0) ∂μ) = A at *
  generalize (∫ Q : PairedOverlapArray, (if (Q 0 1).2 = y then (Q 0 1).1 ^ 2 else 0) ∂μ) = B at *
  have hr : (0 : ℝ) < r + 1 := by positivity
  have h1 : 0 ≤ (r + 1) * (A - z * (1 / ((r : ℝ) + 1))) ^ 2 := by positivity
  have h2 : (r + 1) * (A - z * (1 / ((r : ℝ) + 1))) ^ 2 =
      (r + 1) * A ^ 2 - 2 * z * A + z ^ 2 * (1 / ((r : ℝ) + 1)) := by
    field_simp
    ring
  linarith

theorem level_variance {t : ℕ → ℝ} (ht : Monotone t) (h0 : t 0 = -1) (h1 : ∀ j, t j ≤ 1)
    (hmass : ∀ j ≤ r, μ.real {Q | (Q 0 1).2 = θ j} = 1 / ((r : ℝ) + 1))
    (h : ∀ j ≤ r, ∀ᵐ Q ∂μ, (Q 0 1).2 = θ j → t j ≤ (Q 0 1).1 ∧ (Q 0 1).1 ≤ t (j + 1)) :
    ∑ j ∈ Finset.range (r + 1), (∫ Q, (if (Q 0 1).2 = θ j then (Q 0 1).1 ^ 2 else 0) ∂μ -
      (r + 1) * (∫ Q, (if (Q 0 1).2 = θ j then (Q 0 1).1 else 0) ∂μ) ^ 2) ≤ 4 / ((r : ℝ) + 1) := by
  have htl : ∀ j, -1 ≤ t j := fun j => h0 ▸ ht (Nat.zero_le j)
  calc _ ≤ ∑ j ∈ Finset.range (r + 1), (t (j + 1) - t j) / 2 * (1 / ((r : ℝ) + 1)) :=
        Finset.sum_le_sum fun j hj => by
          have hj' : j ≤ r := by simpa [Nat.lt_succ_iff] using hj
          exact one_level (htl j) (ht (Nat.le_succ j)) (h1 _) (hmass j hj') (h j hj')
    _ = (t (r + 1) - t 0) / 2 * (1 / ((r : ℝ) + 1)) := by
        rw [← Finset.sum_mul, ← Finset.sum_div, Finset.sum_range_sub]
    _ ≤ 4 * (1 / ((r : ℝ) + 1)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        linarith [h1 (r + 1)]
    _ = 4 / ((r : ℝ) + 1) := by ring

end SpinGlass.Aff
