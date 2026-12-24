-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.GapOrder

/-! Norms and distances of the paths of (5.2). -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass.Gap

variable {a : ℝ → ℝ} {v w : ℝ}

/-- A function that equals `g (2 s)` below time `1/2` and `k` afterwards. -/
theorem half_integral {g : ℝ → ℝ} (hg : IntegrableOn g unitTime) (k : ℝ) :
    IntegrableOn (fun s => if s < 1 / 2 then g (2 * s) else k) unitTime ∧
    ∫ s in unitTime, (if s < 1 / 2 then g (2 * s) else k) =
      (∫ s in unitTime, g s) / 2 + k / 2 := by
  have h1 : unitTime.indicator (fun s => if s < 1 / 2 then g (2 * s) else k) = fun s =>
      unitTime.indicator g (2 * s) + (Ico (1 / 2 : ℝ) 1).indicator (fun _ => k) s := by
    funext s
    by_cases h2 : s < 1 / 2
    · by_cases h3 : 0 ≤ s
      · rw [indicator_of_mem (show s ∈ unitTime from ⟨h3, by linarith⟩),
          indicator_of_mem (show 2 * s ∈ unitTime from ⟨by linarith, by linarith⟩),
          indicator_of_notMem (fun h4 => absurd h4.1 (not_le.mpr h2)), ite_eq_left h2, add_zero]
      · rw [indicator_of_notMem (fun h4 => h3 h4.1),
          indicator_of_notMem (fun h4 => h3 (by linarith [h4.1])),
          indicator_of_notMem (fun h4 => absurd h4.1 (not_le.mpr h2)), add_zero]
    · by_cases h3 : s < 1
      · rw [indicator_of_mem (show s ∈ unitTime from ⟨by linarith, h3⟩),
          indicator_of_notMem (fun h4 => by linarith [h4.2] : 2 * s ∉ unitTime),
          indicator_of_mem (show s ∈ Ico (1 / 2 : ℝ) 1 from ⟨not_lt.mp h2, h3⟩),
          ite_eq_right h2, zero_add]
      · rw [indicator_of_notMem (fun h4 => h3 h4.2),
          indicator_of_notMem (fun h4 => by linarith [h4.2] : 2 * s ∉ unitTime),
          indicator_of_notMem (fun h4 => h3 h4.2), add_zero]
  have hi1 : Integrable (unitTime.indicator g) := hg.integrable_indicator unitTime_meas
  have hi2 : Integrable fun s => unitTime.indicator g (2 * s) := hi1.comp_mul_left' two_ne_zero
  have hi3 : Integrable ((Ico (1 / 2 : ℝ) 1).indicator fun _ => k) :=
    (integrable_indicator_iff measurableSet_Ico).mpr (integrable_const _)
  constructor
  · rw [← integrable_indicator_iff unitTime_meas, h1]
    exact hi2.add hi3
  · rw [← integral_indicator unitTime_meas, h1, integral_add hi2 hi3,
      Measure.integral_comp_mul_left (unitTime.indicator g) 2, integral_indicator unitTime_meas,
      integral_indicator measurableSet_Ico, setIntegral_const,
      Real.volume_real_Ico_of_le (by norm_num), abs_of_pos (by norm_num)]
    simp only [smul_eq_mul]
    ring

theorem pairPath_apply {s : ℝ} (hs : s ∈ unitTime) (t : ℝ) :
    pairPath a v t s = sym2 (diagAt a |v| t s) (sg v * offAt a |v| t s) := by
  rw [pairPath, indicator_of_mem hs]

theorem pairPath_l2 (ha : IsQuant a) (hv : |v| ≤ 1) : L2P (pairPath a v |v|) :=
  (box_qinf (pairPath_box ha hv).1 (pairPath_box ha hv).2).l2

theorem dotM_sym2 (b e : ℝ) : dotM (sym2 b e) (sym2 b e) = 2 * b ^ 2 + 2 * e ^ 2 := by
  simp [dotM, sym2, Fin.sum_univ_two]; ring

theorem sg_mul_sg (v : ℝ) : sg v * sg v = 1 := by unfold sg; split_ifs <;> norm_num

theorem sg_abs (v : ℝ) : sg v * |v| = v := by
  unfold sg; split_ifs with h
  · rw [abs_of_nonneg h, one_mul]
  · rw [abs_of_neg (not_le.mp h)]; ring

theorem quant_double (ha : IsQuant a) {s : ℝ} (hs : s ∈ unitTime) (h : s < 1 / 2) :
    0 ≤ a s ∧ a s ≤ a (2 * s) ∧ a (2 * s) ≤ 1 := by
  have h2 : 2 * s ∈ unitTime := ⟨by linarith [hs.1], by linarith⟩
  exact ⟨(ha.mem s hs).1, ha.mono hs h2 (by linarith [hs.1]), (ha.mem _ h2).2⟩

/-- Bounded functions of the quantile function are integrable. -/
theorem quant_integrable (ha : IsQuant a) {F : ℝ → ℝ} (hF : Continuous F) :
    IntegrableOn (fun s => F (a s)) unitTime := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hF.continuousOn
  refine Integrable.of_bound (hF.measurable.comp_aemeasurable
    (aemeasurable_restrict_of_monotoneOn unitTime_meas ha.mono)).aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem unitTime_meas] with s hs
  exact hC _ (ha.mem s hs)

theorem pairPath_sq (ha : IsQuant a) (hv : |v| ≤ 1) :
    pair (pairPath a v |v|) (pairPath a v |v|) = 2 * sqInt a + 2 * v ^ 2 := by
  have hw : 0 ≤ |v| := abs_nonneg v
  have hF := quant_integrable ha (F := fun x => min |v| x ^ 2) (by fun_prop)
  have hA := quant_integrable ha (F := fun x => x ^ 2) (by fun_prop)
  obtain ⟨h1, h2⟩ := half_integral hF (|v| ^ 2)
  have h3 : ∀ s ∈ unitTime, dotM (pairPath a v |v| s) (pairPath a v |v| s) =
      4 * (if s < 1 / 2 then min |v| (a (2 * s)) ^ 2 else |v| ^ 2) + 2 * a s ^ 2 -
        2 * min |v| (a s) ^ 2 := fun s hs => by
    rw [pairPath_apply hs, dotM_sym2, mul_pow, sq (sg v), sg_mul_sg, one_mul, diagAt, offAt]
    split_ifs with h
    · obtain ⟨h4, h5, h6⟩ := quant_double ha hs h
      rcases le_total (a s) |v| with h7 | h7
      · rw [max_eq_left h7, min_eq_right h7, min_comm (a (2 * s))]; ring
      · rw [max_eq_right h7, min_eq_left h7, min_eq_right h5, min_eq_left (h7.trans h5)]; ring
    · rcases le_total (a s) |v| with h7 | h7
      · rw [max_eq_left h7, min_eq_right h7]; ring
      · rw [max_eq_right h7, min_eq_left h7]; ring
  have i1 := integral_sub ((h1.const_mul 4).add (hA.const_mul 2)) (hF.const_mul 2)
  have i2 := integral_add (h1.const_mul 4) (hA.const_mul 2)
  simp only [Pi.add_apply] at i1
  rw [pair, setIntegral_congr_fun unitTime_meas h3, i1, i2, integral_const_mul,
    integral_const_mul, integral_const_mul, h2, sqInt, sq_abs]
  ring

private theorem dist_aux (ha : IsQuant a) (hv : |v| ≤ 1) (hw : |w| ≤ 1) (hwv : |w| ≤ |v|) :
    pair (pairPath a v |v| - pairPath a w |w|) (pairPath a v |v| - pairPath a w |w|) ≤
      2 * (v - w) ^ 2 := by
  have hv0 : 0 ≤ |v| := abs_nonneg v
  have hw0 : 0 ≤ |w| := abs_nonneg w
  set E : ℝ := if sg v = sg w then 0 else 4 * |v| * |w| with hE
  have hE1 : (v - w) ^ 2 = (|v| - |w|) ^ 2 + E := by
    have h1 := sg_abs v
    have h2 := sg_abs w
    have h5 : v * w = sg v * sg w * (|v| * |w|) := by
      calc v * w = (sg v * |v|) * (sg w * |w|) := by rw [h1, h2]
        _ = _ := by ring
    have h6 := sq_abs v
    have h7 := sq_abs w
    rw [hE]
    split_ifs with h
    · rw [h, sg_mul_sg, one_mul] at h5
      linear_combination -h6 - h7 - 2 * h5
    · have h3 : sg v * sg w = -1 := by
        revert h; unfold sg; split_ifs <;> norm_num
      rw [h3] at h5
      linear_combination -h6 - h7 - 2 * h5
  have hE2 : ∀ x y : ℝ, 0 ≤ x → x ≤ |v| → 0 ≤ y → y ≤ |w| →
      (sg v * x - sg w * y) ^ 2 ≤ (x - y) ^ 2 + E := fun x y hx hx' hy hy' => by
    rw [hE]
    split_ifs with h
    · rw [h]
      have h4 : (sg w * x - sg w * y) ^ 2 = (x - y) ^ 2 := by
        linear_combination (x - y) ^ 2 * sg_mul_sg w
      rw [h4, add_zero]
    · have h3 : sg v * sg w = -1 := by
        revert h; unfold sg; split_ifs <;> norm_num
      have h4 : (sg v * x - sg w * y) ^ 2 = (x - y) ^ 2 + 4 * (x * y) := by
        linear_combination x ^ 2 * sg_mul_sg v + y ^ 2 * sg_mul_sg w - 2 * x * y * h3
      have h5 : x * y ≤ |v| * |w| := mul_le_mul hx' hy' hy hv0
      rw [h4]; linarith
  have hF := quant_integrable ha (F := fun x => (min |v| x - min |w| x) ^ 2) (by fun_prop)
  obtain ⟨h1, h2⟩ := half_integral hF ((|v| - |w|) ^ 2)
  have hL := (pairPath_l2 ha hv).sub (pairPath_l2 ha hw)
  have h3 : ∀ s ∈ unitTime, dotM ((pairPath a v |v| - pairPath a w |w|) s)
      ((pairPath a v |v| - pairPath a w |w|) s) ≤
      4 * (if s < 1 / 2 then (min |v| (a (2 * s)) - min |w| (a (2 * s))) ^ 2
        else (|v| - |w|) ^ 2) - 2 * (min |v| (a s) - min |w| (a s)) ^ 2 + 2 * E := fun s hs => by
    rw [Pi.sub_apply, pairPath_apply hs, pairPath_apply hs, sym2_sub, dotM_sym2]
    unfold diagAt offAt
    have h0 := (ha.mem s hs).1
    split_ifs with h
    · obtain ⟨h4, h5, h6⟩ := quant_double ha hs h
      have h7 := hE2 (min |v| (a (2 * s))) (min |w| (a (2 * s))) (le_min hv0 (h4.trans h5))
        (min_le_left _ _) (le_min hw0 (h4.trans h5)) (min_le_left _ _)
      have h8 : ∀ x, min (a (2 * s)) (max x (a s)) = min x (a (2 * s)) + a s - min x (a s) :=
        fun x => by
          rcases le_total (a s) x with h9 | h9
          · rw [max_eq_left h9, min_eq_right h9, min_comm]; ring
          · rw [max_eq_right h9, min_eq_left h9, min_eq_right h5, min_eq_left (h9.trans h5)]; ring
      rw [h8, h8]
      -- the increments of `x ↦ min p x - min r x`
      have h10 : 0 ≤ min |v| (a s) - min |w| (a s) := sub_nonneg.mpr (min_le_min_right _ hwv)
      have h11 : min |v| (a s) - min |w| (a s) ≤ min |v| (a (2 * s)) - min |w| (a (2 * s)) := by
        rcases le_total (a s) |w| with h12 | h12
        · rw [min_eq_right h12, min_eq_right (h12.trans hwv), sub_self]
          exact sub_nonneg.mpr (min_le_min_right _ hwv)
        · rw [min_eq_left h12, min_eq_left (h12.trans h5)]
          linarith [min_le_min_left |v| h5]
      nlinarith [mul_nonneg h10 (sub_nonneg.mpr h11)]
    · have h7 := hE2 |v| |w| hv0 le_rfl hw0 le_rfl
      have h8 : ∀ x, max x (a s) = x + a s - min x (a s) := fun x => by
        linarith [max_add_min x (a s)]
      rw [h8, h8]
      have h10 : 0 ≤ min |v| (a s) - min |w| (a s) := sub_nonneg.mpr (min_le_min_right _ hwv)
      have h11 : min |v| (a s) - min |w| (a s) ≤ |v| - |w| := by
        rcases le_total (a s) |w| with h12 | h12
        · rw [min_eq_right h12, min_eq_right (h12.trans hwv), sub_self]; linarith
        · rw [min_eq_left h12]; linarith [min_le_left |v| (a s)]
      nlinarith [mul_nonneg h10 (sub_nonneg.mpr h11)]
  have h4 := setIntegral_mono_on (dotM_integrable hL hL)
    (((h1.const_mul 4).sub (hF.const_mul 2)).add (integrable_const (2 * E))) unitTime_meas h3
  refine h4.trans (le_of_eq ?_)
  have i1 := integral_add ((h1.const_mul 4).sub (hF.const_mul 2))
    (integrable_const (μ := volume.restrict unitTime) (2 * E))
  have i2 := integral_sub (h1.const_mul 4) (hF.const_mul 2)
  simp only [Pi.sub_apply] at i1
  simp only [Pi.sub_apply, Pi.add_apply]
  rw [i1, i2, integral_const_mul, integral_const_mul, h2, integral_const, hE1]
  simp
  ring

theorem pairPath_dist (ha : IsQuant a) (hv : |v| ≤ 1) (hw : |w| ≤ 1) :
    pair (pairPath a v |v| - pairPath a w |w|) (pairPath a v |v| - pairPath a w |w|) ≤
      2 * (v - w) ^ 2 := by
  rcases le_total |w| |v| with h | h
  · exact dist_aux ha hv hw h
  · have h1 := dist_aux ha hw hv h
    rw [← normTwo_sq, normTwo_sub_comm, normTwo_sq, sub_sq_comm] at h1
    exact h1

/-- Diagonal and off-diagonal of the tail move in the same direction as those of the path. -/
theorem tail_mono (ha : IsQuant a) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : |v| ≤ |w| → x ≤ y) (h' : |w| ≤ |v| → y ≤ x) :
    0 ≤ pair (pairPath a v |v| - pairPath a w |w|) (tailOf x v - tailOf y w) := by
  refine setIntegral_nonneg unitTime_meas fun s hs => ?_
  by_cases h1 : s < 1 / 2
  · have h2 : (tailOf x v - tailOf y w) s = 0 := by
      rw [Pi.sub_apply, tailOf, tailOf, indicator_of_notMem fun h3 => absurd h3.1 (not_le.mpr h1),
        indicator_of_notMem fun h3 => absurd h3.1 (not_le.mpr h1), sub_zero]
    rw [h2, dotM_zero_right]
  · have h2 : s ∈ Ico (1 / 2 : ℝ) 1 := ⟨not_lt.mp h1, hs.2⟩
    rw [Pi.sub_apply, Pi.sub_apply, pairPath_apply hs, pairPath_apply hs, tailOf, tailOf,
      indicator_of_mem h2, indicator_of_mem h2, sym2_sub, sym2_sub]
    unfold diagAt offAt
    rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h1, ite_eq_right h1, sg_abs, sg_abs]
    have h3 : dotM (sym2 (max |v| (a s) - max |w| (a s)) (v - w))
        (sym2 (x - y) (sg v * x - sg w * y)) =
        2 * ((max |v| (a s) - max |w| (a s)) * (x - y)) +
          2 * ((v - w) * (sg v * x - sg w * y)) := by
      simp [dotM, sym2, Fin.sum_univ_two]; ring
    rw [h3]
    have h4 : 0 ≤ (max |v| (a s) - max |w| (a s)) * (x - y) := by
      rcases le_total |v| |w| with h5 | h5
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (max_le_max_right _ h5))
          (sub_nonpos.mpr (h h5))
      · exact mul_nonneg (sub_nonneg.mpr (max_le_max_right _ h5)) (sub_nonneg.mpr (h' h5))
    have h6 : 0 ≤ (v - w) * (sg v * x - sg w * y) := by
      unfold sg
      split_ifs with h7 h8 h8
      · rw [abs_of_nonneg h7, abs_of_nonneg h8] at h h'
        rcases le_total v w with h9 | h9
        · nlinarith [h h9]
        · nlinarith [h' h9]
      · nlinarith [not_le.mp h8]
      · nlinarith [not_le.mp h7]
      · rw [abs_of_neg (not_le.mp h7), abs_of_neg (not_le.mp h8)] at h h'
        rcases le_total v w with h9 | h9
        · nlinarith [h' (by linarith)]
        · nlinarith [h (by linarith)]
    linarith

theorem pairPath_tail {t : ℝ} (ht : t = |v| ∨ |v| ≤ t ∧ ∀ s ∈ unitTime, a s ≤ |v|) :
    pairPath a v t = pairPath a v |v| + tailOf (t - |v|) v := by
  funext s
  rw [Pi.add_apply]
  by_cases hs : s ∈ unitTime
  · rw [pairPath_apply hs, pairPath_apply hs]
    by_cases h1 : s < 1 / 2
    · rw [tailOf, indicator_of_notMem fun h3 => absurd h3.1 (not_le.mpr h1), add_zero]
      simp only [diagAt, offAt, ite_eq_left h1]
    · have h2 : s ∈ Ico (1 / 2 : ℝ) 1 := ⟨not_lt.mp h1, hs.2⟩
      rw [tailOf, indicator_of_mem h2]
      simp only [diagAt, offAt, ite_eq_right h1]
      have h3 : max t (a s) = max |v| (a s) + (t - |v|) := by
        rcases ht with h | h
        · rw [h]; ring
        · rw [max_eq_left (h.2 s hs), max_eq_left ((h.2 s hs).trans h.1)]; ring
      rw [h3]
      ext i j; fin_cases i <;> fin_cases j <;> simp [sym2] <;> ring
  · have h2 : s ∉ Ico (1 / 2 : ℝ) 1 := fun h => hs ⟨by linarith [h.1], h.2⟩
    rw [pairPath, pairPath, tailOf, indicator_of_notMem hs, indicator_of_notMem hs,
      indicator_of_notMem h2, add_zero]

/-- Pairing with the tail when the scalar path is below `|v|`. -/
theorem pair_tail (x : ℝ) (h : ∀ s ∈ unitTime, a s ≤ |v|) :
    pair (pairPath a v |v|) (tailOf x v) = 2 * |v| * x := by
  have h1 : ∀ s ∈ unitTime, dotM (pairPath a v |v| s) (tailOf x v s) =
      (Ico (1 / 2 : ℝ) 1).indicator (fun _ => 4 * |v| * x) s := fun s hs => by
    by_cases h2 : s ∈ Ico (1 / 2 : ℝ) 1
    · rw [pairPath_apply hs, tailOf, indicator_of_mem h2, indicator_of_mem h2]
      simp only [diagAt, offAt, ite_eq_right (not_lt.mpr h2.1), max_eq_left (h s hs)]
      simp [dotM, sym2, Fin.sum_univ_two]
      linear_combination (2 * |v| * x) * sg_mul_sg v
    · rw [tailOf, indicator_of_notMem h2, indicator_of_notMem h2, dotM_zero_right]
  have h6 : unitTime ∩ Ico (1 / 2 : ℝ) 1 = Ico (1 / 2) 1 :=
    inter_eq_right.mpr fun s hs => ⟨by linarith [hs.1], hs.2⟩
  rw [pair, setIntegral_congr_fun unitTime_meas h1, setIntegral_indicator measurableSet_Ico, h6,
    setIntegral_const, Real.volume_real_Ico_of_le (by norm_num)]
  simp only [smul_eq_mul]; ring

end SpinGlass.Gap
