-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.GapDefs

/-! The paths of (5.2) are ordered. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass.Gap

theorem sym2_psd {b e : ℝ} : (sym2 b e).PosSemidef ↔ |e| ≤ b := by
  have hf : ∀ x : Vec 2, dotM (sym2 b e) (outer x x) =
      b * (x 0 ^ 2 + x 1 ^ 2) + 2 * e * (x 0 * x 1) := fun x => by
    simp [dotM, sym2, outer, Fin.sum_univ_two]; ring
  rw [psd_iff]
  constructor
  · rintro ⟨-, h⟩
    have h1 := h (WithLp.toLp 2 ![1, 1])
    have h2 := h (WithLp.toLp 2 ![1, -1])
    rw [hf] at h1 h2
    norm_num at h1 h2
    rw [abs_le]; constructor <;> linarith
  · intro h
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, fun x => ?_⟩
    rw [hf]
    obtain ⟨h1, h2⟩ := abs_le.mp h
    nlinarith [mul_nonneg (by linarith : 0 ≤ b + e) (sq_nonneg (x 0 + x 1)),
      mul_nonneg (by linarith : 0 ≤ b - e) (sq_nonneg (x 0 - x 1))]

theorem sym2_sub (b e b' e' : ℝ) : sym2 b e - sym2 b' e' = sym2 (b - b') (e - e') := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sym2]

theorem sym2_continuous : Continuous fun z : ℝ × ℝ => sym2 z.1 z.2 := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [sym2] <;> fun_prop

theorem abs_sg_mul (v x : ℝ) : |sg v * x| = |x| := by
  unfold sg; split_ifs <;> simp

theorem onePath_ordered {a : ℝ → ℝ} (ha : IsQuant a) {κ : ℝ} (hκ : 0 ≤ κ) :
    OrderedPath (onePath fun s => κ * a s) := by
  refine ⟨fun s hs => indicator_of_notMem hs _, fun s hs => ⟨?_, ?_⟩, fun s hs r hr hsr => ?_⟩
  · have h1 : ContinuousWithinAt (fun s => (κ * a s) • (1 : Mat 1)) (Ici s) s :=
      ((ha.right s hs).const_mul κ).smul continuousWithinAt_const
    refine h1.congr_of_eventuallyEq ?_ (indicator_of_mem hs _)
    filter_upwards [Ico_mem_nhdsGE hs.2] with r hr
    exact indicator_of_mem (show r ∈ unitTime from ⟨hs.1.trans hr.1, hr.2⟩) _
  · rw [onePath, indicator_of_mem hs]
    exact Matrix.PosSemidef.one.smul (mul_nonneg hκ (ha.mem s hs).1)
  · have h1 : onePath (fun s => κ * a s) r - onePath (fun s => κ * a s) s =
        (κ * (a r - a s)) • (1 : Mat 1) := by
      rw [onePath, indicator_of_mem hs, indicator_of_mem hr]; module
    rw [h1]
    exact Matrix.PosSemidef.one.smul (mul_nonneg hκ (sub_nonneg.mpr (ha.mono hs hr hsr)))

/-- Off-diagonal, and diagonal minus off-diagonal, below time `1/2`. -/
theorem diag_sub_off {a : ℝ → ℝ} (ha : IsQuant a) (w t : ℝ) {s : ℝ} (hs : s ∈ unitTime) :
    diagAt a w t s - offAt a w t s =
      if s < 1 / 2 then max (a s - w) 0 else max (a s - t) 0 := by
  unfold diagAt offAt
  split_ifs with h
  · have h1 : a s ≤ a (2 * s) :=
      ha.mono hs ⟨by linarith [hs.1], by linarith⟩ (by linarith [hs.1])
    rcases le_total (a s) w with h2 | h2
    · rw [max_eq_left h2, max_eq_right (by linarith), min_comm, sub_self]
    · rw [max_eq_right h2, min_eq_right h1, min_eq_left (h2.trans h1), max_eq_left (by linarith)]
  · rcases le_total (a s) t with h2 | h2
    · rw [max_eq_left h2, max_eq_right (by linarith), sub_self]
    · rw [max_eq_right h2, max_eq_left (by linarith)]

theorem pairPath_ordered {a : ℝ → ℝ} (ha : IsQuant a) {v t : ℝ}
    (ht : t = |v| ∨ |v| ≤ t ∧ ∀ s ∈ unitTime, a s ≤ |v|) : OrderedPath (pairPath a v t) := by
  have hw : 0 ≤ |v| := abs_nonneg v
  have hwt : |v| ≤ t := by rcases ht with h | h; exacts [h.ge, h.1]
  have hoff : ∀ s ∈ unitTime, ∀ r ∈ unitTime, s ≤ r → offAt a |v| t s ≤ offAt a |v| t r := by
    intro s hs r hr hsr
    unfold offAt
    split_ifs with h1 h2 h2
    · exact min_le_min_left _ (ha.mono ⟨by linarith [hs.1], by linarith⟩
        ⟨by linarith [hr.1], by linarith⟩ (by linarith))
    · exact (min_le_left _ _).trans hwt
    · linarith
    · exact le_rfl
  have hdif : ∀ s ∈ unitTime, ∀ r ∈ unitTime, s ≤ r →
      diagAt a |v| t s - offAt a |v| t s ≤ diagAt a |v| t r - offAt a |v| t r := by
    intro s hs r hr hsr
    rw [diag_sub_off ha _ _ hs, diag_sub_off ha _ _ hr]
    have h3 := ha.mono hs hr hsr
    split_ifs with h1 h2 h2
    · exact max_le_max (by linarith) le_rfl
    · rcases ht with h | h
      · rw [h]; exact max_le_max (by linarith) le_rfl
      · rw [max_eq_right (by linarith [h.2 s hs])]; exact le_max_right _ _
    · linarith
    · exact max_le_max (by linarith) le_rfl
  have hoff0 : ∀ s ∈ unitTime, 0 ≤ offAt a |v| t s := by
    intro s hs
    unfold offAt
    split_ifs with h1
    · exact le_min hw (ha.mem _ ⟨by linarith [hs.1], by linarith⟩).1
    · exact hw.trans hwt
  have hdif0 : ∀ s ∈ unitTime, 0 ≤ diagAt a |v| t s - offAt a |v| t s := by
    intro s hs
    rw [diag_sub_off ha _ _ hs]
    split_ifs <;> exact le_max_right _ _
  refine ⟨fun s hs => indicator_of_notMem hs _, fun s hs => ⟨?_, ?_⟩, fun s hs r hr hsr => ?_⟩
  · have hd : ContinuousWithinAt (diagAt a |v| t) (Ici s) s ∧
        ContinuousWithinAt (offAt a |v| t) (Ici s) s := by
      by_cases h1 : s < 1 / 2
      · have h2 : ContinuousWithinAt (fun s => a (2 * s)) (Ici s) s := by
          have h3 := ha.right (2 * s) ⟨by linarith [hs.1], by linarith⟩
          exact ContinuousWithinAt.comp (f := fun s : ℝ => 2 * s) h3 (by fun_prop)
            fun r hr => by simp only [mem_Ici] at hr ⊢; linarith
        have h4 : ∀ᶠ r in 𝓝[≥] s, r < 1 / 2 :=
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h1)
        constructor
        · have h6 : ContinuousWithinAt (fun s => min (a (2 * s)) (max |v| (a s))) (Ici s) s :=
            h2.min (continuousWithinAt_const.max (ha.right s hs))
          refine h6.congr_of_eventuallyEq
            (h4.mono fun r hr => ?_) ?_
          · simp only [diagAt, ite_eq_left hr]
          · simp only [diagAt, ite_eq_left h1]
        · have h6 : ContinuousWithinAt (fun s => min |v| (a (2 * s))) (Ici s) s :=
            continuousWithinAt_const.min h2
          refine h6.congr_of_eventuallyEq
            (h4.mono fun r hr => ?_) ?_
          · simp only [offAt, ite_eq_left hr]
          · simp only [offAt, ite_eq_left h1]
      · have h4 : ∀ r ∈ Ici s, ¬ r < 1 / 2 := fun r hr => by
          simp only [mem_Ici] at hr; linarith
        constructor
        · have h6 : ContinuousWithinAt (fun s => max t (a s)) (Ici s) s :=
            continuousWithinAt_const.max (ha.right s hs)
          refine h6.congr
            (fun r hr => ?_) ?_
          · simp only [diagAt, ite_eq_right (h4 r hr)]
          · simp only [diagAt, ite_eq_right h1]
        · refine (continuousWithinAt_const (b := t)).congr (fun r hr => ?_) ?_
          · simp only [offAt, ite_eq_right (h4 r hr)]
          · simp only [offAt, ite_eq_right h1]
    have h5 : ContinuousWithinAt (fun s => sym2 (diagAt a |v| t s) (sg v * offAt a |v| t s))
        (Ici s) s := sym2_continuous.continuousAt.comp_continuousWithinAt
          (hd.1.prodMk (hd.2.const_mul (sg v)))
    refine h5.congr_of_eventuallyEq ?_ (indicator_of_mem hs _)
    filter_upwards [Ico_mem_nhdsGE hs.2] with r hr
    exact indicator_of_mem (show r ∈ unitTime from ⟨hs.1.trans hr.1, hr.2⟩) _
  · rw [pairPath, indicator_of_mem hs, sym2_psd, abs_sg_mul, abs_of_nonneg (hoff0 s hs)]
    linarith [hdif0 s hs]
  · rw [pairPath, indicator_of_mem hs, indicator_of_mem hr, sym2_sub, ← mul_sub, sym2_psd,
      abs_sg_mul, abs_of_nonneg (sub_nonneg.mpr (hoff s hs r hr hsr))]
    linarith [hdif s hs r hr hsr]

theorem pairPath_box {a : ℝ → ℝ} (ha : IsQuant a) {v : ℝ} (hv : |v| ≤ 1) :
    PathBox 2 (pairPath a v |v|) := by
  refine ⟨pairPath_ordered ha (Or.inl rfl), fun s hs => ?_⟩
  have h2 : (2 : ℝ) • (1 : Mat 2) = sym2 2 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sym2]
  have hw : 0 ≤ |v| := abs_nonneg v
  have hb : diagAt a |v| |v| s ≤ 1 := by
    unfold diagAt; split_ifs with h
    · exact (min_le_left _ _).trans (ha.mem _ ⟨by linarith [hs.1], by linarith⟩).2
    · exact max_le hv (ha.mem s hs).2
  have he : |offAt a |v| |v| s| ≤ 1 := by
    unfold offAt; split_ifs with h
    · rw [abs_of_nonneg (le_min hw (ha.mem _ ⟨by linarith [hs.1], by linarith⟩).1)]
      exact (min_le_left _ _).trans hv
    · rwa [abs_abs]
  rw [pairPath, indicator_of_mem hs, h2, sym2_sub, sym2_psd, zero_sub, abs_neg, abs_sg_mul]
  linarith

end SpinGlass.Gap
