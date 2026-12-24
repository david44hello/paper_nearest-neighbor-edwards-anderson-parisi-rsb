-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.SphSelect

/-! One half of the identity at an arbitrary level. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Sph

variable {Q : ℝ} {L : Measure Matrices} {g : ℝ → ℝ}

private lemma measurable_absEntry (i j : ℕ) : Measurable fun R : Matrices => |R i j| :=
  measurable_abs.comp ((measurable_pi_apply j).comp (measurable_pi_apply i))

private lemma int_mul [IsProbabilityMeasure L] {F G : Matrices → ℝ} (hF : boundedBorel F)
    (hG : Measurable G) {C : ℝ} (hb : ∀ᵐ R ∂L, |G R| ≤ C) : Integrable (fun R => F R * G R) L := by
  obtain ⟨B, hB⟩ := hF.2
  refine Integrable.of_bound (hF.1.mul hG).aestronglyMeasurable (B * C) (hb.mono fun R hR => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hB R) hR (abs_nonneg _) ((abs_nonneg _).trans (hB R))

/-- The largest of `0` and the overlaps `≤ x` with the labels `1, ..., k`. -/
private def low (x : ℝ) : ℕ → Matrices → ℝ
  | 0, _ => 0
  | k + 1, R => if |R 0 (k + 1)| ≤ x then max (low x k R) |R 0 (k + 1)| else low x k R

/-- The smallest of `Q` and the overlaps `> x` with the labels `1, ..., k`. -/
private def high (Q x : ℝ) : ℕ → Matrices → ℝ
  | 0, _ => Q
  | k + 1, R => if x < |R 0 (k + 1)| then min (high Q x k R) |R 0 (k + 1)| else high Q x k R

private lemma measurable_low (x : ℝ) (k : ℕ) : Measurable (low x k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    exact Measurable.ite (measurableSet_le (measurable_absEntry 0 (k + 1)) measurable_const)
      (ih.max (measurable_absEntry 0 (k + 1))) ih

private lemma measurable_high (Q x : ℝ) (k : ℕ) : Measurable (high Q x k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    exact Measurable.ite (measurableSet_lt measurable_const (measurable_absEntry 0 (k + 1)))
      (ih.min (measurable_absEntry 0 (k + 1))) ih

private lemma low_old (x : ℝ) (k : ℕ) (R R' : Matrices)
    (h : ∀ a < k + 1, ∀ b < k + 1, R a b = R' a b) : low x k R = low x k R' := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 := ih fun a ha b hb => h a (by omega) b (by omega)
    have h2 := h 0 (by omega) (k + 1) (by omega)
    simp only [low, h1, h2]

private lemma high_old (Q x : ℝ) (k : ℕ) (R R' : Matrices)
    (h : ∀ a < k + 1, ∀ b < k + 1, R a b = R' a b) : high Q x k R = high Q x k R' := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 := ih fun a ha b hb => h a (by omega) b (by omega)
    have h2 := h 0 (by omega) (k + 1) (by omega)
    simp only [high, h1, h2]

private lemma low_mem {x : ℝ} (hx : 0 ≤ x) (k : ℕ) (R : Matrices) :
    0 ≤ low x k R ∧ low x k R ≤ x := by
  induction k with
  | zero => exact ⟨le_rfl, hx⟩
  | succ k ih =>
    simp only [low]
    split_ifs with h
    · exact ⟨ih.1.trans (le_max_left _ _), max_le ih.2 h⟩
    · exact ih

private lemma high_mem {x : ℝ} (hx : x < Q) (k : ℕ) (R : Matrices) :
    x < high Q x k R ∧ high Q x k R ≤ Q := by
  induction k with
  | zero => exact ⟨hx, le_rfl⟩
  | succ k ih =>
    simp only [high]
    split_ifs with h
    · exact ⟨lt_min ih.1 h, (min_le_left _ _).trans ih.2⟩
    · exact ih

private lemma low_val (x : ℝ) (k : ℕ) (R : Matrices) :
    low x k R = 0 ∨ ∃ j ∈ Finset.Ico 1 (k + 1), low x k R = |R 0 j| := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    have ih' : low x k R = 0 ∨ ∃ j ∈ Finset.Ico 1 (k + 1 + 1), low x k R = |R 0 j| :=
      ih.imp id fun ⟨j, hj, h⟩ => ⟨j, by simp only [Finset.mem_Ico] at hj ⊢; omega, h⟩
    simp only [low]
    split_ifs with h
    · rcases max_cases (low x k R) |R 0 (k + 1)| with h1 | h1
      · rw [h1.1]; exact ih'
      · exact Or.inr ⟨k + 1, by simp only [Finset.mem_Ico]; omega, h1.1⟩
    · exact ih'

private lemma high_val (Q x : ℝ) (k : ℕ) (R : Matrices) :
    high Q x k R = Q ∨ ∃ j ∈ Finset.Ico 1 (k + 1), high Q x k R = |R 0 j| := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    have ih' : high Q x k R = Q ∨ ∃ j ∈ Finset.Ico 1 (k + 1 + 1), high Q x k R = |R 0 j| :=
      ih.imp id fun ⟨j, hj, h⟩ => ⟨j, by simp only [Finset.mem_Ico] at hj ⊢; omega, h⟩
    simp only [high]
    split_ifs with h
    · rcases min_cases (high Q x k R) |R 0 (k + 1)| with h1 | h1
      · rw [h1.1]; exact ih'
      · exact Or.inr ⟨k + 1, by simp only [Finset.mem_Ico]; omega, h1.1⟩
    · exact ih'

/-- The weight of `a` when `x` is a mean of `a` and `b`. -/
private def wt (a b x : ℝ) : ℝ := (b - x) / (b - a)

private lemma wt_facts {a b x : ℝ} (ha : a ≤ x) (hb : x < b) :
    0 ≤ wt a b x ∧ wt a b x ≤ 1 ∧ wt a b x * a + (1 - wt a b x) * b = x := by
  have h : 0 < b - a := by linarith
  refine ⟨div_nonneg (by linarith) h.le, (div_le_one h).mpr (by linarith), ?_⟩
  unfold wt
  field_simp
  ring

/-- The chord of `t ↦ (s - t)₊` lies above. -/
private lemma chord_ge {a b x l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) (hx : l * a + (1 - l) * b = x)
    (s : ℝ) : max (s - x) 0 ≤ l * max (s - a) 0 + (1 - l) * max (s - b) 0 := by
  have h2 : 0 ≤ 1 - l := by linarith
  have e1 := mul_le_mul_of_nonneg_left (le_max_left (s - a) 0) h0
  have e2 := mul_le_mul_of_nonneg_left (le_max_left (s - b) 0) h2
  have e3 := mul_nonneg h0 (le_max_right (s - a) 0)
  have e4 := mul_nonneg h2 (le_max_right (s - b) 0)
  refine max_le ?_ (by linarith)
  nlinarith

/-- The chord is not far above: the excess is at most what the new point takes away. -/
private lemma chord_le {a b x l s : ℝ} (ha : a ≤ x) (hb : x < b) (h0 : 0 ≤ l) (h1 : l ≤ 1)
    (hx : l * a + (1 - l) * b = x) :
    l * max (s - a) 0 + (1 - l) * max (s - b) 0 - max (s - x) 0 ≤
      ((if s ≤ x then max a s else a) - a) + (b - if x < s then min b s else b) := by
  have h2 : 0 ≤ 1 - l := by linarith
  rcases le_or_gt s x with h | h
  · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h), max_eq_right (sub_nonpos.mpr h),
      max_eq_right (by linarith : s - b ≤ 0)]
    rcases le_total s a with h3 | h3
    · rw [max_eq_right (sub_nonpos.mpr h3), max_eq_left h3]; linarith
    · rw [max_eq_left (sub_nonneg.mpr h3), max_eq_right h3]
      nlinarith
  · rw [ite_eq_right (not_le.mpr h), ite_eq_left h, max_eq_left (sub_nonneg.mpr h.le),
      max_eq_left (by linarith : 0 ≤ s - a)]
    rcases le_total s b with h3 | h3
    · rw [max_eq_right (sub_nonpos.mpr h3), min_eq_right h3]
      nlinarith
    · rw [max_eq_left (sub_nonneg.mpr h3), min_eq_left h3]
      nlinarith

private lemma pos_bdd {s t Q : ℝ} (hs : |s| ≤ Q) (ht : t ∈ Set.Icc 0 Q) :
    |max (|s| - t) 0| ≤ Q := by
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith [ht.1]) ((abs_nonneg s).trans hs)

private lemma old_mul {n : ℕ} {F G : Matrices → ℝ} (hF : Old n F) (hG : Measurable G)
    (hb : ∀ R, |G R| ≤ 1)
    (hd : ∀ R R' : Matrices, (∀ a < n, ∀ b < n, R a b = R' a b) → G R = G R') :
    Old n fun R => F R * G R := by
  obtain ⟨B, hB⟩ := hF.1.2
  refine ⟨⟨hF.1.1.mul hG, B, fun R => ?_⟩, fun R R' h => by simp only [hF.2 R R' h, hd R R' h]⟩
  rw [abs_mul]
  have := mul_le_mul (hB R) (hb R) (abs_nonneg _) ((abs_nonneg _).trans (hB R))
  linarith

private lemma old_mono {n m : ℕ} (h : n ≤ m) {F : Matrices → ℝ} (hF : Old n F) : Old m F :=
  ⟨hF.1, fun R R' hR => hF.2 R R' fun a ha b hb => hR a (by omega) b (by omega)⟩

/-- What the label `k + 1` changes. -/
private def gain (Q x : ℝ) (k : ℕ) (R : Matrices) : ℝ :=
  (low x (k + 1) R - low x k R) + (high Q x k R - high Q x (k + 1) R)

private lemma step_le (hL : Overlaps Q L) (hg : Continuous g)
    (hc : ConvexOn ℝ (Set.Icc 0 Q) g) (hgQ : g Q = 0) (hR : RowIdentities L g) (k : ℕ)
    {F : Matrices → ℝ} (hF : Old (k + 1) F) (h0 : ∀ R, 0 ≤ F R) {x : ℝ} (hx : x ∈ Set.Ico 0 Q) :
    ∫ R, F R * (g x + ∑ j ∈ Finset.Ico 1 (k + 1), max (|R 0 j| - x) 0) ∂L -
        ((k + 1 : ℕ) : ℝ) * ∫ R, F R * gain Q x k R ∂L ≤
      ((k + 1 : ℕ) : ℝ) * ∫ R, F R * max (|R 0 (k + 1)| - x) 0 ∂L := by
  have hprob := hL.prob
  have hQ0 : 0 ≤ Q := hx.1.trans hx.2.le
  obtain ⟨G, hG⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.continuousOn (s := Set.Icc 0 Q))
  have hgb : ∃ B, ∀ x ∈ Set.Icc 0 Q, |g x| ≤ B := ⟨G, fun x hx => by simpa using hG x hx⟩
  have hG' : ∀ x ∈ Set.Icc 0 Q, |g x| ≤ G := fun x hx => by simpa using hG x hx
  set lam : Matrices → ℝ := fun R => wt (low x k R) (high Q x k R) x with hlam
  have hlm : Measurable lam := (((measurable_high Q x k).sub_const x)).div
    ((measurable_high Q x k).sub (measurable_low x k))
  have hw (R : Matrices) := wt_facts (low_mem hx.1 k R).2 (high_mem hx.2 k R).1
  have hdl (R R' : Matrices) (h : ∀ a < k + 1, ∀ b < k + 1, R a b = R' a b) : lam R = lam R' := by
    simp only [hlam, low_old x k R R' h, high_old Q x k R R' h]
  have ha (R : Matrices) : low x k R ∈ Set.Icc 0 Q :=
    ⟨(low_mem hx.1 k R).1, (low_mem hx.1 k R).2.trans hx.2.le⟩
  have hb (R : Matrices) : high Q x k R ∈ Set.Icc 0 Q :=
    ⟨hx.1.trans (high_mem hx.2 k R).1.le, (high_mem hx.2 k R).2⟩
  have hF1 : Old (k + 1) fun R => F R * lam R := old_mul hF hlm
    (fun R => abs_le.mpr ⟨by linarith [(hw R).1], (hw R).2.1⟩) hdl
  have hF2 : Old (k + 1) fun R => F R * (1 - lam R) := old_mul hF (measurable_const.sub hlm)
    (fun R => abs_le.mpr ⟨by linarith [(hw R).2.1], by linarith [(hw R).1]⟩)
    (fun R R' h => by rw [hdl R R' h])
  have e1 := level_select hL hg.measurable hgb hgQ hR (by omega : 1 ≤ k + 1) hF1
    (measurable_low x k) (low_old x k)
    fun R => (low_val x k R).elim Or.inl fun h => Or.inr (Or.inr h)
  have e2 := level_select hL hg.measurable hgb hgQ hR (by omega : 1 ≤ k + 1) hF2
    (measurable_high Q x k) (high_old Q x k) fun R => Or.inr (high_val Q x k R)
  have hsb : ∀ᵐ R ∂L, ∀ j, |R 0 j| ≤ Q := hL.bound.mono fun R h j => h 0 j
  -- measurability and bounds of the pieces
  have mp {τ : Matrices → ℝ} (hτ : Measurable τ) (j : ℕ) :
      Measurable fun R : Matrices => max (|R 0 j| - τ R) 0 :=
    ((measurable_absEntry 0 j).sub hτ).max measurable_const
  have ip {F : Matrices → ℝ} (hF : boundedBorel F) {τ : Matrices → ℝ} (hτ : Measurable τ)
      (ht : ∀ R, τ R ∈ Set.Icc 0 Q) (j : ℕ) :
      Integrable (fun R : Matrices => F R * max (|R 0 j| - τ R) 0) L :=
    int_mul hF (mp hτ j) (hsb.mono fun R h => pos_bdd (h j) (ht R))
  have is {F : Matrices → ℝ} (hF : boundedBorel F) {τ : Matrices → ℝ} (hτ : Measurable τ)
      (ht : ∀ R, τ R ∈ Set.Icc 0 Q) :
      Integrable (fun R : Matrices => F R * (g (τ R) +
        ∑ j ∈ Finset.Ico 1 (k + 1), max (|R 0 j| - τ R) 0)) L := by
    refine int_mul hF ((hg.measurable.comp hτ).add (Finset.measurable_fun_sum _ fun j _ => mp hτ j))
      (C := G + ∑ _j ∈ Finset.Ico 1 (k + 1), Q) (hsb.mono fun R h => ?_)
    refine (abs_add_le _ _).trans (add_le_add (hG' _ (ht R)) ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => pos_bdd (h j) (ht R))))
  have hgm : Measurable (gain Q x k) := ((measurable_low x _).sub (measurable_low x _)).add
    ((measurable_high Q x _).sub (measurable_high Q x _))
  have ig : Integrable (fun R => F R * gain Q x k R) L := by
    refine int_mul hF.1 hgm (C := Q + Q) (Eventually.of_forall fun R => ?_)
    have h1 := low_mem hx.1 k R
    have h2 := low_mem hx.1 (k + 1) R
    have h3 := high_mem hx.2 k R
    have h4 := high_mem hx.2 (k + 1) R
    have h5 := hx.1
    have h6 := hx.2
    unfold gain
    rw [abs_le]
    constructor <;> linarith
  have hxI : x ∈ Set.Icc 0 Q := ⟨hx.1, hx.2.le⟩
  have i1 := ip hF1.1 (measurable_low x k) ha (k + 1)
  have i2 := ip hF2.1 (measurable_high Q x k) hb (k + 1)
  have hk : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  -- the new label
  have new : ∫ R, F R * lam R * max (|R 0 (k + 1)| - low x k R) 0 ∂L +
      ∫ R, F R * (1 - lam R) * max (|R 0 (k + 1)| - high Q x k R) 0 ∂L -
      ∫ R, F R * gain Q x k R ∂L ≤ ∫ R, F R * max (|R 0 (k + 1)| - x) 0 ∂L := by
    have e : ∫ R, (F R * lam R * max (|R 0 (k + 1)| - low x k R) 0 +
        F R * (1 - lam R) * max (|R 0 (k + 1)| - high Q x k R) 0 - F R * gain Q x k R) ∂L =
        ∫ R, F R * lam R * max (|R 0 (k + 1)| - low x k R) 0 ∂L +
        ∫ R, F R * (1 - lam R) * max (|R 0 (k + 1)| - high Q x k R) 0 ∂L -
        ∫ R, F R * gain Q x k R ∂L := by
      rw [integral_sub (f := fun R => F R * lam R * max (|R 0 (k + 1)| - low x k R) 0 +
        F R * (1 - lam R) * max (|R 0 (k + 1)| - high Q x k R) 0) (i1.add i2) ig, integral_add i1 i2]
    rw [← e]
    refine integral_mono ((i1.add i2).sub ig)
      (ip hF.1 (measurable_const (a := x)) (fun _ => hxI) (k + 1)) fun R => ?_
    have h := mul_le_mul_of_nonneg_left (chord_le (s := |R 0 (k + 1)|) (low_mem hx.1 k R).2
      (high_mem hx.2 k R).1 (hw R).1 (hw R).2.1 (hw R).2.2) (h0 R)
    simp only [gain, low, high, hlam]
    linarith
  -- the old labels
  have old : ∫ R, F R * (g x + ∑ j ∈ Finset.Ico 1 (k + 1), max (|R 0 j| - x) 0) ∂L ≤
      ∫ R, F R * lam R * (g (low x k R) +
        ∑ j ∈ Finset.Ico 1 (k + 1), max (|R 0 j| - low x k R) 0) ∂L +
      ∫ R, F R * (1 - lam R) * (g (high Q x k R) +
        ∑ j ∈ Finset.Ico 1 (k + 1), max (|R 0 j| - high Q x k R) 0) ∂L := by
    have j1 := is hF1.1 (measurable_low x k) ha
    have j2 := is hF2.1 (measurable_high Q x k) hb
    rw [← integral_add j1 j2]
    refine integral_mono (is hF.1 (measurable_const (a := x)) fun _ => hxI) (j1.add j2) fun R => ?_
    have h1 := hc.2 (ha R) (hb R) (hw R).1 (by linarith [(hw R).2.1] : 0 ≤ 1 - lam R)
      (add_sub_cancel _ _)
    simp only [smul_eq_mul] at h1
    rw [(hw R).2.2] at h1
    have h2 := Finset.sum_le_sum fun (j : ℕ) (_ : j ∈ Finset.Ico 1 (k + 1)) =>
      chord_ge (hw R).1 (hw R).2.1 (hw R).2.2 |R 0 j|
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h2
    have h := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (h0 R)
    simp only [hlam] at h ⊢
    linarith
  have h := mul_le_mul_of_nonneg_left new hk
  rw [mul_sub, mul_add] at h
  linarith

/-- One inequality at every level `x`, for nonnegative multipliers. -/
theorem level_le (hQ : 0 < Q) (hL : Overlaps Q L) (hg : Continuous g)
    (hc : ConvexOn ℝ (Set.Icc 0 Q) g) (hgQ : g Q = 0) (hR : RowIdentities L g) {n : ℕ}
    (hn : 1 ≤ n) {F : Matrices → ℝ} (hF : Old n F) (h0 : ∀ R, 0 ≤ F R) {x : ℝ}
    (hx : x ∈ Set.Ico 0 Q) :
    ∫ R, F R * (g x + ∑ k ∈ Finset.Ico 1 n, max (|R 0 k| - x) 0) ∂L ≤
      (n : ℝ) * ∫ R, F R * max (|R 0 n| - x) 0 ∂L := by
  have hprob := hL.prob
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have hsb : ∀ᵐ R ∂L, ∀ j, |R 0 j| ≤ Q := hL.bound.mono fun R h j => h 0 j
  have hxI : x ∈ Set.Icc 0 Q := ⟨hx.1, hx.2.le⟩
  have mp (j : ℕ) : Measurable fun R : Matrices => max (|R 0 j| - x) 0 :=
    ((measurable_absEntry 0 j).sub_const x).max measurable_const
  have ip (j : ℕ) : Integrable (fun R : Matrices => F R * max (|R 0 j| - x) 0) L :=
    int_mul hF.1 (mp j) (hsb.mono fun R h => pos_bdd (h j) hxI)
  have hsum (m : ℕ) : Integrable (fun R : Matrices => F R * (g x +
      ∑ j ∈ Finset.Ico 1 m, max (|R 0 j| - x) 0)) L := by
    have : (fun R : Matrices => F R * (g x + ∑ j ∈ Finset.Ico 1 m, max (|R 0 j| - x) 0)) =
        fun R => F R * g x + ∑ j ∈ Finset.Ico 1 m, F R * max (|R 0 j| - x) 0 := by
      funext R; rw [mul_add, Finset.mul_sum]
    rw [this]
    obtain ⟨B, hB⟩ := hF.1.2
    exact ((Integrable.of_bound hF.1.1.aestronglyMeasurable B (Eventually.of_forall hB)).mul_const _).add
      (integrable_finsetSum _ fun j _ => ip j)
  -- the difference of the two sides, with more labels
  set I : ℝ := ∫ R, F R * max (|R 0 (N + 1)| - x) 0 ∂L with hI
  have hnew (m : ℕ) (hm : N + 1 ≤ m) : ∫ R, F R * max (|R 0 m| - x) 0 ∂L = I :=
    new_label hL (by omega) hm hF (φ := fun t => max (|t| - x) 0)
      ((measurable_abs.sub_const x).max measurable_const)
  set D : ℝ := ((N + 1 : ℕ) : ℝ) * I -
    ∫ R, F R * (g x + ∑ k ∈ Finset.Ico 1 (N + 1), max (|R 0 k| - x) 0) ∂L with hD
  have hconst (i : ℕ) : ((N + i + 1 : ℕ) : ℝ) * I -
      ∫ R, F R * (g x + ∑ k ∈ Finset.Ico 1 (N + i + 1), max (|R 0 k| - x) 0) ∂L = D := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have h : ∫ R, F R * (g x + ∑ k ∈ Finset.Ico 1 (N + (i + 1) + 1), max (|R 0 k| - x) 0) ∂L =
          ∫ R, F R * (g x + ∑ k ∈ Finset.Ico 1 (N + i + 1), max (|R 0 k| - x) 0) ∂L + I := by
        rw [← hnew (N + i + 1) (by omega), ← integral_add (hsum _) (ip _)]
        refine integral_congr_ae (Eventually.of_forall fun R => ?_)
        simp only []
        rw [show N + (i + 1) + 1 = (N + i + 1) + 1 from rfl,
          Finset.sum_Ico_succ_top (by omega : 1 ≤ N + i + 1)]
        ring
      rw [h, ← ih]
      push_cast
      ring
  by_contra hlt
  have hD0 : 0 < -D := by rw [hD]; linarith [not_le.mp hlt]
  set E : ℕ → ℝ := fun k => ∫ R, F R * (low x k R - high Q x k R) ∂L with hE
  obtain ⟨B, hB⟩ := hF.1.2
  have hlh (k : ℕ) (R : Matrices) : |low x k R - high Q x k R| ≤ Q := by
    have h1 := low_mem hx.1 k R
    have h2 := high_mem hx.2 k R
    have h3 := hx.1
    rw [abs_le]
    constructor <;> linarith
  have iE (k : ℕ) : Integrable (fun R => F R * (low x k R - high Q x k R)) L :=
    int_mul hF.1 ((measurable_low x k).sub (measurable_high Q x k)) (Eventually.of_forall (hlh k))
  have hEb (k : ℕ) : |E k| ≤ B * Q := by
    have h := norm_integral_le_of_norm_le_const (μ := L) (f := fun R =>
      F R * (low x k R - high Q x k R)) (C := B * Q) (Eventually.of_forall fun R => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hB R) (hlh k R) (abs_nonneg _) ((abs_nonneg _).trans (hB R)))
    simpa using h
  have hstep (i : ℕ) : -D * (1 / ((i + (N + 1) : ℕ) : ℝ)) ≤ E (N + (i + 1)) - E (N + i) := by
    have h := step_le hL hg hc hgQ hR (N + i) (old_mono (by omega) hF) h0 hx
    rw [hnew (N + i + 1) (by omega)] at h
    have h2 := hconst i
    have h3 : ∫ R, F R * gain Q x (N + i) R ∂L = E (N + (i + 1)) - E (N + i) := by
      simp only [hE]
      rw [← integral_sub (iE _) (iE _)]
      refine integral_congr_ae (Eventually.of_forall fun R => ?_)
      simp only [gain]
      rw [show N + (i + 1) = N + i + 1 from rfl]
      ring
    rw [h3] at h
    have h4 : (0 : ℝ) < ((i + (N + 1) : ℕ) : ℝ) := by positivity
    have h5 : ((N + i + 1 : ℕ) : ℝ) = ((i + (N + 1) : ℕ) : ℝ) := by push_cast; ring
    rw [h5] at h h2
    rw [mul_one_div, div_le_iff₀ h4]
    linarith
  have hs : Summable fun i : ℕ => -D * (1 / ((i + (N + 1) : ℕ) : ℝ)) := by
    refine summable_of_sum_range_le (c := B * Q + B * Q) (fun i => by positivity) fun M => ?_
    have h1 := Finset.sum_le_sum fun (i : ℕ) (_ : i ∈ Finset.range M) => hstep i
    rw [Finset.sum_range_sub (fun i => E (N + i)) M] at h1
    have h2 := abs_le.mp (hEb (N + M))
    have h3 := abs_le.mp (hEb (N + 0))
    linarith [h2.2, h3.1]
  have hs2 := (summable_mul_left_iff hD0.ne').mp hs
  exact Real.not_summable_one_div_natCast
    ((summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)) (N + 1)).mp hs2)

end SpinGlass.Sph
