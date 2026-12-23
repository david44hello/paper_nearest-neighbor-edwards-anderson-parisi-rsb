-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.GapDefs

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass.Gap

set_option maxHeartbeats 800000

variable {σ : ℝ} {l : Levels} {V : ℝ}

private lemma sym2_zero : sym2 0 0 = (0 : Mat 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma sym2_sub (b e b' e' : ℝ) :
    sym2 b e - sym2 b' e' = sym2 (b - b') (e - e') := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma sym2_psd {b e : ℝ} (h : |e| ≤ b) :
    (sym2 b e).PosSemidef := by
  apply SpinGlass.psd_iff.mpr
  constructor
  · change (sym2 b e).transpose = sym2 b e
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sym2, Matrix.transpose_apply]
  · intro v
    rcases abs_le.mp h with ⟨hlo, hhi⟩
    have heq :
        dotM (sym2 b e) (outer v v) =
          ((b + e) / 2) * (v 0 + v 1) ^ 2 +
            ((b - e) / 2) * (v 0 - v 1) ^ 2 := by
      simp [dotM, outer, sym2, Fin.sum_univ_two] <;> ring
    rw [heq]
    exact add_nonneg
      (mul_nonneg (by linarith) (sq_nonneg _))
      (mul_nonneg (by linarith) (sq_nonneg _))

private lemma shared_psd (hσ : σ = 1 ∨ σ = -1) {b : ℝ} (hb : 0 ≤ b) :
    (sym2 b (σ * b)).PosSemidef := by
  apply sym2_psd
  rcases hσ with rfl | rfl
  · simpa only [one_mul, abs_of_nonneg hb] using (le_refl b)
  · simpa only [neg_one_mul, abs_neg, abs_of_nonneg hb] using (le_refl b)

private lemma shared_increment_psd (hσ : σ = 1 ∨ σ = -1)
    {p q : ℝ} (hpq : p ≤ q) :
    (sym2 (q / 2) (σ * (q / 2)) -
      sym2 (p / 2) (σ * (p / 2))).PosSemidef := by
  have heq :
      sym2 (q / 2) (σ * (q / 2)) -
          sym2 (p / 2) (σ * (p / 2)) =
        sym2 ((q - p) / 2) (σ * ((q - p) / 2)) := by
    rw [sym2_sub]
    congr 1 <;> ring
  rw [heq]
  exact shared_psd hσ (by linarith)

private lemma separated_increment_psd {p q e : ℝ} (hpq : p ≤ q) :
    (sym2 (q / 2) e - sym2 (p / 2) e).PosSemidef := by
  rw [sym2_sub, sub_self]
  apply sym2_psd
  rw [abs_zero]
  linarith

private lemma scalar_one_psd {b : ℝ} (hb : 0 ≤ b) :
    (b • (1 : Mat 1)).PosSemidef := by
  apply SpinGlass.psd_iff.mpr
  constructor
  · change (b • (1 : Mat 1)).transpose = b • (1 : Mat 1)
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro v
    have heq : dotM (b • (1 : Mat 1)) (outer v v) = b * (v 0) ^ 2 := by
      unfold dotM
      rw [Fin.sum_univ_one, Fin.sum_univ_one]
      change (b * 1) * (v 0 * v 0) = b * (v 0) ^ 2
      ring
    rw [heq]
    exact mul_nonneg hb (sq_nonneg _)

private lemma scalar_one_increment_psd {p q : ℝ} (hpq : p ≤ q) :
    ((q / 2) • (1 : Mat 1) - (p / 2) • (1 : Mat 1)).PosSemidef := by
  rw [← sub_smul]
  exact scalar_one_psd (by linarith)

private lemma valid_of_after_zero {k : ℕ} {g : Grid k}
    (hg : Grid.After 0 0 g) : g.Valid := by
  cases g with
  | nil => trivial
  | cons e g =>
      rcases e with ⟨a, q⟩
      rcases hg with ⟨ha0, ha1, hq, ht⟩
      exact ⟨ha0.le, ha1, by simpa only [sub_zero] using hq, ht⟩

private lemma sepGrid_after {a p : ℝ} (hl : Ok a p l) :
    Grid.After a (sym2 (p / 2) (σ * (V / 2))) (sepGrid σ V l) := by
  induction l generalizing a p with
  | nil => trivial
  | cons e l ih =>
      rcases e with ⟨m, q⟩
      rcases hl with ⟨ham, hm1, hpq, ht⟩
      change a < m ∧ m < 1 ∧
        (sym2 (q / 2) (σ * (V / 2)) -
          sym2 (p / 2) (σ * (V / 2))).PosSemidef ∧
        Grid.After m (sym2 (q / 2) (σ * (V / 2))) (sepGrid σ V l)
      exact ⟨ham, hm1, separated_increment_psd hpq, ih ht⟩

private lemma pairGrid_after (hσ : σ = 1 ∨ σ = -1)
    {a p : ℝ} (hl : Ok a p l) (ha0 : 0 ≤ a) (ha1 : a < 1) (hpV : p ≤ V) :
    Grid.After (a / 2) (sym2 (p / 2) (σ * (p / 2))) (pairGrid σ V l) := by
  induction l generalizing a p with
  | nil =>
      change a / 2 < 1 / 2 ∧ (1 : ℝ) / 2 < 1 ∧
        (sym2 (V / 2) (σ * (V / 2)) -
          sym2 (p / 2) (σ * (p / 2))).PosSemidef ∧ True
      exact ⟨by linarith, by norm_num, shared_increment_psd hσ hpV, trivial⟩
  | cons e l ih =>
      rcases e with ⟨m, q⟩
      rcases hl with ⟨ham, hm1, hpq, ht⟩
      have hm0 : 0 < m := lt_of_le_of_lt ha0 ham
      by_cases hVq : V ≤ q
      · simp only [pairGrid, if_pos hVq, Grid.After]
        exact ⟨by linarith, by linarith, shared_increment_psd hσ hpV,
          by linarith, hm1, separated_increment_psd hVq, sepGrid_after ht⟩
      · simp only [pairGrid, if_neg hVq, Grid.After]
        exact ⟨by linarith, by linarith, shared_increment_psd hσ hpq,
          ih ht hm0.le hm1 (le_of_lt (lt_of_not_ge hVq))⟩

private lemma oneGrid_after {a p : ℝ} (hl : Ok a p l) :
    Grid.After a ((p / 2) • (1 : Mat 1)) (oneGrid l) := by
  induction l generalizing a p with
  | nil => trivial
  | cons e l ih =>
      rcases e with ⟨m, q⟩
      rcases hl with ⟨ham, hm1, hpq, ht⟩
      change a < m ∧ m < 1 ∧
        ((q / 2) • (1 : Mat 1) - (p / 2) • (1 : Mat 1)).PosSemidef ∧
        Grid.After m ((q / 2) • (1 : Mat 1)) (oneGrid l)
      exact ⟨ham, hm1, scalar_one_increment_psd hpq, ih ht⟩

private lemma top_ge {a p : ℝ} (hl : Ok a p l) : p ≤ top p l := by
  induction l generalizing a p with
  | nil => exact le_rfl
  | cons e l ih =>
      rcases e with ⟨m, q⟩
      rcases hl with ⟨ham, hm1, hpq, ht⟩
      exact le_trans hpq (ih ht)

private lemma sepGrid_last_from (p : ℝ) (l : Levels) :
    Grid.last (sym2 (p / 2) (σ * (V / 2))) (sepGrid σ V l) =
      sym2 (top p l / 2) (σ * (V / 2)) := by
  induction l generalizing p with
  | nil => rfl
  | cons e l ih =>
      rcases e with ⟨m, q⟩
      exact ih q

private lemma pairGrid_last_from {a p : ℝ} (hl : Ok a p l) (hpV : p ≤ V)
    (P : Mat 2) :
    Grid.last P (pairGrid σ V l) =
      sym2 (max V (top p l) / 2) (σ * (V / 2)) := by
  induction l generalizing a p P with
  | nil =>
      simp only [pairGrid, Grid.last, top, max_eq_left hpV]
  | cons e l ih =>
      rcases e with ⟨m, q⟩
      rcases hl with ⟨ham, hm1, hpq, ht⟩
      by_cases hVq : V ≤ q
      · have htop : V ≤ top q l := le_trans hVq (top_ge ht)
        simpa only [pairGrid, if_pos hVq, Grid.last, top, max_eq_right htop] using
          (sepGrid_last_from (σ := σ) (V := V) q l)
      · simpa only [pairGrid, if_neg hVq, Grid.last, top] using
          (ih ht (le_of_lt (lt_of_not_ge hVq))
            (sym2 (q / 2) (σ * (q / 2))))

private lemma oneGrid_last_from (p : ℝ) (l : Levels) :
    Grid.last ((p / 2) • (1 : Mat 1)) (oneGrid l) =
      (top p l / 2) • (1 : Mat 1) := by
  induction l generalizing p with
  | nil => rfl
  | cons e l ih =>
      rcases e with ⟨m, q⟩
      exact ih q

private lemma levelAt_ge {a p : ℝ} (hl : Ok a p l) (s : ℝ) :
    p ≤ levelAt p l s := by
  induction l generalizing a p with
  | nil => exact le_rfl
  | cons e l ih =>
      rcases e with ⟨m, q⟩
      rcases hl with ⟨ham, hm1, hpq, ht⟩
      by_cases hsm : s < m
      · simpa only [levelAt, if_pos hsm] using (le_refl p)
      · simpa only [levelAt, if_neg hsm] using (le_trans hpq (ih ht))

private lemma levelAt_before {a p : ℝ} (hl : Ok a p l)
    {s : ℝ} (hs : s ≤ a) : levelAt p l s = p := by
  cases l with
  | nil => rfl
  | cons e l =>
      rcases e with ⟨m, q⟩
      have hsm : s < m := lt_of_le_of_lt hs hl.1
      simp only [levelAt, if_pos hsm]

private lemma levelAt_monotone {a p : ℝ} (hl : Ok a p l) :
    Monotone (levelAt p l) := by
  induction l generalizing a p with
  | nil =>
      intro s t hst
      exact le_rfl
  | cons e l ih =>
      rcases e with ⟨m, q⟩
      rcases hl with ⟨ham, hm1, hpq, ht⟩
      intro s t hst
      by_cases hsm : s < m
      · by_cases htm : t < m
        · simpa only [levelAt, if_pos hsm, if_pos htm] using (le_refl p)
        · simpa only [levelAt, if_pos hsm, if_neg htm] using
            (le_trans hpq (levelAt_ge ht t))
      · have htm : ¬ t < m := by linarith
        simpa only [levelAt, if_neg hsm, if_neg htm] using ((ih ht) hst)

private lemma sepGrid_valueAt (p : ℝ) (l : Levels) (s : ℝ) :
    Grid.valueAt (sym2 (p / 2) (σ * (V / 2))) (sepGrid σ V l) s =
      sym2 (levelAt p l s / 2) (σ * (V / 2)) := by
  induction l generalizing p with
  | nil => rfl
  | cons e l ih =>
      rcases e with ⟨m, q⟩
      change
        (if s < m then sym2 (p / 2) (σ * (V / 2))
          else Grid.valueAt (sym2 (q / 2) (σ * (V / 2))) (sepGrid σ V l) s) =
        sym2 ((if s < m then p else levelAt q l s) / 2) (σ * (V / 2))
      by_cases hsm : s < m
      · simp only [if_pos hsm]
      · simp only [if_neg hsm]
        exact ih q

private lemma oneGrid_valueAt (p : ℝ) (l : Levels) (s : ℝ) :
    Grid.valueAt ((p / 2) • (1 : Mat 1)) (oneGrid l) s =
      (levelAt p l s / 2) • (1 : Mat 1) := by
  induction l generalizing p with
  | nil => rfl
  | cons e l ih =>
      rcases e with ⟨m, q⟩
      change
        (if s < m then (p / 2) • (1 : Mat 1)
          else Grid.valueAt ((q / 2) • (1 : Mat 1)) (oneGrid l) s) =
        ((if s < m then p else levelAt q l s) / 2) • (1 : Mat 1)
      by_cases hsm : s < m
      · simp only [if_pos hsm]
      · simp only [if_neg hsm]
        exact ih q

private lemma pairGrid_valueAt {a p : ℝ} (hl : Ok a p l)
    (ha0 : 0 ≤ a) (hpV : p ≤ V) {s : ℝ} (hs0 : 0 ≤ s) :
    Grid.valueAt (sym2 (p / 2) (σ * (p / 2))) (pairGrid σ V l) s =
      sym2 (diagAt (levelAt p l) V V s / 2)
        (σ * (offAt (levelAt p l) V V s / 2)) := by
  induction l generalizing a p with
  | nil =>
      by_cases hh : s < 1 / 2
      · simp only [pairGrid, Grid.valueAt, diagAt, offAt, levelAt, if_pos hh,
          max_eq_left hpV, min_eq_left hpV, min_eq_right hpV]
      · simp only [pairGrid, Grid.valueAt, diagAt, offAt, levelAt, if_neg hh,
          max_eq_left hpV]
  | cons e l ih =>
      rcases e with ⟨m, q⟩
      rcases hl with ⟨ham, hm1, hpq, ht⟩
      have hm0 : 0 < m := lt_of_le_of_lt ha0 ham
      by_cases hsm2 : s < m / 2
      · have hsm : s < m := by linarith
        have h2sm : 2 * s < m := by linarith
        have hh : s < 1 / 2 := by linarith
        have hd : diagAt (levelAt p ((m, q) :: l)) V V s = p := by
          simp only [diagAt, if_pos hh, levelAt, if_pos hsm, if_pos h2sm,
            max_eq_left hpV, min_eq_left hpV]
        have ho : offAt (levelAt p ((m, q) :: l)) V V s = p := by
          simp only [offAt, if_pos hh, levelAt, if_pos h2sm, min_eq_right hpV]
        rw [hd, ho]
        by_cases hVq : V ≤ q
        · simp only [pairGrid, if_pos hVq, Grid.valueAt, if_pos hsm2]
        · simp only [pairGrid, if_neg hVq, Grid.valueAt, if_pos hsm2]
      · have h2sm : ¬ 2 * s < m := by linarith
        by_cases hVq : V ≤ q
        · simp only [pairGrid, if_pos hVq, Grid.valueAt, if_neg hsm2]
          by_cases hsm : s < m
          · simp only [if_pos hsm]
            have hbig : V ≤ levelAt q l (2 * s) :=
              le_trans hVq (levelAt_ge ht (2 * s))
            by_cases hh : s < 1 / 2
            · simp only [diagAt, offAt, if_pos hh, levelAt, if_pos hsm,
                if_neg h2sm, max_eq_left hpV, min_eq_right hbig, min_eq_left hbig]
            · simp only [diagAt, offAt, if_neg hh, levelAt, if_pos hsm,
                max_eq_left hpV]
          · simp only [if_neg hsm]
            rw [sepGrid_valueAt]
            have hbig : V ≤ levelAt q l s :=
              le_trans hVq (levelAt_ge ht s)
            have hmono : levelAt q l s ≤ levelAt q l (2 * s) :=
              levelAt_monotone ht (by linarith)
            have hbig2 : V ≤ levelAt q l (2 * s) := le_trans hbig hmono
            by_cases hh : s < 1 / 2
            · simp only [diagAt, offAt, if_pos hh, levelAt, if_neg hsm,
                if_neg h2sm, max_eq_right hbig, min_eq_right hmono,
                min_eq_left hbig2]
            · simp only [diagAt, offAt, if_neg hh, levelAt, if_neg hsm,
                max_eq_right hbig]
        · have hqV : q ≤ V := le_of_lt (lt_of_not_ge hVq)
          simp only [pairGrid, if_neg hVq, Grid.valueAt, if_neg hsm2]
          rw [ih ht hm0.le hqV]
          have hmax :
              max V (levelAt p ((m, q) :: l) s) = max V (levelAt q l s) := by
            by_cases hsm : s < m
            · have htail : levelAt q l s = q := levelAt_before ht hsm.le
              simp only [levelAt, if_pos hsm, htail, max_eq_left hpV,
                max_eq_left hqV]
            · simp only [levelAt, if_neg hsm]
          have hd :
              diagAt (levelAt p ((m, q) :: l)) V V s =
                diagAt (levelAt q l) V V s := by
            unfold diagAt
            by_cases hh : s < 1 / 2
            · simp only [if_pos hh]
              rw [hmax]
              simp only [levelAt, if_neg h2sm]
            · simp only [if_neg hh]
              exact hmax
          have ho :
              offAt (levelAt p ((m, q) :: l)) V V s =
                offAt (levelAt q l) V V s := by
            unfold offAt
            by_cases hh : s < 1 / 2
            · simp only [if_pos hh, levelAt, if_neg h2sm]
            · simp only [if_neg hh]
          rw [hd, ho]

theorem pairGrid_valid (hσ : σ = 1 ∨ σ = -1) (hl : Ok 0 0 l) (hV : 0 ≤ V) :
    (pairGrid σ V l).Valid := by
  apply valid_of_after_zero
  simpa only [zero_div, mul_zero, sym2_zero] using
    (pairGrid_after hσ hl (by norm_num) (by norm_num) hV)

theorem pairGrid_last (hl : Ok 0 0 l) (hV : 0 ≤ V) :
    Grid.last 0 (pairGrid σ V l) = sym2 (max V (top 0 l) / 2) (σ * (V / 2)) := by
  exact pairGrid_last_from hl hV 0

theorem pairGrid_path (hl : Ok 0 0 l) (hV : 0 ≤ V) {s : ℝ} (hs : s ∈ unitTime) :
    (pairGrid σ V l).path s =
      sym2 (diagAt (levelAt 0 l) V V s / 2) (σ * (offAt (levelAt 0 l) V V s / 2)) := by
  rw [Grid.path, Set.indicator_of_mem hs]
  simpa only [zero_div, mul_zero, sym2_zero] using
    (pairGrid_valueAt (σ := σ) hl (by norm_num) hV hs.1)

theorem oneGrid_valid (hl : Ok (-1) 0 l) (h0 : ∀ e ∈ l, 0 ≤ e.1) :
    (oneGrid l).Valid := by
  cases l with
  | nil => trivial
  | cons e l =>
      rcases e with ⟨m, q⟩
      rcases hl with ⟨ham, hm1, hq, ht⟩
      change 0 ≤ m ∧ m < 1 ∧ ((q / 2) • (1 : Mat 1)).PosSemidef ∧
        Grid.After m ((q / 2) • (1 : Mat 1)) (oneGrid l)
      exact ⟨h0 (m, q) (by simp), hm1, scalar_one_psd (by linarith),
        oneGrid_after ht⟩

theorem oneGrid_last (l : Levels) : Grid.last 0 (oneGrid l) = (top 0 l / 2) • (1 : Mat 1) := by
  simpa only [zero_div, zero_smul] using (oneGrid_last_from 0 l)

theorem oneGrid_path (l : Levels) : (oneGrid l).path = onePath fun s => levelAt 0 l s / 2 := by
  funext s
  by_cases hs : s ∈ unitTime
  · simpa only [Grid.path, onePath, Set.indicator_of_mem hs, zero_div, zero_smul] using
      (oneGrid_valueAt 0 l s)
  · simp [Grid.path, onePath, hs]

end SpinGlass.Gap
