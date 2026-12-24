-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimMin

/-! Step paths given by lists, and recursions with numbered levels. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open Set Filter Topology
namespace SpinGlass
variable {k : ℕ}

/-- The times of the list, continued by `1`. -/
def Grid.times : Grid k → ℕ → ℝ
  | [], _ => 1
  | (a, _) :: _, 0 => a
  | _ :: l, i + 1 => Grid.times l i

/-- The covariances of the increments, continued by `0`. -/
def Grid.incs : Mat k → Grid k → ℕ → Mat k
  | _, [], _ => 0
  | p, (_, q) :: _, 0 => (2 : ℝ) • (q - p)
  | _, (_, q) :: l, i + 1 => Grid.incs q l i

private lemma grid_after_times {l : Grid k} {t : ℝ} {p : Mat k}
    (ht : t < 1) (hl : Grid.After t p l) :
    t < l.times 0 ∧
      (∀ i < l.length, l.times i < l.times (i + 1)) ∧
      l.times l.length = 1 := by
  induction l generalizing t p with
  | nil =>
      exact ⟨ht, by simp, rfl⟩
  | cons x l ih =>
      rcases x with ⟨a, q⟩
      rcases hl with ⟨hta, ha, hqp, htail⟩
      rcases ih (t := a) (p := q) ha htail with ⟨hfirst, hinc, htop⟩
      refine ⟨hta, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero =>
            exact hfirst
        | succ i =>
            change Grid.times l i < Grid.times l (i + 1)
            exact hinc i (by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hi)
      · simpa only [List.length_cons, Grid.times] using htop

theorem Grid.times_spec {l : Grid k} (hl : l.Valid) : Times₀ l.length l.times := by
  cases l with
  | nil =>
      refine ⟨?_, ?_, ?_⟩
      · norm_num [Grid.times]
      · intro i hi
        simp at hi
      · rfl
  | cons x l =>
      rcases x with ⟨a, q⟩
      rcases hl with ⟨ha0, ha1, hq, htail⟩
      rcases grid_after_times ha1 htail with ⟨hfirst, hinc, htop⟩
      refine ⟨ha0, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero =>
            exact hfirst
        | succ i =>
            change Grid.times l i < Grid.times l (i + 1)
            exact hinc i (by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hi)
      · simpa only [List.length_cons, Grid.times] using htop

private lemma grid_zero_psd : (0 : Mat k).PosSemidef := by
  constructor <;> simp

private lemma grid_twice_psd {D : Mat k} (hD : D.PosSemidef) :
    ((2 : ℝ) • D).PosSemidef := by
  simpa only [two_smul ℝ] using hD.add hD

private lemma grid_after_incs_psd {l : Grid k} {t : ℝ} {p : Mat k}
    (m : ℕ) (hl : Grid.After t p l) : (Grid.incs p l m).PosSemidef := by
  induction l generalizing t p m with
  | nil =>
      exact grid_zero_psd
  | cons x l ih =>
      rcases x with ⟨a, q⟩
      rcases hl with ⟨hta, ha, hqp, htail⟩
      cases m with
      | zero =>
          exact grid_twice_psd hqp
      | succ m =>
          exact ih (t := a) (p := q) (m := m) htail

theorem Grid.incs_psd {l : Grid k} (hl : l.Valid) (m : ℕ) :
    (Grid.incs 0 l m).PosSemidef := by
  cases l with
  | nil =>
      exact grid_zero_psd
  | cons x l =>
      rcases x with ⟨a, q⟩
      rcases hl with ⟨ha0, ha1, hq, htail⟩
      cases m with
      | zero =>
          change ((2 : ℝ) • (q - 0)).PosSemidef
          simpa only [sub_zero] using grid_twice_psd hq
      | succ m =>
          exact grid_after_incs_psd m htail

private lemma grid_cum_incs_cons (p q : Mat k) (a : ℝ) (l : Grid k) (n : ℕ) :
    cum (Grid.incs p ((a, q) :: l)) (n + 1) =
      (q - p) + cum (Grid.incs q l) n := by
  unfold cum
  rw [Finset.sum_range_succ']
  simp only [Grid.incs, smul_add, smul_smul]
  norm_num <;> abel

private lemma grid_last_from (p : Mat k) (l : Grid k) :
    Grid.last p l = p + cum (Grid.incs p l) l.length := by
  induction l generalizing p with
  | nil =>
      simp [Grid.last, cum]
  | cons x l ih =>
      rcases x with ⟨a, q⟩
      simp only [Grid.last, List.length_cons, grid_cum_incs_cons]
      rw [ih q]
      abel

theorem Grid.last_eq (l : Grid k) :
    Grid.last 0 l = cum (Grid.incs 0 l) l.length := by
  simpa only [zero_add] using grid_last_from (0 : Mat k) l

theorem Grid.index_le (l : Grid k) (s : ℝ) : Grid.index l s ≤ l.length := by
  induction l with
  | nil =>
      simp [Grid.index]
  | cons x l ih =>
      rcases x with ⟨a, q⟩
      simp only [Grid.index, List.length_cons]
      split_ifs <;> omega

theorem Grid.index_mono {l : Grid k} (hl : l.Valid) {s r : ℝ} (h : s ≤ r) :
    Grid.index l s ≤ Grid.index l r := by
  clear hl
  induction l with
  | nil =>
      exact le_rfl
  | cons x l ih =>
      rcases x with ⟨a, q⟩
      by_cases hs : s < a
      · simp only [Grid.index, if_pos hs]
        exact Nat.zero_le _
      · have hr : ¬r < a := by
          intro hr
          exact hs (lt_of_le_of_lt h hr)
        simpa only [Grid.index, if_neg hs, if_neg hr] using
          Nat.add_le_add_right ih 1

/-- The number of increments is right-continuous. -/
theorem Grid.index_right (l : Grid k) (s : ℝ) :
    ∀ᶠ r in 𝓝[≥] s, Grid.index l r = Grid.index l s := by
  induction l with
  | nil =>
      exact Filter.Eventually.of_forall fun r => rfl
  | cons x l ih =>
      rcases x with ⟨a, q⟩
      by_cases hs : s < a
      · have hnear : ∀ᶠ r in 𝓝[≥] s, r < a :=
          mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds hs)
        filter_upwards [hnear] with r hr
        simp only [Grid.index, if_pos hs, if_pos hr]
      · have hright : ∀ᶠ r in 𝓝[≥] s, s ≤ r := self_mem_nhdsWithin
        filter_upwards [hright, ih] with r hr hidx
        have hra : ¬r < a := by
          intro hra
          exact hs (lt_of_le_of_lt hr hra)
        simp only [Grid.index, if_neg hs, if_neg hra, hidx]

private lemma grid_valueAt_from (p : Mat k) (l : Grid k) (s : ℝ) :
    Grid.valueAt p l s = p + cum (Grid.incs p l) (Grid.index l s) := by
  induction l generalizing p with
  | nil =>
      simp [Grid.valueAt, Grid.index, cum]
  | cons x l ih =>
      rcases x with ⟨a, q⟩
      by_cases hs : s < a
      · simp [Grid.valueAt, Grid.index, hs, cum]
      · simp only [Grid.valueAt, Grid.index, if_neg hs]
        rw [grid_cum_incs_cons, ih q]
        abel

theorem Grid.path_eq (l : Grid k) {s : ℝ} (hs : s ∈ unitTime) :
    l.path s = cum (Grid.incs 0 l) (Grid.index l s) := by
  unfold Grid.path
  rw [Set.indicator_of_mem hs]
  simpa only [zero_add] using grid_valueAt_from (0 : Mat k) l s

private lemma grid_integral_const (t b c : ℝ) (htb : t ≤ b) :
    IntegrableOn (fun _ : ℝ => c) (Ico t b) ∧
      (∫ _ in Ico t b, c) = (b - t) * c := by
  refine ⟨integrableOn_const (by simp), ?_⟩
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le htb,
    intervalIntegral.integral_const, smul_eq_mul]

private lemma grid_step_integral_split (t a : ℝ) (q : Mat k) (l : Grid k)
    (u : ℕ → ℝ) (hta : t ≤ a) (ha : a ≤ 1)
    (htail : IntegrableOn (fun s => u (Grid.index l s + 1)) (Ico a 1)) :
    IntegrableOn (fun s => u (Grid.index ((a, q) :: l) s)) (Ico t 1) ∧
      (∫ s in Ico t 1, u (Grid.index ((a, q) :: l) s)) =
        (a - t) * u 0 + ∫ s in Ico a 1, u (Grid.index l s + 1) := by
  have hunion : Ico t a ∪ Ico a (1 : ℝ) = Ico t 1 := by
    ext s
    constructor
    · rintro (⟨hts, hsa⟩ | ⟨has, hs1⟩)
      · exact ⟨hts, lt_of_lt_of_le hsa ha⟩
      · exact ⟨le_trans hta has, hs1⟩
    · rintro ⟨hts, hs1⟩
      by_cases hsa : s < a
      · exact Or.inl ⟨hts, hsa⟩
      · exact Or.inr ⟨le_of_not_gt hsa, hs1⟩
  have hleftEq :
      (fun s => u (Grid.index ((a, q) :: l) s)) =ᵐ[volume.restrict (Ico t a)]
        (fun _ => u 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
    simp only [Grid.index, if_pos hs.2]
  have hrightEq :
      (fun s => u (Grid.index ((a, q) :: l) s)) =ᵐ[volume.restrict (Ico a 1)]
        (fun s => u (Grid.index l s + 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
    simp only [Grid.index, if_neg (not_lt.mpr hs.1)]
  have hleft :
      IntegrableOn (fun s => u (Grid.index ((a, q) :: l) s)) (Ico t a) :=
    Integrable.congr (grid_integral_const t a (u 0) hta).1 hleftEq.symm
  have hright :
      IntegrableOn (fun s => u (Grid.index ((a, q) :: l) s)) (Ico a 1) :=
    Integrable.congr htail hrightEq.symm
  constructor
  · rw [← hunion]
    exact hleft.union hright
  · rw [← hunion,
      setIntegral_union Ico_disjoint_Ico_same measurableSet_Ico hleft hright]
    rw [integral_congr_ae hleftEq, integral_congr_ae hrightEq,
      (grid_integral_const t a (u 0) hta).2]

private lemma grid_step_integral_after {l : Grid k} {t : ℝ} {p : Mat k}
    (ht : t < 1) (hl : Grid.After t p l) (u : ℕ → ℝ) :
    IntegrableOn (fun s => u (Grid.index l s)) (Ico t 1) ∧
      (∫ s in Ico t 1, u (Grid.index l s)) =
        (Grid.times l 0 - t) * u 0 +
          ∑ i ∈ Finset.range l.length,
            (Grid.times l (i + 1) - Grid.times l i) * u (i + 1) := by
  induction l generalizing t p u with
  | nil =>
      simpa only [Grid.index, Grid.times, List.length_nil, Finset.range_zero,
        Finset.sum_empty, add_zero] using grid_integral_const t 1 (u 0) ht.le
  | cons x l ih =>
      rcases x with ⟨a, q⟩
      rcases hl with ⟨hta, ha, hqp, htail⟩
      rcases ih (t := a) (p := q) (u := fun i => u (i + 1)) ha htail with
        ⟨hint, heq⟩
      have hsplit := grid_step_integral_split t a q l u hta.le ha.le hint
      refine ⟨hsplit.1, ?_⟩
      rw [hsplit.2, heq]
      simp only [List.length_cons, Finset.sum_range_succ', Grid.times,
        Nat.zero_add] <;> ring

private lemma grid_step_integral_aux {l : Grid k} (hl : l.Valid) (u : ℕ → ℝ) :
    IntegrableOn (fun s => u (Grid.index l s)) unitTime ∧
    ∫ s in unitTime, u (Grid.index l s) = l.times 0 * u 0 +
      ∑ i ∈ Finset.range l.length, (l.times (i + 1) - l.times i) * u (i + 1) := by
  cases l with
  | nil =>
      simpa [Grid.index, Grid.times, unitTime] using
        grid_integral_const 0 1 (u 0) (by norm_num)
  | cons x l =>
      rcases x with ⟨a, q⟩
      rcases hl with ⟨ha0, ha1, hq, htail⟩
      rcases grid_step_integral_after ha1 htail (fun i => u (i + 1)) with
        ⟨hint, heq⟩
      have hsplit := grid_step_integral_split 0 a q l u ha0 ha1.le hint
      refine ⟨?_, ?_⟩
      · simpa only [unitTime] using hsplit.1
      · change (∫ s in Ico (0 : ℝ) 1, u (Grid.index ((a, q) :: l) s)) = _
        rw [hsplit.2, heq]
        simp only [List.length_cons, Finset.sum_range_succ', Grid.times,
          Nat.zero_add, sub_zero] <;> ring

theorem Grid.step_integral {l : Grid k} (hl : l.Valid) (u : ℕ → ℝ) :
    IntegrableOn (fun s => u (Grid.index l s)) unitTime ∧
    ∫ s in unitTime, u (Grid.index l s) = l.times 0 * u 0 +
      ∑ i ∈ Finset.range l.length, (l.times (i + 1) - l.times i) * u (i + 1) := by
  exact grid_step_integral_aux hl u

end SpinGlass
