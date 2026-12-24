-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.AffClimb
public import SpinGlass.Proofs.AffRec
public import SpinGlass.Proofs.LimGrid
public import SpinGlass.Proofs.ExtPaths
public import SpinGlass.Proofs.HopfMatrix

/-! The dictionary between lists and step paths with numbered levels, and the average of a
path over the intervals of the uniform grid. -/
@[expose] public section
noncomputable section
open MeasureTheory
namespace SpinGlass.Aff
variable (c : FiniteLevels) {B : ℝ} {q : ℕ → Mat 2}

/-! ### The tails of the list -/

/-- The list of the pairs `(a i, u (i + 1))` for `m ≤ i < m + n`. -/
private def tailOf (a : ℕ → ℝ) (u : ℕ → Mat 2) : ℕ → ℕ → Grid 2
  | 0, _ => []
  | n + 1, m => (a m, u (m + 1)) :: tailOf a u n (m + 1)

private lemma ofFn_tail (a : ℕ → ℝ) (u : ℕ → Mat 2) (n m : ℕ) :
    (List.ofFn fun i : Fin n => (a (m + i), u (m + i + 1))) = tailOf a u n m := by
  induction n generalizing m with
  | zero => simp [tailOf]
  | succ n ih =>
    rw [List.ofFn_succ, tailOf, ← ih (m + 1)]
    simp only [Fin.val_zero, add_zero, Fin.val_succ]
    congr 2
    funext i
    rw [show m + (i.val + 1) = m + 1 + i.val by omega]

private lemma gridOf_eq (u : ℕ → Mat 2) : gridOf c u = tailOf (times c) u c.r 0 := by
  rw [← ofFn_tail]
  simp only [gridOf, zero_add]

private lemma tail_length (a : ℕ → ℝ) (u : ℕ → Mat 2) (n m : ℕ) :
    (tailOf a u n m).length = n := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih => simp [tailOf, ih]

private lemma tail_last (a : ℕ → ℝ) (u : ℕ → Mat 2) (n m : ℕ) :
    Grid.last (u m) (tailOf a u n m) = u (m + n) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    simp only [tailOf, Grid.last]
    rw [ih, show m + 1 + n = m + (n + 1) by omega]

private lemma tail_recursion (a : ℕ → ℝ) (u : ℕ → Mat 2) (f : Vec 2 → ℝ) (n m : ℕ) :
    Grid.recursion f (u m) (tailOf a u n m) =
      climb a (fun m => (2 : ℝ) • (u (m + 1) - u m)) f n m := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih => simp only [tailOf, Grid.recursion, climb, ih]

private lemma tail_index (a : ℕ → ℝ) (u u' : ℕ → Mat 2) (n m : ℕ) (s : ℝ) :
    Grid.index (tailOf a u n m) s = Grid.index (tailOf a u' n m) s := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih => simp only [tailOf, Grid.index, ih (m + 1)]

private lemma tail_value (a : ℕ → ℝ) (u : ℕ → Mat 2) (n m : ℕ) (s : ℝ) :
    Grid.valueAt (u m) (tailOf a u n m) s = u (m + Grid.index (tailOf a u n m) s) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    simp only [tailOf, Grid.valueAt, Grid.index]
    split_ifs
    · rfl
    · rw [ih, show m + 1 + Grid.index (tailOf a u n (m + 1)) s =
        m + (Grid.index (tailOf a u n (m + 1)) s + 1) by omega]

private lemma tail_times (a : ℕ → ℝ) (u : ℕ → Mat 2) (n m : ℕ) (h : a (m + n) = 1) {i : ℕ}
    (hi : i ≤ n) : Grid.times (tailOf a u n m) i = a (m + i) := by
  induction n generalizing m i with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact h.symm
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [tailOf, Grid.times]
      rw [ih (m + 1) (by rw [← h]; congr 1; omega) (by omega)]
      congr 1
      omega

private lemma tail_at (a : ℕ → ℝ) (u : ℕ → Mat 2) (n m j : ℕ) {s : ℝ} (hj : j ≤ n)
    (h1 : ∀ i < j, a (m + i) ≤ s) (h2 : j < n → s < a (m + j)) :
    Grid.valueAt (u m) (tailOf a u n m) s = u (m + j) := by
  induction n generalizing m j with
  | zero =>
    obtain rfl : j = 0 := by omega
    rfl
  | succ n ih =>
    simp only [tailOf, Grid.valueAt]
    cases j with
    | zero =>
      rw [if_pos (by simpa using h2 (by omega))]
      rfl
    | succ j =>
      rw [if_neg (by simpa using h1 0 (by omega)), ih (m + 1) j (by omega) (fun i hi => ?_)
        fun hj' => ?_]
      · congr 1; omega
      · rw [show m + 1 + i = m + (i + 1) by omega]
        exact h1 (i + 1) (by omega)
      · rw [show m + 1 + j = m + (j + 1) by omega]
        exact h2 (by omega)

private lemma tail_after {a : ℕ → ℝ} {u : ℕ → Mat 2} {r : ℕ} (ha : ∀ i < r, a i < a (i + 1))
    (h1 : ∀ i < r, a i < 1) (hu : ∀ m, (u (m + 1) - u m).PosSemidef) (n m : ℕ)
    (h : m + 1 + n = r) : Grid.After (a m) (u (m + 1)) (tailOf a u n (m + 1)) := by
  induction n generalizing m with
  | zero => trivial
  | succ n ih => exact ⟨ha m (by omega), h1 (m + 1) (by omega), hu (m + 1), ih (m + 1) (by omega)⟩

private lemma times_lt_one {i : ℕ} (hi : i < c.r) : times c i < 1 := by
  have h := times_spec c
  have key : ∀ n i, i + n + 1 = c.r → times c i < 1 := by
    intro n
    induction n with
    | zero =>
      intro i hi
      have h2 := h.inc i (by omega)
      rwa [show i + 1 = c.r by omega, h.top] at h2
    | succ n ih => exact fun i hi => (h.inc i (by omega)).trans (ih (i + 1) (by omega))
  exact key (c.r - i - 1) i (by omega)

private lemma gridOf_valid (hq : Steps c.r B q) : (gridOf c q).Valid := by
  have h := times_spec c
  have h1 : ∀ i < c.r, times c i < 1 := fun i hi => times_lt_one c hi
  rw [gridOf_eq]
  generalize hr : c.r = r at *
  cases r with
  | zero => trivial
  | succ r =>
    refine ⟨h.pos.le, h1 0 (by omega), ?_, tail_after h.inc h1 hq.inc r 0 (by omega)⟩
    have := hq.inc 0
    rwa [hq.zero, sub_zero] at this

theorem gridOf_last (hq : Steps c.r B q) : Grid.last 0 (gridOf c q) = q c.r := by
  rw [gridOf_eq, ← hq.zero, tail_last, zero_add]

theorem gridOf_box (hq : Steps c.r B q) : GridBox B (gridOf c q) :=
  ⟨gridOf_valid c hq, by rw [gridOf_last c hq]; exact hq.top⟩

theorem gridOf_recursion (hq : Steps c.r B q) (f : Vec 2 → ℝ) (x : Vec 2) :
    Grid.recursion f 0 (gridOf c q) x =
      climb (times c) (fun m => (2 : ℝ) • (q (m + 1) - q m)) f c.r 0 x := by
  rw [gridOf_eq, ← hq.zero, tail_recursion]

theorem gridOf_pair {B' : ℝ} {p : ℕ → Mat 2} (hp : Steps c.r B' p) (hq : Steps c.r B q) :
    pair (gridOf c p).path (gridOf c q).path = stepPair c p q := by
  have key : ∀ {B : ℝ} {u : ℕ → Mat 2}, Steps c.r B u → ∀ s ∈ unitTime,
      (gridOf c u).path s = u (Grid.index (gridOf c q) s) := by
    intro B u hu s hs
    rw [Grid.path, Set.indicator_of_mem hs, gridOf_eq, gridOf_eq, ← hu.zero, tail_value, zero_add,
      tail_index _ u q]
  have h1 : pair (gridOf c p).path (gridOf c q).path = ∫ s in unitTime,
      (fun j => dotM (p j) (q j)) (Grid.index (gridOf c q) s) :=
    setIntegral_congr_fun measurableSet_Ico fun s hs => by
      simp only
      rw [key hp s hs, key hq s hs]
  have ht : ∀ i ≤ c.r, Grid.times (gridOf c q) i = times c i := fun i hi => by
    rw [gridOf_eq, tail_times _ _ _ _ (by rw [zero_add]; exact (times_spec c).top) hi, zero_add]
  have hl : (gridOf c q).length = c.r := by rw [gridOf_eq, tail_length]
  rw [h1, (Grid.step_integral (gridOf_valid c hq) fun j => dotM (p j) (q j)).2, hl, stepPair,
    Finset.sum_range_succ', add_comm, ht 0 (by omega)]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [ht i (by omega), ht (i + 1) (by omega)]
    simp [mass]
  · simp [mass]

/-! ### Averages -/

/-- The cell `[j / (r + 1), (j + 1) / (r + 1))`. -/
private def cell (r j : ℕ) : Set ℝ := Set.Ico ((j : ℝ) / (r + 1)) (((j : ℝ) + 1) / (r + 1))

private lemma cell_sub {r j : ℕ} (hj : j ≤ r) : cell r j ⊆ unitTime := fun s hs => by
  have hr : (0 : ℝ) < r + 1 := by positivity
  have h1 : (j : ℝ) + 1 ≤ r + 1 := by exact_mod_cast Nat.succ_le_succ hj
  exact ⟨le_trans (by positivity) hs.1, hs.2.trans_le ((div_le_one hr).mpr h1)⟩

private lemma cell_left (r j : ℕ) : (j : ℝ) / (r + 1) ∈ cell r j :=
  ⟨le_rfl, div_lt_div_of_pos_right (by linarith) (by positivity)⟩

private lemma cell_vol (r j : ℕ) : volume.real (cell r j) = 1 / ((r : ℝ) + 1) := by
  rw [cell, Real.volume_real_Ico_of_le (cell_left r j).2.le]
  ring

private lemma cell_split {r : ℕ} {f : ℝ → ℝ} (hf : ∀ j ≤ r, IntegrableOn f (cell r j)) :
    ∫ s in unitTime, f s = ∑ j ∈ Finset.range (r + 1), ∫ s in cell r j, f s := by
  have hr : (0 : ℝ) < r + 1 := by positivity
  have hle : ∀ j : ℕ, (j : ℝ) / (r + 1) ≤ ((j + 1 : ℕ) : ℝ) / (r + 1) := fun j => by
    push_cast
    exact (cell_left r j).2.le
  have h := intervalIntegral.sum_integral_adjacent_intervals (f := f) (μ := volume)
    (a := fun j : ℕ => (j : ℝ) / (r + 1)) (n := r + 1) fun j hj => by
      rw [intervalIntegrable_iff_integrableOn_Ico_of_le (hle j)]
      have := hf j (Nat.lt_succ_iff.mp hj)
      simpa [cell] using this
  have e1 : ((r + 1 : ℕ) : ℝ) / ((r : ℝ) + 1) = 1 := by
    push_cast
    exact div_self hr.ne'
  simp only [e1, Nat.cast_zero, zero_div] at h
  rw [unitTime, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, ← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_of_le (hle j), ← integral_Ico_eq_integral_Ioc]
  simp [cell]

/-- The integral of the entries. -/
private def intM (I : Set ℝ) (M : ℝ → Mat 2) : Mat 2 := Matrix.of fun x y => ∫ s in I, M s x y

private lemma dotM_intM {I : Set ℝ} {M : ℝ → Mat 2}
    (hM : ∀ x y, IntegrableOn (fun s => M s x y) I) (D : Mat 2) :
    ∫ s in I, dotM (M s) D = dotM (intM I M) D := by
  have h1 : ∀ x, IntegrableOn (fun s => ∑ y, M s x y * D x y) I := fun x =>
    integrable_finset_sum _ fun y _ => (hM x y).mul_const _
  calc ∫ s in I, dotM (M s) D = ∑ x, ∫ s in I, ∑ y, M s x y * D x y :=
        integral_finset_sum _ fun x _ => h1 x
    _ = _ := Finset.sum_congr rfl fun x _ =>
        (integral_finset_sum _ fun y _ => (hM x y).mul_const _).trans
          (Finset.sum_congr rfl fun y _ => integral_mul_const _ _)

private lemma intM_psd {I : Set ℝ} (hI : MeasurableSet I) {M : ℝ → Mat 2}
    (hM : ∀ x y, IntegrableOn (fun s => M s x y) I) (h : ∀ s ∈ I, (M s).PosSemidef) :
    (intM I M).PosSemidef := by
  rw [psd_iff]
  refine ⟨?_, fun v => ?_⟩
  · ext x y
    simp only [Matrix.transpose_apply, intM, Matrix.of_apply]
    exact setIntegral_congr_fun hI fun s hs => (psd_symm (h s hs)).apply x y
  · rw [← dotM_intM hM]
    exact setIntegral_nonneg hI fun s hs => (psd_iff.mp (h s hs)).2 v

/-- The average over a cell. -/
private def cellAvg (r : ℕ) (p : Path 2) (j : ℕ) : Mat 2 := ((r : ℝ) + 1) • intM (cell r j) p

private lemma cell_const (r j : ℕ) (x : ℝ) : ∫ _ in cell r j, x = 1 / ((r : ℝ) + 1) * x := by
  rw [setIntegral_const, cell_vol, smul_eq_mul]

private lemma const_int (r j : ℕ) (x : ℝ) : IntegrableOn (fun _ => x) (cell r j) :=
  integrableOn_const (by simp [cell])

private lemma avg_sub {r j : ℕ} {p : Path 2}
    (hp : ∀ x y, IntegrableOn (fun s => p s x y) (cell r j)) (D : Mat 2) :
    ((r : ℝ) + 1) • intM (cell r j) (fun s => p s - D) = cellAvg r p j - D := by
  have hr : (r : ℝ) + 1 ≠ 0 := by positivity
  ext x y
  simp only [cellAvg, intM, Matrix.smul_apply, Matrix.of_apply, Matrix.sub_apply, smul_eq_mul]
  rw [integral_sub (hp x y) (const_int r j _), cell_const]
  field_simp

private lemma sub_avg {r j : ℕ} {p : Path 2}
    (hp : ∀ x y, IntegrableOn (fun s => p s x y) (cell r j)) (D : Mat 2) :
    ((r : ℝ) + 1) • intM (cell r j) (fun s => D - p s) = D - cellAvg r p j := by
  have hr : (r : ℝ) + 1 ≠ 0 := by positivity
  ext x y
  simp only [cellAvg, intM, Matrix.smul_apply, Matrix.of_apply, Matrix.sub_apply, smul_eq_mul]
  rw [integral_sub (const_int r j _) (hp x y), cell_const]
  field_simp

/-- The average is the best constant. -/
private lemma avg_best {r j : ℕ} {p : Path 2}
    (hp : ∀ x y, MemLp (fun s => p s x y) 2 (volume.restrict (cell r j))) (D : Mat 2) :
    ∫ s in cell r j, dotM (p s - cellAvg r p j) (p s - cellAvg r p j) ≤
      ∫ s in cell r j, dotM (p s - D) (p s - D) := by
  have hfin : IsFiniteMeasure (volume.restrict (cell r j)) := ⟨by simp [cell]⟩
  have hr : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hi : ∀ x y, IntegrableOn (fun s => p s x y) (cell r j) := fun x y =>
    (hp x y).integrable (by norm_num)
  have hi' : ∀ x y, IntegrableOn (fun s => (p s - D) x y) (cell r j) := fun x y =>
    (hi x y).sub (const_int r j _)
  have h2 : IntegrableOn (fun s => dotM (p s - D) (p s - D)) (cell r j) := by
    refine integrable_finset_sum _ fun x _ => integrable_finset_sum _ fun y _ => ?_
    have h3 : MemLp (fun s => (p s - D) x y) 2 (volume.restrict (cell r j)) :=
      (hp x y).sub (memLp_const _)
    exact h3.integrable_mul h3
  set A := cellAvg r p j with hA
  have h3 : IntegrableOn (fun s => dotM (p s - D) (A - D)) (cell r j) :=
    integrable_finset_sum _ fun x _ => integrable_finset_sum _ fun y _ => (hi' x y).mul_const _
  have h4 : ∀ s, dotM (p s - A) (p s - A) =
      dotM (p s - D) (p s - D) - 2 * dotM (p s - D) (A - D) + dotM (A - D) (A - D) := fun s => by
    simp only [dotM, Fin.sum_univ_two, Matrix.sub_apply]
    ring
  have h5 : ∫ s in cell r j, dotM (p s - D) (A - D) =
      1 / ((r : ℝ) + 1) * dotM (A - D) (A - D) := by
    rw [dotM_intM hi']
    have h6 := avg_sub hi D
    rw [← hA] at h6
    rw [← h6, dotM_smul_left, dotM_smul_right]
    field_simp
  simp only [h4]
  have h7 : IntegrableOn (fun s => dotM (p s - D) (p s - D) - 2 * dotM (p s - D) (A - D))
    (cell r j) := h2.sub (h3.const_mul 2)
  rw [integral_add h7 (const_int r j _), integral_sub h2 (h3.const_mul 2), integral_const_mul, h5,
    cell_const]
  have h8 : 0 ≤ 1 / ((r : ℝ) + 1) * dotM (A - D) (A - D) :=
    mul_nonneg (by positivity) (dotM_self_nonneg _)
  linarith

private lemma uniform_times {r m : ℕ} (hm : m ≤ r) :
    times (uniform r) m = ((m : ℝ) + 1) / (r + 1) := by
  have h : m + 1 < (uniform r).r + 2 := by simp only [uniform]; omega
  rw [times, dif_pos h]
  simp [uniform]

private lemma uniform_mass {r j : ℕ} (hj : j ≤ r) : mass (uniform r) j = 1 / ((r : ℝ) + 1) := by
  rw [mass, uniform_times hj]
  cases j with
  | zero => simp
  | succ j =>
    rw [if_neg (by omega), Nat.add_sub_cancel, uniform_times (by omega)]
    push_cast
    ring

private lemma uniform_path {r j : ℕ} (hj : j ≤ r) (hq0 : q 0 = 0) {s : ℝ} (hs : s ∈ cell r j) :
    (gridOf (uniform r) q).path s = q j := by
  have hr : (0 : ℝ) < r + 1 := by positivity
  rw [Grid.path, Set.indicator_of_mem (cell_sub hj hs), gridOf_eq, ← hq0,
    tail_at (times (uniform r)) q (uniform r).r 0 j hj (fun i hi => ?_) fun hj' => ?_, zero_add]
  · rw [zero_add, uniform_times (by omega)]
    refine le_trans (div_le_div_of_nonneg_right ?_ hr.le) hs.1
    exact_mod_cast hi
  · rw [zero_add, uniform_times hj]
    exact hs.2

/-- The averages over the intervals of the uniform grid, with first value zero. -/
theorem exists_average {r : ℕ} (hr : 1 ≤ r) {P : ℝ} (hP : 0 ≤ P) {p : Path 2} (hp : PathBox P p) :
    ∃ a : ℕ → Mat 2, Steps r P a ∧
      (∀ (B : ℝ) (q : ℕ → Mat 2), Steps r B q →
        pair p (gridOf (uniform r) q).path = stepPair (uniform r) a q) ∧
      pair (p - (gridOf (uniform r) a).path) (p - (gridOf (uniform r) a).path) ≤
        6 * P ^ 2 / ((r : ℝ) + 1) := by
  have hr0 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  obtain ⟨ho, hbox⟩ := hp
  have hsq : ∀ j ≤ r, ∀ x y, MemLp (fun s => p s x y) 2 (volume.restrict (cell r j)) :=
    fun j hj x y => (ho.sq_of_le hbox x y).mono_measure (Measure.restrict_mono (cell_sub hj) le_rfl)
  have hfin : ∀ j, IsFiniteMeasure (volume.restrict (cell r j)) := fun j => ⟨by simp [cell]⟩
  have hint : ∀ j ≤ r, ∀ x y, IntegrableOn (fun s => p s x y) (cell r j) := fun j hj x y =>
    (hsq j hj x y).integrable (by norm_num)
  have hmeas : ∀ j, MeasurableSet (cell r j) := fun j => measurableSet_Ico
  have hnode : ∀ j ≤ r, (j : ℝ) / (r + 1) ∈ unitTime := fun j hj => cell_sub hj (cell_left r j)
  have hnext : ∀ j, j < r → ∀ s ∈ cell r j,
      (p (((j + 1 : ℕ) : ℝ) / (r + 1)) - p s).PosSemidef := fun j hj s hs => by
    refine ho.2.2 s (cell_sub hj.le hs) _ (hnode (j + 1) hj) ?_
    push_cast
    exact hs.2.le
  have hlow : ∀ j ≤ r, (cellAvg r p j - p ((j : ℝ) / (r + 1))).PosSemidef := fun j hj => by
    rw [← avg_sub (hint j hj)]
    exact (intM_psd (hmeas j) (fun x y => (hint j hj x y).sub (const_int r j _)) fun s hs =>
      ho.2.2 _ (hnode j hj) s (cell_sub hj hs) hs.1).smul hr0.le
  have hupp : ∀ j, j < r → (p (((j + 1 : ℕ) : ℝ) / (r + 1)) - cellAvg r p j).PosSemidef :=
    fun j hj => by
      rw [← sub_avg (hint j hj.le)]
      exact (intM_psd (hmeas j) (fun x y => (const_int r j _).sub (hint j hj.le x y))
        (hnext j hj)).smul hr0.le
  have htop : (P • (1 : Mat 2) - cellAvg r p r).PosSemidef := by
    rw [← sub_avg (hint r le_rfl)]
    exact (intM_psd (hmeas r) (fun x y => (const_int r r _).sub (hint r le_rfl x y)) fun s hs =>
      hbox s (cell_sub le_rfl hs)).smul hr0.le
  let a : ℕ → Mat 2 := fun j => if j = 0 then 0 else cellAvg r p (min j r)
  have a0 : a 0 = 0 := by simp [a]
  have aj : ∀ j, j ≠ 0 → j ≤ r → a j = cellAvg r p j := fun j h h' => by
    simp only [a, h, if_false, min_eq_left h']
  have hsteps : Steps r P a := by
    refine ⟨a0, fun m => ?_, fun m hm => ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos m with h | h
      · subst h
        rw [a0, sub_zero, aj 1 one_ne_zero hr]
        have := (hlow 1 hr).add (ho.2.1 _ (hnode 1 hr)).2
        rwa [sub_add_cancel] at this
      · rcases lt_or_ge m r with h1 | h1
        · rw [aj m h.ne' h1.le, aj (m + 1) (by omega) h1]
          have := (hlow (m + 1) h1).add (hupp m h1)
          rwa [sub_add_sub_cancel] at this
        · have : a (m + 1) = a m := by
            simp only [a, min_eq_right h1, min_eq_right (h1.trans (Nat.le_succ m)), h.ne',
              Nat.succ_ne_zero, if_false]
          rw [this, sub_self]
          exact Matrix.PosSemidef.zero
    · simp only [a, min_eq_right hm, min_self, show m ≠ 0 by omega, show r ≠ 0 by omega, if_false]
    · rw [aj r (by omega) le_rfl]
      exact htop
  refine ⟨a, hsteps, fun B q hq => ?_, ?_⟩
  · have h1 : ∀ j ≤ r, Set.EqOn (fun s => dotM (p s) ((gridOf (uniform r) q).path s))
        (fun s => dotM (p s) (q j)) (cell r j) := fun j hj s hs => by
      simp only [uniform_path hj hq.zero hs]
    have h2 : ∀ j ≤ r, IntegrableOn (fun s => dotM (p s) (q j)) (cell r j) := fun j hj =>
      integrable_finset_sum _ fun x _ => integrable_finset_sum _ fun y _ =>
        (hint j hj x y).mul_const _
    rw [pair, cell_split fun j hj => (h2 j hj).congr_fun (h1 j hj).symm (hmeas j), stepPair]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [setIntegral_congr_fun (hmeas j) (h1 j hj'), dotM_intM (hint j hj'), uniform_mass hj']
    rcases Nat.eq_zero_or_pos j with h | h
    · rw [h, hq.zero, dotM_zero_right, dotM_zero_right, mul_zero]
    · rw [aj j h.ne' hj', cellAvg, dotM_smul_left]
      field_simp
  · -- the traces at the nodes
    let T : ℕ → ℝ := fun j => if j = 0 then 0 else
      if j ≤ r then (p ((j : ℝ) / (r + 1))).trace else 2 * P
    have hP2 : (P • (1 : Mat 2)).trace = 2 * P := by
      simp [Matrix.trace_smul, Matrix.trace_one, mul_comm]
    have T0 : T 0 = 0 := by simp [T]
    have Tj : ∀ j, j ≠ 0 → j ≤ r → T j = (p ((j : ℝ) / (r + 1))).trace := fun j h h' => by
      simp only [T, h, h', if_false, if_true]
    have Tend : T (r + 1) = 2 * P := by simp [T]
    have hT : ∀ j ≤ r, ∀ s ∈ cell r j, (p s).trace ≤ T (j + 1) := fun j hj s hs => by
      rcases Nat.lt_or_ge j r with h | h
      · rw [Tj (j + 1) (by omega) h]
        exact trace_mono (hnext j h s hs)
      · obtain rfl : j = r := le_antisymm hj h
        rw [Tend, ← hP2]
        exact trace_mono (hbox s (cell_sub le_rfl hs))
    have hTinc : ∀ j ≤ r, T j ≤ T (j + 1) := fun j hj => by
      rcases Nat.eq_zero_or_pos j with h | h
      · subst h
        rw [T0]
        exact (ho.2.1 _ (hnode 0 hj)).2.trace_nonneg.trans (hT 0 hj _ (cell_left r 0))
      · rw [Tj j h.ne' hj]
        exact hT j hj _ (cell_left r j)
    -- the integral over one cell
    have hone : ∀ j ≤ r, ∫ s in cell r j, dotM (p s - a j) (p s - a j) ≤
        1 / ((r : ℝ) + 1) * (T (j + 1) - T j) ^ 2 := fun j hj => by
      have hD : ∃ D : Mat 2, D.trace = T j ∧ (∀ s ∈ cell r j, (p s - D).PosSemidef) ∧
          ∫ s in cell r j, dotM (p s - a j) (p s - a j) ≤
            ∫ s in cell r j, dotM (p s - D) (p s - D) := by
        rcases Nat.eq_zero_or_pos j with h | h
        · subst h
          refine ⟨0, by rw [T0, Matrix.trace_zero], fun s hs => ?_, by rw [a0]⟩
          rw [sub_zero]
          exact (ho.2.1 s (cell_sub hj hs)).2
        · refine ⟨p ((j : ℝ) / (r + 1)), (Tj j h.ne' hj).symm, fun s hs =>
            ho.2.2 _ (hnode j hj) s (cell_sub hj hs) hs.1, ?_⟩
          rw [aj j h.ne' hj]
          exact avg_best (hsq j hj) _
      obtain ⟨D, h1, h2, h3⟩ := hD
      refine h3.trans ?_
      rw [← cell_const r j]
      have hi : IntegrableOn (fun s => dotM (p s - D) (p s - D)) (cell r j) := by
        refine integrable_finset_sum _ fun x _ => integrable_finset_sum _ fun y _ => ?_
        have h4 : MemLp (fun s => (p s - D) x y) 2 (volume.restrict (cell r j)) :=
          (hsq j hj x y).sub (memLp_const _)
        exact h4.integrable_mul h4
      refine setIntegral_mono_on hi (const_int r j _) (hmeas j) fun s hs => ?_
      have h4 := frob_le_trace (h2 s hs)
      rw [Matrix.trace_sub, h1] at h4
      rw [← frob_sq]
      exact pow_le_pow_left₀ (frob_nonneg _) (h4.trans (by linarith [hT j hj s hs])) 2
    have h1 : ∀ j ≤ r, Set.EqOn (fun s => dotM ((p - (gridOf (uniform r) a).path) s)
        ((p - (gridOf (uniform r) a).path) s)) (fun s => dotM (p s - a j) (p s - a j))
        (cell r j) := fun j hj s hs => by
      simp only [Pi.sub_apply, uniform_path hj a0 hs]
    have h2 : ∀ j ≤ r, IntegrableOn (fun s => dotM (p s - a j) (p s - a j)) (cell r j) :=
      fun j hj => by
        refine integrable_finset_sum _ fun x _ => integrable_finset_sum _ fun y _ => ?_
        have h4 : MemLp (fun s => (p s - a j) x y) 2 (volume.restrict (cell r j)) :=
          (hsq j hj x y).sub (memLp_const _)
        exact h4.integrable_mul h4
    rw [pair, cell_split fun j hj => (h2 j hj).congr_fun (h1 j hj).symm (hmeas j)]
    have hT0 : ∀ j ≤ r + 1, 0 ≤ T j ∧ T j ≤ 2 * P := fun j hj => by
      rcases Nat.eq_zero_or_pos j with h | h
      · rw [h, T0]; exact ⟨le_rfl, by linarith⟩
      · rcases Nat.lt_or_ge r j with h' | h'
        · obtain rfl : j = r + 1 := by omega
          rw [Tend]; exact ⟨by linarith, le_rfl⟩
        · rw [Tj j h.ne' h', ← hP2]
          exact ⟨(ho.2.1 _ (hnode j h')).2.trace_nonneg, trace_mono (hbox _ (hnode j h'))⟩
    calc _ ≤ ∑ j ∈ Finset.range (r + 1), 1 / ((r : ℝ) + 1) * (2 * P * (T (j + 1) - T j)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj' : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [setIntegral_congr_fun (hmeas j) (h1 j hj')]
          refine (hone j hj').trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          have h3 := hTinc j hj'
          have h4 := hT0 j (by omega)
          have h5 := hT0 (j + 1) (by omega)
          nlinarith
      _ = 1 / ((r : ℝ) + 1) * (2 * P * (2 * P)) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_range_sub, Tend, T0, sub_zero]
      _ ≤ 6 * P ^ 2 / ((r : ℝ) + 1) := by
          rw [one_div, inv_mul_eq_div]
          exact div_le_div_of_nonneg_right (by nlinarith) hr0.le

end SpinGlass.Aff
