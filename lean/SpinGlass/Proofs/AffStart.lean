-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.AffClass
public import SpinGlass.Proofs.AffInit
public import SpinGlass.Proofs.AffKernels
public import SpinGlass.Proofs.HopfGridCone

/-! The free energy without interaction is Lipschitz in the paths, and so is the value of a
step path. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass.Aff

/-- The number of times `a m, ..., a (m + n - 1)` up to `s`. -/
private def count (a : ℕ → ℝ) (s : ℝ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, m => if s < a m then 0 else count a s n (m + 1) + 1

private lemma count_le (a : ℕ → ℝ) (s : ℝ) (n m : ℕ) : count a s n m ≤ n := by
  induction n generalizing m with
  | zero => simp [count]
  | succ n ih =>
    simp only [count]
    split_ifs
    · omega
    · have := ih (m + 1); omega

private lemma valueAt_ofFn (a : ℕ → ℝ) (q : ℕ → Mat 2) (s : ℝ) (n m : ℕ) :
    Grid.valueAt (q m) (List.ofFn fun i : Fin n => (a (m + i), q (m + i + 1))) s =
      q (m + count a s n m) := by
  induction n generalizing m with
  | zero => simp [Grid.valueAt, count]
  | succ n ih =>
    rw [List.ofFn_succ]
    simp only [Grid.valueAt, count, Fin.val_zero, add_zero]
    split_ifs with h
    · rfl
    · have := ih (m + 1)
      have e : (fun i : Fin n => (a (m + (i.succ : Fin (n + 1))), q (m + (i.succ : Fin (n + 1)) + 1))) =
          fun i : Fin n => (a (m + 1 + i), q (m + 1 + i + 1)) := by
        funext i
        rw [Fin.val_succ, show m + ((i : ℕ) + 1) = m + 1 + i by omega]
      rw [e, this]
      congr 1
      omega

private lemma gridOf_path_apply (c : FiniteLevels) {q : ℕ → Mat 2} (h0 : q 0 = 0) {s : ℝ}
    (hs : s ∈ unitTime) : (gridOf c q).path s = q (count (times c) s c.r 0) := by
  have h := valueAt_ofFn (times c) q s c.r 0
  simp only [zero_add] at h
  rw [Grid.path, Set.indicator_of_mem hs, gridOf, ← h, h0]

private lemma volume_unit : volume unitTime = 1 := by
  simp [unitTime]

private lemma norm_spin {s : Vec 2} (hs : s ∈ spinPairs) : ‖s‖ ^ 2 = 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  rcases hs 0 with h0 | h0 <;> rcases hs 1 with h1 | h1 <;> rw [h0, h1] <;> norm_num

private lemma radius_sq_le {ν : FiniteLaw 2} (hν : ∀ s ∈ ν.supp, s ∈ spinPairs) :
    ν.radius ^ 2 ≤ 2 := by
  obtain ⟨s, hs, h⟩ := Finset.exists_mem_eq_sup' ν.nonempty fun s : Vec 2 => ‖s‖
  rw [FiniteLaw.radius, h]
  exact (norm_spin (hν s hs)).le

/-- The value of a step path is Lipschitz. -/
theorem stepValue_lipschitz (c : FiniteLevels) {ν : FiniteLaw 2} (hν : ∀ s ∈ ν.supp, s ∈ spinPairs)
    {B : ℝ} {p q : ℕ → Mat 2} (hp : Steps c.r B p) (hq : Steps c.r B q) :
    |ν.stepValue (gridOf c p) - ν.stepValue (gridOf c q)| ≤
      2 * ∑ j ∈ Finset.range (c.r + 1), frob (p j - q j) := by
  obtain ⟨ψ, -, h1, h2, -⟩ := path_convexity ν
  have hvp := (gridOf_box c hp).1
  have hvq := (gridOf_box c hq).1
  rw [← (h1 _ hvp).2, ← (h1 _ hvq).2]
  refine (h2 _ _ (Grid.path_Q2 hvq).1 (Grid.path_Q2 hvp).1).trans ?_
  set K := ∑ j ∈ Finset.range (c.r + 1), frob (p j - q j) with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => frob_nonneg _
  have hle : normOne ((gridOf c p).path - (gridOf c q).path) ≤ K := by
    have h3 : ∀ s ∈ unitTime, frob (((gridOf c p).path - (gridOf c q).path) s) ≤ K := by
      intro s hs
      rw [Pi.sub_apply, gridOf_path_apply c hp.zero hs, gridOf_path_apply c hq.zero hs]
      exact Finset.single_le_sum (f := fun j => frob (p j - q j)) (fun _ _ => frob_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (count_le _ _ _ _)))
    have h4 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := unitTime)
      (f := fun s => frob (((gridOf c p).path - (gridOf c q).path) s)) (C := K)
      (by rw [volume_unit]; exact ENNReal.one_lt_top) fun s hs => by
        rw [Real.norm_eq_abs, abs_of_nonneg (frob_nonneg _)]; exact h3 s hs
    rw [measureReal_def, volume_unit, ENNReal.toReal_one, mul_one] at h4
    exact (le_abs_self _).trans h4
  have h0 : 0 ≤ normOne ((gridOf c p).path - (gridOf c q).path) :=
    integral_nonneg fun _ => frob_nonneg _
  exact mul_le_mul (radius_sq_le hν) hle h0 (by norm_num)

private lemma siteKer_add (N : Network) {k : ℕ} (v : Fin k → Site N → Vec 2)
    (a b : Site N → Mat 2) :
    siteKer N v (fun x => a x + b x) = siteKer N v a + siteKer N v b := by
  ext i j
  simp only [siteKer, Matrix.add_apply, Matrix.of_apply, dotM_add_left, Finset.sum_add_distrib,
    mul_add]

private lemma siteKer_diag (N : Network) {k : ℕ} {v : Fin k → Site N → Vec 2}
    (hv : ∀ i x, v i x ∈ spinPairs) {a : Site N → Mat 2} {d : Site N → ℝ}
    (h : ∀ x, frob (a x) ≤ d x) (i : Fin k) : siteKer N v a i i ≤ 4 * ∑ x, d x := by
  have h1 : ∀ x, frob (ovl N v i i x) = 2 := fun x => by
    have h2 : dotM (ovl N v i i x) (ovl N v i i x) = 4 := by
      simp only [dotM, ovl, outer, Matrix.of_apply, Fin.sum_univ_two]
      rcases hv i x 0 with h0 | h0 <;> rcases hv i x 1 with h1 | h1 <;> rw [h0, h1] <;> norm_num
    rw [frob, h2, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [siteKer, Matrix.of_apply]
  have h3 : ∑ x, dotM (a x) (ovl N v i i x) ≤ ∑ x, d x * 2 :=
    Finset.sum_le_sum fun x _ => by
      have h4 := (le_abs_self _).trans (abs_dotM_le (a x) (ovl N v i i x))
      rw [h1] at h4
      linarith [h x]
  rw [← Finset.sum_mul] at h3
  linarith

private lemma tot_diag_le {k r : ℕ} {Q : ℕ → Mat k} {e : ℕ → ℝ} {i : Fin k}
    (h : ∀ m, Q m i i ≤ e m) : tot Q r i i ≤ ∑ m ∈ Finset.range r, e m := by
  rw [tot, Matrix.sum_apply]
  exact Finset.sum_le_sum fun m _ => h m

/-- One of the two inequalities. -/
private lemma site_upper (N : Network) (c : FiniteLevels) {k : ℕ} [NeZero k]
    {v : Fin k → Site N → Vec 2} (hv : ∀ i x, v i x ∈ spinPairs) {B : ℝ}
    {p q : Site N → ℕ → Mat 2} (hp : ∀ x, Steps c.r B (p x)) (hq : ∀ x, Steps c.r B (q x)) :
    Phi c (fun m => siteKer N v fun x => p x (m + 1) - p x m) -
        Phi c (fun m => siteKer N v fun x => q x (m + 1) - q x m) ≤
      16 * ∑ x, ∑ j ∈ Finset.range (c.r + 1), frob (p x j - q x j) := by
  -- the difference of the increments and its norm
  let D : ℕ → Site N → Mat 2 := fun m x => (q x (m + 1) - q x m) - (p x (m + 1) - p x m)
  let d : ℕ → Site N → ℝ := fun m x => frob (D m x)
  have hsymm : ∀ {A : Mat 2}, A.PosSemidef → A.IsSymm := fun {A} hA => by
    have := hA.1
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hD : ∀ m x, (D m x).IsSymm := fun m x =>
    (hsymm ((hq x).inc m)).sub (hsymm ((hp x).inc m))
  have h1 : ∀ m, (siteKer N v fun x => D m x + d m x • (1 : Mat 2)).PosSemidef := fun m =>
    siteKer_psd N v fun x => symm_add_psd (hD m x) le_rfl
  have h2 : ∀ m, (siteKer N v fun x => d m x • (1 : Mat 2)).PosSemidef := fun m =>
    siteKer_psd N v fun x => Matrix.PosSemidef.one.smul (frob_nonneg _)
  have hone : frob (1 : Mat 2) ≤ 2 := by
    have h := frob_le_trace (Matrix.PosSemidef.one (n := Fin 2) (R := ℝ))
    simpa using h
  have hbound : ∀ i, tot (fun m => siteKer N v fun x => D m x + d m x • (1 : Mat 2)) c.r i i ≤
      32 * ∑ x, ∑ j ∈ Finset.range (c.r + 1), frob (p x j - q x j) := by
    intro i
    have h3 : ∀ m x, frob (D m x + d m x • (1 : Mat 2)) ≤ 3 * d m x := fun m x => by
      have h4 := frob_add_le (D m x) (d m x • (1 : Mat 2))
      rw [frob_smul, abs_of_nonneg (frob_nonneg _)] at h4
      have h5 : d m x * frob (1 : Mat 2) ≤ d m x * 2 :=
        mul_le_mul_of_nonneg_left hone (frob_nonneg _)
      change _ ≤ 3 * frob (D m x)
      change frob (D m x) * frob (1 : Mat 2) ≤ frob (D m x) * 2 at h5
      linarith
    refine (tot_diag_le fun m => siteKer_diag N hv (h3 m) i).trans ?_
    have h6 : ∀ x, ∑ m ∈ Finset.range c.r, d m x ≤
        2 * ∑ j ∈ Finset.range (c.r + 1), frob (p x j - q x j) := by
      intro x
      have h7 : ∀ m, d m x ≤ frob (p x (m + 1) - q x (m + 1)) + frob (p x m - q x m) := by
        intro m
        have e : D m x = (p x m - q x m) - (p x (m + 1) - q x (m + 1)) := by
          simp only [D]; abel
        change frob (D m x) ≤ _
        rw [e]
        linarith [frob_sub_le (p x m - q x m) (p x (m + 1) - q x (m + 1))]
      refine (Finset.sum_le_sum fun m _ => h7 m).trans ?_
      rw [Finset.sum_add_distrib]
      have h8 : ∑ m ∈ Finset.range c.r, frob (p x (m + 1) - q x (m + 1)) ≤
          ∑ j ∈ Finset.range (c.r + 1), frob (p x j - q x j) := by
        rw [Finset.sum_range_succ']
        exact le_add_of_nonneg_right (frob_nonneg _)
      have h9 : ∑ m ∈ Finset.range c.r, frob (p x m - q x m) ≤
          ∑ j ∈ Finset.range (c.r + 1), frob (p x j - q x j) := by
        rw [Finset.sum_range_succ]
        exact le_add_of_nonneg_right (frob_nonneg _)
      linarith
    simp only [← Finset.mul_sum]
    rw [Finset.sum_comm]
    have h10 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => h6 x
    rw [← Finset.mul_sum] at h10
    have h11 : 0 ≤ ∑ x, ∑ j ∈ Finset.range (c.r + 1), frob (p x j - q x j) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => frob_nonneg _
    linarith
  have hpk : ∀ m, (siteKer N v fun x => p x (m + 1) - p x m).PosSemidef := fun m =>
    siteKer_psd N v fun x => (hp x).inc m
  have hqk : ∀ m, (siteKer N v fun x => q x (m + 1) - q x m).PosSemidef := fun m =>
    siteKer_psd N v fun x => (hq x).inc m
  have e1 : (fun m => (siteKer N v fun x => p x (m + 1) - p x m) +
      siteKer N v fun x => D m x + d m x • (1 : Mat 2)) = fun m =>
        (siteKer N v fun x => q x (m + 1) - q x m) + siteKer N v fun x => d m x • (1 : Mat 2) := by
    funext m
    rw [← siteKer_add, ← siteKer_add]
    congr 1
    funext x
    simp only [D]
    abel
  have h12 := (Phi_compare c hpk h1 hbound).1
  have h13 := (Phi_compare c hqk h2 (V := Finset.univ.sup' Finset.univ_nonempty fun i =>
    tot (fun m => siteKer N v fun x => d m x • (1 : Mat 2)) c.r i i) fun i =>
      Finset.le_sup' (fun i => tot (fun m =>
        siteKer N v fun x => d m x • (1 : Mat 2)) c.r i i) (Finset.mem_univ i)).2
  rw [e1] at h12
  linarith

/-- The free energy of independent site fields is Lipschitz in the paths. -/
theorem site_lipschitz (N : Network) (c : FiniteLevels) {k : ℕ} [NeZero k]
    {v : Fin k → Site N → Vec 2} (hv : ∀ i x, v i x ∈ spinPairs) {B : ℝ}
    {p q : Site N → ℕ → Mat 2} (hp : ∀ x, Steps c.r B (p x)) (hq : ∀ x, Steps c.r B (q x)) :
    |Phi c (fun m => siteKer N v fun x => p x (m + 1) - p x m) -
        Phi c (fun m => siteKer N v fun x => q x (m + 1) - q x m)| ≤
      16 * ∑ x, ∑ j ∈ Finset.range (c.r + 1), frob (p x j - q x j) := by
  refine abs_le.mpr ⟨?_, site_upper N c hv hp hq⟩
  have h := site_upper N c hv hq hp
  simp only [fun x j => frob_sub_comm (q x j) (p x j)] at h
  linarith

end SpinGlass.Aff
