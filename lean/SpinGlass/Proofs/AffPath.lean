-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.AffGridOf
public import SpinGlass.Proofs.HopfPair
public import SpinGlass.Proofs.ExtDense

/-! From slopes on the unit interval to their averages on the uniform grid. -/
@[expose] public section
noncomputable section
open MeasureTheory
namespace SpinGlass.Aff

private lemma volume_unit' : volume unitTime = 1 := by
  simp [unitTime]

private lemma box_norm {P : ℝ} {p : Path 2} (hP : 0 ≤ P) (hp : PathBox P p) (hl : L2P p) :
    normTwo p ≤ 2 * P := by
  rw [normTwo, Real.sqrt_le_left (by positivity)]
  have h1 : ∀ s ∈ unitTime, dotM (p s) (p s) ≤ (2 * P) ^ 2 := by
    intro s hs
    have h2 := frob_le_trace (hp.1.2.1 s hs).2
    have h3 := (hp.2 s hs).trace_nonneg
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
      Nat.cast_ofNat] at h3
    rw [← frob_sq]
    exact pow_le_pow_left₀ (frob_nonneg _) (by linarith) 2
  have h4 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := unitTime)
    (f := fun s => dotM (p s) (p s)) (C := (2 * P) ^ 2)
    (by rw [volume_unit']; exact ENNReal.one_lt_top) fun s hs => by
      rw [Real.norm_eq_abs, abs_of_nonneg (dotM_self_nonneg _)]; exact h1 s hs
  rw [measureReal_def, volume_unit', ENNReal.toReal_one, mul_one] at h4
  exact (le_abs_self _).trans h4

private lemma grid_box {r : ℕ} {P : ℝ} {a : ℕ → Mat 2} (ha : Steps r P a) :
    L2P (gridOf (uniform r) a).path := by
  have h := gridOf_box (uniform r) ha
  exact Q2.sq (Grid.path_Q2 h.1)

theorem path_average (N : Network) {r : ℕ} (hr : 1 ≤ r) {P : ℝ} (hP : 0 ≤ P)
    {p : Site N → Path 2} (hp : ∀ x, PathBox P (p x)) :
    ∃ a : Site N → ℕ → Mat 2, (∀ x, Steps r P (a x)) ∧
      (∀ (B : ℝ) (q : ℕ → Mat 2), Steps r B q → ∀ x,
        pair (p x) (gridOf (uniform r) q).path = stepPair (uniform r) (a x) q) ∧
      pathForm N p ≤ stepForm N (uniform r) a a + 10 * P ^ 2 / Real.sqrt ((r : ℝ) + 1) := by
  choose a ha hpair hdist using fun x => exists_average hr hP (hp x)
  refine ⟨a, ha, fun B q hq x => hpair x B q hq, ?_⟩
  have hn : (0 : ℝ) < N.n := by exact_mod_cast N.positive
  set w := Real.sqrt ((r : ℝ) + 1) with hw
  have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hw0 : 0 < w := Real.sqrt_pos.mpr hr1
  let g : Site N → Path 2 := fun x => (gridOf (uniform r) (a x)).path
  have hpl : ∀ x, L2P (p x) := fun x => OrderedPath.sq_of_le (hp x).1 (hp x).2
  have hgl : ∀ x, L2P (g x) := fun x => grid_box (ha x)
  have hpn : ∀ x, normTwo (p x) ≤ 2 * P := fun x => box_norm hP (hp x) (hpl x)
  have hd : ∀ x, normTwo (p x - g x) ≤ 5 / 2 * P / w := by
    intro x
    rw [normTwo, Real.sqrt_le_left (by positivity)]
    refine (hdist x).trans ?_
    rw [div_pow, hw, Real.sq_sqrt hr1.le]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg P]) hr1.le
  -- the pairing of the averages is at most the one of the path with a grid path
  have hgg : ∀ x y, pair (g x) (g y) = stepPair (uniform r) (a x) (a y) := fun x y =>
    gridOf_pair (uniform r) (ha x) (ha y)
  have hpg : ∀ x y, pair (p x) (g y) = pair (g x) (g y) := fun x y => by
    rw [hgg]; exact hpair x P (a y) (ha y)
  have key : ∀ x y, pair (p x) (p y) ≤ stepPair (uniform r) (a x) (a y) + 10 * P ^ 2 / w := by
    intro x y
    have h1 : pair (p x) (p y) = pair (p x) (p y - g y) + pair (g x) (g y) := by
      rw [pair_sub_right (hpl x) (hpl y) (hgl y), hpg]; ring
    have h2 := (le_abs_self _).trans (abs_pair_le (hpl x) ((hpl y).sub (hgl y)))
    have h3 : normTwo (p x) * normTwo (p y - g y) ≤ 2 * P * (5 / 2 * P / w) :=
      mul_le_mul (hpn x) (hd y) (normTwo_nonneg _) (by positivity)
    have h4 : 2 * P * (5 / 2 * P / w) = 5 * P ^ 2 / w := by ring
    have h5 : 5 * P ^ 2 / w ≤ 10 * P ^ 2 / w :=
      div_le_div_of_nonneg_right (by nlinarith [sq_nonneg P]) hw0.le
    rw [h1, hgg]
    linarith
  have hform : ∀ x, stepPair (uniform r) (a x) (actS N a x) =
      ∑ y, N.S x y * stepPair (uniform r) (a x) (a y) := by
    intro x
    simp only [stepPair, actS, actM, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h : dotM (a x j) (∑ y, N.S x y • a y j) = ∑ y, N.S x y * dotM (a x j) (a y j) := by
      simp only [dotM, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [pathForm, stepForm, avg, avg, div_add' _ _ _ hn.ne']
  refine div_le_div_of_nonneg_right ?_ hn.le
  calc ∑ x, ∑ y, N.S x y * pair (p x) (p y)
      ≤ ∑ x, (stepPair (uniform r) (a x) (actS N a x) + 10 * P ^ 2 / w) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [hform x]
        have h : 10 * P ^ 2 / w = ∑ y, N.S x y * (10 * P ^ 2 / w) := by
          rw [← Finset.sum_mul, N.row, one_mul]
        rw [h, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun y _ => ?_
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (key x y) (N.nonneg x y)
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring

end SpinGlass.Aff
