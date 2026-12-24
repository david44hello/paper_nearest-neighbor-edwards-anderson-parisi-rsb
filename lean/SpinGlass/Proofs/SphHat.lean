-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.SphDefs

/-! The tent functions and the covariance of the Brownian bridge. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Sph

/-- The tent on `[0,1]` with the top `1/2`, zero outside. -/
def hat (x : ℝ) : ℝ := max 0 (min x (1 - x))

private def clamp (x : ℝ) : ℝ := max 0 (min x 1)

/-- The covariance of the bridge, continued by zero. -/
private def bridge (u v : ℝ) : ℝ := min (clamp u) (clamp v) - clamp u * clamp v

private lemma clamp_mem (x : ℝ) : 0 ≤ clamp x ∧ clamp x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

private lemma clamp_low {x : ℝ} (h : x ≤ 0) : clamp x = 0 :=
  max_eq_left ((min_le_left _ _).trans h)

private lemma clamp_high {x : ℝ} (h : 1 ≤ x) : clamp x = 1 := by
  rw [clamp, min_eq_right h, max_eq_right zero_le_one]

private lemma clamp_mid {x : ℝ} (h : 0 ≤ x) (h' : x ≤ 1) : clamp x = x := by
  rw [clamp, min_eq_left h', max_eq_right h]

/-- The four regions. -/
private lemma regions (x : ℝ) :
    (clamp x = 0 ∧ clamp (2 * x) = 0 ∧ clamp (2 * x - 1) = 0 ∧ hat x = 0) ∨
    ((0 ≤ x ∧ 2 * x ≤ 1) ∧ clamp x = x ∧ clamp (2 * x) = 2 * x ∧ clamp (2 * x - 1) = 0 ∧
      hat x = x) ∨
    ((1 ≤ 2 * x ∧ x ≤ 1) ∧ clamp x = x ∧ clamp (2 * x) = 1 ∧ clamp (2 * x - 1) = 2 * x - 1 ∧
      hat x = 1 - x) ∨
    (clamp x = 1 ∧ clamp (2 * x) = 1 ∧ clamp (2 * x - 1) = 1 ∧ hat x = 0) := by
  rcases le_total x 0 with h | h
  · left
    exact ⟨clamp_low h, clamp_low (by linarith), clamp_low (by linarith),
      max_eq_left ((min_le_left _ _).trans h)⟩
  · rcases le_total (2 * x) 1 with h1 | h1
    · right; left
      refine ⟨⟨h, h1⟩, clamp_mid h (by linarith), clamp_mid (by linarith) h1,
        clamp_low (by linarith), ?_⟩
      rw [hat, min_eq_left (by linarith), max_eq_right h]
    · rcases le_total x 1 with h2 | h2
      · right; right; left
        refine ⟨⟨h1, h2⟩, clamp_mid h h2, clamp_high h1, clamp_mid (by linarith) (by linarith), ?_⟩
        rw [hat, min_eq_right (by linarith), max_eq_right (by linarith)]
      · right; right; right
        exact ⟨clamp_high h2, clamp_high h1, clamp_high (by linarith),
          max_eq_left ((min_le_right _ _).trans (by linarith))⟩

private lemma bridge_step (u v : ℝ) : bridge u v = hat u * hat v +
    1 / 2 * (bridge (2 * u) (2 * v) + bridge (2 * u - 1) (2 * v - 1)) := by
  unfold bridge
  rcases regions u with ⟨h1, h2, h3, h4⟩ | ⟨⟨h5, h6⟩, h1, h2, h3, h4⟩ | ⟨⟨h5, h6⟩, h1, h2, h3, h4⟩ |
      ⟨h1, h2, h3, h4⟩ <;>
    rcases regions v with ⟨g1, g2, g3, g4⟩ | ⟨⟨g5, g6⟩, g1, g2, g3, g4⟩ |
      ⟨⟨g5, g6⟩, g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩ <;>
    rw [h1, h2, h3, h4, g1, g2, g3, g4] <;> simp only [min_def] <;> split_ifs <;> linarith

private lemma bridge_bound (u v : ℝ) : |bridge u v| ≤ 1 := by
  obtain ⟨h1, h2⟩ := clamp_mem u
  obtain ⟨h3, h4⟩ := clamp_mem v
  unfold bridge
  rw [abs_le]
  constructor
  · rcases min_choice (clamp u) (clamp v) with h | h <;> rw [h] <;> nlinarith
  · have := min_le_left (clamp u) (clamp v)
    nlinarith [mul_nonneg h1 h3]

private lemma bridge_supp {u v : ℝ} (h : bridge u v ≠ 0) : 0 < u ∧ u < 1 := by
  obtain ⟨h3, h4⟩ := clamp_mem v
  constructor
  · by_contra h1
    apply h
    rw [bridge, clamp_low (not_lt.mp h1), min_eq_left h3]
    ring
  · by_contra h1
    apply h
    rw [bridge, clamp_high (not_lt.mp h1), min_eq_right h4]
    ring

private lemma hat_supp {u : ℝ} (h : hat u ≠ 0) : 0 < u ∧ u < 1 := by
  constructor
  · by_contra h1
    exact h (max_eq_left ((min_le_left _ _).trans (not_lt.mp h1)))
  · by_contra h1
    exact h (max_eq_left ((min_le_right _ _).trans (by linarith [not_lt.mp h1])))

/-- A sum with at most one term. -/
private lemma one_term {f : ℕ → ℝ} {x A : ℝ} {M : ℕ} (hA : 0 ≤ A)
    (h : ∀ k, f k ≠ 0 → 0 < x - k ∧ x - k < 1) (hf : ∀ k < M, |f k| ≤ A) :
    |∑ k ∈ Finset.range M, f k| ≤ A := by
  by_cases h1 : ∃ k ∈ Finset.range M, f k ≠ 0
  · obtain ⟨k, hk, h2⟩ := h1
    rw [Finset.sum_eq_single_of_mem k hk fun j _ hj => ?_]
    · exact hf k (Finset.mem_range.mp hk)
    · by_contra h3
      have h4 := h k h2
      have h5 := h j h3
      have h6 : (j : ℝ) < k + 1 := by linarith [h4.1, h4.2, h5.1, h5.2]
      have h7 : (k : ℝ) < j + 1 := by linarith [h4.1, h4.2, h5.1, h5.2]
      have h8 : j < k + 1 := by exact_mod_cast h6
      have h9 : k < j + 1 := by exact_mod_cast h7
      omega
  · push Not at h1
    rw [Finset.sum_eq_zero h1, abs_zero]
    exact hA

private lemma sum_pairs (f : ℕ → ℝ) (m : ℕ) : ∑ j ∈ Finset.range (2 * m), f j =
    ∑ k ∈ Finset.range m, (f (2 * k) + f (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

theorem hat_cov {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) (N : ℕ) :
    |min u v - u * v - ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n * ∑ k ∈ Finset.range (2 ^ n),
      hat (2 ^ n * u - k) * hat (2 ^ n * v - k)| ≤ (1 / 2 : ℝ) ^ N := by
  let R : ℕ → ℝ := fun n => ∑ k ∈ Finset.range (2 ^ n), bridge (2 ^ n * u - k) (2 ^ n * v - k)
  have hR : ∀ n, R n = ∑ k ∈ Finset.range (2 ^ n), hat (2 ^ n * u - k) * hat (2 ^ n * v - k) +
      1 / 2 * R (n + 1) := by
    intro n
    simp only [R]
    rw [pow_succ' 2 n, sum_pairs, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [bridge_step]
    have e1 : ∀ w : ℝ, (2 : ℝ) ^ (n + 1) * w - ((2 * k : ℕ) : ℝ) = 2 * (2 ^ n * w - k) :=
      fun w => by push_cast; ring
    have e2 : ∀ w : ℝ, (2 : ℝ) ^ (n + 1) * w - ((2 * k + 1 : ℕ) : ℝ) = 2 * (2 ^ n * w - k) - 1 :=
      fun w => by push_cast; ring
    rw [e1, e1, e2, e2]
  have h0 : R 0 = min u v - u * v := by
    simp only [R, pow_zero, Finset.range_one, Finset.sum_singleton, one_mul, Nat.cast_zero,
      sub_zero, bridge]
    rw [clamp_mid hu.1 hu.2, clamp_mid hv.1 hv.2]
  have key : ∀ N, min u v - u * v - ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n *
      ∑ k ∈ Finset.range (2 ^ n), hat (2 ^ n * u - k) * hat (2 ^ n * v - k) =
      (1 / 2 : ℝ) ^ N * R N := by
    intro N
    induction N with
    | zero => simp [h0]
    | succ N ih =>
      rw [Finset.sum_range_succ, ← sub_sub, ih, hR N, pow_succ]
      ring
  rw [key, abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_of_le_one_right (by positivity) ?_
  exact one_term (x := 2 ^ N * u) zero_le_one (fun k hk => bridge_supp hk)
    fun k _ => bridge_bound _ _

theorem hat_level (n : ℕ) (a : ℕ → ℝ) {A : ℝ} (ha : ∀ k < 2 ^ n, |a k| ≤ A) (u : ℝ) :
    |∑ k ∈ Finset.range (2 ^ n), a k * hat (2 ^ n * u - k)| ≤ A := by
  have hA : 0 ≤ A := (abs_nonneg _).trans (ha 0 (by positivity))
  refine one_term (x := 2 ^ n * u) hA (fun k hk => hat_supp (right_ne_zero_of_mul hk))
    fun k hk => ?_
  have h1 : 0 ≤ hat (2 ^ n * u - k) := le_max_left _ _
  have h2 : hat (2 ^ n * u - k) ≤ 1 := by
    refine max_le zero_le_one ?_
    rcases le_total (2 ^ n * u - k) 1 with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  rw [abs_mul, abs_of_nonneg h1]
  exact (mul_le_of_le_one_right (abs_nonneg _) h2).trans (ha k hk)

end SpinGlass.Sph
