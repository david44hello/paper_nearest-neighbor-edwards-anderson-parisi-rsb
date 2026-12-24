-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.GapDefs

/-! The dyadic approximations of the Parisi solution as scalar recursions. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass.Gap

/-- `k` steps of length `h` from time `s₀` and level `p` on. -/
def unif (β : ℝ) (ν : ProbabilityMeasure Level) (h : ℝ) : ℕ → ℝ → ℝ → Levels
  | 0, _, _ => []
  | k + 1, s₀, p => (cdf ν s₀, p + β ^ 2 * h) :: unif β ν h k (s₀ + h) (p + β ^ 2 * h)

theorem cdf_mono (ν : ProbabilityMeasure Level) {s t : ℝ} (h : s ≤ t) : cdf ν s ≤ cdf ν t :=
  measureReal_mono fun q hq => show (q : ℝ) ≤ t from le_trans (show (q : ℝ) ≤ s from hq) h

theorem cdf_mem (ν : ProbabilityMeasure Level) (s : ℝ) : 0 ≤ cdf ν s ∧ cdf ν s ≤ 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

theorem unif_facts (β : ℝ) (ν : ProbabilityMeasure Level) {h : ℝ} (hh : 0 ≤ h) :
    ∀ (k : ℕ) (s₀ p : ℝ), (∀ a ≤ cdf ν s₀, Weak a p (unif β ν h k s₀ p)) ∧
      top p (unif β ν h k s₀ p) = p + k * (β ^ 2 * h) ∧
      val p (unif β ν h k s₀ p) = stepSolution β ν h k s₀ ∧
      ∀ s, ∃ j ≤ k, levelAt p (unif β ν h k s₀ p) s = p + j * (β ^ 2 * h) ∧
        (∀ i < j, cdf ν (s₀ + i * h) ≤ s) ∧ (j < k → s < cdf ν (s₀ + j * h))
  | 0, s₀, p => ⟨fun _ _ => trivial, by simp [unif, top], rfl, fun s =>
      ⟨0, le_rfl, by simp [unif, levelAt], by simp, by simp⟩⟩
  | k + 1, s₀, p => by
    obtain ⟨h1, h2, h3, h4⟩ := unif_facts β ν hh k (s₀ + h) (p + β ^ 2 * h)
    have hp : 0 ≤ β ^ 2 * h := by positivity
    refine ⟨fun a ha => ⟨ha, (cdf_mem ν s₀).2, by linarith,
      h1 _ (cdf_mono ν (by linarith))⟩, ?_, ?_, fun s => ?_⟩
    · simp only [unif, top]; rw [h2]; push_cast; ring
    · simp only [unif, val]
      rw [h3, add_sub_cancel_left]
      rfl
    · by_cases hs : s < cdf ν s₀
      · exact ⟨0, Nat.zero_le _, by simp [unif, levelAt, hs], by simp, fun _ => by simpa using hs⟩
      · obtain ⟨j, hj, h5, h6, h7⟩ := h4 s
        refine ⟨j + 1, by omega, ?_, fun i hi => ?_, fun hjk => ?_⟩
        · simp only [unif, levelAt, ite_eq_right hs]; rw [h5]; push_cast; ring
        · cases i with
          | zero => simpa using not_lt.mp hs
          | succ i =>
            have h8 := h6 i (by omega)
            rwa [show s₀ + h + i * h = s₀ + (i + 1 : ℕ) * h by push_cast; ring] at h8
        · have h8 := h7 (by omega)
          rwa [show s₀ + h + j * h = s₀ + (j + 1 : ℕ) * h by push_cast; ring] at h8

theorem grid_solution (β : ℝ) (ν : ProbabilityMeasure Level) (n : ℕ) : ∃ U : Levels,
    Weak 0 0 U ∧ top 0 U = β ^ 2 ∧
    stepSolution β ν ((1 - 0) / 2 ^ n) (2 ^ n) 0 0 = val 0 U 0 ∧
    ∀ s ∈ unitTime, β ^ 2 * quant ν s ≤ levelAt 0 U s ∧
      levelAt 0 U s ≤ β ^ 2 * (quant ν s + (1 / 2) ^ n) := by
  have hh : (0 : ℝ) < (1 - 0) / 2 ^ n := by positivity
  set h : ℝ := (1 - 0) / 2 ^ n with hdef
  have hpow : h = (1 / 2) ^ n := by rw [hdef, sub_zero, one_div_pow]
  have hN : ((2 ^ n : ℕ) : ℝ) * h = 1 := by rw [hdef]; push_cast; field_simp; ring
  obtain ⟨h1, h2, h3, h4⟩ := unif_facts β ν hh.le (2 ^ n) 0 0
  refine ⟨unif β ν h (2 ^ n) 0 0, h1 0 (cdf_mem ν 0).1, ?_, ?_, fun s hs => ?_⟩
  · rw [h2, zero_add]
    calc ((2 ^ n : ℕ) : ℝ) * (β ^ 2 * h) = β ^ 2 * (((2 ^ n : ℕ) : ℝ) * h) := by ring
      _ = β ^ 2 := by rw [hN, mul_one]
  · rw [h3]
  · obtain ⟨j, hj, h5, h6, h7⟩ := h4 s
    simp only [zero_add] at h5 h6 h7
    have hfin : volume {t : ℝ | t ∈ Ico (0 : ℝ) 1 ∧ cdf ν t ≤ s} ≠ ⊤ :=
      ((measure_mono fun t ht => ht.1).trans_lt (by simp : volume (Ico (0 : ℝ) 1) < ⊤)).ne
    have hlow : quant ν s ≤ j * h := by
      have hsub : {t : ℝ | t ∈ Ico (0 : ℝ) 1 ∧ cdf ν t ≤ s} ⊆ Ico 0 (j * h) := fun t ht => by
        refine ⟨ht.1.1, ?_⟩
        rcases hj.lt_or_eq with h8 | h8
        · by_contra h9
          have h10 := cdf_mono ν (not_lt.mp h9)
          exact absurd ((h7 h8).trans_le (h10.trans ht.2)) (lt_irrefl _)
        · rw [h8, hN]; exact ht.1.2
      have h9 := measureReal_mono (μ := volume) hsub measure_Ico_lt_top.ne
      rwa [Real.volume_real_Ico_of_le (by positivity), sub_zero] at h9
    have hup : (j : ℝ) * h ≤ quant ν s + h := by
      cases j with
      | zero =>
        have : 0 ≤ quant ν s := measureReal_nonneg
        simp only [Nat.cast_zero, zero_mul]; linarith
      | succ j =>
        have h8 := h6 j (by omega)
        have hj1 : (j : ℝ) * h < 1 := by
          rw [← hN]
          exact mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : j < 2 ^ n)) hh
        have hsub : Ico 0 (j * h) ⊆ {t : ℝ | t ∈ Ico (0 : ℝ) 1 ∧ cdf ν t ≤ s} := fun t ht =>
          ⟨⟨ht.1, ht.2.trans hj1⟩, (cdf_mono ν ht.2.le).trans h8⟩
        have h9 := measureReal_mono (μ := volume) hsub hfin
        rw [Real.volume_real_Ico_of_le (by positivity), sub_zero] at h9
        change (j : ℝ) * h ≤ quant ν s at h9
        push_cast
        linarith
    rw [h5, ← hpow]
    have hb : 0 ≤ β ^ 2 := sq_nonneg β
    constructor
    · calc β ^ 2 * quant ν s ≤ β ^ 2 * (j * h) := mul_le_mul_of_nonneg_left hlow hb
        _ = j * (β ^ 2 * h) := by ring
    · calc (j : ℝ) * (β ^ 2 * h) = β ^ 2 * (j * h) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hup hb

end SpinGlass.Gap
