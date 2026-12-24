-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.SphPerm

/-! From the identities at the old levels to the full conditional law of a new overlap. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Sph

variable {Q : ℝ} {L : Measure Matrices} {g : ℝ → ℝ}

/-- The identities for the first and the second moment and at the old levels. -/
structure RowIdentities (L : Measure Matrices) (g : ℝ → ℝ) : Prop where
  first : ∀ n : ℕ, 1 ≤ n → ∀ F : Matrices → ℝ, Old n F →
    (n : ℝ) * ∫ R, F R * |R 0 n| ∂L = ∫ R, F R * (g 0 + ∑ k ∈ Finset.Ico 1 n, |R 0 k|) ∂L
  level : ∀ n j : ℕ, 1 ≤ j → j < n → ∀ F : Matrices → ℝ, Old n F →
    (n : ℝ) * ∫ R, F R * max (|R 0 n| - |R 0 j|) 0 ∂L =
      ∫ R, F R * (g |R 0 j| + ∑ k ∈ Finset.Ico 1 n, max (|R 0 k| - |R 0 j|) 0) ∂L

private lemma measurable_absEntry (i j : ℕ) : Measurable fun R : Matrices => |R i j| :=
  measurable_abs.comp ((measurable_pi_apply j).comp (measurable_pi_apply i))

private lemma int_mul [IsProbabilityMeasure L] {F G : Matrices → ℝ} (hF : boundedBorel F)
    (hG : Measurable G) {C : ℝ} (hb : ∀ᵐ R ∂L, |G R| ≤ C) : Integrable (fun R => F R * G R) L := by
  obtain ⟨B, hB⟩ := hF.2
  refine Integrable.of_bound (hF.1.mul hG).aestronglyMeasurable (B * C) (hb.mono fun R hR => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hB R) hR (abs_nonneg _) ((abs_nonneg _).trans (hB R))

/-- The level may be chosen by looking at the old labels. -/
theorem level_select (hL : Overlaps Q L) (hg : Measurable g) (hgb : ∃ B, ∀ x ∈ Set.Icc 0 Q, |g x| ≤ B)
    (hgQ : g Q = 0) (hR : RowIdentities L g) {n : ℕ} (hn : 1 ≤ n) {F τ : Matrices → ℝ}
    (hF : Old n F) (hτ : Measurable τ)
    (hd : ∀ R R' : Matrices, (∀ a < n, ∀ b < n, R a b = R' a b) → τ R = τ R')
    (hv : ∀ R, τ R = 0 ∨ τ R = Q ∨ ∃ k ∈ Finset.Ico 1 n, τ R = |R 0 k|) :
    (n : ℝ) * ∫ R, F R * max (|R 0 n| - τ R) 0 ∂L =
      ∫ R, F R * (g (τ R) + ∑ k ∈ Finset.Ico 1 n, max (|R 0 k| - τ R) 0) ∂L := by
  have hprob := hL.prob
  obtain ⟨B, hB⟩ := hgb
  have hsb : ∀ᵐ R ∂L, ∀ j, |R 0 j| ≤ Q := hL.bound.mono fun R h j => h 0 j
  have hQ0 : 0 ≤ Q := by
    obtain ⟨R, h⟩ := hsb.exists
    exact (abs_nonneg _).trans (h 0)
  -- for a level `σ` with values in `[0,Q]` both sides are integrals of `F` against one function
  have mp {σ : Matrices → ℝ} (hσ : Measurable σ) (j : ℕ) :
      Measurable fun R : Matrices => max (|R 0 j| - σ R) 0 :=
    ((measurable_absEntry 0 j).sub hσ).max measurable_const
  have bp {σ : Matrices → ℝ} (ht : ∀ᵐ R ∂L, σ R ∈ Set.Icc 0 Q) (j : ℕ) :
      ∀ᵐ R ∂L, |max (|R 0 j| - σ R) 0| ≤ Q := by
    filter_upwards [hsb, ht] with R h1 h2
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [h1 j, h2.1]) hQ0
  have ms {σ : Matrices → ℝ} (hσ : Measurable σ) :
      Measurable fun R : Matrices => g (σ R) + ∑ k ∈ Finset.Ico 1 n, max (|R 0 k| - σ R) 0 :=
    (hg.comp hσ).add (Finset.measurable_fun_sum _ fun j _ => mp hσ j)
  have bs {σ : Matrices → ℝ} (ht : ∀ᵐ R ∂L, σ R ∈ Set.Icc 0 Q) :
      ∀ᵐ R ∂L, |g (σ R) + ∑ k ∈ Finset.Ico 1 n, max (|R 0 k| - σ R) 0| ≤
        B + ∑ _j ∈ Finset.Ico 1 n, Q := by
    filter_upwards [ht, ae_all_iff.mpr (bp ht)] with R h1 h2
    exact (abs_add_le _ _).trans (add_le_add (hB _ h1) ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => h2 j)))
  have hτI : ∀ᵐ R ∂L, τ R ∈ Set.Icc 0 Q := by
    filter_upwards [hsb] with R h
    rcases hv R with h1 | h1 | ⟨k, -, h1⟩
    · rw [h1]; exact ⟨le_rfl, hQ0⟩
    · rw [h1]; exact ⟨hQ0, le_rfl⟩
    · rw [h1]; exact ⟨abs_nonneg _, h k⟩
  -- the claim for a multiplier
  let C (F : Matrices → ℝ) : Prop := (n : ℝ) * ∫ R, F R * max (|R 0 n| - τ R) 0 ∂L =
      ∫ R, F R * (g (τ R) + ∑ k ∈ Finset.Ico 1 n, max (|R 0 k| - τ R) 0) ∂L
  have hadd {A : Matrices → ℝ} (hA : Old n A) {p : Matrices → Prop} (hp : MeasurableSet {R | p R})
      [DecidablePred p] (h1 : C fun R => if p R then A R else 0)
      (h2 : C fun R => if p R then 0 else A R) : C A := by
    obtain ⟨D, hD⟩ := hA.1.2
    have hD0 (R : Matrices) : 0 ≤ D := (abs_nonneg _).trans (hD R)
    have b1 : boundedBorel fun R => if p R then A R else 0 :=
      ⟨Measurable.ite hp hA.1.1 measurable_const, D, fun R => by
        by_cases h : p R <;> simp [h, hD R, hD0 R]⟩
    have b2 : boundedBorel fun R => if p R then 0 else A R :=
      ⟨Measurable.ite hp measurable_const hA.1.1, D, fun R => by
        by_cases h : p R <;> simp [h, hD R, hD0 R]⟩
    have hs (R : Matrices) : A R = (if p R then A R else 0) + if p R then 0 else A R := by
      by_cases h : p R <;> simp [h]
    have e1 : ∫ R, A R * max (|R 0 n| - τ R) 0 ∂L =
        ∫ R, (if p R then A R else 0) * max (|R 0 n| - τ R) 0 ∂L +
        ∫ R, (if p R then 0 else A R) * max (|R 0 n| - τ R) 0 ∂L := by
      rw [← integral_add (int_mul b1 (mp hτ n) (bp hτI n)) (int_mul b2 (mp hτ n) (bp hτI n))]
      exact integral_congr_ae (Eventually.of_forall fun R => by
        simp only []; rw [← add_mul, ← hs R])
    have e2 : ∫ R, A R * (g (τ R) + ∑ k ∈ Finset.Ico 1 n, max (|R 0 k| - τ R) 0) ∂L =
        ∫ R, (if p R then A R else 0) * (g (τ R) + ∑ k ∈ Finset.Ico 1 n, max (|R 0 k| - τ R) 0) ∂L +
        ∫ R, (if p R then 0 else A R) *
          (g (τ R) + ∑ k ∈ Finset.Ico 1 n, max (|R 0 k| - τ R) 0) ∂L := by
      rw [← integral_add (int_mul b1 (ms hτ) (bs hτI)) (int_mul b2 (ms hτ) (bs hτI))]
      exact integral_congr_ae (Eventually.of_forall fun R => by
        simp only []; rw [← add_mul, ← hs R])
    change (n : ℝ) * ∫ R, A R * max (|R 0 n| - τ R) 0 ∂L = _
    rw [e1, e2, mul_add]
    exact congrArg₂ (· + ·) h1 h2
  -- the level may be replaced where the multiplier vanishes
  have swap {A : Matrices → ℝ} {σ : Matrices → ℝ} (h : ∀ R, A R ≠ 0 → τ R = σ R)
      (hc : (n : ℝ) * ∫ R, A R * max (|R 0 n| - σ R) 0 ∂L =
        ∫ R, A R * (g (σ R) + ∑ k ∈ Finset.Ico 1 n, max (|R 0 k| - σ R) 0) ∂L) : C A := by
    have e1 : ∀ R, A R * max (|R 0 n| - τ R) 0 = A R * max (|R 0 n| - σ R) 0 := fun R => by
      by_cases h0 : A R = 0
      · rw [h0, zero_mul, zero_mul]
      · rw [h R h0]
    have e2 : ∀ R, A R * (g (τ R) + ∑ k ∈ Finset.Ico 1 n, max (|R 0 k| - τ R) 0) =
        A R * (g (σ R) + ∑ k ∈ Finset.Ico 1 n, max (|R 0 k| - σ R) 0) := fun R => by
      by_cases h0 : A R = 0
      · rw [h0, zero_mul, zero_mul]
      · rw [h R h0]
    change (n : ℝ) * ∫ R, A R * max (|R 0 n| - τ R) 0 ∂L = _
    simp only [e1, e2]
    exact hc
  have oldL {A : Matrices → ℝ} (hA : Old n A) {p : Matrices → Prop} (hp : MeasurableSet {R | p R})
      [DecidablePred p] (hpd : ∀ R R' : Matrices, (∀ a < n, ∀ b < n, R a b = R' a b) → (p R ↔ p R')) :
      Old n (fun R => if p R then A R else 0) ∧ Old n fun R => if p R then 0 else A R := by
    obtain ⟨D, hD⟩ := hA.1.2
    have hD0 (R : Matrices) : 0 ≤ D := (abs_nonneg _).trans (hD R)
    refine ⟨⟨⟨Measurable.ite hp hA.1.1 measurable_const, D, fun R => ?_⟩, fun R R' h => ?_⟩,
      ⟨Measurable.ite hp measurable_const hA.1.1, D, fun R => ?_⟩, fun R R' h => ?_⟩
    · by_cases h : p R <;> simp [h, hD R, hD0 R]
    · simp only [hpd R R' h, hA.2 R R' h]
    · by_cases h : p R <;> simp [h, hD R, hD0 R]
    · simp only [hpd R R' h, hA.2 R R' h]
  have zero {A : Matrices → ℝ} (hA : Old n A) (h : ∀ R, A R ≠ 0 → τ R = 0) : C A := by
    refine swap (σ := fun _ => 0) h ?_
    have := hR.first n hn A hA
    have ha (t : ℝ) : max |t| 0 = |t| := max_eq_left (abs_nonneg t)
    simpa only [sub_zero, ha] using this
  have top {A : Matrices → ℝ} (h : ∀ R, A R ≠ 0 → τ R = Q) : C A := by
    refine swap (σ := fun _ => Q) h ?_
    have e1 : ∫ R, A R * max (|R 0 n| - Q) 0 ∂L = 0 := integral_eq_zero_of_ae (hsb.mono fun R h => by
      simp [max_eq_right (sub_nonpos.mpr (h n))])
    have e2 : ∫ R, A R * (g Q + ∑ k ∈ Finset.Ico 1 n, max (|R 0 k| - Q) 0) ∂L = 0 :=
      integral_eq_zero_of_ae (hsb.mono fun R h => by
        simp [hgQ, fun k => max_eq_right (sub_nonpos.mpr (h k))])
    rw [e1, e2, mul_zero]
  have lev {A : Matrices → ℝ} (hA : Old n A) {k : ℕ} (hk : k ∈ Finset.Ico 1 n)
      (h : ∀ R, A R ≠ 0 → τ R = |R 0 k|) : C A := by
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
    exact swap (σ := fun R => |R 0 k|) h (hR.level n k h1 h2 A hA)
  -- one value of `τ` after the other
  have main (m : ℕ) (hm : m ≤ n) : ∀ A : Matrices → ℝ, Old n A →
      (∀ R, A R ≠ 0 → τ R = 0 ∨ τ R = Q ∨ ∃ k ∈ Finset.Ico 1 m, τ R = |R 0 k|) → C A := by
    induction m with
    | zero =>
      intro A hA h
      have hp : MeasurableSet {R : Matrices | τ R = 0} := measurableSet_eq_fun hτ measurable_const
      have ho := oldL hA hp fun R R' h => by rw [hd R R' h]
      refine hadd hA hp (zero ho.1 fun R h1 => ?_) (top fun R h1 => ?_)
      · by_contra h2; simp [h2] at h1
      · have h2 : τ R ≠ 0 := fun h2 => by simp [h2] at h1
        rcases h R (by simpa [h2] using h1) with h3 | h3 | ⟨k, h3, -⟩
        · exact absurd h3 h2
        · exact h3
        · simp at h3
    | succ m ih =>
      intro A hA h
      by_cases hm0 : m = 0
      · subst hm0
        exact ih (by omega) A hA fun R h1 => by simpa using h R h1
      have hp : MeasurableSet {R : Matrices | τ R = |R 0 m|} :=
        measurableSet_eq_fun hτ (measurable_absEntry 0 m)
      have ho := oldL hA hp fun R R' h => by rw [hd R R' h, h 0 (by omega) m (by omega)]
      refine hadd hA hp (lev ho.1 (k := m) (Finset.mem_Ico.mpr (by omega)) fun R h1 => ?_)
        (ih (by omega) _ ho.2 fun R h1 => ?_)
      · by_contra h2; simp [h2] at h1
      · have h2 : τ R ≠ |R 0 m| := fun h2 => by simp [h2] at h1
        rcases h R (by simpa [h2] using h1) with h3 | h3 | ⟨k, h3, h4⟩
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
        · refine Or.inr (Or.inr ⟨k, ?_, h4⟩)
          have : k ≠ m := fun hk => h2 (hk ▸ h4)
          rw [Finset.mem_Ico] at h3 ⊢
          omega
  exact main n le_rfl F hF fun R _ => hv R

end SpinGlass.Sph
