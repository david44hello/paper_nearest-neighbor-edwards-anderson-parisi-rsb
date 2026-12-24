-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.AffCont
public import SpinGlass.Proofs.AffBest
public import SpinGlass.Proofs.AffDrift

/-! The one-sided comparison: the free energy with interaction is bounded by the free energy
without interaction at some paths, uniformly in the network, the states and the slopes. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass.Aff

theorem Tuned.weaken {c : FiniteLevels} {k : ℕ} {Q : ℕ → Mat k} {y₀ y₁ : ℝ}
    {D : Joint c k → Joint c k → ℝ} (h : Tuned c Q y₁ D) (hy : y₀ ≤ y₁) : Tuned c Q y₀ D := by
  obtain ⟨R, δ, y, a, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨R, δ, y, a, h1, h2, h3, h4, hy.trans h5, h6⟩

theorem grid_comparison (C : CascadeRecursion) {β P B : ℝ} (hβ : 0 < β) (hP : 0 ≤ P)
    (hB : β ^ 2 / 4 * (2 + P) ≤ B) {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ N : Network, (∀ x y, N.S x y ≤ b) → ∀ (k : ℕ) [NeZero k]
      (v : Fin k → Site N → Vec 2), (∀ i x, v i x ∈ spinPairs) →
      ∀ p : Site N → ℕ → Mat 2, (∀ x, Steps r P (p x)) →
        ∃ u : Site N → ℕ → Mat 2, (∀ x, Steps r B (u x)) ∧
          Phi (uniform r) (netQ N β v 1 fun _ _ => 0) ≤
            Phi (uniform r) (netQ N β v 0 u) + N.n * stepForm N (uniform r) p u -
              N.n * (β ^ 2 / 4 * stepForm N (uniform r) p p) +
                N.n * (8 * β ^ 2 / Real.sqrt ((r : ℝ) + 1) + ε) := by
  have hB0 : 0 ≤ B := le_trans (by positivity) hB
  have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  set w := Real.sqrt ((r : ℝ) + 1) with hw
  have hw0 : 0 < w := Real.sqrt_pos.mpr hr1
  have hw2 : w ^ 2 = (r : ℝ) + 1 := Real.sq_sqrt hr1.le
  obtain ⟨d, y₀, hy₀, hrow⟩ := row_sync C hr (δ := 1 / (2 * ((r : ℝ) + 1))) (by positivity)
  set s := max 4 (2 * y₀) with hs
  have hs4 : 4 ≤ s := le_max_left _ _
  have hs0 : 0 < s := by linarith
  have hsy : y₀ ≤ s / 2 := by linarith [le_max_right 4 (2 * y₀)]
  set A : ℝ := (tests d).card * s ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  set ρ := min (1 / (32 * ((r : ℝ) + 1))) (ε / (A + 1)) with hρ
  have hρ0 : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρ1 : 16 * ρ ≤ 1 / (2 * ((r : ℝ) + 1)) := by
    have h := min_le_left (1 / (32 * ((r : ℝ) + 1))) (ε / (A + 1))
    calc 16 * ρ ≤ 16 * (1 / (32 * ((r : ℝ) + 1))) := by linarith
      _ = 1 / (2 * ((r : ℝ) + 1)) := by field_simp; norm_num
  have hρ2 : ρ * A ≤ ε := by
    have h := min_le_right (1 / (32 * ((r : ℝ) + 1))) (ε / (A + 1))
    calc ρ * A ≤ ε / (A + 1) * A := mul_le_mul_of_nonneg_right h hA0
      _ ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith
  obtain ⟨b, hb, hrows⟩ := exists_rows hρ0
  refine ⟨b, hb, fun N hN k _ v hv p hp => ?_⟩
  have hn : (0 : ℝ) < N.n := by exact_mod_cast N.positive
  obtain ⟨T, ω, hT, h0, hout, h1, hω⟩ := hrows N.n N.S N.positive N.isKernel hN
  obtain ⟨δ, hδ⟩ := exists_perturb N (uniform r) hr hv
  set τ := 8 * β ^ 2 / w + ε / 2 with hτ
  obtain ⟨t, u, Y, hbest⟩ := exists_best N (uniform r) β v hδ T d p hB0 τ hs0.le
  have ht0 : t = 0 := by
    by_contra hne
    have ht : 0 < t := lt_of_le_of_ne hbest.1.1 (Ne.symm hne)
    have h2 := best_vary N (uniform r) C hr hv hP hp hB hδ hbest ht
    have h3 := drift_bound C N (uniform r) hr β hv (fullQ_psd N (uniform r) hδ hbest) h0 hout h1 hω
      (K := 224 / ((r : ℝ) + 1) + 1 / (2 * ((r : ℝ) + 1))) fun x hx =>
        hrow N k v hv x _ fun g i j hi hj hij =>
          (best_tuned N (uniform r) hδ hs4 hbest hx hi hj hij).weaken hsy
    have h4 : Real.sqrt (4 * (224 / ((r : ℝ) + 1) + 1 / (2 * ((r : ℝ) + 1)) + 16 * ρ)) ≤ 30 / w := by
      rw [Real.sqrt_le_left (by positivity), div_pow, hw2]
      have h5 : 224 / ((r : ℝ) + 1) + 1 / (2 * ((r : ℝ) + 1)) + 1 / (2 * ((r : ℝ) + 1)) =
          225 / ((r : ℝ) + 1) := by field_simp; norm_num
      have h6 : (30 : ℝ) ^ 2 / ((r : ℝ) + 1) = 4 * (225 / ((r : ℝ) + 1)) := by ring
      rw [h6, ← h5]
      linarith
    have h7 : β ^ 2 / 4 * (30 / w) ≤ 8 * β ^ 2 / w := by
      rw [show β ^ 2 / 4 * (30 / w) = 30 / 4 * β ^ 2 / w by ring]
      exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg β]) hw0.le
    have h8 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ β ^ 2 / 4)
    linarith
  subst ht0
  have hstep : ∀ x, Steps r B (u x) := fun x => by
    have h := hbest.1.2.2.1 x
    rw [sub_zero, mul_one] at h
    exact h
  refine ⟨u, hstep, ?_⟩
  have h2 := best_value N (uniform r) hδ hB0 hs0.le hbest
  have h3 : (T.card : ℝ) * (tests d).card * s ^ 2 / 2 ≤ N.n * (ε / 2) := by
    have h4 : (T.card : ℝ) * A ≤ ρ * N.n * A := mul_le_mul_of_nonneg_right hT hA0
    have h5 : ρ * N.n * A ≤ N.n * ε := by nlinarith
    have h6 : (T.card : ℝ) * (tests d).card * s ^ 2 / 2 = T.card * A / 2 := by rw [hA]; ring
    rw [h6]
    linarith
  have h7 : (N.n : ℝ) * τ = N.n * (8 * β ^ 2 / w) + N.n * (ε / 2) := by rw [hτ]; ring
  nlinarith

end SpinGlass.Aff
