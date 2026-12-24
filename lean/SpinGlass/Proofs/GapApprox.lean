-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.GapDefs

/-! Approximation of a quantile function by step functions. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass.Gap

/-- The step function with exponents `u (i + 1) / N` and levels `F (u (i + 1) / N)`, for
`j ≤ i < j + k`. -/
def ladder (F : ℝ → ℝ) (δ : ℝ) : ℕ → ℕ → Levels
  | 0, _ => []
  | k + 1, j => (δ * (j + 1), F (δ * (j + 1))) :: ladder F δ k (j + 1)

theorem ladder_facts {F : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hF : MonotoneOn F unitTime) :
    ∀ (k j : ℕ), δ * (j + k) < 1 → ∀ p, (∀ s ∈ unitTime, δ * j ≤ s → p ≤ F s) →
      Ok (δ * j) p (ladder F δ k j) ∧ (∀ e ∈ ladder F δ k j, e.1 ≤ δ * (j + k)) ∧
      (top p (ladder F δ k j) = if k = 0 then p else F (δ * (j + k))) ∧
      ∀ s, δ * j ≤ s → levelAt p (ladder F δ k j) s =
        if s < δ * (j + 1) ∨ k = 0 then p else F (δ * min (⌊s / δ⌋₊ : ℝ) (j + k))
  | 0, j, _, p, _ => ⟨trivial, by simp [ladder], by simp [ladder, top], fun s _ => by
      simp [ladder, levelAt]⟩
  | k + 1, j, hjk, p, hp => by
    push_cast at hjk
    have hj1 : δ * ((j : ℝ) + 1) ∈ unitTime := ⟨by positivity, by
      have : δ * ((j : ℝ) + 1) ≤ δ * (j + (k + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) k]) hδ.le
      linarith⟩
    obtain ⟨h1, h2, h3, h4⟩ := ladder_facts hδ hF k (j + 1) (by push_cast; linarith)
      (F (δ * (j + 1))) fun s hs hsj => hF hj1 hs (by push_cast at hsj; exact hsj)
    push_cast at h1 h2 h3 h4
    have hlt : δ * (j : ℝ) < δ * (j + 1) := by nlinarith
    refine ⟨⟨hlt, hj1.2, hp _ hj1 hlt.le, h1⟩, fun e he => ?_, ?_, fun s hs => ?_⟩
    · push_cast
      rcases List.mem_cons.mp he with h5 | h5
      · rw [h5]
        exact mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) k]) hδ.le
      · have := h2 e h5
        rwa [show (j : ℝ) + 1 + k = j + (k + 1) by ring] at this
    · simp only [ladder, top]
      rw [h3]
      push_cast
      split_ifs with h5 h6
      · simp [h5]
      · rw [show (j : ℝ) + 1 + k = j + (k + 1) by ring]
    · simp only [ladder, levelAt]
      by_cases h5 : s < δ * (j + 1)
      · rw [ite_eq_left h5, ite_eq_left (Or.inl h5)]
      · have h5' : δ * ((j : ℝ) + 1) ≤ s := not_lt.mp h5
        have hno : ¬(s < δ * ((j : ℝ) + 1) ∨ k + 1 = 0) := by simp [h5]
        rw [ite_eq_right h5, h4 s h5', ite_eq_right hno]
        have hfl : j + 1 ≤ ⌊s / δ⌋₊ := by
          refine Nat.le_floor ?_
          rw [le_div_iff₀ hδ]; push_cast; linarith
        have hfl' : ((j : ℝ) + 1) ≤ (⌊s / δ⌋₊ : ℝ) := by exact_mod_cast hfl
        by_cases h6 : s < δ * (j + 1 + 1) ∨ k = 0
        · rw [ite_eq_left h6]
          rcases h6 with h6 | h6
          · have h7 : ⌊s / δ⌋₊ < j + 2 := by
              refine (Nat.floor_lt (div_nonneg (by nlinarith [hj1.1]) hδ.le)).mpr ?_
              rw [div_lt_iff₀ hδ]; push_cast; linarith
            have h8 : ⌊s / δ⌋₊ = j + 1 := by omega
            rw [h8]; push_cast
            rw [min_eq_left (by linarith [Nat.cast_nonneg (α := ℝ) k])]
          · subst h6
            push_cast
            rw [min_eq_right hfl']
        · rw [ite_eq_right h6]
          push_cast
          rw [show (j : ℝ) + 1 + k = j + (k + 1) by ring]

theorem exists_approx {κ Q u : ℝ} (hκ : 0 < κ) (hu : 0 < u) (hu1 : u < 1) {a : ℝ → ℝ}
    (ha : IsQuant a) (hQ : ∀ s ∈ unitTime, a s ≤ Q) (hQu : ∀ s ∈ Ico u 1, a s = Q) :
    ∃ b, Approx κ Q u a b := by
  set F : ℝ → ℝ := fun s => 2 * κ * a s with hFdef
  have hF : MonotoneOn F unitTime := fun s hs r hr hsr =>
    mul_le_mul_of_nonneg_left (ha.mono hs hr hsr) (by positivity)
  have hF0 : ∀ s ∈ unitTime, 0 ≤ F s := fun s hs => mul_nonneg (by positivity) (ha.mem s hs).1
  have huu : u ∈ unitTime := ⟨hu.le, hu1⟩
  have hFu : F u = 2 * κ * Q := by simp only [hFdef]; rw [hQu u ⟨le_rfl, hu1⟩]
  have hQ0 : 0 ≤ Q := (ha.mem u huu).1.trans (hQ u huu)
  have hδ : ∀ n : ℕ, 0 < u / (n + 1 : ℕ) := fun n => by positivity
  have hN : ∀ n : ℕ, u / (n + 1 : ℕ) * ((0 : ℕ) + (n + 1 : ℕ)) = u := fun n => by
    push_cast; field_simp; ring
  have hfac := fun n : ℕ => ladder_facts (hδ n) hF (n + 1) 0 (by rw [hN n]; exact hu1) 0
    fun s hs _ => hF0 s hs
  simp only [hN] at hfac
  simp only [Nat.cast_zero, mul_zero, zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    or_false, ite_false, mul_one] at hfac
  -- the value at time `s`
  have hlev : ∀ (n : ℕ), ∀ s ∈ unitTime, levelAt 0 (ladder F (u / (n + 1 : ℕ)) (n + 1) 0) s =
      if s < u / (n + 1 : ℕ) then 0 else
        F (u / (n + 1 : ℕ) * min (⌊s / (u / (n + 1 : ℕ))⌋₊ : ℝ) (n + 1 : ℕ)) := fun n s hs =>
    (hfac n).2.2.2 s hs.1
  have hpt : ∀ (n : ℕ) (s : ℝ), 0 ≤ s → u / (n + 1 : ℕ) *
      min (⌊s / (u / (n + 1 : ℕ))⌋₊ : ℝ) (n + 1 : ℕ) ∈ Icc 0 u ∧
      u / (n + 1 : ℕ) * min (⌊s / (u / (n + 1 : ℕ))⌋₊ : ℝ) (n + 1 : ℕ) ≤ s := fun n s hs => by
    have h1 := hδ n
    have h2 : (⌊s / (u / (n + 1 : ℕ))⌋₊ : ℝ) ≤ s / (u / (n + 1 : ℕ)) :=
      Nat.floor_le (div_nonneg hs h1.le)
    have h3 : u / (n + 1 : ℕ) * ((n + 1 : ℕ) : ℝ) = u := by field_simp
    refine ⟨⟨by positivity, ?_⟩, ?_⟩
    · calc _ ≤ u / (n + 1 : ℕ) * ((n + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) h1.le
        _ = u := h3
    · calc _ ≤ u / (n + 1 : ℕ) * (s / (u / (n + 1 : ℕ))) :=
            mul_le_mul_of_nonneg_left ((min_le_left _ _).trans h2) h1.le
        _ = s := by field_simp
  refine ⟨fun n => ladder F (u / (n + 1 : ℕ)) (n + 1) 0, fun n => (hfac n).1,
    fun n => (hfac n).2.2.1.trans hFu, fun n => (hfac n).2.1, fun n s hs => ?_, ?_⟩
  · rw [hlev n s hs]
    split_ifs
    · exact ⟨le_rfl, by positivity⟩
    · obtain ⟨⟨h1, h2⟩, h3⟩ := hpt n s hs.1
      have h4 : u / (n + 1 : ℕ) * min (⌊s / (u / (n + 1 : ℕ))⌋₊ : ℝ) (n + 1 : ℕ) ∈ unitTime :=
        ⟨h1, h2.trans_lt hu1⟩
      exact ⟨hF0 _ h4, mul_le_mul_of_nonneg_left (hQ _ h4) (by positivity)⟩
  · -- continuity points of a monotone extension
    set A : ℝ → ℝ := fun s => if s < 0 then 0 else if s < 1 then a s else 1 with hA
    have hAm : Monotone A := fun s r hsr => by
      simp only [hA]
      split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9
      · exact le_rfl
      · exact (ha.mem r ⟨not_lt.mp h2, h3⟩).1
      · exact zero_le_one
      · linarith
      · exact ha.mono ⟨not_lt.mp h1, h4⟩ ⟨not_lt.mp h5, h6⟩ hsr
      · exact (ha.mem s ⟨not_lt.mp h1, h4⟩).2
      · linarith
      · linarith
      · exact le_rfl
    have hae : ∀ᵐ s ∂volume.restrict unitTime, ContinuousAt A s ∧ s ≠ 0 := by
      refine ae_restrict_of_ae ((hAm.countable_not_continuousAt.ae_notMem volume).mono
        (fun s hs => not_not.mp hs) |>.and ?_)
      exact (Set.countable_singleton (0 : ℝ)).ae_notMem volume
    filter_upwards [hae, ae_restrict_mem unitTime_meas] with s ⟨hc, hs0⟩ hs
    have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
    have hdlim : Tendsto (fun n : ℕ => u / (n + 1 : ℕ)) atTop (𝓝 0) := by
      have h1 := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
      exact tendsto_const_nhds.div_atTop h1
    have hev : ∀ᶠ n : ℕ in atTop, ¬ s < u / (n + 1 : ℕ) :=
      (hdlim.eventually_lt_const hspos).mono fun n hn => not_lt.mpr hn.le
    by_cases hsu : s < u
    · -- the left end of the cell tends to `s`
      have hcell : Tendsto (fun n : ℕ => u / (n + 1 : ℕ) *
          min (⌊s / (u / (n + 1 : ℕ))⌋₊ : ℝ) (n + 1 : ℕ)) atTop (𝓝 s) := by
        have h1 : Tendsto (fun n : ℕ => s - u / (n + 1 : ℕ)) atTop (𝓝 s) := by
          simpa using hdlim.const_sub s
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun n => ?_)
          fun n => (hpt n s hs.1).2
        have h2 := hδ n
        have h3 : s / (u / (n + 1 : ℕ)) < ⌊s / (u / (n + 1 : ℕ))⌋₊ + 1 := Nat.lt_floor_add_one _
        have h4 : (⌊s / (u / (n + 1 : ℕ))⌋₊ : ℝ) ≤ (n + 1 : ℕ) := by
          refine (Nat.floor_le (div_nonneg hs.1 h2.le)).trans ?_
          rw [div_le_iff₀ h2]
          calc s ≤ u := hsu.le
            _ = _ := by field_simp
        simp only
        rw [min_eq_left h4]
        rw [div_lt_iff₀ h2] at h3
        linarith
      have h5 : Tendsto (fun n : ℕ => 2 * κ * A (u / (n + 1 : ℕ) *
          min (⌊s / (u / (n + 1 : ℕ))⌋₊ : ℝ) (n + 1 : ℕ))) atTop (𝓝 (2 * κ * A s)) :=
        (hc.tendsto.comp hcell).const_mul _
      have hAs : ∀ r ∈ unitTime, A r = a r := fun r hr => by
        simp only [hA, ite_eq_right (not_lt.mpr hr.1), ite_eq_left hr.2]
      rw [hAs s hs] at h5
      refine h5.congr' (hev.mono fun n hn => ?_)
      obtain ⟨⟨h6, h7⟩, -⟩ := hpt n s hs.1
      change _ = levelAt 0 (ladder F (u / (n + 1 : ℕ)) (n + 1) 0) s
      rw [hlev n s hs, ite_eq_right hn, hAs _ ⟨h6, h7.trans_lt hu1⟩]
    · have hsu' : u ≤ s := not_lt.mp hsu
      rw [hQu s ⟨hsu', hs.2⟩]
      refine tendsto_const_nhds.congr' (hev.mono fun n hn => ?_)
      have h2 := hδ n
      have h3 : ((n + 1 : ℕ) : ℝ) ≤ ⌊s / (u / (n + 1 : ℕ))⌋₊ := by
        refine Nat.cast_le.mpr (Nat.le_floor ?_)
        rw [le_div_iff₀ h2]
        calc ((n + 1 : ℕ) : ℝ) * (u / (n + 1 : ℕ)) = u := by field_simp
          _ ≤ s := hsu'
      change _ = levelAt 0 (ladder F (u / (n + 1 : ℕ)) (n + 1) 0) s
      rw [hlev n s hs, ite_eq_right hn, min_eq_right h3, ← hFu]
      congr 1
      field_simp

end SpinGlass.Gap
