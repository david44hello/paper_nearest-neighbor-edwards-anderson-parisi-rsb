-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.MomNorm

/-! Merging the small bins of a partition into a largest one. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass

theorem merge_bins (N : Network) {M : ℕ} (part₀ : Site N → Fin M) (L : ℕ) (hL : M * L ≤ N.n) :
    ∃ (part : Site N → Fin M) (moved : Finset (Site N)), moved.card ≤ M * L ∧
      (∀ x, x ∉ moved → part x = part₀ x) ∧ (∀ x, L ≤ binCard part x) ∧
      cut N part ≤ cut N part₀ + 2 * (M * L) / N.n := by
  classical
  have hn : (0 : ℝ) < N.n := by exact_mod_cast N.positive
  let sz : Fin M → ℕ := fun j => (Finset.univ.filter fun y => part₀ y = j).card
  have hcard : ∀ x, binCard part₀ x = sz (part₀ x) := fun x => rfl
  have hsum : ∑ j, sz j = N.n := by
    have := Finset.card_eq_sum_card_fiberwise (f := part₀) (s := Finset.univ) (t := Finset.univ)
      fun x _ => Finset.mem_coe.mpr (Finset.mem_univ _)
    simpa [sz] using this.symm
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨part₀ ⟨0, N.positive⟩, Finset.mem_univ _⟩
  obtain ⟨j', -, hj'⟩ := Finset.exists_max_image Finset.univ sz hne
  have hM : 0 < M := (Nat.zero_le _).trans_lt j'.isLt
  have hbig : L ≤ sz j' := by
    have h1 : N.n ≤ M * sz j' := by
      rw [← hsum]
      calc ∑ j, sz j ≤ ∑ _j : Fin M, sz j' := Finset.sum_le_sum fun j _ => hj' j (Finset.mem_univ j)
        _ = M * sz j' := by simp
    exact Nat.le_of_mul_le_mul_left (hL.trans h1) hM
  let moved : Finset (Site N) := Finset.univ.filter fun x => sz (part₀ x) < L
  have hmem : ∀ x, x ∈ moved ↔ sz (part₀ x) < L := fun x => by simp [moved]
  let part : Site N → Fin M := fun x => if x ∈ moved then j' else part₀ x
  have hpm : ∀ x, x ∈ moved → part x = j' := fun x hx => by simp only [part, hx, ite_true]
  have hpn : ∀ x, x ∉ moved → part x = part₀ x := fun x hx => by simp only [part, hx, ite_false]
  have hmc : moved.card ≤ M * L := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := part₀) (s := moved) (t := Finset.univ)
      fun x _ => Finset.mem_coe.mpr (Finset.mem_univ _)
    rw [h1]
    calc _ ≤ ∑ _j : Fin M, L := by
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases hj : sz j < L
          · refine le_trans (Finset.card_le_card fun x hx => ?_) hj.le
            simp only [Finset.mem_filter] at hx
            simp [hx.2]
          · have : (moved.filter fun x => part₀ x = j) = ∅ := by
              refine Finset.filter_eq_empty_iff.mpr fun x hx hxj => hj ?_
              rw [← hxj]; exact (hmem x).mp hx
            rw [this]; simp
      _ = M * L := by simp
  refine ⟨part, moved, hmc, hpn, fun x => ?_, ?_⟩
  · -- every new bin contains an old bin that is not small
    have h1 : ∃ j, part x = j ∧ L ≤ sz j := by
      by_cases hx : x ∈ moved
      · exact ⟨j', hpm x hx, hbig⟩
      · exact ⟨part₀ x, hpn x hx, not_lt.mp fun h => hx ((hmem x).mpr h)⟩
    obtain ⟨j, hj, hLj⟩ := h1
    refine hLj.trans (Finset.card_le_card fun y hy => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    have hyn : y ∉ moved := fun h => by
      have := (hmem y).mp h
      rw [hy] at this
      exact absurd hLj (not_le.mpr this)
    rw [hpn y hyn, hy, hj]
  · have hterm : ∀ x y, (if part x = part y then 0 else N.S x y) ≤
        (if part₀ x = part₀ y then 0 else N.S x y) + (if x ∈ moved then N.S x y else 0) +
          (if y ∈ moved then N.S x y else 0) := by
      intro x y
      have h0 := N.nonneg x y
      by_cases hx : x ∈ moved
      · simp only [hx, ite_true]; split_ifs <;> linarith
      · by_cases hy : y ∈ moved
        · simp only [hy, ite_true]; split_ifs <;> linarith
        · rw [hpn x hx, hpn y hy]; simp [hx, hy]
    have h1 : ∑ x, ∑ y, (if x ∈ moved then N.S x y else 0) = (moved.card : ℝ) := by
      have : ∀ x, ∑ y, (if x ∈ moved then N.S x y else 0) = if x ∈ moved then (1 : ℝ) else 0 := by
        intro x
        by_cases hx : x ∈ moved
        · simp only [hx, ite_true]; exact N.row x
        · simp [hx]
      simp only [this]
      rw [Finset.sum_boole]
      congr 2; ext x; simp
    have h2 : ∑ x, ∑ y, (if y ∈ moved then N.S x y else 0) = (moved.card : ℝ) := by
      rw [Finset.sum_comm, ← h1]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by rw [N.symm x y]
    have h3 : (moved.card : ℝ) ≤ M * L := by exact_mod_cast hmc
    unfold cut avg
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hn.le
    calc _ ≤ ∑ x, ∑ y, ((if part₀ x = part₀ y then 0 else N.S x y) +
          (if x ∈ moved then N.S x y else 0) + (if y ∈ moved then N.S x y else 0)) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hterm x y
      _ ≤ _ := by
          simp only [Finset.sum_add_distrib]
          rw [h1, h2]
          linarith

end SpinGlass
