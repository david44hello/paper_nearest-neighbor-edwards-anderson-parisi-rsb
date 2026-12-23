-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.NetDefs

/-! Refinement of a partition along a list of test functions until the empirical laws of the
bins pass all tests. The number of steps does not depend on the size or on the list. -/
@[expose] public section
noncomputable section
open Finset
namespace SpinGlass.Aff
variable {n : ℕ} {E L P G ι : Type}

/-- The frequency of the value `a` among the points with the label of `x`. -/
def freq [DecidableEq E] [DecidableEq L] (lab : Fin n → L) (σ : Fin n → E) (x : Fin n) (a : E) :
    ℝ :=
  ((univ.filter fun y => lab y = lab x ∧ σ y = a).card : ℝ) /
    (univ.filter fun y => lab y = lab x).card

/-- The label in the given partition together with the values of at most `J` test functions. -/
def refine (part : Fin n → P) (g : ι → Fin n → G) {J : ℕ} (w : Fin J → Option ι) (x : Fin n) :
    P × (Fin J → Option G) := (part x, fun j => (w j).map fun i => g i x)

/-! ### Frequencies -/

section Freq
variable {n : ℕ} {E L : Type} [DecidableEq E] [DecidableEq L] (lab : Fin n → L)

theorem bin_pos (x : Fin n) : 0 < (Finset.univ.filter fun y => lab y = lab x).card :=
  Finset.card_pos.2 ⟨x, by simp⟩

theorem freq_nonneg (σ : Fin n → E) (x : Fin n) (a : E) : 0 ≤ freq lab σ x a := by
  unfold freq; positivity

theorem freq_sum [Fintype E] (σ : Fin n → E) (x : Fin n) : ∑ a, freq lab σ x a = 1 := by
  have h : (0 : ℝ) < (Finset.univ.filter fun y => lab y = lab x).card := by
    exact_mod_cast bin_pos lab x
  unfold freq
  rw [← Finset.sum_div, div_eq_one_iff_eq h.ne', ← Nat.cast_sum]
  congr 1
  rw [Finset.card_eq_sum_card_fiberwise (f := σ) (t := Finset.univ) fun _ _ => Finset.mem_univ _]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.filter_filter]

theorem freq_pos (σ : Fin n → E) (x : Fin n) : 0 < freq lab σ x (σ x) := by
  have h1 : 0 < (Finset.univ.filter fun y => lab y = lab x ∧ σ y = σ x).card :=
    Finset.card_pos.2 ⟨x, by simp⟩
  have h2 := bin_pos lab x
  unfold freq
  positivity

theorem freq_label (σ : Fin n → E) {x y : Fin n} (h : lab x = lab y) :
    freq lab σ x = freq lab σ y := by
  funext a
  simp only [freq, h]

theorem freq_counts {σ σ' : Fin n → E}
    (h : ∀ β a, (Finset.univ.filter fun y => lab y = β ∧ σ y = a).card =
      (Finset.univ.filter fun y => lab y = β ∧ σ' y = a).card) : freq lab σ = freq lab σ' := by
  funext x a
  simp only [freq, h]

/-- The match on each bin. -/
theorem bin_match (σ : Fin n → E) (c : L → ℝ) (a : E) :
    ∑ x, c (lab x) * ((if σ x = a then 1 else 0) - freq lab σ x a) = 0 := by
  have h1 : ∀ x, c (lab x) * freq lab σ x a =
      ∑ y, if lab y = lab x then (if σ y = a then
        c (lab y) / (Finset.univ.filter fun z => lab z = lab y).card else 0) else 0 := fun x => by
    have h2 : ((Finset.univ.filter fun y => lab y = lab x ∧ σ y = a).card : ℝ) =
        ∑ y, if lab y = lab x then (if σ y = a then (1 : ℝ) else 0) else 0 := by
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h3 : lab y = lab x <;> by_cases h4 : σ y = a <;> simp [h3, h4]
    rw [freq, h2, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with h3 h4
    · rw [h3]; ring
    · simp
    · simp
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_comm, sub_eq_zero]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h5 : (0 : ℝ) < (Finset.univ.filter fun z => lab z = lab y).card := by
    exact_mod_cast bin_pos lab y
  split_ifs with h6
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h7 : (Finset.univ.filter fun x => lab y = lab x) =
        Finset.univ.filter fun z => lab z = lab y := Finset.filter_congr fun x _ => eq_comm
    rw [h7]
    field_simp
  · simp

end Freq

section Refine
variable [Fintype E] [DecidableEq E]

/-- The sum of the squared frequencies. -/
def binEnergy [DecidableEq L] (lab : Fin n → L) (σ : Fin n → E) : ℝ :=
  ∑ x, ∑ a, freq lab σ x a ^ 2

theorem binEnergy_le [DecidableEq L] (lab : Fin n → L) (σ : Fin n → E) : binEnergy lab σ ≤ n := by
  have h1 : ∀ x, ∑ a, freq lab σ x a ^ 2 ≤ 1 := fun x => by
    rw [← freq_sum lab σ x]
    refine Finset.sum_le_sum fun a _ => ?_
    have h2 := freq_nonneg lab σ x a
    have h3 : freq lab σ x a ≤ 1 := by
      rw [← freq_sum lab σ x]
      exact Finset.single_le_sum (fun a _ => freq_nonneg lab σ x a) (Finset.mem_univ a)
    nlinarith
  calc binEnergy lab σ ≤ ∑ _x : Fin n, (1 : ℝ) := Finset.sum_le_sum fun x _ => h1 x
    _ = n := by simp

/-- A test which fails on one labeling raises the energy on a finer one. -/
theorem energy_step {L' : Type} [DecidableEq L] [DecidableEq L'] {lab : Fin n → L}
    {lab' : Fin n → L'} {F : L' → L} (hF : ∀ x, lab x = F (lab' x)) (σ : Fin n → E)
    {H : Fin n → E → ℝ} {c : L' → E → ℝ} (hc : ∀ x a, H x a = c (lab' x) a) {M : ℝ}
    (hM : ∀ x a, |H x a| ≤ M) :
    (∑ x, (H x (σ x) - ∑ a, freq lab σ x a * H x a)) ^ 2 ≤
      (binEnergy lab' σ - binEnergy lab σ) * (n * (Fintype.card E * M ^ 2)) := by
  let e : Fin n → E → ℝ := fun x a => if σ x = a then 1 else 0
  have h1 : ∀ a, ∑ x, (e x a - freq lab' σ x a) * H x a = 0 := fun a => by
    rw [← bin_match lab' σ (fun β => c β a) a]
    exact Finset.sum_congr rfl fun x _ => by rw [hc]; ring
  have h2 : ∑ x, (H x (σ x) - ∑ a, freq lab σ x a * H x a) =
      ∑ x, ∑ a, (freq lab' σ x a - freq lab σ x a) * H x a := by
    have h3 : ∑ x, ∑ a, (e x a - freq lab' σ x a) * H x a = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun a _ => h1 a
    rw [← sub_zero (∑ x, (H x (σ x) - ∑ a, freq lab σ x a * H x a)), ← h3,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h4 : H x (σ x) = ∑ a, e x a * H x a := by simp [e]
    rw [h4, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h5 : ∑ x, ∑ a, (freq lab' σ x a - freq lab σ x a) ^ 2 = binEnergy lab' σ - binEnergy lab σ := by
    have h6 : ∀ a, ∑ x, freq lab σ x a * (e x a - freq lab σ x a) = 0 := fun a =>
      bin_match lab σ (fun β => ((Finset.univ.filter fun y => lab y = β ∧ σ y = a).card : ℝ) /
        (Finset.univ.filter fun y => lab y = β).card) a
    have h7 : ∀ a, ∑ x, freq lab σ x a * (e x a - freq lab' σ x a) = 0 := fun a => by
      rw [← bin_match lab' σ (fun β => ((Finset.univ.filter fun y => lab y = F β ∧ σ y = a).card : ℝ) /
        (Finset.univ.filter fun y => lab y = F β).card) a]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [freq, hF x]
    have h8 : ∑ x, ∑ a, freq lab σ x a * (freq lab' σ x a - freq lab σ x a) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [← sub_eq_zero.2 ((h6 a).trans (h7 a).symm), ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    have h9 : ∑ x, ∑ a, (freq lab' σ x a - freq lab σ x a) ^ 2 =
        binEnergy lab' σ - binEnergy lab σ -
          2 * ∑ x, ∑ a, freq lab σ x a * (freq lab' σ x a - freq lab σ x a) := by
      simp only [binEnergy, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => by ring
    rw [h9, h8]; ring
  rw [h2, ← h5, ← Finset.sum_product', ← Finset.sum_product']
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  calc ∑ z ∈ Finset.univ ×ˢ Finset.univ, H z.1 z.2 ^ 2 ≤ ∑ _z ∈ (Finset.univ : Finset (Fin n)) ×ˢ
        (Finset.univ : Finset E), M ^ 2 := Finset.sum_le_sum fun z _ => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM _ _) 2
    _ = n * (Fintype.card E * M ^ 2) := by
        rw [Finset.sum_const, Finset.card_product, Finset.card_univ, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast; ring

end Refine

theorem exists_refinement [Fintype E] [DecidableEq E] {M η : ℝ} (hM : 1 ≤ M) (hη : 0 < η) :
    ∃ J : ℕ, ∀ {n : ℕ} {P G ι : Type} [DecidableEq P] [DecidableEq G] (part : Fin n → P)
      (g : ι → Fin n → G) (σ : Fin n → E), ∃ w : Fin J → Option ι,
        ∀ (i : ι) (h : P × (Fin J → Option G) → G → E → ℝ), (∀ a b e, |h a b e| ≤ M) →
          |∑ x, (h (refine part g w x) (g i x) (σ x) -
            ∑ a, freq (refine part g w) σ x a * h (refine part g w x) (g i x) a)| ≤ η * n := by
  have hM0 : 0 < M := by linarith
  set κ : ℝ := Fintype.card E * M ^ 2 with hκ
  obtain ⟨J, hJ⟩ := exists_nat_gt (κ / η ^ 2)
  refine ⟨J, fun {n P G ι} _ _ part g σ => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun _ => none, fun i h _ => by simp⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hκ0 : 0 < κ := by
    have : Nonempty E := ⟨σ ⟨0, hn⟩⟩
    have : (0 : ℝ) < Fintype.card E := by exact_mod_cast Fintype.card_pos
    positivity
  let good : (Fin J → Option ι) → Prop := fun w =>
    ∀ (i : ι) (h : P × (Fin J → Option G) → G → E → ℝ), (∀ a b e, |h a b e| ≤ M) →
      |∑ x, (h (refine part g w x) (g i x) (σ x) -
        ∑ a, freq (refine part g w) σ x a * h (refine part g w x) (g i x) a)| ≤ η * n
  have key : ∀ t ≤ J, (∃ w, good w) ∨ ∃ w : Fin J → Option ι, (∀ j : Fin J, t ≤ j → w j = none) ∧
      t * (η ^ 2 * n / κ) ≤ binEnergy (refine part g w) σ := by
    intro t
    induction t with
    | zero =>
      refine fun _ => Or.inr ⟨fun _ => none, fun _ _ => rfl, ?_⟩
      rw [Nat.cast_zero, zero_mul]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    | succ t ih =>
      intro ht
      rcases ih (by omega) with h | ⟨w, hw, hen⟩
      · exact Or.inl h
      by_cases hg : good w
      · exact Or.inl ⟨w, hg⟩
      refine Or.inr ?_
      simp only [good] at hg
      push Not at hg
      obtain ⟨i, h, hh, hfail⟩ := hg
      let k : Fin J := ⟨t, ht⟩
      let w' : Fin J → Option ι := Function.update w k (some i)
      refine ⟨w', fun j hj => ?_, ?_⟩
      · have h1 : j ≠ k := fun h1 => by rw [h1] at hj; exact absurd hj (by simp [k])
        simp only [w', Function.update_of_ne h1]
        exact hw j (by omega)
      let F : P × (Fin J → Option G) → P × (Fin J → Option G) := fun β =>
        (β.1, Function.update β.2 k none)
      have hF : ∀ x, refine part g w x = F (refine part g w' x) := fun x => by
        refine Prod.ext rfl (funext fun j => ?_)
        by_cases h1 : j = k
        · subst h1
          simp [refine, F, hw k le_rfl]
        · simp [refine, F, w', Function.update_of_ne h1]
      let c : P × (Fin J → Option G) → E → ℝ := fun β a => (β.2 k).elim 0 fun γ => h (F β) γ a
      have hc : ∀ x a, h (refine part g w x) (g i x) a = c (refine part g w' x) a := fun x a => by
        have h1 : (refine part g w' x).2 k = some (g i x) := by simp [refine, w']
        simp only [c, h1, Option.elim_some, ← hF]
      have hstep := energy_step hF σ (H := fun x a => h (refine part g w x) (g i x) a) hc
        fun x a => hh _ _ _
      have h2 : (η * n) ^ 2 < (binEnergy (refine part g w') σ - binEnergy (refine part g w) σ) *
          (n * κ) := by
        refine lt_of_lt_of_le ?_ hstep
        rw [← sq_abs (∑ x, _)]
        exact pow_lt_pow_left₀ hfail (by positivity) two_ne_zero
      have h3 : η ^ 2 * n / κ ≤ binEnergy (refine part g w') σ - binEnergy (refine part g w) σ := by
        rw [div_le_iff₀ hκ0]
        have h4 : n * (η ^ 2 * n) ≤
            n * ((binEnergy (refine part g w') σ - binEnergy (refine part g w) σ) * κ) := by
          nlinarith
        exact le_of_mul_le_mul_left h4 hn0
      push_cast
      linarith
  rcases key J le_rfl with ⟨w, hw⟩ | ⟨w, -, hen⟩
  · exact ⟨w, hw⟩
  · exfalso
    have h1 := hen.trans (binEnergy_le _ σ)
    rw [div_lt_iff₀ (by positivity)] at hJ
    rw [← mul_div_assoc, div_le_iff₀ hκ0] at h1
    nlinarith

end SpinGlass.Aff
