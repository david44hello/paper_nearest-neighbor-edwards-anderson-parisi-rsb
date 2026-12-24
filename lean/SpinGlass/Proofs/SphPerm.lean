-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.SphDefs

/-! Consequences of exchangeability of the overlap array. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Sph

variable {Q : ℝ} {L : Measure Matrices}

/-- The matrix with permuted labels. -/
private def relabel (σ : Equiv.Perm ℕ) (R : Matrices) : Matrices := fun i j => R (σ i) (σ j)

private lemma measurable_relabel (σ : Equiv.Perm ℕ) : Measurable (relabel σ) :=
  Measurable.of_eval fun i => Measurable.of_eval fun j =>
    (measurable_pi_apply (σ j)).comp (measurable_pi_apply (σ i))

private lemma measurable_entry (i j : ℕ) : Measurable fun R : Matrices => R i j :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

/-- A permutation with three prescribed values. -/
private lemma exists_perm {i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ σ : Equiv.Perm ℕ, σ 0 = i ∧ σ 1 = j ∧ σ 2 = k := by
  let a := Equiv.swap 0 i
  have ha0 : a 0 = i := Equiv.swap_apply_left 0 i
  let b := Equiv.swap (a 1) j
  have h1i : a 1 ≠ i := fun h => one_ne_zero (a.injective (h.trans ha0.symm))
  have hbi : b i = i := Equiv.swap_apply_of_ne_of_ne h1i.symm hij
  have hb1 : b (a 1) = j := Equiv.swap_apply_left _ _
  let c := Equiv.swap (b (a 2)) k
  have h2i : b (a 2) ≠ i := fun h =>
    two_ne_zero (a.injective ((b.injective (h.trans hbi.symm)).trans ha0.symm))
  have h2j : b (a 2) ≠ j := fun h => by
    have := a.injective (b.injective (h.trans hb1.symm))
    omega
  refine ⟨(a.trans b).trans c, ?_, ?_, ?_⟩
  · simp only [Equiv.trans_apply, ha0, hbi]
    exact Equiv.swap_apply_of_ne_of_ne h2i.symm hik
  · simp only [Equiv.trans_apply, hb1]
    exact Equiv.swap_apply_of_ne_of_ne h2j.symm hjk
  · simp only [Equiv.trans_apply]
    exact Equiv.swap_apply_left _ _

/-- A property of the first triple of labels holds for all triples. -/
theorem ae_triple (hL : Overlaps Q L) {S : Set (ℝ × ℝ × ℝ)} (hS : MeasurableSet S)
    (h : ∀ᵐ R ∂L, (R 0 1, R 0 2, R 1 2) ∈ S) :
    ∀ᵐ R ∂L, ∀ i j k : ℕ, i ≠ j → i ≠ k → j ≠ k → (R i j, R i k, R j k) ∈ S := by
  rw [ae_all_iff]; intro i
  rw [ae_all_iff]; intro j
  rw [ae_all_iff]; intro k
  by_cases hd : i ≠ j ∧ i ≠ k ∧ j ≠ k
  · obtain ⟨σ, h0, h1, h2⟩ := exists_perm hd.1 hd.2.1 hd.2.2
    have hp : L.map (relabel σ) = L := hL.perm σ
    have h' := h
    rw [← hp] at h'
    have := ae_of_ae_map (measurable_relabel σ).aemeasurable h'
    filter_upwards [this] with R hR _ _ _
    simpa only [relabel, h0, h1, h2] using hR
  · exact Eventually.of_forall fun R h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hd

/-- All labels that do not occur in `F` are alike. -/
theorem new_label (hL : Overlaps Q L) {n m : ℕ} (hn : 1 ≤ n) (hm : n ≤ m) {F : Matrices → ℝ}
    (hF : Old n F) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    ∫ R, F R * φ (R 0 m) ∂L = ∫ R, F R * φ (R 0 n) ∂L := by
  let σ := Equiv.swap n m
  have hold : ∀ a < n, σ a = a := fun a ha =>
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have hp : L.map (relabel σ) = L := hL.perm σ
  have hmeas : Measurable fun R : Matrices => F R * φ (R 0 n) :=
    hF.1.1.mul (hφ.comp (measurable_entry 0 n))
  have hint : ∫ R, F R * φ (R 0 n) ∂(L.map (relabel σ)) =
      ∫ R, F (relabel σ R) * φ (relabel σ R 0 n) ∂L :=
    integral_map (measurable_relabel σ).aemeasurable hmeas.aestronglyMeasurable
  rw [hp] at hint
  rw [hint]
  refine integral_congr_ae (Eventually.of_forall fun R => ?_)
  have h1 : F (relabel σ R) = F R := hF.2 _ _ fun a ha b hb => by
    simp only [relabel, hold a ha, hold b hb]
  have h2 : relabel σ R 0 n = R 0 m := by
    simp only [relabel, hold 0 (by omega)]
    exact congrArg (R 0) (Equiv.swap_apply_left n m)
  simp only [h1, h2]

end SpinGlass.Sph
