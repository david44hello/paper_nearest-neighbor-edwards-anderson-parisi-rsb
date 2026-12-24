-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.FinDefs

/-! A continuous function of several arrays near the diagonal. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass

theorem diag_compare {s : ℕ} (F : (Fin s → Arr) → ℝ) (hF : Continuous F) {ε : ℝ} (hε : 0 < ε) :
    ∃ (J : Finset Pair) (K : ℝ), 0 ≤ K ∧ ∀ (R : Fin s → Arr) (r : Arr),
      |F R - F fun _ => r| ≤ ε + K * ∑ i, ∑ p ∈ J, ((R i p : ℝ) - r p) ^ 2 := by
  have hFabs : Continuous fun R => |F R| := continuous_abs.comp hF
  obtain ⟨B, hB⟩ := (isCompact_univ.image hFabs).bddAbove
  have hdiff : ∀ (R : Fin s → Arr) (r : Arr), |F R - F fun _ => r| ≤ 2 * B := fun R r => by
    have h1 := abs_le.mp (hB ⟨R, Set.mem_univ R, rfl⟩)
    have h2 := abs_le.mp (hB ⟨fun _ => r, Set.mem_univ _, rfl⟩)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let err (J : Finset Pair) (z : (Fin s → Arr) × Arr) : ℝ :=
    ∑ i : Fin s, ∑ p ∈ J, ((z.1 i p : ℝ) - z.2 p) ^ 2
  have herr_nonneg : ∀ (J : Finset Pair) (z : (Fin s → Arr) × Arr), 0 ≤ err J z := fun J z =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have herr_cont : ∀ J : Finset Pair, Continuous (err J) := fun J =>
    continuous_finset_sum Finset.univ fun i _ =>
      continuous_finset_sum J fun p _ =>
        ((continuous_subtype_val.comp
          ((continuous_apply p).comp ((continuous_apply i).comp continuous_fst))).sub
          (continuous_subtype_val.comp ((continuous_apply p).comp continuous_snd))).pow 2
  let Z (JK : Finset Pair × ℕ) : Set ((Fin s → Arr) × Arr) :=
    {z | ε ≤ |F z.1 - F fun _ => z.2|} ∩ {z | (JK.2 : ℝ) * err JK.1 z ≤ 2 * B}
  have hZ_closed : ∀ JK : Finset Pair × ℕ, IsClosed (Z JK) := fun JK => by
    have hcont1 : Continuous fun z : (Fin s → Arr) × Arr => |F z.1 - F fun _ => z.2| :=
      continuous_abs.comp
        ((hF.comp continuous_fst).sub (hF.comp (continuous_pi fun _ => continuous_snd)))
    exact (isClosed_le continuous_const hcont1).inter
      (isClosed_le (continuous_const.mul (herr_cont JK.1)) continuous_const)
  have hZ_anti : ∀ {J₁ J₂ : Finset Pair} {K₁ K₂ : ℕ},
      J₁ ⊆ J₂ → K₁ ≤ K₂ → Z (J₂, K₂) ⊆ Z (J₁, K₁) := by
    intro J₁ J₂ K₁ K₂ hJ hK z ⟨hz1, hz2⟩
    have hz2' : (K₂ : ℝ) * err J₂ z ≤ 2 * B := hz2
    have herr : err J₁ z ≤ err J₂ z :=
      Finset.sum_le_sum fun _ _ =>
        Finset.sum_le_sum_of_subset_of_nonneg hJ fun _ _ _ => sq_nonneg _
    have hle : (K₁ : ℝ) * err J₁ z ≤ 2 * B :=
      le_trans (mul_le_mul (Nat.cast_le.mpr hK) herr (herr_nonneg J₁ z) (Nat.cast_nonneg K₂)) hz2'
    exact ⟨hz1, hle⟩
  have hall : ¬ ∀ JK : Finset Pair × ℕ, (Z JK).Nonempty := by
    intro hneZ
    have hne : (⋂ JK : Finset Pair × ℕ, Z JK).Nonempty := by
      apply IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      · rintro ⟨J₁, K₁⟩ ⟨J₂, K₂⟩
        exact ⟨(J₁ ∪ J₂, max K₁ K₂),
          hZ_anti Finset.subset_union_left (le_max_left K₁ K₂),
          hZ_anti Finset.subset_union_right (le_max_right K₁ K₂)⟩
      · exact hneZ
      · exact fun JK => (hZ_closed JK).isCompact
      · exact hZ_closed
    obtain ⟨⟨R, r⟩, hz⟩ := hne
    rw [Set.mem_iInter] at hz
    have hRr : R = fun _ => r := by
      funext i p
      apply Subtype.ext
      by_contra hne
      have hd_pos : 0 < ((R i p : ℝ) - r p) ^ 2 := by
        rcases lt_trichotomy (R i p : ℝ) (r p : ℝ) with hlt | heq | hgt
        · have hsub : 0 < (r p : ℝ) - (R i p : ℝ) := by linarith
          have h := mul_pos hsub hsub
          linarith [show ((R i p : ℝ) - (r p : ℝ)) ^ 2 =
            ((r p : ℝ) - (R i p : ℝ)) * ((r p : ℝ) - (R i p : ℝ)) by ring]
        · exact False.elim (hne heq)
        · have hsub : 0 < (R i p : ℝ) - (r p : ℝ) := by linarith
          have h := mul_pos hsub hsub
          linarith [show ((R i p : ℝ) - (r p : ℝ)) ^ 2 =
            ((R i p : ℝ) - (r p : ℝ)) * ((R i p : ℝ) - (r p : ℝ)) by ring]
      obtain ⟨K, hK⟩ := Archimedean.arch (2 * B + 1) hd_pos
      rw [nsmul_eq_mul] at hK
      have hmem : (K : ℝ) * err {p} (R, r) ≤ 2 * B := (hz ({p}, K)).2
      have hle : ((R i p : ℝ) - r p) ^ 2 ≤ err {p} (R, r) := by
        change ((R i p : ℝ) - r p) ^ 2 ≤
          ∑ j : Fin s, ∑ q ∈ ({p} : Finset Pair), ((R j q : ℝ) - r q) ^ 2
        simp only [Finset.sum_singleton]
        exact Finset.single_le_sum (f := fun j : Fin s => ((R j p : ℝ) - r p) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have hKd : (K : ℝ) * ((R i p : ℝ) - r p) ^ 2 ≤ 2 * B :=
        le_trans (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg K)) hmem
      linarith
    have hε_le : ε ≤ |F R - F fun _ => r| := (hz (∅, 0)).1
    rw [hRr, sub_self, abs_zero] at hε_le
    linarith
  obtain ⟨⟨J, K⟩, hJK⟩ := not_forall.mp hall
  refine ⟨J, (K : ℝ), Nat.cast_nonneg K, fun R r => ?_⟩
  change |F R - F fun _ => r| ≤ ε + (K : ℝ) * err J (R, r)
  by_cases h1 : ε ≤ |F R - F fun _ => r|
  · have h2 : ¬ (K : ℝ) * err J (R, r) ≤ 2 * B := fun hle => hJK ⟨(R, r), h1, hle⟩
    have hlt : 2 * B < (K : ℝ) * err J (R, r) := not_le.mp h2
    have hbd := hdiff R r
    linarith
  · have hlt : |F R - F fun _ => r| < ε := not_le.mp h1
    have h0 : 0 ≤ (K : ℝ) * err J (R, r) := mul_nonneg (Nat.cast_nonneg K) (herr_nonneg J (R, r))
    linarith

end SpinGlass
