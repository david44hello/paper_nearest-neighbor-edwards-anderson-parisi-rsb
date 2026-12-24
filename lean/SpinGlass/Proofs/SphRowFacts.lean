-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.SphRow
public import SpinGlass.Proofs.SphLevel

/-! The identities of the first row from the cross identities. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Sph

variable {Q : ℝ} {L : Measure Matrices} {μ : ProbabilityMeasure Level}

private lemma erase_zero (n : ℕ) : (Finset.range n).erase 0 = Finset.Ico 1 n := by
  ext k
  simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]
  omega

theorem row_identities (hQ : 0 < Q) (hμ : ∀ᵐ q : Level ∂(μ : Measure Level), (q : ℝ) ≤ Q)
    (hL : Overlaps Q L) {H K : ℕ → ℝ → ℝ} (hP : Profile Q (excess μ) H K)
    (hC : ∀ m, Cross Q L (H m) (K m)) : RowIdentities L (excess μ) where
  first n hn F hF := by
    rw [first_moment hQ hL hP hC (by omega : 0 < n) hF, erase_zero]
  level n j hj hjn F hF := by
    have hc := excess_continuous μ
    have hb : ∃ B, ∀ x ∈ Set.Icc 0 Q, |excess μ x| ≤ B := by
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.continuousOn (s := Set.Icc 0 Q))
      exact ⟨B, fun x hx => by simpa using hB x hx⟩
    rw [level_limit hQ hL hc.measurable hb (excess_top hμ) hP hC (by omega : 0 < n) hjn
      (by omega) hF, erase_zero]

/-- The second moment, from the test function whose cross mean is the identity. -/
theorem square_identity (hQ : 0 < Q) (hL : Overlaps Q L) {H K : ℝ → ℝ} (hC : Cross Q L H K)
    (hH : ∀ t ∈ Set.Icc 0 Q, H t = t) {a : ℝ} (ha : Q * H Q - K Q = a) (n : ℕ) (hn : 1 ≤ n)
    (F : Matrices → ℝ) (hF : Old n F) :
    (n : ℝ) * ∫ R, F R * R 0 n ^ 2 ∂L =
      ∫ R, F R * (a + ∑ k ∈ Finset.Ico 1 n, R 0 k ^ 2) ∂L := by
  have h := diag_identity hQ hL hC (by omega : 0 < n) hF
  have hb := hL.bound
  have hsq (R : Matrices) (hR : ∀ i j, |R i j| ≤ Q) (k : ℕ) :
      |R 0 k| * H |R 0 k| = R 0 k ^ 2 := by
    rw [hH _ ⟨abs_nonneg _, hR 0 k⟩, abs_mul_abs_self, sq]
  have h1 : ∫ R, F R * (|R 0 n| * H |R 0 n|) ∂L = ∫ R, F R * R 0 n ^ 2 ∂L :=
    integral_congr_ae (hb.mono fun R hR => by simp only [hsq R hR])
  have h2 : ∫ R, F R * (Q * H Q - K Q + ∑ l ∈ (Finset.range n).erase 0, |R 0 l| * H |R 0 l|) ∂L =
      ∫ R, F R * (a + ∑ k ∈ Finset.Ico 1 n, R 0 k ^ 2) ∂L :=
    integral_congr_ae (hb.mono fun R hR => by simp only [hsq R hR, erase_zero, ha])
  rw [← h1, h, h2]

theorem old_of_pairs {n : ℕ} {F : ({a : Pair // a.1.2 < n} → ℝ) → ℝ} (hF : boundedBorel F) :
    Old n fun R => F fun a => R a.1.1.1 a.1.1.2 := by
  refine ⟨⟨hF.1.comp ?_, hF.2.imp fun B hB R => hB _⟩, fun R R' h => ?_⟩
  · exact Measurable.of_eval fun a =>
      (measurable_pi_apply a.1.1.2).comp (measurable_pi_apply a.1.1.1)
  · refine congrArg F (funext fun a => ?_)
    have h1 := a.1.2
    have h2 := a.2
    exact h _ (by omega) _ h2

end SpinGlass.Sph
