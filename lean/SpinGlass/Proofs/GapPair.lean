-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.GapPairMom
public import SpinGlass.Proofs.GapPairMin
public import SpinGlass.Proofs.GapOneRec

/-! Values and slopes of the one-spin and two-spin functionals on step paths. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass.Gap

theorem sym2_zero (σ : ℝ) : sym2 (0 / 2) (σ * (0 / 2)) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sym2]

theorem pair_level {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {l : Levels} (hl : Ok 0 0 l) {V : ℝ}
    (hV : 0 ≤ V) (hθ : gam 0 l V 0 < 1) :
    (∀ h', (pairLaw (σ * gam 0 l V 0)).objective (pairGrid σ V l) 0 ≤
      (pairLaw (σ * gam 0 l V 0)).objective (pairGrid σ V l) h') ∧
    (pairLaw (σ * gam 0 l V 0)).stepValue (pairGrid σ V l) =
      top 0 l - 2 * val 0 l 0 + V * gam 0 l V 0 ∧
    ∀ s ∈ unitTime, (pairLaw (σ * gam 0 l V 0)).spinMoment (pairGrid σ V l) 0 s =
      sym2 (gam 0 l (diagAt (levelAt 0 l) V V s) 0)
        (σ * gam 0 l (offAt (levelAt 0 l) V V s) 0) := by
  have hG := pairGrid_valid hσ hl hV
  have hmin := pair_min hσ hl hV hG hθ
  have h0 := (gam_bounded (hl.nonneg le_rfl) 0 V).2 0
  have hv : |σ * gam 0 l V 0| < 1 := by
    rcases hσ with rfl | rfl <;> simpa [abs_of_nonneg h0.1] using hθ
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  refine ⟨hmin, ?_, fun s hs => ?_⟩
  · rw [stepValue_eq _ hmin, pairGrid_last hl hV, pairLaw_second hv.le, FiniteLaw.objective,
      pairLaw_terminal hv]
    have h1 := pair_recursion hσ hl le_rfl hV 0
    rw [zero_smul, sym2_zero] at h1
    rw [h1]
    have h2 : (pairLaw (σ * gam 0 l V 0)).field 0 = 0 := by simp [FiniteLaw.field]
    rw [h2]
    have h3 : dotM (sym2 (max V (top 0 l) / 2) (σ * (V / 2))) (sym2 1 (σ * gam 0 l V 0)) =
        max V (top 0 l) + σ * σ * (V * gam 0 l V 0) := by
      simp [dotM, sym2, Fin.sum_univ_two]; ring
    rw [h3, hσ2]
    rcases le_total V (top 0 l) with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]; ring
    · rw [max_eq_left h, max_eq_left (by linarith)]; ring
  · have h1 := pair_moment hσ hl le_rfl hV hs 0
    rw [zero_smul, sym2_zero] at h1
    rw [← h1, FiniteLaw.spinMoment, momentAt, pairLaw_terminal hv, pairLaw_spinMean hv]

theorem one_level {l : Levels} (hl : Ok (-1) 0 l) (h0 : ∀ e ∈ l, 0 ≤ e.1) :
    (∀ h', coin.objective (oneGrid l) 0 ≤ coin.objective (oneGrid l) h') ∧
    coin.stepValue (oneGrid l) = top 0 l / 2 - val 0 l 0 ∧
    ∀ s, coin.spinMoment (oneGrid l) 0 s = gam 0 l (levelAt 0 l s) 0 • (1 : Mat 1) := by
  have hmin := one_min hl h0 (oneGrid_valid hl h0)
  have hz : ((0 : ℝ) / 2) • (1 : Mat 1) = 0 := by simp
  refine ⟨hmin, ?_, fun s => ?_⟩
  · rw [stepValue_eq _ hmin, oneGrid_last, coin_second, FiniteLaw.objective]
    have h1 := one_recursion hl h0 0
    rw [hz] at h1
    rw [h1]
    simp [FiniteLaw.field, dotM]
  · have h1 := one_moment hl h0 s 0
    rw [hz] at h1
    rw [FiniteLaw.spinMoment, h1]
    rfl

theorem Ok.weaken {a a' p : ℝ} {l : Levels} (hl : Ok a p l) (h : a' ≤ a) : Ok a' p l := by
  cases l with
  | nil => trivial
  | cons e l => exact ⟨h.trans_lt hl.1, hl.2⟩

end SpinGlass.Gap
