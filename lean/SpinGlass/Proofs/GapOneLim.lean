-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.GapFix

/-! The one-spin functional along step functions that approximate the Parisi measure. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass.Gap

variable {κ Q u : ℝ} {a : ℝ → ℝ} {ψ : Path 1 → ℝ} {p : Path 1 → Path 1} {b : ℕ → Levels}

theorem onePath_path (l : Levels) {s : ℝ} (hs : s ∈ unitTime) :
    (oneGrid l).path s = (levelAt 0 l s / 2) • (1 : Mat 1) := by
  rw [oneGrid_path, onePath, indicator_of_mem hs]

/-- The step paths tend to the path of the Parisi measure. -/
theorem grid_limit (h : ParisiPath κ Q u a ψ p) (hb : Approx κ Q u a b) :
    (∀ n, Q2 (oneGrid (b n)).path) ∧
    Tendsto (fun n => normTwo ((oneGrid (b n)).path - onePath fun s => κ * a s)) atTop (𝓝 0) := by
  have hv : ∀ n, (oneGrid (b n)).Valid := fun n =>
    oneGrid_valid ((hb.ok n).weaken (by norm_num)) ((hb.ok n).nonneg le_rfl)
  have h2 : ∀ n, Q2 (oneGrid (b n)).path := fun n => Grid.path_Q2 (hv n)
  refine ⟨h2, normTwo_tendsto (B := κ * Q) (fun n => (h2 n).l2)
    (onePath_Q2 h.quant h.κ_pos.le).l2 (fun n s hs => ?_) ?_⟩
  · have hm := hb.mem n s hs
    rw [onePath_path _ hs, frob_one, abs_of_nonneg (by linarith [hm.1])]
    linarith [hm.2]
  · filter_upwards [hb.lim, ae_restrict_mem unitTime_meas] with s hs hsu
    have h1 : Tendsto (fun n => (levelAt 0 (b n) s / 2) • (1 : Mat 1)) atTop
        (𝓝 ((2 * κ * a s / 2) • (1 : Mat 1))) := (hs.div_const 2).smul_const _
    have h3 : (onePath fun s => κ * a s) s = (2 * κ * a s / 2) • (1 : Mat 1) := by
      rw [onePath, indicator_of_mem hsu]; congr 1; ring
    rw [h3]
    exact h1.congr fun n => (onePath_path _ hsu).symm

theorem value_limit (h : ParisiPath κ Q u a ψ p) (hb : Approx κ Q u a b) :
    Tendsto (fun n => κ * Q - val 0 (b n) 0) atTop (𝓝 (ψ (onePath fun s => κ * a s))) := by
  obtain ⟨h2, hlim⟩ := grid_limit h hb
  have hq := onePath_Q2 h.quant h.κ_pos.le
  have hval : ∀ n, ψ (oneGrid (b n)).path = κ * Q - val 0 (b n) 0 := fun n => by
    have hl := (hb.ok n).weaken (a' := -1) (by norm_num)
    have h0 := (hb.ok n).nonneg le_rfl
    rw [h.convex.step _ (oneGrid_valid hl h0), (one_level hl h0).2.1, hb.last n]
    ring
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hlim
  rw [← hval n, Real.dist_eq]
  have h1 := h.convex.lip _ _ hq.1 (h2 n).1
  rw [coin_radius, one_pow, one_mul] at h1
  exact h1.trans (normOne_le_normTwo ((h2 n).l2.sub hq.l2))

/-- The second moments at the times of the step function tend to the quantile function. -/
theorem moment_limit (h : ParisiPath κ Q u a ψ p) (hb : Approx κ Q u a b) :
    Tendsto (fun n => ∫ s in unitTime, (gam 0 (b n) (levelAt 0 (b n) s) 0 - a s) ^ 2) atTop
      (𝓝 0) := by
  obtain ⟨h2, hlim⟩ := grid_limit h hb
  have hq := onePath_Q2 h.quant h.κ_pos.le
  have hp : ∀ n, normTwo (p (oneGrid (b n)).path - onePath a) ^ 2 =
      ∫ s in unitTime, (gam 0 (b n) (levelAt 0 (b n) s) 0 - a s) ^ 2 := fun n => by
    have hl := (hb.ok n).weaken (a' := -1) (by norm_num)
    have h0 := (hb.ok n).nonneg le_rfl
    have h3 := one_level hl h0
    rw [normTwo_sq]
    refine setIntegral_congr_fun unitTime_meas fun s hs => ?_
    have h4 : (p (oneGrid (b n)).path - onePath a) s =
        (gam 0 (b n) (levelAt 0 (b n) s) 0 - a s) • (1 : Mat 1) := by
      rw [Pi.sub_apply, h.convex.slope_step _ (oneGrid_valid hl h0) _ h3.1 s hs, h3.2.2 s, onePath,
        indicator_of_mem hs]
      module
    simp only [h4]
    simp [dotM]
    ring
  have h1 : Tendsto (fun n => normTwo (p (oneGrid (b n)).path - onePath a)) atTop (𝓝 0) := by
    have h5 : Tendsto (fun n => 2 * 1 ^ 4 *
        normTwo ((oneGrid (b n)).path - onePath fun s => κ * a s)) atTop (𝓝 0) := by
      have h8 := hlim.const_mul (2 * (1 : ℝ) ^ 4)
      rwa [mul_zero] at h8
    refine squeeze_zero (fun n => normTwo_nonneg _) (fun n => ?_) h5
    have h6 := h.convex.slope_lip _ _ hq (h2 n)
    rwa [h.fixed, coin_radius] at h6
  have h7 := h1.pow 2
  rw [zero_pow two_ne_zero] at h7
  exact h7.congr hp

end SpinGlass.Gap
