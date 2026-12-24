-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.MomDefs

/-! Two facts on real functions: derivatives of convex functions that converge pointwise,
and a linear differential inequality. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass

/-- If convex functions converge near a point where the limit is differentiable, then their
derivatives at this point converge. -/
theorem convex_deriv_tendsto {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ} {d : ℕ → ℝ} {D x₀ r : ℝ} (hr : 0 < r)
    (hf : ∀ m, ConvexOn ℝ Set.univ (f m)) (hd : ∀ m, HasDerivAt (f m) (d m) x₀)
    (hF : ∀ x ∈ Set.Ioo (x₀ - r) (x₀ + r), Tendsto (fun m => f m x) atTop (𝓝 (F x)))
    (hD : HasDerivAt F D x₀) : Tendsto d atTop (𝓝 D) := by
  refine Metric.tendsto_atTop'.mpr fun ε hε => ?_
  -- a step for which both difference quotients of the limit are close to `D`
  have h1 := hasDerivAt_iff_tendsto_slope_zero.mp hD
  have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |t⁻¹ • (F (x₀ + t) - F x₀) - D| < ε / 2 := by
    have := Metric.tendsto_nhds.mp h1 (ε / 2) (by positivity)
    simpa [Real.dist_eq] using this
  obtain ⟨s, hs, h3⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h2)
  set t : ℝ := min (s / 2) (r / 2) with ht
  have ht0 : 0 < t := lt_min (by positivity) (by positivity)
  have hts : t < s := (min_le_left _ _).trans_lt (by linarith)
  have htr : t < r := (min_le_right _ _).trans_lt (by linarith)
  have hp := h3 (y := t) (by rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact hts)
    (by simpa using ht0.ne')
  have hm := h3 (y := -t) (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos ht0]; exact hts)
    (by simpa using ht0.ne')
  simp only [smul_eq_mul] at hp hm
  have e1 : t⁻¹ * (F (x₀ + t) - F x₀) = (F (x₀ + t) - F x₀) / t := by field_simp
  have e2 : (-t)⁻¹ * (F (x₀ + -t) - F x₀) = (F x₀ - F (x₀ - t)) / t := by
    rw [← sub_eq_add_neg]; field_simp; ring
  rw [e1] at hp
  rw [e2] at hm
  have hx : Tendsto (fun m => f m x₀) atTop (𝓝 (F x₀)) := hF x₀ ⟨by linarith, by linarith⟩
  have hr1 := ((hF (x₀ + t) ⟨by linarith, by linarith⟩).sub hx).div_const t
  have hr2 := (hx.sub (hF (x₀ - t) ⟨by linarith, by linarith⟩)).div_const t
  have hu : ∀ᶠ m in atTop, (f m (x₀ + t) - f m x₀) / t < D + ε :=
    hr1.eventually_lt_const (by linarith [(abs_lt.mp hp).2])
  have hl : ∀ᶠ m in atTop, D - ε < (f m x₀ - f m (x₀ - t)) / t :=
    hr2.eventually_const_lt (by linarith [(abs_lt.mp hm).1])
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (hu.and hl)
  refine ⟨m₀, fun m hmm => ?_⟩
  obtain ⟨h4, h5⟩ := hm₀ m hmm.le
  have h6 := (hf m).le_slope_of_hasDerivAt (Set.mem_univ x₀) (Set.mem_univ (x₀ + t))
    (by linarith) (hd m)
  have h7 := (hf m).slope_le_of_hasDerivAt (Set.mem_univ (x₀ - t)) (Set.mem_univ x₀)
    (by linarith) (hd m)
  rw [slope_def_field] at h6 h7
  have e3 : x₀ + t - x₀ = t := by ring
  have e4 : x₀ - (x₀ - t) = t := by ring
  rw [e3] at h6
  rw [e4] at h7
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem linear_ode_bound {g g' : ℝ → ℝ} {K D : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hc : ContinuousOn g (Set.Icc 0 1)) (hd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t)
    (h : ∀ t ∈ Set.Ioo (0 : ℝ) 1, g' t ≤ K * g t + D) : Real.exp (-K) * g 1 - D ≤ g 0 := by
  set φ : ℝ → ℝ := fun t => Real.exp (-K * t) * g t - D * t
  have hcφ : ContinuousOn φ (Set.Icc 0 1) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hc).sub
      (continuous_const.mul continuous_id).continuousOn
  have hdφ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ
      (Real.exp (-K * t) * -K * g t + Real.exp (-K * t) * g' t - D) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (-K * t)) (Real.exp (-K * t) * -K) t := by
      have := ((hasDerivAt_id t).const_mul (-K)).exp
      simpa using this
    have h2 : HasDerivAt (fun t : ℝ => D * t) D t := by
      simpa using (hasDerivAt_id t).const_mul D
    exact (h1.mul (hd t ht)).sub h2
  have hanti : AntitoneOn φ (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hcφ ?_ ?_
    · rw [interior_Icc]
      exact fun t ht => (hdφ t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hdφ t ht).deriv]
      have h1 : Real.exp (-K * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
      have h2 : 0 < Real.exp (-K * t) := Real.exp_pos _
      have h3 := mul_le_mul_of_nonneg_left (h t ht) h2.le
      nlinarith
  have h1 := hanti (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_le_one
  simpa [φ] using h1

end SpinGlass
