-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.SphBridge

/-! Brownian motion exists, with all paths continuous. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Sph

private lemma frac_mem (t : ℝ≥0) : (t : ℝ) / (1 + t) ∈ Set.Icc (0 : ℝ) 1 := by
  have h := t.2
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

theorem exists_brownian : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (W : ℝ≥0 → Ω → ℝ), IsProbabilityMeasure P ∧ IsBrownianReal W P ∧ (∀ t, Measurable (W t)) ∧
      ∀ ω, Continuous fun t => W t ω := by
  obtain ⟨Ω, mΩ, P, B, hP, hG, hm, hc, h0, hcov⟩ := exists_bridge
  let W : ℝ≥0 → Ω → ℝ := fun t ω => (1 + (t : ℝ)) * B ((t : ℝ) / (1 + t)) ω
  have hWm : ∀ t, Measurable (W t) := fun t => (hm _).const_mul _
  have hWc : ∀ ω, Continuous fun t => W t ω := fun ω => by
    refine (continuous_const.add NNReal.continuous_coe).mul ((hc ω).comp ?_)
    refine NNReal.continuous_coe.div (continuous_const.add NNReal.continuous_coe) fun t => ?_
    have := t.2
    positivity
  have hWG : IsGaussianProcess W P := by
    have h1 := hG.comp_right fun t : ℝ≥0 => (t : ℝ) / (1 + t)
    have h2 := IsGaussianProcess.smul (fun t : ℝ≥0 => 1 + (t : ℝ)) h1
    exact h2
  have hW0 : ∀ t, ∫ ω, W t ω ∂P = 0 := fun t => by
    simp only [W, integral_const_mul, h0, mul_zero]
  refine ⟨Ω, mΩ, P, W, hP, ⟨hWG.isPreBrownianReal_of_covariance hW0 fun s t hst => ?_,
    Eventually.of_forall hWc⟩, hWm, hWc⟩
  have hs := s.2
  have ht := t.2
  have hst' : (s : ℝ) ≤ t := hst
  rw [covariance_eq_sub (hWG.hasGaussianLaw_eval s).memLp_two (hWG.hasGaussianLaw_eval t).memLp_two,
    hW0 s, hW0 t, zero_mul, sub_zero]
  have hle : (s : ℝ) / (1 + s) ≤ (t : ℝ) / (1 + t) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have he : ∀ ω, (W s * W t) ω = (1 + (s : ℝ)) * (1 + t) *
      (B ((s : ℝ) / (1 + s)) ω * B ((t : ℝ) / (1 + t)) ω) := fun ω => by
    simp only [W, Pi.mul_apply]; ring
  simp only [he]
  rw [integral_const_mul, hcov _ (frac_mem s) _ (frac_mem t), min_eq_left hle]
  have h1 : (1 + (s : ℝ)) ≠ 0 := by positivity
  have h2 : (1 + (t : ℝ)) ≠ 0 := by positivity
  field_simp
  ring

end SpinGlass.Sph
