-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.SphDefs

/-! The drift of the scalar equation. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Sph

variable {β : ℝ} {μ : ProbabilityMeasure Level}

private lemma cdf_mem (μ : ProbabilityMeasure Level) (s : ℝ) : cdf μ s ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

private lemma cdf_mono (μ : ProbabilityMeasure Level) : Monotone (cdf μ) := fun _ _ h =>
  measureReal_mono fun _ hq => le_trans hq h

private lemma slope_step (C : Cited) (hβ : 0 < β) (μ : ProbabilityMeasure Level) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) {x y : ℝ} (hxy : x ≤ y) :
    0 ≤ slopeU β μ s y - slopeU β μ s x ∧ slopeU β μ s y - slopeU β μ s x ≤ y - x := by
  obtain ⟨hC, -, hV⟩ := (C.solutionStability β hβ).1 μ s hs
  have hd : Differentiable ℝ (slopeU β μ s) := by
    have h2 : ContDiff ℝ 2 (Phi β μ s) := contDiff_infty.mp hC 2
    exact (h2.differentiable_deriv_two : Differentiable ℝ (deriv (Phi β μ s)))
  constructor
  · exact sub_nonneg.mpr (monotone_of_deriv_nonneg hd (fun x => (hV x).2.1.le) hxy)
  · have h := Convex.image_sub_le_mul_sub_of_deriv_le convex_univ hd.continuous.continuousOn
      hd.differentiableOn (C := 1) (fun x _ => (hV x).2.2) x (Set.mem_univ _) y (Set.mem_univ _) hxy
    simpa using h

theorem drift_ok (C : Cited) (hβ : 0 < β) (μ : ProbabilityMeasure Level) :
    Drift (drift β μ) (β ^ 2) where
  bound s hs x := by
    have hu := (((C.solutionStability β hβ).1 μ s hs).2.2 x).1
    obtain ⟨h0, h1⟩ := cdf_mem μ s
    rw [drift, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg β), abs_of_nonneg h0]
    have : cdf μ s * |slopeU β μ s x| ≤ 1 := (mul_le_mul h1 hu (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    nlinarith [sq_nonneg β]
  slope s hs x y hxy := by
    obtain ⟨h0, h1⟩ := cdf_mem μ s
    obtain ⟨g0, g1⟩ := slope_step C hβ μ hs hxy
    have he : drift β μ s y - drift β μ s x =
        β ^ 2 * (cdf μ s * (slopeU β μ s y - slopeU β μ s x)) := by unfold drift; ring
    rw [he]
    refine ⟨by positivity, mul_le_mul_of_nonneg_left ?_ (sq_nonneg β)⟩
    nlinarith
  meas x hx := by
    have hc := (C.solutionStability β hβ).2.1 μ 1 le_rfl
    have hu : ContinuousOn (fun s => slopeU β μ s (x s)) (Set.Icc 0 1) := by
      have := hc.comp (continuousOn_id.prodMk hx) fun s hs => ⟨hs, Set.mem_univ _⟩
      refine this.congr fun s _ => ?_
      simp only [Function.comp_apply, iteratedDeriv_one, slopeU, id_eq]
    exact (((cdf_mono μ).measurable.aestronglyMeasurable).mul
      (hu.aestronglyMeasurable measurableSet_Icc)).const_mul _

theorem slopeU_odd (C : Cited) (hβ : 0 < β) (μ : ProbabilityMeasure Level) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) : slopeU β μ s (-x) = -slopeU β μ s x := by
  have he := ((C.solutionStability β hβ).1 μ s hs).2.1
  have h : (fun x => Phi β μ s (-x)) = Phi β μ s := funext he
  have h1 := deriv_comp_neg (Phi β μ s) x
  rw [h] at h1
  unfold slopeU
  linarith

theorem solves_iff {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    {X : ℝ → Ω → ℝ} : Solves P β μ W X ↔ (∀ t, AEMeasurable (X t) P) ∧
      ∀ᵐ ω ∂P, Flow (drift β μ) (fun t => β * W t.toNNReal ω) (fun t => X t ω) := by
  unfold Solves Flow drift
  simp only [intervalIntegral.integral_const_mul]

end SpinGlass.Sph
