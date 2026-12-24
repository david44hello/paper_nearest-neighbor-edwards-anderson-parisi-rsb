-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.FinDefs

/-! Weak convergence and bounded functions that are continuous almost everywhere. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass

private theorem ae_continuous_lower {ι X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {l : Filter ι} (P : ι → Measure X) [∀ i, IsProbabilityMeasure (P i)]
    (Q : Measure X) [IsProbabilityMeasure Q]
    (h : ∀ F : X → ℝ, Continuous F → Tendsto (fun i => ∫ x, F x ∂P i) l (𝓝 (∫ x, F x ∂Q)))
    {f : X → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B)
    (hc : ∀ᵐ x ∂Q, ContinuousAt f x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, (∫ x, f x ∂Q) - ε < ∫ x, f x ∂P i := by
  haveI : Nonempty X := by
    by_contra hne
    have hU : (Set.univ : Set X) = ∅ := by
      ext x
      exact (hne ⟨x⟩).elim
    have h1 : Q Set.univ = 1 := measure_univ
    rw [hU, measure_empty] at h1
    exact zero_ne_one h1
  let g : ℕ → X → ℝ := fun k x => ⨅ y : X, (f y + (k : ℝ) * dist x y)
  have hbdd : ∀ (k : ℕ) (x : X), BddBelow (Set.range fun y : X => f y + (k : ℝ) * dist x y) := by
    intro k x
    refine ⟨-B, ?_⟩
    rintro _ ⟨y, rfl⟩
    have h1 : -B ≤ f y := (abs_le.mp (hB y)).1
    have h2 : 0 ≤ (k : ℝ) * dist x y := mul_nonneg (Nat.cast_nonneg k) dist_nonneg
    linarith
  have hg_ge : ∀ k x, -B ≤ g k x := fun k x =>
    le_ciInf fun y => by
      have h1 : -B ≤ f y := (abs_le.mp (hB y)).1
      have h2 : 0 ≤ (k : ℝ) * dist x y := mul_nonneg (Nat.cast_nonneg k) dist_nonneg
      linarith
  have hg_le : ∀ k x, g k x ≤ f x := fun k x => by
    have h1 : g k x ≤ f x + (k : ℝ) * dist x x := ciInf_le (hbdd k x) x
    simp only [dist_self, mul_zero, add_zero] at h1
    exact h1
  have hg_abs : ∀ k x, |g k x| ≤ B := fun k x =>
    abs_le.mpr ⟨hg_ge k x, le_trans (hg_le k x) (abs_le.mp (hB x)).2⟩
  have hg_lip_le : ∀ k x₁ x₂, g k x₁ - (k : ℝ) * dist x₁ x₂ ≤ g k x₂ := fun k x₁ x₂ =>
    le_ciInf fun y => by
      have h1 : g k x₁ ≤ f y + (k : ℝ) * dist x₁ y := ciInf_le (hbdd k x₁) y
      have h2 : dist x₁ y ≤ dist x₁ x₂ + dist x₂ y := dist_triangle x₁ x₂ y
      have h3 : (k : ℝ) * dist x₁ y ≤ (k : ℝ) * (dist x₁ x₂ + dist x₂ y) :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k)
      linarith
  have hg_lip : ∀ k x₁ x₂, |g k x₁ - g k x₂| ≤ (k : ℝ) * dist x₁ x₂ := fun k x₁ x₂ => by
    have h1 := hg_lip_le k x₁ x₂
    have h2 := hg_lip_le k x₂ x₁
    rw [dist_comm] at h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hg_cont : ∀ k, Continuous (g k) := by
    intro k
    rw [continuous_iff_continuousAt]
    intro x
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro η hη
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    filter_upwards [Metric.ball_mem_nhds x (div_pos hη hk1)] with y hy
    rw [Metric.mem_ball] at hy
    rw [Real.dist_eq]
    have h1 : |g k y - g k x| ≤ (k : ℝ) * dist y x := hg_lip k y x
    have h2 : (k : ℝ) * dist y x ≤ ((k : ℝ) + 1) * dist y x :=
      mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    have h3 : ((k : ℝ) + 1) * dist y x < η := by
      calc ((k : ℝ) + 1) * dist y x
          < ((k : ℝ) + 1) * (η / ((k : ℝ) + 1)) := mul_lt_mul_of_pos_left hy hk1
        _ = η := by have hk1_ne : (k : ℝ) + 1 ≠ 0 := hk1.ne'; field_simp <;> ring
    linarith
  have hg_tendsto : ∀ x, ContinuousAt f x → Tendsto (fun k : ℕ => g k x) atTop (𝓝 (f x)) := by
    intro x hx
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.mem_nhds_iff.mp (Metric.tendsto_nhds.mp hx (η / 2) (half_pos hη))
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * B / δ)
    refine ⟨N, fun k hk => ?_⟩
    have hge : f x - η / 2 ≤ g k x := le_ciInf fun y => by
      by_cases hxy : dist x y < δ
      · have hy_mem : y ∈ Metric.ball x δ := by
          rw [Metric.mem_ball, dist_comm]
          exact hxy
        have hfy : dist (f y) (f x) < η / 2 := hball hy_mem
        rw [Real.dist_eq, abs_lt] at hfy
        have hnonneg : 0 ≤ (k : ℝ) * dist x y := mul_nonneg (Nat.cast_nonneg k) dist_nonneg
        linarith [hfy.1]
      · have hxy' : δ ≤ dist x y := not_lt.mp hxy
        have h1 : 2 * B / δ < (k : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hk)
        have h2 : 2 * B < (k : ℝ) * δ := by
          calc 2 * B = (2 * B / δ) * δ := by have hδ_ne : δ ≠ 0 := hδ.ne'; field_simp <;> ring
            _ < (k : ℝ) * δ := mul_lt_mul_of_pos_right h1 hδ
        have h3 : (k : ℝ) * δ ≤ (k : ℝ) * dist x y :=
          mul_le_mul_of_nonneg_left hxy' (Nat.cast_nonneg k)
        have hfxB : f x ≤ B := (abs_le.mp (hB x)).2
        have hfyB : -B ≤ f y := (abs_le.mp (hB y)).1
        linarith
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hg_le k x]
  have hQ : Tendsto (fun k : ℕ => ∫ x, g k x ∂Q) atTop (𝓝 (∫ x, f x ∂Q)) :=
    tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun k => (hg_cont k).measurable.aestronglyMeasurable)
      (integrable_const B)
      (fun k => Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hg_abs k x)
      (hc.mono hg_tendsto)
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hQ (ε / 2) (half_pos hε)
  have hQk : (∫ x, f x ∂Q) - ε / 2 < ∫ x, g k x ∂Q := by
    have h1 := hk k le_rfl
    rw [Real.dist_eq, abs_lt] at h1
    linarith [h1.1]
  have hPk : Tendsto (fun i => ∫ x, g k x ∂P i) l (𝓝 (∫ x, g k x ∂Q)) := h (g k) (hg_cont k)
  have hEv : ∀ᶠ i in l, dist (∫ x, g k x ∂P i) (∫ x, g k x ∂Q) < ε / 2 :=
    Metric.tendsto_nhds.mp hPk (ε / 2) (half_pos hε)
  have hInt_B : ∀ i, Integrable (fun _ : X => B) (P i) := fun _ => integrable_const B
  have hInt_f : ∀ i, Integrable f (P i) := fun i =>
    (hInt_B i).mono' hf.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hB x)
  have hInt_g : ∀ i, Integrable (g k) (P i) := fun i =>
    (hInt_B i).mono' (hg_cont k).measurable.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hg_abs k x)
  have hmono : ∀ i, ∫ x, g k x ∂P i ≤ ∫ x, f x ∂P i := fun i =>
    integral_mono (hInt_g i) (hInt_f i) (hg_le k)
  refine hEv.mono fun i hi => ?_
  rw [Real.dist_eq, abs_lt] at hi
  linarith [hi.1, hmono i]

theorem ae_continuous_limit {ι X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {l : Filter ι} (P : ι → Measure X) [∀ i, IsProbabilityMeasure (P i)]
    (Q : Measure X) [IsProbabilityMeasure Q]
    (h : ∀ F : X → ℝ, Continuous F → Tendsto (fun i => ∫ x, F x ∂P i) l (𝓝 (∫ x, F x ∂Q)))
    {f : X → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B)
    (hc : ∀ᵐ x ∂Q, ContinuousAt f x) :
    Tendsto (fun i => ∫ x, f x ∂P i) l (𝓝 (∫ x, f x ∂Q)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlo : ∀ᶠ i in l, (∫ x, f x ∂Q) - ε < ∫ x, f x ∂P i :=
    ae_continuous_lower P Q h hf hB hc hε
  have hf_neg : Measurable (fun x => -f x) := hf.neg
  have hB_neg : ∀ x, |-f x| ≤ B := fun x => by rw [abs_neg]; exact hB x
  have hhi : ∀ᶠ i in l, (∫ x, -f x ∂Q) - ε < ∫ x, -f x ∂P i :=
    ae_continuous_lower P Q h hf_neg hB_neg (hc.mono fun x hx => hx.neg) hε
  filter_upwards [hlo, hhi] with i h1 h2
  simp only [integral_neg] at h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end SpinGlass
