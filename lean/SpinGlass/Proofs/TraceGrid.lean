-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Defs.Vector
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import SpinGlass.Proofs.TraceBound
public import SpinGlass.Proofs.TraceTilt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set

namespace SpinGlass.Vector.Proofs
variable {k : ℕ}

/-- Step integrals use left-closed intervals, including the initial
zero interval. This convention does not change the endpoint weights. -/
theorem grid_integral (G : StepGrid k) (v : Path k)
    (hv : ∀ i s, G.onLevel i s → v s = v (G.mass i)) (f : Mat k → ℝ) :
    (∫ s in unitTime, f (v s)) =
      ∑ i ∈ Finset.range G.levels, (G.mass (i+1) - G.mass i) * f (v (G.mass i)) := by
  have hc : ∀ i < G.levels, EqOn (fun s => f (v s)) (fun _ => f (v (G.mass i)))
      (Ico (G.mass i) (G.mass (i+1))) := by
    intro i hi s hs
    exact congrArg f (hv i s ⟨hi,hs⟩)
  have hint : ∀ i < G.levels,
      IntervalIntegrable (fun s => f (v s)) volume (G.mass i) (G.mass (i+1)) := by
    intro i hi
    rw [intervalIntegrable_iff_integrableOn_Ico_of_le (G.increasing i hi).le]
    exact (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)).congr_fun (hc i hi).symm measurableSet_Ico
  have he := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [G.start,G.finish] at he
  rw [unitTime,integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,← he]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have ha := (G.increasing i hi').le
  rw [intervalIntegral.integral_of_le ha, ← integral_Ico_eq_integral_Ioc,
    setIntegral_congr_fun measurableSet_Ico (hc i hi'), integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ha, intervalIntegral.integral_const, smul_eq_mul]

/-- Inputs at a common positive grid, with v a direction in cumulative
path coordinates. M is the tilted spatial Hessian and m its lower
multiplier relative to the spin covariance. The bound on Z is the
Gaussian first-moment estimate. -/
structure TraceData (S : Site k) (G : StepGrid k) (b : ℝ) (J : SecondData k)
    (v : Path k) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) where
  Z : Ω → ℝ
  π : Ω → Fin S.n → ℝ
  m : ℕ → Ω → ℝ
  M : ℕ → Ω → Mat k
  grid : ∀ i s, G.onLevel i s → v s = v (G.mass i)
  symm : ∀ i < G.levels, (v (G.mass i)).IsHermitian
  firstMoment : Integrable Z μ
  minorant : Integrable (fun ω => Real.exp (-8*S.R^2*b - 2*S.R*Z ω)) μ
  meanBound : (∫ ω, Z ω ∂μ) ≤ Real.sqrt (2*b) + 4*S.R*b
  conditional : ∀ i < G.levels,
    Integrable (m i) μ ∧ Integrable (fun ω => m i ω ^ 2) μ ∧
    (∫ ω, Real.exp (-8*S.R^2*b - 2*S.R*Z ω) ∂μ) ≤ ∫ ω, m i ω ∂μ
  bounds : ∀ i < G.levels,
    (∀ᵐ ω ∂μ, (M i ω).IsHermitian ∧ PrefixBound S b (M i ω) (m i ω) Z π) ∧
    (∀ᵐ ω ∂μ, ((S.R^2) • (1 : Mat k) - M i ω).PosSemidef)
  finiteTrace : ∀ i < G.levels, Integrable
    (fun ω => directional ((2:ℝ) • v (G.mass i)) (M i ω)) μ
  telescope : J.T v v = ∑ i ∈ Finset.range G.levels,
    (G.mass (i+1) - G.mass i) * ∫ ω, directional ((2:ℝ) • v (G.mass i)) (M i ω) ∂μ

/-- Both directional trace inputs of the finite martingale constructor. -/
theorem trace_of_grid {S : Site k} {G : StepGrid k} {b : ℝ} {J : SecondData k} {v : Path k}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (D : TraceData S G b J v Ω μ) :
    J.T v v ≤ 4 * S.R^4 * normTwo v ^2 ∧
    ∀ W : Mat k, W.PosSemidef → W * W = S.cov →
      4 * damping S.R b * compressSq W v ≤ J.T v v := by
  have hR : 0 ≤ S.R := by
    obtain ⟨i,hi⟩ := S.radius.1
    rw [← hi]
    exact Real.sqrt_nonneg _
  have hn : 0 ≤ pair v v := integral_nonneg (fun _ => dot_square_nonneg _)
  rw [D.telescope]
  constructor
  · have hsum : pair v v = ∑ i ∈ Finset.range G.levels,
        (G.mass (i+1) - G.mass i) * dotM (v (G.mass i)) (v (G.mass i)) :=
      grid_integral G v D.grid (fun C => dotM C C)
    rw [normTwo, Real.sq_sqrt hn, hsum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have h := Finset.mem_range.mp hi
    obtain ⟨hl,hu⟩ := D.bounds i h
    have hp : ∀ᵐ ω ∂μ, (D.M i ω).PosSemidef := by
      filter_upwards [hl] with ω hω
      obtain ⟨hm,hgap⟩ := prefix_covariance hω.1 hω.2
      simpa using hgap.add ((covariance_nonneg S).smul hm)
    rw [mul_left_comm (4*S.R^4)]
    exact mul_le_mul_of_nonneg_left (upper_mean (D.symm i h) (D.finiteTrace i h) hp hu)
      (sub_nonneg.mpr (G.increasing i h).le)
  · intro W hw heq
    have hsum : compressSq W v = ∑ i ∈ Finset.range G.levels,
        (G.mass (i+1) - G.mass i) * dotM (W*v (G.mass i)*W) (W*v (G.mass i)*W) :=
      grid_integral G v D.grid (fun C => dotM (W*C*W) (W*C*W))
    rw [hsum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have h := Finset.mem_range.mp hi
    obtain ⟨hraw,hu⟩ := D.bounds i h
    have hm : ∀ᵐ ω ∂μ, 0 ≤ D.m i ω :=
      hraw.mono fun _ hω => (prefix_covariance hω.1 hω.2).1
    have hl : ∀ᵐ ω ∂μ, (D.M i ω - D.m i ω • S.cov).PosSemidef :=
      hraw.mono fun _ hω => (prefix_covariance hω.1 hω.2).2
    obtain ⟨hm',hs,ht⟩ := D.conditional i h
    have hm2 := multiplier_bound hR D.firstMoment hm' hs D.minorant D.meanBound ht
    rw [← heq] at hl
    rw [mul_left_comm (4*damping S.R b)]
    exact mul_le_mul_of_nonneg_left
      (lower_mean (D.symm i h) hw (D.finiteTrace i h) hm hs hm2 hl hu)
      (sub_nonneg.mpr (G.increasing i h).le)

end SpinGlass.Vector.Proofs
