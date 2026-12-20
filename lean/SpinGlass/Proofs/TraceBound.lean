-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Defs.Vector
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Algebra.Order.Star.Real
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set

namespace SpinGlass.Vector.Proofs
variable {k : ℕ}

open scoped MatrixOrder Matrix

/-- The directional trace for cumulative path increments. No definiteness
condition on the direction is needed. -/
def directional (C M : Mat k) := (C * M * C * M).trace

private theorem trace_psd {A B : Mat k} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  obtain ⟨U,hu⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  rw [hu, Matrix.trace_mul_cycle]
  have hx := (hb.mul_mul_conjTranspose_same U).trace_nonneg
  change 0 ≤ (B * Uᴴ * U).trace
  rw [Matrix.trace_mul_cycle]
  exact hx

theorem directional_mono {C A B : Mat k} (hc : C.IsHermitian)
    (ha : A.PosSemidef) (hgap : (B-A).PosSemidef) :
    directional C A ≤ directional C B := by
  have hb : B.PosSemidef := by simpa using hgap.add ha
  have h1 := trace_psd (hgap.mul_mul_conjTranspose_same C) hb
  have h2 := trace_psd (ha.mul_mul_conjTranspose_same C) hgap
  rw [hc.eq, mul_sub, sub_mul, sub_mul, Matrix.trace_sub] at h1
  rw [hc.eq, mul_sub, Matrix.trace_sub] at h2
  unfold directional
  linarith only [h1,h2]

private theorem dot_as_trace (C : Mat k) : dotM C C = (C * Cᴴ).trace := by
  simp [dotM, Matrix.trace, Matrix.mul_apply]

private theorem compressed_trace {C W : Mat k} (hc : C.IsHermitian) (hw : W.PosSemidef) :
    directional C (W * W) = dotM (W*C*W) (W*C*W) := by
  have ht : (W*C*W)ᴴ = W*C*W := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hw.1.eq, hc.eq, Matrix.mul_assoc]
  rw [dot_as_trace, ht]
  unfold directional
  simp only [← Matrix.mul_assoc]
  rw [Matrix.trace_mul_cycle]
  simp only [Matrix.mul_assoc]

private theorem directional_scale (a b : ℝ) (C M : Mat k) :
    directional (a • C) (b • M) = a^2*b^2 * directional C M := by
  simp only [directional, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

/-- Matrix comparison at a fixed level. The lower comparison may use a
singular covariance or a zero multiplier. -/
theorem trace_sandwich {C W M : Mat k} {m R : ℝ}
    (hc : C.IsHermitian) (hw : W.PosSemidef) (hm : 0 ≤ m)
    (hlo : (M - m • (W*W)).PosSemidef)
    (hhi : ((R^2) • (1 : Mat k) - M).PosSemidef) :
    4*m^2*dotM (W*C*W) (W*C*W) ≤ directional ((2:ℝ) • C) M ∧
    directional ((2:ℝ) • C) M ≤ 4*R^4*dotM C C := by
  have hv : (m • (W*W)).PosSemidef := (by simpa only [sq] using (hw.pow 2).smul hm)
  have hM : M.PosSemidef := by simpa using hlo.add hv
  have h2 : ((2:ℝ) • C).IsHermitian := by
    show ((2:ℝ) • C)ᴴ = _
    simp only [Matrix.conjTranspose_smul, star_trivial, hc.eq]
  have hl := directional_mono h2 hv hlo
  have hu := directional_mono h2 hM hhi
  rw [directional_scale, compressed_trace hc hw] at hl
  have hi : directional C (1 : Mat k) = dotM C C := by
    simp only [directional, mul_one, dot_as_trace, hc.eq]
  rw [directional_scale, hi] at hu
  exact ⟨by linarith only [hl],by linarith only [hu]⟩

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private theorem integrable_diff {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun ω => f ω - g ω) μ := hf.sub hg

/-- The supporting line to the exponential gives Jensen's bound directly
at any lower estimate on the mean. -/
private theorem exp_mean {x : Ω → ℝ} {c : ℝ} (hx : Integrable x μ)
    (he : Integrable (fun ω => Real.exp (x ω)) μ) (hc : c ≤ ∫ ω, x ω ∂μ) :
    Real.exp c ≤ ∫ ω, Real.exp (x ω) ∂μ := by
  have hp := Real.exp_pos c
  have hi := ((integrable_diff hx (integrable_const c)).fun_add (integrable_const (1:ℝ))).const_mul
    (Real.exp c)
  refine le_trans ?_ (integral_mono hi he ?_)
  · rw [integral_const_mul, integral_add (integrable_diff hx (integrable_const c)) (integrable_const (1:ℝ)),
      integral_sub hx (integrable_const c)]
    simp only [integral_const, probReal_univ, one_smul]
    linarith only [mul_le_mul_of_nonneg_left hc hp.le]
  · intro ω
    have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x ω - c)) hp.le
    rwa [← Real.exp_add, add_sub_cancel] at ht

private theorem square_mean {m : Ω → ℝ} {a : ℝ} (hm : Integrable m μ)
    (hs : Integrable (fun ω => m ω ^ 2) μ) (ha : 0 ≤ a) (h : a ≤ ∫ ω, m ω ∂μ) :
    a^2 ≤ ∫ ω, m ω ^ 2 ∂μ := by
  have hi := integrable_diff (hm.const_mul (2*a)) (integrable_const (a^2))
  refine le_trans ?_ (integral_mono hi hs ?_)
  · rw [integral_sub (hm.const_mul (2*a)) (integrable_const (a^2)), integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    linarith only [mul_le_mul_of_nonneg_left h ha]
  · intro ω
    linarith only [sq_nonneg (m ω - a)]

/-- Z is the length of the terminal Gaussian sum under the tilted law.
The prefix lower multiplier m has the same mean as the exponential
minorant (or a larger one). The factor here includes both Jensen steps. -/
theorem multiplier_bound {Z m : Ω → ℝ} {R b : ℝ} (hR : 0 ≤ R)
    (hz : Integrable Z μ) (hm : Integrable m μ) (hs : Integrable (fun ω => m ω ^ 2) μ)
    (hexp : Integrable (fun ω => Real.exp (-8*R^2*b - 2*R*Z ω)) μ)
    (havg : (∫ ω, Z ω ∂μ) ≤ Real.sqrt (2*b) + 4*R*b)
    (ht : (∫ ω, Real.exp (-8*R^2*b - 2*R*Z ω) ∂μ) ≤ ∫ ω, m ω ∂μ) :
    damping R b ≤ ∫ ω, m ω ^ 2 ∂μ := by
  let c := -16*R^2*b - 2*R*Real.sqrt (2*b)
  have hmean : c ≤ ∫ ω, -8*R^2*b - 2*R*Z ω ∂μ := by
    rw [integral_sub (integrable_const _) (hz.const_mul (2*R)), integral_const_mul (2*R) Z]
    simp only [integral_const, probReal_univ, one_smul]
    dsimp only [c]
    linarith only [mul_le_mul_of_nonneg_left havg hR]
  have hx := integrable_diff (integrable_const (-8*R^2*b)) (hz.const_mul (2*R))
  have he := exp_mean hx hexp hmean
  have hsq := square_mean hm hs (Real.exp_pos c).le (he.trans ht)
  rw [sq, ← Real.exp_add] at hsq
  unfold damping
  convert hsq using 2
  dsimp [c]
  ring

/-- Integrate the matrix comparison. No square root of the spin
covariance is needed for the upper estimate. -/
theorem upper_mean {M : Ω → Mat k} {C : Mat k} {R : ℝ}
    (hc : C.IsHermitian)
    (hint : Integrable (fun ω => directional ((2:ℝ) • C) (M ω)) μ)
    (hp : ∀ᵐ ω ∂μ, (M ω).PosSemidef)
    (hhi : ∀ᵐ ω ∂μ, ((R^2) • (1 : Mat k) - M ω).PosSemidef) :
    (∫ ω, directional ((2:ℝ) • C) (M ω) ∂μ) ≤ 4 * R^4 * dotM C C := by
  have hb : ∀ᵐ ω ∂μ, directional ((2:ℝ) • C) (M ω) ≤ 4 * R^4 * dotM C C := by
    filter_upwards [hp,hhi] with ω hω hω'
    have hu := trace_sandwich hc (Matrix.PosSemidef.zero (n := Fin k) (R := ℝ))
      (show (0:ℝ) ≤ 0 from le_rfl) (by simpa using hω) hω'
    exact hu.2
  simpa using integral_mono_ae hint (integrable_const (4 * R^4 * dotM C C)) hb

theorem dot_square_nonneg (A : Mat k) : 0 ≤ dotM A A := by
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _

omit [IsProbabilityMeasure μ] in
theorem lower_mean {M : Ω → Mat k} {C W : Mat k} {R b : ℝ} {m : Ω → ℝ}
    (hc : C.IsHermitian) (hw : W.PosSemidef)
    (hint : Integrable (fun ω => directional ((2:ℝ) • C) (M ω)) μ)
    (hm : ∀ᵐ ω ∂μ, 0 ≤ m ω) (hs : Integrable (fun ω => m ω ^ 2) μ)
    (hm2 : damping R b ≤ ∫ ω, m ω ^ 2 ∂μ)
    (hlo : ∀ᵐ ω ∂μ, (M ω - m ω • (W*W)).PosSemidef)
    (hhi : ∀ᵐ ω ∂μ, ((R^2) • (1 : Mat k) - M ω).PosSemidef) :
    4 * damping R b * dotM (W*C*W) (W*C*W) ≤
      ∫ ω, directional ((2:ℝ) • C) (M ω) ∂μ := by
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm2 (by norm_num : (0:ℝ) ≤ 4)) (dot_square_nonneg _)) ?_
  rw [← integral_const_mul, ← integral_mul_const]
  apply integral_mono_ae ((hs.const_mul 4).mul_const _) hint
  filter_upwards [hm,hlo,hhi] with ω hω hω' hω''
  exact (trace_sandwich hc hw hω hω' hω'').1

end SpinGlass.Vector.Proofs
