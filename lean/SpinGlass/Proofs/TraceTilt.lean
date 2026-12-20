-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Defs.Vector
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.Order.Star.Real
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set

namespace SpinGlass.Vector.Proofs
variable {k : ℕ}

/-- Project the spins onto a real test direction and center at t. -/
def centeredTest (S : Site k) (w : Fin S.n → ℝ) (x : Spin k) (t : ℝ) :=
  ∑ i, w i * (dotProduct (S.spin i) x - t)^2

def tiltedVariance (S : Site k) (π : Fin S.n → ℝ) (x : Spin k) :=
  centeredTest S π x (∑ i, π i * dotProduct (S.spin i) x)

private theorem outer_projection (u x : Spin k) :
    dotProduct x ((Matrix.vecMulVec u u).mulVec x) = (dotProduct u x)^2 := by
  have hv : (Matrix.vecMulVec u u).mulVec x = (dotProduct u x) • u := by
    ext i
    simp [Matrix.mulVec, Matrix.vecMulVec, dotProduct, Finset.mul_sum, mul_left_comm, mul_comm]
  rw [hv, dotProduct_smul, smul_eq_mul, dotProduct_comm x u, sq]

private theorem centered_identity (S : Site k) (x : Spin k) (t : ℝ) :
    centeredTest S S.weight x t = dotProduct x (S.cov.mulVec x) +
      (dotProduct S.centroid x - t)^2 := by
  have mean : dotProduct S.centroid x = ∑ i, S.weight i * dotProduct (S.spin i) x := by
    simp only [Site.centroid, sum_dotProduct, smul_dotProduct, smul_eq_mul]
  have second : dotProduct x (S.second.mulVec x) =
      ∑ i, S.weight i * (dotProduct (S.spin i) x)^2 := by
    simp only [Site.second, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum,
      dotProduct_smul, smul_eq_mul, outer_projection]
  have hexp : centeredTest S S.weight x t =
      ∑ i, (S.weight i * (dotProduct (S.spin i) x)^2 -
        (2*t)*(S.weight i * dotProduct (S.spin i) x) + S.weight i * t^2) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, S.mass, ← mean, ← second, Site.cov, Matrix.sub_mulVec,
    dotProduct_sub, outer_projection]
  ring

theorem covariance_nonneg (S : Site k) : S.cov.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · change (S.cov).conjTranspose = _
    simp only [Site.cov, Site.second, Matrix.conjTranspose_sub, Matrix.conjTranspose_sum,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_vecMulVec, star_trivial]
  · intro x
    have h : 0 ≤ centeredTest S S.weight x (dotProduct S.centroid x) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (S.pos i).le (sq_nonneg _)
    simpa only [centered_identity, sub_self, zero_pow (by decide : (2:ℕ) ≠ 0),
      add_zero, star_trivial] using h

/-- A lower envelope for the probabilities compares the tilted
variance with the reference covariance, even for degenerate spins. -/
theorem tilt_domination (S : Site k) {π : Fin S.n → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (h : ∀ i, a * S.weight i ≤ π i) (x : Spin k) :
    a * dotProduct x (S.cov.mulVec x) ≤ tiltedVariance S π x := by
  let t := ∑ i, π i * dotProduct (S.spin i) x
  have hm : dotProduct x (S.cov.mulVec x) ≤ centeredTest S S.weight x t := by
    rw [centered_identity]
    exact le_add_of_nonneg_right (sq_nonneg _)
  apply le_trans (mul_le_mul_of_nonneg_left hm ha)
  change a * centeredTest S S.weight x t ≤ centeredTest S π x t
  rw [centeredTest, Finset.mul_sum, centeredTest]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

private theorem minor_scales {u v c : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h : Real.log (u / v) ≤ c) : Real.exp (-c) * u ≤ v := by
  have he := Real.exp_le_exp.mpr h
  rw [Real.exp_log (div_pos hu hv), div_le_iff₀ hv] at he
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  exact he

variable {Ω : Type} [MeasurableSpace Ω]

/-- The conditional law of the increments after a prefix. The expected
terminal conditional variance is bounded by the spatial Hessian. -/
def PrefixBound (S : Site k) (b : ℝ) (M : Mat k) (m : ℝ) (Z : Ω → ℝ)
    (π : Ω → Fin S.n → ℝ) : Prop :=
  ∃ κ : Measure Ω, IsProbabilityMeasure κ ∧
    Integrable (fun ω => Real.exp (-8*S.R^2*b - 2*S.R*Z ω)) κ ∧
    m = (∫ ω, Real.exp (-8*S.R^2*b - 2*S.R*Z ω) ∂κ) ∧
    (∀ᵐ ω ∂κ, (∑ i, π ω i) = 1 ∧ ∀ i, 0 < π ω i ∧
      Real.log (S.weight i / π ω i) ≤ 2*S.R*(4*S.R*b + Z ω)) ∧
    ∀ x, Integrable (fun ω => tiltedVariance S (π ω) x) κ ∧
      (∫ ω, tiltedVariance S (π ω) x ∂κ) ≤ dotProduct x (M.mulVec x)

theorem prefix_covariance {S : Site k} {b m : ℝ} {M : Mat k} {Z : Ω → ℝ}
    {π : Ω → Fin S.n → ℝ} (hs : M.IsHermitian)
    (hb : PrefixBound S b M m Z π) : 0 ≤ m ∧ (M - m • S.cov).PosSemidef := by
  obtain ⟨κ,_,hint,rfl,hπ,hvar⟩ := hb
  refine ⟨integral_nonneg (fun _ => (Real.exp_pos _).le),?_⟩
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · exact hs.sub ((covariance_nonneg S).1.smul (IsSelfAdjoint.of_nonneg
      (integral_nonneg (fun _ => (Real.exp_pos _).le))))
  · intro x
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, sub_nonneg, ← integral_mul_const]
    apply le_trans _ (hvar x).2
    apply integral_mono_ae (hint.mul_const _) (hvar x).1
    filter_upwards [hπ] with ω hw
    refine tilt_domination S (Real.exp_pos _).le ?_ x
    intro i
    rw [show -8*S.R^2*b - 2*S.R*Z ω = -(2*S.R*(4*S.R*b + Z ω)) by ring]
    exact minor_scales (S.pos i) (hw.2 i).1 (hw.2 i).2

end SpinGlass.Vector.Proofs
