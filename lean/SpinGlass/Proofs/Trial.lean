-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Proofs.Tail
import Mathlib.Tactic.Positivity

/-! Realizing the slope-change data from a Hilbert representation.
The local quadratic and endpoint bounds are inputs on individual
trial paths, before any infimum or spatial averaging. -/
@[expose] public section
noncomputable section
open Set

namespace SpinGlass

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def intercept (S : Scalar) (g : Gain) (p : ℝ → E) (v : ℝ) :=
  -2*S.P + g.c*(2+2*v^2) - g.c*‖p v‖^2

structure TrialModel (S : Scalar) (g : Gain) (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] where
  p : ℝ → E
  T : ℝ → E
  t : ℝ → ℝ
  ht : MonotoneOn (fun u => t u - u) (Ico 0 1)
  hn : ∀ u ∈ Ico (0:ℝ) 1, 0 ≤ t u - u
  thresholds : g.threshold ∈ Ico (0:ℝ) 1
  cap : 6*g.c*(t g.threshold - g.threshold) ≤ g.tail
  coeff : g.c = S.c
  eps : g.ε ≤ 1
  domain : Set E
  convex : Convex ℝ domain
  mem : ∀ v, |v| ≤ 1 → p v ∈ domain
  dist : ∀ v w, |v| ≤ 1 → |w| ≤ 1 →
    ‖p v - p w‖^2 = pathSq (slope S v - slope S w)
  norm : ∀ v, |v| ≤ 1 → ‖p v‖^2 = pathSq (slope S v)
  pair : ∀ v w, |v| ≤ 1 → |w| ≤ 1 → inner ℝ (p w) (T v) =
    Vector.pair (slope S w) (tailPath v (excess t g.threshold v))
  readout : E →ₗ[ℝ] ℝ
  read : ∀ v, |v| ≤ 1 → readout (p v) = v
  bounded : ∀ q, |readout q| ≤ ‖q‖
  box : Set E
  ψ : ℝ → E → ℝ
  L : ℝ → E → ℝ
  infimum : ∀ v, |v| ≤ 1 → ∀ a, IsGLB {x | ∃ q ∈ box, x = ψ v q - inner ℝ a q} (L v a)
  modulus : ℝ
  positive : 0 < modulus
  cost : 1 ≤ 4 * modulus * (g.penalty - g.c)
  endpoint : ∀ v, |v| ≤ 1 → g.threshold < |v| → ∀ q ∈ box,
    intercept S g p v + g.η ≤ ψ v q - inner ℝ (p v) q
  quadratic : ∀ v, |v| ≤ 1 → |v| ≤ g.threshold → ∀ q ∈ box,
    intercept S g p v + modulus * ‖q - (2*g.c) • (p v + T v)‖^2 ≤
      ψ v q - inner ℝ (p v) q

namespace TrialModel
variable {S : Scalar} {g : Gain} (A : TrialModel S g E)

theorem ordered (v w : ℝ) (hv : |v| ≤ 1) (hw : |w| ≤ 1) :
    0 ≤ inner ℝ (A.p v - A.p w) (A.T v - A.T w) := by
  rw [inner_sub_right,inner_sub_left,inner_sub_left,A.pair v v hv hv,A.pair v w hv hw,
    A.pair w v hw hv,A.pair w w hw hw]
  exact tails_ordered S A.t A.thresholds A.ht A.hn v w hv hw

theorem omitted (v w : ℝ) (hv : |v| ≤ 1) (hw : |w| ≤ 1) :
    -g.tail ≤ 2*g.c*inner ℝ (A.p w - A.p v) (A.T v) := by
  rw [inner_sub_left,A.pair v w hv hw,A.pair v v hv hv,
    tail_pair S w _ _ hw,tail_pair S v _ _ hv,direction_abs]
  have hm : min |v| g.threshold ∈ Ico (0:ℝ) 1 :=
    ⟨le_min (abs_nonneg _) A.thresholds.1,(min_le_right _ _).trans_lt A.thresholds.2⟩
  have he : 0 ≤ excess A.t g.threshold v := A.hn _ hm
  have ht : excess A.t g.threshold v ≤ A.t g.threshold - g.threshold :=
    A.ht hm A.thresholds (min_le_right _ _)
  have hw' : -1 ≤ directionSign v * w := by
    have h : |directionSign v * w| ≤ 1 := by
      rw [abs_mul,directionSign]
      split <;> simpa using hw
    exact (abs_le.mp h).1
  have hh : -3 ≤ (upperMean S |w| + directionSign v * w) - (upperMean S |v| + |v|) := by
    linarith only [hw',hv,(upper_range S ⟨abs_nonneg w,hw⟩).1,
      (upper_range S ⟨abs_nonneg v,hv⟩).2]
  have hc := g.pos.2.1.le
  linarith only [A.cap,mul_le_mul_of_nonneg_left ht hc,
    mul_le_mul_of_nonneg_left hh (mul_nonneg hc he)]

theorem young (h z : E) :
    inner ℝ h z ≤ A.modulus * ‖z‖^2 + (g.penalty - g.c)*‖h‖^2 := by
  have hsq := sq_nonneg (2*A.modulus*‖z‖ - ‖h‖)
  have h1 := mul_le_mul_of_nonneg_right A.cost (sq_nonneg ‖h‖)
  have h2 := mul_le_mul_of_nonneg_left (real_inner_le_norm h z) A.positive.le
  apply le_of_mul_le_mul_left _ A.positive
  linarith only [hsq,h1,h2]

theorem local_infimum (v : ℝ) (hv : |v| ≤ 1) (hgood : |v| ≤ g.threshold) (h : E) :
    intercept S g A.p v - 2*g.c*inner ℝ h (A.p v + A.T v) -
      (g.penalty-g.c)*‖h‖^2 ≤ A.L v (A.p v+h) := by
  apply (A.infimum v hv _).2
  rintro _ ⟨q,hq,rfl⟩
  have hstep := A.young h (q - (2*g.c) • (A.p v + A.T v))
  rw [inner_sub_right,real_inner_smul_right] at hstep
  rw [inner_add_left]
  linarith only [hstep,A.quadratic v hv hgood q hq]

def slopes : SlopeData S g E where
  p := A.p
  T := A.T
  domain := A.domain
  L := A.L
  convex := A.convex
  mem := A.mem
  dist := A.dist
  readout := A.readout
  read := A.read
  bounded := A.bounded
  eps := A.eps
  penalty := by
    by_contra! h
    linarith only [A.cost,mul_neg_of_pos_of_neg A.positive (sub_neg.mpr h)]
  tailMono := A.ordered
  tailBound := A.omitted
  bad := by
    intro v hv hbad
    apply (A.infimum v hv _).2
    rintro _ ⟨q,hq,rfl⟩
    exact A.endpoint v hv hbad q hq
  good := A.local_infimum

end TrialModel
end SpinGlass
