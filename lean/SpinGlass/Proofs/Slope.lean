-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Proofs.TwoSpin
public import SpinGlass.Proofs.Averages
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! Algebra of the perturbed site slopes. All sums use one fixed
symmetric stochastic kernel, which need not be positive semidefinite. -/
@[expose] public section
noncomputable section
open Finset
namespace SpinGlass

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def siteMean (N : Network) (p : Site N → E) (x : Site N) := ∑ y, N.S x y • p y

def bilinear (N : Network) (p q : Site N → E) :=
  avg N (fun x => inner ℝ (p x) (siteMean N q x))

theorem edge_nonnegative (N : Network) (f : Site N → Site N → ℝ)
    (h : ∀ x y, 0 ≤ f x y + f y x) : 0 ≤ avg N (fun x => ∑ y, N.S x y * f x y) := by
  have swap : avg N (fun x => ∑ y, N.S x y * f y x) =
      avg N (fun x => ∑ y, N.S x y * f x y) := by
    unfold avg
    rw [sum_comm]
    congr 1
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [N.symm y x]
  have hh : 0 ≤ avg N (fun x => ∑ y, N.S x y * (f x y + f y x)) :=
    avg_nonneg fun x => sum_nonneg fun y _ => mul_nonneg (N.nonneg x y) (h x y)
  simp only [mul_add,sum_add_distrib,avg_add,swap] at hh
  linarith

theorem site_expand (N : Network) (p q : Site N → E) (x : Site N) :
    inner ℝ (p x) (siteMean N q x) = ∑ y, N.S x y * inner ℝ (p x) (q y) := by
  simp only [siteMean,inner_sum,real_inner_smul_right]

theorem bilinear_symm (N : Network) (p q : Site N → E) :
    bilinear N p q = bilinear N q p := by
  simp only [bilinear,avg,site_expand]
  rw [sum_comm]
  congr 1
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [N.symm y x,real_inner_comm]

theorem bilinear_add (N : Network) (p q : Site N → E) :
    bilinear N (p+q) (p+q) = bilinear N p p + 2*bilinear N q p + bilinear N q q := by
  have hl (r : Site N → E) : bilinear N (p+q) r = bilinear N p r + bilinear N q r := by
    simp only [bilinear,Pi.add_apply,inner_add_left,avg_add]
  rw [hl,bilinear_symm N p (p+q),bilinear_symm N q (p+q),hl,hl,bilinear_symm N p q]
  ring

theorem bilinear_lower (N : Network) (p : Site N → E) :
    0 ≤ avg N (fun x => ‖p x‖^2) + bilinear N p p := by
  have h := edge_nonnegative N (fun x y => ‖p x‖^2 + inner ℝ (p x) (p y)) (by
    intro x y
    rw [real_inner_comm (p x) (p y)]
    linarith only [norm_add_sq_real (p x) (p y),sq_nonneg ‖p x+p y‖])
  simp only [mul_add,sum_add_distrib,← sum_mul,N.row,one_mul,avg_add] at h
  simpa only [bilinear,site_expand] using h

/-- A Hilbert-space realization of the two-spin slopes with two
one-site estimates for the restricted infimum. The readout is the sum
of the off-diagonal entries integrated over the upper half. -/
structure SlopeData (S : Scalar) (g : Gain) (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] where
  p : ℝ → E
  T : ℝ → E
  domain : Set E
  L : ℝ → E → ℝ
  convex : Convex ℝ domain
  mem : ∀ v, |v| ≤ 1 → p v ∈ domain
  dist : ∀ v w, |v| ≤ 1 → |w| ≤ 1 →
    ‖p v - p w‖^2 = pathSq (slope S v - slope S w)
  readout : E →ₗ[ℝ] ℝ
  read : ∀ v, |v| ≤ 1 → readout (p v) = v
  bounded : ∀ q, |readout q| ≤ ‖q‖
  eps : g.ε ≤ 1
  penalty : g.c ≤ g.penalty
  tailMono : ∀ v w, |v| ≤ 1 → |w| ≤ 1 →
    0 ≤ inner ℝ (p v - p w) (T v - T w)
  tailBound : ∀ v w, |v| ≤ 1 → |w| ≤ 1 →
    -g.tail ≤ 2*g.c*inner ℝ (p w - p v) (T v)
  bad : ∀ v, |v| ≤ 1 → g.threshold < |v| →
    -2*S.P + g.c*(2+2*v^2) - g.c*‖p v‖^2 + g.η ≤ L v (p v)
  good : ∀ v, |v| ≤ 1 → |v| ≤ g.threshold → ∀ h : E,
    -2*S.P + g.c*(2+2*v^2) - g.c*‖p v‖^2 -
      2*g.c*inner ℝ h (p v + T v) - (g.penalty-g.c)*‖h‖^2 ≤ L v (p v+h)

namespace SlopeData
variable {S : Scalar} {g : Gain} (A : SlopeData S g E)
variable (N : Network) (r : Site N → ℝ) (hr : ∀ x, |r x| ≤ 1)

def field := fun x => A.p (r x)
def change := fun x => siteMean N (A.field N r) x - A.p (r x)
def delta (e : ℝ) := fun x => if g.threshold < |r x| then 0 else e • A.change N r x

include hr

theorem baseline : 0 ≤ avg N (fun x =>
    2 * (r x ^ 2 - r x * smooth N r x) - ‖A.p (r x)‖^2 +
      inner ℝ (A.p (r x)) (siteMean N (A.field N r) x)) := by
  let f := fun x y => 2*(r x^2 - r x*r y) - ‖A.p (r x)‖^2 + inner ℝ (A.p (r x)) (A.p (r y))
  have h (x y) : 0 ≤ f x y + f y x := by
    have hxy := (slope_contraction S (r x) (r y) (hr x) (hr y))
    have hb := (A.dist _ _ (hr x) (hr y)).trans_le (hxy.1.trans_eq hxy.2)
    unfold f
    rw [real_inner_comm (A.p (r x)) (A.p (r y))]
    linarith only [hb,norm_sub_sq_real (A.p (r x)) (A.p (r y))]
  have hex (x) : ∑ y, N.S x y * f x y =
      2 * (r x ^ 2 - r x * smooth N r x) - ‖A.p (r x)‖^2 +
      inner ℝ (A.p (r x)) (siteMean N (A.field N r) x) := by
    have hc (a : ℝ) : ∑ y, N.S x y * a = a := by rw [← sum_mul,N.row,one_mul]
    have hx : (∑ y, N.S x y * (2 * (r x * r y))) =
        2 * (r x * smooth N r x) := by
      simp only [smooth,mul_sum]
      exact sum_congr rfl fun y _ => by ring
    simp only [f,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,hc]
    rw [hx]
    simp only [siteMean,field,inner_sum,real_inner_smul_right]
  have hh := edge_nonnegative N f h
  simp_rw [hex] at hh
  exact hh

theorem tail_sum :
    0 ≤ avg N (fun x => -(2*g.c*inner ℝ (A.change N r x) (A.T (r x)))) := by
  let f := fun x y => -(2*g.c*inner ℝ (A.p (r y) - A.p (r x)) (A.T (r x)))
  have h (x y) : 0 ≤ f x y + f y x := by
    unfold f
    have hpos := mul_nonneg g.pos.2.1.le (A.tailMono _ _ (hr x) (hr y))
    simp only [inner_sub_left,inner_sub_right] at hpos ⊢
    linarith only [hpos]
  have he (x) : ∑ y, N.S x y * f x y =
      -(2*g.c*inner ℝ (A.change N r x) (A.T (r x))) := by
    have idn : A.change N r x = ∑ y, N.S x y • (A.p (r y) - A.p (r x)) := by
      simp only [smul_sub,sum_sub_distrib,← sum_smul,N.row,one_smul,change,siteMean,field]
    rw [idn,sum_inner]
    simp only [real_inner_smul_left,mul_sum,← sum_neg_distrib]
    exact sum_congr rfl fun y _ => by unfold f; ring
  have hh := edge_nonnegative N f h
  simp_rw [he] at hh
  exact hh
end SlopeData
end SpinGlass
