-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Proofs.Averages
import Mathlib.Tactic.Positivity

/-! An explicit estimate for the mean square fluctuation across an edge
in a class of the pair cover. -/
@[expose] public section
noncomputable section
open Finset

namespace SpinGlass

def edge (N : Network) (r : Site N → ℝ) :=
  avg N (fun x => ∑ y, N.S x y * (r x - r y)^2)

theorem edge_nonneg (N : Network) (r : Site N → ℝ) : 0 ≤ edge N r :=
  avg_nonneg fun x => sum_nonneg fun y _ => mul_nonneg (N.nonneg x y) (sq_nonneg _)

theorem edge_bound (N : Network) (r : Site N → ℝ) (hr : ∀ x, |r x| ≤ 1) :
    edge N r ≤ 4 := by
  apply avg_le
  intro x
  calc
    _ ≤ ∑ y, N.S x y * 4 := by
      apply sum_le_sum
      intro y _
      apply mul_le_mul_of_nonneg_left _ (N.nonneg x y)
      have hb := (abs_sub _ _).trans (add_le_add (hr x) (hr y))
      nlinarith only [sq_abs (r x - r y),hb,abs_nonneg (r x - r y)]
    _ = _ := by rw [← sum_mul,N.row,one_mul]

theorem edge_identity (N : Network) (r : Site N → ℝ) :
    edge N r = avg N (fun x => 2*r x*(r x - smooth N r x)) := by
  have hex (x : Site N) :
      ∑ y, N.S x y * (r x - r y)^2 =
      2*r x*(r x - smooth N r x) + (smooth N (fun y => r y^2) x - r x^2) := by
    simp only [sub_sq, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul,
      N.row, one_mul, smooth]
    have hid : ∑ y, N.S x y * (2*r x*r y) = 2 * r x * ∑ y, N.S x y * r y := by
      rw [mul_sum]
      exact sum_congr rfl fun y _ => by ring
    rw [hid]
    ring
  unfold edge
  simp_rw [hex]
  rw [avg_add,avg_sub,avg_smooth,sub_self,add_zero]

theorem edge_comparison (N : Network) (R r : Site N → ℝ) :
    edge N R ≤ 3 * (edge N r + 2 * sq N (fun x => R x - r x)) := by
  let d := fun x => (R x - r x)^2
  let D := fun x => ∑ y, N.S x y * (r x - r y)^2
  have bound (x : Site N) : (∑ y, N.S x y * (R x - R y)^2) ≤
      3 * (D x + (d x + smooth N d x)) := by
    calc
      _ ≤ ∑ y, N.S x y * (3 * ((r x - r y)^2 + (d x + d y))) := by
        refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (N.nonneg x y)
        unfold d
        nlinarith only [sq_nonneg ((r x - r y) - (R x - r x)),
          sq_nonneg ((r x - r y) + (R y - r y)), sq_nonneg ((R x - r x) + (R y - r y))]
      _ = _ := by
        simp only [D, smooth, mul_left_comm (N.S x _) 3, ← mul_sum, mul_add,
          sum_add_distrib, ← sum_mul,N.row,one_mul]
  calc
    _ ≤ avg N (fun x => 3 * (D x + (d x + smooth N d x))) := avg_mono bound
    _ = _ := by
      rw [avg_mul,avg_add,avg_add,avg_smooth,← two_mul]
      rfl

theorem edge_small (N : Network) (z r : Site N → ℝ) (hr : ∀ x, |r x| ≤ 1)
    {u e : ℝ} (hu : 0 < u) (he : e ≤ u) (hm : matchesProfile N N.S (fun x => z x - r x) e)
    (hD : residual N r ≤ u^2) : edge N (smooth N z) ≤ 6*u + 24*u^2 := by
  have hm' : sq N (smooth N (fun x => z x - r x)) ≤ u^2 := by
    have h : Real.sqrt (sq N (smooth N (fun x => z x - r x))) ≤ u := hm.trans he
    exact Real.sqrt_le_iff.mp h |>.2
  have er : u * edge N r ≤ 2*u^2 := by
    have hx (x : Site N) :
        u * (2*r x*(r x - smooth N r x)) ≤ u^2 + (r x - smooth N r x)^2 := by
      have h1 := (abs_le.mp (hr x)).1
      have h2 := (abs_le.mp (hr x)).2
      have hnorm : r x ^ 2 ≤ 1 := by nlinarith
      nlinarith only [sq_nonneg (u*r x - (r x - smooth N r x)),
        mul_le_mul_of_nonneg_left hnorm (sq_nonneg u)]
    have h := avg_mono hx
    rw [avg_mul,avg_add,avg_const,← edge_identity] at h
    unfold residual sq at hD
    linarith only [h,hD]
  have er' : edge N r ≤ 2*u := le_of_mul_le_mul_left (by linarith only [er]) hu
  have hdist : sq N (fun x => smooth N z x - r x) ≤ 4*u^2 := by
    have hx (x : Site N) : (smooth N z x - r x)^2 ≤
        2 * ((smooth N (fun y => z y - r y) x)^2 + (r x - smooth N r x)^2) := by
      rw [smooth_sub]
      nlinarith only [sq_nonneg (smooth N z x - smooth N r x + (r x - smooth N r x))]
    have h := avg_mono hx
    rw [avg_mul,avg_add] at h
    unfold residual sq at hD
    unfold sq at hm' ⊢
    linarith only [h,hD,hm']
  linarith only [edge_comparison N (smooth N z) r, er',hdist]

end SpinGlass
