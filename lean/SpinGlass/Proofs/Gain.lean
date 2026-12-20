-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Proofs.Slope
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module

/-! From one-site slope estimates to the quantitative pair comparison. -/
@[expose] public section
noncomputable section
open Finset
namespace SpinGlass.SlopeData

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Scalar} {g : Gain} (A : SlopeData S g E)
variable (N : Network) (r : Site N → ℝ) (hr : ∀ x, |r x| ≤ 1)

def comparison (p _P err : ℝ) : Prop :=
  (∀ x, |r x| ≤ 1) ∧ ∀ q : Site N → E, (∀ x, q x ∈ A.domain) →
    g.c * bilinear N q q + avg N (fun x => A.L (r x) (q x)) -
      g.c * avg N (fun x => 2 + 2 * (r x * smooth N r x)) ≤ -p + err

include hr
theorem changed_mem {e : ℝ} (he : 0 < e) (hsmall : e ≤ g.ε) (x : Site N) :
    (A.field N r + A.delta N r e) x ∈ A.domain := by
  simp only [Pi.add_apply,delta]
  split
  · rw [add_zero]
    exact A.mem _ (hr x)
  · have hmean : siteMean N (A.field N r) x ∈ A.domain :=
      A.convex.sum_mem (fun i _ => N.nonneg x i) (N.row x) (fun y _ => A.mem _ (hr y))
    have hcomb := A.convex (A.mem _ (hr x)) hmean (sub_nonneg.mpr (hsmall.trans A.eps))
      he.le (show 1-e+e = 1 by ring)
    change A.p (r x) + e • (siteMean N (A.field N r) x - A.p (r x)) ∈ A.domain
    convert hcomb using 1
    module

theorem tail_local (x : Site N) :
    -g.tail ≤ 2*g.c*inner ℝ (A.change N r x) (A.T (r x)) := by
  have h : A.change N r x = ∑ y, N.S x y • (A.p (r y) - A.p (r x)) := by
    simp only [smul_sub,sum_sub_distrib,← sum_smul,N.row,one_smul,change,siteMean,field]
  rw [h,sum_inner,mul_sum]
  calc
    _ = ∑ y, N.S x y * (-g.tail) := by rw [← sum_mul,N.row,one_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro y _
      rw [real_inner_smul_left,mul_left_comm (2*g.c)]
      exact mul_le_mul_of_nonneg_left (A.tailBound _ _ (hr x) (hr y)) (N.nonneg x y)

theorem change_read (x : Site N) :
    (r x - smooth N r x)^2 ≤ ‖A.change N r x‖^2 := by
  have h : A.readout (A.change N r x) = smooth N r x - r x := by
    simp only [change,siteMean,field,map_sub,map_sum,map_smul,smul_eq_mul,A.read _ (hr _),smooth]
  have hb := A.bounded (A.change N r x)
  rw [h,abs_sub_comm] at hb
  simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr hb

/-- Split the local estimate according to the original profile. In the
interior the two upper-half entries charge the actual squared residual. -/
theorem gain_local {e : ℝ} (he : 0 < e) (hsmall : e ≤ g.ε) (x : Site N) :
    (-2*S.P + g.c*(2+2*r x^2) - g.c*‖A.p (r x)‖^2) +
      (g.η - e*g.tail) * (if g.threshold < |r x| then (1:ℝ) else 0) +
      (2*g.c*e - g.penalty*e^2) *
        (if g.threshold < |r x| then 0 else (r x - smooth N r x)^2) +
      e * (-(2*g.c * inner ℝ (A.change N r x) (A.T (r x)))) ≤
    A.L (r x) ((A.field N r + A.delta N r e) x) +
      (2*g.c) * inner ℝ (A.delta N r e x) (siteMean N (A.field N r) x) -
      g.c*‖A.delta N r e x‖^2 := by
  simp only [Pi.add_apply,delta]
  rcases lt_or_ge g.threshold |r x| with hb | hg
  · simp only [ite_eq_left hb, add_zero, inner_zero_left, norm_zero]
    have hsite := A.bad _ (hr x) hb
    change _ ≤ A.L (r x) (A.p (r x)) + _ - _
    linarith only [hsite,mul_le_mul_of_nonneg_left (A.tail_local N r hr x) he.le]
  · simp only [ite_eq_right hg.not_gt, norm_smul, Real.norm_eq_abs, abs_of_pos he,
      real_inner_smul_left]
    have hc := g.pos.2.1
    have ht := (mul_le_mul_of_nonneg_left hsmall (hc.le.trans A.penalty)).trans g.smallCost
    have hgain : 0 ≤ 2*g.c*e - g.penalty*e^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right ht he.le, mul_pos hc he]
    have hres := mul_le_mul_of_nonneg_left (A.change_read N r hr x) hgain
    have hh := A.good _ (hr x) hg (e • A.change N r x)
    rw [real_inner_smul_left,inner_add_right,norm_smul,Real.norm_eq_abs,abs_of_pos he] at hh
    have hid : inner ℝ (A.change N r x) (siteMean N (A.field N r) x) =
        ‖A.change N r x‖^2 + inner ℝ (A.change N r x) (A.p (r x)) := by
      rw [← real_inner_self_eq_norm_sq, ← inner_add_right,change,sub_add_cancel]
    rw [hid]
    change _ ≤ A.L (r x) (A.p (r x) + e • A.change N r x) + _ - _
    linarith only [hh,hres]


omit hr in
theorem shift_from_comparison {p err : ℝ} (h : A.comparison N r p S.P err) :
    ShiftEstimate g N r p S.P err := by
  have hr := h.1
  refine ⟨hr,?_⟩
  intro e he hsmall
  have hbase := mul_nonneg g.pos.2.1.le (A.baseline N r hr)
  have htail := mul_nonneg he.le (A.tail_sum N r hr)
  have hquad := mul_nonneg g.pos.2.1.le (bilinear_lower N (A.delta N r e))
  have hl := avg_mono (A.gain_local N r hr he hsmall)
  have hc := h.2 _ (A.changed_mem N r hr he hsmall)
  rw [bilinear_add] at hc
  simp only [bilinear, field, avg_add,avg_sub,avg_mul,avg_const] at hbase hl hc hquad
  linarith only [hbase,htail,hquad,hl,hc]

omit hr in
theorem shift_cover {Ns : ℕ → Network} {T : ∀ m, Kernel (Ns m)}
    {b : ∀ m, Bins (Ns m)}
    (h : PairCover S.β S.P Ns T b A.comparison) :
    PairCover S.β S.P Ns T b (ShiftEstimate g) := by
  obtain ⟨count,err,hc,he,hdata⟩ := h
  refine ⟨count,err,hc,he,fun m => ?_⟩
  obtain ⟨classes,u,z,hall,hclasses⟩ := hdata m
  refine ⟨classes,u,z,hall,fun i => ?_⟩
  obtain ⟨href,hm,hi⟩ := hclasses i
  exact ⟨href,hm,fun set hn hs => A.shift_from_comparison _ _ (hi set hn hs)⟩

omit hr in
/-- Uniform coefficient after the slope change. -/
theorem pressure_from_comparison (hcoef : g.c = S.c) :
    ∃ a : ℝ, 0 < a ∧ ∀ Ns : ℕ → Network, diffuse Ns →
      ∀ T : ∀ m, Kernel (Ns m), Aux Ns T → ∀ b : ∀ m, Bins (Ns m),
        (∃ M, ∀ m, few (Ns m) (b m) M) → PairCover S.β S.P Ns T b A.comparison →
        PairCover S.β S.P Ns T b (PairBound a) := by
  obtain ⟨a,ha,h⟩ := pair_pressure_proof S.β S.P S.cold g hcoef
  exact ⟨a,ha,fun Ns hd T hT b hb hin => h Ns hd T hT b hb (A.shift_cover hin)⟩

end SpinGlass.SlopeData
