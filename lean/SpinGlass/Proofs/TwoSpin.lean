-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Defs.TwoSpin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Two-spin path geometry. Splitting a real number at a threshold
gives a contraction. Doubling the mass coordinate then telescopes the
squared increments, including atoms of the quantile and both endpoints. -/
public section
noncomputable section
open Set MeasureTheory

namespace SpinGlass

private def polarity (v : ℝ) : ℝ := if 0 ≤ v then 1 else -1

private def clip (v x : ℝ) := polarity v * min |v| x

private theorem clip_one {v : ℝ} (hv : |v| ≤ 1) : clip v 1 = v := by
  unfold clip polarity
  rw [min_eq_left hv]
  split
  · next h => simp [abs_of_nonneg h]
  · next h => simp [abs_of_neg (lt_of_not_ge h)]

private theorem clip_square (v x : ℝ) : clip v x ^ 2 = min |v| x ^ 2 := by
  unfold clip polarity
  split <;> ring

private theorem clip_expand (v w x : ℝ) :
    (clip v x - clip w x)^2 =
    (min |v| x - min |w| x)^2 +
    2 * (1 - polarity v * polarity w) * (min |v| x * min |w| x) := by
  rw [sub_sq,clip_square,clip_square]
  unfold clip
  ring

private theorem clipping_loss (v w x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    (min |v| y - min |w| y)^2 - (min |v| x - min |w| x)^2 ≤
    (clip v y - clip w y)^2 - (clip v x - clip w x)^2 := by
  have pos : 0 ≤ 2 * (1 - polarity v * polarity w) := by
    unfold polarity
    split <;> split <;> norm_num
  have h := mul_le_mul (min_le_min_left |v| hxy) (min_le_min_left |w| hxy)
    (le_min (abs_nonneg _) hx) (le_min (abs_nonneg _) (hx.trans hxy))
  rw [clip_expand,clip_expand]
  linarith only [mul_le_mul_of_nonneg_left h pos]

private theorem split_bound (u z x : ℝ) :
    (max u x - max z x)^2 + (min u x - min z x)^2 ≤ (u-z)^2 := by
  rcases le_total u x with hu | hu <;> rcases le_total z x with hz | hz
  · simp [max_eq_right hu, max_eq_right hz, min_eq_left hu, min_eq_left hz]
  · rw [max_eq_right hu, max_eq_left hz, min_eq_left hu, min_eq_right hz]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hz)]
  · rw [max_eq_left hu, max_eq_right hz, min_eq_right hu, min_eq_left hz]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hz)]
  · simp [max_eq_left hu, max_eq_left hz, min_eq_right hu, min_eq_right hz]

private theorem split_sq (u x : ℝ) :
    (max u x)^2 + (min u x)^2 = x^2 + u^2 := by
  rcases le_total u x with hu | hu
  · rw [max_eq_right hu, min_eq_left hu]
  · rw [max_eq_left hu, min_eq_right hu, add_comm]

private theorem clipped_diag (v x y : ℝ) (hxy : x ≤ y) :
    min y (max |v| x) = max (min |v| y) x := by
  rw [min_max_distrib_left, min_eq_right hxy, min_comm y |v|]

private theorem pair_distance (v w x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    (min y (max |v| x) - min y (max |w| x))^2 + (clip v y - clip w y)^2 ≤
       2 * (clip v y - clip w y)^2 - (clip v x - clip w x)^2 := by
  rw [clipped_diag v x y hxy,clipped_diag w x y hxy]
  have h := split_bound (min |v| y) (min |w| y) x
  rw [min_assoc, min_eq_right hxy, min_assoc, min_eq_right hxy] at h
  linarith only [h,clipping_loss v w x y hx hxy]

private theorem pair_squares (v x y : ℝ) (hxy : x ≤ y) :
    (min y (max |v| x))^2 + (clip v y)^2 =
      x^2 + (2 * (clip v y)^2 - (clip v x)^2) := by
  rw [clipped_diag v x y hxy,clip_square,clip_square]
  have h := split_sq (min |v| y) x
  rw [min_assoc, min_eq_right hxy] at h
  linarith only [h]

theorem diag_norm (u v : ℝ) :
    matSq (equalDiag u v) = 2 * (u^2+v^2) := by
  simp [matSq, equalDiag, Vector.dotM, Fin.sum_univ_two]
  ring

theorem diag_distance (u v z w : ℝ) :
    matSq (equalDiag u v - equalDiag z w) = 2 * ((u-z)^2+(v-w)^2) := by
  simp [matSq, equalDiag, Vector.dotM, Fin.sum_univ_two]
  ring

private theorem comp_integrable (S : Scalar) (g : ℝ → ℝ) (hg : Continuous g)
    (c : ℝ) (hc : 0 ≤ c) :
    IntegrableOn (fun s => g (S.a (c*s))) Vector.unitTime volume := by
  have hm : MonotoneOn (fun s => S.a (c*s)) (Icc (0:ℝ) 1) := fun x hx y hy h =>
    S.quantile (mul_nonneg hc hx.1) (mul_nonneg hc hy.1) (mul_le_mul_of_nonneg_left h hc)
  have hmeas : IntegrableOn (fun s => S.a (c*s)) (Icc (0:ℝ) 1) volume :=
    hm.integrableOn_isCompact isCompact_Icc
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hg.continuousOn
  suffices IntegrableOn (fun s => g (S.a (c*s))) (Icc (0:ℝ) 1) volume from
    this.mono_set Ico_subset_Icc_self
  apply IntegrableOn.of_bound (isCompact_Icc.measure_lt_top)
    (hg.comp_aestronglyMeasurable hmeas.aestronglyMeasurable) B
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  have hx0 := mul_nonneg hc hx.1
  apply hB
  rcases lt_or_ge (c*x) 1 with h | h
  · have hb := S.bounds (c*x) ⟨hx0,h⟩
    exact ⟨hb.1,hb.2.trans S.interior.2.le⟩
  · rw [S.extension _ h]
    exact ⟨zero_le_one,le_rfl⟩

private theorem quantile_integrable (S : Scalar) (g : ℝ → ℝ) (hg : Continuous g) :
    IntegrableOn (fun s => g (S.a s)) Vector.unitTime volume := by
  simpa only [one_mul] using comp_integrable S g hg 1 zero_le_one

private theorem double_integral (S : Scalar) (g : ℝ → ℝ) (hg : Continuous g) :
    2 * (∫ s in Vector.unitTime, g (S.a (2*s))) -
      (∫ s in Vector.unitTime, g (S.a s)) = g 1 := by
  let f := fun t => g (S.a t)
  have hem : EqOn f (fun _ => g 1) (uIcc 1 2) := by
    rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)]
    intro t ht
    exact congrArg g (S.extension t ht.1)
  have hb : IntervalIntegrable f volume 1 2 :=
    (continuousOn_const.congr hem).intervalIntegrable
  have ha : IntervalIntegrable f volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    rw [IntegrableOn, ← Measure.restrict_congr_set (μ := volume) (Ico_ae_eq_Ioc (a := (0:ℝ)) (b := 1))]
    exact quantile_integrable S g hg
  have hadd := intervalIntegral.integral_add_adjacent_intervals ha hb
  rw [intervalIntegral.integral_congr hem,intervalIntegral.integral_const] at hadd
  change 2 * (∫ s in Ico (0:ℝ) 1, f (2*s)) - (∫ s in Ico (0:ℝ) 1, f s) = g 1
  rw [integral_Ico_eq_integral_Ioc,integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left f (by norm_num : (2:ℝ) ≠ 0),mul_zero,mul_one]
  simp only [smul_eq_mul] at hadd ⊢
  linarith only [hadd]

private def delta (S : Scalar) (g : ℝ → ℝ) (s : ℝ) :=
  2 * g (S.a (2*s)) - g (S.a s)

private theorem delta_integrable (S : Scalar) (g : ℝ → ℝ) (hg : Continuous g) :
    IntegrableOn (delta S g) Vector.unitTime volume :=
  ((comp_integrable S g hg 2 (by norm_num)).const_mul 2).sub (quantile_integrable S g hg)

private theorem delta_mean (S : Scalar) (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ s in Vector.unitTime, delta S g s) = g 1 := by
  unfold delta
  rw [integral_sub ((comp_integrable S g hg 2 (by norm_num)).const_mul 2)
    (quantile_integrable S g hg), integral_const_mul]
  exact double_integral S g hg

private theorem clip_cont (v : ℝ) : Continuous (clip v) :=
  continuous_const.mul (continuous_const.min continuous_id)

theorem slope_norm (S : Scalar) (v : ℝ) (hv : |v| ≤ 1) :
    pathSq (slope S v) = 2*S.mass + 2*v^2 := by
  let g := fun x => (clip v x)^2
  have hg : Continuous g := (clip_cont v).pow 2
  have ha := quantile_integrable S (fun x => x^2) (continuous_id.pow 2)
  change (∫ s in Vector.unitTime, matSq (slope S v s)) = _
  calc
    _ = ∫ s in Vector.unitTime, 2 * (S.a s ^ 2 + delta S g s) := by
      apply setIntegral_congr_fun measurableSet_Ico
      intro s hs
      dsimp only
      rw [slope, indicator_of_mem (show s ∈ Vector.unitTime from hs), diag_norm]
      have hxy := S.quantile (show s ∈ Ici 0 from hs.1)
        (show 2*s ∈ Ici 0 from mul_nonneg (by norm_num) hs.1) (by linarith [hs.1])
      exact congrArg (fun a : ℝ => 2 * a) (pair_squares v _ _ hxy)
    _ = _ := by
      rw [integral_const_mul, integral_add ha (delta_integrable S g hg), delta_mean S g hg]
      dsimp only [g, Scalar.mass]
      rw [clip_one hv]
      ring

theorem slope_contraction (S : Scalar) (v w : ℝ) (hv : |v| ≤ 1) (hw : |w| ≤ 1) :
    pathSq (slope S v - slope S w) ≤ matSq (secondPair v - secondPair w) ∧
    matSq (secondPair v - secondPair w) = 2*(v-w)^2 := by
  have hm : matSq (secondPair v - secondPair w) = 2*(v-w)^2 := by
    simp [secondPair, diag_distance]
  refine ⟨?_,hm⟩
  rw [hm]
  let g := fun x => (clip v x - clip w x)^2
  have hg : Continuous g := ((clip_cont v).sub (clip_cont w)).pow 2
  change (∫ s in Vector.unitTime, matSq (slope S v s - slope S w s)) ≤ _
  calc
    _ ≤ ∫ s in Vector.unitTime, 2 * delta S g s := by
      refine integral_mono_of_nonneg ?_ ((delta_integrable S g hg).const_mul 2) ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
        simp only [Pi.zero_apply, slope, indicator_of_mem hs, diag_distance]
        positivity
      · filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
        simp only [slope, indicator_of_mem hs, diag_distance]
        have hxy := S.quantile (show s ∈ Ici 0 from hs.1)
          (show 2*s ∈ Ici 0 from mul_nonneg (by norm_num) hs.1) (by linarith [hs.1])
        exact mul_le_mul_of_nonneg_left
          (pair_distance v w _ _ (S.bounds s hs).1 hxy) (by norm_num : (0:ℝ) ≤ 2)
    _ = _ := by
      rw [integral_const_mul, delta_mean S g hg]
      dsimp only [g]
      rw [clip_one hv,clip_one hw]

theorem slope_intercept (S : Scalar) (v : ℝ) (hv : |v| < 1) (t : ℝ → ℝ)
    (A : Vector.Site 2) (h : Split S v t A) :
    A.ψ (splitPath S t v) - Vector.pair (slope S v) (splitPath S t v) =
      -2*S.P + S.c * matSq (secondPair v) - S.c * pathSq (slope S v) := by
  rw [h.recursion,h.pairing,h.parisi,secondPair,diag_norm,slope_norm S v hv.le]
  linear_combination 4 * S.c * (sq_abs v)

end SpinGlass
