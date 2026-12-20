-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Proofs.Gain
public import SpinGlass.Proofs.Grid
import Mathlib.Tactic.LinearCombination
public import SpinGlass.Proofs.Scalar
import Mathlib.Tactic.Positivity

/-! The upper half of the two-spin paths. The same calculation gives
the extra pairing in the supporting intercept and the monotone tail
used in the slope variation. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
namespace SpinGlass

def upper : Set ℝ := Ico (1/2) 1
def directionSign (v : ℝ) : ℝ := if 0 ≤ v then 1 else -1
def tailPath (v e : ℝ) : Vector.Path 2 :=
  upper.indicator (fun _ => e • equalDiag 1 (directionSign v))

def upperMean (S : Scalar) (u : ℝ) :=
  2 * ∫ s in upper, max u (S.a s)

theorem upper_subset : upper ⊆ Vector.unitTime :=
  fun _ hs => ⟨(by norm_num : (0:ℝ) ≤ 1/2).trans hs.1, hs.2⟩

theorem direction_abs (v : ℝ) : directionSign v * v = |v| := by
  unfold directionSign
  split
  · next h => simp [abs_of_nonneg h]
  · next h => simp [abs_of_neg (lt_of_not_ge h)]

theorem upper_integrable (S : Scalar) (u : ℝ) :
    IntegrableOn (fun s => max u (S.a s)) upper volume := by
  have hm : MonotoneOn (fun s => max u (S.a s)) (Icc (0:ℝ) 1) :=
    fun _ hx _ hy h => max_le_max le_rfl (S.quantile hx.1 hy.1 h)
  exact (hm.integrableOn_isCompact isCompact_Icc).mono_set
    (upper_subset.trans Ico_subset_Icc_self)

theorem upper_const (x : ℝ) : (∫ _s in upper, x) = x/2 := by
  rw [setIntegral_const, upper,Real.volume_real_Ico_of_le (by norm_num : (1:ℝ)/2 ≤ 1),smul_eq_mul]
  ring

theorem upper_mono (S : Scalar) : Monotone (upperMean S) := by
  intro x y h
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_on (upper_integrable S x)
    (upper_integrable S y) measurableSet_Ico (fun _ _ => max_le_max h le_rfl)) (by norm_num)

theorem upper_range (S : Scalar) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    0 ≤ upperMean S u ∧ upperMean S u ≤ 1 := by
  have hi := upper_integrable S u
  have hl : (∫ _s in upper, (0:ℝ)) ≤ ∫ s in upper, max u (S.a s) :=
    setIntegral_mono_on (integrableOn_const (by simp [upper])) hi measurableSet_Ico
      (fun _ _ => le_max_of_le_left hu.1)
  have hh : (∫ s in upper, max u (S.a s)) ≤ ∫ _s in upper, (1:ℝ) :=
    setIntegral_mono_on hi (integrableOn_const (by simp [upper])) measurableSet_Ico
      (fun s hs => max_le hu.2 ((S.bounds s (upper_subset hs)).2.trans S.interior.2.le))
  rw [upper_const] at hl hh
  unfold upperMean
  constructor <;> linarith

theorem upper_value (S : Scalar) {u : ℝ} (hu : S.Q ≤ u) : upperMean S u = u := by
  have h : (∫ s in upper, max u (S.a s)) = ∫ _s in upper, u :=
    setIntegral_congr_fun measurableSet_Ico
      (fun s hs => max_eq_left ((S.bounds s (upper_subset hs)).2.trans hu))
  rw [upperMean,h,upper_const]
  ring

theorem slope_upper (S : Scalar) (v : ℝ) (hv : |v| ≤ 1) {s : ℝ} (hs : s ∈ upper) :
    slope S v s = equalDiag (max |v| (S.a s)) v := by
  have hg := S.extension (2*s) (by linarith [hs.1])
  have ha := S.bounds s (upper_subset hs)
  rw [slope,indicator_of_mem (upper_subset hs),diagonalEntry,offEntry,hg,
    min_eq_right (max_le hv (ha.2.trans S.interior.2.le)),min_eq_left hv]
  have he : (if 0 ≤ v then (1:ℝ) else -1) * |v| = v := by
    split
    · next h => simp [abs_of_nonneg h]
    · next h => simp [abs_of_neg (lt_of_not_ge h)]
  rw [he]

theorem tail_dot (S : Scalar) (w v e : ℝ) (hw : |w| ≤ 1) (s : ℝ) :
    Vector.dotM (slope S w s) (tailPath v e s) =
      upper.indicator (fun t => (2*e) * (max |w| (S.a t) + directionSign v * w)) s := by
  by_cases hs : s ∈ upper
  · rw [slope_upper S w hw hs,tailPath,indicator_of_mem hs,indicator_of_mem hs]
    simp [Vector.dotM,equalDiag,Fin.sum_univ_two]
    ring
  · rw [tailPath,indicator_of_notMem hs,indicator_of_notMem hs]
    simp [Vector.dotM]

theorem tail_pair (S : Scalar) (w v e : ℝ) (hw : |w| ≤ 1) :
    Vector.pair (slope S w) (tailPath v e) =
      e * (upperMean S |w| + directionSign v * w) := by
  unfold Vector.pair
  simp_rw [tail_dot S w v e hw]
  rw [setIntegral_indicator (show MeasurableSet upper from measurableSet_Ico),inter_eq_right.mpr upper_subset,
    integral_const_mul,integral_add (upper_integrable S |w|)
      (integrableOn_const (by simp [upper])),upper_const,upperMean]
  ring

theorem tail_integrable (S : Scalar) (w v e : ℝ) (hw : |w| ≤ 1) :
    IntegrableOn (fun s => Vector.dotM (slope S w s) (tailPath v e s)) Vector.unitTime volume := by
  simp_rw [tail_dot S w v e hw]
  rw [integrableOn_indicator_iff (show MeasurableSet upper from measurableSet_Ico).nullMeasurableSet,inter_eq_left.mpr upper_subset]
  exact ((upper_integrable S |w|).add (integrableOn_const (by simp [upper]))).const_mul _


theorem split_pairing (S : Scalar) (v : ℝ) (hv : |v| ≤ 1) (t : ℝ → ℝ)
    (ht : |v| ≤ S.Q → t |v| = |v|) (hp : Vector.Q2 (slope S v)) :
    Vector.pair (slope S v) (splitPath S t v) =
      2*S.c*pathSq (slope S v) + 4*S.c * |v| * (t |v| - |v|) := by
  let e := t |v| - |v|
  have point (s : ℝ) (hs : s ∈ Vector.unitTime) : splitPath S t v s =
      (2*S.c) • (slope S v s + tailPath v e s) := by
    rw [splitPath,indicator_of_mem hs,tailPath]
    by_cases h : 1/2 ≤ s
    · rw [ite_eq_left h, indicator_of_mem (show s ∈ upper from ⟨h,hs.2⟩)]
      rfl
    · rw [ite_eq_right h, indicator_of_notMem (show s ∉ upper from fun hu => h hu.1)]
  have integral : Vector.pair (slope S v) (splitPath S t v) =
      2*S.c*(pathSq (slope S v) + Vector.pair (slope S v) (tailPath v e)) := by
    unfold pathSq Vector.pair
    rw [← integral_add hp.2 (tail_integrable S v v e hv), ← integral_const_mul]
    apply setIntegral_congr_fun (show MeasurableSet Vector.unitTime from measurableSet_Ico)
    intro s hs
    dsimp only
    rw [point s hs]
    simp only [Vector.dotM,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,← Finset.sum_add_distrib,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [integral,tail_pair S v v e hv,direction_abs]
  rcases le_total |v| S.Q with h | h
  · dsimp only [e]
    rw [ht h]
    ring
  · rw [upper_value S h]
    dsimp only [e]
    ring

/-- The intercept needs no separate pairing input if the inverse is the
identity on the support. -/
theorem intercept_from_recursion (S : Scalar) (v : ℝ) (hv : |v| < 1) (t : ℝ → ℝ)
    (ht : |v| ≤ S.Q → t |v| = |v|) (A : Vector.Site 2)
    (ha : Vector.SiteAnalysis A) (hy : Vector.Q2 (splitPath S t v))
    (hm : A.p (splitPath S t v) = slope S v)
    (hp : S.P = S.Φ - S.c * (1 - S.mass))
    (hr : A.ψ (splitPath S t v) = -2*S.Φ + 4*S.c*(1 + t |v| * |v|)) :
    A.ψ (splitPath S t v) - Vector.pair (slope S v) (splitPath S t v) =
      -2*S.P + S.c * matSq (secondPair v) - S.c * pathSq (slope S v) := by
  have hq := (Vector.Proofs.path_slope A ha).1 _ hy
  rw [hm] at hq
  rw [hr,split_pairing S v hv.le t ht hq.1.1,hp,secondPair,diag_norm,slope_norm S v hv.le]
  linear_combination 4 * S.c * (sq_abs v)

def excess (t : ℝ → ℝ) (θ v : ℝ) := t (min |v| θ) - min |v| θ

private theorem signed_mono {a : ℝ → ℝ}
    (ha : MonotoneOn a (Ici 0)) (hn : ∀ u ≥ 0, 0 ≤ a u) :
    Monotone (fun v => directionSign v * a |v|) := by
  intro v w hvw
  dsimp only [directionSign]
  by_cases h : 0 ≤ v
  · have hw := h.trans hvw
    simp only [ite_eq_left h,ite_eq_left hw,abs_of_nonneg h,abs_of_nonneg hw,one_mul]
    exact ha h hw hvw
  by_cases hw : 0 ≤ w
  · simp only [ite_eq_right h,ite_eq_left hw,one_mul,neg_one_mul]
    exact (neg_nonpos.mpr (hn _ (abs_nonneg _))).trans (hn _ (abs_nonneg _))
  · simp only [ite_eq_right h,ite_eq_right hw,abs_of_neg (not_le.mp h),abs_of_neg (not_le.mp hw),
      neg_one_mul,neg_le_neg_iff]
    exact ha (neg_nonneg.mpr (not_le.mp hw).le) (neg_nonneg.mpr (not_le.mp h).le) (neg_le_neg hvw)

private theorem ordered_product {a b c d : ℝ}
    (h : a ≤ b ∧ c ≤ d ∨ b ≤ a ∧ d ≤ c) : 0 ≤ (a-b)*(c-d) := by
  rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h1) (sub_nonpos.mpr h2)
  · exact mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)

/-- The monotonicity needed for the network sum follows from the scalar
inverse excess and the explicit tails on the upper half of the paths. -/
theorem tails_ordered (S : Scalar) (t : ℝ → ℝ) {θ : ℝ} (hθ : θ ∈ Ico (0:ℝ) 1)
    (ht : MonotoneOn (fun u => t u - u) (Ico 0 1)) (hn : ∀ u ∈ Ico (0:ℝ) 1, 0 ≤ t u - u)
    (v w : ℝ) (hv : |v| ≤ 1) (hw : |w| ≤ 1) :
    let b := fun v => tailPath v (excess t θ v)
    0 ≤ Vector.pair (slope S v) (b v) - Vector.pair (slope S w) (b v) -
      (Vector.pair (slope S v) (b w) - Vector.pair (slope S w) (b w)) := by
  let a := fun u => t (min u θ) - min u θ
  have hmin (u) (hu : 0 ≤ u) : min u θ ∈ Ico (0:ℝ) 1 :=
    ⟨le_min hu hθ.1,(min_le_right _ _).trans_lt hθ.2⟩
  have ha : MonotoneOn a (Ici 0) :=
    fun x hx y hy hxy => ht (hmin x hx) (hmin y hy) (min_le_min_right θ hxy)
  have hs := signed_mono ha (fun u hu => hn _ (hmin u hu))
  have h1 : 0 ≤ (upperMean S |v| - upperMean S |w|) * (a |v| - a |w|) := by
    apply ordered_product
    rcases le_total |v| |w| with h | h
    · exact .inl ⟨upper_mono S h,ha (abs_nonneg v) (abs_nonneg w) h⟩
    · exact .inr ⟨upper_mono S h,ha (abs_nonneg w) (abs_nonneg v) h⟩
  have h2 : 0 ≤ (v-w) * (directionSign v * a |v| - directionSign w * a |w|) := by
    apply ordered_product
    rcases le_total v w with h | h
    · exact .inl ⟨h,hs h⟩
    · exact .inr ⟨h,hs h⟩
  dsimp only
  rw [tail_pair S v _ _ hv,tail_pair S w _ _ hw,tail_pair S v _ _ hv,tail_pair S w _ _ hw]
  dsimp only [excess,a] at h1 h2 ⊢
  linarith only [h1,h2]

end SpinGlass
