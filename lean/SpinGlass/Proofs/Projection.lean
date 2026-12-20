-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Proofs.Edge
import Mathlib.Tactic.Positivity

/-! The projection comparison without any assumption on the spectrum.
The crossing-edge bounds apply to every interpolation time. -/
@[expose] public section
noncomputable section
open Finset
namespace SpinGlass

def cross (N : Network) (b : Bins N) (x : Site N) :=
  ∑ y, if b y = b x then 0 else N.S x y

def cut (N : Network) (b : Bins N) := avg N (cross N b)

def tilt (N : Network) (b : Bins N) (r : Site N → ℝ) :=
  avg N fun x => r x * (project N b r x - smooth N r x)

def mixResidual (N : Network) (b : Bins N) (r : Site N → ℝ) (t : ℝ) :=
  sq N fun x => r x - ((1-t)*smooth N r x + t*project N b r x)

theorem crossing_bound (N : Network) (b : Bins N) (r : Site N → ℝ)
    (hr : ∀ x, |r x| ≤ 1) (x : Site N) :
    |project N b r x - smooth N (project N b r) x| ≤ 2 * cross N b x := by
  let p := project N b r
  have h : p x - smooth N p x = ∑ y, N.S x y * (p x - p y) := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,N.row,one_mul,smooth]
  change |p x - smooth N p x| ≤ _
  rw [h,cross,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  by_cases he : b y = b x
  · have heq : p y = p x := bin_const N b r he
    simp [he,heq]
  · have hb : |p x - p y| ≤ 2 :=
      (abs_sub _ _).trans ((add_le_add (project_contract N b r hr x)
        (project_contract N b r hr y)).trans (by norm_num))
    rw [abs_mul,abs_of_nonneg (N.nonneg x y),mul_comm (2:ℝ)]
    simp only [ite_eq_right he]
    exact mul_le_mul_of_nonneg_left hb (N.nonneg x y)

/-- The lower spectral endpoint follows by expanding the square of a sum
on a stationary edge. No diagonalization is necessary. -/
theorem negative_mode (N : Network) (w : Site N → ℝ) :
    -avg N (fun x => w x * smooth N w x) ≤ sq N w := by
  have h (x : Site N) : 0 ≤
      w x ^ 2 + 2 * (w x * smooth N w x) + smooth N (fun y => w y ^ 2) x := by
    calc
      0 ≤ ∑ y, N.S x y * (w x + w y)^2 :=
        sum_nonneg fun y _ => mul_nonneg (N.nonneg x y) (sq_nonneg _)
      _ = _ := by
        simp only [add_sq, mul_add, sum_add_distrib, ← sum_mul, N.row, one_mul, smooth]
        have he : ∑ y, N.S x y * (2 * w x * w y) = 2 * (w x * ∑ y, N.S x y * w y) := by
          simp only [mul_sum]
          exact sum_congr rfl fun y _ => by ring
        rw [he]
  have hp := avg_nonneg h
  rw [avg_add,avg_add,avg_mul,avg_smooth] at hp
  unfold sq
  linarith

theorem mode_bound (N : Network) (w : Site N → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    -avg N (fun x => w x * smooth N w x) ≤ sq N (fun x => w x - a * smooth N w x) := by
  rcases le_total 0 (avg N (fun x => w x * smooth N w x)) with h | h
  · exact (neg_nonpos.mpr h).trans (avg_nonneg fun x => sq_nonneg _)
  have hsmall : ∀ x, w x^2 - (2*a) * (w x * smooth N w x) ≤ (w x - a*smooth N w x)^2 :=
    fun x => by nlinarith only [sq_nonneg (a*smooth N w x)]
  have hb := avg_mono hsmall
  rw [avg_sub,avg_mul] at hb
  have hp := negative_mode N w
  unfold sq at hp ⊢
  linarith only [hb,hp,mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*a by positivity) h]

theorem bin_orthogonal (N : Network) (b : Bins N) (r : Site N → ℝ) :
    avg N (fun x => (r x - project N b r x) * project N b r x) = 0 := by
  rw [project_symm N b (fun x => r x - project N b r x) r,project_sub,project_idem]
  simp [avg]

private theorem tilt_expand (N : Network) (b : Bins N) (r : Site N → ℝ) :
    let p := project N b r
    let w := fun x => r x - p x
    tilt N b r = avg N (fun x => (r x + w x) * (p x - smooth N p x)) -
      avg N (fun x => w x * smooth N w x) := by
  intro p w
  have hc : avg N (fun x => w x * p x) = 0 := bin_orthogonal N b r
  calc
    _ = avg N (fun x => (r x + w x) * (p x - smooth N p x) - w x * smooth N w x
        - w x * p x + (w x * smooth N p x - p x * smooth N w x)) := by
      unfold tilt
      congr 1
      funext x
      dsimp only [w,p]
      rw [smooth_sub]
      ring
    _ = _ := by rw [avg_add,avg_sub,avg_sub,avg_sub,hc,smooth_symm N p w]; ring

private theorem tilt_error (N : Network) (b : Bins N) (r : Site N → ℝ)
    (hr : ∀ x, |r x| ≤ 1) :
    let w := fun x => r x - project N b r x
    tilt N b r ≤ 6 * cut N b - avg N (fun x => w x * smooth N w x) := by
  intro w
  rw [tilt_expand]
  change avg N (fun x => (r x + w x) * (project N b r x - smooth N (project N b r) x)) -
    avg N (fun x => w x * smooth N w x) ≤ _
  apply sub_le_sub _ le_rfl
  unfold cut
  rw [← avg_mul]
  apply avg_mono
  intro x
  have hw : |r x + w x| ≤ 3 := by
    refine (abs_add_le _ _).trans ((add_le_add (hr x)
      ((abs_sub _ _).trans (add_le_add (hr x) (project_contract N b r hr x)))).trans ?_)
    norm_num
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  have hf := mul_le_mul hw (crossing_bound N b r hr x) (abs_nonneg _) (by norm_num)
  linarith only [hf]

private theorem mix_error (N : Network) (b : Bins N) (r : Site N → ℝ)
    (hr : ∀ x, |r x| ≤ 1) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let w := fun x => r x - project N b r x
    sq N (fun x => w x - (1-t) * smooth N w x) ≤ mixResidual N b r t + 16 * cut N b := by
  intro w
  let p := project N b r
  have hw (x) : |w x| ≤ 2 := by
    refine (abs_sub _ _).trans ((add_le_add (hr x) (project_contract N b r hr x)).trans ?_)
    norm_num
  have ha : |1-t| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]; linarith [ht.1]
  unfold mixResidual sq cut
  rw [← avg_mul, ← avg_add]
  apply avg_mono
  intro x
  let z := w x - (1-t) * smooth N w x
  let d := (1-t) * (p x - smooth N p x)
  have hz : |z| ≤ 4 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    linarith only [hw x,mul_le_mul ha (smooth_contract N w hw x) (abs_nonneg _) zero_le_one]
  have hd : |d| ≤ 2 * cross N b x := by
    rw [show d = (1-t)*(p x - smooth N p x) from rfl,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans (crossing_bound N b r hr x)
  have heq : r x - ((1-t)*smooth N r x + t*project N b r x) = z + d := by
    dsimp only [z,d,p,w]
    rw [smooth_sub]
    ring
  dsimp only
  rw [heq]
  change z^2 ≤ (z+d)^2 + 16 * cross N b x
  have hprod := mul_le_mul hz hd (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hprod
  nlinarith only [(abs_le.mp hprod).1,sq_nonneg d]

/-- Projection comparison with an explicit, time-uniform cut error. -/
theorem projection_bound (N : Network) (b : Bins N) (r : Site N → ℝ)
    (hr : ∀ x, |r x| ≤ 1) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    tilt N b r ≤ mixResidual N b r t + 22 * cut N b := by
  let w := fun x => r x - project N b r x
  have h := mode_bound N w (sub_nonneg.mpr ht.2)
  have he := mix_error N b r hr t ht
  have hl := tilt_error N b r hr
  dsimp only [w] at h he hl
  linarith only [h,he,hl]

private theorem avg_cauchy (N : Network) (v : Site N → ℝ) :
    avg N (fun x => |v x|) ≤ Real.sqrt (sq N v) := by
  let m := avg N (fun x => |v x|)
  have h (x : Site N) : 2*m*|v x| ≤ v x^2 + m^2 := by
    nlinarith only [sq_nonneg (|v x| - m),sq_abs (v x)]
  have ha := avg_mono h
  rw [avg_mul,avg_add,avg_const] at ha
  change 2*m*m ≤ sq N v + m^2 at ha
  apply Real.le_sqrt_of_sq_le
  change m^2 ≤ _
  linarith

theorem tilt_match (N : Network) (b : Bins N) (z r : Site N → ℝ)
    (hz : ∀ x, |z x| ≤ 1) (hr : ∀ x, |r x| ≤ 1) {ε : ℝ}
    (hproj : project N b (fun x => z x - r x) = 0)
    (hm : matchesProfile N N.S (fun x => z x - r x) ε) :
    tilt N b z ≤ tilt N b r + 2*ε := by
  let v := fun x => z x - r x
  have hproj' : project N b v = 0 := hproj
  have horth : avg N (fun x => (z x + r x) * project N b v x) = 0 := by
    simp [hproj',avg]
  have hd : tilt N b z - tilt N b r =
      avg N (fun x => (z x + r x) * project N b v x) -
      avg N (fun x => (z x + r x) * smooth N v x) := by
    have hcross := project_symm N b z r
    have hcross' := smooth_symm N z r
    calc
      _ = avg N (fun x => (z x + r x) * project N b v x -
          (z x + r x) * smooth N v x + (z x * project N b r x - r x * project N b z x) -
          (z x * smooth N r x - r x * smooth N z x)) := by
        unfold tilt
        rw [← avg_sub]
        congr 1
        funext x
        dsimp only [v]
        rw [project_sub,smooth_sub]
        ring
      _ = _ := by
        rw [avg_sub,avg_add,avg_sub,avg_sub,avg_sub,hcross,hcross']
        ring
  have hpoint (x : Site N) : 0 - (z x + r x) * smooth N v x ≤ 2 * |smooth N v x| := by
    rw [zero_sub]
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right
      ((abs_add_le _ _).trans ((add_le_add (hz x) (hr x)).trans (by norm_num))) (abs_nonneg _)
  have hs := avg_mono hpoint
  rw [avg_sub,avg_const,avg_mul] at hs
  have he : avg N (fun x => |smooth N v x|) ≤ ε := (avg_cauchy N _).trans hm
  linarith only [he,hs,hd,horth]

/-- Apply the comparison to every pair in a matching bin class. -/
theorem tilt_on_class (N : Network) (b u : Bins N) (σ : PairSpin N)
    {r : Site N → ℝ} (hr : r = project N u (productSpin N σ)) {ε : ℝ}
    (hproj : project N b (fun x => productSpin N σ x - r x) = 0)
    (hm : matchesProfile N N.S (fun x => productSpin N σ x - r x) ε)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    tilt N b (productSpin N σ) ≤ mixResidual N b r t + 22 * cut N b + 2*ε := by
  have hz := spin_product_abs N σ
  have hbound : ∀ x, |r x| ≤ 1 := hr.symm ▸ project_contract N u _ hz
  exact (tilt_match N b _ _ hz hbound hproj hm).trans
    (add_le_add_left (projection_bound N b r hbound t ht) _)

end SpinGlass
