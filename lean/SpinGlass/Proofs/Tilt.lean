-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Proofs.Projection
public import SpinGlass.Proofs.Concentration
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Interpolation to independent bins. The tilted two-replica pressure
on one class is controlled uniformly up to both endpoints. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Finset

namespace SpinGlass

def binEntry (N : Network) (b : Bins N) (x y : Site N) :=
  if b y = b x then (binSize N b x)⁻¹ else 0

theorem bin_row (N : Network) (b : Bins N) (x : Site N) : ∑ y, binEntry N b x y = 1 := by
  unfold binEntry
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_inv_cancel₀ (binSize_pos N b x).ne'

theorem bin_symm (N : Network) (b : Bins N) (x y : Site N) :
    binEntry N b x y = binEntry N b y x := by
  by_cases h : b x = b y
  · simp [binEntry,binSize,h]
  · simp [binEntry,h,Ne.symm h]

def interpolation (N : Network) (b : Bins N) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : Network where
  n := N.n
  positive := N.positive
  S := fun x y => (1-t)*N.S x y + t*binEntry N b x y
  nonneg := by
    intro x y
    have hb : 0 ≤ binEntry N b x y := by
      unfold binEntry
      split
      · exact (inv_pos.mpr (binSize_pos N b x)).le
      · exact le_rfl
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (N.nonneg x y)) (mul_nonneg ht.1 hb)
  symm := fun x y => by rw [N.symm x y,bin_symm N b x y]
  row := fun x => by rw [sum_add_distrib,← mul_sum,← mul_sum,N.row,bin_row]; ring

theorem mix_eq (N : Network) (b : Bins N) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (r : Site N → ℝ) : residual (interpolation N b t ht) r = mixResidual N b r t := by
  have he (x : Site N) : smooth (interpolation N b t ht) r x =
      (1-t)*smooth N r x + t*project N b r x := by
    have hp : project N b r x = ∑ y, binEntry N b x y * r y := by
      unfold project binEntry binSize
      simp only [sum_div]
      apply sum_congr rfl
      intro y _
      split <;> simp [div_eq_inv_mul]
    rw [hp]
    change (∑ y : Site N, ((1-t)*N.S x y + t*binEntry N b x y) * r y) = _
    simp only [smooth, add_mul, mul_assoc, sum_add_distrib, mul_sum]
  change sq N (fun x => r x - smooth (interpolation N b t ht) r x) = _
  have eq : (fun x : Site N => r x - smooth (interpolation N b t ht) r x) =
      (fun x => r x - ((1-t)*smooth N r x + t*project N b r x)) :=
    funext fun x => congrArg (r x - ·) (he x)
  exact congrArg (sq N) eq

def tiltedZ (β : ℝ) (N : Network) (V : PairSpin N → ℝ) (A : Finset (PairSpin N)) (g : Noise N) :=
  ∑ σ ∈ A, Real.exp (energy β N g σ.1 + energy β N g σ.2 + N.n * V σ)

def tiltedLog (β : ℝ) (N : Network) (V : PairSpin N → ℝ) (A : Finset (PairSpin N)) (g : Noise N) :=
  Real.log (tiltedZ β N V A g)

def tiltedPressure (β : ℝ) (N : Network) (V : PairSpin N → ℝ) (A : Finset (PairSpin N)) :=
  (∫ g, tiltedLog β N V A g ∂noiseLaw N) / N.n

variable {β : ℝ} {N : Network} {A : Finset (PairSpin N)}

theorem tilted_pos (β : ℝ) (V : PairSpin N → ℝ) (hn : A.Nonempty) (g : Noise N) :
    0 < tiltedZ β N V A g := sum_pos (fun _ _ => Real.exp_pos _) hn

theorem tilted_diff (hβ : 0 ≤ β) (V : PairSpin N → ℝ) (hn : A.Nonempty) (x y : Noise N) :
    tiltedLog β N V A x - tiltedLog β N V A y ≤ (2 * (β * Real.sqrt N.n)) * noiseDist N x y := by
  let K := 2 * (β * Real.sqrt N.n) * noiseDist N x y
  have hu : tiltedZ β N V A x ≤ Real.exp K * tiltedZ β N V A y := by
    unfold tiltedZ
    rw [mul_sum]
    refine sum_le_sum fun σ _ => ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    have h1 := (abs_le.mp (energy_lip hβ N σ.1 x y)).2
    have h2 := (abs_le.mp (energy_lip hβ N σ.2 x y)).2
    unfold K
    linarith only [h1,h2]
  have h := Real.log_le_log (tilted_pos β V hn x) hu
  rw [Real.log_mul (Real.exp_pos _).ne' (tilted_pos β V hn y).ne',Real.log_exp] at h
  exact sub_le_iff_le_add.mpr h

theorem tilted_lip (hβ : 0 ≤ β) (V : PairSpin N → ℝ) (hn : A.Nonempty) :
    EuclideanLip N (tiltedLog β N V A) (2 * (β * Real.sqrt N.n)) := by
  intro x y
  have hy := tilted_diff hβ V hn y x
  have hd : noiseDist N y x = noiseDist N x y := by
    unfold noiseDist
    congr 1
    exact sum_congr rfl fun i _ => by ring
  rw [hd] at hy
  exact abs_le.mpr ⟨by linarith only [hy],tilted_diff hβ V hn x y⟩

theorem tilt_bound (hβ : 0 ≤ β) (hG : GaussianMgf N) (hn : A.Nonempty)
    (V : PairSpin N → ℝ) {b : ℝ} (hv : ∀ σ ∈ A, V σ ≤ b) :
    tiltedPressure β N V A ≤ pressure β N A + b := by
  have h (x : Noise N) : tiltedLog β N V A x ≤ logZ β N A x + N.n*b := by
    have hs : tiltedZ β N V A x ≤ pairZ β N A x * Real.exp (N.n*b) := by
      unfold tiltedZ pairZ
      rw [sum_mul]
      refine sum_le_sum fun σ hσ => ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (add_le_add_right
        (mul_le_mul_of_nonneg_left (hv σ hσ) (Nat.cast_nonneg _)) _)
    have hl := Real.log_le_log (tilted_pos β V hn x) hs
    rw [Real.log_mul (pairZ_positive β hn x).ne' (Real.exp_pos _).ne',Real.log_exp] at hl
    exact hl
  let _ := noise_probability N
  have hi := (hG _ _ (by positivity) (tilted_lip hβ V hn)).1
  have hz := (hG _ _ (by positivity) (logZ_lip hβ hn)).1
  have hle := integral_mono hi (hz.add (integrable_const (N.n*b))) h
  simp only [Pi.add_apply] at hle
  rw [integral_add hz (integrable_const _), integral_const,probReal_univ,one_smul] at hle
  have hn' : (N.n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.positive.ne'
  unfold tiltedPressure
  refine (div_le_div_of_nonneg_right hle (Nat.cast_nonneg _)).trans_eq ?_
  rw [add_div,mul_div_cancel_left₀ _ hn']
  rfl

def charge (N : Network) (b : Bins N) (a : ℝ) (σ : PairSpin N) :=
  a * tilt N b (productSpin N σ)

theorem tilted_class (hβ : 0 ≤ β) (b u : Bins N) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hg : GaussianMgf (interpolation N b t ht)) {r : Site N → ℝ} {ε a P : ℝ}
    (ha : 0 < a) (hn : A.Nonempty)
    (hm : ∀ σ ∈ A, r = project N u (productSpin N σ) ∧
      project N b (fun x => productSpin N σ x - r x) = 0 ∧
      matchesProfile N N.S (fun x => productSpin N σ x - r x) ε)
    (hp : PairBound a (interpolation N b t ht) r
      (pressure β (interpolation N b t ht) A) P ε) :
    tiltedPressure β (interpolation N b t ht) (charge N b a) A ≤
      2*P + ε + a*(22*cut N b + 2*ε) := by
  have hch (σ) (hσ : σ ∈ A) : charge N b a σ ≤
      a*(mixResidual N b r t + 22*cut N b + 2*ε) := by
    obtain ⟨hr,hp,hm'⟩ := hm σ hσ
    exact mul_le_mul_of_nonneg_left (tilt_on_class N b u σ hr hp hm' t ht) ha.le
  have htilt := tilt_bound (N := interpolation N b t ht) hβ hg (A := A) hn (charge N b a) hch
  unfold PairBound at hp
  rw [mix_eq] at hp
  linarith only [hp,htilt]

end SpinGlass
