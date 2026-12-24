-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.MomEnergy

/-! Averages, normalized `ℓ¹` and `ℓ²` norms over the sites, and symmetric stochastic kernels. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass

variable (N : Network)

theorem avg_mono {v w : Site N → ℝ} (h : ∀ x, v x ≤ w x) : avg N v ≤ avg N w :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

theorem avg_add (v w : Site N → ℝ) : avg N (fun x => v x + w x) = avg N v + avg N w := by
  unfold avg; rw [Finset.sum_add_distrib, add_div]

theorem avg_sub (v w : Site N → ℝ) : avg N (fun x => v x - w x) = avg N v - avg N w := by
  unfold avg; rw [Finset.sum_sub_distrib, sub_div]

theorem avg_mul (c : ℝ) (v : Site N → ℝ) : avg N (fun x => c * v x) = c * avg N v := by
  unfold avg; rw [← Finset.mul_sum, mul_div_assoc]

theorem avg_const (c : ℝ) : avg N (fun _ => c) = c := by
  have hn : (N.n : ℝ) ≠ 0 := by exact_mod_cast N.positive.ne'
  unfold avg; simp [hn]

theorem avg_nonneg {v : Site N → ℝ} (h : ∀ x, 0 ≤ v x) : 0 ≤ avg N v :=
  div_nonneg (Finset.sum_nonneg fun x _ => h x) (Nat.cast_nonneg _)

theorem abs_avg_le (v : Site N → ℝ) : |avg N v| ≤ avg N fun x => |v x| := by
  unfold avg
  rw [abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

/-- Averages commute with kernels. -/
theorem avg_act {T : Site N → Site N → ℝ} (hT : IsKernel T) (v : Site N → ℝ) :
    avg N (act T v) = avg N v := by
  unfold avg act
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul, Finset.sum_congr rfl fun x _ => hT.symm x y, hT.row, one_mul]

theorem act_symm {T : Site N → Site N → ℝ} (hT : ∀ x y, T x y = T y x) (v w : Site N → ℝ) :
    avg N (fun x => v x * act T w x) = avg N fun x => act T v x * w x := by
  unfold avg act
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [hT x y]; ring

theorem act_sub {n : ℕ} (T : Fin n → Fin n → ℝ) (v w : Fin n → ℝ) (x : Fin n) :
    act T (fun y => v y - w y) x = act T v x - act T w x := by
  unfold act; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun y _ => by ring

theorem act_add {n : ℕ} (T : Fin n → Fin n → ℝ) (v w : Fin n → ℝ) (x : Fin n) :
    act T (fun y => v y + w y) x = act T v x + act T w x := by
  unfold act; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun y _ => by ring

/-- The `ℓ¹` norm does not grow under a kernel. -/
theorem abs_act_avg_le {T : Site N → Site N → ℝ} (hT : IsKernel T) (v : Site N → ℝ) :
    avg N (fun x => |act T v x|) ≤ avg N fun x => |v x| := by
  rw [← avg_act N hT fun x => |v x|]
  refine avg_mono N fun x => ?_
  unfold act
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [abs_mul, abs_of_nonneg (hT.nonneg x y)]

/-- Cauchy--Schwarz for averages. -/
theorem avg_mul_le_sqrt (v w : Site N → ℝ) :
    avg N (fun x => v x * w x) ≤ Real.sqrt (sqNorm N v) * Real.sqrt (sqNorm N w) := by
  have hn : (0 : ℝ) < N.n := by exact_mod_cast N.positive
  unfold sqNorm avg
  rw [Real.sqrt_div' _ hn.le, Real.sqrt_div' _ hn.le, div_mul_div_comm, Real.mul_self_sqrt hn.le]
  refine div_le_div_of_nonneg_right ?_ hn.le
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

theorem sqNorm_nonneg (v : Site N → ℝ) : 0 ≤ sqNorm N v := avg_nonneg N fun x => sq_nonneg _

theorem sqNorm_le_sq {v : Site N → ℝ} {c : ℝ} (h : ∀ x, |v x| ≤ c) : sqNorm N v ≤ c ^ 2 :=
  avg_le N fun x => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h x) 2

theorem avg_abs_le_sqrt (v : Site N → ℝ) : avg N (fun x => |v x|) ≤ Real.sqrt (sqNorm N v) := by
  have h := avg_mul_le_sqrt N (fun x => |v x|) fun _ => 1
  have h1 : sqNorm N (fun _ => (1 : ℝ)) = 1 := by unfold sqNorm; simp [avg_const]
  have h2 : sqNorm N (fun x => |v x|) = sqNorm N v := by unfold sqNorm; simp
  simpa [h1, h2] using h

/-- The triangle inequality in `ℓ²`. -/
theorem sqrt_sqNorm_add (v w : Site N → ℝ) : Real.sqrt (sqNorm N fun x => v x + w x) ≤
    Real.sqrt (sqNorm N v) + Real.sqrt (sqNorm N w) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h : sqNorm N (fun x => v x + w x) =
      sqNorm N v + 2 * avg N (fun x => v x * w x) + sqNorm N w := by
    unfold sqNorm
    rw [← avg_mul, ← avg_add, ← avg_add]
    congr 1; funext x; ring
  have h1 := avg_mul_le_sqrt N v w
  have h2 := Real.sq_sqrt (sqNorm_nonneg N v)
  have h3 := Real.sq_sqrt (sqNorm_nonneg N w)
  rw [h]
  nlinarith

theorem sqNorm_neg (v : Site N → ℝ) : sqNorm N (fun x => -v x) = sqNorm N v := by
  unfold sqNorm; simp

/-- A kernel is a contraction in `ℓ²`. -/
theorem sqNorm_act_le {T : Site N → Site N → ℝ} (hT : IsKernel T) (v : Site N → ℝ) :
    sqNorm N (act T v) ≤ sqNorm N v := by
  unfold sqNorm
  rw [← avg_act N hT fun x => v x ^ 2]
  refine avg_mono N fun x => ?_
  unfold act
  have h1 := (convexOn_pow 2).map_sum_le (t := Finset.univ) (w := T x) (p := fun y => |v y|)
    (fun y _ => hT.nonneg x y) (hT.row x) (fun y _ => abs_nonneg _)
  simp only [smul_eq_mul, sq_abs] at h1
  beta_reduce
  refine le_trans ?_ h1
  rw [← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun y _ => ?_)) 2
  rw [abs_mul, abs_of_nonneg (hT.nonneg x y)]

/-- Forms are close when the kernel makes the difference small. -/
theorem quad_close {T : Site N → Site N → ℝ} (hT : IsKernel T) {z r : Site N → ℝ}
    (hz : ∀ x, |z x| ≤ 1) (hr : ∀ x, |r x| ≤ 1) :
    |quad N T z - quad N T r| ≤ 2 * Real.sqrt (sqNorm N (act T fun x => z x - r x)) := by
  have h : quad N T z - quad N T r = avg N fun x => act T (fun x => z x - r x) x * (z x + r x) := by
    have h1 : avg N (fun x => z x * act T r x) = avg N fun x => act T z x * r x :=
      act_symm N hT.symm z r
    unfold quad
    have h2 : avg N (fun x => act T (fun x => z x - r x) x * (z x + r x)) =
        avg N (fun x => z x * act T z x) + avg N (fun x => act T z x * r x) -
          (avg N (fun x => z x * act T r x) + avg N fun x => r x * act T r x) := by
      rw [← avg_add, ← avg_add, ← avg_sub]
      congr 1; funext x; rw [act_sub]; ring
    rw [h2, h1]; ring
  rw [h]
  refine (abs_avg_le N _).trans ?_
  calc _ ≤ avg N fun x => 2 * |act T (fun x => z x - r x) x| := by
        refine avg_mono N fun x => ?_
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
          (by linarith [hz x, hr x])) (abs_nonneg _)
    _ ≤ _ := by
        rw [avg_mul]
        exact mul_le_mul_of_nonneg_left (avg_abs_le_sqrt N _) zero_le_two

/-- The mean square change along an edge is `2 (R, (I - S) R)`. -/
theorem edgeSq_eq (v : Site N → ℝ) : edgeSq N v =
    2 * avg N fun x => act N.S v x * (act N.S v x - act N.S (act N.S v) x) := by
  have key : ∀ R : Site N → ℝ, avg N (fun x => ∑ y, N.S x y * (R x - R y) ^ 2) =
      2 * avg N fun x => R x * (R x - act N.S R x) := by
    intro R
    have h1 : ∀ x, ∑ y, N.S x y * (R x - R y) ^ 2 =
        R x ^ 2 - 2 * (R x * act N.S R x) + act N.S (fun y => R y ^ 2) x := by
      intro x
      have : ∀ y, N.S x y * (R x - R y) ^ 2 = N.S x y * R x ^ 2 - 2 * R x * (N.S x y * R y) +
          N.S x y * R y ^ 2 := fun y => by ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, N.row, ← Finset.mul_sum]
      unfold act; ring
    simp only [h1]
    rw [avg_add, avg_sub, avg_act N N.isKernel, avg_mul, ← avg_mul N 2, ← avg_mul N 2, ← avg_sub,
      ← avg_add]
    congr 1; funext x; ring
  exact key _

end SpinGlass
