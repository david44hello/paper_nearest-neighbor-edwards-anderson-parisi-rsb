-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Proofs.Pressure
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniform averages, symmetric kernels and orthogonal bin projections. -/
@[expose] public section
noncomputable section
open Finset
namespace SpinGlass

variable {N : Network}

theorem avg_add (N : Network) (u v : Site N → ℝ) :
    avg N (fun x => u x + v x) = avg N u + avg N v := by
  simp only [avg, sum_add_distrib, add_div]

theorem avg_sub (N : Network) (u v : Site N → ℝ) :
    avg N (fun x => u x - v x) = avg N u - avg N v := by
  simp only [avg, sum_sub_distrib, sub_div]

theorem avg_mul (N : Network) (a : ℝ) (u : Site N → ℝ) :
    avg N (fun x => a * u x) = a * avg N u := by
  simp only [avg, ← mul_sum, mul_div_assoc]

theorem avg_const (N : Network) (a : ℝ) : avg N (fun _ => a) = a := by
  have hn : (N.n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.positive.ne'
  simp [avg, Site, mul_comm, hn]

theorem avg_mono {u v : Site N → ℝ} (h : ∀ x, u x ≤ v x) : avg N u ≤ avg N v :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

theorem avg_nonneg {u : Site N → ℝ} (h : ∀ x, 0 ≤ u x) : 0 ≤ avg N u :=
  div_nonneg (sum_nonneg fun x _ => h x) (Nat.cast_nonneg _)

theorem avg_le {u : Site N → ℝ} {a : ℝ} (h : ∀ x, u x ≤ a) : avg N u ≤ a :=
  (avg_mono (v := fun _ => a) h).trans_eq (avg_const N a)

theorem smooth_add (N : Network) (u v : Site N → ℝ) (x : Site N) :
    smooth N (fun y => u y + v y) x = smooth N u x + smooth N v x := by
  simp only [smooth, mul_add, sum_add_distrib]

theorem smooth_sub (N : Network) (u v : Site N → ℝ) (x : Site N) :
    smooth N (fun y => u y - v y) x = smooth N u x - smooth N v x := by
  simp only [smooth, mul_sub, sum_sub_distrib]

theorem smooth_contract (N : Network) (u : Site N → ℝ) {b : ℝ}
    (h : ∀ x, |u x| ≤ b) (x : Site N) : |smooth N u x| ≤ b := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ y, N.S x y * b := by
      refine sum_le_sum fun y _ => ?_
      rw [abs_mul, abs_of_nonneg (N.nonneg x y)]
      exact mul_le_mul_of_nonneg_left (h y) (N.nonneg x y)
    _ = b := by rw [← sum_mul, N.row, one_mul]

theorem smooth_symm (N : Network) (u v : Site N → ℝ) :
    avg N (fun x => u x * smooth N v x) = avg N (fun x => v x * smooth N u x) := by
  simp only [avg, smooth, Finset.mul_sum]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [N.symm y x]
  ring

theorem avg_smooth (N : Network) (u : Site N → ℝ) : avg N (smooth N u) = avg N u := by
  have h := smooth_symm N (fun _ => 1) u
  have hone : ∀ x, smooth N (fun _ => 1) x = 1 := by simp [smooth, N.row]
  simpa only [hone, one_mul, mul_one] using h

def binSize (N : Network) (b : Bins N) (x : Site N) : ℝ :=
  ((Finset.univ.filter (fun y => b y = b x)).card : ℝ)

theorem binSize_pos (N : Network) (b : Bins N) (x : Site N) : 0 < binSize N b x := by
  unfold binSize
  exact_mod_cast (Finset.card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ x,rfl⟩⟩ :
    0 < (Finset.univ.filter (fun y => b y = b x)).card)

theorem bin_const (N : Network) (b : Bins N) (u : Site N → ℝ)
    {x y : Site N} (he : b x = b y) : project N b u x = project N b u y := by
  simp only [project, he]

theorem project_contract (N : Network) (b : Bins N) (u : Site N → ℝ)
    (hu : ∀ x, |u x| ≤ 1) (x : Site N) : |project N b u x| ≤ 1 := by
  have hx := binSize_pos N b x
  change |(∑ y, if b y = b x then u y else 0) / binSize N b x| ≤ 1
  rw [abs_div, abs_of_pos hx, div_le_iff₀ hx, one_mul, ← Finset.sum_filter]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _y ∈ univ.filter (fun y => b y = b x), (1:ℝ) := sum_le_sum fun i _ => hu i
    _ = _ := by simp [binSize]

theorem project_symm (N : Network) (b : Bins N) (u v : Site N → ℝ) :
    avg N (fun x => u x * project N b v x) = avg N (fun x => v x * project N b u x) := by
  unfold avg
  congr 1
  simp only [project, sum_div, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  by_cases h : b x = b y
  · simp only [h, ite_true]
    ring
  · simp [h, Ne.symm h]

theorem project_idem (N : Network) (b : Bins N) (u : Site N → ℝ) :
    project N b (project N b u) = project N b u := by
  funext x
  have hx := binSize_pos N b x
  change (∑ y, if b y = b x then project N b u y else 0) / binSize N b x = _
  rw [div_eq_iff hx.ne', ← Finset.sum_filter]
  calc
    _ = ∑ _y ∈ univ.filter (fun y => b y = b x), project N b u x := by
      exact sum_congr rfl fun y hy => bin_const N b u (mem_filter.mp hy).2
    _ = _ := by simp [binSize,mul_comm]

theorem project_sub (N : Network) (b : Bins N) (u v : Site N → ℝ) :
    project N b (fun y => u y - v y) = (fun x => project N b u x - project N b v x) := by
  funext x
  simp only [project, ← sub_div, ← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun i _ => by split <;> simp

theorem spin_product_abs (N : Network) (σ : PairSpin N) (x : Site N) :
    |productSpin N σ x| ≤ 1 := by
  simp only [productSpin,signVal]
  split <;> split <;> norm_num

end SpinGlass
