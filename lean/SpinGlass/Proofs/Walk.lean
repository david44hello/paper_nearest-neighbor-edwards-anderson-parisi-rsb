-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Proofs.Replicas
import Mathlib.Tactic.Positivity

/-! Uniform roots and bounded walks. The endpoint coupling is arbitrary
as long as its marginals obey the finite-time domination bound. -/
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace SpinGlass

variable {N : Network} {s k : ℕ}

def jumpCost (N : Network) (u : Site N → ℝ) (t : ℕ) :=
  avg N fun x => ∑ y, step N t x y * (u y - u x)^2

def jumpFactor : ℕ → ℝ
  | 0 => 0
  | t+1 => 2 * jumpFactor t + 2

def walkFactor (D : ℕ) := ∑ t ∈ range (D+1), jumpFactor t

theorem walkFactor_nonneg (D : ℕ) : 0 ≤ walkFactor D := by
  have h (t) : 0 ≤ jumpFactor t := by
    induction t with
    | zero => exact le_rfl
    | succ t ih => rw [jumpFactor]; positivity
  exact sum_nonneg fun i _ => h i

theorem step_nonneg (N : Network) (t : ℕ) (x y : Site N) : 0 ≤ step N t x y := by
  induction t generalizing y with
  | zero => simp [step]; split <;> norm_num
  | succ t ih =>
    rw [step]
    exact sum_nonneg fun z _ => mul_nonneg (ih z) (N.nonneg z y)

theorem stationary (N : Network) (t : ℕ) (u : Site N → ℝ) :
    avg N (fun x => ∑ y, step N t x y * u y) = avg N u := by
  induction t generalizing u with
  | zero => simp [step,ite_mul]
  | succ t ih =>
    have h (x : Site N) : (∑ y, step N (t+1) x y * u y) =
        ∑ z, step N t x z * smooth N u z := by
      simp only [step,sum_mul,smooth,mul_sum,mul_assoc]
      rw [sum_comm]
    simp_rw [h]
    rw [ih,avg_smooth]

theorem jump_bound (N : Network) (u : Site N → ℝ) (t : ℕ) :
    jumpCost N u t ≤ jumpFactor t * edge N u := by
  induction t with
  | zero => simp [jumpCost,step,jumpFactor,ite_mul,avg]
  | succ t ih =>
    let D := fun z => ∑ y, N.S z y * (u z - u y)^2
    have one (x z : Site N) :
        (∑ y, N.S z y * (u y - u x)^2) ≤ 2*(u z - u x)^2 + 2*D z := by
      calc
        _ ≤ ∑ y, N.S z y * (2*(u z - u x)^2 + 2*(u z - u y)^2) := by
          refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (N.nonneg z y)
          nlinarith only [sq_nonneg (u x + u y - 2*u z)]
        _ = _ := by
          simp only [D, mul_add,sum_add_distrib,← sum_mul,N.row,one_mul]
          congr 1
          rw [mul_sum]
          exact sum_congr rfl fun y _ => by ring
    have ht (x : Site N) : (∑ y, step N (t+1) x y * (u y - u x)^2) ≤
        2 * (∑ z, step N t x z * (u z - u x)^2) + 2 * (∑ z, step N t x z * D z) := by
      simp only [step,sum_mul,mul_assoc]
      rw [sum_comm]
      simp only [mul_sum,← sum_add_distrib]
      refine sum_le_sum fun z _ => ?_
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (one x z) (step_nonneg N t x z)).trans_eq (by ring)
    have h := avg_mono ht
    rw [avg_add,avg_mul,avg_mul,stationary] at h
    rw [jumpFactor]
    change jumpCost N u (t+1) ≤ 2 * jumpCost N u t + 2 * edge N u at h
    linarith

def coupled (N : Network) (p : Site N → Selection N s)
    (f : Site N → (Fin s → Site N) → ℝ) :=
  avg N fun x => ∑ y, p x y * f x y

theorem avg_sum {ι : Type} (N : Network) (t : Finset ι) (f : Site N → ι → ℝ) :
    avg N (fun x => ∑ i ∈ t, f x i) = ∑ i ∈ t, avg N (fun x => f x i) := by
  unfold avg
  rw [sum_comm, sum_div]

theorem walk_coordinate (N : Network) (p : Site N → Selection N s) (D : ℕ)
    (i : Fin s) (hp : ∀ x z, (∑ y, if y i = z then p x y else 0) ≤
      ∑ t ∈ range (D+1), step N t x z) (u : Site N → ℝ) :
    coupled N p (fun x y => (u (y i) - u x)^2) ≤ walkFactor D * edge N u := by
  have h (x : Site N) : (∑ y, p x y * (u (y i) - u x)^2) ≤
      ∑ t ∈ range (D+1), ∑ z, step N t x z * (u z - u x)^2 := by
    calc
      _ = ∑ z, (∑ y, if y i = z then p x y else 0) * (u z - u x)^2 := by
        simp only [sum_mul,ite_mul,zero_mul]
        rw [sum_comm]
        simp
      _ ≤ ∑ z, (∑ t ∈ range (D+1), step N t x z) * (u z - u x)^2 :=
        sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hp x z) (sq_nonneg _)
      _ = _ := by simp only [sum_mul]; rw [sum_comm]
  have h' := avg_mono h
  rw [avg_sum N (range (D+1))] at h'
  unfold walkFactor
  rw [sum_mul]
  exact h'.trans (sum_le_sum fun t _ => jump_bound N u t)


abbrev Sites (N : Network) (s : ℕ) := Fin s → Site N
abbrev Obs (N : Network) (k s : ℕ) := Replicas N k → Site N → Sites N s → ℝ

def observe (β : ℝ) (N : Network) (p : Site N → Selection N s) (f : Obs N k s) :=
  sample β N (fun σ => coupled N p (f σ))

variable {p : Site N → Selection N s} {β : ℝ}

theorem obs_sum {ι : Type} (β : ℝ) (N : Network) (p : Site N → Selection N s)
    (t : Finset ι) (f : ι → Obs N k s) :
    observe β N p (fun σ x y => ∑ i ∈ t, f i σ x y) =
    ∑ i ∈ t, observe β N p (f i) := by
  have hc (σ : Replicas N k) : coupled N p (fun x y => ∑ i ∈ t, f i σ x y) =
      ∑ i ∈ t, coupled N p (f i σ) := by
    unfold coupled
    have hr (x : Site N) : (∑ y, p x y * ∑ i ∈ t, f i σ x y) =
        ∑ i ∈ t, ∑ y, p x y * f i σ x y := by simp only [mul_sum]; rw [sum_comm]
    simp_rw [hr]
    rw [avg_sum]
  unfold observe sample
  simp_rw [hc, mul_sum]
  rw [sum_comm]

theorem obs_sub (β : ℝ) (N : Network) (p : Site N → Selection N s) (f g : Obs N k s) :
    observe β N p (fun σ x y => f σ x y - g σ x y) =
    observe β N p f - observe β N p g := by
  simp only [observe,sample,coupled,mul_sub,sum_sub_distrib,avg_sub]

theorem obs_affine (β : ℝ) (N : Network) (p : Site N → Selection N s)
    (hp : ∀ x, ∑ y, p x y = 1) (c d : ℝ) (f : Obs N k s) :
    observe β N p (fun σ x y => c + d * f σ x y) = c + d * observe β N p f := by
  have h (σ : Replicas N k) (x : Site N) :
      ∑ y, p x y * (c + d * f σ x y) = c + d * ∑ y, p x y * f σ x y := by
    simp only [mul_add,sum_add_distrib,← sum_mul,hp,one_mul]
    congr 1
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  unfold observe sample coupled
  simp_rw [h,avg_add,avg_const,avg_mul,mul_add,sum_add_distrib]
  rw [← sum_mul,rep_sum,one_mul]
  congr 1
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem obs_mono (hp : ∀ x y, 0 ≤ p x y) {f g : Obs N k s}
    (h : ∀ σ x y, f σ x y ≤ g σ x y) :
    observe β N p f ≤ observe β N p g :=
  sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left
    (avg_mono fun x => sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h σ x y) (hp x y))
    (rep_nonneg _ _)

theorem obs_test (β : ℝ) (N : Network) (p : Site N → Selection N s)
    (hp : ∀ x, ∑ y, p x y = 1) (w : Selection N s)
    (hw : ∀ y, w y = avg N (fun x => p x y)) (F : (Fin s → Block k) → ℝ) :
    observe β N p (fun σ _ y => F (fun i => localBlock N (y i) σ)) = jointTest β N w F ∧
    observe β N p (fun σ x _ => F (fun _ => localBlock N x σ)) =
      rootTest β N (diagonal F) := by
  let v := fun (σ : Replicas N k) (y : Sites N s) => F (fun i => localBlock N (y i) σ)
  have h (σ : Replicas N k) :
      coupled N p (fun _ y => v σ y) = ∑ y, w y * v σ y := by
    unfold coupled
    rw [avg_sum]
    apply sum_congr rfl
    intro y _
    rw [hw]
    unfold avg
    rw [← sum_mul]
    ring
  constructor
  · have hF (y : Sites N s) := sample_eq β (fun σ => v σ y)
    change sample β N (fun σ => coupled N p (fun _ y => v σ y)) = _
    simp_rw [h]
    unfold jointTest
    change _ = ∑ y, w y * ∫ g, ∑ σ : Replicas N k, (∏ i, gibbs β N g (σ i)) * v σ y ∂noiseLaw N
    simp_rw [← hF,sample,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    exact sum_congr rfl fun _ _ => by ring
  · have hn (x : Site N) : oneTest β N x (diagonal F) =
        sample β N (fun σ => F (fun _ => localBlock N x σ)) := (sample_eq _ _).symm
    unfold rootTest
    simp_rw [hn]
    unfold observe sample coupled
    simp only [← sum_mul,hp,one_mul]
    rw [avg_sum]
    exact sum_congr rfl fun _ _ => (avg_mul N _ _).symm

theorem obs_entry (β : ℝ) (N : Network) (p : Site N → Selection N s) (D : ℕ)
    (hp : ∀ (i : Fin s) x z, (∑ y, if y i = z then p x y else 0) ≤
      ∑ t ∈ range (D+1), step N t x z) (i : Fin s) (a d : Fin k) :
    observe β N p (fun σ x y =>
      (localBlock N (y i) σ a d - localBlock N x σ a d)^2) ≤
      walkFactor D * edgeError β N := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (block_edge β N a d) (walkFactor_nonneg D))
  unfold observe sample
  rw [mul_sum]
  apply sum_le_sum
  intro σ _
  rw [mul_left_comm (walkFactor D)]
  exact mul_le_mul_of_nonneg_left
    (walk_coordinate N p D i (hp i) (fun x => localBlock N x σ a d)) (rep_nonneg _ _)

end SpinGlass
