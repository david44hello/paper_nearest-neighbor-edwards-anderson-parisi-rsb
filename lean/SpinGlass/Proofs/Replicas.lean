-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Proofs.Gibbs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! Products of replicas with common disorder. -/
@[expose] public section
noncomputable section
open MeasureTheory Finset Filter Topology
namespace SpinGlass

variable {N : Network} {k : ℕ}

abbrev Replicas (N : Network) (k : ℕ) := Fin k → Spin N

def jointWeight (β : ℝ) (N : Network) (σ : Replicas N k) (g : Noise N) :=
  ∏ i, gibbs β N g (σ i)

def repMass (β : ℝ) (N : Network) (σ : Replicas N k) :=
  ∫ g, jointWeight β N σ g ∂noiseLaw N

def sample (β : ℝ) (N : Network) (u : Replicas N k → ℝ) :=
  ∑ σ, repMass β N σ * u σ

theorem rep_integrable (β : ℝ) (σ : Replicas N k) :
    Integrable (jointWeight β N σ) (noiseLaw N) := by
  let _ := noise_probability N
  have hm : Measurable (jointWeight β N σ) :=
    Finset.measurable_fun_prod _ fun i _ => gibbs_measurable β N (σ i)
  apply (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
  filter_upwards with g
  rw [Real.norm_eq_abs, jointWeight, abs_of_nonneg
    (prod_nonneg fun i _ => (gibbs_pos β N g (σ i)).le)]
  exact prod_le_one₀ (fun i _ => (gibbs_pos β N g (σ i)).le) (fun i _ => gibbs_le β N g (σ i))

theorem rep_nonneg (β : ℝ) (σ : Replicas N k) : 0 ≤ repMass β N σ :=
  integral_nonneg fun g => prod_nonneg fun i _ => (gibbs_pos β N g (σ i)).le

theorem sample_eq (β : ℝ) (u : Replicas N k → ℝ) :
    sample β N u =
    ∫ g, ∑ σ : Replicas N k, (∏ i, gibbs β N g (σ i)) * u σ ∂noiseLaw N := by
  have hi (σ : Replicas N k) : Integrable (fun g => jointWeight β N σ g * u σ)
      (noiseLaw N) := (rep_integrable β σ).mul_const _
  change _ = ∫ g, ∑ σ : Replicas N k, jointWeight β N σ g * u σ ∂noiseLaw N
  rw [integral_finsetSum _ (fun σ _ => hi σ)]
  simp only [sample, repMass, integral_mul_const]

theorem rep_sum (β : ℝ) (N : Network) (k : ℕ) : ∑ σ : Replicas N k, repMass β N σ = 1 := by
  let _ := noise_probability N
  unfold repMass
  rw [← integral_finsetSum _ (fun σ _ => rep_integrable β σ)]
  have h (g : Noise N) : ∑ σ : Replicas N k, jointWeight β N σ g = 1 := by
    unfold jointWeight
    rw [← Fintype.prod_sum (fun (_ : Fin k) (τ : Spin N) => gibbs β N g τ)]
    simp [gibbs_sum]
  simp [h]

private theorem prob_pair_product {X : Type} [Fintype X] [DecidableEq X]
    (p : X → ℝ) (hp : ∑ x, p x = 1) (i j : Fin k) (hij : i ≠ j)
    (a b : X) :
    ∑ σ : Fin k → X, (∏ r, p (σ r)) *
      ((if σ i = a then 1 else 0) * (if σ j = b then 1 else 0)) = p a * p b := by
  let d := fun (r : Fin k) (x : X) =>
    p x * ((if i = r then (if x = a then (1:ℝ) else 0) else 1) *
      (if j = r then (if x = b then (1:ℝ) else 0) else 1))
  have h (r : Fin k) : ∑ x, d r x =
      (if i = r then p a else 1) * (if j = r then p b else 1) := by
    by_cases hi : i = r
    · subst r
      simp [d,Ne.symm hij,mul_ite]
    by_cases hj : j = r
    · subst r
      simp [d,hij,mul_ite]
    simp [d,hi,hj,hp]
  calc
    _ = ∑ σ : Fin k → X, ∏ r, d r (σ r) := by
      apply sum_congr rfl
      intro σ _
      simp only [d, prod_mul_distrib, Fintype.prod_ite_eq]
    _ = _ := by
      rw [← Fintype.prod_sum d]
      simp_rw [h]
      simp only [prod_mul_distrib, Fintype.prod_ite_eq]

private theorem reduce_to_pair {X : Type} [Fintype X] [DecidableEq X]
    (p : X → ℝ) (hp : ∑ x, p x = 1) (i j : Fin k) (hij : i ≠ j) (f : X → X → ℝ) :
    ∑ σ : Fin k → X, (∏ r, p (σ r)) * f (σ i) (σ j) = ∑ a, ∑ b, p a * p b * f a b := by
  let term := fun (a b : X) (σ : Fin k → X) => (∏ r, p (σ r)) *
    ((if σ i = a then 1 else 0) * (if σ j = b then 1 else 0)) * f a b
  have h (a b : X) : p a * p b * f a b = ∑ σ, term a b σ := by
    rw [← prob_pair_product p hp i j hij a b, sum_mul]
  simp_rw [h]
  have swap (a : X) : ∑ b, ∑ σ, term a b σ = ∑ σ, ∑ b, term a b σ := sum_comm
  simp_rw [swap]
  rw [sum_comm (s := (univ : Finset X)) (t := (univ : Finset (Fin k → X)))]
  refine sum_congr rfl fun σ _ => ?_
  simp [term,ite_mul,mul_ite]

theorem sample_pair (β : ℝ) (N : Network) (i j : Fin k) (hij : i ≠ j)
    (f : Spin N → Spin N → ℝ) :
    sample β N (fun σ => f (σ i) (σ j)) = ∑ σ, annealed β N σ * f σ.1 σ.2 := by
  rw [sample_eq,← annealed_test]
  apply integral_congr_ae
  filter_upwards with g
  exact reduce_to_pair (gibbs β N g) (gibbs_sum β N g) i j hij f

/-- Every entry in a finite array has the same expected squared
edge fluctuation or is identically zero off the chosen triangle. -/
theorem block_edge (β : ℝ) (N : Network) (i j : Fin k) :
    sample β N (fun σ => edge N (fun x => localBlock N x σ i j)) ≤ edgeError β N := by
  rw [error_eq]
  by_cases h : i < j
  · simp only [localBlock,ite_eq_left h]
    exact (sample_pair β N i j h.ne (fun σ τ => edge N (fun x => overlap N x σ τ))).le
  · have hz : edge N (fun _ => 0) = 0 := by simp [edge,avg]
    simp only [localBlock,ite_eq_right h,hz,sample,mul_zero,sum_const_zero]
    exact sum_nonneg fun σ _ => mul_nonneg (annealed_nonneg β N σ) (edge_nonneg N _)

end SpinGlass
