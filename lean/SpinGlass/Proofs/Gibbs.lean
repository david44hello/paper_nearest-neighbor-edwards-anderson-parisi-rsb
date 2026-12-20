-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Proofs.Edge
public import SpinGlass.Defs.Limits
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-! The finite Gaussian Gibbs law and its annealed pair weights. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Finset
namespace SpinGlass

def weight (β : ℝ) (N : Network) (σ : PairSpin N) (g : Noise N) :=
  gibbs β N g σ.1 * gibbs β N g σ.2

def annealed (β : ℝ) (N : Network) (σ : PairSpin N) :=
  ∫ g, weight β N σ g ∂noiseLaw N

def probability (β : ℝ) (N : Network) (A : Finset (PairSpin N)) :=
  ∑ σ ∈ A, annealed β N σ

theorem noise_probability (N : Network) : IsProbabilityMeasure (noiseLaw N) := by
  unfold noiseLaw
  infer_instance

theorem partition_pos (β : ℝ) (N : Network) (g : Noise N) :
    0 < ∑ σ : Spin N, Real.exp (energy β N g σ) :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

theorem gibbs_pos (β : ℝ) (N : Network) (g : Noise N) (σ : Spin N) :
    0 < gibbs β N g σ := div_pos (Real.exp_pos _) (partition_pos β N g)

theorem gibbs_sum (β : ℝ) (N : Network) (g : Noise N) :
    ∑ σ : Spin N, gibbs β N g σ = 1 := by
  unfold gibbs
  rw [← sum_div,div_self (partition_pos β N g).ne']

theorem gibbs_le (β : ℝ) (N : Network) (g : Noise N) (σ : Spin N) :
    gibbs β N g σ ≤ 1 :=
  (single_le_sum (f := gibbs β N g) (fun τ _ => (gibbs_pos β N g τ).le)
    (mem_univ σ)).trans_eq (gibbs_sum β N g)

theorem gibbs_measurable (β : ℝ) (N : Network) (σ : Spin N) :
    Measurable (fun g => gibbs β N g σ) := by
  have he (τ : Spin N) : Measurable (fun g => energy β N g τ) := by
    unfold energy
    apply Measurable.const_mul
    apply Finset.measurable_fun_sum
    intro x _
    apply Finset.measurable_fun_sum
    intro y _
    by_cases h : x < y
    · simp only [ite_eq_left h]
      fun_prop
    · simp [h]
  unfold gibbs
  fun_prop

theorem weight_integrable (β : ℝ) (N : Network) (σ : PairSpin N) :
    Integrable (weight β N σ) (noiseLaw N) := by
  let _ := noise_probability N
  have hm : Measurable (weight β N σ) :=
    (gibbs_measurable β N σ.1).mul (gibbs_measurable β N σ.2)
  apply (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
  filter_upwards with g
  rw [weight,Real.norm_eq_abs,abs_of_pos (mul_pos (gibbs_pos β N g σ.1) (gibbs_pos β N g σ.2))]
  exact (mul_le_of_le_one_left (gibbs_pos β N g σ.2).le (gibbs_le β N g σ.1)).trans
    (gibbs_le β N g σ.2)

theorem annealed_nonneg (β : ℝ) (N : Network) (σ : PairSpin N) :
    0 ≤ annealed β N σ :=
  integral_nonneg fun g => (mul_pos (gibbs_pos β N g σ.1) (gibbs_pos β N g σ.2)).le

theorem annealed_sum (β : ℝ) (N : Network) : ∑ σ, annealed β N σ = 1 := by
  let _ := noise_probability N
  have hw (g : Noise N) : ∑ σ, weight β N σ g = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [weight, ← mul_sum, gibbs_sum, mul_one]
  unfold annealed
  rw [← integral_finsetSum _ (fun σ _ => weight_integrable β N σ)]
  simp [hw]

theorem annealed_test (β : ℝ) (N : Network) (F : Spin N → Spin N → ℝ) :
    (∫ g, ∑ σ : Spin N, ∑ τ : Spin N, gibbs β N g σ * gibbs β N g τ * F σ τ ∂noiseLaw N) =
      ∑ σ, annealed β N σ * F σ.1 σ.2 := by
  let f := fun (σ : PairSpin N) (g : Noise N) => weight β N σ g * F σ.1 σ.2
  have hf : ∀ σ, Integrable (f σ) (noiseLaw N) :=
    fun σ => (weight_integrable β N σ).mul_const _
  have he (g : Noise N) : (∑ σ, f σ g) =
      ∑ σ : Spin N, ∑ τ : Spin N, gibbs β N g σ * gibbs β N g τ * F σ τ := by
    rw [Fintype.sum_prod_type]
    rfl
  simp_rw [← he]
  rw [integral_finsetSum _ (fun σ _ => hf σ)]
  simp only [f,integral_mul_const,annealed]

def fluctuation (N : Network) (σ : PairSpin N) := edge N (smooth N (productSpin N σ))

theorem error_eq (β : ℝ) (N : Network) :
    edgeError β N = ∑ σ, annealed β N σ * fluctuation N σ := by
  let D := fun (x y : Site N) (σ : PairSpin N) =>
    (overlap N x σ.1 σ.2 - overlap N y σ.1 σ.2)^2
  have hw (x y : Site N) :
      (∫ g, ∑ σ : Spin N, ∑ τ : Spin N, gibbs β N g σ * gibbs β N g τ *
        (overlap N x σ τ - overlap N y σ τ)^2 ∂noiseLaw N) =
      ∑ σ, annealed β N σ * D x y σ :=
    annealed_test β N (fun σ τ => (overlap N x σ τ - overlap N y σ τ)^2)
  unfold edgeError avg
  simp_rw [hw, Finset.mul_sum]
  have rearrange (x : Site N) :
      ∑ y, ∑ σ, N.S x y * (annealed β N σ * D x y σ) =
        ∑ σ, annealed β N σ * ∑ y, N.S x y * D x y σ := by
    rw [sum_comm]
    apply sum_congr rfl
    intro σ _
    rw [mul_sum]
    exact sum_congr rfl fun y _ => by ring
  simp_rw [rearrange]
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro σ _
  rw [← mul_sum,mul_div_assoc]
  rfl

end SpinGlass
