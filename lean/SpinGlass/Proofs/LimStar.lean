-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimDefs

/-! The couplings at one site: coefficients and covariances of the field. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Cav

/-- A symmetric function summed over the pairs that contain `u`. -/
theorem sum_star {n : ℕ} (u : Fin n) (f : Fin n → Fin n → ℝ) (hf : ∀ x y, f x y = f y x) :
    ∑ e : Fin n × Fin n, (if e.1 < e.2 then (if e.1 = u ∨ e.2 = u then f e.1 e.2 else 0) else 0) =
      ∑ y, f u y - f u u := by
  rw [sum_lt_symm (fun x y => if x = u ∨ y = u then f x y else 0) fun x y => by
    simp only [hf x y, or_comm]]
  have h1 : ∀ x y : Fin n, (if x = u ∨ y = u then f x y else 0) =
      (if x = u then f x y else 0) + (if y = u then f x y else 0) -
        if x = u then (if y = u then f x y else 0) else 0 := fun x y => by
    by_cases hx : x = u <;> by_cases hy : y = u <;> simp [hx, hy]
  have h2 : ∑ x, ∑ y, (if x = u ∨ y = u then f x y else 0) = 2 * ∑ y, f u y - f u u := by
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h3 : ∑ x, ∑ y, (if x = u then f x y else 0) = ∑ y, f u y := by
      rw [Finset.sum_comm]; simp
    have h4 : ∑ x, ∑ y, (if y = u then f x y else 0) = ∑ y, f u y := by
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      exact Finset.sum_congr rfl fun x _ => hf x u
    have h5 : ∑ x, ∑ y, (if x = u then (if y = u then f x y else 0) else 0) = f u u := by
      rw [Finset.sum_comm]; simp
    rw [h3, h4, h5]; ring
  have h6 : ∑ x, (if x = u ∨ x = u then f x x else 0) = f u u := by simp
  rw [h2, h6]; ring

section one
variable (β : ℝ) (N : Network) (u : Site N)

/-- The coefficients of the energy of one configuration. -/
def cf (σ : Spin N) (e : Site N × Site N) : ℝ := coef (I := Unit) β N (fun _ => σ) e

/-- The pairs that contain `u`. -/
def ind (e : Site N × Site N) : ℝ := if e.1 = u ∨ e.2 = u then 1 else 0

theorem cf_mul (σ τ : Spin N) (e : Site N × Site N) : cf β N σ e * cf β N τ e =
    if e.1 < e.2 then β ^ 2 * (N.S e.1 e.2 * (spinProd N σ τ e.1 * spinProd N σ τ e.2)) else 0 := by
  unfold cf coef pairSum
  split_ifs
  · simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (N.nonneg _ _)]
    unfold spinProd
    ring
  · ring

theorem cov_star (σ τ : Spin N) : ∑ e, ind N u e * (cf β N σ e * cf β N τ e) =
    β ^ 2 * (signVal (σ u) * signVal (τ u) * siteOverlap N u σ τ - N.S u u) := by
  have h := sum_star u (fun x y => β ^ 2 * (N.S x y * (spinProd N σ τ x * spinProd N σ τ y)))
    fun x y => by rw [N.symm x y]; ring
  have h1 : ∀ e : Site N × Site N, ind N u e * (cf β N σ e * cf β N τ e) =
      if e.1 < e.2 then (if e.1 = u ∨ e.2 = u then
        β ^ 2 * (N.S e.1 e.2 * (spinProd N σ τ e.1 * spinProd N σ τ e.2)) else 0) else 0 := fun e => by
    rw [cf_mul, ind]
    split_ifs <;> simp
  simp only [h1]
  rw [h, spinProd_sq, mul_one, siteOverlap, Finset.mul_sum, mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold spinProd
  ring

theorem spin_field (g : Noise N) (σ : Spin N) :
    signVal (σ u) * fieldAt β N u g σ = ∑ e, ind N u e * (g e * cf β N σ e) := by
  rw [fieldAt, ← mul_assoc, signVal_sq, one_mul, energy_eq_coef, energy_eq_coef,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [mask, ind, cf]
  split_ifs <;> ring

end one

end SpinGlass.Cav
