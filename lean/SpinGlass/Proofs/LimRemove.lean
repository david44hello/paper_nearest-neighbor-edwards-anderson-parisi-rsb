-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimSplit

/-! Means of spins at one site as means of functions of the field at this site. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Cav

variable (β : ℝ) (N : Network) (u : Site N) (g : Noise N)

private theorem sum_prod {ι : Type} [Fintype ι] [DecidableEq ι] {X : Type} [Fintype X]
    (f : ι → X → ℝ) : ∑ s : ι → X, ∏ a, f a (s a) = ∏ a, ∑ x, f a x := by
  rw [Finset.prod_univ_sum]; simp

theorem remove_sites {ι : Type} [Fintype ι] [DecidableEq ι] (A : Finset ι)
    (T : (ι → Spin N) → ℝ) {ω : ℝ}
    (hT : ∀ σ (s : ι → Bool), |T (fun a => Function.update (σ a) u (s a)) - T σ| ≤ ω) :
    |∑ σ, gibbsN β N g σ * (T σ * ∏ a ∈ A, signVal (σ a u)) -
      (∑ σ, gibbsN β N (mask N u g) σ * (T σ * ∏ a, if a ∈ A then
        Real.sinh (fieldAt β N u g (σ a)) else Real.cosh (fieldAt β N u g (σ a)))) /
          partZ β N u g ^ Fintype.card ι| ≤ ω := by
  set Z := partZ β N u g with hZdef
  have hZ : 0 < Z := one_pos.trans_le (one_le_partZ β N u g)
  set k := Fintype.card ι
  have hZk : 0 < Z ^ k := pow_pos hZ k
  -- one factor for each replica, as a function of the spin at `u`
  let ψ : (ι → Spin N) → ι → Bool → ℝ := fun σ a b =>
    (if a ∈ A then signVal b else 1) * Real.exp (signVal b * fieldAt β N u g (σ a))
  have hψ : ∀ σ a, (∑ b, ψ σ a b) / 2 = if a ∈ A then Real.sinh (fieldAt β N u g (σ a)) else
      Real.cosh (fieldAt β N u g (σ a)) := fun σ a => by
    simp only [ψ, Fintype.sum_bool, signVal, ite_true, Bool.false_eq_true, ite_false]
    split_ifs
    · rw [Real.sinh_eq]; ring_nf
    · rw [Real.cosh_eq]; ring_nf
  have hψs : ∀ σ, (∑ s : ι → Bool, ∏ a, ψ σ a (s a)) / 2 ^ k = ∏ a, if a ∈ A then
      Real.sinh (fieldAt β N u g (σ a)) else Real.cosh (fieldAt β N u g (σ a)) := fun σ => by
    rw [sum_prod, ← Finset.prod_congr rfl fun a _ => hψ σ a, Finset.prod_div_distrib,
      Finset.prod_const, Finset.card_univ]
  have h1 : ∑ σ, gibbsN β N g σ * (T σ * ∏ a ∈ A, signVal (σ a u)) =
      (∑ σ, gibbsN β N (mask N u g) σ * ((∑ s : ι → Bool,
        T (fun a => Function.update (σ a) u (s a)) * ∏ a, ψ σ a (s a)) / 2 ^ k)) / Z ^ k := by
    have h2 := loose_sum β N u g fun σ : ι → Spin N => T σ * ∏ a, ψ σ a (σ a u)
    have h3 : ∀ (σ : ι → Spin N) (s : ι → Bool), ∏ a, ψ (fun a => Function.update (σ a) u (s a)) a
        ((fun a => Function.update (σ a) u (s a)) a u) = ∏ a, ψ σ a (s a) := fun σ s => by
      refine Finset.prod_congr rfl fun a _ => ?_
      simp only [ψ, field_update, Function.update_self]
    simp only [h3] at h2
    rw [← h2, Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have h4 : gibbsN β N g σ = gibbsN β N (mask N u g) σ *
        (∏ a, Real.exp (signVal (σ a u) * fieldAt β N u g (σ a))) / Z ^ k := by
      unfold gibbsN
      rw [Finset.prod_congr rfl fun a _ => gibbs_split β N u g (σ a), Finset.prod_div_distrib,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    have h5 : ∏ a, ψ σ a (σ a u) = (∏ a ∈ A, signVal (σ a u)) *
        ∏ a, Real.exp (signVal (σ a u) * fieldAt β N u g (σ a)) := by
      simp only [ψ]
      rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]
    rw [h4, h5]; ring
  have h6 : ∀ (σ : ι → Spin N) (s : ι → Bool), |∏ a, ψ σ a (s a)| = ∏ a, Real.exp (signVal (s a) * fieldAt β N u g (σ a)) :=
    fun σ s => by
      rw [Finset.abs_prod]
      refine Finset.prod_congr rfl fun a _ => ?_
      simp only [ψ]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      split_ifs <;> simp [abs_signVal]
  have h7 : ∀ σ : ι → Spin N, (∑ s : ι → Bool, ∏ a, Real.exp (signVal (s a) *
      fieldAt β N u g (σ a))) / 2 ^ k = ∏ a, Real.cosh (fieldAt β N u g (σ a)) := fun σ => by
    rw [sum_prod fun a b => Real.exp (signVal b * fieldAt β N u g (σ a))]
    have h8 : ∀ a, Real.cosh (fieldAt β N u g (σ a)) =
        (∑ b, Real.exp (signVal b * fieldAt β N u g (σ a))) / 2 := fun a => by
      rw [Real.cosh_eq]; simp [signVal]
    rw [Finset.prod_congr rfl fun a _ => h8 a, Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_univ]
  have h9 : ∑ σ : ι → Spin N, gibbsN β N (mask N u g) σ *
      ∏ a, Real.cosh (fieldAt β N u g (σ a)) = Z ^ k := by
    unfold gibbsN
    simp only [← Finset.prod_mul_distrib]
    rw [sum_prod fun _ τ => gibbs β N (mask N u g) τ * Real.cosh (fieldAt β N u g τ),
      Finset.prod_const, Finset.card_univ]
    rfl
  rw [h1, ← sub_div, abs_div, abs_of_pos hZk, div_le_iff₀ hZk, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ σ : ι → Spin N, gibbsN β N (mask N u g) σ *
        (ω * ∏ a, Real.cosh (fieldAt β N u g (σ a))) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
        rw [← mul_sub, abs_mul, abs_of_nonneg (gibbsN_nonneg β N _ σ)]
        refine mul_le_mul_of_nonneg_left ?_ (gibbsN_nonneg β N _ σ)
        have h2 : (0 : ℝ) < 2 ^ k := by positivity
        rw [← hψs, ← h7, mul_div_assoc', mul_div_assoc', ← sub_div, abs_div, abs_of_pos h2,
          Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun s _ => ?_)) h2.le
        rw [← sub_mul, abs_mul, h6]
        exact mul_le_mul_of_nonneg_right (hT σ s)
          (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    _ = ω * Z ^ k := by
        rw [← h9, Finset.mul_sum]
        exact Finset.sum_congr rfl fun σ _ => by ring

theorem remove_field : ∑ σ, gibbs β N g σ * (signVal (σ u) * fieldAt β N u g σ) =
    (∑ σ, gibbs β N (mask N u g) σ * (fieldAt β N u g σ * Real.sinh (fieldAt β N u g σ))) /
      partZ β N u g := by
  have hgib : ∀ (τ : Fin 1 → Spin N) (g : Noise N), gibbsN β N g τ = gibbs β N g (τ 0) :=
    fun τ g => by simp [gibbsN]
  have h1 := loose_sum β N u g fun τ : Fin 1 → Spin N =>
    signVal (τ 0 u) * fieldAt β N u g (τ 0) * Real.exp (signVal (τ 0 u) * fieldAt β N u g (τ 0))
  have h2 : ∀ τ : Fin 1 → Spin N, (∑ s : Fin 1 → Bool,
      signVal (Function.update (τ 0) u (s 0) u) *
        fieldAt β N u g (Function.update (τ 0) u (s 0)) *
        Real.exp (signVal (Function.update (τ 0) u (s 0) u) *
          fieldAt β N u g (Function.update (τ 0) u (s 0)))) / 2 ^ Fintype.card (Fin 1) =
        fieldAt β N u g (τ 0) * Real.sinh (fieldAt β N u g (τ 0)) := fun τ => by
    simp only [field_update, Function.update_self]
    rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
    simp only [Equiv.funUnique_symm_apply, uniqueElim_const, Fintype.sum_bool, signVal, ite_true,
      Bool.false_eq_true, ite_false, Fintype.card_fin, pow_one, Real.sinh_eq]
    ring_nf
  simp only [h2, hgib] at h1
  rw [Finset.sum_congr rfl fun σ _ => show gibbs β N g σ * (signVal (σ u) * fieldAt β N u g σ) =
    gibbs β N (mask N u g) σ * (signVal (σ u) * fieldAt β N u g σ *
      Real.exp (signVal (σ u) * fieldAt β N u g σ)) / partZ β N u g by
      rw [gibbs_split β N u g σ]; ring, ← Finset.sum_div]
  congr 1
  rw [← (Equiv.funUnique (Fin 1) (Spin N)).sum_comp, ← (Equiv.funUnique (Fin 1) (Spin N)).sum_comp]
  exact h1

end SpinGlass.Cav
