-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimDefs

/-! The Gibbs measure as a reweighting of the measure without the couplings at one site. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Cav

section one
variable (β : ℝ) (N : Network) (u : Site N) (g : Noise N)

/-- The field without the detour over the energy. -/
private def h₀ (σ : Spin N) : ℝ := β * ∑ x, ∑ y, if x < y ∧ (x = u ∨ y = u) then
  Real.sqrt (N.S x y) * g (x, y) * (if x = u then signVal (σ y) else signVal (σ x)) else 0

private theorem energy_diff (σ : Spin N) :
    energy β N g σ - energy β N (mask N u g) σ = signVal (σ u) * h₀ β N u g σ := by
  unfold energy h₀
  rw [← mul_sub, ← Finset.sum_sub_distrib, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : x < y
  · by_cases hx : x = u
    · subst hx; simp [hxy, mask]; ring
    · by_cases hy : y = u
      · subst hy; simp [hxy, hx, mask]; ring
      · simp [hxy, hx, hy, mask]
  · simp [hxy]

private theorem field_eq (σ : Spin N) : fieldAt β N u g σ = h₀ β N u g σ := by
  rw [fieldAt, energy_diff, ← mul_assoc, signVal_sq, one_mul]

theorem field_update (σ : Spin N) (b : Bool) :
    fieldAt β N u g (Function.update σ u b) = fieldAt β N u g σ := by
  rw [field_eq, field_eq]
  unfold h₀
  refine congrArg _ (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_)
  by_cases h : x < y ∧ (x = u ∨ y = u)
  · rw [ite_eq_left h, ite_eq_left h]
    by_cases hx : x = u
    · have hy : y ≠ u := fun hy => (hx ▸ hy ▸ h.1).ne rfl
      simp [hx, Function.update_of_ne hy]
    · simp [hx]
  · rw [ite_eq_right h, ite_eq_right h]

private theorem energy_mask_update (σ : Spin N) (b : Bool) :
    energy β N (mask N u g) (Function.update σ u b) = energy β N (mask N u g) σ := by
  unfold energy
  refine congrArg _ (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_)
  by_cases h : x = u ∨ y = u
  · simp [mask, h]
  · rw [not_or] at h
    rw [Function.update_of_ne h.1, Function.update_of_ne h.2]

theorem loose_update (σ : Spin N) (b : Bool) :
    gibbs β N (mask N u g) (Function.update σ u b) = gibbs β N (mask N u g) σ := by
  unfold gibbs; rw [energy_mask_update]

/-- Reversal of the spin at `u`. -/
private def rev : Equiv.Perm (Spin N) :=
  ⟨fun σ => Function.update σ u (!σ u), fun σ => Function.update σ u (!σ u),
    fun σ => by simp, fun σ => by simp⟩

/-- The sum with the spin at `u` is a sum of hyperbolic cosines. -/
theorem loose_cosh (F : Spin N → ℝ) (hF : ∀ σ b, F (Function.update σ u b) = F σ) :
    ∑ σ, F σ * Real.exp (signVal (σ u) * fieldAt β N u g σ) =
      ∑ σ, F σ * Real.cosh (fieldAt β N u g σ) := by
  have h1 : ∑ σ, F σ * Real.exp (signVal (σ u) * fieldAt β N u g σ) =
      ∑ σ, F σ * Real.exp (-(signVal (σ u) * fieldAt β N u g σ)) := by
    rw [← Equiv.sum_comp (rev N u)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have e : rev N u σ = Function.update σ u (!σ u) := rfl
    rw [e, hF, field_update, Function.update_self]
    cases σ u <;> simp [signVal]
  have h2 : ∑ σ, F σ * Real.exp (signVal (σ u) * fieldAt β N u g σ) +
      ∑ σ, F σ * Real.exp (-(signVal (σ u) * fieldAt β N u g σ)) =
        2 * ∑ σ, F σ * Real.cosh (fieldAt β N u g σ) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Real.cosh_eq]
    cases σ u <;> simp [signVal] <;> ring
  linarith

/-- The same with the opposite sign. -/
theorem loose_cosh_neg (F : Spin N → ℝ) (hF : ∀ σ b, F (Function.update σ u b) = F σ) :
    ∑ σ, F σ * Real.exp (-(signVal (σ u) * fieldAt β N u g σ)) =
      ∑ σ, F σ * Real.cosh (fieldAt β N u g σ) := by
  rw [← loose_cosh β N u g F hF, ← Equiv.sum_comp (rev N u)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have e : rev N u σ = Function.update σ u (!σ u) := rfl
  rw [e, hF, field_update, Function.update_self]
  cases σ u <;> simp [signVal]

theorem gibbs_split (σ : Spin N) : gibbs β N g σ =
    gibbs β N (mask N u g) σ * Real.exp (signVal (σ u) * fieldAt β N u g σ) / partZ β N u g := by
  have he : ∀ τ, energy β N g τ = energy β N (mask N u g) τ + signVal (τ u) * fieldAt β N u g τ :=
    fun τ => by rw [field_eq, ← energy_diff]; ring
  have h0 : (0 : ℝ) < ∑ τ, Real.exp (energy β N (mask N u g) τ) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hZ : ∑ τ, Real.exp (energy β N g τ) =
      (∑ τ, Real.exp (energy β N (mask N u g) τ)) * partZ β N u g := by
    unfold partZ
    rw [← loose_cosh β N u g _ (loose_update β N u g), Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    unfold gibbs
    rw [he, Real.exp_add]
    field_simp
  have h1 : 0 < partZ β N u g := by
    have h2 : (0 : ℝ) < ∑ τ, Real.exp (energy β N g τ) :=
      Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
    rw [hZ] at h2
    exact (mul_pos_iff_of_pos_left h0).mp h2
  rw [gibbs, hZ, he, Real.exp_add, gibbs]
  field_simp

theorem one_le_partZ : 1 ≤ partZ β N u g := by
  rw [← gibbs_sum β N (mask N u g)]
  refine Finset.sum_le_sum fun σ _ => ?_
  exact le_mul_of_one_le_right (gibbs_nonneg β N _ σ) (Real.one_le_cosh _)

/-- The spins at `u` are independent fair signs. -/
theorem loose_sum {ι : Type} [Fintype ι] [DecidableEq ι] (F : (ι → Spin N) → ℝ) :
    ∑ σ, gibbsN β N (mask N u g) σ * F σ = ∑ σ, gibbsN β N (mask N u g) σ *
      ((∑ s : ι → Bool, F fun a => Function.update (σ a) u (s a)) / 2 ^ Fintype.card ι) := by
  have hw : ∀ (σ : ι → Spin N) (s : ι → Bool),
      gibbsN β N (mask N u g) (fun a => Function.update (σ a) u (s a)) =
        gibbsN β N (mask N u g) σ := fun σ s => by
    unfold gibbsN; simp only [loose_update]
  -- the spins at `u` changed where `t` is true
  let Θ : (ι → Bool) → Equiv.Perm (ι → Spin N) := fun t =>
    ⟨fun σ a => Function.update (σ a) u (xor (σ a u) (t a)),
      fun σ a => Function.update (σ a) u (xor (σ a u) (t a)), fun σ => by funext a; simp,
      fun σ => by funext a; simp⟩
  have h1 : ∀ t, ∑ σ, gibbsN β N (mask N u g) σ * F (Θ t σ) =
      ∑ σ, gibbsN β N (mask N u g) σ * F σ := fun t => by
    rw [← Equiv.sum_comp (Θ t) fun σ => gibbsN β N (mask N u g) σ * F σ]
    refine Finset.sum_congr rfl fun σ _ => ?_
    exact congrArg (· * F (Θ t σ)) (hw σ fun a => xor (σ a u) (t a)).symm
  have h2 : ∀ σ : ι → Spin N, ∑ t, F (Θ t σ) =
      ∑ s : ι → Bool, F fun a => Function.update (σ a) u (s a) := fun σ => by
    let e : Equiv.Perm (ι → Bool) := ⟨fun t a => xor (σ a u) (t a), fun t a => xor (σ a u) (t a),
      fun t => by funext a; simp, fun t => by funext a; simp⟩
    exact Equiv.sum_comp e fun s => F fun a => Function.update (σ a) u (s a)
  have h3 : (Fintype.card (ι → Bool) : ℝ) = 2 ^ Fintype.card ι := by simp
  have h4 : (2 : ℝ) ^ Fintype.card ι ≠ 0 := by positivity
  calc _ = (∑ _t : ι → Bool, ∑ σ, gibbsN β N (mask N u g) σ * F σ) / 2 ^ Fintype.card ι := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h3, mul_div_cancel_left₀ _ h4]
    _ = (∑ t, ∑ σ, gibbsN β N (mask N u g) σ * F (Θ t σ)) / 2 ^ Fintype.card ι := by simp only [h1]
    _ = _ := by
        rw [Finset.sum_comm, Finset.sum_div]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [← Finset.mul_sum, h2, mul_div_assoc]

end one

theorem continuous_mask (N : Network) (u : Site N) : Continuous (mask N u) := by
  refine continuous_pi fun e => ?_
  unfold mask
  split_ifs
  · exact continuous_const
  · exact continuous_apply e

theorem continuous_fieldAt (β : ℝ) (N : Network) (u : Site N) (σ : Spin N) :
    Continuous fun g => fieldAt β N u g σ :=
  continuous_const.mul ((continuous_energy β N σ).sub
    ((continuous_energy β N σ).comp (continuous_mask N u)))

theorem continuous_partZ (β : ℝ) (N : Network) (u : Site N) : Continuous (partZ β N u) :=
  continuous_finsetSum _ fun σ _ => ((continuous_gibbs β N σ).comp (continuous_mask N u)).mul
    (Real.continuous_cosh.comp (continuous_fieldAt β N u σ))

end SpinGlass.Cav
