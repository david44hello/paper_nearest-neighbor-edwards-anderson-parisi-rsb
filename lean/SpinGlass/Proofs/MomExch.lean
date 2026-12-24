-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.MomEnergy
public import SpinGlass.Proofs.MomCov
public import SpinGlass.Proofs.MomPerm

/-! The annealed law of the replicas is invariant under permutations of the sites that keep
the kernel, so linear statistics are concentrated around the bin averages. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass

variable {I : Type} [Fintype I] [DecidableEq I]

theorem quad_perm (N : Network) (π : Equiv.Perm (Site N)) (h : ∀ x y, N.S (π x) (π y) = N.S x y)
    (v : Site N → ℝ) : quad N N.S (fun x => v (π x)) = quad N N.S v := by
  unfold quad avg
  congr 1
  rw [← Equiv.sum_comp π fun x => v x * act N.S v x]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 : act N.S v (π x) = act N.S (fun y => v (π y)) x := by
    unfold act
    rw [← Equiv.sum_comp π fun y => N.S (π x) y * v y]
    simp only [h]
  simp only [h1]

/-- The energies of the permuted configurations have the same joint law. -/
theorem energy_law_perm (β : ℝ) (N : Network) (π : Equiv.Perm (Site N))
    (h : ∀ x y, N.S (π x) (π y) = N.S x y) :
    (noiseLaw N).map (fun g (τ : Spin N) => energy β N g fun x => τ (π x)) =
      (noiseLaw N).map fun g (τ : Spin N) => energy β N g τ := by
  simp only [energy_eq_coef]
  refine gauss_cov_law _ _ fun τ τ' => ?_
  rw [coef_cov, coef_cov]
  have h1 : spinProd N (fun x => τ (π x)) (fun x => τ' (π x)) = fun x => spinProd N τ τ' (π x) := rfl
  rw [h1, quad_perm N π h]

theorem annMean_perm (β : ℝ) (N : Network) (π : Equiv.Perm (Site N))
    (h : ∀ x y, N.S (π x) (π y) = N.S x y) (f : (I → Spin N) → ℝ) :
    annMean β N (fun σ => f fun a x => σ a (π x)) = annMean β N f := by
  let e₁ : Spin N ≃ Spin N := Equiv.arrowCongr π.symm (Equiv.refl Bool)
  have he₁ : ∀ τ : Spin N, e₁ τ = fun x => τ (π x) := fun τ => rfl
  let e₂ : (I → Spin N) ≃ (I → Spin N) := Equiv.piCongrRight fun _ => e₁
  have he₂ : ∀ σ : I → Spin N, e₂ σ = fun a x => σ a (π x) := fun σ => rfl
  -- the mean as a function of the energies
  let F : (I → Spin N) → ℝ := fun σ => f (e₂ σ)
  let Ψ : (Spin N → ℝ) → ℝ := fun u =>
    ∑ σ : I → Spin N, (∏ a, Real.exp (u (σ a)) / ∑ τ, Real.exp (u τ)) * F σ
  have hpos : ∀ u : Spin N → ℝ, ∑ τ, Real.exp (u τ) ≠ 0 := fun u =>
    (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne'
  have hΨ : Continuous Ψ := by
    refine continuous_finsetSum _ fun σ _ => Continuous.mul (continuous_finsetProd _ fun a _ => ?_)
      continuous_const
    exact (Real.continuous_exp.comp (continuous_apply _)).div
      (continuous_finsetSum _ fun τ _ => Real.continuous_exp.comp (continuous_apply τ)) hpos
  have hm1 : Measurable fun (g : Noise N) (τ : Spin N) => energy β N g fun x => τ (π x) :=
    Measurable.of_eval fun τ => (continuous_energy β N _).measurable
  have hm2 : Measurable fun (g : Noise N) (τ : Spin N) => energy β N g τ :=
    Measurable.of_eval fun τ => (continuous_energy β N _).measurable
  have h1 : ∫ g, Ψ (fun τ => energy β N g fun x => τ (π x)) ∂noiseLaw N =
      ∫ g, Ψ (fun τ => energy β N g τ) ∂noiseLaw N := by
    rw [← integral_map hm1.aemeasurable hΨ.aestronglyMeasurable,
      ← integral_map hm2.aemeasurable hΨ.aestronglyMeasurable, energy_law_perm β N π h]
  have h2 : annMean β N (fun σ => f fun a x => σ a (π x)) =
      ∫ g, Ψ (fun τ => energy β N g τ) ∂noiseLaw N := rfl
  rw [h2, ← h1]
  unfold annMean
  congr 1; funext g
  have hZ : ∑ τ : Spin N, Real.exp (energy β N g fun x => τ (π x)) =
      ∑ τ : Spin N, Real.exp (energy β N g τ) :=
    Equiv.sum_comp e₁ fun τ => Real.exp (energy β N g τ)
  simp only [Ψ, hZ, F]
  exact Equiv.sum_comp e₂ fun σ => gibbsN β N g σ * f σ

theorem exch_mgf (β : ℝ) (N : Network) {M : ℕ} (part : Site N → Fin M) {φ : (I → Bool) → ℝ}
    (hφ : ∀ s, |φ s| ≤ 1) {w : Site N → ℝ} (hw : ∀ x, |w x| ≤ 1) (t : ℝ) :
    annMean (I := I) β (binNet N part) (fun σ => Real.exp (t * ∑ x, w x *
      (φ (fun a => σ a x) - act (binKernel part) (fun y => φ fun a => σ a y) x))) ≤
      Real.exp (8 * t ^ 2 * N.n) := by
  obtain ⟨G, hG, hGp, hGm⟩ := bin_perms part
  have hc : (0 : ℝ) < G.card := by exact_mod_cast hG.card_pos
  set F : (I → Spin (binNet N part)) → ℝ := fun σ => Real.exp (t * ∑ x, w x *
    (φ (fun a => σ a x) - act (binKernel part) (fun y => φ fun a => σ a y) x)) with hF
  have hinv : ∀ π ∈ G, ∀ y, part (π.symm y) = part y := fun π hπ y => by
    have := hGp π hπ (π.symm y)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  have hker : ∀ π ∈ G, ∀ x y, binKernel part (π x) (π y) = binKernel part x y := by
    intro π hπ x y
    unfold binKernel
    rw [hGp π hπ x, hGp π hπ y, binCard_congr (hGp π hπ x)]
  -- the bin averages do not change
  have hact : ∀ π ∈ G, ∀ (f : Site N → ℝ) x,
      act (binKernel part) (fun y => f (π y)) x = act (binKernel part) f x := by
    intro π hπ f x
    unfold act
    rw [← Equiv.sum_comp π fun y => binKernel part x y * f y]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1
    unfold binKernel
    rw [hGp π hπ y]
  have h1 : ∀ π ∈ G, annMean β (binNet N part) F =
      annMean β (binNet N part) fun σ => Real.exp (t * ∑ x, w x *
        (φ (fun a => σ a (π x)) - act (binKernel part) (fun y => φ fun a => σ a y) x)) := by
    intro π hπ
    rw [← annMean_perm β (binNet N part) π (hker π hπ) F]
    congr 1; funext σ
    simp only [hF]
    congr 2
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hact π hπ fun y => φ fun a => σ a y]
  have h2 : G.card * annMean β (binNet N part) F ≤ G.card * Real.exp (8 * t ^ 2 * N.n) := by
    calc _ = ∑ π ∈ G, annMean β (binNet N part) F := by simp
      _ = annMean β (binNet N part) fun σ => ∑ π ∈ G, Real.exp (t * ∑ x, w x *
            (φ (fun a => σ a (π x)) - act (binKernel part) (fun y => φ fun a => σ a y) x)) := by
          rw [annMean_sum]; exact Finset.sum_congr rfl h1
      _ ≤ annMean (I := I) β (binNet N part) fun _ => G.card * Real.exp (8 * t ^ 2 * N.n) :=
          annMean_mono fun σ => hGm (fun y => φ fun a => σ a y) w (fun y => hφ _) hw t
      _ = _ := annMean_const _
  exact le_of_mul_le_mul_left h2 hc

end SpinGlass
