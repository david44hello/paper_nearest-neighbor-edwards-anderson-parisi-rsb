-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.MomEnergy
public import SpinGlass.Proofs.MomCov

/-! The Gibbs measure of a block kernel is the product of the mean-field systems on the
blocks, with independent disorder. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass

/-- Independent Gaussian variables grouped by blocks. -/
theorem stdG_sigma {K : Type} [Fintype K] (ι : K → Type) [∀ j, Fintype (ι j)] :
    (stdG (Σ j, ι j)).map (fun g j i => g ⟨j, i⟩) = Measure.pi fun j => stdG (ι j) := by
  have h := Measure.infinitePi_map_piCurry (X := fun (j : K) (_ : ι j) => ℝ)
    fun j (_ : ι j) => gaussianReal 0 1
  simp only [Measure.infinitePi_eq_pi] at h
  exact h

section block
variable {K : Type} [Fintype K] [DecidableEq K] (l : K → ℕ) (hl : ∀ j, 0 < l j)

/-- The energies of a block kernel have the law of sums of independent mean-field energies. -/
theorem block_cov (β : ℝ) (N : Network) (φ : (Σ j, Fin (l j)) ≃ Site N)
    {T : Site N → Site N → ℝ} (hT : IsKernel T)
    (hφ : ∀ p q, T (φ p) (φ q) = if p.1 = q.1 then 1 / (l p.1 : ℝ) else 0) (τ τ' : Spin N) :
    ∑ e, coef (I := Unit) β (N.withKernel T hT) (fun _ => τ) e *
        coef (I := Unit) β (N.withKernel T hT) (fun _ => τ') e =
      ∑ e : Σ j, Fin (l j) × Fin (l j),
        coef (I := Unit) β (meanField (l e.1) (hl e.1)) (fun _ i => τ (φ ⟨e.1, i⟩)) e.2 *
        coef (I := Unit) β (meanField (l e.1) (hl e.1)) (fun _ i => τ' (φ ⟨e.1, i⟩)) e.2 := by
  have hq : ∀ (N : Network) (v : Site N → ℝ), N.n * quad N N.S v = ∑ x, v x * act N.S v x := by
    intro N v
    unfold quad avg
    exact mul_div_cancel₀ _ (N_pos N).ne'
  set z := spinProd N τ τ' with hz
  have hact : ∀ j (i : Fin (l j)), act T z (φ ⟨j, i⟩) = ∑ i', 1 / (l j : ℝ) * z (φ ⟨j, i'⟩) := by
    intro j i
    unfold act
    rw [← Equiv.sum_comp φ, Fintype.sum_sigma, Finset.sum_eq_single j]
    · simp only [hφ, ite_true]
    · intro j' _ hj; simp [hφ, hj.symm]
    · intro h; exact absurd (Finset.mem_univ j) h
  have h1 : ∑ x, z x * act T z x = ∑ j, ∑ i, z (φ ⟨j, i⟩) * ∑ i', 1 / (l j : ℝ) * z (φ ⟨j, i'⟩) := by
    rw [← Equiv.sum_comp φ, Fintype.sum_sigma]
    simp only [hact]
  have h2 : ∑ x, T x x = ∑ j, ∑ _i : Fin (l j), 1 / (l j : ℝ) := by
    rw [← Equiv.sum_comp φ, Fintype.sum_sigma]
    simp only [hφ, ite_true]
  have hL := coef_cov β (N.withKernel T hT) τ τ'
  have hL' : ((N.withKernel T hT).n : ℝ) * quad (N.withKernel T hT) T z = ∑ x, z x * act T z x :=
    hq (N.withKernel T hT) z
  rw [hL, Fintype.sum_sigma]
  have hR : ∀ j, ∑ e : Fin (l j) × Fin (l j),
      coef (I := Unit) β (meanField (l j) (hl j)) (fun _ i => τ (φ ⟨j, i⟩)) e *
        coef (I := Unit) β (meanField (l j) (hl j)) (fun _ i => τ' (φ ⟨j, i⟩)) e =
      β ^ 2 / 2 * (∑ i, z (φ ⟨j, i⟩) * ∑ i', 1 / (l j : ℝ) * z (φ ⟨j, i'⟩) -
        ∑ _i : Fin (l j), 1 / (l j : ℝ)) := by
    intro j
    have h3 := coef_cov β (meanField (l j) (hl j)) (fun i => τ (φ ⟨j, i⟩)) fun i => τ' (φ ⟨j, i⟩)
    rw [hq] at h3
    exact h3
  rw [Finset.sum_congr rfl fun j _ => hR j, ← Finset.mul_sum, Finset.sum_sub_distrib, ← h1, ← h2,
    ← hL']
  rfl

end block

theorem block_prob {I : Type} [Fintype I] [DecidableEq I] (β : ℝ) (N : Network) {K : Type}
    [Fintype K] [DecidableEq K] (l : K → ℕ) (hl : ∀ j, 0 < l j)
    (φ : (Σ j, Fin (l j)) ≃ Site N) {T : Site N → Site N → ℝ} (hT : IsKernel T)
    (hφ : ∀ p q, T (φ p) (φ q) = if p.1 = q.1 then 1 / (l p.1 : ℝ) else 0)
    (J : Finset K) (B : ∀ j, Set (I → Fin (l j) → Bool)) :
    annProb β (N.withKernel T hT) {σ | ∀ j ∈ J, (fun a i => σ a (φ ⟨j, i⟩)) ∈ B j} =
      ∏ j ∈ J, annProb (I := I) β (meanField (l j) (hl j)) (B j) := by
  let mf : K → Network := fun j => meanField (l j) (hl j)
  let N' := N.withKernel T hT
  set A : Set (I → Spin N) := {σ | ∀ j ∈ J, (fun a i => σ a (φ ⟨j, i⟩)) ∈ B j} with hA
  -- configurations as families over the blocks
  let e₁ : Spin N ≃ ∀ j, Fin (l j) → Bool :=
    (Equiv.arrowCongr φ.symm (Equiv.refl Bool)).trans (Equiv.piCurry fun _ _ => Bool)
  have he₁ : ∀ τ j i, e₁ τ j i = τ (φ ⟨j, i⟩) := fun τ j i => rfl
  let e₂ : (I → Spin N) ≃ ∀ j, I → Fin (l j) → Bool :=
    (Equiv.piCongrRight fun _ => e₁).trans (Equiv.piComm fun _ j => Fin (l j) → Bool)
  have he₂ : ∀ σ j a i, e₂ σ j a i = σ a (φ ⟨j, i⟩) := fun σ j a i => rfl
  -- the probability as a function of the energies
  let Ψ : (Spin N → ℝ) → ℝ := fun u => ∑ σ : I → Spin N,
    (∏ a, Real.exp (u (σ a)) / ∑ τ, Real.exp (u τ)) * A.indicator (fun _ => 1) σ
  have hΨ : Continuous Ψ := by
    refine continuous_finsetSum _ fun σ _ => Continuous.mul (continuous_finsetProd _ fun a _ => ?_)
      continuous_const
    exact (Real.continuous_exp.comp (continuous_apply _)).div
      (continuous_finsetSum _ fun τ _ => Real.continuous_exp.comp (continuous_apply τ)) fun u =>
        (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne'
  let s : Spin N → Site N × Site N → ℝ := fun τ => coef (I := Unit) β N' fun _ => τ
  let s' : Spin N → (Σ j, Fin (l j) × Fin (l j)) → ℝ := fun τ e =>
    coef (I := Unit) β (mf e.1) (fun _ i => τ (φ ⟨e.1, i⟩)) e.2
  have hlaw := gauss_cov_law s s' fun τ τ' => block_cov l hl β N φ hT hφ τ τ'
  have hmeas : ∀ {E : Type} [Fintype E] (c : Spin N → E → ℝ),
      Measurable fun (g : E → ℝ) (τ : Spin N) => ∑ e, c τ e * g e := fun c =>
    Measurable.of_eval fun τ => (continuous_finsetSum _ fun e _ =>
      continuous_const.mul (continuous_apply e)).measurable
  have h1 : annProb β N' A = ∫ g, Ψ (fun τ => ∑ e, s' τ e * g e)
      ∂stdG (Σ j, Fin (l j) × Fin (l j)) := by
    have h2 : annProb β N' A = ∫ g, Ψ (fun τ => ∑ e, s τ e * g e) ∂stdG (Site N × Site N) := by
      unfold annProb annMean
      refine integral_congr_ae (Eventually.of_forall fun g => ?_)
      have h3 : ∀ τ : Spin N, ∑ e, s τ e * g e = energy β N' g τ :=
        fun τ => (energy_eq_coef β N' g τ).symm
      simp only [Ψ, h3]
      rfl
    rw [h2, ← integral_map (hmeas s).aemeasurable hΨ.aestronglyMeasurable, hlaw,
      integral_map (hmeas s').aemeasurable hΨ.aestronglyMeasurable]
  -- one block
  let H : ∀ j, (Fin (l j) × Fin (l j) → ℝ) → ℝ := fun j g => if j ∈ J then
    ∑ ρ : I → Spin (mf j), gibbsN β (mf j) g ρ * (B j).indicator (fun _ => 1) ρ else 1
  have hprod : ∀ g : (Σ j, Fin (l j) × Fin (l j)) → ℝ,
      Ψ (fun τ => ∑ e, s' τ e * g e) = ∏ j, H j fun e => g ⟨j, e⟩ := by
    intro g
    have h2 : ∀ τ : Spin N, ∑ e, s' τ e * g e = ∑ j, energy β (mf j) (fun e => g ⟨j, e⟩) (e₁ τ j) := by
      intro τ
      rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun j _ =>
        (energy_eq_coef β (mf j) (fun e => g ⟨j, e⟩) (e₁ τ j)).symm
    let W : ∀ j, (Fin (l j) → Bool) → ℝ := fun j ρ => Real.exp (energy β (mf j) (fun e => g ⟨j, e⟩) ρ)
    have hZ : ∑ τ : Spin N, Real.exp (∑ e, s' τ e * g e) = ∏ j, ∑ ρ, W j ρ := by
      simp only [h2, Real.exp_sum]
      rw [Equiv.sum_comp e₁ fun t : ∀ j, Fin (l j) → Bool => ∏ j, W j (t j)]
      have h3 := (Finset.prod_univ_sum (fun j => (Finset.univ : Finset (Fin (l j) → Bool))) W).symm
      rwa [Fintype.piFinset_univ] at h3
    have h4 : ∀ τ : Spin N, Real.exp (∑ e, s' τ e * g e) / ∑ τ, Real.exp (∑ e, s' τ e * g e) =
        ∏ j, gibbs β (mf j) (fun e => g ⟨j, e⟩) (e₁ τ j) := by
      intro τ
      rw [hZ, h2, Real.exp_sum, ← Finset.prod_div_distrib]
      rfl
    have h5 : ∀ σ : I → Spin N, A.indicator (fun _ => (1 : ℝ)) σ =
        ∏ j, if j ∈ J then (B j).indicator (fun _ => 1) (e₂ σ j) else 1 := by
      intro σ
      by_cases hσ : σ ∈ A
      · rw [Set.indicator_of_mem hσ]
        refine (Finset.prod_eq_one fun j _ => ?_).symm
        by_cases hj : j ∈ J
        · rw [ite_eq_left hj]
          have h6 : e₂ σ j ∈ B j := hσ j hj
          rw [Set.indicator_of_mem h6]
        · rw [ite_eq_right hj]
      · rw [Set.indicator_of_notMem hσ]
        simp only [hA, Set.mem_setOf_eq, not_forall] at hσ
        obtain ⟨j, hj, h6⟩ := hσ
        refine (Finset.prod_eq_zero (Finset.mem_univ j) ?_).symm
        rw [ite_eq_left hj]
        have h7 : e₂ σ j ∉ B j := h6
        rw [Set.indicator_of_notMem h7]
    let F : ∀ j, (I → Fin (l j) → Bool) → ℝ := fun j ρ =>
      gibbsN β (mf j) (fun e => g ⟨j, e⟩) ρ * if j ∈ J then (B j).indicator (fun _ => 1) ρ else 1
    have h6 : Ψ (fun τ => ∑ e, s' τ e * g e) = ∑ σ : I → Spin N, ∏ j, F j (e₂ σ j) := by
      simp only [Ψ, h4]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [h5, Finset.prod_comm, ← Finset.prod_mul_distrib]
      rfl
    rw [h6, Equiv.sum_comp e₂ fun t : ∀ j, I → Fin (l j) → Bool => ∏ j, F j (t j)]
    have h7 := (Finset.prod_univ_sum
      (fun j => (Finset.univ : Finset (I → Fin (l j) → Bool))) F).symm
    rw [Fintype.piFinset_univ] at h7
    rw [h7]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [F, H]
    by_cases hj : j ∈ J
    · simp only [hj, ite_true]; rfl
    · simp only [hj, ite_false, mul_one]
      exact gibbsN_sum (I := I) β (mf j) _
  have hcur : Measurable fun (g : (Σ j, Fin (l j) × Fin (l j)) → ℝ) j e => g ⟨j, e⟩ :=
    Measurable.of_eval fun j => Measurable.of_eval fun e => measurable_pi_apply _
  have hHc : ∀ j, Continuous (H j) := by
    intro j
    simp only [H]
    by_cases hj : j ∈ J
    · simp only [hj, ite_true]
      exact continuous_finsetSum _ fun ρ _ => (continuous_gibbsN β (mf j) ρ).mul continuous_const
    · simp only [hj, ite_false]; exact continuous_const
  change annProb β N' A = _
  rw [h1]
  simp only [hprod]
  have h2 : ∫ g : (Σ j, Fin (l j) × Fin (l j)) → ℝ, ∏ j, H j (fun e => g ⟨j, e⟩)
        ∂stdG (Σ j, Fin (l j) × Fin (l j)) =
      ∫ g : ∀ j, Fin (l j) × Fin (l j) → ℝ, ∏ j, H j (g j)
        ∂Measure.pi fun j => stdG (Fin (l j) × Fin (l j)) := by
    rw [← stdG_sigma fun j => Fin (l j) × Fin (l j)]
    have hsm : Continuous fun g : ∀ j, Fin (l j) × Fin (l j) → ℝ => ∏ j, H j (g j) :=
      continuous_finsetProd _ fun j _ => (hHc j).comp (continuous_apply j)
    exact (integral_map hcur.aemeasurable hsm.aestronglyMeasurable).symm
  have h3 : ∫ g : ∀ j, Fin (l j) × Fin (l j) → ℝ, ∏ j, H j (g j)
      ∂Measure.pi (fun j => stdG (Fin (l j) × Fin (l j))) =
        ∏ j, ∫ g, H j g ∂stdG (Fin (l j) × Fin (l j)) := integral_fintype_prod_eq_prod H
  rw [h2, h3]
  rw [← Finset.prod_subset (Finset.subset_univ J) fun j _ hj => ?_]
  · refine Finset.prod_congr rfl fun j hj => ?_
    simp only [H, hj, ite_true]
    rfl
  · simp only [H, hj, ite_false]
    simp

/-- The nonempty bins of a partition as blocks. -/
theorem exists_blocks {n M : ℕ} (part : Fin n → Fin M) : ∃ (K : Type) (_ : Fintype K)
    (_ : DecidableEq K) (l : K → ℕ) (φ : (Σ j, Fin (l j)) ≃ Fin n), Fintype.card K ≤ M ∧
      (∀ j, 0 < l j) ∧ (∀ j i, binCard part (φ ⟨j, i⟩) = l j) ∧
      ∀ p q, binKernel part (φ p) (φ q) = if p.1 = q.1 then 1 / (l p.1 : ℝ) else 0 := by
  classical
  let K := {j : Fin M // ∃ x, part x = j}
  let β : K → Type := fun j => {x : Fin n // part x = j.1}
  let l : K → ℕ := fun j => Fintype.card (β j)
  let e : (Σ j : K, β j) ≃ Fin n :=
    { toFun := fun p => p.2.1
      invFun := fun x => ⟨⟨part x, x, rfl⟩, ⟨x, rfl⟩⟩
      left_inv := by
        rintro ⟨⟨j, hj⟩, ⟨x, hx⟩⟩
        obtain rfl : part x = j := hx
        rfl
      right_inv := fun x => rfl }
  let φ : (Σ j, Fin (l j)) ≃ Fin n :=
    (Equiv.sigmaCongrRight fun j => (Fintype.equivFin (β j)).symm).trans e
  have hpart : ∀ p, part (φ p) = p.1.1 := fun p => ((Fintype.equivFin (β p.1)).symm p.2).2
  have hcard : ∀ p, binCard part (φ p) = l p.1 := by
    intro p
    unfold binCard
    rw [hpart, ← Fintype.card_subtype]
  refine ⟨K, inferInstance, inferInstance, l, φ, ?_, fun j => ?_, fun j i => hcard ⟨j, i⟩,
    fun p q => ?_⟩
  · exact (Fintype.card_subtype_le _).trans (by simp)
  · obtain ⟨x, hx⟩ := j.2
    exact Fintype.card_pos_iff.mpr ⟨⟨x, hx⟩⟩
  · unfold binKernel
    rw [hpart, hpart, hcard]
    by_cases h : p.1 = q.1
    · rw [ite_eq_left h, ite_eq_left (congrArg Subtype.val h)]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (Subtype.ext h')]

end SpinGlass
