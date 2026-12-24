-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.FinDefs

/-! Symmetries of the mean array: permutations of the replicas and of the sites. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass

private def compPermEquiv {ι α : Type*} [MeasurableSpace α] (e : Equiv.Perm ι) :
    (ι → α) ≃ᵐ (ι → α) where
  toFun f := f ∘ e
  invFun f := f ∘ e.symm
  left_inv f := by funext i; simp
  right_inv f := by funext i; simp
  measurable_toFun := measurable_pi_iff.mpr fun i => measurable_pi_apply (e i)
  measurable_invFun := measurable_pi_iff.mpr fun i => measurable_pi_apply (e.symm i)

private def postCompEquiv {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (e : α ≃ᵐ β) :
    (ι → α) ≃ᵐ (ι → β) where
  toFun σ i := e (σ i)
  invFun σ i := e.symm (σ i)
  left_inv σ := by funext i; exact e.left_inv (σ i)
  right_inv σ := by funext i; exact e.right_inv (σ i)
  measurable_toFun := measurable_pi_iff.mpr fun i => e.measurable.comp (measurable_pi_apply i)
  measurable_invFun := measurable_pi_iff.mpr fun i => e.symm.measurable.comp (measurable_pi_apply i)

private theorem pi_map_comp_equiv {ι κ α : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (e : ι ≃ κ) :
    (Measure.pi fun _ : κ => μ).map (fun f i => f (e i)) = Measure.pi fun _ : ι => μ := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hmeas : Measurable (fun (f : κ → α) (i : ι) => f (e i)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (e i)
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun (f : κ → α) (i : ι) => f (e i)) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun j => s (e.symm j)) := by
    ext f
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    exact ⟨fun h j => by simpa using h (e.symm j), fun h i => by simpa using h (e i)⟩
  rw [hpre, Measure.pi_pi]
  exact e.symm.prod_comp fun i => μ (s i)

private theorem pi_map_comp {ι α β : Type*} [Fintype ι] [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [SigmaFinite μ] (ν : Measure β) [SigmaFinite ν]
    {e : α → β} (he : Measurable e) (hmap : μ.map e = ν) :
    (Measure.pi fun _ : ι => μ).map (fun σ i => e (σ i)) = Measure.pi fun _ : ι => ν := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hmeas : Measurable (fun (σ : ι → α) i => e (σ i)) :=
    measurable_pi_iff.mpr fun i => he.comp (measurable_pi_apply i)
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun (σ : ι → α) i => e (σ i)) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => e ⁻¹' s i) := by
    ext σ
    simp only [Set.mem_preimage, Set.mem_univ_pi]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← hmap, Measure.map_apply he (hs i)]

private theorem infinitePi_map_comp_perm {ι α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (π : Equiv.Perm ι) :
    (Measure.infinitePi fun _ : ι => μ).map (fun σ i => σ (π i)) =
      Measure.infinitePi fun _ : ι => μ := by
  have hmeas : Measurable (fun (σ : ι → α) i => σ (π i)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (π i)
  haveI : IsProbabilityMeasure ((Measure.infinitePi fun _ : ι => μ).map (fun σ i => σ (π i))) :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine ext_of_generate_finite (measurableCylinders fun _ : ι => α)
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_
    (by rw [measure_univ, measure_univ])
  intro t ht
  rw [mem_measurableCylinders] at ht
  rcases ht with ⟨s, S, hS, rfl⟩
  have hcyl : MeasurableSet (cylinder s S : Set (ι → α)) :=
    hS.preimage (measurable_pi_iff.mpr fun i : s => measurable_pi_apply i.1)
  have h1 : Measure.infinitePi (fun _ : ι => μ) (cylinder s S) =
      Measure.pi (fun _ : s => μ) S := by
    rw [Measure.infinitePi_cylinder]
    exact hS
  rw [Measure.map_apply hmeas hcyl, h1]
  let s' : Finset ι := s.map π.toEmbedding
  let e : s ≃ s' :=
    { toFun := fun i => ⟨π i.1, Finset.mem_map.mpr ⟨i.1, i.2, rfl⟩⟩
      invFun := fun j => ⟨π.symm j.1, by
        rcases Finset.mem_map.mp j.2 with ⟨a, ha, hja⟩
        change π a = j.1 at hja
        rwa [← hja, π.symm_apply_apply]⟩
      left_inv := fun i => Subtype.ext (π.symm_apply_apply i.1)
      right_inv := fun j => Subtype.ext (π.apply_symm_apply j.1) }
  let e_pi : (s' → α) → (s → α) := fun f i => f (e i)
  have he_pi : Measurable e_pi := measurable_pi_iff.mpr fun i => measurable_pi_apply (e i)
  have hpre : (fun (σ : ι → α) i => σ (π i)) ⁻¹' (cylinder s S : Set (ι → α)) =
      (cylinder s' (e_pi ⁻¹' S) : Set (ι → α)) := by
    ext σ
    rfl
  have h2 : Measure.infinitePi (fun _ : ι => μ) (cylinder s' (e_pi ⁻¹' S)) =
      Measure.pi (fun _ : s' => μ) (e_pi ⁻¹' S) := by
    rw [Measure.infinitePi_cylinder]
    exact hS.preimage he_pi
  rw [hpre, h2, ← Measure.map_apply he_pi hS]
  dsimp only [e_pi]
  rw [pi_map_comp_equiv μ e]

private theorem infinitePi_map_comp {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) [IsProbabilityMeasure ν]
    {e : α → β} (he : Measurable e) (hmap : μ.map e = ν) :
    (Measure.infinitePi fun _ : ι => μ).map (fun σ i => e (σ i)) =
      Measure.infinitePi fun _ : ι => ν := by
  have hmeas : Measurable (fun (σ : ι → α) i => e (σ i)) :=
    measurable_pi_iff.mpr fun i => he.comp (measurable_pi_apply i)
  haveI : IsProbabilityMeasure ((Measure.infinitePi fun _ : ι => μ).map (fun σ i => e (σ i))) :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine ext_of_generate_finite (measurableCylinders fun _ : ι => β)
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_
    (by rw [measure_univ, measure_univ])
  intro t ht
  rw [mem_measurableCylinders] at ht
  rcases ht with ⟨s, S, hS, rfl⟩
  have hcyl : MeasurableSet (cylinder s S : Set (ι → β)) :=
    hS.preimage (measurable_pi_iff.mpr fun i : s => measurable_pi_apply i.1)
  have h1 : Measure.infinitePi (fun _ : ι => ν) (cylinder s S) =
      Measure.pi (fun _ : s => ν) S := by
    rw [Measure.infinitePi_cylinder]
    exact hS
  rw [Measure.map_apply hmeas hcyl, h1]
  let e_s : (s → α) → (s → β) := fun f i => e (f i)
  have he_s : Measurable e_s := measurable_pi_iff.mpr fun i => he.comp (measurable_pi_apply i)
  have hpre : (fun (σ : ι → α) i => e (σ i)) ⁻¹' (cylinder s S : Set (ι → β)) =
      (cylinder s (e_s ⁻¹' S) : Set (ι → α)) := by
    ext σ
    rfl
  have h2 : Measure.infinitePi (fun _ : ι => μ) (cylinder s (e_s ⁻¹' S)) =
      Measure.pi (fun _ : s => μ) (e_s ⁻¹' S) := by
    rw [Measure.infinitePi_cylinder]
    exact hS.preimage he_s
  rw [hpre, h2, ← Measure.map_apply he_s hS]
  dsimp only [e_s]
  rw [pi_map_comp μ ν he hmap]

private theorem siteOverlap_comm (N : Network) (x : Site N) (σ τ : Spin N) :
    siteOverlap N x σ τ = siteOverlap N x τ σ := by
  unfold siteOverlap
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

private theorem relabel_localArray (N : Network) (x : Site N) (π : Equiv.Perm ℕ)
    (σ : ℕ → Spin N) :
    relabel π (localArray N x σ) = localArray N x (σ ∘ π) := by
  funext p
  simp only [relabel]
  split_ifs with h
  · exact Subtype.ext rfl
  · exact Subtype.ext (siteOverlap_comm N x (σ (π p.1.2)) (σ (π p.1.1)))

theorem arrayMean_relabel (β : ℝ) (N : Network) {s : ℕ} (x : Fin s → Site N) (π : Equiv.Perm ℕ)
    (F : (Fin s → Arr) → ℝ) :
    arrayMean β N x (fun R => F fun i => relabel π (R i)) = arrayMean β N x F := by
  unfold arrayMean
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  let e : (ℕ → Spin N) ≃ᵐ (ℕ → Spin N) := compPermEquiv (α := Spin N) π
  have hmp : MeasurePreserving e (replicas β N g : Measure (ℕ → Spin N))
      (replicas β N g : Measure (ℕ → Spin N)) :=
    ⟨e.measurable, infinitePi_map_comp_perm (gibbsLaw β N g : Measure (Spin N)) π⟩
  have hfun : (fun σ : ℕ → Spin N => F fun i => relabel π (localArray N (x i) σ)) =
      fun σ => F (fun i => localArray N (x i) (e σ)) := by
    funext σ
    congr 1
    funext i
    exact relabel_localArray N (x i) π σ
  rw [hfun]
  exact hmp.integral_comp' (fun σ => F fun i => localArray N (x i) σ)

private def edgeMap {α : Type*} [LinearOrder α] (φ : Equiv.Perm α) (p : α × α) : α × α :=
  if (p.1 < p.2 ↔ φ p.1 < φ p.2) then (φ p.1, φ p.2) else (φ p.2, φ p.1)

private theorem edgeMap_left_inv {α : Type*} [LinearOrder α] (φ : Equiv.Perm α) (p : α × α) :
    edgeMap φ.symm (edgeMap φ p) = p := by
  rcases p with ⟨u, v⟩
  unfold edgeMap
  by_cases h : u < v ↔ φ u < φ v
  · rw [if_pos h]
    dsimp only
    simp only [φ.symm_apply_apply]
    rw [if_pos h.symm]
  · have huv : u ≠ v := fun e => h (by subst e; simp)
    have hφuv : φ u ≠ φ v := fun e => huv (φ.injective e)
    have h' : ¬ (φ v < φ u ↔ v < u) := by
      rcases lt_or_gt_of_ne huv with h1 | h1 <;> rcases lt_or_gt_of_ne hφuv with h2 | h2
      · exact (h ⟨fun _ => h2, fun _ => h1⟩).elim
      · intro hiff; exact lt_asymm h1 (hiff.mp h2)
      · intro hiff; exact lt_asymm h2 (hiff.mpr h1)
      · exact (h ⟨fun h3 => (lt_asymm h1 h3).elim, fun h3 => (lt_asymm h2 h3).elim⟩).elim
    rw [if_neg h]
    dsimp only
    simp only [φ.symm_apply_apply]
    rw [if_neg h']

private def edgePerm {α : Type*} [LinearOrder α] (φ : Equiv.Perm α) : Equiv.Perm (α × α) where
  toFun := edgeMap φ
  invFun := edgeMap φ.symm
  left_inv := edgeMap_left_inv φ
  right_inv := edgeMap_left_inv φ.symm

private theorem edgePerm_lt {α : Type*} [LinearOrder α] (φ : Equiv.Perm α) (p : α × α) :
    (edgePerm φ p).1 < (edgePerm φ p).2 ↔ p.1 < p.2 := by
  rcases p with ⟨u, v⟩
  change (edgeMap φ (u, v)).1 < (edgeMap φ (u, v)).2 ↔ u < v
  unfold edgeMap
  by_cases h : u < v ↔ φ u < φ v
  · rw [if_pos h]
    exact h.symm
  · have huv : u ≠ v := fun e => h (by subst e; simp)
    have hφuv : φ u ≠ φ v := fun e => huv (φ.injective e)
    rw [if_neg h]
    dsimp only
    rcases lt_or_gt_of_ne huv with h1 | h1 <;> rcases lt_or_gt_of_ne hφuv with h2 | h2
    · exact (h ⟨fun _ => h2, fun _ => h1⟩).elim
    · exact ⟨fun _ => h1, fun _ => h2⟩
    · exact ⟨fun h3 => (lt_asymm h2 h3).elim, fun h3 => (lt_asymm h1 h3).elim⟩
    · exact (h ⟨fun h3 => (lt_asymm h1 h3).elim, fun h3 => (lt_asymm h2 h3).elim⟩).elim

private theorem energy_aut (β : ℝ) (N : Network) {φ : Equiv.Perm (Site N)} (hφ : IsAut N φ)
    (g : Noise N) (σ : Spin N) :
    energy β N (g ∘ edgePerm φ) (σ ∘ φ) = energy β N g σ := by
  unfold energy
  congr 1
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  rw [← Equiv.sum_comp (edgePerm φ) fun p : Site N × Site N =>
    if p.1 < p.2 then Real.sqrt (N.S p.1 p.2) * g (p.1, p.2) *
      signVal (σ p.1) * signVal (σ p.2) else 0]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : p.1 < p.2
  · have hp' : (edgePerm φ p).1 < (edgePerm φ p).2 := (edgePerm_lt φ p).mpr hp
    rw [if_pos hp, if_pos hp']
    rcases p with ⟨u, v⟩
    change Real.sqrt (N.S u v) * g (edgeMap φ (u, v)) *
        signVal (σ (φ u)) * signVal (σ (φ v)) =
      Real.sqrt (N.S (edgeMap φ (u, v)).1 (edgeMap φ (u, v)).2) *
        g ((edgeMap φ (u, v)).1, (edgeMap φ (u, v)).2) *
        signVal (σ (edgeMap φ (u, v)).1) * signVal (σ (edgeMap φ (u, v)).2)
    unfold edgeMap
    dsimp only
    by_cases h : u < v ↔ φ u < φ v
    · rw [if_pos h]
      dsimp only
      rw [hφ u v]
    · rw [if_neg h]
      dsimp only
      rw [hφ v u, N.symm v u]
      ring
  · have hp' : ¬ (edgePerm φ p).1 < (edgePerm φ p).2 := mt (edgePerm_lt φ p).mp hp
    rw [if_neg hp, if_neg hp']

private theorem gibbs_aut (β : ℝ) (N : Network) {φ : Equiv.Perm (Site N)} (hφ : IsAut N φ)
    (g : Noise N) (σ : Spin N) :
    gibbs β N (g ∘ edgePerm φ) (σ ∘ φ) = gibbs β N g σ := by
  unfold gibbs
  rw [energy_aut β N hφ g σ]
  congr 1
  rw [← (compPermEquiv (α := Bool) φ).toEquiv.sum_comp fun τ : Spin N =>
    Real.exp (energy β N (g ∘ edgePerm φ) τ)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  exact congrArg Real.exp (energy_aut β N hφ g τ)

private theorem gibbsLaw_map_aut (β : ℝ) (N : Network) {φ : Equiv.Perm (Site N)} (hφ : IsAut N φ)
    (g : Noise N) :
    (gibbsLaw β N g : Measure (Spin N)).map (compPermEquiv (α := Bool) φ) =
      (gibbsLaw β N (g ∘ edgePerm φ) : Measure (Spin N)) := by
  let e := compPermEquiv (α := Bool) φ
  ext A hA
  rw [Measure.map_apply e.measurable hA]
  change (∑ σ : Spin N, ENNReal.ofReal (gibbs β N g σ) • Measure.dirac σ) (e ⁻¹' A) =
    (∑ σ : Spin N, ENNReal.ofReal (gibbs β N (g ∘ edgePerm φ) σ) • Measure.dirac σ) A
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hA, Measure.dirac_apply' _ (hA.preimage e.measurable)]
  rw [← e.toEquiv.sum_comp fun σ : Spin N =>
    ENNReal.ofReal (gibbs β N (g ∘ edgePerm φ) σ) * A.indicator 1 σ]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← gibbs_aut β N hφ g σ]
  congr 1

private theorem siteOverlap_aut (N : Network) {φ : Equiv.Perm (Site N)} (hφ : IsAut N φ)
    (x : Site N) (σ τ : Spin N) :
    siteOverlap N (φ x) σ τ = siteOverlap N x (σ ∘ φ) (τ ∘ φ) := by
  unfold siteOverlap
  rw [← Equiv.sum_comp φ fun y => N.S (φ x) y * (signVal (σ y) * signVal (τ y))]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hφ x y]
  rfl

private theorem localArray_aut (N : Network) {φ : Equiv.Perm (Site N)} (hφ : IsAut N φ)
    (x : Site N) (σ : ℕ → Spin N) :
    localArray N (φ x) σ = localArray N x (fun n => σ n ∘ φ) := by
  funext p
  exact Subtype.ext (siteOverlap_aut N hφ x (σ p.1.1) (σ p.1.2))

theorem arrayMean_aut (β : ℝ) (N : Network) {φ : Equiv.Perm (Site N)} (hφ : IsAut N φ) {s : ℕ}
    (x : Fin s → Site N) (F : (Fin s → Arr) → ℝ) :
    arrayMean β N (fun i => φ (x i)) F = arrayMean β N x F := by
  unfold arrayMean
  let e_spin : Spin N ≃ᵐ Spin N := compPermEquiv (α := Bool) φ
  let e_rep : (ℕ → Spin N) ≃ᵐ (ℕ → Spin N) := postCompEquiv (ι := ℕ) e_spin
  let e_noise : Noise N ≃ᵐ Noise N := compPermEquiv (α := ℝ) (edgePerm φ)
  have hinner : ∀ g : Noise N,
      ∫ σ, F (fun i => localArray N (φ (x i)) σ) ∂(replicas β N g : Measure (ℕ → Spin N)) =
      ∫ σ, F (fun i => localArray N (x i) σ)
        ∂(replicas β N (e_noise g) : Measure (ℕ → Spin N)) := by
    intro g
    have hrep : MeasurePreserving e_rep (replicas β N g : Measure (ℕ → Spin N))
        (replicas β N (e_noise g) : Measure (ℕ → Spin N)) := by
      refine ⟨e_rep.measurable, ?_⟩
      exact infinitePi_map_comp (ι := ℕ) (gibbsLaw β N g : Measure (Spin N))
        (gibbsLaw β N (e_noise g) : Measure (Spin N))
        e_spin.measurable (gibbsLaw_map_aut β N hφ g)
    have hfun : (fun σ : ℕ → Spin N => F fun i => localArray N (φ (x i)) σ) =
        fun σ => F (fun i => localArray N (x i) (e_rep σ)) := by
      funext σ
      congr 1
      funext i
      exact localArray_aut N hφ (x i) σ
    rw [hfun]
    exact hrep.integral_comp' (fun σ => F fun i => localArray N (x i) σ)
  simp_rw [hinner]
  have hnoise : MeasurePreserving e_noise (noiseLaw N) (noiseLaw N) :=
    ⟨e_noise.measurable, pi_map_comp_equiv (gaussianReal 0 1) (edgePerm φ)⟩
  exact hnoise.integral_comp' fun g =>
    ∫ σ, F (fun i => localArray N (x i) σ) ∂(replicas β N g : Measure (ℕ → Spin N))

end SpinGlass
