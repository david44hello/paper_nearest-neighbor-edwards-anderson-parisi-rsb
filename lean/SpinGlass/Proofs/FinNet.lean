-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.FinDefs

/-! Mixed moments of the random sampling laws are means over the array on disjoint blocks. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass

private lemma coe_map_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : ProbabilityMeasure α) {f : α → β} (hf : Measurable f) :
    ((μ.map f : ProbabilityMeasure β) : Measure β) = (μ : Measure α).map f := by
  first | (simp [hf, hf.aemeasurable]; done) | simp [ProbabilityMeasure.map, hf, hf.aemeasurable]

private lemma measurable_energy (β : ℝ) (N : Network) (σ : Spin N) :
    Measurable fun g => energy β N g σ := by
  unfold energy
  refine measurable_const.mul
    (Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun y _ => ?_)
  by_cases h : x < y
  · simp only [if_pos h]
    exact ((measurable_const.mul (measurable_pi_apply (x, y))).mul measurable_const).mul
      measurable_const
  · simp only [if_neg h]
    exact measurable_const

private lemma measurable_gibbs (β : ℝ) (N : Network) (σ : Spin N) :
    Measurable fun g => gibbs β N g σ := by
  unfold gibbs
  exact (Real.continuous_exp.measurable.comp (measurable_energy β N σ)).div
    (Finset.measurable_sum _ fun τ _ =>
      Real.continuous_exp.measurable.comp (measurable_energy β N τ))

private lemma measurable_gibbsLaw (β : ℝ) (N : Network) :
    Measurable (gibbsLaw β N) := by
  unfold gibbsLaw
  refine Measurable.subtype_mk (Measure.measurable_of_measurable_coe _ fun s _ => ?_)
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  exact Finset.measurable_sum _ fun σ _ =>
    (ENNReal.continuous_ofReal.measurable.comp (measurable_gibbs β N σ)).mul measurable_const

theorem measurable_samplingLaw (β : ℝ) (N : Network) (x : Site N) :
    Measurable (samplingLaw β N x) := by
  have h_coe : Measurable fun g => (samplingLaw β N x g : Measure Arr) := by
    have h_eq : (fun g => (samplingLaw β N x g : Measure Arr)) =
        fun g => (replicas β N g : Measure (ℕ → Spin N)).map (localArray N x) := by
      funext g
      exact coe_map_eq _ (measurable_localArray N x)
    rw [h_eq]
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have h_app : (fun g => ((replicas β N g : Measure (ℕ → Spin N)).map (localArray N x)) s) =
        fun g => (replicas β N g : Measure (ℕ → Spin N)) (localArray N x ⁻¹' s) := by
      funext g
      exact Measure.map_apply (measurable_localArray N x) hs
    rw [h_app]
    exact (Measure.measurable_coe (measurable_localArray N x hs)).comp
      (measurable_iid (measurable_gibbsLaw β N))
  show Measurable fun g =>
    (⟨(samplingLaw β N x g : Measure Arr), (samplingLaw β N x g).2⟩ : ProbabilityMeasure Arr)
  exact Measurable.subtype_mk h_coe

private def idx (m : ℕ) (i : Fin m) (a : ℕ) : ℕ := (m + 1) * a + i.val

private lemma idx_mod {m : ℕ} (i : Fin m) (a : ℕ) :
    idx m i a % (m + 1) = i.val := by
  dsimp only [idx]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_of_lt i.isLt)]

private lemma idx_div {m : ℕ} (i : Fin m) (a : ℕ) :
    idx m i a / (m + 1) = a := by
  dsimp only [idx]
  rw [Nat.mul_add_div (Nat.succ_pos m), Nat.div_eq_of_lt (Nat.lt_succ_of_lt i.isLt), add_zero]

private lemma idx_injective {m : ℕ} {i i' : Fin m} {a a' : ℕ}
    (h : idx m i a = idx m i' a') : i = i' ∧ a = a' := by
  have h1 : i.val = i'.val := by rw [← idx_mod i a, ← idx_mod i' a', h]
  have h2 : a = a' := by rw [← idx_div i a, ← idx_div i' a', h]
  exact ⟨Fin.ext h1, h2⟩

private def sliceAll {E : Type*} (m : ℕ) (σ : ℕ → E) : Fin m → ℕ → E :=
  fun i a => σ (idx m i a)

private lemma measurable_sliceAll {E : Type*} [MeasurableSpace E] (m : ℕ) :
    Measurable (sliceAll (E := E) m) :=
  measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun a => measurable_pi_apply (idx m i a)

private lemma infinitePi_pi_eq {E : Type*} [MeasurableSpace E]
    (P : Measure E) [IsProbabilityMeasure P]
    (u : Finset ℕ) (v : ℕ → Set E) (hv : ∀ k, MeasurableSet (v k)) :
    (Measure.infinitePi fun _ : ℕ => P) ((u : Set ℕ).pi v) = ∏ k ∈ u, P (v k) := by
  rw [Measure.infinitePi_pi] <;> first | rfl | exact hv | exact fun k _ => hv k

private lemma map_sliceAll_eq_pi {E : Type*} [MeasurableSpace E]
    (P : Measure E) [IsProbabilityMeasure P] (m : ℕ) :
    (Measure.infinitePi fun _ : ℕ => P).map (sliceAll m) =
      Measure.pi fun _ : Fin m => Measure.infinitePi fun _ : ℕ => P := by
  let Q : Measure (ℕ → E) := Measure.infinitePi fun _ : ℕ => P
  have hQ_pi : ∀ (u : Finset ℕ) (v : ℕ → Set E), (∀ k, MeasurableSet (v k)) →
      Q ((u : Set ℕ).pi v) = ∏ k ∈ u, P (v k) :=
    fun u v hv => infinitePi_pi_eq P u v hv
  have hΦ : Measurable (sliceAll (E := E) m) := measurable_sliceAll m
  haveI : IsProbabilityMeasure (Q.map (sliceAll m)) :=
    ⟨by rw [Measure.map_apply hΦ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let C : Set (Set (Fin m → ℕ → E)) :=
    { A | ∃ (s : Fin m → Finset ℕ) (t : Fin m → ℕ → Set E),
      (∀ i a, MeasurableSet (t i a)) ∧ A = Set.univ.pi fun i => (s i : Set ℕ).pi (t i) }
  have hpi : IsPiSystem C := by
    rintro A₁ ⟨s₁, t₁, ht₁, rfl⟩ A₂ ⟨s₂, t₂, ht₂, rfl⟩ _
    refine ⟨fun i => s₁ i ∪ s₂ i,
      fun i a => (if a ∈ s₁ i then t₁ i a else Set.univ) ∩ (if a ∈ s₂ i then t₂ i a else Set.univ),
      fun i a => ?_, ?_⟩
    · refine MeasurableSet.inter ?_ ?_
      · split_ifs
        · exact ht₁ i a
        · exact MeasurableSet.univ
      · split_ifs
        · exact ht₂ i a
        · exact MeasurableSet.univ
    · ext f
      simp only [Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, true_implies, Finset.mem_coe,
        Finset.mem_union]
      constructor
      · rintro ⟨h₁, h₂⟩ i a _
        refine ⟨?_, ?_⟩
        · split_ifs with ha
          · exact h₁ i a ha
          · exact Set.mem_univ _
        · split_ifs with ha
          · exact h₂ i a ha
          · exact Set.mem_univ _
      · intro h
        refine ⟨fun i a ha => ?_, fun i a ha => ?_⟩
        · have := (h i a (Or.inl ha)).1
          simpa [ha] using this
        · have := (h i a (Or.inr ha)).2
          simpa [ha] using this
  have h_eq : (inferInstance : MeasurableSpace (Fin m → ℕ → E)) =
      MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ ?_
    · change (⨆ i : Fin m, MeasurableSpace.comap (fun f : Fin m → ℕ → E => f i)
        (⨆ a : ℕ, MeasurableSpace.comap (fun g : ℕ → E => g a) inferInstance)) ≤
        MeasurableSpace.generateFrom C
      refine iSup_le fun i => ?_
      rw [MeasurableSpace.comap_iSup]
      refine iSup_le fun a => ?_
      rw [MeasurableSpace.comap_comp]
      rintro A ⟨u, hu, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom ?_
      refine ⟨fun i' => if i' = i then {a} else ∅,
        fun i' a' => if i' = i ∧ a' = a then u else Set.univ, fun i' a' => ?_, ?_⟩
      · dsimp only
        split_ifs
        · exact hu
        · exact MeasurableSet.univ
      · ext f
        simp only [Set.mem_preimage, Function.comp_apply, Set.mem_pi, Set.mem_univ, true_implies,
          Finset.mem_coe]
        constructor
        · intro hf i' a' ha'
          by_cases hi : i' = i
          · subst hi
            have ha'' : a' = a := by simpa using ha'
            subst ha''
            simpa using hf
          · simp [hi] at ha'
        · intro hf
          have := hf i a (by simp)
          simpa using this
    · refine MeasurableSpace.generateFrom_le ?_
      rintro A ⟨s, t, ht, rfl⟩
      exact MeasurableSet.univ_pi fun i =>
        MeasurableSet.pi (s i).countable_toSet fun a _ => ht i a
  have h_univ : (Q.map (sliceAll m)) Set.univ = (Measure.pi fun _ : Fin m => Q) Set.univ := by
    rw [measure_univ, measure_univ]
  refine Measure.ext fun S hS => ?_
  refine MeasurableSpace.induction_on_inter
    (C := fun S _ => (Q.map (sliceAll m)) S = (Measure.pi fun _ : Fin m => Q) S)
    h_eq hpi ?_ ?_ ?_ ?_ S hS
  · simp
  · rintro A ⟨s, t, ht, rfl⟩
    have hA : MeasurableSet (Set.univ.pi fun i => (s i : Set ℕ).pi (t i)) :=
      MeasurableSet.univ_pi fun i =>
        MeasurableSet.pi (s i).countable_toSet fun a _ => ht i a
    let U : Finset ℕ := Finset.univ.biUnion fun i : Fin m => (s i).image (idx m i)
    let V : ℕ → Set E := fun k =>
      if h : k % (m + 1) < m then t ⟨k % (m + 1), h⟩ (k / (m + 1)) else Set.univ
    have hV : ∀ k, MeasurableSet (V k) := by
      intro k
      dsimp only [V]
      split_ifs
      · exact ht _ _
      · exact MeasurableSet.univ
    have hV_idx : ∀ (i : Fin m) (a : ℕ), V (idx m i a) = t i a := by
      intro i a
      dsimp only [V]
      have hm : idx m i a % (m + 1) < m := by rw [idx_mod]; exact i.isLt
      rw [dif_pos hm]
      exact congr (congrArg t (Fin.ext (idx_mod i a))) (idx_div i a)
    have hpre : sliceAll m ⁻¹' (Set.univ.pi fun i => (s i : Set ℕ).pi (t i)) =
        (U : Set ℕ).pi V := by
      ext σ
      simp only [U, sliceAll, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies,
        Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro h k ⟨i, a, ha, rfl⟩
        rw [hV_idx]
        exact h i a ha
      · intro h i a ha
        have := h (idx m i a) ⟨i, a, ha, rfl⟩
        rwa [hV_idx] at this
    have hdisj : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
        fun i => (s i).image (idx m i) := by
      intro i _ i' _ hne
      change Disjoint ((s i).image (idx m i)) ((s i').image (idx m i'))
      rw [Finset.disjoint_left]
      intro k hk₁ hk₂
      rcases Finset.mem_image.mp hk₁ with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hk₂ with ⟨a', _, h⟩
      exact hne (idx_injective h.symm).1
    rw [Measure.map_apply hΦ hA, hpre, hQ_pi U V hV]
    dsimp only [U]
    rw [Finset.prod_biUnion hdisj, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_image (fun a _ b _ h => (idx_injective h).2),
      hQ_pi (s i) (t i) (ht i)]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [hV_idx]
  · intro B hB ih
    rw [measure_compl hB (measure_ne_top _ B), measure_compl hB (measure_ne_top _ B), h_univ, ih]
  · intro f hd hm ih
    rw [measure_iUnion hd hm, measure_iUnion hd hm]
    congr 1
    funext k
    exact ih k

theorem net_moments (β : ℝ) (N : Network) {s m : ℕ} (x : Fin s → Site N) (j : Fin m → Fin s)
    (F : Fin m → C(Arr, ℝ)) :
    lawMean β N x (fun q => ∏ i, ∫ r, F i r ∂(q (j i) : Measure Arr)) =
      arrayMean β N x fun R => ∏ i, F i (block m i (R (j i))) := by
  unfold lawMean arrayMean
  congr 1
  funext g
  dsimp only
  let Q : Measure (ℕ → Spin N) := (replicas β N g : Measure (ℕ → Spin N))
  have hQ : Q = Measure.infinitePi fun _ : ℕ => (gibbsLaw β N g : Measure (Spin N)) := rfl
  have h_lhs :
      (∏ i : Fin m, ∫ r, F i r ∂(samplingLaw β N (x (j i)) g : Measure Arr)) =
      ∏ i : Fin m, ∫ σ, F i (localArray N (x (j i)) σ) ∂Q := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [samplingLaw, coe_map_eq _ (measurable_localArray N _)]
    exact integral_map (measurable_localArray N _).aemeasurable (F i).continuous.aestronglyMeasurable
  rw [h_lhs]
  let G : Fin m → (ℕ → Spin N) → ℝ := fun i τ => F i (localArray N (x (j i)) τ)
  have hGm : ∀ i, Measurable (G i) := fun i =>
    (F i).continuous.measurable.comp (measurable_localArray N (x (j i)))
  have hHm : Measurable fun τ : Fin m → ℕ → Spin N => ∏ i, G i (τ i) :=
    Finset.measurable_prod _ fun i _ => (hGm i).comp (measurable_pi_apply i)
  have hΦ : Measurable (sliceAll m (E := Spin N)) := measurable_sliceAll m
  have h_map : Q.map (sliceAll m) = Measure.pi fun _ : Fin m => Q := by
    rw [hQ]
    exact map_sliceAll_eq_pi (gibbsLaw β N g : Measure (Spin N)) m
  have h_prod :
      (∫ τ, ∏ i : Fin m, G i (τ i) ∂(Measure.pi fun _ : Fin m => Q)) =
      ∏ i : Fin m, ∫ τ, G i τ ∂Q := by
    rw [integral_fintype_prod_eq_prod]
  rw [show (∏ i : Fin m, ∫ σ, F i (localArray N (x (j i)) σ) ∂Q) =
      ∏ i : Fin m, ∫ τ, G i τ ∂Q from rfl,
    ← h_prod, ← h_map,
    integral_map hΦ.aemeasurable hHm.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun σ => Finset.prod_congr rfl fun i _ => ?_)
  exact congrArg (F i) (funext fun p => Subtype.ext rfl)

end SpinGlass
