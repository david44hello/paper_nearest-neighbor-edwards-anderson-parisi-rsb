-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimFreeLaw

/-! Weak limits of the free laws. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Cav

/-- The test function has to be continuous only on a closed set which carries the laws. -/
theorem tendsto_on_closed {K : ℕ → ProbabilityMeasure Arr} {L : ProbabilityMeasure Arr}
    (hK : Tendsto K atTop (𝓝 L)) {E : Set Arr} (hE : IsClosed E)
    (h : ∀ m, ∀ᵐ r ∂(K m : Measure Arr), r ∈ E) {F : Arr → ℝ} (hF : ContinuousOn F E) :
    (∀ᵐ r ∂(L : Measure Arr), r ∈ E) ∧
      Tendsto (fun m => ∫ r, F r ∂(K m : Measure Arr)) atTop (𝓝 (∫ r, F r ∂(L : Measure Arr))) := by
  have h1 : ∀ m, (K m : Measure Arr) E = 1 := fun m => (prob_compl_eq_zero_iff hE.measurableSet).mp (h m)
  have h2 : 1 ≤ (L : Measure Arr) E := by
    have h3 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hK hE
    simpa only [h1, limsup_const] using h3
  have hL : ∀ᵐ r ∂(L : Measure Arr), r ∈ E :=
    (prob_compl_eq_zero_iff hE.measurableSet).mpr (le_antisymm prob_le_one h2)
  refine ⟨hL, ?_⟩
  -- a continuous extension to all arrays
  obtain ⟨F', hF'⟩ := ContinuousMap.exists_restrict_eq hE ⟨E.restrict F, hF.restrict⟩
  have h4 : ∀ r ∈ E, F' r = F r := fun r hr => congrArg (fun φ : C(E, ℝ) => φ ⟨r, hr⟩) hF'
  have h5 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hK
    (BoundedContinuousFunction.mkOfCompact F')
  have h6 : ∀ M : Measure Arr, (∀ᵐ r ∂M, r ∈ E) → ∫ r, F r ∂M =
      ∫ r, BoundedContinuousFunction.mkOfCompact F' r ∂M := fun M hM =>
    integral_congr_ae (hM.mono fun r hr => (h4 r hr).symm)
  rw [h6 _ hL]
  exact h5.congr fun m => (h6 _ (h m)).symm

private theorem continuous_e (i j : ℕ) : Continuous fun r : Arr => entry r i j := by
  unfold entry
  split_ifs
  · exact continuous_subtype_val.comp (continuous_apply _)
  · exact continuous_subtype_val.comp (continuous_apply _)
  · exact continuous_const

theorem entry_comm (r : Arr) (i j : ℕ) : entry r i j = entry r j i := by
  unfold entry
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.not_gt]
  · subst h; rfl
  · simp [h, h.not_gt]

theorem entry_relabel (π : Equiv.Perm ℕ) (r : Arr) (i j : ℕ) :
    entry (relabel π r) i j = entry r (π i) (π j) := by
  have hlt : ∀ i j, i < j → entry (relabel π r) i j = entry r (π i) (π j) := fun i j h => by
    have hne : π i ≠ π j := fun h' => h.ne (π.injective h')
    rw [entry, dite_eq_left h, relabel]
    split_ifs with h'
    · simp only at h'
      rw [entry, dite_eq_left h']
    · simp only at h'
      have h2 : π j < π i := lt_of_le_of_ne (not_lt.mp h') hne.symm
      rw [entry, dite_eq_right h', dite_eq_left h2]
  rcases lt_trichotomy i j with h | h | h
  · exact hlt i j h
  · subst h; simp [entry]
  · rw [entry_comm, hlt j i h, entry_comm]

/-- A permutation of the first labels, continued by the identity. -/
theorem exists_extend {n : ℕ} (ρ : Equiv.Perm (Fin n)) :
    ∃ π : Equiv.Perm ℕ, ∀ i : Fin n, π i = ρ i := by
  refine ⟨ρ.extendDomain Fin.equivSubtype, fun i => ?_⟩
  exact Equiv.Perm.extendDomain_apply_image ρ Fin.equivSubtype i

theorem limit_gram {β : ℝ} {N : ℕ → Network} {K : ℕ → ProbabilityMeasure Arr}
    (hN : ∀ m, IsFreeLaw β (N m) (K m)) {L : ProbabilityMeasure Arr} (hK : Tendsto K atTop (𝓝 L)) :
    GramDeFinetti ((L : Measure Arr).map fun r i j => entry r i j) := by
  have he : Continuous fun (r : Arr) (i j : ℕ) => entry r i j :=
    continuous_pi fun i => continuous_pi fun j => continuous_e i j
  constructor
  · have h1 := (tendsto_on_closed hK isClosed_psd (fun m => freeLaw_psd (hN m))
      (F := fun _ => 0) continuousOn_const).1
    have hs : MeasurableSet {R : Matrices | (∀ i j, R i j = R j i) ∧
        ∀ (n : ℕ) (c : Fin n → ℝ), 0 ≤ ∑ i, ∑ j, c i * c j * R i j} := by
      refine IsClosed.measurableSet ?_
      have hc : ∀ i j : ℕ, Continuous fun R : Matrices => R i j := fun i j =>
        (continuous_apply j).comp (continuous_apply i)
      have h2 : {R : Matrices | (∀ i j, R i j = R j i) ∧
          ∀ (n : ℕ) (c : Fin n → ℝ), 0 ≤ ∑ i, ∑ j, c i * c j * R i j} =
          (⋂ i : ℕ, ⋂ j : ℕ, {R : Matrices | R i j = R j i}) ∩
          ⋂ n : ℕ, ⋂ c : Fin n → ℝ, {R : Matrices | 0 ≤ ∑ i, ∑ j, c i * c j * R i j} := by
        ext R; simp
      rw [h2]
      refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_eq (hc i j) (hc j i)) (isClosed_iInter fun n => isClosed_iInter fun c =>
          isClosed_le continuous_const ?_)
      exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        continuous_const.mul (hc i j)
    refine (ae_map_iff he.measurable.aemeasurable hs).mpr ?_
    filter_upwards [h1] with r hr
    exact ⟨entry_comm r, hr⟩
  · intro n ρ
    obtain ⟨π, hπ⟩ := exists_extend ρ
    -- the limit is invariant under permutations of the labels
    have hinv : (L : Measure Arr).map (relabel π) = L := by
      have hc := continuous_relabel π
      haveI : IsFiniteMeasure ((L : Measure Arr).map (relabel π)) := Measure.isFiniteMeasure_map _ _
      refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
      rw [integral_map hc.measurable.aemeasurable F.continuous.measurable.aestronglyMeasurable]
      have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hK
      have h2 := h1 (F.compContinuous ⟨relabel π, hc⟩)
      refine tendsto_nhds_unique (h2.congr fun m => ?_) (h1 F)
      conv_rhs => rw [← freeLaw_relabel (hN m) π]
      rw [integral_map hc.measurable.aemeasurable F.continuous.measurable.aestronglyMeasurable]
      rfl
    have hm : ∀ τ : Fin n → Fin n, Measurable fun (R : Matrices) (i j : Fin n) => R (τ i) (τ j) :=
      fun τ => Measurable.of_eval fun i => Measurable.of_eval fun j =>
        (measurable_pi_apply _).comp (measurable_pi_apply _)
    have hr : Measurable fun (r : Arr) (i j : Fin n) => entry r i j :=
      Measurable.of_eval fun i => Measurable.of_eval fun j => (continuous_e i j).measurable
    have hid : Measurable fun (R : Matrices) (i j : Fin n) => R i j := hm id
    rw [Measure.map_map (hm ρ) he.measurable, Measure.map_map hid he.measurable]
    change (L : Measure Arr).map (fun r (i j : Fin n) => entry r (ρ i) (ρ j)) =
      (L : Measure Arr).map fun r (i j : Fin n) => entry r i j
    conv_rhs => rw [← hinv]
    rw [Measure.map_map hr (continuous_relabel π).measurable]
    refine congrArg (fun φ => (L : Measure Arr).map φ) (funext fun r => ?_)
    funext i j
    change entry r (ρ i) (ρ j) = entry (relabel π r) i j
    rw [entry_relabel, hπ, hπ]

end SpinGlass.Cav
