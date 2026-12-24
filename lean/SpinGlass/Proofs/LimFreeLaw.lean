-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimDefs
public import SpinGlass.Proofs.FinNet

/-! The averaged law of the local array without the couplings at a neighbor of the root. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Cav

variable {β : ℝ}

private theorem measurable_mask (N : Network) (u : Site N) : Measurable (mask N u) := by
  refine Measurable.of_eval fun e => ?_
  unfold mask
  split_ifs
  · exact measurable_const
  · exact measurable_pi_apply e

private theorem measurable_samp (β : ℝ) (N : Network) (o u : Site N) :
    Measurable fun g => (samplingLaw β N o (mask N u g) : Measure Arr) :=
  measurable_subtype_coe.comp ((measurable_samplingLaw β N o).comp (measurable_mask N u))

private theorem samp_eq (β : ℝ) (N : Network) (o : Site N) (g : Noise N) :
    (samplingLaw β N o g : Measure Arr) =
      (replicas β N g : Measure (ℕ → Spin N)).map (localArray N o) := rfl

/-- The law for a given root and a given neighbor. -/
private def part (β : ℝ) (N : Network) (o u : Site N) : Measure Arr :=
  (noiseLaw N).bind fun g => (samplingLaw β N o (mask N u g) : Measure Arr)

private instance (N : Network) (o u : Site N) : IsProbabilityMeasure (part β N o u) :=
  isProbabilityMeasure_bind (measurable_samp β N o u).aemeasurable
    (Eventually.of_forall fun _ => inferInstance)

private theorem part_integral (N : Network) (o u : Site N) {F : Arr → ℝ} (hF : boundedBorel F) :
    ∫ r, F r ∂part β N o u = ∫ g, ∫ σ, F (localArray N o σ)
      ∂(replicas β N (mask N u g) : Measure (ℕ → Spin N)) ∂noiseLaw N := by
  obtain ⟨B, hB⟩ := hF.2
  let κ : Kernel (Noise N) Arr := ⟨_, measurable_samp β N o u⟩
  haveI : IsMarkovKernel κ := ⟨fun g => by
    change IsProbabilityMeasure (samplingLaw β N o (mask N u g) : Measure Arr); infer_instance⟩
  have h1 : part β N o u = κ ∘ₘ noiseLaw N := rfl
  have hi : Integrable F (κ ∘ₘ noiseLaw N) := by
    rw [← h1]
    exact Integrable.of_bound hF.1.aestronglyMeasurable B (Eventually.of_forall hB)
  have h2 : (κ ∘ₖ Kernel.const Unit (noiseLaw N)) () = κ ∘ₘ noiseLaw N := by
    rw [Kernel.comp_apply, Kernel.const_apply]
  have h3 := Kernel.integral_comp (κ := Kernel.const Unit (noiseLaw N)) (η := κ)
    (a := ()) (f := F) (by rw [h2]; exact hi)
  rw [h2, Kernel.const_apply] at h3
  rw [h1, h3]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  change ∫ r, F r ∂(samplingLaw β N o (mask N u g) : Measure Arr) = _
  rw [samp_eq, integral_map (measurable_localArray N o).aemeasurable hF.1.aestronglyMeasurable]

theorem exists_freeLaw (β : ℝ) (N : Network) : ∃ K : ProbabilityMeasure Arr, IsFreeLaw β N K := by
  have hn : (0 : ℝ) < N.n := N_pos N
  have h0 : ∀ o u, 0 ≤ N.S o u / N.n := fun o u => div_nonneg (N.nonneg o u) hn.le
  let m : Measure Arr := ∑ x : Site N × Site N, ENNReal.ofReal (N.S x.1 x.2 / N.n) • part β N x.1 x.2
  have hm : IsProbabilityMeasure m := ⟨by
    simp only [m, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => h0 x.1 x.2, Fintype.sum_prod_type]
    simp only [← Finset.sum_div, N.row, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, div_self hn.ne', ENNReal.ofReal_one]⟩
  refine ⟨⟨m, hm⟩, fun F hF => ?_⟩
  obtain ⟨B, hB⟩ := hF.2
  have hi : ∀ o u, Integrable F (part β N o u) := fun o u =>
    Integrable.of_bound hF.1.aestronglyMeasurable B (Eventually.of_forall hB)
  change ∫ r, F r ∂m = _
  rw [integral_finsetSum_measure fun x _ => (hi x.1 x.2).smul_measure ENNReal.ofReal_ne_top,
    Fintype.sum_prod_type]
  unfold rootMean avg
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (h0 o u), part_integral N o u hF, smul_eq_mul]
  ring

private theorem continuous_entry' (i j : ℕ) : Continuous fun r : Arr => entry r i j := by
  unfold entry
  split_ifs
  · exact continuous_subtype_val.comp (continuous_apply _)
  · exact continuous_subtype_val.comp (continuous_apply _)
  · exact continuous_const

theorem isClosed_psd : IsClosed {r | Psd r} := by
  have h : {r | Psd r} = ⋂ n : ℕ, ⋂ c : Fin n → ℝ,
      {r : Arr | 0 ≤ ∑ i, ∑ j, c i * c j * entry r i j} := by
    ext r; simp [Psd]
  rw [h]
  refine isClosed_iInter fun n => isClosed_iInter fun c => isClosed_le continuous_const ?_
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_const.mul (continuous_entry' i j)

private theorem overlap_symm (N : Network) (o : Site N) (τ τ' : Spin N) :
    siteOverlap N o τ τ' = siteOverlap N o τ' τ :=
  Finset.sum_congr rfl fun y _ => by ring

private theorem entry_local' (N : Network) (o : Site N) (σ : ℕ → Spin N) (i j : ℕ) :
    entry (localArray N o σ) i j = siteOverlap N o (σ i) (σ j) := by
  unfold entry
  rcases lt_trichotomy i j with h | h | h
  · rw [dite_eq_left h]; rfl
  · subst h
    rw [dite_eq_right (lt_irrefl _), dite_eq_right (lt_irrefl _), ← N.row o]
    exact Finset.sum_congr rfl fun y _ => by rw [signVal_sq, mul_one]
  · rw [dite_eq_right h.not_gt, dite_eq_left h, overlap_symm]; rfl

private theorem psd_local (N : Network) (o : Site N) (σ : ℕ → Spin N) : Psd (localArray N o σ) := by
  intro n c
  have h : ∑ i, ∑ j, c i * c j * entry (localArray N o σ) i j =
      ∑ y, N.S o y * (∑ i : Fin n, c i * signVal (σ i y)) ^ 2 := by
    simp only [entry_local', siteOverlap, Finset.mul_sum, sq, Finset.sum_mul]
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => Finset.univ) (by simp)]
    simp only [Finset.sum_comm (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Site N)))]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h]
  exact Finset.sum_nonneg fun y _ => mul_nonneg (N.nonneg o y) (sq_nonneg _)

theorem freeLaw_psd {N : Network} {K : ProbabilityMeasure Arr} (hK : IsFreeLaw β N K) :
    ∀ᵐ r ∂(K : Measure Arr), Psd r := by
  have hs : MeasurableSet {r : Arr | Psd r}ᶜ := isClosed_psd.measurableSet.compl
  have h1 := hK ({r : Arr | Psd r}ᶜ.indicator fun _ => 1) ⟨measurable_const.indicator hs, 1,
    fun r => by by_cases h : r ∈ {r : Arr | Psd r}ᶜ <;> simp [h]⟩
  have h2 : ∀ (o : Site N) (σ : ℕ → Spin N),
      ({r : Arr | Psd r}ᶜ.indicator (fun _ => (1 : ℝ))) (localArray N o σ) = 0 := fun o σ =>
    Set.indicator_of_notMem (fun h : localArray N o σ ∈ {r : Arr | Psd r}ᶜ => h (psd_local N o σ)) _
  simp only [h2, integral_zero, rootMean, mul_zero, Finset.sum_const_zero, avg, zero_div] at h1
  rw [integral_indicator_const _ hs, smul_eq_mul, mul_one] at h1
  rw [ae_iff]
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h1

theorem freeLaw_relabel {N : Network} {K : ProbabilityMeasure Arr} (hK : IsFreeLaw β N K)
    (π : Equiv.Perm ℕ) : (K : Measure Arr).map (relabel π) = K := by
  have hπ : Measurable (relabel π) := (continuous_relabel π).measurable
  haveI : IsFiniteMeasure ((K : Measure Arr).map (relabel π)) := Measure.isFiniteMeasure_map _ _
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
  have hF : boundedBorel F := ⟨F.continuous.measurable, ‖F‖, fun r => F.norm_coe_le_norm r⟩
  have hF' : boundedBorel fun r => F (relabel π r) :=
    ⟨hF.1.comp hπ, ‖F‖, fun r => F.norm_coe_le_norm (relabel π r)⟩
  rw [integral_map hπ.aemeasurable hF.1.aestronglyMeasurable, hK _ hF, hK _ hF']
  unfold rootMean
  refine congrArg (avg N) (funext fun o => Finset.sum_congr rfl fun u _ => ?_)
  refine congrArg _ (integral_congr_ae (Eventually.of_forall fun g => ?_))
  -- a permutation of the replicas preserves the product measure
  have hmap : (replicas β N (mask N u g) : Measure (ℕ → Spin N)).map (fun σ i => σ (π i)) =
      replicas β N (mask N u g) := by
    change (Measure.infinitePi fun _ : ℕ => (gibbsLaw β N (mask N u g) : Measure (Spin N))).map _ =
      Measure.infinitePi fun _ : ℕ => (gibbsLaw β N (mask N u g) : Measure (Spin N))
    refine (Measure.map_congr (Eventually.of_forall fun σ => funext fun i => ?_)).trans
      (Measure.infinitePi_map_piCongrLeft
        (fun _ : ℕ => (gibbsLaw β N (mask N u g) : Measure (Spin N))) π.symm)
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  have hσ : Measurable fun (σ : ℕ → Spin N) i => σ (π i) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  have hre : ∀ σ : ℕ → Spin N, relabel π (localArray N o σ) = localArray N o fun i => σ (π i) :=
    fun σ => by
      funext p
      unfold relabel
      split_ifs with h
      · rfl
      · exact Subtype.ext (overlap_symm N o _ _)
  simp only [hre]
  have hFl : Measurable fun σ : ℕ → Spin N => F (localArray N o σ) :=
    hF.1.comp (measurable_localArray N o)
  conv_rhs => rw [← hmap]
  exact (integral_map hσ.aemeasurable hFl.aestronglyMeasurable).symm

end SpinGlass.Cav
