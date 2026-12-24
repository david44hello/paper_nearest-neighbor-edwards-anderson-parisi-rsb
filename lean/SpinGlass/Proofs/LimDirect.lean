-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimVectors
public import SpinGlass.Proofs.LimLim
public import SpinGlass.Proofs.SphSample

/-! The directing measure of an exchangeable array. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Cav

/-- Independent samples, mapped one by one, are independent samples from the image. -/
private lemma iid_map {A E : Type} [MeasurableSpace A] [MeasurableSpace E] (η : Measure A)
    [IsProbabilityMeasure η] {f : A → E} (hf : Measurable f) :
    (Measure.infinitePi fun _ : ℕ => η).map (fun h i => f (h i)) =
      Measure.infinitePi fun _ : ℕ => η.map f := by
  have hm : Measurable fun (h : ℕ → A) (i : ℕ) => f (h i) :=
    Measurable.of_eval fun i => hf.comp (measurable_pi_apply i)
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  have h1 : (fun (h : ℕ → A) (i : ℕ) => f (h i)) ⁻¹' (s : Set ℕ).pi t =
      (s : Set ℕ).pi fun i => f ⁻¹' t i := rfl
  rw [h1, Measure.infinitePi_pi _ fun i _ => hf (ht i)]
  exact Finset.prod_congr rfl fun i _ => (Measure.map_apply hf (ht i)).symm

private lemma iid_ae {A : Type} [MeasurableSpace A] {η : Measure A} [IsProbabilityMeasure η]
    {q : A → Prop} (h : ∀ᵐ x ∂η, q x) :
    ∀ᵐ v ∂Measure.infinitePi (fun _ : ℕ => η), ∀ i, q (v i) :=
  ae_all_iff.mpr fun i =>
    (measurePreserving_eval_infinitePi (fun _ : ℕ => η) i).quasiMeasurePreserving.ae h

private lemma ball_meas : MeasurableSet {v : Hil | ‖v‖ ≤ 1} :=
  (isClosed_le continuous_norm continuous_const).measurableSet

/-- The matrix of an array with unit diagonal. -/
private def mat (r : Arr) : Matrices := fun i j => entry r i j

private lemma mat_meas : Measurable mat := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  unfold mat entry
  split_ifs
  · exact measurable_subtype_coe.comp (measurable_pi_apply _)
  · exact measurable_subtype_coe.comp (measurable_pi_apply _)
  · exact measurable_const

/-- The array above the diagonal of a matrix, cut off to `[-1,1]`. -/
private def upper (R : Matrices) : Arr :=
  fun p => Set.projIcc (-1 : ℝ) 1 (by norm_num) (R p.1.1 p.1.2)

private lemma upper_meas : Measurable upper := by
  refine Measurable.of_eval fun p => ?_
  exact continuous_projIcc.measurable.comp
    ((measurable_pi_apply p.1.2).comp (measurable_pi_apply p.1.1))

private lemma upper_mat (r : Arr) : upper (mat r) = r := by
  funext p
  have h : mat r p.1.1 p.1.2 = r p := by
    unfold mat entry
    rw [dif_pos p.2]
  rw [upper, h]
  exact Set.projIcc_val _ _

/-- A law of matrices with unit diagonal from one i.i.d. sequence of vectors and numbers. -/
private lemma one_law (κ : Measure Matrices) (η : ProbabilityMeasure (Hil × ℝ≥0))
    (hη : κ = (Measure.infinitePi fun _ : ℕ => (η : Measure (Hil × ℝ≥0))).map
      fun h i j => gram (fun l => (h l).1) i j + if i = j then ((h i).2 : ℝ) else 0)
    (hd : ∀ᵐ R ∂κ, ∀ i, R i i = 1) : ∃ ν : ProbabilityMeasure Hil,
      (∀ᵐ v ∂(ν : Measure Hil), ‖v‖ ≤ 1) ∧
      κ.map upper = (Measure.infinitePi fun _ : ℕ => (ν : Measure Hil)).map arrOf := by
  have hfst : Measurable fun (h : ℕ → Hil × ℝ≥0) (l : ℕ) => (h l).1 :=
    Measurable.of_eval fun l => measurable_fst.comp (measurable_pi_apply l)
  have hm : Measurable fun (h : ℕ → Hil × ℝ≥0) (i j : ℕ) =>
      gram (fun l => (h l).1) i j + if i = j then ((h i).2 : ℝ) else 0 := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => Measurable.add ?_ ?_
    · exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (Sph.measurable_gram.comp hfst))
    · split_ifs
      · exact measurable_subtype_coe.comp (measurable_snd.comp (measurable_pi_apply i))
      · exact measurable_const
  refine ⟨η.map Prod.fst, ?_, ?_⟩
  · change ∀ᵐ v ∂(η : Measure (Hil × ℝ≥0)).map Prod.fst, ‖v‖ ≤ 1
    refine (ae_map_iff measurable_fst.aemeasurable ball_meas).mpr ?_
    rw [← (measurePreserving_eval_infinitePi (fun _ : ℕ => (η : Measure (Hil × ℝ≥0))) 0).map_eq]
    have he : Measurable (Function.eval 0 : (ℕ → Hil × ℝ≥0) → Hil × ℝ≥0) := measurable_pi_apply 0
    refine (ae_map_iff he.aemeasurable (measurable_fst ball_meas)).mpr ?_
    rw [hη] at hd
    filter_upwards [ae_of_ae_map hm.aemeasurable hd] with h hh
    have h1 := hh 0
    simp only [if_true, gram] at h1
    rw [real_inner_self_eq_norm_sq] at h1
    have h2 : (0 : ℝ) ≤ (h 0).2 := (h 0).2.2
    change ‖(h 0).1‖ ≤ 1
    nlinarith [norm_nonneg (h 0).1]
  · change _ = (Measure.infinitePi fun _ : ℕ => (η : Measure (Hil × ℝ≥0)).map Prod.fst).map arrOf
    rw [← iid_map (η : Measure (Hil × ℝ≥0)) measurable_fst, hη, Measure.map_map upper_meas hm,
      Measure.map_map measurable_arrOf hfst]
    congr 1
    funext h p
    have hp : p.1.1 ≠ p.1.2 := p.2.ne
    simp only [Function.comp_apply, upper, arrOf, if_neg hp, add_zero, gram]

theorem exists_directing (C : Cited) (L : ProbabilityMeasure Arr)
    (hL : GramDeFinetti ((L : Measure Arr).map fun r i j => entry r i j)) :
    ∃ G : Arr → ProbabilityMeasure Hil, Measurable G ∧
      (∀ᵐ r ∂(L : Measure Arr), ∀ᵐ v ∂(G r : Measure Hil), ‖v‖ ≤ 1) ∧
      ∀ F : Arr → ℝ, boundedBorel F →
        ∫ r, F r ∂(L : Measure Arr) = ∫ z, F (arrOf z.2) ∂sampled (L : Measure Arr) G := by
  obtain ⟨V, hV, hVν⟩ := exists_vectors
  obtain ⟨Φ, hΦ, hΦG⟩ := exists_limit
  let G : Arr → ProbabilityMeasure Hil := fun r => Φ (V r)
  have hG : Measurable G := hΦ.comp hV
  have hLp : IsProbabilityMeasure ((L : Measure Arr).map mat) :=
    (Measure.isProbabilityMeasure_map_iff mat_meas.aemeasurable).mpr inferInstance
  obtain ⟨Ω, mΩ, P, hP, K, hK, hη⟩ := C.dovbyshSudakov ((L : Measure Arr).map mat) hL
  have hKm : Measurable fun u => (K u).map upper :=
    (Measure.measurable_map _ upper_meas).comp K.measurable
  -- the law `L` as a mixture
  have hmix : (L : Measure Arr) = P.bind fun u => (K u).map upper := by
    have h1 : (L : Measure Arr) = ((L : Measure Arr).map mat).map upper := by
      rw [Measure.map_map upper_meas mat_meas]
      have h2 : upper ∘ mat = id := funext upper_mat
      rw [h2, Measure.map_id]
    refine Measure.ext fun A hA => ?_
    rw [h1, Measure.map_apply upper_meas hA, hK, Measure.bind_apply (upper_meas hA)
      K.measurable.aemeasurable, Measure.bind_apply hA hKm.aemeasurable]
    exact lintegral_congr fun u => (Measure.map_apply upper_meas hA).symm
  have hdiag : ∀ᵐ u ∂P, ∀ᵐ R ∂K u, ∀ i, R i i = 1 := by
    have h1 : ∀ᵐ R ∂(L : Measure Arr).map mat, ∀ i, R i i = 1 := by
      refine ae_all_iff.mpr fun i => (ae_map_iff mat_meas.aemeasurable (measurableSet_eq_fun
        ((measurable_pi_apply i).comp (measurable_pi_apply i)) measurable_const)).mpr ?_
      exact ae_of_all _ fun r => by simp [mat, entry]
    rw [hK] at h1
    exact Measure.ae_ae_of_ae_bind K.measurable.aemeasurable h1
  -- the law of the array of samples from `G r`
  let Λ : Arr → Measure Arr := fun r =>
    (Measure.infinitePi fun _ : ℕ => (G r : Measure Hil)).map arrOf
  have hΛ : Measurable Λ :=
    (Measure.measurable_map _ measurable_arrOf).comp (measurable_iid hG)
  have hmass : Measurable fun r => (G r : Measure Hil) {v : Hil | ‖v‖ ≤ 1}ᶜ :=
    (Measure.measurable_coe ball_meas.compl).comp (measurable_subtype_coe.comp hG)
  have hu : ∀ᵐ u ∂P, (∫⁻ r, (G r : Measure Hil) {v : Hil | ‖v‖ ≤ 1}ᶜ ∂(K u).map upper = 0) ∧
      ∀ A, MeasurableSet A → ∫⁻ r, Λ r A ∂(K u).map upper = (K u).map upper A := by
    filter_upwards [hdiag] with u hd
    obtain ⟨η, hη⟩ := hη u
    obtain ⟨ν, hν, hlaw⟩ := one_law (K u) η hη hd
    have h1 : ∀ᵐ h ∂Measure.infinitePi (fun _ : ℕ => (ν : Measure Hil)),
        (G (arrOf h) : Measure Hil) {v : Hil | ‖v‖ ≤ 1}ᶜ = 0 ∧
          Λ (arrOf h) = (K u).map upper := by
      filter_upwards [hVν ν hν] with h hh
      obtain ⟨G₀, h2, h3, h4⟩ := hh
      have h5 : G (arrOf h) = G₀ := hΦG _ _ h3 h2
      refine ⟨?_, ?_⟩
      · rw [h5]
        exact ae_iff.mp h3
      · simp only [Λ, h5]
        rw [h4, hlaw]
    constructor
    · rw [hlaw, lintegral_map hmass measurable_arrOf]
      exact (lintegral_congr_ae (h1.mono fun h hh => hh.1)).trans lintegral_zero
    · intro A hA
      have h2 : Measurable fun r => Λ r A := (Measure.measurable_coe hA).comp hΛ
      calc ∫⁻ r, Λ r A ∂(K u).map upper
          = ∫⁻ h, Λ (arrOf h) A ∂Measure.infinitePi (fun _ : ℕ => (ν : Measure Hil)) := by
            rw [hlaw, lintegral_map h2 measurable_arrOf]
        _ = ∫⁻ _h, (K u).map upper A ∂Measure.infinitePi (fun _ : ℕ => (ν : Measure Hil)) :=
            lintegral_congr_ae (h1.mono fun h hh => by simp only [hh.2])
        _ = (K u).map upper A := by rw [lintegral_const, measure_univ, mul_one]
  refine ⟨G, hG, ?_, fun F hF => ?_⟩
  · have h1 : ∫⁻ r, (G r : Measure Hil) {v : Hil | ‖v‖ ≤ 1}ᶜ ∂(L : Measure Arr) = 0 := by
      rw [hmix, Measure.lintegral_bind hKm.aemeasurable hmass.aemeasurable]
      exact (lintegral_congr_ae (hu.mono fun u h => h.1)).trans lintegral_zero
    filter_upwards [(lintegral_eq_zero_iff hmass).mp h1] with r hr
    exact ae_iff.mpr hr
  · have hs : Measurable fun z : Arr × (ℕ → Hil) => arrOf z.2 :=
      measurable_arrOf.comp measurable_snd
    have h1 : (sampled (L : Measure Arr) G).map (fun z => arrOf z.2) = L := by
      refine Measure.ext fun A hA => ?_
      have hk : Measurable fun r => (Measure.infinitePi fun _ : ℕ => (G r : Measure Hil)).map
          (Prod.mk r) := by
        have h2 : Measurable fun x : Arr × (ℕ → Hil) => x := measurable_id
        refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
        have h3 : ∀ r, (Measure.infinitePi fun _ : ℕ => (G r : Measure Hil)).map (Prod.mk r) B =
            (Measure.infinitePi fun _ : ℕ => (G r : Measure Hil)) (Prod.mk r ⁻¹' B) := fun r =>
          Measure.map_apply measurable_prodMk_left hB
        simp only [h3]
        let κ : Kernel Arr (ℕ → Hil) := ⟨_, measurable_iid hG⟩
        have hκ : IsMarkovKernel κ := ⟨fun r => inferInstanceAs (IsProbabilityMeasure
          (Measure.infinitePi fun _ : ℕ => (G r : Measure Hil)))⟩
        exact Kernel.measurable_kernel_prodMk_left (κ := κ) hB
      rw [Measure.map_apply hs hA, sampled, Measure.bind_apply (hs hA) hk.aemeasurable]
      have h2 : ∀ r, (Measure.infinitePi fun _ : ℕ => (G r : Measure Hil)).map (Prod.mk r)
          ((fun z : Arr × (ℕ → Hil) => arrOf z.2) ⁻¹' A) = Λ r A := fun r => by
        rw [Measure.map_apply measurable_prodMk_left (hs hA), Measure.map_apply measurable_arrOf hA]
        rfl
      simp only [h2]
      have h3 : Measurable fun r => Λ r A := (Measure.measurable_coe hA).comp hΛ
      calc ∫⁻ r, Λ r A ∂(L : Measure Arr)
          = ∫⁻ u, ∫⁻ r, Λ r A ∂(K u).map upper ∂P := by
            rw [hmix, Measure.lintegral_bind hKm.aemeasurable h3.aemeasurable]
        _ = ∫⁻ u, (K u).map upper A ∂P := lintegral_congr_ae (hu.mono fun u h => h.2 A hA)
        _ = (L : Measure Arr) A := by rw [hmix, Measure.bind_apply hA hKm.aemeasurable]
    conv_lhs => rw [← h1]
    exact integral_map hs.aemeasurable hF.1.aestronglyMeasurable

end SpinGlass.Cav
