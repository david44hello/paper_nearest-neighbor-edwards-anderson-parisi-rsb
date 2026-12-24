-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimDefs
public import SpinGlass.Proofs.LimAe

/-! The identities of the model on the sphere, read off from the law of its array. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Cav

variable {β : ℝ} {μ : ProbabilityMeasure Level}

theorem model_ball {Q : Level} {p : ℝ → Measure (ℝ × ℝ)} {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] {G : Ω₁ → ProbabilityMeasure Hil} {Y : Ω₂ → Hil → ℝ}
    {G' : Ω₁ × Ω₂ → ProbabilityMeasure Hil} (M : SphereModel β Q p P₁ P₂ G Y G') :
    ∀ᵐ z ∂sampled (P₁.prod P₂) G', ∀ i, ‖z.2 i‖ ^ 2 = Q ∧ ‖z.2 i‖ ≤ 1 := by
  have h1 : ∀ᵐ z ∂P₁.prod P₂, ∀ᵐ v ∂(G' z : Measure Hil), ‖v‖ ^ 2 = Q := by
    filter_upwards [M.cavity, Measure.quasiMeasurePreserving_fst.ae M.sphere] with z hz hs
    rw [hz]
    exact (withDensity_absolutelyContinuous _ _).ae_le hs
  have hset : MeasurableSet {z : (Ω₁ × Ω₂) × (ℕ → Hil) | ∀ i, ‖z.2 i‖ ^ 2 = Q} := by
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => measurableSet_eq_fun ?_ measurable_const
    exact (((measurable_pi_apply i).comp measurable_snd).norm.pow_const 2)
  have h2 : ∀ᵐ z ∂sampled (P₁.prod P₂) G', ∀ i, ‖z.2 i‖ ^ 2 = Q :=
    ae_sampled M.measG' hset (by
        filter_upwards [h1] with z hz
        refine ae_all_iff.mpr fun i => ?_
        exact (measurePreserving_eval_infinitePi (fun _ : ℕ => (G' z : Measure Hil))
          i).quasiMeasurePreserving.ae hz)
  filter_upwards [h2] with z hz i
  refine ⟨hz i, ?_⟩
  have h3 := hz i
  have h4 := Q.2.2
  nlinarith [norm_nonneg (z.2 i)]

/-- Entries of the array of vectors in the unit ball. -/
theorem entry_arrOf {v : ℕ → Hil} (hv : ∀ i, ‖v i‖ ≤ 1) {i j : ℕ} (hij : i ≠ j) :
    entry (arrOf v) i j = gram v i j := by
  unfold entry gram
  rcases lt_or_gt_of_ne hij with h | h
  · rw [dite_eq_left h, arrOf_apply hv]
  · rw [dite_eq_right h.not_gt, dite_eq_left h, arrOf_apply hv, real_inner_comm]

theorem identities_of_model {Z : Type} [MeasurableSpace Z] {S : Measure (Z × (ℕ → Hil))}
    (h1 : S.map (fun z => arrOf z.2) = signedLaw μ) (hb : ∀ᵐ z ∂S, ∀ i, ‖z.2 i‖ ≤ 1)
    (h2 : ∀ n : ℕ, 1 ≤ n → ∀ (F : ({a : Pair // a.1.2 < n} → ℝ) → ℝ) (ψ : ℝ → ℝ),
      boundedBorel F → boundedBorel ψ →
      ∫ z, F (fun a => gram z.2 a.1.1.1 a.1.1.2) * ψ |gram z.2 0 n| ∂S =
        1 / (n : ℝ) * ((∫ z, F (fun a => gram z.2 a.1.1.1 a.1.1.2) ∂S) *
          ∫ q, ψ q ∂(μ : Measure Level)) +
        1 / (n : ℝ) * ∑ l ∈ Finset.Ico 1 n,
          ∫ z, F (fun a => gram z.2 a.1.1.1 a.1.1.2) * ψ |gram z.2 0 l| ∂S)
    (h3 : ∀ᵐ z ∂S, ∀ i j k : ℕ, i ≠ j → i ≠ k → j ≠ k →
      min |gram z.2 i j| |gram z.2 i k| ≤ |gram z.2 j k| ∧
      (gram z.2 i j ≠ 0 → gram z.2 i k ≠ 0 → gram z.2 j k ≠ 0 ∧
        SignType.sign (gram z.2 j k) =
          SignType.sign (gram z.2 i j) * SignType.sign (gram z.2 i k))) :
    (∀ n : ℕ, 1 ≤ n → ∀ (F : ({p : Pair // p.1.2 < n} → Set.Icc (-1 : ℝ) 1) → ℝ) (ψ : Level → ℝ),
      boundedBorel F → boundedBorel ψ →
      ∫ r, F (past n r) * ψ (magnitude (r (rowPair (n - 1)))) ∂(signedLaw μ : Measure Arr) =
        1 / (n : ℝ) * ((∫ r, F (past n r) ∂(signedLaw μ : Measure Arr)) *
          ∫ q, ψ q ∂(μ : Measure Level)) +
        1 / (n : ℝ) * ∑ l ∈ Finset.range (n - 1),
          ∫ r, F (past n r) * ψ (magnitude (r (rowPair l))) ∂(signedLaw μ : Measure Arr)) ∧
    ∀ᵐ r ∂(signedLaw μ : Measure Arr), ∀ i j k : ℕ, i ≠ j → i ≠ k → j ≠ k →
      min |entry r i j| |entry r i k| ≤ |entry r j k| ∧
      (entry r i j ≠ 0 → entry r i k ≠ 0 →
        SignType.sign (entry r j k) = SignType.sign (entry r i j) * SignType.sign (entry r i k)) := by
  have hm : Measurable fun z : Z × (ℕ → Hil) => arrOf z.2 := measurable_arrOf.comp measurable_snd
  have hmag : Measurable magnitude := by
    unfold magnitude
    exact (measurable_abs.comp measurable_subtype_coe).subtype_mk
  constructor
  · intro n hn F ψ hF hψ
    have hpast : Measurable (past n) := Measurable.of_eval fun p => measurable_pi_apply _
    let F' : ({a : Pair // a.1.2 < n} → ℝ) → ℝ := fun x =>
      F fun a => Set.projIcc (-1 : ℝ) 1 (by norm_num) (x a)
    let ψ' : ℝ → ℝ := fun x => ψ (Set.projIcc (0 : ℝ) 1 zero_le_one x)
    have hF' : boundedBorel F' := ⟨hF.1.comp (Measurable.of_eval fun a =>
      continuous_projIcc.measurable.comp (measurable_pi_apply a)), hF.2.choose,
      fun x => hF.2.choose_spec _⟩
    have hψ' : boundedBorel ψ' := ⟨hψ.1.comp continuous_projIcc.measurable, hψ.2.choose,
      fun x => hψ.2.choose_spec _⟩
    have e1 : ∀ z : Z × (ℕ → Hil), F' (fun a => gram z.2 a.1.1.1 a.1.1.2) = F (past n (arrOf z.2)) :=
      fun z => rfl
    have e2 : ∀ z : Z × (ℕ → Hil), (∀ i, ‖z.2 i‖ ≤ 1) → ∀ l, ψ' |gram z.2 0 (l + 1)| =
        ψ (magnitude (arrOf z.2 (rowPair l))) := fun z hz l => by
      refine congrArg ψ (Subtype.ext ?_)
      have h : (arrOf z.2 (rowPair l) : ℝ) = gram z.2 0 (l + 1) := arrOf_apply hz _
      have h' := (magnitude (arrOf z.2 (rowPair l))).2
      change _ = |(arrOf z.2 (rowPair l) : ℝ)|
      have h'' : |gram z.2 0 (l + 1)| ∈ Set.Icc (0 : ℝ) 1 := by rw [← h]; exact h'
      rw [Set.projIcc_of_mem zero_le_one h'', h]
    have hrow (l : ℕ) : ∫ r, F (past n r) * ψ (magnitude (r (rowPair l)))
        ∂(signedLaw μ : Measure Arr) =
          ∫ z, F' (fun a => gram z.2 a.1.1.1 a.1.1.2) * ψ' |gram z.2 0 (l + 1)| ∂S := by
      have hf : Measurable fun r : Arr => F (past n r) * ψ (magnitude (r (rowPair l))) :=
        (hF.1.comp hpast).mul (hψ.1.comp (hmag.comp (measurable_pi_apply _)))
      rw [← h1]
      refine (integral_map hm.aemeasurable hf.aestronglyMeasurable).trans ?_
      refine integral_congr_ae ?_
      filter_upwards [hb] with z hz
      rw [e1, e2 z hz]
    have hone : ∫ r, F (past n r) ∂(signedLaw μ : Measure Arr) =
        ∫ z, F' (fun a => gram z.2 a.1.1.1 a.1.1.2) ∂S := by
      have hf : Measurable fun r : Arr => F (past n r) := hF.1.comp hpast
      rw [← h1]
      exact integral_map hm.aemeasurable hf.aestronglyMeasurable
    have hq : ∫ q, ψ q ∂(μ : Measure Level) = ∫ q : Level, ψ' q ∂(μ : Measure Level) := by
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      exact congrArg ψ (Set.projIcc_val zero_le_one q).symm
    have h := h2 n hn F' ψ' hF' hψ'
    rw [hrow, hone, hq, Nat.sub_add_cancel hn, h]
    congr 2
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hrow, add_comm 1 l]
  · rw [← h1]
    have hset : MeasurableSet {r : Arr | ∀ i j k : ℕ, i ≠ j → i ≠ k → j ≠ k →
        min |entry r i j| |entry r i k| ≤ |entry r j k| ∧
        (entry r i j ≠ 0 → entry r i k ≠ 0 → SignType.sign (entry r j k) =
          SignType.sign (entry r i j) * SignType.sign (entry r i k))} := by
      have he : ∀ i j : ℕ, Measurable fun r : Arr => entry r i j := fun i j => by
        unfold entry
        split_ifs
        · exact measurable_subtype_coe.comp (measurable_pi_apply _)
        · exact measurable_subtype_coe.comp (measurable_pi_apply _)
        · exact measurable_const
      letI : MeasurableSpace SignType := ⊤
      haveI : DiscreteMeasurableSpace SignType := ⟨fun _ => trivial⟩
      have hs : Measurable (SignType.sign : ℝ → SignType) := by
        have : (SignType.sign : ℝ → SignType) = fun x => if 0 < x then 1 else if x < 0 then -1 else 0 := by
          funext x; rfl
        rw [this]
        exact Measurable.ite measurableSet_Ioi measurable_const
          (Measurable.ite measurableSet_Iio measurable_const measurable_const)
      simp only [Set.ofPred_forall, Set.ofPred_and]
      refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun k =>
        MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
        MeasurableSet.inter ?_ ?_
      · exact measurableSet_le ((measurable_abs.comp (he i j)).min (measurable_abs.comp (he i k)))
          (measurable_abs.comp (he j k))
      · have ha : MeasurableSet {r : Arr | entry r i j ≠ 0} :=
          (he i j) (measurableSet_singleton 0).compl
        have hb' : MeasurableSet {r : Arr | entry r i k ≠ 0} :=
          (he i k) (measurableSet_singleton 0).compl
        have hc : MeasurableSet {r : Arr | SignType.sign (entry r j k) =
            SignType.sign (entry r i j) * SignType.sign (entry r i k)} :=
          measurableSet_eq_fun (hs.comp (he j k))
            ((measurable_of_countable fun x : SignType × SignType => x.1 * x.2).comp
              ((hs.comp (he i j)).prodMk (hs.comp (he i k))))
        have e : {r : Arr | entry r i j ≠ 0 → entry r i k ≠ 0 → SignType.sign (entry r j k) =
            SignType.sign (entry r i j) * SignType.sign (entry r i k)} =
            {r : Arr | entry r i j ≠ 0}ᶜ ∪ ({r : Arr | entry r i k ≠ 0}ᶜ ∪
              {r : Arr | SignType.sign (entry r j k) =
                SignType.sign (entry r i j) * SignType.sign (entry r i k)}) := by
          ext r
          simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff]
          tauto
        rw [e]
        exact ha.compl.union (hb'.compl.union hc)
    refine (ae_map_iff hm.aemeasurable hset).mpr ?_
    filter_upwards [hb, h3] with z hz h i j k hij hik hjk
    rw [entry_arrOf hz hij, entry_arrOf hz hik, entry_arrOf hz hjk]
    exact ⟨(h i j k hij hik hjk).1, fun h4 h5 => ((h i j k hij hik hjk).2 h4 h5).2⟩

end SpinGlass.Cav
