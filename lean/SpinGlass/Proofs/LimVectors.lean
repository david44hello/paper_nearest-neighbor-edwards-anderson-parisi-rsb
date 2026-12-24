-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimFrame
public import SpinGlass.Proofs.LimEmp
public import SpinGlass.Proofs.LimNorm

/-! The law of the samples can be read off from their scalar products, up to an isometry. -/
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

private lemma entry_meas (i j : ℕ) : Measurable fun r : Arr => entry r i j := by
  unfold entry
  split_ifs
  · exact measurable_subtype_coe.comp (measurable_pi_apply _)
  · exact measurable_subtype_coe.comp (measurable_pi_apply _)
  · exact measurable_const

private lemma entry_arrOf {h : ℕ → Hil} (hh : ∀ i, ‖h i‖ ≤ 1) {i j : ℕ} (hij : i ≠ j) :
    entry (arrOf h) i j = inner ℝ (h i) (h j) := by
  unfold entry
  split_ifs with h1 h2
  · exact arrOf_apply hh ⟨(i, j), h1⟩
  · rw [arrOf_apply hh ⟨(j, i), h2⟩]
    exact real_inner_comm _ _
  · omega

private lemma emp_map (n : ℕ) (h : ℕ → Hil) {T : Hil → Hil} (hT : Measurable T) :
    (emp n h).map T = emp n fun i => T (h i) := by
  refine Subtype.ext (Measure.ext fun A hA => ?_)
  have h1 : ((emp n h).map T : Measure Hil) A = (emp n h : Measure Hil) (T ⁻¹' A) :=
    Measure.map_apply hT hA
  refine h1.trans ?_
  change (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (n + 1), Measure.dirac (h i)) (T ⁻¹' A) =
    (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (n + 1), Measure.dirac (T (h i))) A
  simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    Measure.dirac_apply' _ hA, Measure.dirac_apply' _ (hT hA)]
  rfl

private lemma emp_range (n : ℕ) (h : ℕ → Hil) :
    (emp n h : Measure Hil) (closure (Set.range h)) = 1 := by
  change (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (n + 1), Measure.dirac (h i))
    (closure (Set.range h)) = 1
  have h1 : ∀ i, Measure.dirac (h i) (closure (Set.range h)) = 1 := fun i =>
    Measure.dirac_apply_of_mem (subset_closure ⟨i, rfl⟩)
  simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, h1, Finset.sum_const,
    Finset.card_range, smul_eq_mul, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _)

/-- The limit of the empirical measures lives on the closure of the samples. -/
private lemma limit_range {ν : ProbabilityMeasure Hil} {h : ℕ → Hil}
    (hl : Tendsto (fun n => emp n h) atTop (𝓝 ν)) :
    ∀ᵐ x ∂(ν : Measure Hil), x ∈ closure (Set.range h) := by
  have h1 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hl
    (isClosed_closure (s := Set.range h))
  simp only [emp_range, limsup_const] at h1
  exact (prob_compl_eq_zero_iff isClosed_closure.measurableSet).mpr (le_antisymm prob_le_one h1)

theorem exists_vectors : ∃ V : Arr → ℕ → Hil, Measurable V ∧ ∀ ν : ProbabilityMeasure Hil,
    (∀ᵐ v ∂(ν : Measure Hil), ‖v‖ ≤ 1) →
    ∀ᵐ h ∂Measure.infinitePi (fun _ : ℕ => (ν : Measure Hil)), ∃ G₀ : ProbabilityMeasure Hil,
      Tendsto (fun n => emp n (V (arrOf h))) atTop (𝓝 G₀) ∧
      (∀ᵐ v ∂(G₀ : Measure Hil), ‖v‖ ≤ 1) ∧
      (Measure.infinitePi fun _ : ℕ => (G₀ : Measure Hil)).map arrOf =
        (Measure.infinitePi fun _ : ℕ => (ν : Measure Hil)).map arrOf := by
  obtain ⟨V₀, hV₀, hT⟩ := exists_frame
  obtain ⟨q, hq, hn⟩ := exists_norm
  let M : Arr → Matrices := fun r i j => if i = j then q r i else entry r i j
  have hM : Measurable M := Measurable.of_eval fun i => Measurable.of_eval fun j => by
    by_cases hij : i = j
    · simp only [M, if_pos hij]
      exact (measurable_pi_apply i).comp hq
    · simp only [M, if_neg hij]
      exact entry_meas i j
  refine ⟨fun r => V₀ (M r), hV₀.comp hM, fun ν hν => ?_⟩
  filter_upwards [iid_ae hν, hn ν hν, emp_tendsto ν] with h h1 h2 h3
  obtain ⟨T, hTi, hTx⟩ := hT h
  have hMh : M (arrOf h) = gram h := by
    funext i j
    by_cases hij : i = j
    · subst hij
      simp only [M, if_true, h2]
      exact (real_inner_self_eq_norm_sq _).symm
    · simp only [M, if_neg hij, entry_arrOf h1 hij]
      rfl
  have hV : V₀ (M (arrOf h)) = fun i => T (h i) := by
    rw [hMh]
    exact funext fun i => (hTi i).symm
  have hTm : Measurable T := T.continuous.measurable
  have hD := limit_range h3
  refine ⟨ν.map T, ?_, ?_, ?_⟩
  · simp only [hV, ← emp_map _ h hTm]
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h3 T.continuous
  · change ∀ᵐ v ∂(ν : Measure Hil).map T, ‖v‖ ≤ 1
    refine (ae_map_iff hTm.aemeasurable ball_meas).mpr ?_
    filter_upwards [hD, hν] with x hx hx1
    have h4 := hTx x hx x hx
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h4
    exact (le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h4)).trans hx1
  · change (Measure.infinitePi fun _ : ℕ => (ν : Measure Hil).map T).map arrOf = _
    have hs : Measurable fun (v : ℕ → Hil) (i : ℕ) => T (v i) :=
      Measurable.of_eval fun i => hTm.comp (measurable_pi_apply i)
    rw [← iid_map (ν : Measure Hil) hTm, Measure.map_map measurable_arrOf hs]
    refine Measure.map_congr ?_
    filter_upwards [iid_ae hD] with v hv
    funext p
    simp only [Function.comp_apply, arrOf, hTx _ (hv p.1.1) _ (hv p.1.2)]

end SpinGlass.Cav
