-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimDefs

/-! The norms of independent samples as a function of the scalar products of different samples. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Cav

private theorem meas_entry (i j : ℕ) : Measurable fun r : Arr => entry r i j := by
  unfold entry
  split_ifs
  · exact measurable_subtype_coe.comp (measurable_pi_apply _)
  · exact measurable_subtype_coe.comp (measurable_pi_apply _)
  · exact measurable_const

/-- Twice the mean of `r_ij` over `j ∈ J` minus the mean of `r_jk` over `j, k ∈ J`. -/
private def form (r : Arr) (i : ℕ) (J : Finset ℕ) : ℝ :=
  if i ∈ J then 0 else
    2 / (J.card : ℝ) * ∑ j ∈ J, entry r i j - (∑ j ∈ J, ∑ k ∈ J, entry r j k) / (J.card : ℝ) ^ 2

private theorem meas_form (i : ℕ) (J : Finset ℕ) : Measurable fun r => form r i J := by
  unfold form
  split_ifs
  · exact measurable_const
  · exact (measurable_const.mul (Finset.measurable_sum _ fun j _ => meas_entry i j)).sub
      ((Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun k _ =>
        meas_entry j k).div_const _)

private theorem entry_arr {h : ℕ → Hil} (hh : ∀ i, ‖h i‖ ≤ 1) (i j : ℕ) :
    entry (arrOf h) i j = inner ℝ (h i) (h j) + if i = j then 1 - ‖h i‖ ^ 2 else 0 := by
  unfold entry
  rcases lt_trichotomy i j with hij | hij | hij
  · rw [dite_eq_left hij, arrOf_apply hh]; simp [hij.ne]
  · subst hij; simp
  · rw [dite_eq_right hij.not_gt, dite_eq_left hij, arrOf_apply hh, real_inner_comm]
    simp [hij.ne']

/-- The form as a square. -/
private theorem form_eq {h : ℕ → Hil} (hh : ∀ i, ‖h i‖ ≤ 1) {i : ℕ} {J : Finset ℕ} (hi : i ∉ J)
    (hJ : J.Nonempty) : form (arrOf h) i J = ‖h i‖ ^ 2 -
      ‖h i - (J.card : ℝ)⁻¹ • ∑ j ∈ J, h j‖ ^ 2 -
        (∑ j ∈ J, (1 - ‖h j‖ ^ 2)) / (J.card : ℝ) ^ 2 := by
  have hc : (J.card : ℝ) ≠ 0 := by exact_mod_cast hJ.card_pos.ne'
  have h1 : ∑ j ∈ J, entry (arrOf h) i j = inner ℝ (h i) (∑ j ∈ J, h j) := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij : i ≠ j := by rintro rfl; exact hi hj
    rw [entry_arr hh, ite_eq_right hij, add_zero]
  have h2 : ∑ j ∈ J, ∑ k ∈ J, entry (arrOf h) j k =
      ‖∑ j ∈ J, h j‖ ^ 2 + ∑ j ∈ J, (1 - ‖h j‖ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [inner_sum]
    simp only [entry_arr hh, Finset.sum_add_distrib, Finset.sum_ite_eq, hj, ite_true]
  unfold form
  rw [ite_eq_right hi, h1, h2, @norm_sub_sq_real, norm_smul, inner_smul_right, mul_pow,
    Real.norm_eq_abs, sq_abs]
  field_simp
  ring

private theorem form_le {h : ℕ → Hil} (hh : ∀ i, ‖h i‖ ≤ 1) (i : ℕ) (J : Finset ℕ) :
    form (arrOf h) i J ≤ ‖h i‖ ^ 2 := by
  by_cases hi : i ∈ J
  · unfold form; rw [ite_eq_left hi]; positivity
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · unfold form; simp
  · rw [form_eq hh hi hJ]
    have h1 : 0 ≤ (∑ j ∈ J, (1 - ‖h j‖ ^ 2)) / (J.card : ℝ) ^ 2 :=
      div_nonneg (Finset.sum_nonneg fun j _ => by
        have := hh j; nlinarith [norm_nonneg (h j)]) (sq_nonneg _)
    have h2 := sq_nonneg ‖h i - (J.card : ℝ)⁻¹ • ∑ j ∈ J, h j‖
    linarith

private theorem le_form {h : ℕ → Hil} (hh : ∀ i, ‖h i‖ ≤ 1) {i : ℕ} {J : Finset ℕ} (hi : i ∉ J)
    (hJ : J.Nonempty) {δ : ℝ} (hδ : ∀ j ∈ J, ‖h j - h i‖ ≤ δ) :
    ‖h i‖ ^ 2 - δ ^ 2 - 1 / (J.card : ℝ) ≤ form (arrOf h) i J := by
  have hc : (0 : ℝ) < J.card := by exact_mod_cast hJ.card_pos
  rw [form_eq hh hi hJ]
  have h1 : (∑ j ∈ J, (1 - ‖h j‖ ^ 2)) / (J.card : ℝ) ^ 2 ≤ 1 / (J.card : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hc, one_mul, sq]
    refine mul_le_mul_of_nonneg_right ?_ hc.le
    calc ∑ j ∈ J, (1 - ‖h j‖ ^ 2) ≤ ∑ _j ∈ J, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg ‖h j‖]
      _ = J.card := by simp
  have h2 : ‖h i - (J.card : ℝ)⁻¹ • ∑ j ∈ J, h j‖ ≤ δ := by
    have h3 : h i - (J.card : ℝ)⁻¹ • ∑ j ∈ J, h j =
        (J.card : ℝ)⁻¹ • ∑ j ∈ J, (h i - h j) := by
      rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    rw [h3, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc), inv_mul_le_iff₀ hc]
    calc ‖∑ j ∈ J, (h i - h j)‖ ≤ ∑ j ∈ J, ‖h i - h j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ J, δ := Finset.sum_le_sum fun j hj => by rw [norm_sub_rev]; exact hδ j hj
      _ = J.card * δ := by simp
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  linarith

/-- Independent samples return to every neighborhood of each of them. -/
private theorem returns (ν : ProbabilityMeasure Hil) :
    ∀ᵐ h ∂Measure.infinitePi (fun _ : ℕ => (ν : Measure Hil)), ∀ i, ∀ δ : ℝ, 0 < δ →
      {j | ‖h j - h i‖ < δ}.Infinite := by
  have hmp := fun i => measurePreserving_eval_infinitePi (fun _ : ℕ => (ν : Measure Hil)) i
  have h1 : ∀ᵐ h ∂Measure.infinitePi (fun _ : ℕ => (ν : Measure Hil)),
      ∀ U ∈ TopologicalSpace.countableBasis Hil, (ν : Measure Hil) U = 0 → ∀ i, h i ∉ U := by
    refine (ae_ball_iff (TopologicalSpace.countable_countableBasis Hil)).mpr fun U _ => ?_
    by_cases hU : (ν : Measure Hil) U = 0
    · have : ∀ᵐ h ∂Measure.infinitePi (fun _ : ℕ => (ν : Measure Hil)), ∀ i, h i ∉ U :=
        ae_all_iff.mpr fun i => (hmp i).quasiMeasurePreserving.ae
          (measure_eq_zero_iff_ae_notMem.mp hU)
      filter_upwards [this] with h hh _ using hh
    · exact Eventually.of_forall fun h h' => absurd h' hU
  have h2 : ∀ᵐ h ∂Measure.infinitePi (fun _ : ℕ => (ν : Measure Hil)),
      ∀ U ∈ TopologicalSpace.countableBasis Hil, (ν : Measure Hil) U ≠ 0 →
        ∃ᶠ j in atTop, h j ∈ U := by
    refine (ae_ball_iff (TopologicalSpace.countable_countableBasis Hil)).mpr fun U hUb => ?_
    by_cases hU : (ν : Measure Hil) U = 0
    · exact Eventually.of_forall fun h h' => absurd hU h'
    have hUm : MeasurableSet U :=
      (TopologicalSpace.isOpen_of_mem_countableBasis hUb).measurableSet
    let s : ℕ → Set (ℕ → Hil) := fun j => (fun h => h j) ⁻¹' U
    have hs : ∀ j, MeasurableSet (s j) := fun j => measurable_pi_apply j hUm
    have hind : iIndepFun (fun (j : ℕ) (h : ℕ → Hil) => h j)
        (Measure.infinitePi (fun _ : ℕ => (ν : Measure Hil))) :=
      iIndepFun_infinitePi (P := fun _ : ℕ => (ν : Measure Hil)) (X := fun _ x => x)
        fun _ => measurable_id
    have hset : iIndepSet s (Measure.infinitePi (fun _ : ℕ => (ν : Measure Hil))) :=
      (iIndepSet_iff_meas_biInter hs).mpr fun S =>
        hind.measure_inter_preimage_eq_mul S (sets := fun _ => U) fun _ _ => hUm
    have hmass : ∀ j, Measure.infinitePi (fun _ : ℕ => (ν : Measure Hil)) (s j) =
        (ν : Measure Hil) U := fun j => (hmp j).measure_preimage hUm.nullMeasurableSet
    have hlim := measure_limsup_eq_one hs hset (by
      simp only [hmass]
      exact ENNReal.tsum_const_eq_top_of_ne_zero hU)
    have hae := (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hs)).mpr hlim
    filter_upwards [hae] with h hh _
    exact mem_limsup_iff_frequently_mem.mp hh
  filter_upwards [h1, h2] with h hh1 hh2 i δ hδ
  obtain ⟨U, hUb, hiU, hUs⟩ := (TopologicalSpace.isBasis_countableBasis Hil).exists_subset_of_mem_open
    (Metric.mem_ball_self (x := h i) hδ) Metric.isOpen_ball
  have hU : (ν : Measure Hil) U ≠ 0 := fun h0 => hh1 U hUb h0 i hiU
  have h3 := Nat.frequently_atTop_iff_infinite.mp (hh2 U hUb hU)
  refine h3.mono fun j hj => ?_
  have := hUs hj
  rwa [Metric.mem_ball, dist_eq_norm] at this

theorem exists_norm : ∃ q : Arr → ℕ → ℝ, Measurable q ∧ ∀ ν : ProbabilityMeasure Hil,
    (∀ᵐ v ∂(ν : Measure Hil), ‖v‖ ≤ 1) →
    ∀ᵐ h ∂Measure.infinitePi (fun _ : ℕ => (ν : Measure Hil)), ∀ i, q (arrOf h) i = ‖h i‖ ^ 2 := by
  refine ⟨fun r i => ⨆ J : Finset ℕ, min (form r i J) 1, Measurable.of_eval fun i =>
    Measurable.iSup fun J => (meas_form i J).min measurable_const, fun ν hν => ?_⟩
  have hball : ∀ᵐ h ∂Measure.infinitePi (fun _ : ℕ => (ν : Measure Hil)), ∀ i, ‖h i‖ ≤ 1 :=
    ae_all_iff.mpr fun i => (measurePreserving_eval_infinitePi
      (fun _ : ℕ => (ν : Measure Hil)) i).quasiMeasurePreserving.ae hν
  filter_upwards [hball, returns ν] with h hh hr i
  have hbdd : BddAbove (Set.range fun J : Finset ℕ => min (form (arrOf h) i J) 1) :=
    ⟨1, by rintro _ ⟨J, rfl⟩; exact min_le_right _ _⟩
  refine le_antisymm (ciSup_le fun J => (min_le_left _ _).trans (form_le hh i J)) ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
  have hm0 : (0 : ℝ) < m := (div_pos two_pos hε).trans hm
  set δ := Real.sqrt (ε / 2) with hδ
  have hδ0 : 0 < δ := Real.sqrt_pos.mpr (half_pos hε)
  obtain ⟨J, hJs, hJc⟩ := ((hr i δ hδ0).diff (Set.finite_singleton i)).exists_subset_card_eq m
  have hJ : J.Nonempty := Finset.card_pos.mp (by rw [hJc]; exact_mod_cast hm0)
  have hi : i ∉ J := fun hi => (hJs hi).2 rfl
  have h1 := le_form hh hi hJ fun j hj => (hJs hj).1.le
  have h2 : 1 / (J.card : ℝ) ≤ ε / 2 := by
    rw [hJc, div_le_iff₀ hm0]
    rw [div_lt_iff₀ hε] at hm
    linarith
  have h3 : δ ^ 2 = ε / 2 := Real.sq_sqrt (half_pos hε).le
  have h4 : form (arrOf h) i J ≤ 1 :=
    (form_le hh i J).trans (pow_le_one₀ (norm_nonneg _) (hh i))
  have h5 := le_ciSup hbdd J
  rw [min_eq_left h4] at h5
  linarith

end SpinGlass.Cav
