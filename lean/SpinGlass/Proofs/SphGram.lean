-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.SphSample

/-! The overlap array of a sphere model. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Sph

variable {β Q : ℝ} {p : ℝ → Measure (ℝ × ℝ)} {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁]
  [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁]
  [IsProbabilityMeasure P₂] {G : Ω₁ → ProbabilityMeasure Hil} {Y : Ω₂ → Hil → ℝ}
  {G' : Ω₁ × Ω₂ → ProbabilityMeasure Hil}


/-- Almost every sample lies on the sphere. -/
private lemma sample_sphere (M : SphereModel β Q p P₁ P₂ G Y G') (i : ℕ) :
    ∀ᵐ z ∂sampled (P₁.prod P₂) G', ‖z.2 i‖ ^ 2 = Q := by
  let A : Set Hil := {v | ‖v‖ ^ 2 ≠ Q}
  have hA : MeasurableSet A :=
    (measurableSet_eq_fun (measurable_norm.pow_const 2) measurable_const).compl
  have h1 : ∀ᵐ z ∂P₁.prod P₂, (G' z : Measure Hil) A = 0 := by
    filter_upwards [M.cavity, Measure.quasiMeasurePreserving_fst.ae M.sphere] with z hz hs
    rw [hz]
    exact withDensity_absolutelyContinuous _ _ (ae_iff.mp hs)
  let Φ : (Ω₁ × Ω₂) → (Fin (i + 1) → Hil) → ℝ≥0∞ := fun _ v => A.indicator 1 (v (Fin.last i))
  have hind : Measurable (A.indicator (1 : Hil → ℝ≥0∞)) := measurable_one.indicator hA
  have hΦ : Measurable (Function.uncurry Φ) :=
    hind.comp ((measurable_pi_apply (Fin.last i)).comp measurable_snd)
  have h2 := lintegral_sampled (P := P₁.prod P₂) M.measG' (i + 1) hΦ
  have h3 : ∫⁻ x, ∫⁻ v, Φ x v ∂Measure.pi (fun _ : Fin (i + 1) => (G' x : Measure Hil))
      ∂P₁.prod P₂ = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [h1] with x hx
    have h4 := (measurePreserving_eval (fun _ : Fin (i + 1) => (G' x : Measure Hil))
      (Fin.last i)).lintegral_comp hind
    refine h4.trans ?_
    rw [lintegral_indicator_one hA, hx]
  rw [h3] at h2
  have hm : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => Φ z.1 fun k => z.2 k :=
    hind.comp ((measurable_pi_apply i).comp measurable_snd)
  filter_upwards [(lintegral_eq_zero_iff hm).mp h2] with z hz
  by_contra hne
  have h5 : A.indicator (1 : Hil → ℝ≥0∞) (z.2 i) = 1 := Set.indicator_of_mem (s := A) hne _
  exact one_ne_zero (h5.symm.trans hz)

/-- Two vectors on the sphere with extreme product are equal or opposite. -/
private lemma extreme {v w : Hil} (hv : ‖v‖ ^ 2 = Q) (hw : ‖w‖ ^ 2 = Q)
    (h : |inner ℝ v w| = Q) (x : Hil) : |inner ℝ v x| = |inner ℝ w x| := by
  rcases eq_or_eq_neg_of_abs_eq h with h | h
  · have h1 := norm_sub_sq_real v w
    rw [hv, hw, h] at h1
    have h2 : ‖v - w‖ = 0 := by nlinarith [norm_nonneg (v - w)]
    rw [sub_eq_zero.mp (norm_eq_zero.mp h2)]
  · have h1 := norm_add_sq_real v w
    rw [hv, hw, h] at h1
    have h2 : ‖v + w‖ = 0 := by nlinarith [norm_nonneg (v + w)]
    rw [eq_neg_of_add_eq_zero_left (norm_eq_zero.mp h2), inner_neg_left, abs_neg]

private lemma entry_meas (i j : ℕ) : Measurable fun R : Matrices => R i j :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

theorem overlaps_of_model (hQ : 0 < Q) (M : SphereModel β Q p P₁ P₂ G Y G') :
    Overlaps Q ((sampled (P₁.prod P₂) G').map fun z => gram z.2) := by
  have hprob := sampled_prob (P := P₁.prod P₂) M.measG'
  have hg : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => gram z.2 :=
    measurable_gram.comp measurable_snd
  have hs : ∀ᵐ z ∂sampled (P₁.prod P₂) G', ∀ i, ‖z.2 i‖ ^ 2 = Q :=
    ae_all_iff.mpr (sample_sphere M)
  refine ⟨(Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr hprob, ?_, ?_, ?_, ?_, ?_⟩
  · refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => (ae_map_iff hg.aemeasurable
      (measurableSet_eq_fun (entry_meas i j) (entry_meas j i))).mpr ?_
    exact ae_of_all _ fun z => real_inner_comm _ _
  · refine ae_all_iff.mpr fun i => (ae_map_iff hg.aemeasurable
      (measurableSet_eq_fun (entry_meas i i) measurable_const)).mpr ?_
    filter_upwards [hs] with z hz
    exact (real_inner_self_eq_norm_sq _).trans (hz i)
  · refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => (ae_map_iff hg.aemeasurable
      (measurableSet_le (entry_meas i j).abs measurable_const)).mpr ?_
    filter_upwards [hs] with z hz
    refine (abs_real_inner_le_norm _ _).trans ?_
    nlinarith [hz i, hz j, sq_nonneg (‖z.2 i‖ - ‖z.2 j‖)]
  · refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr fun k =>
      (ae_map_iff hg.aemeasurable ?_).mpr ?_
    · have h1 : {R : Matrices | |R i j| = Q → |R i k| = |R j k|} =
          {R : Matrices | |R i j| = Q}ᶜ ∪ {R : Matrices | |R i k| = |R j k|} := by
        ext R
        exact imp_iff_not_or
      rw [h1]
      exact (measurableSet_eq_fun (entry_meas i j).abs measurable_const).compl.union
        (measurableSet_eq_fun (entry_meas i k).abs (entry_meas j k).abs)
    · filter_upwards [hs] with z hz h
      exact extreme (hz i) (hz j) h _
  · intro σ
    have hσ : Measurable fun (R : Matrices) (i j : ℕ) => R (σ i) (σ j) :=
      Measurable.of_eval fun i => Measurable.of_eval fun j => entry_meas _ _
    have hσ' : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => (z.1, fun k => z.2 (σ k)) :=
      measurable_fst.prodMk (Measurable.of_eval fun k =>
        (measurable_pi_apply (σ k)).comp measurable_snd)
    rw [Measure.map_map hσ hg]
    have h1 := congrArg (Measure.map fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => gram z.2)
      (sampled_perm (P := P₁.prod P₂) M.measG' σ)
    rw [Measure.map_map hg hσ'] at h1
    exact h1

end SpinGlass.Sph
