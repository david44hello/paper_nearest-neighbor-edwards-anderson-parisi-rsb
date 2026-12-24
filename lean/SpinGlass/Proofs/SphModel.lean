-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.SphUnique
public import SpinGlass.Proofs.SphGlue
public import SpinGlass.Proofs.SphBrown

/-! The scalar process on a given Brownian motion. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Sph

variable {β : ℝ} {μ : ProbabilityMeasure Level} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} {X : ℝ → Ω → ℝ}


omit [MeasurableSpace Ω] in
private lemma hist_meas {W : ℝ≥0 → Ω → ℝ} {s : ℝ} {r : ℝ≥0} (h : (r : ℝ) ≤ s) :
    Measurable[hist W s] (W r) :=
  Measurable.of_comap_le (le_iSup (fun r : {r : ℝ≥0 // (r : ℝ) ≤ s} =>
    MeasurableSpace.comap (W r) inferInstance) ⟨r, h⟩)

private lemma hist_le {W : ℝ≥0 → Ω → ℝ} (hm : ∀ t, Measurable (W t)) (s : ℝ) :
    hist W s ≤ ‹MeasurableSpace Ω› :=
  iSup_le fun r => (hm r).comap_le

theorem Model.solves (M : Model β μ P W X) : Solves P β μ W X :=
  solves_iff.mpr ⟨fun t => (M.measX t).aemeasurable, ae_of_all _ M.flow⟩

private lemma path_cont {W : ℝ≥0 → Ω → ℝ} (hc : ∀ ω, Continuous fun t => W t ω) (β : ℝ) (ω : Ω) :
    ContinuousOn (fun t : ℝ => β * W t.toNNReal ω) (Set.Icc 0 1) :=
  (continuous_const.mul ((hc ω).comp continuous_real_toNNReal)).continuousOn

private lemma flow_adapted (C : Cited) (hβ : 0 < β) (hc : ∀ ω, Continuous fun t => W t ω)
    (hX : ∀ ω, Flow (drift β μ) (fun t => β * W t.toNNReal ω) (fun t => X t ω)) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : Measurable[hist W t] (X t) := by
  obtain ⟨g, hg, hl⟩ := flow_approx (drift_ok C hβ μ) ht
  have hlim : Tendsto (fun (N : ℕ) ω => g N fun k =>
      β * W (t * (min k (N + 1) : ℕ) / (N + 1)).toNNReal ω) atTop (𝓝 (X t)) :=
    tendsto_pi_nhds.mpr fun ω => hl _ _ (path_cont hc β ω) (hX ω)
  refine @measurable_of_tendsto_metrizable Ω ℝ (hist W t) _ _ _ _ _ _ (fun N => ?_) hlim
  refine (hg N).measurable.comp ?_
  refine @Measurable.of_eval _ _ _ (hist W t) _ _ fun k => ?_
  refine Measurable.const_mul (hist_meas ?_) β
  have h0 : (0 : ℝ) < N + 1 := by positivity
  have h1 : ((min k (N + 1) : ℕ) : ℝ) ≤ N + 1 := by exact_mod_cast min_le_right _ _
  have h2 : (0 : ℝ) ≤ (min k (N + 1) : ℕ) := Nat.cast_nonneg _
  rw [Real.coe_toNNReal _ (div_nonneg (mul_nonneg ht.1 h2) h0.le), div_le_iff₀ h0]
  exact mul_le_mul_of_nonneg_left h1 ht.1

theorem exists_flow (C : Cited) (hβ : 0 < β) (μ : ProbabilityMeasure Level)
    (hW : IsBrownianReal W P) (hm : ∀ t, Measurable (W t))
    (hc : ∀ ω, Continuous fun t => W t ω) : ∃ X, Model β μ P W X := by
  classical
  choose x hx using fun ω => flow_exists (drift_ok C hβ μ) (path_cont hc β ω)
  let X : ℝ → Ω → ℝ := fun t ω => if t ∈ Set.Icc (0 : ℝ) 1 then x ω t else 0
  have hXx : ∀ ω, ∀ t ∈ Set.Icc (0 : ℝ) 1, X t ω = x ω t := fun ω t ht => if_pos ht
  have hX : ∀ ω, Flow (drift β μ) (fun t => β * W t.toNNReal ω) (fun t => X t ω) := fun ω => by
    refine ⟨(hx ω).1.congr (hXx ω), fun t ht => ?_⟩
    have h := (hx ω).2 t ht
    simp only [hXx ω t ht]
    rw [h]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le ht.1] at hs
    simp only [hXx ω s ⟨hs.1, hs.2.trans ht.2⟩]
  have ha : ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable[hist W t] (X t) := fun t ht =>
    flow_adapted C hβ hc hX ht
  refine ⟨X, hW, hm, hc, fun t => ?_, ha, hX⟩
  by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
  · exact (ha t ht).mono (hist_le hm t) le_rfl
  · have : X t = fun _ => 0 := funext fun ω => if_neg ht
    rw [this]
    exact measurable_const

theorem Model.neg (C : Cited) (hβ : 0 < β) (M : Model β μ P W X) :
    Model β μ P (fun t ω => -W t ω) (fun t ω => -X t ω) where
  brown := M.brown.neg
  measW t := (M.measW t).neg
  contW ω := (M.contW ω).neg
  measX t := (M.measX t).neg
  adapted t ht := by
    have hle : hist W t ≤ hist (fun t ω => -W t ω) t := iSup_le fun r => by
      have h : Measurable[hist (fun t ω => -W t ω) t] fun ω => -(-W r ω) :=
        Measurable.neg (hist_meas (W := fun t ω => -W t ω) r.2)
      simp only [neg_neg] at h
      exact h.comap_le
    exact Measurable.neg ((M.adapted t ht).mono hle le_rfl)
  flow ω := by
    refine ⟨(M.flow ω).1.neg, fun t ht => ?_⟩
    have h := (M.flow ω).2 t ht
    simp only at h ⊢
    rw [h, neg_add, ← mul_neg, ← intervalIntegral.integral_neg]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le ht.1] at hs
    simp only [drift, slopeU_odd C hβ μ ⟨hs.1, hs.2.trans ht.2⟩, mul_neg]

theorem glue_brownian (hW : IsBrownianReal W P) (hm : ∀ t, Measurable (W t))
    (hc : ∀ ω, Continuous fun t => W t ω) {r s : ℝ≥0} (hrs : r ≤ s) (c : Fin 3 × Fin 3 × Fin 3) :
    IsBrownianReal (glue W r s c) (Measure.pi fun _ : Fin 3 => P) ∧
      (∀ t, Measurable (glue W r s c t)) ∧ ∀ ω, Continuous fun t => glue W r s c t ω := by
  have hcont : ∀ ω, Continuous fun t => glue W r s c t ω := fun ω => by
    have h1 : ∀ (a : Fin 3) (q : ℝ≥0), Continuous fun t => W (min t q) (ω a) := fun a q =>
      (hc (ω a)).comp (continuous_id.min continuous_const)
    exact ((h1 _ _).add ((h1 _ _).sub (h1 _ _))).add ((hc _).sub (h1 _ _))
  have hG : IsGaussianProcess (glue W r s c) (Measure.pi fun _ : Fin 3 => P) :=
    (glue_gaussian hW r s).comp_right fun t => (c, t)
  refine ⟨⟨hG.isPreBrownianReal_of_covariance (fun t => glue_mean hW r s c t) fun t t' htt => ?_,
    ae_of_all _ hcont⟩, fun t => ?_, hcont⟩
  · rw [covariance_eq_sub (hG.hasGaussianLaw_eval t).memLp_two (hG.hasGaussianLaw_eval t').memLp_two,
      glue_mean hW, zero_mul, sub_zero]
    refine (glue_cov hW hrs c c t t').trans ?_
    simp only [if_true, min_eq_left htt]
    ring
  · have h1 : ∀ (a : Fin 3) (q : ℝ≥0), Measurable fun ω : Fin 3 → Ω => W q (ω a) := fun a q =>
      (hm q).comp (measurable_pi_apply a)
    exact ((h1 _ _).add ((h1 _ _).sub (h1 _ _))).add ((h1 _ _).sub (h1 _ _))

end SpinGlass.Sph
