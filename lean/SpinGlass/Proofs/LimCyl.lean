-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimDefs

/-! Measures on arrays are determined by functions of finitely many entries. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Cav

theorem le_of_continuous {ν₁ ν₂ : Measure Arr} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (h : ∀ F : Arr → ℝ, Continuous F → (∀ r, 0 ≤ F r) → ∫ r, F r ∂ν₁ ≤ ∫ r, F r ∂ν₂) :
    ν₁ ≤ ν₂ := by
  -- first closed sets, by continuous functions that decrease to the indicator
  have hclosed : ∀ S : Set Arr, IsClosed S → ν₁ S ≤ ν₂ S := fun S hS => by
    have h1 : ∀ n, ∫⁻ r, (hS.apprSeq n r : ℝ≥0∞) ∂ν₁ ≤ ∫⁻ r, (hS.apprSeq n r : ℝ≥0∞) ∂ν₂ := fun n => by
      have hc : Continuous fun r => ((hS.apprSeq n r : ℝ≥0) : ℝ) :=
        NNReal.continuous_coe.comp (hS.apprSeq n).continuous
      have h2 := h _ hc fun r => NNReal.coe_nonneg _
      have h3 : ∀ ν : Measure Arr, [IsFiniteMeasure ν] →
          ∫⁻ r, (hS.apprSeq n r : ℝ≥0∞) ∂ν = ENNReal.ofReal (∫ r, ((hS.apprSeq n r : ℝ≥0) : ℝ) ∂ν) :=
        fun ν _ => by
          have hi : Integrable (fun r => ((hS.apprSeq n r : ℝ≥0) : ℝ)) ν :=
            (BoundedContinuousFunction.mkOfCompact ⟨_, hc⟩).integrable ν
          rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun r => NNReal.coe_nonneg _)]
          simp
      rw [h3 ν₁, h3 ν₂]
      exact ENNReal.ofReal_le_ofReal h2
    exact le_of_tendsto_of_tendsto' (HasOuterApproxClosed.tendsto_lintegral_apprSeq hS ν₁)
      (HasOuterApproxClosed.tendsto_lintegral_apprSeq hS ν₂) h1
  refine Measure.le_iff.mpr fun A hA => ?_
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨S, hSA, hS, hcS⟩ := MeasurableSet.exists_lt_isClosed_of_ne_top hA (measure_ne_top _ _) hc
  exact hcS.trans_le ((hclosed S hS).trans (measure_mono hSA))

/-- The array of a matrix, zero where the second label is at least `n`. -/
private def fill (n : ℕ) (m : Fin n → Fin n → ℝ) : Arr := fun p =>
  if h : p.1.2 < n then Set.projIcc (-1 : ℝ) 1 (by norm_num) (m ⟨p.1.1, p.2.trans h⟩ ⟨p.1.2, h⟩)
  else ⟨0, by norm_num, by norm_num⟩

private theorem continuous_fill (n : ℕ) : Continuous (fill n) := by
  refine continuous_pi fun p => ?_
  unfold fill
  by_cases h : p.1.2 < n
  · simp only [h, dite_true]
    exact continuous_projIcc.comp ((continuous_apply _).comp (continuous_apply _))
  · simp only [h, dite_false]
    exact continuous_const

private theorem fill_entry {n : ℕ} (r : Arr) {p : Pair} (h : p.1.2 < n) :
    fill n (fun a b => entry r a b) p = r p := by
  have h1 : p.1.1 < p.1.2 := p.2
  simp only [fill, h, dite_true, entry, h1]
  exact Set.projIcc_val _ _

/-- Every continuous function is a uniform limit of functions of finitely many entries. -/
theorem uniform_cylinder {F : Arr → ℝ} (hF : Continuous F) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (T : (Fin n → Fin n → ℝ) → ℝ), Continuous T ∧ (∃ B, ∀ m, |T m| ≤ B) ∧
      ∀ r : Arr, |F r - T fun a b => entry r a b| ≤ ε := by
  obtain ⟨B, hB⟩ : ∃ B, ∀ r, |F r| ≤ B := by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
    exact ⟨B, fun r => hB r (Set.mem_univ r)⟩
  by_contra hcon
  push Not at hcon
  choose r hr using fun n : ℕ => hcon n (fun m => F (fill n m)) (hF.comp (continuous_fill n))
    ⟨B, fun m => hB _⟩
  obtain ⟨s, φ, hφ, hs⟩ := CompactSpace.tendsto_subseq r
  have h1 : Tendsto (fun k => fill (φ k) fun a b => entry (r (φ k)) a b) atTop (𝓝 s) := by
    refine tendsto_pi_nhds.mpr fun p => ?_
    refine Tendsto.congr' ?_ ((tendsto_pi_nhds.mp hs) p)
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_gt_atTop p.1.2)] with k hk
    exact (fill_entry (r (φ k)) hk).symm
  have h2 := (((hF.tendsto s).comp hs).sub ((hF.tendsto s).comp h1)).abs
  rw [sub_self, abs_zero] at h2
  obtain ⟨k, hk⟩ := (h2.eventually (gt_mem_nhds hε)).exists
  exact absurd (hr (φ k)) (not_lt.mpr hk.le)

theorem zero_of_cylinder {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Arr}
    (hX : Measurable X) {f : Ω → ℝ} (hf : Integrable f P)
    (h : ∀ (n : ℕ) (F : ({p : Pair // p.1.2 < n} → Set.Icc (-1 : ℝ) 1) → ℝ), boundedBorel F →
      ∫ ω, F (past n (X ω)) * f ω ∂P = 0) {F : Arr → ℝ} (hF : boundedBorel F) :
    ∫ ω, F (X ω) * f ω ∂P = 0 := by
  -- the sets for which the claim holds
  have hset : ∀ A : Set Arr, MeasurableSet A → ∫ ω in X ⁻¹' A, f ω ∂P = 0 := by
    let 𝒞 : Set (Set Arr) := {A | ∃ (n : ℕ) (S : Set ({p : Pair // p.1.2 < n} →
      Set.Icc (-1 : ℝ) 1)), MeasurableSet S ∧ A = past n ⁻¹' S}
    have hpast : ∀ n, Measurable (past n) := fun n => Measurable.of_eval fun p => measurable_pi_apply _
    have hπ : IsPiSystem 𝒞 := by
      rintro _ ⟨n, S, hS, rfl⟩ _ ⟨n', S', hS', rfl⟩ -
      let c : ∀ k ≤ max n n', ({p : Pair // p.1.2 < max n n'} → Set.Icc (-1 : ℝ) 1) →
        ({p : Pair // p.1.2 < k} → Set.Icc (-1 : ℝ) 1) := fun k hk x p => x ⟨p.1, p.2.trans_le hk⟩
      have hc : ∀ k hk, Measurable (c k hk) := fun k hk =>
        Measurable.of_eval fun p => measurable_pi_apply _
      exact ⟨max n n', c n (le_max_left _ _) ⁻¹' S ∩ c n' (le_max_right _ _) ⁻¹' S',
        (hc n (le_max_left _ _) hS).inter (hc n' (le_max_right _ _) hS'), rfl⟩
    have hgen : (inferInstance : MeasurableSpace Arr) = MeasurableSpace.generateFrom 𝒞 := by
      refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
      · refine iSup_le fun p => ?_
        rintro _ ⟨S, hS, rfl⟩
        let ev : ({q : Pair // q.1.2 < p.1.2 + 1} → Set.Icc (-1 : ℝ) 1) → Set.Icc (-1 : ℝ) 1 :=
          fun x => x ⟨p, Nat.lt_succ_self _⟩
        have hev : Measurable ev := measurable_pi_apply _
        exact MeasurableSpace.measurableSet_generateFrom ⟨p.1.2 + 1, ev ⁻¹' S, hev hS, rfl⟩
      · rintro _ ⟨n, S, hS, rfl⟩
        exact hpast n hS
    have hbase : ∀ A ∈ 𝒞, ∫ ω in X ⁻¹' A, f ω ∂P = 0 := by
      rintro _ ⟨n, S, hS, rfl⟩
      have h1 := h n (S.indicator fun _ => 1) ⟨measurable_const.indicator hS, 1, fun x => by
        by_cases hx : x ∈ S <;> simp [hx]⟩
      rw [← h1, ← integral_indicator (hX (hpast n hS))]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      by_cases hω : past n (X ω) ∈ S
      · simp [Set.indicator, hω]
      · simp [Set.indicator, hω]
    intro A hA
    induction A, hA using MeasurableSpace.induction_on_inter hgen hπ with
    | empty => simp
    | basic A hA => exact hbase A hA
    | compl A hA ih =>
      have h1 := integral_add_compl (hX hA) hf
      have h2 : ∫ ω, f ω ∂P = 0 := by simpa using hbase Set.univ ⟨0, Set.univ, .univ, rfl⟩
      rw [Set.preimage_compl]
      linarith
    | iUnion A hd hA ih =>
      rw [Set.preimage_iUnion, integral_iUnion (fun i => hX (hA i))
        (fun i j hij => (hd hij).preimage X) hf.integrableOn]
      simp [ih]
  have hint : ∀ g : Arr → ℝ, boundedBorel g → Integrable (fun ω => g (X ω) * f ω) P := fun g hg => by
    obtain ⟨B, hB⟩ := hg.2
    exact hf.bdd_mul (hg.1.comp hX).aestronglyMeasurable (Eventually.of_forall fun ω => hB (X ω))
  have hsimple : ∀ g : SimpleFunc Arr ℝ, ∫ ω, g (X ω) * f ω ∂P = 0 := fun g => by
    have hbd : ∀ g : SimpleFunc Arr ℝ, boundedBorel g := fun g => by
      obtain ⟨B, hB⟩ := g.exists_forall_norm_le
      exact ⟨g.measurable, B, hB⟩
    induction g using SimpleFunc.induction with
    | const c hA =>
      rename_i A
      have h3 : ∫ ω, c * (X ⁻¹' A).indicator f ω ∂P = 0 := by
        rw [integral_const_mul, integral_indicator (hX hA), hset A hA, mul_zero]
      refine Eq.trans (integral_congr_ae (Eventually.of_forall fun ω => ?_)) h3
      by_cases hω : X ω ∈ A
      · simp [Set.indicator, hω]
      · simp [Set.indicator, hω]
    | add hd h₁ h₂ =>
      rename_i g₁ g₂
      have h3 : ∀ ω, (g₁ + g₂) (X ω) * f ω = g₁ (X ω) * f ω + g₂ (X ω) * f ω := fun ω => by
        rw [SimpleFunc.coe_add, Pi.add_apply, add_mul]
      simp only [h3]
      rw [integral_add (hint _ (hbd g₁)) (hint _ (hbd g₂)), h₁, h₂, add_zero]
  obtain ⟨B, hB⟩ := hF.2
  have hsm := hF.1.stronglyMeasurable
  have h1 : Tendsto (fun n => ∫ ω, hsm.approxBounded B n (X ω) * f ω ∂P) atTop
      (𝓝 (∫ ω, F (X ω) * f ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => B * |f ω|) (fun n => ?_)
      (hf.abs.const_mul B) (fun n => Eventually.of_forall fun ω => ?_)
      (Eventually.of_forall fun ω => ?_)
    · exact ((SimpleFunc.measurable _).comp hX).aestronglyMeasurable.mul hf.aestronglyMeasurable
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hsm.norm_approxBounded_le
        ((abs_nonneg _).trans (hB (X ω))) n (X ω)) (abs_nonneg _)
    · exact (hsm.tendsto_approxBounded_of_norm_le (hB (X ω))).mul_const _
  simp only [hsimple] at h1
  exact (tendsto_nhds_unique h1 tendsto_const_nhds)

end SpinGlass.Cav
