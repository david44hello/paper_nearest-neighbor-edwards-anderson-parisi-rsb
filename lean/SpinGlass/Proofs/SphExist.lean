-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.SphModel

/-! The pair law exists. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Sph

variable {β : ℝ}

/-- The path numbers of the two branches. -/
private def branch (b : Bool) : Fin 3 × Fin 3 × Fin 3 := (0, 0, cond b 1 0)

private lemma branch_cov {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (q : ℝ≥0) (a b : Bool) (s t : ℝ≥0) :
    ∫ ω, glue W q q (branch a) s ω * glue W q q (branch b) t ω ∂(Measure.pi fun _ : Fin 3 => P) =
      if a = b then min (s : ℝ) t else min (min (s : ℝ) t) q := by
  rw [glue_cov hW (le_refl q)]
  cases a <;> cases b <;> simp [branch]

private lemma glue_joint {Ω : Type} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ}
    (hm : ∀ t, Measurable (W t)) (hc : ∀ ω, Continuous fun t => W t ω) {ρ : ℝ → ℝ≥0}
    (hρ : Continuous ρ) (c : Fin 3 × Fin 3 × Fin 3) (t : ℝ≥0) :
    Measurable fun z : ℝ × (Fin 3 → Ω) => glue W (ρ z.1) (ρ z.1) c t z.2 := by
  have hJ : Measurable (Function.uncurry W) := measurable_uncurry_of_continuous_of_measurable hc hm
  have h1 : ∀ (a : Fin 3) (τ : ℝ → ℝ≥0), Continuous τ →
      Measurable fun z : ℝ × (Fin 3 → Ω) => W (τ z.1) (z.2 a) := fun a τ hτ =>
    hJ.comp ((hτ.measurable.comp measurable_fst).prodMk
      ((measurable_pi_apply a).comp measurable_snd))
  have h2 : Continuous fun r => min t (ρ r) := continuous_const.min hρ
  have h3 : Continuous fun _ : ℝ => t := continuous_const
  exact ((h1 _ _ h2).add ((h1 _ _ h2).sub (h1 _ _ h2))).add ((h1 _ _ h3).sub (h1 _ _ h2))

theorem fieldLaw_exists (C : Cited) (hβ : 0 < β) (μ : ProbabilityMeasure Level) (Q : Level) :
    ∃ p, IsFieldLaw β μ Q p := by
  classical
  obtain ⟨Ω, mΩ, P, W, hP, hW, hm, hc⟩ := exists_brownian
  let P3 : Measure (Fin 3 → Ω) := Measure.pi fun _ => P
  let ρ : ℝ → ℝ≥0 := fun r => (min |r| (Q : ℝ)).toNNReal
  have hρ : Continuous ρ := continuous_real_toNNReal.comp (continuous_abs.min continuous_const)
  let U : ℝ → Bool → ℝ≥0 → (Fin 3 → Ω) → ℝ := fun r b => glue W (ρ r) (ρ r) (branch b)
  have hU := fun (r : ℝ) (b : Bool) => glue_brownian hW hm hc (le_refl (ρ r)) (branch b)
  choose X hX using fun (r : ℝ) (b : Bool) =>
    exists_flow (P := P3) (W := U r b) C hβ μ (hU r b).1 (hU r b).2.1 (hU r b).2.2
  have hXm : ∀ b, Measurable fun z : ℝ × (Fin 3 → Ω) => X z.1 b Q z.2 := fun b => by
    obtain ⟨g, hg, hl⟩ := flow_approx (drift_ok C hβ μ) Q.2
    refine measurable_of_tendsto_metrizable (f := fun N (z : ℝ × (Fin 3 → Ω)) => g N fun k =>
      β * U z.1 b ((Q : ℝ) * (min k (N + 1) : ℕ) / (N + 1)).toNNReal z.2) (fun N => ?_)
      (tendsto_pi_nhds.mpr fun z => hl _ _ ?_ ((hX z.1 b).flow z.2))
    · exact (hg N).measurable.comp (Measurable.of_eval fun k =>
        (glue_joint hm hc hρ (branch b) _).const_mul β)
    · exact (continuous_const.mul (((hU z.1 b).2.2 z.2).comp
        continuous_real_toNNReal)).continuousOn
  let ε : ℝ → ℝ := fun r => if r < 0 then -1 else 1
  have hε : Measurable ε := Measurable.ite measurableSet_Iio measurable_const measurable_const
  let h : ℝ × (Fin 3 → Ω) → ℝ × ℝ := fun z => (X z.1 false Q z.2, ε z.1 * X z.1 true Q z.2)
  have hh : Measurable h := (hXm false).prodMk ((hε.comp measurable_fst).mul (hXm true))
  have hhr : ∀ r, Measurable fun ω => h (r, ω) := fun r => hh.comp measurable_prodMk_left
  refine ⟨fun r => P3.map fun ω => h (r, ω), ?_, fun r => ?_, ?_⟩
  · refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp only [Measure.map_apply (hhr _) hA]
    exact measurable_measure_prodMk_left (ν := P3) (hh hA)
  · exact Measure.isProbabilityMeasure_map_iff (hhr r).aemeasurable |>.mpr inferInstance
  intro r hr Ω' _ P' _ W' X' SP
  have hρr : (ρ r : ℝ) = |r| := by
    simp only [ρ, min_eq_left hr, Real.coe_toNNReal _ (abs_nonneg r)]
  have hG : IsGaussianProcess (fun (z : Bool × ℝ≥0) ω => U r z.1 z.2 ω) P3 :=
    (glue_gaussian hW (ρ r) (ρ r)).comp_right fun z : Bool × ℝ≥0 => (branch z.1, z.2)
  have hcov : ∀ s t : Bool × ℝ≥0, ∫ ω, U r s.1 s.2 ω * U r t.1 t.2 ω ∂P3 =
      ∫ ω, W' s.1 s.2 ω * W' t.1 t.2 ω ∂P' := fun s t => by
    refine (branch_cov hW (ρ r) s.1 t.1 s.2 t.2).trans ?_
    obtain ⟨a, s⟩ := s
    obtain ⟨b, t⟩ := t
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl]
      exact (SP.driver.own a s t).symm
    · rw [if_neg hab, hρr]
      exact (SP.driver.cross a b hab s t).symm
  have hlaw := gauss_same_law hG SP.driver.gauss
    (fun z => glue_mean hW (ρ r) (ρ r) (branch z.1) z.2) (fun z => SP.driver.mean z.1 z.2) hcov
  have hsol := solution_same_law (I := Bool) (J := Bool) C hβ (W := U r) (W' := W')
    (fun b t => ((hU r b).2.1 t).aemeasurable) (fun b t => SP.driver.gauss.aemeasurable (b, t))
    (fun b => ae_of_all _ (hU r b).2.2) (fun b => SP.driver.cont.mono fun ω hω => hω b) hlaw
    (fun b => (hX r b).solves) SP.solves (fun b => (b, (Q : ℝ))) fun _ => Q.2
  have hφ : Measurable fun x : Bool → ℝ => (x false, ε r * x true) :=
    (measurable_pi_apply false).prodMk ((measurable_pi_apply true).const_mul _)
  have h1 := congrArg (fun ν => Measure.map (fun x : Bool → ℝ => (x false, ε r * x true)) ν) hsol
  simp only at h1
  rw [AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable
      (AEMeasurable.of_eval fun b => ((hX r b).measX Q).aemeasurable),
    AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable
      (AEMeasurable.of_eval fun b => (SP.solves b).1 Q)] at h1
  exact h1

end SpinGlass.Sph
