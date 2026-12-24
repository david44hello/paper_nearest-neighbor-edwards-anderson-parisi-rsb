-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimAe

/-! Integrals over independent samples, one coordinate at a time. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Cav

section product
variable {E : Type*} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]

/-- A new value for one coordinate, independent of the others. -/
theorem update_preserving (i : ℕ) : MeasurePreserving
    (fun x : (ℕ → E) × E => Function.update x.1 i x.2)
    ((Measure.infinitePi fun _ : ℕ => ν).prod ν) (Measure.infinitePi fun _ : ℕ => ν) := by
  have hm : Measurable fun x : (ℕ → E) × E => Function.update x.1 i x.2 := by
    refine Measurable.of_eval fun k => ?_
    by_cases h : k = i
    · subst h; simpa using measurable_snd
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply k).comp measurable_fst
  refine ⟨hm, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun k _ => ht k)]
  have hset : (fun x : (ℕ → E) × E => Function.update x.1 i x.2) ⁻¹' Set.pi s t =
      (Set.pi (s.erase i : Finset ℕ) t) ×ˢ (if i ∈ s then t i else Set.univ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_erase]
    constructor
    · intro h
      refine ⟨fun k hk => ?_, ?_⟩
      · have h1 := h k hk.2
        rwa [Function.update_of_ne hk.1] at h1
      · split_ifs with hi
        · have h1 := h i hi
          rwa [Function.update_self] at h1
        · trivial
    · rintro ⟨h1, h2⟩ k hk
      by_cases h : k = i
      · subst h
        rw [ite_eq_left hk] at h2
        rwa [Function.update_self]
      · rw [Function.update_of_ne h]
        exact h1 k ⟨h, hk⟩
  rw [hset, Measure.prod_prod, Measure.infinitePi_pi _ fun k _ => ht k]
  by_cases hi : i ∈ s
  · rw [ite_eq_left hi, Finset.prod_erase_mul _ _ hi]
  · rw [ite_eq_right hi, measure_univ, mul_one, Finset.erase_eq_of_notMem hi]

/-- Integrate one coordinate first. -/
theorem lintegral_update (i : ℕ) {F : (ℕ → E) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ v, F v ∂Measure.infinitePi (fun _ : ℕ => ν) =
      ∫⁻ v, ∫⁻ y, F (Function.update v i y) ∂ν ∂Measure.infinitePi (fun _ : ℕ => ν) := by
  have h := update_preserving ν i
  rw [← h.lintegral_comp hF]
  exact lintegral_prod (fun x : (ℕ → E) × E => F (Function.update x.1 i x.2))
    (hF.comp h.measurable).aemeasurable

/-- Almost surely, one coordinate first. -/
theorem ae_update (i : ℕ) {A : Set (ℕ → E)} (hA : MeasurableSet A)
    (h : ∀ᵐ y ∂ν, ∀ᵐ v ∂Measure.infinitePi (fun _ : ℕ => ν), Function.update v i y ∈ A) :
    ∀ᵐ v ∂Measure.infinitePi (fun _ : ℕ => ν), v ∈ A := by
  have hp := update_preserving ν i
  have h1 : MeasurableSet {x : (ℕ → E) × E | Function.update x.1 i x.2 ∈ A} := hp.measurable hA
  have h2 : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => ν).prod ν, Function.update x.1 i x.2 ∈ A :=
    (Measure.ae_prod_iff_ae_ae h1).mpr ((Measure.ae_ae_comm
      (p := fun (v : ℕ → E) (y : E) => Function.update v i y ∈ A) h1).mpr h)
  rw [← hp.map_eq]
  exact (ae_map_iff hp.measurable.aemeasurable hA).mpr h2

/-- A function of one coordinate. -/
theorem lintegral_coord (i : ℕ) {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ v, f (v i) ∂Measure.infinitePi (fun _ : ℕ => ν) = ∫⁻ y, f y ∂ν :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) i).lintegral_comp hf

/-- A function of two coordinates. -/
theorem lintegral_two {i j : ℕ} (hij : i ≠ j) {f : E → E → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) :
    ∫⁻ v, f (v i) (v j) ∂Measure.infinitePi (fun _ : ℕ => ν) = ∫⁻ a, ∫⁻ b, f a b ∂ν ∂ν := by
  have hm : Measurable fun v : ℕ → E => f (v i) (v j) := by
    have h := hf.comp ((measurable_pi_apply (X := fun _ : ℕ => E) i).prodMk
      (measurable_pi_apply (X := fun _ : ℕ => E) j))
    exact h
  rw [lintegral_update ν j hm]
  simp only [Function.update_self, Function.update_of_ne hij]
  exact lintegral_coord ν i hf.lintegral_prod_right'

end product

section sampled
variable {X E : Type*} [MeasurableSpace X] [MeasurableSpace E] {P : Measure X}
  {p : X → ProbabilityMeasure E}

theorem lintegral_sampled_eq (hp : Measurable p) {F : X × (ℕ → E) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂sampled P p =
      ∫⁻ x, ∫⁻ v, F (x, v) ∂Measure.infinitePi (fun _ : ℕ => (p x : Measure E)) ∂P := by
  let κ : Kernel X (ℕ → E) := ⟨_, measurable_iid hp⟩
  have hκ : IsMarkovKernel κ := ⟨fun x => by
    change IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ => (p x : Measure E)); infer_instance⟩
  have hm : Measurable fun x =>
      (Measure.infinitePi fun _ : ℕ => (p x : Measure E)).map (Prod.mk x) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp_rw [Measure.map_apply measurable_prodMk_left hs]
    exact Kernel.measurable_kernel_prodMk_left (κ := κ) hs
  rw [sampled, Measure.lintegral_bind hm.aemeasurable hF.aemeasurable]
  exact lintegral_congr fun x => lintegral_map hF measurable_prodMk_left

/-- Every ball about a sample has positive mass. -/
theorem ball_pos {E : Type*} [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    (ν : Measure E) {δ : ℝ} (hδ : 0 < δ) : ∀ᵐ y ∂ν, 0 < ν (Metric.ball y δ) := by
  filter_upwards [ν.support_mem_ae] with y hy
  exact (Measure.mem_support_iff_forall y).mp hy _ (Metric.ball_mem_nhds y hδ)

end sampled

end SpinGlass.Cav
