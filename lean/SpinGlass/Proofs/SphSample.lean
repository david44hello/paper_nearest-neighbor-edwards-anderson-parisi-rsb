-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.SphDefs

/-! Integrals over finitely many independent samples from a random law. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Sph

variable {X E : Type} [MeasurableSpace X] [MeasurableSpace E] {P : Measure X}
  [IsProbabilityMeasure P] {p : X → ProbabilityMeasure E}

/-- The kernel of independent samples. -/
private def iid (hp : Measurable p) : Kernel X (ℕ → E) :=
  ⟨fun x => Measure.infinitePi fun _ : ℕ => (p x : Measure E), measurable_iid hp⟩

private instance (hp : Measurable p) : IsMarkovKernel (iid hp) :=
  ⟨fun x => inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ => (p x : Measure E)))⟩

private theorem sampled_eq (hp : Measurable p) : sampled P p = P ⊗ₘ iid hp := by
  rw [Measure.compProd_eq_comp_prod, sampled]
  congr 1
  funext x
  rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod]
  rfl

private theorem first_samples (ν : Measure E) [IsProbabilityMeasure ν] (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ => ν).map (fun ω (k : Fin n) => ω k) =
      Measure.pi fun _ : Fin n => ν := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  have hmeas : Measurable fun (ω : ℕ → E) (k : Fin n) => ω k := by fun_prop
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  let t : ℕ → Set E := fun k => if h : k < n then s ⟨k, h⟩ else Set.univ
  have ht : ∀ k, MeasurableSet (t k) := fun k => by
    dsimp only [t]
    split_ifs
    · exact hs _
    · exact .univ
  have hset : (fun (ω : ℕ → E) (k : Fin n) => ω k) ⁻¹' Set.univ.pi s =
      ((Finset.range n : Finset ℕ) : Set ℕ).pi t := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Finset.coe_range,
      Set.mem_Iio]
    constructor
    · intro h k hk
      simpa only [t, hk, dite_true] using h ⟨k, hk⟩
    · intro h k
      simpa only [t, k.2, dite_true] using h k k.2
  rw [hset, Measure.infinitePi_pi _ fun k _ => ht k, Finset.prod_range]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [t, k.2, dite_true]

private theorem samples_perm (ν : Measure E) [IsProbabilityMeasure ν] (σ : Equiv.Perm ℕ) :
    (Measure.infinitePi fun _ : ℕ => ν).map (fun ω k => ω (σ k)) =
      Measure.infinitePi fun _ : ℕ => ν := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hmeas : Measurable fun (ω : ℕ → E) (k : ℕ) => ω (σ k) := by fun_prop
  rw [Measure.map_apply hmeas (MeasurableSet.pi s.countable_toSet fun k _ => ht k)]
  have hset : (fun (ω : ℕ → E) (k : ℕ) => ω (σ k)) ⁻¹' (s : Set ℕ).pi t =
      ((s.map σ.toEmbedding : Finset ℕ) : Set ℕ).pi fun k => t (σ.symm k) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro h _ ⟨i, hi, rfl⟩
      simpa using h i hi
    · intro h i hi
      simpa using h (σ i) ⟨i, hi, rfl⟩
  rw [hset, Measure.infinitePi_pi _ fun k _ => ht _, Finset.prod_map]
  simp

theorem sampled_prob (hp : Measurable p) : IsProbabilityMeasure (sampled P p) := by
  rw [sampled_eq hp]
  infer_instance

theorem lintegral_sampled (hp : Measurable p) (n : ℕ) {Φ : X → (Fin n → E) → ℝ≥0∞}
    (hΦ : Measurable (Function.uncurry Φ)) :
    ∫⁻ z, Φ z.1 (fun k => z.2 k) ∂sampled P p =
      ∫⁻ x, ∫⁻ v, Φ x v ∂Measure.pi (fun _ : Fin n => (p x : Measure E)) ∂P := by
  have hm : Measurable fun (ω : ℕ → E) (k : Fin n) => ω k := by fun_prop
  have hf : Measurable fun z : X × (ℕ → E) => Φ z.1 fun k : Fin n => z.2 k :=
    hΦ.comp (measurable_fst.prodMk (hm.comp measurable_snd))
  rw [sampled_eq hp, Measure.lintegral_compProd hf]
  refine lintegral_congr fun x => ?_
  have hx : Measurable fun v : Fin n → E => Φ x v := hΦ.comp measurable_prodMk_left
  rw [← first_samples (p x : Measure E) n, lintegral_map hx hm]
  rfl

theorem integral_sampled (hp : Measurable p) (n : ℕ) {Φ : X → (Fin n → E) → ℝ}
    (hΦ : Measurable (Function.uncurry Φ))
    (hi : Integrable (fun z : X × (ℕ → E) => Φ z.1 fun k => z.2 k) (sampled P p)) :
    ∫ z, Φ z.1 (fun k => z.2 k) ∂sampled P p =
      ∫ x, ∫ v, Φ x v ∂Measure.pi (fun _ : Fin n => (p x : Measure E)) ∂P := by
  have hm : Measurable fun (ω : ℕ → E) (k : Fin n) => ω k := by fun_prop
  rw [sampled_eq hp] at hi ⊢
  rw [Measure.integral_compProd hi]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change ∫ ω, Φ x (fun k : Fin n => ω k) ∂(Measure.infinitePi fun _ : ℕ => (p x : Measure E)) =
    ∫ v, Φ x v ∂Measure.pi fun _ : Fin n => (p x : Measure E)
  have hx : Measurable fun v : Fin n → E => Φ x v := hΦ.comp measurable_prodMk_left
  rw [← first_samples (p x : Measure E) n, integral_map hm.aemeasurable hx.aestronglyMeasurable]

theorem sampled_perm (hp : Measurable p) (σ : Equiv.Perm ℕ) :
    (sampled P p).map (fun z => (z.1, fun k => z.2 (σ k))) = sampled P p := by
  have hs : Measurable fun (ω : ℕ → E) (k : ℕ) => ω (σ k) := by fun_prop
  have hg : Measurable fun z : X × (ℕ → E) => (z.1, fun k => z.2 (σ k)) :=
    measurable_fst.prodMk (hs.comp measurable_snd)
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hfg : Measurable fun z : X × (ℕ → E) => f (z.1, fun k => z.2 (σ k)) := hf.comp hg
  rw [lintegral_map hf hg, sampled_eq hp, Measure.lintegral_compProd hfg,
    Measure.lintegral_compProd hf]
  refine lintegral_congr fun x => ?_
  change ∫⁻ ω, f (x, fun k => ω (σ k)) ∂(Measure.infinitePi fun _ : ℕ => (p x : Measure E)) =
    ∫⁻ ω, f (x, ω) ∂(Measure.infinitePi fun _ : ℕ => (p x : Measure E))
  conv_rhs => rw [← samples_perm (p x : Measure E) σ]
  have hx : Measurable fun ω : ℕ → E => f (x, ω) := hf.comp measurable_prodMk_left
  rw [lintegral_map hx hs]

end SpinGlass.Sph
