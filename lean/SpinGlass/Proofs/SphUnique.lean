-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.SphFlowOrder
public import SpinGlass.Proofs.SphDrift

/-! Uniqueness in law for Gaussian families and for the solutions that they drive. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Sph

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
  [IsProbabilityMeasure P] [IsProbabilityMeasure P']

/-- The characteristic function of a centered Gaussian vector in terms of its products. -/
private lemma gauss_char {T : Type} [DecidableEq T] {Z : T → Ω → ℝ} (h : IsGaussianProcess Z P)
    (m : ∀ t, ∫ ω, Z t ω ∂P = 0) (S : Finset T) (L : StrongDual ℝ (S → ℝ)) :
    charFunDual (P.map fun ω (t : S) => Z t ω) L = Complex.exp (-(((∑ s : S, ∑ t : S,
      L (Pi.single s 1) * L (Pi.single t 1) * ∫ ω, Z s ω * Z t ω ∂P : ℝ) : ℂ)) / 2) := by
  have hG : HasGaussianLaw (fun ω (t : S) => Z t ω) P := h.hasGaussianLaw S
  have h2 : ∀ t, MemLp (Z t) 2 P := fun t => (h.hasGaussianLaw_eval t).memLp_two
  have hL : (L ∘ fun ω (t : S) => Z t ω) = fun ω => ∑ s : S, L (Pi.single s 1) * Z s ω := by
    funext ω
    rw [Function.comp_apply, ← ContinuousLinearMap.coe_coe, LinearMap.pi_apply_eq_sum_univ]
    exact Finset.sum_congr rfl fun s _ => by
      rw [smul_eq_mul, mul_comm]
      congr 2
      funext i
      simp [Pi.single_apply, eq_comm]
  have hmean : ∫ ω, ∑ s : S, L (Pi.single s 1) * Z s ω ∂P = 0 := by
    rw [integral_finsetSum _ fun (s : S) _ => ((h2 s).integrable one_le_two).const_mul _]
    simp only [integral_const_mul, m, mul_zero, Finset.sum_const_zero]
  have hmem : MemLp (fun ω => ∑ s : S, L (Pi.single s 1) * Z s ω) 2 P :=
    memLp_finsetSum _ fun s _ => (h2 s).const_mul _
  have hvar : Var[fun ω => ∑ s : S, L (Pi.single s 1) * Z s ω; P] = ∑ s : S, ∑ t : S,
      L (Pi.single s 1) * L (Pi.single t 1) * ∫ ω, Z s ω * Z t ω ∂P := by
    have hi : ∀ s t : S, Integrable (fun ω => Z s ω * Z t ω) P := fun s t =>
      (h2 s).integrable_mul (h2 t)
    rw [variance_eq_sub hmem, hmean]
    have he : ∀ ω, ((fun ω => ∑ s : S, L (Pi.single s 1) * Z s ω) ^ 2) ω =
        ∑ s : S, ∑ t : S, L (Pi.single s 1) * L (Pi.single t 1) * (Z s ω * Z t ω) := fun ω => by
      rw [Pi.pow_apply, sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
    simp only [he]
    rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun t _ => (hi s t).const_mul _]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [integral_finsetSum _ fun t _ => (hi s t).const_mul _]
    exact Finset.sum_congr rfl fun t _ => integral_const_mul _ _
  rw [hG.charFunDual_map_eq, hL, hmean, hvar]
  congr 1
  push_cast
  ring

/-- Centered Gaussian processes with the same covariance have the same laws. -/
theorem gauss_same_law {T : Type} {Z : T → Ω → ℝ} {Z' : T → Ω' → ℝ} (h : IsGaussianProcess Z P)
    (h' : IsGaussianProcess Z' P') (m : ∀ t, ∫ ω, Z t ω ∂P = 0) (m' : ∀ t, ∫ ω, Z' t ω ∂P' = 0)
    (hc : ∀ s t, ∫ ω, Z s ω * Z t ω ∂P = ∫ ω, Z' s ω * Z' t ω ∂P') (S : Finset T) :
    P.map (fun ω (t : S) => Z t ω) = P'.map fun ω (t : S) => Z' t ω := by
  classical
  have h1 : IsGaussian (P.map fun ω (t : S) => Z t ω) := (h.hasGaussianLaw S).isGaussian_map
  have h2 : IsGaussian (P'.map fun ω (t : S) => Z' t ω) := (h'.hasGaussianLaw S).isGaussian_map
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [gauss_char h m S L, gauss_char h' m' S L]
  simp only [hc]

/-- The values of solutions are limits of measurable functions of finitely many values of the
paths, the same functions for all paths. -/
private lemma approx_all (C : Cited) {β : ℝ} (hβ : 0 < β) (μ : ProbabilityMeasure Level)
    {I J : Type} [Finite J] (c : J → I × ℝ) (h01 : ∀ j, (c j).2 ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (S : ℕ → Finset (I × ℝ≥0)) (Ψ : ∀ N, (S N → ℝ) → J → ℝ), (∀ N, Measurable (Ψ N)) ∧
      ∀ (w : I → ℝ≥0 → ℝ) (x : I → ℝ → ℝ), (∀ j, Continuous (w (c j).1)) →
        (∀ j, Flow (drift β μ) (fun t => β * w (c j).1 t.toNNReal) (x (c j).1)) →
        Tendsto (fun N => Ψ N fun z => w z.1.1 z.1.2) atTop (𝓝 fun j => x (c j).1 (c j).2) := by
  classical
  have := Fintype.ofFinite J
  choose g hg hl using fun j => flow_approx (drift_ok C hβ μ) (h01 j)
  let τ : J → ℕ → ℕ → ℝ≥0 := fun j N k => ((c j).2 * (min k (N + 1) : ℕ) / (N + 1)).toNNReal
  let S : ℕ → Finset (I × ℝ≥0) := fun N =>
    (Finset.univ ×ˢ Finset.range (N + 2)).image fun q : J × ℕ => ((c q.1).1, τ q.1 N q.2)
  have hS : ∀ N j k, ((c j).1, τ j N k) ∈ S N := fun N j k => by
    refine Finset.mem_image.mpr ⟨(j, min k (N + 1)), Finset.mem_product.mpr
      ⟨Finset.mem_univ _, Finset.mem_range.mpr ?_⟩, ?_⟩
    · exact Nat.lt_succ_of_le (min_le_right _ _)
    · simp only [τ, min_assoc, min_self]
  refine ⟨S, fun N w j => g j N fun k => β * w ⟨((c j).1, τ j N k), hS N j k⟩, fun N => ?_,
    fun w x hw hx => tendsto_pi_nhds.mpr fun j => ?_⟩
  · exact Measurable.of_eval fun j => (hg j N).measurable.comp
      (Measurable.of_eval fun k => Measurable.const_mul
        (f := fun w : S N → ℝ => w ⟨((c j).1, τ j N k), hS N j k⟩) (measurable_pi_apply _) β)
  · exact hl j _ _ (continuous_const.mul ((hw j).comp continuous_real_toNNReal)).continuousOn (hx j)

private lemma limit_side {β : ℝ} {μ : ProbabilityMeasure Level} {I J : Type} [Finite J]
    {W : I → ℝ≥0 → Ω → ℝ} (m : ∀ a t, AEMeasurable (W a t) P)
    (hc : ∀ a, ∀ᵐ ω ∂P, Continuous fun t => W a t ω) {X : I → ℝ → Ω → ℝ}
    (hX : ∀ a, Solves P β μ (W a) (X a)) (c : J → I × ℝ) {S : ℕ → Finset (I × ℝ≥0)}
    {Ψ : ∀ N, (S N → ℝ) → J → ℝ} (hΨ : ∀ N, Measurable (Ψ N))
    (hl : ∀ (w : I → ℝ≥0 → ℝ) (x : I → ℝ → ℝ), (∀ j, Continuous (w (c j).1)) →
        (∀ j, Flow (drift β μ) (fun t => β * w (c j).1 t.toNNReal) (x (c j).1)) →
        Tendsto (fun N => Ψ N fun z => w z.1.1 z.1.2) atTop (𝓝 fun j => x (c j).1 (c j).2))
    (φ : BoundedContinuousFunction (J → ℝ) ℝ) :
    Tendsto (fun N => ∫ y, φ (Ψ N y) ∂P.map fun ω (z : S N) => W z.1.1 z.1.2 ω) atTop
      (𝓝 (∫ y, φ y ∂P.map fun ω j => X (c j).1 (c j).2 ω)) := by
  have hmX : AEMeasurable (fun ω j => X (c j).1 (c j).2 ω) P :=
    AEMeasurable.of_eval fun j => (solves_iff.mp (hX (c j).1)).1 _
  have hmW : ∀ N, AEMeasurable (fun ω (z : S N) => W z.1.1 z.1.2 ω) P := fun N =>
    AEMeasurable.of_eval fun z => m _ _
  rw [integral_map hmX φ.continuous.aestronglyMeasurable]
  have he : ∀ N, ∫ y, φ (Ψ N y) ∂P.map (fun ω (z : S N) => W z.1.1 z.1.2 ω) =
      ∫ ω, φ (Ψ N fun z => W z.1.1 z.1.2 ω) ∂P := fun N =>
    integral_map (hmW N) (φ.continuous.measurable.comp (hΨ N)).aestronglyMeasurable
  simp only [he]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖φ‖) (fun N =>
    ((φ.continuous.measurable.comp (hΨ N)).comp_aemeasurable (hmW N)).aestronglyMeasurable)
    (integrable_const _) (fun N => ae_of_all _ fun ω => φ.norm_coe_le_norm _) ?_
  have h1 : ∀ᵐ ω ∂P, ∀ j, Continuous fun t => W (c j).1 t ω := ae_all_iff.mpr fun j => hc _
  have h2 : ∀ᵐ ω ∂P, ∀ j, Flow (drift β μ) (fun t => β * W (c j).1 t.toNNReal ω)
      (fun t => X (c j).1 t ω) := ae_all_iff.mpr fun j => (solves_iff.mp (hX (c j).1)).2
  filter_upwards [h1, h2] with ω hω hω'
  exact (φ.continuous.tendsto _).comp (hl (fun a t => W a t ω) (fun a t => X a t ω) hω hω')

theorem solution_same_law (C : Cited) {β : ℝ} (hβ : 0 < β) {μ : ProbabilityMeasure Level}
    {I J : Type} [Finite J] {W : I → ℝ≥0 → Ω → ℝ} {W' : I → ℝ≥0 → Ω' → ℝ}
    (m : ∀ a t, AEMeasurable (W a t) P) (m' : ∀ a t, AEMeasurable (W' a t) P')
    (hc : ∀ a, ∀ᵐ ω ∂P, Continuous fun t => W a t ω)
    (hc' : ∀ a, ∀ᵐ ω ∂P', Continuous fun t => W' a t ω)
    (hW : ∀ S : Finset (I × ℝ≥0), P.map (fun ω (z : S) => W z.1.1 z.1.2 ω) =
      P'.map fun ω (z : S) => W' z.1.1 z.1.2 ω)
    {X : I → ℝ → Ω → ℝ} {X' : I → ℝ → Ω' → ℝ} (hX : ∀ a, Solves P β μ (W a) (X a))
    (hX' : ∀ a, Solves P' β μ (W' a) (X' a)) (c : J → I × ℝ)
    (h01 : ∀ j, (c j).2 ∈ Set.Icc (0 : ℝ) 1) :
    P.map (fun ω j => X (c j).1 (c j).2 ω) = P'.map fun ω j => X' (c j).1 (c j).2 ω := by
  obtain ⟨S, Ψ, hΨ, hl⟩ := approx_all C hβ μ c h01
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ => ?_
  have h1 := limit_side m hc hX c hΨ hl φ
  have h2 := limit_side m' hc' hX' c hΨ hl φ
  simp only [hW] at h1
  exact tendsto_nhds_unique h1 h2

end SpinGlass.Sph
