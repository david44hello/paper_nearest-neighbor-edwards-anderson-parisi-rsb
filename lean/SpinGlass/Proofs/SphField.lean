-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.SphModelIbp
public import SpinGlass.Proofs.SphGram

/-! The conditional law of two field values, for functions of exponential growth. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Sph

variable {β Q : ℝ} {p : ℝ → Measure (ℝ × ℝ)} {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁]
  [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁]
  [IsProbabilityMeasure P₂] {G : Ω₁ → ProbabilityMeasure Hil} {Y : Ω₂ → Hil → ℝ}
  {G' : Ω₁ × Ω₂ → ProbabilityMeasure Hil}


/-- The matrix with given entries above the diagonal. -/
private def fill (Q : ℝ) (a : Pair → ℝ) : Matrices := fun i j =>
  if h : i < j then a ⟨(i, j), h⟩ else if h' : j < i then a ⟨(j, i), h'⟩ else Q

private lemma fill_meas (Q : ℝ) : Measurable (fill Q) := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  unfold fill
  split_ifs
  · exact measurable_pi_apply _
  · exact measurable_pi_apply _
  · exact measurable_const

private lemma fill_gram (hQ : 0 < Q) (M : SphereModel β Q p P₁ P₂ G Y G') :
    ∀ᵐ z ∂sampled (P₁.prod P₂) G', fill Q (fun a => gram z.2 a.1.1 a.1.2) = gram z.2 := by
  have hO := overlaps_of_model hQ M
  have hg : AEMeasurable (fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => gram z.2) (sampled (P₁.prod P₂) G') :=
    (measurable_gram.comp measurable_snd).aemeasurable
  filter_upwards [ae_of_ae_map hg hO.symm, ae_of_ae_map hg hO.diag] with z h1 h2
  funext i j
  unfold fill
  split_ifs with h h'
  · rfl
  · exact h1 j i
  · have : i = j := by omega
    subst this
    exact (h2 i).symm

private lemma field_bdd (hQ : 0 < Q) (M : SphereModel β Q p P₁ P₂ G Y G') {i j : ℕ}
    (hij : i ≠ j) {F : Matrices → ℝ} (hF : boundedBorel F) {ψ : ℝ × ℝ → ℝ}
    (hψ : boundedBorel ψ) :
    ∫ z, F (gram z.2) * ψ (Y z.1.2 (z.2 i), Y z.1.2 (z.2 j)) ∂sampled (P₁.prod P₂) G' =
      ∫ z, F (gram z.2) * ∫ x, ψ x ∂p (gram z.2 i j) ∂sampled (P₁.prod P₂) G' := by
  have h := M.field i j hij (fun a => F (fill Q a)) ψ
    ⟨hF.1.comp (fill_meas Q), hF.2.imp fun B hB a => hB _⟩ hψ
  refine Eq.trans (integral_congr_ae ?_) (h.trans (integral_congr_ae ?_))
  · filter_upwards [fill_gram hQ M] with z hz
    simp only [hz]
  · filter_upwards [fill_gram hQ M] with z hz
    simp only [hz]

/-- The pair law at the entry `i, j` of the matrix. -/
private def entryKernel (hp : Measurable p) (i j : ℕ) : Kernel Matrices (ℝ × ℝ) :=
  (Kernel.mk p hp).comap (fun R => R i j) ((measurable_pi_apply j).comp (measurable_pi_apply i))

private lemma entryKernel_apply (hp : Measurable p) (i j : ℕ) (R : Matrices) :
    entryKernel hp i j R = p (R i j) := rfl

private lemma pair_meas (M : SphereModel β Q p P₁ P₂ G Y G') (i : ℕ) :
    Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => Y z.1.2 (z.2 i) :=
  M.measY.comp ((measurable_snd.comp measurable_fst).prodMk
    ((measurable_pi_apply i).comp measurable_snd))

/-- The joint law of the matrix and the two fields. -/
private lemma joint_law (hQ : 0 < Q) (hp : Measurable p) (hp' : ∀ r, IsProbabilityMeasure (p r))
    (M : SphereModel β Q p P₁ P₂ G Y G') {i j : ℕ} (hij : i ≠ j) :
    (sampled (P₁.prod P₂) G').map
        (fun z => (gram z.2, (Y z.1.2 (z.2 i), Y z.1.2 (z.2 j)))) =
      ((sampled (P₁.prod P₂) G').map fun z => gram z.2) ⊗ₘ entryKernel hp i j := by
  have hprob := sampled_prob (P := P₁.prod P₂) M.measG'
  have hκ : IsMarkovKernel (entryKernel hp i j) := ⟨fun R => hp' _⟩
  have hg : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => gram z.2 :=
    measurable_gram.comp measurable_snd
  have hU := hg.prodMk ((pair_meas M i).prodMk (pair_meas M j))
  have := (Measure.isProbabilityMeasure_map_iff (μ := sampled (P₁.prod P₂) G')
    hg.aemeasurable).mpr hprob
  have := (Measure.isProbabilityMeasure_map_iff (μ := sampled (P₁.prod P₂) G')
    hU.aemeasurable).mpr hprob
  refine Measure.ext_prod fun {A B} hA hB => ?_
  have hb : ∀ {E : Type} [MeasurableSpace E] {A : Set E}, MeasurableSet A →
      boundedBorel (A.indicator (1 : E → ℝ)) := fun {E} _ {A} hA =>
    ⟨measurable_one.indicator hA, 1, fun x => by
      by_cases hx : x ∈ A <;> simp [hx]⟩
  let φ : Matrices × (ℝ × ℝ) → ℝ := fun y => A.indicator 1 y.1 * B.indicator 1 y.2
  have hφm : Measurable φ := ((hb hA).1.comp measurable_fst).mul ((hb hB).1.comp measurable_snd)
  have hφ : (A ×ˢ B).indicator (1 : Matrices × (ℝ × ℝ) → ℝ) = φ := by
    funext y
    exact Set.indicator_prod_one
  have hφb : ∀ y, ‖φ y‖ ≤ 1 := fun y => by
    rw [← hφ]
    by_cases hy : y ∈ A ×ˢ B
    · rw [Set.indicator_of_mem hy]; simp
    · rw [Set.indicator_of_notMem hy]; simp
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_
  change Measure.real _ _ = Measure.real _ _
  rw [← integral_indicator_one (hA.prod hB), ← integral_indicator_one (hA.prod hB), hφ,
    integral_map hU.aemeasurable hφm.aestronglyMeasurable,
    Measure.integral_compProd (Integrable.of_bound hφm.aestronglyMeasurable 1 (ae_of_all _ hφb))]
  have h1 : ∀ R : Matrices, ∫ x, φ (R, x) ∂entryKernel hp i j R =
      A.indicator 1 R * ∫ x, B.indicator 1 x ∂p (R i j) := fun R => by
    rw [entryKernel_apply]
    exact integral_const_mul (A.indicator (1 : Matrices → ℝ) R) (B.indicator (1 : ℝ × ℝ → ℝ))
  simp only [h1]
  have h2 : Measurable fun R : Matrices => ∫ x, B.indicator (1 : ℝ × ℝ → ℝ) x ∂p (R i j) := by
    have h3 : ∀ R : Matrices, ∫ x, B.indicator (1 : ℝ × ℝ → ℝ) x ∂p (R i j) =
        (p (R i j) B).toReal := fun R => integral_indicator_one hB
    simp only [h3]
    exact ((Measure.measurable_coe hB).comp (hp.comp
      ((measurable_pi_apply j).comp (measurable_pi_apply i)))).ennreal_toReal
  exact (field_bdd hQ M hij (hb hA) (hb hB)).trans (integral_map hg.aemeasurable
    (f := fun R => A.indicator (1 : Matrices → ℝ) R * ∫ x, B.indicator (1 : ℝ × ℝ → ℝ) x ∂p (R i j))
    ((hb hA).1.mul h2).aestronglyMeasurable).symm

private lemma growth_integrable (hQ : 0 < Q) (M : SphereModel β Q p P₁ P₂ G Y G') (i j : ℕ)
    {F : Matrices → ℝ} (hF : boundedBorel F) {ψ : ℝ × ℝ → ℝ} (hψ : Measurable ψ)
    (hb : ∃ C : ℝ, ∀ x, |ψ x| ≤ C * Real.exp (C * (|x.1| + |x.2|))) :
    Integrable (fun z : (Ω₁ × Ω₂) × (ℕ → Hil) =>
      F (gram z.2) * ψ (Y z.1.2 (z.2 i), Y z.1.2 (z.2 j))) (sampled (P₁.prod P₂) G') := by
  obtain ⟨B, hB⟩ := hF.2
  obtain ⟨C, hC⟩ := hb
  have hC0 : 0 ≤ C := by
    have := (abs_nonneg _).trans (hC (0, 0))
    simpa using this
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hg : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => gram z.2 :=
    measurable_gram.comp measurable_snd
  refine Integrable.mono' (((exp_integrable hQ M (2 * C) i).add
    (exp_integrable hQ M (2 * C) j)).const_mul (B * C))
    ((hF.1.comp hg).mul (hψ.comp ((pair_meas M i).prodMk (pair_meas M j)))).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, mul_assoc]
  refine mul_le_mul (hB _) ((hC _).trans (mul_le_mul_of_nonneg_left ?_ hC0)) (abs_nonneg _) hB0
  simp only [Pi.add_apply]
  have h1 : ∀ a : ℝ, Real.exp (2 * C * a) = Real.exp (C * a) ^ 2 := fun a => by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [mul_add, Real.exp_add, h1, h1]
  nlinarith [sq_nonneg (Real.exp (C * |Y z.1.2 (z.2 i)|) - Real.exp (C * |Y z.1.2 (z.2 j)|)),
    Real.exp_pos (C * |Y z.1.2 (z.2 i)|), Real.exp_pos (C * |Y z.1.2 (z.2 j)|)]

theorem field_integral (hQ : 0 < Q) (hp : Measurable p) (hp' : ∀ r, IsProbabilityMeasure (p r))
    (M : SphereModel β Q p P₁ P₂ G Y G') {i j : ℕ} (hij : i ≠ j) {F : Matrices → ℝ}
    (hF : boundedBorel F) {ψ : ℝ × ℝ → ℝ} (hψ : Measurable ψ)
    (hb : ∃ C : ℝ, ∀ x, |ψ x| ≤ C * Real.exp (C * (|x.1| + |x.2|))) :
    ∫ z, F (gram z.2) * ψ (Y z.1.2 (z.2 i), Y z.1.2 (z.2 j)) ∂sampled (P₁.prod P₂) G' =
      ∫ z, F (gram z.2) * ∫ x, ψ x ∂p (gram z.2 i j) ∂sampled (P₁.prod P₂) G' := by
  have hprob := sampled_prob (P := P₁.prod P₂) M.measG'
  have hκ : IsMarkovKernel (entryKernel hp i j) := ⟨fun R => hp' _⟩
  have hg : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => gram z.2 :=
    measurable_gram.comp measurable_snd
  have hU := hg.prodMk ((pair_meas M i).prodMk (pair_meas M j))
  have := (Measure.isProbabilityMeasure_map_iff (μ := sampled (P₁.prod P₂) G')
    hg.aemeasurable).mpr hprob
  let φ : Matrices × (ℝ × ℝ) → ℝ := fun y => F y.1 * ψ y.2
  have hφm : Measurable φ := (hF.1.comp measurable_fst).mul (hψ.comp measurable_snd)
  have hi : Integrable φ (((sampled (P₁.prod P₂) G').map fun z => gram z.2) ⊗ₘ
      entryKernel hp i j) := by
    rw [← joint_law hQ hp hp' M hij]
    exact (integrable_map_measure hφm.aestronglyMeasurable hU.aemeasurable).mpr
      (growth_integrable hQ M i j hF hψ hb)
  have h1 : ∀ R : Matrices, ∫ x, φ (R, x) ∂entryKernel hp i j R =
      F R * ∫ x, ψ x ∂p (R i j) := fun R => by
    rw [entryKernel_apply]
    exact integral_const_mul (F R) ψ
  have h2 : Measurable fun R : Matrices => F R * ∫ x, ψ x ∂p (R i j) :=
    hF.1.mul (hψ.stronglyMeasurable.integral_kernel (κ := entryKernel hp i j)).measurable
  calc ∫ z, F (gram z.2) * ψ (Y z.1.2 (z.2 i), Y z.1.2 (z.2 j)) ∂sampled (P₁.prod P₂) G'
      = ∫ y, φ y ∂(sampled (P₁.prod P₂) G').map
          (fun z => (gram z.2, (Y z.1.2 (z.2 i), Y z.1.2 (z.2 j)))) :=
        (integral_map hU.aemeasurable hφm.aestronglyMeasurable).symm
    _ = ∫ R, F R * ∫ x, ψ x ∂p (R i j) ∂(sampled (P₁.prod P₂) G').map fun z => gram z.2 := by
        rw [joint_law hQ hp hp' M hij, Measure.integral_compProd hi]
        simp only [h1]
    _ = _ := integral_map hg.aemeasurable h2.aestronglyMeasurable

end SpinGlass.Sph
