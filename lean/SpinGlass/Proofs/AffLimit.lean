-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.AffDefs
public import OAI.Probability.SphericalField.Positivity.JointLaw

/-! Weak limits of laws of bounded arrays of pairs of numbers, and the exact
Ghirlanda--Guerra identities of the limit from approximate ones for monomials. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open OAI.SphericalPerceptron
open scoped BoundedContinuousFunction ENNReal NNReal
namespace SpinGlass.Aff

/-- The identities up to `η` for the monomials of degree at most `d` in the two entries of
`ϕ (Q a b)`, for the first replica and all functions of the first `n ≤ d` replicas. -/
def ApproxGG (ϕ : ℝ × ℝ → ℝ × ℝ) (d : ℕ) (η : ℝ) (μ : Measure PairedOverlapArray) : Prop :=
  ∀ n, 2 ≤ n → n ≤ d → ∀ p q, p ≤ d → q ≤ d → 1 ≤ p + q →
    ∀ f : PairedOverlapBlock n → ℝ, Measurable f → (∀ B, |f B| ≤ 1) →
      |∫ Q, f (pairedBlock n Q) * (n * mono p q (ϕ (Q 0 n)) -
          ∑ b ∈ Finset.Ico 1 n, mono p q (ϕ (Q 0 b))) ∂μ -
        (∫ Q, f (pairedBlock n Q) ∂μ) * ∫ Q, mono p q (ϕ (Q 0 1)) ∂μ| ≤ η

/-- All entries lie in `[-R, R]`. -/
def Boxed (R : ℝ) (μ : Measure PairedOverlapArray) : Prop :=
  ∀ᵐ Q ∂μ, ∀ a b, |(Q a b).1| ≤ R ∧ |(Q a b).2| ≤ R

theorem ApproxGG.weaken {ϕ : ℝ × ℝ → ℝ × ℝ} {d d' : ℕ} {η η' : ℝ}
    {μ : Measure PairedOverlapArray} (h : ApproxGG ϕ d η μ) (hd : d' ≤ d) (hη : η ≤ η') :
    ApproxGG ϕ d' η' μ :=
  fun n h2 hn p q hp hq hpq f hf hb =>
    (h n h2 (hn.trans hd) p q (hp.trans hd) (hq.trans hd) hpq f hf hb).trans hη

private abbrev Sq := Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1

private def toSq (u : ℝ × ℝ) : Sq :=
  (Set.projIcc (-1) 1 (by norm_num) u.1, Set.projIcc (-1) 1 (by norm_num) u.2)

private lemma toSq_cont : Continuous toSq :=
  (continuous_projIcc.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd)

private lemma toSq_of {u : ℝ × ℝ} (h : |u.1| ≤ 1 ∧ |u.2| ≤ 1) :
    ((toSq u).1 : ℝ) = u.1 ∧ ((toSq u).2 : ℝ) = u.2 := by
  constructor
  · simp only [toSq]
    rw [Set.projIcc_of_mem _ (Set.mem_Icc.mpr (abs_le.mp h.1))]
  · simp only [toSq]
    rw [Set.projIcc_of_mem _ (Set.mem_Icc.mpr (abs_le.mp h.2))]

private def monoSq (p q : ℕ) : C(Sq, ℝ) :=
  (⟨fun k => (k.1 : ℝ), by fun_prop⟩ : C(Sq, ℝ)) ^ p *
    (⟨fun k => (k.2 : ℝ), by fun_prop⟩ : C(Sq, ℝ)) ^ q

private lemma monoSq_apply (p q : ℕ) (k : Sq) : monoSq p q k = mono p q ((k.1 : ℝ), (k.2 : ℝ)) := by
  simp [monoSq, mono]

private lemma span_mono : (Submodule.span ℝ (Set.range fun z : ℕ × ℕ => monoSq z.1 z.2)).topologicalClosure
    = ⊤ := by
  set x : C(Sq, ℝ) := ⟨fun k => (k.1 : ℝ), by fun_prop⟩ with hx
  set y : C(Sq, ℝ) := ⟨fun k => (k.2 : ℝ), by fun_prop⟩ with hy
  have hA := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    (Algebra.adjoin ℝ ({x, y} : Set C(Sq, ℝ))) (by
      intro k l hkl
      by_cases h1 : (k.1 : ℝ) = l.1
      · have h2 : (k.2 : ℝ) ≠ l.2 := fun h => hkl (Prod.ext (Subtype.ext h1) (Subtype.ext h))
        exact ⟨y, ⟨y, Algebra.subset_adjoin (by simp), rfl⟩, h2⟩
      · exact ⟨x, ⟨x, Algebra.subset_adjoin (by simp), rfl⟩, h1⟩)
  have hS : Submodule.span ℝ (Set.range fun z : ℕ × ℕ => monoSq z.1 z.2) =
      Subalgebra.toSubmodule (Algebra.adjoin ℝ ({x, y} : Set C(Sq, ℝ))) := by
    rw [Algebra.adjoin_eq_span]
    congr 1
    ext g
    simp only [Set.mem_range, Prod.exists, SetLike.mem_coe, Submonoid.mem_closure_pair]
    rfl
  rw [hS]
  apply SetLike.ext'
  rw [Submodule.topologicalClosure_coe]
  have h2 := congrArg (fun B : Subalgebra ℝ C(Sq, ℝ) => (B : Set C(Sq, ℝ))) hA
  simp only [Subalgebra.topologicalClosure_coe] at h2
  simpa using h2

private lemma bdd_int {A : Type} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
    (μ : Measure A) [IsFiniteMeasure μ] {f : A → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.measurable.aestronglyMeasurable C (Eventually.of_forall hC)

/-- The linear form `h ↦ ∫ F · h ∘ e`. -/
private def pairForm {A : Type} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (F : A → ℝ) (hF : Continuous F)
    (hF1 : ∀ x, |F x| ≤ 1) (e : A → Sq) (he : Continuous e) : C(Sq, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun h => ∫ x, F x * h (e x) ∂μ
      map_add' := fun g h => by
        have hb : ∀ g : C(Sq, ℝ), Integrable (fun x => F x * g (e x)) μ := fun g =>
          bdd_int μ (hF.mul (g.continuous.comp he)) (C := 1 * ‖g‖) fun x => by
            rw [abs_mul]
            exact mul_le_mul (hF1 x) (g.norm_coe_le_norm _) (abs_nonneg _) zero_le_one
        rw [← integral_add (hb g) (hb h)]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp [mul_add]
      map_smul' := fun a h => by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [ContinuousMap.smul_apply, smul_eq_mul]
        ring } 1 (fun h => by
      have := norm_integral_le_of_norm_le_const (μ := μ) (C := 1 * ‖h‖)
        (f := fun x => F x * h (e x)) (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hF1 x) (h.norm_coe_le_norm _) (abs_nonneg _) zero_le_one)
      simpa using this)

private lemma pairForm_apply {A : Type} [TopologicalSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (F : A → ℝ) (hF : Continuous F)
    (hF1 : ∀ x, |F x| ≤ 1) (e : A → Sq) (he : Continuous e) (h : C(Sq, ℝ)) :
    pairForm μ F hF hF1 e he h = ∫ x, F x * h (e x) ∂μ := rfl

private lemma entry_cont (a b : ℕ) : Continuous fun Q : PairedOverlapArray => Q a b :=
  (continuous_apply b).comp (continuous_apply a)

private lemma block_cont (n : ℕ) : Continuous (pairedBlock n) :=
  continuous_pi fun a => continuous_pi fun b => entry_cont a b

private lemma relabel_cont (π : Equiv.Perm ℕ) : Continuous (pairedRelabel π) :=
  continuous_pi fun a => continuous_pi fun b => entry_cont (π a) (π b)

theorem array_limit {R : ℝ} (μ : ℕ → ProbabilityMeasure PairedOverlapArray)
    (hb : ∀ j, Boxed R (μ j : Measure PairedOverlapArray)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ μ' : ProbabilityMeasure PairedOverlapArray,
      Tendsto (fun j => μ (φ j)) atTop (𝓝 μ') := by
  set B : Set PairedOverlapArray :=
    Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (-R) R ×ˢ Set.Icc (-R) R with hB
  have hBc : IsCompact B := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
    isCompact_Icc.prod isCompact_Icc
  set S : Set (ProbabilityMeasure PairedOverlapArray) :=
    {ν | (ν : Measure PairedOverlapArray) Bᶜ = 0} with hS
  have hT : IsTightMeasureSet
      {((ν : ProbabilityMeasure PairedOverlapArray) : Measure PairedOverlapArray) | ν ∈ S} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    refine ⟨B, hBc, ?_⟩
    rintro _ ⟨ν, hν, rfl⟩
    rw [show (ν : Measure PairedOverlapArray) Bᶜ = 0 from hν]
    exact zero_le
  have hmem : ∀ j, μ j ∈ closure S := fun j => subset_closure (by
    change (μ j : Measure PairedOverlapArray) Bᶜ = 0
    rw [← mem_ae_iff]
    filter_upwards [hb j] with Q hQ
    simp only [hB, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_prod, Set.mem_Icc]
    exact fun a b => ⟨abs_le.mp (hQ a b).1, abs_le.mp (hQ a b).2⟩)
  obtain ⟨μ', -, φ, hφ, hlim⟩ := (isCompact_closure_of_isTightMeasureSet hT).tendsto_subseq hmem
  exact ⟨φ, hφ, μ', hlim⟩

theorem closed_limit {μ : ℕ → ProbabilityMeasure PairedOverlapArray}
    {μ' : ProbabilityMeasure PairedOverlapArray} (ht : Tendsto μ atTop (𝓝 μ'))
    {A : Set PairedOverlapArray} (hA : IsClosed A)
    (h : ∀ j, ∀ᵐ Q ∂(μ j : Measure PairedOverlapArray), Q ∈ A) :
    ∀ᵐ Q ∂(μ' : Measure PairedOverlapArray), Q ∈ A := by
  have h1 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ht hA
  have h2 : ∀ j, (μ j : Measure PairedOverlapArray) A = 1 := fun j =>
    (mem_ae_iff_prob_eq_one hA.measurableSet).mp (h j)
  simp only [h2, limsup_const] at h1
  exact (prob_compl_eq_zero_iff hA.measurableSet).mpr (le_antisymm prob_le_one h1)

theorem swap_limit {μ : ℕ → ProbabilityMeasure PairedOverlapArray}
    {μ' : ProbabilityMeasure PairedOverlapArray} (ht : Tendsto μ atTop (𝓝 μ'))
    (h : ∀ j, PairedSwapInvariant (μ j : Measure PairedOverlapArray)) :
    PairedSwapInvariant (μ' : Measure PairedOverlapArray) := by
  intro a b
  have hc := relabel_cont (Equiv.swap a b)
  refine ⟨hc.measurable, ?_⟩
  have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μ μ' ht hc
  have h2 : (fun j => (μ j).map (pairedRelabel (Equiv.swap a b))) = μ := by
    funext j
    apply Subtype.ext
    exact (h j a b).map_eq
  rw [h2] at h1
  have h3 := tendsto_nhds_unique h1 ht
  exact congrArg (fun ν : ProbabilityMeasure PairedOverlapArray => (ν : Measure PairedOverlapArray)) h3

/-- The defect of the identity for the test function `F` of the first `n` replicas. -/
private def defect (μ : ProbabilityMeasure PairedOverlapArray) (ϕ : ℝ × ℝ → ℝ × ℝ)
    (hϕ : Continuous ϕ) (n : ℕ) (F : PairedOverlapBlock n → ℝ) (hF : Continuous F)
    (hF1 : ∀ B, |F B| ≤ 1) : C(Sq, ℝ) →L[ℝ] ℝ :=
  let I : ℕ → C(Sq, ℝ) →L[ℝ] ℝ := fun b =>
    pairForm (μ : Measure PairedOverlapArray) (fun Q => F (pairedBlock n Q))
      (hF.comp (block_cont n)) (fun Q => hF1 _) (fun Q => toSq (ϕ (Q 0 b)))
      (toSq_cont.comp (hϕ.comp (entry_cont 0 b)))
  (n : ℝ) • I n - ∑ b ∈ Finset.Ico 1 n, I b -
    (∫ Q, F (pairedBlock n Q) ∂(μ : Measure PairedOverlapArray)) •
      pairForm (μ : Measure PairedOverlapArray) (fun _ => 1) continuous_const (fun _ => by simp)
        (fun Q => toSq (ϕ (Q 0 1))) (toSq_cont.comp (hϕ.comp (entry_cont 0 1)))

private lemma defect_apply (μ : ProbabilityMeasure PairedOverlapArray) (ϕ : ℝ × ℝ → ℝ × ℝ)
    (hϕ : Continuous ϕ) (n : ℕ) (F : PairedOverlapBlock n → ℝ) (hF : Continuous F)
    (hF1 : ∀ B, |F B| ≤ 1) (h : C(Sq, ℝ)) :
    defect μ ϕ hϕ n F hF hF1 h =
      n * ∫ Q, F (pairedBlock n Q) * h (toSq (ϕ (Q 0 n))) ∂(μ : Measure PairedOverlapArray) -
      ∑ b ∈ Finset.Ico 1 n,
        ∫ Q, F (pairedBlock n Q) * h (toSq (ϕ (Q 0 b))) ∂(μ : Measure PairedOverlapArray) -
      (∫ Q, F (pairedBlock n Q) ∂(μ : Measure PairedOverlapArray)) *
        ∫ Q, h (toSq (ϕ (Q 0 1))) ∂(μ : Measure PairedOverlapArray) := by
  simp [defect, pairForm_apply, ContinuousLinearMap.sum_apply]

private lemma defect_tendsto {μ : ℕ → ProbabilityMeasure PairedOverlapArray}
    {μ' : ProbabilityMeasure PairedOverlapArray} (ht : Tendsto μ atTop (𝓝 μ'))
    (ϕ : ℝ × ℝ → ℝ × ℝ)
    (hϕ : Continuous ϕ) (n : ℕ) (F : PairedOverlapBlock n → ℝ) (hF : Continuous F)
    (hF1 : ∀ B, |F B| ≤ 1) (h : C(Sq, ℝ)) :
    Tendsto (fun j => defect (μ j) ϕ hϕ n F hF hF1 h) atTop (𝓝 (defect μ' ϕ hϕ n F hF hF1 h)) := by
  have key : ∀ (G : PairedOverlapArray → ℝ) (C : ℝ), Continuous G → (∀ Q, |G Q| ≤ C) →
      Tendsto (fun j => ∫ Q, G Q ∂(μ j : Measure PairedOverlapArray)) atTop
        (𝓝 (∫ Q, G Q ∂(μ' : Measure PairedOverlapArray))) := fun G C hG hC =>
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht)
      (BoundedContinuousFunction.ofNormedAddCommGroup G hG C hC)
  have hFc : Continuous fun Q : PairedOverlapArray => F (pairedBlock n Q) :=
    hF.comp (block_cont n)
  have hec : ∀ b, Continuous fun Q : PairedOverlapArray => h (toSq (ϕ (Q 0 b))) := fun b =>
    h.continuous.comp (toSq_cont.comp (hϕ.comp (entry_cont 0 b)))
  have hprod : ∀ b (Q : PairedOverlapArray),
      |F (pairedBlock n Q) * h (toSq (ϕ (Q 0 b)))| ≤ 1 * ‖h‖ := fun b Q => by
    rw [abs_mul]
    exact mul_le_mul (hF1 _) (h.norm_coe_le_norm _) (abs_nonneg _) zero_le_one
  simp only [defect_apply]
  refine Tendsto.sub (Tendsto.sub ((key _ _ (hFc.mul (hec n)) (hprod n)).const_mul _) ?_) ?_
  · exact tendsto_finsetSum _ fun b _ => key _ _ (hFc.mul (hec b)) (hprod b)
  · exact (key _ 1 hFc fun Q => hF1 _).mul (key _ ‖h‖ (hec 1) fun Q => h.norm_coe_le_norm _)

private lemma defect_mono {μ : ProbabilityMeasure PairedOverlapArray} {R : ℝ}
    (hb : Boxed R (μ : Measure PairedOverlapArray))
    {ϕ : ℝ × ℝ → ℝ × ℝ} (hϕ : Continuous ϕ)
    (hϕ1 : ∀ u : ℝ × ℝ, |u.1| ≤ R → |u.2| ≤ R → |(ϕ u).1| ≤ 1 ∧ |(ϕ u).2| ≤ 1)
    {d : ℕ} {η : ℝ} (hη : 0 ≤ η) (hGG : ApproxGG ϕ d η (μ : Measure PairedOverlapArray))
    {n : ℕ} (hn : 2 ≤ n) (hnd : n ≤ d) {p q : ℕ} (hp : p ≤ d) (hq : q ≤ d)
    (F : PairedOverlapBlock n → ℝ) (hF : Continuous F) (hF1 : ∀ B, |F B| ≤ 1) :
    |defect μ ϕ hϕ n F hF hF1 (monoSq p q)| ≤ η := by
  have hFc : Continuous fun Q : PairedOverlapArray => F (pairedBlock n Q) :=
    hF.comp (block_cont n)
  have hec : ∀ b, Continuous fun Q : PairedOverlapArray => monoSq p q (toSq (ϕ (Q 0 b))) := fun b =>
    (monoSq p q).continuous.comp (toSq_cont.comp (hϕ.comp (entry_cont 0 b)))
  have hint : ∀ b, Integrable (fun Q : PairedOverlapArray =>
      F (pairedBlock n Q) * monoSq p q (toSq (ϕ (Q 0 b)))) (μ : Measure PairedOverlapArray) :=
    fun b => bdd_int _ (hFc.mul (hec b)) (C := 1 * ‖monoSq p q‖) fun Q => by
      rw [abs_mul]
      exact mul_le_mul (hF1 _) ((monoSq p q).norm_coe_le_norm _) (abs_nonneg _) zero_le_one
  have hm : ∀ᵐ Q ∂(μ : Measure PairedOverlapArray), ∀ b,
      monoSq p q (toSq (ϕ (Q 0 b))) = mono p q (ϕ (Q 0 b)) := by
    filter_upwards [hb] with Q hQ b
    have := toSq_of (hϕ1 (Q 0 b) (hQ 0 b).1 (hQ 0 b).2)
    rw [monoSq_apply, this.1, this.2]
  rw [defect_apply]
  have e1 : (n : ℝ) * ∫ Q, F (pairedBlock n Q) * monoSq p q (toSq (ϕ (Q 0 n)))
        ∂(μ : Measure PairedOverlapArray) -
      ∑ b ∈ Finset.Ico 1 n, ∫ Q, F (pairedBlock n Q) * monoSq p q (toSq (ϕ (Q 0 b)))
        ∂(μ : Measure PairedOverlapArray) =
      ∫ Q, F (pairedBlock n Q) * (n * mono p q (ϕ (Q 0 n)) -
          ∑ b ∈ Finset.Ico 1 n, mono p q (ϕ (Q 0 b))) ∂(μ : Measure PairedOverlapArray) := by
    rw [← integral_const_mul, ← integral_finsetSum _ fun b _ => hint b,
      ← integral_sub ((hint n).const_mul _) (integrable_finsetSum _ fun b _ => hint b)]
    refine integral_congr_ae ?_
    filter_upwards [hm] with Q hQ
    simp only [hQ, mul_sub, Finset.mul_sum]
    ring
  have e2 : ∫ Q, monoSq p q (toSq (ϕ (Q 0 1))) ∂(μ : Measure PairedOverlapArray) =
      ∫ Q, mono p q (ϕ (Q 0 1)) ∂(μ : Measure PairedOverlapArray) := by
    refine integral_congr_ae ?_
    filter_upwards [hm] with Q hQ
    exact hQ 1
  rw [e1, e2]
  rcases Nat.eq_zero_or_pos (p + q) with h0 | h0
  · obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
    have hc : ((Finset.Ico 1 n).card : ℝ) = n - 1 := by
      rw [Nat.card_Ico, Nat.cast_sub (by omega)]
      simp
    simp only [mono, pow_zero, mul_one, Finset.sum_const, nsmul_eq_mul, hc]
    simpa using hη
  · exact hGG n hn hnd p q hp hq h0 F hF.measurable hF1

private lemma defect_zero {R : ℝ} {μ : ℕ → ProbabilityMeasure PairedOverlapArray}
    {μ' : ProbabilityMeasure PairedOverlapArray} (ht : Tendsto μ atTop (𝓝 μ'))
    (hb : ∀ j, Boxed R (μ j : Measure PairedOverlapArray))
    {ϕ : ℝ × ℝ → ℝ × ℝ} (hϕ : Continuous ϕ)
    (hϕ1 : ∀ u : ℝ × ℝ, |u.1| ≤ R → |u.2| ≤ R → |(ϕ u).1| ≤ 1 ∧ |(ϕ u).2| ≤ 1)
    (hGG : ∀ j : ℕ, ApproxGG ϕ j (1 / ((j : ℝ) + 1)) (μ j : Measure PairedOverlapArray))
    {n : ℕ} (hn : 2 ≤ n)
    (F : PairedOverlapBlock n → ℝ) (hF : Continuous F) (hF1 : ∀ B, |F B| ≤ 1) (h : C(Sq, ℝ)) :
    defect μ' ϕ hϕ n F hF hF1 h = 0 := by
  have hle : (Submodule.span ℝ (Set.range fun z : ℕ × ℕ => monoSq z.1 z.2)).topologicalClosure ≤
      LinearMap.ker (defect μ' ϕ hϕ n F hF hF1).toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (ContinuousLinearMap.isClosed_ker _)
    rintro _ ⟨⟨p, q⟩, rfl⟩
    change defect μ' ϕ hϕ n F hF hF1 (monoSq p q) = 0
    have h1 := (defect_tendsto ht ϕ hϕ n F hF hF1 (monoSq p q)).abs
    have h2 : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h3 := le_of_tendsto_of_tendsto h1 h2 (by
      filter_upwards [eventually_ge_atTop (max n (max p q))] with j hj
      exact defect_mono (hb j) hϕ hϕ1 (by positivity) (hGG j) hn
        ((le_max_left _ _).trans hj) (((le_max_left _ _).trans (le_max_right _ _)).trans hj)
        (((le_max_right _ _).trans (le_max_right _ _)).trans hj) F hF hF1)
    exact abs_nonpos_iff.mp h3
  rw [span_mono] at hle
  exact hle (Submodule.mem_top (x := h))

private def entrywise (ϕ : ℝ × ℝ → ℝ × ℝ) (Q : PairedOverlapArray) : PairedOverlapArray :=
  fun a b => ϕ (Q a b)

private lemma entrywise_cont {ϕ : ℝ × ℝ → ℝ × ℝ} (hϕ : Continuous ϕ) :
    Continuous (entrywise ϕ) :=
  continuous_pi fun a => continuous_pi fun b => hϕ.comp (entry_cont a b)

/-- The identity for products of continuous functions. -/
private lemma gg_cont {μ' : ProbabilityMeasure PairedOverlapArray}
    {ϕ : ℝ × ℝ → ℝ × ℝ} (hϕ : Continuous ϕ)
    (hbox : ∀ᵐ Q ∂(μ' : Measure PairedOverlapArray), ∀ a b,
      |(ϕ (Q a b)).1| ≤ 1 ∧ |(ϕ (Q a b)).2| ≤ 1)
    {n : ℕ}
    (hD : ∀ (F : PairedOverlapBlock n → ℝ) (hF : Continuous F) (hF1 : ∀ B, |F B| ≤ 1)
      (h : C(Sq, ℝ)), defect μ' ϕ hϕ n F hF hF1 h = 0)
    (F : PairedOverlapBlock n →ᵇ ℝ) (ψ : ℝ × ℝ →ᵇ ℝ) :
    let ν := (μ' : Measure PairedOverlapArray).map (entrywise ϕ)
    n * ∫ Q, F (pairedBlock n Q) * ψ (Q 0 n) ∂ν =
      (∫ Q, F (pairedBlock n Q) ∂ν) * (∫ Q, ψ (Q 0 1) ∂ν) +
      ∑ b ∈ Finset.Ico 1 n, ∫ Q, F (pairedBlock n Q) * ψ (Q 0 b) ∂ν := by
  intro ν
  have hEc := entrywise_cont hϕ
  have hbc : Continuous fun Q : PairedOverlapArray => F (pairedBlock n Q) :=
    F.continuous.comp (block_cont n)
  have hpc : ∀ b, Continuous fun Q : PairedOverlapArray => ψ (Q 0 b) := fun b =>
    ψ.continuous.comp (entry_cont 0 b)
  have m1 : ∀ b, ∫ Q, F (pairedBlock n Q) * ψ (Q 0 b) ∂ν =
      ∫ Q, F (pairedBlock n (entrywise ϕ Q)) * ψ (ϕ (Q 0 b)) ∂(μ' : Measure PairedOverlapArray) :=
    fun b => integral_map hEc.measurable.aemeasurable
      (hbc.mul (hpc b)).measurable.aestronglyMeasurable
  have m2 : ∫ Q, F (pairedBlock n Q) ∂ν =
      ∫ Q, F (pairedBlock n (entrywise ϕ Q)) ∂(μ' : Measure PairedOverlapArray) :=
    integral_map hEc.measurable.aemeasurable hbc.measurable.aestronglyMeasurable
  have m3 : ∫ Q, ψ (Q 0 1) ∂ν = ∫ Q, ψ (ϕ (Q 0 1)) ∂(μ' : Measure PairedOverlapArray) :=
    integral_map hEc.measurable.aemeasurable (hpc 1).measurable.aestronglyMeasurable
  simp only [m1, m2, m3]
  set C : ℝ := ‖F‖ + 1 with hC
  have hC0 : 0 < C := by positivity
  let G : PairedOverlapBlock n → ℝ := fun B => F (fun a b => ϕ (B a b)) / C
  have hG : Continuous G := (F.continuous.comp (continuous_pi fun a => continuous_pi fun b =>
    hϕ.comp ((continuous_apply b).comp (continuous_apply a)))).div_const C
  have hG1 : ∀ B, |G B| ≤ 1 := fun B => by
    simp only [G, abs_div, abs_of_pos hC0]
    rw [div_le_one hC0]
    exact (F.norm_coe_le_norm _).trans (by simp [hC])
  let h : C(Sq, ℝ) := ⟨fun k => ψ ((k.1 : ℝ), (k.2 : ℝ)), ψ.continuous.comp (by fun_prop)⟩
  have hz := hD G hG hG1 h
  rw [defect_apply] at hz
  have hh : ∀ᵐ Q ∂(μ' : Measure PairedOverlapArray), ∀ b, h (toSq (ϕ (Q 0 b))) = ψ (ϕ (Q 0 b)) := by
    filter_upwards [hbox] with Q hQ b
    have := toSq_of (hQ 0 b)
    change ψ (((toSq (ϕ (Q 0 b))).1 : ℝ), ((toSq (ϕ (Q 0 b))).2 : ℝ)) = _
    rw [this.1, this.2]
  have k1 : ∀ b, ∫ Q, G (pairedBlock n Q) * h (toSq (ϕ (Q 0 b))) ∂(μ' : Measure PairedOverlapArray) =
      (∫ Q, F (pairedBlock n (entrywise ϕ Q)) * ψ (ϕ (Q 0 b)) ∂(μ' : Measure PairedOverlapArray)) / C := by
    intro b
    rw [← integral_div]
    refine integral_congr_ae ?_
    filter_upwards [hh] with Q hQ
    rw [hQ b, div_mul_eq_mul_div]
    rfl
  have k2 : ∫ Q, G (pairedBlock n Q) ∂(μ' : Measure PairedOverlapArray) =
      (∫ Q, F (pairedBlock n (entrywise ϕ Q)) ∂(μ' : Measure PairedOverlapArray)) / C := by
    rw [← integral_div]
    rfl
  have k3 : ∫ Q, h (toSq (ϕ (Q 0 1))) ∂(μ' : Measure PairedOverlapArray) =
      ∫ Q, ψ (ϕ (Q 0 1)) ∂(μ' : Measure PairedOverlapArray) := by
    refine integral_congr_ae ?_
    filter_upwards [hh] with Q hQ
    exact hQ 1
  simp only [k1, k2, k3] at hz
  rw [← Finset.sum_div] at hz
  field_simp at hz
  linarith

/-- The identity for sets and the first replica. -/
private lemma gg_sets {ν : Measure PairedOverlapArray} [IsProbabilityMeasure ν] {n : ℕ}
    (hc : ∀ (F : PairedOverlapBlock n →ᵇ ℝ) (ψ : ℝ × ℝ →ᵇ ℝ),
      n * ∫ Q, F (pairedBlock n Q) * ψ (Q 0 n) ∂ν =
        (∫ Q, F (pairedBlock n Q) ∂ν) * (∫ Q, ψ (Q 0 1) ∂ν) +
        ∑ b ∈ Finset.Ico 1 n, ∫ Q, F (pairedBlock n Q) * ψ (Q 0 b) ∂ν)
    {s : Set (PairedOverlapBlock n)} (hs : MeasurableSet s) {t : Set (ℝ × ℝ)}
    (ht : MeasurableSet t) :
    n * ν.real (pairedBlock n ⁻¹' s ∩ {Q | Q 0 n ∈ t}) =
      ν.real (pairedBlock n ⁻¹' s) * ν.real {Q | Q 0 1 ∈ t} +
      ∑ b ∈ Finset.Ico 1 n, ν.real (pairedBlock n ⁻¹' s ∩ {Q | Q 0 b ∈ t}) := by
  have hB : Measurable (pairedBlock n) := (block_cont n).measurable
  have hE : ∀ b, Measurable fun Q : PairedOverlapArray => Q 0 b := fun b =>
    (entry_cont 0 b).measurable
  have hBE : ∀ b, Measurable fun Q : PairedOverlapArray => (pairedBlock n Q, Q 0 b) := fun b =>
    hB.prodMk (hE b)
  let m : ℕ → Measure (PairedOverlapBlock n × (ℝ × ℝ)) := fun b =>
    ν.map fun Q => (pairedBlock n Q, Q 0 b)
  have hm : ∀ b, IsProbabilityMeasure (m b) := fun b => by
    change IsProbabilityMeasure (ν.map _)
    infer_instance
  have hp1 : IsProbabilityMeasure (ν.map (pairedBlock n)) := inferInstance
  have hp2 : IsProbabilityMeasure (ν.map fun Q : PairedOverlapArray => Q 0 1) := inferInstance
  have hi : ∀ (F : PairedOverlapBlock n →ᵇ ℝ) (ψ : ℝ × ℝ →ᵇ ℝ),
      Continuous fun z : PairedOverlapBlock n × (ℝ × ℝ) => F z.1 * ψ z.2 := fun F ψ =>
    (F.continuous.comp continuous_fst).mul (ψ.continuous.comp continuous_snd)
  have hib : ∀ (F : PairedOverlapBlock n →ᵇ ℝ) (ψ : ℝ × ℝ →ᵇ ℝ)
      (z : PairedOverlapBlock n × (ℝ × ℝ)), |F z.1 * ψ z.2| ≤ ‖F‖ * ‖ψ‖ := fun F ψ z => by
    rw [abs_mul]
    exact mul_le_mul (F.norm_coe_le_norm _) (ψ.norm_coe_le_norm _) (abs_nonneg _) (norm_nonneg _)
  have heq : (n : ℝ≥0) • m n = (ν.map (pairedBlock n)).prod (ν.map fun Q => Q 0 1) +
      ∑ b ∈ Finset.Ico 1 n, m b := by
    refine Measure.ext_of_integral_mul_boundedContinuousFunction fun F ψ => ?_
    have hmi : ∀ b, ∫ z, F z.1 * ψ z.2 ∂(m b) = ∫ Q, F (pairedBlock n Q) * ψ (Q 0 b) ∂ν := fun b =>
      integral_map (hBE b).aemeasurable (hi F ψ).measurable.aestronglyMeasurable
    rw [integral_smul_nnreal_measure, integral_add_measure (bdd_int _ (hi F ψ) (hib F ψ))
      (bdd_int _ (hi F ψ) (hib F ψ)), integral_finsetSum_measure
      fun b _ => bdd_int _ (hi F ψ) (hib F ψ), integral_prod_mul]
    simp only [hmi]
    rw [integral_map hB.aemeasurable F.continuous.measurable.aestronglyMeasurable,
      integral_map (hE 1).aemeasurable ψ.continuous.measurable.aestronglyMeasurable]
    rw [← hc F ψ, NNReal.smul_def]
    simp
  have h1 := congrArg (fun ρ : Measure (PairedOverlapBlock n × (ℝ × ℝ)) => ρ.real (s ×ˢ t)) heq
  have hmr : ∀ b, (m b).real (s ×ˢ t) = ν.real (pairedBlock n ⁻¹' s ∩ {Q | Q 0 b ∈ t}) := fun b =>
    map_measureReal_apply (hBE b) (hs.prod ht)
  have hsum : (∑ b ∈ Finset.Ico 1 n, m b).real (s ×ˢ t) =
      ∑ b ∈ Finset.Ico 1 n, (m b).real (s ×ˢ t) := by
    simp only [Measure.real, Measure.finsetSum_apply]
    exact ENNReal.toReal_sum fun b _ => measure_ne_top _ _
  have hr1 : ((ν.map (pairedBlock n)).prod (ν.map fun Q : PairedOverlapArray => Q 0 1)).real
      (s ×ˢ t) = ν.real (pairedBlock n ⁻¹' s) * ν.real {Q | Q 0 1 ∈ t} := by
    rw [measureReal_prod_prod, map_measureReal_apply hB hs, map_measureReal_apply (hE 1) ht]
    rfl
  have hr2 : ((n : ℝ≥0) • m n).real (s ×ˢ t) = n * (m n).real (s ×ˢ t) := by
    rw [measureReal_nnreal_smul_apply]
    simp
  have h2 : ((n : ℝ≥0) • m n).real (s ×ˢ t) =
      ((ν.map (pairedBlock n)).prod (ν.map fun Q : PairedOverlapArray => Q 0 1) +
        ∑ b ∈ Finset.Ico 1 n, m b).real (s ×ˢ t) := h1
  rw [measureReal_add_apply, hsum, hr1, hr2, hmr] at h2
  rw [h2]
  simp only [hmr]

theorem limit_gg {R : ℝ} {μ : ℕ → ProbabilityMeasure PairedOverlapArray}
    {μ' : ProbabilityMeasure PairedOverlapArray} (ht : Tendsto μ atTop (𝓝 μ'))
    (hb : ∀ j, Boxed R (μ j : Measure PairedOverlapArray))
    (hs : ∀ j, PairedSwapInvariant (μ j : Measure PairedOverlapArray))
    {ϕ : ℝ × ℝ → ℝ × ℝ} (hϕ : Continuous ϕ)
    (hϕ1 : ∀ u : ℝ × ℝ, |u.1| ≤ R → |u.2| ≤ R → |(ϕ u).1| ≤ 1 ∧ |(ϕ u).2| ≤ 1)
    (hGG : ∀ j : ℕ, ApproxGG ϕ j (1 / ((j : ℝ) + 1)) (μ j : Measure PairedOverlapArray)) :
    JointGhirlandaGuerra ((μ' : Measure PairedOverlapArray).map fun Q a b => ϕ (Q a b)) := by
  change JointGhirlandaGuerra ((μ' : Measure PairedOverlapArray).map (entrywise ϕ))
  have hEc := entrywise_cont hϕ
  set ν := (μ' : Measure PairedOverlapArray).map (entrywise ϕ) with hν
  have hνp : IsProbabilityMeasure ν := by rw [hν]; infer_instance
  have hclosed : IsClosed {Q : PairedOverlapArray | ∀ a b, |(Q a b).1| ≤ R ∧ |(Q a b).2| ≤ R} := by
    simp only [Set.setOf_forall]
    refine isClosed_iInter fun a => isClosed_iInter fun b => ?_
    exact (isClosed_le (continuous_fst.comp (entry_cont a b)).abs continuous_const).inter
      (isClosed_le (continuous_snd.comp (entry_cont a b)).abs continuous_const)
  have hbox := closed_limit ht hclosed hb
  have hbox' : ∀ᵐ Q ∂(μ' : Measure PairedOverlapArray), ∀ a b,
      |(ϕ (Q a b)).1| ≤ 1 ∧ |(ϕ (Q a b)).2| ≤ 1 := by
    filter_upwards [hbox] with Q hQ a b
    exact hϕ1 _ (hQ a b).1 (hQ a b).2
  have hswap : PairedSwapInvariant ν := by
    intro a b
    have h0 := swap_limit ht hs a b
    refine ⟨(relabel_cont _).measurable, ?_⟩
    rw [hν, Measure.map_map (relabel_cont _).measurable hEc.measurable,
      show pairedRelabel (Equiv.swap a b) ∘ entrywise ϕ =
        entrywise ϕ ∘ pairedRelabel (Equiv.swap a b) from rfl,
      ← Measure.map_map hEc.measurable h0.measurable, h0.map_eq]
  intro n hn i s hs' t ht'
  have hn0 : (n : ℝ) ≠ 0 := by
    have : n ≠ 0 := by omega
    exact_mod_cast this
  let z : Fin n := ⟨0, by omega⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap z i
  let π : Equiv.Perm ℕ := Equiv.swap 0 (i : ℕ)
  have hπσ : ∀ a : Fin n, π a = σ a := fun a => by
    simp only [π, σ, Equiv.swap_apply_def]
    have h0 : ((a : ℕ) = 0) ↔ a = z := by simp [z, Fin.ext_iff]
    have h1 : ((a : ℕ) = (i : ℕ)) ↔ a = i := by simp [Fin.ext_iff]
    by_cases ha : a = z
    · simp [ha, z]
    · by_cases ha' : a = i
      · by_cases hi0 : (i : ℕ) = 0
        · exact absurd (ha'.trans (Fin.ext hi0)) ha
        · have : i ≠ (⟨0, by omega⟩ : Fin n) := fun h => hi0 (by rw [h])
          simp [ha', z, hi0, this]
      · simp [ha, ha', h0, h1]
  have hπn : π n = n := Equiv.swap_apply_of_ne_of_ne (by omega) (by have := i.2; omega)
  have hπi : π i = 0 := Equiv.swap_apply_right _ _
  let s' : Set (PairedOverlapBlock n) := {B | (fun a b => B (σ a) (σ b)) ∈ s}
  have hsm : MeasurableSet s' := by
    refine hs'.preimage (f := fun B : PairedOverlapBlock n => fun a b => B (σ a) (σ b)) ?_
    exact Measurable.of_eval fun a => Measurable.of_eval fun b =>
      (measurable_pi_apply _).comp (measurable_pi_apply _)
  have hre : ∀ Q, pairedBlock n (pairedRelabel π Q) = fun a b => pairedBlock n Q (σ a) (σ b) := by
    intro Q
    funext a b
    simp only [pairedBlock, pairedRelabel, hπσ]
  have hmove : ∀ b : ℕ, ν.real (pairedBlock n ⁻¹' s ∩ {Q | Q i b ∈ t}) =
      ν.real (pairedBlock n ⁻¹' s' ∩ {Q | Q 0 (π b) ∈ t}) := by
    intro b
    have hms : MeasurableSet (pairedBlock n ⁻¹' s ∩ {Q : PairedOverlapArray | Q i b ∈ t}) :=
      (hs'.preimage (block_cont n).measurable).inter (ht'.preimage (entry_cont i b).measurable)
    rw [← (hswap 0 i).measureReal_preimage hms.nullMeasurableSet]
    congr 1
    ext Q
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [show Equiv.swap 0 (i : ℕ) = π from rfl, hre]
    simp only [pairedRelabel, hπi]
    rfl
  have hmove0 : ν.real (pairedBlock n ⁻¹' s) = ν.real (pairedBlock n ⁻¹' s') := by
    rw [← (hswap 0 i).measureReal_preimage
      (hs'.preimage (block_cont n).measurable).nullMeasurableSet]
    congr 1
    ext Q
    simp only [Set.mem_preimage]
    rw [show Equiv.swap 0 (i : ℕ) = π from rfl, hre]
    rfl
  have hmain := gg_sets (ν := ν) (n := n)
    (fun F ψ => gg_cont hϕ hbox' (defect_zero ht hb hϕ hϕ1 hGG hn) F ψ) hsm ht'
  have hsumeq : ∑ j ∈ Finset.univ.erase i, ν.real (pairedBlock n ⁻¹' s ∩ {Q | Q i j ∈ t}) =
      ∑ b ∈ Finset.Ico 1 n, ν.real (pairedBlock n ⁻¹' s' ∩ {Q | Q 0 b ∈ t}) := by
    refine Finset.sum_bij (fun j _ => (σ j : ℕ)) ?_ ?_ ?_ ?_
    · intro j hj
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      have : σ j ≠ z := fun h => hji (by
        have := congrArg σ h
        simpa [σ] using this)
      have h0 : (σ j : ℕ) ≠ 0 := fun h => this (Fin.ext h)
      exact Finset.mem_Ico.mpr ⟨by omega, (σ j).2⟩
    · intro a _ b _ hab
      exact σ.injective (Fin.ext hab)
    · intro b hb'
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hb'
      refine ⟨σ ⟨b, h2⟩, ?_, by simp [σ]⟩
      refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩
      have h3 := congrArg σ h
      simp only [σ, Equiv.swap_apply_self, Equiv.swap_apply_right, z, Fin.ext_iff] at h3
      omega
    · intro j _
      rw [hmove, hπσ]
  rw [hmove, hπn, hmove0, hsumeq]
  field_simp
  linarith

end SpinGlass.Aff
