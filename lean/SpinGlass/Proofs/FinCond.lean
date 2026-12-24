module

public import SpinGlass.Proofs.NetLimit

/-! The marginal law and the conditional law of the limiting array. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass

variable {β : ℝ} {μ : ProbabilityMeasure Level}

private abbrev History (l : ℕ) :=
  {p : Pair // p.1.2 < l} → Set.Icc (-1 : ℝ) 1

private lemma measurable_magnitude_aux : Measurable magnitude := by
  unfold magnitude
  fun_prop

private lemma measurable_rowMagnitude_aux (a : ℕ) :
    Measurable (fun r : Arr => magnitude (r (rowPair a))) :=
  measurable_magnitude_aux.comp (measurable_pi_apply _)

private lemma measurable_past_aux (l : ℕ) : Measurable (past l) := by
  unfold past
  fun_prop

private lemma boundedBorel_indicator_one_aux
    {E : Type*} [MeasurableSpace E] (A : Set E) (hA : MeasurableSet A) :
    boundedBorel (A.indicator (fun _ => (1 : ℝ))) := by
  classical
  refine ⟨measurable_const.indicator hA, ⟨1, ?_⟩⟩
  intro x
  by_cases hx : x ∈ A <;> simp [hx]

private lemma integral_comp_indicator_one_aux
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsFiniteMeasure P]
    (X : Ω → E) (hX : Measurable X)
    (A : Set E) (hA : MeasurableSet A) :
    (∫ ω, A.indicator (fun _ => (1 : ℝ)) (X ω) ∂P) =
      P.real (X ⁻¹' A) := by
  classical
  have hfun :
      (fun ω => A.indicator (fun _ => (1 : ℝ)) (X ω)) =
        (X ⁻¹' A).indicator (fun _ => (1 : ℝ)) := by
    funext ω
    by_cases hω : X ω ∈ A <;> simp [hω]
  rw [hfun]
  exact integral_indicator_one (hA.preimage hX)

private lemma integral_indicator_mul_indicator_aux
    {Ω E D : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace D]
    (P : Measure Ω) [IsFiniteMeasure P]
    (X : Ω → E) (Y : Ω → D) (hX : Measurable X) (hY : Measurable Y)
    (A : Set E) (B : Set D) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (∫ ω, A.indicator (fun _ => (1 : ℝ)) (X ω) *
        B.indicator (fun _ => (1 : ℝ)) (Y ω) ∂P) =
      P.real (X ⁻¹' A ∩ Y ⁻¹' B) := by
  classical
  have hfun :
      (fun ω => A.indicator (fun _ => (1 : ℝ)) (X ω) *
        B.indicator (fun _ => (1 : ℝ)) (Y ω)) =
        (X ⁻¹' A ∩ Y ⁻¹' B).indicator (fun _ => (1 : ℝ)) := by
    funext ω
    by_cases hωA : X ω ∈ A <;>
      by_cases hωB : Y ω ∈ B <;> simp [hωA, hωB]
  rw [hfun]
  exact integral_indicator_one ((hA.preimage hX).inter (hB.preimage hY))

private lemma row_magnitude_integral_aux
    (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ)
    (ψ : Level → ℝ) (hψ : boundedBorel ψ) :
    (∫ r, ψ (magnitude (r (rowPair 0))) ∂(signedLaw μ : Measure Arr)) =
      ∫ q, ψ q ∂(μ : Measure Level) := by
  have hF : boundedBorel (fun _ : History 1 => (1 : ℝ)) := by
    refine ⟨measurable_const, ⟨1, ?_⟩⟩
    intro x
    norm_num
  have h := (signed_identities C hβ hμ).1 1 (by omega)
    (fun _ => (1 : ℝ)) ψ hF hψ
  simpa using h

theorem marginal_law (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ) :
    (signedLaw μ : Measure Arr).map (fun r => magnitude (r (rowPair 0))) =
      (μ : Measure Level) := by
  classical
  let Y : Arr → Level := fun r => magnitude (r (rowPair 0))
  have hY : Measurable Y := measurable_rowMagnitude_aux 0
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply hY hA]
  have hid :
      (∫ r, A.indicator (fun _ => (1 : ℝ)) (Y r)
        ∂(signedLaw μ : Measure Arr)) =
      ∫ q, A.indicator (fun _ => (1 : ℝ)) q ∂(μ : Measure Level) :=
    row_magnitude_integral_aux C hβ hμ _
      (boundedBorel_indicator_one_aux A hA)
  have hAint :
      (∫ q, A.indicator (fun _ => (1 : ℝ)) q ∂(μ : Measure Level)) =
        (μ : Measure Level).real A := by
    exact integral_indicator_one hA
  rw [integral_comp_indicator_one_aux (signedLaw μ : Measure Arr) Y hY A hA,
    hAint] at hid
  simp only [measureReal_def] at hid
  calc
    (signedLaw μ : Measure Arr) (Y ⁻¹' A) =
        ENNReal.ofReal (((signedLaw μ : Measure Arr) (Y ⁻¹' A)).toReal) :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ = ENNReal.ofReal (((μ : Measure Level) A).toReal) :=
      congrArg ENNReal.ofReal hid
    _ = (μ : Measure Level) A :=
      ENNReal.ofReal_toReal (measure_ne_top _ _)

private def historyLevel (l a : ℕ) (x : History l) : Level :=
  if h : a + 1 < l then
    magnitude (x ⟨rowPair a, h⟩)
  else
    ⟨0, by constructor <;> norm_num⟩

private lemma measurable_historyLevel_aux (l a : ℕ) :
    Measurable (historyLevel l a) := by
  unfold historyLevel
  split_ifs
  · exact measurable_magnitude_aux.comp (measurable_pi_apply _)
  · exact measurable_const

private lemma historyLevel_past_aux (l a : ℕ)
    (ha : a ∈ Finset.range (l - 1)) (r : Arr) :
    historyLevel l a (past l r) = magnitude (r (rowPair a)) := by
  have h : a + 1 < l := by
    have := Finset.mem_range.mp ha
    omega
  simp only [historyLevel, dif_pos h, past]

private lemma measurable_dirac_finset_sum_aux
    {E : Type*} [MeasurableSpace E]
    (s : Finset ℕ) (Z : ℕ → E → Level)
    (hZ : ∀ a ∈ s, Measurable (Z a)) :
    Measurable (fun x => ∑ a ∈ s, Measure.dirac (Z a x)) := by
  classical
  revert hZ
  induction s using Finset.induction_on with
  | empty =>
      intro hZ
      simpa using
        (measurable_const : Measurable (fun _ : E => (0 : Measure Level)))
  | @insert a s ha ih =>
      intro hZ
      have hm : Measurable (fun x => Measure.dirac (Z a x)) :=
        Measure.measurable_dirac.comp (hZ a (by simp))
      have hs : Measurable (fun x => ∑ b ∈ s, Measure.dirac (Z b x)) :=
        ih (fun b hb => hZ b (by simp [hb]))
      convert hm.add hs using 1 <;>
        ext x B hB <;>
        simp [Finset.sum_insert ha]

private lemma lintegral_finset_indicator_const_aux
    {E : Type*} [MeasurableSpace E]
    (M : Measure E) (s : Finset ℕ) (D : ℕ → Set E)
    (hD : ∀ a ∈ s, MeasurableSet (D a)) (c : ℝ≥0∞) :
    (∫⁻ x, ∑ a ∈ s, (D a).indicator (fun _ => c) x ∂M) =
      ∑ a ∈ s, c * M (D a) := by
  classical
  revert hD
  induction s using Finset.induction_on with
  | empty =>
      intro hD
      simp
  | @insert a s ha ih =>
      intro hD
      simp only [Finset.sum_insert ha]
      rw [lintegral_add_left
        (measurable_const.indicator (hD a (by simp)))]
      have hia :
          (∫⁻ x, (D a).indicator (fun _ => c) x ∂M) =
            c * M (D a) := by
        rw [lintegral_indicator (hD a (by simp))]
        simp
      rw [hia, ih (fun b hb => hD b (by simp [hb]))]

private lemma finite_mixture_compProd_real_rectangle_aux
    {E : Type*} [MeasurableSpace E]
    (M : Measure E) [IsFiniteMeasure M]
    (ν : ProbabilityMeasure Level)
    (Z : ℕ → E → Level) (s : Finset ℕ) (n : ℕ)
    (hZ : ∀ a ∈ s, Measurable (Z a))
    (κ : Kernel E Level) [IsMarkovKernel κ]
    (hκ : ∀ x, κ x = (n : ℝ≥0∞)⁻¹ •
      ((ν : Measure Level) + ∑ a ∈ s, Measure.dirac (Z a x)))
    (A : Set E) (B : Set Level) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (M ⊗ₘ κ).real (A ×ˢ B) =
      1 / (n : ℝ) * (M.real A * (ν : Measure Level).real B) +
      1 / (n : ℝ) * ∑ a ∈ s, M.real (A ∩ (Z a) ⁻¹' B) := by
  classical
  let c : ℝ≥0∞ := (n : ℝ≥0∞)⁻¹
  let D : ℕ → Set E := fun a => (Z a) ⁻¹' B
  have hD : ∀ a ∈ s, MeasurableSet (D a) :=
    fun a ha => hB.preimage (hZ a ha)
  have heval (x : E) :
      κ x B = c * (ν : Measure Level) B +
        ∑ a ∈ s, (D a).indicator (fun _ => c) x := by
    rw [hκ x]
    simp only [Measure.smul_apply, smul_eq_mul, Measure.add_apply,
      Measure.coe_finsetSum, Finset.sum_apply, mul_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro a ha
    by_cases hx : Z a x ∈ B <;>
      simp [Measure.dirac_apply' _ hB, D, hx, c]
  have hmass :
      (M ⊗ₘ κ) (A ×ˢ B) =
        c * ((ν : Measure Level) B * M A +
          ∑ a ∈ s, M (A ∩ (Z a) ⁻¹' B)) := by
    rw [Measure.compProd_apply_prod hA hB]
    simp_rw [heval]
    rw [lintegral_add_left measurable_const,
      lintegral_finset_indicator_const_aux (M.restrict A) s D hD c]
    simp only [lintegral_const, Measure.restrict_apply_univ]
    have hsum :
        (∑ a ∈ s, c * (M.restrict A) (D a)) =
          c * ∑ a ∈ s, M (A ∩ (Z a) ⁻¹' B) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Measure.restrict_apply (hD a ha)]
      simp only [D, Set.inter_comm]
    rw [hsum, mul_assoc, ← mul_add]
  have hprod :
      (ν : Measure Level) B * M A ≠ ⊤ :=
    ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  have hsfin :
      (∑ a ∈ s, M (A ∩ (Z a) ⁻¹' B)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr (fun a _ => measure_ne_top _ _)
  have hc : c.toReal = 1 / (n : ℝ) := by
    simp [c, one_div]
  change ((M ⊗ₘ κ) (A ×ˢ B)).toReal = _
  rw [hmass, ENNReal.toReal_mul, hc,
    ENNReal.toReal_add hprod hsfin, ENNReal.toReal_mul,
    ENNReal.toReal_sum (fun a _ => measure_ne_top _ _)]
  simp only [measureReal_def]
  ring

private lemma finite_mixture_condDistrib_of_rectangles_aux
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [StandardBorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : ProbabilityMeasure Level)
    (X : Ω → E) (Y : Ω → Level) (Z : ℕ → E → Level)
    (s : Finset ℕ) (n : ℕ) (hn : n = s.card + 1)
    (hX : Measurable X) (hY : Measurable Y)
    (hZ : ∀ a ∈ s, Measurable (Z a))
    (hrect : ∀ (A : Set E) (B : Set Level), MeasurableSet A → MeasurableSet B →
      P.real (X ⁻¹' A ∩ Y ⁻¹' B) =
        1 / (n : ℝ) * (P.real (X ⁻¹' A) * (ν : Measure Level).real B) +
        1 / (n : ℝ) * ∑ a ∈ s,
          P.real (X ⁻¹' A ∩ (Z a ∘ X) ⁻¹' B)) :
    ∀ᵐ ω ∂P, condDistrib Y X P (X ω) =
      (n : ℝ≥0∞)⁻¹ • ((ν : Measure Level) +
        ∑ a ∈ s, Measure.dirac (Z a (X ω))) := by
  classical
  have hsum_meas :
      Measurable (fun x => ∑ a ∈ s, Measure.dirac (Z a x)) :=
    measurable_dirac_finset_sum_aux s Z hZ
  let κ : Kernel E Level :=
    ⟨fun x => (n : ℝ≥0∞)⁻¹ •
        ((ν : Measure Level) + ∑ a ∈ s, Measure.dirac (Z a x)),
      by
        have hν : Measurable (fun _ : E => (ν : Measure Level)) :=
          measurable_const
        have hadd : Measurable (fun x : E =>
            (ν : Measure Level) + ∑ a ∈ s, Measure.dirac (Z a x)) :=
          hν.add hsum_meas
        refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
        simpa only [Measure.smul_apply, smul_eq_mul, Function.comp_def] using
          ((Measure.measurable_coe hB).comp hadd).const_mul
            ((n : ℝ≥0∞)⁻¹)⟩
  have hn_nat : n ≠ 0 := by omega
  have hn_zero : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn_nat
  have hmass (x : E) : κ x Set.univ = 1 := by
    change ((n : ℝ≥0∞)⁻¹ •
      ((ν : Measure Level) + ∑ a ∈ s, Measure.dirac (Z a x))) Set.univ = 1
    simp only [Measure.smul_apply, smul_eq_mul, Measure.add_apply,
      Measure.coe_finsetSum, Finset.sum_apply, measure_univ,
      Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [show (1 : ℝ≥0∞) + (s.card : ℝ≥0∞) = (n : ℝ≥0∞) by
      rw [hn, Nat.cast_add, Nat.cast_one]
      exact add_comm _ _]
    exact ENNReal.inv_mul_cancel hn_zero (by simp)
  letI : IsMarkovKernel κ := ⟨fun x => ⟨hmass x⟩⟩
  have hcomp :
      P.map (fun ω => (X ω, Y ω)) = (P.map X) ⊗ₘ κ := by
    apply Measure.ext_prod
    intro A B hA hB
    have hleft :
        (P.map (fun ω => (X ω, Y ω))).real (A ×ˢ B) =
          P.real (X ⁻¹' A ∩ Y ⁻¹' B) := by
      rw [measureReal_def,
        Measure.map_apply (Measurable.prod hX hY) (hA.prod hB)]
      rfl
    have hmapA :
        (P.map X).real A = P.real (X ⁻¹' A) := by
      simp only [measureReal_def, Measure.map_apply hX hA]
    have hmapZ (a : ℕ) (ha : a ∈ s) :
        (P.map X).real (A ∩ (Z a) ⁻¹' B) =
          P.real (X ⁻¹' A ∩ (Z a ∘ X) ⁻¹' B) := by
      rw [measureReal_def,
        Measure.map_apply hX (hA.inter (hB.preimage (hZ a ha)))]
      rfl
    have hsum :
        (∑ a ∈ s, (P.map X).real (A ∩ (Z a) ⁻¹' B)) =
          ∑ a ∈ s, P.real (X ⁻¹' A ∩ (Z a ∘ X) ⁻¹' B) := by
      apply Finset.sum_congr rfl
      intro a ha
      exact hmapZ a ha
    have hright := finite_mixture_compProd_real_rectangle_aux
      (P.map X) ν Z s n hZ κ (fun _ => rfl) A B hA hB
    rw [hmapA, hsum] at hright
    have hreal :
        (P.map (fun ω => (X ω, Y ω))).real (A ×ˢ B) =
          ((P.map X) ⊗ₘ κ).real (A ×ˢ B) :=
      hleft.trans ((hrect A B hA hB).trans hright.symm)
    calc
      (P.map (fun ω => (X ω, Y ω))) (A ×ˢ B) =
          ENNReal.ofReal
            ((P.map (fun ω => (X ω, Y ω))).real (A ×ˢ B)) :=
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ = ENNReal.ofReal (((P.map X) ⊗ₘ κ).real (A ×ˢ B)) :=
        congrArg ENNReal.ofReal hreal
      _ = ((P.map X) ⊗ₘ κ) (A ×ˢ B) :=
        ENNReal.ofReal_toReal (measure_ne_top _ _)
  have heq : condDistrib Y X P =ᵐ[P.map X] κ :=
    condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hX hY hcomp
  have hpull :
      ∀ᵐ ω ∂P, condDistrib Y X P (X ω) = κ (X ω) :=
    ae_of_ae_map hX.aemeasurable heq
  exact hpull

private lemma finite_mixture_condDistrib_of_tests_aux
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [StandardBorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : ProbabilityMeasure Level)
    (X : Ω → E) (Y : Ω → Level) (Z : ℕ → E → Level)
    (s : Finset ℕ) (n : ℕ) (hn : n = s.card + 1)
    (hX : Measurable X) (hY : Measurable Y)
    (hZ : ∀ a ∈ s, Measurable (Z a))
    (htest : ∀ (F : E → ℝ) (ψ : Level → ℝ), boundedBorel F → boundedBorel ψ →
      (∫ ω, F (X ω) * ψ (Y ω) ∂P) =
        1 / (n : ℝ) * ((∫ ω, F (X ω) ∂P) *
          ∫ q, ψ q ∂(ν : Measure Level)) +
        1 / (n : ℝ) * ∑ a ∈ s,
          ∫ ω, F (X ω) * ψ (Z a (X ω)) ∂P) :
    ∀ᵐ ω ∂P, condDistrib Y X P (X ω) =
      (n : ℝ≥0∞)⁻¹ • ((ν : Measure Level) +
        ∑ a ∈ s, Measure.dirac (Z a (X ω))) := by
  classical
  refine finite_mixture_condDistrib_of_rectangles_aux
    P ν X Y Z s n hn hX hY hZ ?_
  intro A B hA hB
  have ht := htest
    (A.indicator (fun _ => (1 : ℝ)))
    (B.indicator (fun _ => (1 : ℝ)))
    (boundedBorel_indicator_one_aux A hA)
    (boundedBorel_indicator_one_aux B hB)
  have hBint :
      (∫ q, B.indicator (fun _ => (1 : ℝ)) q ∂(ν : Measure Level)) =
        (ν : Measure Level).real B := by
    exact integral_indicator_one hB
  rw [integral_indicator_mul_indicator_aux P X Y hX hY A B hA hB,
    integral_comp_indicator_one_aux P X hX A hA, hBint] at ht
  have hsum :
      (∑ a ∈ s,
        ∫ ω, A.indicator (fun _ => (1 : ℝ)) (X ω) *
          B.indicator (fun _ => (1 : ℝ)) (Z a (X ω)) ∂P) =
      ∑ a ∈ s, P.real (X ⁻¹' A ∩ (Z a ∘ X) ⁻¹' B) := by
    apply Finset.sum_congr rfl
    intro a ha
    exact integral_indicator_mul_indicator_aux P X (Z a ∘ X) hX
      ((hZ a ha).comp hX) A B hA hB
  rw [hsum] at ht
  exact ht

theorem conditional_law (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ)
    (l : ℕ) (hl : 1 ≤ l) :
    ∀ᵐ r ∂(signedLaw μ : Measure Arr),
      condDistrib (fun r : Arr => magnitude (r (rowPair (l - 1)))) (past l)
          (signedLaw μ : Measure Arr) (past l r) =
        (l : ℝ≥0∞)⁻¹ • ((μ : Measure Level) +
          ∑ a ∈ Finset.range (l - 1), Measure.dirac (magnitude (r (rowPair a)))) := by
  classical
  have htest :
      ∀ (F : History l → ℝ) (ψ : Level → ℝ), boundedBorel F → boundedBorel ψ →
      (∫ r, F (past l r) * ψ (magnitude (r (rowPair (l - 1))))
        ∂(signedLaw μ : Measure Arr)) =
        1 / (l : ℝ) * ((∫ r, F (past l r) ∂(signedLaw μ : Measure Arr)) *
          ∫ q, ψ q ∂(μ : Measure Level)) +
        1 / (l : ℝ) * ∑ a ∈ Finset.range (l - 1),
          ∫ r, F (past l r) * ψ (historyLevel l a (past l r))
            ∂(signedLaw μ : Measure Arr) := by
    intro F ψ hF hψ
    have hsum :
        (∑ a ∈ Finset.range (l - 1),
          ∫ r, F (past l r) * ψ (historyLevel l a (past l r))
            ∂(signedLaw μ : Measure Arr)) =
        ∑ a ∈ Finset.range (l - 1),
          ∫ r, F (past l r) * ψ (magnitude (r (rowPair a)))
            ∂(signedLaw μ : Measure Arr) := by
      apply Finset.sum_congr rfl
      intro a ha
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun r =>
        congrArg (fun q : Level => F (past l r) * ψ q)
          (historyLevel_past_aux l a ha r)
    rw [hsum]
    exact (signed_identities C hβ hμ).1 l hl F ψ hF hψ
  have hcond := finite_mixture_condDistrib_of_tests_aux
    (signedLaw μ : Measure Arr) μ (past l)
    (fun r : Arr => magnitude (r (rowPair (l - 1))))
    (historyLevel l) (Finset.range (l - 1)) l
    (by simp only [Finset.card_range]; omega)
    (measurable_past_aux l) (measurable_rowMagnitude_aux (l - 1))
    (fun a _ => measurable_historyLevel_aux l a) htest
  filter_upwards [hcond] with r hr
  have hsum :
      (∑ a ∈ Finset.range (l - 1),
        Measure.dirac (historyLevel l a (past l r))) =
      ∑ a ∈ Finset.range (l - 1),
        Measure.dirac (magnitude (r (rowPair a))) := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [historyLevel_past_aux l a ha r]
  rw [hsum] at hr
  exact hr

end SpinGlass
