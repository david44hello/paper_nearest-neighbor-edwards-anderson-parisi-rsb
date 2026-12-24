-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.AffIbpFin
public import SpinGlass.Proofs.AffMix
public import SpinGlass.Proofs.MomCov

/-! Gaussian integration by parts for the replicas of a countable system. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
namespace SpinGlass.Aff
variable {S Ω : Type} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
  [Nonempty S] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω → S → ℝ}
  {D : S → S → ℝ} {V : ℝ}

/-! ### Samples from a tilted law -/

omit [Countable S] [MeasurableSingletonClass S] in
private lemma boost_eq (μ : Measure S) [IsProbabilityMeasure μ] {h : S → ℝ}
    (hh : Integrable (fun s => Real.exp (h s)) μ) : (boost μ h : Measure S) = μ.tilted h := by
  have hp : IsProbabilityMeasure (μ.tilted h) := isProbabilityMeasure_tilted hh
  have h1 : boost μ h = ⟨μ.tilted h, hp⟩ := by
    unfold boost
    exact dite_eq_left hp
  rw [h1]
  rfl

private lemma pi_tilted (μ : Measure S) [IsProbabilityMeasure μ] {h : S → ℝ}
    (hh : Integrable (fun s => Real.exp (h s)) μ) (l : ℕ) :
    (Measure.pi fun _ : Fin l => μ.tilted h) =
      (Measure.pi fun _ : Fin l => μ).withDensity
        (fun s => ENNReal.ofReal (∏ b, (Real.exp (h (s b)) / ∫ t, Real.exp (h t) ∂μ))) := by
  have hp : IsProbabilityMeasure (μ.tilted h) := isProbabilityMeasure_tilted hh
  have hZ := integral_exp_pos hh
  refine Measure.ext_of_singleton fun s => ?_
  rw [Measure.pi_singleton, withDensity_apply _ (measurableSet_singleton s), lintegral_singleton,
    Measure.pi_singleton, ENNReal.ofReal_prod_of_nonneg fun b _ => by positivity,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [Measure.tilted, withDensity_apply _ (measurableSet_singleton _), lintegral_singleton]

private lemma samples_boost (μ : Measure S) [IsProbabilityMeasure μ] {h : S → ℝ}
    (hh : Integrable (fun s => Real.exp (h s)) μ) (l : ℕ) (F : (Fin l → S) → ℝ) :
    samples (boost μ h : Measure S) l F =
      (∫ s, F s * ∏ b, Real.exp (h (s b)) ∂Measure.pi fun _ : Fin l => μ) /
        (∫ t, Real.exp (h t) ∂μ) ^ l := by
  have hZ := integral_exp_pos hh
  unfold samples
  rw [boost_eq μ hh, pi_tilted μ hh, integral_withDensity_eq_integral_toReal_smul
    (measurable_of_countable _) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun b _ => by positivity),
    Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

private lemma finite_int {T : Type} [MeasurableSpace T] [MeasurableSingletonClass T] [Fintype T]
    (μ : Measure S) [IsProbabilityMeasure μ] (π : S → T) (h : T → ℝ) :
    Integrable (fun s => h (π s)) μ := by
  have hp : IsProbabilityMeasure (μ.map π) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable π).aemeasurable).mpr
      inferInstance
  exact (Integrable.of_finite (μ := μ.map π) (f := h)).comp_measurable (measurable_of_countable π)

private lemma samples_push {T : Type} [MeasurableSpace T] [MeasurableSingletonClass T] [Fintype T]
    [Nonempty T] (μ : Measure S) [IsProbabilityMeasure μ] (π : S → T) (h : T → ℝ) (l : ℕ)
    (F : (Fin l → T) → ℝ) :
    samples (boost (μ.map π) h : Measure T) l F =
      samples (boost μ (fun s => h (π s)) : Measure S) l (fun s => F fun b => π (s b)) := by
  have hπ : Measurable π := measurable_of_countable π
  have hp : IsProbabilityMeasure (μ.map π) :=
    (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).mpr inferInstance
  rw [samples_boost (μ.map π) Integrable.of_finite, samples_boost μ (finite_int μ π fun t =>
    Real.exp (h t)), integral_map hπ.aemeasurable (measurable_of_countable _).aestronglyMeasurable,
    ← Measure.pi_map_pi fun _ => hπ.aemeasurable, integral_map
      (measurable_of_countable _).aemeasurable (measurable_of_countable _).aestronglyMeasurable]

/-! ### The law of the field on a finite set -/

private lemma lin_law {ι : Type} [Fintype ι] (b : ι → ℝ) :
    (stdG ι).map (fun x => ∑ i, b i * x i) = gaussianReal 0 (∑ i, b i ^ 2).toNNReal := by
  have hv : 0 ≤ ∑ i, b i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h := gauss_cov_law (C := Unit) (E := ι) (E' := Unit) (fun _ i => b i)
    (fun _ _ => Real.sqrt (∑ i, b i ^ 2)) (fun _ _ => by
      simp only [Finset.univ_unique, Finset.sum_singleton, Real.mul_self_sqrt hv]
      exact Finset.sum_congr rfl fun i _ => by ring)
  have h1 := congrArg (fun ρ : Measure (Unit → ℝ) => ρ.map fun u => u ()) h
  have hm : ∀ {ι : Type} [Fintype ι] (b : ι → ℝ), Measurable fun (x : ι → ℝ) (_ : Unit) =>
      ∑ i, b i * x i := fun b => by fun_prop
  rw [Measure.map_map (measurable_pi_apply _) (hm b),
    Measure.map_map (measurable_pi_apply _) (hm fun _ : Unit => Real.sqrt (∑ i, b i ^ 2))] at h1
  have e1 : ((fun u : Unit → ℝ => u ()) ∘ fun (x : ι → ℝ) (_ : Unit) => ∑ i, b i * x i) =
      fun x => ∑ i, b i * x i := rfl
  have e2 : ((fun u : Unit → ℝ => u ()) ∘ fun (x : Unit → ℝ) (_ : Unit) =>
      ∑ i : Unit, Real.sqrt (∑ i, b i ^ 2) * x i) =
      (fun z => Real.sqrt (∑ i, b i ^ 2) * z) ∘ Function.eval () := by
    funext x
    simp
  have e3 : (stdG Unit).map ((fun z => Real.sqrt (∑ i, b i ^ 2) * z) ∘ Function.eval ()) =
      ((stdG Unit).map (Function.eval ())).map fun z => Real.sqrt (∑ i, b i ^ 2) * z :=
    (Measure.map_map (by fun_prop) (measurable_pi_apply _)).symm
  have e4 : (stdG Unit).map (Function.eval ()) = gaussianReal 0 1 :=
    (measurePreserving_eval (fun _ : Unit => gaussianReal 0 1) ()).map_eq
  rw [e1, e2, e3, e4, gaussianReal_map_const_mul] at h1
  rw [h1, mul_zero, mul_one]
  congr 1
  apply NNReal.eq
  rw [Real.coe_toNNReal _ hv]
  exact Real.sq_sqrt hv

omit [Countable S] [MeasurableSingletonClass S] [Nonempty S] in
private lemma field_law [Fintype S] [IsProbabilityMeasure P] (hg : GaussField P g D)
    {A : S → S → ℝ} (hA : ∀ s t, ∑ i, A s i * A t i = D s t) :
    P.map g = (stdG S).map (rowField A) := by
  classical
  have hgm : Measurable g := Measurable.of_eval hg.meas
  have hRm : Measurable (rowField A) := by
    unfold rowField
    fun_prop
  have hp1 : IsProbabilityMeasure (P.map g) :=
    (Measure.isProbabilityMeasure_map_iff hgm.aemeasurable).mpr inferInstance
  have hp2 : IsProbabilityMeasure ((stdG S).map (rowField A)) :=
    (Measure.isProbabilityMeasure_map_iff hRm.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  set a : S → ℝ := fun s => L (Pi.single s 1) with ha
  have hL : ∀ u : S → ℝ, L u = ∑ s, a s * u s := by
    intro u
    have h1 : u = ∑ s, u s • (Pi.single s (1 : ℝ) : S → ℝ) := by
      funext t
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [h1, map_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have hLm : Measurable L := L.continuous.measurable
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    Measure.map_map hLm hgm, Measure.map_map hLm hRm]
  have e1 : (L ∘ g) = fun ω => ∑ s, a s * g ω s := funext fun ω => hL _
  have e2 : (L ∘ rowField A) = fun x => ∑ i, (∑ s, a s * A s i) * x i := by
    funext x
    simp only [Function.comp_apply, hL, rowField, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => by ring
  rw [e1, e2, hg.law Finset.univ a, lin_law]
  have e3 : ∑ i, (∑ s, a s * A s i) ^ 2 = ∑ s, ∑ t, a s * a t * D s t := by
    have e4 : ∀ i, (∑ s, a s * A s i) ^ 2 = ∑ s, ∑ t, (a s * A s i) * (a t * A t i) := fun i => by
      rw [sq, Finset.sum_mul_sum]
    simp only [e4, ← hA, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => by ring
  rw [e3]

open scoped MatrixOrder ComplexOrder in
omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] [Nonempty S] in
private lemma exists_factor [Fintype S] (hsymm : ∀ s t, D s t = D t s)
    (hpsd : ∀ a : S → ℝ, 0 ≤ ∑ s, ∑ t, a s * a t * D s t) :
    ∃ A : S → S → ℝ, ∀ s t, ∑ i, A s i * A t i = D s t := by
  classical
  have hM : (Matrix.of D : Matrix S S ℝ).PosSemidef := by
    refine .of_dotProduct_mulVec_nonneg ?_ fun a => ?_
    · ext s t
      simpa using hsymm t s
    · have h := hpsd a
      convert! h using 1
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by
        ring
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  refine ⟨fun s i => B i s, fun s t => ?_⟩
  have h := congrFun (congrFun hB s) t
  simp only [Matrix.of_apply, Matrix.star_eq_conjTranspose, Matrix.mul_apply,
    Matrix.conjTranspose_apply, star_trivial] at h
  exact h.symm

/-- The same identity for a field on a finite set and any weights on it. -/
theorem ibp_field [Fintype S] (μ : Measure S) [IsProbabilityMeasure μ] (hg : GaussField P g D)
    (y : ℝ) (l : ℕ) (f : (Fin (l + 1) → S) → ℝ) :
    ∫ ω, samples (boost μ (wick D y (g ω)) : Measure S) (l + 1)
        (fun s => f s * (g ω (s 0) - y * D (s 0) (s 0))) ∂P =
      y * ∫ ω, samples (boost μ (wick D y (g ω)) : Measure S) (l + 2)
        (fun s => f (fun b => s b.castSucc) *
          (∑ b : Fin l, D (s 0) (s b.succ.castSucc) -
            (l + 1) * D (s 0) (s (Fin.last (l + 1))))) ∂P := by
  classical
  obtain ⟨A, hA⟩ := exists_factor hg.symm fun a => by simpa using hg.psd Finset.univ a
  have hcov : rowCov A = D := funext fun s => funext fun t => hA s t
  set w : S → ℝ := fun s => μ.real {s} with hw
  have hw0 : ∀ s, 0 ≤ w s := fun s => measureReal_nonneg
  have hw1 : ∑ s, w s = 1 := by
    have h := integral_fintype (μ := μ) (f := fun _ : S => (1 : ℝ)) Integrable.of_finite
    rw [integral_const, probReal_univ, one_smul] at h
    simpa only [smul_eq_mul, mul_one] using h.symm
  -- the mean over samples as a finite sum
  have key : ∀ (m : ℕ) (F : (Fin m → S) → ℝ) (u : S → ℝ),
      samples (boost μ (wick D y u) : Measure S) m F =
        ∑ s, F s * ∏ b, (w (s b) * Real.exp (wick D y u (s b)) /
          ∑ t, w t * Real.exp (wick D y u t)) := by
    intro m F u
    rw [samples_boost μ Integrable.of_finite, integral_fintype Integrable.of_finite,
      integral_fintype Integrable.of_finite, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h1 : (Measure.pi fun _ : Fin m => μ).real {s} = ∏ b, w (s b) := by
      rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
      rfl
    rw [h1, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    simp only [smul_eq_mul]
    ring
  have hgm : Measurable g := Measurable.of_eval hg.meas
  have hRm : Measurable (rowField A) := by
    unfold rowField
    fun_prop
  have move : ∀ Φ : (S → ℝ) → ℝ, Measurable Φ →
      ∫ ω, Φ (g ω) ∂P = ∫ x, Φ (rowField A x) ∂stdG S := by
    intro Φ hΦ
    rw [← integral_map hgm.aemeasurable hΦ.aestronglyMeasurable, field_law hg hA,
      integral_map hRm.aemeasurable hΦ.aestronglyMeasurable]
  have hwm : ∀ t, Measurable fun u : S → ℝ => w t * Real.exp (wick D y u t) := fun t => by
    unfold wick
    fun_prop
  have hprod : ∀ (m : ℕ) (s : Fin m → S), Measurable fun u : S → ℝ =>
      ∏ b, (w (s b) * Real.exp (wick D y u (s b)) / ∑ t, w t * Real.exp (wick D y u t)) :=
    fun m s => Finset.measurable_prod _ fun b _ =>
      (hwm _).div (Finset.measurable_sum _ fun t _ => hwm t)
  simp only [key]
  rw [move (fun u => ∑ s : Fin (l + 1) → S, f s * (u (s 0) - y * D (s 0) (s 0)) *
      ∏ b, (w (s b) * Real.exp (wick D y u (s b)) / ∑ t, w t * Real.exp (wick D y u t)))
      (Finset.measurable_sum _ fun s _ => Measurable.mul (by fun_prop) (hprod _ s)),
    move (fun u => ∑ s : Fin (l + 2) → S, f (fun b => s b.castSucc) *
        (∑ b : Fin l, D (s 0) (s b.succ.castSucc) - (l + 1) * D (s 0) (s (Fin.last (l + 1)))) *
      ∏ b, (w (s b) * Real.exp (wick D y u (s b)) / ∑ t, w t * Real.exp (wick D y u t)))
      (Finset.measurable_sum _ fun s _ => (hprod _ s).const_mul _)]
  have h := ibp_finite hw0 (by rw [hw1]; exact one_pos) A y l f
  simp only [weight, hcov] at h
  exact h

/-! ### Passage to a countable set -/

omit [Countable S] [MeasurableSingletonClass S] [Nonempty S] in
private lemma gauss_restrict (hg : GaussField P g D) (T : Set S) :
    GaussField P (fun ω (t : T) => g ω t) (fun t t' : T => D t t') := by
  classical
  have key : ∀ (t : Finset T) (a : T → ℝ), ∃ (t' : Finset S) (a' : S → ℝ),
      (∀ F : S → ℝ, ∑ s ∈ t', a' s * F s = ∑ s ∈ t, a s * F s) ∧
      ∑ s ∈ t', ∑ s' ∈ t', a' s * a' s' * D s s' = ∑ s ∈ t, ∑ s' ∈ t, a s * a s' * D s s' := by
    intro t a
    refine ⟨t.map (Function.Embedding.subtype _), fun s => if h : s ∈ T then a ⟨s, h⟩ else 0,
      fun F => ?_, ?_⟩
    · rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun s _ => by simp
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun s' _ => by simp
  refine ⟨fun t => hg.meas t, fun t t' => hg.symm t t', fun t a => ?_, fun t a => ?_⟩
  · obtain ⟨t', a', -, h2⟩ := key t a
    rw [← h2]
    exact hg.psd t' a'
  · obtain ⟨t', a', h1, h2⟩ := key t a
    rw [← h2, ← hg.law t' a']
    congr 1
    funext ω
    exact (h1 (g ω)).symm

/-- The identity after all points are moved into a finite set. -/
private lemma finite_ident (μ : Measure S) [IsProbabilityMeasure μ] (hg : GaussField P g D)
    (y : ℝ) (l : ℕ) (f : (Fin (l + 1) → S) → ℝ) {q : S → S} (hq : (Set.range q).Finite) :
    ∫ ω, samples (boost μ (fun s => wick D y (g ω) (q s)) : Measure S) (l + 1)
        (fun s => f (fun b => q (s b)) * (g ω (q (s 0)) - y * D (q (s 0)) (q (s 0)))) ∂P =
      y * ∫ ω, samples (boost μ (fun s => wick D y (g ω) (q s)) : Measure S) (l + 2)
        (fun s => f (fun b => q (s b.castSucc)) *
          (∑ b : Fin l, D (q (s 0)) (q (s b.succ.castSucc)) -
            (l + 1) * D (q (s 0)) (q (s (Fin.last (l + 1)))))) ∂P := by
  have hF : Fintype (Set.range q) := hq.fintype
  let π : S → Set.range q := Set.rangeFactorization q
  have hne : Nonempty (Set.range q) := ⟨π (Classical.arbitrary S)⟩
  have hp : IsProbabilityMeasure (μ.map π) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable π).aemeasurable).mpr
      inferInstance
  have h := ibp_field (μ.map π) (gauss_restrict hg (Set.range q)) y l fun s => f fun b => s b
  simp only [samples_push] at h
  exact h

/-- Convergence of the means over samples when the points settle. -/
private lemma samples_lim (μ : Measure S) [IsProbabilityMeasure μ] {h : S → ℝ}
    (hh : Integrable (fun s => Real.exp (h s)) μ) {q : ℕ → S → S} {s₀ : S}
    (hq : ∀ s, ∀ᶠ M in atTop, q M s = s) (hq0 : ∀ M s, q M s = s ∨ q M s = s₀)
    (hqf : ∀ M, (Set.range (q M)).Finite) {n : ℕ}
    {G : (Fin (n + 1) → S) → ℝ} {κ : S → ℝ} (hκ : Integrable κ μ) (hκ0 : ∀ s, 0 ≤ κ s)
    (hG : ∀ s, |G s| * Real.exp (h (s 0)) ≤ κ (s 0)) :
    Tendsto (fun M => samples (boost μ (fun s => h (q M s)) : Measure S) (n + 1)
      (fun s => G fun b => q M (s b))) atTop (𝓝 (samples (boost μ h : Measure S) (n + 1) G)) := by
  have hexp : ∀ M s, Real.exp (h (q M s)) ≤ Real.exp (h s) + Real.exp (h s₀) := fun M s => by
    rcases hq0 M s with e | e <;> rw [e] <;> linarith [Real.exp_pos (h s), Real.exp_pos (h s₀)]
  have hhM : ∀ M, Integrable (fun s => Real.exp (h (q M s))) μ := fun M =>
    (hh.add (integrable_const (Real.exp (h s₀)))).mono'
      (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact hexp M s)
  have hZ := integral_exp_pos hh
  have hZt : Tendsto (fun M => ∫ s, Real.exp (h (q M s)) ∂μ) atTop
      (𝓝 (∫ s, Real.exp (h s) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun s => Real.exp (h s) + Real.exp (h s₀))
      (fun M => (measurable_of_countable _).aestronglyMeasurable)
      (hh.add (integrable_const _)) (fun M => Eventually.of_forall fun s => ?_)
      (Eventually.of_forall fun s => ?_)
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hexp M s
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hq s] with M hM
      rw [hM]
  let K : Fin (n + 1) → S → ℝ := Fin.cons (fun s => κ s + κ s₀)
    fun _ s => Real.exp (h s) + Real.exp (h s₀)
  have hK : Integrable (fun s : Fin (n + 1) → S => ∏ b, K b (s b))
      (Measure.pi fun _ : Fin (n + 1) => μ) := by
    refine Integrable.fintype_prod fun b => ?_
    refine Fin.cases ?_ (fun i => ?_) b
    · exact hκ.add (integrable_const _)
    · exact hh.add (integrable_const _)
  have hN : Tendsto (fun M => ∫ s, G (fun b => q M (s b)) * ∏ b, Real.exp (h (q M (s b)))
      ∂Measure.pi fun _ : Fin (n + 1) => μ) atTop
      (𝓝 (∫ s, G s * ∏ b, Real.exp (h (s b)) ∂Measure.pi fun _ : Fin (n + 1) => μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun s => ∏ b, K b (s b))
      (fun M => (measurable_of_countable _).aestronglyMeasurable) hK
      (fun M => Eventually.of_forall fun s => ?_) (Eventually.of_forall fun s => ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun b _ =>
        (Real.exp_pos _).le), Fin.prod_univ_succ, Fin.prod_univ_succ, ← mul_assoc]
      refine mul_le_mul ((hG fun b => q M (s b)).trans ?_) ?_
        (Finset.prod_nonneg fun b _ => (Real.exp_pos _).le) ?_
      · change κ (q M (s 0)) ≤ κ (s 0) + κ s₀
        rcases hq0 M (s 0) with e | e <;> rw [e] <;> linarith [hκ0 (s 0), hκ0 s₀]
      · exact Finset.prod_le_prod₀ (fun b _ => (Real.exp_pos _).le) fun b _ => hexp M _
      · exact add_nonneg (hκ0 _) (hκ0 _)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_all.mpr fun b => hq (s b)] with M hM
      simp only [hM]
  have hS : ∀ M, samples (boost μ (fun s => h (q M s)) : Measure S) (n + 1)
      (fun s => G fun b => q M (s b)) =
      (∫ s, G (fun b => q M (s b)) * ∏ b, Real.exp (h (q M (s b)))
      ∂Measure.pi fun _ : Fin (n + 1) => μ) / (∫ s, Real.exp (h (q M s)) ∂μ) ^ (n + 1) :=
    fun M => samples_boost μ (hhM M) _ _
  simp only [hS]
  rw [samples_boost μ hh]
  exact hN.div (hZt.pow _) (pow_pos hZ _).ne'

/-- A bound of the mean over samples through one sample. -/
private lemma samples_one (μ : Measure S) [IsProbabilityMeasure μ] {h : S → ℝ}
    (hh : Integrable (fun s => Real.exp (h s)) μ) {n : ℕ} {G : (Fin (n + 1) → S) → ℝ} {κ : S → ℝ}
    (hκ : Integrable κ μ) (hG : ∀ s, |G s| * Real.exp (h (s 0)) ≤ κ (s 0)) :
    |samples (boost μ h : Measure S) (n + 1) G| ≤ (∫ s, κ s ∂μ) / ∫ s, Real.exp (h s) ∂μ := by
  have hZ := integral_exp_pos hh
  let K : Fin (n + 1) → S → ℝ := Fin.cons κ fun _ s => Real.exp (h s)
  have hK : Integrable (fun s : Fin (n + 1) → S => ∏ b, K b (s b))
      (Measure.pi fun _ : Fin (n + 1) => μ) := by
    refine Integrable.fintype_prod fun b => ?_
    refine Fin.cases ?_ (fun i => ?_) b
    · exact hκ
    · exact hh
  have h1 : |∫ s, G s * ∏ b, Real.exp (h (s b)) ∂Measure.pi fun _ : Fin (n + 1) => μ| ≤
      ∫ s, ∏ b, K b (s b) ∂Measure.pi fun _ : Fin (n + 1) => μ := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hK (Eventually.of_forall fun s => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun b _ =>
      (Real.exp_pos _).le), Fin.prod_univ_succ, Fin.prod_univ_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hG s) (Finset.prod_nonneg fun b _ => (Real.exp_pos _).le)
  rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun b => K b), Fin.prod_univ_succ] at h1
  have h2 : ∏ i : Fin n, ∫ s, K i.succ s ∂μ = (∫ s, Real.exp (h s) ∂μ) ^ n := by
    simp [K]
  rw [h2] at h1
  rw [samples_boost μ hh, abs_div, abs_of_pos (pow_pos hZ _), div_le_div_iff₀ (pow_pos hZ _) hZ,
    pow_succ, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h1 hZ.le

private lemma abs_le_exp (x : ℝ) : |x| ≤ Real.exp x + Real.exp (-x) := by
  rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · linarith [Real.add_one_le_exp x, Real.exp_pos (-x)]
  · linarith [Real.add_one_le_exp (-x), Real.exp_pos x]

private lemma exp_mean_le (hg : GaussField P g D) (hD : ∀ s t, |D s t| ≤ V) (s t : S) {a b c : ℝ}
    (ha : |a| ≤ c) (hb : |b| ≤ c) :
    ∫ ω, Real.exp (a * g ω s + b * g ω t) ∂P ≤ Real.exp (2 * c ^ 2 * V) := by
  rw [(exp_pair hg a b s t).2]
  refine Real.exp_le_exp.mpr ?_
  have hc : 0 ≤ c := (abs_nonneg a).trans ha
  have hV : 0 ≤ V := (abs_nonneg _).trans (hD s s)
  have h1 : a ^ 2 * D s s ≤ c ^ 2 * V := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha 2) (hD _ _) (abs_nonneg _) (sq_nonneg _)
  have h2 : b ^ 2 * D t t ≤ c ^ 2 * V := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hb 2) (hD _ _) (abs_nonneg _) (sq_nonneg _)
  have h3 : a * b * D s t ≤ c ^ 2 * V := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, sq]
    exact mul_le_mul (mul_le_mul ha hb (abs_nonneg _) hc) (hD _ _) (abs_nonneg _)
      (mul_nonneg hc hc)
  linarith

/-- The dominating function for the left side. -/
private def psi (D : S → S → ℝ) (y : ℝ) (g : Ω → S → ℝ) (s₀ : S) (z : Ω × S) : ℝ :=
  |g z.1 z.2 - y * D z.2 z.2| * Real.exp (wick D y (g z.1) z.2 - wick D y (g z.1) s₀) +
    |g z.1 s₀ - y * D s₀ s₀|

omit [Nonempty S] in
private lemma psi_int (μ : Measure S) [IsProbabilityMeasure μ] (hg : GaussField P g D)
    (hD : ∀ s t, |D s t| ≤ V) (y : ℝ) (s₀ : S) : Integrable (psi D y g s₀) (P.prod μ) := by
  have hV : 0 ≤ V := (abs_nonneg _).trans (hD s₀ s₀)
  have hm : Measurable (psi D y g s₀) := by
    refine measurable_from_prod_countable_left fun t => ?_
    have h1 := hg.meas t
    have h2 := hg.meas s₀
    simp only [psi, wick]
    fun_prop
  have hne : Nonempty S := ⟨s₀⟩
  let E : ℝ → ℝ → S → Ω → ℝ := fun a b t ω => Real.exp (a * g ω t + b * g ω s₀)
  have hEi : ∀ a b t, Integrable (E a b t) P := fun a b t => (exp_pair hg a b t s₀).1
  let c : ℝ := 1 + |y|
  let C : ℝ := Real.exp (2 * c ^ 2 * V)
  have hEb : ∀ a b t, |a| ≤ c → |b| ≤ c → ∫ ω, E a b t ω ∂P ≤ C := fun a b t ha hb =>
    exp_mean_le hg hD t s₀ ha hb
  have hyV : ∀ t, |y * D t t| ≤ |y| * V := fun t => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hD t t) (abs_nonneg y)
  let X : S → Ω → ℝ := fun t ω => Real.exp (y ^ 2 * V) *
      (E (1 + y) (-y) t ω + E (-1 + y) (-y) t ω + |y| * V * E y (-y) t ω) +
      (E 0 1 t ω + E 0 (-1) t ω + |y| * V)
  have hXi : ∀ t, Integrable (X t) P := fun t =>
    ((((hEi _ _ t).add (hEi _ _ t)).add ((hEi _ _ t).const_mul _)).const_mul _).add
      (((hEi _ _ t).add (hEi _ _ t)).add (integrable_const _))
  have hle : ∀ t ω, ‖psi D y g s₀ (ω, t)‖ ≤ X t ω := by
    intro t ω
    have hnn : 0 ≤ psi D y g s₀ (ω, t) := by
      unfold psi
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    simp only [psi, X, E]
    refine add_le_add ?_ ?_
    · have e1 : |g ω t - y * D t t| ≤ Real.exp (g ω t) + Real.exp (-g ω t) + |y| * V :=
        (abs_sub _ _).trans (add_le_add (abs_le_exp _) (hyV t))
      have e2 : Real.exp (wick D y (g ω) t - wick D y (g ω) s₀) ≤
          Real.exp (y ^ 2 * V) * Real.exp (y * g ω t + -y * g ω s₀) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        unfold wick
        have h1 := mul_le_mul_of_nonneg_left (abs_le.mp (hD t t)).1 (sq_nonneg y)
        have h2 := mul_le_mul_of_nonneg_left (abs_le.mp (hD s₀ s₀)).2 (sq_nonneg y)
        linarith
      refine (mul_le_mul e1 e2 (Real.exp_pos _).le (by positivity)).trans (le_of_eq ?_)
      have e3 : Real.exp ((1 + y) * g ω t + -y * g ω s₀) =
          Real.exp (g ω t) * Real.exp (y * g ω t + -y * g ω s₀) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have e4 : Real.exp ((-1 + y) * g ω t + -y * g ω s₀) =
          Real.exp (-g ω t) * Real.exp (y * g ω t + -y * g ω s₀) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [e3, e4]
      ring
    · have e1 : |g ω s₀ - y * D s₀ s₀| ≤ Real.exp (g ω s₀) + Real.exp (-g ω s₀) + |y| * V :=
        (abs_sub _ _).trans (add_le_add (abs_le_exp _) (hyV s₀))
      have e3 : (0 : ℝ) * g ω t + 1 * g ω s₀ = g ω s₀ := by ring
      have e4 : (0 : ℝ) * g ω t + -1 * g ω s₀ = -g ω s₀ := by ring
      rw [e3, e4]
      exact e1
  have hpi : ∀ t, Integrable (fun ω => psi D y g s₀ (ω, t)) P := fun t =>
    (hXi t).mono' (hm.comp measurable_prodMk_right).aestronglyMeasurable
      (Eventually.of_forall (hle t))
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  refine ⟨Eventually.of_forall hpi, ?_⟩
  have hy0 := abs_nonneg y
  have hc0 : 0 ≤ c := by positivity
  have c1 : |1 + y| ≤ c := (abs_add_le _ _).trans (by simp [c])
  have c2 : |-y| ≤ c := by rw [abs_neg]; simp [c]
  have c3 : |-1 + y| ≤ c := (abs_add_le _ _).trans (by simp [c])
  have c4 : |y| ≤ c := by simp [c]
  have c5 : |(0 : ℝ)| ≤ c := by simpa using hc0
  have c6 : |(1 : ℝ)| ≤ c := by simp [c]
  have c7 : |(-1 : ℝ)| ≤ c := by simp [c]
  refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable
    (Real.exp (y ^ 2 * V) * (C + C + |y| * V * C) + (C + C + |y| * V))
    (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun ω => norm_nonneg _)]
  refine (integral_mono (hpi t).norm (hXi t) (hle t)).trans ?_
  have hXe : ∫ ω, X t ω ∂P = Real.exp (y ^ 2 * V) *
      (∫ ω, E (1 + y) (-y) t ω ∂P + ∫ ω, E (-1 + y) (-y) t ω ∂P +
        |y| * V * ∫ ω, E y (-y) t ω ∂P) +
      (∫ ω, E 0 1 t ω ∂P + ∫ ω, E 0 (-1) t ω ∂P + |y| * V) := by
    simp only [X]
    rw [integral_add (by exact (((hEi _ _ t).add (hEi _ _ t)).add
        ((hEi _ _ t).const_mul _)).const_mul _)
      (by exact ((hEi _ _ t).add (hEi _ _ t)).add (integrable_const _)),
      integral_const_mul, integral_add (by exact (hEi _ _ t).add (hEi _ _ t))
        (by exact (hEi _ _ t).const_mul _), integral_add (hEi _ _ t) (hEi _ _ t),
      integral_const_mul, integral_add (by exact (hEi _ _ t).add (hEi _ _ t)) (integrable_const _),
      integral_add (hEi _ _ t) (hEi _ _ t)]
    simp
  rw [hXe]
  have hyV0 : 0 ≤ |y| * V := mul_nonneg hy0 hV
  have hq := mul_le_mul_of_nonneg_left (hEb y (-y) t c4 c2) hyV0
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hEb _ _ t c1 c2)
    (hEb _ _ t c3 c2)) hq) (Real.exp_pos _).le)
    (add_le_add (add_le_add (hEb _ _ t c5 c6) (hEb _ _ t c5 c7)) le_rfl)

private lemma samples_meas (μ : Measure S) [IsProbabilityMeasure μ] {h : Ω → S → ℝ}
    (hm : ∀ s, Measurable fun ω => h ω s)
    (hh : ∀ ω, Integrable (fun s => Real.exp (h ω s)) μ) {n : ℕ} {G : Ω → (Fin n → S) → ℝ}
    (hG : ∀ s, Measurable fun ω => G ω s) :
    Measurable fun ω => samples (boost μ (h ω) : Measure S) n (G ω) := by
  simp only [samples_boost μ (hh _)]
  have h1 : Measurable fun z : Ω × (Fin n → S) => G z.1 z.2 * ∏ b, Real.exp (h z.1 (z.2 b)) :=
    measurable_from_prod_countable_left fun s =>
      (hG s).mul (Finset.measurable_prod _ fun b _ => (hm (s b)).exp)
  have h2 : Measurable fun z : Ω × S => Real.exp (h z.1 z.2) :=
    measurable_from_prod_countable_left fun s => (hm s).exp
  exact (h1.stronglyMeasurable.integral_prod_right'
    (ν := Measure.pi fun _ : Fin n => μ)).measurable.div
    ((h2.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable.pow_const n)

theorem ibp_countable (μ : Measure S) [IsProbabilityMeasure μ] (hg : GaussField P g D)
    (hD : ∀ s t, |D s t| ≤ V) (y : ℝ) (l : ℕ) {f : (Fin (l + 1) → S) → ℝ} (hf : ∀ s, |f s| ≤ 1) :
    ∫ ω, samples (boost μ (wick D y (g ω)) : Measure S) (l + 1)
        (fun s => f s * (g ω (s 0) - y * D (s 0) (s 0))) ∂P =
      y * ∫ ω, samples (boost μ (wick D y (g ω)) : Measure S) (l + 2)
        (fun s => f (fun b => s b.castSucc) *
          (∑ b : Fin l, D (s 0) (s b.succ.castSucc) -
            (l + 1) * D (s 0) (s (Fin.last (l + 1))))) ∂P := by
  classical
  -- a point of positive mass and the maps into finite sets
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : S, 0 < μ.real {s₀} := by
    by_contra hcon
    push Not at hcon
    have h0 : ∀ s, μ {s} = 0 := fun s => by
      have h1 : μ.real {s} = 0 := le_antisymm (hcon s) measureReal_nonneg
      exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h1
    have h1 : μ (⋃ s : S, {s}) = 0 := measure_iUnion_null h0
    rw [Set.iUnion_of_singleton, measure_univ] at h1
    exact one_ne_zero h1
  obtain ⟨e, he⟩ := Countable.exists_injective_nat S
  let q : ℕ → S → S := fun M s => if e s ≤ M then s else s₀
  have hq : ∀ s, ∀ᶠ M in atTop, q M s = s := fun s => by
    filter_upwards [eventually_ge_atTop (e s)] with M hM
    simp only [q, ite_eq_left hM]
  have hq0 : ∀ M s, q M s = s ∨ q M s = s₀ := fun M s => by
    simp only [q]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hqs : ∀ M, q M s₀ = s₀ := fun M => by rcases hq0 M s₀ with h | h <;> exact h
  have hqf : ∀ M, (Set.range (q M)).Finite := fun M => by
    have h1 : (e ⁻¹' Set.Iic M).Finite := (Set.finite_Iic M).preimage he.injOn
    refine (h1.union (Set.finite_singleton s₀)).subset ?_
    rintro _ ⟨s, rfl⟩
    simp only [q]
    split_ifs with h
    · exact Or.inl h
    · exact Or.inr rfl
  have hV : 0 ≤ V := (abs_nonneg _).trans (hD s₀ s₀)
  set h : Ω → S → ℝ := fun ω => wick D y (g ω) with hhdef
  have hhm : ∀ s, Measurable fun ω => h ω s := fun s => by
    have := hg.meas s
    simp only [hhdef, wick]
    fun_prop
  have hhi : ∀ M ω, Integrable (fun s => Real.exp (h ω (q M s))) μ := fun M ω => by
    have hF : Fintype (Set.range (q M)) := (hqf M).fintype
    exact finite_int μ (Set.rangeFactorization (q M)) fun t => Real.exp (h ω t)
  let U : Ω → S → ℝ := fun ω t => g ω t - y * D t t
  let HL : Ω → (Fin (l + 1) → S) → ℝ := fun ω s => f s * U ω (s 0)
  let GR : (Fin (l + 1 + 1) → S) → ℝ := fun s => f (fun b => s b.castSucc) *
          (∑ b : Fin l, D (s 0) (s b.succ.castSucc) -
            (l + 1) * D (s 0) (s (Fin.last (l + 1))))
  set C : ℝ := l * V + (l + 1) * V with hC
  have hC0 : 0 ≤ C := by positivity
  have hGR : ∀ s, |GR s| ≤ C := by
    intro s
    simp only [GR, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hf _)).trans ((abs_sub _ _).trans
      (add_le_add ?_ ?_))
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun b _ => hD _ _).trans ?_)
      simp
    · rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hD _ _) (by positivity)
  have hHL : ∀ ω s, |HL ω s| ≤ |U ω (s 0)| := fun ω s => by
    simp only [HL, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hf _)
  have hae := mix_integrable μ hg hD y 1
  -- the right side converges
  have hR : Tendsto (fun M => ∫ ω, samples (boost μ (fun s => h ω (q M s)) : Measure S) (l + 1 + 1)
      (fun s => GR fun b => q M (s b)) ∂P) atTop
      (𝓝 (∫ ω, samples (boost μ (h ω) : Measure S) (l + 1 + 1) GR ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun M => (samples_meas μ (h := fun ω s => h ω (q M s)) (fun s => hhm _) (hhi M)
        (G := fun _ s => GR fun b => q M (s b)) fun s => measurable_const).aestronglyMeasurable)
        (integrable_const _)
      (fun M => Eventually.of_forall fun ω => ?_) ?_
    · unfold samples
      refine (norm_integral_le_of_norm_le_const (C := C)
        (Eventually.of_forall fun s => by
          rw [Real.norm_eq_abs]
          exact hGR fun b => q M (s b))).trans ?_
      simp
    · filter_upwards [hae] with ω hω
      refine samples_lim μ hω.1 hq hq0 hqf (κ := fun s => C * Real.exp (h ω s))
        (hω.1.const_mul _) (fun s => by positivity) fun s => ?_
      exact mul_le_mul_of_nonneg_right (hGR s) (Real.exp_pos _).le
  -- the left side converges
  have hL : Tendsto (fun M => ∫ ω, samples (boost μ (fun s => h ω (q M s)) : Measure S) (l + 1)
      (fun s => HL ω fun b => q M (s b)) ∂P) atTop
      (𝓝 (∫ ω, samples (boost μ (h ω) : Measure S) (l + 1) (HL ω) ∂P)) := by
    have hψ := (psi_int μ hg hD y s₀)
    refine tendsto_integral_of_dominated_convergence
      (fun ω => (μ.real {s₀})⁻¹ * ∫ t, psi D y g s₀ (ω, t) ∂μ)
      (fun M => (samples_meas μ (h := fun ω s => h ω (q M s)) (fun s => hhm _) (hhi M)
        (G := fun ω s => HL ω fun b => q M (s b)) fun s => ?_).aestronglyMeasurable) (hψ.integral_prod_left.const_mul _) (fun M => ?_) ?_
    · have := hg.meas (q M (s 0))
      simp only [HL, U]
      fun_prop
    · filter_upwards [hψ.prod_right_ae] with ω hω
      have hκM : Integrable (fun s => |U ω (q M s)| * Real.exp (h ω (q M s))) μ := by
        have hF : Fintype (Set.range (q M)) := (hqf M).fintype
        exact finite_int μ (Set.rangeFactorization (q M)) fun t => |U ω t| * Real.exp (h ω t)
      have h1 := samples_one μ (hhi M ω) (n := l) (G := fun s => HL ω fun b => q M (s b)) hκM
        fun s => mul_le_mul_of_nonneg_right (hHL ω _) (Real.exp_pos _).le
      have h2 : μ.real {s₀} * Real.exp (h ω s₀) ≤ ∫ s, Real.exp (h ω (q M s)) ∂μ := by
        have h3 := setIntegral_le_integral (s := {s₀}) (hhi M ω)
          (Eventually.of_forall fun s => (Real.exp_pos _).le)
        rwa [integral_singleton, hqs, smul_eq_mul] at h3
      have h4 : ∫ s, |U ω (q M s)| * Real.exp (h ω (q M s)) ∂μ ≤
          Real.exp (h ω s₀) * ∫ t, psi D y g s₀ (ω, t) ∂μ := by
        rw [← integral_const_mul]
        refine integral_mono hκM (hω.const_mul _) fun s => ?_
        have h5 : Real.exp (h ω s₀) * psi D y g s₀ (ω, s) =
            |U ω s| * Real.exp (h ω s) + |U ω s₀| * Real.exp (h ω s₀) := by
          simp only [psi, U]
          change Real.exp (h ω s₀) * (|g ω s - y * D s s| * Real.exp (h ω s - h ω s₀) +
            |g ω s₀ - y * D s₀ s₀|) = _
          rw [Real.exp_sub]
          field_simp
        simp only [h5]
        have p1 : 0 ≤ |U ω s| * Real.exp (h ω s) := by positivity
        have p2 : 0 ≤ |U ω s₀| * Real.exp (h ω s₀) := by positivity
        rcases hq0 M s with e | e <;> rw [e] <;> linarith
      have hpos : 0 < μ.real {s₀} * Real.exp (h ω s₀) := mul_pos hs₀ (Real.exp_pos _)
      rw [Real.norm_eq_abs]
      have h6 : 0 ≤ ∫ t, psi D y g s₀ (ω, t) ∂μ := integral_nonneg fun t => by
        simp only [psi]
        positivity
      refine h1.trans ((div_le_div₀ (mul_nonneg (Real.exp_pos _).le h6) h4 hpos h2).trans
        (le_of_eq ?_))
      field_simp
    · filter_upwards [hae] with ω hω
      refine samples_lim μ hω.1 hq hq0 hqf (κ := fun s => |U ω s| * Real.exp (h ω s))
        ?_ (fun s => by positivity) fun s => mul_le_mul_of_nonneg_right (hHL ω s) (Real.exp_pos _).le
      refine (hω.2.1.add (hω.1.const_mul (|y| * V))).mono'
        (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall fun s => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      change |U ω s| * Real.exp (h ω s) ≤ Real.exp (1 * |g ω s|) * Real.exp (h ω s) +
        |y| * V * Real.exp (h ω s)
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add ?_ ?_)) (Real.exp_pos _).le
      · rw [one_mul]
        linarith [Real.add_one_le_exp |g ω s|]
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hD s s) (abs_nonneg y)
  refine tendsto_nhds_unique hL ((hR.const_mul y).congr fun M => ?_)
  exact (finite_ident μ hg y l f (hqf M)).symm

end SpinGlass.Aff
