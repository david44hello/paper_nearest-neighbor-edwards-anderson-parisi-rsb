-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.SphIbp
public import SpinGlass.Proofs.SphSample

/-! Moments of the field at a sample, and integration by parts for the sampled law. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace SpinGlass.Sph

variable {β Q : ℝ} {p : ℝ → Measure (ℝ × ℝ)} {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁]
  [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁]
  [IsProbabilityMeasure P₂] {G : Ω₁ → ProbabilityMeasure Hil} {Y : Ω₂ → Hil → ℝ}
  {G' : Ω₁ × Ω₂ → ProbabilityMeasure Hil}


theorem model_field (M : SphereModel β Q p P₁ P₂ G Y G') : IsField β P₂ Y := ⟨M.measY, M.gauss⟩

open Ibp

/-! ### The density of the samples -/

private lemma pi_withDensity {E : Type} [MeasurableSpace E] {m : ℕ} (ν : Measure E)
    [IsProbabilityMeasure ν] {d : E → ℝ≥0∞} (hd : Measurable d)
    [IsProbabilityMeasure (ν.withDensity d)] :
    Measure.pi (fun _ : Fin m => ν.withDensity d) =
      (Measure.pi fun _ : Fin m => ν).withDensity fun v => ∏ k, d (v k) := by
  refine Measure.pi_eq fun s hs => ?_
  have hind : iIndepFun (fun (k : Fin m) (v : Fin m → E) => (s k).indicator d (v k))
      (Measure.pi fun _ : Fin m => ν) :=
    iIndepFun_pi (μ := fun _ : Fin m => ν) (X := fun k => (s k).indicator d)
      fun k => (hd.indicator (hs k)).aemeasurable
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have e (v : Fin m → E) : (Set.univ.pi s).indicator (fun v => ∏ k, d (v k)) v =
      ∏ k, (s k).indicator d (v k) := by
    by_cases h : v ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem h]
      exact Finset.prod_congr rfl fun k _ => (Set.indicator_of_mem (h k (Set.mem_univ k)) _).symm
    · rw [Set.indicator_of_notMem h]
      simp only [Set.mem_univ_pi, not_forall] at h
      obtain ⟨k, hk⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ k) (Set.indicator_of_notMem hk _)).symm
  simp only [e]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind fun k =>
    (hd.indicator (hs k)).comp (measurable_pi_apply k)]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [withDensity_apply _ (hs k), ← lintegral_indicator (hs k)]
  exact (measurePreserving_eval (fun _ : Fin m => ν) k).lintegral_comp (hd.indicator (hs k))

private lemma boost_nonneg (G : Measure Hil) (y : Hil → ℝ) {m : ℕ} (v : Fin m → Hil) :
    0 ≤ boostDensity G y v :=
  div_nonneg (Finset.prod_nonneg fun _ _ => (Real.cosh_pos _).le)
    (pow_nonneg (integral_nonneg fun _ => (Real.cosh_pos _).le) _)

private lemma boost_le (G : Measure Hil) [IsProbabilityMeasure G] (y : Hil → ℝ) {m : ℕ}
    (v : Fin m → Hil) : boostDensity G y v ≤ Real.exp (∑ k, |y (v k)|) := by
  refine le_trans ?_ (prod_cosh_le _)
  have h0 : 0 ≤ ∏ k, Real.cosh (y (v k)) := Finset.prod_nonneg fun k _ => (Real.cosh_pos _).le
  by_cases h : Integrable (fun w => Real.cosh (y w)) G
  · exact div_le_self h0 (one_le_pow₀ (one_le_norm h))
  · rw [boostDensity, integral_undef h]
    rcases m with _ | m
    · simp
    · rw [zero_pow (Nat.succ_ne_zero m), div_zero]; exact h0

private lemma boost_meas (G : Measure Hil) {y : Hil → ℝ} (hy : Measurable y) (m : ℕ) :
    Measurable fun v : Fin m → Hil => boostDensity G y v :=
  (Finset.measurable_prod _ fun k _ =>
    Real.measurable_cosh.comp (hy.comp (measurable_pi_apply k))).div_const _

private lemma boost_joint (G : Measure Hil) [IsProbabilityMeasure G]
    (hY : Measurable (Function.uncurry Y)) (m : ℕ) :
    Measurable fun z : Ω₂ × (Fin m → Hil) => boostDensity G (Y z.1) z.2 := by
  have h1 : Measurable fun ω => ∫ w, Real.cosh (Y ω w) ∂G :=
    ((Real.measurable_cosh.comp hY).stronglyMeasurable.integral_prod_right').measurable
  refine (Finset.measurable_prod _ fun k _ => ?_).div ((h1.comp measurable_fst).pow_const _)
  exact Real.measurable_cosh.comp
    (hY.comp (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)))

/-- The law of finitely many samples of the reweighted measure. -/
private lemma pi_boost {ν ν' : Measure Hil} [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    {y : Hil → ℝ} (hy : Measurable y)
    (h : ν' = ν.withDensity fun v => ENNReal.ofReal (Real.cosh (y v) / ∫ w, Real.cosh (y w) ∂ν))
    (m : ℕ) (φ : (Fin m → Hil) → ℝ) :
    ∫ v, φ v ∂Measure.pi (fun _ : Fin m => ν') =
      ∫ v, boostDensity ν y v * φ v ∂Measure.pi fun _ : Fin m => ν := by
  have hd : Measurable fun v => ENNReal.ofReal (Real.cosh (y v) / ∫ w, Real.cosh (y w) ∂ν) :=
    ((Real.measurable_cosh.comp hy).div_const _).ennreal_ofReal
  have hZ : 0 ≤ ∫ w, Real.cosh (y w) ∂ν := integral_nonneg fun w => (Real.cosh_pos _).le
  have e (v : Fin m → Hil) : ∏ k, ENNReal.ofReal (Real.cosh (y (v k)) /
      ∫ w, Real.cosh (y w) ∂ν) = ENNReal.ofReal (boostDensity ν y v) := by
    rw [← ENNReal.ofReal_prod_of_nonneg fun k _ => div_nonneg (Real.cosh_pos _).le hZ,
      Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, boostDensity]
  have hprob : IsProbabilityMeasure (ν.withDensity fun v =>
      ENNReal.ofReal (Real.cosh (y v) / ∫ w, Real.cosh (y w) ∂ν)) := h ▸ inferInstance
  subst h
  rw [pi_withDensity ν hd]
  simp only [e]
  rw [integral_withDensity_eq_integral_toReal_smul (boost_meas ν hy m).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [ENNReal.toReal_ofReal (boost_nonneg ν y v), smul_eq_mul]

/-! ### One sample -/

private lemma one_sample (hp : Measurable G') (i : ℕ) {Φ : (Ω₁ × Ω₂) × Hil → ℝ≥0∞}
    (hΦ : Measurable Φ) : ∫⁻ z, Φ (z.1, z.2 i) ∂sampled (P₁.prod P₂) G' =
      ∫⁻ x, ∫⁻ w, Φ (x, w) ∂(G' x : Measure Hil) ∂P₁.prod P₂ := by
  have hm : Measurable (Function.uncurry fun (x : Ω₁ × Ω₂) (v : Fin (i + 1) → Hil) =>
      Φ (x, v (Fin.last i))) :=
    hΦ.comp (measurable_fst.prodMk ((measurable_pi_apply _).comp measurable_snd))
  have h := lintegral_sampled (P := P₁.prod P₂) hp (i + 1) hm
  refine Eq.trans ?_ (h.trans ?_)
  · simp
  · refine lintegral_congr fun x => ?_
    exact (measurePreserving_eval (fun _ : Fin (i + 1) => (G' x : Measure Hil))
      (Fin.last i)).lintegral_comp (hΦ.comp measurable_prodMk_left)

/-- The samples lie on the sphere. -/
private lemma sample_sphere (M : SphereModel β Q p P₁ P₂ G Y G') :
    ∀ᵐ z ∂sampled (P₁.prod P₂) G', ∀ k, ‖z.2 k‖ ^ 2 = Q := by
  rw [ae_all_iff]
  intro k
  have hs : MeasurableSet {z : (Ω₁ × Ω₂) × Hil | ¬ ‖z.2‖ ^ 2 = Q} :=
    (((measurable_norm.comp measurable_snd).pow_const 2) (measurableSet_singleton Q)).compl
  have hs' : MeasurableSet {z : (Ω₁ × Ω₂) × (ℕ → Hil) | ¬ ‖z.2 k‖ ^ 2 = Q} :=
    ((((measurable_norm.comp ((measurable_pi_apply k).comp measurable_snd)).pow_const 2))
      (measurableSet_singleton Q)).compl
  have h := one_sample (P₁ := P₁) (P₂ := P₂) M.measG' k
    (Φ := Set.indicator {z | ¬ ‖z.2‖ ^ 2 = Q} 1) (measurable_one.indicator hs)
  rw [ae_iff, ← lintegral_indicator_one hs']
  refine Eq.trans (lintegral_congr fun z => ?_) (h.trans ?_)
  · by_cases hz : ‖z.2 k‖ ^ 2 = Q <;> simp [Set.indicator, hz]
  · refine lintegral_eq_zero_of_ae_eq_zero ?_
    have hsph : ∀ᵐ x ∂P₁.prod P₂, ∀ᵐ v ∂(G x.1 : Measure Hil), ‖v‖ ^ 2 = Q :=
      Measure.quasiMeasurePreserving_fst.ae M.sphere
    filter_upwards [hsph, M.cavity] with x h1 h2
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    rw [h2]
    refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    filter_upwards [h1] with v hv
    simp [Set.indicator, hv]

theorem exp_integrable (hQ : 0 < Q) (M : SphereModel β Q p P₁ P₂ G Y G') (c : ℝ) (i : ℕ) :
    Integrable (fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => Real.exp (c * |Y z.1.2 (z.2 i)|))
      (sampled (P₁.prod P₂) G') := by
  have hY := model_field M
  have mY : Measurable fun z : (Ω₁ × Ω₂) × Hil => Y z.1.2 z.2 :=
    M.measY.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have mE (K : ℝ) : Measurable fun z : (Ω₁ × Ω₂) × Hil => Real.exp (K * |Y z.1.2 z.2|) :=
    Real.measurable_exp.comp ((continuous_abs.measurable.comp mY).const_mul K)
  have mE2 (K : ℝ) : Measurable fun z : Ω₂ × Hil => Real.exp (K * |Y z.1 z.2|) :=
    Real.measurable_exp.comp ((continuous_abs.measurable.comp M.measY).const_mul K)
  have hm : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => Real.exp (c * |Y z.1.2 (z.2 i)|) :=
    (mE c).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => (Real.exp_pos _).le),
    one_sample (P₁ := P₁) (P₂ := P₂) M.measG' i
      (Φ := fun z => ENNReal.ofReal (Real.exp (c * |Y z.1.2 z.2|))) (mE c).ennreal_ofReal]
  let K : ℝ := |c| + 1
  have h1 : ∫⁻ x, ∫⁻ w, ENNReal.ofReal (Real.exp (c * |Y x.2 w|)) ∂(G' x : Measure Hil) ∂P₁.prod P₂ ≤
      ∫⁻ x, ∫⁻ w, ENNReal.ofReal (Real.exp (K * |Y x.2 w|)) ∂(G x.1 : Measure Hil) ∂P₁.prod P₂ := by
    refine lintegral_mono_ae ?_
    filter_upwards [M.cavity] with x hx
    have my : Measurable (Y x.2) := field_right hY x.2
    have hd : Measurable fun v => ENNReal.ofReal (Real.cosh (Y x.2 v) /
        ∫ w, Real.cosh (Y x.2 w) ∂(G x.1 : Measure Hil)) :=
      ((Real.measurable_cosh.comp my).div_const _).ennreal_ofReal
    have hc : Measurable fun w => ENNReal.ofReal (Real.exp (c * |Y x.2 w|)) :=
      ((mE2 c).comp measurable_prodMk_left).ennreal_ofReal
    rw [hx, lintegral_withDensity_eq_lintegral_mul _ hd hc]
    refine lintegral_mono fun w => ?_
    have hb := boost_le (G x.1 : Measure Hil) (Y x.2) (m := 1) fun _ => w
    simp only [boostDensity, Finset.univ_unique, Finset.prod_singleton, pow_one,
      Finset.sum_singleton] at hb
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (div_nonneg (Real.cosh_pos _).le
      (integral_nonneg fun w => (Real.cosh_pos _).le))]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ Real.exp |Y x.2 w| * Real.exp (c * |Y x.2 w|) :=
          mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
      _ ≤ Real.exp (K * |Y x.2 w|) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have := mul_le_mul_of_nonneg_right (le_abs_self c) (abs_nonneg (Y x.2 w))
          simp only [K]
          linarith
  refine h1.trans_lt ((lintegral_prod_le _).trans_lt ?_)
  have h2 : ∀ᵐ ω₁ ∂P₁, ∫⁻ ω₂, ∫⁻ w, ENNReal.ofReal (Real.exp (K * |Y ω₂ w|))
      ∂(G ω₁ : Measure Hil) ∂P₂ ≤ ENNReal.ofReal (2 * Real.exp (K ^ 2 * β ^ 2 * Q / 2)) := by
    filter_upwards [M.sphere] with ω₁ hs
    rw [lintegral_lintegral_swap (mE2 K).ennreal_ofReal.aemeasurable]
    calc ∫⁻ w, ∫⁻ ω₂, ENNReal.ofReal (Real.exp (K * |Y ω₂ w|)) ∂P₂ ∂(G ω₁ : Measure Hil)
        ≤ ∫⁻ _, ENNReal.ofReal (2 * Real.exp (K ^ 2 * β ^ 2 * Q / 2)) ∂(G ω₁ : Measure Hil) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hs] with w hw
          obtain ⟨f1, f2⟩ := field_exp hY K w
          rw [← ofReal_integral_eq_lintegral_ofReal f1
            (Eventually.of_forall fun _ => (Real.exp_pos _).le), ← hw]
          exact ENNReal.ofReal_le_ofReal f2
      _ = _ := by simp
  refine (lintegral_mono_ae h2).trans_lt ?_
  rw [lintegral_const, measure_univ, mul_one]
  exact ENNReal.ofReal_lt_top

/-! ### The integrand -/

/-- The vectors, continued by zero. -/
private def ext {n : ℕ} (v : Fin n → Hil) (k : ℕ) : Hil := if h : k < n then v ⟨k, h⟩ else 0

private lemma ext_meas (n : ℕ) : Measurable (ext (n := n)) := by
  refine Measurable.of_eval fun k => ?_
  unfold ext
  split_ifs with h
  · exact measurable_pi_apply _
  · exact measurable_const

/-- The three terms of the identity for the first `n` of `n+1` points. -/
private def body (β : ℝ) {n : ℕ} (F : (Fin n → Hil) → ℝ) (f : ℝ → ℝ) (i j : Fin n) (y : Hil → ℝ)
    (v : Fin (n + 1) → Hil) : ℝ :=
  F (fun k => v k.castSucc) * (y (v i.castSucc) * f (y (v j.castSucc)) -
    β ^ 2 * (inner ℝ (v i.castSucc) (v j.castSucc) * deriv f (y (v j.castSucc)) +
      f (y (v j.castSucc)) * ∑ l : Fin n, inner ℝ (v i.castSucc) (v l.castSucc) *
        Real.tanh (y (v l.castSucc))) +
    β ^ 2 * n * (f (y (v j.castSucc)) *
      (inner ℝ (v i.castSucc) (v (Fin.last n)) * Real.tanh (y (v (Fin.last n))))))

private lemma body_meas {X : Type} [MeasurableSpace X] {n : ℕ} {F : (Fin n → Hil) → ℝ}
    (hF : Measurable F) {f : ℝ → ℝ} (hf : Test f) (i j : Fin n) {y : X → Hil → ℝ}
    (hy : Measurable (Function.uncurry y)) :
    Measurable fun z : X × (Fin (n + 1) → Hil) => body β F f i j (y z.1) z.2 := by
  have mv (k : Fin (n + 1)) : Measurable fun z : X × (Fin (n + 1) → Hil) => z.2 k :=
    (measurable_pi_apply k).comp measurable_snd
  have my (k : Fin (n + 1)) : Measurable fun z : X × (Fin (n + 1) → Hil) => y z.1 (z.2 k) :=
    hy.comp (measurable_fst.prodMk (mv k))
  have mF : Measurable fun z : X × (Fin (n + 1) → Hil) => F fun k => z.2 k.castSucc :=
    hF.comp (Measurable.of_eval fun k => mv _)
  have mf := hf.1.continuous.measurable
  have mf' := (hf.1.continuous_deriv le_rfl).measurable
  have mt := measurable_tanh
  have mi (a b : Fin (n + 1)) : Measurable fun z : X × (Fin (n + 1) → Hil) =>
      (inner ℝ (z.2 a) (z.2 b) : ℝ) := (mv a).inner (mv b)
  refine mF.mul (((((my _).mul (mf.comp (my _)))).sub (((((mi _ _).mul (mf'.comp (my _)))).add
    ((mf.comp (my _)).mul (Finset.measurable_fun_sum _ fun l _ =>
      (mi _ _).mul (mt.comp (my _))))).const_mul _)).add
    (((mf.comp (my _)).mul ((mi _ _).mul (mt.comp (my _)))).const_mul _))

private lemma body_le {n : ℕ} {F : (Fin n → Hil) → ℝ} {BF : ℝ} (hF : ∀ v, |F v| ≤ BF) {f : ℝ → ℝ}
    {D : ℝ} (hD0 : 0 ≤ D) (hD : ∀ x, |f x| ≤ D * Real.exp (D * |x|) ∧
      |deriv f x| ≤ D * Real.exp (D * |x|)) (i j : Fin n) (y : Hil → ℝ) {v : Fin (n + 1) → Hil}
    (hv : ∀ k, ‖v k‖ ^ 2 = Q) :
    |body β F f i j y v| ≤ BF * (D + β ^ 2 * (Q * D + D * (n * Q)) + β ^ 2 * n * (D * Q)) *
      Real.exp ((D + 1) * ∑ k, |y (v k)|) := by
  have hQ : 0 ≤ Q := (sq_nonneg _).trans_eq (hv 0)
  have hB : 0 ≤ BF := (abs_nonneg _).trans (hF fun _ => 0)
  have hS : 0 ≤ ∑ k, |y (v k)| := Finset.sum_nonneg fun k _ => abs_nonneg _
  have hE : Real.exp (D * ∑ k, |y (v k)|) ≤ Real.exp ((D + 1) * ∑ k, |y (v k)|) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h1 := first_le hD0 (fun x => (hD x).1) (fun k => y (v k)) i.castSucc j.castSucc
  have h2 := second_le hQ hD0 (fun x => (hD x).1) (fun x => (hD x).2) (fun k => y (v k)) j.castSucc
    (inner_bound (hv i.castSucc) (hv j.castSucc)) (t := fun l : Fin n => y (v l.castSucc))
    fun l => inner_bound (hv i.castSucc) (hv l.castSucc)
  have h3 : |f (y (v j.castSucc)) * (inner ℝ (v i.castSucc) (v (Fin.last n)) *
      Real.tanh (y (v (Fin.last n))))| ≤ D * Q * Real.exp (D * ∑ k, |y (v k)|) := by
    rw [abs_mul, abs_mul]
    calc _ ≤ D * Real.exp (D * ∑ k, |y (v k)|) * Q :=
          mul_le_mul (test_le hD0 (fun x => (hD x).1) (fun k => y (v k)) j.castSucc)
            ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_tanh_lt_one _).le).trans
              (inner_bound (hv _) (hv _))) (by positivity) (by positivity)
      _ = _ := by ring
  rw [body, abs_mul, mul_assoc BF]
  refine mul_le_mul (hF _) ?_ (abs_nonneg _) hB
  refine (abs_add_le _ _).trans ?_
  rw [add_mul]
  refine add_le_add ((abs_sub _ _).trans ?_) ?_
  · rw [add_mul]
    refine add_le_add h1 ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg β), mul_assoc]
    exact mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left hE (by positivity)))
      (sq_nonneg β)
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ β ^ 2 * (n : ℝ)), mul_assoc (β ^ 2 * (n : ℝ))]
    exact mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left hE (by positivity)))
      (by positivity)

/-! ### The identity for a fixed measure -/

/-- The points `v, w` in one sequence. -/
private lemma snoc_preserving (ν : Measure Hil) [IsProbabilityMeasure ν] (n : ℕ) :
    MeasurePreserving (fun z : (Ω₂ × (Fin n → Hil)) × Hil =>
        (z.1.1, (Fin.snoc z.1.2 z.2 : Fin (n + 1) → Hil)))
      ((P₂.prod (Measure.pi fun _ : Fin n => ν)).prod ν)
      (P₂.prod (Measure.pi fun _ : Fin (n + 1) => ν)) := by
  have h1 : MeasurePreserving (fun z : (Fin n → Hil) × Hil => (Fin.snoc z.1 z.2 : Fin (n + 1) → Hil))
      ((Measure.pi fun _ : Fin n => ν).prod ν) (Measure.pi fun _ : Fin (n + 1) => ν) := by
    have h := ((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) (Fin.last n)).symm _).comp
      (Measure.measurePreserving_swap (μ := Measure.pi fun _ : Fin n => ν) (ν := ν))
    refine cast (congrArg (fun q => MeasurePreserving q _ _) ?_) h
    funext z
    simp only [Function.comp_apply, Prod.swap, MeasurableEquiv.piFinSuccAbove_symm_apply]
    exact Fin.insertNth_last' z.2 z.1
  exact ((MeasurePreserving.id P₂).prod h1).comp (measurePreserving_prodAssoc _ _ _)

/-- The integrand with the density. -/
private def dens (β : ℝ) (ν : Measure Hil) (Y : Ω₂ → Hil → ℝ) {n : ℕ} (F : (Fin n → Hil) → ℝ)
    (f : ℝ → ℝ) (i j : Fin n) (z : Ω₂ × (Fin (n + 1) → Hil)) : ℝ :=
  boostDensity ν (Y z.1) z.2 * body β F f i j (Y z.1) z.2

private lemma pi_sphere {ν : Measure Hil} [IsProbabilityMeasure ν] (hν : ∀ᵐ w ∂ν, ‖w‖ ^ 2 = Q)
    (m : ℕ) : ∀ᵐ v ∂(Measure.pi fun _ : Fin m => ν), ∀ k, ‖v k‖ ^ 2 = Q :=
  ae_all_iff.mpr fun k =>
    (measurePreserving_eval (fun _ : Fin m => ν) k).quasiMeasurePreserving.ae hν

private lemma env_product (hY : IsField β P₂ Y) (ν : Measure Hil) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ w ∂ν, ‖w‖ ^ 2 = Q) (n : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    Integrable (fun z : Ω₂ × (Fin (n + 1) → Hil) => Real.exp (K * ∑ k, |Y z.1 (z.2 k)|))
      (P₂.prod (Measure.pi fun _ : Fin (n + 1) => ν)) := by
  have hEm : Measurable fun z : Ω₂ × (Fin (n + 1) → Hil) =>
      Real.exp (K * ∑ k, |Y z.1 (z.2 k)|) :=
    Real.measurable_exp.comp ((Finset.measurable_fun_sum _ fun k _ =>
      continuous_abs.measurable.comp (hY.meas.comp
        (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)))).const_mul _)
  refine (integrable_prod_iff' hEm.aestronglyMeasurable).mpr
    ⟨Eventually.of_forall fun v => envelope hY v 0 hK, ?_⟩
  refine Integrable.of_bound (hEm.aestronglyMeasurable.norm.prod_swap.integral_prod_right')
    (((n + 1 : ℕ) : ℝ) * (2 * Real.exp ((K * (n + 1 : ℕ)) ^ 2 * β ^ 2 * Q / 2))) ?_
  filter_upwards [pi_sphere hν (n + 1)] with v hv
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun ω => norm_nonneg _)]
  refine le_trans (le_of_eq ?_) (envelope_bound hY v hv 0 hK)
  exact integral_congr_ae (Eventually.of_forall fun ω => by
    simp only [Real.norm_eq_abs, Real.abs_exp])

private lemma dens_meas (hY : IsField β P₂ Y) (ν : Measure Hil) [IsProbabilityMeasure ν]
    {n : ℕ} {F : (Fin n → Hil) → ℝ} (hFm : Measurable F) {f : ℝ → ℝ} (hf : Test f)
    (i j : Fin n) : Measurable (dens β ν Y F f i j) :=
  (boost_joint ν hY.meas (n + 1)).mul (body_meas hFm hf i j hY.meas)

private lemma dens_integrable (hY : IsField β P₂ Y) (ν : Measure Hil) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ w ∂ν, ‖w‖ ^ 2 = Q) {n : ℕ} {F : (Fin n → Hil) → ℝ} (hFm : Measurable F) {BF : ℝ}
    (hF : ∀ v, |F v| ≤ BF) {f : ℝ → ℝ} (hf : Test f) (i j : Fin n) :
    Integrable (dens β ν Y F f i j) (P₂.prod (Measure.pi fun _ : Fin (n + 1) => ν)) := by
  obtain ⟨D, hD⟩ := hf.2.2
  have hD0 : 0 ≤ D := by simpa using (abs_nonneg _).trans (hD 0).1
  refine ((env_product hY ν hν n (K := D + 2) (by linarith)).const_mul
    (BF * (D + β ^ 2 * (Q * D + D * (n * Q)) + β ^ 2 * n * (D * Q)))).mono'
    (dens_meas hY ν hFm hf i j).aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (pi_sphere hν (n + 1))] with z hz
  rw [Real.norm_eq_abs, dens, abs_mul, abs_of_nonneg (boost_nonneg _ _ _)]
  calc _ ≤ Real.exp (∑ k, |Y z.1 (z.2 k)|) * _ :=
        mul_le_mul (boost_le ν (Y z.1) z.2) (body_le hF hD0 hD i j (Y z.1) hz) (abs_nonneg _)
          (Real.exp_pos _).le
    _ = _ := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring

private lemma integral_three {X : Type} [MeasurableSpace X] {T : Measure X} {a b c : X → ℝ}
    (ia : Integrable a T) (ib : Integrable b T) (ic : Integrable c T) (x y : ℝ) :
    ∫ z, (a z - x * b z + y * c z) ∂T = ∫ z, a z ∂T - x * ∫ z, b z ∂T + y * ∫ z, c z ∂T := by
  rw [integral_add (f := fun z => a z - x * b z) (ia.sub (ib.const_mul _)) (ic.const_mul _),
    integral_sub ia (ib.const_mul _), integral_const_mul, integral_const_mul]

section Points
variable {ν : Measure Hil} [IsProbabilityMeasure ν] {n : ℕ} {f : ℝ → ℝ} {D : ℝ} {v : Fin n → Hil}

private lemma boost_snoc (y : Hil → ℝ) (v : Fin n → Hil) (w : Hil) :
    boostDensity ν y (Fin.snoc v w : Fin (n + 1) → Hil) =
      boostDensity ν y v * (Real.cosh (y w) / ∫ w, Real.cosh (y w) ∂ν) := by
  simp only [boostDensity, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, pow_succ]
  rw [div_mul_div_comm]

private lemma one_more {y : Hil → ℝ} (h : Integrable (fun w => Real.cosh (y w)) ν) :
    ∫ w, Real.cosh (y w) / (∫ w, Real.cosh (y w) ∂ν) ∂ν = 1 := by
  rw [integral_div]
  exact div_self (one_pos.trans_le (one_le_norm h)).ne'

private lemma third_le (hD0 : 0 ≤ D) (hD : ∀ x, |f x| ≤ D * Real.exp (D * |x|))
    (hv : ∀ k, ‖v k‖ ^ 2 = Q) (i j : Fin n) (y : Hil → ℝ) {w : Hil} (hw : ‖w‖ ^ 2 = Q) :
    |f (y (v j)) * (inner ℝ (v i) w * Real.tanh (y w)) *
      boostDensity ν y (Fin.snoc v w : Fin (n + 1) → Hil)| ≤
      D * Real.exp (D * ∑ k, |y (v k)|) * Q * boostDensity ν y v *
        (Real.cosh (y w) / ∫ w, Real.cosh (y w) ∂ν) := by
  have hQ : 0 ≤ Q := (sq_nonneg _).trans_eq hw
  rw [boost_snoc, abs_mul, abs_mul, abs_mul]
  have h0 : 0 ≤ boostDensity ν y v * (Real.cosh (y w) / ∫ w, Real.cosh (y w) ∂ν) :=
    (boost_snoc (ν := ν) y v w) ▸ boost_nonneg _ _ _
  rw [abs_of_nonneg h0, mul_assoc _ (boostDensity ν y v)]
  refine mul_le_mul_of_nonneg_right ?_ h0
  exact mul_le_mul (test_le hD0 hD (fun k => y (v k)) j)
    ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_tanh_lt_one _).le).trans
      (inner_bound (hv _) hw)) (by positivity) (by positivity)

private lemma third_meas (hY : IsField β P₂ Y) (hf : Measurable f) (v : Fin n → Hil)
    (i j : Fin n) : Measurable fun z : Ω₂ × Hil => f (Y z.1 (v j)) * (inner ℝ (v i) z.2 *
      Real.tanh (Y z.1 z.2)) * boostDensity ν (Y z.1) (Fin.snoc v z.2 : Fin (n + 1) → Hil) := by
  have hsm : Measurable fun z : Ω₂ × Hil => (Fin.snoc v z.2 : Fin (n + 1) → Hil) := by
    refine Measurable.of_eval fun k => ?_
    refine Fin.lastCases ?_ (fun k => ?_) k
    · simpa only [Fin.snoc_last] using measurable_snd
    · simpa only [Fin.snoc_castSucc] using measurable_const
  have hg : Measurable fun z : Ω₂ × Hil => (z.1, (Fin.snoc v z.2 : Fin (n + 1) → Hil)) :=
    measurable_fst.prodMk hsm
  have hb := Measurable.comp (boost_joint ν hY.meas (n + 1)) hg
  simp only [Function.comp_def] at hb
  have h1 : Measurable fun z : Ω₂ × Hil => f (Y z.1 (v j)) :=
    hf.comp ((field_left hY _).comp measurable_fst)
  have h2 : Measurable fun z : Ω₂ × Hil => (inner ℝ (v i) z.2 : ℝ) :=
    (inner_meas _).comp measurable_snd
  have h3 : Measurable fun z : Ω₂ × Hil => Real.tanh (Y z.1 z.2) := measurable_tanh.comp hY.meas
  exact (h1.mul (h2.mul h3)).mul hb

private lemma boost_left (hY : IsField β P₂ Y) (v : Fin n → Hil) :
    Measurable fun ω => boostDensity ν (Y ω) v := by
  have hg : Measurable fun ω : Ω₂ => (ω, v) := measurable_prodMk_right
  have hb := Measurable.comp (boost_joint ν hY.meas n) hg
  simp only [Function.comp_def] at hb
  exact hb

private lemma first_integrable (hY : IsField β P₂ Y) (hf : Measurable f) (hD0 : 0 ≤ D)
    (hD : ∀ x, |f x| ≤ D * Real.exp (D * |x|)) (v : Fin n → Hil) (i j : Fin n) :
    Integrable (fun ω => Y ω (v i) * f (Y ω (v j)) * boostDensity ν (Y ω) v) P₂ := by
  refine ((envelope hY v i (K := D + 2) (by linarith)).const_mul D).mono'
    (((field_left hY _).mul (hf.comp (field_left hY _))).mul (boost_left hY v)).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (boost_nonneg _ _ _)]
  refine (mul_le_mul (first_le hD0 hD (fun k => Y ω (v k)) i j)
    (boost_le ν (Y ω) v) (boost_nonneg _ _ _) (by positivity)).trans (le_of_eq ?_)
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

private lemma second_integrable (hY : IsField β P₂ Y) (hf : Measurable f)
    (hf' : Measurable (deriv f)) (hD0 : 0 ≤ D) (hD : ∀ x, |f x| ≤ D * Real.exp (D * |x|))
    (hD' : ∀ x, |deriv f x| ≤ D * Real.exp (D * |x|)) (hv : ∀ k, ‖v k‖ ^ 2 = Q) (i j : Fin n) :
    Integrable (fun ω => (inner ℝ (v i) (v j) * deriv f (Y ω (v j)) +
      f (Y ω (v j)) * ∑ l, inner ℝ (v i) (v l) * Real.tanh (Y ω (v l))) *
        boostDensity ν (Y ω) v) P₂ := by
  have hQ : 0 ≤ Q := (sq_nonneg _).trans_eq (hv i)
  have ms : Measurable fun ω => ∑ l, (inner ℝ (v i) (v l) : ℝ) * Real.tanh (Y ω (v l)) :=
    Finset.measurable_fun_sum _ fun l _ => (measurable_tanh.comp (field_left hY _)).const_mul _
  refine ((envelope hY v i (K := D + 1) (by linarith)).const_mul (Q * D + D * (n * Q))).mono'
    ((((hf'.comp (field_left hY _)).const_mul _).add ((hf.comp (field_left hY _)).mul ms)).mul
      (boost_left hY v)).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (boost_nonneg _ _ _)]
  refine (mul_le_mul (second_le hQ hD0 hD hD' (fun k => Y ω (v k)) j
    (inner_bound (hv i) (hv j)) (t := fun l => Y ω (v l))
    fun l => inner_bound (hv i) (hv l)) (boost_le ν (Y ω) v) (boost_nonneg _ _ _)
    (by positivity)).trans (le_of_eq ?_)
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

private lemma third_integrable (hY : IsField β P₂ Y) (hν : ∀ᵐ w ∂ν, ‖w‖ ^ 2 = Q)
    (hf : Measurable f) (hD0 : 0 ≤ D) (hD : ∀ x, |f x| ≤ D * Real.exp (D * |x|))
    (hv : ∀ k, ‖v k‖ ^ 2 = Q) (i j : Fin n) :
    Integrable (fun ω => ∫ w, f (Y ω (v j)) * (inner ℝ (v i) w * Real.tanh (Y ω w)) *
      boostDensity ν (Y ω) (Fin.snoc v w : Fin (n + 1) → Hil) ∂ν) P₂ := by
  have hQ : 0 ≤ Q := (sq_nonneg _).trans_eq (hv i)
  refine ((envelope hY v i (K := D + 1) (by linarith)).const_mul (D * Q)).mono'
    ((third_meas (ν := ν) hY hf v i j).stronglyMeasurable.integral_prod_right').aestronglyMeasurable
    ?_
  filter_upwards [cosh_integrable hY ν hν] with ω hω
  refine (norm_integral_le_of_norm_le ((hω.div_const _).const_mul _)
    (hν.mono fun w hw => third_le hD0 hD hv i j (Y ω) hw)).trans ?_
  rw [integral_const_mul, one_more hω, mul_one]
  calc _ ≤ D * Real.exp (D * ∑ k, |Y ω (v k)|) * Q * Real.exp (∑ k, |Y ω (v k)|) :=
        mul_le_mul_of_nonneg_left (boost_le ν (Y ω) v) (by positivity)
    _ = _ := by rw [add_mul, one_mul, Real.exp_add]; ring

/-- The last point is integrated out. -/
private lemma inner_point (hY : IsField β P₂ Y) (hν : ∀ᵐ w ∂ν, ‖w‖ ^ 2 = Q)
    (hf : Measurable f) (hD0 : 0 ≤ D) (hD : ∀ x, |f x| ≤ D * Real.exp (D * |x|))
    (hv : ∀ k, ‖v k‖ ^ 2 = Q) (F : (Fin n → Hil) → ℝ) (i j : Fin n) {ω : Ω₂}
    (hω : Integrable (fun w => Real.cosh (Y ω w)) ν) :
    ∫ w, dens β ν Y F f i j (ω, (Fin.snoc v w : Fin (n + 1) → Hil)) ∂ν =
      F v * (Y ω (v i) * f (Y ω (v j)) * boostDensity ν (Y ω) v - β ^ 2 *
        ((inner ℝ (v i) (v j) * deriv f (Y ω (v j)) +
          f (Y ω (v j)) * ∑ l, inner ℝ (v i) (v l) * Real.tanh (Y ω (v l))) *
            boostDensity ν (Y ω) v) + β ^ 2 * n *
        ∫ w, f (Y ω (v j)) * (inner ℝ (v i) w * Real.tanh (Y ω w)) *
          boostDensity ν (Y ω) (Fin.snoc v w : Fin (n + 1) → Hil) ∂ν) := by
  let a : ℝ := F v * (Y ω (v i) * f (Y ω (v j)) - β ^ 2 *
    (inner ℝ (v i) (v j) * deriv f (Y ω (v j)) +
      f (Y ω (v j)) * ∑ l, inner ℝ (v i) (v l) * Real.tanh (Y ω (v l)))) * boostDensity ν (Y ω) v
  have e (w : Hil) : dens β ν Y F f i j (ω, (Fin.snoc v w : Fin (n + 1) → Hil)) =
      a * (Real.cosh (Y ω w) / ∫ w, Real.cosh (Y ω w) ∂ν) +
      F v * (β ^ 2 * n) * (f (Y ω (v j)) * (inner ℝ (v i) w * Real.tanh (Y ω w)) *
        boostDensity ν (Y ω) (Fin.snoc v w : Fin (n + 1) → Hil)) := by
    simp only [dens, body, Fin.snoc_castSucc, Fin.snoc_last, a]
    rw [boost_snoc]
    ring
  have k1 : Integrable (fun w => a * (Real.cosh (Y ω w) / ∫ w, Real.cosh (Y ω w) ∂ν)) ν :=
    (hω.div_const _).const_mul a
  have k2 : Integrable (fun w => f (Y ω (v j)) * (inner ℝ (v i) w * Real.tanh (Y ω w)) *
      boostDensity ν (Y ω) (Fin.snoc v w : Fin (n + 1) → Hil)) ν :=
    ((hω.div_const _).const_mul _).mono'
      ((third_meas (ν := ν) hY hf v i j).comp measurable_prodMk_left).aestronglyMeasurable
      (hν.mono fun w hw => third_le hD0 hD hv i j (Y ω) hw)
  simp only [e]
  rw [integral_add k1 (k2.const_mul _), integral_const_mul, integral_const_mul, one_more hω]
  simp only [a]
  ring

private lemma fixed_points (hY : IsField β P₂ Y) (hν : ∀ᵐ w ∂ν, ‖w‖ ^ 2 = Q)
    (hf : Test f) (hv : ∀ k, ‖v k‖ ^ 2 = Q) (F : (Fin n → Hil) → ℝ) (i j : Fin n) :
    ∫ ω, ∫ w, dens β ν Y F f i j (ω, (Fin.snoc v w : Fin (n + 1) → Hil)) ∂ν ∂P₂ = 0 := by
  obtain ⟨D, hD⟩ := hf.2.2
  have hD0 : 0 ≤ D := by simpa using (abs_nonneg _).trans (hD 0).1
  have hfm := hf.1.continuous.measurable
  have hfm' := (hf.1.continuous_deriv le_rfl).measurable
  have h1 := fun x => (hD x).1
  have h2 := fun x => (hD x).2
  rw [integral_congr_ae ((cosh_integrable hY ν hν).mono fun ω hω =>
    inner_point hY hν hfm hD0 h1 hv F i j hω), integral_const_mul,
    integral_three (first_integrable hY hfm hD0 h1 v i j)
      (second_integrable hY hfm hfm' hD0 h1 h2 hv i j)
      (third_integrable hY hν hfm hD0 h1 hv i j), field_ibp hY ν hν v hv i j hf]
  ring

end Points

private lemma fixed_measure (hY : IsField β P₂ Y) (ν : Measure Hil) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ w ∂ν, ‖w‖ ^ 2 = Q) {n : ℕ} {F : (Fin n → Hil) → ℝ} (hFm : Measurable F) {BF : ℝ}
    (hF : ∀ v, |F v| ≤ BF) {f : ℝ → ℝ} (hf : Test f) (i j : Fin n) :
    ∫ ω, ∫ v, boostDensity ν (Y ω) v * body β F f i j (Y ω) v
      ∂(Measure.pi fun _ : Fin (n + 1) => ν) ∂P₂ = 0 := by
  have hHm := dens_meas hY ν hFm hf i j
  have hHi := dens_integrable hY ν hν hFm hF hf i j
  have hθ := snoc_preserving (P₂ := P₂) ν n
  have hHθ := hθ.integrable_comp_of_integrable hHi
  have h2 := integral_prod _ hHθ
  have h3 := integral_prod_symm _ hHθ.integral_prod_left
  have h4 : ∫ z, dens β ν Y F f i j z ∂(P₂.prod (Measure.pi fun _ : Fin (n + 1) => ν)) =
      ∫ v, ∫ ω, ∫ w, dens β ν Y F f i j (ω, (Fin.snoc v w : Fin (n + 1) → Hil)) ∂ν ∂P₂
        ∂(Measure.pi fun _ : Fin n => ν) := by
    rw [← hθ.map_eq, integral_map hθ.measurable.aemeasurable hHm.aestronglyMeasurable]
    exact h2.trans h3
  refine (integral_prod _ hHi).symm.trans (h4.trans (integral_eq_zero_of_ae ?_))
  filter_upwards [pi_sphere hν n] with v hv
  exact fixed_points hY hν hf hv F i j

/-! ### The identity for the sampled law -/

theorem sampled_ibp (hQ : 0 < Q) (M : SphereModel β Q p P₁ P₂ G Y G') {n i j : ℕ} (hi : i < n)
    (hj : j < n) {F : Matrices → ℝ} (hF : Old n F) {f : ℝ → ℝ} (hf : Test f) :
    ∫ z, F (gram z.2) * (Y z.1.2 (z.2 i) * f (Y z.1.2 (z.2 j))) ∂sampled (P₁.prod P₂) G' =
      β ^ 2 * (∫ z, F (gram z.2) * (gram z.2 i j * deriv f (Y z.1.2 (z.2 j)) +
          f (Y z.1.2 (z.2 j)) * ∑ l ∈ Finset.range n,
            gram z.2 i l * Real.tanh (Y z.1.2 (z.2 l))) ∂sampled (P₁.prod P₂) G' -
        n * ∫ z, F (gram z.2) * (f (Y z.1.2 (z.2 j)) *
          (gram z.2 i n * Real.tanh (Y z.1.2 (z.2 n)))) ∂sampled (P₁.prod P₂) G') := by
  have hY := model_field M
  have hprob := sampled_prob (P := P₁.prod P₂) M.measG'
  obtain ⟨BF, hBF⟩ := hF.1.2
  have hBF0 : 0 ≤ BF := (abs_nonneg _).trans (hBF 0)
  obtain ⟨D, hD⟩ := hf.2.2
  have hD0 : 0 ≤ D := by simpa using (abs_nonneg _).trans (hD 0).1
  have hfm := hf.1.continuous.measurable
  have hfm' := (hf.1.continuous_deriv le_rfl).measurable
  let Fh : (Fin n → Hil) → ℝ := fun v => F (gram (ext v))
  have hFhm : Measurable Fh := hF.1.1.comp (measurable_gram.comp (ext_meas n))
  have hFh (u : ℕ → Hil) : Fh (fun k => u k) = F (gram u) := by
    refine hF.2 _ _ fun a ha b hb => ?_
    simp only [gram, ext, dite_eq_left ha, dite_eq_left hb]
  let i' : Fin n := ⟨i, hi⟩
  let j' : Fin n := ⟨j, hj⟩
  -- integrability under the sampled law
  have mv (k : ℕ) : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => z.2 k :=
    (measurable_pi_apply k).comp measurable_snd
  have my (k : ℕ) : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => Y z.1.2 (z.2 k) :=
    M.measY.comp ((measurable_snd.comp measurable_fst).prodMk (mv k))
  have mg (a b : ℕ) : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => gram z.2 a b :=
    (mv a).inner (mv b)
  have mF : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => F (gram z.2) :=
    hF.1.1.comp (measurable_gram.comp measurable_snd)
  have hsph := sample_sphere M
  have hgram : ∀ᵐ z ∂sampled (P₁.prod P₂) G', ∀ a b, |gram z.2 a b| ≤ Q := by
    filter_upwards [hsph] with z hz a b using inner_bound (hz a) (hz b)
  have eD (k : ℕ) := exp_integrable hQ M D k
  have wF {φ : (Ω₁ × Ω₂) × (ℕ → Hil) → ℝ} (h : Integrable φ (sampled (P₁.prod P₂) G')) :
      Integrable (fun z => F (gram z.2) * φ z) (sampled (P₁.prod P₂) G') :=
    h.bdd_mul mF.aestronglyMeasurable (Eventually.of_forall fun z => hBF _)
  have if1 : Integrable (fun z => f (Y z.1.2 (z.2 j))) (sampled (P₁.prod P₂) G') :=
    ((eD j).const_mul D).mono' (hfm.comp (my j)).aestronglyMeasurable
      (Eventually.of_forall fun z => (hD _).1)
  have if2 : Integrable (fun z => deriv f (Y z.1.2 (z.2 j))) (sampled (P₁.prod P₂) G') :=
    ((eD j).const_mul D).mono' (hfm'.comp (my j)).aestronglyMeasurable
      (Eventually.of_forall fun z => (hD _).2)
  have ig (a b : ℕ) {φ : (Ω₁ × Ω₂) × (ℕ → Hil) → ℝ}
      (h : Integrable φ (sampled (P₁.prod P₂) G')) :
      Integrable (fun z => gram z.2 a b * φ z) (sampled (P₁.prod P₂) G') :=
    h.bdd_mul (mg a b).aestronglyMeasurable (hgram.mono fun z hz => hz a b)
  have it (k : ℕ) {φ : (Ω₁ × Ω₂) × (ℕ → Hil) → ℝ} (h : Integrable φ (sampled (P₁.prod P₂) G')) :
      Integrable (fun z => Real.tanh (Y z.1.2 (z.2 k)) * φ z) (sampled (P₁.prod P₂) G') :=
    h.bdd_mul (c := 1) (measurable_tanh.comp (my k)).aestronglyMeasurable
      (Eventually.of_forall fun z => (Real.abs_tanh_lt_one _).le)
  have iA : Integrable (fun z => F (gram z.2) * (Y z.1.2 (z.2 i) * f (Y z.1.2 (z.2 j))))
      (sampled (P₁.prod P₂) G') := by
    refine wF ((((exp_integrable hQ M 2 i).add
      (exp_integrable hQ M (2 * D) j)).const_mul D).mono' ((my i).mul
        (hfm.comp (my j))).aestronglyMeasurable (Eventually.of_forall fun z => ?_))
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |Y z.1.2 (z.2 i)| ≤ Real.exp |Y z.1.2 (z.2 i)| := by
      linarith [Real.add_one_le_exp |Y z.1.2 (z.2 i)|]
    have e1 : Real.exp (2 * |Y z.1.2 (z.2 i)|) = Real.exp |Y z.1.2 (z.2 i)| ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    have e2 : Real.exp (2 * D * |Y z.1.2 (z.2 j)|) = Real.exp (D * |Y z.1.2 (z.2 j)|) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    simp only [Pi.add_apply]
    rw [e1, e2]
    calc _ ≤ Real.exp |Y z.1.2 (z.2 i)| * (D * Real.exp (D * |Y z.1.2 (z.2 j)|)) :=
          mul_le_mul h1 (hD _).1 (abs_nonneg _) (Real.exp_pos _).le
      _ ≤ _ := by
          nlinarith [mul_nonneg hD0 (sq_nonneg (Real.exp |Y z.1.2 (z.2 i)| -
            Real.exp (D * |Y z.1.2 (z.2 j)|))), mul_nonneg hD0
            (mul_pos (Real.exp_pos |Y z.1.2 (z.2 i)|) (Real.exp_pos (D * |Y z.1.2 (z.2 j)|))).le]
  have iB : Integrable (fun z => F (gram z.2) * (gram z.2 i j * deriv f (Y z.1.2 (z.2 j)) +
      f (Y z.1.2 (z.2 j)) * ∑ l ∈ Finset.range n, gram z.2 i l * Real.tanh (Y z.1.2 (z.2 l))))
      (sampled (P₁.prod P₂) G') := by
    refine wF ((ig i j if2).add ?_)
    refine (integrable_finsetSum (Finset.range n) fun l _ => ig i l (it l if1)).congr
      (Eventually.of_forall fun z => ?_)
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have iC : Integrable (fun z => F (gram z.2) * (f (Y z.1.2 (z.2 j)) *
      (gram z.2 i n * Real.tanh (Y z.1.2 (z.2 n))))) (sampled (P₁.prod P₂) G') :=
    wF ((ig i n (it n if1)).congr (Eventually.of_forall fun z => by ring))
  -- the three terms together
  have hbody (z : (Ω₁ × Ω₂) × (ℕ → Hil)) :
      body β Fh f i' j' (Y z.1.2) (fun k : Fin (n + 1) => z.2 k) =
      F (gram z.2) * (Y z.1.2 (z.2 i) * f (Y z.1.2 (z.2 j))) -
        β ^ 2 * (F (gram z.2) * (gram z.2 i j * deriv f (Y z.1.2 (z.2 j)) +
          f (Y z.1.2 (z.2 j)) * ∑ l ∈ Finset.range n,
            gram z.2 i l * Real.tanh (Y z.1.2 (z.2 l)))) +
        β ^ 2 * n * (F (gram z.2) * (f (Y z.1.2 (z.2 j)) *
          (gram z.2 i n * Real.tanh (Y z.1.2 (z.2 n))))) := by
    have h1 := hFh z.2
    simp only [body, Fin.val_castSucc, Fin.val_last, i', j', h1, gram,
      Finset.sum_range fun l => (inner ℝ (z.2 i) (z.2 l) : ℝ) * Real.tanh (Y z.1.2 (z.2 l))]
    ring
  have ib : Integrable (fun z : (Ω₁ × Ω₂) × (ℕ → Hil) =>
      body β Fh f i' j' (Y z.1.2) fun k : Fin (n + 1) => z.2 k) (sampled (P₁.prod P₂) G') := by
    simp only [hbody]
    exact (iA.sub (iB.const_mul _)).add (iC.const_mul _)
  have hzero : ∫ z, body β Fh f i' j' (Y z.1.2) (fun k : Fin (n + 1) => z.2 k)
      ∂sampled (P₁.prod P₂) G' = 0 := by
    have hm : Measurable (Function.uncurry fun (x : Ω₁ × Ω₂) (v : Fin (n + 1) → Hil) =>
        body β Fh f i' j' (Y x.2) v) :=
      body_meas hFhm hf i' j' (y := fun x : Ω₁ × Ω₂ => Y x.2)
        (M.measY.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    rw [integral_sampled (P := P₁.prod P₂) M.measG' (n + 1)
      (Φ := fun x v => body β Fh f i' j' (Y x.2) v) hm ib]
    by_cases hI : Integrable (fun x => ∫ v, body β Fh f i' j' (Y x.2) v
        ∂Measure.pi fun _ : Fin (n + 1) => (G' x : Measure Hil)) (P₁.prod P₂)
    · rw [integral_prod _ hI]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [M.sphere, Measure.ae_ae_of_ae_prod M.cavity] with ω₁ h1 h2
      refine Eq.trans (integral_congr_ae ?_) (fixed_measure hY (G ω₁ : Measure Hil) h1 hFhm
        (fun v => hBF _) hf i' j')
      filter_upwards [h2] with ω₂ h3
      exact pi_boost (field_right hY ω₂) h3 (n + 1) _
    · exact integral_undef hI
  simp only [hbody] at hzero
  rw [integral_three iA iB iC] at hzero
  linarith

end SpinGlass.Sph
