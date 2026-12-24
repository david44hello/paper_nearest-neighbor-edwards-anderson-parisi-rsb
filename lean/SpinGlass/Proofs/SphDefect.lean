-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.SphPairLaw

/-! The defect of a test function in terms of the scalar process. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Sph

variable {β : ℝ} {μ : ProbabilityMeasure Level} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} {X : ℝ → Ω → ℝ}

private lemma slope_cont (C : Cited) (hβ : 0 < β) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Continuous (slopeU β μ t) :=
  (contDiff_infty.mp ((C.solutionStability β hβ).1 μ t ht).1 1).continuous_deriv le_rfl

private lemma slope_abs (C : Cited) (hβ : 0 < β) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    |slopeU β μ t x| ≤ 1 := (((C.solutionStability β hβ).1 μ t ht).2.2 x).1

private lemma cdf_abs (s : ℝ) : |cdf μ s| ≤ 1 := by
  unfold cdf; rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one

private lemma cdf_meas : Measurable (cdf μ) :=
  Monotone.measurable fun _ _ h => measureReal_mono fun _ hq => le_trans hq h

private lemma drift_integrable (C : Cited) (hβ : 0 < β) (M : Model β μ P W X) (ω : Ω) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun s => drift β μ s (X s ω)) volume a b := by
  have hd := drift_ok C hβ μ
  have hI : IntegrableOn (fun s => drift β μ s (X s ω)) (Set.Icc 0 1) :=
    Integrable.of_bound (hd.meas _ (M.flow ω).1) (β ^ 2)
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun s hs => hd.bound s hs _))
  exact (hI.mono_set (Set.uIcc_subset_Icc ha hb)).intervalIntegrable

/-- The solution at two times. -/
private lemma step (C : Cited) (hβ : 0 < β) (M : Model β μ P W X) (ω : Ω) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    X b ω = X a ω + β * (W b.toNNReal ω - W a.toNNReal ω) +
      ∫ s in a..b, drift β μ s (X s ω) := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 := (M.flow ω).2 a ha
  have h2 := (M.flow ω).2 b hb
  have h3 := intervalIntegral.integral_interval_sub_left (drift_integrable C hβ M ω h0 hb)
    (drift_integrable C hβ M ω h0 ha)
  simp only at h1 h2
  rw [← h3, h1, h2]
  ring

private lemma growth (C : Cited) (hβ : 0 < β) (M : Model β μ P W X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (ω : Ω) : |X t ω| ≤ β * |W t.toNNReal ω| + β ^ 2 := by
  have h2 := (M.flow ω).2 t ht
  have h3 : ‖∫ s in (0 : ℝ)..t, drift β μ s (X s ω)‖ ≤ β ^ 2 * |t - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [Set.uIoc_of_le ht.1] at hs
    exact (drift_ok C hβ μ).bound s ⟨hs.1.le, hs.2.trans ht.2⟩ _
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at h3
  simp only at h2
  rw [h2]
  refine (abs_add_le _ _).trans (add_le_add ?_ (h3.trans ?_))
  · rw [abs_mul, abs_of_pos hβ]
  · exact mul_le_of_le_one_right (sq_nonneg β) ht.2

private lemma exp_noise (hW : IsBrownianReal W P) (t : ℝ≥0) (c : ℝ) :
    Integrable (fun ω => Real.exp (c * W t ω)) P := by
  have h := integrable_exp_mul_gaussianReal (μ := 0) (v := t) c
  rw [← (hW.hasLaw_eval t).map_eq] at h
  exact h.comp_aemeasurable (hW.hasLaw_eval t).aemeasurable

private lemma exp_moment (C : Cited) (hβ : 0 < β) (M : Model β μ P W X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (c : ℝ) : Integrable (fun ω => Real.exp (c * |X t ω|)) P := by
  have h1 := exp_noise M.brown t.toNNReal (|c| * β)
  have h2 := exp_noise M.brown t.toNNReal (-(|c| * β))
  refine ((h1.add h2).const_mul (Real.exp (|c| * β ^ 2))).mono'
    (Real.measurable_exp.comp ((continuous_abs.measurable.comp (M.measX t)).const_mul c)).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp]
  have hg := growth C hβ M ht ω
  have hc : c * |X t ω| ≤ |c| * β ^ 2 + |c| * β * |W t.toNNReal ω| := by
    calc c * |X t ω| ≤ |c| * |X t ω| := mul_le_mul_of_nonneg_right (le_abs_self c) (abs_nonneg _)
      _ ≤ |c| * (β * |W t.toNNReal ω| + β ^ 2) := mul_le_mul_of_nonneg_left hg (abs_nonneg c)
      _ = _ := by ring
  refine (Real.exp_le_exp.mpr hc).trans ?_
  rw [Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  simp only [Pi.add_apply]
  rcases abs_cases (W t.toNNReal ω) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [mul_neg, ← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

private lemma test_memLp (C : Cited) (hβ : 0 < β) (M : Model β μ P W X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) {f : ℝ → ℝ} (hf : Test f) : MemLp (fun ω => f (X t ω)) 2 P := by
  obtain ⟨hc, -, D, hD⟩ := hf
  have hm := (hc.continuous.measurable.comp (M.measX t)).aestronglyMeasurable (μ := P)
  refine (memLp_two_iff_integrable_sq hm).mpr ?_
  refine ((exp_moment C hβ M ht (2 * D)).const_mul (D ^ 2)).mono' (hm.pow 2)
    (Eventually.of_forall fun ω => ?_)
  have h := (hD (X t ω)).1
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  calc |f (X t ω)| ^ 2 ≤ (D * Real.exp (D * |X t ω|)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = D ^ 2 * Real.exp (2 * D * |X t ω|) := by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring

private lemma X_memLp (C : Cited) (hβ : 0 < β) (M : Model β μ P W X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : MemLp (X t) 2 P := by
  refine test_memLp C hβ M ht (f := fun x => x) ⟨contDiff_id, fun _ => rfl, 1, fun x => ?_⟩
  have h1 : (1 : ℝ) ≤ Real.exp (1 * |x|) := Real.one_le_exp (by positivity)
  have h2 : |x| ≤ Real.exp (1 * |x|) := by
    rw [one_mul]; linarith [Real.add_one_le_exp |x|]
  exact ⟨by simpa using h2, by simp⟩

private lemma noise_memLp (hW : IsBrownianReal W P) (t s : ℝ≥0) :
    MemLp (fun ω => W t ω - W s ω) 2 P :=
  hW.isGaussianProcess.hasGaussianLaw_fun_sub.memLp_two

/-- The part of the drift against a function of the endpoint. -/
private lemma drift_fubini (C : Cited) (hβ : 0 < β) (M : Model β μ P W X) {r q : ℝ}
    (hr : 0 ≤ r) (hrq : r ≤ q) (hq : q ≤ 1) {G : Ω → ℝ} (hG : Integrable G P) :
    IntervalIntegrable (fun s => cdf μ s * ∫ ω, slopeU β μ s (X s ω) * G ω ∂P) volume r q ∧
      ∫ ω, (∫ s in r..q, cdf μ s * slopeU β μ s (X s ω)) * G ω ∂P =
        ∫ s in r..q, cdf μ s * ∫ ω, slopeU β μ s (X s ω) * G ω ∂P := by
  let pr : ℝ → ℝ := fun s => max 0 (min 1 s)
  have hpr : Continuous pr := by fun_prop
  have hprI (s : ℝ) : pr s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hprE (s : ℝ) (hs : s ∈ Set.Ioc r q) : pr s = s := by
    simp only [pr]
    rw [min_eq_right (hs.2.trans hq), max_eq_right (hr.trans hs.1.le)]
  let U : ℝ → Ω → ℝ := fun s ω => slopeU β μ (pr s) (X (pr s) ω)
  have hUc (ω : Ω) : Continuous fun s => U s ω := by
    have h1 := (C.solutionStability β hβ).2.1 μ 1 le_rfl
    have h2 : Continuous fun s => (pr s, X (pr s) ω) :=
      hpr.prodMk ((M.flow ω).1.comp_continuous hpr hprI)
    have h3 := h1.comp_continuous h2 fun s => ⟨hprI s, Set.mem_univ _⟩
    refine h3.congr fun s => ?_
    simp only [Function.comp_apply, iteratedDeriv_one, U, slopeU]
  have hUm : Measurable (Function.uncurry U) :=
    measurable_uncurry_of_continuous_of_measurable hUc fun s =>
      (slope_cont C hβ (hprI s)).measurable.comp (M.measX _)
  let ν : Measure ℝ := volume.restrict (Set.Ioc r q)
  have hint : Integrable (Function.uncurry fun (ω : Ω) (s : ℝ) => cdf μ s * U s ω * G ω)
      (P.prod ν) := by
    refine (hG.comp_fst ν).norm.mono' ?_ (Eventually.of_forall fun z => ?_)
    · exact ((((cdf_meas (μ := μ)).comp measurable_snd).mul
        (hUm.comp measurable_swap)).aestronglyMeasurable).mul (hG.comp_fst ν).aestronglyMeasurable
    · simp only [Function.uncurry]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
      have h1 : |cdf μ z.2| * |U z.2 z.1| ≤ 1 * 1 :=
        mul_le_mul (cdf_abs _) (slope_abs C hβ (hprI _) _) (abs_nonneg _) zero_le_one
      calc _ ≤ 1 * 1 * |G z.1| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ = _ := by ring
  have e1 (s : ℝ) (hs : s ∈ Set.Ioc r q) :
      ∫ ω, cdf μ s * U s ω * G ω ∂P = cdf μ s * ∫ ω, slopeU β μ s (X s ω) * G ω ∂P := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [U, hprE s hs, mul_assoc]
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hrq]
    refine (hint.integral_prod_right).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact e1 s hs
  · rw [intervalIntegral.integral_of_le hrq]
    calc ∫ ω, (∫ s in r..q, cdf μ s * slopeU β μ s (X s ω)) * G ω ∂P
        = ∫ ω, ∫ s, cdf μ s * U s ω * G ω ∂ν ∂P := by
          refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
          simp only [ν]
          rw [integral_mul_const, intervalIntegral.integral_of_le hrq]
          congr 1
          exact setIntegral_congr_fun measurableSet_Ioc fun s hs => by simp only [U, hprE s hs]
      _ = ∫ s, ∫ ω, cdf μ s * U s ω * G ω ∂P ∂ν := integral_integral_swap hint
      _ = _ := setIntegral_congr_fun measurableSet_Ioc e1

variable {Q : Level} {p : ℝ → Measure (ℝ × ℝ)}

theorem defect_eq (C : Cited) (hβ : 0 < β) (hμ : IsParisiMeasure β μ)
    (hQ : IsGreatest (μ : Measure Level).support Q) (hp : IsFieldLaw β μ Q p)
    (M : Model β μ P W X) {f : ℝ → ℝ} (hf : Test f) {r : ℝ} (hr : r ∈ Set.Icc 0 (Q : ℝ)) :
    defect Q (crossMean p f) (fieldMean β p f) r =
      (Q - r) * (crossMean p f Q - crossMean p f r) -
        (∫ s in r..Q, cdf μ s * (crossMean p f s - crossMean p f r)) -
        (β⁻¹ * ∫ ω, (W (Q : ℝ).toNNReal ω - W r.toNNReal ω) * f (X Q ω) ∂P -
          (Q - r) * ∫ ω, deriv f (X Q ω) ∂P) := by
  have hQI : (Q : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Q.2
  have hrI : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.trans hQI.2⟩
  have hQQ : (Q : ℝ) ∈ Set.Icc 0 (Q : ℝ) := ⟨hQI.1, le_rfl⟩
  have hcr (s : ℝ) (hs : s ∈ Set.Icc 0 (Q : ℝ)) : crossMean p f s = corr β μ P X Q f s :=
    cross_eq C hβ hμ hQ hp M hs hf
  have hdc : Continuous (deriv f) := hf.1.continuous_deriv le_rfl
  have hder (s : ℝ) (hs : s ∈ Set.Icc 0 (Q : ℝ)) :
      ∫ z, deriv f z.2 ∂p s = ∫ ω, deriv f (X Q ω) ∂P := by
    have h := (pair_facts C hβ hp M).snd s (by rw [abs_of_nonneg hs.1]; exact hs.2)
    calc ∫ z, deriv f z.2 ∂p s = ∫ x, deriv f x ∂(p s).map Prod.snd :=
          (integral_map measurable_snd.aemeasurable hdc.aestronglyMeasurable).symm
      _ = ∫ x, deriv f x ∂P.map (X Q) := by rw [h]
      _ = _ := integral_map (M.measX _).aemeasurable hdc.aestronglyMeasurable
  have hfl := test_memLp C hβ M hQI hf
  have hfi : Integrable (fun ω => f (X Q ω)) P := hfl.integrable one_le_two
  have iX {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : Integrable (fun ω => X s ω * f (X Q ω)) P :=
    (X_memLp C hβ M hs).integrable_mul hfl
  have iN : Integrable (fun ω => (W (Q : ℝ).toNNReal ω - W r.toNNReal ω) * f (X Q ω)) P :=
    (noise_memLp M.brown _ _).integrable_mul hfl
  obtain ⟨hii, hfub⟩ := drift_fubini C hβ M hr.1 hr.2 hQI.2 hfi
  -- the increment of the process between `r` and `Q`
  have hstep (ω : Ω) : X Q ω - X r ω = β * (W (Q : ℝ).toNNReal ω - W r.toNNReal ω) +
      β ^ 2 * ∫ s in r..Q, cdf μ s * slopeU β μ s (X s ω) := by
    have h := step C hβ M ω hrI hQI
    simp only [drift, intervalIntegral.integral_const_mul] at h
    linarith
  have hD : Integrable (fun ω => (∫ s in r..Q, cdf μ s * slopeU β μ s (X s ω)) * f (X Q ω)) P := by
    have h := (((iX hQI).sub (iX hrI)).sub (iN.const_mul β)).const_mul (β ^ 2)⁻¹
    refine h.congr (Eventually.of_forall fun ω => ?_)
    simp only [Pi.sub_apply]
    have h2 : (∫ s in r..Q, cdf μ s * slopeU β μ s (X s ω)) = (β ^ 2)⁻¹ *
        (X Q ω - X r ω - β * (W (Q : ℝ).toNNReal ω - W r.toNNReal ω)) := by
      rw [hstep ω]; field_simp; ring
    rw [h2]
    ring
  have hinc : ∫ ω, X Q ω * f (X Q ω) ∂P - ∫ ω, X r ω * f (X Q ω) ∂P =
      β * ∫ ω, (W (Q : ℝ).toNNReal ω - W r.toNNReal ω) * f (X Q ω) ∂P +
        β ^ 2 * ∫ s in r..Q, cdf μ s * corr β μ P X Q f s := by
    have e : ∫ s in r..Q, cdf μ s * corr β μ P X Q f s =
        ∫ ω, (∫ s in r..Q, cdf μ s * slopeU β μ s (X s ω)) * f (X Q ω) ∂P := hfub.symm
    rw [e, ← integral_sub (iX hQI) (iX hrI), ← integral_const_mul, ← integral_const_mul,
      ← integral_add (iN.const_mul β) (hD.const_mul (β ^ 2))]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only []
    rw [← sub_mul, hstep ω]
    ring
  have hci : IntervalIntegrable (cdf μ) volume r Q :=
    Monotone.intervalIntegrable fun _ _ h => measureReal_mono fun _ hq => le_trans hq h
  have hJ : ∫ s in r..Q, cdf μ s * (crossMean p f s - crossMean p f r) =
      (∫ s in r..Q, cdf μ s * corr β μ P X Q f s) - (∫ s in r..Q, cdf μ s) * corr β μ P X Q f r := by
    have hii' : IntervalIntegrable (fun s => cdf μ s * corr β μ P X Q f s) volume r Q := hii
    rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_sub hii' (hci.mul_const _)]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hr.2] at hs
    rw [hcr s ⟨hr.1.trans hs.1, hs.2⟩, hcr r hr]
    ring
  have hKQ : fieldMean β p f Q = (β ^ 2)⁻¹ * ∫ ω, X Q ω * f (X Q ω) ∂P -
      Q * ∫ ω, deriv f (X Q ω) ∂P := by
    rw [fieldMean, hder Q hQQ, field_eq C hβ hμ hQ hp M hQQ hf, intervalIntegral.integral_same]
    ring
  have hKr : fieldMean β p f r = (β ^ 2)⁻¹ * ∫ ω, X r ω * f (X Q ω) ∂P +
      (∫ s in r..Q, cdf μ s) * corr β μ P X Q f r - r * ∫ ω, deriv f (X Q ω) ∂P := by
    rw [fieldMean, hder r hr, field_eq C hβ hμ hQ hp M hr hf]
    field_simp
  have hb : β⁻¹ * β = 1 := inv_mul_cancel₀ hβ.ne'
  have hinc2 : (β ^ 2)⁻¹ * ∫ ω, X Q ω * f (X Q ω) ∂P - (β ^ 2)⁻¹ * ∫ ω, X r ω * f (X Q ω) ∂P =
      β⁻¹ * ∫ ω, (W (Q : ℝ).toNNReal ω - W r.toNNReal ω) * f (X Q ω) ∂P +
        ∫ s in r..Q, cdf μ s * corr β μ P X Q f s := by
    rw [← mul_sub, hinc]
    field_simp
  rw [defect, hJ, hKQ, hKr]
  linear_combination -hinc2

end SpinGlass.Sph
