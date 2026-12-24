-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.SphPairLaw

/-! What the full support of the Parisi measure gives, and the test function `tanh`. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace SpinGlass.Sph

variable {β : ℝ} {μ : ProbabilityMeasure Level} {Q : Level} {p : ℝ → Measure (ℝ × ℝ)}

theorem ae_le_top (hQ : IsGreatest (μ : Measure Level).support Q) :
    ∀ᵐ q : Level ∂(μ : Measure Level), (q : ℝ) ≤ Q := by
  filter_upwards [Measure.support_mem_ae (μ := (μ : Measure Level))] with q hq
  exact hQ.2 hq

/-! ### The function `tanh` -/

private lemma tanh_deriv (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have h : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  have hc := (Real.cosh_pos x).ne'
  rw [h]
  refine ((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc).congr_deriv ?_
  field_simp

private lemma tanh_cont : Continuous Real.tanh :=
  continuous_iff_continuousAt.mpr fun x => (tanh_deriv x).continuousAt

private lemma deriv_tanh : deriv Real.tanh = fun x => 1 - Real.tanh x ^ 2 :=
  funext fun x => (tanh_deriv x).deriv

private lemma tanh_sq (x : ℝ) : 0 ≤ 1 - Real.tanh x ^ 2 ∧ 1 - Real.tanh x ^ 2 ≤ 1 := by
  have h := (Real.abs_tanh_lt_one x).le
  have h2 : Real.tanh x ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h
  exact ⟨by linarith, by linarith [sq_nonneg (Real.tanh x)]⟩

theorem test_tanh : Test Real.tanh := by
  refine ⟨contDiff_one_iff_deriv.mpr ⟨fun x => (tanh_deriv x).differentiableAt, ?_⟩,
    Real.tanh_neg, 1, fun x => ?_⟩
  · rw [deriv_tanh]
    exact continuous_const.sub (tanh_cont.pow 2)
  · have h1 : (1 : ℝ) ≤ 1 * Real.exp (1 * |x|) := by
      rw [one_mul]; exact Real.one_le_exp (by positivity)
    refine ⟨(Real.abs_tanh_lt_one x).le.trans h1, ?_⟩
    rw [deriv_tanh, abs_of_nonneg (tanh_sq x).1]
    exact (tanh_sq x).2.trans h1

/-! ### A process -/

private lemma exists_model (C : Cited) (hβ : 0 < β) (μ : ProbabilityMeasure Level) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ) (X : ℝ → Ω → ℝ),
      IsProbabilityMeasure P ∧ Model β μ P W X := by
  obtain ⟨Ω, mΩ, P, W, hP, hW, hm, hc⟩ := exists_brownian
  obtain ⟨X, M⟩ := exists_flow C hβ μ hW hm hc
  exact ⟨Ω, mΩ, P, W, X, hP, M⟩

private lemma slope_cont (C : Cited) (hβ : 0 < β) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Continuous (slopeU β μ t) :=
  (contDiff_infty.mp ((C.solutionStability β hβ).1 μ t ht).1 1).continuous_deriv le_rfl

private lemma slope_abs (C : Cited) (hβ : 0 < β) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    |slopeU β μ t x| ≤ 1 := (((C.solutionStability β hβ).1 μ t ht).2.2 x).1

section Process
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ} {X : ℝ → Ω → ℝ}

private lemma tanh_integrable (M : Model β μ P W X) (t : ℝ) :
    Integrable (fun ω => Real.tanh (X t ω) ^ 2) P :=
  Integrable.of_bound ((tanh_cont.measurable.comp (M.measX t)).pow_const 2).aestronglyMeasurable 1
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      linarith [(tanh_sq (X t ω)).1])

/-- At time `0` the solution is `0`. -/
private lemma start (C : Cited) (hβ : 0 < β) (M : Model β μ P W X) :
    ∫ ω, slopeU β μ 0 (X 0 ω) ^ 2 ∂P = 0 := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine integral_eq_zero_of_ae ?_
  filter_upwards [M.brown.eval_zero_ae_eq_zero] with ω hω
  have h1 := (M.flow ω).2 0 h0
  simp only [Real.toNNReal_zero, hω, mul_zero, intervalIntegral.integral_same, add_zero] at h1
  have h2 := slopeU_odd C hβ μ h0 0
  rw [neg_zero] at h2
  have h3 : slopeU β μ 0 0 = 0 := by linarith
  simp [h1, h3]

/-- The martingale property of `u`, tested with its own earlier value. -/
private lemma slope_square (C : Cited) (hβ : 0 < β) (hμ : IsParisiMeasure β μ)
    (hQ : IsGreatest (μ : Measure Level).support Q) (M : Model β μ P W X) {s t : ℝ} (h0 : 0 ≤ s)
    (hst : s ≤ t) (h1 : t ≤ 1) :
    ∫ ω, slopeU β μ s (X s ω) * slopeU β μ t (X t ω) ∂P = ∫ ω, slopeU β μ s (X s ω) ^ 2 ∂P := by
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨h0.trans hst, h1⟩
  have hs : s ∈ Set.Icc (0 : ℝ) 1 := ⟨h0, hst.trans h1⟩
  have hc := ((C.scalarIdentities β hβ μ hμ Q hQ).2 Ω P W X M.brown M.measW M.solves).2.1 s t h0
    hst h1
  have hb {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
      Integrable (fun ω => slopeU β μ r (X r ω)) P :=
    Integrable.of_bound ((slope_cont C hβ hr).measurable.comp (M.measX r)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => slope_abs C hβ hr _)
  have hG : StronglyMeasurable[hist W s] fun ω => slopeU β μ s (X s ω) :=
    Measurable.stronglyMeasurable ((slope_cont C hβ hs).measurable.comp (M.adapted s hs))
  have hle : hist W s ≤ ‹MeasurableSpace Ω› := iSup_le fun r => (M.measW r).comap_le
  have hig : Integrable ((fun ω => slopeU β μ s (X s ω)) * fun ω => slopeU β μ t (X t ω)) P :=
    (hb ht).bdd_mul (c := 1) (hb hs).aestronglyMeasurable
      (Eventually.of_forall fun ω => slope_abs C hβ hs _)
  have h2 := condExp_mul_of_stronglyMeasurable_left (m := hist W s) (μ := P) hG hig (hb ht)
  have h3 := integral_condExp hle (μ := P)
    (f := (fun ω => slopeU β μ s (X s ω)) * fun ω => slopeU β μ t (X t ω))
  refine Eq.trans h3.symm ?_
  refine integral_congr_ae ?_
  filter_upwards [h2, hc] with ω e1 e2
  rw [e1, Pi.mul_apply, sq]
  exact congrArg (slopeU β μ s (X s ω) * ·) e2

end Process

theorem beta_gt_one (C : Cited) (hβ : 0 < β) (hμ : IsParisiMeasure β μ)
    (hQ : IsGreatest (μ : Measure Level).support Q) (hQ0 : 0 < (Q : ℝ)) : 1 < β := by
  by_contra hβ1
  rw [not_lt] at hβ1
  have hβ2 : β ^ 2 ≤ 1 := pow_le_one₀ hβ.le hβ1
  obtain ⟨Ω, mΩ, P, W, X, hP, M⟩ := exists_model C hβ μ
  have hS := C.scalarIdentities β hβ μ hμ Q hQ
  obtain ⟨hsup, -, hder⟩ := hS.2 Ω P W X M.brown M.measW M.solves
  have htanh := fun x => ((hS.1 Q le_rfl Q.2.2).2 x).2
  let Γ : ℝ → ℝ := fun t => ∫ ω, slopeU β μ t (X t ω) ^ 2 ∂P
  let Γ' : ℝ → ℝ := fun t => β ^ 2 * ∫ ω, curveV β μ t (X t ω) ^ 2 ∂P
  have hΓ' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt Γ (Γ' t) (Set.Icc 0 1) t := hder
  have hsub : Set.Icc 0 (Q : ℝ) ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc_right Q.2.2
  have hΓQ : Γ Q = Q := (hsup Q hQ.1).1
  have hΓ0 : Γ 0 = 0 := start C hβ M
  have hle : ∀ t ∈ Set.Icc (0 : ℝ) 1, Γ' t ≤ 1 := fun t ht => by
    have hV := fun x => (((C.solutionStability β hβ).1 μ t ht).2.2 x).2
    have h1 : ∫ ω, curveV β μ t (X t ω) ^ 2 ∂P ≤ ∫ _, (1 : ℝ) ∂P :=
      integral_mono_of_nonneg (Eventually.of_forall fun ω => sq_nonneg _) (integrable_const _)
        (Eventually.of_forall fun ω => pow_le_one₀ (hV _).1.le (hV _).2)
    have h0 : 0 ≤ ∫ ω, curveV β μ t (X t ω) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
    exact (mul_le_mul hβ2 h1 h0 zero_le_one).trans_eq (one_mul 1)
  -- `t - Γ t` increases from `0` to `0`
  have hmono : MonotoneOn (fun t => t - Γ t) (Set.Icc 0 (Q : ℝ)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (f' := fun t => 1 - Γ' t)
      (fun t ht => ?_) (fun t ht => ?_) fun t ht => ?_
    · exact ((hasDerivWithinAt_id t _).sub ((hΓ' t (hsub ht)).mono hsub)).continuousWithinAt
    · have ht' := interior_subset ht
      exact (hasDerivWithinAt_id t _).sub
        ((hΓ' t (hsub ht')).mono (interior_subset.trans hsub))
    · linarith [hle t (hsub (interior_subset ht))]
  have hid : ∀ t ∈ Set.Icc 0 (Q : ℝ), Γ t = t := fun t ht => by
    have h1 := hmono ⟨le_rfl, hQ0.le⟩ ht ht.1
    have h2 := hmono ht ⟨hQ0.le, le_rfl⟩ ht.2
    simp only [hΓ0, hΓQ] at h1 h2
    linarith
  have hQm : (Q : ℝ) ∈ Set.Icc 0 (Q : ℝ) := ⟨hQ0.le, le_rfl⟩
  have hone : Γ' Q = 1 :=
    (uniqueDiffOn_Icc hQ0 Q hQm).eq_deriv _ ((hΓ' Q (hsub hQm)).mono hsub)
      ((hasDerivWithinAt_id (Q : ℝ) _).congr hid (hid Q hQm))
  -- at `Q` the derivative is smaller
  have hslope : slopeU β μ Q = Real.tanh := funext htanh
  have hcurve (x : ℝ) : curveV β μ Q x = 1 - Real.tanh x ^ 2 := by
    rw [curveV, hslope, deriv_tanh]
  have h1 : ∫ ω, curveV β μ Q (X Q ω) ^ 2 ∂P ≤ 1 - Q := by
    calc ∫ ω, curveV β μ Q (X Q ω) ^ 2 ∂P ≤ ∫ ω, (1 - Real.tanh (X Q ω) ^ 2) ∂P := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun ω => sq_nonneg _)
            ((integrable_const _).sub (tanh_integrable M Q)) (Eventually.of_forall fun ω => ?_)
          simp only [hcurve]
          have := tanh_sq (X Q ω)
          rw [sq (1 - Real.tanh (X Q ω) ^ 2)]
          exact mul_le_of_le_one_left this.1 this.2
      _ = 1 - Γ Q := by
          rw [integral_sub (integrable_const _) (tanh_integrable M Q)]
          simp [Γ, hslope]
      _ = 1 - Q := by rw [hΓQ]
  have h0 : 0 ≤ ∫ ω, curveV β μ Q (X Q ω) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have h2 : Γ' Q ≤ 1 - Q := (mul_le_of_le_one_left h0 hβ2).trans h1
  linarith

/-- The density of the Parisi measure below its largest point. -/
private lemma density (C : Cited) (hβ : 0 < β) (hμ : IsParisiMeasure β μ)
    (hQ : IsGreatest (μ : Measure Level).support Q) (hQ0 : 0 < (Q : ℝ)) :
    (∀ s : Level, (s : ℝ) ≤ Q → s ∈ (μ : Measure Level).support) ∧
    ∃ (c : ℝ) (ρ : ℝ → ℝ), (∀ s ∈ Set.Icc 0 (Q : ℝ), 0 ≤ ρ s) ∧
      ContinuousOn ρ (Set.Icc 0 (Q : ℝ)) ∧ (μ : Measure Level).map (Subtype.val : Level → ℝ) =
        (volume.restrict (Set.Ico 0 (Q : ℝ))).withDensity (fun s => ENNReal.ofReal (ρ s)) +
          ENNReal.ofReal c • Measure.dirac (Q : ℝ) := by
  obtain ⟨q, c, ρ, -, -, -, -, h0, hc, hmap, hsupp⟩ :=
    C.fullSupport β (beta_gt_one C hβ hμ hQ hQ0) μ hμ
  have hq : q = Q := by
    have h1 : q ∈ (μ : Measure Level).support := by rw [hsupp]; exact le_refl (q : ℝ)
    have h2 := hQ.1
    rw [hsupp] at h2
    exact le_antisymm (hQ.2 h1) h2
  subst hq
  exact ⟨fun s hs => by rw [hsupp]; exact hs, c, ρ, h0, hc.continuousOn, hmap⟩

theorem cdf_continuousOn (C : Cited) (hβ : 0 < β) (hμ : IsParisiMeasure β μ)
    (hQ : IsGreatest (μ : Measure Level).support Q) (hQ0 : 0 < (Q : ℝ)) :
    ContinuousOn (cdf μ) (Set.Ico 0 (Q : ℝ)) := by
  obtain ⟨-, c, ρ, h0, hc, hmap⟩ := density C hβ hμ hQ hQ0
  have hi : IntegrableOn ρ (Set.Icc 0 (Q : ℝ)) := hc.integrableOn_Icc
  have hcont : ContinuousOn (fun s => ∫ v in (0 : ℝ)..s, ρ v) (Set.Icc 0 (Q : ℝ)) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := ρ) (a := 0)
      (b := (Q : ℝ)) (by rwa [Set.uIcc_of_le hQ0.le])
    rwa [Set.uIcc_of_le hQ0.le] at h
  refine (hcont.mono Set.Ico_subset_Icc_self).congr fun s hs => ?_
  have hsub : Set.Icc 0 s ⊆ Set.Icc 0 (Q : ℝ) := Set.Icc_subset_Icc_right hs.2.le
  have h1 : (μ : Measure Level) {q | (q : ℝ) ≤ s} =
      (μ : Measure Level).map (Subtype.val : Level → ℝ) (Set.Iic s) := by
    rw [Measure.map_apply measurable_subtype_coe measurableSet_Iic]; rfl
  have h2 : Set.Iic s ∩ Set.Ico 0 (Q : ℝ) = Set.Icc 0 s := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ico, Set.mem_Icc]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans_lt hs.2⟩⟩
  have h3 : (μ : Measure Level) {q | (q : ℝ) ≤ s} = ENNReal.ofReal (∫ v in Set.Icc 0 s, ρ v) := by
    rw [h1, hmap, Measure.add_apply, withDensity_apply _ measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, h2, Measure.smul_apply,
      Measure.dirac_apply' _ measurableSet_Iic,
      Set.indicator_of_notMem (by simpa using hs.2), smul_zero, add_zero,
      ofReal_integral_eq_lintegral_ofReal (hi.mono_set hsub)]
    exact (ae_restrict_iff' measurableSet_Icc).mpr
      (Eventually.of_forall fun v hv => h0 v (hsub hv))
  have h4 : 0 ≤ ∫ v in Set.Icc 0 s, ρ v :=
    setIntegral_nonneg measurableSet_Icc fun v hv => h0 v (hsub hv)
  rw [cdf, measureReal_def, h3, ENNReal.toReal_ofReal h4, integral_Icc_eq_integral_Ioc]
  exact (intervalIntegral.integral_of_le hs.1).symm

theorem tanh_cross (C : Cited) (hβ : 0 < β) (hμ : IsParisiMeasure β μ)
    (hQ : IsGreatest (μ : Measure Level).support Q) (hQ0 : 0 < (Q : ℝ))
    (hp : IsFieldLaw β μ Q p) {t : ℝ} (ht : t ∈ Set.Icc 0 (Q : ℝ)) :
    crossMean p Real.tanh t = t := by
  obtain ⟨Ω, mΩ, P, W, X, hP, M⟩ := exists_model C hβ μ
  have hS := C.scalarIdentities β hβ μ hμ Q hQ
  have htanh := fun x => ((hS.1 Q le_rfl Q.2.2).2 x).2
  have ht1 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans Q.2.2⟩
  have hmem := (density C hβ hμ hQ hQ0).1 ⟨t, ht1⟩ ht.2
  rw [cross_eq C hβ hμ hQ hp M ht test_tanh, corr]
  simp only [← htanh]
  rw [slope_square C hβ hμ hQ M ht.1 ht.2 Q.2.2]
  exact ((hS.2 Ω P W X M.brown M.measW M.solves).1 ⟨t, ht1⟩ hmem).1

theorem tanh_diag (C : Cited) (hβ : 0 < β) (hμ : IsParisiMeasure β μ)
    (hQ : IsGreatest (μ : Measure Level).support Q) (hQ0 : 0 < (Q : ℝ))
    (hp : IsFieldLaw β μ Q p) :
    Q * crossMean p Real.tanh Q - fieldMean β p Real.tanh Q =
      ∫ q, (q : ℝ) ^ 2 ∂(μ : Measure Level) := by
  obtain ⟨Ω, mΩ, P, W, X, hP, M⟩ := exists_model C hβ μ
  have htanh := fun x => (((C.scalarIdentities β hβ μ hμ Q hQ).1 Q le_rfl Q.2.2).2 x).2
  have hF := pair_facts C hβ hp M
  have hdiag {φ : ℝ × ℝ → ℝ} (hφ : Measurable φ) :
      ∫ z, φ z ∂p Q = ∫ ω, φ (X Q ω, X Q ω) ∂P := by
    have hm : Measurable fun x : ℝ => (x, x) := measurable_id.prodMk measurable_id
    have hc : Measurable fun x : ℝ => φ (x, x) := hφ.comp hm
    rw [hF.top, integral_map hm.aemeasurable hφ.aestronglyMeasurable,
      integral_map (M.measX Q).aemeasurable hc.aestronglyMeasurable]
  have mt := tanh_cont.measurable
  have h1 : crossMean p Real.tanh Q = ∫ ω, Real.tanh (X Q ω) ^ 2 ∂P := by
    rw [crossMean, hdiag (φ := fun z => Real.tanh z.1 * Real.tanh z.2)
      ((mt.comp measurable_fst).mul (mt.comp measurable_snd))]
    exact integral_congr_ae (Eventually.of_forall fun ω => (sq _).symm)
  have h2 : ∫ z, z.1 * Real.tanh z.2 ∂p Q = ∫ ω, X Q ω * Real.tanh (X Q ω) ∂P :=
    hdiag (measurable_fst.mul (mt.comp measurable_snd))
  have h3 : ∫ z, deriv Real.tanh z.2 ∂p Q = 1 - ∫ ω, Real.tanh (X Q ω) ^ 2 ∂P := by
    simp only [deriv_tanh]
    rw [hdiag (φ := fun z => 1 - Real.tanh z.2 ^ 2)
      (measurable_const.sub ((mt.comp measurable_snd).pow_const 2)),
      integral_sub (integrable_const _) (tanh_integrable M Q)]
    simp
  have hJ := (C.radialIdentity β hβ μ hμ Q hQ hQ0 Ω P W X M.brown M.solves _
    fun _ => rfl).2.2.2.2 Q le_rfl Q.2.2
  simp only [htanh, Real.artanh_tanh] at hJ
  have h4 : ∫ ω, X Q ω * Real.tanh (X Q ω) ∂P = ∫ ω, Real.tanh (X Q ω) * X Q ω ∂P :=
    integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)
  have hβ2 : β ^ 2 ≠ 0 := (pow_pos hβ 2).ne'
  rw [fieldMean, h1, h2, h3, h4]
  have h5 : ∫ ω, Real.tanh (X Q ω) * X Q ω ∂P =
      β ^ 2 * (Q - ∫ q, (q : ℝ) ^ 2 ∂(μ : Measure Level)) := by linarith
  rw [h5, inv_mul_cancel_left₀ hβ2]
  ring

end SpinGlass.Sph
