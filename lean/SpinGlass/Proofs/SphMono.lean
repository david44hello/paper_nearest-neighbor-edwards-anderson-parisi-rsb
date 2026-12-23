-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.SphModel

/-! The correlation with an increasing function increases in time. -/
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

private lemma hist_le (hm : ∀ t, Measurable (W t)) (s : ℝ) : hist W s ≤ ‹MeasurableSpace Ω› :=
  iSup_le fun r => (hm r).comap_le

private lemma hist_meas {t : ℝ≥0} {s : ℝ} (h : (t : ℝ) ≤ s) : Measurable[hist W s] (W t) :=
  (comap_measurable (W t)).mono
    (le_iSup (fun r : {r : ℝ≥0 // (r : ℝ) ≤ s} => MeasurableSpace.comap (W r) inferInstance)
      ⟨t, h⟩) le_rfl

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

/-- The martingale property of `u`, tested against the past. -/
private lemma slope_mart (C : Cited) (hβ : 0 < β) (hμ : IsParisiMeasure β μ) {Q : Level}
    (hQ : IsGreatest (μ : Measure Level).support Q) (M : Model β μ P W X) {s t : ℝ} (h0 : 0 ≤ s)
    (hst : s ≤ t) (h1 : t ≤ 1) {G : Ω → ℝ} (hG : Measurable[hist W s] G) (hGi : Integrable G P) :
    ∫ ω, slopeU β μ t (X t ω) * G ω ∂P = ∫ ω, slopeU β μ s (X s ω) * G ω ∂P := by
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨h0.trans hst, h1⟩
  have hc := ((C.scalarIdentities β hβ μ hμ Q hQ).2 Ω P W X M.brown M.measW M.solves).2.1 s t h0
    hst h1
  have hum := ((slope_cont (μ := μ) C hβ ht).measurable.comp (M.measX t)).aestronglyMeasurable
    (μ := P)
  have hub : ∀ᵐ ω ∂P, ‖slopeU β μ t (X t ω)‖ ≤ 1 :=
    Eventually.of_forall fun ω => slope_abs C hβ ht _
  have hi : Integrable (fun ω => slopeU β μ t (X t ω)) P := Integrable.of_bound hum 1 hub
  have hig : Integrable ((fun ω => slopeU β μ t (X t ω)) * G) P := hGi.bdd_mul hum hub
  have hle := hist_le M.measW s
  have h2 := condExp_mul_of_stronglyMeasurable_right (m := hist W s) (μ := P)
    hG.stronglyMeasurable hig hi
  have h3 : ∫ ω, (P[(fun ω => slopeU β μ t (X t ω)) * G | hist W s]) ω ∂P =
      ∫ ω, ((fun ω => slopeU β μ t (X t ω)) * G) ω ∂P := integral_condExp hle
  calc ∫ ω, slopeU β μ t (X t ω) * G ω ∂P
      = ∫ ω, (P[(fun ω => slopeU β μ t (X t ω)) * G | hist W s]) ω ∂P := h3.symm
    _ = ∫ ω, slopeU β μ s (X s ω) * G ω ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [h2, hc] with ω e1 e2
        rw [e1, Pi.mul_apply]
        exact congrArg (· * G ω) e2

private lemma noise_cov (hW : IsBrownianReal W P) (s t : ℝ≥0) :
    ∫ ω, W s ω * W t ω ∂P = (min s t : ℝ≥0) := by
  have h := hW.covariance_eval s t
  rw [covariance_eq_sub (hW.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
    (hW.isGaussianProcess.hasGaussianLaw_eval t).memLp_two, hW.integral_eval, zero_mul,
    sub_zero] at h
  exact h

private lemma same_pair (C : Cited) (hβ : 0 < β) (M : Model β μ P W X) {Ω' : Type}
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {W' : ℝ≥0 → Ω' → ℝ}
    {X' : ℝ → Ω' → ℝ} (M' : Model β μ P' W' X') {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    P.map (fun ω => (X s ω, X t ω)) = P'.map fun ω => (X' s ω, X' t ω) := by
  have hg (S : Finset (Unit × ℝ≥0)) : P.map (fun ω (z : S) => W z.1.2 ω) =
      P'.map fun ω (z : S) => W' z.1.2 ω :=
    gauss_same_law (T := Unit × ℝ≥0) (Z := fun z => W z.2) (Z' := fun z => W' z.2)
      (M.brown.isGaussianProcess.comp_right fun z : Unit × ℝ≥0 => z.2)
      (M'.brown.isGaussianProcess.comp_right fun z : Unit × ℝ≥0 => z.2)
      (fun z => M.brown.integral_eval z.2) (fun z => M'.brown.integral_eval z.2)
      (fun y z => by rw [noise_cov M.brown, noise_cov M'.brown]) S
  have h := solution_same_law C hβ (μ := μ) (I := Unit) (J := Fin 2) (W := fun _ => W)
    (W' := fun _ => W') (fun _ t => (M.measW t).aemeasurable) (fun _ t => (M'.measW t).aemeasurable)
    (fun _ => Eventually.of_forall M.contW) (fun _ => Eventually.of_forall M'.contW) hg
    (X := fun _ => X) (X' := fun _ => X') (fun _ => M.solves) (fun _ => M'.solves)
    ![((), s), ((), t)] (fun j => by fin_cases j <;> simpa)
  have hm : Measurable fun v : Fin 2 → ℝ => (v 0, v 1) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have h' := congrArg (Measure.map fun v : Fin 2 → ℝ => (v 0, v 1)) h
  rw [Measure.map_map hm (Measurable.of_eval fun j => M.measX _),
    Measure.map_map hm (Measurable.of_eval fun j => M'.measX _)] at h'
  exact h'

private def ins (a : Ω) (b : Fin 2 → Ω) : Fin 3 → Ω :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => Ω) 0).symm (a, b)

private lemma ins_zero (a : Ω) (b : Fin 2 → Ω) : ins a b 0 = a := by
  simp [ins]

private lemma ins_one (a : Ω) (b : Fin 2 → Ω) : ins a b 1 = b 0 := by
  simp only [ins, MeasurableEquiv.piFinSuccAbove_symm_apply]
  exact Fin.insertNth_apply_succAbove (α := fun _ : Fin 3 => Ω) 0 a b 0

private lemma ins_two (a : Ω) (b : Fin 2 → Ω) : ins a b 2 = b 1 := by
  simp only [ins, MeasurableEquiv.piFinSuccAbove_symm_apply]
  exact Fin.insertNth_apply_succAbove (α := fun _ : Fin 3 => Ω) 0 a b 1

private lemma ins_preserving : MeasurePreserving (fun z : Ω × (Fin 2 → Ω) => ins z.1 z.2)
    (P.prod (Measure.pi fun _ : Fin 2 => P)) (Measure.pi fun _ : Fin 3 => P) :=
  (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => P) 0).symm _

private lemma swap_first {A B : Ω → ℝ} {G : (Fin 3 → Ω) → ℝ}
    (hA : Integrable (fun ω => A (ω 0) * G ω) (Measure.pi fun _ : Fin 3 => P))
    (hB : Integrable (fun ω => B (ω 0) * G ω) (Measure.pi fun _ : Fin 3 => P))
    (hG : Integrable G (Measure.pi fun _ : Fin 3 => P))
    (h : ∀ b, Integrable (fun a => G (ins a b)) P →
      ∫ a, A a * G (ins a b) ∂P = ∫ a, B a * G (ins a b) ∂P) :
    ∫ ω, A (ω 0) * G ω ∂(Measure.pi fun _ : Fin 3 => P) =
      ∫ ω, B (ω 0) * G ω ∂(Measure.pi fun _ : Fin 3 => P) := by
  have he : MeasurableEmbedding fun z : Ω × (Fin 2 → Ω) => ins z.1 z.2 :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => Ω) 0).symm.measurableEmbedding
  have hp := ins_preserving (P := P)
  have kA : Integrable (fun z : Ω × (Fin 2 → Ω) => A (ins z.1 z.2 0) * G (ins z.1 z.2))
      (P.prod (Measure.pi fun _ : Fin 2 => P)) := (hp.integrable_comp_emb he).mpr hA
  have kB : Integrable (fun z : Ω × (Fin 2 → Ω) => B (ins z.1 z.2 0) * G (ins z.1 z.2))
      (P.prod (Measure.pi fun _ : Fin 2 => P)) := (hp.integrable_comp_emb he).mpr hB
  rw [← hp.integral_comp he fun ω => A (ω 0) * G ω, ← hp.integral_comp he fun ω => B (ω 0) * G ω,
    integral_prod_symm _ kA, integral_prod_symm _ kB]
  refine integral_congr_ae ?_
  filter_upwards [((hp.integrable_comp_emb he).mpr hG).prod_left_ae] with b hb
  simp only [ins_zero]
  exact h b hb

/-- The correlation is the same for all solutions driven by a Brownian motion. -/
private lemma corr_same (C : Cited) (hβ : 0 < β) (M : Model β μ P W X) {Ω' : Type}
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {W' : ℝ≥0 → Ω' → ℝ}
    {X' : ℝ → Ω' → ℝ} (M' : Model β μ P' W' X') {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) {f : ℝ → ℝ} (hf : Measurable f) :
    corr β μ P' X' t f s = corr β μ P X t f s := by
  have hm : Measurable fun z : ℝ × ℝ => slopeU β μ s z.1 * f z.2 :=
    ((slope_cont C hβ hs).measurable.comp measurable_fst).mul (hf.comp measurable_snd)
  have h := congrArg (fun m : Measure (ℝ × ℝ) => ∫ z, slopeU β μ s z.1 * f z.2 ∂m)
    (same_pair C hβ M M' hs ht)
  rw [integral_map ((M.measX s).prodMk (M.measX t)).aemeasurable hm.aestronglyMeasurable,
    integral_map ((M'.measX s).prodMk (M'.measX t)).aemeasurable hm.aestronglyMeasurable] at h
  exact h.symm

/-- The labels of the two processes: the second has fresh increments between `r` and `s`. -/
private def lab (b : Bool) : Fin 3 × Fin 3 × Fin 3 := bif b then (0, 1, 2) else (0, 0, 2)

/-- The pair of the two processes is exchangeable. -/
private lemma pair_swap (C : Cited) (hβ : 0 < β) (M : Model β μ P W X) {ρ σ : ℝ≥0} (hρσ : ρ ≤ σ)
    {Y : Bool → ℝ → (Fin 3 → Ω) → ℝ}
    (hY : ∀ b, Model β μ (Measure.pi fun _ : Fin 3 => P) (glue W ρ σ (lab b)) (Y b))
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (Measure.pi fun _ : Fin 3 => P).map (fun ω => (Y true s ω, Y false t ω)) =
      (Measure.pi fun _ : Fin 3 => P).map fun ω => (Y false s ω, Y true t ω) := by
  have hG := glue_gaussian M.brown ρ σ
  have hg (S : Finset (Bool × ℝ≥0)) :
      (Measure.pi fun _ : Fin 3 => P).map (fun ω (z : S) => glue W ρ σ (lab z.1.1) z.1.2 ω) =
      (Measure.pi fun _ : Fin 3 => P).map fun ω (z : S) => glue W ρ σ (lab !z.1.1) z.1.2 ω :=
    gauss_same_law (T := Bool × ℝ≥0) (Z := fun z => glue W ρ σ (lab z.1) z.2)
      (Z' := fun z => glue W ρ σ (lab !z.1) z.2)
      (hG.comp_right fun z : Bool × ℝ≥0 => (lab z.1, z.2))
      (hG.comp_right fun z : Bool × ℝ≥0 => (lab !z.1, z.2))
      (fun z => glue_mean M.brown ρ σ _ z.2) (fun z => glue_mean M.brown ρ σ _ z.2)
      (fun y z => by
        rw [glue_cov M.brown hρσ, glue_cov M.brown hρσ]
        obtain ⟨y, y'⟩ := y
        obtain ⟨z, z'⟩ := z
        cases y <;> cases z <;> simp [lab]) S
  have h := solution_same_law C hβ (μ := μ) (I := Bool) (J := Fin 2)
    (W := fun b => glue W ρ σ (lab b)) (W' := fun b => glue W ρ σ (lab !b))
    (fun b t => ((hY b).measW t).aemeasurable) (fun b t => ((hY !b).measW t).aemeasurable)
    (fun b => Eventually.of_forall (hY b).contW) (fun b => Eventually.of_forall (hY !b).contW) hg
    (X := Y) (X' := fun b => Y !b) (fun b => (hY b).solves) (fun b => (hY !b).solves)
    ![(true, s), (false, t)] (fun j => by fin_cases j <;> simpa)
  have hm : Measurable fun v : Fin 2 → ℝ => (v 0, v 1) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have h' := congrArg (Measure.map fun v : Fin 2 → ℝ => (v 0, v 1)) h
  rw [Measure.map_map hm (Measurable.of_eval fun j => (hY _).measX _),
    Measure.map_map hm (Measurable.of_eval fun j => (hY !_).measX _)] at h'
  exact h'

/-- For fixed other coordinates the second solution depends on the past up to `r` only. -/
private lemma section_meas (C : Cited) (hβ : 0 < β) {r : ℝ} (hr : 0 ≤ r) {σ : ℝ≥0}
    {Y : ℝ → (Fin 3 → Ω) → ℝ}
    (hY : Model β μ (Measure.pi fun _ : Fin 3 => P) (glue W r.toNNReal σ (0, 1, 2)) Y)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (b : Fin 2 → Ω) :
    Measurable[hist W r] fun a => Y t (ins a b) := by
  obtain ⟨g, hg, hlim⟩ := flow_approx (drift_ok C hβ μ) ht
  have hl := fun a => hlim _ _ (continuousOn_const.mul
    ((hY.contW (ins a b)).comp continuous_real_toNNReal).continuousOn) (hY.flow (ins a b))
  refine @measurable_of_tendsto_metrizable Ω ℝ (hist W r) _ _ _ _ _ _ (fun N => ?_)
    (tendsto_pi_nhds.mpr hl)
  refine (hg N).measurable.comp ?_
  refine @Measurable.of_eval _ _ _ (hist W r) _ _ fun k => ?_
  simp only [glue, ins_zero, ins_one, ins_two]
  refine Measurable.const_mul ?_ β
  refine Measurable.add_const (Measurable.add_const (hist_meas ?_) _) _
  calc ((min _ r.toNNReal : ℝ≥0) : ℝ) ≤ (r.toNNReal : ℝ≥0) := by exact_mod_cast min_le_right _ _
    _ = r := Real.coe_toNNReal r hr

variable {Q : Level}

theorem corr_mono (C : Cited) (hβ : 0 < β) (hμ : IsParisiMeasure β μ)
    (hQ : IsGreatest (μ : Measure Level).support Q) (M : Model β μ P W X) {f : ℝ → ℝ}
    (hf : Test f) (hm : Monotone f) : MonotoneOn (corr β μ P X Q f) (Set.Icc 0 (Q : ℝ)) := by
  intro r hr s hs hrs
  have hQI : (Q : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Q.2
  have hrI : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.trans hQI.2⟩
  have hsI : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hQI.2⟩
  have hρσ : r.toNNReal ≤ s.toNNReal := Real.toNNReal_le_toNNReal hrs
  have hY (b : Bool) : ∃ Y, Model β μ (Measure.pi fun _ : Fin 3 => P)
      (glue W r.toNNReal s.toNNReal (lab b)) Y := by
    obtain ⟨h1, h2, h3⟩ := glue_brownian M.brown M.measW M.contW hρσ (lab b)
    exact exists_flow C hβ μ h1 h2 h3
  choose Y hY using hY
  have hfm : Measurable f := hf.1.continuous.measurable
  have hd := drift_ok C hβ μ
  -- before `s` the first process is the given one, before `r` the second one, too
  have ea (ω : Fin 3 → Ω) : Y false s ω = X s (ω 0) := by
    have h := flow_dist hd ((hY false).flow ω) (M.flow (ω 0)) hsI (ε := 0) fun t ht => by
      have : min t.toNNReal s.toNNReal = t.toNNReal := min_eq_left (Real.toNNReal_le_toNNReal ht.2)
      simp [glue, lab, this]
    have := h s ⟨hs.1, le_rfl⟩
    rw [zero_mul] at this
    exact sub_eq_zero.mp (abs_nonpos_iff.mp this)
  have eb (ω : Fin 3 → Ω) : Y true r ω = X r (ω 0) := by
    have h := flow_dist hd ((hY true).flow ω) (M.flow (ω 0)) hrI (ε := 0) fun t ht => by
      have h1 : min t.toNNReal s.toNNReal = t.toNNReal :=
        min_eq_left (Real.toNNReal_le_toNNReal (ht.2.trans hrs))
      have h2 : min t.toNNReal r.toNNReal = t.toNNReal := min_eq_left (Real.toNNReal_le_toNNReal ht.2)
      simp [glue, lab, h1, h2]
    have := h r ⟨hr.1, le_rfl⟩
    rw [zero_mul] at this
    exact sub_eq_zero.mp (abs_nonpos_iff.mp this)
  -- after `s` both have the same increments of the noise
  have hz (b b' : Bool) (ω : Fin 3 → Ω) : ∀ v ∈ Set.Icc s 1,
      β * glue W r.toNNReal s.toNNReal (lab b') v.toNNReal ω -
        β * glue W r.toNNReal s.toNNReal (lab b') s.toNNReal ω =
      β * glue W r.toNNReal s.toNNReal (lab b) v.toNNReal ω -
        β * glue W r.toNNReal s.toNNReal (lab b) s.toNNReal ω := by
    intro v hv
    have h1 : s.toNNReal ≤ v.toNNReal := Real.toNNReal_le_toNNReal hv.1
    have h2 := hρσ.trans h1
    have h3 (b : Bool) : (lab b).2.2 = 2 := by cases b <;> rfl
    simp only [glue, min_eq_right h1, min_eq_right h2, min_eq_right hρσ, min_self, h3]
    ring
  have hord (b b' : Bool) (ω : Fin 3 → Ω) (h : Y b s ω ≤ Y b' s ω) : Y b Q ω ≤ Y b' Q ω :=
    flow_order hd ((hY b).flow ω) ((hY b').flow ω) hsI (hz b b' ω) h Q ⟨hs.2, hQI.2⟩
  have hum : Monotone (slopeU β μ s) := fun x y hxy => by
    have h2 : ContDiff ℝ 2 (Phi β μ s) :=
      contDiff_infty.mp ((C.solutionStability β hβ).1 μ s hsI).1 2
    exact monotone_of_deriv_nonneg (h2.differentiable_deriv_two : Differentiable ℝ (deriv (Phi β μ s)))
      (fun x => (((C.solutionStability β hβ).1 μ s hsI).2.2 x).2.1.le) hxy
  have hpos (ω : Fin 3 → Ω) : 0 ≤ (slopeU β μ s (Y false s ω) - slopeU β μ s (Y true s ω)) *
      (f (Y false Q ω) - f (Y true Q ω)) := by
    rcases le_total (Y false s ω) (Y true s ω) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hum h))
        (sub_nonpos.mpr (hm (hord false true ω h)))
    · exact mul_nonneg (sub_nonneg.mpr (hum h)) (sub_nonneg.mpr (hm (hord true false ω h)))
  -- integrability
  have hfi (b : Bool) : Integrable (fun ω => f (Y b Q ω)) (Measure.pi fun _ : Fin 3 => P) :=
    (test_memLp C hβ (hY b) hQI hf).integrable one_le_two
  have hi {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {Z : (Fin 3 → Ω) → ℝ} (hZ : Measurable Z) (b : Bool) :
      Integrable (fun ω => slopeU β μ t (Z ω) * f (Y b Q ω)) (Measure.pi fun _ : Fin 3 => P) :=
    (hfi b).bdd_mul ((slope_cont C hβ ht).measurable.comp hZ).aestronglyMeasurable
      (Eventually.of_forall fun ω => slope_abs C hβ ht _)
  have m0 (t : ℝ) : Measurable fun ω : Fin 3 → Ω => X t (ω 0) :=
    (M.measX t).comp (measurable_pi_apply 0)
  -- the four correlations
  have c1 (b : Bool) : ∫ ω, slopeU β μ s (Y b s ω) * f (Y b Q ω) ∂(Measure.pi fun _ : Fin 3 => P) =
      corr β μ P X Q f s := corr_same C hβ M (hY b) hsI hQI hfm
  have c2 : ∫ ω, slopeU β μ s (Y true s ω) * f (Y false Q ω) ∂(Measure.pi fun _ : Fin 3 => P) =
      ∫ ω, slopeU β μ s (Y false s ω) * f (Y true Q ω) ∂(Measure.pi fun _ : Fin 3 => P) := by
    have hmz : Measurable fun z : ℝ × ℝ => slopeU β μ s z.1 * f z.2 :=
      ((slope_cont C hβ hsI).measurable.comp measurable_fst).mul (hfm.comp measurable_snd)
    have h := congrArg (fun m : Measure (ℝ × ℝ) => ∫ z, slopeU β μ s z.1 * f z.2 ∂m)
      (pair_swap C hβ M hρσ hY hsI hQI)
    simp only at h
    rwa [integral_map (((hY _).measX s).prodMk ((hY _).measX Q)).aemeasurable hmz.aestronglyMeasurable,
      integral_map (((hY _).measX s).prodMk ((hY _).measX Q)).aemeasurable hmz.aestronglyMeasurable] at h
  have c3 : ∫ ω, slopeU β μ s (Y false s ω) * f (Y true Q ω) ∂(Measure.pi fun _ : Fin 3 => P) =
      corr β μ P X Q f r := by
    simp only [ea]
    have h := swap_first (P := P) (A := fun a => slopeU β μ s (X s a))
      (B := fun a => slopeU β μ r (X r a)) (G := fun ω => f (Y true Q ω)) (hi hsI (m0 s) true)
      (hi hrI (m0 r) true) (hfi true) fun b hb =>
        slope_mart C hβ hμ hQ M hr.1 hrs hsI.2 (hfm.comp (section_meas C hβ hr.1 (hY true) hQI b)) hb
    rw [h, ← corr_same C hβ M (hY true) hrI hQI hfm]
    simp only [corr, eb]
  have i1 := hi hsI ((hY false).measX s) false
  have i2 := hi hsI ((hY false).measX s) true
  have i3 := hi hsI ((hY true).measX s) false
  have i4 := hi hsI ((hY true).measX s) true
  have h : 0 ≤ ∫ ω, (slopeU β μ s (Y false s ω) - slopeU β μ s (Y true s ω)) *
      (f (Y false Q ω) - f (Y true Q ω)) ∂(Measure.pi fun _ : Fin 3 => P) :=
    integral_nonneg fun ω => hpos ω
  have e : ∫ ω, (slopeU β μ s (Y false s ω) - slopeU β μ s (Y true s ω)) *
      (f (Y false Q ω) - f (Y true Q ω)) ∂(Measure.pi fun _ : Fin 3 => P) =
      (∫ ω, slopeU β μ s (Y false s ω) * f (Y false Q ω) ∂(Measure.pi fun _ : Fin 3 => P) -
        ∫ ω, slopeU β μ s (Y false s ω) * f (Y true Q ω) ∂(Measure.pi fun _ : Fin 3 => P)) -
      (∫ ω, slopeU β μ s (Y true s ω) * f (Y false Q ω) ∂(Measure.pi fun _ : Fin 3 => P) -
        ∫ ω, slopeU β μ s (Y true s ω) * f (Y true Q ω) ∂(Measure.pi fun _ : Fin 3 => P)) := by
    rw [← integral_sub i1 i2, ← integral_sub i3 i4]
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun ω => ?_))
      (integral_sub (i1.sub i2) (i3.sub i4))
    simp only [Pi.sub_apply]
    ring
  rw [e, c1, c1, c2, c3] at h
  linarith

end SpinGlass.Sph
