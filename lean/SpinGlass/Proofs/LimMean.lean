-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimNetMean
public import SpinGlass.Proofs.LimPass
public import SpinGlass.Proofs.LimExp

/-! The mean of the field times the magnetization in the limit. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Cav

variable {β : ℝ} {μ : ProbabilityMeasure Level} {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁]
  [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁]
  [IsProbabilityMeasure P₂] {G : Ω₁ → ProbabilityMeasure Hil} {Y : Ω₂ → Hil → ℝ}
  {G' : Ω₁ × Ω₂ → ProbabilityMeasure Hil}

/-! ### The Gaussian mean -/

private theorem exp_mean (t : ℝ) : Integrable (fun x => Real.exp (t * x)) (gaussianReal 0 1) ∧
    ∫ x, Real.exp (t * x) ∂gaussianReal 0 1 = Real.exp (t ^ 2 / 2) := by
  refine ⟨integrable_exp_mul_gaussianReal t, ?_⟩
  have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) t
  simpa [mgf] using h

/-- `∫ x exp (t x) = t exp (t²/2)`. -/
private theorem id_exp_mean (t : ℝ) : Integrable (fun x => x * Real.exp (t * x)) (gaussianReal 0 1) ∧
    ∫ x, x * Real.exp (t * x) ∂gaussianReal 0 1 = t * Real.exp (t ^ 2 / 2) := by
  have hint : interior (integrableExpSet (fun x : ℝ => x) (gaussianReal 0 1)) = Set.univ := by
    have : integrableExpSet (fun x : ℝ => x) (gaussianReal 0 1) = Set.univ :=
      Set.eq_univ_of_forall fun s => integrable_exp_mul_gaussianReal s
    rw [this, interior_univ]
  have h1 := hasDerivAt_mgf (X := fun x : ℝ => x) (μ := gaussianReal 0 1) (t := t)
    (by rw [hint]; trivial)
  have h2 : mgf (fun x : ℝ => x) (gaussianReal 0 1) = fun s => Real.exp (s ^ 2 / 2) := by
    rw [mgf_fun_id_gaussianReal]; funext s; simp
  rw [h2] at h1
  have h3 : HasDerivAt (fun s : ℝ => Real.exp (s ^ 2 / 2)) (Real.exp (t ^ 2 / 2) * t) t := by
    have h4 := ((hasDerivAt_pow 2 t).div_const 2).exp
    convert h4 using 1
    simp
  constructor
  · have h5 := integrable_pow_mul_exp_of_mem_interior_integrableExpSet (X := fun x : ℝ => x)
      (μ := gaussianReal 0 1) (v := t) (by rw [hint]; trivial) 1
    simpa using h5
  · rw [h1.unique h3, mul_comm]

/-- The smeared function `x sinh x`. -/
private theorem smear_xsinh (y : Hil → ℝ) {v : Hil} (hv : ‖v‖ ≤ 1) :
    smear β y (fun x => x * Real.sinh x) v =
      weight β y v * (y v * Real.tanh (y v) + β ^ 2 * (1 - ‖v‖ ^ 2)) := by
  set s := β * Real.sqrt (1 - ‖v‖ ^ 2) with hs
  have hs2 : s ^ 2 = β ^ 2 * (1 - ‖v‖ ^ 2) := by
    rw [hs, mul_pow, Real.sq_sqrt (by nlinarith [norm_nonneg v])]
  obtain ⟨i1, e1⟩ := exp_mean s
  obtain ⟨i2, e2⟩ := exp_mean (-s)
  obtain ⟨i3, e3⟩ := id_exp_mean s
  obtain ⟨i4, e4⟩ := id_exp_mean (-s)
  set a := y v
  have hpt : ∀ x : ℝ, (a + s * x) * Real.sinh (a + s * x) =
      (Real.exp a / 2 * a) * Real.exp (s * x) + (Real.exp a / 2 * s) * (x * Real.exp (s * x)) -
        ((Real.exp (-a) / 2 * a) * Real.exp (-s * x) +
          (Real.exp (-a) / 2 * s) * (x * Real.exp (-s * x))) := fun x => by
    rw [Real.sinh_eq, Real.exp_add, show -(a + s * x) = -a + -s * x by ring, Real.exp_add]
    ring
  unfold smear
  rw [← hs]
  change ∫ x, (a + s * x) * Real.sinh (a + s * x) ∂gaussianReal 0 1 = _
  simp only [hpt]
  have j1 := (i1.const_mul (Real.exp a / 2 * a)).add (i3.const_mul (Real.exp a / 2 * s))
  have j2 := (i2.const_mul (Real.exp (-a) / 2 * a)).add (i4.const_mul (Real.exp (-a) / 2 * s))
  have h1 : ∫ x, ((Real.exp a / 2 * a) * Real.exp (s * x) +
      (Real.exp a / 2 * s) * (x * Real.exp (s * x)) - ((Real.exp (-a) / 2 * a) * Real.exp (-s * x) +
        (Real.exp (-a) / 2 * s) * (x * Real.exp (-s * x)))) ∂gaussianReal 0 1 =
      ((Real.exp a / 2 * a) * Real.exp (s ^ 2 / 2) +
        (Real.exp a / 2 * s) * (s * Real.exp (s ^ 2 / 2))) -
      ((Real.exp (-a) / 2 * a) * Real.exp ((-s) ^ 2 / 2) +
        (Real.exp (-a) / 2 * s) * (-s * Real.exp ((-s) ^ 2 / 2))) := by
    refine (integral_sub j1 j2).trans ?_
    congr 1
    · refine (integral_add (i1.const_mul _) (i3.const_mul _)).trans ?_
      rw [integral_const_mul, integral_const_mul, e1, e3]
    · refine (integral_add (i2.const_mul _) (i4.const_mul _)).trans ?_
      rw [integral_const_mul, integral_const_mul, e2, e4]
  have h2 : Real.cosh a * Real.tanh a = Real.sinh a := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact mul_div_cancel₀ _ (Real.cosh_pos a).ne'
  rw [h1, weight, ← hs2, neg_sq]
  calc _ = Real.exp (s ^ 2 / 2) * (a * Real.sinh a + s ^ 2 * Real.cosh a) := by
        rw [Real.sinh_eq, Real.cosh_eq]; ring
    _ = _ := by rw [← h2]; ring

/-! ### The identity -/

theorem mean_limit (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ) {N : ℕ → Network}
    (hN : diffuse N) (hc : Cavity β P₁ P₂ G Y G') (h : CavityLimit β N P₁ P₂ G Y) :
    ∫ z, Y z.1.2 (z.2 0) * mag Y z 0 ∂sampled (P₁.prod P₂) G' = β ^ 2 *
      (∫ z, ‖z.2 0‖ ^ 2 ∂sampled (P₁.prod P₂) G' - ∫ q, (q : ℝ) ^ 2 ∂(μ : Measure Level)) := by
  have hprob := Sph.sampled_prob (P := P₁.prod P₂) hc.measG'
  have hφ : ∀ _a : Fin 1, Growth 2 fun x => x * Real.sinh x := fun _ => by
    refine ⟨continuous_id.mul Real.continuous_sinh, fun x => ?_⟩
    have h1 : |x| ≤ Real.exp |x| := by linarith [Real.add_one_le_exp |x|]
    have h2 : |Real.sinh x| ≤ Real.exp |x| := by
      rw [Real.sinh_eq, abs_le]
      have h3 := Real.exp_le_exp.mpr (le_abs_self x)
      have h4 := Real.exp_le_exp.mpr (neg_le_abs x)
      constructor <;> linarith [Real.exp_pos x, Real.exp_pos (-x)]
    rw [abs_mul]
    calc _ ≤ Real.exp |x| * Real.exp |x| := mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (2 * |x|) := by rw [← Real.exp_add]; ring_nf
      _ ≤ _ := by linarith [Real.exp_pos (2 * |x|)]
  have h1 := h 1 2 1 two_pos.le _ hφ (fun _ => 1) continuous_const fun _ => by simp
  -- the finite side
  have h2 : ∀ m, rootMean (N m) (fun o u g => (∑ σ : Fin 1 → Spin (N m),
      gibbsN β (N m) (mask (N m) u g) σ * (1 * ∏ a, fieldAt β (N m) u g (σ a) *
        Real.sinh (fieldAt β (N m) u g (σ a)))) / partZ β (N m) u g ^ 1) =
      rootMean (N m) fun _ u g =>
        ∑ σ, gibbs β (N m) g σ * (signVal (σ u) * fieldAt β (N m) u g σ) := fun m => by
    unfold rootMean
    refine congrArg (avg (N m)) (funext fun o => Finset.sum_congr rfl fun u _ => ?_)
    refine congrArg _ (integral_congr_ae (Eventually.of_forall fun g => ?_))
    beta_reduce
    rw [remove_field, pow_one, ← (Equiv.funUnique (Fin 1) (Spin (N m))).sum_comp]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [gibbsN]
  have h3 := tendsto_nhds_unique (h1.congr h2) (field_limit C hβ hμ hN)
  -- the limit side as a mean over one sample
  let F : Ω₁ × Ω₂ → (Fin 1 → Hil) → ℝ := fun w v =>
    Y w.2 (v 0) * Real.tanh (Y w.2 (v 0)) + β ^ 2 * (1 - ‖v 0‖ ^ 2)
  have hY0 : Measurable fun x : (Ω₁ × Ω₂) × (Fin 1 → Hil) => Y x.1.2 (x.2 0) :=
    hc.field.meas.comp ((measurable_snd.comp measurable_fst).prodMk
      ((measurable_pi_apply 0).comp measurable_snd))
  have hF : Measurable (Function.uncurry F) :=
    (hY0.mul (continuous_tanh.measurable.comp hY0)).add (measurable_const.mul
      (measurable_const.sub (((measurable_pi_apply 0).comp measurable_snd).norm.pow_const 2)))
  have hYm := measurable_mag (Ω₁ := Ω₁) hc.field.meas 0
  have hYz : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => Y z.1.2 (z.2 0) :=
    hc.field.meas.comp ((measurable_snd.comp measurable_fst).prodMk
      ((measurable_pi_apply 0).comp measurable_snd))
  have hi1 : Integrable (fun z => Y z.1.2 (z.2 0) * mag Y z 0) (sampled (P₁.prod P₂) G') := by
    refine (sample_exp hc 1).mono' (hYz.mul hYm).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, one_mul]
    calc _ ≤ |Y z.1.2 (z.2 0)| * 1 := mul_le_mul_of_nonneg_left (abs_mag_le z 0) (abs_nonneg _)
      _ ≤ _ := by linarith [Real.add_one_le_exp |Y z.1.2 (z.2 0)|]
  have hi2 : Integrable (fun z => ‖z.2 0‖ ^ 2) (sampled (P₁.prod P₂) G') := by
    refine Integrable.of_bound (((measurable_pi_apply 0).comp
      measurable_snd).norm.pow_const 2).aestronglyMeasurable 1 ?_
    filter_upwards [cavity_ball hc] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [hz 0, norm_nonneg (z.2 0)]
  have hi3 : Integrable (fun z => β ^ 2 * (1 - ‖z.2 0‖ ^ 2)) (sampled (P₁.prod P₂) G') :=
    ((integrable_const 1).sub hi2).const_mul _
  have h4 := sampled_eq hc hF (hi1.add hi3)
  have h5 : ∫ w, (∫ v : Fin 1 → Hil, (∏ a, weight β (Y w.2) (v a)) * F w v
      ∂Measure.pi fun _ => (G w.1 : Measure Hil)) /
        (∫ v, weight β (Y w.2) v ∂(G w.1 : Measure Hil)) ^ 1 ∂P₁.prod P₂ =
      ∫ w, (∫ v : Fin 1 → Hil, 1 * ∏ a, smear β (Y w.2) (fun x => x * Real.sinh x) (v a)
        ∂Measure.pi fun _ => (G w.1 : Measure Hil)) /
          (∫ v, weight β (Y w.2) v ∂(G w.1 : Measure Hil)) ^ 1 ∂P₁.prod P₂ := by
    refine integral_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hc.ball] with w hw
    congr 1
    refine integral_congr_ae ?_
    have h6 := (measurePreserving_eval (fun _ : Fin 1 => (G w.1 : Measure Hil))
      0).quasiMeasurePreserving.ae hw
    filter_upwards [h6] with v hv
    rw [one_mul, Fin.prod_univ_one, Fin.prod_univ_one, smear_xsinh _ hv]
  have h7 : ∫ z, F z.1 (fun k => z.2 k) ∂sampled (P₁.prod P₂) G' =
      ∫ z, Y z.1.2 (z.2 0) * mag Y z 0 ∂sampled (P₁.prod P₂) G' +
        β ^ 2 * (1 - ∫ z, ‖z.2 0‖ ^ 2 ∂sampled (P₁.prod P₂) G') := by
    refine (integral_add hi1 hi3).trans ?_
    rw [integral_const_mul, integral_sub (integrable_const 1) hi2]
    simp
  rw [h7] at h4
  have h8 := h4.trans (h5.trans h3)
  linarith

end SpinGlass.Cav
