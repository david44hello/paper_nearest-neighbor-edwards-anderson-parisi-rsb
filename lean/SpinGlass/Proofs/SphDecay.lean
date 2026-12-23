-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.SphTail
public import SpinGlass.Proofs.SphTilt

/-! Exponential moments of the endpoint, with and without the factor `1 - u(r,X_r)`. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace SpinGlass.Sph

variable {β : ℝ} {μ : ProbabilityMeasure Level} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} {X : ℝ → Ω → ℝ}


variable {Q : Level}

/-! ### The change of measure with the density `exp (θ β W_Q)` -/
namespace Weight

theorem cdf_mem (s : ℝ) : cdf μ s ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

theorem cdf_meas : Measurable (cdf μ) :=
  Monotone.measurable fun _ _ h => measureReal_mono fun _ hq => le_trans hq h

theorem slope_cont (C : Cited) (hβ : 0 < β) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Continuous (slopeU β μ t) :=
  (contDiff_infty.mp ((C.solutionStability β hβ).1 μ t ht).1 1).continuous_deriv le_rfl

theorem slope_abs (C : Cited) (hβ : 0 < β) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    |slopeU β μ t x| ≤ 1 := (((C.solutionStability β hβ).1 μ t ht).2.2 x).1

/-- The time, moved into `[0,1]`. -/
def clamp (s : ℝ) : ℝ := Set.projIcc (0 : ℝ) 1 zero_le_one s

theorem clamp_mem (s : ℝ) : clamp s ∈ Set.Icc (0 : ℝ) 1 := (Set.projIcc _ _ _ s).2

theorem clamp_eq {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : clamp s = s := by
  rw [clamp, Set.projIcc_of_mem _ hs]

theorem clamp_cont : Continuous clamp := continuous_subtype_val.comp continuous_projIcc

theorem slope_path (C : Cited) (hβ : 0 < β) (M : Model β μ P W X) (ω : Ω) :
    Continuous fun s => slopeU β μ (clamp s) (X (clamp s) ω) := by
  have hX : Continuous fun s => X (clamp s) ω :=
    (M.flow ω).1.comp_continuous clamp_cont clamp_mem
  have := ((C.solutionStability β hβ).2.1 μ 1 le_rfl).comp_continuous (clamp_cont.prodMk hX)
    fun s => ⟨clamp_mem s, Set.mem_univ _⟩
  refine this.congr fun s => ?_
  simp only [Function.comp_apply, iteratedDeriv_one, slopeU]

/-- The rate at which the exponent falls behind its largest value. -/
def rate (β : ℝ) (μ : ProbabilityMeasure Level) (X : ℝ → Ω → ℝ) (θ s : ℝ) (ω : Ω) : ℝ :=
  θ * β ^ 2 * (cdf μ s * (1 - slopeU β μ (clamp s) (X (clamp s) ω)))

/-- The integral of the rate up to time `s`. -/
def loss (β : ℝ) (μ : ProbabilityMeasure Level) (X : ℝ → Ω → ℝ) (θ s : ℝ) (ω : Ω) : ℝ :=
  ∫ v in (0 : ℝ)..s, rate β μ X θ v ω

theorem rate_meas (C : Cited) (hβ : 0 < β) (M : Model β μ P W X) (θ : ℝ) :
    Measurable (Function.uncurry (rate β μ X θ)) := by
  have h : Measurable fun z : ℝ × Ω => slopeU β μ (clamp z.1) (X (clamp z.1) z.2) :=
    measurable_uncurry_of_continuous_of_measurable
      (u := fun s ω => slopeU β μ (clamp s) (X (clamp s) ω)) (slope_path C hβ M)
      fun s => (slope_cont C hβ (clamp_mem s)).measurable.comp (M.measX _)
  exact ((cdf_meas.comp measurable_fst).mul (measurable_const.sub h)).const_mul _

theorem rate_nonneg (C : Cited) (hβ : 0 < β) {θ : ℝ} (hθ : 0 ≤ θ) (s : ℝ) (ω : Ω) :
    0 ≤ rate β μ X θ s ω := by
  have h := (abs_le.mp (slope_abs (μ := μ) C hβ (clamp_mem s) (X (clamp s) ω))).2
  exact mul_nonneg (by positivity) (mul_nonneg (cdf_mem s).1 (by linarith))

theorem rate_le_slope (C : Cited) (hβ : 0 < β) {θ : ℝ} (hθ : 0 ≤ θ) (s : ℝ) (ω : Ω) :
    rate β μ X θ s ω ≤ θ * β ^ 2 * (1 - slopeU β μ (clamp s) (X (clamp s) ω)) := by
  have h := (abs_le.mp (slope_abs (μ := μ) C hβ (clamp_mem s) (X (clamp s) ω))).2
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by linarith) (cdf_mem s).2)
    (by positivity)

theorem rate_bdd (C : Cited) (hβ : 0 < β) {θ : ℝ} (hθ : 0 ≤ θ) (s : ℝ) (ω : Ω) :
    ‖rate β μ X θ s ω‖ ≤ θ * β ^ 2 * 2 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (rate_nonneg C hβ hθ s ω)]
  have h := (abs_le.mp (slope_abs (μ := μ) C hβ (clamp_mem s) (X (clamp s) ω))).1
  exact (rate_le_slope C hβ hθ s ω).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

theorem rate_interval (C : Cited) (hβ : 0 < β) (M : Model β μ P W X) {θ : ℝ} (hθ : 0 ≤ θ)
    (ω : Ω) (a b : ℝ) : IntervalIntegrable (fun s => rate β μ X θ s ω) volume a b :=
  (intervalIntegrable_const (c := θ * β ^ 2 * 2)).mono_fun
    ((rate_meas C hβ M θ).comp measurable_prodMk_right).aestronglyMeasurable
    (Eventually.of_forall fun s => (rate_bdd C hβ hθ s ω).trans (le_abs_self _))

theorem loss_nonneg (C : Cited) (hβ : 0 < β) {θ : ℝ} (hθ : 0 ≤ θ) {s : ℝ} (hs : 0 ≤ s) (ω : Ω) :
    0 ≤ loss β μ X θ s ω :=
  intervalIntegral.integral_nonneg_of_forall hs fun v => rate_nonneg C hβ hθ v ω

theorem interval_meas {Ω' : Type} {m : MeasurableSpace Ω'} {n : ℝ → Ω' → ℝ}
    (hn : Measurable (Function.uncurry n)) (a b : ℝ) : Measurable fun ω => ∫ v in a..b, n v ω := by
  simp only [intervalIntegral]
  have h (ν : Measure ℝ) [SFinite ν] : Measurable fun ω => ∫ v, n v ω ∂ν :=
    (StronglyMeasurable.integral_prod_left hn.stronglyMeasurable).measurable
  exact (h _).sub (h _)

theorem loss_meas (C : Cited) (hβ : 0 < β) (M : Model β μ P W X) (θ s : ℝ) :
    Measurable (loss β μ X θ s) := interval_meas (rate_meas C hβ M θ) 0 s

theorem drift_interval (C : Cited) (hβ : 0 < β) (M : Model β μ P W X) (ω : Ω) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun s => drift β μ s (X s ω)) volume a b := by
  have hd := drift_ok C hβ μ
  have hI : IntegrableOn (fun s => drift β μ s (X s ω)) (Set.Icc 0 1) :=
    Integrable.of_bound (hd.meas _ (M.flow ω).1) (β ^ 2)
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun s hs => hd.bound s hs _))
  exact (hI.mono_set (Set.uIcc_subset_Icc ha hb)).intervalIntegrable

/-- The exponent at the endpoint. -/
theorem endpoint (C : Cited) (hβ : 0 < β) (M : Model β μ P W X) (θ : ℝ) (ω : Ω) :
    θ * X Q ω = θ * β * W (Q : ℝ).toNNReal ω + θ * β ^ 2 * (∫ s in (0 : ℝ)..Q, cdf μ s) -
      loss β μ X θ Q ω := by
  have hQ1 : (Q : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Q.2
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 := (M.flow ω).2 Q hQ1
  have hc : IntervalIntegrable (cdf μ) volume 0 Q :=
    (Monotone.intervalIntegrable fun _ _ h => measureReal_mono fun _ hq => le_trans hq h)
  have h2 : loss β μ X θ Q ω = θ * β ^ 2 * (∫ s in (0 : ℝ)..Q, cdf μ s) -
      θ * ∫ s in (0 : ℝ)..Q, drift β μ s (X s ω) := by
    rw [loss, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hc.const_mul _) ((drift_interval C hβ M ω h0 hQ1).const_mul _)]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hQ1.1] at hs
    simp only [rate, drift, clamp_eq ⟨hs.1, hs.2.trans hQ1.2⟩]
    ring
  simp only at h1
  rw [h2, h1]
  ring

theorem exp_noise (hW : IsBrownianReal W P) (t : ℝ≥0) (c : ℝ) :
    Integrable (fun ω => Real.exp (c * W t ω)) P := by
  have h := integrable_exp_mul_gaussianReal (μ := 0) (v := t) c
  rw [← (hW.hasLaw_eval t).map_eq] at h
  exact h.comp_aemeasurable (hW.hasLaw_eval t).aemeasurable

theorem exp_noise_mean (hW : IsBrownianReal W P) (t : ℝ≥0) (c : ℝ) :
    ∫ ω, Real.exp (c * W t ω) ∂P = Real.exp (c ^ 2 * t / 2) := by
  have h := mgf_gaussianReal (hW.hasLaw_eval t) c
  rw [mgf] at h
  rw [h]
  congr 1
  ring

/-- The law with the density proportional to `exp (θ β W_Q)`. -/
abbrev tilt (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ) (β : ℝ) (Q : Level) (θ : ℝ) : Measure Ω :=
  P.tilted fun ω => θ * β * W (Q : ℝ).toNNReal ω

/-- The Brownian motion under `tilt`. -/
def noise (W : ℝ≥0 → Ω → ℝ) (β : ℝ) (Q : Level) (θ : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  W t ω - θ * β * (min t (Q : ℝ).toNNReal : ℝ≥0)

theorem tilt_prob (M : Model β μ P W X) (θ : ℝ) : IsProbabilityMeasure (tilt P W β Q θ) :=
  isProbabilityMeasure_tilted (exp_noise M.brown _ _)

theorem tilt_ae {p : Ω → Prop} (h : ∀ᵐ ω ∂P, p ω) (θ : ℝ) : ∀ᵐ ω ∂tilt P W β Q θ, p ω :=
  (tilted_absolutelyContinuous P _).ae_le h

theorem noise_brownian (M : Model β μ P W X) (θ : ℝ) :
    IsBrownianReal (noise W β Q θ) (tilt P W β Q θ) :=
  tilt_brownian M.brown M.measW (θ * β) (Q : ℝ).toNNReal

theorem weight_eq (C : Cited) (hβ : 0 < β) (M : Model β μ P W X) (θ : ℝ) (ξ : Ω → ℝ) :
    ∫ ω, ξ ω * Real.exp (θ * X Q ω) ∂P =
      amp β μ Q θ * ∫ ω, ξ ω * Real.exp (-loss β μ X θ Q ω) ∂tilt P W β Q θ := by
  rw [integral_tilted, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  have hz := exp_noise_mean M.brown (Q : ℝ).toNNReal (θ * β)
  rw [Real.coe_toNNReal _ Q.2.1] at hz
  simp only [smul_eq_mul]
  rw [hz, endpoint C hβ M θ ω, amp, ← Real.exp_sub]
  have e : Real.exp (θ * β * W (Q : ℝ).toNNReal ω + θ * β ^ 2 * (∫ s in (0 : ℝ)..Q, cdf μ s) -
      loss β μ X θ Q ω) = Real.exp (θ ^ 2 * β ^ 2 * Q / 2 + θ * β ^ 2 * ∫ s in (0 : ℝ)..Q, cdf μ s) *
      (Real.exp (θ * β * W (Q : ℝ).toNNReal ω - (θ * β) ^ 2 * Q / 2) *
        Real.exp (-loss β μ X θ Q ω)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [e]
  ring

/-- The process stays near the line `θ β² t` plus noise. -/
theorem position (C : Cited) (hβ : 0 < β) (M : Model β μ P W X) (θ : ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (Q : ℝ)) (ω : Ω) :
    |X t ω - (β * noise W β Q θ t.toNNReal ω + θ * β ^ 2 * t)| ≤ β ^ 2 := by
  have ht1 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans Q.2.2⟩
  have h2 := (M.flow ω).2 t ht1
  have h3 : ‖∫ s in (0 : ℝ)..t, drift β μ s (X s ω)‖ ≤ β ^ 2 * |t - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [Set.uIoc_of_le ht.1] at hs
    exact (drift_ok C hβ μ).bound s ⟨hs.1.le, hs.2.trans ht1.2⟩ _
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at h3
  have hm : ((min t.toNNReal (Q : ℝ).toNNReal : ℝ≥0) : ℝ) = t := by
    rw [min_eq_left (Real.toNNReal_le_toNNReal ht.2), Real.coe_toNNReal _ ht.1]
  have e : X t ω - (β * noise W β Q θ t.toNNReal ω + θ * β ^ 2 * t) =
      ∫ s in (0 : ℝ)..t, drift β μ s (X s ω) := by
    simp only at h2
    rw [noise, hm, h2]
    ring
  rw [e]
  exact h3.trans (mul_le_of_le_one_right (sq_nonneg β) ht1.2)

theorem exp_X_le (C : Cited) (hβ : 0 < β) (M : Model β μ P W X) (θ : ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (Q : ℝ)) (ω : Ω) :
    Real.exp (-2 * X t ω) ≤ Real.exp (2 * β ^ 2) * Real.exp (-(2 * β ^ 2 * θ * t)) *
      Real.exp (-2 * β * noise W β Q θ t.toNNReal ω) := by
  rw [← Real.exp_add, ← Real.exp_add]
  have h := (abs_le.mp (position C hβ M θ ht ω)).1
  exact Real.exp_le_exp.mpr (by linarith)

theorem exp_X_mean (C : Cited) (hβ : 0 < β) (M : Model β μ P W X) (θ : ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (Q : ℝ)) :
    Integrable (fun ω => Real.exp (-2 * X t ω)) (tilt P W β Q θ) ∧
    ∫ ω, Real.exp (-2 * X t ω) ∂tilt P W β Q θ ≤
      Real.exp (4 * β ^ 2) * Real.exp (-(2 * β ^ 2 * θ * t)) := by
  have hp := tilt_prob (Q := Q) M θ
  have hi := (exp_noise (noise_brownian (Q := Q) M θ) t.toNNReal (-2 * β)).const_mul
    (Real.exp (2 * β ^ 2) * Real.exp (-(2 * β ^ 2 * θ * t)))
  have h1 : Integrable (fun ω => Real.exp (-2 * X t ω)) (tilt P W β Q θ) :=
    hi.mono' (Real.measurable_exp.comp ((M.measX t).const_mul _)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, Real.abs_exp]; exact exp_X_le C hβ M θ ht ω)
  refine ⟨h1, (integral_mono h1 hi fun ω => exp_X_le C hβ M θ ht ω).trans ?_⟩
  rw [integral_const_mul, exp_noise_mean (noise_brownian (Q := Q) M θ), Real.coe_toNNReal _ ht.1,
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have : β ^ 2 * t ≤ β ^ 2 := mul_le_of_le_one_right (sq_nonneg β) (ht.2.trans Q.2.2)
  nlinarith

/-- An exponential integral over an interval. -/
theorem exp_tail {κ a b r q : ℝ} (hκ : 0 < κ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hrq : r ≤ q) :
    ∫ s in r..q, Real.exp (-(κ * s)) * (a * (s - r) + b) ≤
      Real.exp (-(κ * r)) * (b / κ + a / κ ^ 2) := by
  have hd (s : ℝ) : HasDerivAt
      (fun s => -(Real.exp (-(κ * s)) * ((a * (s - r) + b) / κ + a / κ ^ 2)))
      (Real.exp (-(κ * s)) * (a * (s - r) + b)) s := by
    have h1 : HasDerivAt (fun s => Real.exp (-(κ * s))) (Real.exp (-(κ * s)) * (-(κ * 1))) s :=
      ((hasDerivAt_id' s).const_mul κ).neg.exp
    have h2 : HasDerivAt (fun s => (a * (s - r) + b) / κ + a / κ ^ 2) (a * 1 / κ) s :=
      (((((hasDerivAt_id' s).sub_const r).const_mul a).add_const b).div_const κ).add_const _
    refine (h1.mul h2).neg.congr_deriv ?_
    field_simp
    ring
  have hc : Continuous fun s => Real.exp (-(κ * s)) * (a * (s - r) + b) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hc.intervalIntegrable _ _)]
  have h1 : 0 ≤ Real.exp (-(κ * q)) * ((a * (q - r) + b) / κ + a / κ ^ 2) := by
    have : 0 ≤ q - r := sub_nonneg.mpr hrq
    positivity
  have e : Real.exp (-(κ * r)) * ((a * (r - r) + b) / κ + a / κ ^ 2) =
      Real.exp (-(κ * r)) * (b / κ + a / κ ^ 2) := by rw [sub_self, mul_zero, zero_add]
  linarith

/-- The mean loss is bounded, uniformly in `θ`. -/
theorem loss_mean (C : Cited) (hβ : 0 < β) (M : Model β μ P W X) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hu : ∀ t ∈ Set.Icc 0 (Q : ℝ), ∀ᵐ ω ∂P, 1 - slopeU β μ t (X t ω) ≤ C₀ * Real.exp (-2 * X t ω))
    {θ : ℝ} (hθ : 0 < θ) : Integrable (loss β μ X θ Q) (tilt P W β Q θ) ∧
    ∫ ω, loss β μ X θ Q ω ∂tilt P W β Q θ ≤ C₀ * Real.exp (4 * β ^ 2) / 2 := by
  have hp := tilt_prob (Q := Q) M θ
  have hQ0 : (0 : ℝ) ≤ Q := Q.2.1
  have : IsFiniteMeasure (volume.restrict (Set.uIoc 0 (Q : ℝ))) := by
    rw [Set.uIoc_of_le hQ0]; infer_instance
  have hk : Integrable (Function.uncurry (rate β μ X θ))
      ((volume.restrict (Set.uIoc 0 (Q : ℝ))).prod (tilt P W β Q θ)) :=
    Integrable.of_bound (rate_meas C hβ M θ).aestronglyMeasurable (θ * β ^ 2 * 2)
      (Eventually.of_forall fun z => rate_bdd C hβ hθ.le z.1 z.2)
  have hli : Integrable (loss β μ X θ Q) (tilt P W β Q θ) := by
    refine Integrable.of_bound (loss_meas C hβ M θ Q).aestronglyMeasurable
      (θ * β ^ 2 * 2 * |(Q : ℝ) - 0|) (Eventually.of_forall fun ω => ?_)
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => rate_bdd C hβ hθ.le s ω
  refine ⟨hli, ?_⟩
  have hs : ∫ ω, loss β μ X θ Q ω ∂tilt P W β Q θ =
      ∫ s in (0 : ℝ)..Q, ∫ ω, rate β μ X θ s ω ∂tilt P W β Q θ :=
    (intervalIntegral_integral_swap hk).symm
  have hκ : 0 < 2 * β ^ 2 * θ := by positivity
  have hc : Continuous fun s : ℝ => θ * β ^ 2 * (C₀ * Real.exp (4 * β ^ 2)) *
      (Real.exp (-(2 * β ^ 2 * θ * s)) * (0 * (s - 0) + 1)) := by fun_prop
  rw [hs]
  calc ∫ s in (0 : ℝ)..Q, ∫ ω, rate β μ X θ s ω ∂tilt P W β Q θ
      ≤ ∫ s in (0 : ℝ)..Q, θ * β ^ 2 * (C₀ * Real.exp (4 * β ^ 2)) *
          (Real.exp (-(2 * β ^ 2 * θ * s)) * (0 * (s - 0) + 1)) := by
        refine intervalIntegral.integral_mono_on hQ0
          (intervalIntegrable_iff.mpr hk.integral_prod_left) (hc.intervalIntegrable _ _)
          fun s hs => ?_
        have hs1 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans Q.2.2⟩
        obtain ⟨h1, h2⟩ := exp_X_mean C hβ M θ hs
        have h3 : ∫ ω, rate β μ X θ s ω ∂tilt P W β Q θ ≤
            ∫ ω, θ * β ^ 2 * C₀ * Real.exp (-2 * X s ω) ∂tilt P W β Q θ := by
          refine integral_mono_ae (Integrable.of_bound
            ((rate_meas C hβ M θ).comp measurable_prodMk_left).aestronglyMeasurable
            (θ * β ^ 2 * 2) (Eventually.of_forall fun ω => rate_bdd C hβ hθ.le s ω))
            (h1.const_mul _) ?_
          filter_upwards [tilt_ae (hu s hs) θ] with ω hω
          have h4 := rate_le_slope (μ := μ) (X := X) C hβ hθ.le s ω
          rw [clamp_eq hs1] at h4
          rw [mul_assoc]
          exact h4.trans (mul_le_mul_of_nonneg_left hω (by positivity))
        rw [integral_const_mul] at h3
        calc _ ≤ θ * β ^ 2 * C₀ * ∫ ω, Real.exp (-2 * X s ω) ∂tilt P W β Q θ := h3
          _ ≤ θ * β ^ 2 * C₀ * (Real.exp (4 * β ^ 2) * Real.exp (-(2 * β ^ 2 * θ * s))) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = _ := by ring
    _ ≤ θ * β ^ 2 * (C₀ * Real.exp (4 * β ^ 2)) *
          (Real.exp (-(2 * β ^ 2 * θ * 0)) * (1 / (2 * β ^ 2 * θ) + 0 / (2 * β ^ 2 * θ) ^ 2)) := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (exp_tail hκ le_rfl zero_le_one hQ0) (by positivity)
    _ = C₀ * Real.exp (4 * β ^ 2) / 2 := by
        rw [mul_zero, neg_zero, Real.exp_zero]
        field_simp
        ring

/-- A Gaussian variable is not positive with probability at least one half. -/
theorem half (hW : IsBrownianReal W P) (hm : ∀ t, Measurable (W t)) (t : ℝ≥0) :
    1 / 2 ≤ P.real {ω | W t ω ≤ 0} := by
  have h1 := (hW.hasLaw_eval t).map_eq
  have h2 : P.map (fun ω => -W t ω) = gaussianReal 0 t := by
    have := gaussianReal_map_neg (μ := 0) (v := t)
    rw [← h1, Measure.map_map measurable_neg (hm t), neg_zero] at this
    exact this
  have hn : Measurable fun ω => -W t ω := (hm t).neg
  have h3 : P {ω | W t ω ≤ 0} = P {ω | 0 ≤ W t ω} := by
    have a1 : P {ω | W t ω ≤ 0} = gaussianReal 0 t (Set.Iic 0) := by
      rw [← h1, Measure.map_apply (hm t) measurableSet_Iic]; rfl
    have a2 : P {ω | 0 ≤ W t ω} = gaussianReal 0 t (Set.Iic 0) := by
      rw [← h2, Measure.map_apply hn measurableSet_Iic]
      congr 1
      ext ω
      simp
    rw [a1, a2]
  have h4 : (1 : ℝ) ≤ P.real {ω | W t ω ≤ 0} + P.real {ω | 0 ≤ W t ω} := by
    rw [← probReal_univ (μ := P)]
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro ω _
    exact le_total (W t ω) 0
  have h5 : P.real {ω | 0 ≤ W t ω} = P.real {ω | W t ω ≤ 0} := by
    simp only [measureReal_def, h3]
  linarith

/-- Small loss and small noise have a probability bounded below. -/
theorem good_event (C : Cited) (hβ : 0 < β) (M : Model β μ P W X) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hu : ∀ t ∈ Set.Icc 0 (Q : ℝ), ∀ᵐ ω ∂P, 1 - slopeU β μ t (X t ω) ≤ C₀ * Real.exp (-2 * X t ω))
    {θ : ℝ} (hθ : 0 < θ) (t : ℝ≥0) :
    MeasurableSet {ω | loss β μ X θ Q ω < 2 * (C₀ * Real.exp (4 * β ^ 2)) ∧ noise W β Q θ t ω ≤ 0} ∧
    1 / 4 ≤ (tilt P W β Q θ).real
      {ω | loss β μ X θ Q ω < 2 * (C₀ * Real.exp (4 * β ^ 2)) ∧ noise W β Q θ t ω ≤ 0} := by
  have hp := tilt_prob (Q := Q) M θ
  have hnm : Measurable (noise W β Q θ t) := (M.measW t).sub_const _
  obtain ⟨h1, h2⟩ := loss_mean C hβ M hC₀ hu hθ
  have hm := loss_meas C hβ M θ Q
  have hM := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω => loss_nonneg (μ := μ) (X := X) C hβ hθ.le Q.2.1 ω) h1
    (2 * (C₀ * Real.exp (4 * β ^ 2)))
  have hpos : 0 < C₀ * Real.exp (4 * β ^ 2) := by positivity
  have h3 : (tilt P W β Q θ).real {ω | 2 * (C₀ * Real.exp (4 * β ^ 2)) ≤ loss β μ X θ Q ω} ≤
      1 / 4 := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have h4 := half (noise_brownian (Q := Q) M θ) (fun t => (M.measW t).sub_const _) t
  refine ⟨(measurableSet_lt hm measurable_const).inter (measurableSet_le hnm measurable_const), ?_⟩
  have h5 : (tilt P W β Q θ).real {ω | noise W β Q θ t ω ≤ 0} ≤ (tilt P W β Q θ).real
      {ω | loss β μ X θ Q ω < 2 * (C₀ * Real.exp (4 * β ^ 2)) ∧ noise W β Q θ t ω ≤ 0} +
      (tilt P W β Q θ).real {ω | 2 * (C₀ * Real.exp (4 * β ^ 2)) ≤ loss β μ X θ Q ω} := by
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro ω hω
    rcases lt_or_ge (loss β μ X θ Q ω) (2 * (C₀ * Real.exp (4 * β ^ 2))) with h | h
    · exact Or.inl ⟨h, hω⟩
    · exact Or.inr h
  linarith

theorem event_le {T : Measure Ω} [IsFiniteMeasure T] {A : Set Ω} (hA : MeasurableSet A)
    {φ : Ω → ℝ} (hφ : Integrable φ T) (h0 : 0 ≤ᵐ[T] φ) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ᵐ ω ∂T, ω ∈ A → c ≤ φ ω) (hT : 1 / 4 ≤ T.real A) : c / 4 ≤ ∫ ω, φ ω ∂T := by
  have h1 : ∫ ω, A.indicator (fun _ => c) ω ∂T ≤ ∫ ω, φ ω ∂T := by
    refine integral_mono_ae ((integrable_const c).indicator hA) hφ ?_
    filter_upwards [h0, hc] with ω h0 hc
    by_cases h : ω ∈ A
    · rw [Set.indicator_of_mem h]; exact hc h
    · rw [Set.indicator_of_notMem h]; exact h0
  rw [integral_indicator_const c hA, smul_eq_mul] at h1
  nlinarith

end Weight

open Weight

/-- The size of `u` along the process under the exponential weight. -/
theorem decay_bounds (C : Cited) (hβ : 0 < β) (hμ : IsParisiMeasure β μ)
    (hQ : IsGreatest (μ : Measure Level).support Q) (M : Model β μ P W X) :
    ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ θ : ℝ, 1 ≤ θ →
      c * amp β μ Q θ ≤ ∫ ω, Real.exp (θ * X Q ω) ∂P ∧
      ∫ ω, Real.exp (θ * X Q ω) ∂P ≤ D * amp β μ Q θ ∧ ∀ r ∈ Set.Icc 0 (Q : ℝ),
        c * amp β μ Q θ * Real.exp (-(2 * β ^ 2 * θ * r)) ≤
          ∫ ω, (1 - slopeU β μ r (X r ω)) * Real.exp (θ * X Q ω) ∂P ∧
        ∫ ω, (1 - slopeU β μ r (X r ω)) * Real.exp (θ * X Q ω) ∂P ≤
          D * amp β μ Q θ * Real.exp (-(2 * β ^ 2 * θ * r)) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, ht⟩ := tail_bounds C hβ hμ hQ M
  have hu : ∀ t ∈ Set.Icc 0 (Q : ℝ), ∀ᵐ ω ∂P,
      1 - slopeU β μ t (X t ω) ≤ C₀ * Real.exp (-2 * X t ω) :=
    fun t h => (ht t h).mono fun ω h => h.2
  let m : ℝ := 2 * (C₀ * Real.exp (4 * β ^ 2))
  let c₁ : ℝ := Real.exp (-m) / 4
  let c₂ : ℝ := c₀ * Real.exp (-2 * β ^ 2 - m) / 4
  let D : ℝ := max 1 (C₀ * Real.exp (4 * β ^ 2))
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  refine ⟨min c₁ c₂, D, lt_min hc₁ hc₂, lt_max_of_lt_left one_pos, fun θ hθ => ?_⟩
  have hθ0 : 0 < θ := one_pos.trans_le hθ
  have hamp : 0 < amp β μ Q θ := Real.exp_pos _
  have hp := tilt_prob (Q := Q) M θ
  have hLm := loss_meas C hβ M θ Q
  have hL1 (ω : Ω) : Real.exp (-loss β μ X θ Q ω) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (loss_nonneg C hβ hθ0.le Q.2.1 ω))
  have hLi : Integrable (fun ω => Real.exp (-loss β μ X θ Q ω)) (tilt P W β Q θ) :=
    Integrable.of_bound (Real.measurable_exp.comp hLm.neg).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, Real.abs_exp]; exact hL1 ω)
  have h1 := weight_eq (Q := Q) C hβ M θ fun _ => 1
  simp only [one_mul] at h1
  refine ⟨?_, ?_, fun r hr => ?_⟩
  · rw [h1, mul_comm]
    refine mul_le_mul_of_nonneg_left ((min_le_left _ _).trans ?_) hamp.le
    obtain ⟨hA, hT⟩ := good_event C hβ M hC₀ hu hθ0 0
    refine event_le hA hLi (Eventually.of_forall fun ω => (Real.exp_pos _).le) (Real.exp_pos _).le
      (Eventually.of_forall fun ω hω => Real.exp_le_exp.mpr ?_) hT
    exact neg_le_neg hω.1.le
  · rw [h1, mul_comm]
    refine mul_le_mul_of_nonneg_right ((?_ : _ ≤ (1 : ℝ)).trans (le_max_left _ _)) hamp.le
    calc _ ≤ ∫ _, (1 : ℝ) ∂tilt P W β Q θ := integral_mono hLi (integrable_const _) hL1
      _ = 1 := by simp
  · have hr1 : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.trans Q.2.2⟩
    have h2 := weight_eq (Q := Q) C hβ M θ fun ω => 1 - slopeU β μ r (X r ω)
    have hu0 (ω : Ω) : 0 ≤ 1 - slopeU β μ r (X r ω) := by
      linarith [(abs_le.mp (slope_abs (μ := μ) C hβ hr1 (X r ω))).2]
    have hu2 (ω : Ω) : 1 - slopeU β μ r (X r ω) ≤ 2 := by
      linarith [(abs_le.mp (slope_abs (μ := μ) C hβ hr1 (X r ω))).1]
    have hum : Measurable fun ω => 1 - slopeU β μ r (X r ω) :=
      measurable_const.sub ((slope_cont C hβ hr1).measurable.comp (M.measX r))
    have hi : Integrable (fun ω => (1 - slopeU β μ r (X r ω)) * Real.exp (-loss β μ X θ Q ω))
        (tilt P W β Q θ) := hLi.bdd_mul (c := 2) hum.aestronglyMeasurable
          (Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hu0 ω)]; exact hu2 ω)
    have htT := tilt_ae (W := W) (β := β) (Q := Q) (ht r hr) θ
    rw [h2]
    constructor
    · have hexp : 0 < Real.exp (-(2 * β ^ 2 * θ * r)) := Real.exp_pos _
      have key : c₂ * Real.exp (-(2 * β ^ 2 * θ * r)) ≤
          ∫ ω, (1 - slopeU β μ r (X r ω)) * Real.exp (-loss β μ X θ Q ω) ∂tilt P W β Q θ := by
        obtain ⟨hA, hT⟩ := good_event C hβ M hC₀ hu hθ0 r.toNNReal
        have e : c₂ * Real.exp (-(2 * β ^ 2 * θ * r)) =
            c₀ * Real.exp (-2 * β ^ 2 - (2 * β ^ 2 * θ * r)) * Real.exp (-m) / 4 := by
          have : Real.exp (-2 * β ^ 2 - m) * Real.exp (-(2 * β ^ 2 * θ * r)) =
              Real.exp (-2 * β ^ 2 - (2 * β ^ 2 * θ * r)) * Real.exp (-m) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          linear_combination (c₀ / 4) * this
        rw [e]
        refine event_le hA hi (Eventually.of_forall fun ω =>
          mul_nonneg (hu0 ω) (Real.exp_pos _).le) (by positivity) ?_ hT
        filter_upwards [htT] with ω hω hωA
        refine mul_le_mul ?_ (Real.exp_le_exp.mpr (neg_le_neg hωA.1.le)) (Real.exp_pos _).le (hu0 ω)
        refine (mul_le_mul_of_nonneg_left ?_ hc₀.le).trans hω.1
        have hpos := (abs_le.mp (position C hβ M θ hr ω)).2
        have hn : β * noise W β Q θ r.toNNReal ω ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ.le hωA.2
        refine le_min (Real.exp_le_one_iff.mpr ?_) (Real.exp_le_exp.mpr (by linarith))
        have : 0 ≤ 2 * β ^ 2 * θ * r := by have := hr.1; positivity
        nlinarith [sq_nonneg β]
      calc min c₁ c₂ * amp β μ Q θ * Real.exp (-(2 * β ^ 2 * θ * r))
          ≤ c₂ * amp β μ Q θ * Real.exp (-(2 * β ^ 2 * θ * r)) := by
            gcongr; exact min_le_right _ _
        _ = amp β μ Q θ * (c₂ * Real.exp (-(2 * β ^ 2 * θ * r))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left key hamp.le
    · obtain ⟨g1, g2⟩ := exp_X_mean C hβ M θ hr
      have key : ∫ ω, (1 - slopeU β μ r (X r ω)) * Real.exp (-loss β μ X θ Q ω) ∂tilt P W β Q θ ≤
          C₀ * (Real.exp (4 * β ^ 2) * Real.exp (-(2 * β ^ 2 * θ * r))) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left g2 hC₀.le)
        rw [← integral_const_mul]
        refine integral_mono_ae hi (g1.const_mul _) ?_
        filter_upwards [htT] with ω hω
        exact (mul_le_of_le_one_right (hu0 ω) (hL1 ω)).trans hω.2
      calc _ ≤ amp β μ Q θ * (C₀ * (Real.exp (4 * β ^ 2) * Real.exp (-(2 * β ^ 2 * θ * r)))) :=
            mul_le_mul_of_nonneg_left key hamp.le
        _ = C₀ * Real.exp (4 * β ^ 2) * amp β μ Q θ * Real.exp (-(2 * β ^ 2 * θ * r)) := by ring
        _ ≤ D * amp β μ Q θ * Real.exp (-(2 * β ^ 2 * θ * r)) := by
            gcongr; exact le_max_right _ _

end SpinGlass.Sph
