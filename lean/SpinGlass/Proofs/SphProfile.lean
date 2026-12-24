-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.SphDecay
public import SpinGlass.Proofs.SphNoise
public import SpinGlass.Proofs.SphMono
public import SpinGlass.Proofs.SphDefect
public import SpinGlass.Proofs.SphLimit
public import SpinGlass.Proofs.SphFull

/-! The profile of hyperbolic sines. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Sph

section process

variable {β : ℝ} {μ : ProbabilityMeasure Level} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} {X : ℝ → Ω → ℝ}

private lemma slope_cont (C : Cited) (hβ : 0 < β) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Continuous (slopeU β μ t) :=
  (contDiff_infty.mp ((C.solutionStability β hβ).1 μ t ht).1 1).continuous_deriv le_rfl

private lemma slope_abs (C : Cited) (hβ : 0 < β) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    |slopeU β μ t x| ≤ 1 := (((C.solutionStability β hβ).1 μ t ht).2.2 x).1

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

private lemma noise_memLp (hW : IsBrownianReal W P) (t s : ℝ≥0) :
    MemLp (fun ω => W t ω - W s ω) 2 P :=
  hW.isGaussianProcess.hasGaussianLaw_fun_sub.memLp_two

private lemma expo_memLp (C : Cited) (hβ : 0 < β) (M : Model β μ P W X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (θ : ℝ) : MemLp (fun ω => Real.exp (θ * X t ω)) 2 P := by
  have hm (a : ℝ) : AEStronglyMeasurable (fun ω => Real.exp (a * X t ω)) P :=
    (Real.measurable_exp.comp ((M.measX t).const_mul _)).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq (hm θ)).mpr ?_
  have e (ω : Ω) : Real.exp (θ * X t ω) ^ 2 = Real.exp (2 * θ * X t ω) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  simp only [e]
  refine (exp_moment C hβ M ht |2 * θ|).mono' (hm _) (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp, ← abs_mul]
  exact le_abs_self _

/-- The moments of the endpoint under the hyperbolic sine. -/
private lemma sinh_moments (C : Cited) (hβ : 0 < β) (M : Model β μ P W X) {q r : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) (θ : ℝ) :
    (∫ ω, slopeU β μ r (X r ω) * Real.sinh (θ * X q ω) ∂P =
      1 / 2 * ((∫ ω, Real.exp (θ * X q ω) ∂P + ∫ ω, Real.exp (θ * -X q ω) ∂P) -
        (∫ ω, (1 - slopeU β μ r (X r ω)) * Real.exp (θ * X q ω) ∂P +
          ∫ ω, (1 - slopeU β μ r (-X r ω)) * Real.exp (θ * -X q ω) ∂P))) ∧
    (∫ ω, (W q.toNNReal ω - W r.toNNReal ω) * Real.sinh (θ * X q ω) ∂P =
      1 / 2 * (∫ ω, (W q.toNNReal ω - W r.toNNReal ω) * Real.exp (θ * X q ω) ∂P +
        ∫ ω, (-W q.toNNReal ω - -W r.toNNReal ω) * Real.exp (θ * -X q ω) ∂P)) ∧
    ∫ ω, Real.cosh (θ * X q ω) ∂P =
      1 / 2 * (∫ ω, Real.exp (θ * X q ω) ∂P + ∫ ω, Real.exp (θ * -X q ω) ∂P) := by
  have hen (ω : Ω) : θ * -X q ω = -θ * X q ω := by ring
  simp only [hen]
  have m1 := expo_memLp C hβ M hq θ
  have m2 := expo_memLp C hβ M hq (-θ)
  have i1 := m1.integrable one_le_two
  have i2 := m2.integrable one_le_two
  have hum : AEStronglyMeasurable (fun ω => slopeU β μ r (X r ω)) P :=
    ((slope_cont C hβ hr).measurable.comp (M.measX r)).aestronglyMeasurable
  have hub : ∀ᵐ ω ∂P, ‖slopeU β μ r (X r ω)‖ ≤ 1 := Eventually.of_forall fun ω => slope_abs C hβ hr _
  have u1 := i1.bdd_mul hum hub
  have u2 := i2.bdd_mul hum hub
  have n1 : Integrable (fun ω => (W q.toNNReal ω - W r.toNNReal ω) * Real.exp (θ * X q ω)) P :=
    (noise_memLp M.brown _ _).integrable_mul m1
  have n2 : Integrable (fun ω => (W q.toNNReal ω - W r.toNNReal ω) * Real.exp (-θ * X q ω)) P :=
    (noise_memLp M.brown _ _).integrable_mul m2
  refine ⟨?_, ?_, ?_⟩
  · have e1 : ∫ ω, (1 - slopeU β μ r (X r ω)) * Real.exp (θ * X q ω) ∂P =
        ∫ ω, Real.exp (θ * X q ω) ∂P - ∫ ω, slopeU β μ r (X r ω) * Real.exp (θ * X q ω) ∂P := by
      rw [← integral_sub i1 u1]
      exact integral_congr_ae (Eventually.of_forall fun ω => by simp only []; ring)
    have e2 : ∫ ω, (1 - slopeU β μ r (-X r ω)) * Real.exp (-θ * X q ω) ∂P =
        ∫ ω, Real.exp (-θ * X q ω) ∂P + ∫ ω, slopeU β μ r (X r ω) * Real.exp (-θ * X q ω) ∂P := by
      rw [← integral_add i2 u2]
      exact integral_congr_ae (Eventually.of_forall fun ω => by
        simp only [slopeU_odd C hβ μ hr]; ring)
    have e3 : ∫ ω, slopeU β μ r (X r ω) * Real.sinh (θ * X q ω) ∂P =
        1 / 2 * (∫ ω, slopeU β μ r (X r ω) * Real.exp (θ * X q ω) ∂P -
          ∫ ω, slopeU β μ r (X r ω) * Real.exp (-θ * X q ω) ∂P) := by
      rw [← integral_sub u1 u2, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun ω => by
        simp only [Real.sinh_eq, neg_mul]; ring)
    rw [e1, e2, e3]
    ring
  · have e2 : ∫ ω, (-W q.toNNReal ω - -W r.toNNReal ω) * Real.exp (-θ * X q ω) ∂P =
        -∫ ω, (W q.toNNReal ω - W r.toNNReal ω) * Real.exp (-θ * X q ω) ∂P := by
      rw [← integral_neg]
      exact integral_congr_ae (Eventually.of_forall fun ω => by simp only []; ring)
    rw [e2, ← sub_eq_add_neg, ← integral_sub n1 n2, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun ω => by
      simp only [Real.sinh_eq, neg_mul]; ring)
  · rw [← integral_add i1 i2, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun ω => by
      simp only [Real.cosh_eq, neg_mul]; ring)

end process

private lemma sinh_abs_le (y : ℝ) : |Real.sinh y| ≤ Real.exp |y| := by
  rw [Real.abs_sinh, Real.sinh_eq]
  have h1 := Real.exp_pos (-|y|)
  have h2 := Real.exp_pos |y|
  linarith

private lemma cosh_le (y : ℝ) : Real.cosh y ≤ Real.exp |y| := by
  rw [← Real.cosh_abs, Real.cosh_eq]
  have h : Real.exp (-|y|) ≤ Real.exp |y| := Real.exp_le_exp.mpr (by linarith [abs_nonneg y])
  linarith

private lemma deriv_test (k θ : ℝ) :
    deriv (fun x => k * Real.sinh (θ * x)) = fun x => k * θ * Real.cosh (θ * x) := by
  funext x
  have h1 : HasDerivAt (fun x => θ * x) θ x := by simpa using (hasDerivAt_id x).const_mul θ
  rw [((h1.sinh).const_mul k).deriv]
  ring

private lemma test_sinh {k θ : ℝ} (hk : 0 ≤ k) (hθ : 0 ≤ θ) :
    Test (fun x => k * Real.sinh (θ * x)) ∧ Monotone fun x => k * Real.sinh (θ * x) := by
  refine ⟨⟨?_, fun x => ?_, k + k * θ + θ, fun x => ?_⟩, fun x y hxy => ?_⟩
  · exact contDiff_const.mul (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id))
  · simp only [mul_neg, Real.sinh_neg]
  · have hkθ := mul_nonneg hk hθ
    have h1 : Real.exp |θ * x| ≤ Real.exp ((k + k * θ + θ) * |x|) := by
      rw [Real.exp_le_exp, abs_mul, abs_of_nonneg hθ]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg x)
    constructor
    · rw [abs_mul, abs_of_nonneg hk]
      exact mul_le_mul (by linarith) ((sinh_abs_le _).trans h1) (abs_nonneg _) (by linarith)
    · rw [deriv_test, abs_mul, abs_of_nonneg hkθ, abs_of_pos (Real.cosh_pos _)]
      exact mul_le_mul (by linarith) ((cosh_le _).trans h1) (Real.cosh_pos _).le (by linarith)
  · exact mul_le_mul_of_nonneg_left (Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left hxy hθ)) hk

variable {β : ℝ} {μ : ProbabilityMeasure Level} {Q : Level} {p : ℝ → Measure (ℝ × ℝ)}

theorem exists_profile (C : Cited) (hβ : 0 < β) (hμ : IsParisiMeasure β μ)
    (hQ : IsGreatest (μ : Measure Level).support Q) (hQ0 : 0 < (Q : ℝ))
    (hp : IsFieldLaw β μ Q p) :
    ∃ f : ℕ → ℝ → ℝ, (∀ m, Test (f m)) ∧
      Profile Q (excess μ) (fun m => crossMean p (f m)) fun m => fieldMean β p (f m) := by
  obtain ⟨Ω, _, P, W, _, hW, hWm, hWc⟩ := exists_brownian
  obtain ⟨X, M⟩ := exists_flow C hβ μ hW hWm hWc
  have Mn := M.neg C hβ
  have hQI : (Q : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Q.2
  have hQQ : (Q : ℝ) ∈ Set.Icc 0 (Q : ℝ) := ⟨hQI.1, le_rfl⟩
  have hα := cdf_continuousOn C hβ hμ hQ hQ0
  obtain ⟨c₁, D₁, hc₁, hD₁, h₁⟩ := decay_bounds C hβ hμ hQ M
  obtain ⟨c₂, D₂, hc₂, hD₂, h₂⟩ := decay_bounds C hβ hμ hQ Mn
  obtain ⟨B₁, hB₁, n₁⟩ := noise_bound C hβ hμ hQ hα M
  obtain ⟨B₂, hB₂, n₂⟩ := noise_bound C hβ hμ hQ hα Mn
  set c : ℝ := min c₁ c₂ with hcdef
  have hc : 0 < c := lt_min hc₁ hc₂
  set D : ℝ := D₁ + D₂ with hDdef
  have hD : 0 < D := add_pos hD₁ hD₂
  let κ : ℝ := 2 * β ^ 2
  have hκ : 0 < κ := by positivity
  let a (θ : ℝ) : ℝ := amp β μ Q θ
  have ha (θ : ℝ) : 0 < a θ := Real.exp_pos _
  let p₁ (θ : ℝ) : ℝ := ∫ ω, Real.exp (θ * X Q ω) ∂P
  let p₂ (θ : ℝ) : ℝ := ∫ ω, Real.exp (θ * -X Q ω) ∂P
  let q₁ (θ r : ℝ) : ℝ := ∫ ω, (1 - slopeU β μ r (X r ω)) * Real.exp (θ * X Q ω) ∂P
  let q₂ (θ r : ℝ) : ℝ := ∫ ω, (1 - slopeU β μ r (-X r ω)) * Real.exp (θ * -X Q ω) ∂P
  let S (θ : ℝ) : ℝ := (p₁ θ + p₂ θ) / a θ
  let E (θ r : ℝ) : ℝ := (q₁ θ r + q₂ θ r) / a θ
  let A (θ : ℝ) : ℝ := S θ - E θ Q
  have hcc₁ : c ≤ c₁ := min_le_left _ _
  have hcc₂ : c ≤ c₂ := min_le_right _ _
  have hS (θ : ℝ) (hθ : 1 ≤ θ) : 2 * c ≤ S θ ∧ S θ ≤ D := by
    obtain ⟨a1, a2, -⟩ := h₁ θ hθ
    obtain ⟨b1, b2, -⟩ := h₂ θ hθ
    have h3 := mul_le_mul_of_nonneg_right hcc₁ (ha θ).le
    have h4 := mul_le_mul_of_nonneg_right hcc₂ (ha θ).le
    constructor
    · rw [le_div_iff₀ (ha θ)]
      simp only [p₁, p₂]
      simp only [a] at h3 h4 ⊢
      linarith
    · rw [div_le_iff₀ (ha θ), hDdef, add_mul]
      exact add_le_add a2 b2
  have hE (θ : ℝ) (hθ : 1 ≤ θ) (r : ℝ) (hr : r ∈ Set.Icc 0 (Q : ℝ)) :
      2 * c * Real.exp (-(κ * θ * r)) ≤ E θ r ∧ E θ r ≤ D * Real.exp (-(κ * θ * r)) := by
    obtain ⟨a1, a2⟩ := (h₁ θ hθ).2.2 r hr
    obtain ⟨b1, b2⟩ := (h₂ θ hθ).2.2 r hr
    have he : 0 ≤ a θ * Real.exp (-(κ * θ * r)) := mul_nonneg (ha θ).le (Real.exp_pos _).le
    have h3 := mul_le_mul_of_nonneg_right hcc₁ he
    have h4 := mul_le_mul_of_nonneg_right hcc₂ he
    constructor
    · rw [le_div_iff₀ (ha θ)]
      simp only [q₁, q₂]
      simp only [a, κ] at h3 h4 ⊢
      linarith
    · rw [div_le_iff₀ (ha θ), hDdef]
      refine (add_le_add a2 b2).trans_eq ?_
      simp only [a, κ]
      ring
  -- the first exponent
  obtain ⟨θ₀, hθ₀1, hθ₀⟩ : ∃ θ₀ : ℝ, 1 ≤ θ₀ ∧ ∀ θ, θ₀ ≤ θ → D * Real.exp (-(κ * θ * Q)) ≤ c := by
    have h : Tendsto (fun θ : ℝ => D * Real.exp (-(κ * θ * Q))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun θ : ℝ => κ * θ * Q) atTop atTop :=
        (tendsto_id.const_mul_atTop hκ).atTop_mul_const hQ0
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul D
    obtain ⟨θ₁, h1⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds hc))
    exact ⟨max 1 θ₁, le_max_left _ _, fun θ hθ => (h1 θ ((le_max_right _ _).trans hθ)).le⟩
  let θ (m : ℕ) : ℝ := θ₀ + m
  have hθ0 (m : ℕ) : θ₀ ≤ θ m := le_add_of_nonneg_right (Nat.cast_nonneg m)
  have hθ1 (m : ℕ) : 1 ≤ θ m := hθ₀1.trans (hθ0 m)
  have hθpos (m : ℕ) : 0 < θ m := zero_lt_one.trans_le (hθ1 m)
  have hθlim : Tendsto θ atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hA (m : ℕ) : c ≤ A (θ m) ∧ A (θ m) ≤ D := by
    have h1 := hS _ (hθ1 m)
    have h2 := hE _ (hθ1 m) Q hQQ
    have h3 := hθ₀ _ (hθ0 m)
    have h4 : 0 ≤ 2 * c * Real.exp (-(κ * θ m * Q)) := by positivity
    constructor
    · change c ≤ S (θ m) - E (θ m) Q
      linarith
    · change S (θ m) - E (θ m) Q ≤ D
      linarith
  have hA0 (m : ℕ) : 0 < A (θ m) := hc.trans_le (hA m).1
  let k (m : ℕ) : ℝ := 2 / (a (θ m) * A (θ m))
  have hk (m : ℕ) : 0 < k m := div_pos two_pos (mul_pos (ha _) (hA0 m))
  let f (m : ℕ) : ℝ → ℝ := fun x => k m * Real.sinh (θ m * x)
  have hf (m : ℕ) : Test (f m) ∧ Monotone (f m) := test_sinh (hk m).le (hθpos m).le
  have hrI {r : ℝ} (hr : r ∈ Set.Icc 0 (Q : ℝ)) : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.trans hQI.2⟩
  have hH (m : ℕ) (r : ℝ) (hr : r ∈ Set.Icc 0 (Q : ℝ)) :
      crossMean p (f m) r = (S (θ m) - E (θ m) r) / A (θ m) := by
    have h1 := (sinh_moments C hβ M hQI (hrI hr) (θ m)).1
    rw [cross_eq C hβ hμ hQ hp M hr (hf m).1]
    have h2 : corr β μ P X Q (f m) r =
        k m * ∫ ω, slopeU β μ r (X r ω) * Real.sinh (θ m * X Q ω) ∂P := by
      rw [corr, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [f]; ring)
    have h3 : ∫ ω, slopeU β μ r (X r ω) * Real.sinh (θ m * X Q ω) ∂P =
        1 / 2 * ((p₁ (θ m) + p₂ (θ m)) - (q₁ (θ m) r + q₂ (θ m) r)) := h1
    rw [h2, h3]
    simp only [k, S, E]
    have := (ha (θ m)).ne'
    have := (hA0 m).ne'
    field_simp
  let b (m : ℕ) (r : ℝ) : ℝ :=
    β⁻¹ * ∫ ω, (W (Q : ℝ).toNNReal ω - W r.toNNReal ω) * f m (X Q ω) ∂P -
      (Q - r) * ∫ ω, deriv (f m) (X Q ω) ∂P
  let D' : ℝ := D + (B₁ + B₂) / (β * c)
  have hD' : 0 < D' := by positivity
  have hDD' : D ≤ D' := le_add_of_nonneg_right (by positivity)
  have hb (m : ℕ) (r : ℝ) (hr : r ∈ Set.Icc 0 (Q : ℝ)) :
      |b m r| ≤ D' * (Real.sqrt (θ m))⁻¹ * Real.exp (-(κ * θ m * r)) := by
    obtain ⟨-, h1, h2⟩ := sinh_moments C hβ M hQI (hrI hr) (θ m)
    set N₁ := ∫ ω, (W (Q : ℝ).toNNReal ω - W r.toNNReal ω) * Real.exp (θ m * X Q ω) ∂P with hN₁
    set N₂ := ∫ ω, (-W (Q : ℝ).toNNReal ω - -W r.toNNReal ω) * Real.exp (θ m * -X Q ω) ∂P with hN₂
    have e1 : ∫ ω, (W (Q : ℝ).toNNReal ω - W r.toNNReal ω) * f m (X Q ω) ∂P =
        k m * (1 / 2 * (N₁ + N₂)) := by
      rw [← h1, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [f]; ring)
    have e2 : ∫ ω, deriv (f m) (X Q ω) ∂P = k m * θ m * (1 / 2 * (p₁ (θ m) + p₂ (θ m))) := by
      have h3 : ∫ ω, Real.cosh (θ m * X Q ω) ∂P = 1 / 2 * (p₁ (θ m) + p₂ (θ m)) := h2
      rw [← h3, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [f, deriv_test])
    have g1 : |N₁ - θ m * β * (Q - r) * p₁ (θ m)| ≤
        B₁ * a (θ m) * (Real.sqrt (θ m))⁻¹ * Real.exp (-(κ * θ m * r)) := n₁ (θ m) (hθ1 m) r hr
    have g2 : |N₂ - θ m * β * (Q - r) * p₂ (θ m)| ≤
        B₂ * a (θ m) * (Real.sqrt (θ m))⁻¹ * Real.exp (-(κ * θ m * r)) := n₂ (θ m) (hθ1 m) r hr
    have e3 : b m r = k m / (2 * β) * ((N₁ - θ m * β * (Q - r) * p₁ (θ m)) +
        (N₂ - θ m * β * (Q - r) * p₂ (θ m))) := by
      simp only [b]
      rw [e1, e2]
      field_simp
      ring
    set z : ℝ := (Real.sqrt (θ m))⁻¹ * Real.exp (-(κ * θ m * r)) with hz
    have hz0 : 0 ≤ z := by positivity
    have hkβ : 0 ≤ k m / (2 * β) := (div_pos (hk m) (by positivity)).le
    rw [e3, abs_mul, abs_of_nonneg hkβ]
    calc _ ≤ k m / (2 * β) * ((B₁ + B₂) * a (θ m) * z) := by
          refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ((add_le_add g1 g2).trans_eq ?_)) hkβ
          rw [hz]; ring
      _ = (B₁ + B₂) / (β * A (θ m)) * z := by
          simp only [k]
          have := (ha (θ m)).ne'
          have := (hA0 m).ne'
          field_simp
      _ ≤ (B₁ + B₂) / (β * c) * z := by
          refine mul_le_mul_of_nonneg_right ?_ hz0
          exact div_le_div_of_nonneg_left (add_pos hB₁ hB₂).le (mul_pos hβ hc)
            (mul_le_mul_of_nonneg_left (hA m).1 hβ.le)
      _ ≤ D' * z := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD.le) hz0
      _ = _ := by rw [hz]; ring
  refine ⟨f, fun m => (hf m).1, ?_⟩
  refine profile_of_bounds (κ := κ) (c := c) (D := D') (θ := θ) (A := fun m => A (θ m))
    (E := fun m => E (θ m)) (b := b) hQ0 hκ hc hD' (ae_le_top hQ) hθlim hθ1
    (fun m => ⟨(hA m).1, (hA m).2.trans hDD'⟩) (fun m r hr => ?_) (fun m r hr => ?_)
    (fun m => ?_) (fun m r hr => ?_) hb
  · obtain ⟨h1, h2⟩ := hE _ (hθ1 m) r hr
    have he := (Real.exp_pos (-(κ * θ m * r))).le
    refine ⟨le_trans ?_ h1, h2.trans (mul_le_mul_of_nonneg_right hDD' he)⟩
    exact mul_le_mul_of_nonneg_right (by linarith) he
  · rw [hH m r hr, eq_div_iff (hA0 m).ne', sub_mul, div_mul_cancel₀ _ (hA0 m).ne']
    simp only [A]
    ring
  · refine (corr_mono C hβ hμ hQ M (hf m).1 (hf m).2).congr fun r hr => ?_
    exact (cross_eq C hβ hμ hQ hp M hr (hf m).1).symm
  · exact defect_eq C hβ hμ hQ hp M (hf m).1 hr

end SpinGlass.Sph
