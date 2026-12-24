-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimCovAt
public import SpinGlass.Proofs.LimSplit

/-! Integration over the couplings at one site. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Cav

variable (β : ℝ) (N : Network) (u : Site N)

private theorem gibbsN_borel {ι : Type} [Fintype ι] [DecidableEq ι] (σ : ι → Spin N) :
    boundedBorel fun g => gibbsN β N g σ := by
  refine ⟨(continuous_gibbsN β N σ).measurable, 1, fun g => ?_⟩
  rw [abs_of_nonneg (gibbsN_nonneg β N g σ), ← gibbsN_sum β N g (I := ι)]
  exact Finset.single_le_sum (fun τ _ => gibbsN_nonneg β N g τ) (Finset.mem_univ σ)

private theorem loose_integrable {ι : Type} [Fintype ι] [DecidableEq ι] (σ : ι → Spin N) :
    Integrable (fun g => gibbsN β N (mask N u g) σ) (noiseLaw N) := by
  obtain ⟨B, hB⟩ := (gibbsN_borel β N σ).2
  exact Integrable.of_bound ((continuous_gibbsN β N σ).comp
    (continuous_mask N u)).aestronglyMeasurable B (Eventually.of_forall fun g => hB _)

theorem loose_sum_integrable {ι : Type} [Fintype ι] [DecidableEq ι] (w : (ι → Spin N) → ℝ) :
    Integrable (fun g => ∑ σ, gibbsN β N (mask N u g) σ * w σ) (noiseLaw N) :=
  integrable_finsetSum _ fun σ _ => (loose_integrable β N u σ).mul_const _

theorem loose_gauss {ι : Type} [Fintype ι] [DecidableEq ι] (w : (ι → Spin N) → ℝ)
    {Φ : (ι → ℝ) → ℝ} (hΦ : Continuous Φ) (hb : Tail Φ) :
    Integrable (fun g => ∑ σ, gibbsN β N (mask N u g) σ *
      (w σ * Φ fun i => fieldAt β N u g (σ i))) (noiseLaw N) ∧
    ∫ g, ∑ σ, gibbsN β N (mask N u g) σ * (w σ * Φ fun i => fieldAt β N u g (σ i)) ∂noiseLaw N =
      ∫ g, ∑ σ, gibbsN β N (mask N u g) σ * (w σ * gaussMean (covAt β N u σ) Φ) ∂noiseLaw N := by
  have h := fun σ : ι → Spin N => noise_split β N u σ (gibbsN_borel β N σ) hΦ hb
  have he : ∀ (σ : ι → Spin N) g, gibbsN β N (mask N u g) σ *
      (w σ * Φ fun i => fieldAt β N u g (σ i)) =
        w σ * (gibbsN β N (mask N u g) σ * Φ fun i => fieldAt β N u g (σ i)) := fun σ g => by ring
  have hi : ∀ σ : ι → Spin N, Integrable (fun g => gibbsN β N (mask N u g) σ *
      (w σ * Φ fun i => fieldAt β N u g (σ i))) (noiseLaw N) := fun σ => by
    simp only [he]; exact (h σ).1.const_mul _
  refine ⟨integrable_finsetSum _ fun σ _ => hi σ, ?_⟩
  rw [integral_finsetSum _ fun σ _ => hi σ,
    integral_finsetSum _ fun σ _ => (loose_integrable β N u σ).mul_const _]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [he]
  rw [integral_const_mul, (h σ).2, integral_mul_const]
  ring

private theorem exp_abs_le (c x : ℝ) :
    Real.exp (c * |x|) ≤ Real.exp (c * x) + Real.exp (-c * x) := by
  rcases abs_cases x with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h]; linarith [Real.exp_pos (-c * x)]
  · rw [h, show c * -x = -c * x by ring]; linarith [Real.exp_pos (c * x)]

/-- Exponential moments of one Gaussian variable. -/
private theorem gauss_exp (c : ℝ) (v : ℝ≥0) :
    ∫ x, Real.exp (c * |x|) ∂gaussianReal 0 v ≤ 2 * Real.exp (v * c ^ 2 / 2) := by
  have h1 := integrable_exp_mul_gaussianReal (μ := 0) (v := v) c
  have h2 := integrable_exp_mul_gaussianReal (μ := 0) (v := v) (-c)
  have h3 : ∀ t : ℝ, ∫ x, Real.exp (t * x) ∂gaussianReal 0 v = Real.exp (v * t ^ 2 / 2) := fun t => by
    have h4 := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := v)) t
    simpa [mgf] using h4
  calc _ ≤ ∫ x, (Real.exp (c * x) + Real.exp (-c * x)) ∂gaussianReal 0 v := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun x => (Real.exp_pos _).le)
          (h1.add h2) (Eventually.of_forall fun x => exp_abs_le c x)
    _ = _ := by
        rw [integral_add h1 h2, h3, h3, neg_sq]; ring

/-- Exponential moments of the field under the measure without the couplings at `u`. -/
theorem loose_exp (c : ℝ) :
    Integrable (fun g => ∑ σ, gibbs β N (mask N u g) σ * Real.exp (c * |fieldAt β N u g σ|))
      (noiseLaw N) ∧
    ∫ g, ∑ σ, gibbs β N (mask N u g) σ * Real.exp (c * |fieldAt β N u g σ|) ∂noiseLaw N ≤
      2 * Real.exp (c ^ 2 * β ^ 2 / 2) := by
  let Φ : (Fin 1 → ℝ) → ℝ := fun z => Real.exp (c * |z 0|)
  have hΦ : Continuous Φ := Real.continuous_exp.comp
    (continuous_const.mul (continuous_abs.comp (continuous_apply 0)))
  have hb : Tail Φ := by
    refine ⟨max 1 |c|, fun z => ?_⟩
    have h1 : c * |z 0| ≤ max 1 |c| * |z 0| :=
      mul_le_mul_of_nonneg_right ((le_abs_self c).trans (le_max_right _ _)) (abs_nonneg _)
    rw [abs_of_pos (Real.exp_pos _), Fin.sum_univ_one]
    calc Real.exp (c * |z 0|) ≤ 1 * Real.exp (max 1 |c| * |z 0|) := by
          rw [one_mul]; exact Real.exp_le_exp.mpr h1
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  have h := loose_gauss β N u (ι := Fin 1) (fun _ => 1) hΦ hb
  have he : ∀ g, ∑ σ : Fin 1 → Spin N, gibbsN β N (mask N u g) σ *
      (1 * Φ fun i => fieldAt β N u g (σ i)) =
        ∑ σ, gibbs β N (mask N u g) σ * Real.exp (c * |fieldAt β N u g σ|) := fun g => by
    rw [← (Equiv.funUnique (Fin 1) (Spin N)).sum_comp]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Φ, gibbsN]
  simp only [he] at h
  refine ⟨h.1, h.2.trans_le ?_⟩
  have hg : ∀ σ : Fin 1 → Spin N, gaussMean (covAt β N u σ) Φ ≤ 2 * Real.exp (c ^ 2 * β ^ 2 / 2) :=
    fun σ => by
      have h1 := measurePreserving_eval_multivariateGaussian (μ := 0) (covAt_posSemidef β N u σ)
        (i := (0 : Fin 1))
      have h2 : gaussMean (covAt β N u σ) Φ = ∫ x, Real.exp (c * |x|)
          ∂gaussianReal 0 (covAt β N u σ 0 0).toNNReal := by
        have h3 := h1.map_eq
        rw [PiLp.zero_apply] at h3
        have hm : Measurable fun x : ℝ => Real.exp (c * |x|) := by fun_prop
        rw [← h3, integral_map h1.measurable.aemeasurable hm.aestronglyMeasurable]
        rfl
      rw [h2]
      refine (gauss_exp c _).trans ?_
      have h4 := (abs_le.mp (abs_covAt_le β N u σ 0 0)).2
      have h5 : ((covAt β N u σ 0 0).toNNReal : ℝ) ≤ β ^ 2 := by
        rw [Real.coe_toNNReal']; exact max_le h4 (sq_nonneg β)
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) two_pos.le
      nlinarith [sq_nonneg c]
  calc _ ≤ ∫ _g, 2 * Real.exp (c ^ 2 * β ^ 2 / 2) ∂noiseLaw N := by
        refine integral_mono (integrable_finsetSum _ fun σ _ =>
          (loose_integrable β N u σ).mul_const _) (integrable_const _) fun g => ?_
        calc _ ≤ ∑ σ : Fin 1 → Spin N, gibbsN β N (mask N u g) σ *
              (2 * Real.exp (c ^ 2 * β ^ 2 / 2)) := Finset.sum_le_sum fun σ _ => by
              rw [one_mul]
              exact mul_le_mul_of_nonneg_left (hg σ) (gibbsN_nonneg β N _ σ)
          _ = _ := by rw [← Finset.sum_mul, gibbsN_sum, one_mul]
    _ = _ := by simp

private theorem cosh_le_exp_abs (x : ℝ) : Real.cosh x ≤ Real.exp |x| := by
  rw [← Real.cosh_abs, Real.cosh_eq]
  have : Real.exp (-|x|) ≤ Real.exp |x| := Real.exp_le_exp.mpr (by linarith [abs_nonneg x])
  linarith

private theorem partZ_pow_le (g : Noise N) : partZ β N u g ^ 4 ≤
    ∑ σ, gibbs β N (mask N u g) σ * Real.exp (4 * |fieldAt β N u g σ|) := by
  have h := (convexOn_pow 4).map_sum_le (t := Finset.univ) (w := gibbs β N (mask N u g))
    (p := fun σ => Real.cosh (fieldAt β N u g σ)) (fun σ _ => gibbs_nonneg β N _ σ)
    (gibbs_sum β N _) fun σ _ => (Real.cosh_pos _).le
  simp only [smul_eq_mul] at h
  refine h.trans (Finset.sum_le_sum fun σ _ => ?_)
  refine mul_le_mul_of_nonneg_left ?_ (gibbs_nonneg β N _ σ)
  calc Real.cosh (fieldAt β N u g σ) ^ 4 ≤ Real.exp |fieldAt β N u g σ| ^ 4 :=
        pow_le_pow_left₀ (Real.cosh_pos _).le (cosh_le_exp_abs _) 4
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num

/-- The comparison before the integration over the noise. -/
private theorem loose_le_point (F : (Fin 2 → Spin N) → ℝ) (g : Noise N) :
    ∑ ρ, gibbsN β N (mask N u g) ρ * F ρ ≤
      Real.sqrt (∑ ρ, gibbsN β N g ρ * F ρ ^ 2) * partZ β N u g ^ 2 := by
  set Z := partZ β N u g with hZd
  have hZ : 0 < Z := one_pos.trans_le (one_le_partZ β N u g)
  let W : Spin N → ℝ := fun σ => signVal (σ u) * fieldAt β N u g σ
  have hp : ∀ σ, gibbs β N (mask N u g) σ = gibbs β N g σ * (Z * Real.exp (-W σ)) := fun σ => by
    rw [gibbs_split β N u g σ, ← hZd, Real.exp_neg]
    have := (Real.exp_pos (W σ)).ne'
    simp only [W] at this ⊢
    field_simp
  let E : (Fin 2 → Spin N) → ℝ := fun ρ => ∏ a, (Z * Real.exp (-W (ρ a)))
  have hpN : ∀ ρ : Fin 2 → Spin N, gibbsN β N (mask N u g) ρ = gibbsN β N g ρ * E ρ := fun ρ => by
    simp only [gibbsN, E, ← Finset.prod_mul_distrib, hp]
  have hs : ∀ ρ : Fin 2 → Spin N, Real.sqrt (gibbsN β N g ρ) ^ 2 = gibbsN β N g ρ := fun ρ =>
    Real.sq_sqrt (gibbsN_nonneg β N g ρ)
  have hE : ∑ ρ : Fin 2 → Spin N, gibbsN β N g ρ * E ρ ^ 2 = (Z ^ 2) ^ 2 := by
    have h1 : ∑ σ, gibbs β N g σ * (Z * Real.exp (-W σ)) ^ 2 = Z ^ 2 := by
      have h2 : ∀ σ, gibbs β N g σ * (Z * Real.exp (-W σ)) ^ 2 =
          Z * (gibbs β N (mask N u g) σ * Real.exp (-W σ)) := fun σ => by rw [hp]; ring
      simp only [h2]
      rw [← Finset.mul_sum, loose_cosh_neg β N u g _ (loose_update β N u g)]
      change Z * Z = Z ^ 2
      ring
    have h3 : ∀ ρ : Fin 2 → Spin N, gibbsN β N g ρ * E ρ ^ 2 =
        ∏ a, (gibbs β N g (ρ a) * (Z * Real.exp (-W (ρ a))) ^ 2) := fun ρ => by
      simp only [gibbsN, E, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    simp only [h3]
    have h4 := (Finset.prod_univ_sum (fun _ : Fin 2 => (Finset.univ : Finset (Spin N)))
      fun _ σ => gibbs β N g σ * (Z * Real.exp (-W σ)) ^ 2).symm
    simp only [Fintype.piFinset_univ] at h4
    rw [h4, h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc _ = ∑ ρ, (Real.sqrt (gibbsN β N g ρ) * F ρ) * (Real.sqrt (gibbsN β N g ρ) * E ρ) := by
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [hpN]
        have := hs ρ
        calc _ = gibbsN β N g ρ * (E ρ * F ρ) := by ring
          _ = Real.sqrt (gibbsN β N g ρ) ^ 2 * (E ρ * F ρ) := by rw [this]
          _ = _ := by ring
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = _ := by
        simp only [mul_pow, hs]
        rw [hE, Real.sqrt_sq (by positivity)]

private theorem integral_sqrt_mul_le {A Z : Noise N → ℝ} (hA : Integrable A (noiseLaw N))
    (hA0 : ∀ g, 0 ≤ A g) (hZm : Continuous Z) (hZ : Integrable (fun g => Z g ^ 4) (noiseLaw N)) :
    Integrable (fun g => Real.sqrt (A g) * Z g ^ 2) (noiseLaw N) ∧
    ∫ g, Real.sqrt (A g) * Z g ^ 2 ∂noiseLaw N ≤
      Real.sqrt (∫ g, A g ∂noiseLaw N) * Real.sqrt (∫ g, Z g ^ 4 ∂noiseLaw N) := by
  have hAm : AEStronglyMeasurable (fun g => Real.sqrt (A g)) (noiseLaw N) :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hA.aestronglyMeasurable
  have hZm' : AEStronglyMeasurable (fun g => Z g ^ 2) (noiseLaw N) :=
    (hZm.pow 2).aestronglyMeasurable
  have h1 : MemLp (fun g => Real.sqrt (A g)) 2 (noiseLaw N) := by
    refine (memLp_two_iff_integrable_sq hAm).mpr (hA.congr (Eventually.of_forall fun g => ?_))
    exact (Real.sq_sqrt (hA0 g)).symm
  have h2 : MemLp (fun g => Z g ^ 2) 2 (noiseLaw N) := by
    refine (memLp_two_iff_integrable_sq hZm').mpr (hZ.congr (Eventually.of_forall fun g => ?_))
    change Z g ^ 4 = (Z g ^ 2) ^ 2
    ring
  refine ⟨h1.integrable_mul h2, ?_⟩
  have h3 := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := noiseLaw N) Real.HolderConjugate.two_two
    (f := fun g => Real.sqrt (A g)) (g := fun g => Z g ^ 2)
    (Eventually.of_forall fun g => Real.sqrt_nonneg _) (Eventually.of_forall fun g => sq_nonneg _)
    (by simpa using h1) (by simpa using h2)
  refine h3.trans (le_of_eq ?_)
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  congr 2
  · refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    simp only [Real.rpow_two]
    exact Real.sq_sqrt (hA0 g)
  · refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    simp only [Real.rpow_two]
    ring

/-- The two measures compared, for two replicas. -/
theorem loose_le (F : (Fin 2 → Spin N) → ℝ) :
    ∫ g, ∑ ρ, gibbsN β N (mask N u g) ρ * F ρ ∂noiseLaw N ≤
      Real.sqrt (2 * Real.exp (8 * β ^ 2)) *
        Real.sqrt (∫ g, ∑ ρ, gibbsN β N g ρ * F ρ ^ 2 ∂noiseLaw N) := by
  have hexp := loose_exp β N u 4
  have hZ4 : Integrable (fun g => partZ β N u g ^ 4) (noiseLaw N) := by
    refine hexp.1.mono' ((continuous_partZ β N u).pow 4).aestronglyMeasurable
      (Eventually.of_forall fun g => ?_)
    have h0 : 0 ≤ partZ β N u g := zero_le_one.trans (one_le_partZ β N u g)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 4)]
    exact partZ_pow_le β N u g
  have hZ : ∫ g, partZ β N u g ^ 4 ∂noiseLaw N ≤ 2 * Real.exp (8 * β ^ 2) := by
    refine (integral_mono hZ4 hexp.1 (partZ_pow_le β N u)).trans (hexp.2.trans (le_of_eq ?_))
    ring_nf
  have hA := integrable_gibbsN β N fun ρ : Fin 2 → Spin N => F ρ ^ 2
  have hA0 : ∀ g, 0 ≤ ∑ ρ : Fin 2 → Spin N, gibbsN β N g ρ * F ρ ^ 2 := fun g =>
    Finset.sum_nonneg fun ρ _ => mul_nonneg (gibbsN_nonneg β N g ρ) (sq_nonneg _)
  have h1 := integral_sqrt_mul_le N hA hA0 (continuous_partZ β N u) hZ4
  calc _ ≤ ∫ g, Real.sqrt (∑ ρ, gibbsN β N g ρ * F ρ ^ 2) * partZ β N u g ^ 2 ∂noiseLaw N :=
        integral_mono (integrable_finsetSum _ fun ρ _ =>
          (loose_integrable β N u ρ).mul_const _) h1.1 (loose_le_point β N u F)
    _ ≤ _ := h1.2
    _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hZ) (Real.sqrt_nonneg _)

end SpinGlass.Cav
