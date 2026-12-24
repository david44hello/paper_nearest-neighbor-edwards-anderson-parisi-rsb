-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.SphHat

/-! A Brownian bridge with continuous paths. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Sph

/-! ### Gaussian limits -/

private lemma second_moment {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}
    (hZ : Measurable Z) {v : ℝ} (hv : 0 ≤ v) (h : P.map Z = gaussianReal 0 v.toNNReal) :
    MemLp Z 2 P ∧ ∫ ω, Z ω ∂P = 0 ∧ ∫ ω, Z ω ^ 2 ∂P = v := by
  have h1 : MemLp id 2 (P.map Z) := by
    rw [h]; exact memLp_id_gaussianReal' 2 (by norm_num)
  have h2 := (memLp_map_measure_iff aestronglyMeasurable_id hZ.aemeasurable).mp h1
  have h3 : ∫ ω, Z ω ∂P = 0 := by
    have := integral_map hZ.aemeasurable (f := fun x : ℝ => x) (μ := P)
      measurable_id.aestronglyMeasurable
    rw [← this, h, integral_id_gaussianReal]
  refine ⟨h2, h3, ?_⟩
  have h4 := integral_map hZ.aemeasurable (f := fun x : ℝ => x ^ 2) (μ := P)
    (measurable_id.pow_const 2).aestronglyMeasurable
  have h5 := variance_id_gaussianReal (μ := 0) (v := v.toNNReal)
  rw [variance_of_integral_eq_zero aemeasurable_id (by simp)] at h5
  rw [← h4, h]
  simpa [Real.coe_toNNReal v hv] using h5

/-- An almost sure limit of centered Gaussian variables is Gaussian. -/
private lemma limit_law {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} {Zs : ℕ → Ω → ℝ} (hZ : Measurable Z) (hZs : ∀ N, Measurable (Zs N))
    {v : ℝ} {vs : ℕ → ℝ} (hl : ∀ N, P.map (Zs N) = gaussianReal 0 (vs N).toNNReal)
    (ht : ∀ᵐ ω ∂P, Tendsto (fun N => Zs N ω) atTop (𝓝 (Z ω)))
    (hv : Tendsto vs atTop (𝓝 v)) : P.map Z = gaussianReal 0 v.toNNReal := by
  have hprob : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun s => ?_)
  have hc : Continuous fun x : ℝ => Complex.exp (s * x * Complex.I) := by fun_prop
  have hm {Y : Ω → ℝ} (hY : Measurable Y) :
      charFun (P.map Y) s = ∫ ω, Complex.exp (s * Y ω * Complex.I) ∂P := by
    rw [charFun_apply_real, integral_map hY.aemeasurable hc.aestronglyMeasurable]
  have h1 : Tendsto (fun N => charFun (P.map (Zs N)) s) atTop (𝓝 (charFun (P.map Z) s)) := by
    simp only [hm hZ, fun N => hm (hZs N)]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun N => (hc.measurable.comp (hZs N)).aestronglyMeasurable) (integrable_const _)
      (fun N => Eventually.of_forall fun ω => ?_) (ht.mono fun ω hω => ?_)
    · have := Complex.norm_exp_ofReal_mul_I (s * Zs N ω)
      push_cast at this
      exact this.le
    · exact (hc.tendsto (Z ω)).comp hω
  have h2 : Tendsto (fun N => charFun (P.map (Zs N)) s) atTop
      (𝓝 (charFun (gaussianReal 0 v.toNNReal) s)) := by
    simp only [hl, charFun_gaussianReal]
    have h3 : Tendsto (fun N => (((vs N).toNNReal : ℝ≥0) : ℝ)) atTop (𝓝 ((v.toNNReal : ℝ≥0) : ℝ)) :=
      (NNReal.continuous_coe.comp continuous_real_toNNReal).continuousAt.tendsto.comp hv
    have hd : Continuous fun x : ℝ =>
        Complex.exp (s * ((0 : ℝ) : ℂ) * Complex.I - (x : ℂ) * s ^ 2 / 2) := by fun_prop
    exact (hd.tendsto _).comp h3
  exact tendsto_nhds_unique h1 h2

/-! ### Independent standard Gaussian variables -/

/-- A level and a position. -/
private abbrev Index := (_ : ℕ) × ℕ

private abbrev law₀ : Measure (Index → ℝ) := Measure.infinitePi fun _ => gaussianReal 0 1

private lemma eval_law (e : Index) : MeasurePreserving (fun ω : Index → ℝ => ω e) law₀
    (gaussianReal 0 1) :=
  measurePreserving_eval_infinitePi (fun _ : Index => gaussianReal 0 1) e

private lemma linear_law (F : Finset Index) (d : Index → ℝ) :
    law₀.map (fun ω => ∑ e ∈ F, d e * ω e) = gaussianReal 0 (∑ e ∈ F, d e ^ 2).toNNReal := by
  have hG (e : Index) : HasGaussianLaw (fun ω : Index → ℝ => d e * ω e) law₀ := by
    have h : HasLaw (fun ω : Index → ℝ => ω e) (gaussianReal 0 1) law₀ :=
      ⟨(eval_law e).measurable.aemeasurable, (eval_law e).map_eq⟩
    exact h.hasGaussianLaw.fun_smul (d e)
  have hI : iIndepFun (fun (e : Index) (ω : Index → ℝ) => d e * ω e) law₀ :=
    iIndepFun_infinitePi (P := fun _ : Index => gaussianReal 0 1) (X := fun e x => d e * x)
      fun e => measurable_id.const_mul (d e)
  have hv (e : Index) : Var[fun ω : Index → ℝ => d e * ω e; law₀] = d e ^ 2 := by
    rw [variance_const_mul]
    have h : HasLaw (fun ω : Index → ℝ => ω e) (gaussianReal 0 1) law₀ :=
      ⟨(eval_law e).measurable.aemeasurable, (eval_law e).map_eq⟩
    rw [h.variance_eq, variance_id_gaussianReal]
    simp
  have hm (e : Index) : ∫ ω, d e * ω e ∂law₀ = 0 := by
    have h : HasLaw (fun ω : Index → ℝ => ω e) (gaussianReal 0 1) law₀ :=
      ⟨(eval_law e).measurable.aemeasurable, (eval_law e).map_eq⟩
    rw [integral_const_mul, h.integral_eq, integral_id_gaussianReal, mul_zero]
  have h1 := iIndepFun.hasGaussianLaw_fun_sum (X := fun (e : F) (ω : Index → ℝ) => d e * ω e)
    (fun e => hG e) (hI.precomp Subtype.val_injective)
  have h2 : (fun ω : Index → ℝ => ∑ e : F, d e * ω e) = fun ω => ∑ e ∈ F, d e * ω e :=
    funext fun ω => Finset.sum_coe_sort F fun e => d e * ω e
  rw [h2] at h1
  have h3 : ∫ ω, ∑ e ∈ F, d e * ω e ∂law₀ = 0 := by
    rw [integral_finsetSum _ fun e _ => (hG e).integrable]
    exact Finset.sum_eq_zero fun e _ => hm e
  have h4 : Var[fun ω : Index → ℝ => ∑ e ∈ F, d e * ω e; law₀] = ∑ e ∈ F, d e ^ 2 := by
    have := IndepFun.variance_sum (μ := law₀) (s := F)
      (X := fun (e : Index) (ω : Index → ℝ) => d e * ω e) (fun e _ => (hG e).memLp_two)
      fun a _ b _ hab => hI.indepFun hab
    simp only [hv] at this
    rw [← this]
    congr 1
    funext ω
    simp
  rw [h1.map_eq_gaussianReal, h3, h4]

/-! ### The levels -/

private def scale : ℝ := Real.sqrt (1 / 2)

private lemma scale_sq (n : ℕ) : (scale ^ n) ^ 2 = (1 / 2 : ℝ) ^ n := by
  rw [← pow_mul, mul_comm, pow_mul, scale, Real.sq_sqrt (by norm_num)]

private lemma scale_nonneg : 0 ≤ scale := Real.sqrt_nonneg _

private lemma scale_lt : scale * (4 / 3) < 1 := by
  have : scale < 3 / 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  linarith

private def level (n : ℕ) (u : ℝ) (ω : Index → ℝ) : ℝ :=
  scale ^ n * ∑ k ∈ Finset.range (2 ^ n), ω ⟨n, k⟩ * hat (2 ^ n * u - k)

private lemma hat_cont : Continuous hat :=
  continuous_const.max (continuous_id.min (continuous_const.sub continuous_id))

private lemma level_cont (n : ℕ) (ω : Index → ℝ) : Continuous fun u => level n u ω :=
  continuous_const.mul (continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (hat_cont.comp ((continuous_const.mul continuous_id).sub continuous_const)))

private lemma level_meas (n : ℕ) (u : ℝ) : Measurable (level n u) :=
  (Finset.measurable_fun_sum _ fun k _ =>
    (measurable_pi_apply (⟨n, k⟩ : Index)).mul_const _).const_mul _

/-- The weighted sum of all fourth powers. -/
private def total (ω : Index → ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal (((3 / 4 : ℝ) ^ 4) ^ n * ∑ k ∈ Finset.range (2 ^ n), ω ⟨n, k⟩ ^ 4)

private lemma term_meas (n : ℕ) : Measurable fun ω : Index → ℝ =>
    ((3 / 4 : ℝ) ^ 4) ^ n * ∑ k ∈ Finset.range (2 ^ n), ω ⟨n, k⟩ ^ 4 :=
  (Finset.measurable_fun_sum _ fun k _ =>
    (measurable_pi_apply (⟨n, k⟩ : Index)).pow_const 4).const_mul _

private lemma total_meas : Measurable total :=
  Measurable.tsum fun n => (term_meas n).ennreal_ofReal

private lemma total_finite : ∀ᵐ ω ∂law₀, total ω ≠ ⊤ := by
  let m : ℝ := ∫ x, x ^ 4 ∂gaussianReal 0 1
  have hi1 : Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 1) := by
    have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) 4 (by norm_num)).integrable_norm_pow
      (by norm_num)
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp only [id_eq, Real.norm_eq_abs]
    exact (show Even 4 by decide).pow_abs x
  have hi (e : Index) : Integrable (fun ω : Index → ℝ => ω e ^ 4) law₀ :=
    (eval_law e).integrable_comp_of_integrable hi1
  have hm (e : Index) : ∫ ω, ω e ^ 4 ∂law₀ = m := by
    have h := integral_map (μ := law₀) (eval_law e).measurable.aemeasurable
      (f := fun x : ℝ => x ^ 4) (measurable_id.pow_const 4).aestronglyMeasurable
    rw [(eval_law e).map_eq] at h
    exact h.symm
  have h1 (n : ℕ) : ∫⁻ ω, ENNReal.ofReal (((3 / 4 : ℝ) ^ 4) ^ n *
      ∑ k ∈ Finset.range (2 ^ n), ω ⟨n, k⟩ ^ 4) ∂law₀ =
      ENNReal.ofReal (((3 / 4 : ℝ) ^ 4 * 2) ^ n * m) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((integrable_finsetSum _ fun k _ => hi ⟨n, k⟩).const_mul _)
      (Eventually.of_forall fun ω => by positivity), integral_const_mul,
      integral_finsetSum _ fun k _ => hi ⟨n, k⟩]
    simp only [hm]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_pow]
    push_cast
    ring_nf
  have hs : Summable fun n : ℕ => ((3 / 4 : ℝ) ^ 4 * 2) ^ n * m :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right m
  have h2 : ∫⁻ ω, total ω ∂law₀ ≠ ⊤ := by
    unfold total
    rw [lintegral_tsum fun n => (term_meas n).ennreal_ofReal.aemeasurable]
    simp only [h1]
    exact hs.tsum_ofReal_ne_top
  exact (ae_lt_top total_meas h2).mono fun ω h => h.ne

private lemma level_bound {ω : Index → ℝ} (h : total ω ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n u, |level n u ω| ≤ C * (scale * (4 / 3)) ^ n := by
  let C : ℝ := max 1 (total ω).toReal
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  refine ⟨C, hC0, fun n u => ?_⟩
  have hk : ∀ k < 2 ^ n, |ω ⟨n, k⟩| ≤ C * (4 / 3) ^ n := by
    intro k hk
    have h1 : ENNReal.ofReal (((3 / 4 : ℝ) ^ 4) ^ n *
        ∑ k ∈ Finset.range (2 ^ n), ω ⟨n, k⟩ ^ 4) ≤ total ω :=
      ENNReal.le_tsum (f := fun n : ℕ => ENNReal.ofReal (((3 / 4 : ℝ) ^ 4) ^ n *
        ∑ k ∈ Finset.range (2 ^ n), ω ⟨n, k⟩ ^ 4)) n
    have h2 := (ENNReal.ofReal_le_iff_le_toReal h).mp h1
    have h3 : ω ⟨n, k⟩ ^ 4 ≤ ∑ k ∈ Finset.range (2 ^ n), ω ⟨n, k⟩ ^ 4 :=
      Finset.single_le_sum (f := fun k => ω ⟨n, k⟩ ^ 4) (fun k _ => by positivity)
        (Finset.mem_range.mpr hk)
    have h4 : (|ω ⟨n, k⟩| * (3 / 4) ^ n) ^ 4 ≤ C ^ 4 := by
      calc (|ω ⟨n, k⟩| * (3 / 4) ^ n) ^ 4 = ((3 / 4 : ℝ) ^ 4) ^ n * ω ⟨n, k⟩ ^ 4 := by
            rw [mul_pow, (show Even 4 by decide).pow_abs, ← pow_mul, ← pow_mul, mul_comm n 4,
              mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ ≤ (total ω).toReal := h2
        _ ≤ C := le_max_right _ _
        _ ≤ C ^ 4 := le_self_pow₀ hC1 (by norm_num)
    have h5 := (pow_le_pow_iff_left₀ (by positivity) hC0 (by norm_num)).mp h4
    have h6 : (3 / 4 : ℝ) ^ n * (4 / 3) ^ n = 1 := by rw [← mul_pow]; norm_num
    calc |ω ⟨n, k⟩| = |ω ⟨n, k⟩| * (3 / 4) ^ n * (4 / 3) ^ n := by rw [mul_assoc, h6, mul_one]
      _ ≤ C * (4 / 3) ^ n := mul_le_mul_of_nonneg_right h5 (by positivity)
  have h7 := hat_level n (fun k => ω ⟨n, k⟩) hk u
  rw [level, abs_mul, abs_of_nonneg (pow_nonneg scale_nonneg n), mul_pow]
  calc _ ≤ scale ^ n * (C * (4 / 3) ^ n) :=
        mul_le_mul_of_nonneg_left h7 (pow_nonneg scale_nonneg n)
    _ = _ := by ring

/-! ### The bridge -/

private def cl (t : ℝ) : ℝ := Set.projIcc (0 : ℝ) 1 zero_le_one t

private lemma cl_mem (t : ℝ) : cl t ∈ Set.Icc (0 : ℝ) 1 := (Set.projIcc _ _ _ t).2

private lemma cl_eq {t : ℝ} (h : t ∈ Set.Icc (0 : ℝ) 1) : cl t = t := by
  rw [cl, Set.projIcc_of_mem _ h]

private lemma cl_cont : Continuous cl := continuous_subtype_val.comp continuous_projIcc

open Classical in
/-- The level, set to zero on the null set where the series may diverge. -/
private def safe (n : ℕ) (t : ℝ) (ω : Index → ℝ) : ℝ :=
  if total ω = ⊤ then 0 else level n (cl t) ω

private def bridge (t : ℝ) (ω : Index → ℝ) : ℝ := ∑' n, safe n t ω

private lemma safe_bound (ω : Index → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n t, ‖safe n t ω‖ ≤ C * (scale * (4 / 3)) ^ n := by
  by_cases h : total ω = ⊤
  · exact ⟨0, le_rfl, fun n t => by simp [safe, h]⟩
  · obtain ⟨C, hC, hb⟩ := level_bound h
    exact ⟨C, hC, fun n t => by simpa [safe, h] using hb n (cl t)⟩

private lemma geometric (C : ℝ) : Summable fun n : ℕ => C * (scale * (4 / 3)) ^ n :=
  (summable_geometric_of_lt_one (mul_nonneg scale_nonneg (by norm_num)) scale_lt).mul_left C

private lemma bridge_cont (ω : Index → ℝ) : Continuous fun t => bridge t ω := by
  obtain ⟨C, -, hb⟩ := safe_bound ω
  refine continuous_tsum (fun n => ?_) (geometric C) hb
  by_cases h : total ω = ⊤
  · simpa [safe, h] using continuous_const
  · have hc : Continuous fun t => level n (cl t) ω := (level_cont n ω).comp cl_cont
    simpa [safe, h] using hc

private lemma bridge_tendsto (t : ℝ) (ω : Index → ℝ) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, safe n t ω) atTop (𝓝 (bridge t ω)) := by
  obtain ⟨C, -, hb⟩ := safe_bound ω
  exact (Summable.of_norm_bounded (geometric C) fun n => hb n t).hasSum.tendsto_sum_nat

private lemma bridge_meas (t : ℝ) : Measurable (bridge t) := by
  refine measurable_of_tendsto_metrizable (fun N => ?_)
    (tendsto_pi_nhds.mpr (bridge_tendsto t))
  exact Finset.measurable_fun_sum _ fun n _ =>
    Measurable.ite (total_meas (measurableSet_singleton ⊤)) measurable_const (level_meas n _)

private lemma cov_limit {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n * ∑ k ∈ Finset.range (2 ^ n),
      hat (2 ^ n * u - k) * hat (2 ^ n * v - k)) atTop (𝓝 (min u v - u * v)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact hat_cov hu hv N

/-- Every linear combination of values of the bridge is Gaussian. -/
private lemma bridge_law {ι : Type} [Fintype ι] (t c : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * (min (cl (t i)) (cl (t j)) - cl (t i) * cl (t j)) ∧
    law₀.map (fun ω => ∑ j, c j * bridge (t j) ω) = gaussianReal 0
      (∑ i, ∑ j, c i * c j * (min (cl (t i)) (cl (t j)) - cl (t i) * cl (t j))).toNNReal := by
  let F : ℕ → Finset Index := fun N => (Finset.range N).sigma fun n => Finset.range (2 ^ n)
  let h : ι → ℕ → ℕ → ℝ := fun j n k => hat (2 ^ n * cl (t j) - k)
  let d : Index → ℝ := fun e => scale ^ e.1 * ∑ j, c j * h j e.1 e.2
  let vs : ℕ → ℝ := fun N => ∑ e ∈ F N, d e ^ 2
  have hvs (N : ℕ) : vs N = ∑ i, ∑ j, c i * c j * ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n *
      ∑ k ∈ Finset.range (2 ^ n), h i n k * h j n k := by
    have e1 : vs N = ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ n), ∑ i, ∑ j,
        c i * c j * ((1 / 2 : ℝ) ^ n * (h i n k * h j n k)) := by
      simp only [vs, F]
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => ?_
      simp only [d]
      rw [mul_pow, scale_sq, sq (∑ j, c j * h j n k), Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1]
    calc _ = ∑ n ∈ Finset.range N, ∑ i, ∑ j, ∑ k ∈ Finset.range (2 ^ n),
          c i * c j * ((1 / 2 : ℝ) ^ n * (h i n k * h j n k)) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ n),
          c i * c j * ((1 / 2 : ℝ) ^ n * (h i n k * h j n k)) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := by simp only [Finset.mul_sum]
  have hlim : Tendsto vs atTop
      (𝓝 (∑ i, ∑ j, c i * c j * (min (cl (t i)) (cl (t j)) - cl (t i) * cl (t j)))) := by
    rw [funext hvs]
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (cov_limit (cl_mem (t i)) (cl_mem (t j))).const_mul _
  refine ⟨ge_of_tendsto' hlim fun N => Finset.sum_nonneg fun e _ => sq_nonneg _, ?_⟩
  refine limit_law (Zs := fun N ω => ∑ e ∈ F N, d e * ω e)
    (Finset.measurable_fun_sum _ fun j _ => (bridge_meas (t j)).const_mul _)
    (fun N => Finset.measurable_fun_sum _ fun e _ => (measurable_pi_apply e).const_mul _)
    (fun N => linear_law (F N) d) ?_ hlim
  filter_upwards [total_finite] with ω hω
  refine (tendsto_finsetSum (f := fun j N => c j * ∑ n ∈ Finset.range N, safe n (t j) ω)
    Finset.univ fun j _ => (bridge_tendsto (t j) ω).const_mul (c j)).congr fun N => ?_
  simp only [safe, hω, F]
  rw [Finset.sum_sigma]
  simp only [ite_false, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [level, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [d, h, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem exists_bridge : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : ℝ → Ω → ℝ),
    IsProbabilityMeasure P ∧ IsGaussianProcess B P ∧ (∀ t, Measurable (B t)) ∧
    (∀ ω, Continuous fun t => B t ω) ∧ (∀ t, ∫ ω, B t ω ∂P = 0) ∧
    ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      ∫ ω, B u ω * B v ω ∂P = min u v - u * v := by
  have hone (t : ℝ) : MemLp (bridge t) 2 law₀ ∧ ∫ ω, bridge t ω ∂law₀ = 0 ∧
      ∫ ω, bridge t ω ^ 2 ∂law₀ = cl t - cl t * cl t := by
    obtain ⟨h0, h1⟩ := bridge_law (ι := Unit) (fun _ => t) fun _ => 1
    simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, min_self] at h0 h1
    exact second_moment (bridge_meas t) h0 h1
  refine ⟨Index → ℝ, inferInstance, law₀, bridge, inferInstance, ⟨fun J => ?_⟩, bridge_meas,
    bridge_cont, fun t => (hone t).2.1, fun u hu v hv => ?_⟩
  · have hR : Measurable fun ω => J.restrict (bridge · ω) :=
      Measurable.of_eval fun j => bridge_meas j
    refine ⟨hR.aemeasurable, ?_⟩
    refine isGaussian_of_map_eq_gaussianReal fun L => ?_
    have hb := (bridge_law (fun j : J => (j : ℝ)) fun j => L (Pi.single j 1)).2
    refine ⟨0, _, Eq.trans ?_ hb⟩
    rw [Measure.map_map L.continuous.measurable hR]
    congr 1
    funext ω
    have h := L.toLinearMap.pi_apply_eq_sum_univ (J.restrict (bridge · ω))
    refine Eq.trans h (Finset.sum_congr rfl fun j _ => ?_)
    rw [smul_eq_mul, mul_comm]
    congr 1
    refine congrArg L (funext fun i => ?_)
    simp [Pi.single_apply, eq_comm]
  · obtain ⟨u1, -, u2⟩ := hone u
    obtain ⟨v1, -, v2⟩ := hone v
    obtain ⟨h0, h1⟩ := bridge_law ![u, v] ![1, 1]
    have h2 := (second_moment (Finset.measurable_fun_sum _ fun j _ =>
      (bridge_meas (![u, v] j)).const_mul (![1, 1] j)) h0 h1).2.2
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, min_self,
      cl_eq hu, cl_eq hv] at h2 u2 v2
    have iu := (memLp_two_iff_integrable_sq (bridge_meas u).aestronglyMeasurable).mp u1
    have iv := (memLp_two_iff_integrable_sq (bridge_meas v).aestronglyMeasurable).mp v1
    have iuv : Integrable (fun ω => bridge u ω * bridge v ω) law₀ := u1.integrable_mul v1
    have h3 : ∫ ω, (bridge u ω + bridge v ω) ^ 2 ∂law₀ = ∫ ω, bridge u ω ^ 2 ∂law₀ +
        2 * ∫ ω, bridge u ω * bridge v ω ∂law₀ + ∫ ω, bridge v ω ^ 2 ∂law₀ := by
      rw [← integral_const_mul, ← integral_add iu (iuv.const_mul 2),
        ← integral_add (f := fun ω => bridge u ω ^ 2 + 2 * (bridge u ω * bridge v ω))
          (iu.add (iuv.const_mul 2)) iv]
      exact integral_congr_ae (Eventually.of_forall fun ω => by ring)
    rw [h3, u2, v2, min_comm v u] at h2
    linarith

end SpinGlass.Sph
