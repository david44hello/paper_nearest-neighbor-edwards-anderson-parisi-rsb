-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimDefs

/-! A jointly measurable Gaussian field on the sequence space. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Cav

/-- Independent standard Gaussian variables. -/
private abbrev seqLaw : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1

/-- The partial sums of `∑ v_k ω_k`. -/
private def part (v : Hil) (n : ℕ) (ω : ℕ → ℝ) : ℝ := ∑ k ∈ Finset.range n, v k * ω k

private theorem part_meas (v : Hil) (n : ℕ) : Measurable (part v n) :=
  Finset.measurable_sum _ fun k _ => measurable_const.mul (measurable_pi_apply k)

private theorem part_indep (v : Hil) : iIndepFun (fun k (ω : ℕ → ℝ) => v k * ω k) seqLaw :=
  iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 1) (X := fun k (x : ℝ) => v k * x)
    fun k => measurable_const.mul measurable_id

private theorem part_law (v : Hil) (n : ℕ) :
    seqLaw.map (part v n) = gaussianReal 0 (∑ k ∈ Finset.range n, v k ^ 2).toNNReal := by
  have hp : IsProbabilityMeasure (seqLaw.map (part v n)) :=
    (Measure.isProbabilityMeasure_map_iff (part_meas v n).aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have h : charFun (seqLaw.map fun ω : ℕ → ℝ => ∑ k ∈ Finset.range n, v k * ω k) =
      ∏ k ∈ Finset.range n, charFun (seqLaw.map fun ω : ℕ → ℝ => v k * ω k) :=
    ((part_indep v).restrict (Finset.range n)).charFun_map_fun_finsetSum_eq_prod
      (X := fun k (ω : ℕ → ℝ) => v k * ω k)
      fun k _ => (measurable_const.mul (measurable_pi_apply k)).aemeasurable
  have h2 : ∀ k : ℕ, charFun (seqLaw.map fun ω : ℕ → ℝ => v k * ω k) t =
      Complex.exp (-(((v k ^ 2 : ℝ) : ℂ) * t ^ 2 / 2)) := by
    intro k
    have h3 := charFun_map_smul_comp (μ := seqLaw) (f := fun ω : ℕ → ℝ => ω k)
      (measurable_pi_apply k).aemeasurable (v k) t
    simp only [smul_eq_mul] at h3
    rw [h3, Measure.infinitePi_map_eval, charFun_gaussianReal]
    congr 1
    push_cast
    ring
  have h4 := congrFun h t
  rw [Finset.prod_apply] at h4
  change charFun (seqLaw.map fun ω => ∑ k ∈ Finset.range n, v k * ω k) t = _
  rw [h4, Finset.prod_congr rfl fun k _ => h2 k, ← Complex.exp_sum, charFun_gaussianReal,
    Real.coe_toNNReal _ (Finset.sum_nonneg fun k _ => sq_nonneg _)]
  congr 1
  push_cast
  rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_mul]
  ring

private theorem hasSum_sq (v : Hil) : HasSum (fun k => v k ^ 2) (‖v‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) v
  simpa using h

private theorem part_int (v : Hil) (n : ℕ) : Integrable (part v n) seqLaw := by
  have h : Integrable id (seqLaw.map (part v n)) := by
    rw [part_law]
    exact memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  exact h.comp_measurable (part_meas v n)

private theorem part_bound (v : Hil) (n : ℕ) :
    eLpNorm (part v n) 1 seqLaw ≤ ((1 + ‖v‖ ^ 2).toNNReal : ℝ≥0∞) := by
  have hs : Integrable (fun ω => part v n ω ^ 2) seqLaw ∧
      ∫ ω, part v n ω ^ 2 ∂seqLaw = ∑ k ∈ Finset.range n, v k ^ 2 := by
    have h1 : Integrable (fun x : ℝ => x ^ 2) (seqLaw.map (part v n)) := by
      rw [part_law]
      exact (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mp (memLp_id_gaussianReal 2)
    refine ⟨h1.comp_measurable (part_meas v n), ?_⟩
    rw [← integral_map (f := fun x : ℝ => x ^ 2) (part_meas v n).aemeasurable
      h1.aestronglyMeasurable, part_law]
    have h2 := variance_fun_id_gaussianReal (μ := 0)
      (v := (∑ k ∈ Finset.range n, v k ^ 2).toNNReal)
    rw [variance_of_integral_eq_zero aemeasurable_id' (by simp)] at h2
    rw [h2, Real.coe_toNNReal _ (Finset.sum_nonneg fun k _ => sq_nonneg _)]
  rw [eLpNorm_one_eq_lintegral_enorm (part_int v n).aestronglyMeasurable, ← ofReal_integral_norm_eq_lintegral_enorm (part_int v n)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ∫ ω, ‖part v n ω‖ ∂seqLaw ≤ ∫ ω, (1 + part v n ω ^ 2) ∂seqLaw := by
        refine integral_mono (part_int v n).norm ((integrable_const _).add hs.1) fun ω => ?_
        simp only [Real.norm_eq_abs]
        nlinarith [sq_abs (part v n ω), sq_nonneg (|part v n ω| - 1), abs_nonneg (part v n ω)]
    _ = 1 + ∑ k ∈ Finset.range n, v k ^ 2 := by
        rw [integral_add (integrable_const _) hs.1, hs.2]; simp
    _ ≤ 1 + ‖v‖ ^ 2 := by
        have := sum_le_hasSum (Finset.range n) (fun k _ => sq_nonneg (v k)) (hasSum_sq v)
        linarith

/-- The series converges almost surely: the partial sums are a martingale bounded in `L¹`. -/
private theorem part_conv (v : Hil) :
    ∀ᵐ ω ∂seqLaw, ∃ c, Tendsto (fun n => part v n ω) atTop (𝓝 c) := by
  let f : ℕ → (ℕ → ℝ) → ℝ := fun k ω => v k * ω k
  have hf : ∀ k, StronglyMeasurable (f k) := fun k =>
    (measurable_const.mul (measurable_pi_apply k)).stronglyMeasurable
  let G := Filtration.natural f hf
  have hsucc : ∀ i, part v (i + 1 + 1) - part v (i + 1) = f (i + 1) := by
    intro i
    funext ω
    simp only [part, Pi.sub_apply, Finset.sum_range_succ _ (i + 1), f]
    ring
  have hzero : ∀ k, ∫ ω, f k ω ∂seqLaw = 0 := by
    intro k
    have h1 : ∫ ω : ℕ → ℝ, ω k ∂seqLaw = 0 := by
      rw [← integral_map (f := fun x : ℝ => x) (φ := fun ω : ℕ → ℝ => ω k)
        (measurable_pi_apply k).aemeasurable aestronglyMeasurable_id,
        Measure.infinitePi_map_eval]
      simp
    simp only [f]
    rw [integral_const_mul, h1, mul_zero]
  have hM : Martingale (fun n => part v (n + 1)) G seqLaw := by
    refine martingale_of_condExp_sub_eq_zero_nat (fun n => ?_) (fun n => part_int v _) fun i => ?_
    · refine Finset.stronglyMeasurable_fun_sum _ fun k hk => ?_
      exact (Filtration.stronglyAdapted_natural hf k).mono
        (G.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    · rw [hsucc]
      refine ((part_indep v).condExp_natural_ae_eq_of_lt hf (Nat.lt_succ_self i)).trans ?_
      refine Eventually.of_forall fun ω => ?_
      exact hzero (i + 1)
  filter_upwards [hM.submartingale.exists_ae_tendsto_of_bdd fun n => part_bound v (n + 1)]
    with ω hω
  obtain ⟨c, hc⟩ := hω
  exact ⟨c, (tendsto_add_atTop_iff_nat 1).mp hc⟩

private theorem part_joint (n : ℕ) :
    Measurable fun p : (ℕ → ℝ) × Hil => part p.2 n p.1 := by
  refine Finset.measurable_sum _ fun k _ => ?_
  have h : Continuous fun v : Hil => v k :=
    (continuous_apply k).comp (lp.uniformContinuous_coe (p := 2)).continuous
  exact (h.measurable.comp measurable_snd).mul ((measurable_pi_apply k).comp measurable_fst)

private theorem part_sum (s : Finset Hil) (c : Hil → ℝ) (n : ℕ) (ω : ℕ → ℝ) :
    part (∑ v ∈ s, c v • v) n ω = ∑ v ∈ s, c v * part v n ω := by
  unfold part
  have h : ∀ k, (∑ v ∈ s, c v • v : Hil) k = ∑ v ∈ s, c v * v k := by
    intro k
    rw [lp.coeFn_sum, Finset.sum_apply]
    rfl
  simp only [h, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun k _ => by ring

/-- The law of the limit. -/
private theorem limit_law (β : ℝ) (w : Hil) {X : (ℕ → ℝ) → ℝ} (hX : Measurable X)
    (h : ∀ᵐ ω ∂seqLaw, Tendsto (fun n => β * part w n ω) atTop (𝓝 (X ω))) :
    seqLaw.map X = gaussianReal 0 (β ^ 2 * ‖w‖ ^ 2).toNNReal := by
  have hp : IsProbabilityMeasure (seqLaw.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have hc : ∀ r : ℝ, Continuous fun x : ℝ => Complex.exp (r * x * Complex.I) := fun r => by
    fun_prop
  rw [charFun_apply_real, integral_map hX.aemeasurable (hc t).aestronglyMeasurable]
  have h1 : Tendsto (fun n => ∫ ω, Complex.exp (t * ((β * part w n ω : ℝ) : ℂ) * Complex.I) ∂seqLaw)
      atTop (𝓝 (∫ ω, Complex.exp (t * (X ω : ℂ) * Complex.I) ∂seqLaw)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_)
      (integrable_const _) (fun n => Eventually.of_forall fun ω => ?_) ?_
    · exact ((hc t).measurable.comp (measurable_const.mul (part_meas w n))).aestronglyMeasurable
    · rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [h] with ω hω
      exact ((hc t).tendsto _).comp hω
  have h2 : ∀ n, ∫ ω, Complex.exp (t * ((β * part w n ω : ℝ) : ℂ) * Complex.I) ∂seqLaw =
      Complex.exp (-(((∑ k ∈ Finset.range n, w k ^ 2 : ℝ) : ℂ) * (t * β) ^ 2 / 2)) := by
    intro n
    have h3 : ∀ ω, Complex.exp (t * ((β * part w n ω : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((t * β : ℝ) : ℂ) * (part w n ω : ℂ) * Complex.I) := by
      intro ω; congr 1; push_cast; ring
    simp only [h3]
    rw [← integral_map (f := fun x : ℝ => Complex.exp (((t * β : ℝ) : ℂ) * x * Complex.I))
      (part_meas w n).aemeasurable (hc (t * β)).aestronglyMeasurable, part_law,
      ← charFun_apply_real, charFun_gaussianReal,
      Real.coe_toNNReal _ (Finset.sum_nonneg fun k _ => sq_nonneg _)]
    congr 1
    push_cast
    ring
  have h4 : Tendsto (fun n => Complex.exp (-(((∑ k ∈ Finset.range n, w k ^ 2 : ℝ) : ℂ) *
      (t * β) ^ 2 / 2))) atTop (𝓝 (Complex.exp (-(((‖w‖ ^ 2 : ℝ) : ℂ) * (t * β) ^ 2 / 2)))) := by
    have h5 : Continuous fun x : ℝ => Complex.exp (-((x : ℂ) * (t * β) ^ 2 / 2)) := by fun_prop
    exact (h5.tendsto _).comp (hasSum_sq w).tendsto_sum_nat
  simp only [h2] at h1
  rw [tendsto_nhds_unique h1 h4, charFun_gaussianReal, Real.coe_toNNReal _ (by positivity)]
  congr 1
  push_cast
  ring

theorem exists_field (β : ℝ) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (_ : IsProbabilityMeasure P) (Y : Ω → Hil → ℝ), Sph.IsField β P Y := by
  let Z : (ℕ → ℝ) × Hil → ℝ := fun p => limUnder atTop fun n => part p.2 n p.1
  have hZ : Measurable Z :=
    (StronglyMeasurable.limUnder fun n => (part_joint n).stronglyMeasurable).measurable
  refine ⟨ℕ → ℝ, inferInstance, seqLaw, inferInstance, fun ω v => β * Z (ω, v),
    ⟨measurable_const.mul hZ, fun s c => ?_⟩⟩
  refine limit_law β _ ?_ ?_
  · exact Finset.measurable_sum _ fun v _ => measurable_const.mul
      (measurable_const.mul (hZ.comp measurable_prodMk_right))
  · have h : ∀ᵐ ω ∂seqLaw, ∀ v ∈ (s : Set Hil), ∃ c, Tendsto (fun n => part v n ω) atTop (𝓝 c) :=
      (ae_ball_iff s.countable_toSet).mpr fun v _ => part_conv v
    filter_upwards [h] with ω hω
    simp only [part_sum, Finset.mul_sum]
    refine tendsto_finsetSum _ fun v hv => ?_
    have h1 : Tendsto (fun n => part v n ω) atTop (𝓝 (Z (ω, v))) :=
      tendsto_nhds_limUnder (hω v hv)
    have h2 := (h1.const_mul β).const_mul (c v)
    refine h2.congr fun n => ?_
    ring

end SpinGlass.Cav
