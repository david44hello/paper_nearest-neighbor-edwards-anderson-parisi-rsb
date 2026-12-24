-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.SphDefs

/-! A Brownian motion under an exponential change of measure. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Sph

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ}

/-- The exponential moment of a combination of two jointly Gaussian centered variables. -/
private lemma pair_exp {Y G : Ω → ℝ} (hg : ∀ s a : ℝ, HasGaussianLaw (fun ω => s * Y ω + a * G ω) P)
    (hY0 : ∫ ω, Y ω ∂P = 0) (hG0 : ∫ ω, G ω ∂P = 0) (s a : ℝ) :
    Integrable (fun ω => Real.exp (s * Y ω + a * G ω)) P ∧
    ∫ ω, Real.exp (s * Y ω + a * G ω) ∂P =
      Real.exp ((s ^ 2 * Var[Y; P] + 2 * (s * a * cov[Y, G; P]) + a ^ 2 * Var[G; P]) / 2) := by
  have hY : HasGaussianLaw Y P := by simpa using hg 1 0
  have hG : HasGaussianLaw G P := by simpa using hg 0 1
  have hY2 : MemLp (fun ω => s * Y ω) 2 P := hY.memLp_two.const_mul s
  have hG2 : MemLp (fun ω => a * G ω) 2 P := hG.memLp_two.const_mul a
  have h0 : ∫ ω, (s * Y ω + a * G ω) ∂P = 0 := by
    rw [integral_add (hY2.integrable one_le_two) (hG2.integrable one_le_two),
      integral_const_mul, integral_const_mul, hY0, hG0]
    simp
  have hv : Var[fun ω => s * Y ω + a * G ω; P] =
      s ^ 2 * Var[Y; P] + 2 * (s * a * cov[Y, G; P]) + a ^ 2 * Var[G; P] := by
    rw [variance_fun_add hY2 hG2, variance_const_mul, variance_const_mul,
      covariance_const_mul_left, covariance_const_mul_right]
    ring
  have hl : HasLaw (fun ω => s * Y ω + a * G ω)
      (gaussianReal 0 (Var[fun ω => s * Y ω + a * G ω; P]).toNNReal) P := by
    refine ⟨(hg s a).aemeasurable, ?_⟩
    rw [(hg s a).map_eq_gaussianReal, h0]
  have h1 := mgf_gaussianReal hl 1
  rw [Real.coe_toNNReal _ (variance_nonneg _ _), hv] at h1
  simp only [mgf, one_mul, zero_mul, zero_add, one_pow, mul_one] at h1
  refine ⟨?_, h1⟩
  by_contra h
  rw [integral_undef h] at h1
  exact (Real.exp_pos _).ne h1

/-- Under the change of measure by `exp (a G)` the variable `Y` is only shifted. -/
private lemma tilt_map {Y G : Ω → ℝ}
    (hg : ∀ s a : ℝ, HasGaussianLaw (fun ω => s * Y ω + a * G ω) P)
    (hY0 : ∫ ω, Y ω ∂P = 0) (hG0 : ∫ ω, G ω ∂P = 0) (a : ℝ) :
    (P.tilted fun ω => a * G ω).map (fun ω => Y ω - a * cov[Y, G; P]) = P.map Y := by
  have hY : HasGaussianLaw Y P := by simpa using hg 1 0
  have hI : Integrable (fun ω => Real.exp (a * G ω)) P := by
    simpa using (pair_exp hg hY0 hG0 0 a).1
  have hT := isProbabilityMeasure_tilted hI
  have hac : (P.tilted fun ω => a * G ω) ≪ P := tilted_absolutelyContinuous P _
  have hm : mgf (fun ω => Y ω - a * cov[Y, G; P]) (P.tilted fun ω => a * G ω) = mgf Y P := by
    funext s
    have h1 := (pair_exp hg hY0 hG0 s a).2
    have h2 := (pair_exp hg hY0 hG0 0 a).2
    have h3 := (pair_exp hg hY0 hG0 s 0).2
    simp only [zero_mul, zero_add, add_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at h2 h3
    have h4 : ∀ ω, ((fun ω => a * G ω) + fun ω => s * (Y ω - a * cov[Y, G; P])) ω =
        -(s * a * cov[Y, G; P]) + (s * Y ω + a * G ω) := fun ω => by
      simp only [Pi.add_apply]; ring
    rw [mgf, mgf, integral_exp_tilted, h3, h2]
    simp only [h4, Real.exp_add (-(s * a * cov[Y, G; P]))]
    rw [integral_const_mul, h1, ← Real.exp_add, ← Real.exp_sub]
    congr 1
    ring
  have hset : integrableExpSet Y P = Set.univ := by
    ext s
    simpa [integrableExpSet] using (pair_exp hg hY0 hG0 s 0).1
  refine Measure.ext_of_complexMGF_eq ((hY.aemeasurable.mono_ac hac).sub_const _)
    hY.aemeasurable ?_
  funext z
  refine (eqOn_complexMGF_of_mgf hm.symm ?_).symm
  simp [hset]

theorem tilt_brownian (hW : IsBrownianReal W P) (hm : ∀ t, Measurable (W t)) (a : ℝ) (q : ℝ≥0) :
    IsBrownianReal (fun t ω => W t ω - a * (min t q : ℝ≥0)) (P.tilted fun ω => a * W q ω) := by
  have hP := hW.toIsPreBrownianReal
  have hI : Integrable (fun ω => Real.exp (a * W q ω)) P := by
    have h := (hP.hasLaw_eval q).map_eq
    have h1 : Integrable (fun x => Real.exp (a * x)) (P.map (W q)) := by
      rw [h]; exact integrable_exp_mul_gaussianReal a
    exact (integrable_map_measure (by fun_prop) (hm q).aemeasurable).mp h1
  have hT := isProbabilityMeasure_tilted hI
  have hac : (P.tilted fun ω => a * W q ω) ≪ P := tilted_absolutelyContinuous P _
  refine ⟨⟨fun I => ⟨?_, ?_⟩⟩, ?_⟩
  · refine Measurable.aemeasurable (Measurable.of_eval fun i => ?_)
    exact (hm i).sub_const _
  · have hV' : Measurable fun ω => I.restrict fun t => W t ω - a * (min t q : ℝ≥0) :=
      Measurable.of_eval fun i => (hm i).sub_const _
    have hV : Measurable fun ω => I.restrict fun t => W t ω :=
      Measurable.of_eval fun i => hm i
    rw [← (hP.hasLaw I).map_eq]
    have := (Measure.isProbabilityMeasure_map_iff (μ := P) hV.aemeasurable).mpr inferInstance
    have := (Measure.isProbabilityMeasure_map_iff (μ := P.tilted fun ω => a * W q ω)
      hV'.aemeasurable).mpr hT
    refine Measure.ext_of_charFunDual ?_
    funext L
    rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
      Measure.map_map (by fun_prop) hV', Measure.map_map (by fun_prop) hV]
    have hL : ∀ v : I → ℝ, L v = ∑ i, L (Pi.single i 1) * v i := fun v => by
      conv_lhs => rw [pi_eq_sum_univ' v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    set Y : Ω → ℝ := fun ω => ∑ i : I, L (Pi.single i 1) * W i ω with hYdef
    have hg : ∀ s b : ℝ, HasGaussianLaw (fun ω => s * Y ω + b * W q ω) P := fun s b => by
      obtain ⟨J, hq, hI⟩ : ∃ J : Finset ℝ≥0, q ∈ J ∧ ∀ i : I, i.1 ∈ J :=
        ⟨insert q I, Finset.mem_insert_self q I, fun i => Finset.mem_insert_of_mem i.2⟩
      have h1 := hP.isGaussianProcess.hasGaussianLaw J
      let M : (J → ℝ) →L[ℝ] ℝ :=
        s • ∑ i : I, L (Pi.single i 1) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ) ⟨i.1, hI i⟩ +
        b • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ) ⟨q, hq⟩
      have h2 := h1.map M
      refine h2.congr (Eventually.of_forall fun ω => ?_)
      simp [M, Y, ContinuousLinearMap.sum_apply]
    have hY0 : ∫ ω, Y ω ∂P = 0 := by
      simp only [hYdef]
      rw [integral_finset_sum _ fun (i : I) _ => (hP.integrable_eval i).const_mul _]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [integral_const_mul, hP.integral_eval, mul_zero]
    have hκ : cov[Y, W q; P] = ∑ i : I, L (Pi.single i 1) * (min (i : ℝ≥0) q : ℝ≥0) := by
      have h2 : ∀ t, MemLp (W t) 2 P := fun t =>
        (hP.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
      rw [hYdef, covariance_fun_sum_left (fun i : I => (h2 i).const_mul _) (h2 q)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [covariance_const_mul_left, hP.covariance_eval]
    have h := tilt_map hg hY0 (hP.integral_eval q) a
    have e1 : (L ∘ fun ω => I.restrict fun t => W t ω - a * (min t q : ℝ≥0)) =
        fun ω => Y ω - a * cov[Y, W q; P] := by
      funext ω
      simp only [Function.comp_apply]
      rw [hL, hκ, hYdef, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Finset.restrict]
      ring
    have e2 : (L ∘ fun ω => I.restrict fun t => W t ω) = Y := by
      funext ω
      simp only [Function.comp_apply]
      rw [hL]
      rfl
    rw [e1, e2, h]
  · filter_upwards [hac.ae_le hW.cont] with ω hω
    fun_prop

end SpinGlass.Sph
