-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.RegIntegral

/-! Gaussian integrals of tame functions. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {f : (ι → ℝ) → ℝ}

private lemma gaussianPDFReal_zero_one (t : ℝ) :
    gaussianPDFReal 0 1 t = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) := by
  simp [gaussianPDFReal]

private lemma hasDerivAt_gaussianPDFReal_zero_one (t : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-t * gaussianPDFReal 0 1 t) t := by
  have hfun : gaussianPDFReal 0 1 =
      fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
    ext x
    exact gaussianPDFReal_zero_one x
  rw [hfun]
  have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-t) t := by
    convert (((hasDerivAt_id t).pow 2).neg.div_const (2 : ℝ)) using 1
    · ext x
      simp
    · simp <;> ring
  convert (h1.exp).const_mul (Real.sqrt (2 * Real.pi))⁻¹ using 1
  ring

private lemma abs_mul_gaussianPDFReal_le {φ : ℝ → ℝ} {C : ℝ}
    (hbound : ∀ t, |φ t| ≤ C * Real.exp (C * |t|)) (t : ℝ) :
    ‖φ t * gaussianPDFReal 0 1 t‖ ≤
      C * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (C ^ 2) * Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
  have hC0 : 0 ≤ C := by
    have h0 := hbound 0
    simp only [abs_zero, mul_zero, Real.exp_zero, mul_one] at h0
    exact le_trans (abs_nonneg _) h0
  have hsqrt_nonneg : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ :=
    inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hpdf_nonneg : 0 ≤ gaussianPDFReal 0 1 t := by
    rw [gaussianPDFReal_zero_one]
    exact mul_nonneg hsqrt_nonneg (Real.exp_pos _).le
  have hsq : C * |t| + -t ^ 2 / 2 ≤ C ^ 2 + -(1 / 4 : ℝ) * t ^ 2 := by
    have h1 : 0 ≤ (|t| / 2 - C) ^ 2 := sq_nonneg _
    have h2 : (C ^ 2 + -(1 / 4 : ℝ) * t ^ 2) - (C * |t| + -t ^ 2 / 2) = (|t| / 2 - C) ^ 2 := by
      rw [← sq_abs t]
      ring
    linarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpdf_nonneg, gaussianPDFReal_zero_one]
  calc |φ t| * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2))
      ≤ C * Real.exp (C * |t|) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right (hbound t) (mul_nonneg hsqrt_nonneg (Real.exp_pos _).le)
    _ = C * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (C * |t| + -t ^ 2 / 2) := by
        rw [Real.exp_add]
        ring
    _ ≤ C * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (C ^ 2 + -(1 / 4 : ℝ) * t ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsq) (mul_nonneg hC0 hsqrt_nonneg)
    _ = C * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (C ^ 2) * Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
        rw [Real.exp_add]
        ring

private lemma integrable_mul_gaussianPDFReal {φ : ℝ → ℝ} (hcont : Continuous φ)
    {C : ℝ} (hbound : ∀ t, |φ t| ≤ C * Real.exp (C * |t|)) :
    Integrable (fun t => φ t * gaussianPDFReal 0 1 t) := by
  have hpdf_cont : Continuous (gaussianPDFReal 0 1) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_gaussianPDFReal_zero_one t).continuousAt
  refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul
    (C * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (C ^ 2))).mono'
    (hcont.mul hpdf_cont).aestronglyMeasurable
    (Filter.Eventually.of_forall (abs_mul_gaussianPDFReal_le hbound))

private lemma tendsto_atTop_mul_gaussianPDFReal {φ : ℝ → ℝ} {C : ℝ}
    (hbound : ∀ t, |φ t| ≤ C * Real.exp (C * |t|)) :
    Filter.Tendsto (fun t => φ t * gaussianPDFReal 0 1 t) Filter.atTop (nhds 0) := by
  have hC0 : 0 ≤ C := by
    have h0 := hbound 0
    simp only [abs_zero, mul_zero, Real.exp_zero, mul_one] at h0
    exact le_trans (abs_nonneg _) h0
  set K : ℝ := C * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (C ^ 2)
  have hK0 : 0 ≤ K :=
    mul_nonneg (mul_nonneg hC0 (inv_nonneg.mpr (Real.sqrt_nonneg _))) (Real.exp_pos _).le
  have hle : ∀ᶠ t : ℝ in Filter.atTop, ‖φ t * gaussianPDFReal 0 1 t‖ ≤ K * Real.exp (-t) := by
    filter_upwards [Filter.eventually_ge_atTop (4 : ℝ)] with t ht
    have h4 : 0 ≤ t * (t - 4) := mul_nonneg (by linarith) (by linarith)
    have h5 : -(1 / 4 : ℝ) * t ^ 2 ≤ -t := by
      have hid : -t - -(1 / 4 : ℝ) * t ^ 2 = (1 / 4 : ℝ) * (t * (t - 4)) := by ring
      linarith
    exact (abs_mul_gaussianPDFReal_le hbound t).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h5) hK0)
  have htend : Filter.Tendsto (fun t : ℝ => K * Real.exp (-t)) Filter.atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot).const_mul K
  exact squeeze_zero_norm' hle htend

private lemma tendsto_atBot_mul_gaussianPDFReal {φ : ℝ → ℝ} {C : ℝ}
    (hbound : ∀ t, |φ t| ≤ C * Real.exp (C * |t|)) :
    Filter.Tendsto (fun t => φ t * gaussianPDFReal 0 1 t) Filter.atBot (nhds 0) := by
  have hC0 : 0 ≤ C := by
    have h0 := hbound 0
    simp only [abs_zero, mul_zero, Real.exp_zero, mul_one] at h0
    exact le_trans (abs_nonneg _) h0
  set K : ℝ := C * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (C ^ 2)
  have hK0 : 0 ≤ K :=
    mul_nonneg (mul_nonneg hC0 (inv_nonneg.mpr (Real.sqrt_nonneg _))) (Real.exp_pos _).le
  have hle : ∀ᶠ t : ℝ in Filter.atBot, ‖φ t * gaussianPDFReal 0 1 t‖ ≤ K * Real.exp t := by
    filter_upwards [Filter.eventually_le_atBot (-4 : ℝ)] with t ht
    have h4 : 0 ≤ (-t) * (-t - 4) := mul_nonneg (by linarith) (by linarith)
    have h5 : -(1 / 4 : ℝ) * t ^ 2 ≤ t := by
      have hid : t - -(1 / 4 : ℝ) * t ^ 2 = (1 / 4 : ℝ) * ((-t) * (-t - 4)) := by ring
      linarith
    exact (abs_mul_gaussianPDFReal_le hbound t).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h5) hK0)
  have htend : Filter.Tendsto (fun t : ℝ => K * Real.exp t) Filter.atBot (nhds 0) := by
    simpa using Real.tendsto_exp_atBot.const_mul K
  exact squeeze_zero_norm' hle htend

private lemma ibp_oneD {h h' : ℝ → ℝ}
    (hderiv : ∀ t, HasDerivAt h (h' t) t)
    (hh'_cont : Continuous h')
    {C : ℝ} (hh_bound : ∀ t, |h t| ≤ C * Real.exp (C * |t|))
    {C' : ℝ} (hh'_bound : ∀ t, |h' t| ≤ C' * Real.exp (C' * |t|)) :
    ∫ t, h' t ∂gaussianReal 0 1 = ∫ t, t * h t ∂gaussianReal 0 1 := by
  have hh_cont : Continuous h :=
    continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  have hth_bound : ∀ t : ℝ, |t * h t| ≤ (C + 1) * Real.exp ((C + 1) * |t|) := by
    intro t
    rw [abs_mul]
    have ht : |t| ≤ Real.exp |t| := by linarith [Real.add_one_le_exp |t|]
    have h2 : |t| * |h t| ≤ Real.exp |t| * (C * Real.exp (C * |t|)) :=
      mul_le_mul ht (hh_bound t) (abs_nonneg _) (Real.exp_pos _).le
    calc |t| * |h t|
        ≤ Real.exp |t| * (C * Real.exp (C * |t|)) := h2
      _ = C * Real.exp ((C + 1) * |t|) := by
          have hexp : Real.exp |t| * Real.exp (C * |t|) = Real.exp ((C + 1) * |t|) := by
            rw [← Real.exp_add]
            congr 1
            ring
          rw [← hexp]
          ring
      _ ≤ (C + 1) * Real.exp ((C + 1) * |t|) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hint1 : Integrable (fun t => h' t * gaussianPDFReal 0 1 t) :=
    integrable_mul_gaussianPDFReal hh'_cont hh'_bound
  have hint2 : Integrable (fun t => (t * h t) * gaussianPDFReal 0 1 t) :=
    integrable_mul_gaussianPDFReal (continuous_id.mul hh_cont) hth_bound
  have hderiv_prod : ∀ t, HasDerivAt (fun x => h x * gaussianPDFReal 0 1 x)
      (h' t * gaussianPDFReal 0 1 t - (t * h t) * gaussianPDFReal 0 1 t) t := by
    intro t
    convert (hderiv t).mul (hasDerivAt_gaussianPDFReal_zero_one t) using 1
    ring
  have hbot : Filter.Tendsto (fun t => h t * gaussianPDFReal 0 1 t) Filter.atBot (nhds 0) :=
    tendsto_atBot_mul_gaussianPDFReal hh_bound
  have htop : Filter.Tendsto (fun t => h t * gaussianPDFReal 0 1 t) Filter.atTop (nhds 0) :=
    tendsto_atTop_mul_gaussianPDFReal hh_bound
  have hzero : ∫ t, (h' t * gaussianPDFReal 0 1 t - (t * h t) * gaussianPDFReal 0 1 t) = 0 := by
    have h := integral_of_hasDerivAt_of_tendsto hderiv_prod (hint1.sub hint2) hbot htop
    simpa using h
  rw [integral_sub hint1 hint2, sub_eq_zero] at hzero
  have hL : ∫ t, h' t ∂gaussianReal 0 1 = ∫ t, h' t * gaussianPDFReal 0 1 t := by
    rw [integral_gaussianReal_eq_integral_smul]
    · congr 1
      ext t
      rw [smul_eq_mul, mul_comm]
    · exact one_ne_zero
  have hR : ∫ t, t * h t ∂gaussianReal 0 1 = ∫ t, (t * h t) * gaussianPDFReal 0 1 t := by
    rw [integral_gaussianReal_eq_integral_smul]
    · congr 1
      ext t
      rw [smul_eq_mul, mul_comm]
    · exact one_ne_zero
  rw [hL, hR]
  exact hzero

private lemma hasDerivAt_update (y : ι → ℝ) (α : ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Function.update y α s) (Pi.single α (1 : ℝ)) t := by
  rw [hasDerivAt_pi]
  intro β
  by_cases h : β = α
  · subst h
    have h1 : (fun s : ℝ => Function.update y β s β) = id := by
      ext s
      simp
    have h2 : (Pi.single β (1 : ℝ) : ι → ℝ) β = 1 := by simp
    rw [h1, h2]
    exact hasDerivAt_id t
  · simpa [h] using hasDerivAt_const t (y β)

private lemma grow_update {g : (ι → ℝ) → ℝ} (hg : Grow Finset.univ g) (y : ι → ℝ) (α : ι) :
    ∃ M : ℝ, ∀ t : ℝ, |g (Function.update y α t)| ≤ M * Real.exp (M * |t|) := by
  obtain ⟨C, hC⟩ := hg
  have hC0 : 0 ≤ C := by
    have h0 := hC 0
    simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero, mul_zero, Real.exp_zero, mul_one] at h0
    exact le_trans (abs_nonneg _) h0
  let S : ℝ := ∑ β ∈ Finset.univ.erase α, |y β|
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hCM : C ≤ C * Real.exp (C * S) :=
    le_mul_of_one_le_right hC0 (Real.one_le_exp (mul_nonneg hC0 hS0))
  have hM0 : 0 ≤ C * Real.exp (C * S) := mul_nonneg hC0 (Real.exp_pos _).le
  refine ⟨C * Real.exp (C * S), fun t => ?_⟩
  have hsum : ∑ β ∈ Finset.univ, |Function.update y α t β| = |t| + S := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α)]
    have hself : Function.update y α t α = t := by simp
    rw [hself]
    congr 1
    refine Finset.sum_congr rfl fun β hβ => ?_
    have hne : β ≠ α := Finset.ne_of_mem_erase hβ
    simp [hne]
  calc |g (Function.update y α t)|
      ≤ C * Real.exp (C * ∑ β ∈ Finset.univ, |Function.update y α t β|) := hC _
    _ = C * Real.exp (C * (|t| + S)) := by rw [hsum]
    _ = C * Real.exp (C * S) * Real.exp (C * |t|) := by
        rw [mul_add, Real.exp_add]
        ring
    _ ≤ C * Real.exp (C * S) * Real.exp (C * Real.exp (C * S) * |t|) := by
        apply mul_le_mul_of_nonneg_left _ hM0
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_right hCM (abs_nonneg t)

private lemma measurePreserving_update (α : ι) :
    MeasurePreserving (fun p : (ι → ℝ) × ℝ => Function.update p.1 α p.2)
      ((stdG ι).prod (gaussianReal 0 1)) (stdG ι) := by
  have hmeas : Measurable (fun p : (ι → ℝ) × ℝ => Function.update p.1 α p.2) := by
    rw [measurable_pi_iff]
    intro β
    by_cases h : β = α
    · subst h
      simpa using measurable_snd
    · have h1 : (fun p : (ι → ℝ) × ℝ => Function.update p.1 α p.2 β) =
          (fun f : ι → ℝ => f β) ∘ Prod.fst := by
        ext p
        simp [h]
      rw [h1]
      exact (measurable_pi_apply β).comp measurable_fst
  refine ⟨hmeas, ?_⟩
  have hboxes : ∀ s : ι → Set ℝ, (∀ i, MeasurableSet (s i)) →
      (Measure.map (fun p : (ι → ℝ) × ℝ => Function.update p.1 α p.2)
        ((stdG ι).prod (gaussianReal 0 1))) (Set.univ.pi s) =
        ∏ i : ι, gaussianReal 0 1 (s i) := by
    intro s hs
    rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
    have hpre : (fun p : (ι → ℝ) × ℝ => Function.update p.1 α p.2) ⁻¹' Set.univ.pi s =
        Set.univ.pi (Function.update s α Set.univ) ×ˢ s α := by
      ext ⟨y, t⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
      constructor
      · intro h
        refine ⟨fun β => ?_, ?_⟩
        · by_cases hβ : β = α
          · subst hβ; simp
          · simpa [hβ] using h β
        · simpa using h α
      · rintro ⟨hy, ht⟩ β
        by_cases hβ : β = α
        · subst hβ; simpa using ht
        · simpa [hβ] using hy β
    rw [hpre, Measure.prod_prod]
    change (Measure.pi fun _ : ι => gaussianReal 0 1)
      (Set.univ.pi (Function.update s α Set.univ)) * gaussianReal 0 1 (s α) = _
    rw [Measure.pi_pi]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i => gaussianReal 0 1 (Function.update s α Set.univ i)) (Finset.mem_univ α)]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i => gaussianReal 0 1 (s i)) (Finset.mem_univ α)]
    have h1 : gaussianReal 0 1 (Function.update s α Set.univ α) = 1 := by
      have : Function.update s α Set.univ α = Set.univ := by simp
      rw [this, measure_univ]
    have h2 : ∏ i ∈ Finset.univ.erase α, gaussianReal 0 1 (Function.update s α Set.univ i) =
        ∏ i ∈ Finset.univ.erase α, gaussianReal 0 1 (s i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ α := Finset.ne_of_mem_erase hi
      simp [hne]
    rw [h1, one_mul, h2, mul_comm]
  change Measure.map _ _ = Measure.pi fun _ : ι => gaussianReal 0 1
  first
    | exact Measure.pi_eq hboxes
    | exact (Measure.pi_eq hboxes).symm
    | exact Measure.pi_eq (fun s hs => (hboxes s hs).symm)
    | exact (Measure.pi_eq (fun s hs => (hboxes s hs).symm)).symm

private lemma integral_stdG_eq_iterated {g : (ι → ℝ) → ℝ} (hg : Integrable g (stdG ι)) (α : ι) :
    ∫ y, g y ∂stdG ι = ∫ y, ∫ t, g (Function.update y α t) ∂gaussianReal 0 1 ∂stdG ι := by
  have hmp := measurePreserving_update (ι := ι) α
  have hg_comp : Integrable (fun p : (ι → ℝ) × ℝ => g (Function.update p.1 α p.2))
      ((stdG ι).prod (gaussianReal 0 1)) := by
    exact (integrable_map_measure
      (by rw [hmp.map_eq]; exact hg.aestronglyMeasurable)
      hmp.measurable.aemeasurable).mp (by rw [hmp.map_eq]; exact hg)
  have h1 : ∫ y, g y ∂stdG ι =
      ∫ p : (ι → ℝ) × ℝ, g (Function.update p.1 α p.2) ∂((stdG ι).prod (gaussianReal 0 1)) := by
    conv_lhs => rw [← hmp.map_eq]
    exact integral_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact hg.aestronglyMeasurable)
  rw [h1]
  exact integral_prod _ hg_comp

/-- Gaussian integration by parts. -/
theorem Tame.ibp (hf : Tame f) (α : ι) : ∫ y, pd α f y ∂stdG ι = ∫ y, y α * f y ∂stdG ι := by
  have hf_pd : Tame (pd α f) := hf.pd α
  have hxf : Tame (fun y => y α * f y) := (reg_coord (Finset.mem_univ α)).mul hf
  rw [integral_stdG_eq_iterated hf_pd.integrable α,
      integral_stdG_eq_iterated hxf.integrable α]
  congr 1
  ext y
  obtain ⟨C, hC⟩ := grow_update hf.grow y α
  obtain ⟨C', hC'⟩ := grow_update hf_pd.grow y α
  have hderiv : ∀ t, HasDerivAt (fun s => f (Function.update y α s))
      (pd α f (Function.update y α t)) t := fun t =>
    HasFDerivAt.comp_hasDerivAt t
      (((hf 1).1.differentiable (by simp) (Function.update y α t)).hasFDerivAt)
      (hasDerivAt_update y α t)
  have hh'_cont : Continuous (fun t => pd α f (Function.update y α t)) :=
    (hf_pd 0).1.comp (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_update y α t).continuousAt)
  have h1D := ibp_oneD hderiv hh'_cont hC hC'
  rw [h1D]
  congr 1
  ext t
  simp

end SpinGlass
