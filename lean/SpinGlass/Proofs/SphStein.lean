-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.SphDefs
public import SpinGlass.Proofs.Regular
public import SpinGlass.Proofs.RegClosure
public import SpinGlass.Proofs.MomIbp
public import SpinGlass.Proofs.MomCov

/-! Gaussian integration by parts for finitely many values of the field. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Sph

/-! ### Integration by parts for `C¹` functions of exponential growth -/

private theorem exp_abs_le (c x : ℝ) :
    Real.exp (c * |x|) ≤ Real.exp (c * x) + Real.exp (-c * x) := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-c * x)]
  · rw [abs_of_nonpos hx, show c * -x = -c * x by ring]; linarith [Real.exp_pos (c * x)]

private theorem gauss_exp (v : ℝ≥0) (c : ℝ) :
    Integrable (fun x : ℝ => Real.exp (c * |x|)) (gaussianReal 0 v) ∧
      ∫ x, Real.exp (c * |x|) ∂gaussianReal 0 v ≤ 2 * Real.exp (c ^ 2 * v / 2) := by
  have h1 : Integrable (fun x : ℝ => Real.exp (c * x)) (gaussianReal 0 v) :=
    integrable_exp_mul_gaussianReal c
  have h2 : Integrable (fun x : ℝ => Real.exp (-c * x)) (gaussianReal 0 v) :=
    integrable_exp_mul_gaussianReal (-c)
  have h3 : Integrable (fun x : ℝ => Real.exp (c * |x|)) (gaussianReal 0 v) := by
    refine (h1.add h2).mono' (by fun_prop) (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact exp_abs_le c x
  have hm : ∀ t : ℝ, ∫ x, Real.exp (t * x) ∂gaussianReal 0 v = Real.exp (t ^ 2 * v / 2) := fun t => by
    have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) t
    simp only [mgf, id] at h
    rw [h]
    congr 1
    ring
  refine ⟨h3, (integral_mono h3 (h1.add h2) fun x => exp_abs_le c x).trans (le_of_eq ?_)⟩
  simp only [Pi.add_apply]
  rw [integral_add h1 h2, hm, hm, neg_sq]
  ring

private theorem growth_nonneg {f : ℝ → ℝ} {M : ℝ} (hf : ∀ x, |f x| ≤ M * Real.exp (M * |x|)) :
    0 ≤ M := by
  have h := hf 0
  simp only [abs_zero, mul_zero, Real.exp_zero, mul_one] at h
  exact (abs_nonneg _).trans h

private theorem gauss_int {f : ℝ → ℝ} {M : ℝ} (hc : Continuous f)
    (hf : ∀ x, |f x| ≤ M * Real.exp (M * |x|)) : Integrable f (gaussianReal 0 1) :=
  ((gauss_exp 1 M).1.const_mul M).mono' hc.aestronglyMeasurable (.of_forall hf)

private theorem gauss_vol {f : ℝ → ℝ} (hf : Integrable f (gaussianReal 0 1)) :
    Integrable (fun x => f x * gaussianPDFReal 0 1 x) volume := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff_integrable_smul₀' (measurable_gaussianPDF 0 1).aemeasurable
      (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hf
  simpa [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 _), mul_comm] using hf

private theorem mul_growth {f : ℝ → ℝ} {M : ℝ} (hf : ∀ x, |f x| ≤ M * Real.exp (M * |x|)) (x : ℝ) :
    |x * f x| ≤ (M + 1) * Real.exp ((M + 1) * |x|) := by
  have hM := growth_nonneg hf
  have h1 : |x| ≤ Real.exp |x| := by linarith [Real.add_one_le_exp |x|]
  rw [abs_mul, add_one_mul M |x|, Real.exp_add]
  calc |x| * |f x| ≤ Real.exp |x| * (M * Real.exp (M * |x|)) :=
        mul_le_mul h1 (hf x) (abs_nonneg _) (Real.exp_nonneg _)
    _ = M * (Real.exp (M * |x|) * Real.exp |x|) := by ring
    _ ≤ (M + 1) * (Real.exp (M * |x|) * Real.exp |x|) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)

private theorem ibp_line {f f' : ℝ → ℝ} {M : ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (hc : Continuous f') (hf : ∀ x, |f x| ≤ M * Real.exp (M * |x|))
    (hf' : ∀ x, |f' x| ≤ M * Real.exp (M * |x|)) :
    ∫ x, x * f x ∂gaussianReal 0 1 = ∫ x, f' x ∂gaussianReal 0 1 := by
  have hcf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have h1 := integral_mul_deriv_eq_deriv_mul_of_integrable (u := f) (u' := f')
    (v := gaussianPDFReal 0 1) (v' := fun x => -x * gaussianPDFReal 0 1 x) (fun x _ => hd x)
    (fun x _ => gaussPdf_deriv x)
    (by
      have h2 := (gauss_vol (gauss_int (continuous_id.mul hcf) (mul_growth hf))).neg
      refine h2.congr (ae_of_all _ fun x => ?_)
      simp only [Pi.neg_apply, Pi.mul_apply, id]; ring)
    (gauss_vol (gauss_int hc hf')) (gauss_vol (gauss_int hcf hf))
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  have e1 : ∫ x, gaussianPDFReal 0 1 x * (x * f x) = -∫ x, f x * (-x * gaussianPDFReal 0 1 x) := by
    rw [← integral_neg]; congr 1; funext x; ring
  rw [e1, h1, neg_neg]
  congr 1; funext x; ring

section Std
variable {E : Type} [Fintype E] [DecidableEq E]

private theorem std_int {F : (E → ℝ) → ℝ} {C : ℝ} (hc : Continuous F)
    (hF : ∀ y, |F y| ≤ C * Real.exp (C * ∑ l, |y l|)) : Integrable F (stdG E) := by
  have h : Integrable (fun y : E → ℝ => ∏ l, Real.exp (C * |y l|)) (stdG E) := by
    unfold stdG
    exact Integrable.fintype_prod (f := fun (_ : E) x => Real.exp (C * |x|))
      fun _ => (gauss_exp 1 C).1
  refine (h.const_mul C).mono' hc.aestronglyMeasurable (.of_forall fun y => ?_)
  rw [← Real.exp_sum, ← Finset.mul_sum]
  exact hF y

private theorem update_growth {F : (E → ℝ) → ℝ} {C : ℝ}
    (hF : ∀ y, |F y| ≤ C * Real.exp (C * ∑ l, |y l|)) (y : E → ℝ) (e : E) :
    ∀ u, |F (Function.update y e u)| ≤ (C * Real.exp (C * ∑ l, |y l|)) *
      Real.exp ((C * Real.exp (C * ∑ l, |y l|)) * |u|) := by
  have hC : 0 ≤ C := by
    have h := hF 0
    simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero, mul_zero, Real.exp_zero, mul_one] at h
    exact (abs_nonneg _).trans h
  have hS : 0 ≤ ∑ l, |y l| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  intro u
  have h1 : ∑ l, |Function.update y e u l| ≤ |u| + ∑ l, |y l| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e), Function.update_self]
    gcongr
    refine (Finset.sum_congr rfl fun l hl => ?_).le.trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset e _) fun _ _ _ => abs_nonneg _)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  have h2 : C ≤ C * Real.exp (C * ∑ l, |y l|) :=
    le_mul_of_one_le_right hC (Real.one_le_exp (by positivity))
  calc |F (Function.update y e u)| ≤ C * Real.exp (C * ∑ l, |Function.update y e u l|) := hF _
    _ ≤ C * Real.exp (C * (|u| + ∑ l, |y l|)) := by gcongr
    _ = C * Real.exp (C * ∑ l, |y l|) * Real.exp (C * |u|) := by rw [mul_add, Real.exp_add]; ring
    _ ≤ _ := by gcongr

/-- Integration by parts in one standard coordinate. -/
private theorem std_ibp {F : (E → ℝ) → ℝ} {C : ℝ} (hd : ContDiff ℝ 1 F)
    (hF : ∀ y, |F y| ≤ C * Real.exp (C * ∑ l, |y l|)) (e : E)
    (hF' : ∀ y, |pd e F y| ≤ C * Real.exp (C * ∑ l, |y l|)) :
    Integrable (fun g => g e * F g) (stdG E) ∧
      ∫ g, g e * F g ∂stdG E = ∫ g, pd e F g ∂stdG E := by
  have hC : 0 ≤ C := by
    have h := hF 0
    simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero, mul_zero, Real.exp_zero, mul_one] at h
    exact (abs_nonneg _).trans h
  have hc : Continuous F := hd.continuous
  have hc' : Continuous (pd e F) :=
    (hd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hmp := stdG_update e
  have hi1 : Integrable (fun g : E → ℝ => g e * F g) (stdG E) := by
    refine std_int (C := C + 1) ((continuous_apply e).mul hc) fun y => ?_
    have h1 : |y e| ≤ ∑ l, |y l| :=
      Finset.single_le_sum (f := fun l => |y l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ e)
    have h2 : |y e| ≤ Real.exp (∑ l, |y l|) := by
      linarith [Real.add_one_le_exp (∑ l, |y l|)]
    rw [abs_mul, add_one_mul C (∑ l, |y l|), Real.exp_add]
    calc |y e| * |F y| ≤ Real.exp (∑ l, |y l|) * (C * Real.exp (C * ∑ l, |y l|)) :=
          mul_le_mul h2 (hF y) (abs_nonneg _) (Real.exp_nonneg _)
      _ = C * (Real.exp (C * ∑ l, |y l|) * Real.exp (∑ l, |y l|)) := by ring
      _ ≤ (C + 1) * (Real.exp (C * ∑ l, |y l|) * Real.exp (∑ l, |y l|)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hi2 : Integrable (pd e F) (stdG E) := std_int hc' hF'
  have hit : ∀ {G : (E → ℝ) → ℝ}, Integrable G (stdG E) → ∫ g, G g ∂stdG E =
      ∫ g, ∫ u, G (Function.update g e u) ∂gaussianReal 0 1 ∂stdG E := by
    intro G hG
    have h1 := hmp.integrable_comp_of_integrable hG
    rw [← integral_prod (fun p : (E → ℝ) × ℝ => G (Function.update p.1 e p.2)) h1]
    conv_lhs => rw [← hmp.map_eq]
    exact integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hG.aestronglyMeasurable)
  refine ⟨hi1, ?_⟩
  rw [hit hi1, hit hi2]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  have hcu : Continuous fun u : ℝ => Function.update g e u := by fun_prop
  have hline : ∀ u, HasDerivAt (fun u => F (Function.update g e u))
      (pd e F (Function.update g e u)) u := fun u =>
    ((hd.differentiable one_ne_zero) (Function.update g e u)).hasFDerivAt.comp_hasDerivAt u
      (hasDerivAt_update g e u)
  have h1 := ibp_line hline (hc'.comp hcu) (update_growth hF g e) (update_growth hF' g e)
  simpa using h1

/-- The law of a linear form of standard Gaussian variables. -/
private theorem std_lin (w : E → ℝ) :
    (stdG E).map (fun g => ∑ i, w i * g i) = gaussianReal 0 (∑ i, w i ^ 2).toNNReal := by
  have h0 : 0 ≤ ∑ i, w i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h := gauss_cov_law (C := Unit) (E := E) (E' := Unit) (fun _ i => w i)
    (fun _ _ => Real.sqrt (∑ i, w i ^ 2)) (fun _ _ => by
      simp only [Finset.univ_unique, Finset.sum_singleton, Real.mul_self_sqrt h0]
      exact Finset.sum_congr rfl fun i _ => by ring)
  have h1 := congrArg (fun m => m.map (Function.eval ())) h
  rw [Measure.map_map (measurable_pi_apply _) (by fun_prop),
    Measure.map_map (measurable_pi_apply _) (by fun_prop)] at h1
  have h2 : (Function.eval () ∘ fun (g : E → ℝ) (_ : Unit) => ∑ i, w i * g i) =
      fun g => ∑ i, w i * g i := rfl
  have h3 : (Function.eval () ∘ fun (g : Unit → ℝ) (_ : Unit) =>
      ∑ i : Unit, Real.sqrt (∑ i, w i ^ 2) * g i) =
      (fun x => Real.sqrt (∑ i, w i ^ 2) * x) ∘ Function.eval () := by
    funext g; simp
  have h4 : (stdG Unit).map ((fun x : ℝ => Real.sqrt (∑ i, w i ^ 2) * x) ∘ Function.eval ()) =
      ((stdG Unit).map (Function.eval ())).map fun x : ℝ => Real.sqrt (∑ i, w i ^ 2) * x :=
    (Measure.map_map (by fun_prop) (measurable_pi_apply ())).symm
  have h5 : (stdG Unit).map (Function.eval ()) = gaussianReal 0 1 :=
    (measurePreserving_eval (fun _ : Unit => gaussianReal 0 1) ()).map_eq
  rw [h2, h3, h4, h5, gaussianReal_map_const_mul] at h1
  rw [h1]
  congr 1
  · simp
  · ext
    simp [Real.sq_sqrt h0, Real.coe_toNNReal _ h0]

end Std

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : Ω → Hil → ℝ}

private theorem IsField.at (hY : IsField β P Y) (v : Hil) : Measurable fun ω => Y ω v :=
  hY.meas.comp measurable_prodMk_right

theorem field_exp (hY : IsField β P Y) (c : ℝ) (v : Hil) :
    Integrable (fun ω => Real.exp (c * |Y ω v|)) P ∧
      ∫ ω, Real.exp (c * |Y ω v|) ∂P ≤ 2 * Real.exp (c ^ 2 * β ^ 2 * ‖v‖ ^ 2 / 2) := by
  have hlaw : P.map (fun ω => Y ω v) = gaussianReal 0 (β ^ 2 * ‖v‖ ^ 2).toNNReal := by
    simpa using hY.gauss {v} fun _ => 1
  have hm := hY.at v
  obtain ⟨h1, h2⟩ := gauss_exp (β ^ 2 * ‖v‖ ^ 2).toNNReal c
  rw [← hlaw] at h1 h2
  rw [integral_map hm.aemeasurable (by fun_prop), Real.coe_toNNReal _ (by positivity)] at h2
  exact ⟨h1.comp_measurable hm, h2.trans (le_of_eq (by congr 2; ring))⟩

/-- Finitely many values of the field are linear forms of standard Gaussian variables. -/
private theorem field_std (hY : IsField β P Y) {J : Type} [Fintype J] (u : J → Hil) :
    ∃ (d : ℕ) (s : J → Fin d → ℝ), (∀ i j, ∑ e, s i e * s j e = β ^ 2 * inner ℝ (u i) (u j)) ∧
      P.map (fun ω j => Y ω (u j)) = (stdG (Fin d)).map fun g j => ∑ e, s j e * g e := by
  classical
  let V : Submodule ℝ Hil := Submodule.span ℝ (Set.range u)
  haveI : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range u)
  let b := stdOrthonormalBasis ℝ V
  let w : J → V := fun j => ⟨u j, Submodule.subset_span ⟨j, rfl⟩⟩
  let s : J → Fin (Module.finrank ℝ V) → ℝ := fun j e => β * inner ℝ (w j) (b e)
  have hs : ∀ i j, ∑ e, s i e * s j e = β ^ 2 * inner ℝ (u i) (u j) := fun i j => by
    have h := b.sum_inner_mul_inner (w i) (w j)
    have h2 : inner ℝ (w i) (w j) = inner ℝ (u i) (u j) := rfl
    rw [← h2, ← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [s]
    rw [real_inner_comm (b e) (w j)]
    ring
  have hmY : Measurable fun ω j => Y ω (u j) := Measurable.of_eval fun j => hY.at (u j)
  have hmS : Measurable fun (g : Fin (Module.finrank ℝ V) → ℝ) j => ∑ e, s j e * g e := by fun_prop
  refine ⟨_, s, hs, ?_⟩
  have hP1 : IsProbabilityMeasure (P.map fun ω j => Y ω (u j)) :=
    (Measure.isProbabilityMeasure_map_iff hmY.aemeasurable).mpr inferInstance
  have hP2 : IsProbabilityMeasure ((stdG (Fin (Module.finrank ℝ V))).map
      fun g j => ∑ e, s j e * g e) :=
    (Measure.isProbabilityMeasure_map_iff hmS.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    Measure.map_map L.continuous.measurable hmY, Measure.map_map L.continuous.measurable hmS]
  let l : J → ℝ := fun j => L (Pi.single j 1)
  have hL : ∀ y : J → ℝ, L y = ∑ j, l j * y j := fun y => by
    have h1 : y = ∑ j, y j • (Pi.single j (1 : ℝ) : J → ℝ) := by
      funext c; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [h1]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have h1 : (L ∘ fun ω j => Y ω (u j)) =
      fun ω => ∑ v ∈ Finset.univ.image u, (∑ j ∈ Finset.univ.filter (fun j => u j = v), l j) *
        Y ω v := by
    funext ω
    simp only [Function.comp, hL]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image u) (g := u)
      fun j _ => Finset.mem_image_of_mem u (Finset.mem_univ j)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2]
  have h2 : ∑ v ∈ Finset.univ.image u, (∑ j ∈ Finset.univ.filter (fun j => u j = v), l j) • v =
      ∑ j, l j • u j := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image u) (g := u)
      fun j _ => Finset.mem_image_of_mem u (Finset.mem_univ j)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2]
  have h3 : (L ∘ fun (g : Fin (Module.finrank ℝ V) → ℝ) j => ∑ e, s j e * g e) =
      fun g => ∑ e, (∑ j, l j * s j e) * g e := by
    funext g
    simp only [Function.comp, hL, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h3, hY.gauss, h2, std_lin]
  congr 3
  have h4 : ‖∑ j, l j • u j‖ ^ 2 = ∑ i, ∑ j, l i * l j * inner ℝ (u i) (u j) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  rw [h4, Finset.mul_sum]
  have h5 : ∀ e, (∑ j, l j * s j e) ^ 2 = ∑ i, ∑ j, l i * l j * (s i e * s j e) := fun e => by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [h5]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, hs]
  ring

/-- A continuous function of finitely many values of the field, of exponential growth, is
integrable. -/
theorem field_growth (hY : IsField β P Y) {m : ℕ} (a : Fin m → Hil) {G : (Fin m → ℝ) → ℝ}
    (hG : Continuous G) (hb : Grow Finset.univ G) :
    Integrable (fun ω => G fun k => Y ω (a k)) P := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨d, s, -, hlaw⟩ := field_std hY a
  have hC0 : 0 ≤ C := by
    have h := hC 0
    simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero, mul_zero, Real.exp_zero, mul_one] at h
    exact (abs_nonneg _).trans h
  have hmY : Measurable fun ω k => Y ω (a k) := Measurable.of_eval fun k => hY.at (a k)
  have hmS : Measurable fun (g : Fin d → ℝ) k => ∑ i, s k i * g i := by fun_prop
  let S : ℝ := ∑ k, ∑ i, |s k i|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsum : ∀ g : Fin d → ℝ, ∑ k, |∑ i, s k i * g i| ≤ S * ∑ i, |g i| := fun g => by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i => |g i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)) (abs_nonneg _)
  have h1 : Integrable (fun g : Fin d → ℝ => G fun k => ∑ i, s k i * g i) (stdG (Fin d)) := by
    refine std_int (C := C * (1 + S)) (hG.comp (by fun_prop)) fun g => (hC _).trans ?_
    have h0 : 0 ≤ ∑ i, |g i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine mul_le_mul (by nlinarith) (Real.exp_le_exp.2 ?_) (Real.exp_nonneg _) (by positivity)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hsum g).trans ?_) hC0
    nlinarith
  have h2 : Integrable G ((stdG (Fin d)).map fun g k => ∑ i, s k i * g i) :=
    (integrable_map_measure hG.aestronglyMeasurable hmS.aemeasurable).2 h1
  rw [← hlaw] at h2
  exact h2.comp_measurable hmY

theorem gaussian_ibp (hY : IsField β P Y) {m : ℕ} (e : Hil) (a : Fin m → Hil)
    {Φ : (Fin m → ℝ) → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    (hg : ∃ C : ℝ, ∀ y, |Φ y| ≤ C * Real.exp (C * ∑ l, |y l|) ∧
      ∀ k, |pd k Φ y| ≤ C * Real.exp (C * ∑ l, |y l|)) :
    ∫ ω, Y ω e * Φ (fun k => Y ω (a k)) ∂P =
      ∑ k, β ^ 2 * inner ℝ e (a k) * ∫ ω, pd k Φ (fun l => Y ω (a l)) ∂P := by
  classical
  obtain ⟨C, hC⟩ := hg
  let u : Option (Fin m) → Hil := fun j => j.elim e a
  obtain ⟨d, s, hs, hlaw⟩ := field_std hY u
  have hC0 : 0 ≤ C := by
    have h := (hC 0).1
    simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero, mul_zero, Real.exp_zero, mul_one] at h
    exact (abs_nonneg _).trans h
  have hmY : Measurable fun ω j => Y ω (u j) := Measurable.of_eval fun j => hY.at (u j)
  have hmS : Measurable fun (g : Fin d → ℝ) j => ∑ i, s j i * g i := by fun_prop
  -- every integral over the field is an integral over standard Gaussian variables
  have move : ∀ G : (Option (Fin m) → ℝ) → ℝ, Continuous G →
      ∫ ω, G (fun j => Y ω (u j)) ∂P = ∫ g, G (fun j => ∑ i, s j i * g i) ∂stdG (Fin d) :=
    fun G hG => by
      rw [← integral_map hmY.aemeasurable hG.aestronglyMeasurable, hlaw,
        integral_map hmS.aemeasurable hG.aestronglyMeasurable]
  let A : Fin d → Fin m → ℝ := fun i k => s (some k) i
  let Ψ : (Fin d → ℝ) → ℝ := fun g => Φ (affine A 0 g)
  have hA : ∀ g k, affine A 0 g k = ∑ i, s (some k) i * g i := fun g k => by simp [affine, A]
  have hAc : ContDiff ℝ 1 fun g : Fin d → ℝ => affine A 0 g := by
    unfold affine; fun_prop
  have hΨ : ContDiff ℝ 1 Ψ := hΦ.comp hAc
  have hpdc : ∀ k, Continuous (pd k Φ) := fun k =>
    (hΦ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hpd : ∀ i g, pd i Ψ g = ∑ k, A i k * pd k Φ (affine A 0 g) := fun i g =>
    pd_comp_affine hΦ A 0 i g
  let S : ℝ := ∑ k, ∑ i, |A i k|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsum : ∀ g : Fin d → ℝ, ∑ k, |affine A 0 g k| ≤ S * ∑ i, |g i| := fun g => by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [hA]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i => |g i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)) (abs_nonneg _)
  have hexp : ∀ g : Fin d → ℝ, C * Real.exp (C * ∑ k, |affine A 0 g k|) ≤
      C * Real.exp (C * (1 + S) * ∑ i, |g i|) := fun g => by
    have h0 : 0 ≤ ∑ i, |g i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC0
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hsum g).trans ?_) hC0
    nlinarith
  have hb1 : ∀ g, |Ψ g| ≤ C * (1 + S) * Real.exp (C * (1 + S) * ∑ i, |g i|) := fun g => by
    refine ((hC _).1.trans (hexp g)).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
    nlinarith
  have hb2 : ∀ i g, |pd i Ψ g| ≤ C * (1 + S) * Real.exp (C * (1 + S) * ∑ i, |g i|) := fun i g => by
    rw [hpd]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k, |A i k * pd k Φ (affine A 0 g)|
        ≤ ∑ k, |A i k| * (C * Real.exp (C * (1 + S) * ∑ i, |g i|)) :=
          Finset.sum_le_sum fun k _ => by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (((hC _).2 k).trans (hexp g)) (abs_nonneg _)
      _ = (∑ k, |A i k|) * (C * Real.exp (C * (1 + S) * ∑ i, |g i|)) := by rw [Finset.sum_mul]
      _ ≤ (1 + S) * (C * Real.exp (C * (1 + S) * ∑ i, |g i|)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1 : ∑ k, |A i k| ≤ S := Finset.sum_le_sum fun k _ =>
            Finset.single_le_sum (f := fun i => |A i k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
          linarith
      _ = _ := by ring
  have hibp := fun i => std_ibp hΨ hb1 i (hb2 i)
  have hint : ∀ k, Integrable (fun g => pd k Φ (affine A 0 g)) (stdG (Fin d)) := fun k =>
    std_int (C := C * (1 + S)) ((hpdc k).comp hAc.continuous) fun g =>
      (((hC _).2 k).trans (hexp g)).trans
        (mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_nonneg _))
  have hleft : ∫ ω, Y ω e * Φ (fun k => Y ω (a k)) ∂P =
      ∫ g, (∑ i, s none i * g i) * Ψ g ∂stdG (Fin d) := by
    have h := move (fun y => y none * Φ fun k => y (some k))
      ((continuous_apply none).mul (hΦ.continuous.comp (by fun_prop)))
    refine h.trans (integral_congr_ae (.of_forall fun g => ?_))
    simp only [Ψ]
    congr 2
    exact funext fun k => (hA g k).symm
  have hright : ∀ k, ∫ ω, pd k Φ (fun l => Y ω (a l)) ∂P =
      ∫ g, pd k Φ (affine A 0 g) ∂stdG (Fin d) := fun k => by
    have h := move (fun y => pd k Φ fun l => y (some l)) ((hpdc k).comp (by fun_prop))
    refine h.trans (integral_congr_ae (.of_forall fun g => ?_))
    exact congrArg (pd k Φ) (funext fun l => (hA g l).symm)
  rw [hleft]
  have h1 : ∀ g : Fin d → ℝ, (∑ i, s none i * g i) * Ψ g = ∑ i, s none i * (g i * Ψ g) := fun g => by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [h1]
  rw [integral_finsetSum _ fun i _ => (hibp i).1.const_mul _]
  have h2 : ∀ i, ∫ g, s none i * (g i * Ψ g) ∂stdG (Fin d) =
      ∑ k, s none i * s (some k) i * ∫ g, pd k Φ (affine A 0 g) ∂stdG (Fin d) := fun i => by
    rw [integral_const_mul, (hibp i).2]
    simp only [hpd]
    rw [integral_finsetSum _ fun k _ => (hint k).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul]
    simp only [A]
    ring
  simp only [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_mul, hs none (some k), hright]
  rfl

end SpinGlass.Sph
