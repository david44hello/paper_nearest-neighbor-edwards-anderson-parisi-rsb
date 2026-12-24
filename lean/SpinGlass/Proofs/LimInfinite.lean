-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimGauss
public import SpinGlass.Proofs.LimReplica
public import SpinGlass.Proofs.LimWeight
public import SpinGlass.Proofs.LimPsi
public import SpinGlass.Proofs.SphSample

/-! The approximation of the normalizer in the limit model. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Cav

variable {β : ℝ} {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
  {G : Ω₁ → ProbabilityMeasure Hil} {Y : Ω₂ → Hil → ℝ}

/-! ### The smoothed field at finitely many vectors -/
section Field
variable {ι : Type}

/-- The field at the vectors `v` with independent variables `x`. -/
private def fld (β : ℝ) (Y : Ω₂ → Hil → ℝ) (ω : Ω₂) (v : ι → Hil) (x : ι → ℝ) (i : ι) : ℝ :=
  Y ω (v i) + β * Real.sqrt (1 - ‖v i‖ ^ 2) * x i

private lemma fld_meas (hY : Sph.IsField β P₂ Y) :
    Measurable fun q : Ω₂ × ((ι → Hil) × (ι → ℝ)) => fld β Y q.1 q.2.1 q.2.2 := by
  refine Measurable.of_eval fun i => ?_
  have h1 : Measurable fun q : Ω₂ × ((ι → Hil) × (ι → ℝ)) => q.2.1 i :=
    (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
  have h2 : Measurable fun q : Ω₂ × ((ι → Hil) × (ι → ℝ)) => q.2.2 i :=
    (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
  exact (hY.meas.comp (measurable_fst.prodMk h1)).add
    ((((measurable_const.sub (h1.norm.pow_const 2)).sqrt).const_mul β).mul h2)

private lemma ball_pi [Fintype ι] {μ : Measure Hil} [IsProbabilityMeasure μ]
    (h : ∀ᵐ v ∂μ, ‖v‖ ≤ 1) : ∀ᵐ v ∂Measure.pi (fun _ : ι => μ), ∀ i, ‖v i‖ ≤ 1 :=
  ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun _ : ι => μ) i).quasiMeasurePreserving.ae h

private lemma pi_meas (hG : Measurable G) (ι : Type) [Fintype ι] :
    Measurable fun ω => Measure.pi fun _ : ι => (G ω : Measure Hil) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (S := Set.univ.pi '' Set.univ.pi fun _ : ι => {s : Set Hil | MeasurableSet s})
    generateFrom_pi.symm isPiSystem_pi ?_
  rintro S ⟨t, ht, rfl⟩
  have ht' : ∀ i, MeasurableSet (t i) := fun i => ht i (Set.mem_univ i)
  simp_rw [Measure.pi_pi]
  exact Finset.measurable_prod _ fun i _ =>
    (Measure.measurable_coe (ht' i)).comp (measurable_subtype_coe.comp hG)

variable [Fintype ι]

/-- Independent vectors from `G`. -/
private def kpi (hG : Measurable G) (ι : Type) [Fintype ι] : Kernel (Ω₁ × Ω₂) (ι → Hil) :=
  ⟨fun w => Measure.pi fun _ : ι => (G w.1 : Measure Hil), (pi_meas hG ι).comp measurable_fst⟩

private instance kpi_markov (hG : Measurable G) :
    IsMarkovKernel (kpi hG ι : Kernel (Ω₁ × Ω₂) (ι → Hil)) :=
  ⟨fun w => inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : ι => (G w.1 : Measure Hil)))⟩

/-- Vectors from `G` and standard normal variables. -/
private def ker (hG : Measurable G) (ι : Type) [Fintype ι] :
    Kernel (Ω₁ × Ω₂) ((ι → Hil) × (ι → ℝ)) :=
  (kpi hG ι) ×ₖ Kernel.const _ (stdG ι)

private lemma ker_apply (hG : Measurable G) (w : Ω₁ × Ω₂) :
    ker hG ι w = (Measure.pi fun _ : ι => (G w.1 : Measure Hil)).prod (stdG ι) := by
  unfold ker
  rw [Kernel.prod_apply]
  rfl

private instance ker_markov (hG : Measurable G) :
    IsMarkovKernel (ker hG ι : Kernel (Ω₁ × Ω₂) ((ι → Hil) × (ι → ℝ))) :=
  ⟨fun w => by rw [ker_apply]; infer_instance⟩

/-- The mean over the vectors and the normal variables. -/
private def av (β : ℝ) (G : Ω₁ → ProbabilityMeasure Hil) (Y : Ω₂ → Hil → ℝ)
    (Ψ : (ι → Hil) → ℝ) (Φ : (ι → ℝ) → ℝ) (w : Ω₁ × Ω₂) : ℝ :=
  ∫ q, Ψ q.1 * Φ (fld β Y w.2 q.1 q.2)
    ∂(Measure.pi fun _ : ι => (G w.1 : Measure Hil)).prod (stdG ι)

/-- The mean over the field and the normal variables. -/
private def gm (β : ℝ) (P₂ : Measure Ω₂) (Y : Ω₂ → Hil → ℝ) (Φ : (ι → ℝ) → ℝ) (v : ι → Hil) : ℝ :=
  ∫ p, Φ (fld β Y p.1 v p.2) ∂P₂.prod (stdG ι)

private lemma gm_meas (hY : Sph.IsField β P₂ Y) {Φ : (ι → ℝ) → ℝ} (hΦ : Continuous Φ) :
    Measurable (gm β P₂ Y Φ) := by
  have h : Measurable fun q : (ι → Hil) × (Ω₂ × (ι → ℝ)) => Φ (fld β Y q.2.1 q.1 q.2.2) :=
    hΦ.measurable.comp ((fld_meas hY).comp ((measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := P₂.prod (stdG ι))).measurable

variable [DecidableEq ι]

private lemma gm_eq (hY : Sph.IsField β P₂ Y) {Φ : (ι → ℝ) → ℝ} (hΦ : Continuous Φ)
    (hT : Tail Φ) {v : ι → Hil} (hv : ∀ i, ‖v i‖ ≤ 1) :
    gm β P₂ Y Φ v = gaussMean (fun i j => β ^ 2 * full v i j) Φ :=
  (smear_law hY hv hΦ hT).2

private lemma full_bound {v : ι → Hil} (hv : ∀ i, ‖v i‖ ≤ 1) (i j : ι) :
    |β ^ 2 * full v i j| ≤ β ^ 2 := by
  have h : |full v i j| ≤ 1 := by
    unfold full
    split_ifs
    · simp
    · exact (abs_real_inner_le_norm _ _).trans
        (mul_le_one₀ (hv i) (norm_nonneg _) (hv j))
  rw [abs_mul, abs_of_nonneg (sq_nonneg β)]
  exact mul_le_of_le_one_right (sq_nonneg β) h

omit [DecidableEq ι] in
private lemma tail_abs {Φ : (ι → ℝ) → ℝ} (hT : Tail Φ) : Tail fun z => |Φ z| := by
  obtain ⟨D, hD⟩ := hT
  exact ⟨D, fun z => by rw [abs_abs]; exact hD z⟩

private lemma gm_bound (hY : Sph.IsField β P₂ Y) {Φ : (ι → ℝ) → ℝ} (hΦ : Continuous Φ)
    (hT : Tail Φ) : ∃ K, 0 ≤ K ∧ ∀ v : ι → Hil, (∀ i, ‖v i‖ ≤ 1) →
      |gm β P₂ Y Φ v| ≤ K ∧ ∫ p, |Φ (fld β Y p.1 v p.2)| ∂P₂.prod (stdG ι) ≤ K := by
  obtain ⟨K₁, h₁⟩ := gaussMean_bound hΦ hT (β ^ 2)
  obtain ⟨K₂, h₂⟩ := gaussMean_bound hΦ.abs (tail_abs hT) (β ^ 2)
  have h0 : 0 ≤ K₁ := (abs_nonneg _).trans (h₁ 0 fun i j => by simpa using sq_nonneg β)
  refine ⟨max K₁ K₂, h0.trans (le_max_left _ _), fun v hv => ⟨?_, ?_⟩⟩
  · rw [gm_eq hY hΦ hT hv]
    exact (h₁ _ (full_bound hv)).trans (le_max_left _ _)
  · have h3 := gm_eq hY hΦ.abs (tail_abs hT) hv
    refine (h3.trans_le (le_abs_self _)).trans ((h₂ _ (full_bound hv)).trans (le_max_right _ _))

/-- Exchange of the integrals over the vectors and over the field. -/
private lemma fub (hG : Measurable G) (hb : ∀ᵐ ω ∂P₁, ∀ᵐ v ∂(G ω : Measure Hil), ‖v‖ ≤ 1)
    (hY : Sph.IsField β P₂ Y) {Ψ : (ι → Hil) → ℝ} (hΨ : Measurable Ψ) {B : ℝ}
    (hB : ∀ v, |Ψ v| ≤ B) {Φ : (ι → ℝ) → ℝ} (hΦ : Continuous Φ) (hT : Tail Φ) :
    (∀ᵐ w ∂P₁.prod P₂, Integrable (fun q : (ι → Hil) × (ι → ℝ) =>
      Ψ q.1 * Φ (fld β Y w.2 q.1 q.2))
        ((Measure.pi fun _ : ι => (G w.1 : Measure Hil)).prod (stdG ι))) ∧
    Integrable (av β G Y Ψ Φ) (P₁.prod P₂) ∧
    ∫ w, av β G Y Ψ Φ w ∂P₁.prod P₂ =
      ∫ ω, ∫ v, Ψ v * gm β P₂ Y Φ v ∂Measure.pi (fun _ : ι => (G ω : Measure Hil)) ∂P₁ := by
  obtain ⟨K, hK0, hK⟩ := gm_bound hY hΦ hT
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  let H' : Ω₂ × ((ι → Hil) × (ι → ℝ)) → ℝ := fun q => Ψ q.2.1 * Φ (fld β Y q.1 q.2.1 q.2.2)
  have hH' : Measurable H' := (hΨ.comp (measurable_fst.comp measurable_snd)).mul
    (hΦ.measurable.comp (fld_meas hY))
  have J : ∀ᵐ ω ∂P₁, Integrable H'
      (P₂.prod ((Measure.pi fun _ : ι => (G ω : Measure Hil)).prod (stdG ι))) ∧
      ∫ q, ‖H' q‖ ∂P₂.prod ((Measure.pi fun _ : ι => (G ω : Measure Hil)).prod (stdG ι)) ≤ B * K ∧
      ∫ q, H' q ∂P₂.prod ((Measure.pi fun _ : ι => (G ω : Measure Hil)).prod (stdG ι)) =
        ∫ v, Ψ v * gm β P₂ Y Φ v ∂Measure.pi (fun _ : ι => (G ω : Measure Hil)) := by
    filter_upwards [hb] with ω hω
    set μ : Measure (ι → Hil) := Measure.pi fun _ : ι => (G ω : Measure Hil) with hμ
    have r : MeasurePreserving (fun q : (ι → Hil) × (Ω₂ × (ι → ℝ)) => (q.2.1, (q.1, q.2.2)))
        (μ.prod (P₂.prod (stdG ι))) (P₂.prod (μ.prod (stdG ι))) :=
      (measurePreserving_prodAssoc P₂ μ (stdG ι)).comp
        (((Measure.measurePreserving_swap (μ := μ) (ν := P₂)).prod
          (MeasurePreserving.id (stdG ι))).comp
            ((measurePreserving_prodAssoc μ P₂ (stdG ι)).symm _))
    have hH : Measurable fun q : (ι → Hil) × (Ω₂ × (ι → ℝ)) => H' (q.2.1, (q.1, q.2.2)) :=
      hH'.comp r.measurable
    have hball := ball_pi (ι := ι) hω
    have h1 : ∀ᵐ v ∂μ, Integrable (fun p : Ω₂ × (ι → ℝ) => H' (p.1, (v, p.2)))
        (P₂.prod (stdG ι)) ∧ ∫ p : Ω₂ × (ι → ℝ), ‖H' (p.1, (v, p.2))‖ ∂P₂.prod (stdG ι) ≤ B * K := by
      filter_upwards [hball] with v hv
      refine ⟨(smear_law hY hv hΦ hT).1.const_mul (Ψ v), ?_⟩
      have h2 : ∀ p : Ω₂ × (ι → ℝ), ‖H' (p.1, (v, p.2))‖ =
          |Ψ v| * |Φ (fld β Y p.1 v p.2)| := fun p => by
        rw [Real.norm_eq_abs]; exact abs_mul _ _
      simp only [h2]
      rw [integral_const_mul]
      exact mul_le_mul (hB v) (hK v hv).2 (integral_nonneg fun _ => abs_nonneg _) hB0
    have hi : Integrable (fun q : (ι → Hil) × (Ω₂ × (ι → ℝ)) => H' (q.2.1, (q.1, q.2.2)))
        (μ.prod (P₂.prod (stdG ι))) := by
      refine (integrable_prod_iff hH.aestronglyMeasurable).mpr ⟨h1.mono fun v h => h.1, ?_⟩
      refine Integrable.of_bound
        (hH.stronglyMeasurable.norm.integral_prod_right').aestronglyMeasurable (B * K) ?_
      filter_upwards [h1] with v hv
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact hv.2
    refine ⟨(r.integrable_comp hH'.aestronglyMeasurable).mp hi, ?_, ?_⟩
    · rw [← r.map_eq, integral_map r.measurable.aemeasurable hH'.norm.aestronglyMeasurable,
        integral_prod _ hi.norm]
      refine (integral_mono_ae hi.norm.integral_prod_left (integrable_const (B * K))
        (h1.mono fun v h => h.2)).trans_eq ?_
      simp
    · rw [← r.map_eq, integral_map r.measurable.aemeasurable hH'.aestronglyMeasurable,
        integral_prod _ hi]
      exact integral_congr_ae (ae_of_all _ fun v => integral_const_mul (Ψ v) _)
  let f : (Ω₁ × Ω₂) × ((ι → Hil) × (ι → ℝ)) → ℝ := fun q => H' (q.1.2, q.2)
  have hf : StronglyMeasurable f :=
    (hH'.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable
  have hav : StronglyMeasurable (av β G Y Ψ Φ) := by
    have h := StronglyMeasurable.integral_kernel_prod_right' (κ := ker hG ι) hf
    simp only [ker_apply] at h
    exact h
  have h1 : ∀ᵐ w ∂P₁.prod P₂, Integrable (fun q : (ι → Hil) × (ι → ℝ) =>
      Ψ q.1 * Φ (fld β Y w.2 q.1 q.2))
        ((Measure.pi fun _ : ι => (G w.1 : Measure Hil)).prod (stdG ι)) := by
    have hs := measurableSet_kernel_integrable (κ := (ker hG ι :
      Kernel (Ω₁ × Ω₂) ((ι → Hil) × (ι → ℝ)))) (f := fun w q => f (w, q)) hf
    have h2 := (Measure.ae_prod_mem_iff_ae_ae_mem (μ := P₁) (ν := P₂) hs).mpr ?_
    · filter_upwards [h2] with w hw
      have hw' : Integrable (fun q => f (w, q)) (ker hG ι w) := hw
      rw [ker_apply] at hw'
      exact hw'
    · filter_upwards [J] with ω hω
      filter_upwards [hω.1.prod_right_ae] with ω' h
      change Integrable (fun q => f ((ω, ω'), q)) (ker hG ι (ω, ω'))
      rw [ker_apply]
      exact h
  have h2 : Integrable (av β G Y Ψ Φ) (P₁.prod P₂) := by
    refine (integrable_prod_iff hav.aestronglyMeasurable).mpr
      ⟨J.mono fun ω h => h.1.integral_prod_left, ?_⟩
    refine Integrable.of_bound (hav.norm.integral_prod_right').aestronglyMeasurable (B * K) ?_
    filter_upwards [J] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    refine le_trans ?_ hω.2.1
    rw [integral_prod _ hω.1.norm]
    exact integral_mono_ae hω.1.integral_prod_left.norm hω.1.norm.integral_prod_left
      (ae_of_all _ fun ω' => norm_integral_le_integral_norm _)
  refine ⟨h1, h2, ?_⟩
  rw [integral_prod _ h2]
  refine integral_congr_ae ?_
  filter_upwards [J] with ω hω
  rw [← hω.2.2, integral_prod _ hω.1]
  rfl

end Field

/-! ### From pairs to pairs of families -/

private lemma pi_conv {ι : Type} [Fintype ι] (ν : Measure Hil) [IsProbabilityMeasure ν]
    (F : (ι → Hil × ℝ) → ℝ) :
    ∫ u, F u ∂Measure.pi (fun _ : ι => ν.prod (gaussianReal 0 1)) =
      ∫ q, F (fun i => (q.1 i, q.2 i)) ∂(Measure.pi fun _ : ι => ν).prod (stdG ι) :=
  (measurePreserving_arrowProdEquivProdArrow Hil ℝ ι (fun _ => ν)
    (fun _ => gaussianReal 0 1)).integral_comp' fun q => F fun i => (q.1 i, q.2 i)

private lemma one_conv (ν : Measure Hil) [IsProbabilityMeasure ν] {f : Hil × ℝ → ℝ}
    (hf : Measurable f) : ∫ e, f e ∂ν.prod (gaussianReal 0 1) =
      ∫ q, f (q.1 0, q.2 0) ∂(Measure.pi fun _ : Fin 1 => ν).prod (stdG (Fin 1)) := by
  rw [← pi_conv ν fun u : Fin 1 → Hil × ℝ => f (u 0)]
  exact (integral_comp_eval (μ := fun _ : Fin 1 => ν.prod (gaussianReal 0 1)) (i := 0)
    hf.aestronglyMeasurable).symm

private lemma one_int (ν : Measure Hil) [IsProbabilityMeasure ν] {f : Hil × ℝ → ℝ}
    (hf : Measurable f) (h : Integrable (fun q : (Fin 1 → Hil) × (Fin 1 → ℝ) => f (q.1 0, q.2 0))
      ((Measure.pi fun _ : Fin 1 => ν).prod (stdG (Fin 1)))) :
    Integrable f (ν.prod (gaussianReal 0 1)) := by
  have h1 := ((measurePreserving_arrowProdEquivProdArrow Hil ℝ (Fin 1) (fun _ => ν)
    (fun _ => gaussianReal 0 1)).integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr h
  exact ((measurePreserving_eval (fun _ : Fin 1 => ν.prod (gaussianReal 0 1)) 0).integrable_comp
    hf.aestronglyMeasurable).mp h1

/-! ### Gaussian integrals of one variable -/

private lemma gexp (t : ℝ) (v : ℝ≥0) : Integrable (fun x : ℝ => Real.exp (t * x)) (gaussianReal 0 v) ∧
    ∫ x, Real.exp (t * x) ∂gaussianReal 0 v = Real.exp (v * t ^ 2 / 2) := by
  refine ⟨integrable_exp_mul_gaussianReal t, ?_⟩
  have h := mgf_gaussianReal (X := id) (p := gaussianReal 0 v) HasLaw.id t
  simpa [mgf] using h

private lemma cosh_mean (y s : ℝ) :
    ∫ x, Real.cosh (y + s * x) ∂gaussianReal 0 1 = Real.exp (s ^ 2 / 2) * Real.cosh y := by
  have h1 : ∀ x, Real.cosh (y + s * x) =
      Real.exp y / 2 * Real.exp (s * x) + Real.exp (-y) / 2 * Real.exp (-s * x) := fun x => by
    have e1 : Real.exp (y + s * x) = Real.exp y * Real.exp (s * x) := Real.exp_add _ _
    have e2 : Real.exp (-(y + s * x)) = Real.exp (-y) * Real.exp (-s * x) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [Real.cosh_eq, e1, e2]
    ring
  simp only [h1]
  rw [integral_add ((gexp s 1).1.const_mul _) ((gexp (-s) 1).1.const_mul _), integral_const_mul,
    integral_const_mul, (gexp s 1).2, (gexp (-s) 1).2, Real.cosh_eq]
  simp only [NNReal.coe_one, one_mul, neg_sq]
  ring

private lemma exp_abs_mean (c : ℝ) (v : ℝ≥0) :
    ∫ x, Real.exp (c * |x|) ∂gaussianReal 0 v ≤ 2 * Real.exp (v * c ^ 2 / 2) := by
  have h1 : ∀ x : ℝ, Real.exp (c * |x|) ≤ Real.exp (c * x) + Real.exp (-c * x) := fun x => by
    rcases abs_choice x with h | h <;> rw [h]
    · linarith [Real.exp_pos (-c * x)]
    · have : c * -x = -c * x := by ring
      rw [this]
      linarith [Real.exp_pos (c * x)]
  refine (integral_mono_of_nonneg (ae_of_all _ fun x => (Real.exp_pos _).le)
    ((gexp c v).1.add (gexp (-c) v).1) (ae_of_all _ h1)).trans_eq ?_
  have h2 := integral_add (gexp c v).1 (gexp (-c) v).1
  refine h2.trans ?_
  rw [(gexp c v).2, (gexp (-c) v).2, neg_sq]
  ring

/-! ### Growth of the four functions of the field -/

private lemma tail_of {ι : Type} [Fintype ι] {Φ : (ι → ℝ) → ℝ} {A C : ℝ}
    (h : ∀ z, |Φ z| ≤ A * Real.exp (C * ∑ i, |z i|)) : Tail Φ := by
  have hA : 0 ≤ A := by
    have := (abs_nonneg _).trans (h 0)
    simpa using this
  refine ⟨max A C, fun z => (h z).trans ?_⟩
  have h1 : (0 : ℝ) ≤ ∑ i, |z i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  exact mul_le_mul (le_max_left _ _)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) h1))
    (Real.exp_pos _).le (hA.trans (le_max_left _ _))

private lemma prod_tail {n : ℕ} {D : ℝ} {φ : Fin n → ℝ → ℝ} (hφ : ∀ a, Growth D (φ a)) :
    Continuous (fun z : Fin n → ℝ => ∏ a, φ a (z a)) ∧ Tail fun z : Fin n → ℝ => ∏ a, φ a (z a) := by
  refine ⟨continuous_finsetProd _ fun a _ => (hφ a).1.comp (continuous_apply a),
    tail_of (A := D ^ n) (C := D) fun z => ?_⟩
  rw [Finset.abs_prod]
  refine (Finset.prod_le_prod₀ (fun a _ => abs_nonneg _) fun a _ => (hφ a).2 (z a)).trans_eq ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, Finset.mul_sum]

private lemma cosh_tail : Continuous (fun z : Fin 1 → ℝ => Real.cosh (z 0)) ∧
    Tail fun z : Fin 1 → ℝ => Real.cosh (z 0) := by
  refine ⟨Real.continuous_cosh.comp (continuous_apply 0), tail_of (A := 1) (C := 1) fun z => ?_⟩
  rw [abs_of_pos (Real.cosh_pos _), one_mul, one_mul, Fin.sum_univ_one, ← Real.cosh_abs,
    Real.cosh_eq]
  have := Real.exp_le_exp.mpr (by linarith [abs_nonneg (z 0)] : -|z 0| ≤ |z 0|)
  linarith

private lemma exp_tail (c : ℝ) : Continuous (fun z : Fin 1 → ℝ => Real.exp (c * |z 0|)) ∧
    Tail fun z : Fin 1 → ℝ => Real.exp (c * |z 0|) := by
  refine ⟨by fun_prop, tail_of (A := 1) (C := c) fun z => ?_⟩
  rw [abs_of_pos (Real.exp_pos _), one_mul, Fin.sum_univ_one]

private lemma exp_gm (hY : Sph.IsField β P₂ Y) (c : ℝ) {v : Fin 1 → Hil} (hv : ∀ i, ‖v i‖ ≤ 1) :
    gm β P₂ Y (fun z : Fin 1 → ℝ => Real.exp (c * |z 0|)) v ≤
      2 * Real.exp (c ^ 2 * β ^ 2 / 2) := by
  rw [gm_eq hY (exp_tail c).1 (exp_tail c).2 hv]
  have hQ : Matrix.PosSemidef (fun i j => β ^ 2 * full v i j : Matrix (Fin 1) (Fin 1) ℝ) := by
    exact (full_posSemidef hv).smul (sq_nonneg β)
  have hm := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 1)))
    hQ (i := 0)
  have h1 : gaussMean (fun i j => β ^ 2 * full v i j) (fun z : Fin 1 → ℝ => Real.exp (c * |z 0|)) =
      ∫ x, Real.exp (c * |x|) ∂gaussianReal 0 (β ^ 2 * full v 0 0).toNNReal := by
    have h2 := integral_map (μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
      (fun i j => β ^ 2 * full v i j)) hm.measurable.aemeasurable
      (f := fun x : ℝ => Real.exp (c * |x|))
      (by fun_prop : Continuous fun x : ℝ => Real.exp (c * |x|)).aestronglyMeasurable
    rw [hm.map_eq] at h2
    exact h2.symm
  rw [h1]
  refine (exp_abs_mean c _).trans_eq ?_
  have h3 : full v 0 0 = 1 := by simp [full]
  rw [h3, mul_one, Real.coe_toNNReal _ (sq_nonneg β)]
  congr 2
  ring

/-! ### Samples and labels -/

private lemma sample_ball (hG : Measurable G)
    (hb : ∀ᵐ ω ∂P₁, ∀ᵐ v ∂(G ω : Measure Hil), ‖v‖ ≤ 1) :
    ∀ᵐ z ∂sampled P₁ G, ∀ i, ‖z.2 i‖ ≤ 1 := by
  refine ae_all_iff.mpr fun i => ?_
  let A : Set Hil := {v | ‖v‖ ≤ 1}ᶜ
  have hA : MeasurableSet A := (isClosed_le continuous_norm continuous_const).measurableSet.compl
  let Φ : Ω₁ → (Fin (i + 1) → Hil) → ℝ≥0∞ := fun _ v => A.indicator 1 (v (Fin.last i))
  have hind : Measurable (A.indicator (1 : Hil → ℝ≥0∞)) := measurable_one.indicator hA
  have hΦ : Measurable (Function.uncurry Φ) :=
    hind.comp ((measurable_pi_apply (Fin.last i)).comp measurable_snd)
  have h2 := Sph.lintegral_sampled (P := P₁) hG (i + 1) hΦ
  have h3 : ∫⁻ x, ∫⁻ v, Φ x v ∂Measure.pi (fun _ : Fin (i + 1) => (G x : Measure Hil)) ∂P₁ = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hb] with x hx
    have h4 := (measurePreserving_eval (fun _ : Fin (i + 1) => (G x : Measure Hil))
      (Fin.last i)).lintegral_comp hind
    refine h4.trans ?_
    rw [lintegral_indicator_one hA]
    exact ae_iff.mp hx
  rw [h3] at h2
  have hm : Measurable fun z : Ω₁ × (ℕ → Hil) => Φ z.1 fun k => z.2 k :=
    hind.comp ((measurable_pi_apply i).comp measurable_snd)
  filter_upwards [(lintegral_eq_zero_iff hm).mp h2] with z hz
  by_contra hne
  have h5 : A.indicator (1 : Hil → ℝ≥0∞) (z.2 i) = 1 := Set.indicator_of_mem (s := A) hne _
  exact one_ne_zero (h5.symm.trans hz)

private lemma lab_eq {n M : ℕ} (i : Rep n M) : ((finSumFinEquiv i : Fin (n + M)) : ℕ) = lab i := by
  cases i <;> simp [lab]

private lemma lab_inj {n M : ℕ} {i j : Rep n M} (h : lab i = lab j) : i = j := by
  rw [← lab_eq, ← lab_eq] at h
  exact finSumFinEquiv.injective (Fin.ext h)

private lemma entry_full {ι : Type} [DecidableEq ι] {h : ℕ → Hil} (hh : ∀ i, ‖h i‖ ≤ 1)
    {l : ι → ℕ} (hl : ∀ i j, l i = l j → i = j) (i j : ι) :
    entry (arrOf h) (l i) (l j) = full (fun i => h (l i)) i j := by
  rcases eq_or_ne i j with h1 | h1
  · subst h1
    simp [entry, full]
  · rw [full, if_neg h1, entry]
    rcases lt_or_gt_of_ne fun h => h1 (hl i j h) with h2 | h2
    · rw [dif_pos h2]
      exact arrOf_apply hh ⟨(l i, l j), h2⟩
    · rw [dif_neg h2.asymm, dif_pos h2, arrOf_apply hh ⟨(l j, l i), h2⟩]
      exact real_inner_comm _ _

private lemma pi_reindex {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (μ : Measure Hil)
    [IsProbabilityMeasure μ] :
    MeasurePreserving (fun (u : κ → Hil) i => u (e i)) (Measure.pi fun _ : κ => μ)
      (Measure.pi fun _ : ι => μ) := by
  have hm : Measurable fun (u : κ → Hil) i => u (e i) :=
    Measurable.of_eval fun i => measurable_pi_apply (e i)
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have h1 : (fun (u : κ → Hil) i => u (e i)) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun k => s (e.symm k) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    exact ⟨fun h k => by simpa using h (e.symm k), fun h i => by simpa using h (e i)⟩
  rw [h1, Measure.pi_pi]
  exact Equiv.prod_comp e.symm fun i => μ (s i)

private lemma full_meas {n : ℕ} : Measurable fun v : Fin n → Hil => full v := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  unfold full
  split_ifs
  · exact measurable_const
  · exact (measurable_pi_apply i).inner (measurable_pi_apply j)

/-- The mean over the samples as a mean over independent families of vectors. -/
private lemma sampled_side (hG : Measurable G)
    (hb : ∀ᵐ ω ∂P₁, ∀ᵐ v ∂(G ω : Measure Hil), ‖v‖ ≤ 1) (hY : Sph.IsField β P₂ Y)
    {n M : ℕ} {B : ℝ} {T : (Fin n → Fin n → ℝ) → ℝ} (hT : Continuous T) (hB : ∀ m, |T m| ≤ B)
    {Φ : (Rep n M → ℝ) → ℝ} (hΦ : Continuous Φ) (ht : Tail Φ) :
    ∫ z, T (fun a b => entry (arrOf z.2) a b) *
        gaussMean (fun i j => β ^ 2 * entry (arrOf z.2) (lab i) (lab j)) Φ ∂sampled P₁ G =
      ∫ ω, ∫ v : Rep n M → Hil, T (full fun a => v (.inl a)) * gm β P₂ Y Φ v
        ∂Measure.pi (fun _ => (G ω : Measure Hil)) ∂P₁ := by
  obtain ⟨K, hK0, hK⟩ := gm_bound hY hΦ ht
  have hprob := Sph.sampled_prob (P := P₁) hG
  let Θ : (Rep n M → Hil) → ℝ := fun v => T (full fun a => v (.inl a)) * gm β P₂ Y Φ v
  have hΘ : Measurable Θ := (hT.measurable.comp (full_meas.comp
    (Measurable.of_eval fun a => measurable_pi_apply (Sum.inl a)))).mul (gm_meas hY hΦ)
  obtain ⟨e, he⟩ : ∃ e : Rep n M ≃ Fin (n + M), ∀ i, ((e i : Fin (n + M)) : ℕ) = lab i :=
    ⟨finSumFinEquiv, lab_eq⟩
  have hr : Measurable fun (u : Fin (n + M) → Hil) i => u (e i) :=
    Measurable.of_eval fun i => measurable_pi_apply (e i)
  have hball := sample_ball hG hb
  have h1 : (fun z : Ω₁ × (ℕ → Hil) => T (fun a b => entry (arrOf z.2) a b) *
      gaussMean (fun i j => β ^ 2 * entry (arrOf z.2) (lab i) (lab j)) Φ) =ᵐ[sampled P₁ G]
      fun z => Θ fun i => z.2 (e i) := by
    filter_upwards [hball] with z hz
    have h2 : (fun i : Rep n M => z.2 (e i)) = fun i => z.2 (lab i) :=
      funext fun i => congrArg z.2 (he i)
    simp only [Θ, h2]
    rw [gm_eq hY hΦ ht fun i => hz _]
    have h3 : (fun a b : Fin n => entry (arrOf z.2) a b) =
        full fun a : Fin n => z.2 (lab (Sum.inl a : Rep n M)) := by
      funext a b
      exact entry_full (l := fun a : Fin n => (a : ℕ)) hz (fun i j h => Fin.ext h) a b
    have h4 : (fun i j : Rep n M => β ^ 2 * entry (arrOf z.2) (lab i) (lab j)) =
        fun i j => β ^ 2 * full (fun i => z.2 (lab i)) i j := by
      funext i j
      rw [entry_full hz (fun i j h => lab_inj h) i j]
    rw [h3, h4]
  rw [integral_congr_ae h1]
  have hΘ' : Measurable (Function.uncurry fun (_ : Ω₁) (u : Fin (n + M) → Hil) =>
      Θ fun i => u (e i)) := hΘ.comp (hr.comp measurable_snd)
  have hi : Integrable (fun z : Ω₁ × (ℕ → Hil) => Θ fun i => z.2 (e i)) (sampled P₁ G) := by
    have h5 : Measurable fun (z : Ω₁ × (ℕ → Hil)) (i : Rep n M) => z.2 (e i) :=
      Measurable.of_eval fun i =>
        (measurable_pi_apply ((e i : Fin (n + M)) : ℕ)).comp measurable_snd
    refine Integrable.of_bound (hΘ.comp h5).aestronglyMeasurable (B * K) ?_
    filter_upwards [hball] with z hz
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hB _) (hK _ fun i => hz _).1 (abs_nonneg _) ((abs_nonneg _).trans (hB 0))
  refine (Sph.integral_sampled (P := P₁) hG (n + M)
    (Φ := fun _ u => Θ fun i => u (e i)) hΘ' hi).trans ?_
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have hp := pi_reindex e (G ω : Measure Hil)
  have h5 := integral_map (μ := Measure.pi fun _ : Fin (n + M) => (G ω : Measure Hil))
    hp.measurable.aemeasurable hΘ.aestronglyMeasurable
  rw [hp.map_eq] at h5
  exact h5.symm

/-- The two integrals over the normal variables which appear in the limit formula. -/
private lemma quotient_side (hG : Measurable G)
    (hb : ∀ᵐ ω ∂P₁, ∀ᵐ v ∂(G ω : Measure Hil), ‖v‖ ≤ 1) (hY : Sph.IsField β P₂ Y)
    {n : ℕ} {D B : ℝ} {φ : Fin n → ℝ → ℝ} (hφ : ∀ a, Growth D (φ a))
    {T : (Fin n → Fin n → ℝ) → ℝ} (hT : Continuous T) (hB : ∀ m, |T m| ≤ B) :
    ∀ᵐ w ∂P₁.prod P₂,
      av β G Y (fun v : Fin n → Hil => T (full v)) (fun z => ∏ a, φ a (z a)) w =
        ∫ v : Fin n → Hil, T (full v) * ∏ a, smear β (Y w.2) (φ a) (v a)
          ∂Measure.pi (fun _ => (G w.1 : Measure Hil)) ∧
      av β G Y (fun _ : Fin 1 → Hil => 1) (fun z => Real.cosh (z 0)) w =
        ∫ v, weight β (Y w.2) v ∂(G w.1 : Measure Hil) := by
  have f1 := (fub (P₁ := P₁) hG hb hY (hT.measurable.comp full_meas) (fun v => hB _)
    (prod_tail hφ).1 (prod_tail hφ).2).1
  have f2 := (fub (P₁ := P₁) hG hb hY (Ψ := fun _ : Fin 1 → Hil => 1) measurable_const (B := 1)
    (fun v => by simp) cosh_tail.1 cosh_tail.2).1
  filter_upwards [f1, f2, Measure.quasiMeasurePreserving_fst.ae hb] with w h1 h2 h3
  constructor
  · unfold av
    refine (integral_prod _ h1).trans (integral_congr_ae (ae_of_all _ fun v => ?_))
    refine (integral_const_mul (T (full v)) _).trans (congrArg _ ?_)
    exact integral_fintype_prod_eq_prod (fun a (x : ℝ) =>
      φ a (Y w.2 (v a) + β * Real.sqrt (1 - ‖v a‖ ^ 2) * x))
  · unfold av
    have hw0 := (measurable_weight (β := β) hY.meas).comp (measurable_prodMk_left (x := w.2))
    have hw : Measurable (weight β (Y w.2)) := hw0
    rw [← integral_comp_eval (μ := fun _ : Fin 1 => (G w.1 : Measure Hil)) (i := 0)
      hw.aestronglyMeasurable]
    refine (integral_prod _ h2).trans (integral_congr_ae ?_)
    filter_upwards [ball_pi (ι := Fin 1) h3] with v hv
    have h4 := integral_comp_eval (μ := fun _ : Fin 1 => gaussianReal 0 1) (i := 0)
      (f := fun x : ℝ => Real.cosh (Y w.2 (v 0) + β * Real.sqrt (1 - ‖v 0‖ ^ 2) * x))
      (Real.continuous_cosh.comp (by fun_prop)).aestronglyMeasurable
    have h5 : 0 ≤ 1 - ‖v 0‖ ^ 2 := by nlinarith [hv 0, norm_nonneg (v 0)]
    have h6 : ∫ x : Fin 1 → ℝ, (1 : ℝ) * Real.cosh (fld β Y w.2 v x 0) ∂stdG (Fin 1) =
        ∫ x : Fin 1 → ℝ, Real.cosh (Y w.2 (v 0) + β * Real.sqrt (1 - ‖v 0‖ ^ 2) * x 0)
          ∂Measure.pi fun _ : Fin 1 => gaussianReal 0 1 := by
      simp only [one_mul]
      rfl
    refine h6.trans (h4.trans ?_)
    rw [cosh_mean, weight, mul_pow, Real.sq_sqrt h5]

/-- The approximation for almost every environment. -/
private lemma pointwise (hG : Measurable G)
    (hb : ∀ᵐ ω ∂P₁, ∀ᵐ v ∂(G ω : Measure Hil), ‖v‖ ≤ 1) (hY : Sph.IsField β P₂ Y)
    {n M : ℕ} (hM : 0 < M) {D B : ℝ} (hD : 0 ≤ D) {φ : Fin n → ℝ → ℝ}
    (hφ : ∀ a, Growth D (φ a)) {T : (Fin n → Fin n → ℝ) → ℝ} (hT : Continuous T)
    (hB : ∀ m, |T m| ≤ B) :
    ∀ᵐ w ∂P₁.prod P₂,
      |av β G Y (fun v : Rep n M → Hil => T (full fun a => v (.inl a))) (quot φ) w -
        av β G Y (fun v : Fin n → Hil => T (full v)) (fun z => ∏ a, φ a (z a)) w /
          av β G Y (fun _ : Fin 1 → Hil => 1) (fun z => Real.cosh (z 0)) w ^ n| ≤
      B * D ^ n * n * av β G Y (fun _ : Fin 1 → Hil => 1)
        (fun z => Real.exp ((2 * n * D + 4) * |z 0|)) w / Real.sqrt M := by
  have f : ∀ c : ℕ, ∀ᵐ w ∂P₁.prod P₂, Integrable (fun q : (Fin 1 → Hil) × (Fin 1 → ℝ) =>
      (1 : ℝ) * Real.exp ((c : ℝ) * |fld β Y w.2 q.1 q.2 0|))
        ((Measure.pi fun _ : Fin 1 => (G w.1 : Measure Hil)).prod (stdG (Fin 1))) := fun c =>
    (fub (P₁ := P₁) hG hb hY (Ψ := fun _ : Fin 1 → Hil => 1) measurable_const (B := 1)
      (fun v => by simp) (exp_tail c).1 (exp_tail c).2).1
  filter_upwards [ae_all_iff.mpr f] with w hw
  let ζ : Hil × ℝ → ℝ := fun e => Y w.2 e.1 + β * Real.sqrt (1 - ‖e.1‖ ^ 2) * e.2
  have hζ : Measurable ζ :=
    ((hY.meas.comp measurable_prodMk_left).comp measurable_fst).add
      ((((measurable_const.sub (measurable_fst.norm.pow_const 2)).sqrt).const_mul β).mul
        measurable_snd)
  have hi : ∀ c : ℝ, Integrable (fun e => Real.exp (c * |ζ e|))
      ((G w.1 : Measure Hil).prod (gaussianReal 0 1)) := fun c => by
    obtain ⟨m, hm⟩ := exists_nat_ge c
    have h1 : Integrable (fun e => Real.exp ((m : ℝ) * |ζ e|))
        ((G w.1 : Measure Hil).prod (gaussianReal 0 1)) := by
      refine one_int _ (Real.measurable_exp.comp (hζ.abs.const_mul _)) ?_
      refine (hw m).congr (ae_of_all _ fun q => ?_)
      exact one_mul _
    refine h1.mono' (Real.measurable_exp.comp (hζ.abs.const_mul _)).aestronglyMeasurable
      (ae_of_all _ fun e => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hm (abs_nonneg _))
  have hf : Measurable fun u : Fin n → Hil × ℝ => T (full fun a => (u a).1) :=
    hT.measurable.comp (full_meas.comp
      (Measurable.of_eval fun a => measurable_fst.comp (measurable_pi_apply a)))
  have h := replica_approx ((G w.1 : Measure Hil).prod (gaussianReal 0 1)) hζ hi hM hD hφ hf
    fun u => hB _
  rw [pi_conv (G w.1 : Measure Hil) (fun u : Rep n M → Hil × ℝ =>
      T (full fun a => (u (.inl a)).1) * quot φ fun i => ζ (u i)),
    pi_conv (G w.1 : Measure Hil) (fun u : Fin n → Hil × ℝ =>
      T (full fun a => (u a).1) * ∏ a, φ a (ζ (u a))),
    one_conv (G w.1 : Measure Hil) (f := fun e => Real.cosh (ζ e))
      (Real.continuous_cosh.measurable.comp hζ),
    one_conv (G w.1 : Measure Hil) (f := fun e => Real.exp ((2 * n * D + 4) * |ζ e|))
      (Real.measurable_exp.comp (hζ.abs.const_mul _))] at h
  unfold av
  simp only [one_mul]
  exact h

theorem limit_replica (hG : Measurable G)
    (hb : ∀ᵐ ω ∂P₁, ∀ᵐ v ∂(G ω : Measure Hil), ‖v‖ ≤ 1) (hY : Sph.IsField β P₂ Y)
    {n M : ℕ} (hM : 0 < M) {D B : ℝ} (hD : 0 ≤ D) {φ : Fin n → ℝ → ℝ}
    (hφ : ∀ a, Growth D (φ a)) {T : (Fin n → Fin n → ℝ) → ℝ} (hT : Continuous T)
    (hB : ∀ m, |T m| ≤ B) :
    |∫ z, T (fun a b => entry (arrOf z.2) a b) *
        gaussMean (fun i j => β ^ 2 * entry (arrOf z.2) (lab i) (lab j)) (quot (M := M) φ)
        ∂sampled P₁ G -
      ∫ w, (∫ v : Fin n → Hil, T (full v) * ∏ a, smear β (Y w.2) (φ a) (v a)
        ∂Measure.pi fun _ => (G w.1 : Measure Hil)) /
          (∫ v, weight β (Y w.2) v ∂(G w.1 : Measure Hil)) ^ n ∂P₁.prod P₂| ≤
      B * D ^ n * n * (2 * Real.exp ((2 * n * D + 4) ^ 2 * β ^ 2 / 2)) / Real.sqrt M := by
  obtain ⟨qc, qt⟩ := quot_continuous hM hφ
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  set c : ℝ := 2 * n * D + 4 with hc
  have mΨ : Measurable fun v : Rep n M → Hil => T (full fun a => v (.inl a)) :=
    hT.measurable.comp (full_meas.comp (Measurable.of_eval fun a => measurable_pi_apply (Sum.inl a)))
  obtain ⟨-, iA, eA⟩ := fub (P₁ := P₁) hG hb hY mΨ (fun v => hB _) qc qt
  obtain ⟨-, iN, -⟩ := fub (P₁ := P₁) hG hb hY (hT.measurable.comp full_meas) (fun v => hB _)
    (prod_tail hφ).1 (prod_tail hφ).2
  obtain ⟨-, iZ, -⟩ := fub (P₁ := P₁) hG hb hY (Ψ := fun _ : Fin 1 → Hil => 1) measurable_const
    (B := 1) (fun v => by simp) cosh_tail.1 cosh_tail.2
  obtain ⟨-, iE, eE⟩ := fub (P₁ := P₁) hG hb hY (Ψ := fun _ : Fin 1 → Hil => 1) measurable_const
    (B := 1) (fun v => by simp) (exp_tail c).1 (exp_tail c).2
  have hpt : ∀ᵐ w ∂P₁.prod P₂,
      ‖av β G Y (fun v : Rep n M → Hil => T (full fun a => v (.inl a))) (quot φ) w -
        av β G Y (fun v : Fin n → Hil => T (full v)) (fun z => ∏ a, φ a (z a)) w /
          av β G Y (fun _ : Fin 1 → Hil => 1) (fun z => Real.cosh (z 0)) w ^ n‖ ≤
      B * D ^ n * n * av β G Y (fun _ : Fin 1 → Hil => 1)
        (fun z => Real.exp (c * |z 0|)) w / Real.sqrt M :=
    pointwise (P₁ := P₁) (P₂ := P₂) hG hb hY hM hD hφ hT hB
  rw [sampled_side hG hb hY hT hB qc qt, ← eA]
  have hQ : (fun w : Ω₁ × Ω₂ => (∫ v : Fin n → Hil, T (full v) * ∏ a, smear β (Y w.2) (φ a) (v a)
      ∂Measure.pi fun _ => (G w.1 : Measure Hil)) /
        (∫ v, weight β (Y w.2) v ∂(G w.1 : Measure Hil)) ^ n) =ᵐ[P₁.prod P₂] fun w =>
      av β G Y (fun v : Fin n → Hil => T (full v)) (fun z => ∏ a, φ a (z a)) w /
        av β G Y (fun _ : Fin 1 → Hil => 1) (fun z => Real.cosh (z 0)) w ^ n := by
    filter_upwards [quotient_side (P₁ := P₁) hG hb hY hφ hT hB] with w hw
    rw [hw.1, hw.2]
  rw [integral_congr_ae hQ]
  have mQ : AEStronglyMeasurable (fun w =>
      av β G Y (fun v : Fin n → Hil => T (full v)) (fun z => ∏ a, φ a (z a)) w /
        av β G Y (fun _ : Fin 1 → Hil => 1) (fun z => Real.cosh (z 0)) w ^ n) (P₁.prod P₂) :=
    (iN.aestronglyMeasurable.aemeasurable.div
      (iZ.aestronglyMeasurable.aemeasurable.pow_const n)).aestronglyMeasurable
  have iR := ((iE.const_mul (B * D ^ n * n)).div_const (Real.sqrt M))
  have iD := iR.mono' (iA.aestronglyMeasurable.sub mQ) hpt
  have iQ := (iA.sub iD).congr (ae_of_all _ fun w => by simp :
    _ =ᵐ[P₁.prod P₂] fun w =>
      av β G Y (fun v : Fin n → Hil => T (full v)) (fun z => ∏ a, φ a (z a)) w /
        av β G Y (fun _ : Fin 1 → Hil => 1) (fun z => Real.cosh (z 0)) w ^ n)
  rw [← integral_sub iA iQ]
  refine (norm_integral_le_of_norm_le iR hpt).trans ?_
  rw [integral_div, integral_const_mul]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (Real.sqrt_nonneg _)
  rw [eE]
  have h1 : ∀ᵐ ω ∂P₁, ∫ v : Fin 1 → Hil, (1 : ℝ) *
      gm β P₂ Y (fun z : Fin 1 → ℝ => Real.exp (c * |z 0|)) v
        ∂Measure.pi (fun _ => (G ω : Measure Hil)) ≤ 2 * Real.exp (c ^ 2 * β ^ 2 / 2) := by
    filter_upwards [hb] with ω hω
    refine (integral_mono_of_nonneg (ae_of_all _ fun v => ?_)
      (integrable_const (2 * Real.exp (c ^ 2 * β ^ 2 / 2))) ?_).trans_eq (by simp)
    · exact mul_nonneg zero_le_one (integral_nonneg fun _ => (Real.exp_pos _).le)
    · filter_upwards [ball_pi (ι := Fin 1) hω] with v hv
      exact (one_mul _).trans_le (exp_gm hY c hv)
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => integral_nonneg fun v => ?_)
    (integrable_const (2 * Real.exp (c ^ 2 * β ^ 2 / 2))) h1).trans_eq (by simp)
  exact mul_nonneg zero_le_one (integral_nonneg fun _ => (Real.exp_pos _).le)

end SpinGlass.Cav
