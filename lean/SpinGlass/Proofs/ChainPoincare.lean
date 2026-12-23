-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.ChainPrefix
public import OAI.Analysis.KLS.Spectral.RegularPoincare

/-! Density of the images of tame functions, and the dual form of the inequality. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ContDiff ENNReal NNReal Topology
namespace SpinGlass.Chain

section Helpers

private def funEquiv {ι : Type} [Fintype ι] (e : ι ≃ Fin (Fintype.card ι)) :
    (Fin (Fintype.card ι) → ℝ) ≃ₗ[ℝ] (ι → ℝ) where
  toFun z α := z (e α)
  invFun y i := y (e.symm i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv z := by ext i; simp
  right_inv y := by ext α; simp

private def toPi {ι : Type} [Fintype ι] (e : ι ≃ Fin (Fintype.card ι)) :
    OAI.LeanBlast.KLS.Space (Fintype.card ι) ≃L[ℝ] (ι → ℝ) :=
  let L : OAI.LeanBlast.KLS.Space (Fintype.card ι) ≃ₗ[ℝ] (ι → ℝ) :=
    (EuclideanSpace.basisFun (Fin (Fintype.card ι)) ℝ).toBasis.equivFun.trans (funEquiv e)
  { L with
    continuous_toFun := L.toLinearMap.continuous_of_finiteDimensional
    continuous_invFun := L.symm.toLinearMap.continuous_of_finiteDimensional }

private theorem toPi_apply {ι : Type} [Fintype ι] (e : ι ≃ Fin (Fintype.card ι))
    (x : OAI.LeanBlast.KLS.Space (Fintype.card ι)) (α : ι) :
    toPi e x α = x (e α) := by
  simp [toPi, funEquiv]

private theorem toPi_standardBasisVector {ι : Type} [Fintype ι] [DecidableEq ι]
    (e : ι ≃ Fin (Fintype.card ι)) (i : Fin (Fintype.card ι)) :
    toPi e (OAI.LeanBlast.KLS.standardBasisVector i) = Pi.single (e.symm i) 1 := by
  ext α
  have hstd : OAI.LeanBlast.KLS.standardBasisVector i =
      (EuclideanSpace.basisFun (Fin (Fintype.card ι)) ℝ).toBasis i :=
    (congr_fun (OrthonormalBasis.coe_toBasis
      (EuclideanSpace.basisFun (Fin (Fintype.card ι)) ℝ)) i).symm
  change ((EuclideanSpace.basisFun (Fin (Fintype.card ι)) ℝ).toBasis.equivFun
    (OAI.LeanBlast.KLS.standardBasisVector i)) (e α) = (Pi.single (e.symm i) (1 : ℝ) : ι → ℝ) α
  rw [hstd, Module.Basis.equivFun_apply, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases h : α = e.symm i
  · subst h; simp
  · have h1 : e.symm i ≠ α := Ne.symm h
    have h' : i ≠ e α := fun he => h (e.symm_apply_eq.mpr he).symm
    have h'' : e α ≠ i := h'.symm
    simp [Pi.single_apply, h, h1, h', h'']

private def Q (n : ℕ) (x : OAI.LeanBlast.KLS.Space n) : ℝ :=
  (1 / 2 : ℝ) * inner ℝ x x

private theorem inner_space_eq_dotProduct {n : ℕ} (u v : OAI.LeanBlast.KLS.Space n) :
    inner ℝ u v = (fun i => u i) ⬝ᵥ (fun i => v i) := by
  conv_lhs => rw [← OAI.LeanBlast.KLS.sum_standardBasisVector u,
    ← OAI.LeanBlast.KLS.sum_standardBasisVector v]
  rw [sum_inner]
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, inner_sum]
  have horth : ∀ j : Fin n,
      inner ℝ (OAI.LeanBlast.KLS.standardBasisVector i)
        (OAI.LeanBlast.KLS.standardBasisVector j) = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal i
  simp_rw [real_inner_smul_right, horth]
  simp

private theorem inner_self_space {n : ℕ} (x : OAI.LeanBlast.KLS.Space n) :
    inner ℝ x x = ∑ i : Fin n, x i ^ 2 := by
  rw [inner_space_eq_dotProduct]
  simp [dotProduct, sq]

private theorem norm_sq_space {n : ℕ} (x : OAI.LeanBlast.KLS.Space n) :
    ‖x‖ ^ 2 = ∑ i : Fin n, x i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_self_space]

private theorem Q_eq_sum {ι : Type} [Fintype ι] (e : ι ≃ Fin (Fintype.card ι))
    (x : OAI.LeanBlast.KLS.Space (Fintype.card ι)) :
    Q (Fintype.card ι) x = ∑ α : ι, toPi e x α ^ 2 / 2 := by
  rw [Q, inner_self_space, Finset.mul_sum]
  rw [← Fintype.sum_equiv e (fun α => toPi e x α ^ 2 / 2) (fun i => (1 / 2 : ℝ) * x i ^ 2)]
  intro α
  rw [toPi_apply]
  ring

private def innerCLM (n : ℕ) :
    OAI.LeanBlast.KLS.Space n →L[ℝ] (OAI.LeanBlast.KLS.Space n →L[ℝ] ℝ) :=
  let L : OAI.LeanBlast.KLS.Space n →ₗ[ℝ] (OAI.LeanBlast.KLS.Space n →L[ℝ] ℝ) :=
    { toFun := fun x => innerSL ℝ x
      map_add' := fun x y => by ext v; simp [inner_add_left]
      map_smul' := fun r x => by ext v; simp [real_inner_smul_left] }
  ⟨L, L.continuous_of_finiteDimensional⟩

private theorem innerCLM_apply {n : ℕ} (x v : OAI.LeanBlast.KLS.Space n) :
    innerCLM n x v = inner ℝ x v := by
  simp [innerCLM]

private theorem contDiff_Q {n : ℕ} : ContDiff ℝ ∞ (Q n) := by
  have h : Q n = fun x =>
      ∑ i : Fin n, innerCLM n (OAI.LeanBlast.KLS.standardBasisVector i) x ^ 2 / 2 := by
    ext x
    rw [Q, inner_self_space, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : innerCLM n (OAI.LeanBlast.KLS.standardBasisVector i) x = x i := by
      rw [innerCLM_apply]
      conv_lhs => rw [← OAI.LeanBlast.KLS.sum_standardBasisVector x]
      rw [inner_sum]
      have horth : ∀ j : Fin n,
          inner ℝ (OAI.LeanBlast.KLS.standardBasisVector i)
            (OAI.LeanBlast.KLS.standardBasisVector j) = if i = j then 1 else 0 :=
        orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal i
      simp_rw [real_inner_smul_right, horth]
      simp
    rw [hi]
    ring
  rw [h]
  exact ContDiff.sum fun i _ =>
    ((innerCLM n (OAI.LeanBlast.KLS.standardBasisVector i)).contDiff.pow 2).div_const 2

private theorem hasFDerivAt_Q {n : ℕ} (x : OAI.LeanBlast.KLS.Space n) :
    HasFDerivAt (Q n) (innerCLM n x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hdiff : ∀ h : OAI.LeanBlast.KLS.Space n,
      Q n (x + h) - Q n x - innerCLM n x h = (1 / 2 : ℝ) * ‖h‖ ^ 2 := fun h => by
    simp only [Q, innerCLM_apply, inner_add_left, inner_add_right,
      real_inner_comm h x, real_inner_self_eq_norm_sq]
    ring
  simp_rw [hdiff]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : OAI.LeanBlast.KLS.Space n)
    (by positivity : 0 < 2 * c)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith [norm_nonneg h]

private theorem fderiv_Q {n : ℕ} : fderiv ℝ (Q n) = innerCLM n := by
  funext x
  exact (hasFDerivAt_Q x).fderiv

private theorem second_fderiv_Q {n : ℕ} (x v : OAI.LeanBlast.KLS.Space n) :
    fderiv ℝ (fderiv ℝ (Q n)) x v v = ‖v‖ ^ 2 := by
  rw [fderiv_Q, (innerCLM n).hasFDerivAt.fderiv, innerCLM_apply, real_inner_self_eq_norm_sq]

private theorem pd_const {ι : Type} [Fintype ι] [DecidableEq ι] (c : ℝ) (α : ι) (y : ι → ℝ) :
    pd α (fun _ => c) y = 0 := by
  simp [pd]

private theorem pd_const_mul {ι : Type} [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (c : ℝ) (α : ι) (y : ι → ℝ) :
    pd α (fun y => c * f y) y = c * pd α f y := by
  rw [pd_mul contDiff_const hf, pd_const, zero_mul, zero_add]

private theorem pd_sub {ι : Type} [Fintype ι] [DecidableEq ι] {f g : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (α : ι) (y : ι → ℝ) :
    pd α (fun y => f y - g y) y = pd α f y - pd α g y := by
  have h : (fun y => f y - g y) = fun y => f y + (-1 : ℝ) * g y := by ext y; ring
  rw [h, pd_add hf (contDiff_const.mul hg), pd_const_mul hg]
  ring

private theorem pd_sum {ι : Type} [Fintype ι] [DecidableEq ι] {κ : Type*} [DecidableEq κ]
    (s : Finset κ) {F : κ → (ι → ℝ) → ℝ} (hF : ∀ k ∈ s, ContDiff ℝ 1 (F k))
    (α : ι) (y : ι → ℝ) :
    pd α (fun y => ∑ k ∈ s, F k y) y = ∑ k ∈ s, pd α (F k) y := by
  induction s using Finset.induction_on with
  | empty => simp [pd_const]
  | insert a s ha ih =>
    have hFa : ContDiff ℝ 1 (F a) := hF a (Finset.mem_insert_self a s)
    have hFs : ∀ k ∈ s, ContDiff ℝ 1 (F k) := fun k hk => hF k (Finset.mem_insert_of_mem hk)
    have hsum : ContDiff ℝ 1 (fun y => ∑ k ∈ s, F k y) := ContDiff.sum hFs
    have hfun : (fun y => ∑ k ∈ insert a s, F k y) = fun y => F a y + ∑ k ∈ s, F k y := by
      ext y; exact Finset.sum_insert ha
    rw [hfun, pd_add hFa hsum, Finset.sum_insert ha, ih hFs]

private theorem fderiv_comp_toPi {ι : Type} [Fintype ι] (e : ι ≃ Fin (Fintype.card ι))
    {h : (ι → ℝ) → ℝ} (hh : ContDiff ℝ 1 h)
    (x v : OAI.LeanBlast.KLS.Space (Fintype.card ι)) :
    fderiv ℝ (fun y => h (toPi e y)) x v = fderiv ℝ h (toPi e x) (toPi e v) := by
  have hd : DifferentiableAt ℝ h (toPi e x) := (hh.differentiable (by simp)) (toPi e x)
  have hcomp := hd.hasFDerivAt.comp x (toPi e).toContinuousLinearMap.hasFDerivAt
  exact congr_arg (fun L => L v) hcomp.fderiv

private theorem fderiv_comp_toPi_basis {ι : Type} [Fintype ι] [DecidableEq ι]
    (e : ι ≃ Fin (Fintype.card ι)) {h : (ι → ℝ) → ℝ} (hh : ContDiff ℝ 1 h)
    (x : OAI.LeanBlast.KLS.Space (Fintype.card ι)) (i : Fin (Fintype.card ι)) :
    fderiv ℝ (fun y => h (toPi e y)) x (OAI.LeanBlast.KLS.standardBasisVector i) =
      pd (e.symm i) h (toPi e x) := by
  rw [fderiv_comp_toPi e hh, toPi_standardBasisVector, pd]

private theorem gradient_comp_toPi_apply {ι : Type} [Fintype ι] [DecidableEq ι]
    (e : ι ≃ Fin (Fintype.card ι)) {h : (ι → ℝ) → ℝ} (hh : ContDiff ℝ 1 h)
    (x : OAI.LeanBlast.KLS.Space (Fintype.card ι)) (i : Fin (Fintype.card ι)) :
    gradient (fun y => h (toPi e y)) x i = pd (e.symm i) h (toPi e x) := by
  have hd : DifferentiableAt ℝ (fun y => h (toPi e y)) x :=
    ((hh.differentiable (by simp)) (toPi e x)).comp x (toPi e).differentiableAt
  have h1 := OAI.LeanBlast.KLS.fderiv_eq_gradient_dotProduct hd
    (OAI.LeanBlast.KLS.standardBasisVector i)
  rw [fderiv_comp_toPi_basis e hh] at h1
  rw [h1]
  simp only [dotProduct]
  have hstd : ∀ j : Fin (Fintype.card ι),
      OAI.LeanBlast.KLS.standardBasisVector i j = if j = i then 1 else 0 := fun j => by
    have := congr_fun (toPi_standardBasisVector e i) (e.symm j)
    rw [toPi_apply] at this
    simpa [Pi.single_apply, e.symm_apply_eq] using this
  simp_rw [hstd]
  simp

private theorem norm_sq_gradient_comp_toPi {ι : Type} [Fintype ι] [DecidableEq ι]
    (e : ι ≃ Fin (Fintype.card ι)) {h : (ι → ℝ) → ℝ} (hh : ContDiff ℝ 1 h)
    (x : OAI.LeanBlast.KLS.Space (Fintype.card ι)) :
    ‖gradient (fun y => h (toPi e y)) x‖ ^ 2 = ∑ α : ι, pd α h (toPi e x) ^ 2 := by
  rw [norm_sq_space]
  rw [← Fintype.sum_equiv e (fun α => pd α h (toPi e x) ^ 2)
    (fun i => gradient (fun y => h (toPi e y)) x i ^ 2)]
  intro α
  rw [gradient_comp_toPi_apply e hh, e.symm_apply_apply]

private theorem differentiableAt_fderiv_of_contDiff_infty {n : ℕ}
    {h : OAI.LeanBlast.KLS.Space n → ℝ} (hh : ContDiff ℝ ∞ h) (x : OAI.LeanBlast.KLS.Space n) :
    DifferentiableAt ℝ (fderiv ℝ h) x := by
  have hfd_eq : fderiv ℝ h = fun y => innerCLM n (gradient h y) := by
    funext y
    ext v
    rw [innerCLM_apply, inner_space_eq_dotProduct,
      OAI.LeanBlast.KLS.fderiv_eq_gradient_dotProduct (hh.differentiable (by simp) y) v]
  rw [hfd_eq]
  exact (innerCLM n).differentiableAt.comp x
    ((OAI.LeanBlast.KLS.bl_contDiff_gradient hh).differentiable (by simp) x)

private theorem hessianMatrix_comp_toPi {ι : Type} [Fintype ι] [DecidableEq ι]
    (e : ι ≃ Fin (Fintype.card ι)) {h : (ι → ℝ) → ℝ} (hh : ContDiff ℝ ∞ h)
    (hpd : ∀ α, ContDiff ℝ 1 (pd α h))
    (x : OAI.LeanBlast.KLS.Space (Fintype.card ι)) (i j : Fin (Fintype.card ι)) :
    OAI.LeanBlast.KLS.hessianMatrix (fun y => h (toPi e y)) x i j =
      pd (e.symm i) (pd (e.symm j) h) (toPi e x) := by
  let hE : OAI.LeanBlast.KLS.Space (Fintype.card ι) → ℝ := fun y => h (toPi e y)
  have hhE : ContDiff ℝ ∞ hE := hh.comp (toPi e).contDiff
  have hfd : DifferentiableAt ℝ (fderiv ℝ hE) x :=
    differentiableAt_fderiv_of_contDiff_infty hhE x
  have h1 : fderiv ℝ (fun y => fderiv ℝ hE y (OAI.LeanBlast.KLS.standardBasisVector j)) x
      (OAI.LeanBlast.KLS.standardBasisVector i) =
      OAI.LeanBlast.KLS.hessianMatrix hE x i j := by
    have happ := (hfd.hasFDerivAt.clm_apply
      (hasFDerivAt_const (OAI.LeanBlast.KLS.standardBasisVector j) x)).fderiv
    have := congr_arg (fun L => L (OAI.LeanBlast.KLS.standardBasisVector i)) happ
    simpa [OAI.LeanBlast.KLS.hessianMatrix] using this
  rw [← h1]
  have hfun : (fun y => fderiv ℝ hE y (OAI.LeanBlast.KLS.standardBasisVector j)) =
      fun y => pd (e.symm j) h (toPi e y) := by
    ext y; exact fderiv_comp_toPi_basis e (by simpa using contDiff_infty.mp hh 1) y j
  rw [hfun]
  exact fderiv_comp_toPi_basis e (hpd (e.symm j)) x i

private theorem prod_withDensity {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SigmaFinite ν]
    {f : α → ℝ≥0∞} {g : β → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    [SigmaFinite (μ.withDensity f)] [SigmaFinite (ν.withDensity g)] :
    (μ.withDensity f).prod (ν.withDensity g) =
      (μ.prod ν).withDensity (fun p => f p.1 * g p.2) := by
  apply Measure.prod_eq
  intro s t hs ht
  rw [withDensity_apply _ (hs.prod ht), withDensity_apply _ hs, withDensity_apply _ ht,
    ← lintegral_indicator (hs.prod ht), ← lintegral_indicator hs, ← lintegral_indicator ht,
    ← lintegral_prod_mul (hf.indicator hs).aemeasurable (hg.indicator ht).aemeasurable]
  congr 1
  ext ⟨a, b⟩
  by_cases ha : a ∈ s <;> by_cases hb : b ∈ t <;> simp [Set.indicator, ha, hb]

private theorem map_withDensity_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν)
    {f : β → ℝ≥0∞} :
    Measure.map e (μ.withDensity (f ∘ e)) = ν.withDensity f := by
  ext s hs
  rw [Measure.map_apply e.measurable hs,
    withDensity_apply _ (e.measurable hs), withDensity_apply _ hs,
    ← lintegral_indicator (e.measurable hs), ← lintegral_indicator hs,
    ← he.lintegral_comp_emb e.measurableEmbedding]
  congr 1

private theorem gaussianPDFReal_zero_one (x : ℝ) :
    gaussianPDFReal 0 1 x = (√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) := by
  unfold gaussianPDFReal
  simp only [NNReal.coe_one, mul_one, sub_zero, neg_div]

private theorem measurable_gaussianPDF_zero_one : Measurable (gaussianPDF 0 1) := by
  have h : gaussianPDF 0 1 =
      fun x => ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))) := by
    ext x; rw [gaussianPDF, gaussianPDFReal_zero_one]
  rw [h]
  exact (continuous_const.mul
    (Real.continuous_exp.comp (((continuous_id.pow 2).div_const 2).neg))).measurable.ennreal_ofReal

private theorem stdG_fin_eq_withDensity (n : ℕ) :
    stdG (Fin n) =
      (volume : Measure (Fin n → ℝ)).withDensity (fun y => ∏ i : Fin n, gaussianPDF 0 1 (y i)) := by
  induction n with
  | zero =>
    have h1 : (fun y : Fin 0 → ℝ => ∏ i : Fin 0, gaussianPDF 0 1 (y i)) = 1 := by
      ext y; simp
    rw [h1, withDensity_one]
    ext s _
    rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
    · simp
    · have hs : s = Set.univ := Set.eq_univ_of_forall fun y => Subsingleton.elim y x ▸ hx
      have huniv : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi fun _ => Set.univ := by ext y; simp
      rw [hs, measure_univ, huniv]
      change 1 = (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) (Set.univ.pi fun _ => Set.univ)
      rw [Measure.pi_pi]
      simp
  | succ n ih =>
    let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
    have he_std : MeasurePreserving e (stdG (Fin (n + 1)))
        ((gaussianReal 0 1).prod (stdG (Fin n))) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 1) 0
    have he_vol : MeasurePreserving e (volume : Measure (Fin (n + 1) → ℝ))
        ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0
    have hmeas1 : Measurable (gaussianPDF 0 1) := measurable_gaussianPDF_zero_one
    have hmeas2 : Measurable (fun y : Fin n → ℝ => ∏ i : Fin n, gaussianPDF 0 1 (y i)) :=
      Finset.measurable_prod _ fun i _ => hmeas1.comp (measurable_pi_apply i)
    have hsf1 : SigmaFinite ((volume : Measure ℝ).withDensity (gaussianPDF 0 1)) := by
      rw [← gaussianReal_of_var_ne_zero 0 one_ne_zero]; infer_instance
    have hsf2 : SigmaFinite ((volume : Measure (Fin n → ℝ)).withDensity
        (fun y => ∏ i : Fin n, gaussianPDF 0 1 (y i))) := by
      rw [← ih]; infer_instance
    let ρ : ℝ × (Fin n → ℝ) → ℝ≥0∞ := fun p =>
      gaussianPDF 0 1 p.1 * ∏ i : Fin n, gaussianPDF 0 1 (p.2 i)
    have hcomp : ρ ∘ e = fun y : Fin (n + 1) → ℝ => ∏ i : Fin (n + 1), gaussianPDF 0 1 (y i) := by
      ext y; simp [ρ, e, Fin.prod_univ_succ, Fin.tail]
    have hmap : Measure.map e (stdG (Fin (n + 1))) =
        Measure.map e ((volume : Measure (Fin (n + 1) → ℝ)).withDensity
          (fun y => ∏ i : Fin (n + 1), gaussianPDF 0 1 (y i))) := by
      rw [← hcomp, map_withDensity_equiv e he_vol, he_std.map_eq,
        gaussianReal_of_var_ne_zero 0 one_ne_zero, ih]
      exact prod_withDensity (volume : Measure ℝ) (volume : Measure (Fin n → ℝ)) hmeas1 hmeas2
    have := congr_arg (Measure.map e.symm) hmap
    simpa [Measure.map_map e.symm.measurable e.measurable] using this

private def piEquiv {ι : Type} [Fintype ι] (e : ι ≃ Fin (Fintype.card ι)) :
    (ι → ℝ) ≃ᵐ (Fin (Fintype.card ι) → ℝ) where
  toFun y i := y (e.symm i)
  invFun z α := z (e α)
  left_inv y := by ext α; simp
  right_inv z := by ext i; simp
  measurable_toFun := measurable_pi_iff.mpr fun i => measurable_pi_apply (e.symm i)
  measurable_invFun := measurable_pi_iff.mpr fun α => measurable_pi_apply (e α)

private theorem measurePreserving_piEquiv {ι : Type} [Fintype ι] (e : ι ≃ Fin (Fintype.card ι))
    (μ : Measure ℝ) [SigmaFinite μ] :
    MeasurePreserving (piEquiv e) (Measure.pi fun _ : ι => μ)
      (Measure.pi fun _ : Fin (Fintype.card ι) => μ) := by
  refine ⟨(piEquiv e).measurable, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (piEquiv e).measurable (MeasurableSet.univ_pi hs)]
  have hpre : piEquiv e ⁻¹' Set.univ.pi s = Set.univ.pi (fun α => s (e α)) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_univ_pi, piEquiv]
    constructor
    · intro h α; simpa using h (e α)
    · intro h i; simpa using h (e.symm i)
  rw [hpre, Measure.pi_pi]
  exact Fintype.prod_equiv e (fun α => μ (s (e α))) (fun i => μ (s i)) fun _ => rfl

private theorem prod_gaussianPDF_zero_one {ι : Type} [Fintype ι] (y : ι → ℝ) :
    (∏ α : ι, gaussianPDF 0 1 (y α)) =
      ENNReal.ofReal ((√(2 * Real.pi))⁻¹ ^ Fintype.card ι *
        Real.exp (-∑ α : ι, y α ^ 2 / 2)) := by
  have h1 : ∀ α : ι, gaussianPDF 0 1 (y α) =
      ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * Real.exp (-(y α ^ 2 / 2))) := fun α => by
    rw [gaussianPDF, gaussianPDFReal_zero_one]
  simp_rw [h1]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun α _ =>
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le)]
  congr 1
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum,
    Finset.sum_neg_distrib]

private theorem stdG_eq_withDensity {ι : Type} [Fintype ι] :
    stdG ι = (volume : Measure (ι → ℝ)).withDensity (fun y =>
      ENNReal.ofReal ((√(2 * Real.pi))⁻¹ ^ Fintype.card ι *
        Real.exp (-∑ α : ι, y α ^ 2 / 2))) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have he_std : MeasurePreserving (piEquiv e) (stdG ι) (stdG (Fin (Fintype.card ι))) :=
    measurePreserving_piEquiv e (gaussianReal 0 1)
  have he_vol : MeasurePreserving (piEquiv e) (volume : Measure (ι → ℝ))
      (volume : Measure (Fin (Fintype.card ι) → ℝ)) :=
    measurePreserving_piEquiv e (volume : Measure ℝ)
  have hcomp : (fun z : Fin (Fintype.card ι) → ℝ => ∏ i : Fin (Fintype.card ι), gaussianPDF 0 1 (z i)) ∘
      piEquiv e = fun y : ι → ℝ => ∏ α : ι, gaussianPDF 0 1 (y α) := by
    ext y
    exact Fintype.prod_equiv e.symm (fun i => gaussianPDF 0 1 (y (e.symm i)))
      (fun α => gaussianPDF 0 1 (y α)) fun _ => rfl
  have hmap : Measure.map (piEquiv e) (stdG ι) =
      Measure.map (piEquiv e)
        ((volume : Measure (ι → ℝ)).withDensity (fun y => ∏ α : ι, gaussianPDF 0 1 (y α))) := by
    rw [← hcomp, map_withDensity_equiv (piEquiv e) he_vol, he_std.map_eq, stdG_fin_eq_withDensity]
  have hEq : stdG ι =
      (volume : Measure (ι → ℝ)).withDensity (fun y => ∏ α : ι, gaussianPDF 0 1 (y α)) := by
    have := congr_arg (Measure.map (piEquiv e).symm) hmap
    simpa [Measure.map_map (piEquiv e).symm.measurable (piEquiv e).measurable] using this
  rw [hEq]
  congr 1
  ext y
  exact prod_gaussianPDF_zero_one y

private theorem map_toPi_volume_eq_smul {ι : Type} [Fintype ι] (e : ι ≃ Fin (Fintype.card ι)) :
    ∃ c : ℝ≥0, c ≠ 0 ∧
      Measure.map (toPi e) (volume : Measure (OAI.LeanBlast.KLS.Space (Fintype.card ι))) =
        (c : ℝ≥0∞) • (volume : Measure (ι → ℝ)) := by
  let φ := toPi e
  haveI : Measure.IsAddLeftInvariant
      (Measure.map φ (volume : Measure (OAI.LeanBlast.KLS.Space (Fintype.card ι)))) := by
    refine ⟨fun g => ?_⟩
    have hmeas1 : Measurable (fun x : ι → ℝ => g + x) :=
      (continuous_const.add continuous_id).measurable
    have hmeas2 : Measurable (fun x : OAI.LeanBlast.KLS.Space (Fintype.card ι) => φ.symm g + x) :=
      (continuous_const.add continuous_id).measurable
    rw [Measure.map_map hmeas1 φ.continuous.measurable]
    have hcomp : ((fun x => g + x) ∘ (φ : OAI.LeanBlast.KLS.Space (Fintype.card ι) → ι → ℝ)) =
        (φ : OAI.LeanBlast.KLS.Space (Fintype.card ι) → ι → ℝ) ∘ (fun x => φ.symm g + x) := by
      ext x; simp
    rw [hcomp, ← Measure.map_map φ.continuous.measurable hmeas2]
    rw [Measure.IsAddLeftInvariant.map_add_left_eq_self]
  haveI : Measure.IsOpenPosMeasure
      (Measure.map φ (volume : Measure (OAI.LeanBlast.KLS.Space (Fintype.card ι)))) := by
    refine ⟨fun U hU hUne => ?_⟩
    rw [Measure.map_apply φ.continuous.measurable hU.measurableSet]
    exact Measure.IsOpenPosMeasure.open_pos (φ ⁻¹' U) (hU.preimage φ.continuous)
      (let ⟨y, hy⟩ := hUne; ⟨φ.symm y, by simpa using hy⟩)
  haveI : IsFiniteMeasureOnCompacts
      (Measure.map φ (volume : Measure (OAI.LeanBlast.KLS.Space (Fintype.card ι)))) := by
    refine ⟨fun K hK => ?_⟩
    rw [Measure.map_apply φ.continuous.measurable hK.measurableSet]
    have hpre : (φ ⁻¹' K) = φ.symm '' K := by
      ext x; simp [Set.mem_image, φ.symm_apply_eq]
    rw [hpre]
    exact (hK.image φ.symm.continuous).measure_lt_top
  haveI : Measure.IsAddHaarMeasure
      (Measure.map φ (volume : Measure (OAI.LeanBlast.KLS.Space (Fintype.card ι)))) := {}
  let c : ℝ≥0 := Measure.addHaarScalarFactor
    (Measure.map φ (volume : Measure (OAI.LeanBlast.KLS.Space (Fintype.card ι))))
    (volume : Measure (ι → ℝ))
  have hEq : Measure.map φ (volume : Measure (OAI.LeanBlast.KLS.Space (Fintype.card ι))) =
      c • (volume : Measure (ι → ℝ)) := by
    apply Measure.isAddLeftInvariant_eq_smul
  have hsmul : c • (volume : Measure (ι → ℝ)) = (c : ℝ≥0∞) • (volume : Measure (ι → ℝ)) := by
    ext s _
    rw [Measure.smul_apply, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  rw [hsmul] at hEq
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, ENNReal.coe_zero, zero_smul] at hEq
    have hne : Measure.map φ (volume : Measure (OAI.LeanBlast.KLS.Space (Fintype.card ι)))
        Set.univ ≠ 0 :=
      Measure.IsOpenPosMeasure.open_pos Set.univ isOpen_univ Set.univ_nonempty
    simp [hEq] at hne
  exact ⟨c, hc_ne, hEq⟩

private theorem poincare_space_of_regular {n : ℕ} {V h : OAI.LeanBlast.KLS.Space n → ℝ}
    {t' : ℝ} (hV : OAI.LeanBlast.KLS.IsRegularPotential V 1 t')
    (hVint : Integrable (fun x => Real.exp (-V x)))
    (hh_smooth : ContDiff ℝ ∞ h)
    (hh_int : Integrable (fun x => Real.exp (-V x) * h x))
    (hh2_int : Integrable (fun x => Real.exp (-V x) * h x ^ 2))
    (hg2_int : Integrable (fun x => Real.exp (-V x) * ‖gradient h x‖ ^ 2))
    (hmean : ∫ x, Real.exp (-V x) * h x = 0) :
    ∫ x, Real.exp (-V x) * h x ^ 2 ≤ ∫ x, Real.exp (-V x) * ‖gradient h x‖ ^ 2 := by
  haveI : IsProbabilityMeasure (OAI.LeanBlast.KLS.potentialMeasure V) :=
    OAI.LeanBlast.KLS.isProbabilityMeasure_potentialMeasure hVint
  have hZ_pos : 0 < OAI.LeanBlast.KLS.potentialPartition V :=
    OAI.LeanBlast.KLS.potentialPartition_pos hVint
  have hZ_ne : OAI.LeanBlast.KLS.potentialPartition V ≠ 0 := hZ_pos.ne'
  let ψ : ContDiffBump (0 : OAI.LeanBlast.KLS.Space n) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hψ_test : OAI.LeanBlast.KLS.IsTestFunction (ψ : OAI.LeanBlast.KLS.Space n → ℝ) :=
    ⟨ψ.contDiff, ψ.hasCompactSupport⟩
  obtain ⟨M₀, hM₀⟩ :=
    IsCompact.exists_bound_of_continuousOn hψ_test.hasCompactSupport_gradient
      hψ_test.continuous_gradient.continuousOn
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hψ_grad_bound : ∀ x : OAI.LeanBlast.KLS.Space n,
      ‖gradient (ψ : OAI.LeanBlast.KLS.Space n → ℝ) x‖ ≤ M := fun x => by
    by_cases hx : x ∈ tsupport (gradient (ψ : OAI.LeanBlast.KLS.Space n → ℝ))
    · exact (hM₀ x hx).trans (le_max_left _ _)
    · have h0 : gradient (ψ : OAI.LeanBlast.KLS.Space n → ℝ) x = 0 := by
        by_contra hne
        exact hx (subset_tsupport _ hne)
      rw [h0, norm_zero]
      exact hM_nonneg
  let R : ℕ → ℝ := fun k => (k : ℝ) + 1
  have hR_ge_one : ∀ k : ℕ, 1 ≤ R k := fun k => by
    dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hR_pos : ∀ k : ℕ, 0 < R k := fun k => lt_of_lt_of_le zero_lt_one (hR_ge_one k)
  let χ : ℕ → OAI.LeanBlast.KLS.Space n → ℝ := fun k x => ψ ((R k)⁻¹ • x)
  let hk : ℕ → OAI.LeanBlast.KLS.Space n → ℝ := fun k x => χ k x * h x
  have hχ_nonneg : ∀ k x, 0 ≤ χ k x := fun _ _ => ψ.nonneg
  have hχ_le_one : ∀ k x, χ k x ≤ 1 := fun _ _ => ψ.le_one
  have hχ_smooth : ∀ k, ContDiff ℝ ∞ (χ k) := fun k =>
    (ψ.contDiff : ContDiff ℝ ∞ ψ).comp (contDiff_id.const_smul (R k)⁻¹)
  have hhk_test : ∀ k, OAI.LeanBlast.KLS.IsTestFunction (hk k) := fun k => by
    refine ⟨(hχ_smooth k).mul hh_smooth, ?_⟩
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : OAI.LeanBlast.KLS.Space n) (2 * R k)) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt
    push_neg at hlt
    have hdist : ψ.rOut ≤ dist ((R k)⁻¹ • x) 0 := by
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hR_pos k))]
      have hpos : 0 < R k := hR_pos k
      have hinv : (R k)⁻¹ * R k = 1 := inv_mul_cancel₀ hpos.ne'
      change 2 ≤ (R k)⁻¹ * ‖x‖
      nlinarith [inv_pos.mpr hpos]
    have h0 : ψ ((R k)⁻¹ • x) = 0 := ψ.zero_of_le_dist hdist
    have : hk k x = 0 := by simp [hk, χ, h0]
    exact hx this
  have hχ_fderiv : ∀ k x,
      fderiv ℝ (χ k) x = (R k)⁻¹ • fderiv ℝ (ψ : OAI.LeanBlast.KLS.Space n → ℝ) ((R k)⁻¹ • x) := by
    intro k x
    let S : OAI.LeanBlast.KLS.Space n →L[ℝ] OAI.LeanBlast.KLS.Space n :=
      (R k)⁻¹ • ContinuousLinearMap.id ℝ (OAI.LeanBlast.KLS.Space n)
    have hψd : DifferentiableAt ℝ (ψ : OAI.LeanBlast.KLS.Space n → ℝ) (S x) :=
      (ψ.contDiff : ContDiff ℝ ∞ ψ).differentiable (by simp) _
    have hc := (hψd.hasFDerivAt.comp x S.hasFDerivAt).fderiv
    have hfun : ((ψ : OAI.LeanBlast.KLS.Space n → ℝ) ∘ ⇑S) = χ k := by
      ext y; simp [S, χ]
    rw [hfun] at hc
    rw [hc]
    ext v
    simp [S]
  have hχ_fderiv_bound : ∀ k x, ‖fderiv ℝ (χ k) x‖ ≤ M * (R k)⁻¹ := fun k x => by
    rw [hχ_fderiv, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hR_pos k)),
      ← OAI.LeanBlast.KLS.norm_gradient_eq_norm_fderiv]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hψ_grad_bound _) (inv_pos.mpr (hR_pos k)).le
  have hhk_fderiv : ∀ k x,
      fderiv ℝ (hk k) x = χ k x • fderiv ℝ h x + h x • fderiv ℝ (χ k) x := fun k x => by
    have hd1 : DifferentiableAt ℝ (χ k) x := (hχ_smooth k).differentiable (by simp) x
    have hd2 : DifferentiableAt ℝ h x := hh_smooth.differentiable (by simp) x
    exact (hd1.hasFDerivAt.mul hd2.hasFDerivAt).fderiv
  have hR_inv : Filter.Tendsto (fun k : ℕ => (R k)⁻¹) Filter.atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨Nat.ceil ε⁻¹, fun k hk => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr (hR_pos k))]
    have h1 : ε⁻¹ < R k := by
      have : ε⁻¹ ≤ (k : ℝ) := le_trans (Nat.le_ceil ε⁻¹) (Nat.cast_le.mpr hk)
      dsimp [R]; linarith
    have h2 : (1 : ℝ) < ε * R k := by
      have := mul_lt_mul_of_pos_left h1 hε
      rwa [mul_inv_cancel₀ hε.ne'] at this
    have h3 : (R k)⁻¹ * R k = 1 := inv_mul_cancel₀ (hR_pos k).ne'
    nlinarith [hR_pos k]
  have hχ_ev : ∀ x : OAI.LeanBlast.KLS.Space n, ∀ᶠ k : ℕ in Filter.atTop, χ k x = 1 := fun x => by
    rw [Filter.eventually_atTop]
    refine ⟨Nat.ceil ‖x‖, fun k hk => ?_⟩
    have hmem : (R k)⁻¹ • x ∈ Metric.closedBall (0 : OAI.LeanBlast.KLS.Space n) ψ.rIn := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (hR_pos k))]
      have hxle : ‖x‖ ≤ R k := by
        have : ‖x‖ ≤ (k : ℝ) := le_trans (Nat.le_ceil ‖x‖) (Nat.cast_le.mpr hk)
        dsimp [R]; linarith
      have hinv : (R k)⁻¹ * R k = 1 := inv_mul_cancel₀ (hR_pos k).ne'
      change (R k)⁻¹ * ‖x‖ ≤ 1
      nlinarith [inv_pos.mpr (hR_pos k)]
    exact ψ.one_of_mem_closedBall hmem
  have hV_cont : Continuous (fun x => Real.exp (-V x)) :=
    Real.continuous_exp.comp hV.contDiff.continuous.neg
  have ht1 : Filter.Tendsto (fun k => ∫ x, Real.exp (-V x) * hk k x)
      Filter.atTop (𝓝 (∫ x, Real.exp (-V x) * h x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖Real.exp (-V x) * h x‖)
      (fun k => (hV_cont.mul (hhk_test k).continuous).aestronglyMeasurable)
      hh_int.norm (fun k => Filter.Eventually.of_forall fun x => ?_)
      (Filter.Eventually.of_forall fun x => ?_)
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (hχ_nonneg k x)]
      have : |Real.exp (-V x)| * (χ k x * |h x|) ≤ |Real.exp (-V x)| * (1 * |h x|) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hχ_le_one k x) (abs_nonneg _)) (abs_nonneg _)
      simpa [hk] using this
    · exact tendsto_const_nhds.congr' ((hχ_ev x).mono fun k hkx => by simp [hk, hkx])
  have ht2 : Filter.Tendsto (fun k => ∫ x, Real.exp (-V x) * hk k x ^ 2)
      Filter.atTop (𝓝 (∫ x, Real.exp (-V x) * h x ^ 2)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => Real.exp (-V x) * h x ^ 2)
      (fun k => (hV_cont.mul ((hhk_test k).continuous.pow 2)).aestronglyMeasurable)
      hh2_int (fun k => Filter.Eventually.of_forall fun x => ?_)
      (Filter.Eventually.of_forall fun x => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
      have hsq : hk k x ^ 2 ≤ h x ^ 2 := by
        dsimp [hk]
        rw [mul_pow]
        have hχsq : χ k x ^ 2 ≤ 1 := by nlinarith [hχ_nonneg k x, hχ_le_one k x]
        nlinarith [sq_nonneg (h x)]
      exact mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
    · exact tendsto_const_nhds.congr' ((hχ_ev x).mono fun k hkx => by simp [hk, hkx])
  have ht3 : Filter.Tendsto (fun k => ∫ x, Real.exp (-V x) * ‖gradient (hk k) x‖ ^ 2)
      Filter.atTop (𝓝 (∫ x, Real.exp (-V x) * ‖gradient h x‖ ^ 2)) := by
    let bound : OAI.LeanBlast.KLS.Space n → ℝ := fun x =>
      2 * (Real.exp (-V x) * ‖gradient h x‖ ^ 2) + (2 * M ^ 2) * (Real.exp (-V x) * h x ^ 2)
    have hbound_int : Integrable bound := (hg2_int.const_mul 2).add (hh2_int.const_mul (2 * M ^ 2))
    refine tendsto_integral_of_dominated_convergence bound
      (fun k => (hV_cont.mul (((hhk_test k).continuous_gradient.norm).pow 2)).aestronglyMeasurable)
      hbound_int (fun k => Filter.Eventually.of_forall fun x => ?_)
      (Filter.Eventually.of_forall fun x => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
      have hinv_le : (R k)⁻¹ ≤ 1 := by
        have hpos : 0 < R k := hR_pos k
        have hge : 1 ≤ R k := hR_ge_one k
        have hinv : (R k)⁻¹ * R k = 1 := inv_mul_cancel₀ hpos.ne'
        nlinarith [inv_pos.mpr hpos]
      have hgn : ‖gradient (hk k) x‖ ≤ ‖gradient h x‖ + M * |h x| := by
        rw [OAI.LeanBlast.KLS.norm_gradient_eq_norm_fderiv, hhk_fderiv]
        calc ‖χ k x • fderiv ℝ h x + h x • fderiv ℝ (χ k) x‖
            ≤ ‖χ k x • fderiv ℝ h x‖ + ‖h x • fderiv ℝ (χ k) x‖ := norm_add_le _ _
          _ = χ k x * ‖gradient h x‖ + |h x| * ‖fderiv ℝ (χ k) x‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg (hχ_nonneg k x), OAI.LeanBlast.KLS.norm_gradient_eq_norm_fderiv]
          _ ≤ 1 * ‖gradient h x‖ + |h x| * (M * (R k)⁻¹) :=
              add_le_add (mul_le_mul_of_nonneg_right (hχ_le_one k x) (norm_nonneg _))
                (mul_le_mul_of_nonneg_left (hχ_fderiv_bound k x) (abs_nonneg _))
          _ ≤ ‖gradient h x‖ + M * |h x| := by
              have hMle : M * (R k)⁻¹ ≤ M := by nlinarith [hM_nonneg, hinv_le]
              nlinarith [abs_nonneg (h x)]
      have hgsq : ‖gradient (hk k) x‖ ^ 2 ≤ 2 * ‖gradient h x‖ ^ 2 + 2 * M ^ 2 * h x ^ 2 := by
        have h1 : ‖gradient (hk k) x‖ ^ 2 ≤ (‖gradient h x‖ + M * |h x|) ^ 2 := by
          nlinarith [norm_nonneg (gradient (hk k) x), norm_nonneg (gradient h x),
            mul_nonneg hM_nonneg (abs_nonneg (h x))]
        have h2 : (‖gradient h x‖ + M * |h x|) ^ 2 ≤
            2 * ‖gradient h x‖ ^ 2 + 2 * (M * |h x|) ^ 2 := by
          nlinarith [sq_nonneg (‖gradient h x‖ - M * |h x|)]
        have h3 : (M * |h x|) ^ 2 = M ^ 2 * h x ^ 2 := by
          rw [mul_pow, sq_abs]
        linarith
      have hmul := mul_le_mul_of_nonneg_left hgsq (Real.exp_pos (-V x)).le
      dsimp [bound]
      linarith
    · have hχ_lim : Filter.Tendsto (fun k => χ k x) Filter.atTop (𝓝 1) :=
        tendsto_const_nhds.congr' ((hχ_ev x).mono fun k hkx => hkx.symm)
      have hχ_fd_norm : Filter.Tendsto (fun k => ‖fderiv ℝ (χ k) x‖) Filter.atTop (𝓝 0) :=
        squeeze_zero (fun k => norm_nonneg _) (fun k => hχ_fderiv_bound k x)
          (by simpa using hR_inv.const_mul M)
      have hχ_fd_lim : Filter.Tendsto (fun k => fderiv ℝ (χ k) x) Filter.atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr hχ_fd_norm
      have hhk_fd_lim : Filter.Tendsto (fun k => fderiv ℝ (hk k) x) Filter.atTop
          (𝓝 (fderiv ℝ h x)) := by
        have hsum := (hχ_lim.smul_const (fderiv ℝ h x)).add (hχ_fd_lim.const_smul (h x))
        simp only [one_smul, smul_zero, add_zero] at hsum
        exact hsum.congr fun k => (hhk_fderiv k x).symm
      have hgrad_lim : Filter.Tendsto (fun k => ‖gradient (hk k) x‖ ^ 2) Filter.atTop
          (𝓝 (‖gradient h x‖ ^ 2)) := by
        simp_rw [OAI.LeanBlast.KLS.norm_gradient_eq_norm_fderiv]
        exact (hhk_fd_lim.norm).pow 2
      exact hgrad_lim.const_mul (Real.exp (-V x))
  have hP_all : ∀ k : ℕ,
      (∫ x, Real.exp (-V x) * hk k x ^ 2) -
        (∫ x, Real.exp (-V x) * hk k x) ^ 2 / OAI.LeanBlast.KLS.potentialPartition V ≤
        ∫ x, Real.exp (-V x) * ‖gradient (hk k) x‖ ^ 2 := fun k => by
    have hP := hV.poincare hVint (hhk_test k)
    rw [one_mul,
      OAI.LeanBlast.KLS.variance_eq_integral_sq_sub_sq _ ((hhk_test k).integrable _)
        ((hhk_test k).integrable_sq _),
      OAI.LeanBlast.KLS.dirichletEnergy,
      OAI.LeanBlast.KLS.integral_potentialMeasure,
      OAI.LeanBlast.KLS.integral_potentialMeasure,
      OAI.LeanBlast.KLS.integral_potentialMeasure] at hP
    have hmul := mul_le_mul_of_nonneg_right hP hZ_pos.le
    have hL : ((∫ x, Real.exp (-V x) * hk k x ^ 2) / OAI.LeanBlast.KLS.potentialPartition V -
        ((∫ x, Real.exp (-V x) * hk k x) / OAI.LeanBlast.KLS.potentialPartition V) ^ 2) *
        OAI.LeanBlast.KLS.potentialPartition V =
        (∫ x, Real.exp (-V x) * hk k x ^ 2) -
        (∫ x, Real.exp (-V x) * hk k x) ^ 2 / OAI.LeanBlast.KLS.potentialPartition V := by
      field_simp [hZ_ne]
    have hR : (∫ x, Real.exp (-V x) * ‖gradient (hk k) x‖ ^ 2) /
        OAI.LeanBlast.KLS.potentialPartition V * OAI.LeanBlast.KLS.potentialPartition V =
        ∫ x, Real.exp (-V x) * ‖gradient (hk k) x‖ ^ 2 :=
      div_mul_cancel₀ _ hZ_ne
    linarith
  rw [hmean] at ht1
  have htL : Filter.Tendsto (fun k =>
      (∫ x, Real.exp (-V x) * hk k x ^ 2) -
        (∫ x, Real.exp (-V x) * hk k x) ^ 2 / OAI.LeanBlast.KLS.potentialPartition V)
      Filter.atTop (𝓝 (∫ x, Real.exp (-V x) * h x ^ 2)) := by
    simpa using ht2.sub ((ht1.pow 2).div_const (OAI.LeanBlast.KLS.potentialPartition V))
  exact le_of_tendsto_of_tendsto htL ht3 (Filter.Eventually.of_forall hP_all)

end Helpers

variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] (X : Chain ι σ)

private theorem pd_J (s : σ) (β : ι) (y : ι → ℝ) :
    pd β (X.J s) y = X.slope s β - ∑ i ∈ Finset.range X.L, X.c i * pd β (X.g i) y := by
  have hJfun : X.J s = fun y =>
      (X.base s + ∑ α, X.slope s α * y α) -
        ∑ i ∈ Finset.range X.L, X.c i * X.g i y := by
    ext y; simpa [Chain.c] using X.J_eq s y
  have hcoord : ∀ α : ι, ContDiff ℝ 1 (fun y : ι → ℝ => y α) := fun α =>
    (mild_coord (W := (∅ : Finset ι)) α).contDiff 1
  have hlin : ContDiff ℝ 1 (fun y : ι → ℝ => ∑ α, X.slope s α * y α) :=
    ContDiff.sum fun α _ => contDiff_const.mul (hcoord α)
  have h1 : ContDiff ℝ 1 (fun y : ι → ℝ => X.base s + ∑ α, X.slope s α * y α) :=
    contDiff_const.add hlin
  have hg1 : ∀ i ∈ Finset.range X.L, ContDiff ℝ 1 (fun y => X.c i * X.g i y) := fun i hi =>
    contDiff_const.mul ((X.mild i (Finset.mem_range.mp hi)).contDiff 1)
  have h2 : ContDiff ℝ 1 (fun y => ∑ i ∈ Finset.range X.L, X.c i * X.g i y) := ContDiff.sum hg1
  rw [hJfun, pd_sub h1 h2, pd_add contDiff_const hlin, pd_const, zero_add]
  rw [pd_sum Finset.univ (fun α _ => contDiff_const.mul (hcoord α))]
  rw [pd_sum (Finset.range X.L) hg1]
  congr 1
  · trans (∑ α : ι, X.slope s α * (if β = α then (1 : ℝ) else 0))
    · refine Finset.sum_congr rfl fun α _ => ?_
      rw [pd_const_mul (hcoord α), pd_coord]
    · simp
  · refine Finset.sum_congr rfl fun i hi => ?_
    exact pd_const_mul ((X.mild i (Finset.mem_range.mp hi)).contDiff 1) (X.c i) β y

private theorem pd_pd_J (s : σ) (α β : ι) (y : ι → ℝ) :
    pd α (pd β (X.J s)) y = -X.H α β y := by
  have hfun : pd β (X.J s) = fun y =>
      X.slope s β - ∑ i ∈ Finset.range X.L, X.c i * pd β (X.g i) y := by
    ext y; exact pd_J X s β y
  have hpg : ∀ i ∈ Finset.range X.L, ContDiff ℝ 1 (pd β (X.g i)) := fun i hi =>
    ((X.mild i (Finset.mem_range.mp hi)).2 β).contDiff 1
  have hterm : ∀ i ∈ Finset.range X.L, ContDiff ℝ 1 (fun y => X.c i * pd β (X.g i) y) := fun i hi =>
    contDiff_const.mul (hpg i hi)
  rw [hfun, pd_sub contDiff_const (ContDiff.sum hterm), pd_const, zero_sub,
    pd_sum (Finset.range X.L) hterm]
  unfold Chain.H Chain.B
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  exact pd_const_mul (hpg i hi) (X.c i) α y

private theorem isRegularPotential_V (e : ι ≃ Fin (Fintype.card ι)) (s : σ) :
    OAI.LeanBlast.KLS.IsRegularPotential
      (fun x : OAI.LeanBlast.KLS.Space (Fintype.card ι) =>
        Q (Fintype.card ι) x - X.J s (toPi e x)) 1 (1 + X.K) := by
  let n := Fintype.card ι
  let JE : OAI.LeanBlast.KLS.Space n → ℝ := fun x => X.J s (toPi e x)
  let V : OAI.LeanBlast.KLS.Space n → ℝ := fun x => Q n x - JE x
  have hJs_smooth : ContDiff ℝ ∞ (X.J s) := contDiff_infty.mpr (X.mild_J s).contDiff
  have hJE_smooth : ContDiff ℝ ∞ JE := hJs_smooth.comp (toPi e).contDiff
  have hV_smooth : ContDiff ℝ ∞ V := contDiff_Q.sub hJE_smooth
  have hV_fderiv : fderiv ℝ V = fderiv ℝ (Q n) - fderiv ℝ JE := by
    funext y
    change fderiv ℝ V y = fderiv ℝ (Q n) y - fderiv ℝ JE y
    rw [fderiv_Q]
    exact ((hasFDerivAt_Q y).sub ((hJE_smooth.differentiable (by simp) y).hasFDerivAt)).fderiv
  have hsecond : ∀ x v : OAI.LeanBlast.KLS.Space n,
      fderiv ℝ (fderiv ℝ V) x v v = ‖v‖ ^ 2 +
        ∑ k ∈ Finset.range X.L, ((X.a k)⁻¹ - (X.a (k + 1))⁻¹) *
          ∑ α : ι, ∑ β : ι, toPi e v α * toPi e v β * pd α (pd β (X.g k)) (toPi e x) := by
    intro x v
    have hQ2_diff : DifferentiableAt ℝ (fderiv ℝ (Q n)) x := by
      rw [fderiv_Q]; exact (innerCLM n).differentiableAt
    have hJE2_diff : DifferentiableAt ℝ (fderiv ℝ JE) x :=
      differentiableAt_fderiv_of_contDiff_infty hJE_smooth x
    have hsub : fderiv ℝ (fderiv ℝ V) x v v =
        fderiv ℝ (fderiv ℝ (Q n)) x v v - fderiv ℝ (fderiv ℝ JE) x v v := by
      rw [hV_fderiv, (hQ2_diff.hasFDerivAt.sub hJE2_diff.hasFDerivAt).fderiv]
      simp
    rw [hsub, second_fderiv_Q, OAI.LeanBlast.KLS.second_fderiv_eq_hessianMatrix]
    have hhess : ∀ i j : Fin n,
        OAI.LeanBlast.KLS.hessianMatrix JE x i j = -X.H (e.symm i) (e.symm j) (toPi e x) := by
      intro i j
      rw [hessianMatrix_comp_toPi e hJs_smooth (fun α => ((X.mild_J s).2 α).contDiff 1),
        pd_pd_J]
    have hquad : -((fun i => v i) ⬝ᵥ
        Matrix.mulVec (OAI.LeanBlast.KLS.hessianMatrix JE x) (fun i => v i)) =
        ∑ k ∈ Finset.range X.L, ((X.a k)⁻¹ - (X.a (k + 1))⁻¹) *
          ∑ α : ι, ∑ β : ι, toPi e v α * toPi e v β * pd α (pd β (X.g k)) (toPi e x) := by
      simp only [dotProduct, Matrix.mulVec]
      simp_rw [hhess, neg_mul, Finset.sum_neg_distrib, mul_neg, Finset.sum_neg_distrib, neg_neg]
      have h1 : (∑ i : Fin n, v i * ∑ j : Fin n, X.H (e.symm i) (e.symm j) (toPi e x) * v j) =
          ∑ α : ι, ∑ β : ι, toPi e v α * toPi e v β * X.H α β (toPi e x) := by
        rw [← Fintype.sum_equiv e
          (fun α => ∑ β : ι, toPi e v α * toPi e v β * X.H α β (toPi e x))
          (fun i => v i * ∑ j : Fin n, X.H (e.symm i) (e.symm j) (toPi e x) * v j)]
        intro α
        rw [Finset.mul_sum]
        exact Fintype.sum_equiv e
          (fun β => toPi e v α * toPi e v β * X.H α β (toPi e x))
          (fun j => v (e α) * (X.H (e.symm (e α)) (e.symm j) (toPi e x) * v j))
          fun β => by simp only [toPi_apply, e.symm_apply_apply]; ring
      rw [h1]
      calc ∑ α : ι, ∑ β : ι, toPi e v α * toPi e v β * X.H α β (toPi e x)
          = ∑ α : ι, ∑ β : ι, ∑ k ∈ Finset.range X.L,
              X.c k * (toPi e v α * toPi e v β * pd α (pd β (X.g k)) (toPi e x)) := by
            refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
            rw [Chain.H, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Chain.B]; ring
        _ = ∑ α : ι, ∑ k ∈ Finset.range X.L, ∑ β : ι,
              X.c k * (toPi e v α * toPi e v β * pd α (pd β (X.g k)) (toPi e x)) :=
            Finset.sum_congr rfl fun α _ => Finset.sum_comm
        _ = ∑ k ∈ Finset.range X.L, ∑ α : ι, ∑ β : ι,
              X.c k * (toPi e v α * toPi e v β * pd α (pd β (X.g k)) (toPi e x)) :=
            Finset.sum_comm
        _ = ∑ k ∈ Finset.range X.L, ((X.a k)⁻¹ - (X.a (k + 1))⁻¹) *
              ∑ α : ι, ∑ β : ι, toPi e v α * toPi e v β * pd α (pd β (X.g k)) (toPi e x) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            simp_rw [← Finset.mul_sum]
            rw [Chain.c]
    linarith
  refine ⟨hV_smooth, zero_lt_one, by linarith [X.K_nonneg], fun x v => ?_, fun x v => ?_⟩
  · rw [hsecond x v, one_mul]
    linarith [X.psd X.L le_rfl (toPi e x) (toPi e v)]
  · rw [hsecond x v]
    have hup := X.upper X.L le_rfl (toPi e x) (toPi e v)
      (fun α hα => (not_lt.mpr hα (X.lev_lt α)).elim)
    have hvnorm : ∑ α : ι, toPi e v α ^ 2 = ‖v‖ ^ 2 := by
      rw [norm_sq_space]
      exact Fintype.sum_equiv e (fun α => toPi e v α ^ 2) (fun i => v i ^ 2)
        fun α => by rw [toPi_apply]
    rw [hvnorm] at hup
    linarith

private theorem poincare_at (s : σ) {g : (ι → ℝ) → ℝ} (hg : Tame g)
    (h0 : ∫ y, Real.exp (X.J s y) * g y ∂stdG ι = 0) :
    ∫ y, Real.exp (X.J s y) * g y ^ 2 ∂stdG ι ≤
      ∫ y, Real.exp (X.J s y) * ∑ α, pd α g y ^ 2 ∂stdG ι := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let φ := toPi e
  let V : OAI.LeanBlast.KLS.Space (Fintype.card ι) → ℝ := fun x =>
    Q (Fintype.card ι) x - X.J s (φ x)
  let κ : ℝ := (√(2 * Real.pi))⁻¹ ^ Fintype.card ι
  have hκ_pos : 0 < κ := pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) _
  let ρ : (ι → ℝ) → ℝ := fun y => κ * Real.exp (-∑ α : ι, y α ^ 2 / 2)
  have hρ_pos : ∀ y, 0 < ρ y := fun y => mul_pos hκ_pos (Real.exp_pos _)
  have hρ_cont : Continuous ρ :=
    continuous_const.mul (Real.continuous_exp.comp
      (continuous_finset_sum _ fun α _ => ((continuous_apply α).pow 2).div_const 2).neg)
  have hρ_meas : Measurable (fun y => ENNReal.ofReal (ρ y)) :=
    hρ_cont.measurable.ennreal_ofReal
  have hρ_lt_top : ∀ᵐ y ∂(volume : Measure (ι → ℝ)), ENNReal.ofReal (ρ y) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  obtain ⟨c, hc_ne, hmap⟩ := map_toPi_volume_eq_smul e
  have hc_pos : (0 : ℝ) < (c : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc_ne)
  have hexp_eq : ∀ x : OAI.LeanBlast.KLS.Space (Fintype.card ι),
      Real.exp (-∑ α : ι, φ x α ^ 2 / 2) * Real.exp (X.J s (φ x)) = Real.exp (-V x) := fun x => by
    rw [← Real.exp_add]
    congr 1
    dsimp [V, φ]
    rw [Q_eq_sum e x]
    ring
  let φ_me : OAI.LeanBlast.KLS.Space (Fintype.card ι) ≃ᵐ (ι → ℝ) :=
    φ.toHomeomorph.toMeasurableEquiv
  have hint_trans : ∀ ψ : (ι → ℝ) → ℝ,
      Integrable (fun y => Real.exp (X.J s y) * ψ y) (stdG ι) →
        Integrable (fun x => Real.exp (-V x) * ψ (φ x)) := by
    intro ψ hψ
    rw [stdG_eq_withDensity] at hψ
    have h1 : Integrable (fun y => ρ y * (Real.exp (X.J s y) * ψ y))
        (volume : Measure (ι → ℝ)) := by
      have h' := (integrable_withDensity_iff hρ_meas hρ_lt_top).mp hψ
      refine h'.congr (Filter.Eventually.of_forall fun y => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hρ_pos y).le]
      ring
    have h2 : Integrable (fun y => Real.exp (-∑ α : ι, y α ^ 2 / 2) * (Real.exp (X.J s y) * ψ y))
        (volume : Measure (ι → ℝ)) := by
      have h' := h1.const_mul κ⁻¹
      refine h'.congr (Filter.Eventually.of_forall fun y => ?_)
      dsimp only [ρ]
      calc κ⁻¹ * (κ * Real.exp (-∑ α : ι, y α ^ 2 / 2) * (Real.exp (X.J s y) * ψ y))
          = (κ⁻¹ * κ) * (Real.exp (-∑ α : ι, y α ^ 2 / 2) * (Real.exp (X.J s y) * ψ y)) := by ring
        _ = Real.exp (-∑ α : ι, y α ^ 2 / 2) * (Real.exp (X.J s y) * ψ y) := by
            rw [inv_mul_cancel₀ hκ_pos.ne', one_mul]
    have h3 : Integrable (fun y => Real.exp (-∑ α : ι, y α ^ 2 / 2) * (Real.exp (X.J s y) * ψ y))
        (Measure.map φ_me (volume : Measure (OAI.LeanBlast.KLS.Space (Fintype.card ι)))) := by
      change Integrable _ (Measure.map φ _)
      rw [hmap]
      exact (integrable_smul_measure (ENNReal.coe_ne_zero.mpr hc_ne) ENNReal.coe_ne_top).mpr h2
    have h4 := φ_me.measurableEmbedding.integrable_map_iff.mp h3
    refine h4.congr (Filter.Eventually.of_forall fun x => ?_)
    change Real.exp (-∑ α : ι, φ x α ^ 2 / 2) * (Real.exp (X.J s (φ x)) * ψ (φ x)) =
      Real.exp (-V x) * ψ (φ x)
    rw [← mul_assoc, hexp_eq x]
  have hscale : ∀ ψ : (ι → ℝ) → ℝ,
      ∫ y, Real.exp (X.J s y) * ψ y ∂stdG ι =
        (κ * (c : ℝ)⁻¹) * ∫ x, Real.exp (-V x) * ψ (φ x) := by
    intro ψ
    rw [stdG_eq_withDensity, integral_withDensity_eq_integral_toReal_smul hρ_meas hρ_lt_top]
    have h1 : (∫ y, (ENNReal.ofReal (ρ y)).toReal • (Real.exp (X.J s y) * ψ y)
        ∂(volume : Measure (ι → ℝ))) =
        κ * ∫ y, Real.exp (-∑ α : ι, y α ^ 2 / 2) * (Real.exp (X.J s y) * ψ y)
          ∂(volume : Measure (ι → ℝ)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hρ_pos y).le, smul_eq_mul]
      dsimp only [ρ]; ring
    rw [h1]
    have h2 : ∫ x, Real.exp (-V x) * ψ (φ x) =
        (c : ℝ) * ∫ y, Real.exp (-∑ α : ι, y α ^ 2 / 2) * (Real.exp (X.J s y) * ψ y)
          ∂(volume : Measure (ι → ℝ)) := by
      have hmap_int :
          ∫ y, Real.exp (-∑ α : ι, y α ^ 2 / 2) * (Real.exp (X.J s y) * ψ y)
            ∂(Measure.map (toPi e) (volume : Measure (OAI.LeanBlast.KLS.Space (Fintype.card ι)))) =
          ∫ x, Real.exp (-∑ α : ι, φ x α ^ 2 / 2) * (Real.exp (X.J s (φ x)) * ψ (φ x)) :=
        integral_map_equiv (μ := (volume : Measure (OAI.LeanBlast.KLS.Space (Fintype.card ι)))) φ_me
          (fun y => Real.exp (-∑ α : ι, y α ^ 2 / 2) * (Real.exp (X.J s y) * ψ y))
      have hc_toReal : (c : ℝ≥0∞).toReal = (c : ℝ) := by simp
      rw [hmap, integral_smul_measure, hc_toReal, smul_eq_mul] at hmap_int
      rw [hmap_int]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [← mul_assoc, hexp_eq x]
    rw [h2]
    rw [mul_assoc, ← mul_assoc (c : ℝ)⁻¹, inv_mul_cancel₀ hc_pos.ne', one_mul]
  have hVint : Integrable (fun x => Real.exp (-V x)) := by
    have h1 := hint_trans (fun _ => 1) (X.integrable_E (b := fun _ _ => 1) (fun _ => reg_const 1) s)
    simpa using h1
  have hh_int : Integrable (fun x => Real.exp (-V x) * g (φ x)) :=
    hint_trans g (X.integrable_E (b := fun _ => g) (fun _ => hg) s)
  have hsq_tame : Tame (fun y => g y ^ 2) := by
    have : (fun y => g y ^ 2) = fun y => g y * g y := by ext y; ring
    rw [this]
    exact hg.mul hg
  have hh2_int : Integrable (fun x => Real.exp (-V x) * g (φ x) ^ 2) :=
    hint_trans (fun y => g y ^ 2) (X.integrable_E (b := fun _ y => g y ^ 2) (fun _ => hsq_tame) s)
  have hgrad_tame : Tame (fun y => ∑ α : ι, pd α g y ^ 2) :=
    Reg.sum Finset.univ fun α _ => by
      have : (fun y => pd α g y ^ 2) = fun y => pd α g y * pd α g y := by ext y; ring
      rw [this]
      exact (hg.pd α).mul (hg.pd α)
  have hg2_int : Integrable (fun x => Real.exp (-V x) * ‖gradient (fun z => g (φ z)) x‖ ^ 2) := by
    have h1 := hint_trans (fun y => ∑ α : ι, pd α g y ^ 2)
      (X.integrable_E (b := fun _ y => ∑ α : ι, pd α g y ^ 2) (fun _ => hgrad_tame) s)
    refine h1.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [norm_sq_gradient_comp_toPi e (hg.contDiff 1) x]
  have hmean : ∫ x, Real.exp (-V x) * g (φ x) = 0 := by
    rw [hscale g] at h0
    exact (mul_eq_zero.mp h0).resolve_left (mul_pos hκ_pos (inv_pos.mpr hc_pos)).ne'
  have hpoinc :
      ∫ x, Real.exp (-V x) * g (φ x) ^ 2 ≤
        ∫ x, Real.exp (-V x) * ‖gradient (fun z => g (φ z)) x‖ ^ 2 :=
    poincare_space_of_regular (V := V) (h := fun z => g (φ z))
      (isRegularPotential_V X e s) hVint
      ((contDiff_infty.mpr hg.contDiff).comp φ.contDiff) hh_int hh2_int hg2_int hmean
  have hgrad_eq : ∫ x, Real.exp (-V x) * ‖gradient (fun z => g (φ z)) x‖ ^ 2 =
      ∫ x, Real.exp (-V x) * ∑ α : ι, pd α g (φ x) ^ 2 :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => by
      dsimp only
      rw [norm_sq_gradient_comp_toPi e (hg.contDiff 1) x])
  rw [hgrad_eq] at hpoinc
  rw [hscale (fun y => g y ^ 2), hscale (fun y => ∑ α : ι, pd α g y ^ 2)]
  exact mul_le_mul_of_nonneg_left hpoinc (mul_pos hκ_pos (inv_pos.mpr hc_pos)).le

/-- Poincaré inequality at each terminal value. -/
theorem poincare {f : Fn ι σ} (hf : TameS f)
    (h0 : ∀ s, ∫ y, Real.exp (X.J s y) * f s y ∂stdG ι = 0) :
    X.E (fun s y => f s y ^ 2) ≤ X.E fun s y => ∑ α, pd α (f s) y ^ 2 := by
  exact Finset.sum_le_sum fun s _ => poincare_at X s (hf s) (h0 s)

end SpinGlass.Chain
