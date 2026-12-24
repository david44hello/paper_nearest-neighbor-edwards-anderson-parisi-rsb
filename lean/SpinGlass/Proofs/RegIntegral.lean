-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.RegMild

/-! Gaussian integrals of tame functions. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Topology
namespace SpinGlass
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {f : (ι → ℝ) → ℝ}

private lemma grow_nonneg {σ : Type} {W : Finset σ} {g : (σ → ℝ) → ℝ} (h : Grow W g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |g y| ≤ C * Real.exp (C * ∑ α ∈ W, |y α|) := by
  rcases h with ⟨C, hC⟩
  refine ⟨C, ?_, hC⟩
  have h0 := hC 0
  simp at h0
  exact (abs_nonneg (g 0)).trans h0

private lemma exp_mul_abs_le (C x : ℝ) :
    Real.exp (C * |x|) ≤ Real.exp (C * x) + Real.exp ((-C) * x) := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    linarith [Real.exp_pos ((-C) * x)]
  · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]
    linarith [Real.exp_pos (C * x)]

private lemma integrable_exp_mul_abs_gaussianReal (C : ℝ) :
    Integrable (fun x : ℝ => Real.exp (C * |x|)) (gaussianReal 0 1) := by
  have h1 : Integrable (fun x : ℝ => Real.exp (C * x)) (gaussianReal 0 1) := by
    apply integrable_exp_mul_gaussianReal
  have h2 : Integrable (fun x : ℝ => Real.exp ((-C) * x)) (gaussianReal 0 1) := by
    apply integrable_exp_mul_gaussianReal
  refine (h1.add h2).mono' ?_ ?_
  · exact (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact exp_mul_abs_le C x

private lemma integrable_exp_sum_abs (C : ℝ) :
    Integrable (fun y : ι → ℝ => Real.exp (C * ∑ α : ι, |y α|)) (stdG ι) := by
  have h : Integrable (fun y : ι → ℝ => ∏ α : ι, Real.exp (C * |y α|)) (stdG ι) := by
    unfold stdG
    exact Integrable.fintype_prod fun _ => integrable_exp_mul_abs_gaussianReal C
  refine h.congr (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [Finset.mul_sum, Real.exp_sum]

private lemma integrable_of_continuous_grow (hcont : Continuous f) (hgrow : Grow Finset.univ f) :
    Integrable f (stdG ι) := by
  rcases hgrow with ⟨C, hC⟩
  refine ((integrable_exp_sum_abs C).const_mul C).mono' hcont.aestronglyMeasurable ?_
  filter_upwards with y
  simpa [Real.norm_eq_abs] using hC y

theorem Tame.integrable (hf : Tame f) : Integrable f (stdG ι) :=
  integrable_of_continuous_grow (hf 0).1 (hf 0).2

private lemma tame_memLp_of_ne_zero (hf : Tame f) (p : ENNReal) (hp0 : p ≠ 0) (hp : p ≠ ⊤) :
    MemLp f p (stdG ι) := by
  rw [← integrable_norm_rpow_iff (hf 0).1.aestronglyMeasurable hp0 hp]
  rcases grow_nonneg (hf 0).2 with ⟨C, hC0, hC⟩
  have hr : 0 ≤ p.toReal := ENNReal.toReal_nonneg
  refine ((integrable_exp_sum_abs (p.toReal * C)).const_mul (C ^ p.toReal)).mono' ?_ ?_
  · exact ((hf 0).1.norm.rpow_const fun _ => Or.inr hr).aestronglyMeasurable
  · filter_upwards with y
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.norm_eq_abs]
    calc |f y| ^ p.toReal
        ≤ (C * Real.exp (C * ∑ α : ι, |y α|)) ^ p.toReal :=
          Real.rpow_le_rpow (abs_nonneg _) (hC y) hr
      _ = C ^ p.toReal * Real.exp (C * ∑ α : ι, |y α|) ^ p.toReal :=
          Real.mul_rpow hC0 (Real.exp_nonneg _)
      _ = C ^ p.toReal * Real.exp (p.toReal * C * ∑ α : ι, |y α|) := by
          rw [← Real.exp_mul,
            show (C * ∑ α : ι, |y α|) * p.toReal = p.toReal * C * ∑ α : ι, |y α| by ring]

theorem Tame.memLp (hf : Tame f) (p : ENNReal) (hp : p ≠ ⊤) : MemLp f p (stdG ι) := by
  by_cases hp0 : p = 0
  · subst hp0
    exact (tame_memLp_of_ne_zero hf 1 (by simp) (by simp)).mono_exponent (by simp)
  · exact tame_memLp_of_ne_zero hf p hp0 hp

private lemma sum_abs_elim (W : Finset ι) (y : ι → ℝ) (z : κ → ℝ) :
    ∑ x ∈ W.disjSum Finset.univ, |Sum.elim y z x| =
      (∑ α ∈ W, |y α|) + ∑ β : κ, |z β| := by
  simp [Finset.sum_disjSum]

private lemma continuous_sum_elim_right (y : ι → ℝ) :
    Continuous (fun z : κ → ℝ => Sum.elim y z) := by
  refine continuous_pi fun x => ?_
  cases x with
  | inl α => exact continuous_const
  | inr β => exact continuous_apply β

private lemma continuous_sum_elim_left (z : κ → ℝ) :
    Continuous (fun y : ι → ℝ => Sum.elim y z) := by
  refine continuous_pi fun x => ?_
  cases x with
  | inl α => exact continuous_apply α
  | inr β => exact continuous_const

private lemma sum_abs_le_of_mem_ball (W : Finset ι) {y₀ y : ι → ℝ} (hy : y ∈ Metric.ball y₀ 1) :
    ∑ α ∈ W, |y α| ≤ (∑ α ∈ W, |y₀ α|) + W.card := by
  have hle : ∀ α ∈ W, |y α| ≤ |y₀ α| + 1 := fun α _ => by
    have h1 : |y α - y₀ α| < 1 := by
      calc |y α - y₀ α| = ‖(y - y₀) α‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖y - y₀‖ := norm_le_pi_norm (y - y₀) α
        _ = dist y y₀ := (dist_eq_norm y y₀).symm
        _ < 1 := Metric.mem_ball.mp hy
    rw [abs_lt] at h1
    rw [abs_le]
    constructor <;> linarith [neg_le_abs (y₀ α), le_abs_self (y₀ α)]
  calc ∑ α ∈ W, |y α|
      ≤ ∑ α ∈ W, (|y₀ α| + 1) := Finset.sum_le_sum hle
    _ = (∑ α ∈ W, |y₀ α|) + W.card := by simp [Finset.sum_add_distrib]

private lemma integrable_elim_of_continuous_grow {W : Finset ι} {G : (ι ⊕ κ → ℝ) → ℝ}
    (hcont : Continuous G) (hgrow : Grow (W.disjSum Finset.univ) G) (y : ι → ℝ) :
    Integrable (fun z => G (Sum.elim y z)) (stdG κ) := by
  rcases grow_nonneg hgrow with ⟨C, _, hC⟩
  refine ((integrable_exp_sum_abs C).const_mul (C * Real.exp (C * ∑ α ∈ W, |y α|))).mono'
    (hcont.comp (continuous_sum_elim_right y)).aestronglyMeasurable ?_
  filter_upwards with z
  have h := hC (Sum.elim y z)
  rw [sum_abs_elim, mul_add, Real.exp_add, ← mul_assoc] at h
  simpa [Real.norm_eq_abs] using h

private lemma grow_integral_of_continuous_grow {W : Finset ι} {G : (ι ⊕ κ → ℝ) → ℝ}
    (hcont : Continuous G) (hgrow : Grow (W.disjSum Finset.univ) G) :
    Grow W (fun y => ∫ z, G (Sum.elim y z) ∂stdG κ) := by
  rcases grow_nonneg hgrow with ⟨C, hC0, hC⟩
  set I : ℝ := ∫ z, Real.exp (C * ∑ β : κ, |z β|) ∂stdG κ
  refine ⟨max C (C * I), fun y => ?_⟩
  have hbound : ∀ z, ‖G (Sum.elim y z)‖ ≤
      C * Real.exp (C * ∑ α ∈ W, |y α|) * Real.exp (C * ∑ β : κ, |z β|) := fun z => by
    have h := hC (Sum.elim y z)
    rw [sum_abs_elim, mul_add, Real.exp_add, ← mul_assoc] at h
    simpa [Real.norm_eq_abs] using h
  have hsum_y : 0 ≤ ∑ α ∈ W, |y α| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  calc |∫ z, G (Sum.elim y z) ∂stdG κ|
      = ‖∫ z, G (Sum.elim y z) ∂stdG κ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ z, ‖G (Sum.elim y z)‖ ∂stdG κ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, C * Real.exp (C * ∑ α ∈ W, |y α|) * Real.exp (C * ∑ β : κ, |z β|) ∂stdG κ :=
        integral_mono (integrable_elim_of_continuous_grow hcont hgrow y).norm
          ((integrable_exp_sum_abs C).const_mul _) hbound
    _ = C * Real.exp (C * ∑ α ∈ W, |y α|) * I :=
        integral_const_mul _ _
    _ = (C * I) * Real.exp (C * ∑ α ∈ W, |y α|) := by ring
    _ ≤ max C (C * I) * Real.exp (max C (C * I) * ∑ α ∈ W, |y α|) :=
        mul_le_mul (le_max_right _ _)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hsum_y))
          (Real.exp_nonneg _) (le_trans hC0 (le_max_left _ _))

private lemma continuous_integral_of_continuous_grow {W : Finset ι} {G : (ι ⊕ κ → ℝ) → ℝ}
    (hcont : Continuous G) (hgrow : Grow (W.disjSum Finset.univ) G) :
    Continuous (fun y => ∫ z, G (Sum.elim y z) ∂stdG κ) := by
  rw [continuous_iff_continuousAt]
  intro y₀
  rcases grow_nonneg hgrow with ⟨C, hC0, hC⟩
  refine continuousAt_of_dominated ?_ ?_
    ((integrable_exp_sum_abs C).const_mul (C * Real.exp (C * ((∑ α ∈ W, |y₀ α|) + W.card)))) ?_
  · exact Filter.Eventually.of_forall fun y =>
      (hcont.comp (continuous_sum_elim_right y)).aestronglyMeasurable
  · refine Filter.eventually_of_mem (Metric.ball_mem_nhds y₀ zero_lt_one) fun y hy => ?_
    refine Filter.Eventually.of_forall fun z => ?_
    have h := hC (Sum.elim y z)
    rw [sum_abs_elim, mul_add, Real.exp_add, ← mul_assoc] at h
    rw [Real.norm_eq_abs]
    calc |G (Sum.elim y z)|
        ≤ C * Real.exp (C * ∑ α ∈ W, |y α|) * Real.exp (C * ∑ β : κ, |z β|) := h
      _ ≤ C * Real.exp (C * ((∑ α ∈ W, |y₀ α|) + W.card)) * Real.exp (C * ∑ β : κ, |z β|) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
          refine mul_le_mul_of_nonneg_left ?_ hC0
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sum_abs_le_of_mem_ball W hy) hC0)
  · exact Filter.Eventually.of_forall fun z =>
      (hcont.comp (continuous_sum_elim_left z)).continuousAt

private def inlCLM : (ι → ℝ) →L[ℝ] (ι ⊕ κ → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun h => Sum.elim h 0
      map_add' := fun h₁ h₂ => by ext x; cases x <;> simp
      map_smul' := fun c h => by ext x; cases x <;> simp }
    1
    (fun h => by
      rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg h)]
      rintro (α | β)
      · exact norm_le_pi_norm h α
      · change ‖(0 : ℝ)‖ ≤ ‖h‖
        simp)

private lemma inlCLM_apply (h : ι → ℝ) : inlCLM (κ := κ) h = Sum.elim h 0 := rfl

private lemma inlCLM_single (α : ι) :
    inlCLM (κ := κ) (Pi.single α (1 : ℝ)) = Pi.single (Sum.inl α) (1 : ℝ) := by
  ext x
  cases x with
  | inl α' => simp [inlCLM_apply, Pi.single_apply]
  | inr β => simp [inlCLM_apply, Pi.single_apply]

private def coordCLM (α : ι) : (ι → ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun h => h α
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun h => by rw [one_mul]; exact norm_le_pi_norm h α)

private lemma coordCLM_apply (α : ι) (h : ι → ℝ) : coordCLM α h = h α := rfl

private lemma norm_coordCLM_le (α : ι) : ‖coordCLM α‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h => by
    rw [one_mul]; exact norm_le_pi_norm h α

private lemma clm_sum_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι) (L : ι → E →L[ℝ] F) (x : E) :
    (∑ α ∈ s, L α) x = ∑ α ∈ s, L α x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma pi_eq_sum_single (h : ι → ℝ) :
    h = ∑ α : ι, h α • Pi.single α (1 : ℝ) := by
  ext β
  simp [Finset.sum_apply, Pi.single_apply]

private lemma fderiv_comp_inlCLM {F : (ι ⊕ κ → ℝ) → ℝ} (y : ι → ℝ) (z : κ → ℝ) :
    (fderiv ℝ F (Sum.elim y z)).comp (inlCLM (ι := ι) (κ := κ)) =
      ∑ α : ι, pd (Sum.inl α) F (Sum.elim y z) • coordCLM α := by
  ext h
  rw [ContinuousLinearMap.comp_apply, clm_sum_apply]
  conv_lhs => rw [pi_eq_sum_single h]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_smul, map_smul, inlCLM_single, ContinuousLinearMap.smul_apply, smul_eq_mul,
    smul_eq_mul, coordCLM_apply, mul_comm]
  rfl

private lemma norm_sum_smul_coordCLM_le (c : ι → ℝ) :
    ‖∑ α : ι, c α • coordCLM α‖ ≤ ∑ α : ι, |c α| := by
  calc ‖∑ α : ι, c α • coordCLM α‖
      ≤ ∑ α : ι, ‖c α • coordCLM α‖ := norm_sum_le _ _
    _ = ∑ α : ι, |c α| * ‖coordCLM α‖ := by
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ α : ι, |c α| * 1 :=
        Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left (norm_coordCLM_le α) (abs_nonneg _)
    _ = ∑ α : ι, |c α| := by simp

private lemma hasFDerivAt_integral_reg {W : Finset ι} {F : (ι ⊕ κ → ℝ) → ℝ}
    (hF : Reg (W.disjSum Finset.univ) F) (y₀ : ι → ℝ) :
    HasFDerivAt (fun y => ∫ z, F (Sum.elim y z) ∂stdG κ)
      (∑ α : ι, (∫ z, pd (Sum.inl α) F (Sum.elim y₀ z) ∂stdG κ) • coordCLM α) y₀ := by
  have hF1 : ContDiff ℝ 1 F := (hF 1).1
  have hpd_cont : ∀ α : ι, Continuous (pd (Sum.inl α) F) := fun α => (hF.pd (Sum.inl α) 0).1
  have hpd_grow : ∀ α : ι, Grow (W.disjSum Finset.univ) (pd (Sum.inl α) F) :=
    fun α => (hF.pd (Sum.inl α) 0).2
  let c : ι → ℝ := fun α => (grow_nonneg (hpd_grow α)).choose
  have hc0 : ∀ α, 0 ≤ c α := fun α => (grow_nonneg (hpd_grow α)).choose_spec.1
  have hc : ∀ α x, |pd (Sum.inl α) F x| ≤
      c α * Real.exp (c α * ∑ γ ∈ W.disjSum Finset.univ, |x γ|) :=
    fun α => (grow_nonneg (hpd_grow α)).choose_spec.2
  set C : ℝ := ∑ α : ι, c α
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun α _ => hc0 α
  have hc_le : ∀ α : ι, c α ≤ C := fun α =>
    Finset.single_le_sum (fun α' _ => hc0 α') (Finset.mem_univ α)
  set M : ℝ := (Fintype.card ι : ℝ) * (C * Real.exp (C * ((∑ γ ∈ W, |y₀ γ|) + W.card)))
  set F' : (ι → ℝ) → (κ → ℝ) → (ι → ℝ) →L[ℝ] ℝ :=
    fun y z => ∑ α : ι, pd (Sum.inl α) F (Sum.elim y z) • coordCLM α
  have h_bound : ∀ᵐ z ∂stdG κ, ∀ y ∈ Metric.ball y₀ 1,
      ‖F' y z‖ ≤ M * Real.exp (C * ∑ β : κ, |z β|) := by
    refine Filter.Eventually.of_forall fun z y hy => ?_
    have hsum_y : 0 ≤ ∑ γ ∈ W, |y γ| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hsum_z : 0 ≤ ∑ β : κ, |z β| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hα : ∀ α : ι, |pd (Sum.inl α) F (Sum.elim y z)| ≤
        C * Real.exp (C * ((∑ γ ∈ W, |y₀ γ|) + W.card)) * Real.exp (C * ∑ β : κ, |z β|) :=
      fun α => by
        have h1 := hc α (Sum.elim y z)
        rw [sum_abs_elim, mul_add, Real.exp_add, ← mul_assoc] at h1
        calc |pd (Sum.inl α) F (Sum.elim y z)|
            ≤ c α * Real.exp (c α * ∑ γ ∈ W, |y γ|) * Real.exp (c α * ∑ β : κ, |z β|) := h1
          _ ≤ C * Real.exp (C * ∑ γ ∈ W, |y γ|) * Real.exp (C * ∑ β : κ, |z β|) := by
              refine mul_le_mul ?_
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hc_le α) hsum_z))
                (Real.exp_nonneg _) (mul_nonneg hC0 (Real.exp_nonneg _))
              exact mul_le_mul (hc_le α)
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hc_le α) hsum_y))
                (Real.exp_nonneg _) hC0
          _ ≤ C * Real.exp (C * ((∑ γ ∈ W, |y₀ γ|) + W.card)) * Real.exp (C * ∑ β : κ, |z β|) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
              refine mul_le_mul_of_nonneg_left ?_ hC0
              exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sum_abs_le_of_mem_ball W hy) hC0)
    calc ‖F' y z‖
        ≤ ∑ α : ι, |pd (Sum.inl α) F (Sum.elim y z)| := norm_sum_smul_coordCLM_le _
      _ ≤ ∑ _α : ι, (C * Real.exp (C * ((∑ γ ∈ W, |y₀ γ|) + W.card)) *
            Real.exp (C * ∑ β : κ, |z β|)) :=
          Finset.sum_le_sum fun α _ => hα α
      _ = M * Real.exp (C * ∑ β : κ, |z β|) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, M]
          ring
  have h_diff : ∀ᵐ z ∂stdG κ, ∀ y ∈ Metric.ball y₀ 1,
      HasFDerivAt (fun y' => F (Sum.elim y' z)) (F' y z) y := by
    refine Filter.Eventually.of_forall fun z y _ => ?_
    have hderiv_elim : HasFDerivAt (fun y' => Sum.elim y' z) (inlCLM (ι := ι) (κ := κ)) y := by
      have heq : (fun y' => Sum.elim y' z) =
          fun y' => inlCLM (κ := κ) y' + Sum.elim (0 : ι → ℝ) z := by
        ext y' x; cases x <;> simp [inlCLM_apply]
      rw [heq]
      exact (inlCLM (ι := ι) (κ := κ)).hasFDerivAt.add_const (Sum.elim (0 : ι → ℝ) z)
    have hcomp := ((hF1.differentiable (by simp)) (Sum.elim y z)).hasFDerivAt.comp y hderiv_elim
    rwa [fderiv_comp_inlCLM] at hcomp
  have hmain : HasFDerivAt (fun y => ∫ z, F (Sum.elim y z) ∂stdG κ)
      (∫ z, F' y₀ z ∂stdG κ) y₀ :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le
      (Metric.ball_mem_nhds y₀ zero_lt_one)
      (Filter.Eventually.of_forall fun y =>
        ((hF 0).1.comp (continuous_sum_elim_right y)).aestronglyMeasurable)
      (integrable_elim_of_continuous_grow (hF 0).1 (hF 0).2 y₀)
      ((continuous_finset_sum _ fun α _ =>
        ((hpd_cont α).comp (continuous_sum_elim_right y₀)).smul continuous_const).aestronglyMeasurable)
      h_bound
      ((integrable_exp_sum_abs C).const_mul M)
      h_diff
  have hint_eq : ∫ z, F' y₀ z ∂stdG κ =
      ∑ α : ι, (∫ z, pd (Sum.inl α) F (Sum.elim y₀ z) ∂stdG κ) • coordCLM α := by
    dsimp only [F']
    rw [integral_finset_sum _ fun α _ =>
      (integrable_elim_of_continuous_grow (hpd_cont α) (hpd_grow α) y₀).smul_const (coordCLM α)]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [integral_smul_const]
  rwa [hint_eq] at hmain

private lemma pd_integral_reg {W : Finset ι} {F : (ι ⊕ κ → ℝ) → ℝ}
    (hF : Reg (W.disjSum Finset.univ) F) (α : ι) (y : ι → ℝ) :
    pd α (fun y => ∫ z, F (Sum.elim y z) ∂stdG κ) y =
      ∫ z, pd (Sum.inl α) F (Sum.elim y z) ∂stdG κ := by
  change fderiv ℝ (fun y => ∫ z, F (Sum.elim y z) ∂stdG κ) y (Pi.single α 1) =
    ∫ z, pd (Sum.inl α) F (Sum.elim y z) ∂stdG κ
  rw [(hasFDerivAt_integral_reg hF y).fderiv, clm_sum_apply]
  simp [coordCLM_apply, Pi.single_apply]

private lemma contDiff_one_integral_reg {W : Finset ι} {F : (ι ⊕ κ → ℝ) → ℝ}
    (hF : Reg (W.disjSum Finset.univ) F) :
    ContDiff ℝ 1 (fun y => ∫ z, F (Sum.elim y z) ∂stdG κ) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun y => (hasFDerivAt_integral_reg hF y).differentiableAt, ?_⟩
  have hfderiv : fderiv ℝ (fun y => ∫ z, F (Sum.elim y z) ∂stdG κ) =
      fun y => ∑ α : ι, (∫ z, pd (Sum.inl α) F (Sum.elim y z) ∂stdG κ) • coordCLM α :=
    funext fun y => (hasFDerivAt_integral_reg hF y).fderiv
  rw [hfderiv]
  exact continuous_finset_sum _ fun α _ =>
    (continuous_integral_of_continuous_grow (hF.pd (Sum.inl α) 0).1
      (hF.pd (Sum.inl α) 0).2).smul continuous_const

private lemma regN_integral {W : Finset ι} :
    ∀ (n : ℕ) {F : (ι ⊕ κ → ℝ) → ℝ}, Reg (W.disjSum Finset.univ) F →
      RegN W n (fun y => ∫ z, F (Sum.elim y z) ∂stdG κ)
  | 0, _, hF =>
      ⟨continuous_integral_of_continuous_grow (hF 0).1 (hF 0).2,
       grow_integral_of_continuous_grow (hF 0).1 (hF 0).2⟩
  | n + 1, F, hF => by
      refine ⟨contDiff_one_integral_reg hF,
        grow_integral_of_continuous_grow (hF 0).1 (hF 0).2, fun α => ?_⟩
      have hpd : pd α (fun y => ∫ z, F (Sum.elim y z) ∂stdG κ) =
          fun y => ∫ z, pd (Sum.inl α) F (Sum.elim y z) ∂stdG κ :=
        funext (pd_integral_reg hF α)
      rw [hpd]
      exact regN_integral n (hF.pd (Sum.inl α))

/-- Integrating out coordinates keeps regularity in the others, and the
derivatives pass under the integral. -/
theorem reg_integral {W : Finset ι} {F : (ι ⊕ κ → ℝ) → ℝ}
    (hF : Reg (W.disjSum Finset.univ) F) :
    Reg W (fun y => ∫ z, F (Sum.elim y z) ∂stdG κ) ∧
    ∀ α y, pd α (fun y => ∫ z, F (Sum.elim y z) ∂stdG κ) y =
      ∫ z, pd (Sum.inl α) F (Sum.elim y z) ∂stdG κ :=
  ⟨fun n => regN_integral n hF, pd_integral_reg hF⟩

end SpinGlass
