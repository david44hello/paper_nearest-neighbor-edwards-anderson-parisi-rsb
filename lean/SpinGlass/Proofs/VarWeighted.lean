-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.VarHeat

/-! The heat identity for a law with density `exp K`, and the two rules of calculus
behind the second derivative. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass.Rot
variable {ι : Type} [Fintype ι] [DecidableEq ι] (R : Rot ι) {K b : (Option ι → ℝ) → ℝ}

private lemma D_symm (α α' : ι) : R.D α α' = R.D α' α := by
  unfold D
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma pd_const {σ : Type} [Fintype σ] [DecidableEq σ] (c : ℝ) (γ : σ) (x : σ → ℝ) :
    pd γ (fun _ : σ → ℝ => c) x = 0 := by
  simp [pd, (hasFDerivAt_const c x).fderiv]

private lemma contDiff_const_mul {σ : Type} [Fintype σ] [DecidableEq σ]
    {f : (σ → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (c : ℝ) :
    ContDiff ℝ 1 (fun y => c * f y) :=
  contDiff_const.mul hf

private lemma pd_const_mul {σ : Type} [Fintype σ] [DecidableEq σ]
    {f : (σ → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (c : ℝ) (γ : σ) (x : σ → ℝ) :
    pd γ (fun y => c * f y) x = c * pd γ f x := by
  rw [pd_mul contDiff_const hf, pd_const, zero_mul, zero_add]

private lemma pd_neg {σ : Type} [Fintype σ] [DecidableEq σ]
    {f : (σ → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (γ : σ) (x : σ → ℝ) :
    pd γ (fun y => -f y) x = -pd γ f x := by
  have h : (fun y => -f y) = (fun y => (-1 : ℝ) * f y) := funext fun _ => by ring
  rw [h, pd_const_mul hf]
  ring

private lemma pd_div_const {σ : Type} [Fintype σ] [DecidableEq σ]
    {f : (σ → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (c : ℝ) (γ : σ) (x : σ → ℝ) :
    pd γ (fun y => f y / c) x = pd γ f x / c := by
  have h : (fun y => f y / c) = (fun y => f y * c⁻¹) := funext fun _ => div_eq_mul_inv _ _
  rw [h, pd_mul hf contDiff_const, pd_const, mul_zero, add_zero, ← div_eq_mul_inv]

private lemma contDiff_sum {σ τ : Type} [Fintype σ] [DecidableEq σ]
    (s : Finset τ) {F : τ → (σ → ℝ) → ℝ} (h : ∀ i ∈ s, ContDiff ℝ 1 (F i)) :
    ContDiff ℝ 1 (fun y => ∑ i ∈ s, F i y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact contDiff_const
  | insert a s ha ih =>
    have hfun : (fun y => ∑ i ∈ insert a s, F i y) = fun y => F a y + ∑ i ∈ s, F i y :=
      funext fun y => Finset.sum_insert ha
    rw [hfun]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma pd_sum {σ τ : Type} [Fintype σ] [DecidableEq σ]
    (s : Finset τ) {F : τ → (σ → ℝ) → ℝ} (h : ∀ i ∈ s, ContDiff ℝ 1 (F i))
    (γ : σ) (x : σ → ℝ) :
    pd γ (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, pd γ (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, pd_const]
  | insert a s ha ih =>
    have hfun : (fun y => ∑ i ∈ insert a s, F i y) = fun y => F a y + ∑ i ∈ s, F i y :=
      funext fun y => Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    have h1 : ContDiff ℝ 1 (F a) := h a (Finset.mem_insert_self a s)
    have h2 : ContDiff ℝ 1 (fun y => ∑ i ∈ s, F i y) :=
      contDiff_sum s (fun i hi => h i (Finset.mem_insert_of_mem hi))
    rw [pd_add h1 h2, ih (fun i hi => h i (Finset.mem_insert_of_mem hi))]

private lemma regN_neg {σ : Type} [Fintype σ] [DecidableEq σ] {W : Finset σ} :
    ∀ (n : ℕ) {f : (σ → ℝ) → ℝ}, RegN W n f → RegN W n (fun y => -f y)
  | 0, _, ⟨hc, C, hC⟩ => ⟨hc.neg, C, fun y => by simpa [abs_neg] using hC y⟩
  | n + 1, f, ⟨hcd, ⟨C, hC⟩, hpd⟩ =>
    ⟨hcd.neg, ⟨C, fun y => by simpa [abs_neg] using hC y⟩, fun α => by
      have h : pd α (fun y => -f y) = fun y => -pd α f y := funext (pd_neg hcd α)
      rw [h]
      exact regN_neg n (hpd α)⟩

private def noneCLM : (Option ι → ℝ) →L[ℝ] ℝ where
  toFun y := y none
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_apply none

private lemma noneCLM_apply (v : Option ι → ℝ) : noneCLM v = v none := rfl

private lemma hasFDerivAt_sin_none (x : Option ι → ℝ) :
    HasFDerivAt (fun y : Option ι → ℝ => Real.sin (y none))
      (Real.cos (x none) • (noneCLM (ι := ι))) x := by
  have h1 : HasFDerivAt (noneCLM (ι := ι)) (noneCLM (ι := ι)) x := (noneCLM (ι := ι)).hasFDerivAt
  have h2 : HasFDerivAt Real.sin
      ((1 : ℝ →L[ℝ] ℝ).smulRight (Real.cos (x none))) (noneCLM x) :=
    Real.hasDerivAt_sin (x none)
  have hcomp : HasFDerivAt (fun y : Option ι → ℝ => Real.sin (y none))
      (((1 : ℝ →L[ℝ] ℝ).smulRight (Real.cos (x none))).comp (noneCLM (ι := ι))) x :=
    HasFDerivAt.comp x h2 h1
  have hL : ((1 : ℝ →L[ℝ] ℝ).smulRight (Real.cos (x none))).comp (noneCLM (ι := ι)) =
      Real.cos (x none) • (noneCLM (ι := ι)) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.one_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    exact mul_comm _ _
  rwa [hL] at hcomp

private lemma hasFDerivAt_cos_none (x : Option ι → ℝ) :
    HasFDerivAt (fun y : Option ι → ℝ => Real.cos (y none))
      ((-Real.sin (x none)) • (noneCLM (ι := ι))) x := by
  have h1 : HasFDerivAt (noneCLM (ι := ι)) (noneCLM (ι := ι)) x := (noneCLM (ι := ι)).hasFDerivAt
  have h2 : HasFDerivAt Real.cos
      ((1 : ℝ →L[ℝ] ℝ).smulRight (-Real.sin (x none))) (noneCLM x) :=
    Real.hasDerivAt_cos (x none)
  have hcomp : HasFDerivAt (fun y : Option ι → ℝ => Real.cos (y none))
      (((1 : ℝ →L[ℝ] ℝ).smulRight (-Real.sin (x none))).comp (noneCLM (ι := ι))) x :=
    HasFDerivAt.comp x h2 h1
  have hL : ((1 : ℝ →L[ℝ] ℝ).smulRight (-Real.sin (x none))).comp (noneCLM (ι := ι)) =
      (-Real.sin (x none)) • (noneCLM (ι := ι)) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.one_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    exact mul_comm _ _
  rwa [hL] at hcomp

private lemma pd_sin_none (γ : Option ι) (x : Option ι → ℝ) :
    pd γ (fun y : Option ι → ℝ => Real.sin (y none)) x =
      if γ = none then Real.cos (x none) else 0 := by
  rw [pd, (hasFDerivAt_sin_none x).fderiv]
  simp only [ContinuousLinearMap.smul_apply, noneCLM_apply, smul_eq_mul]
  by_cases h : γ = none
  · subst h; simp
  · simp [h, Pi.single_eq_of_ne (Ne.symm h)]

private lemma pd_cos_none (γ : Option ι) (x : Option ι → ℝ) :
    pd γ (fun y : Option ι → ℝ => Real.cos (y none)) x =
      if γ = none then -Real.sin (x none) else 0 := by
  rw [pd, (hasFDerivAt_cos_none x).fderiv]
  simp only [ContinuousLinearMap.smul_apply, noneCLM_apply, smul_eq_mul]
  by_cases h : γ = none
  · subst h; simp
  · simp [h, Pi.single_eq_of_ne (Ne.symm h)]

private lemma regN_sin_cos_none :
    ∀ n : ℕ, RegN (∅ : Finset (Option ι)) n (fun x : Option ι → ℝ => Real.sin (x none)) ∧
             RegN (∅ : Finset (Option ι)) n (fun x : Option ι → ℝ => Real.cos (x none))
  | 0 =>
    ⟨⟨Real.continuous_sin.comp (continuous_apply none),
      1, fun y => by simp [Real.abs_sin_le_one]⟩,
     ⟨Real.continuous_cos.comp (continuous_apply none),
      1, fun y => by simp [Real.abs_cos_le_one]⟩⟩
  | n + 1 => by
    have ⟨hs, hc⟩ := regN_sin_cos_none n
    refine ⟨⟨Real.contDiff_sin.comp (noneCLM (ι := ι)).contDiff,
      ⟨1, fun y => by simp [Real.abs_sin_le_one]⟩, fun α => ?_⟩,
     ⟨Real.contDiff_cos.comp (noneCLM (ι := ι)).contDiff,
      ⟨1, fun y => by simp [Real.abs_cos_le_one]⟩, fun α => ?_⟩⟩
    · by_cases h : α = none
      · have hpd : pd α (fun x : Option ι → ℝ => Real.sin (x none)) = fun x => Real.cos (x none) :=
          funext fun x => by rw [pd_sin_none, if_pos h]
        rw [hpd]; exact hc
      · have hpd : pd α (fun x : Option ι → ℝ => Real.sin (x none)) = fun _ => 0 :=
          funext fun x => by rw [pd_sin_none, if_neg h]
        rw [hpd]; exact reg_const 0 n
    · by_cases h : α = none
      · have hpd : pd α (fun x : Option ι → ℝ => Real.cos (x none)) = fun x => -Real.sin (x none) :=
          funext fun x => by rw [pd_cos_none, if_pos h]
        rw [hpd]; exact regN_neg n hs
      · have hpd : pd α (fun x : Option ι → ℝ => Real.cos (x none)) = fun _ => 0 :=
          funext fun x => by rw [pd_cos_none, if_neg h]
        rw [hpd]; exact reg_const 0 n

private lemma reg_sin_none : Reg (∅ : Finset (Option ι)) (fun x : Option ι → ℝ => Real.sin (x none)) :=
  fun n => (regN_sin_cos_none (ι := ι) n).1

private lemma reg_cos_none : Reg (∅ : Finset (Option ι)) (fun x : Option ι → ℝ => Real.cos (x none)) :=
  fun n => (regN_sin_cos_none (ι := ι) n).2

private lemma reg_om : Reg (∅ : Finset (Option ι)) (om : (Option ι → ℝ) → ℝ) :=
  (reg_sin_none (ι := ι)).mul (reg_cos_none (ι := ι))

private lemma tame_om : Tame (om : (Option ι → ℝ) → ℝ) :=
  (reg_om (ι := ι)).mono (Finset.empty_subset _)

private lemma pd_some_om (α : ι) (x : Option ι → ℝ) : pd (some α) om x = 0 := by
  change pd (some α) (fun y => Real.sin (y none) * Real.cos (y none)) x = 0
  rw [pd_mul ((reg_sin_none (ι := ι)).contDiff 1) ((reg_cos_none (ι := ι)).contDiff 1),
      pd_sin_none, pd_cos_none]
  simp

private lemma tame_pd_of_mild (hK : Mild ∅ K) (γ : Option ι) : Tame (pd γ K) :=
  (hK.2 γ).mono (Finset.empty_subset _)

private lemma lap_tame (hK : Mild ∅ K) : Tame (R.lap K) :=
  Reg.sum Finset.univ fun α _ => Reg.sum Finset.univ fun α' _ =>
    ((tame_pd_of_mild hK (some α')).pd (some α)).const_mul (R.D α α')

theorem rate_tame (hK : Mild ∅ K) : Tame (R.rate K) := by
  have hdot : Tame (R.dot K K) :=
    Reg.sum Finset.univ fun α _ => Reg.sum Finset.univ fun α' _ =>
      ((tame_pd_of_mild hK (some α)).const_mul (R.D α α')).mul (tame_pd_of_mild hK (some α'))
  have hheat : Tame (R.heatOp K) :=
    (tame_pd_of_mild hK none).add (tame_om.mul (R.lap_tame hK))
  exact hheat.add (tame_om.mul hdot)

theorem dot_tame (hK : Mild ∅ K) (hb : Tame b) : Tame (R.dot K b) :=
  Reg.sum Finset.univ fun α _ => Reg.sum Finset.univ fun α' _ =>
    ((tame_pd_of_mild hK (some α)).const_mul (R.D α α')).mul (hb.pd (some α'))

private lemma dot_symm (u v : (Option ι → ℝ) → ℝ) (x : Option ι → ℝ) :
    R.dot u v x = R.dot v u x := by
  unfold dot
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun α' _ => ?_
  rw [R.D_symm α' α]
  ring

private lemma pd_exp_mul (hK : Mild ∅ K) (hb : Tame b) (γ : Option ι) (x : Option ι → ℝ) :
    pd γ (fun y => Real.exp (K y) * b y) x =
      Real.exp (K x) * (b x * pd γ K x + pd γ b x) := by
  rw [pd_mul (hK.exp_tame.contDiff 1) (hb.contDiff 1), pd_exp (hK.contDiff 1)]
  ring

private lemma pd_pd_exp_mul (hK : Mild ∅ K) (hb : Tame b) (γ₁ γ₂ : Option ι) (x : Option ι → ℝ) :
    pd γ₁ (pd γ₂ (fun y => Real.exp (K y) * b y)) x =
      Real.exp (K x) * (b x * pd γ₁ K x * pd γ₂ K x + b x * pd γ₁ (pd γ₂ K) x +
        pd γ₁ K x * pd γ₂ b x + pd γ₁ b x * pd γ₂ K x + pd γ₁ (pd γ₂ b) x) := by
  have hfun : pd γ₂ (fun y => Real.exp (K y) * b y) =
      fun y => Real.exp (K y) * (b y * pd γ₂ K y + pd γ₂ b y) :=
    funext (pd_exp_mul hK hb γ₂)
  rw [hfun]
  have hK2 : ContDiff ℝ 1 (pd γ₂ K) := (hK.2 γ₂).contDiff 1
  have hb2 : ContDiff ℝ 1 (pd γ₂ b) := (hb.pd γ₂).contDiff 1
  have hinner : ContDiff ℝ 1 (fun y => b y * pd γ₂ K y + pd γ₂ b y) :=
    ((hb.contDiff 1).mul hK2).add hb2
  rw [pd_mul (hK.exp_tame.contDiff 1) hinner, pd_exp (hK.contDiff 1),
      pd_add ((hb.contDiff 1).mul hK2) hb2, pd_mul (hb.contDiff 1) hK2]
  ring

private lemma lap_exp_mul (hK : Mild ∅ K) (hb : Tame b) (x : Option ι → ℝ) :
    R.lap (fun y => Real.exp (K y) * b y) x =
      Real.exp (K x) * (b x * R.dot K K x + b x * R.lap K x + 2 * R.dot K b x + R.lap b x) := by
  have h1 : R.lap (fun y => Real.exp (K y) * b y) x =
      Real.exp (K x) * (b x * R.dot K K x + b x * R.lap K x +
        R.dot K b x + R.dot b K x + R.lap b x) := by
    unfold lap dot
    simp only [pd_pd_exp_mul hK hb, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun α' _ => ?_
    ring
  rw [h1, R.dot_symm b K x]
  ring

private lemma heatOp_exp_mul (hK : Mild ∅ K) (hb : Tame b) (x : Option ι → ℝ) :
    R.heatOp (fun y => Real.exp (K y) * b y) x =
      Real.exp (K x) * (b x * R.rate K x + R.heatOp b x + 2 * om x * R.dot K b x) := by
  unfold rate heatOp
  rw [pd_exp_mul hK hb none x, R.lap_exp_mul hK hb x]
  ring

theorem weighted_heat (hK : Mild ∅ K) (hb : Tame b) (θ : ℝ) :
    HasDerivAt (fun θ => ∫ y, Real.exp (K (R.at' θ y)) * b (R.at' θ y) ∂stdG ι)
      (∫ y, Real.exp (K (R.at' θ y)) * (b (R.at' θ y) * R.rate K (R.at' θ y) +
        R.heatOp b (R.at' θ y) + 2 * om (R.at' θ y) * R.dot K b (R.at' θ y)) ∂stdG ι) θ := by
  have h := R.heat (hK.exp_tame.mul hb) θ
  have heq : (fun y => R.heatOp (fun x => Real.exp (K x) * b x) (R.at' θ y)) =
      (fun y => Real.exp (K (R.at' θ y)) * (b (R.at' θ y) * R.rate K (R.at' θ y) +
        R.heatOp b (R.at' θ y) + 2 * om (R.at' θ y) * R.dot K b (R.at' θ y))) :=
    funext fun y => R.heatOp_exp_mul hK hb (R.at' θ y)
  rwa [heq] at h

private lemma sum_comm_2 {α₁ α₂ β₁ β₂ : Type*}
    (s₁ : Finset α₁) (s₂ : Finset α₂) (t₁ : Finset β₁) (t₂ : Finset β₂)
    (f : α₁ → α₂ → β₁ → β₂ → ℝ) :
    (∑ a₁ ∈ s₁, ∑ a₂ ∈ s₂, ∑ b₁ ∈ t₁, ∑ b₂ ∈ t₂, f a₁ a₂ b₁ b₂) =
      ∑ b₁ ∈ t₁, ∑ b₂ ∈ t₂, ∑ a₁ ∈ s₁, ∑ a₂ ∈ s₂, f a₁ a₂ b₁ b₂ := by
  calc (∑ a₁ ∈ s₁, ∑ a₂ ∈ s₂, ∑ b₁ ∈ t₁, ∑ b₂ ∈ t₂, f a₁ a₂ b₁ b₂)
      = ∑ a₁ ∈ s₁, ∑ b₁ ∈ t₁, ∑ a₂ ∈ s₂, ∑ b₂ ∈ t₂, f a₁ a₂ b₁ b₂ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b₁ ∈ t₁, ∑ a₁ ∈ s₁, ∑ a₂ ∈ s₂, ∑ b₂ ∈ t₂, f a₁ a₂ b₁ b₂ :=
          Finset.sum_comm
    _ = ∑ b₁ ∈ t₁, ∑ a₁ ∈ s₁, ∑ b₂ ∈ t₂, ∑ a₂ ∈ s₂, f a₁ a₂ b₁ b₂ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b₁ ∈ t₁, ∑ b₂ ∈ t₂, ∑ a₁ ∈ s₁, ∑ a₂ ∈ s₂, f a₁ a₂ b₁ b₂ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma dot_add_right {u v₁ v₂ : (Option ι → ℝ) → ℝ}
    (hv₁ : ContDiff ℝ 1 v₁) (hv₂ : ContDiff ℝ 1 v₂) (x : Option ι → ℝ) :
    R.dot u (fun y => v₁ y + v₂ y) x = R.dot u v₁ x + R.dot u v₂ x := by
  unfold dot
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun α' _ => ?_
  rw [pd_add hv₁ hv₂]
  ring

private lemma dot_om_mul_right {u v : (Option ι → ℝ) → ℝ}
    (hv : ContDiff ℝ 1 v) (x : Option ι → ℝ) :
    R.dot u (fun y => om y * v y) x = om x * R.dot u v x := by
  unfold dot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α' _ => ?_
  rw [pd_mul ((reg_om (ι := ι)).contDiff 1) hv, pd_some_om]
  ring

private lemma two_mul_dot_div_two {u v : (Option ι → ℝ) → ℝ} (hv : ContDiff ℝ 1 v)
    (x : Option ι → ℝ) :
    2 * R.dot u (fun y => v y / 2) x = R.dot u v x := by
  unfold dot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α' _ => ?_
  rw [pd_div_const hv]
  ring

private lemma dot_rate (hK : Mild ∅ K) (x : Option ι → ℝ) :
    R.dot K (R.rate K) x =
      R.dot K (pd none K) x + om x * R.dot K (R.lap K) x + om x * R.dot K (R.dot K K) x := by
  have hpd0 : ContDiff ℝ 1 (pd none K) := (hK.2 none).contDiff 1
  have hlap : ContDiff ℝ 1 (R.lap K) := (R.lap_tame hK).contDiff 1
  have hdot : ContDiff ℝ 1 (R.dot K K) := (R.dot_tame hK hK.tame).contDiff 1
  have hom : ContDiff ℝ 1 (om : (Option ι → ℝ) → ℝ) := (reg_om (ι := ι)).contDiff 1
  have hheat : ContDiff ℝ 1 (R.heatOp K) := hpd0.add (hom.mul hlap)
  change R.dot K (fun y => R.heatOp K y + om y * R.dot K K y) x = _
  rw [R.dot_add_right hheat (hom.mul hdot), R.dot_om_mul_right hdot]
  change R.dot K (fun y => pd none K y + om y * R.lap K y) x + _ = _
  rw [R.dot_add_right hpd0 (hom.mul hlap), R.dot_om_mul_right hlap]

private lemma pd_dot_self_div_two (hK : Mild ∅ K) (γ : Option ι) (x : Option ι → ℝ) :
    pd γ (fun y => R.dot K K y / 2) x =
      ∑ α, ∑ α', R.D α α' * pd (some α) K x * pd γ (pd (some α') K) x := by
  have hK1 : ∀ α : ι, ContDiff ℝ 1 (pd (some α) K) := fun α => (hK.2 (some α)).contDiff 1
  have hdot : ContDiff ℝ 1 (R.dot K K) := (R.dot_tame hK hK.tame).contDiff 1
  rw [pd_div_const hdot]
  have hpd_dot : pd γ (R.dot K K) x =
      2 * ∑ α, ∑ α', R.D α α' * pd (some α) K x * pd γ (pd (some α') K) x := by
    unfold dot
    rw [pd_sum Finset.univ (fun α _ => contDiff_sum Finset.univ fun α' _ =>
      (contDiff_const_mul (hK1 α) (R.D α α')).mul (hK1 α'))]
    have hstep : ∀ α, pd γ (fun y => ∑ α', R.D α α' * pd (some α) K y * pd (some α') K y) x =
        (∑ α', R.D α α' * pd γ (pd (some α) K) x * pd (some α') K x) +
        (∑ α', R.D α α' * pd (some α) K x * pd γ (pd (some α') K) x) := by
      intro α
      rw [pd_sum Finset.univ (fun α' _ => (contDiff_const_mul (hK1 α) (R.D α α')).mul (hK1 α'))]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α' _ => ?_
      rw [pd_mul (contDiff_const_mul (hK1 α) (R.D α α')) (hK1 α'), pd_const_mul (hK1 α)]
    simp_rw [hstep]
    rw [Finset.sum_add_distrib]
    have hswap : (∑ α, ∑ α', R.D α α' * pd γ (pd (some α) K) x * pd (some α') K x) =
        ∑ α, ∑ α', R.D α α' * pd (some α) K x * pd γ (pd (some α') K) x := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun α' _ => ?_
      rw [R.D_symm α' α]
      ring
    rw [hswap]
    ring
  rw [hpd_dot]
  ring

private lemma pd_none_dot_self_div_two (hK : Mild ∅ K) (x : Option ι → ℝ) :
    pd none (fun y => R.dot K K y / 2) x = R.dot K (pd none K) x := by
  rw [R.pd_dot_self_div_two hK none x]
  unfold dot
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun α' _ => ?_
  rw [pd_comm (hK.contDiff 2) none (some α')]

private lemma pd_lap (hK : Mild ∅ K) (γ : Option ι) (x : Option ι → ℝ) :
    pd γ (R.lap K) x = ∑ β, ∑ β', R.D β β' * pd γ (pd (some β) (pd (some β') K)) x := by
  have hK2 : ∀ β β' : ι, ContDiff ℝ 1 (pd (some β) (pd (some β') K)) :=
    fun β β' => ((hK.2 (some β')).pd (some β)).contDiff 1
  unfold lap
  rw [pd_sum Finset.univ (fun β _ => contDiff_sum Finset.univ fun β' _ =>
    contDiff_const_mul (hK2 β β') (R.D β β'))]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [pd_sum Finset.univ (fun β' _ => contDiff_const_mul (hK2 β β') (R.D β β'))]
  refine Finset.sum_congr rfl fun β' _ => ?_
  exact pd_const_mul (hK2 β β') (R.D β β') γ x

private lemma lap_dot_self_div_two (hK : Mild ∅ K) (x : Option ι → ℝ) :
    R.lap (fun y => R.dot K K y / 2) x = R.dot K (R.lap K) x + R.tr2 K x := by
  have hK1 : ∀ α : ι, ContDiff ℝ 1 (pd (some α) K) := fun α => (hK.2 (some α)).contDiff 1
  have hK2 : ∀ β' α' : ι, ContDiff ℝ 1 (pd (some β') (pd (some α') K)) :=
    fun β' α' => ((hK.2 (some α')).pd (some β')).contDiff 1
  have hpd2 : ∀ β β' : ι,
      pd (some β) (pd (some β') (fun y => R.dot K K y / 2)) x =
        (∑ α, ∑ α', R.D α α' * pd (some α) K x *
          pd (some β) (pd (some β') (pd (some α') K)) x) +
        (∑ α, ∑ α', R.D α α' * pd (some β) (pd (some α) K) x *
          pd (some β') (pd (some α') K) x) := by
    intro β β'
    have hfun : pd (some β') (fun y => R.dot K K y / 2) =
        fun y => ∑ α, ∑ α', R.D α α' * pd (some α) K y * pd (some β') (pd (some α') K) y :=
      funext (R.pd_dot_self_div_two hK (some β'))
    rw [hfun]
    rw [pd_sum Finset.univ (fun α _ => contDiff_sum Finset.univ fun α' _ =>
      (contDiff_const_mul (hK1 α) (R.D α α')).mul (hK2 β' α'))]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [pd_sum Finset.univ (fun α' _ => (contDiff_const_mul (hK1 α) (R.D α α')).mul (hK2 β' α'))]
    refine Finset.sum_congr rfl fun α' _ => ?_
    rw [pd_mul (contDiff_const_mul (hK1 α) (R.D α α')) (hK2 β' α'), pd_const_mul (hK1 α)]
    ring
  have hsplit : R.lap (fun y => R.dot K K y / 2) x =
      (∑ β, ∑ β', ∑ α, ∑ α', R.D β β' * R.D α α' * pd (some α) K x *
        pd (some β) (pd (some β') (pd (some α') K)) x) +
      (∑ β, ∑ β', ∑ α, ∑ α', R.D β β' * R.D α α' * pd (some β) (pd (some α) K) x *
        pd (some β') (pd (some α') K) x) := by
    change ∑ β, ∑ β', R.D β β' * pd (some β) (pd (some β') (fun y => R.dot K K y / 2)) x = _
    simp only [hpd2, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    congr 1 <;>
      refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun β' _ =>
        Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun α' _ => by ring
  rw [hsplit]
  congr 1
  · rw [sum_comm_2]
    change _ = ∑ α, ∑ α', R.D α α' * pd (some α) K x * pd (some α') (R.lap K) x
    simp only [R.pd_lap hK, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun α' _ =>
      Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun β' _ => ?_
    have hcomm1 : pd (some β') (pd (some α') K) = pd (some α') (pd (some β') K) :=
      pd_comm (hK.contDiff 2) (some β') (some α')
    have hcomm2 : pd (some β) (pd (some α') (pd (some β') K)) =
        pd (some α') (pd (some β) (pd (some β') K)) :=
      pd_comm ((hK.2 (some β')).contDiff 2) (some β) (some α')
    rw [hcomm1, hcomm2]
    ring
  · rw [Finset.sum_comm]
    unfold tr2
    refine Finset.sum_congr rfl fun β' _ => Finset.sum_congr rfl fun β _ =>
      Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun α' _ => ?_
    have hcomm : pd (some β') (pd (some α') K) = pd (some α') (pd (some β') K) :=
      pd_comm (hK.contDiff 2) (some β') (some α')
    rw [R.D_symm β β', hcomm]
    ring

/-- The commutation rule for `b = DKᵀ D DK / 2`. -/
theorem bochner (hK : Mild ∅ K) (x : Option ι → ℝ) :
    R.heatOp (fun x => R.dot K K x / 2) x + 2 * om x * R.dot K (fun x => R.dot K K x / 2) x =
      R.dot K (R.rate K) x + om x * R.tr2 K x := by
  have h1 : pd none (fun y => R.dot K K y / 2) x = R.dot K (pd none K) x :=
    R.pd_none_dot_self_div_two hK x
  have h2 : R.lap (fun y => R.dot K K y / 2) x = R.dot K (R.lap K) x + R.tr2 K x :=
    R.lap_dot_self_div_two hK x
  have h3 : 2 * R.dot K (fun y => R.dot K K y / 2) x = R.dot K (R.dot K K) x :=
    R.two_mul_dot_div_two ((R.dot_tame hK hK.tame).contDiff 1) x
  have h3' : 2 * om x * R.dot K (fun y => R.dot K K y / 2) x = om x * R.dot K (R.dot K K) x := by
    calc 2 * om x * R.dot K (fun y => R.dot K K y / 2) x
        = om x * (2 * R.dot K (fun y => R.dot K K y / 2) x) := by ring
      _ = om x * R.dot K (R.dot K K) x := by rw [h3]
  have h4 : R.dot K (R.rate K) x =
      R.dot K (pd none K) x + om x * R.dot K (R.lap K) x + om x * R.dot K (R.dot K K) x :=
    R.dot_rate hK x
  change pd none (fun y => R.dot K K y / 2) x + om x * R.lap (fun y => R.dot K K y / 2) x +
      2 * om x * R.dot K (fun y => R.dot K K y / 2) x = _
  rw [h1, h2, h3', h4]
  ring

end SpinGlass.Rot
