-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.RegClosure

/-! Closure properties of regular functions. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {W : Finset ι} {f g : (ι → ℝ) → ℝ}

private def coordCLM {τ : Type} (i : τ) : (τ → ℝ) →L[ℝ] ℝ where
  toFun y := y i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_apply i

private lemma clm_sum_apply {σ τ : Type} [Fintype τ] (s : Finset σ)
    (L : σ → (τ → ℝ) →L[ℝ] ℝ) (v : τ → ℝ) :
    (∑ i ∈ s, L i) v = ∑ i ∈ s, L i v := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma pi_eq_sum_single (v : ι → ℝ) :
    v = ∑ α : ι, v α • Pi.single α (1 : ℝ) := by
  funext β
  simp [Finset.sum_apply, Pi.single_apply]

private lemma fderiv_eq_sum_pd (f : (ι → ℝ) → ℝ) (y : ι → ℝ) :
    fderiv ℝ f y = ∑ α : ι, pd α f y • coordCLM α := by
  ext v
  rw [clm_sum_apply]
  conv_lhs => rw [pi_eq_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  exact mul_comm _ _

private lemma pd_const (c : ℝ) (α : ι) (y : ι → ℝ) :
    pd α (fun _ : ι → ℝ => c) y = 0 := by
  rw [pd, (hasFDerivAt_const c y).fderiv, ContinuousLinearMap.zero_apply]

private lemma grow_nonneg {τ : Type} {U : Finset τ} {u : (τ → ℝ) → ℝ} {C : ℝ}
    (hC : ∀ y, |u y| ≤ C * Real.exp (C * ∑ α ∈ U, |y α|)) : 0 ≤ C := by
  have h0 := hC 0
  simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero, mul_zero, Real.exp_zero,
    mul_one] at h0
  exact (abs_nonneg (u 0)).trans h0

private lemma grow_empty_bound {τ : Type} {u : (τ → ℝ) → ℝ}
    (h : Grow (∅ : Finset τ) u) : ∃ M : ℝ, 0 ≤ M ∧ ∀ y, |u y| ≤ M := by
  rcases h with ⟨C, hC⟩
  have hC' : ∀ y, |u y| ≤ C := fun y => by
    simpa only [Finset.sum_empty, mul_zero, Real.exp_zero, mul_one] using hC y
  exact ⟨C, (abs_nonneg (u 0)).trans (hC' 0), hC'⟩

private lemma grow_of_bounded {τ : Type} {U : Finset τ} {u : (τ → ℝ) → ℝ}
    (M : ℝ) (hM : 0 ≤ M) (hu : ∀ y, |u y| ≤ M) : Grow U u := by
  refine ⟨M, fun y => ?_⟩
  have hexp : 1 ≤ Real.exp (M * ∑ α ∈ U, |y α|) :=
    Real.one_le_exp (mul_nonneg hM (Finset.sum_nonneg fun α _ => abs_nonneg _))
  calc
    |u y| ≤ M := hu y
    _ = M * 1 := (mul_one M).symm
    _ ≤ M * Real.exp (M * ∑ α ∈ U, |y α|) := mul_le_mul_of_nonneg_left hexp hM

private lemma grow_add {τ : Type} {U : Finset τ} {u v : (τ → ℝ) → ℝ}
    (hu : Grow U u) (hv : Grow U v) : Grow U (fun y => u y + v y) := by
  rcases hu with ⟨C₁, hC₁⟩
  rcases hv with ⟨C₂, hC₂⟩
  have h1 : 0 ≤ C₁ := grow_nonneg hC₁
  have h2 : 0 ≤ C₂ := grow_nonneg hC₂
  refine ⟨C₁ + C₂, fun y => ?_⟩
  set S := ∑ α ∈ U, |y α|
  have hS : 0 ≤ S := Finset.sum_nonneg fun α _ => abs_nonneg _
  have he1 : Real.exp (C₁ * S) ≤ Real.exp ((C₁ + C₂) * S) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h2) hS)
  have he2 : Real.exp (C₂ * S) ≤ Real.exp ((C₁ + C₂) * S) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left h1) hS)
  calc
    |u y + v y| ≤ |u y| + |v y| := abs_add_le _ _
    _ ≤ C₁ * Real.exp (C₁ * S) + C₂ * Real.exp (C₂ * S) := add_le_add (hC₁ y) (hC₂ y)
    _ ≤ C₁ * Real.exp ((C₁ + C₂) * S) + C₂ * Real.exp ((C₁ + C₂) * S) :=
      add_le_add (mul_le_mul_of_nonneg_left he1 h1) (mul_le_mul_of_nonneg_left he2 h2)
    _ = (C₁ + C₂) * Real.exp ((C₁ + C₂) * S) := (add_mul _ _ _).symm

private lemma grow_mul {τ : Type} {U : Finset τ} {u v : (τ → ℝ) → ℝ}
    (hu : Grow U u) (hv : Grow U v) : Grow U (fun y => u y * v y) := by
  rcases hu with ⟨C₁, hC₁⟩
  rcases hv with ⟨C₂, hC₂⟩
  have h1 : 0 ≤ C₁ := grow_nonneg hC₁
  have h2 : 0 ≤ C₂ := grow_nonneg hC₂
  refine ⟨C₁ * C₂ + C₁ + C₂, fun y => ?_⟩
  set S := ∑ α ∈ U, |y α|
  have hS : 0 ≤ S := Finset.sum_nonneg fun α _ => abs_nonneg _
  have hprod : C₁ * C₂ ≤ C₁ * C₂ + C₁ + C₂ := by linarith
  have hsum : C₁ + C₂ ≤ C₁ * C₂ + C₁ + C₂ := by nlinarith
  have hexp : Real.exp ((C₁ + C₂) * S) ≤ Real.exp ((C₁ * C₂ + C₁ + C₂) * S) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hsum hS)
  calc
    |u y * v y| = |u y| * |v y| := abs_mul _ _
    _ ≤ (C₁ * Real.exp (C₁ * S)) * (C₂ * Real.exp (C₂ * S)) :=
      mul_le_mul (hC₁ y) (hC₂ y) (abs_nonneg _) (mul_nonneg h1 (Real.exp_pos _).le)
    _ = (C₁ * C₂) * Real.exp ((C₁ + C₂) * S) := by
      rw [add_mul, Real.exp_add]; ring
    _ ≤ (C₁ * C₂ + C₁ + C₂) * Real.exp ((C₁ * C₂ + C₁ + C₂) * S) :=
      mul_le_mul hprod hexp (Real.exp_pos _).le (by nlinarith)

private lemma regN_of_succ {τ : Type} [Fintype τ] [DecidableEq τ] {U : Finset τ} :
    ∀ {n : ℕ} {u : (τ → ℝ) → ℝ}, RegN U (n + 1) u → RegN U n u
  | 0, _, hu => ⟨hu.1.continuous, hu.2.1⟩
  | _ + 1, _, hu => ⟨hu.1, hu.2.1, fun α => regN_of_succ (hu.2.2 α)⟩

private lemma regN_add {τ : Type} [Fintype τ] [DecidableEq τ] {U : Finset τ} :
    ∀ {n : ℕ} {u v : (τ → ℝ) → ℝ}, RegN U n u → RegN U n v → RegN U n (fun y => u y + v y)
  | 0, _, _, hu, hv => ⟨hu.1.add hv.1, grow_add hu.2 hv.2⟩
  | _ + 1, u, v, hu, hv => by
    refine ⟨hu.1.add hv.1, grow_add hu.2.1 hv.2.1, fun α => ?_⟩
    have h : pd α (fun y => u y + v y) = fun y => pd α u y + pd α v y :=
      funext (pd_add hu.1 hv.1 α)
    rw [h]
    exact regN_add (hu.2.2 α) (hv.2.2 α)

private lemma regN_sum {τ σ : Type} [Fintype τ] [DecidableEq τ] {U : Finset τ}
    (s : Finset σ) {n : ℕ} {F : σ → (τ → ℝ) → ℝ} (h : ∀ i ∈ s, RegN U n (F i)) :
    RegN U n (fun y => ∑ i ∈ s, F i y) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact reg_const 0 n
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact regN_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma regN_mul {τ : Type} [Fintype τ] [DecidableEq τ] {U : Finset τ} :
    ∀ {n : ℕ} {u v : (τ → ℝ) → ℝ}, RegN U n u → RegN U n v → RegN U n (fun y => u y * v y)
  | 0, _, _, hu, hv => ⟨hu.1.mul hv.1, grow_mul hu.2 hv.2⟩
  | _ + 1, u, v, hu, hv => by
    refine ⟨hu.1.mul hv.1, grow_mul hu.2.1 hv.2.1, fun α => ?_⟩
    have h : pd α (fun y => u y * v y) = fun y => pd α u y * v y + u y * pd α v y :=
      funext (pd_mul hu.1 hv.1 α)
    rw [h]
    exact regN_add (regN_mul (hu.2.2 α) (regN_of_succ hv))
      (regN_mul (regN_of_succ hu) (hv.2.2 α))

private lemma reg_of_mild_grow {τ : Type} [Fintype τ] [DecidableEq τ] {U : Finset τ}
    {u : (τ → ℝ) → ℝ} (hu : Mild U u) (hg : Grow U u) : Reg U u := by
  intro n
  cases n with
  | zero => exact ⟨hu.1.continuous, hg⟩
  | succ n => exact ⟨hu.1, hg, fun α => hu.2 α n⟩

private lemma mild_empty_linear_bound (hf : Mild (∅ : Finset ι) f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y, |f y| ≤ |f 0| + M * ∑ α : ι, |y α| := by
  have hbd : ∀ α : ι, ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |pd α f y| ≤ C :=
    fun α => grow_empty_bound (hf.2 α).grow
  choose C hC0 hC using hbd
  refine ⟨∑ α : ι, C α, Finset.sum_nonneg fun α _ => hC0 α, fun y => ?_⟩
  let g : ℝ → ℝ := fun t => f (t • y)
  let γ : ℝ →L[ℝ] (ι → ℝ) :=
    { toFun := fun s => s • y
      map_add' := fun s₁ s₂ => add_smul s₁ s₂ y
      map_smul' := fun c s => by simpa only [RingHom.id_apply, smul_eq_mul] using mul_smul c s y
      cont := continuous_id.smul continuous_const }
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (fderiv ℝ f (t • y) y) t := fun t => by
    have hcomp : HasFDerivAt g ((fderiv ℝ f (t • y)).comp γ) t :=
      (hf.1.differentiable (by simp) (t • y)).hasFDerivAt.comp t γ.hasFDerivAt
    have h1 : ((fderiv ℝ f (t • y)).comp γ) 1 = fderiv ℝ f (t • y) y := by
      rw [ContinuousLinearMap.comp_apply]
      exact congrArg (fderiv ℝ f (t • y)) (one_smul ℝ y)
    exact h1 ▸ hcomp.hasDerivAt
  have hg_cont : Continuous g :=
    hf.1.continuous.comp (continuous_id.smul continuous_const)
  obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope g zero_lt_one hg_cont.continuousOn
    fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt
  have hdiff : f y - f 0 = fderiv ℝ f (c • y) y := by
    have h1 : g 1 = f y := by simp [g]
    have h0 : g 0 = f 0 := by simp [g]
    rw [(hg_deriv c).deriv, h1, h0, sub_zero, div_one] at hc
    exact hc.symm
  have hfd : fderiv ℝ f (c • y) y = ∑ α : ι, pd α f (c • y) * y α := by
    rw [fderiv_eq_sum_pd, clm_sum_apply]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [ContinuousLinearMap.smul_apply, smul_eq_mul]
    rfl
  have hsub : |f y - f 0| ≤ (∑ α : ι, C α) * ∑ α : ι, |y α| := by
    rw [hdiff, hfd]
    calc
      |∑ α : ι, pd α f (c • y) * y α|
          ≤ ∑ α : ι, |pd α f (c • y) * y α| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ α : ι, |pd α f (c • y)| * |y α| :=
        Finset.sum_congr rfl fun α _ => abs_mul _ _
      _ ≤ ∑ α : ι, (∑ β : ι, C β) * |y α| := by
        refine Finset.sum_le_sum fun α _ => ?_
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        exact (hC α (c • y)).trans
          (Finset.single_le_sum (fun β _ => hC0 β) (Finset.mem_univ α))
      _ = (∑ β : ι, C β) * ∑ α : ι, |y α| := (Finset.mul_sum _ _ _).symm
  calc
    |f y| = |(f y - f 0) + f 0| := by rw [sub_add_cancel]
    _ ≤ |f y - f 0| + |f 0| := abs_add_le _ _
    _ = |f 0| + |f y - f 0| := add_comm _ _
    _ ≤ |f 0| + (∑ α : ι, C α) * ∑ α : ι, |y α| := add_le_add le_rfl hsub

private lemma pd_comp (hf : ContDiff ℝ 1 f) {l : ι → (κ → ℝ) → ℝ}
    (hl : ∀ α, ContDiff ℝ 1 (l α)) (β : κ) (y : κ → ℝ) :
    pd β (fun y => f (fun α => l α y)) y =
      ∑ α : ι, pd α f (fun α => l α y) * pd β (l α) y := by
  let L : (κ → ℝ) → (ι → ℝ) := fun y α => l α y
  have hL : ContDiff ℝ 1 L := contDiff_pi.mpr hl
  have hLd : DifferentiableAt ℝ L y := hL.differentiable (by simp) y
  have hfd : DifferentiableAt ℝ f (L y) := hf.differentiable (by simp) (L y)
  have hcomp : HasFDerivAt (fun y => f (L y)) ((fderiv ℝ f (L y)).comp (fderiv ℝ L y)) y :=
    hfd.hasFDerivAt.comp y hLd.hasFDerivAt
  have hcoord : ∀ α : ι, fderiv ℝ L y (Pi.single β 1) α = pd β (l α) y := fun α => by
    have hα : HasFDerivAt (l α) ((coordCLM α).comp (fderiv ℝ L y)) y :=
      (coordCLM α).hasFDerivAt.comp y hLd.hasFDerivAt
    rw [pd, hα.fderiv]
    rfl
  rw [pd, hcomp.fderiv, ContinuousLinearMap.comp_apply, fderiv_eq_sum_pd, clm_sum_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [ContinuousLinearMap.smul_apply, smul_eq_mul]
  exact congrArg (pd α f (L y) * ·) (hcoord α)

private lemma regN_comp_bounded {W' : Finset κ} {l : ι → (κ → ℝ) → ℝ}
    (hl : ∀ α, Mild W' (l α)) :
    ∀ n : ℕ, ∀ f : (ι → ℝ) → ℝ, Reg ∅ f → RegN W' n (fun y => f (fun α => l α y)) := by
  intro n
  induction n with
  | zero =>
    intro f hf
    obtain ⟨M, hM, hbd⟩ := grow_empty_bound hf.grow
    exact ⟨(hf 0).1.comp (continuous_pi fun α => (hl α).1.continuous),
      grow_of_bounded M hM fun y => hbd (fun α => l α y)⟩
  | succ n ih =>
    intro f hf
    obtain ⟨M, hM, hbd⟩ := grow_empty_bound hf.grow
    refine ⟨(hf 1).1.comp (contDiff_pi.mpr fun α => (hl α).1),
      grow_of_bounded M hM fun y => hbd (fun α => l α y), fun β => ?_⟩
    have hpd : pd β (fun y => f (fun α => l α y)) =
        fun y => ∑ α : ι, pd α f (fun γ => l γ y) * pd β (l α) y :=
      funext (pd_comp (hf 1).1 (fun α => (hl α).1) β)
    rw [hpd]
    exact regN_sum Finset.univ fun α _ =>
      regN_mul (ih (pd α f) (hf.pd α)) ((hl α).2 β n)

private lemma contDiff_affine (A : κ → ι → ℝ) (b : ι → ℝ) :
    ContDiff ℝ 1 (affine A b) :=
  contDiff_pi.mpr fun α =>
    contDiff_const.add (ContDiff.sum fun β _ => contDiff_const.mul (coordCLM β).contDiff)

private lemma grow_comp_affine (hf : Grow Finset.univ f) (A : κ → ι → ℝ) (b : ι → ℝ) :
    Grow Finset.univ (fun y => f (affine A b y)) := by
  rcases hf with ⟨C, hC⟩
  have hC0 : 0 ≤ C := grow_nonneg hC
  let B : ℝ := ∑ α : ι, |b α|
  let M : ℝ := ∑ β : κ, ∑ α : ι, |A β α|
  have hB : 0 ≤ B := Finset.sum_nonneg fun α _ => abs_nonneg _
  have hM : 0 ≤ M := Finset.sum_nonneg fun β _ => Finset.sum_nonneg fun α _ => abs_nonneg _
  refine ⟨C * Real.exp (C * B) + C * M, fun y => ?_⟩
  set S := ∑ β : κ, |y β|
  have hS : 0 ≤ S := Finset.sum_nonneg fun β _ => abs_nonneg _
  have haff : ∑ α : ι, |affine A b y α| ≤ B + M * S := by
    calc
      ∑ α : ι, |affine A b y α|
          ≤ ∑ α : ι, (|b α| + ∑ β : κ, |A β α| * |y β|) := by
            refine Finset.sum_le_sum fun α _ => ?_
            calc
              |b α + ∑ β : κ, A β α * y β|
                  ≤ |b α| + |∑ β : κ, A β α * y β| := abs_add_le _ _
              _ ≤ |b α| + ∑ β : κ, |A β α * y β| :=
                add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)
              _ = |b α| + ∑ β : κ, |A β α| * |y β| := by simp only [abs_mul]
      _ = B + ∑ α : ι, ∑ β : κ, |A β α| * |y β| := Finset.sum_add_distrib
      _ = B + ∑ β : κ, ∑ α : ι, |A β α| * |y β| := by rw [Finset.sum_comm]
      _ = B + ∑ β : κ, (∑ α : ι, |A β α|) * |y β| := by
            congr 1
            exact Finset.sum_congr rfl fun β _ => (Finset.sum_mul _ _ _).symm
      _ ≤ B + ∑ β : κ, M * |y β| := by
            refine add_le_add le_rfl (Finset.sum_le_sum fun β _ => ?_)
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            have hle : ∑ α : ι, |A β α| ≤ ∑ β' : κ, ∑ α : ι, |A β' α| :=
              Finset.single_le_sum
                (fun β' _ => Finset.sum_nonneg fun α _ => abs_nonneg (A β' α))
                (Finset.mem_univ β)
            exact hle
      _ = B + M * S := by rw [Finset.mul_sum]
  have h1 : C * Real.exp (C * B) ≤ C * Real.exp (C * B) + C * M :=
    le_add_of_nonneg_right (mul_nonneg hC0 hM)
  have h2 : C * M ≤ C * Real.exp (C * B) + C * M :=
    le_add_of_nonneg_left (mul_nonneg hC0 (Real.exp_pos _).le)
  have h3 : Real.exp ((C * M) * S) ≤ Real.exp ((C * Real.exp (C * B) + C * M) * S) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h2 hS)
  calc
    |f (affine A b y)|
        ≤ C * Real.exp (C * ∑ α : ι, |affine A b y α|) := hC (affine A b y)
    _ ≤ C * Real.exp (C * (B + M * S)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left haff hC0)) hC0
    _ = (C * Real.exp (C * B)) * Real.exp ((C * M) * S) := by
      rw [show C * (B + M * S) = C * B + (C * M) * S by ring, Real.exp_add]
      ring
    _ ≤ (C * Real.exp (C * B) + C * M) * Real.exp ((C * Real.exp (C * B) + C * M) * S) :=
      mul_le_mul h1 h3 (Real.exp_pos _).le
        (add_nonneg (mul_nonneg hC0 (Real.exp_pos _).le) (mul_nonneg hC0 hM))

theorem Mild.contDiff (hf : Mild W f) (n : ℕ) : ContDiff ℝ n f := by
  cases n with
  | zero => exact hf.1.of_le (by simp)
  | succ n =>
    refine (contDiff_succ_iff_fderiv (n := n)).mpr
      ⟨hf.1.differentiable (by simp), fun h => absurd h (by simp), ?_⟩
    have hfd : fderiv ℝ f = fun y => ∑ α : ι, pd α f y • coordCLM α :=
      funext (fderiv_eq_sum_pd f)
    rw [hfd]
    have hsum : ∀ s : Finset ι,
        ContDiff ℝ n (fun y => ∑ α ∈ s, pd α f y • coordCLM α) := by
      intro s
      induction s using Finset.induction with
      | empty =>
        simp only [Finset.sum_empty]
        exact contDiff_const
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        have hc : ContDiff ℝ n (fun _ : ι → ℝ => coordCLM a) := contDiff_const
        exact (((hf.2 a).contDiff n).smul hc).add ih
    exact hsum Finset.univ

theorem mild_coord (α : ι) : Mild W (fun y => y α) := by
  refine ⟨(coordCLM α).contDiff, fun β => ?_⟩
  have h : pd β (fun y : ι → ℝ => y α) = fun _ => if β = α then 1 else 0 :=
    funext (pd_coord β α)
  rw [h]
  exact reg_const _

theorem mild_const (c : ℝ) : Mild W (fun _ : ι → ℝ => c) :=
  ⟨contDiff_const, (reg_const c).pd⟩

theorem Mild.add (hf : Mild W f) (hg : Mild W g) : Mild W (fun y => f y + g y) := by
  refine ⟨hf.1.add hg.1, fun α => ?_⟩
  have h : pd α (fun y => f y + g y) = fun y => pd α f y + pd α g y :=
    funext (pd_add hf.1 hg.1 α)
  rw [h]
  exact (hf.2 α).add (hg.2 α)

theorem Mild.const_mul (hf : Mild W f) (c : ℝ) : Mild W (fun y => c * f y) := by
  refine ⟨contDiff_const.mul hf.1, fun α => ?_⟩
  have h : pd α (fun y => c * f y) = fun y => c * pd α f y := by
    funext y
    rw [pd_mul contDiff_const hf.1 α y, pd_const, zero_mul, zero_add]
  rw [h]
  exact (hf.2 α).const_mul c

theorem Mild.sum {σ : Type} (s : Finset σ) {F : σ → (ι → ℝ) → ℝ} (h : ∀ i ∈ s, Mild W (F i)) :
    Mild W (fun y => ∑ i ∈ s, F i y) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact mild_const 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Reg.mild (hf : Reg W f) : Mild W f :=
  ⟨(hf 1).1, hf.pd⟩

/-- Bounded first derivatives give linear growth, so the function is tame. -/
theorem Mild.tame (hf : Mild ∅ f) : Tame f := by
  obtain ⟨M, hM, hlin⟩ := mild_empty_linear_bound hf
  have hgrow : Grow Finset.univ f := by
    refine ⟨|f 0| + M + 1, fun y => ?_⟩
    set S := ∑ α : ι, |y α|
    have hS : 0 ≤ S := Finset.sum_nonneg fun α _ => abs_nonneg _
    set K := |f 0| + M + 1
    have hK1 : 1 ≤ K := by linarith [abs_nonneg (f 0)]
    have hK0 : 0 ≤ K := by linarith
    have hexp : 1 + S ≤ Real.exp (K * S) := by
      have h1 : K * S + 1 ≤ Real.exp (K * S) := Real.add_one_le_exp (K * S)
      nlinarith
    have hKS : |f 0| + M * S ≤ K * (1 + S) := by
      have hf0 : |f 0| ≤ K := by linarith
      have hMK : M ≤ K := by linarith [abs_nonneg (f 0)]
      nlinarith
    exact (hlin y).trans (hKS.trans (mul_le_mul_of_nonneg_left hexp hK0))
  exact reg_of_mild_grow ⟨hf.1, fun α => (hf.2 α).mono (Finset.empty_subset _)⟩ hgrow

theorem Mild.exp_tame (hf : Mild ∅ f) : Tame (fun y => Real.exp (f y)) := by
  obtain ⟨M, hM, hlin⟩ := mild_empty_linear_bound hf
  have hexp_grow : Grow Finset.univ (fun y => Real.exp (f y)) := by
    refine ⟨Real.exp |f 0| + M, fun y => ?_⟩
    set S := ∑ α : ι, |y α|
    have hS : 0 ≤ S := Finset.sum_nonneg fun α _ => abs_nonneg _
    have hfy : f y ≤ |f 0| + M * S := (le_abs_self (f y)).trans (hlin y)
    have h1 : Real.exp |f 0| ≤ Real.exp |f 0| + M := le_add_of_nonneg_right hM
    have h2 : M ≤ Real.exp |f 0| + M := le_add_of_nonneg_left (Real.exp_pos _).le
    have h3 : Real.exp (M * S) ≤ Real.exp ((Real.exp |f 0| + M) * S) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h2 hS)
    calc
      |Real.exp (f y)| = Real.exp (f y) := abs_of_pos (Real.exp_pos _)
      _ ≤ Real.exp (|f 0| + M * S) := Real.exp_le_exp.mpr hfy
      _ = Real.exp |f 0| * Real.exp (M * S) := Real.exp_add _ _
      _ ≤ (Real.exp |f 0| + M) * Real.exp ((Real.exp |f 0| + M) * S) :=
        mul_le_mul h1 h3 (Real.exp_pos _).le (add_nonneg (Real.exp_pos _).le hM)
  have hmain : ∀ n : ℕ, ∀ h : (ι → ℝ) → ℝ, Tame h →
      RegN Finset.univ n (fun y => h y * Real.exp (f y)) := by
    intro n
    induction n with
    | zero =>
      intro h hh
      exact ⟨(hh 0).1.mul (Real.continuous_exp.comp hf.1.continuous), grow_mul hh.grow hexp_grow⟩
    | succ n ih =>
      intro h hh
      have hexp1 : ContDiff ℝ 1 (fun y => Real.exp (f y)) := Real.contDiff_exp.comp hf.1
      refine ⟨(hh 1).1.mul hexp1, grow_mul hh.grow hexp_grow, fun α => ?_⟩
      have hpd : pd α (fun y => h y * Real.exp (f y)) =
          fun y => (pd α h y + h y * pd α f y) * Real.exp (f y) := by
        funext y
        rw [pd_mul (hh 1).1 hexp1 α y, pd_exp hf.1 α y]
        ring
      rw [hpd]
      exact ih _ ((hh.pd α).add (hh.mul ((hf.2 α).mono (Finset.empty_subset _))))
  intro n
  have h1 := hmain n (fun _ => 1) (reg_const 1)
  simpa only [one_mul] using h1

/-- Chain rule: a function with bounded derivatives after mild functions. -/
theorem Mild.comp {W' : Finset κ} (hf : Mild ∅ f) {l : ι → (κ → ℝ) → ℝ}
    (hl : ∀ α, Mild W' (l α)) : Mild W' (fun y => f fun α => l α y) := by
  refine ⟨hf.1.comp (contDiff_pi.mpr fun α => (hl α).1), fun β => ?_⟩
  have hpd : pd β (fun y => f (fun α => l α y)) =
      fun y => ∑ α : ι, pd α f (fun γ => l γ y) * pd β (l α) y :=
    funext (pd_comp hf.1 (fun α => (hl α).1) β)
  rw [hpd]
  exact Reg.sum Finset.univ fun α _ =>
    Reg.mul (fun n => regN_comp_bounded hl n (pd α f) (hf.2 α)) ((hl α).2 β)

theorem Reg.comp_bounded {W' : Finset κ} (hf : Reg ∅ f) {l : ι → (κ → ℝ) → ℝ}
    (hl : ∀ α, Mild W' (l α)) : Reg W' (fun y => f fun α => l α y) :=
  fun n => regN_comp_bounded hl n f hf

theorem Tame.comp_affine (hf : Tame f) (A : κ → ι → ℝ) (b : ι → ℝ) :
    Tame (fun y => f (affine A b y)) := by
  have hmain : ∀ n : ℕ, ∀ f : (ι → ℝ) → ℝ, Tame f →
      RegN Finset.univ n (fun y => f (affine A b y)) := by
    intro n
    induction n with
    | zero =>
      intro f hf
      exact ⟨(hf 0).1.comp (contDiff_affine A b).continuous, grow_comp_affine hf.grow A b⟩
    | succ n ih =>
      intro f hf
      refine ⟨(hf 1).1.comp (contDiff_affine A b), grow_comp_affine hf.grow A b, fun β => ?_⟩
      have hpd : pd β (fun y => f (affine A b y)) =
          fun y => (fun x => ∑ α : ι, A β α * pd α f x) (affine A b y) :=
        funext (pd_comp_affine (hf 1).1 A b β)
      rw [hpd]
      exact ih _ (Reg.sum Finset.univ fun α _ => (hf.pd α).const_mul (A β α))
  exact fun n => hmain n f hf

end SpinGlass
