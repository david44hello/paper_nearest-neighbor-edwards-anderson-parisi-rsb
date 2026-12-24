-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.VarWeighted
public import SpinGlass.Proofs.ChainScore

/-! A family of tilted laws in the coordinates `y` and in the position `z`. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass.Flow
variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] (Y : Flow ι σ)

private lemma pd_const {κ : Type} [Fintype κ] [DecidableEq κ] (c : ℝ) (α : κ) (y : κ → ℝ) :
    pd α (fun _ : κ → ℝ => c) y = 0 := by
  simp [pd, (hasFDerivAt_const c y).fderiv]

private lemma pd_const_mul {κ : Type} [Fintype κ] [DecidableEq κ]
    {f : (κ → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (c : ℝ) (α : κ) (y : κ → ℝ) :
    pd α (fun y => c * f y) y = c * pd α f y := by
  rw [pd_mul contDiff_const hf, pd_const]
  ring

private lemma pd_neg_of_contDiff {κ : Type} [Fintype κ] [DecidableEq κ]
    {f : (κ → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (α : κ) (y : κ → ℝ) :
    pd α (fun y => -f y) y = -pd α f y := by
  have h : (fun y => -f y) = fun y => (-1 : ℝ) * f y := by ext y; ring
  rw [h, pd_const_mul hf]
  ring

private lemma pd_sub {κ : Type} [Fintype κ] [DecidableEq κ]
    {f g : (κ → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (α : κ) (y : κ → ℝ) :
    pd α (fun y => f y - g y) y = pd α f y - pd α g y := by
  have h : (fun y => f y - g y) = fun y => f y + (-1 : ℝ) * g y := by ext y; ring
  rw [h, pd_add hf (contDiff_const.mul hg), pd_const_mul hg]
  ring

private lemma contDiff_finset_sum {κ τ : Type} [Fintype κ] [DecidableEq κ] [DecidableEq τ]
    (s : Finset τ) {F : τ → (κ → ℝ) → ℝ}
    (hF : ∀ k ∈ s, ContDiff ℝ 1 (F k)) :
    ContDiff ℝ 1 (fun y => ∑ k ∈ s, F k y) := by
  induction s using Finset.induction_on with
  | empty =>
    have heq : (fun y : κ → ℝ => ∑ k ∈ (∅ : Finset τ), F k y) = fun _ => 0 := by ext y; simp
    rw [heq]
    exact contDiff_const
  | @insert a s ha ih =>
    have heq : (fun y => ∑ k ∈ insert a s, F k y) = fun y => F a y + ∑ k ∈ s, F k y := by
      ext y; exact Finset.sum_insert ha
    rw [heq]
    exact (hF a (Finset.mem_insert_self a s)).add (ih fun k hk => hF k (Finset.mem_insert_of_mem hk))

private lemma pd_sum {κ τ : Type} [Fintype κ] [DecidableEq κ] [DecidableEq τ]
    (s : Finset τ) {F : τ → (κ → ℝ) → ℝ}
    (hF : ∀ k ∈ s, ContDiff ℝ 1 (F k)) (α : κ) (y : κ → ℝ) :
    pd α (fun y => ∑ k ∈ s, F k y) y = ∑ k ∈ s, pd α (F k) y := by
  induction s using Finset.induction_on with
  | empty =>
    have heq : (fun y : κ → ℝ => ∑ k ∈ (∅ : Finset τ), F k y) = fun _ => 0 := by ext y; simp
    rw [heq, pd_const]
    simp
  | @insert a s ha ih =>
    have hFa : ContDiff ℝ 1 (F a) := hF a (Finset.mem_insert_self a s)
    have hFs : ∀ k ∈ s, ContDiff ℝ 1 (F k) := fun k hk => hF k (Finset.mem_insert_of_mem hk)
    have hsum_cd : ContDiff ℝ 1 (fun y => ∑ k ∈ s, F k y) := contDiff_finset_sum s hFs
    have heq : (fun y => ∑ k ∈ insert a s, F k y) = fun y => F a y + ∑ k ∈ s, F k y := by
      ext y; exact Finset.sum_insert ha
    rw [heq, pd_add hFa hsum_cd, ih hFs, Finset.sum_insert ha]

private lemma mild_sub {κ : Type} [Fintype κ] [DecidableEq κ] {W : Finset κ}
    {f g : (κ → ℝ) → ℝ} (hf : Mild W f) (hg : Mild W g) :
    Mild W (fun y => f y - g y) := by
  have h : (fun y => f y - g y) = fun y => f y + (-1 : ℝ) * g y := by ext y; ring
  rw [h]
  exact hf.add (hg.const_mul (-1))

private lemma pd_comp_coord {κ : Type} [Fintype κ] [DecidableEq κ]
    {f : ℝ → ℝ} {f' : ℝ} (β α : κ) (x : κ → ℝ)
    (hf : HasDerivAt f f' (x β)) :
    pd α (fun y : κ → ℝ => f (y β)) x = if α = β then f' else 0 := by
  have hproj : HasFDerivAt (fun y : κ → ℝ => y β)
      (ContinuousLinearMap.proj β : (κ → ℝ) →L[ℝ] ℝ) x :=
    (ContinuousLinearMap.proj β : (κ → ℝ) →L[ℝ] ℝ).hasFDerivAt
  have hcomp := hf.hasFDerivAt.comp x hproj
  have hfd : fderiv ℝ (fun y : κ → ℝ => f (y β)) x = _ := hcomp.fderiv
  unfold pd
  rw [hfd]
  by_cases hαβ : α = β
  · subst hαβ
    simp [Pi.single_eq_same]
  · simp [Pi.single_eq_of_ne (Ne.symm hαβ), hαβ]

private lemma regN_neg {κ : Type} [Fintype κ] [DecidableEq κ] {W : Finset κ} :
    ∀ {n : ℕ} {f : (κ → ℝ) → ℝ}, RegN W n f → RegN W n (fun y => -f y)
  | 0, _, ⟨hc, ⟨C, hC⟩⟩ => ⟨hc.neg, ⟨C, fun y => by simpa [abs_neg] using hC y⟩⟩
  | _ + 1, f, ⟨hcd, ⟨C, hC⟩, hpd⟩ => by
    refine ⟨hcd.neg, ⟨C, fun y => by simpa [abs_neg] using hC y⟩, fun α => ?_⟩
    have h : pd α (fun y => -f y) = fun y => -pd α f y := funext (pd_neg_of_contDiff hcd α)
    rw [h]
    exact regN_neg (hpd α)

private lemma regN_sin_cos {κ : Type} [Fintype κ] [DecidableEq κ] (β : κ) :
    ∀ n : ℕ, RegN (∅ : Finset κ) n (fun x => Real.sin (x β)) ∧
      RegN (∅ : Finset κ) n (fun x => Real.cos (x β))
  | 0 =>
    ⟨⟨Real.continuous_sin.comp (continuous_apply β),
      ⟨1, fun x => by simp [Real.abs_sin_le_one]⟩⟩,
     ⟨Real.continuous_cos.comp (continuous_apply β),
      ⟨1, fun x => by simp [Real.abs_cos_le_one]⟩⟩⟩
  | n + 1 => by
    have ih := regN_sin_cos β n
    have hsin_cd : ContDiff ℝ 1 (fun x : κ → ℝ => Real.sin (x β)) :=
      Real.contDiff_sin.comp (ContinuousLinearMap.proj β : (κ → ℝ) →L[ℝ] ℝ).contDiff
    have hcos_cd : ContDiff ℝ 1 (fun x : κ → ℝ => Real.cos (x β)) :=
      Real.contDiff_cos.comp (ContinuousLinearMap.proj β : (κ → ℝ) →L[ℝ] ℝ).contDiff
    refine ⟨⟨hsin_cd, ⟨1, fun x => by simp [Real.abs_sin_le_one]⟩, fun α => ?_⟩,
            ⟨hcos_cd, ⟨1, fun x => by simp [Real.abs_cos_le_one]⟩, fun α => ?_⟩⟩
    · by_cases h : α = β
      · have hpd : pd α (fun x : κ → ℝ => Real.sin (x β)) = fun x => Real.cos (x β) := by
          ext x; rw [pd_comp_coord β α x (Real.hasDerivAt_sin (x β)), if_pos h]
        rw [hpd]; exact ih.2
      · have hpd : pd α (fun x : κ → ℝ => Real.sin (x β)) = fun _ => 0 := by
          ext x; rw [pd_comp_coord β α x (Real.hasDerivAt_sin (x β)), if_neg h]
        rw [hpd]; exact reg_const 0 n
    · by_cases h : α = β
      · have hpd : pd α (fun x : κ → ℝ => Real.cos (x β)) = fun x => -Real.sin (x β) := by
          ext x; rw [pd_comp_coord β α x (Real.hasDerivAt_cos (x β)), if_pos h]
        rw [hpd]; exact regN_neg ih.1
      · have hpd : pd α (fun x : κ → ℝ => Real.cos (x β)) = fun _ => 0 := by
          ext x; rw [pd_comp_coord β α x (Real.hasDerivAt_cos (x β)), if_neg h]
        rw [hpd]; exact reg_const 0 n

private lemma pd_contDiff_one {κ : Type} [Fintype κ] [DecidableEq κ]
    {u : (κ → ℝ) → ℝ} (hu : ContDiff ℝ 2 u) (γ : κ) :
    ContDiff ℝ 1 (pd γ u) :=
  have hf : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by simp [one_add_one_eq_two])
  hf.clm_apply contDiff_const

private lemma sum_comm_2_2 {α₁ α₂ β₁ β₂ : Type} [Fintype α₁] [Fintype α₂]
    [Fintype β₁] [Fintype β₂] (f : α₁ → α₂ → β₁ → β₂ → ℝ) :
    (∑ a₁, ∑ a₂, ∑ b₁, ∑ b₂, f a₁ a₂ b₁ b₂) = ∑ b₁, ∑ b₂, ∑ a₁, ∑ a₂, f a₁ a₂ b₁ b₂ := by
  calc (∑ a₁, ∑ a₂, ∑ b₁, ∑ b₂, f a₁ a₂ b₁ b₂)
      = ∑ a₁, ∑ b₁, ∑ a₂, ∑ b₂, f a₁ a₂ b₁ b₂ :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b₁, ∑ a₁, ∑ a₂, ∑ b₂, f a₁ a₂ b₁ b₂ := Finset.sum_comm
    _ = ∑ b₁, ∑ a₁, ∑ b₂, ∑ a₂, f a₁ a₂ b₁ b₂ :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b₁, ∑ b₂, ∑ a₁, ∑ a₂, f a₁ a₂ b₁ b₂ :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma D_eq (θ : ℝ) (α α' : ι) :
    Y.D α α' = ∑ β, ∑ β', Y.M θ β α * (Y.dir θ).A β β' * Y.M θ β' α' :=
  (Y.dir_eq θ α α').symm

private lemma pd_comp_at' {u : (Option ι → ℝ) → ℝ} (hu : ContDiff ℝ 1 u)
    (θ : ℝ) (β : ι) (y : ι → ℝ) :
    pd β (fun y => u (Y.at' θ y)) y = ∑ α, Y.M θ β α * pd (some α) u (Y.at' θ y) := by
  let A : ι → Option ι → ℝ := fun γ o => o.elim 0 (Y.M θ γ)
  let b : Option ι → ℝ := fun o => o.elim θ (fun _ => 0)
  have hat : ∀ y, Y.at' θ y = affine A b y := fun y => by
    ext o
    cases o <;> simp [A, b, Rot.at', pt, affine]
  have heq : (fun y => u (Y.at' θ y)) = fun y => u (affine A b y) := by
    ext y; rw [hat]
  rw [heq, pd_comp_affine hu A b β y, Fintype.sum_option, ← hat y]
  simp [A]

private lemma contDiff_at' (θ : ℝ) : ContDiff ℝ 1 (Y.at' θ) := by
  rw [contDiff_pi]
  rintro (_ | α)
  · exact contDiff_const
  · have heq : (fun y : ι → ℝ => Y.at' θ y (some α)) =
        fun y => ∑ β : ι, Y.M θ β α * y β := by
      ext y; simp [Rot.at', pt, affine]
    rw [heq]
    exact contDiff_finset_sum Finset.univ fun β _ =>
      contDiff_const.mul (ContinuousLinearMap.proj β : (ι → ℝ) →L[ℝ] ℝ).contDiff

private lemma pd_pd_comp_at' {u : (Option ι → ℝ) → ℝ} (hu : ContDiff ℝ 2 u)
    (θ : ℝ) (α β : ι) (y : ι → ℝ) :
    pd α (pd β (fun y => u (Y.at' θ y))) y =
      ∑ γ, ∑ γ', Y.M θ β γ * Y.M θ α γ' * pd (some γ') (pd (some γ) u) (Y.at' θ y) := by
  have h1 : pd β (fun y => u (Y.at' θ y)) =
      fun y => ∑ γ, Y.M θ β γ * pd (some γ) u (Y.at' θ y) :=
    funext (Y.pd_comp_at' (hu.of_le one_le_two) θ β)
  have hcd : ∀ γ : ι, ContDiff ℝ 1 (fun y => pd (some γ) u (Y.at' θ y)) :=
    fun γ => (pd_contDiff_one hu (some γ)).comp (Y.contDiff_at' θ)
  rw [h1, pd_sum Finset.univ (fun γ _ => contDiff_const.mul (hcd γ))]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [pd_const_mul (hcd γ), Y.pd_comp_at' (pd_contDiff_one hu (some γ)) θ α y, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ' _ => by ring

private lemma differentiableAt_φ (θ : ℝ) : DifferentiableAt ℝ Y.φ θ := by
  let v : Option ι → ℝ := Pi.single (none : Option ι) (1 : ℝ)
  have hline : DifferentiableAt ℝ (fun t : ℝ => t • v) θ :=
    differentiableAt_id.smul_const v
  have hdiff : DifferentiableAt ℝ (fun x : Option ι → ℝ => Y.φ (x none)) (θ • v) :=
    (Y.φ_mild.1.differentiable (by simp)) _
  have hcomp := hdiff.comp θ hline
  have heq : ((fun x : Option ι → ℝ => Y.φ (x none)) ∘ fun t : ℝ => t • v) = Y.φ := by
    ext t; simp [v]
  rwa [heq] at hcomp

private lemma pd_J (s : σ) (o : Option ι) (x : Option ι → ℝ) :
    pd o (Y.J s) x =
      (if o = none then 2 * Rot.om x * Y.η s - deriv Y.φ (x none) else 0) +
      (∑ α, Y.slope s α * (if o = some α then 1 else 0)) -
      ∑ i ∈ Finset.range Y.L, Y.c i * pd o (Y.G i) x := by
  unfold Flow.J
  have hsin_cd : ContDiff ℝ 1 (fun x : Option ι → ℝ => Real.sin (x none)) :=
    Real.contDiff_sin.comp (ContinuousLinearMap.proj none : (Option ι → ℝ) →L[ℝ] ℝ).contDiff
  have hsin2_cd : ContDiff ℝ 1 (fun x : Option ι → ℝ => Real.sin (x none) ^ 2 * Y.η s) := by
    have heq : (fun x : Option ι → ℝ => Real.sin (x none) ^ 2 * Y.η s) =
        fun x => (Real.sin (x none) * Real.sin (x none)) * Y.η s := by
      ext x; ring
    rw [heq]
    exact (hsin_cd.mul hsin_cd).mul contDiff_const
  have hslope_cd : ContDiff ℝ 1 (fun x : Option ι → ℝ => ∑ α, Y.slope s α * x (some α)) :=
    contDiff_finset_sum Finset.univ fun α _ =>
      contDiff_const.mul (ContinuousLinearMap.proj (some α) : (Option ι → ℝ) →L[ℝ] ℝ).contDiff
  have hG_cd : ContDiff ℝ 1 (fun x : Option ι → ℝ => ∑ i ∈ Finset.range Y.L, Y.c i * Y.G i x) :=
    contDiff_finset_sum (Finset.range Y.L) fun i hi =>
      contDiff_const.mul (Y.G_mild i (Finset.mem_range.mp hi)).1
  have h1_cd : ContDiff ℝ 1 (fun x : Option ι → ℝ => Y.h s + Real.sin (x none) ^ 2 * Y.η s) :=
    contDiff_const.add hsin2_cd
  have h2_cd : ContDiff ℝ 1 (fun x : Option ι → ℝ =>
      Y.h s + Real.sin (x none) ^ 2 * Y.η s - Y.φ (x none)) :=
    h1_cd.sub Y.φ_mild.1
  have h3_cd : ContDiff ℝ 1 (fun x : Option ι → ℝ =>
      Y.h s + Real.sin (x none) ^ 2 * Y.η s - Y.φ (x none) + ∑ α, Y.slope s α * x (some α)) :=
    h2_cd.add hslope_cd
  rw [pd_sub h3_cd hG_cd, pd_add h2_cd hslope_cd, pd_sub h1_cd Y.φ_mild.1,
    pd_add contDiff_const hsin2_cd, pd_const]
  have hpd_sin2 : pd o (fun x : Option ι → ℝ => Real.sin (x none) ^ 2 * Y.η s) x =
      if o = none then 2 * Rot.om x * Y.η s else 0 := by
    have hderiv : HasDerivAt (fun t : ℝ => Real.sin t ^ 2 * Y.η s)
        (2 * (Real.sin (x none) * Real.cos (x none)) * Y.η s) (x none) := by
      have heq : (fun t : ℝ => Real.sin t ^ 2 * Y.η s) =
          fun t => (Real.sin t * Real.sin t) * Y.η s := by
        ext t; ring
      rw [heq]
      have hd := ((Real.hasDerivAt_sin (x none)).mul (Real.hasDerivAt_sin (x none))).mul_const (Y.η s)
      have hval : (Real.cos (x none) * Real.sin (x none) + Real.sin (x none) * Real.cos (x none)) * Y.η s =
          2 * (Real.sin (x none) * Real.cos (x none)) * Y.η s := by ring
      rwa [hval] at hd
    simpa [Rot.om] using pd_comp_coord none o x hderiv
  have hpd_φ : pd o (fun x : Option ι → ℝ => Y.φ (x none)) x =
      if o = none then deriv Y.φ (x none) else 0 :=
    pd_comp_coord none o x (Y.differentiableAt_φ (x none)).hasDerivAt
  have hpd_slope : pd o (fun x : Option ι → ℝ => ∑ α, Y.slope s α * x (some α)) x =
      ∑ α, Y.slope s α * (if o = some α then 1 else 0) := by
    have hcoord_cd : ∀ α : ι, ContDiff ℝ 1 (fun x : Option ι → ℝ => x (some α)) :=
      fun α => (ContinuousLinearMap.proj (some α) : (Option ι → ℝ) →L[ℝ] ℝ).contDiff
    rw [pd_sum Finset.univ (fun α _ => contDiff_const.mul (hcoord_cd α))]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [pd_const_mul (hcoord_cd α), pd_coord]
  have hpd_G : pd o (fun x : Option ι → ℝ => ∑ i ∈ Finset.range Y.L, Y.c i * Y.G i x) x =
      ∑ i ∈ Finset.range Y.L, Y.c i * pd o (Y.G i) x := by
    rw [pd_sum (Finset.range Y.L) (fun i hi =>
      contDiff_const.mul (Y.G_mild i (Finset.mem_range.mp hi)).1)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [pd_const_mul (Y.G_mild i (Finset.mem_range.mp hi)).1]
  rw [hpd_sin2, hpd_φ, hpd_slope, hpd_G]
  split_ifs <;> ring

theorem J_at (θ : ℝ) (s : σ) (y : ι → ℝ) : (Y.X θ).J s y = Y.J s (Y.at' θ y) := by
  rw [(Y.X θ).J_eq, Y.base_eq, Y.L_eq, Y.a_eq]
  have hslope :
      ∑ β, (Y.X θ).slope s β * y β = ∑ α, Y.slope s α * Y.at' θ y (some α) := by
    calc ∑ β, (Y.X θ).slope s β * y β
        = ∑ β, (∑ α, Y.M θ β α * Y.slope s α) * y β := by
          simp_rw [Y.slope_eq]
      _ = ∑ β, ∑ α, Y.slope s α * (Y.M θ β α * y β) := by
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun α _ => by ring
      _ = ∑ α, ∑ β, Y.slope s α * (Y.M θ β α * y β) := Finset.sum_comm
      _ = ∑ α, Y.slope s α * Y.at' θ y (some α) := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [← Finset.mul_sum]
          simp [Rot.at', pt, affine]
  have hg :
      ∑ i ∈ Finset.range Y.L, ((Y.a i)⁻¹ - (Y.a (i + 1))⁻¹) * (Y.X θ).g i y =
        ∑ i ∈ Finset.range Y.L, Y.c i * Y.G i (Y.at' θ y) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Y.g_eq θ i (Finset.mem_range.mp hi) y]
    rfl
  rw [hslope, hg]
  have hnone : Y.at' θ y none = θ := rfl
  dsimp only [Flow.J]
  rw [hnone]

theorem J_mild (s : σ) : Mild ∅ (Y.J s) := by
  unfold Flow.J
  have hsin : Reg (∅ : Finset (Option ι)) (fun x => Real.sin (x none)) :=
    fun n => (regN_sin_cos none n).1
  have hsin2 : Mild (∅ : Finset (Option ι)) (fun x => Real.sin (x none) ^ 2 * Y.η s) := by
    have heq : (fun x : Option ι → ℝ => Real.sin (x none) ^ 2 * Y.η s) =
        fun x => Y.η s * (Real.sin (x none) * Real.sin (x none)) := by
      ext x; ring
    rw [heq]
    exact ((hsin.mul hsin).const_mul (Y.η s)).mild
  have hslope : Mild (∅ : Finset (Option ι)) (fun x => ∑ α, Y.slope s α * x (some α)) :=
    Mild.sum Finset.univ fun α _ => (mild_coord (some α)).const_mul (Y.slope s α)
  have hG : Mild (∅ : Finset (Option ι)) (fun x => ∑ i ∈ Finset.range Y.L, Y.c i * Y.G i x) :=
    Mild.sum (Finset.range Y.L) fun i hi => (Y.G_mild i (Finset.mem_range.mp hi)).const_mul (Y.c i)
  exact mild_sub ((mild_sub ((mild_const (Y.h s)).add hsin2) Y.φ_mild).add hslope) hG

theorem dot_at {u v : (Option ι → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (θ : ℝ) (y : ι → ℝ) : Y.dot u v (Y.at' θ y) = ∑ β, ∑ β', (Y.dir θ).A β β' *
      pd β (fun y => u (Y.at' θ y)) y * pd β' (fun y => v (Y.at' θ y)) y := by
  calc Y.dot u v (Y.at' θ y)
      = ∑ α, ∑ α', (∑ β, ∑ β', Y.M θ β α * (Y.dir θ).A β β' * Y.M θ β' α') *
          pd (some α) u (Y.at' θ y) * pd (some α') v (Y.at' θ y) := by
        unfold Rot.dot
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun α' _ => ?_
        rw [Y.D_eq θ α α']
    _ = ∑ α, ∑ α', ∑ β, ∑ β',
          (Y.dir θ).A β β' * (Y.M θ β α * pd (some α) u (Y.at' θ y)) *
            (Y.M θ β' α' * pd (some α') v (Y.at' θ y)) := by
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun α' _ => ?_
        simp_rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun β' _ => by ring
    _ = ∑ β, ∑ β', ∑ α, ∑ α',
          (Y.dir θ).A β β' * (Y.M θ β α * pd (some α) u (Y.at' θ y)) *
            (Y.M θ β' α' * pd (some α') v (Y.at' θ y)) :=
        sum_comm_2_2 _
    _ = ∑ β, ∑ β', (Y.dir θ).A β β' *
          pd β (fun y => u (Y.at' θ y)) y * pd β' (fun y => v (Y.at' θ y)) y := by
        refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun β' _ => ?_
        rw [Y.pd_comp_at' hu θ β y, Y.pd_comp_at' hv θ β' y]
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul, ← Finset.mul_sum]

theorem tr2_at {u : (Option ι → ℝ) → ℝ} (hu : ContDiff ℝ 2 u) (θ : ℝ) (y : ι → ℝ) :
    Y.tr2 u (Y.at' θ y) =
      (Y.dir θ).trSq (fun α β => pd α (pd β (fun y => u (Y.at' θ y))) y) := by
  let A := (Y.dir θ).A
  let M := Y.M θ
  let h : ι → ι → ℝ := fun β α' => pd (some β) (pd (some α') u) (Y.at' θ y)
  let H : ι → ι → ℝ := fun b a' => pd b (pd a' (fun y => u (Y.at' θ y))) y
  let Q : ι → ι → ℝ := fun a α' => ∑ b, A a b * ∑ β, M b β * h β α'
  let T : ι → ι → ℝ := fun α α' => ∑ β, Y.D α β * h β α'
  let S : ι → ι → ℝ := fun a a' => ∑ b, A a b * H b a'
  have htr2 : Y.tr2 u (Y.at' θ y) = ∑ α, ∑ α', T α α' * T α' α := by
    unfold Rot.tr2
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α' _ => ?_
    simp only [T]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β' _ => by ring
  have htrSq : (Y.dir θ).trSq H = ∑ a, ∑ a', S a a' * S a' a := by
    unfold Chain.Direction.trSq
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ => ?_
    simp only [S]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ => by ring
  have hT : ∀ α α', T α α' = ∑ a, M a α * Q a α' := fun α α' => by
    calc T α α'
        = ∑ β, (∑ a, ∑ b, M a α * A a b * M b β) * h β α' := by
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [Y.D_eq θ α β]
      _ = ∑ β, ∑ a, ∑ b, M a α * (A a b * (M b β * h β α')) := by
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ a, ∑ β, ∑ b, M a α * (A a b * (M b β * h β α')) := Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ β, M a α * (A a b * (M b β * h β α')) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a, M a α * Q a α' := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [Q]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
  have hS : ∀ a a', S a a' = ∑ α', M a' α' * Q a α' := fun a a' => by
    calc S a a'
        = ∑ b, A a b * ∑ α', ∑ β, M a' α' * M b β * h β α' := by
          refine Finset.sum_congr rfl fun b _ => ?_
          dsimp only [H]
          rw [Y.pd_pd_comp_at' hu θ b a' y]
      _ = ∑ b, ∑ α', ∑ β, M a' α' * (A a b * (M b β * h β α')) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ => by ring
      _ = ∑ α', ∑ b, ∑ β, M a' α' * (A a b * (M b β * h β α')) := Finset.sum_comm
      _ = ∑ α', M a' α' * Q a α' := by
          refine Finset.sum_congr rfl fun α' _ => ?_
          simp only [Q]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
  rw [htr2, htrSq]
  calc (∑ α, ∑ α', T α α' * T α' α)
      = ∑ α, ∑ α', ∑ a, ∑ a', (M a' α' * Q a α') * (M a α * Q a' α) := by
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun α' _ => ?_
        rw [hT α α', hT α' α, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a' _ => by ring
    _ = ∑ a, ∑ a', ∑ α, ∑ α', (M a' α' * Q a α') * (M a α * Q a' α) :=
        sum_comm_2_2 _
    _ = ∑ a, ∑ a', S a a' * S a' a := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
        rw [hS a a', hS a' a, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α' _ => ?_
        rw [← Finset.mul_sum]

theorem U_at (θ : ℝ) (s : σ) (y : ι → ℝ) : (Y.dir θ).U s y =
    (Y.dot (Y.J s) (Y.J s) (Y.at' θ y) +
      ∑ i ∈ Finset.range Y.L, Y.c i * Y.dot (Y.G i) (Y.G i) (Y.at' θ y)) / 2 := by
  unfold Chain.Direction.U Chain.p
  have hJ : (Y.X θ).J s = fun y => Y.J s (Y.at' θ y) := funext (Y.J_at θ s)
  have h1 :
      ∑ α, ∑ β, (Y.dir θ).A α β * pd α ((Y.X θ).J s) y * pd β ((Y.X θ).J s) y =
        Y.dot (Y.J s) (Y.J s) (Y.at' θ y) := by
    rw [hJ, Y.dot_at (Y.J_mild s).1 (Y.J_mild s).1 θ y]
  have h2 :
      ∑ i ∈ Finset.range (Y.X θ).L, (Y.X θ).c i *
        ∑ α, ∑ β, (Y.dir θ).A α β * pd α ((Y.X θ).g i) y * pd β ((Y.X θ).g i) y =
        ∑ i ∈ Finset.range Y.L, Y.c i * Y.dot (Y.G i) (Y.G i) (Y.at' θ y) := by
    rw [Y.L_eq]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < Y.L := Finset.mem_range.mp hi
    have hc : (Y.X θ).c i = Y.c i := by simp [Chain.c, Flow.c, Y.a_eq]
    have hg : (Y.X θ).g i = fun y => Y.G i (Y.at' θ y) := funext (Y.g_eq θ i hi')
    rw [hc, hg, Y.dot_at (Y.G_mild i hi').1 (Y.G_mild i hi').1 θ y]
  rw [h1, h2]

theorem rate_sum (s : σ) (x : Option ι → ℝ) :
    Y.rate (Y.J s) x + ∑ i ∈ Finset.range Y.L, Y.c i * Y.rate (Y.G i) x =
      2 * Rot.om x * (Y.η s + (Y.dot (Y.J s) (Y.J s) x +
        ∑ i ∈ Finset.range Y.L, Y.c i * Y.dot (Y.G i) (Y.G i) x) / 2) - deriv Y.φ (x none) := by
  have hpd_none : pd none (Y.J s) x = 2 * Rot.om x * Y.η s - deriv Y.φ (x none) -
      ∑ i ∈ Finset.range Y.L, Y.c i * pd none (Y.G i) x := by
    rw [Y.pd_J s none x]
    simp
  have hpd2 : ∀ α α' x, pd (some α) (pd (some α') (Y.J s)) x =
      - ∑ i ∈ Finset.range Y.L, Y.c i * pd (some α) (pd (some α') (Y.G i)) x := by
    intro α α' x
    have hpd_some : pd (some α') (Y.J s) =
        fun z => Y.slope s α' - ∑ i ∈ Finset.range Y.L, Y.c i * pd (some α') (Y.G i) z := by
      ext z
      rw [Y.pd_J s (some α') z]
      simp [mul_ite]
    have hcd : ∀ i ∈ Finset.range Y.L, ContDiff ℝ 1 (pd (some α') (Y.G i)) := fun i hi =>
      ((Y.G_mild i (Finset.mem_range.mp hi)).2 (some α') 1).1
    have hsum_cd : ContDiff ℝ 1
        (fun z => ∑ i ∈ Finset.range Y.L, Y.c i * pd (some α') (Y.G i) z) :=
      contDiff_finset_sum (Finset.range Y.L) fun i hi => contDiff_const.mul (hcd i hi)
    rw [hpd_some, pd_sub contDiff_const hsum_cd, pd_const, zero_sub,
      pd_sum (Finset.range Y.L) (fun i hi => contDiff_const.mul (hcd i hi))]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [pd_const_mul (hcd i hi)]
  have hlap : Y.lap (Y.J s) x = - ∑ i ∈ Finset.range Y.L, Y.c i * Y.lap (Y.G i) x := by
    calc Y.lap (Y.J s) x
        = ∑ α, ∑ α', Y.D α α' *
            (- ∑ i ∈ Finset.range Y.L, Y.c i * pd (some α) (pd (some α') (Y.G i)) x) := by
          unfold Rot.lap
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun α' _ => ?_
          rw [hpd2 α α' x]
      _ = - ∑ α, ∑ α', ∑ i ∈ Finset.range Y.L,
            Y.c i * (Y.D α α' * pd (some α) (pd (some α') (Y.G i)) x) := by
          simp_rw [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun α' _ =>
            Finset.sum_congr rfl fun i _ => by ring
      _ = - ∑ i ∈ Finset.range Y.L, ∑ α, ∑ α',
            Y.c i * (Y.D α α' * pd (some α) (pd (some α') (Y.G i)) x) := by
          congr 1
          calc (∑ α, ∑ α', ∑ i ∈ Finset.range Y.L,
                Y.c i * (Y.D α α' * pd (some α) (pd (some α') (Y.G i)) x))
              = ∑ α, ∑ i ∈ Finset.range Y.L, ∑ α',
                Y.c i * (Y.D α α' * pd (some α) (pd (some α') (Y.G i)) x) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ i ∈ Finset.range Y.L, ∑ α, ∑ α',
                Y.c i * (Y.D α α' * pd (some α) (pd (some α') (Y.G i)) x) := Finset.sum_comm
      _ = - ∑ i ∈ Finset.range Y.L, Y.c i * Y.lap (Y.G i) x := by
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          unfold Rot.lap
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum]
  unfold Rot.rate Rot.heatOp
  have hsum :
      ∑ i ∈ Finset.range Y.L, Y.c i * (pd none (Y.G i) x + Rot.om x * Y.lap (Y.G i) x +
        Rot.om x * Y.dot (Y.G i) (Y.G i) x) =
      (∑ i ∈ Finset.range Y.L, Y.c i * pd none (Y.G i) x) +
      Rot.om x * (∑ i ∈ Finset.range Y.L, Y.c i * Y.lap (Y.G i) x) +
      Rot.om x * (∑ i ∈ Finset.range Y.L, Y.c i * Y.dot (Y.G i) (Y.G i) x) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum, hpd_none, hlap]
  ring

end SpinGlass.Flow
