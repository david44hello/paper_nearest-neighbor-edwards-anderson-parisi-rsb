-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.VarDefs
public import SpinGlass.Proofs.RecGauss

/-! The heat identity: the derivative of a Gaussian mean along a segment of covariances. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private lemma pi_eq_sum_single {σ : Type} [Fintype σ] [DecidableEq σ] (v : σ → ℝ) :
    v = ∑ γ : σ, v γ • Pi.single γ (1 : ℝ) := by
  ext α
  simp [Finset.sum_apply, Pi.single_apply]

private lemma pd_comp {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) {l : ι → (κ → ℝ) → ℝ}
    (hl : ∀ α, ContDiff ℝ 1 (l α)) (β : κ) (y : κ → ℝ) :
    pd β (fun y => f fun α => l α y) y =
      ∑ α : ι, pd α f (fun α => l α y) * pd β (l α) y := by
  have hL : HasFDerivAt (fun y α => l α y) (ContinuousLinearMap.pi fun α => fderiv ℝ (l α) y) y := by
    rw [hasFDerivAt_pi]
    intro α
    convert ((hl α).differentiable (by simp) y).hasFDerivAt using 1
  have hcomp : HasFDerivAt (fun y => f fun α => l α y)
      ((fderiv ℝ f (fun α => l α y)).comp (ContinuousLinearMap.pi fun α => fderiv ℝ (l α) y)) y :=
    ((hf.differentiable (by simp) (fun α => l α y)).hasFDerivAt).comp y hL
  rw [pd, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  set v : ι → ℝ := (ContinuousLinearMap.pi fun α => fderiv ℝ (l α) y) (Pi.single β 1)
  have hv : ∀ α, v α = pd β (l α) y := fun α => by simp [v, pd]
  rw [pi_eq_sum_single v, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_smul, smul_eq_mul, hv α]
  change pd β (l α) y * pd α f (fun α => l α y) = _
  ring

private lemma grow_nonneg {σ : Type} {W : Finset σ} {g : (σ → ℝ) → ℝ} {C : ℝ}
    (hC : ∀ y, |g y| ≤ C * Real.exp (C * ∑ α ∈ W, |y α|)) : 0 ≤ C := by
  have h0 := hC 0
  simp at h0
  linarith [abs_nonneg (g 0)]

private lemma grow_const {σ : Type} {W : Finset σ} (c : ℝ) : Grow W (fun _ => c) := by
  refine ⟨|c|, fun y => ?_⟩
  have h1 : (1 : ℝ) ≤ Real.exp (|c| * ∑ α ∈ W, |y α|) :=
    Real.one_le_exp (mul_nonneg (abs_nonneg c) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  exact le_mul_of_one_le_right (abs_nonneg c) h1

private lemma grow_add {σ : Type} {W : Finset σ} {u v : (σ → ℝ) → ℝ}
    (hu : Grow W u) (hv : Grow W v) : Grow W (fun y => u y + v y) := by
  rcases hu with ⟨C₁, hC₁⟩
  rcases hv with ⟨C₂, hC₂⟩
  have h1 : 0 ≤ C₁ := grow_nonneg hC₁
  have h2 : 0 ≤ C₂ := grow_nonneg hC₂
  refine ⟨C₁ + C₂, fun y => ?_⟩
  set S : ℝ := ∑ α ∈ W, |y α|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have he1 : Real.exp (C₁ * S) ≤ Real.exp ((C₁ + C₂) * S) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hS)
  have he2 : Real.exp (C₂ * S) ≤ Real.exp ((C₁ + C₂) * S) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hS)
  calc |u y + v y|
      ≤ |u y| + |v y| := abs_add_le _ _
    _ ≤ C₁ * Real.exp (C₁ * S) + C₂ * Real.exp (C₂ * S) := add_le_add (hC₁ y) (hC₂ y)
    _ ≤ C₁ * Real.exp ((C₁ + C₂) * S) + C₂ * Real.exp ((C₁ + C₂) * S) :=
        add_le_add (mul_le_mul_of_nonneg_left he1 h1) (mul_le_mul_of_nonneg_left he2 h2)
    _ = (C₁ + C₂) * Real.exp ((C₁ + C₂) * S) := by ring

private lemma grow_mul {σ : Type} {W : Finset σ} {u v : (σ → ℝ) → ℝ}
    (hu : Grow W u) (hv : Grow W v) : Grow W (fun y => u y * v y) := by
  rcases hu with ⟨C₁, hC₁⟩
  rcases hv with ⟨C₂, hC₂⟩
  have h1 : 0 ≤ C₁ := grow_nonneg hC₁
  have h2 : 0 ≤ C₂ := grow_nonneg hC₂
  refine ⟨max (C₁ * C₂) (C₁ + C₂), fun y => ?_⟩
  set S : ℝ := ∑ α ∈ W, |y α|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  calc |u y * v y|
      = |u y| * |v y| := abs_mul _ _
    _ ≤ (C₁ * Real.exp (C₁ * S)) * (C₂ * Real.exp (C₂ * S)) :=
        mul_le_mul (hC₁ y) (hC₂ y) (abs_nonneg _) (mul_nonneg h1 (Real.exp_nonneg _))
    _ = (C₁ * C₂) * Real.exp ((C₁ + C₂) * S) := by
        rw [show (C₁ + C₂) * S = C₁ * S + C₂ * S by ring, Real.exp_add]
        ring
    _ ≤ max (C₁ * C₂) (C₁ + C₂) * Real.exp (max (C₁ * C₂) (C₁ + C₂) * S) :=
        mul_le_mul (le_max_left _ _)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) hS))
          (Real.exp_nonneg _)
          (le_trans (mul_nonneg h1 h2) (le_max_left _ _))

private lemma grow_comp_linear {f : (ι → ℝ) → ℝ} (hf : Grow Finset.univ f)
    {l : ι → (κ → ℝ) → ℝ} (hg : ∀ α, ∃ C, ∀ y, |l α y| ≤ C * (1 + ∑ β, |y β|)) :
    Grow Finset.univ (fun y => f fun α => l α y) := by
  rcases hf with ⟨C, hC⟩
  have hC0 : 0 ≤ C := grow_nonneg hC
  choose Cl hCl using hg
  have hCl0 : ∀ α, 0 ≤ Cl α := fun α => by
    have h0 := hCl α 0
    simp at h0
    linarith [abs_nonneg (l α 0)]
  set A : ℝ := ∑ α : ι, Cl α
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun α _ => hCl0 α
  refine ⟨max (C * Real.exp (C * A)) (C * A), fun y => ?_⟩
  set S : ℝ := ∑ β : κ, |y β|
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun β _ => abs_nonneg (y β)
  have hsum : ∑ α : ι, |l α y| ≤ A * (1 + S) := by
    calc ∑ α : ι, |l α y|
        ≤ ∑ α : ι, Cl α * (1 + S) := Finset.sum_le_sum fun α _ => hCl α y
      _ = A * (1 + S) := by rw [← Finset.sum_mul]
  calc |f fun α => l α y|
      ≤ C * Real.exp (C * ∑ α : ι, |l α y|) := hC (fun α => l α y)
    _ ≤ C * Real.exp (C * (A * (1 + S))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum hC0)) hC0
    _ = (C * Real.exp (C * A)) * Real.exp ((C * A) * S) := by
        rw [show C * (A * (1 + S)) = C * A + (C * A) * S by ring, Real.exp_add]
        ring
    _ ≤ max (C * Real.exp (C * A)) (C * A) * Real.exp (max (C * Real.exp (C * A)) (C * A) * S) :=
        mul_le_mul (le_max_left _ _)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) hS0))
          (Real.exp_nonneg _)
          (le_trans (mul_nonneg hC0 (Real.exp_nonneg _)) (le_max_left _ _))

private lemma pd_const_zero {σ : Type} [Fintype σ] [DecidableEq σ] (c : ℝ) (α : σ) (y : σ → ℝ) :
    pd α (fun _ : σ → ℝ => c) y = 0 := by
  simp [pd, (hasFDerivAt_const c y).fderiv]

private lemma contDiff_finset_sum {σ τ : Type} [Fintype σ] [DecidableEq σ] (s : Finset τ)
    {F : τ → (σ → ℝ) → ℝ} (hF : ∀ i ∈ s, ContDiff ℝ 1 (F i)) :
    ContDiff ℝ 1 (fun x => ∑ i ∈ s, F i x) := by
  induction s using Finset.cons_induction with
  | empty => simpa using (contDiff_const : ContDiff ℝ 1 (fun _ : σ → ℝ => (0 : ℝ)))
  | cons a s ha ih =>
      simp only [Finset.sum_cons]
      exact (hF a (Finset.mem_cons_self a s)).add (ih fun i hi => hF i (Finset.mem_cons_of_mem hi))

private lemma pd_sum {σ τ : Type} [Fintype σ] [DecidableEq σ] (s : Finset τ)
    {F : τ → (σ → ℝ) → ℝ} (hF : ∀ i ∈ s, ContDiff ℝ 1 (F i)) (α : σ) (y : σ → ℝ) :
    pd α (fun x => ∑ i ∈ s, F i x) y = ∑ i ∈ s, pd α (F i) y := by
  induction s using Finset.cons_induction with
  | empty =>
      simp only [Finset.sum_empty]
      exact pd_const_zero (0 : ℝ) α y
  | cons a s ha ih =>
      have hFa : ContDiff ℝ 1 (F a) := hF a (Finset.mem_cons_self a s)
      have hFs : ContDiff ℝ 1 (fun x => ∑ i ∈ s, F i x) :=
        contDiff_finset_sum s fun i hi => hF i (Finset.mem_cons_of_mem hi)
      simp only [Finset.sum_cons]
      rw [pd_add hFa hFs α y, ih fun i hi => hF i (Finset.mem_cons_of_mem hi)]

private lemma regN_of_succ {σ : Type} [Fintype σ] [DecidableEq σ] {W : Finset σ} :
    ∀ {n : ℕ} {u : (σ → ℝ) → ℝ}, RegN W (n + 1) u → RegN W n u
  | 0, _, hu => ⟨hu.1.continuous, hu.2.1⟩
  | _ + 1, _, hu => ⟨hu.1, hu.2.1, fun α => regN_of_succ (hu.2.2 α)⟩

private lemma regN_const {σ : Type} [Fintype σ] [DecidableEq σ] {W : Finset σ} :
    ∀ (n : ℕ) (c : ℝ), RegN W n (fun _ => c)
  | 0, c => ⟨continuous_const, grow_const c⟩
  | n + 1, c => ⟨contDiff_const, grow_const c, fun α => by
      have hpd : pd α (fun _ : σ → ℝ => c) = fun _ => 0 := funext (pd_const_zero c α)
      rw [hpd]
      exact regN_const n 0⟩

private lemma regN_add {σ : Type} [Fintype σ] [DecidableEq σ] {W : Finset σ} :
    ∀ {n : ℕ} {u v : (σ → ℝ) → ℝ}, RegN W n u → RegN W n v → RegN W n (fun y => u y + v y)
  | 0, _, _, hu, hv => ⟨hu.1.add hv.1, grow_add hu.2 hv.2⟩
  | _ + 1, u, v, hu, hv => by
      refine ⟨hu.1.add hv.1, grow_add hu.2.1 hv.2.1, fun α => ?_⟩
      have h : pd α (fun y => u y + v y) = fun y => pd α u y + pd α v y :=
        funext (pd_add hu.1 hv.1 α)
      rw [h]
      exact regN_add (hu.2.2 α) (hv.2.2 α)

private lemma regN_sum {σ τ : Type} [Fintype σ] [DecidableEq σ] {W : Finset σ}
    (s : Finset τ) {n : ℕ} {F : τ → (σ → ℝ) → ℝ} (h : ∀ i ∈ s, RegN W n (F i)) :
    RegN W n (fun y => ∑ i ∈ s, F i y) := by
  induction s using Finset.cons_induction with
  | empty => simpa using regN_const (W := W) n 0
  | cons a s ha ih =>
      simp only [Finset.sum_cons]
      exact regN_add (h a (Finset.mem_cons_self a s))
        (ih fun i hi => h i (Finset.mem_cons_of_mem hi))

private lemma regN_mul {σ : Type} [Fintype σ] [DecidableEq σ] {W : Finset σ} :
    ∀ {n : ℕ} {u v : (σ → ℝ) → ℝ}, RegN W n u → RegN W n v → RegN W n (fun y => u y * v y)
  | 0, _, _, hu, hv => ⟨hu.1.mul hv.1, grow_mul hu.2 hv.2⟩
  | _ + 1, u, v, hu, hv => by
      refine ⟨hu.1.mul hv.1, grow_mul hu.2.1 hv.2.1, fun α => ?_⟩
      have h : pd α (fun y => u y * v y) = fun y => pd α u y * v y + u y * pd α v y :=
        funext (pd_mul hu.1 hv.1 α)
      rw [h]
      exact regN_add (regN_mul (hu.2.2 α) (regN_of_succ hv))
        (regN_mul (regN_of_succ hu) (hv.2.2 α))

private lemma regN_neg {σ : Type} [Fintype σ] [DecidableEq σ] {W : Finset σ} {n : ℕ}
    {g : (σ → ℝ) → ℝ} (hg : RegN W n g) : RegN W n (fun y => -g y) := by
  have h : (fun y => -g y) = fun y => (-1 : ℝ) * g y := funext fun y => by ring
  rw [h]
  exact regN_mul (regN_const n (-1)) hg

private lemma regN_comp_linear {l : ι → (κ → ℝ) → ℝ}
    (hl : ∀ α, Tame (l α)) (hg : ∀ α, ∃ C, ∀ y, |l α y| ≤ C * (1 + ∑ β, |y β|)) :
    ∀ n : ℕ, ∀ f : (ι → ℝ) → ℝ, Tame f → RegN Finset.univ n (fun y => f fun α => l α y)
  | 0, f, hf =>
      ⟨(hf 0).1.comp (continuous_pi fun α => (hl α 0).1), grow_comp_linear hf.grow hg⟩
  | n + 1, f, hf => by
      refine ⟨(hf 1).1.comp (contDiff_pi.mpr fun α => (hl α 1).1),
        grow_comp_linear hf.grow hg, fun β => ?_⟩
      have hpd : pd β (fun y => f fun α => l α y) =
          fun y => ∑ α : ι, pd α f (fun α => l α y) * pd β (l α) y :=
        funext (pd_comp (hf 1).1 (fun α => (hl α 1).1) β)
      rw [hpd]
      exact regN_sum Finset.univ fun α _ =>
        regN_mul (regN_comp_linear hl hg n (pd α f) (hf.pd α)) ((hl α).pd β n)

/-- A tame function after tame functions of linear growth is tame. -/
theorem Tame.comp_linear {f : (ι → ℝ) → ℝ} (hf : Tame f) {l : ι → (κ → ℝ) → ℝ}
    (hl : ∀ α, Tame (l α)) (hg : ∀ α, ∃ C, ∀ y, |l α y| ≤ C * (1 + ∑ β, |y β|)) :
    Tame (fun y => f fun α => l α y) :=
  fun n => regN_comp_linear hl hg n f hf

private lemma pd_sin_coord {σ : Type} [Fintype σ] [DecidableEq σ] (β γ : σ) (x : σ → ℝ) :
    pd β (fun y : σ → ℝ => Real.sin (y γ)) x = if β = γ then Real.cos (x γ) else 0 := by
  have hproj : HasFDerivAt (fun y : σ → ℝ => y γ)
      (ContinuousLinearMap.proj γ : (σ → ℝ) →L[ℝ] ℝ) x :=
    (ContinuousLinearMap.proj γ : (σ → ℝ) →L[ℝ] ℝ).hasFDerivAt
  have h := (Real.hasDerivAt_sin (x γ)).hasFDerivAt.comp x hproj
  change HasFDerivAt (fun y : σ → ℝ => Real.sin (y γ)) _ x at h
  rw [pd, h.fderiv]
  by_cases hbg : β = γ
  · subst hbg; simp
  · simp [Pi.single_apply, hbg, Ne.symm hbg]

private lemma pd_cos_coord {σ : Type} [Fintype σ] [DecidableEq σ] (β γ : σ) (x : σ → ℝ) :
    pd β (fun y : σ → ℝ => Real.cos (y γ)) x = if β = γ then -Real.sin (x γ) else 0 := by
  have hproj : HasFDerivAt (fun y : σ → ℝ => y γ)
      (ContinuousLinearMap.proj γ : (σ → ℝ) →L[ℝ] ℝ) x :=
    (ContinuousLinearMap.proj γ : (σ → ℝ) →L[ℝ] ℝ).hasFDerivAt
  have h := (Real.hasDerivAt_cos (x γ)).hasFDerivAt.comp x hproj
  change HasFDerivAt (fun y : σ → ℝ => Real.cos (y γ)) _ x at h
  rw [pd, h.fderiv]
  by_cases hbg : β = γ
  · subst hbg; simp
  · simp [Pi.single_apply, hbg, Ne.symm hbg]

private lemma regN_sin_cos_coord {σ : Type} [Fintype σ] [DecidableEq σ] (γ : σ) :
    ∀ n : ℕ,
      RegN (∅ : Finset σ) n (fun x : σ → ℝ => Real.sin (x γ)) ∧
      RegN (∅ : Finset σ) n (fun x : σ → ℝ => Real.cos (x γ))
  | 0 =>
      ⟨⟨Real.continuous_sin.comp (continuous_apply γ),
        ⟨1, fun x => by simp [Real.abs_sin_le_one]⟩⟩,
       ⟨Real.continuous_cos.comp (continuous_apply γ),
        ⟨1, fun x => by simp [Real.abs_cos_le_one]⟩⟩⟩
  | n + 1 => by
      have ih := regN_sin_cos_coord γ n
      refine ⟨⟨Real.contDiff_sin.comp (ContinuousLinearMap.proj γ : (σ → ℝ) →L[ℝ] ℝ).contDiff,
        ⟨1, fun x => by simp [Real.abs_sin_le_one]⟩, fun β => ?_⟩,
        ⟨Real.contDiff_cos.comp (ContinuousLinearMap.proj γ : (σ → ℝ) →L[ℝ] ℝ).contDiff,
        ⟨1, fun x => by simp [Real.abs_cos_le_one]⟩, fun β => ?_⟩⟩
      · by_cases hbg : β = γ
        · have hpd : pd β (fun x : σ → ℝ => Real.sin (x γ)) = fun x => Real.cos (x γ) := by
            ext x; simp [pd_sin_coord, hbg]
          rw [hpd]; exact ih.2
        · have hpd : pd β (fun x : σ → ℝ => Real.sin (x γ)) = fun _ => 0 := by
            ext x; simp [pd_sin_coord, hbg]
          rw [hpd]; exact regN_const n 0
      · by_cases hbg : β = γ
        · have hpd : pd β (fun x : σ → ℝ => Real.cos (x γ)) = fun x => -Real.sin (x γ) := by
            ext x; simp [pd_cos_coord, hbg]
          rw [hpd]; exact regN_neg ih.1
        · have hpd : pd β (fun x : σ → ℝ => Real.cos (x γ)) = fun _ => 0 := by
            ext x; simp [pd_cos_coord, hbg]
          rw [hpd]; exact regN_const n 0

private lemma tame_sin_coord {σ : Type} [Fintype σ] [DecidableEq σ] (γ : σ) :
    Tame (fun x : σ → ℝ => Real.sin (x γ)) :=
  Reg.mono (Finset.empty_subset _) fun n => (regN_sin_cos_coord γ n).1

private lemma tame_cos_coord {σ : Type} [Fintype σ] [DecidableEq σ] (γ : σ) :
    Tame (fun x : σ → ℝ => Real.cos (x γ)) :=
  Reg.mono (Finset.empty_subset _) fun n => (regN_sin_cos_coord γ n).2

private def M2 (R : Rot ι) (θ : ℝ) : ι ⊕ ι → ι → ℝ
  | Sum.inl β, α => Real.cos θ * R.C₀ β α
  | Sum.inr β, α => Real.sin θ * R.C₁ β α

private lemma M2_cov (R : Rot ι) (θ : ℝ) (α α' : ι) :
    ∑ β : ι, R.M θ β α * R.M θ β α' = ∑ γ : ι ⊕ ι, M2 R θ γ α * M2 R θ γ α' := by
  rw [R.cov θ α α', Fintype.sum_sum_type]
  simp only [M2, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun β _ => ?_; ring
  · refine Finset.sum_congr rfl fun β _ => ?_; ring

private lemma continuous_pt_right (θ : ℝ) : Continuous (fun z : ι → ℝ => pt θ z) :=
  continuous_pi fun o => by
    cases o with
    | none => exact continuous_const
    | some α => exact continuous_apply α

private lemma integral_at'_eq_M2 (R : Rot ι) {f : (Option ι → ℝ) → ℝ} (hf : Continuous f) (θ : ℝ) :
    ∫ y, f (R.at' θ y) ∂stdG ι = ∫ y, f (pt θ (affine (M2 R θ) 0 y)) ∂stdG (ι ⊕ ι) :=
  integral_affine_eq (R.M θ) (M2 R θ) (M2_cov R θ) (hf.comp (continuous_pt_right θ))

private def A2 (R : Rot ι) (θ : ℝ) (γ : ι ⊕ ι) : Option ι → ℝ
  | none => 0
  | some α => M2 R θ γ α

private def b2 (θ : ℝ) : Option ι → ℝ
  | none => θ
  | some _ => 0

private lemma affine_A2_b2 (R : Rot ι) (θ : ℝ) (y : ι ⊕ ι → ℝ) :
    affine (A2 R θ) (b2 θ) y = pt θ (affine (M2 R θ) 0 y) := by
  ext o
  cases o with
  | none => simp [affine, A2, b2, pt]
  | some α => simp [affine, A2, b2, pt]

private def lRot (R : Rot ι) : Option ι → (Unit ⊕ (ι ⊕ ι) → ℝ) → ℝ
  | none, x => x (Sum.inl ())
  | some α, x =>
      (∑ β : ι, Real.cos (x (Sum.inl ())) * R.C₀ β α * x (Sum.inr (Sum.inl β))) +
      (∑ β : ι, Real.sin (x (Sum.inl ())) * R.C₁ β α * x (Sum.inr (Sum.inr β)))

private lemma lRot_elim (R : Rot ι) (θ : ℝ) (y : ι ⊕ ι → ℝ) :
    (fun o => lRot R o (Sum.elim (fun _ : Unit => θ) y)) = pt θ (affine (M2 R θ) 0 y) := by
  ext o
  cases o with
  | none => simp [lRot, pt]
  | some α => simp [lRot, pt, affine, M2, Fintype.sum_sum_type]

private lemma tame_lRot (R : Rot ι) (o : Option ι) : Tame (lRot R o) := by
  cases o with
  | none =>
      exact reg_coord (Finset.mem_univ (Sum.inl ()))
  | some α =>
      refine Reg.add ?_ ?_
      · refine Reg.sum Finset.univ fun β _ => ?_
        exact ((tame_cos_coord (Sum.inl ())).mul (reg_const (R.C₀ β α))).mul
          (reg_coord (Finset.mem_univ (Sum.inr (Sum.inl β))))
      · refine Reg.sum Finset.univ fun β _ => ?_
        exact ((tame_sin_coord (Sum.inl ())).mul (reg_const (R.C₁ β α))).mul
          (reg_coord (Finset.mem_univ (Sum.inr (Sum.inr β))))

private lemma linear_lRot (R : Rot ι) (o : Option ι) :
    ∃ C : ℝ, ∀ x : Unit ⊕ (ι ⊕ ι) → ℝ, |lRot R o x| ≤ C * (1 + ∑ γ, |x γ|) := by
  cases o with
  | none =>
      refine ⟨1, fun x => ?_⟩
      have h : |x (Sum.inl ())| ≤ ∑ γ : Unit ⊕ (ι ⊕ ι), |x γ| :=
        Finset.single_le_sum (f := fun γ => |x γ|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ (Sum.inl ()))
      change |x (Sum.inl ())| ≤ 1 * (1 + ∑ γ : Unit ⊕ (ι ⊕ ι), |x γ|)
      linarith
  | some α =>
      set C₀s : ℝ := ∑ β : ι, |R.C₀ β α|
      set C₁s : ℝ := ∑ β : ι, |R.C₁ β α|
      refine ⟨C₀s + C₁s, fun x => ?_⟩
      set S : ℝ := ∑ γ : Unit ⊕ (ι ⊕ ι), |x γ|
      have hC0 : 0 ≤ C₀s + C₁s :=
        add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      have hb0 : |∑ β : ι, Real.cos (x (Sum.inl ())) * R.C₀ β α * x (Sum.inr (Sum.inl β))| ≤
          C₀s * S := by
        calc |∑ β : ι, Real.cos (x (Sum.inl ())) * R.C₀ β α * x (Sum.inr (Sum.inl β))|
            ≤ ∑ β : ι, |Real.cos (x (Sum.inl ())) * R.C₀ β α * x (Sum.inr (Sum.inl β))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ β : ι, |R.C₀ β α| * S := by
              refine Finset.sum_le_sum fun β _ => ?_
              rw [abs_mul, abs_mul]
              have hle : |x (Sum.inr (Sum.inl β))| ≤ S :=
                Finset.single_le_sum (f := fun γ => |x γ|)
                  (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
              have h1 : |Real.cos (x (Sum.inl ()))| * |R.C₀ β α| ≤ |R.C₀ β α| := by
                have := Real.abs_cos_le_one (x (Sum.inl ()))
                nlinarith [abs_nonneg (R.C₀ β α)]
              exact mul_le_mul h1 hle (abs_nonneg _) (abs_nonneg _)
          _ = C₀s * S := by rw [← Finset.sum_mul]
      have hb1 : |∑ β : ι, Real.sin (x (Sum.inl ())) * R.C₁ β α * x (Sum.inr (Sum.inr β))| ≤
          C₁s * S := by
        calc |∑ β : ι, Real.sin (x (Sum.inl ())) * R.C₁ β α * x (Sum.inr (Sum.inr β))|
            ≤ ∑ β : ι, |Real.sin (x (Sum.inl ())) * R.C₁ β α * x (Sum.inr (Sum.inr β))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ β : ι, |R.C₁ β α| * S := by
              refine Finset.sum_le_sum fun β _ => ?_
              rw [abs_mul, abs_mul]
              have hle : |x (Sum.inr (Sum.inr β))| ≤ S :=
                Finset.single_le_sum (f := fun γ => |x γ|)
                  (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
              have h1 : |Real.sin (x (Sum.inl ()))| * |R.C₁ β α| ≤ |R.C₁ β α| := by
                have := Real.abs_sin_le_one (x (Sum.inl ()))
                nlinarith [abs_nonneg (R.C₁ β α)]
              exact mul_le_mul h1 hle (abs_nonneg _) (abs_nonneg _)
          _ = C₁s * S := by rw [← Finset.sum_mul]
      calc |lRot R (some α) x|
          ≤ |∑ β : ι, Real.cos (x (Sum.inl ())) * R.C₀ β α * x (Sum.inr (Sum.inl β))| +
            |∑ β : ι, Real.sin (x (Sum.inl ())) * R.C₁ β α * x (Sum.inr (Sum.inr β))| :=
              abs_add_le _ _
        _ ≤ C₀s * S + C₁s * S := add_le_add hb0 hb1
        _ ≤ (C₀s + C₁s) * (1 + S) := by linarith

private def FRot (R : Rot ι) (Ψ : (Option ι → ℝ) → ℝ) (x : Unit ⊕ (ι ⊕ ι) → ℝ) : ℝ :=
  Ψ (fun o => lRot R o x)

private lemma pd_cos_mul_coord {σ : Type} [Fintype σ] [DecidableEq σ]
    (γ δ : σ) (hgd : γ ≠ δ) (c : ℝ) (x : σ → ℝ) :
    pd γ (fun y : σ → ℝ => Real.cos (y γ) * c * y δ) x = -Real.sin (x γ) * c * x δ := by
  have hcos : ContDiff ℝ 1 (fun y : σ → ℝ => Real.cos (y γ)) :=
    Real.contDiff_cos.comp (ContinuousLinearMap.proj γ : (σ → ℝ) →L[ℝ] ℝ).contDiff
  have hc : ContDiff ℝ 1 (fun _ : σ → ℝ => c) := contDiff_const
  have hcoord : ContDiff ℝ 1 (fun y : σ → ℝ => y δ) :=
    (ContinuousLinearMap.proj δ : (σ → ℝ) →L[ℝ] ℝ).contDiff
  rw [pd_mul (hcos.mul hc) hcoord γ x, pd_mul hcos hc γ x]
  simp [pd_cos_coord, pd_const_zero, pd_coord, hgd]

private lemma pd_sin_mul_coord {σ : Type} [Fintype σ] [DecidableEq σ]
    (γ δ : σ) (hgd : γ ≠ δ) (c : ℝ) (x : σ → ℝ) :
    pd γ (fun y : σ → ℝ => Real.sin (y γ) * c * y δ) x = Real.cos (x γ) * c * x δ := by
  have hsin : ContDiff ℝ 1 (fun y : σ → ℝ => Real.sin (y γ)) :=
    Real.contDiff_sin.comp (ContinuousLinearMap.proj γ : (σ → ℝ) →L[ℝ] ℝ).contDiff
  have hc : ContDiff ℝ 1 (fun _ : σ → ℝ => c) := contDiff_const
  have hcoord : ContDiff ℝ 1 (fun y : σ → ℝ => y δ) :=
    (ContinuousLinearMap.proj δ : (σ → ℝ) →L[ℝ] ℝ).contDiff
  rw [pd_mul (hsin.mul hc) hcoord γ x, pd_mul hsin hc γ x]
  simp [pd_sin_coord, pd_const_zero, pd_coord, hgd]

private lemma pd_lRot_none (R : Rot ι) (x : Unit ⊕ (ι ⊕ ι) → ℝ) :
    pd (Sum.inl ()) (lRot R none) x = 1 := by
  change pd (Sum.inl ()) (fun y : Unit ⊕ (ι ⊕ ι) → ℝ => y (Sum.inl ())) x = 1
  simp [pd_coord]

private lemma pd_lRot_some (R : Rot ι) (α : ι) (x : Unit ⊕ (ι ⊕ ι) → ℝ) :
    pd (Sum.inl ()) (lRot R (some α)) x =
      (∑ β : ι, -Real.sin (x (Sum.inl ())) * R.C₀ β α * x (Sum.inr (Sum.inl β))) +
      (∑ β : ι, Real.cos (x (Sum.inl ())) * R.C₁ β α * x (Sum.inr (Sum.inr β))) := by
  have hcos : ContDiff ℝ 1 (fun y : Unit ⊕ (ι ⊕ ι) → ℝ => Real.cos (y (Sum.inl ()))) :=
    Real.contDiff_cos.comp
      (ContinuousLinearMap.proj (Sum.inl ()) : (Unit ⊕ (ι ⊕ ι) → ℝ) →L[ℝ] ℝ).contDiff
  have hsin : ContDiff ℝ 1 (fun y : Unit ⊕ (ι ⊕ ι) → ℝ => Real.sin (y (Sum.inl ()))) :=
    Real.contDiff_sin.comp
      (ContinuousLinearMap.proj (Sum.inl ()) : (Unit ⊕ (ι ⊕ ι) → ℝ) →L[ℝ] ℝ).contDiff
  have h0 : ∀ β : ι, ContDiff ℝ 1
      (fun y : Unit ⊕ (ι ⊕ ι) → ℝ =>
        Real.cos (y (Sum.inl ())) * R.C₀ β α * y (Sum.inr (Sum.inl β))) := fun β =>
    (hcos.mul contDiff_const).mul
      (ContinuousLinearMap.proj (Sum.inr (Sum.inl β)) : (Unit ⊕ (ι ⊕ ι) → ℝ) →L[ℝ] ℝ).contDiff
  have h1 : ∀ β : ι, ContDiff ℝ 1
      (fun y : Unit ⊕ (ι ⊕ ι) → ℝ =>
        Real.sin (y (Sum.inl ())) * R.C₁ β α * y (Sum.inr (Sum.inr β))) := fun β =>
    (hsin.mul contDiff_const).mul
      (ContinuousLinearMap.proj (Sum.inr (Sum.inr β)) : (Unit ⊕ (ι ⊕ ι) → ℝ) →L[ℝ] ℝ).contDiff
  have hs0 : ContDiff ℝ 1 (fun y : Unit ⊕ (ι ⊕ ι) → ℝ =>
      ∑ β : ι, Real.cos (y (Sum.inl ())) * R.C₀ β α * y (Sum.inr (Sum.inl β))) :=
    contDiff_finset_sum Finset.univ fun β _ => h0 β
  have hs1 : ContDiff ℝ 1 (fun y : Unit ⊕ (ι ⊕ ι) → ℝ =>
      ∑ β : ι, Real.sin (y (Sum.inl ())) * R.C₁ β α * y (Sum.inr (Sum.inr β))) :=
    contDiff_finset_sum Finset.univ fun β _ => h1 β
  change pd (Sum.inl ()) (fun y =>
      (∑ β : ι, Real.cos (y (Sum.inl ())) * R.C₀ β α * y (Sum.inr (Sum.inl β))) +
      (∑ β : ι, Real.sin (y (Sum.inl ())) * R.C₁ β α * y (Sum.inr (Sum.inr β)))) x = _
  rw [pd_add hs0 hs1, pd_sum Finset.univ (fun β _ => h0 β) (Sum.inl ()) x,
    pd_sum Finset.univ (fun β _ => h1 β) (Sum.inl ()) x]
  congr 1
  · refine Finset.sum_congr rfl fun β _ =>
      pd_cos_mul_coord (Sum.inl ()) (Sum.inr (Sum.inl β)) (by intro h; cases h) (R.C₀ β α) x
  · refine Finset.sum_congr rfl fun β _ =>
      pd_sin_mul_coord (Sum.inl ()) (Sum.inr (Sum.inr β)) (by intro h; cases h) (R.C₁ β α) x

private lemma pd_FRot_elim (R : Rot ι) {Ψ : (Option ι → ℝ) → ℝ} (hΨ : Tame Ψ)
    (θ : ℝ) (y : ι ⊕ ι → ℝ) :
    pd (Sum.inl ()) (FRot R Ψ) (Sum.elim (fun _ : Unit => θ) y) =
      pd none Ψ (affine (A2 R θ) (b2 θ) y) +
      ∑ α : ι,
        ((∑ β : ι, (-Real.sin θ * R.C₀ β α) *
          (y (Sum.inl β) * pd (some α) Ψ (affine (A2 R θ) (b2 θ) y))) +
         (∑ β : ι, (Real.cos θ * R.C₁ β α) *
          (y (Sum.inr β) * pd (some α) Ψ (affine (A2 R θ) (b2 θ) y)))) := by
  have hpd := pd_comp (hΨ 1).1 (fun o => (tame_lRot R o 1).1) (Sum.inl ())
    (Sum.elim (fun _ : Unit => θ) y)
  change pd (Sum.inl ()) (fun x => Ψ fun o => lRot R o x) (Sum.elim (fun _ : Unit => θ) y) = _
  rw [hpd, Fintype.sum_option, lRot_elim, ← affine_A2_b2, pd_lRot_none, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [pd_lRot_some]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun β _ => by ring

private def constUnitCLM : ℝ →L[ℝ] (Unit → ℝ) where
  toFun t _ := t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun _ => continuous_id

private lemma hasDerivAt_of_contDiff_unit {I : (Unit → ℝ) → ℝ} (hI : ContDiff ℝ 1 I) (θ : ℝ) :
    HasDerivAt (fun t => I fun _ => t) (pd () I fun _ => θ) θ := by
  have h1 : HasFDerivAt (fun t => I fun _ => t)
      ((fderiv ℝ I (constUnitCLM θ)).comp constUnitCLM) θ :=
    ((hI.differentiable (by simp) (constUnitCLM θ)).hasFDerivAt).comp θ constUnitCLM.hasFDerivAt
  have h2 : ((fderiv ℝ I (constUnitCLM θ)).comp constUnitCLM) 1 = pd () I (fun _ => θ) := by
    have hunit : constUnitCLM (1 : ℝ) = Pi.single () (1 : ℝ) := by
      ext ⟨⟩; simp [constUnitCLM]
    rw [ContinuousLinearMap.comp_apply, hunit]
    rfl
  have h3 := h1.hasDerivAt
  rw [h2] at h3
  exact h3

private lemma ibp_pd_M2 (R : Rot ι) {Ψ : (Option ι → ℝ) → ℝ} (hΨ : Tame Ψ)
    (θ : ℝ) (α : ι) (γ : ι ⊕ ι) :
    ∫ y, y γ * pd (some α) Ψ (affine (A2 R θ) (b2 θ) y) ∂stdG (ι ⊕ ι) =
      ∑ α' : ι, M2 R θ γ α' *
        ∫ y, pd (some α') (pd (some α) Ψ) (affine (A2 R θ) (b2 θ) y) ∂stdG (ι ⊕ ι) := by
  have hα : Tame (pd (some α) Ψ) := hΨ.pd (some α)
  have hh : Tame (fun y => pd (some α) Ψ (affine (A2 R θ) (b2 θ) y)) :=
    hα.comp_affine (A2 R θ) (b2 θ)
  rw [← hh.ibp γ]
  have hpd : (fun y => pd γ (fun y => pd (some α) Ψ (affine (A2 R θ) (b2 θ) y)) y) =
      fun y => ∑ α' : ι, M2 R θ γ α' *
        pd (some α') (pd (some α) Ψ) (affine (A2 R θ) (b2 θ) y) := by
    ext y
    rw [pd_comp_affine (hα 1).1 (A2 R θ) (b2 θ) γ y, Fintype.sum_option]
    simp [A2]
  rw [hpd, integral_finset_sum Finset.univ fun α' _ =>
    Tame.integrable ((Tame.comp_affine (hα.pd (some α')) (A2 R θ) (b2 θ)).const_mul _)]
  exact Finset.sum_congr rfl fun α' _ => integral_const_mul _ _

private lemma D_symm (R : Rot ι) (α α' : ι) : R.D α' α = R.D α α' := by
  simp only [Rot.D]
  congr 1 <;> refine Finset.sum_congr rfl fun β _ => mul_comm _ _

private lemma tame_heatOp (R : Rot ι) {Ψ : (Option ι → ℝ) → ℝ} (hΨ : Tame Ψ) :
    Tame (R.heatOp Ψ) := by
  have hom : Tame (Rot.om (ι := ι)) :=
    (tame_sin_coord (none : Option ι)).mul (tame_cos_coord (none : Option ι))
  have hlap : Tame (R.lap Ψ) :=
    Reg.sum Finset.univ fun α _ =>
      Reg.sum Finset.univ fun α' _ =>
        ((hΨ.pd (some α')).pd (some α)).const_mul (R.D α α')
  exact (hΨ.pd none).add (hom.mul hlap)

theorem Rot.heat (R : Rot ι) {Ψ : (Option ι → ℝ) → ℝ} (hΨ : Tame Ψ) (θ : ℝ) :
    HasDerivAt (fun θ => ∫ y, Ψ (R.at' θ y) ∂stdG ι)
      (∫ y, R.heatOp Ψ (R.at' θ y) ∂stdG ι) θ := by
  have hF_tame : Tame (FRot R Ψ) :=
    hΨ.comp_linear (tame_lRot R) (linear_lRot R)
  have huniv :
      (Finset.univ : Finset Unit).disjSum (Finset.univ : Finset (ι ⊕ ι)) = Finset.univ := by
    ext x; cases x <;> simp
  have hF_reg :
      Reg ((Finset.univ : Finset Unit).disjSum (Finset.univ : Finset (ι ⊕ ι))) (FRot R Ψ) := by
    rw [huniv]; exact hF_tame
  rcases reg_integral hF_reg with ⟨hI_reg, hI_pd⟩
  have hderiv := hasDerivAt_of_contDiff_unit (hI_reg 1).1 θ
  rw [hI_pd () (fun _ => θ)] at hderiv
  have hfun : (fun t => ∫ y, Ψ (R.at' t y) ∂stdG ι) =
      (fun t => ∫ y, FRot R Ψ (Sum.elim (fun _ : Unit => t) y) ∂stdG (ι ⊕ ι)) := by
    ext t
    rw [integral_at'_eq_M2 R (hΨ 0).1 t]
    congr 1
    ext y
    simp [FRot, lRot_elim]
  rw [hfun]
  have hval :
      ∫ y, pd (Sum.inl ()) (FRot R Ψ) (Sum.elim (fun _ : Unit => θ) y) ∂stdG (ι ⊕ ι) =
      ∫ y, R.heatOp Ψ (R.at' θ y) ∂stdG ι := by
    let p : (ι ⊕ ι → ℝ) → Option ι → ℝ := affine (A2 R θ) (b2 θ)
    let I2 : ι → ι → ℝ := fun α' α =>
      ∫ y, pd (some α') (pd (some α) Ψ) (p y) ∂stdG (ι ⊕ ι)
    have hnone_int : Integrable (fun y => pd none Ψ (p y)) (stdG (ι ⊕ ι)) :=
      Tame.integrable (Tame.comp_affine (hΨ.pd none) (A2 R θ) (b2 θ))
    have ht0 : ∀ α β : ι, Tame (fun y =>
        (-Real.sin θ * R.C₀ β α) * (y (Sum.inl β) * pd (some α) Ψ (p y))) := fun α β =>
      ((reg_coord (Finset.mem_univ (Sum.inl β))).mul
        (Tame.comp_affine (hΨ.pd (some α)) (A2 R θ) (b2 θ))).const_mul _
    have ht1 : ∀ α β : ι, Tame (fun y =>
        (Real.cos θ * R.C₁ β α) * (y (Sum.inr β) * pd (some α) Ψ (p y))) := fun α β =>
      ((reg_coord (Finset.mem_univ (Sum.inr β))).mul
        (Tame.comp_affine (hΨ.pd (some α)) (A2 R θ) (b2 θ))).const_mul _
    have hs0 : ∀ α : ι, Tame (fun y =>
        ∑ β : ι, (-Real.sin θ * R.C₀ β α) * (y (Sum.inl β) * pd (some α) Ψ (p y))) := fun α =>
      Reg.sum Finset.univ fun β _ => ht0 α β
    have hs1 : ∀ α : ι, Tame (fun y =>
        ∑ β : ι, (Real.cos θ * R.C₁ β α) * (y (Sum.inr β) * pd (some α) Ψ (p y))) := fun α =>
      Reg.sum Finset.univ fun β _ => ht1 α β
    have hαt : ∀ α : ι, Tame (fun y =>
        (∑ β : ι, (-Real.sin θ * R.C₀ β α) * (y (Sum.inl β) * pd (some α) Ψ (p y))) +
        (∑ β : ι, (Real.cos θ * R.C₁ β α) * (y (Sum.inr β) * pd (some α) Ψ (p y)))) := fun α =>
      (hs0 α).add (hs1 α)
    have hbigt : Tame (fun y => ∑ α : ι,
        ((∑ β : ι, (-Real.sin θ * R.C₀ β α) * (y (Sum.inl β) * pd (some α) Ψ (p y))) +
         (∑ β : ι, (Real.cos θ * R.C₁ β α) * (y (Sum.inr β) * pd (some α) Ψ (p y))))) :=
      Reg.sum Finset.univ fun α _ => hαt α
    have h2t : ∀ α α' : ι, Tame (fun y =>
        R.D α α' * pd (some α) (pd (some α') Ψ) (p y)) := fun α α' =>
      (Tame.comp_affine ((hΨ.pd (some α')).pd (some α)) (A2 R θ) (b2 θ)).const_mul (R.D α α')
    have hlap_inner : ∀ α : ι, Tame (fun y =>
        ∑ α' : ι, R.D α α' * pd (some α) (pd (some α') Ψ) (p y)) := fun α =>
      Reg.sum Finset.univ fun α' _ => h2t α α'
    have hlap_t : Tame (fun y => R.lap Ψ (p y)) :=
      Reg.sum Finset.univ fun α _ => hlap_inner α
    have h1 : (fun y => pd (Sum.inl ()) (FRot R Ψ) (Sum.elim (fun _ : Unit => θ) y)) =
        fun y => pd none Ψ (p y) +
          ∑ α : ι,
            ((∑ β : ι, (-Real.sin θ * R.C₀ β α) * (y (Sum.inl β) * pd (some α) Ψ (p y))) +
             (∑ β : ι, (Real.cos θ * R.C₁ β α) * (y (Sum.inr β) * pd (some α) Ψ (p y)))) :=
      funext (pd_FRot_elim R hΨ θ)
    rw [h1, integral_add hnone_int hbigt.integrable,
      integral_finset_sum Finset.univ fun α _ => (hαt α).integrable]
    have hinner : ∀ α : ι,
        ∫ y, ((∑ β : ι, (-Real.sin θ * R.C₀ β α) * (y (Sum.inl β) * pd (some α) Ψ (p y))) +
              (∑ β : ι, (Real.cos θ * R.C₁ β α) * (y (Sum.inr β) * pd (some α) Ψ (p y))))
          ∂stdG (ι ⊕ ι) =
        ∑ α' : ι, (Real.sin θ * Real.cos θ) * R.D α α' * I2 α' α := fun α => by
      rw [integral_add (hs0 α).integrable (hs1 α).integrable,
        integral_finset_sum Finset.univ fun β _ => (ht0 α β).integrable,
        integral_finset_sum Finset.univ fun β _ => (ht1 α β).integrable]
      have ha0 : ∀ β : ι,
          ∫ y, (-Real.sin θ * R.C₀ β α) * (y (Sum.inl β) * pd (some α) Ψ (p y)) ∂stdG (ι ⊕ ι) =
          (-Real.sin θ * R.C₀ β α) * ∑ α' : ι, (Real.cos θ * R.C₀ β α') * I2 α' α := fun β => by
        rw [integral_const_mul]
        dsimp only [p]
        rw [ibp_pd_M2 R hΨ θ α (Sum.inl β)]
        rfl
      have ha1 : ∀ β : ι,
          ∫ y, (Real.cos θ * R.C₁ β α) * (y (Sum.inr β) * pd (some α) Ψ (p y)) ∂stdG (ι ⊕ ι) =
          (Real.cos θ * R.C₁ β α) * ∑ α' : ι, (Real.sin θ * R.C₁ β α') * I2 α' α := fun β => by
        rw [integral_const_mul]
        dsimp only [p]
        rw [ibp_pd_M2 R hΨ θ α (Sum.inr β)]
        rfl
      simp_rw [ha0, ha1]
      have hsum0 :
          ∑ β : ι, (-Real.sin θ * R.C₀ β α) *
            ∑ α' : ι, (Real.cos θ * R.C₀ β α') * I2 α' α =
          ∑ α' : ι, (-(Real.sin θ * Real.cos θ) * ∑ β : ι, R.C₀ β α * R.C₀ β α') * I2 α' α := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α' _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun β _ => ?_
        ring
      have hsum1 :
          ∑ β : ι, (Real.cos θ * R.C₁ β α) *
            ∑ α' : ι, (Real.sin θ * R.C₁ β α') * I2 α' α =
          ∑ α' : ι, ((Real.sin θ * Real.cos θ) * ∑ β : ι, R.C₁ β α * R.C₁ β α') * I2 α' α := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α' _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun β _ => ?_
        ring
      rw [hsum0, hsum1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α' _ => ?_
      simp only [Rot.D]
      ring
    simp_rw [hinner]
    have hswap :
        ∑ α : ι, ∑ α' : ι, (Real.sin θ * Real.cos θ) * R.D α α' * I2 α' α =
        ∑ α : ι, ∑ α' : ι, (Real.sin θ * Real.cos θ) * R.D α α' * I2 α α' := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun α' _ => ?_
      rw [D_symm R α α']
    have hom_eq : ∀ y, Rot.om (p y) = Real.sin θ * Real.cos θ := fun y => by
      simp [Rot.om, p, affine, A2, b2]
    have hlap_int :
        ∑ α : ι, ∑ α' : ι, (Real.sin θ * Real.cos θ) * R.D α α' * I2 α α' =
        ∫ y, Rot.om (p y) * R.lap Ψ (p y) ∂stdG (ι ⊕ ι) := by
      simp_rw [hom_eq]
      rw [integral_const_mul]
      have hlap_expand : ∫ y, R.lap Ψ (p y) ∂stdG (ι ⊕ ι) =
          ∑ α : ι, ∑ α' : ι, R.D α α' * I2 α α' := by
        change ∫ y, ∑ α : ι, ∑ α' : ι,
            R.D α α' * pd (some α) (pd (some α') Ψ) (p y) ∂stdG (ι ⊕ ι) = _
        rw [integral_finset_sum Finset.univ fun α _ => (hlap_inner α).integrable]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [integral_finset_sum Finset.univ fun α' _ => (h2t α α').integrable]
        exact Finset.sum_congr rfl fun α' _ => integral_const_mul _ _
      rw [hlap_expand, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α' _ => ?_
      ring
    have hom_lap_int : Integrable (fun y => Rot.om (p y) * R.lap Ψ (p y)) (stdG (ι ⊕ ι)) := by
      have heq : (fun y => Rot.om (p y) * R.lap Ψ (p y)) =
          fun y => (Real.sin θ * Real.cos θ) * R.lap Ψ (p y) := by
        ext y; rw [hom_eq]
      rw [heq]
      exact Tame.integrable (hlap_t.const_mul (Real.sin θ * Real.cos θ))
    rw [hswap, hlap_int, ← integral_add hnone_int hom_lap_int,
      integral_at'_eq_M2 R (tame_heatOp R hΨ 0).1 θ]
    congr 1
    ext y
    simp only [Rot.heatOp, p, affine_A2_b2]
  rw [← hval]
  exact hderiv

end SpinGlass
