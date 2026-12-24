-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.Regular

/-! Closure properties of regular functions. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass

private lemma clm_sum_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {σ : Type*} [DecidableEq σ]
    (s : Finset σ) (L : σ → E →L[ℝ] F) (v : E) :
    (∑ i ∈ s, L i) v = ∑ i ∈ s, L i v := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma contDiff_finset_sum {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {σ : Type*} [DecidableEq σ]
    {n : ℕ} (s : Finset σ) (g : σ → E → F) (h : ∀ i ∈ s, ContDiff ℝ n (g i)) :
    ContDiff ℝ n (fun x => ∑ i ∈ s, g i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const : ContDiff ℝ n (fun _ : E => (0 : F)))
  | @insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, g i x) = fun x => g a x + ∑ i ∈ s, g i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {W : Finset ι} {f g : (ι → ℝ) → ℝ}

private lemma pi_eq_sum_single (v : ι → ℝ) : v = ∑ α : ι, v α • Pi.single α (1 : ℝ) := by
  ext α
  simp [Finset.sum_apply, Pi.single_apply, mul_ite]

private lemma fderiv_eq_sum_pd (f : (ι → ℝ) → ℝ) (y : ι → ℝ) :
    fderiv ℝ f y = ∑ α : ι, pd α f y • (ContinuousLinearMap.proj α : (ι → ℝ) →L[ℝ] ℝ) := by
  ext v
  rw [clm_sum_apply]
  conv_lhs => rw [pi_eq_sum_single v]
  simp only [pd, map_sum, map_smul, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun α _ => mul_comm _ _

private lemma pd_add_aux (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (α : ι) (y : ι → ℝ) :
    pd α (fun y => f y + g y) y = pd α f y + pd α g y := by
  have hfd : HasFDerivAt f (fderiv ℝ f y) y := (hf.differentiable (by simp) y).hasFDerivAt
  have hgd : HasFDerivAt g (fderiv ℝ g y) y := (hg.differentiable (by simp) y).hasFDerivAt
  have hadd : fderiv ℝ (fun y => f y + g y) y = fderiv ℝ (f + g) y := rfl
  rw [pd, hadd, (hfd.add hgd).fderiv]
  simp [pd]

private lemma pd_mul_aux (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (α : ι) (y : ι → ℝ) :
    pd α (fun y => f y * g y) y = pd α f y * g y + f y * pd α g y := by
  have hfd : HasFDerivAt f (fderiv ℝ f y) y := (hf.differentiable (by simp) y).hasFDerivAt
  have hgd : HasFDerivAt g (fderiv ℝ g y) y := (hg.differentiable (by simp) y).hasFDerivAt
  have hmul : fderiv ℝ (fun y => f y * g y) y = fderiv ℝ (f * g) y := rfl
  rw [pd, hmul, (hfd.mul hgd).fderiv]
  simp [pd] <;> ring

private lemma pd_coord_aux (α β : ι) (y : ι → ℝ) :
    pd α (fun y => y β) y = if α = β then 1 else 0 := by
  have h : HasFDerivAt (fun y : ι → ℝ => y β) (ContinuousLinearMap.proj β) y :=
    (ContinuousLinearMap.proj β : (ι → ℝ) →L[ℝ] ℝ).hasFDerivAt
  by_cases hαβ : α = β
  · subst hαβ; simp [pd, h.fderiv]
  · simp [pd, h.fderiv, Pi.single_eq_of_ne (Ne.symm hαβ), hαβ]

private lemma grow_nonneg {C : ℝ}
    (hC : ∀ y : ι → ℝ, |f y| ≤ C * Real.exp (C * ∑ α ∈ W, |y α|)) : 0 ≤ C := by
  have h0 := hC 0
  simp at h0
  exact le_trans (abs_nonneg _) h0

private lemma grow_mono {W' : Finset ι} (h : W ⊆ W') (hf : Grow W f) : Grow W' f := by
  rcases hf with ⟨C, hC⟩
  have h0 : 0 ≤ C := grow_nonneg hC
  refine ⟨C, fun y => le_trans (hC y) ?_⟩
  apply mul_le_mul_of_nonneg_left _ h0
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ h0
  exact Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => abs_nonneg _

private lemma grow_const (c : ℝ) : Grow W (fun _ => c) := by
  refine ⟨|c|, fun y => ?_⟩
  have hS : 0 ≤ ∑ α ∈ W, |y α| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 : 1 ≤ Real.exp (|c| * ∑ α ∈ W, |y α|) :=
    Real.one_le_exp (mul_nonneg (abs_nonneg c) hS)
  simpa using mul_le_mul_of_nonneg_left h1 (abs_nonneg c)

private lemma grow_coord {α : ι} (h : α ∈ W) : Grow W (fun y => y α) := by
  refine ⟨1, fun y => ?_⟩
  have hle : |y α| ≤ ∑ β ∈ W, |y β| :=
    Finset.single_le_sum (fun β _ => abs_nonneg (y β)) h
  have hexp : (∑ β ∈ W, |y β|) + 1 ≤ Real.exp (∑ β ∈ W, |y β|) :=
    Real.add_one_le_exp _
  simp only [one_mul]
  linarith

private lemma grow_add (hf : Grow W f) (hg : Grow W g) : Grow W (fun y => f y + g y) := by
  rcases hf with ⟨C1, hC1⟩
  rcases hg with ⟨C2, hC2⟩
  have h1 : 0 ≤ C1 := grow_nonneg hC1
  have h2 : 0 ≤ C2 := grow_nonneg hC2
  refine ⟨C1 + C2, fun y => ?_⟩
  set S : ℝ := ∑ α ∈ W, |y α|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1e : C1 * Real.exp (C1 * S) ≤ C1 * Real.exp ((C1 + C2) * S) :=
    mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hS)) h1
  have h2e : C2 * Real.exp (C2 * S) ≤ C2 * Real.exp ((C1 + C2) * S) :=
    mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hS)) h2
  calc |f y + g y|
      ≤ |f y| + |g y| := abs_add_le (f y) (g y)
    _ ≤ C1 * Real.exp (C1 * S) + C2 * Real.exp (C2 * S) := add_le_add (hC1 y) (hC2 y)
    _ ≤ C1 * Real.exp ((C1 + C2) * S) + C2 * Real.exp ((C1 + C2) * S) := add_le_add h1e h2e
    _ = (C1 + C2) * Real.exp ((C1 + C2) * S) := by ring

private lemma grow_mul (hf : Grow W f) (hg : Grow W g) : Grow W (fun y => f y * g y) := by
  rcases hf with ⟨C1, hC1⟩
  rcases hg with ⟨C2, hC2⟩
  have h1 : 0 ≤ C1 := grow_nonneg hC1
  have h2 : 0 ≤ C2 := grow_nonneg hC2
  have h12 : 0 ≤ C1 * C2 := mul_nonneg h1 h2
  refine ⟨C1 * C2 + C1 + C2, fun y => ?_⟩
  set S : ℝ := ∑ α ∈ W, |y α|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  calc |f y * g y|
      = |f y| * |g y| := abs_mul (f y) (g y)
    _ ≤ (C1 * Real.exp (C1 * S)) * (C2 * Real.exp (C2 * S)) :=
        mul_le_mul (hC1 y) (hC2 y) (abs_nonneg _) (mul_nonneg h1 (Real.exp_pos _).le)
    _ = (C1 * C2) * Real.exp ((C1 + C2) * S) := by
        rw [show (C1 + C2) * S = C1 * S + C2 * S by ring, Real.exp_add]; ring
    _ ≤ (C1 * C2 + C1 + C2) * Real.exp ((C1 * C2 + C1 + C2) * S) :=
        mul_le_mul (by linarith)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hS))
          (Real.exp_pos _).le (by linarith)

private lemma regN_of_succ : ∀ n (f : (ι → ℝ) → ℝ), RegN W (n + 1) f → RegN W n f
  | 0, _, ⟨hcd, hg, _⟩ => ⟨hcd.continuous, hg⟩
  | n + 1, _, ⟨hcd, hg, hpd⟩ => ⟨hcd, hg, fun α => regN_of_succ n _ (hpd α)⟩

private lemma regN_mono {W' : Finset ι} (h : W ⊆ W') :
    ∀ n (f : (ι → ℝ) → ℝ), RegN W n f → RegN W' n f
  | 0, _, ⟨hc, hg⟩ => ⟨hc, grow_mono h hg⟩
  | n + 1, _, ⟨hcd, hg, hpd⟩ => ⟨hcd, grow_mono h hg, fun α => regN_mono h n _ (hpd α)⟩

private lemma regN_const : ∀ n (c : ℝ), RegN W n (fun _ => c)
  | 0, c => ⟨continuous_const, grow_const c⟩
  | n + 1, c => ⟨contDiff_const, grow_const c, fun α => by
      have hpd : pd α (fun _ : ι → ℝ => c) = fun _ => 0 := by
        ext y; simp [pd, (hasFDerivAt_const c y).fderiv]
      rw [hpd]
      exact regN_const n 0⟩

private lemma regN_add :
    ∀ n (f g : (ι → ℝ) → ℝ), RegN W n f → RegN W n g → RegN W n (fun y => f y + g y)
  | 0, _, _, ⟨hcf, hgf⟩, ⟨hcg, hgg⟩ => ⟨hcf.add hcg, grow_add hgf hgg⟩
  | n + 1, f, g, ⟨hcf, hgf, hpf⟩, ⟨hcg, hgg, hpg⟩ =>
      ⟨hcf.add hcg, grow_add hgf hgg, fun α => by
        have hpd : pd α (fun y => f y + g y) = fun y => pd α f y + pd α g y :=
          funext fun y => pd_add_aux hcf hcg α y
        rw [hpd]
        exact regN_add n _ _ (hpf α) (hpg α)⟩

private lemma regN_mul :
    ∀ n (f g : (ι → ℝ) → ℝ), RegN W n f → RegN W n g → RegN W n (fun y => f y * g y)
  | 0, _, _, ⟨hcf, hgf⟩, ⟨hcg, hgg⟩ => ⟨hcf.mul hcg, grow_mul hgf hgg⟩
  | n + 1, f, g, hf, hg => by
      rcases hf with ⟨hcf, hgf, hpf⟩
      rcases hg with ⟨hcg, hgg, hpg⟩
      refine ⟨hcf.mul hcg, grow_mul hgf hgg, fun α => ?_⟩
      have hpd : pd α (fun y => f y * g y) = fun y => pd α f y * g y + f y * pd α g y :=
        funext fun y => pd_mul_aux hcf hcg α y
      rw [hpd]
      exact regN_add n _ _
        (regN_mul n _ _ (hpf α) (regN_of_succ n g ⟨hcg, hgg, hpg⟩))
        (regN_mul n _ _ (regN_of_succ n f ⟨hcf, hgf, hpf⟩) (hpg α))

theorem Reg.contDiff (hf : Reg W f) (n : ℕ) : ContDiff ℝ n f := by
  induction n generalizing f with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact (hf 0).1
  | succ n ih =>
    have hdiff : Differentiable ℝ f := (hf 1).1.differentiable (by simp)
    have hfd_eq : fderiv ℝ f =
        fun y => ∑ α : ι, pd α f y • (ContinuousLinearMap.proj α : (ι → ℝ) →L[ℝ] ℝ) :=
      funext fun y => fderiv_eq_sum_pd f y
    have hfd : ContDiff ℝ n (fderiv ℝ f) := by
      rw [hfd_eq]
      exact contDiff_finset_sum Finset.univ _ fun α _ =>
        (ih fun k => (hf (k + 1)).2.2 α).smul contDiff_const
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨hdiff, fun h => False.elim ?_, hfd⟩
    clear hdiff hfd_eq hfd ih hf
    induction n with
    | zero => simp at h
    | succ k ih =>
      rw [Nat.cast_succ] at h
      simp [ih] at h

theorem Reg.grow (hf : Reg W f) : Grow W f := (hf 0).2

theorem Reg.mono {W' : Finset ι} (h : W ⊆ W') (hf : Reg W f) : Reg W' f :=
  fun n => regN_mono h n f (hf n)

theorem Reg.pd (hf : Reg W f) (α : ι) : Reg W (pd α f) :=
  fun n => (hf (n + 1)).2.2 α

theorem reg_const (c : ℝ) : Reg W (fun _ => c) :=
  fun n => regN_const n c

theorem reg_coord {α : ι} (h : α ∈ W) : Reg W (fun y => y α) := by
  intro n
  cases n with
  | zero => exact ⟨continuous_apply α, grow_coord h⟩
  | succ n =>
    refine ⟨(ContinuousLinearMap.proj α : (ι → ℝ) →L[ℝ] ℝ).contDiff, grow_coord h, fun β => ?_⟩
    have hpd : pd β (fun y : ι → ℝ => y α) = fun _ => if β = α then 1 else 0 :=
      funext fun y => pd_coord_aux β α y
    rw [hpd]
    exact regN_const n _

theorem Reg.add (hf : Reg W f) (hg : Reg W g) : Reg W (fun y => f y + g y) :=
  fun n => regN_add n f g (hf n) (hg n)

theorem Reg.sub (hf : Reg W f) (hg : Reg W g) : Reg W (fun y => f y - g y) := by
  have h : (fun y => f y - g y) = fun y => f y + (-1) * g y := by ext y; ring
  rw [h]
  exact fun n => regN_add n _ _ (hf n) (regN_mul n _ _ (regN_const n (-1)) (hg n))

theorem Reg.mul (hf : Reg W f) (hg : Reg W g) : Reg W (fun y => f y * g y) :=
  fun n => regN_mul n f g (hf n) (hg n)

theorem Reg.const_mul (hf : Reg W f) (c : ℝ) : Reg W (fun y => c * f y) :=
  (reg_const c).mul hf

theorem Reg.sum {σ : Type} (s : Finset σ) {F : σ → (ι → ℝ) → ℝ} (h : ∀ i ∈ s, Reg W (F i)) :
    Reg W (fun y => ∑ i ∈ s, F i y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using reg_const (W := W) 0
  | @insert a s ha ih =>
    have hsum : (fun y => ∑ i ∈ insert a s, F i y) = fun y => F a y + ∑ i ∈ s, F i y := by
      ext y; exact Finset.sum_insert ha
    rw [hsum]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem pd_comp_affine (hf : ContDiff ℝ 1 f) (A : κ → ι → ℝ) (b : ι → ℝ) (β : κ) (y : κ → ℝ) :
    pd β (fun y => f (affine A b y)) y = ∑ α, A β α * pd α f (affine A b y) := by
  let L : (κ → ℝ) →L[ℝ] (ι → ℝ) :=
    { toFun := fun v α => ∑ γ, A γ α * v γ
      map_add' := fun u v => by
        ext α
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        ext α
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun γ _ => by ring
      cont := continuous_pi fun α =>
        continuous_finset_sum _ fun γ _ => continuous_const.mul (continuous_apply γ) }
  have haff_eq : affine A b = fun y => b + L y := by ext y α; rfl
  have haff : HasFDerivAt (affine A b) L y := by
    rw [haff_eq]
    simpa using (hasFDerivAt_const b y).add L.hasFDerivAt
  have hfd : HasFDerivAt f (fderiv ℝ f (affine A b y)) (affine A b y) :=
    (hf.differentiable (by simp) _).hasFDerivAt
  have hcomp : HasFDerivAt (fun y => f (affine A b y)) ((fderiv ℝ f (affine A b y)).comp L) y :=
    hfd.comp y haff
  have hLv : L (Pi.single β 1) = ∑ α : ι, A β α • Pi.single α (1 : ℝ) := by
    ext α
    change ∑ γ, A γ α * (Pi.single β 1 : κ → ℝ) γ =
      (∑ x : ι, A β x • (Pi.single x 1 : ι → ℝ)) α
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  simp only [pd, hcomp.fderiv, ContinuousLinearMap.comp_apply, hLv, map_sum, map_smul, smul_eq_mul]

theorem pd_add (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (α : ι) (y : ι → ℝ) :
    pd α (fun y => f y + g y) y = pd α f y + pd α g y :=
  pd_add_aux hf hg α y

theorem pd_mul (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (α : ι) (y : ι → ℝ) :
    pd α (fun y => f y * g y) y = pd α f y * g y + f y * pd α g y :=
  pd_mul_aux hf hg α y

theorem pd_exp (hf : ContDiff ℝ 1 f) (α : ι) (y : ι → ℝ) :
    pd α (fun y => Real.exp (f y)) y = Real.exp (f y) * pd α f y := by
  have hfd : HasFDerivAt f (fderiv ℝ f y) y := (hf.differentiable (by simp) y).hasFDerivAt
  simp [pd, hfd.exp.fderiv] <;> ring

theorem pd_coord (α β : ι) (y : ι → ℝ) :
    pd α (fun y => y β) y = if α = β then 1 else 0 :=
  pd_coord_aux α β y

theorem pd_comm (hf : ContDiff ℝ 2 f) (α β : ι) : pd α (pd β f) = pd β (pd α f) := by
  have hf2 : ContDiff ℝ (1 + 1) f := by
    rw [one_add_one_eq_two]
    exact hf
  have h1 := contDiff_succ_iff_fderiv.1 hf2
  have hf' : ContDiff ℝ 1 (fderiv ℝ f) := h1.2.2
  funext y
  have hf'_at : DifferentiableAt ℝ (fderiv ℝ f) y := hf'.differentiable (by simp) y
  have hpd2 : ∀ a b : ι,
      pd a (pd b f) y = fderiv ℝ (fderiv ℝ f) y (Pi.single a 1) (Pi.single b 1) := by
    intro a b
    have hpd_eq : pd b f = fun z => fderiv ℝ f z (Pi.single b 1) := rfl
    have hclm := hf'_at.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single b (1 : ℝ)) y)
    rw [pd, hpd_eq, hclm.fderiv]
    simp
  rw [hpd2 α β, hpd2 β α]
  apply second_derivative_symmetric (fun z => (h1.1 z).hasFDerivAt) hf'_at.hasFDerivAt

end SpinGlass
