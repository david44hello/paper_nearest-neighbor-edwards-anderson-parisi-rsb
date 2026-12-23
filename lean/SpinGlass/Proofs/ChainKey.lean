-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.ChainSquare
public import SpinGlass.Proofs.ChainEnergy
public import SpinGlass.Proofs.ChainPolar

/-! The quadratic form on vector fields and the key inequality. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass.Chain
variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] (X : Chain ι σ)

private lemma reg_div_const {W : Finset ι} {f : (ι → ℝ) → ℝ} (hf : Reg W f) (c : ℝ) :
    Reg W (fun y => f y / c) := by
  have h : (fun y => f y / c) = (fun y => c⁻¹ * f y) := by ext y; ring
  rw [h]
  exact hf.const_mul c⁻¹

private lemma contDiff_finset_sum {κ : Type} (s : Finset κ) (F : κ → (ι → ℝ) → ℝ)
    (hF : ∀ i ∈ s, ContDiff ℝ 1 (F i)) : ContDiff ℝ 1 (fun y => ∑ i ∈ s, F i y) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa using (contDiff_const : ContDiff ℝ 1 (fun _ : ι → ℝ => (0 : ℝ)))
  | @insert a s ha ih =>
    have h1 : ContDiff ℝ 1 (F a) := hF a (Finset.mem_insert_self a s)
    have h2 : ContDiff ℝ 1 (fun y => ∑ i ∈ s, F i y) :=
      ih fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have hfun : (fun y => ∑ i ∈ insert a s, F i y) = (fun y => F a y + ∑ i ∈ s, F i y) := by
      ext z; exact Finset.sum_insert ha
    rw [hfun]
    exact h1.add h2

private lemma pd_const (c : ℝ) (α : ι) (y : ι → ℝ) :
    pd α (fun _ : ι → ℝ => c) y = 0 := by
  simp [pd, (hasFDerivAt_const c y).fderiv]

private lemma pd_const_mul {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (c : ℝ) (α : ι) (y : ι → ℝ) :
    pd α (fun y => c * f y) y = c * pd α f y := by
  rw [pd_mul contDiff_const hf, pd_const, zero_mul, zero_add]

private lemma pd_sub {f g : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (α : ι) (y : ι → ℝ) :
    pd α (fun y => f y - g y) y = pd α f y - pd α g y := by
  have h : (fun y => f y - g y) = (fun y => f y + (-1) * g y) := by ext y; ring
  rw [h, pd_add hf (ContDiff.mul contDiff_const hg), pd_const_mul hg]
  ring

private lemma pd_div_const {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (c : ℝ) (α : ι) (y : ι → ℝ) :
    pd α (fun y => f y / c) y = pd α f y / c := by
  have h : (fun y => f y / c) = (fun y => c⁻¹ * f y) := by ext y; ring
  rw [h, pd_const_mul hf]
  ring

private lemma pd_sum {κ : Type} (s : Finset κ) (F : κ → (ι → ℝ) → ℝ)
    (hF : ∀ i ∈ s, ContDiff ℝ 1 (F i)) (α : ι) (y : ι → ℝ) :
    pd α (fun y => ∑ i ∈ s, F i y) y = ∑ i ∈ s, pd α (F i) y := by
  classical
  induction s using Finset.induction with
  | empty => simpa using pd_const (0 : ℝ) α y
  | @insert a s ha ih =>
    have h1 : ContDiff ℝ 1 (F a) := hF a (Finset.mem_insert_self a s)
    have h2 : ContDiff ℝ 1 (fun y => ∑ i ∈ s, F i y) :=
      contDiff_finset_sum s F fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have hfun : (fun y => ∑ i ∈ insert a s, F i y) = (fun y => F a y + ∑ i ∈ s, F i y) := by
      ext z; exact Finset.sum_insert ha
    rw [hfun, pd_add h1 h2, Finset.sum_insert ha, ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]

private lemma tame_pd_g {i : ℕ} (hi : i < X.L) (α : ι) : Tame (pd α (X.g i)) :=
  ((X.mild i hi).2 α).mono (Finset.empty_subset _)

private lemma tame_B {i : ℕ} (hi : i < X.L) (α β : ι) : Tame (X.B i α β) :=
  (((X.mild i hi).2 β).pd α).mono (Finset.empty_subset _)

private lemma tameS_P {v : ι → Fn ι σ} (hv : ∀ α, TameS (v α)) {i : ℕ} (hi : i < X.L) (α : ι) :
    TameS (X.P i v α) := by
  intro s
  change Tame (fun y => if X.lev α ≤ i then X.cond i (v α) y else 0)
  by_cases hα : X.lev α ≤ i
  · simpa [hα] using X.cond_tame hi (hv α)
  · simpa [hα] using (reg_const (W := Finset.univ) (0 : ℝ))

private lemma tame_cov {v : ι → Fn ι σ} (hv : ∀ α, TameS (v α)) {i : ℕ} (hi : i < X.L) (α β : ι) :
    Tame (X.cov i v α β) := by
  change Tame (fun y => if X.lev α ≤ i ∧ X.lev β ≤ i then
    X.cond i (fun s y => v α s y * X.p β s y) y - X.cond i (v α) y * X.cond i (X.p β) y else 0)
  by_cases h : X.lev α ≤ i ∧ X.lev β ≤ i
  · simpa [h] using (X.cond_tame hi fun s => (hv α s).mul (X.tame_p β s)).sub
      ((X.cond_tame hi (hv α)).mul (X.cond_tame hi (X.tame_p β)))
  · simpa [h] using (reg_const (W := Finset.univ) (0 : ℝ))

private lemma E_zero : X.E (fun _ _ => 0) = 0 := by
  simp [E]

private lemma E_neg (b : Fn ι σ) : X.E (fun s y => -b s y) = -X.E b := by
  unfold E
  simp_rw [mul_neg, integral_neg, Finset.sum_neg_distrib]

private lemma E_const_mul (c : ℝ) (b : Fn ι σ) :
    X.E (fun s y => c * b s y) = c * X.E b := by
  unfold E
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : (fun y => Real.exp (X.J s y) * (c * b s y)) =
      fun y => c * (Real.exp (X.J s y) * b s y) := by ext y; ring
  rw [h, integral_const_mul]

private lemma E_add {b b' : Fn ι σ} (hb : TameS b) (hb' : TameS b') :
    X.E (fun s y => b s y + b' s y) = X.E b + X.E b' := by
  unfold E
  simp_rw [mul_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ =>
    integral_add (X.integrable_E hb s) (X.integrable_E hb' s)

private lemma E_sub {b b' : Fn ι σ} (hb : TameS b) (hb' : TameS b') :
    X.E (fun s y => b s y - b' s y) = X.E b - X.E b' := by
  unfold E
  simp_rw [mul_sub]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ =>
    integral_sub (X.integrable_E hb s) (X.integrable_E hb' s)

private lemma E_sum {κ : Type} (t : Finset κ) (F : κ → Fn ι σ) (hF : ∀ k ∈ t, TameS (F k)) :
    X.E (fun s y => ∑ k ∈ t, F k s y) = ∑ k ∈ t, X.E (F k) := by
  classical
  induction t using Finset.induction with
  | empty => simpa using X.E_zero
  | @insert a t ha ih =>
    have h1 : TameS (F a) := hF a (Finset.mem_insert_self a t)
    have h2 : TameS (fun s y => ∑ k ∈ t, F k s y) := fun s =>
      Reg.sum t fun k hk => hF k (Finset.mem_insert_of_mem hk) s
    have hfun : (fun s y => ∑ k ∈ insert a t, F k s y) =
        fun s y => F a s y + ∑ k ∈ t, F k s y := by
      ext s y; exact Finset.sum_insert ha
    rw [hfun, X.E_add h1 h2, Finset.sum_insert ha,
      ih fun k hk => hF k (Finset.mem_insert_of_mem hk)]

private lemma E_sum₂ {κ₁ κ₂ : Type} [Fintype κ₁] [Fintype κ₂]
    (F : κ₁ → κ₂ → Fn ι σ) (hF : ∀ a b, TameS (F a b)) :
    X.E (fun s y => ∑ a, ∑ b, F a b s y) = ∑ a, ∑ b, X.E (F a b) := by
  have h1 : ∀ a ∈ (Finset.univ : Finset κ₁), TameS (fun s y => ∑ b, F a b s y) :=
    fun a _ s => Reg.sum Finset.univ fun b _ => hF a b s
  rw [X.E_sum Finset.univ (fun a s y => ∑ b, F a b s y) h1]
  refine Finset.sum_congr rfl fun a _ =>
    X.E_sum Finset.univ (fun b => F a b) fun b _ => hF a b

private lemma E_sum₃ {κ₁ κ₂ κ₃ : Type} [Fintype κ₁] [Fintype κ₂] [Fintype κ₃]
    (F : κ₁ → κ₂ → κ₃ → Fn ι σ) (hF : ∀ a b c, TameS (F a b c)) :
    X.E (fun s y => ∑ a, ∑ b, ∑ c, F a b c s y) = ∑ a, ∑ b, ∑ c, X.E (F a b c) := by
  have h1 : ∀ a ∈ (Finset.univ : Finset κ₁), TameS (fun s y => ∑ b, ∑ c, F a b c s y) :=
    fun a _ s => Reg.sum Finset.univ fun b _ => Reg.sum Finset.univ fun c _ => hF a b c s
  rw [X.E_sum Finset.univ (fun a s y => ∑ b, ∑ c, F a b c s y) h1]
  refine Finset.sum_congr rfl fun a _ =>
    X.E_sum₂ (fun b c => F a b c) fun b c => hF a b c

private lemma E_nonneg {b : Fn ι σ} (hb : ∀ s y, 0 ≤ b s y) : 0 ≤ X.E b := by
  unfold E
  exact Finset.sum_nonneg fun s _ =>
    integral_nonneg fun y => mul_nonneg (Real.exp_nonneg _) (hb s y)

private lemma B_symm {i : ℕ} (hi : i < X.L) (α β : ι) (y : ι → ℝ) :
    X.B i α β y = X.B i β α y := by
  unfold B
  rw [pd_comm ((X.mild i hi).contDiff 2) α β]

private lemma B_eq_zero_of_gt_right {i : ℕ} (hi : i < X.L) (α β : ι) (hβ : i < X.lev β)
    (y : ι → ℝ) : X.B i α β y = 0 := by
  unfold B
  have h : pd β (X.g i) = fun _ => 0 := funext fun z => X.pd_g_later hi β hβ z
  rw [h, pd_const]

private lemma B_eq_zero_of_gt_left {i : ℕ} (hi : i < X.L) (α β : ι) (hα : i < X.lev α)
    (y : ι → ℝ) : X.B i α β y = 0 := by
  rw [X.B_symm hi α β y]
  exact X.B_eq_zero_of_gt_right hi β α hα y

private lemma pd_prefix_only {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) {i : ℕ}
    (hpre : ∀ y z, (∀ γ, X.lev γ ≤ i → y γ = z γ) → f y = f z)
    (α : ι) (y z : ι → ℝ) (hyz : ∀ γ, X.lev γ ≤ i → y γ = z γ) :
    pd α f y = pd α f z := by
  let I : ι → ι → ℝ := fun β γ => if β = γ then 1 else 0
  have haff : ∀ u γ, affine I (z - y) u γ = z γ - y γ + u γ := by
    intro u γ; simp [affine, I]
  have hfun : (fun u => f (affine I (z - y) u)) = f := by
    ext u
    refine hpre _ _ fun γ hγ => ?_
    rw [haff, hyz γ hγ]
    ring
  have hat : affine I (z - y) y = z := by
    ext γ; rw [haff]; ring
  have h := pd_comp_affine hf I (z - y) α y
  rw [hfun, hat] at h
  simpa [I] using h

private lemma pd_g_prefix {i : ℕ} (hi : i < X.L) (α : ι) (y z : ι → ℝ)
    (hyz : ∀ γ, X.lev γ ≤ i → y γ = z γ) : pd α (X.g i) y = pd α (X.g i) z :=
  X.pd_prefix_only (X.mild i hi).1 (X.prefix_only i hi) α y z hyz

private lemma B_prefix {i : ℕ} (hi : i < X.L) (α β : ι) (y z : ι → ℝ)
    (hyz : ∀ γ, X.lev γ ≤ i → y γ = z γ) : X.B i α β y = X.B i α β z :=
  X.pd_prefix_only (((X.mild i hi).2 β).contDiff 1) (X.pd_g_prefix hi β) α y z hyz

private lemma p_eq (β : ι) (s : σ) (y : ι → ℝ) :
    X.p β s y = X.slope s β - ∑ i ∈ Finset.range X.L, X.c i * pd β (X.g i) y := by
  have hJ : X.J s = fun z => (X.base s + ∑ γ, X.slope s γ * z γ) -
      ∑ i ∈ Finset.range X.L, X.c i * X.g i z := by
    ext z
    exact X.J_eq s z
  have hlin : ContDiff ℝ 1 (fun z : ι → ℝ => ∑ γ, X.slope s γ * z γ) :=
    contDiff_finset_sum Finset.univ (fun γ z => X.slope s γ * z γ) fun γ _ =>
      ContDiff.mul contDiff_const ((reg_coord (W := Finset.univ) (Finset.mem_univ γ)).contDiff 1)
  have h1 : ContDiff ℝ 1 (fun z : ι → ℝ => X.base s + ∑ γ, X.slope s γ * z γ) :=
    ContDiff.add contDiff_const hlin
  have h2 : ContDiff ℝ 1 (fun z : ι → ℝ => ∑ i ∈ Finset.range X.L, X.c i * X.g i z) :=
    contDiff_finset_sum (Finset.range X.L) (fun i z => X.c i * X.g i z) fun i hi =>
      ContDiff.mul contDiff_const (X.mild i (Finset.mem_range.mp hi)).1
  show pd β (X.J s) y = _
  rw [hJ, pd_sub h1 h2, pd_add contDiff_const hlin, pd_const, zero_add]
  rw [pd_sum Finset.univ (fun γ z => X.slope s γ * z γ) (fun γ _ =>
    ContDiff.mul contDiff_const ((reg_coord (W := Finset.univ) (Finset.mem_univ γ)).contDiff 1))]
  rw [pd_sum (Finset.range X.L) (fun i z => X.c i * X.g i z) (fun i hi =>
    ContDiff.mul contDiff_const (X.mild i (Finset.mem_range.mp hi)).1)]
  congr 1
  · trans (∑ γ, X.slope s γ * (if β = γ then 1 else 0))
    · refine Finset.sum_congr rfl fun γ _ => ?_
      rw [pd_const_mul ((reg_coord (W := Finset.univ) (Finset.mem_univ γ)).contDiff 1), pd_coord]
    · simp
  · refine Finset.sum_congr rfl fun i hi => ?_
    exact pd_const_mul (X.mild i (Finset.mem_range.mp hi)).1 (X.c i) β y

private lemma pd_p (α β : ι) (s : σ) (y : ι → ℝ) :
    pd α (X.p β s) y = -X.H α β y := by
  have hp : X.p β s = fun z => X.slope s β - ∑ i ∈ Finset.range X.L, X.c i * pd β (X.g i) z := by
    ext z; exact X.p_eq β s z
  have hsum : ContDiff ℝ 1 (fun z : ι → ℝ => ∑ i ∈ Finset.range X.L, X.c i * pd β (X.g i) z) :=
    contDiff_finset_sum (Finset.range X.L) (fun i z => X.c i * pd β (X.g i) z) fun i hi =>
      ContDiff.mul contDiff_const ((X.tame_pd_g (Finset.mem_range.mp hi) β).contDiff 1)
  rw [hp, pd_sub contDiff_const hsum, pd_const, zero_sub]
  rw [pd_sum (Finset.range X.L) (fun i z => X.c i * pd β (X.g i) z) (fun i hi =>
    ContDiff.mul contDiff_const ((X.tame_pd_g (Finset.mem_range.mp hi) β).contDiff 1))]
  unfold H B
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  exact pd_const_mul ((X.tame_pd_g (Finset.mem_range.mp hi) β).contDiff 1) (X.c i) α y

private lemma pd_quad (A : X.Direction) (u : ι → (ι → ℝ) → ℝ)
    (hu : ∀ β, ContDiff ℝ 1 (u β)) (α : ι) (y : ι → ℝ) :
    pd α (fun z => ∑ β, ∑ β', A.A β β' * u β z * u β' z) y =
      2 * ∑ β, ∑ β', pd α (u β) y * A.A β β' * u β' y := by
  have hterm : ∀ β β', ContDiff ℝ 1 (fun z => A.A β β' * u β z * u β' z) := fun β β' =>
    ContDiff.mul (ContDiff.mul contDiff_const (hu β)) (hu β')
  have hinner : ∀ β, ContDiff ℝ 1 (fun z => ∑ β', A.A β β' * u β z * u β' z) := fun β =>
    contDiff_finset_sum Finset.univ (fun β' z => A.A β β' * u β z * u β' z) fun β' _ => hterm β β'
  rw [pd_sum Finset.univ (fun β z => ∑ β', A.A β β' * u β z * u β' z) (fun β _ => hinner β)]
  have hstep : ∀ β, pd α (fun z => ∑ β', A.A β β' * u β z * u β' z) y =
      (∑ β', pd α (u β) y * A.A β β' * u β' y) +
      (∑ β', A.A β β' * u β y * pd α (u β') y) := by
    intro β
    rw [pd_sum Finset.univ (fun β' z => A.A β β' * u β z * u β' z) (fun β' _ => hterm β β'),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β' _ => ?_
    rw [pd_mul (ContDiff.mul contDiff_const (hu β)) (hu β'), pd_const_mul (hu β)]
    ring
  simp_rw [hstep, Finset.sum_add_distrib]
  have hswap : (∑ β, ∑ β', A.A β β' * u β y * pd α (u β') y) =
      ∑ β, ∑ β', pd α (u β) y * A.A β β' * u β' y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun β' _ => ?_
    rw [A.symm β' β]
    ring
  rw [hswap]
  ring

private lemma pd_U (A : X.Direction) (α : ι) (s : σ) (y : ι → ℝ) :
    pd α (A.U s) y = -∑ i ∈ Finset.range X.L, X.c i *
      ∑ β, ∑ β', X.B i α β y * A.A β β' * (X.p β' s y - pd β' (X.g i) y) := by
  have h1 : ContDiff ℝ 1 (fun z => ∑ β, ∑ β', A.A β β' * X.p β s z * X.p β' s z) :=
    contDiff_finset_sum Finset.univ _ fun β _ =>
      contDiff_finset_sum Finset.univ _ fun β' _ =>
        ContDiff.mul (ContDiff.mul contDiff_const ((X.tame_p β s).contDiff 1))
          ((X.tame_p β' s).contDiff 1)
  have h2i : ∀ i ∈ Finset.range X.L, ContDiff ℝ 1 (fun z =>
      X.c i * ∑ β, ∑ β', A.A β β' * pd β (X.g i) z * pd β' (X.g i) z) := fun i hi =>
    ContDiff.mul contDiff_const <|
      contDiff_finset_sum Finset.univ _ fun β _ =>
        contDiff_finset_sum Finset.univ _ fun β' _ =>
          ContDiff.mul
            (ContDiff.mul contDiff_const ((X.tame_pd_g (Finset.mem_range.mp hi) β).contDiff 1))
            ((X.tame_pd_g (Finset.mem_range.mp hi) β').contDiff 1)
  have h2 : ContDiff ℝ 1 (fun z => ∑ i ∈ Finset.range X.L, X.c i *
      ∑ β, ∑ β', A.A β β' * pd β (X.g i) z * pd β' (X.g i) z) :=
    contDiff_finset_sum (Finset.range X.L) _ h2i
  show pd α (fun z => ((∑ β, ∑ β', A.A β β' * X.p β s z * X.p β' s z) +
    ∑ i ∈ Finset.range X.L, X.c i *
      ∑ β, ∑ β', A.A β β' * pd β (X.g i) z * pd β' (X.g i) z) / 2) y = _
  rw [pd_div_const (h1.add h2), pd_add h1 h2]
  rw [X.pd_quad A (fun β => X.p β s) (fun β => (X.tame_p β s).contDiff 1) α y]
  rw [pd_sum (Finset.range X.L) _ h2i]
  have h2eval : (∑ i ∈ Finset.range X.L,
      pd α (fun z => X.c i * ∑ β, ∑ β', A.A β β' * pd β (X.g i) z * pd β' (X.g i) z) y) =
      2 * ∑ i ∈ Finset.range X.L, X.c i *
        ∑ β, ∑ β', X.B i α β y * A.A β β' * pd β' (X.g i) y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have hq : ContDiff ℝ 1 (fun z => ∑ β, ∑ β', A.A β β' * pd β (X.g i) z * pd β' (X.g i) z) :=
      contDiff_finset_sum Finset.univ _ fun β _ =>
        contDiff_finset_sum Finset.univ _ fun β' _ =>
          ContDiff.mul (ContDiff.mul contDiff_const ((X.tame_pd_g hi' β).contDiff 1))
            ((X.tame_pd_g hi' β').contDiff 1)
    rw [pd_const_mul hq, X.pd_quad A (fun β => pd β (X.g i))
      (fun β => (X.tame_pd_g hi' β).contDiff 1) α y]
    unfold B
    ring
  rw [h2eval]
  have h1eval : (∑ β, ∑ β', pd α (X.p β s) y * A.A β β' * X.p β' s y) =
      -∑ i ∈ Finset.range X.L, X.c i *
        ∑ β, ∑ β', X.B i α β y * A.A β β' * X.p β' s y := by
    calc (∑ β, ∑ β', pd α (X.p β s) y * A.A β β' * X.p β' s y)
        = ∑ β, ∑ β', -(∑ i ∈ Finset.range X.L, X.c i * X.B i α β y * A.A β β' * X.p β' s y) := by
          refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun β' _ => ?_
          rw [X.pd_p, H, neg_mul, neg_mul, Finset.sum_mul, Finset.sum_mul]
      _ = -∑ β, ∑ β', ∑ i ∈ Finset.range X.L, X.c i * X.B i α β y * A.A β β' * X.p β' s y := by
          simp_rw [Finset.sum_neg_distrib]
      _ = -∑ i ∈ Finset.range X.L, ∑ β, ∑ β', X.c i * X.B i α β y * A.A β β' * X.p β' s y := by
          congr 1
          calc (∑ β, ∑ β', ∑ i ∈ Finset.range X.L, X.c i * X.B i α β y * A.A β β' * X.p β' s y)
              = ∑ β, ∑ i ∈ Finset.range X.L, ∑ β', X.c i * X.B i α β y * A.A β β' * X.p β' s y := by
                refine Finset.sum_congr rfl fun β _ => Finset.sum_comm
            _ = ∑ i ∈ Finset.range X.L, ∑ β, ∑ β', X.c i * X.B i α β y * A.A β β' * X.p β' s y :=
                Finset.sum_comm
      _ = -∑ i ∈ Finset.range X.L, X.c i *
            ∑ β, ∑ β', X.B i α β y * A.A β β' * X.p β' s y := by
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun β' _ => by ring
  rw [h1eval]
  have hcomb : (2 * -∑ i ∈ Finset.range X.L, X.c i *
        ∑ β, ∑ β', X.B i α β y * A.A β β' * X.p β' s y +
      2 * ∑ i ∈ Finset.range X.L, X.c i *
        ∑ β, ∑ β', X.B i α β y * A.A β β' * pd β' (X.g i) y) / 2 =
      -∑ i ∈ Finset.range X.L, X.c i *
        ((∑ β, ∑ β', X.B i α β y * A.A β β' * X.p β' s y) -
         (∑ β, ∑ β', X.B i α β y * A.A β β' * pd β' (X.g i) y)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hcomb]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]

private lemma E_cross_term (A : X.Direction) {v : ι → Fn ι σ} (hv : ∀ α, TameS (v α))
    {i : ℕ} (hi : i < X.L) (α β β' : ι) :
    X.E (fun s y => v α s y * X.B i α β y * A.A β β' * (X.p β' s y - pd β' (X.g i) y)) =
      X.E (fun _ y => X.cov i v α β' y * A.A β' β * X.B i β α y) := by
  by_cases hα : X.lev α ≤ i
  · by_cases hβ : X.lev β ≤ i
    · by_cases hblk : X.lev β = X.lev β'
      · have hβ' : X.lev β' ≤ i := hblk ▸ hβ
        have hb : TameS (fun s y => v α s y * X.B i α β y * A.A β β' *
            (X.p β' s y - pd β' (X.g i) y)) := fun s =>
          ((((hv α s).mul (X.tame_B hi α β)).mul (reg_const (A.A β β'))).mul
            ((X.tame_p β' s).sub (X.tame_pd_g hi β')))
        rw [← X.E_cond hi hb]
        congr 1; ext s y
        have hrew : (fun s' z => v α s' z * X.B i α β z * A.A β β' *
            (X.p β' s' z - pd β' (X.g i) z)) =
            fun s' z => (X.B i α β z * A.A β β') *
              (v α s' z * X.p β' s' z + (-pd β' (X.g i) z) * v α s' z) := by
          ext s' z; ring
        rw [hrew]
        have hpre1 : ∀ z w, (∀ γ, X.lev γ ≤ i → z γ = w γ) →
            X.B i α β z * A.A β β' = X.B i α β w * A.A β β' := fun z w hzw => by
          rw [X.B_prefix hi α β z w hzw]
        rw [X.cond_pull (fun z => X.B i α β z * A.A β β') hpre1]
        have ht1 : TameS (fun s' z => v α s' z * X.p β' s' z) := fun s' =>
          (hv α s').mul (X.tame_p β' s')
        have ht2 : TameS (fun s' z => (-pd β' (X.g i) z) * v α s' z) := fun s' => by
          have hneg : (fun z => -pd β' (X.g i) z) = fun z => (-1 : ℝ) * pd β' (X.g i) z := by
            ext z; ring
          have htg : Tame (fun z => -pd β' (X.g i) z) := by
            rw [hneg]; exact (X.tame_pd_g hi β').const_mul (-1)
          exact htg.mul (hv α s')
        rw [X.cond_add ht1 ht2]
        have hpre2 : ∀ z w, (∀ γ, X.lev γ ≤ i → z γ = w γ) →
            -pd β' (X.g i) z = -pd β' (X.g i) w := fun z w hzw => by
          rw [X.pd_g_prefix hi β' z w hzw]
        rw [X.cond_pull (fun z => -pd β' (X.g i) z) hpre2, ← X.cond_score hi β' hβ' y]
        rw [cov, if_pos ⟨hα, hβ'⟩, A.symm β β', X.B_symm hi α β y]
        ring
      · have hA : A.A β β' = 0 := A.block β β' hblk
        have hA' : A.A β' β = 0 := by rw [A.symm]; exact hA
        simp [hA, hA', E]
    · have hlt : i < X.lev β := Nat.lt_of_not_ge hβ
      have hB : ∀ y, X.B i α β y = 0 := X.B_eq_zero_of_gt_right hi α β hlt
      have hB' : ∀ y, X.B i β α y = 0 := X.B_eq_zero_of_gt_left hi β α hlt
      simp [hB, hB', E]
  · have hlt : i < X.lev α := Nat.lt_of_not_ge hα
    have hB : ∀ y, X.B i α β y = 0 := X.B_eq_zero_of_gt_left hi α β hlt
    have hB' : ∀ y, X.B i β α y = 0 := X.B_eq_zero_of_gt_right hi β α hlt
    simp [hB, hB', E]

private lemma a_pos : ∀ i ≤ X.L, 0 < X.a i := by
  intro i hi
  induction i with
  | zero => exact X.pos
  | succ n ih =>
    have hn : n < X.L := Nat.lt_of_succ_le hi
    exact (ih hn.le).trans (X.inc n hn)

private lemma c_nonneg {i : ℕ} (hi : i < X.L) : 0 ≤ X.c i := by
  have h1 : 0 < X.a i := X.a_pos i hi.le
  have h2 : X.a i < X.a (i + 1) := X.inc i hi
  have h3 : 0 < X.a (i + 1) := h1.trans h2
  have heq : X.c i = (X.a (i + 1) - X.a i) / (X.a i * X.a (i + 1)) := by
    unfold c
    rw [eq_div_iff (mul_ne_zero h1.ne' h3.ne')]
    have hmul : ((X.a i)⁻¹ - (X.a (i + 1))⁻¹) * (X.a i * X.a (i + 1)) =
        ((X.a i)⁻¹ * X.a i) * X.a (i + 1) - ((X.a (i + 1))⁻¹ * X.a (i + 1)) * X.a i := by ring
    rw [hmul, inv_mul_cancel₀ h1.ne', inv_mul_cancel₀ h3.ne']
    ring
  rw [heq]
  exact div_nonneg (by linarith) (mul_nonneg h1.le h3.le)

private lemma E_B_mul_P {v : ι → Fn ι σ} (hv : ∀ α, TameS (v α))
    {i : ℕ} (hi : i < X.L) (α β : ι) :
    X.E (fun s y => X.B i α β y * v α s y * X.P i v β s y) =
      X.E (fun s y => X.B i α β y * X.P i v α s y * X.P i v β s y) := by
  by_cases hα : X.lev α ≤ i
  · by_cases hβ : X.lev β ≤ i
    · have hb : TameS (fun s y => X.B i α β y * v α s y * X.P i v β s y) := fun s =>
        ((X.tame_B hi α β).mul (hv α s)).mul (X.tameS_P hv hi β s)
      rw [← X.E_cond hi hb]
      congr 1; ext s y
      have hrew : (fun s' z => X.B i α β z * v α s' z * X.P i v β s' z) =
          fun s' z => (X.B i α β z * X.cond i (v β) z) * v α s' z := by
        ext s' z
        simp only [P, if_pos hβ]
        ring
      rw [hrew]
      have hpre : ∀ z w, (∀ γ, X.lev γ ≤ i → z γ = w γ) →
          X.B i α β z * X.cond i (v β) z = X.B i α β w * X.cond i (v β) w := fun z w hzw => by
        rw [X.B_prefix hi α β z w hzw, X.cond_prefix hi (v β) z w hzw]
      rw [X.cond_pull (fun z => X.B i α β z * X.cond i (v β) z) hpre]
      simp only [P, if_pos hα, if_pos hβ]
      ring
    · simp [P, hβ, E]
  · have hB : ∀ y, X.B i α β y = 0 := X.B_eq_zero_of_gt_left hi α β (Nat.lt_of_not_ge hα)
    simp [hB, E]

private lemma E_B_P_mul {v : ι → Fn ι σ} (hv : ∀ α, TameS (v α))
    {i : ℕ} (hi : i < X.L) (α β : ι) :
    X.E (fun s y => X.B i α β y * X.P i v α s y * v β s y) =
      X.E (fun s y => X.B i α β y * X.P i v α s y * X.P i v β s y) := by
  have h1 : (fun s y => X.B i α β y * X.P i v α s y * v β s y) =
      fun s y => X.B i β α y * v β s y * X.P i v α s y := by
    ext s y; rw [X.B_symm hi α β y]; ring
  have h2 : (fun s y => X.B i α β y * X.P i v α s y * X.P i v β s y) =
      fun s y => X.B i β α y * X.P i v β s y * X.P i v α s y := by
    ext s y; rw [X.B_symm hi α β y]; ring
  rw [h1, h2]
  exact X.E_B_mul_P hv hi β α

private lemma energy_eq_diff {v : ι → Fn ι σ} (hv : ∀ α, TameS (v α)) :
    X.energy v =
      X.E (fun s y => ∑ α, ∑ β, X.H α β y * v α s y * v β s y) -
      ∑ i ∈ Finset.range X.L, X.c i *
        X.E (fun s y => ∑ α, ∑ β, X.B i α β y * X.P i v α s y * X.P i v β s y) := by
  have hH : X.E (fun s y => ∑ α, ∑ β, X.H α β y * v α s y * v β s y) =
      ∑ i ∈ Finset.range X.L, X.c i *
        X.E (fun s y => ∑ α, ∑ β, X.B i α β y * v α s y * v β s y) := by
    have hfun : (fun s y => ∑ α, ∑ β, X.H α β y * v α s y * v β s y) =
        fun s y => ∑ i ∈ Finset.range X.L, X.c i *
          ∑ α, ∑ β, X.B i α β y * v α s y * v β s y := by
      ext s y
      calc (∑ α, ∑ β, X.H α β y * v α s y * v β s y)
          = ∑ α, ∑ β, ∑ i ∈ Finset.range X.L, X.c i * X.B i α β y * v α s y * v β s y := by
            refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
            rw [H, Finset.sum_mul, Finset.sum_mul]
        _ = ∑ α, ∑ i ∈ Finset.range X.L, ∑ β, X.c i * X.B i α β y * v α s y * v β s y := by
            refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
        _ = ∑ i ∈ Finset.range X.L, ∑ α, ∑ β, X.c i * X.B i α β y * v α s y * v β s y :=
            Finset.sum_comm
        _ = ∑ i ∈ Finset.range X.L, X.c i * ∑ α, ∑ β, X.B i α β y * v α s y * v β s y := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun β _ => by ring
    have ht_i : ∀ i ∈ Finset.range X.L, TameS (fun s y =>
        X.c i * ∑ α, ∑ β, X.B i α β y * v α s y * v β s y) := fun i hi s =>
      (Reg.sum Finset.univ fun α _ => Reg.sum Finset.univ fun β _ =>
        ((X.tame_B (Finset.mem_range.mp hi) α β).mul (hv α s)).mul (hv β s)).const_mul (X.c i)
    rw [hfun, X.E_sum (Finset.range X.L)
      (fun i s y => X.c i * ∑ α, ∑ β, X.B i α β y * v α s y * v β s y) ht_i]
    refine Finset.sum_congr rfl fun i _ => X.E_const_mul _ _
  rw [hH, ← Finset.sum_sub_distrib]
  unfold energy
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < X.L := Finset.mem_range.mp hi
  rw [← mul_sub]
  congr 1
  have ht_diff : ∀ α β, TameS (fun s y =>
      X.B i α β y * (v α s y - X.P i v α s y) * (v β s y - X.P i v β s y)) := fun α β s =>
    ((X.tame_B hi' α β).mul ((hv α s).sub (X.tameS_P hv hi' α s))).mul
      ((hv β s).sub (X.tameS_P hv hi' β s))
  have ht_vv : ∀ α β, TameS (fun s y => X.B i α β y * v α s y * v β s y) := fun α β s =>
    ((X.tame_B hi' α β).mul (hv α s)).mul (hv β s)
  have ht_vP : ∀ α β, TameS (fun s y => X.B i α β y * v α s y * X.P i v β s y) := fun α β s =>
    ((X.tame_B hi' α β).mul (hv α s)).mul (X.tameS_P hv hi' β s)
  have ht_Pv : ∀ α β, TameS (fun s y => X.B i α β y * X.P i v α s y * v β s y) := fun α β s =>
    ((X.tame_B hi' α β).mul (X.tameS_P hv hi' α s)).mul (hv β s)
  have ht_PP : ∀ α β, TameS (fun s y => X.B i α β y * X.P i v α s y * X.P i v β s y) :=
    fun α β s => ((X.tame_B hi' α β).mul (X.tameS_P hv hi' α s)).mul (X.tameS_P hv hi' β s)
  rw [X.E_sum₂ (fun α β s y => X.B i α β y * (v α s y - X.P i v α s y) * (v β s y - X.P i v β s y))
      ht_diff]
  rw [X.E_sum₂ (fun α β s y => X.B i α β y * v α s y * v β s y) ht_vv]
  rw [X.E_sum₂ (fun α β s y => X.B i α β y * X.P i v α s y * X.P i v β s y) ht_PP]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  have hexp : (fun s y => X.B i α β y * (v α s y - X.P i v α s y) * (v β s y - X.P i v β s y)) =
      fun s y => ((X.B i α β y * v α s y * v β s y - X.B i α β y * v α s y * X.P i v β s y) -
        X.B i α β y * X.P i v α s y * v β s y) +
        X.B i α β y * X.P i v α s y * X.P i v β s y := by
    ext s y; ring
  rw [hexp,
    X.E_add (fun s => ((ht_vv α β s).sub (ht_vP α β s)).sub (ht_Pv α β s)) (ht_PP α β),
    X.E_sub (fun s => (ht_vv α β s).sub (ht_vP α β s)) (ht_Pv α β),
    X.E_sub (ht_vv α β) (ht_vP α β),
    X.E_B_mul_P hv hi' α β, X.E_B_P_mul hv hi' α β]
  ring

private lemma T_nonneg (A : X.Direction) : 0 ≤ A.T := by
  let v0 : ι → Fn ι σ := fun _ _ _ => 0
  have hv0 : ∀ α, TameS (v0 α) := fun _ _ => reg_const 0
  have hpol := X.polarized A hv0 1
  have hcond0 : ∀ i y, X.cond i (fun _ _ => 0) y = 0 := fun i y => by simp [cond]
  have hP0 : ∀ i α s y, X.P i v0 α s y = 0 := fun i α s y => by simp [P, v0, hcond0]
  have hcov0 : ∀ i α β y, X.cov i v0 α β y = 0 := fun i α β y => by simp [cov, v0, hcond0]
  have hcovSum0 : ∀ α β y, X.covSum v0 α β y = 0 := fun α β y => by simp [covSum, hcov0]
  have he0 : X.energy v0 = 0 := by simp [energy, v0, hP0, E]
  have hr0 : X.corr v0 = 0 := by simp [corr, hcov0, hcovSum0, E]
  have hc0 : A.cross v0 = 0 := by simp [Direction.cross, hcov0, E]
  rw [he0, hr0, hc0] at hpol
  linarith

private lemma quad_discrim {a b d : ℝ} (ha : 0 ≤ a)
    (h : ∀ t : ℝ, 0 ≤ d + b * t + a * t ^ 2) : b ^ 2 ≤ 4 * a * d := by
  by_cases ha0 : a = 0
  · subst ha0
    have hb0 : b = 0 := by
      by_contra hb
      have ht := h (-(d + 1) / b)
      have hmul : b * (-(d + 1) / b) = -(d + 1) := mul_div_cancel₀ _ hb
      linarith
    simp [hb0]
  · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have ht := h (-b / (2 * a))
    have h4a : 0 < 4 * a := by linarith
    have hmul : 0 ≤ (4 * a) * (d + b * (-b / (2 * a)) + a * (-b / (2 * a)) ^ 2) :=
      mul_nonneg h4a.le ht
    have hne : 2 * a ≠ 0 := by linarith
    have halg : (4 * a) * (d + b * (-b / (2 * a)) + a * (-b / (2 * a)) ^ 2) =
        4 * a * d - b ^ 2 := by
      have h1 : (4 * a) * (b * (-b / (2 * a))) = -2 * b ^ 2 := by
        calc (4 * a) * (b * (-b / (2 * a)))
            = (2 * b) * ((2 * a) * (-b / (2 * a))) := by ring
          _ = (2 * b) * (-b) := by rw [mul_div_cancel₀ _ hne]
          _ = -2 * b ^ 2 := by ring
      have h2 : (4 * a) * (a * (-b / (2 * a)) ^ 2) = b ^ 2 := by
        calc (4 * a) * (a * (-b / (2 * a)) ^ 2)
            = ((2 * a) * (-b / (2 * a))) ^ 2 := by ring
          _ = (-b) ^ 2 := by rw [mul_div_cancel₀ _ hne]
          _ = b ^ 2 := by ring
      linarith
    linarith

theorem U_tame (A : X.Direction) : TameS A.U := by
  intro s
  have h1 : Tame (fun y => ∑ α, ∑ β, A.A α β * X.p α s y * X.p β s y) :=
    Reg.sum Finset.univ fun α _ => Reg.sum Finset.univ fun β _ =>
      ((X.tame_p α s).const_mul (A.A α β)).mul (X.tame_p β s)
  have h2 : Tame (fun y => ∑ i ∈ Finset.range X.L, X.c i *
      ∑ α, ∑ β, A.A α β * pd α (X.g i) y * pd β (X.g i) y) :=
    Reg.sum (Finset.range X.L) fun i hi =>
      (Reg.sum Finset.univ fun α _ => Reg.sum Finset.univ fun β _ =>
        ((X.tame_pd_g (Finset.mem_range.mp hi) α).const_mul (A.A α β)).mul
          (X.tame_pd_g (Finset.mem_range.mp hi) β)).const_mul (X.c i)
  exact reg_div_const (h1.add h2) 2

theorem cross_eq (A : X.Direction) {v : ι → Fn ι σ} (hv : ∀ α, TameS (v α)) :
    X.E (fun s y => X.Dstar v s y * A.U s y) = -A.cross v := by
  have hU : TameS A.U := X.U_tame A
  have hadj : X.E (fun s y => X.Dstar v s y * A.U s y) =
      X.E (fun s y => ∑ α, v α s y * pd α (A.U s) y) := by
    unfold E
    exact Finset.sum_congr rfl fun s _ => X.Dstar_adjoint hv hU s
  rw [hadj]
  have hfun : (fun s y => ∑ α, v α s y * pd α (A.U s) y) =
      fun s y => -(∑ i ∈ Finset.range X.L, X.c i *
        ∑ α, ∑ β, ∑ β', v α s y * X.B i α β y * A.A β β' * (X.p β' s y - pd β' (X.g i) y)) := by
    ext s y
    simp_rw [X.pd_U A, mul_neg, Finset.sum_neg_distrib]
    congr 1
    calc (∑ α, v α s y * ∑ i ∈ Finset.range X.L, X.c i *
            ∑ β, ∑ β', X.B i α β y * A.A β β' * (X.p β' s y - pd β' (X.g i) y))
        = ∑ α, ∑ i ∈ Finset.range X.L, X.c i *
            ∑ β, ∑ β', v α s y * X.B i α β y * A.A β β' * (X.p β' s y - pd β' (X.g i) y) := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← mul_assoc, mul_comm (v α s y) (X.c i), mul_assoc]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun β' _ => by ring
      _ = ∑ i ∈ Finset.range X.L, ∑ α, X.c i *
            ∑ β, ∑ β', v α s y * X.B i α β y * A.A β β' * (X.p β' s y - pd β' (X.g i) y) :=
          Finset.sum_comm
      _ = ∑ i ∈ Finset.range X.L, X.c i *
            ∑ α, ∑ β, ∑ β', v α s y * X.B i α β y * A.A β β' * (X.p β' s y - pd β' (X.g i) y) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
  rw [hfun, X.E_neg]
  unfold Direction.cross
  congr 1
  have ht_term : ∀ i ∈ Finset.range X.L, ∀ α β β', TameS (fun s y =>
      v α s y * X.B i α β y * A.A β β' * (X.p β' s y - pd β' (X.g i) y)) := fun i hi α β β' s =>
    (((hv α s).mul (X.tame_B (Finset.mem_range.mp hi) α β)).mul (reg_const (A.A β β'))).mul
      ((X.tame_p β' s).sub (X.tame_pd_g (Finset.mem_range.mp hi) β'))
  have ht_i : ∀ i ∈ Finset.range X.L, TameS (fun s y => X.c i *
      ∑ α, ∑ β, ∑ β', v α s y * X.B i α β y * A.A β β' * (X.p β' s y - pd β' (X.g i) y)) :=
    fun i hi s => (Reg.sum Finset.univ fun α _ => Reg.sum Finset.univ fun β _ =>
      Reg.sum Finset.univ fun β' _ => ht_term i hi α β β' s).const_mul (X.c i)
  rw [X.E_sum (Finset.range X.L)
    (fun i s y => X.c i * ∑ α, ∑ β, ∑ β',
      v α s y * X.B i α β y * A.A β β' * (X.p β' s y - pd β' (X.g i) y)) ht_i]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < X.L := Finset.mem_range.mp hi
  rw [X.E_const_mul]
  congr 1
  have ht_cov_term : ∀ α β β', TameS (fun (_ : σ) y => X.cov i v α β y * A.A β β' * X.B i β' α y) :=
    fun α β β' _ => ((X.tame_cov hv hi' α β).mul (reg_const (A.A β β'))).mul (X.tame_B hi' β' α)
  rw [X.E_sum₃ (fun α β β' s y =>
        v α s y * X.B i α β y * A.A β β' * (X.p β' s y - pd β' (X.g i) y)) (ht_term i hi),
      X.E_sum₃ (fun α β β' (_ : σ) y => X.cov i v α β y * A.A β β' * X.B i β' α y) ht_cov_term]
  refine Finset.sum_congr rfl fun α _ => ?_
  trans (∑ β, ∑ β', X.E (fun (_ : σ) y => X.cov i v α β' y * A.A β' β * X.B i β α y))
  · refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun β' _ =>
      X.E_cross_term A hv hi' α β β'
  · exact Finset.sum_comm

/-- The key inequality for the images of tame functions. -/
theorem key_tame (A : X.Direction) {f : Fn ι σ} (hf : TameS f) :
    X.E (fun s y => X.Dstar (X.lift f) s y * A.U s y) ^ 2 ≤
      X.K / (1 + 2 * X.K) * A.T * X.cost (X.Dstar (X.lift f)) := by
  let v := X.lift f
  have hv : ∀ α, TameS (v α) := fun α => X.lift_tame hf α
  let w := X.Dstar v
  let N := X.E (fun s y => ∑ α, v α s y ^ 2)
  let Q := X.energy v + X.corr v
  let c := A.cross v
  have hcost_eq : X.cost w =
      (X.E (fun s y => ∑ α, ∑ β, pd α (v β s) y * pd β (v α s) y) +
        ∑ i ∈ Finset.range X.L, X.c i * X.E fun s y =>
          ∑ α, ∑ β, pd α (X.P i v β s) y * pd β (X.P i v α s) y) +
      N +
      (∑ i ∈ Finset.range X.L, X.c i * X.E fun s y => ∑ α, X.P i v α s y ^ 2) +
      X.energy v := by
    unfold cost
    dsimp only [w]
    rw [X.bochner hv, X.energy_eq_diff hv]
    have hpre : (∑ i ∈ Finset.range X.L, X.c i * X.E fun _ y => X.cond i (X.Dstar v) y ^ 2) =
        (∑ i ∈ Finset.range X.L, X.c i * X.E fun s y =>
          ∑ α, ∑ β, pd α (X.P i v β s) y * pd β (X.P i v α s) y) +
        (∑ i ∈ Finset.range X.L, X.c i * X.E fun s y => ∑ α, X.P i v α s y ^ 2) -
        (∑ i ∈ Finset.range X.L, X.c i * X.E fun s y =>
          ∑ α, ∑ β, X.B i α β y * X.P i v α s y * X.P i v β s y) := by
      have hstep : ∀ i ∈ Finset.range X.L,
          X.c i * X.E (fun _ y => X.cond i (X.Dstar v) y ^ 2) =
            X.c i * X.E (fun s y => ∑ α, ∑ β, pd α (X.P i v β s) y * pd β (X.P i v α s) y) +
            X.c i * X.E (fun s y => ∑ α, X.P i v α s y ^ 2) -
            X.c i * X.E (fun s y => ∑ α, ∑ β, X.B i α β y * X.P i v α s y * X.P i v β s y) := by
        intro i hi
        rw [X.bochner_prefix (Finset.mem_range.mp hi) hv]
        ring
      rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hpre]
    dsimp only [N]
    ring
  have hPnorm_nonneg : 0 ≤ ∑ i ∈ Finset.range X.L, X.c i *
      X.E fun s y => ∑ α, X.P i v α s y ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (X.c_nonneg (Finset.mem_range.mp hi)) <|
      X.E_nonneg fun s y => Finset.sum_nonneg fun α _ => sq_nonneg _
  have htr : X.corr v ≤
      X.E (fun s y => ∑ α, ∑ β, pd α (v β s) y * pd β (v α s) y) +
      ∑ i ∈ Finset.range X.L, X.c i * X.E fun s y =>
        ∑ α, ∑ β, pd α (X.P i v β s) y * pd β (X.P i v α s) y := X.trace_square hf
  have hQN : Q + N ≤ X.cost w := by linarith
  have hcorr : X.corr v ≤ X.energy v := X.corr_le hv
  have henergy : X.energy v ≤ X.K * N := X.energy_le hv
  have hQ_le : Q ≤ 2 * X.K * N := by linarith
  have hK : 0 ≤ X.K := X.K_nonneg
  have hden : 0 < 1 + 2 * X.K := by linarith
  have hKQ : 2 * X.K * (Q + N) ≤ 2 * X.K * X.cost w :=
    mul_le_mul_of_nonneg_left hQN (by linarith)
  have hQ_cost : (1 + 2 * X.K) * Q ≤ 2 * X.K * X.cost w := by linarith
  have hQ_half : Q / 2 ≤ X.K / (1 + 2 * X.K) * X.cost w := by
    have h1 : (1 + 2 * X.K) * (Q / 2) ≤ (1 + 2 * X.K) * (X.K / (1 + 2 * X.K) * X.cost w) := by
      have hmul : (1 + 2 * X.K) * (X.K / (1 + 2 * X.K) * X.cost w) = X.K * X.cost w := by
        calc (1 + 2 * X.K) * (X.K / (1 + 2 * X.K) * X.cost w)
            = ((1 + 2 * X.K) * (X.K / (1 + 2 * X.K))) * X.cost w := by ring
          _ = X.K * X.cost w := by rw [mul_div_cancel₀ _ hden.ne']
      rw [hmul]
      linarith
    exact le_of_mul_le_mul_left h1 hden
  have hT : 0 ≤ A.T := X.T_nonneg A
  have hquad : ∀ t : ℝ, 0 ≤ Q + (4 * c) * t + (2 * A.T) * t ^ 2 := fun t => by
    have hpol := X.polarized A hv t
    have heq : X.energy v + X.corr v + 4 * t * A.cross v + 2 * t ^ 2 * A.T =
        Q + (4 * c) * t + (2 * A.T) * t ^ 2 := by
      dsimp only [Q, c]; ring
    linarith
  have hdisc : (4 * c) ^ 2 ≤ 4 * (2 * A.T) * Q := quad_discrim (by linarith) hquad
  have hc_sq : c ^ 2 ≤ A.T * (Q / 2) := by
    have h1 : (4 * c) ^ 2 = 16 * c ^ 2 := by ring
    have h2 : 4 * (2 * A.T) * Q = 16 * (A.T * (Q / 2)) := by ring
    linarith
  have hmain : c ^ 2 ≤ X.K / (1 + 2 * X.K) * A.T * X.cost w := by
    calc c ^ 2
        ≤ A.T * (Q / 2) := hc_sq
      _ ≤ A.T * (X.K / (1 + 2 * X.K) * X.cost w) := mul_le_mul_of_nonneg_left hQ_half hT
      _ = X.K / (1 + 2 * X.K) * A.T * X.cost w := by ring
  change X.E (fun s y => X.Dstar v s y * A.U s y) ^ 2 ≤ X.K / (1 + 2 * X.K) * A.T * X.cost w
  rw [X.cross_eq A hv]
  have hneg : (-c) ^ 2 = c ^ 2 := by ring
  simpa [c, hneg] using hmain

end SpinGlass.Chain
