-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.ChainScore

/-! Integration by parts and the Bochner identity, for the law and its prefixes. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass.Chain
variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] (X : Chain ι σ)
variable {b : Fn ι σ} {v : ι → Fn ι σ} {i : ℕ}

private lemma tame_contDiff1 {f : (ι → ℝ) → ℝ} (hf : Tame f) : ContDiff ℝ 1 f := by
  simpa using Reg.contDiff hf 1

private lemma tame_contDiff2 {f : (ι → ℝ) → ℝ} (hf : Tame f) : ContDiff ℝ 2 f := by
  simpa using Reg.contDiff hf 2

private lemma tame_neg {f : (ι → ℝ) → ℝ} (hf : Tame f) : Tame (fun y => -f y) := by
  have heq : (fun y => -f y) = fun y => (-1 : ℝ) * f y := by
    ext y; ring
  rw [heq]
  exact Reg.const_mul hf (-1)

private lemma pd_const (c : ℝ) (α : ι) (y : ι → ℝ) :
    pd α (fun _ : ι → ℝ => c) y = 0 := by
  have hc : Tame (fun _ : ι → ℝ => c) := reg_const c
  have h := pd_comp_affine (tame_contDiff1 hc)
    (fun _ _ : ι => (0 : ℝ)) (fun _ : ι => (0 : ℝ)) α y
  simpa using h

private lemma pd_const_mul {f : (ι → ℝ) → ℝ} (hf : Tame f) (c : ℝ) (α : ι) (y : ι → ℝ) :
    pd α (fun y => c * f y) y = c * pd α f y := by
  have hc : Tame (fun _ : ι → ℝ => c) := reg_const c
  rw [pd_mul (tame_contDiff1 hc) (tame_contDiff1 hf), pd_const]
  ring

private lemma pd_neg {f : (ι → ℝ) → ℝ} (hf : Tame f) (α : ι) (y : ι → ℝ) :
    pd α (fun y => -f y) y = -pd α f y := by
  have heq : (fun y => -f y) = fun y => (-1 : ℝ) * f y := by
    ext y; ring
  rw [heq, pd_const_mul hf]
  ring

private lemma pd_sub {f g : (ι → ℝ) → ℝ} (hf : Tame f) (hg : Tame g) (α : ι) (y : ι → ℝ) :
    pd α (fun y => f y - g y) y = pd α f y - pd α g y := by
  have heq : (fun y => f y - g y) = fun y => f y + (-1 : ℝ) * g y := by
    ext y; ring
  rw [heq, pd_add (tame_contDiff1 hf) (tame_contDiff1 (Reg.const_mul hg (-1))),
    pd_const_mul hg]
  ring

private lemma pd_sum {κ : Type} [DecidableEq κ] (s : Finset κ) {F : κ → (ι → ℝ) → ℝ}
    (hF : ∀ k ∈ s, Tame (F k)) (α : ι) (y : ι → ℝ) :
    pd α (fun y => ∑ k ∈ s, F k y) y = ∑ k ∈ s, pd α (F k) y := by
  revert hF
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simpa using pd_const 0 α y
  | @insert a s ha ih =>
    intro hF
    have hFa : Tame (F a) := hF a (Finset.mem_insert_self a s)
    have hFs : ∀ k ∈ s, Tame (F k) := fun k hk => hF k (Finset.mem_insert_of_mem hk)
    have hsum : Tame (fun y => ∑ k ∈ s, F k y) := Reg.sum s hFs
    have heq : (fun y => ∑ k ∈ insert a s, F k y) = fun y => F a y + ∑ k ∈ s, F k y := by
      ext y; exact Finset.sum_insert ha
    rw [heq, pd_add (tame_contDiff1 hFa) (tame_contDiff1 hsum), ih hFs, Finset.sum_insert ha]

private lemma E_add {b1 b2 : Fn ι σ} (h1 : TameS b1) (h2 : TameS b2) :
    X.E (fun s y => b1 s y + b2 s y) = X.E b1 + X.E b2 := by
  unfold E
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have heq : (fun y => Real.exp (X.J s y) * (b1 s y + b2 s y)) =
      fun y => Real.exp (X.J s y) * b1 s y + Real.exp (X.J s y) * b2 s y := by
    ext y; ring
  rw [heq, integral_add (X.integrable_E h1 s) (X.integrable_E h2 s)]

private lemma E_sum {κ : Type} (t : Finset κ) {F : κ → Fn ι σ}
    (hF : ∀ k ∈ t, TameS (F k)) :
    X.E (fun s y => ∑ k ∈ t, F k s y) = ∑ k ∈ t, X.E (F k) := by
  unfold E
  calc ∑ s, ∫ y, Real.exp (X.J s y) * ∑ k ∈ t, F k s y ∂stdG ι
      = ∑ s, ∑ k ∈ t, ∫ y, Real.exp (X.J s y) * F k s y ∂stdG ι := by
        refine Finset.sum_congr rfl fun s _ => ?_
        have heq : (fun y => Real.exp (X.J s y) * ∑ k ∈ t, F k s y) =
            fun y => ∑ k ∈ t, Real.exp (X.J s y) * F k s y := by
          ext y; rw [Finset.mul_sum]
        rw [heq, integral_finset_sum t (fun k hk => X.integrable_E (hF k hk) s)]
    _ = ∑ k ∈ t, ∑ s, ∫ y, Real.exp (X.J s y) * F k s y ∂stdG ι := Finset.sum_comm

private lemma tame_H (α β : ι) : Tame (X.H α β) := by
  unfold H B
  refine Reg.sum (Finset.range X.L) fun i hi => ?_
  exact Reg.const_mul
    (Reg.pd (Reg.pd (Mild.tame (X.mild i (Finset.mem_range.mp hi))) β) α) (X.c i)

private lemma p_eq (β : ι) (s : σ) (y : ι → ℝ) :
    X.p β s y = X.slope s β - ∑ i ∈ Finset.range X.L, X.c i * pd β (X.g i) y := by
  have hJ : X.J s = fun y => (X.base s + ∑ γ, X.slope s γ * y γ) -
      ∑ i ∈ Finset.range X.L, X.c i * X.g i y := by
    ext z
    exact X.J_eq s z
  have h_base : Tame (fun _ : ι → ℝ => X.base s) := reg_const (X.base s)
  have h_lin_term : ∀ γ : ι, Tame (fun y => X.slope s γ * y γ) := fun γ =>
    Reg.const_mul (reg_coord (Finset.mem_univ γ)) (X.slope s γ)
  have h_lin : Tame (fun y => ∑ γ, X.slope s γ * y γ) :=
    Reg.sum Finset.univ fun γ _ => h_lin_term γ
  have h_g : ∀ i ∈ Finset.range X.L, Tame (fun y => X.c i * X.g i y) := fun i hi =>
    Reg.const_mul (Mild.tame (X.mild i (Finset.mem_range.mp hi))) (X.c i)
  have h_sumg : Tame (fun y => ∑ i ∈ Finset.range X.L, X.c i * X.g i y) :=
    Reg.sum (Finset.range X.L) h_g
  change pd β (X.J s) y = _
  rw [hJ, pd_sub (Reg.add h_base h_lin) h_sumg,
    pd_add (tame_contDiff1 h_base) (tame_contDiff1 h_lin),
    pd_const, zero_add,
    pd_sum Finset.univ (fun γ _ => h_lin_term γ),
    pd_sum (Finset.range X.L) h_g]
  have h1 : ∑ γ : ι, pd β (fun y => X.slope s γ * y γ) y = X.slope s β := by
    rw [Finset.sum_eq_single β]
    · rw [pd_const_mul (reg_coord (Finset.mem_univ β)), pd_coord]
      simp
    · intro γ _ hγ
      rw [pd_const_mul (reg_coord (Finset.mem_univ γ)), pd_coord]
      simp [Ne.symm hγ]
    · intro h; exact absurd (Finset.mem_univ β) h
  have h2 : ∑ i ∈ Finset.range X.L, pd β (fun y => X.c i * X.g i y) y =
      ∑ i ∈ Finset.range X.L, X.c i * pd β (X.g i) y := by
    refine Finset.sum_congr rfl fun i hi => ?_
    exact pd_const_mul (Mild.tame (X.mild i (Finset.mem_range.mp hi))) (X.c i) β y
  rw [h1, h2]

private lemma pd_p_eq (α β : ι) (s : σ) (y : ι → ℝ) :
    pd α (X.p β s) y = -X.H α β y := by
  have hp : X.p β s = fun y => X.slope s β - ∑ i ∈ Finset.range X.L, X.c i * pd β (X.g i) y := by
    ext z
    exact X.p_eq β s z
  have h_dg : ∀ i ∈ Finset.range X.L, Tame (fun y => X.c i * pd β (X.g i) y) := fun i hi =>
    Reg.const_mul (Reg.pd (Mild.tame (X.mild i (Finset.mem_range.mp hi))) β) (X.c i)
  have h_sumdg : Tame (fun y => ∑ i ∈ Finset.range X.L, X.c i * pd β (X.g i) y) :=
    Reg.sum (Finset.range X.L) h_dg
  rw [hp, pd_sub (reg_const (X.slope s β)) h_sumdg, pd_const, zero_sub,
    pd_sum (Finset.range X.L) h_dg]
  unfold H B
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  exact pd_const_mul (Reg.pd (Mild.tame (X.mild i (Finset.mem_range.mp hi))) β) (X.c i) α y

private lemma pd_Dstar (hv : ∀ β, TameS (v β)) (α : ι) (s : σ) (y : ι → ℝ) :
    pd α (X.Dstar v s) y =
      X.Dstar (fun β s => pd α (v β s)) s y + v α s y + ∑ β, X.H α β y * v β s y := by
  have hterm : ∀ β : ι,
      Tame (fun y => -pd β (v β s) y + y β * v β s y - X.p β s y * v β s y) := fun β =>
    Reg.sub (Reg.add (tame_neg (Reg.pd (hv β s) β))
      (Reg.mul (reg_coord (Finset.mem_univ β)) (hv β s)))
      (Reg.mul (X.tame_p β s) (hv β s))
  change pd α (fun y => ∑ β, (-pd β (v β s) y + y β * v β s y - X.p β s y * v β s y)) y = _
  rw [pd_sum Finset.univ (fun β _ => hterm β)]
  have h1 : ∀ β : ι,
      pd α (fun y => -pd β (v β s) y + y β * v β s y - X.p β s y * v β s y) y =
        (-pd β (pd α (v β s)) y + y β * pd α (v β s) y - X.p β s y * pd α (v β s) y) +
        (if α = β then (1 : ℝ) else 0) * v β s y +
        X.H α β y * v β s y := by
    intro β
    have h_a : Tame (fun y => -pd β (v β s) y) := tame_neg (Reg.pd (hv β s) β)
    have h_b : Tame (fun y => y β * v β s y) :=
      Reg.mul (reg_coord (Finset.mem_univ β)) (hv β s)
    have h_c : Tame (fun y => X.p β s y * v β s y) :=
      Reg.mul (X.tame_p β s) (hv β s)
    rw [pd_sub (Reg.add h_a h_b) h_c,
      pd_add (tame_contDiff1 h_a) (tame_contDiff1 h_b),
      pd_neg (Reg.pd (hv β s) β),
      pd_mul (tame_contDiff1 (reg_coord (Finset.mem_univ β))) (tame_contDiff1 (hv β s)),
      pd_coord,
      pd_mul (tame_contDiff1 (X.tame_p β s)) (tame_contDiff1 (hv β s)),
      X.pd_p_eq α β s y]
    have hcomm : pd α (pd β (v β s)) y = pd β (pd α (v β s)) y :=
      congrFun (pd_comm (tame_contDiff2 (hv β s)) α β) y
    rw [hcomm]
    ring
  simp_rw [h1]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hdelta : ∑ β : ι, (if α = β then (1 : ℝ) else 0) * v β s y = v α s y := by
    rw [Finset.sum_eq_single α]
    · simp
    · intro β _ hβ
      simp [Ne.symm hβ]
    · intro h; exact absurd (Finset.mem_univ α) h
  rw [hdelta]
  rfl

theorem Dstar_tame (hv : ∀ α, TameS (v α)) : TameS (X.Dstar v) := by
  intro s
  unfold Dstar
  refine Reg.sum Finset.univ fun α _ => ?_
  have h1 : Tame (fun y => -pd α (v α s) y) := tame_neg (Reg.pd (hv α s) α)
  have h2 : Tame (fun y => y α * v α s y) :=
    Reg.mul (reg_coord (Finset.mem_univ α)) (hv α s)
  have h3 : Tame (fun y => X.p α s y * v α s y) :=
    Reg.mul (X.tame_p α s) (hv α s)
  exact Reg.sub (Reg.add h1 h2) h3

/-- Adjointness, separately at each terminal value. -/
theorem Dstar_adjoint (hv : ∀ α, TameS (v α)) (hb : TameS b) (s : σ) :
    ∫ y, Real.exp (X.J s y) * (X.Dstar v s y * b s y) ∂stdG ι =
      ∫ y, Real.exp (X.J s y) * ∑ α, v α s y * pd α (b s) y ∂stdG ι := by
  have he : Tame (fun y => Real.exp (X.J s y)) := Mild.exp_tame (X.mild_J s)
  let A : ι → (ι → ℝ) → ℝ := fun α y =>
    Real.exp (X.J s y) * ((-pd α (v α s) y + y α * v α s y - X.p α s y * v α s y) * b s y)
  let B : ι → (ι → ℝ) → ℝ := fun α y =>
    Real.exp (X.J s y) * (v α s y * pd α (b s) y)
  let F : ι → (ι → ℝ) → ℝ := fun α y =>
    Real.exp (X.J s y) * (v α s y * b s y)
  have hA : ∀ α, Tame (A α) := fun α =>
    Reg.mul he (Reg.mul (Reg.sub (Reg.add (tame_neg (Reg.pd (hv α s) α))
      (Reg.mul (reg_coord (Finset.mem_univ α)) (hv α s)))
      (Reg.mul (X.tame_p α s) (hv α s))) (hb s))
  have hB : ∀ α, Tame (B α) := fun α =>
    Reg.mul he (Reg.mul (hv α s) (Reg.pd (hb s) α))
  have hF : ∀ α, Tame (F α) := fun α =>
    Reg.mul he (Reg.mul (hv α s) (hb s))
  have hL : (fun y => Real.exp (X.J s y) * (X.Dstar v s y * b s y)) =
      fun y => ∑ α, A α y := by
    ext y
    simp only [A, Dstar, Finset.sum_mul, Finset.mul_sum]
  have hR : (fun y => Real.exp (X.J s y) * ∑ α, v α s y * pd α (b s) y) =
      fun y => ∑ α, B α y := by
    ext y
    simp only [B, Finset.mul_sum]
  rw [hL, hR,
    integral_finset_sum Finset.univ (fun α _ => Tame.integrable (hA α)),
    integral_finset_sum Finset.univ (fun α _ => Tame.integrable (hB α))]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hsub : ∫ y, A α y ∂stdG ι - ∫ y, B α y ∂stdG ι = 0 := by
    rw [← integral_sub (Tame.integrable (hA α)) (Tame.integrable (hB α))]
    have hpt : (fun y => A α y - B α y) = fun y => y α * F α y - pd α (F α) y := by
      ext y
      have hpd : pd α (F α) y =
          Real.exp (X.J s y) * X.p α s y * (v α s y * b s y) +
          Real.exp (X.J s y) * (pd α (v α s) y * b s y + v α s y * pd α (b s) y) := by
        change pd α (fun y => Real.exp (X.J s y) * (v α s y * b s y)) y = _
        rw [pd_mul (tame_contDiff1 he) (tame_contDiff1 (Reg.mul (hv α s) (hb s))),
          pd_exp (X.mild_J s).1,
          pd_mul (tame_contDiff1 (hv α s)) (tame_contDiff1 (hb s))]
        rfl
      rw [hpd]
      dsimp only [A, B, F]
      ring
    rw [hpt,
      integral_sub (Tame.integrable (Reg.mul (reg_coord (Finset.mem_univ α)) (hF α)))
        (Tame.integrable (Reg.pd (hF α) α)),
      Tame.ibp (hF α) α, sub_self]
  exact sub_eq_zero.mp hsub

theorem bochner (hv : ∀ α, TameS (v α)) :
    X.E (fun s y => X.Dstar v s y ^ 2) =
      X.E (fun s y => ∑ α, ∑ β, pd α (v β s) y * pd β (v α s) y) +
      X.E (fun s y => ∑ α, v α s y ^ 2) +
      X.E (fun s y => ∑ α, ∑ β, X.H α β y * v α s y * v β s y) := by
  have hw : TameS (X.Dstar v) := X.Dstar_tame hv
  have hu : ∀ α β, TameS (fun s => pd α (v β s)) := fun α β s => Reg.pd (hv β s) α
  have hAdj : ∀ {u : ι → Fn ι σ} {c : Fn ι σ}, (∀ α, TameS (u α)) → TameS c →
      X.E (fun s y => X.Dstar u s y * c s y) =
        X.E (fun s y => ∑ α, u α s y * pd α (c s) y) := by
    intro u c hu' hc'
    unfold E
    exact Finset.sum_congr rfl fun s _ => X.Dstar_adjoint hu' hc' s
  have hsq : (fun s y => X.Dstar v s y ^ 2) = fun s y => X.Dstar v s y * X.Dstar v s y := by
    ext s y; ring
  have h1 : X.E (fun s y => X.Dstar v s y ^ 2) =
      X.E (fun s y => ∑ α, v α s y * pd α (X.Dstar v s) y) := by
    rw [hsq]
    exact hAdj hv hw
  have hsplit : (fun s y => ∑ α, v α s y * pd α (X.Dstar v s) y) =
      fun s y =>
        (∑ α, X.Dstar (fun β s => pd α (v β s)) s y * v α s y) +
        (∑ α, v α s y ^ 2) +
        (∑ α, ∑ β, X.H α β y * v α s y * v β s y) := by
    ext s y
    have hterm : ∀ α : ι, v α s y * pd α (X.Dstar v s) y =
        X.Dstar (fun β s => pd α (v β s)) s y * v α s y +
        v α s y ^ 2 +
        ∑ β, X.H α β y * v α s y * v β s y := by
      intro α
      rw [X.pd_Dstar hv α s y]
      have hmul : v α s y * ∑ β, X.H α β y * v β s y =
          ∑ β, X.H α β y * v α s y * v β s y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => by ring
      rw [mul_add, mul_add, hmul]
      ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hT1 : TameS (fun s y => ∑ α, X.Dstar (fun β s => pd α (v β s)) s y * v α s y) := fun s =>
    Reg.sum Finset.univ fun α _ => Reg.mul (X.Dstar_tame (hu α) s) (hv α s)
  have hT2 : TameS (fun s y => ∑ α, v α s y ^ 2) := fun s =>
    Reg.sum Finset.univ fun α _ => by
      have heq : (fun y => v α s y ^ 2) = fun y => v α s y * v α s y := by ext y; ring
      rw [heq]
      exact Reg.mul (hv α s) (hv α s)
  have hT3 : TameS (fun s y => ∑ α, ∑ β, X.H α β y * v α s y * v β s y) := fun s =>
    Reg.sum Finset.univ fun α _ => Reg.sum Finset.univ fun β _ =>
      Reg.mul (Reg.mul (X.tame_H α β) (hv α s)) (hv β s)
  have hF1 : ∀ α ∈ (Finset.univ : Finset ι),
      TameS (fun s y => X.Dstar (fun β s => pd α (v β s)) s y * v α s y) :=
    fun α _ s => Reg.mul (X.Dstar_tame (hu α) s) (hv α s)
  have hF2 : ∀ α ∈ (Finset.univ : Finset ι),
      TameS (fun s y => ∑ β, pd α (v β s) y * pd β (v α s) y) :=
    fun α _ s => Reg.sum Finset.univ fun β _ =>
      Reg.mul (Reg.pd (hv β s) α) (Reg.pd (hv α s) β)
  have hfirst : X.E (fun s y => ∑ α, X.Dstar (fun β s => pd α (v β s)) s y * v α s y) =
      X.E (fun s y => ∑ α, ∑ β, pd α (v β s) y * pd β (v α s) y) := by
    rw [X.E_sum Finset.univ hF1, X.E_sum Finset.univ hF2]
    refine Finset.sum_congr rfl fun α _ => ?_
    exact hAdj (hu α) (hv α)
  rw [h1, hsplit, X.E_add (fun s => Reg.add (hT1 s) (hT2 s)) hT3, X.E_add hT1 hT2, hfirst]

end SpinGlass.Chain
