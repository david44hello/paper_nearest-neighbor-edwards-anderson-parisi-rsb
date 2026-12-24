-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.ChainTower
public import SpinGlass.Proofs.ChainScore

/-! The dual form and the score of `U` under a fixed tilted law. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass.Chain
variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] (X : Chain ι σ)

private lemma tameS_const (c : ℝ) : TameS (fun (_ : σ) (_ : ι → ℝ) => c) :=
  fun _ => reg_const c

private lemma tameS_add {b b' : Fn ι σ} (hb : TameS b) (hb' : TameS b') :
    TameS (fun s y => b s y + b' s y) :=
  fun s => (hb s).add (hb' s)

private lemma tameS_sub {b b' : Fn ι σ} (hb : TameS b) (hb' : TameS b') :
    TameS (fun s y => b s y - b' s y) :=
  fun s => (hb s).sub (hb' s)

private lemma tameS_mul {b b' : Fn ι σ} (hb : TameS b) (hb' : TameS b') :
    TameS (fun s y => b s y * b' s y) :=
  fun s => (hb s).mul (hb' s)

private lemma tameS_const_mul {b : Fn ι σ} (hb : TameS b) (c : ℝ) :
    TameS (fun s y => c * b s y) :=
  fun s => (hb s).const_mul c

private lemma tameS_sq {b : Fn ι σ} (hb : TameS b) :
    TameS (fun s y => b s y ^ 2) := by
  have h : (fun s y => b s y ^ 2) = fun s y => b s y * b s y :=
    funext fun s => funext fun y => sq (b s y)
  rw [h]
  exact tameS_mul hb hb

private lemma tameS_sum {κ : Type} (t : Finset κ) {F : κ → Fn ι σ}
    (hF : ∀ k ∈ t, TameS (F k)) :
    TameS (fun s y => ∑ k ∈ t, F k s y) :=
  fun s => Reg.sum t fun k hk => hF k hk s

private lemma E_congr {b b' : Fn ι σ} (h : ∀ s y, b s y = b' s y) : X.E b = X.E b' := by
  have heq : b = b' := funext fun s => funext fun y => h s y
  rw [heq]

private lemma E_const (c : ℝ) : X.E (fun _ _ => c) = c := by
  unfold E
  have h : ∀ s : σ, (∫ y, Real.exp (X.J s y) * c ∂stdG ι) =
      c * ∫ y, Real.exp (X.J s y) ∂stdG ι := fun s => by
    have h1 : (fun y => Real.exp (X.J s y) * c) = fun y => c * Real.exp (X.J s y) :=
      funext fun y => mul_comm _ _
    rw [h1, integral_const_mul]
  simp_rw [h, ← Finset.mul_sum]
  rw [X.total, mul_one]

private lemma E_add {b b' : Fn ι σ} (hb : TameS b) (hb' : TameS b') :
    X.E (fun s y => b s y + b' s y) = X.E b + X.E b' := by
  unfold E
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : (fun y => Real.exp (X.J s y) * (b s y + b' s y)) =
      fun y => Real.exp (X.J s y) * b s y + Real.exp (X.J s y) * b' s y :=
    funext fun y => mul_add _ _ _
  rw [h, integral_add (X.integrable_E hb s) (X.integrable_E hb' s)]

private lemma E_sub {b b' : Fn ι σ} (hb : TameS b) (hb' : TameS b') :
    X.E (fun s y => b s y - b' s y) = X.E b - X.E b' := by
  unfold E
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : (fun y => Real.exp (X.J s y) * (b s y - b' s y)) =
      fun y => Real.exp (X.J s y) * b s y - Real.exp (X.J s y) * b' s y :=
    funext fun y => mul_sub _ _ _
  rw [h, integral_sub (X.integrable_E hb s) (X.integrable_E hb' s)]

private lemma E_const_mul (r : ℝ) (b : Fn ι σ) :
    X.E (fun s y => r * b s y) = r * X.E b := by
  unfold E
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : (fun y => Real.exp (X.J s y) * (r * b s y)) =
      fun y => r * (Real.exp (X.J s y) * b s y) :=
    funext fun y => by ring
  rw [h, integral_const_mul]

private lemma E_neg (b : Fn ι σ) :
    X.E (fun s y => -b s y) = -X.E b := by
  unfold E
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : (fun y => Real.exp (X.J s y) * -b s y) =
      fun y => -(Real.exp (X.J s y) * b s y) :=
    funext fun y => mul_neg _ _
  rw [h, integral_neg]

private lemma E_sum {κ : Type} [DecidableEq κ] (t : Finset κ) {F : κ → Fn ι σ}
    (hF : ∀ k ∈ t, TameS (F k)) :
    X.E (fun s y => ∑ k ∈ t, F k s y) = ∑ k ∈ t, X.E (F k) := by
  induction t using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact X.E_const 0
  | @insert a t ha ih =>
      have hFa : TameS (F a) := hF a (Finset.mem_insert_self a t)
      have hFt : ∀ k ∈ t, TameS (F k) := fun k hk => hF k (Finset.mem_insert_of_mem hk)
      have hsum : (fun s y => ∑ k ∈ insert a t, F k s y) =
          fun s y => F a s y + ∑ k ∈ t, F k s y :=
        funext fun s => funext fun y => Finset.sum_insert ha
      rw [hsum, X.E_add hFa (tameS_sum t hFt), Finset.sum_insert ha, ih hFt]

private lemma E_sum4 {F : ι → ι → ι → ι → Fn ι σ}
    (hF : ∀ α β γ γ', TameS (F α β γ γ')) :
    X.E (fun s y => ∑ α, ∑ β, ∑ γ, ∑ γ', F α β γ γ' s y) =
      ∑ α, ∑ β, ∑ γ, ∑ γ', X.E (F α β γ γ') := by
  have h3 : ∀ α β γ, TameS (fun s y => ∑ γ', F α β γ γ' s y) :=
    fun α β γ => tameS_sum Finset.univ fun γ' _ => hF α β γ γ'
  have h2 : ∀ α β, TameS (fun s y => ∑ γ, ∑ γ', F α β γ γ' s y) :=
    fun α β => tameS_sum Finset.univ fun γ _ => h3 α β γ
  have h1 : ∀ α, TameS (fun s y => ∑ β, ∑ γ, ∑ γ', F α β γ γ' s y) :=
    fun α => tameS_sum Finset.univ fun β _ => h2 α β
  rw [X.E_sum Finset.univ fun α _ => h1 α]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [X.E_sum Finset.univ fun β _ => h2 α β]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [X.E_sum Finset.univ fun γ _ => h3 α β γ]
  refine Finset.sum_congr rfl fun γ _ => ?_
  exact X.E_sum Finset.univ fun γ' _ => hF α β γ γ'

private lemma E_nonneg {b : Fn ι σ} (hb : ∀ s y, 0 ≤ b s y) : 0 ≤ X.E b := by
  unfold E
  refine Finset.sum_nonneg fun s _ => ?_
  exact integral_nonneg fun y => mul_nonneg (Real.exp_nonneg _) (hb s y)

private lemma cond_const_mul (i : ℕ) (r : ℝ) (b : Fn ι σ) (y : ι → ℝ) :
    X.cond i (fun s y => r * b s y) y = r * X.cond i b y :=
  X.cond_pull (fun _ => r) (fun _ _ _ => rfl) b y

private lemma cond_const {i : ℕ} (hi : i < X.L) (r : ℝ) (y : ι → ℝ) :
    X.cond i (fun _ _ => r) y = r := by
  have h := X.cond_const_mul i r (fun _ _ => 1) y
  simp only [mul_one, X.cond_one hi y] at h
  exact h

private lemma cond_sub {i : ℕ} {b b' : Fn ι σ} (hb : TameS b) (hb' : TameS b') (y : ι → ℝ) :
    X.cond i (fun s y => b s y - b' s y) y = X.cond i b y - X.cond i b' y := by
  have h1 : (fun s y => b s y - b' s y) = fun s y => b s y + (-1) * b' s y :=
    funext fun s => funext fun u => by ring
  rw [h1, X.cond_add hb (tameS_const_mul hb' (-1)) y, X.cond_const_mul i (-1) b' y]
  ring

private lemma cond_sum {κ : Type} [DecidableEq κ] {i : ℕ} (hi : i < X.L) (t : Finset κ)
    {F : κ → Fn ι σ} (hF : ∀ k ∈ t, TameS (F k)) (y : ι → ℝ) :
    X.cond i (fun s y => ∑ k ∈ t, F k s y) y = ∑ k ∈ t, X.cond i (F k) y := by
  induction t using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact X.cond_const hi 0 y
  | @insert a t ha ih =>
      have hFa : TameS (F a) := hF a (Finset.mem_insert_self a t)
      have hFt : ∀ k ∈ t, TameS (F k) := fun k hk => hF k (Finset.mem_insert_of_mem hk)
      have hsum : (fun s y => ∑ k ∈ insert a t, F k s y) =
          fun s y => F a s y + ∑ k ∈ t, F k s y :=
        funext fun s => funext fun u => Finset.sum_insert ha
      rw [hsum, X.cond_add hFa (tameS_sum t hFt) y, Finset.sum_insert ha, ih hFt]

private lemma a_mono {i j : ℕ} (hij : i ≤ j) (hjL : j ≤ X.L) : X.a i ≤ X.a j := by
  induction j with
  | zero =>
      have hi : i = 0 := Nat.le_zero.mp hij
      subst hi
      exact le_rfl
  | succ j ih =>
      by_cases h : i = j + 1
      · subst h
        exact le_rfl
      · have hij' : i ≤ j := by omega
        have hjL' : j < X.L := by omega
        exact (ih hij' hjL'.le).trans (X.inc j hjL').le

private lemma a_pos (i : ℕ) (hi : i ≤ X.L) : 0 < X.a i :=
  lt_of_lt_of_le X.pos (X.a_mono (Nat.zero_le i) hi)

private lemma del_nonneg {i : ℕ} (hi : i < X.L) : 0 ≤ X.del i :=
  sub_nonneg.mpr (X.inc i hi).le

private lemma sum_del_range (n : ℕ) :
    ∑ i ∈ Finset.range n, X.del i = X.a n - X.a 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      unfold del
      ring

private lemma sum_c_range (n : ℕ) :
    ∑ i ∈ Finset.range n, X.c i = (X.a 0)⁻¹ - (X.a n)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      unfold c
      ring

private lemma sum_ite_ge_range (f : ℕ → ℝ) (l : ℕ) :
    ∀ n, l ≤ n →
      (∑ i ∈ Finset.range l, f i) +
        (∑ i ∈ Finset.range n, if l ≤ i then f i else 0) =
      ∑ i ∈ Finset.range n, f i := by
  intro n hln
  induction n with
  | zero =>
      have hl : l = 0 := Nat.le_zero.mp hln
      subst hl
      simp
  | succ n ih =>
      by_cases h : l ≤ n
      · rw [Finset.sum_range_succ, Finset.sum_range_succ, if_pos h, ← ih h]
        ring
      · have hln' : l = n + 1 := by omega
        subst hln'
        have h0 : ∑ i ∈ Finset.range (n + 1), (if n + 1 ≤ i then f i else 0) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          rw [Finset.mem_range] at hi
          rw [if_neg (by omega)]
        rw [h0, add_zero]

private lemma sum_c_ge {l : ℕ} (hl : l ≤ X.L) :
    (∑ j ∈ Finset.range X.L, if l ≤ j then X.c j else 0) = (X.a l)⁻¹ - 1 := by
  have h := sum_ite_ge_range X.c l X.L hl
  rw [X.sum_c_range l, X.sum_c_range X.L, X.top, inv_one] at h
  linarith

private lemma sum_del_gt {l : ℕ} (hl : l < X.L) :
    (∑ i ∈ Finset.range X.L, if l < i then X.del i else 0) = 1 - X.a (l + 1) := by
  have hite :
      (∑ i ∈ Finset.range X.L, if l < i then X.del i else 0) =
        ∑ i ∈ Finset.range X.L, if l + 1 ≤ i then X.del i else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : l < i
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  have h := sum_ite_ge_range X.del (l + 1) X.L hl
  rw [X.sum_del_range (l + 1), X.sum_del_range X.L, X.top] at h
  linarith [hite, h]

private lemma coeff_eq_c {l : ℕ} (hl : l < X.L) :
    X.del l + X.del l * ((X.a l)⁻¹ - 1) + X.c l * (1 - X.a (l + 1)) = X.c l := by
  have h1 : X.a l ≠ 0 := (X.a_pos l hl.le).ne'
  have h2 : X.a (l + 1) ≠ 0 := (X.a_pos (l + 1) hl).ne'
  unfold del c
  field_simp [h1, h2]
  ring

private lemma pd_const (r : ℝ) (α : ι) (y : ι → ℝ) :
    pd α (fun _ : ι → ℝ => r) y = 0 := by
  unfold pd
  rw [(hasFDerivAt_const r y).fderiv]
  simp

private lemma pd_const_mul {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (r : ℝ) (α : ι) (y : ι → ℝ) :
    pd α (fun u => r * f u) y = r * pd α f y := by
  rw [pd_mul contDiff_const hf α y, pd_const r α y, zero_mul, zero_add]

private lemma pd_div_const {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (r : ℝ) (α : ι) (y : ι → ℝ) :
    pd α (fun u => f u / r) y = pd α f y / r := by
  have h : (fun u => f u / r) = fun u => r⁻¹ * f u := funext fun u => div_eq_inv_mul _ _
  rw [h, pd_const_mul hf r⁻¹ α y, div_eq_inv_mul]

private lemma pd_sub {f g : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (α : ι) (y : ι → ℝ) :
    pd α (fun u => f u - g u) y = pd α f y - pd α g y := by
  have h : (fun u => f u - g u) = fun u => f u + (-1) * g u := funext fun u => by ring
  rw [h, pd_add hf (contDiff_const.mul hg) α y, pd_const_mul hg (-1) α y]
  ring

private lemma pd_sum {κ : Type} [DecidableEq κ] (t : Finset κ) {F : κ → (ι → ℝ) → ℝ}
    (hF : ∀ k ∈ t, ContDiff ℝ 1 (F k)) (α : ι) (y : ι → ℝ) :
    ContDiff ℝ 1 (fun u => ∑ k ∈ t, F k u) ∧
    pd α (fun u => ∑ k ∈ t, F k u) y = ∑ k ∈ t, pd α (F k) y := by
  induction t using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact ⟨contDiff_const, pd_const 0 α y⟩
  | @insert a t ha ih =>
      have hFa : ContDiff ℝ 1 (F a) := hF a (Finset.mem_insert_self a t)
      have hFt : ∀ k ∈ t, ContDiff ℝ 1 (F k) := fun k hk => hF k (Finset.mem_insert_of_mem hk)
      obtain ⟨hcd, hpd⟩ := ih hFt
      have hfun : (fun u => ∑ k ∈ insert a t, F k u) = fun u => F a u + ∑ k ∈ t, F k u :=
        funext fun u => Finset.sum_insert ha
      rw [hfun, Finset.sum_insert ha]
      exact ⟨hFa.add hcd, by rw [pd_add hFa hcd α y, hpd]⟩

private lemma tame_B {i : ℕ} (hi : i < X.L) (α β : ι) : Tame (X.B i α β) :=
  (((X.mild i hi).2 β).pd α).mono (Finset.empty_subset _)

private lemma tame_H (α β : ι) : Tame (X.H α β) :=
  Reg.sum (Finset.range X.L) fun i hi => (X.tame_B (Finset.mem_range.mp hi) α β).const_mul (X.c i)

private lemma B_symm {i : ℕ} (hi : i < X.L) (α β : ι) (y : ι → ℝ) :
    X.B i α β y = X.B i β α y := by
  have hcd2 : ContDiff ℝ 2 (X.g i) := by simpa using (X.mild i hi).contDiff 2
  exact congr_fun (pd_comm hcd2 α β) y

private lemma H_symm (α β : ι) (y : ι → ℝ) :
    X.H α β y = X.H β α y := by
  unfold H
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [X.B_symm (Finset.mem_range.mp hi) α β y]

private lemma B_eq_zero_of_gt_right {i : ℕ} (hi : i < X.L) {β γ : ι}
    (hγ : i < X.lev γ) (y : ι → ℝ) : X.B i β γ y = 0 := by
  unfold B
  have h0 : pd γ (X.g i) = fun _ => 0 := funext (X.pd_g_later hi γ hγ)
  rw [h0, pd_const 0 β y]

private lemma B_eq_zero_of_gt_left {i : ℕ} (hi : i < X.L) {β γ : ι}
    (hβ : i < X.lev β) (y : ι → ℝ) : X.B i β γ y = 0 := by
  rw [X.B_symm hi β γ y]
  exact X.B_eq_zero_of_gt_right hi hβ y

private lemma pd_prefix {f : (ι → ℝ) → ℝ} (hcd : ContDiff ℝ 1 f) {i : ℕ}
    (hpre : ∀ y z, (∀ δ, X.lev δ ≤ i → y δ = z δ) → f y = f z)
    (α : ι) (y z : ι → ℝ) (hyz : ∀ δ, X.lev δ ≤ i → y δ = z δ) :
    pd α f y = pd α f z := by
  let I : ι → ι → ℝ := fun γ δ => if γ = δ then 1 else 0
  have haff : ∀ u δ, affine I (z - y) u δ = z δ - y δ + u δ := fun u δ => by
    simp [affine, I]
  have hfun : (fun u => f (affine I (z - y) u)) = f := by
    funext u
    apply hpre
    intro δ hδ
    rw [haff u δ, hyz δ hδ]
    ring
  have hy : affine I (z - y) y = z := by
    funext δ
    rw [haff y δ]
    ring
  have hpd := pd_comp_affine hcd I (z - y) α y
  rw [hfun, hy] at hpd
  rw [hpd]
  simp [I]

private lemma pd_g_prefix {i : ℕ} (hi : i < X.L) (γ : ι) (y z : ι → ℝ)
    (hyz : ∀ δ, X.lev δ ≤ i → y δ = z δ) :
    pd γ (X.g i) y = pd γ (X.g i) z :=
  X.pd_prefix (X.mild i hi).1 (X.prefix_only i hi) γ y z hyz

private lemma B_prefix {i : ℕ} (hi : i < X.L) (β γ : ι) (y z : ι → ℝ)
    (hyz : ∀ δ, X.lev δ ≤ i → y δ = z δ) :
    X.B i β γ y = X.B i β γ z :=
  X.pd_prefix (((X.mild i hi).2 γ) 1).1 (X.pd_g_prefix hi γ) β y z hyz

private lemma p_eq (β : ι) (s : σ) (y : ι → ℝ) :
    X.p β s y = X.slope s β - ∑ i ∈ Finset.range X.L, X.c i * pd β (X.g i) y := by
  have hJ : X.J s = fun u => (X.base s + ∑ γ, X.slope s γ * u γ) -
      ∑ i ∈ Finset.range X.L, X.c i * X.g i u := funext (X.J_eq s)
  have hlin : ∀ γ ∈ (Finset.univ : Finset ι),
      ContDiff ℝ 1 (fun u : ι → ℝ => X.slope s γ * u γ) :=
    fun γ _ => contDiff_const.mul (mild_coord (W := (∅ : Finset ι)) γ).1
  obtain ⟨hsum1_cd, hsum1_pd⟩ := pd_sum Finset.univ hlin β y
  have hgi : ∀ i ∈ Finset.range X.L, ContDiff ℝ 1 (fun u => X.c i * X.g i u) :=
    fun i hi => contDiff_const.mul (X.mild i (Finset.mem_range.mp hi)).1
  obtain ⟨hsum2_cd, hsum2_pd⟩ := pd_sum (Finset.range X.L) hgi β y
  unfold p
  rw [hJ, pd_sub (contDiff_const.add hsum1_cd) hsum2_cd β y,
    pd_add contDiff_const hsum1_cd β y, pd_const, zero_add, hsum1_pd, hsum2_pd]
  have h1 : (∑ γ, pd β (fun u => X.slope s γ * u γ) y) = X.slope s β := by
    have hterm : ∀ γ, pd β (fun u => X.slope s γ * u γ) y =
        X.slope s γ * (if β = γ then 1 else 0) := fun γ => by
      rw [pd_const_mul (mild_coord (W := (∅ : Finset ι)) γ).1 (X.slope s γ) β y,
        pd_coord β γ y]
    simp_rw [hterm]
    simp
  have h2 : (∑ i ∈ Finset.range X.L, pd β (fun u => X.c i * X.g i u) y) =
      ∑ i ∈ Finset.range X.L, X.c i * pd β (X.g i) y := by
    refine Finset.sum_congr rfl fun i hi => ?_
    exact pd_const_mul (X.mild i (Finset.mem_range.mp hi)).1 (X.c i) β y
  rw [h1, h2]

private lemma pd_p (α β : ι) (s : σ) (y : ι → ℝ) :
    pd α (X.p β s) y = -X.H α β y := by
  have hp : X.p β s = fun u => X.slope s β - ∑ i ∈ Finset.range X.L, X.c i * pd β (X.g i) u :=
    funext (X.p_eq β s)
  have hpgi : ∀ i ∈ Finset.range X.L, ContDiff ℝ 1 (fun u => X.c i * pd β (X.g i) u) :=
    fun i hi => contDiff_const.mul (((X.mild i (Finset.mem_range.mp hi)).2 β) 1).1
  obtain ⟨hsum_cd, hsum_pd⟩ := pd_sum (Finset.range X.L) hpgi α y
  rw [hp, pd_sub contDiff_const hsum_cd α y, pd_const, zero_sub, hsum_pd]
  unfold H
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  exact pd_const_mul (((X.mild i (Finset.mem_range.mp hi)).2 β) 1).1 (X.c i) α y

private lemma pd_quad (A : X.Direction) {f : ι → (ι → ℝ) → ℝ}
    (hf : ∀ γ, ContDiff ℝ 1 (f γ)) (β : ι) (y : ι → ℝ) :
    ContDiff ℝ 1 (fun u => ∑ γ, ∑ γ', A.A γ γ' * f γ u * f γ' u) ∧
    pd β (fun u => ∑ γ, ∑ γ', A.A γ γ' * f γ u * f γ' u) y =
      2 * ∑ γ, ∑ γ', A.A γ γ' * pd β (f γ) y * f γ' y := by
  have hterm : ∀ γ γ',
      ContDiff ℝ 1 (fun u => A.A γ γ' * f γ u * f γ' u) ∧
      pd β (fun u => A.A γ γ' * f γ u * f γ' u) y =
        A.A γ γ' * pd β (f γ) y * f γ' y + A.A γ γ' * f γ y * pd β (f γ') y := by
    intro γ γ'
    have h1 : ContDiff ℝ 1 (fun u => A.A γ γ' * f γ u) := contDiff_const.mul (hf γ)
    refine ⟨h1.mul (hf γ'), ?_⟩
    rw [pd_mul h1 (hf γ') β y, pd_const_mul (hf γ) (A.A γ γ') β y]
  have hinner : ∀ γ,
      ContDiff ℝ 1 (fun u => ∑ γ', A.A γ γ' * f γ u * f γ' u) ∧
      pd β (fun u => ∑ γ', A.A γ γ' * f γ u * f γ' u) y =
        ∑ γ', (A.A γ γ' * pd β (f γ) y * f γ' y + A.A γ γ' * f γ y * pd β (f γ') y) := by
    intro γ
    obtain ⟨hcd, hpd⟩ := pd_sum Finset.univ (fun γ' _ => (hterm γ γ').1) β y
    refine ⟨hcd, ?_⟩
    rw [hpd]
    exact Finset.sum_congr rfl fun γ' _ => (hterm γ γ').2
  obtain ⟨hcd, hpd⟩ := pd_sum Finset.univ (fun γ _ => (hinner γ).1) β y
  refine ⟨hcd, ?_⟩
  rw [hpd]
  have h2 :
      (∑ γ, pd β (fun u => ∑ γ', A.A γ γ' * f γ u * f γ' u) y) =
        (∑ γ, ∑ γ', A.A γ γ' * pd β (f γ) y * f γ' y) +
        (∑ γ, ∑ γ', A.A γ γ' * f γ y * pd β (f γ') y) := by
    calc
      (∑ γ, pd β (fun u => ∑ γ', A.A γ γ' * f γ u * f γ' u) y)
          = ∑ γ, ∑ γ', (A.A γ γ' * pd β (f γ) y * f γ' y +
              A.A γ γ' * f γ y * pd β (f γ') y) :=
            Finset.sum_congr rfl fun γ _ => (hinner γ).2
      _ = ∑ γ, ((∑ γ', A.A γ γ' * pd β (f γ) y * f γ' y) +
            ∑ γ', A.A γ γ' * f γ y * pd β (f γ') y) :=
            Finset.sum_congr rfl fun γ _ => Finset.sum_add_distrib
      _ = (∑ γ, ∑ γ', A.A γ γ' * pd β (f γ) y * f γ' y) +
            (∑ γ, ∑ γ', A.A γ γ' * f γ y * pd β (f γ') y) := Finset.sum_add_distrib
  have hsymm :
      (∑ γ, ∑ γ', A.A γ γ' * f γ y * pd β (f γ') y) =
        ∑ γ, ∑ γ', A.A γ γ' * pd β (f γ) y * f γ' y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun γ' _ => ?_
    rw [A.symm γ' γ]
    ring
  rw [h2, hsymm]
  ring

private lemma pd_U (A : X.Direction) (β : ι) (s : σ) (y : ι → ℝ) :
    pd β (A.U s) y =
      - ∑ i ∈ Finset.range X.L, X.c i *
          ∑ γ, ∑ γ', A.A γ γ' * X.B i β γ y * (X.p γ' s y - pd γ' (X.g i) y) := by
  let q1 : (ι → ℝ) → ℝ := fun u => ∑ γ, ∑ γ', A.A γ γ' * X.p γ s u * X.p γ' s u
  let q2 : ℕ → (ι → ℝ) → ℝ := fun i u =>
    X.c i * ∑ γ, ∑ γ', A.A γ γ' * pd γ (X.g i) u * pd γ' (X.g i) u
  obtain ⟨hq1_cd, hq1_pd⟩ := X.pd_quad A (fun γ => ((X.tame_p γ s) 1).1) β y
  have hq2i : ∀ i ∈ Finset.range X.L,
      ContDiff ℝ 1 (q2 i) ∧
      pd β (q2 i) y =
        2 * (X.c i * ∑ γ, ∑ γ', A.A γ γ' * X.B i β γ y * pd γ' (X.g i) y) := by
    intro i hi
    have hi' : i < X.L := Finset.mem_range.mp hi
    obtain ⟨hcd, hpd⟩ := X.pd_quad A (fun γ => (((X.mild i hi').2 γ) 1).1) β y
    refine ⟨contDiff_const.mul hcd, ?_⟩
    rw [pd_const_mul hcd (X.c i) β y, hpd]
    exact mul_left_comm (X.c i) 2 _
  obtain ⟨hq2_cd, hq2_pd⟩ := pd_sum (Finset.range X.L) (fun i hi => (hq2i i hi).1) β y
  have hU : A.U s = fun u => (q1 u + ∑ i ∈ Finset.range X.L, q2 i u) / 2 := rfl
  rw [hU, pd_div_const (hq1_cd.add hq2_cd) 2 β y, pd_add hq1_cd hq2_cd β y, hq1_pd, hq2_pd]
  have hS1 :
      (∑ γ, ∑ γ', A.A γ γ' * pd β (X.p γ s) y * X.p γ' s y) =
        - ∑ i ∈ Finset.range X.L, X.c i *
            ∑ γ, ∑ γ', A.A γ γ' * X.B i β γ y * X.p γ' s y := by
    calc
      (∑ γ, ∑ γ', A.A γ γ' * pd β (X.p γ s) y * X.p γ' s y)
          = ∑ γ, ∑ γ', -(∑ i ∈ Finset.range X.L,
              X.c i * (A.A γ γ' * X.B i β γ y * X.p γ' s y)) := by
            refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun γ' _ => ?_
            rw [X.pd_p β γ s y]
            unfold H
            rw [mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = - ∑ γ, ∑ γ', ∑ i ∈ Finset.range X.L,
              X.c i * (A.A γ γ' * X.B i β γ y * X.p γ' s y) := by
            simp_rw [Finset.sum_neg_distrib]
      _ = - ∑ γ, ∑ i ∈ Finset.range X.L, ∑ γ',
              X.c i * (A.A γ γ' * X.B i β γ y * X.p γ' s y) := by
            congr 1
            exact Finset.sum_congr rfl fun γ _ => Finset.sum_comm
      _ = - ∑ i ∈ Finset.range X.L, ∑ γ, ∑ γ',
              X.c i * (A.A γ γ' * X.B i β γ y * X.p γ' s y) := by
            congr 1
            exact Finset.sum_comm
      _ = - ∑ i ∈ Finset.range X.L, X.c i *
              ∑ γ, ∑ γ', A.A γ γ' * X.B i β γ y * X.p γ' s y := by
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun γ _ => ?_
            rw [Finset.mul_sum]
  have hS2 :
      (∑ i ∈ Finset.range X.L, pd β (q2 i) y) =
        2 * ∑ i ∈ Finset.range X.L, X.c i *
            ∑ γ, ∑ γ', A.A γ γ' * X.B i β γ y * pd γ' (X.g i) y := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => (hq2i i hi).2
  rw [hS1, hS2]
  have hdiff :
      (∑ i ∈ Finset.range X.L, X.c i * ∑ γ, ∑ γ', A.A γ γ' * X.B i β γ y * X.p γ' s y) -
        (∑ i ∈ Finset.range X.L, X.c i * ∑ γ, ∑ γ', A.A γ γ' * X.B i β γ y * pd γ' (X.g i) y) =
      ∑ i ∈ Finset.range X.L, X.c i *
        ∑ γ, ∑ γ', A.A γ γ' * X.B i β γ y * (X.p γ' s y - pd γ' (X.g i) y) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_sub]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun γ' _ => by ring
  linarith [hdiff]

private lemma E_B_mul_p_mul_sub {i : ℕ} (hi : i < X.L) {α β γ γ' : ι}
    (hα : X.lev α ≤ i) (hγ' : X.lev γ' ≤ i) :
    X.E (fun s y => X.B i β γ y * X.p α s y * (X.p γ' s y - pd γ' (X.g i) y)) =
      X.E (fun _ y => X.B i β γ y * (X.B i α γ' y + X.H α γ' y)) := by
  have hB : TameS (fun _ : σ => X.B i β γ) := fun _ => X.tame_B hi β γ
  have hpα : TameS (X.p α) := X.tame_p α
  have hpγ' : TameS (X.p γ') := X.tame_p γ'
  have hpgγ' : TameS (fun _ : σ => pd γ' (X.g i)) :=
    fun _ => ((X.mild i hi).2 γ').mono (Finset.empty_subset _)
  have hH : TameS (fun _ : σ => X.H α γ') := fun _ => X.tame_H α γ'
  have hBa : TameS (fun _ : σ => X.B i α γ') := fun _ => X.tame_B hi α γ'
  have hmain : TameS (fun s y => X.B i β γ y * (X.p α s y * (X.p γ' s y - pd γ' (X.g i) y))) :=
    tameS_mul hB (tameS_mul hpα (tameS_sub hpγ' hpgγ'))
  have hcond_eq : ∀ y,
      X.cond i (fun s y => X.B i β γ y * (X.p α s y * (X.p γ' s y - pd γ' (X.g i) y))) y =
        X.B i β γ y * X.B i α γ' y + X.B i β γ y * X.cond i (fun _ => X.H α γ') y := by
    intro y
    rw [X.cond_pull (X.B i β γ) (X.B_prefix hi β γ)]
    have hsub_fun :
        (fun s y => X.p α s y * (X.p γ' s y - pd γ' (X.g i) y)) =
        (fun s y => X.p α s y * X.p γ' s y - pd γ' (X.g i) y * X.p α s y) :=
      funext fun s => funext fun u => by ring
    rw [hsub_fun, X.cond_sub (tameS_mul hpα hpγ') (tameS_mul hpgγ' hpα) y,
      X.cond_pull (pd γ' (X.g i)) (X.pd_g_prefix hi γ') (X.p α) y,
      X.cond_score hi α hα y, mul_comm (pd γ' (X.g i) y) (pd α (X.g i) y),
      X.cond_score_cov hi α γ' hα hγ' y, mul_add]
  have hE_H :
      X.E (fun _ y => X.B i β γ y * X.cond i (fun _ => X.H α γ') y) =
        X.E (fun _ y => X.B i β γ y * X.H α γ' y) := by
    rw [← X.E_cond hi (tameS_mul hB hH)]
    refine X.E_congr fun _ y => ?_
    exact (X.cond_pull (X.B i β γ) (X.B_prefix hi β γ) (fun _ => X.H α γ') y).symm
  have hcondH_tame : TameS (fun _ : σ => X.cond i (fun _ => X.H α γ')) :=
    fun _ => X.cond_tame hi hH
  calc
    X.E (fun s y => X.B i β γ y * X.p α s y * (X.p γ' s y - pd γ' (X.g i) y))
        = X.E (fun s y => X.B i β γ y * (X.p α s y * (X.p γ' s y - pd γ' (X.g i) y))) :=
          X.E_congr fun s y => by ring
    _ = X.E (fun _ => X.cond i
          (fun s y => X.B i β γ y * (X.p α s y * (X.p γ' s y - pd γ' (X.g i) y)))) :=
          (X.E_cond hi hmain).symm
    _ = X.E (fun _ y => X.B i β γ y * X.B i α γ' y +
          X.B i β γ y * X.cond i (fun _ => X.H α γ') y) :=
          X.E_congr fun _ y => hcond_eq y
    _ = X.E (fun _ y => X.B i β γ y * X.B i α γ' y) +
          X.E (fun _ y => X.B i β γ y * X.cond i (fun _ => X.H α γ') y) :=
          X.E_add (tameS_mul hB hBa) (tameS_mul hB hcondH_tame)
    _ = X.E (fun _ y => X.B i β γ y * X.B i α γ' y) +
          X.E (fun _ y => X.B i β γ y * X.H α γ' y) := by rw [hE_H]
    _ = X.E (fun _ y => X.B i β γ y * X.B i α γ' y + X.B i β γ y * X.H α γ' y) :=
          (X.E_add (tameS_mul hB hBa) (tameS_mul hB hH)).symm
    _ = X.E (fun _ y => X.B i β γ y * (X.B i α γ' y + X.H α γ' y)) :=
          X.E_congr fun _ y => by ring

private lemma E_term_eq (A : X.Direction) {i : ℕ} (hi : i < X.L) (α β γ γ' : ι) :
    X.E (fun s y => A.A α β * A.A γ γ' *
        (X.B i β γ y * X.p α s y * (X.p γ' s y - pd γ' (X.g i) y))) =
      X.E (fun _ y => A.A α β * A.A γ γ' * (X.B i β γ y * (X.B i α γ' y + X.H α γ' y))) := by
  by_cases hαβ : X.lev α = X.lev β
  · by_cases hγγ' : X.lev γ = X.lev γ'
    · by_cases hβi : X.lev β ≤ i
      · by_cases hγi : X.lev γ ≤ i
        · have hαi : X.lev α ≤ i := by omega
          have hγ'i : X.lev γ' ≤ i := by omega
          rw [X.E_const_mul, X.E_const_mul, X.E_B_mul_p_mul_sub hi hαi hγ'i]
        · have hB : ∀ y, X.B i β γ y = 0 :=
            fun y => X.B_eq_zero_of_gt_right hi (Nat.lt_of_not_ge hγi) y
          simp [hB]
      · have hB : ∀ y, X.B i β γ y = 0 :=
          fun y => X.B_eq_zero_of_gt_left hi (Nat.lt_of_not_ge hβi) y
        simp [hB]
    · simp [A.block γ γ' hγγ']
  · simp [A.block α β hαβ]

theorem dual_split {w x : Fn ι σ} (hw : TameS w) (hx : TameS x) (r m : ℝ)
    (h : ∀ s y, w s y + ∑ i ∈ Finset.range X.L, X.c i * X.cond i w y = r * x s y - m)
    (h0 : X.E w = 0) : X.E (fun s y => x s y * w s y) = r * X.dual x := by
  let x' : Fn ι σ := fun s y => r * x s y - m
  have hcw_tame : ∀ i ∈ Finset.range X.L, TameS (fun _ : σ => fun y => X.c i * X.cond i w y) :=
    fun i hi _ => (X.cond_tame (Finset.mem_range.mp hi) hw).const_mul (X.c i)
  have hm : m = r * X.E x := by
    have hE : X.E (fun s y => w s y + ∑ i ∈ Finset.range X.L, X.c i * X.cond i w y) = X.E x' :=
      X.E_congr h
    rw [X.E_add hw (tameS_sum (Finset.range X.L) hcw_tame),
      X.E_sum (Finset.range X.L) hcw_tame] at hE
    have hsum0 : ∑ i ∈ Finset.range X.L, X.E (fun _ y => X.c i * X.cond i w y) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [X.E_const_mul (X.c i) (fun _ => X.cond i w),
        X.E_cond (Finset.mem_range.mp hi) hw, h0, mul_zero]
    rw [h0, hsum0, add_zero] at hE
    have hEx' : X.E x' = r * X.E x - m := by
      change X.E (fun s y => r * x s y - m) = r * X.E x - m
      rw [X.E_sub (tameS_const_mul hx r) (tameS_const m), X.E_const_mul r x, X.E_const m]
    linarith
  have hcond_x' : ∀ i ∈ Finset.range X.L, ∀ y,
      X.cond i x' y =
        X.cond i w y +
          (∑ j ∈ Finset.range X.L, if i ≤ j then X.c j else 0) * X.cond i w y +
          ∑ j ∈ Finset.range X.L, if j < i then X.c j * X.cond j w y else 0 := by
    intro i hi y
    have hi' : i < X.L := Finset.mem_range.mp hi
    have hEq : x' = fun s y => w s y + ∑ j ∈ Finset.range X.L, X.c j * X.cond j w y :=
      funext fun s => funext fun u => (h s u).symm
    rw [hEq, X.cond_add hw (tameS_sum (Finset.range X.L) hcw_tame) y,
      X.cond_sum hi' (Finset.range X.L) hcw_tame y]
    have hsplit :
        (∑ j ∈ Finset.range X.L, X.cond i (fun _ y => X.c j * X.cond j w y) y) =
          (∑ j ∈ Finset.range X.L, if i ≤ j then X.c j * X.cond i w y else 0) +
          (∑ j ∈ Finset.range X.L, if j < i then X.c j * X.cond j w y else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < X.L := Finset.mem_range.mp hj
      rw [X.cond_const_mul i (X.c j) (fun _ => X.cond j w) y]
      by_cases hij : i ≤ j
      · have hnot : ¬ j < i := by omega
        rw [if_pos hij, if_neg hnot, add_zero, X.cond_cond hij hj' hw y]
      · have hji : j < i := by omega
        rw [if_neg hij, if_pos hji, zero_add, X.cond_cond' (Nat.le_of_lt hji) hi' hw y]
    rw [hsplit, ← add_assoc]
    congr 1; congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have hsum_del_x' : ∀ y,
      (∑ i ∈ Finset.range X.L, X.del i * X.cond i x' y) =
        ∑ i ∈ Finset.range X.L, X.c i * X.cond i w y := by
    intro y
    have h1 :
        (∑ i ∈ Finset.range X.L, X.del i * X.cond i x' y) =
          (∑ i ∈ Finset.range X.L,
            (X.del i + X.del i * ((X.a i)⁻¹ - 1)) * X.cond i w y) +
          (∑ i ∈ Finset.range X.L,
            ∑ j ∈ Finset.range X.L,
              if j < i then X.del i * (X.c j * X.cond j w y) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < X.L := Finset.mem_range.mp hi
      rw [hcond_x' i hi y, X.sum_c_ge hi'.le]
      have hpush :
          X.del i * (∑ j ∈ Finset.range X.L, if j < i then X.c j * X.cond j w y else 0) =
            ∑ j ∈ Finset.range X.L, if j < i then X.del i * (X.c j * X.cond j w y) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      rw [mul_add, mul_add, hpush]
      ring
    have h2 :
        (∑ i ∈ Finset.range X.L, ∑ j ∈ Finset.range X.L,
            if j < i then X.del i * (X.c j * X.cond j w y) else 0) =
          ∑ j ∈ Finset.range X.L, (X.c j * (1 - X.a (j + 1))) * X.cond j w y := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < X.L := Finset.mem_range.mp hj
      have hpull :
          (∑ i ∈ Finset.range X.L, if j < i then X.del i * (X.c j * X.cond j w y) else 0) =
            (∑ i ∈ Finset.range X.L, if j < i then X.del i else 0) * (X.c j * X.cond j w y) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
      rw [hpull, X.sum_del_gt hj']
      ring
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' : l < X.L := Finset.mem_range.mp hl
    have hc := X.coeff_eq_c hl'
    calc
      (X.del l + X.del l * ((X.a l)⁻¹ - 1)) * X.cond l w y +
          X.c l * (1 - X.a (l + 1)) * X.cond l w y
          = (X.del l + X.del l * ((X.a l)⁻¹ - 1) + X.c l * (1 - X.a (l + 1))) * X.cond l w y := by
            ring
      _ = X.c l * X.cond l w y := by rw [hc]
  have hcond_x'_eq : ∀ i ∈ Finset.range X.L, ∀ y,
      X.cond i x' y = r * X.cond i x y - m := by
    intro i hi y
    have hi' : i < X.L := Finset.mem_range.mp hi
    change X.cond i (fun s y => r * x s y - m) y = r * X.cond i x y - m
    rw [X.cond_sub (tameS_const_mul hx r) (tameS_const m) y,
      X.cond_const_mul i r x y, X.cond_const hi' m y]
  have hw_eq : ∀ s y,
      w s y = r * (x s y - (∑ i ∈ Finset.range X.L, X.del i * X.cond i x y) - X.a 0 * X.E x) := by
    intro s y
    have hsum_x' :
        (∑ i ∈ Finset.range X.L, X.del i * X.cond i x' y) =
          r * (∑ i ∈ Finset.range X.L, X.del i * X.cond i x y) - m * (1 - X.a 0) := by
      calc
        (∑ i ∈ Finset.range X.L, X.del i * X.cond i x' y)
            = ∑ i ∈ Finset.range X.L, (r * (X.del i * X.cond i x y) - m * X.del i) := by
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [hcond_x'_eq i hi y]
              ring
        _ = (∑ i ∈ Finset.range X.L, r * (X.del i * X.cond i x y)) -
              ∑ i ∈ Finset.range X.L, m * X.del i := by rw [Finset.sum_sub_distrib]
        _ = r * (∑ i ∈ Finset.range X.L, X.del i * X.cond i x y) -
              m * (∑ i ∈ Finset.range X.L, X.del i) := by
              rw [← Finset.mul_sum, ← Finset.mul_sum]
        _ = r * (∑ i ∈ Finset.range X.L, X.del i * X.cond i x y) - m * (1 - X.a 0) := by
              rw [X.sum_del_range X.L, X.top]
    have hs := h s y
    have hsd := hsum_del_x' y
    have hw1 :
        w s y = r * x s y - m -
          (r * (∑ i ∈ Finset.range X.L, X.del i * X.cond i x y) - m * (1 - X.a 0)) := by
      linarith
    rw [hw1, hm]
    ring
  have hdx_tame : ∀ i ∈ Finset.range X.L,
      TameS (fun s y => X.del i * (x s y * X.cond i x y)) := fun i hi =>
    tameS_const_mul (tameS_mul hx (fun _ => X.cond_tame (Finset.mem_range.mp hi) hx)) (X.del i)
  have h1 :
      (fun s y => x s y * w s y) =
        fun s y => r * (x s y ^ 2 -
          (∑ i ∈ Finset.range X.L, X.del i * (x s y * X.cond i x y)) -
          (X.a 0 * X.E x) * x s y) := by
    funext s y
    rw [hw_eq s y]
    have hpush : x s y * ∑ i ∈ Finset.range X.L, X.del i * X.cond i x y =
        ∑ i ∈ Finset.range X.L, X.del i * (x s y * X.cond i x y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    calc
      x s y * (r * (x s y - (∑ i ∈ Finset.range X.L, X.del i * X.cond i x y) - X.a 0 * X.E x))
          = r * (x s y * x s y - x s y * (∑ i ∈ Finset.range X.L, X.del i * X.cond i x y) -
              (X.a 0 * X.E x) * x s y) := by ring
      _ = r * (x s y ^ 2 - (∑ i ∈ Finset.range X.L, X.del i * (x s y * X.cond i x y)) -
              (X.a 0 * X.E x) * x s y) := by rw [hpush]; ring
  rw [h1, X.E_const_mul r]
  congr 1
  rw [X.E_sub (tameS_sub (tameS_sq hx) (tameS_sum (Finset.range X.L) hdx_tame))
        (tameS_const_mul hx (X.a 0 * X.E x)),
    X.E_sub (tameS_sq hx) (tameS_sum (Finset.range X.L) hdx_tame),
    X.E_sum (Finset.range X.L) hdx_tame,
    X.E_const_mul (X.a 0 * X.E x) x]
  have hsum_sq :
      (∑ i ∈ Finset.range X.L, X.E (fun s y => X.del i * (x s y * X.cond i x y))) =
        ∑ i ∈ Finset.range X.L, X.del i * X.E (fun _ y => X.cond i x y ^ 2) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < X.L := Finset.mem_range.mp hi
    rw [X.E_const_mul (X.del i)]
    congr 1
    calc
      X.E (fun s y => x s y * X.cond i x y)
          = X.E (fun s y => X.cond i x y * x s y) := X.E_congr fun s y => mul_comm _ _
      _ = X.E (fun _ y => X.cond i x y * X.cond i x y) := X.E_cond_mul hi' hx hx
      _ = X.E (fun _ y => X.cond i x y ^ 2) := X.E_congr fun _ y => (sq _).symm
  rw [hsum_sq]
  unfold dual
  ring

theorem dual_nonneg {x : Fn ι σ} (hx : TameS x) : 0 ≤ X.dual x := by
  have hEx_sq : X.E x ^ 2 ≤ X.E (fun s y => x s y ^ 2) := by
    let m := X.E x
    have hvar : 0 ≤ X.E (fun s y => (x s y - m) ^ 2) :=
      X.E_nonneg fun s y => sq_nonneg (x s y - m)
    have hexp :
        (fun s y => (x s y - m) ^ 2) = fun s y => (x s y ^ 2 - (2 * m) * x s y) + m ^ 2 :=
      funext fun s => funext fun y => by ring
    rw [hexp, X.E_add (tameS_sub (tameS_sq hx) (tameS_const_mul hx (2 * m))) (tameS_const (m ^ 2)),
      X.E_sub (tameS_sq hx) (tameS_const_mul hx (2 * m)), X.E_const_mul (2 * m) x,
      X.E_const (m ^ 2)] at hvar
    linarith
  have hsum :
      (∑ i ∈ Finset.range X.L, X.del i * X.E (fun _ y => X.cond i x y ^ 2)) ≤
        X.E (fun s y => x s y ^ 2) - X.a 0 * X.E (fun s y => x s y ^ 2) := by
    calc
      (∑ i ∈ Finset.range X.L, X.del i * X.E (fun _ y => X.cond i x y ^ 2))
          ≤ ∑ i ∈ Finset.range X.L, X.del i * X.E (fun s y => x s y ^ 2) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi' : i < X.L := Finset.mem_range.mp hi
            exact mul_le_mul_of_nonneg_left (X.E_cond_sq_le hi' hx) (X.del_nonneg hi')
      _ = (∑ i ∈ Finset.range X.L, X.del i) * X.E (fun s y => x s y ^ 2) :=
            (Finset.sum_mul _ _ _).symm
      _ = (1 - X.a 0) * X.E (fun s y => x s y ^ 2) := by
            rw [X.sum_del_range X.L, X.top]
      _ = X.E (fun s y => x s y ^ 2) - X.a 0 * X.E (fun s y => x s y ^ 2) := by ring
  have ha0 : X.a 0 * X.E x ^ 2 ≤ X.a 0 * X.E (fun s y => x s y ^ 2) :=
    mul_le_mul_of_nonneg_left hEx_sq X.pos.le
  unfold dual
  linarith

theorem score_U (A : X.Direction) :
    X.E (fun s y => ∑ α, ∑ β, A.A α β * X.p α s y * pd β (A.U s) y) = -A.T := by
  let Lterm : ℕ → ι → ι → ι → ι → Fn ι σ := fun i α β γ γ' s y =>
    A.A α β * A.A γ γ' * (X.B i β γ y * X.p α s y * (X.p γ' s y - pd γ' (X.g i) y))
  let Rterm : ℕ → ι → ι → ι → ι → Fn ι σ := fun i α β γ γ' _ y =>
    A.A α β * A.A γ γ' * (X.B i β γ y * (X.B i α γ' y + X.H α γ' y))
  have hL_tame : ∀ i ∈ Finset.range X.L, ∀ α β γ γ', TameS (Lterm i α β γ γ') := by
    intro i hi α β γ γ'
    have hi' : i < X.L := Finset.mem_range.mp hi
    exact tameS_const_mul
      (tameS_mul (tameS_mul (fun _ => X.tame_B hi' β γ) (X.tame_p α))
        (tameS_sub (X.tame_p γ') (fun _ => ((X.mild i hi').2 γ').mono (Finset.empty_subset _))))
      (A.A α β * A.A γ γ')
  have hR_tame : ∀ i ∈ Finset.range X.L, ∀ α β γ γ', TameS (Rterm i α β γ γ') := by
    intro i hi α β γ γ'
    have hi' : i < X.L := Finset.mem_range.mp hi
    exact tameS_const_mul
      (tameS_mul (fun _ => X.tame_B hi' β γ)
        (tameS_add (fun _ => X.tame_B hi' α γ') (fun _ => X.tame_H α γ')))
      (A.A α β * A.A γ γ')
  have hL_sum_tame : ∀ i ∈ Finset.range X.L,
      TameS (fun s y => X.c i * ∑ α, ∑ β, ∑ γ, ∑ γ', Lterm i α β γ γ' s y) := by
    intro i hi
    exact tameS_const_mul
      (tameS_sum Finset.univ fun α _ =>
        tameS_sum Finset.univ fun β _ =>
          tameS_sum Finset.univ fun γ _ =>
            tameS_sum Finset.univ fun γ' _ => hL_tame i hi α β γ γ')
      (X.c i)
  have hR_sum_tame : ∀ i ∈ Finset.range X.L,
      TameS (fun s y => X.c i * ∑ α, ∑ β, ∑ γ, ∑ γ', Rterm i α β γ γ' s y) := by
    intro i hi
    exact tameS_const_mul
      (tameS_sum Finset.univ fun α _ =>
        tameS_sum Finset.univ fun β _ =>
          tameS_sum Finset.univ fun γ _ =>
            tameS_sum Finset.univ fun γ' _ => hR_tame i hi α β γ γ')
      (X.c i)
  have hlhs_pt : ∀ s y,
      (∑ α, ∑ β, A.A α β * X.p α s y * pd β (A.U s) y) =
        - ∑ i ∈ Finset.range X.L, X.c i *
            ∑ α, ∑ β, ∑ γ, ∑ γ', Lterm i α β γ γ' s y := by
    intro s y
    have hstep1 :
        (∑ α, ∑ β, A.A α β * X.p α s y * pd β (A.U s) y) =
          - ∑ α, ∑ β, ∑ i ∈ Finset.range X.L,
              X.c i * ∑ γ, ∑ γ', Lterm i α β γ γ' s y := by
      have hinner : ∀ α β,
          A.A α β * X.p α s y * pd β (A.U s) y =
            - ∑ i ∈ Finset.range X.L, X.c i * ∑ γ, ∑ γ', Lterm i α β γ γ' s y := by
        intro α β
        rw [X.pd_U A β s y, mul_neg]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_left_comm (A.A α β * X.p α s y) (X.c i)]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ' _ => ?_
        dsimp only [Lterm]
        ring
      simp_rw [hinner, Finset.sum_neg_distrib]
    rw [hstep1]
    congr 1
    calc
      (∑ α, ∑ β, ∑ i ∈ Finset.range X.L, X.c i * ∑ γ, ∑ γ', Lterm i α β γ γ' s y)
          = ∑ α, ∑ i ∈ Finset.range X.L, ∑ β, X.c i * ∑ γ, ∑ γ', Lterm i α β γ γ' s y :=
            Finset.sum_congr rfl fun α _ => Finset.sum_comm
      _ = ∑ i ∈ Finset.range X.L, ∑ α, ∑ β, X.c i * ∑ γ, ∑ γ', Lterm i α β γ γ' s y :=
            Finset.sum_comm
      _ = ∑ i ∈ Finset.range X.L, X.c i * ∑ α, ∑ β, ∑ γ, ∑ γ', Lterm i α β γ γ' s y := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.mul_sum]
  have hrhs_pt : ∀ s y,
      (∑ i ∈ Finset.range X.L, X.c i * ∑ α, ∑ β, ∑ γ, ∑ γ', Rterm i α β γ γ' s y) =
        A.trSq (fun α β => X.H α β y) +
          ∑ i ∈ Finset.range X.L, X.c i * A.trSq (fun α β => X.B i α β y) := by
    intro s y
    have hsplit :
        (∑ i ∈ Finset.range X.L, X.c i * ∑ α, ∑ β, ∑ γ, ∑ γ', Rterm i α β γ γ' s y) =
          (∑ i ∈ Finset.range X.L, X.c i * A.trSq (fun α β => X.B i α β y)) +
          (∑ i ∈ Finset.range X.L, X.c i *
            ∑ α, ∑ β, ∑ γ, ∑ γ', A.A α β * X.B i β γ y * A.A γ γ' * X.H γ' α y) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < X.L := Finset.mem_range.mp hi
      rw [← mul_add]
      congr 1
      unfold Direction.trSq
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ =>
        Finset.sum_congr rfl fun β _ =>
          Finset.sum_congr rfl fun γ _ =>
            Finset.sum_congr rfl fun γ' _ => ?_
      dsimp only [Rterm]
      rw [X.B_symm hi' α γ' y, X.H_symm α γ' y]
      ring
    have hHpart :
        (∑ i ∈ Finset.range X.L, X.c i *
          ∑ α, ∑ β, ∑ γ, ∑ γ', A.A α β * X.B i β γ y * A.A γ γ' * X.H γ' α y) =
          A.trSq (fun α β => X.H α β y) := by
      have hpush :
          (∑ i ∈ Finset.range X.L, X.c i *
            ∑ α, ∑ β, ∑ γ, ∑ γ', A.A α β * X.B i β γ y * A.A γ γ' * X.H γ' α y) =
            ∑ i ∈ Finset.range X.L, ∑ α, ∑ β, ∑ γ, ∑ γ',
              X.c i * (A.A α β * X.B i β γ y * A.A γ γ' * X.H γ' α y) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [Finset.mul_sum]
      rw [hpush]
      unfold Direction.trSq
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ' _ => ?_
      dsimp only
      calc
        ∑ i ∈ Finset.range X.L, X.c i * (A.A α β * X.B i β γ y * A.A γ γ' * X.H γ' α y)
            = ∑ i ∈ Finset.range X.L, (X.c i * X.B i β γ y) * (A.A α β * A.A γ γ' * X.H γ' α y) :=
              Finset.sum_congr rfl fun i _ => by ring
        _ = (∑ i ∈ Finset.range X.L, X.c i * X.B i β γ y) * (A.A α β * A.A γ γ' * X.H γ' α y) :=
              (Finset.sum_mul _ _ _).symm
        _ = A.A α β * X.H β γ y * A.A γ γ' * X.H γ' α y := by
              change X.H β γ y * (A.A α β * A.A γ γ' * X.H γ' α y) = _
              ring
    rw [hsplit, hHpart, add_comm]
  calc
    X.E (fun s y => ∑ α, ∑ β, A.A α β * X.p α s y * pd β (A.U s) y)
        = X.E (fun s y => - ∑ i ∈ Finset.range X.L, X.c i *
            ∑ α, ∑ β, ∑ γ, ∑ γ', Lterm i α β γ γ' s y) := X.E_congr hlhs_pt
    _ = - X.E (fun s y => ∑ i ∈ Finset.range X.L, X.c i *
            ∑ α, ∑ β, ∑ γ, ∑ γ', Lterm i α β γ γ' s y) := X.E_neg _
    _ = - ∑ i ∈ Finset.range X.L,
            X.E (fun s y => X.c i * ∑ α, ∑ β, ∑ γ, ∑ γ', Lterm i α β γ γ' s y) := by
          rw [X.E_sum (Finset.range X.L) hL_sum_tame]
    _ = - ∑ i ∈ Finset.range X.L, X.c i *
            ∑ α, ∑ β, ∑ γ, ∑ γ', X.E (Lterm i α β γ γ') := by
          congr 1
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [X.E_const_mul (X.c i), X.E_sum4 (hL_tame i hi)]
    _ = - ∑ i ∈ Finset.range X.L, X.c i *
            ∑ α, ∑ β, ∑ γ, ∑ γ', X.E (Rterm i α β γ γ') := by
          congr 1
          refine Finset.sum_congr rfl fun i hi => ?_
          congr 1
          refine Finset.sum_congr rfl fun α _ =>
            Finset.sum_congr rfl fun β _ =>
              Finset.sum_congr rfl fun γ _ =>
                Finset.sum_congr rfl fun γ' _ =>
                  X.E_term_eq A (Finset.mem_range.mp hi) α β γ γ'
    _ = - ∑ i ∈ Finset.range X.L,
            X.E (fun s y => X.c i * ∑ α, ∑ β, ∑ γ, ∑ γ', Rterm i α β γ γ' s y) := by
          congr 1
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [X.E_const_mul (X.c i), X.E_sum4 (hR_tame i hi)]
    _ = - X.E (fun s y => ∑ i ∈ Finset.range X.L, X.c i *
            ∑ α, ∑ β, ∑ γ, ∑ γ', Rterm i α β γ γ' s y) := by
          rw [X.E_sum (Finset.range X.L) hR_sum_tame]
    _ = - A.T := by
          congr 1
          unfold Direction.T
          exact X.E_congr hrhs_pt

end SpinGlass.Chain
