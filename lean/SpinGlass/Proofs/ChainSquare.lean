-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.ChainPrefix

/-! The quadratic form on vector fields and the key inequality. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass.Chain
variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] (X : Chain ι σ)

private lemma tame_contDiff1 {f : (ι → ℝ) → ℝ} (hf : Tame f) : ContDiff ℝ 1 f := by
  simpa using hf.contDiff 1

private lemma tame_contDiff2 {f : (ι → ℝ) → ℝ} (hf : Tame f) : ContDiff ℝ 2 f := by
  simpa using hf.contDiff 2

private lemma pd_const (c : ℝ) (α : ι) (y : ι → ℝ) : pd α (fun _ : ι → ℝ => c) y = 0 := by
  simp [pd]

private lemma pd_const_mul {f : (ι → ℝ) → ℝ} (hf : Tame f) (c : ℝ) (α : ι) (y : ι → ℝ) :
    pd α (fun y => c * f y) y = c * pd α f y := by
  rw [pd_mul (tame_contDiff1 (reg_const (W := Finset.univ) c)) (tame_contDiff1 hf), pd_const]
  ring

private lemma pd_sum_tame {κ : Type} (s : Finset κ) {F : κ → (ι → ℝ) → ℝ}
    (hF : ∀ i ∈ s, Tame (F i)) (α : ι) (y : ι → ℝ) :
    pd α (fun y => ∑ i ∈ s, F i y) y = ∑ i ∈ s, pd α (F i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pd]
  | @insert a s ha ih =>
    have hFa : Tame (F a) := hF a (Finset.mem_insert_self a s)
    have hFs : ∀ i ∈ s, Tame (F i) := fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have hsum : Tame (fun y => ∑ i ∈ s, F i y) := Reg.sum s hFs
    have heq : (fun y => ∑ i ∈ insert a s, F i y) = fun y => F a y + ∑ i ∈ s, F i y := by
      ext y; exact Finset.sum_insert ha
    rw [heq, pd_add (tame_contDiff1 hFa) (tame_contDiff1 hsum), ih hFs, Finset.sum_insert ha]

private lemma TameS_add {b b' : Fn ι σ} (hb : TameS b) (hb' : TameS b') :
    TameS (fun s y => b s y + b' s y) :=
  fun s => (hb s).add (hb' s)

private lemma TameS_sub {b b' : Fn ι σ} (hb : TameS b) (hb' : TameS b') :
    TameS (fun s y => b s y - b' s y) :=
  fun s => (hb s).sub (hb' s)

private lemma TameS_mul {b b' : Fn ι σ} (hb : TameS b) (hb' : TameS b') :
    TameS (fun s y => b s y * b' s y) :=
  fun s => (hb s).mul (hb' s)

private lemma TameS_const_mul (c : ℝ) {b : Fn ι σ} (hb : TameS b) :
    TameS (fun s y => c * b s y) :=
  fun s => (hb s).const_mul c

private lemma TameS_sum {κ : Type} (s : Finset κ) {F : κ → Fn ι σ}
    (hF : ∀ i ∈ s, TameS (F i)) : TameS (fun t y => ∑ i ∈ s, F i t y) :=
  fun t => Reg.sum s fun i hi => hF i hi t

private lemma E_zero : X.E (fun _ _ => 0) = 0 := by
  simp [E]

private lemma E_add {b b' : Fn ι σ} (hb : TameS b) (hb' : TameS b') :
    X.E (fun s y => b s y + b' s y) = X.E b + X.E b' := by
  unfold E
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← integral_add (X.integrable_E hb s) (X.integrable_E hb' s)]
  congr 1; ext y; ring

private lemma E_const_mul (c : ℝ) (b : Fn ι σ) :
    X.E (fun s y => c * b s y) = c * X.E b := by
  unfold E
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← integral_const_mul]
  congr 1; ext y; ring

private lemma E_sub {b b' : Fn ι σ} (hb : TameS b) (hb' : TameS b') :
    X.E (fun s y => b s y - b' s y) = X.E b - X.E b' := by
  have h : (fun s y => b s y - b' s y) = fun s y => b s y + (-1) * b' s y := by
    ext s y; ring
  rw [h, X.E_add hb (TameS_const_mul (-1) hb'), X.E_const_mul]
  ring

private lemma E_sum {κ : Type} (s : Finset κ) {F : κ → Fn ι σ} (hF : ∀ i ∈ s, TameS (F i)) :
    X.E (fun t y => ∑ i ∈ s, F i t y) = ∑ i ∈ s, X.E (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [E]
  | @insert a s ha ih =>
    have hFa : TameS (F a) := hF a (Finset.mem_insert_self a s)
    have hFs : ∀ i ∈ s, TameS (F i) := fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have hsum : TameS (fun t y => ∑ i ∈ s, F i t y) := TameS_sum s hFs
    have heq : (fun t y => ∑ i ∈ insert a s, F i t y) = fun t y => F a t y + ∑ i ∈ s, F i t y := by
      ext t y; exact Finset.sum_insert ha
    rw [heq, X.E_add hFa hsum, ih hFs, Finset.sum_insert ha]

private lemma E_nonneg {b : Fn ι σ} (hb : ∀ s y, 0 ≤ b s y) : 0 ≤ X.E b := by
  unfold E
  refine Finset.sum_nonneg fun s _ => integral_nonneg fun y => ?_
  exact mul_nonneg (Real.exp_nonneg _) (hb s y)

private lemma cond_zero (i : ℕ) (y : ι → ℝ) : X.cond i (fun _ _ => 0) y = 0 := by
  simp [cond]

private lemma cond_const_mul (i : ℕ) (c : ℝ) (b : Fn ι σ) (y : ι → ℝ) :
    X.cond i (fun s y => c * b s y) y = c * X.cond i b y :=
  X.cond_pull (fun _ => c) (fun _ _ _ => rfl) b y

private lemma cond_sub (i : ℕ) {b b' : Fn ι σ} (hb : TameS b) (hb' : TameS b') (y : ι → ℝ) :
    X.cond i (fun s y => b s y - b' s y) y = X.cond i b y - X.cond i b' y := by
  have h : (fun s y => b s y - b' s y) = fun s y => b s y + (-1) * b' s y := by
    ext s y; ring
  rw [h, X.cond_add hb (TameS_const_mul (-1) hb'), X.cond_const_mul]
  ring

private lemma cond_sum (i : ℕ) {κ : Type} (s : Finset κ) {F : κ → Fn ι σ}
    (hF : ∀ j ∈ s, TameS (F j)) (y : ι → ℝ) :
    X.cond i (fun t y => ∑ j ∈ s, F j t y) y = ∑ j ∈ s, X.cond i (F j) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cond]
  | @insert a s ha ih =>
    have hFa : TameS (F a) := hF a (Finset.mem_insert_self a s)
    have hFs : ∀ j ∈ s, TameS (F j) := fun j hj => hF j (Finset.mem_insert_of_mem hj)
    have hsum : TameS (fun t y => ∑ j ∈ s, F j t y) := TameS_sum s hFs
    have heq : (fun t y => ∑ j ∈ insert a s, F j t y) = fun t y => F a t y + ∑ j ∈ s, F j t y := by
      ext t y; exact Finset.sum_insert ha
    rw [heq, X.cond_add hFa hsum, ih hFs, Finset.sum_insert ha]

private lemma cond_of_prefix {i : ℕ} (hi : i < X.L) (h : (ι → ℝ) → ℝ)
    (hh : ∀ y z, (∀ γ, X.lev γ ≤ i → y γ = z γ) → h y = h z) (y : ι → ℝ) :
    X.cond i (fun _ => h) y = h y := by
  have h1 : (fun (_ : σ) => h) = fun _ y => h y * (1 : ℝ) := by
    ext _ y; ring
  rw [h1, X.cond_pull h hh (fun _ _ => 1), X.cond_one hi, mul_one]

private lemma a_pos {i : ℕ} (hi : i ≤ X.L) : 0 < X.a i := by
  induction i with
  | zero => exact X.pos
  | succ i ih => exact lt_trans (ih (by omega)) (X.inc i (by omega))

private lemma sum_range_sub_from (u : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n) :
    ∑ i ∈ Finset.range n, (if m ≤ i then u (i + 1) - u i else 0) = u n - u m := by
  induction n with
  | zero =>
    have : m = 0 := Nat.eq_zero_of_le_zero hmn
    subst this; simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · have h0 : ∑ i ∈ Finset.range n, (if n + 1 ≤ i then u (i + 1) - u i else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => if_neg (by have := Finset.mem_range.mp hi; omega)
      rw [h0, if_neg (by omega)]; ring
    · have hle : m ≤ n := Nat.lt_succ_iff.mp hlt
      rw [ih hle, if_pos hle]; ring

private lemma sum_del_from {m : ℕ} (hm : m ≤ X.L) :
    ∑ j ∈ Finset.range X.L, (if m ≤ j then X.del j else 0) = 1 - X.a m := by
  have h := sum_range_sub_from X.a hm
  rw [X.top] at h
  exact h

private lemma sum_del : ∑ j ∈ Finset.range X.L, X.del j = 1 - X.a 0 := by
  simpa using X.sum_del_from (Nat.zero_le X.L)

private lemma sum_c_from {m : ℕ} (hm : m ≤ X.L) :
    ∑ i ∈ Finset.range X.L, (if m ≤ i then X.c i else 0) = (X.a m)⁻¹ - 1 := by
  have h := sum_range_sub_from (fun i => -(X.a i)⁻¹) hm
  rw [X.top, inv_one] at h
  have h1 : ∀ i, (if m ≤ i then X.c i else 0) =
      (if m ≤ i then -(X.a (i + 1))⁻¹ - -(X.a i)⁻¹ else 0) := by
    intro i; by_cases hi : m ≤ i
    · simp only [if_pos hi, c]; ring
    · simp only [if_neg hi]
  simp_rw [h1]
  linarith

private lemma scalar_inv_id (φ : ℕ → ℝ) :
    ∑ i ∈ Finset.range X.L, X.c i * φ i - ∑ j ∈ Finset.range X.L, X.del j * φ j -
      ∑ i ∈ Finset.range X.L, ∑ j ∈ Finset.range X.L, X.c i * X.del j * φ (min i j) = 0 := by
  have hsplit : ∑ i ∈ Finset.range X.L, ∑ j ∈ Finset.range X.L, X.c i * X.del j * φ (min i j) =
      (∑ i ∈ Finset.range X.L, ∑ j ∈ Finset.range X.L, if i ≤ j then X.c i * X.del j * φ i else 0) +
      (∑ i ∈ Finset.range X.L, ∑ j ∈ Finset.range X.L, if j + 1 ≤ i then X.c i * X.del j * φ j else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i ≤ j
    · rw [if_pos hij, if_neg (by omega), min_eq_left hij, add_zero]
    · have hji : j + 1 ≤ i := by omega
      rw [if_neg hij, if_pos hji, min_eq_right (by omega), zero_add]
  have h1 : ∑ i ∈ Finset.range X.L, ∑ j ∈ Finset.range X.L,
      (if i ≤ j then X.c i * X.del j * φ i else 0) =
      ∑ i ∈ Finset.range X.L, X.c i * φ i * (1 - X.a i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiL : i ≤ X.L := le_of_lt (Finset.mem_range.mp hi)
    rw [← X.sum_del_from hiL, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i ≤ j
    · simp only [if_pos hij]; ring
    · simp only [if_neg hij, mul_zero]
  have h2 : ∑ i ∈ Finset.range X.L, ∑ j ∈ Finset.range X.L,
      (if j + 1 ≤ i then X.c i * X.del j * φ j else 0) =
      ∑ j ∈ Finset.range X.L, X.del j * φ j * ((X.a (j + 1))⁻¹ - 1) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjL : j + 1 ≤ X.L := Finset.mem_range.mp hj
    rw [← X.sum_c_from hjL, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hji : j + 1 ≤ i
    · simp only [if_pos hji]; ring
    · simp only [if_neg hji, mul_zero]
  rw [hsplit, h1, h2]
  have hcomb : ∀ i ∈ Finset.range X.L,
      X.c i * φ i - X.del i * φ i - X.c i * φ i * (1 - X.a i) -
        X.del i * φ i * ((X.a (i + 1))⁻¹ - 1) = 0 := by
    intro i hi
    have hiL : i < X.L := Finset.mem_range.mp hi
    have ha0 : X.a i ≠ 0 := ne_of_gt (X.a_pos (le_of_lt hiL))
    have ha1 : X.a (i + 1) ≠ 0 := ne_of_gt (X.a_pos (Nat.succ_le_of_lt hiL))
    have hca : X.c i * X.a i = 1 - X.a i * (X.a (i + 1))⁻¹ := by
      unfold c; rw [sub_mul, inv_mul_cancel₀ ha0, mul_comm]
    have hda : X.del i * (X.a (i + 1))⁻¹ = 1 - X.a i * (X.a (i + 1))⁻¹ := by
      unfold del; rw [sub_mul, mul_inv_cancel₀ ha1]
    calc
      X.c i * φ i - X.del i * φ i - X.c i * φ i * (1 - X.a i) -
          X.del i * φ i * ((X.a (i + 1))⁻¹ - 1)
        = φ i * (X.c i * X.a i - X.del i * (X.a (i + 1))⁻¹) := by ring
      _ = 0 := by rw [hca, hda]; ring
  have hsum0 : ∑ i ∈ Finset.range X.L, (X.c i * φ i - X.del i * φ i -
      X.c i * φ i * (1 - X.a i) - X.del i * φ i * ((X.a (i + 1))⁻¹ - 1)) = 0 :=
    Finset.sum_eq_zero hcomb
  simp only [Finset.sum_sub_distrib] at hsum0
  linarith

private lemma P_tame {i : ℕ} (hi : i < X.L) {v : ι → Fn ι σ} (hv : ∀ α, TameS (v α)) (α : ι) :
    TameS (X.P i v α) := by
  intro s
  by_cases h : X.lev α ≤ i
  · have : X.P i v α s = X.cond i (v α) := by ext y; simp only [P, if_pos h]
    rw [this]; exact X.cond_tame hi (hv α)
  · have : X.P i v α s = fun _ => 0 := by ext y; simp only [P, if_neg h]
    rw [this]; exact reg_const 0

private lemma P_P {i j : ℕ} (hi : i < X.L) (hj : j < X.L) {v : ι → Fn ι σ}
    (hv : ∀ α, TameS (v α)) (α : ι) (s : σ) (y : ι → ℝ) :
    X.P i (X.P j v) α s y = X.P (min i j) v α s y := by
  by_cases hαi : X.lev α ≤ i
  · by_cases hαj : X.lev α ≤ j
    · have hmin : X.lev α ≤ min i j := le_min hαi hαj
      have hLHS : X.P i (X.P j v) α s y = X.cond i (X.P j v α) y := by simp only [P, if_pos hαi]
      have hRHS : X.P (min i j) v α s y = X.cond (min i j) (v α) y := by
        simp only [P, if_pos hmin]
      have hPj : X.P j v α = fun _ => X.cond j (v α) := by ext _ y'; simp only [P, if_pos hαj]
      rw [hLHS, hRHS, hPj]
      rcases le_total i j with hij | hji
      · rw [min_eq_left hij, X.cond_cond hij hj (hv α)]
      · rw [min_eq_right hji, X.cond_cond' hji hi (hv α)]
    · have hmin : ¬ X.lev α ≤ min i j := fun h => hαj (le_trans h (min_le_right i j))
      have hLHS : X.P i (X.P j v) α s y = X.cond i (X.P j v α) y := by simp only [P, if_pos hαi]
      have hRHS : X.P (min i j) v α s y = 0 := by simp only [P, if_neg hmin]
      have hPj : X.P j v α = fun _ _ => 0 := by ext _ y'; simp only [P, if_neg hαj]
      rw [hLHS, hRHS, hPj, X.cond_zero]
  · have hmin : ¬ X.lev α ≤ min i j := fun h => hαi (le_trans h (min_le_left i j))
    rw [show X.P i (X.P j v) α s y = 0 by simp only [P, if_neg hαi],
        show X.P (min i j) v α s y = 0 by simp only [P, if_neg hmin]]

theorem lift_tame {f : Fn ι σ} (hf : TameS f) (α : ι) : TameS (X.lift f α) := by
  intro s
  have hpd : ∀ β, TameS (fun s => pd β (f s)) := fun β s' => (hf s').pd β
  refine ((hf s).pd α).sub (Reg.sum (Finset.range X.L) fun i hi => ?_)
  exact (X.P_tame (Finset.mem_range.mp hi) hpd α s).const_mul (X.del i)

private lemma P_lift {f : Fn ι σ} (hf : TameS f) {i : ℕ} (hi : i < X.L)
    (α : ι) (s : σ) (y : ι → ℝ) :
    X.P i (X.lift f) α s y =
      X.P i (fun β s => pd β (f s)) α s y -
        ∑ j ∈ Finset.range X.L, X.del j * X.P (min i j) (fun β s => pd β (f s)) α s y := by
  set df : ι → Fn ι σ := fun β s => pd β (f s)
  have hdf : ∀ β, TameS (df β) := fun β s' => (hf s').pd β
  by_cases hα : X.lev α ≤ i
  · have hLHS : X.P i (X.lift f) α s y = X.cond i (X.lift f α) y := by simp only [P, if_pos hα]
    have hRHS1 : X.P i df α s y = X.cond i (df α) y := by simp only [P, if_pos hα]
    have hsum_tame : TameS (fun s y => ∑ j ∈ Finset.range X.L, X.del j * X.P j df α s y) :=
      TameS_sum (Finset.range X.L) fun j hj =>
        TameS_const_mul (X.del j) (X.P_tame (Finset.mem_range.mp hj) hdf α)
    rw [hLHS, hRHS1]
    change X.cond i (fun s y => df α s y - ∑ j ∈ Finset.range X.L, X.del j * X.P j df α s y) y = _
    rw [X.cond_sub i (hdf α) hsum_tame,
        X.cond_sum i (Finset.range X.L) fun j hj =>
          TameS_const_mul (X.del j) (X.P_tame (Finset.mem_range.mp hj) hdf α)]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [X.cond_const_mul]
    congr 1
    have hPP := X.P_P hi (Finset.mem_range.mp hj) hdf α s y
    rw [show X.P i (X.P j df) α s y = X.cond i (X.P j df α) y by simp only [P, if_pos hα]] at hPP
    exact hPP
  · have hLHS : X.P i (X.lift f) α s y = 0 := by simp only [P, if_neg hα]
    have hRHS1 : X.P i df α s y = 0 := by simp only [P, if_neg hα]
    have h0 : ∑ j ∈ Finset.range X.L, X.del j * X.P (min i j) df α s y = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hmin : ¬ X.lev α ≤ min i j := fun h => hα (le_trans h (min_le_left i j))
      rw [show X.P (min i j) df α s y = 0 by simp only [P, if_neg hmin], mul_zero]
    rw [hLHS, hRHS1, h0, sub_zero]

private lemma lift_eq_grad {f : Fn ι σ} (hf : TameS f) (α : ι) (s : σ) (y : ι → ℝ) :
    X.lift f α s y + ∑ i ∈ Finset.range X.L, X.c i * X.P i (X.lift f) α s y = pd α (f s) y := by
  set df : ι → Fn ι σ := fun β s => pd β (f s)
  have hsum : ∑ i ∈ Finset.range X.L, X.c i * X.P i (X.lift f) α s y =
      ∑ i ∈ Finset.range X.L, X.c i * X.P i df α s y -
        ∑ i ∈ Finset.range X.L, ∑ j ∈ Finset.range X.L,
          X.c i * X.del j * X.P (min i j) df α s y := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [X.P_lift hf (Finset.mem_range.mp hi) α s y, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring
  have hid := X.scalar_inv_id (fun m => X.P m df α s y)
  have hlift : X.lift f α s y = df α s y - ∑ j ∈ Finset.range X.L, X.del j * X.P j df α s y := rfl
  rw [hlift, hsum]
  linarith

private abbrev MatFn (ι σ : Type) := ι → ι → Fn ι σ

private def TameM (A : MatFn ι σ) : Prop := ∀ α β, TameS (A α β)

private def trPair (A B : MatFn ι σ) : ℝ :=
  X.E (fun s y => ∑ α, ∑ β, A α β s y * B β α s y)

private def PM (i : ℕ) (A : MatFn ι σ) : MatFn ι σ :=
  fun α β _ y => if X.lev α ≤ i ∧ X.lev β ≤ i then X.cond i (A α β) y else 0

private def GM (A : MatFn ι σ) : MatFn ι σ :=
  fun α β s y => A α β s y + ∑ i ∈ Finset.range X.L, X.c i * X.PM i A α β s y

private def GMinv (A : MatFn ι σ) : MatFn ι σ :=
  fun α β s y => A α β s y - ∑ i ∈ Finset.range X.L, X.del i * X.PM i A α β s y

private lemma PM_tame {i : ℕ} (hi : i < X.L) {A : MatFn ι σ} (hA : TameM A) :
    TameM (X.PM i A) := by
  intro α β s
  by_cases h : X.lev α ≤ i ∧ X.lev β ≤ i
  · have : X.PM i A α β s = X.cond i (A α β) := by ext y; simp only [PM, if_pos h]
    rw [this]; exact X.cond_tame hi (hA α β)
  · have : X.PM i A α β s = fun _ => 0 := by ext y; simp only [PM, if_neg h]
    rw [this]; exact reg_const 0

private lemma GMinv_tame {A : MatFn ι σ} (hA : TameM A) : TameM (X.GMinv A) := by
  intro α β
  exact TameS_sub (hA α β) (TameS_sum (Finset.range X.L) fun i hi =>
    TameS_const_mul (X.del i) (X.PM_tame (Finset.mem_range.mp hi) hA α β))

private lemma PM_PM {i j : ℕ} (hi : i < X.L) (hj : j < X.L) {A : MatFn ι σ} (hA : TameM A)
    (α β : ι) (s : σ) (y : ι → ℝ) :
    X.PM i (X.PM j A) α β s y = X.PM (min i j) A α β s y := by
  by_cases hi' : X.lev α ≤ i ∧ X.lev β ≤ i
  · by_cases hj' : X.lev α ≤ j ∧ X.lev β ≤ j
    · have hmin : X.lev α ≤ min i j ∧ X.lev β ≤ min i j :=
        ⟨le_min hi'.1 hj'.1, le_min hi'.2 hj'.2⟩
      have hLHS : X.PM i (X.PM j A) α β s y = X.cond i (X.PM j A α β) y := by
        simp only [PM, if_pos hi']
      have hRHS : X.PM (min i j) A α β s y = X.cond (min i j) (A α β) y := by
        simp only [PM, if_pos hmin]
      have hPj : X.PM j A α β = fun _ => X.cond j (A α β) := by
        ext _ y'; simp only [PM, if_pos hj']
      rw [hLHS, hRHS, hPj]
      rcases le_total i j with hij | hji
      · rw [min_eq_left hij, X.cond_cond hij hj (hA α β)]
      · rw [min_eq_right hji, X.cond_cond' hji hi (hA α β)]
    · have hmin : ¬ (X.lev α ≤ min i j ∧ X.lev β ≤ min i j) := fun h =>
        hj' ⟨le_trans h.1 (min_le_right i j), le_trans h.2 (min_le_right i j)⟩
      have hLHS : X.PM i (X.PM j A) α β s y = X.cond i (X.PM j A α β) y := by
        simp only [PM, if_pos hi']
      have hRHS : X.PM (min i j) A α β s y = 0 := by simp only [PM, if_neg hmin]
      have hPj : X.PM j A α β = fun _ _ => 0 := by ext _ y'; simp only [PM, if_neg hj']
      rw [hLHS, hRHS, hPj, X.cond_zero]
  · have hmin : ¬ (X.lev α ≤ min i j ∧ X.lev β ≤ min i j) := fun h =>
      hi' ⟨le_trans h.1 (min_le_left i j), le_trans h.2 (min_le_left i j)⟩
    rw [show X.PM i (X.PM j A) α β s y = 0 by simp only [PM, if_neg hi'],
        show X.PM (min i j) A α β s y = 0 by simp only [PM, if_neg hmin]]

private lemma PM_GM {j : ℕ} (hj : j < X.L) {A : MatFn ι σ} (hA : TameM A)
    (α β : ι) (s : σ) (y : ι → ℝ) :
    X.PM j (X.GM A) α β s y =
      X.PM j A α β s y + ∑ i ∈ Finset.range X.L, X.c i * X.PM (min i j) A α β s y := by
  by_cases h : X.lev α ≤ j ∧ X.lev β ≤ j
  · have hLHS : X.PM j (X.GM A) α β s y = X.cond j (X.GM A α β) y := by
      simp only [PM, if_pos h]
    have hRHS1 : X.PM j A α β s y = X.cond j (A α β) y := by
      simp only [PM, if_pos h]
    have hsum_tame : TameS (fun s y => ∑ i ∈ Finset.range X.L, X.c i * X.PM i A α β s y) :=
      TameS_sum (Finset.range X.L) fun i hi =>
        TameS_const_mul (X.c i) (X.PM_tame (Finset.mem_range.mp hi) hA α β)
    rw [hLHS, hRHS1]
    change X.cond j (fun s y => A α β s y + ∑ i ∈ Finset.range X.L, X.c i * X.PM i A α β s y) y = _
    rw [X.cond_add (hA α β) hsum_tame,
        X.cond_sum j (Finset.range X.L) fun i hi =>
          TameS_const_mul (X.c i) (X.PM_tame (Finset.mem_range.mp hi) hA α β)]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [X.cond_const_mul]
    congr 1
    have hPP := X.PM_PM hj (Finset.mem_range.mp hi) hA α β s y
    rw [show X.PM j (X.PM i A) α β s y = X.cond j (X.PM i A α β) y by simp only [PM, if_pos h],
        min_comm] at hPP
    exact hPP
  · have hLHS : X.PM j (X.GM A) α β s y = 0 := by simp only [PM, if_neg h]
    have hRHS1 : X.PM j A α β s y = 0 := by simp only [PM, if_neg h]
    have h0 : ∑ i ∈ Finset.range X.L, X.c i * X.PM (min i j) A α β s y = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hmin : ¬ (X.lev α ≤ min i j ∧ X.lev β ≤ min i j) := fun hm =>
        h ⟨le_trans hm.1 (min_le_right i j), le_trans hm.2 (min_le_right i j)⟩
      rw [show X.PM (min i j) A α β s y = 0 by simp only [PM, if_neg hmin], mul_zero]
    rw [hLHS, hRHS1, h0, add_zero]

private lemma GMinv_GM {A : MatFn ι σ} (hA : TameM A) (α β : ι) (s : σ) (y : ι → ℝ) :
    X.GMinv (X.GM A) α β s y = A α β s y := by
  have hsum : ∑ j ∈ Finset.range X.L, X.del j * X.PM j (X.GM A) α β s y =
      ∑ j ∈ Finset.range X.L, X.del j * X.PM j A α β s y +
        ∑ i ∈ Finset.range X.L, ∑ j ∈ Finset.range X.L,
          X.c i * X.del j * X.PM (min i j) A α β s y := by
    have h1 : ∑ j ∈ Finset.range X.L, X.del j * X.PM j (X.GM A) α β s y =
        ∑ j ∈ Finset.range X.L, X.del j * X.PM j A α β s y +
          ∑ j ∈ Finset.range X.L, ∑ i ∈ Finset.range X.L,
            X.c i * X.del j * X.PM (min i j) A α β s y := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [X.PM_GM (Finset.mem_range.mp hj) hA α β s y, mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1]
    congr 1
    exact Finset.sum_comm
  have hid := X.scalar_inv_id (fun m => X.PM m A α β s y)
  change X.GM A α β s y - ∑ j ∈ Finset.range X.L, X.del j * X.PM j (X.GM A) α β s y = _
  rw [hsum]
  change A α β s y + ∑ i ∈ Finset.range X.L, X.c i * X.PM i A α β s y - _ = _
  linarith

private lemma trPair_congr {A A' B B' : MatFn ι σ}
    (hA : ∀ α β s y, A α β s y = A' α β s y) (hB : ∀ α β s y, B α β s y = B' α β s y) :
    X.trPair A B = X.trPair A' B' := by
  unfold trPair
  congr 1; ext s y
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by rw [hA, hB]

private lemma trPair_symm (A B : MatFn ι σ) : X.trPair A B = X.trPair B A := by
  unfold trPair
  congr 1; ext s y
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => mul_comm _ _

private lemma trPair_eq_sum {A B : MatFn ι σ} (hA : TameM A) (hB : TameM B) :
    X.trPair A B = ∑ α, ∑ β, X.E (fun s y => A α β s y * B β α s y) := by
  unfold trPair
  rw [X.E_sum Finset.univ fun α _ => TameS_sum Finset.univ fun β _ => TameS_mul (hA α β) (hB β α)]
  refine Finset.sum_congr rfl fun α _ => ?_
  exact X.E_sum Finset.univ fun β _ => TameS_mul (hA α β) (hB β α)

private lemma trPair_add_left {A B C : MatFn ι σ} (hA : TameM A) (hB : TameM B) (hC : TameM C) :
    X.trPair (fun α β s y => A α β s y + B α β s y) C = X.trPair A C + X.trPair B C := by
  have hAC : TameS (fun s y => ∑ α, ∑ β, A α β s y * C β α s y) :=
    TameS_sum Finset.univ fun α _ => TameS_sum Finset.univ fun β _ => TameS_mul (hA α β) (hC β α)
  have hBC : TameS (fun s y => ∑ α, ∑ β, B α β s y * C β α s y) :=
    TameS_sum Finset.univ fun α _ => TameS_sum Finset.univ fun β _ => TameS_mul (hB α β) (hC β α)
  unfold trPair
  rw [← X.E_add hAC hBC]
  congr 1; ext s y
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ => add_mul _ _ _

private lemma trPair_add_right {A B C : MatFn ι σ} (hA : TameM A) (hB : TameM B) (hC : TameM C) :
    X.trPair A (fun α β s y => B α β s y + C α β s y) = X.trPair A B + X.trPair A C := by
  rw [X.trPair_symm, X.trPair_add_left hB hC hA, X.trPair_symm B A, X.trPair_symm C A]

private lemma trPair_sub_left {A B C : MatFn ι σ} (hA : TameM A) (hB : TameM B) (hC : TameM C) :
    X.trPair (fun α β s y => A α β s y - B α β s y) C = X.trPair A C - X.trPair B C := by
  have hAC : TameS (fun s y => ∑ α, ∑ β, A α β s y * C β α s y) :=
    TameS_sum Finset.univ fun α _ => TameS_sum Finset.univ fun β _ => TameS_mul (hA α β) (hC β α)
  have hBC : TameS (fun s y => ∑ α, ∑ β, B α β s y * C β α s y) :=
    TameS_sum Finset.univ fun α _ => TameS_sum Finset.univ fun β _ => TameS_mul (hB α β) (hC β α)
  unfold trPair
  rw [← X.E_sub hAC hBC]
  congr 1; ext s y
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun β _ => sub_mul _ _ _

private lemma trPair_sub_right {A B C : MatFn ι σ} (hA : TameM A) (hB : TameM B) (hC : TameM C) :
    X.trPair A (fun α β s y => B α β s y - C α β s y) = X.trPair A B - X.trPair A C := by
  rw [X.trPair_symm, X.trPair_sub_left hB hC hA, X.trPair_symm B A, X.trPair_symm C A]

private lemma trPair_const_mul_left (c : ℝ) (A B : MatFn ι σ) :
    X.trPair (fun α β s y => c * A α β s y) B = c * X.trPair A B := by
  unfold trPair
  rw [← X.E_const_mul]
  congr 1; ext s y
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => mul_assoc _ _ _

private lemma trPair_const_mul_right (c : ℝ) (A B : MatFn ι σ) :
    X.trPair A (fun α β s y => c * B α β s y) = c * X.trPair A B := by
  rw [X.trPair_symm, X.trPair_const_mul_left, X.trPair_symm]

private lemma trPair_sum_left {κ : Type} (s : Finset κ) {F : κ → MatFn ι σ}
    (hF : ∀ i ∈ s, TameM (F i)) {B : MatFn ι σ} (hB : TameM B) :
    X.trPair (fun α β t y => ∑ i ∈ s, F i α β t y) B = ∑ i ∈ s, X.trPair (F i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [trPair, E]
  | @insert a s ha ih =>
    have hFa : TameM (F a) := hF a (Finset.mem_insert_self a s)
    have hFs : ∀ i ∈ s, TameM (F i) := fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have hsum : TameM (fun α β t y => ∑ i ∈ s, F i α β t y) := fun α β =>
      TameS_sum s fun i hi => hFs i hi α β
    have heq : (fun α β t y => ∑ i ∈ insert a s, F i α β t y) =
        fun α β t y => F a α β t y + ∑ i ∈ s, F i α β t y := by
      ext α β t y; exact Finset.sum_insert ha
    rw [heq, X.trPair_add_left hFa hsum hB, ih hFs, Finset.sum_insert ha]

private lemma trPair_sum_right {κ : Type} (s : Finset κ) {F : κ → MatFn ι σ}
    (hF : ∀ i ∈ s, TameM (F i)) {A : MatFn ι σ} (hA : TameM A) :
    X.trPair A (fun α β t y => ∑ i ∈ s, F i α β t y) = ∑ i ∈ s, X.trPair A (F i) := by
  rw [X.trPair_symm, X.trPair_sum_left s hF hA]
  refine Finset.sum_congr rfl fun i _ => X.trPair_symm _ _

private lemma trPair_PM_left {i : ℕ} (hi : i < X.L) {A B : MatFn ι σ}
    (hA : TameM A) (hB : TameM B) :
    X.trPair (X.PM i A) B = X.trPair (X.PM i A) (X.PM i B) := by
  rw [X.trPair_eq_sum (X.PM_tame hi hA) hB,
      X.trPair_eq_sum (X.PM_tame hi hA) (X.PM_tame hi hB)]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  by_cases h : X.lev α ≤ i ∧ X.lev β ≤ i
  · have h' : X.lev β ≤ i ∧ X.lev α ≤ i := ⟨h.2, h.1⟩
    have h1 : (fun s y => X.PM i A α β s y * B β α s y) =
        fun s y => X.cond i (A α β) y * B β α s y := by
      ext s y; simp only [PM, if_pos h]
    have h2 : (fun s y => X.PM i A α β s y * X.PM i B β α s y) =
        fun _ y => X.cond i (A α β) y * X.cond i (B β α) y := by
      ext s y; simp only [PM, if_pos h, if_pos h']
    rw [h1, h2, X.E_cond_mul hi (hA α β) (hB β α)]
  · have h1 : (fun s y => X.PM i A α β s y * B β α s y) = fun _ _ => 0 := by
      ext s y; simp only [PM, if_neg h, zero_mul]
    have h2 : (fun s y => X.PM i A α β s y * X.PM i B β α s y) = fun _ _ => 0 := by
      ext s y; simp only [PM, if_neg h, zero_mul]
    rw [h1, h2]

private lemma trPair_PM_comm {i : ℕ} (hi : i < X.L) {A B : MatFn ι σ}
    (hA : TameM A) (hB : TameM B) :
    X.trPair (X.PM i A) B = X.trPair A (X.PM i B) := by
  calc X.trPair (X.PM i A) B
      = X.trPair (X.PM i A) (X.PM i B) := X.trPair_PM_left hi hA hB
    _ = X.trPair (X.PM i B) (X.PM i A) := X.trPair_symm _ _
    _ = X.trPair (X.PM i B) A := (X.trPair_PM_left hi hB hA).symm
    _ = X.trPair A (X.PM i B) := X.trPair_symm _ _

private lemma trPair_GMinv_comm {A B : MatFn ι σ} (hA : TameM A) (hB : TameM B) :
    X.trPair (X.GMinv A) B = X.trPair A (X.GMinv B) := by
  have hsumA : TameM (fun α β s y => ∑ i ∈ Finset.range X.L, X.del i * X.PM i A α β s y) :=
    fun α β => TameS_sum (Finset.range X.L) fun i hi =>
      TameS_const_mul (X.del i) (X.PM_tame (Finset.mem_range.mp hi) hA α β)
  have hsumB : TameM (fun α β s y => ∑ i ∈ Finset.range X.L, X.del i * X.PM i B α β s y) :=
    fun α β => TameS_sum (Finset.range X.L) fun i hi =>
      TameS_const_mul (X.del i) (X.PM_tame (Finset.mem_range.mp hi) hB α β)
  have hA' : ∀ i ∈ Finset.range X.L, TameM (fun α β s y => X.del i * X.PM i A α β s y) :=
    fun i hi α β => TameS_const_mul (X.del i) (X.PM_tame (Finset.mem_range.mp hi) hA α β)
  have hB' : ∀ i ∈ Finset.range X.L, TameM (fun α β s y => X.del i * X.PM i B α β s y) :=
    fun i hi α β => TameS_const_mul (X.del i) (X.PM_tame (Finset.mem_range.mp hi) hB α β)
  change X.trPair (fun α β s y => A α β s y - ∑ i ∈ Finset.range X.L, X.del i * X.PM i A α β s y) B =
    X.trPair A (fun α β s y => B α β s y - ∑ i ∈ Finset.range X.L, X.del i * X.PM i B α β s y)
  rw [X.trPair_sub_left hA hsumA hB, X.trPair_sub_right hA hB hsumB,
      X.trPair_sum_left (Finset.range X.L) hA' hB,
      X.trPair_sum_right (Finset.range X.L) hB' hA]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [X.trPair_const_mul_left, X.trPair_const_mul_right,
      X.trPair_PM_comm (Finset.mem_range.mp hi) hA hB]

private lemma cov_tame {i : ℕ} (hi : i < X.L) {v : ι → Fn ι σ} (hv : ∀ α, TameS (v α)) :
    TameM (fun α β (_ : σ) y => X.cov i v α β y) := by
  intro α β _
  change Tame (fun y => X.cov i v α β y)
  by_cases h : X.lev α ≤ i ∧ X.lev β ≤ i
  · have : (fun y => X.cov i v α β y) = fun y =>
        X.cond i (fun s y => v α s y * X.p β s y) y - X.cond i (v α) y * X.cond i (X.p β) y := by
      ext y; simp only [cov, if_pos h]
    rw [this]
    exact (X.cond_tame hi (TameS_mul (hv α) (X.tame_p β))).sub
      ((X.cond_tame hi (hv α)).mul (X.cond_tame hi (X.tame_p β)))
  · have : (fun y => X.cov i v α β y) = fun _ => 0 := by
      ext y; simp only [cov, if_neg h]
    rw [this]; exact reg_const 0

private lemma covSum_tame {v : ι → Fn ι σ} (hv : ∀ α, TameS (v α)) :
    TameM (fun α β (_ : σ) y => X.covSum v α β y) := by
  intro α β
  exact TameS_sum (Finset.range X.L) fun i hi =>
    TameS_const_mul (X.c i) (X.cov_tame (Finset.mem_range.mp hi) hv α β)

private lemma PM_cov {i : ℕ} (hi : i < X.L) (v : ι → Fn ι σ) (α β : ι) (s : σ) (y : ι → ℝ) :
    X.PM i (fun α β _ y => X.cov i v α β y) α β s y = X.cov i v α β y := by
  by_cases h : X.lev α ≤ i ∧ X.lev β ≤ i
  · have hLHS : X.PM i (fun α β _ y => X.cov i v α β y) α β s y =
        X.cond i (fun _ => X.cov i v α β) y := by
      simp only [PM, if_pos h]
    rw [hLHS]
    refine X.cond_of_prefix hi (X.cov i v α β) (fun y z hyz => ?_) y
    simp only [cov, if_pos h]
    have h1 := X.cond_prefix hi (fun s y => v α s y * X.p β s y) y z hyz
    have h2 := X.cond_prefix hi (v α) y z hyz
    have h3 := X.cond_prefix hi (X.p β) y z hyz
    rw [h1, h2, h3]
  · rw [show X.PM i (fun α β _ y => X.cov i v α β y) α β s y = 0 by simp only [PM, if_neg h],
        show X.cov i v α β y = 0 by simp only [cov, if_neg h]]

private lemma pd_P_eq {i : ℕ} (hi : i < X.L) {v : ι → Fn ι σ} (hv : ∀ α, TameS (v α))
    (α β : ι) (s : σ) (y : ι → ℝ) :
    pd β (X.P i v α s) y =
      X.PM i (fun α β s y => pd β (v α s) y) α β s y + X.cov i v α β y := by
  by_cases hα : X.lev α ≤ i
  · have hP : X.P i v α s = X.cond i (v α) := by ext y'; simp only [P, if_pos hα]
    rw [hP]
    by_cases hβ : X.lev β ≤ i
    · have hαβ : X.lev α ≤ i ∧ X.lev β ≤ i := ⟨hα, hβ⟩
      rw [X.pd_cond hi (hv α) β hβ y, ← X.cond_score hi β hβ y]
      simp only [PM, cov, if_pos hαβ]
      ring
    · have hαβ : ¬ (X.lev α ≤ i ∧ X.lev β ≤ i) := fun h => hβ h.2
      rw [X.pd_cond_later hi (v α) β (not_le.mp hβ) y]
      simp only [PM, cov, if_neg hαβ, add_zero]
  · have hP : X.P i v α s = fun _ => 0 := by ext y'; simp only [P, if_neg hα]
    have hαβ : ¬ (X.lev α ≤ i ∧ X.lev β ≤ i) := fun h => hα h.1
    rw [hP, pd_const]
    simp only [PM, cov, if_neg hαβ, add_zero]

private lemma trPair_GMinv_symm_nonneg {Z : MatFn ι σ} (hZ : TameM Z)
    (hZsym : ∀ α β s y, Z α β s y = Z β α s y) :
    0 ≤ X.trPair (X.GMinv Z) Z := by
  have hsumZ : TameM (fun α β s y => ∑ i ∈ Finset.range X.L, X.del i * X.PM i Z α β s y) :=
    fun α β => TameS_sum (Finset.range X.L) fun i hi =>
      TameS_const_mul (X.del i) (X.PM_tame (Finset.mem_range.mp hi) hZ α β)
  have hZ' : ∀ i ∈ Finset.range X.L, TameM (fun α β s y => X.del i * X.PM i Z α β s y) :=
    fun i hi α β => TameS_const_mul (X.del i) (X.PM_tame (Finset.mem_range.mp hi) hZ α β)
  have hexp : X.trPair (X.GMinv Z) Z =
      X.trPair Z Z - ∑ i ∈ Finset.range X.L, X.del i * X.trPair (X.PM i Z) (X.PM i Z) := by
    change X.trPair (fun α β s y => Z α β s y - ∑ i ∈ Finset.range X.L, X.del i * X.PM i Z α β s y) Z = _
    rw [X.trPair_sub_left hZ hsumZ hZ, X.trPair_sum_left (Finset.range X.L) hZ' hZ]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [X.trPair_const_mul_left, X.trPair_PM_left (Finset.mem_range.mp hi) hZ hZ]
  have hZZ_eq : X.trPair Z Z = ∑ α, ∑ β, X.E (fun s y => Z α β s y ^ 2) := by
    rw [X.trPair_eq_sum hZ hZ]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    congr 1; ext s y; rw [hZsym β α s y, sq]
  have hZZ_nonneg : 0 ≤ X.trPair Z Z := by
    rw [hZZ_eq]
    refine Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun β _ =>
      X.E_nonneg fun s y => sq_nonneg _
  have hPM_le : ∀ i ∈ Finset.range X.L, X.trPair (X.PM i Z) (X.PM i Z) ≤ X.trPair Z Z := by
    intro i hi
    have hiL : i < X.L := Finset.mem_range.mp hi
    rw [X.trPair_eq_sum (X.PM_tame hiL hZ) (X.PM_tame hiL hZ), hZZ_eq]
    refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => ?_
    by_cases h : X.lev α ≤ i ∧ X.lev β ≤ i
    · have h' : X.lev β ≤ i ∧ X.lev α ≤ i := ⟨h.2, h.1⟩
      have hZeq : Z β α = Z α β := by ext s y; exact hZsym β α s y
      have h1 : (fun s y => X.PM i Z α β s y * X.PM i Z β α s y) =
          fun _ y => X.cond i (Z α β) y ^ 2 := by
        ext s y; simp only [PM, if_pos h, if_pos h', hZeq, sq]
      rw [h1]
      exact X.E_cond_sq_le hiL (hZ α β)
    · have h1 : (fun s y => X.PM i Z α β s y * X.PM i Z β α s y) = fun _ _ => 0 := by
        ext s y; simp only [PM, if_neg h, zero_mul]
      rw [h1, X.E_zero]
      exact X.E_nonneg fun s y => sq_nonneg _
  have hsum_le : ∑ i ∈ Finset.range X.L, X.del i * X.trPair (X.PM i Z) (X.PM i Z) ≤
      (1 - X.a 0) * X.trPair Z Z := by
    calc ∑ i ∈ Finset.range X.L, X.del i * X.trPair (X.PM i Z) (X.PM i Z)
        ≤ ∑ i ∈ Finset.range X.L, X.del i * X.trPair Z Z := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hdel : 0 ≤ X.del i := sub_nonneg.mpr (le_of_lt (X.inc i (Finset.mem_range.mp hi)))
          exact mul_le_mul_of_nonneg_left (hPM_le i hi) hdel
      _ = (∑ i ∈ Finset.range X.L, X.del i) * X.trPair Z Z := (Finset.sum_mul _ _ _).symm
      _ = (1 - X.a 0) * X.trPair Z Z := by rw [X.sum_del]
  have ha0 : 0 ≤ X.a 0 * X.trPair Z Z := mul_nonneg (le_of_lt X.pos) hZZ_nonneg
  linarith

/-- Completing the square in the trace terms. -/
theorem trace_square {f : Fn ι σ} (hf : TameS f) :
    X.corr (X.lift f) ≤
      X.E (fun s y => ∑ α, ∑ β, pd α (X.lift f β s) y * pd β (X.lift f α s) y) +
      ∑ i ∈ Finset.range X.L, X.c i * X.E fun s y => ∑ α, ∑ β,
        pd α (X.P i (X.lift f) β s) y * pd β (X.P i (X.lift f) α s) y := by
  set v : ι → Fn ι σ := X.lift f
  have hv : ∀ α, TameS (v α) := fun α => X.lift_tame hf α
  set MX : MatFn ι σ := fun α β s y => pd β (v α s) y
  set MY : ℕ → MatFn ι σ := fun i α β s y => pd β (X.P i v α s) y
  set MZ : MatFn ι σ := fun α β s y => pd β (pd α (f s)) y
  set MT : ℕ → MatFn ι σ := fun i α β _ y => X.cov i v α β y
  set MS : MatFn ι σ := fun α β _ y => X.covSum v α β y
  have hMX : TameM MX := fun α β s => (hv α s).pd β
  have hMZ : TameM MZ := fun α β s => ((hf s).pd α).pd β
  have hMT : ∀ i < X.L, TameM (MT i) := fun i hi => X.cov_tame hi hv
  have hMS : TameM MS := X.covSum_tame hv
  have hRHS_X : X.E (fun s y => ∑ α, ∑ β, pd α (v β s) y * pd β (v α s) y) = X.trPair MX MX := by
    unfold trPair
    congr 1; ext s y
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => mul_comm _ _
  have hRHS_Y : ∀ i, X.E (fun s y => ∑ α, ∑ β, pd α (X.P i v β s) y * pd β (X.P i v α s) y) =
      X.trPair (MY i) (MY i) := by
    intro i
    unfold trPair
    congr 1; ext s y
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => mul_comm _ _
  have hcorr : X.corr v =
      (∑ i ∈ Finset.range X.L, X.c i * X.trPair (MT i) (MT i)) - X.trPair MS (X.GMinv MS) := by
    unfold corr trPair GMinv PM
    refine congrArg (_ - ·) ?_
    refine congrArg X.E ?_
    ext s y
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    refine congrArg (X.covSum v α β y * ·) (congrArg (X.covSum v β α y - ·) ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    refine congrArg (X.del i * ·) ?_
    by_cases h : X.lev α ≤ i ∧ X.lev β ≤ i
    · rw [if_pos h, if_pos ⟨h.2, h.1⟩]
    · have h' : ¬ (X.lev β ≤ i ∧ X.lev α ≤ i) := fun hc => h ⟨hc.2, hc.1⟩
      rw [if_neg h, if_neg h']
  have hGM : ∀ α β s y, X.GM MX α β s y = MZ α β s y - MS α β s y := by
    intro α β s y
    have heq : (fun y => v α s y + ∑ i ∈ Finset.range X.L, X.c i * X.P i v α s y) =
        fun y => pd α (f s) y := by
      ext y'; exact X.lift_eq_grad hf α s y'
    have hsum_tame : Tame (fun y => ∑ i ∈ Finset.range X.L, X.c i * X.P i v α s y) :=
      Reg.sum (Finset.range X.L) fun i hi =>
        (X.P_tame (Finset.mem_range.mp hi) hv α s).const_mul (X.c i)
    have hpd_eq : pd β (v α s) y + ∑ i ∈ Finset.range X.L, X.c i * pd β (X.P i v α s) y =
        pd β (pd α (f s)) y := by
      have h1 := congrArg (fun g => pd β g y) heq
      rw [pd_add (tame_contDiff1 (hv α s)) (tame_contDiff1 hsum_tame),
          pd_sum_tame (Finset.range X.L) fun i hi =>
            (X.P_tame (Finset.mem_range.mp hi) hv α s).const_mul (X.c i)] at h1
      rw [← h1]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      exact (pd_const_mul (X.P_tame (Finset.mem_range.mp hi) hv α s) (X.c i) β y).symm
    have hsplit : ∑ i ∈ Finset.range X.L, X.c i * pd β (X.P i v α s) y =
        (∑ i ∈ Finset.range X.L, X.c i * X.PM i MX α β s y) +
          ∑ i ∈ Finset.range X.L, X.c i * X.cov i v α β y := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [X.pd_P_eq (Finset.mem_range.mp hi) hv α β s y, mul_add]
    change MX α β s y + ∑ i ∈ Finset.range X.L, X.c i * X.PM i MX α β s y =
      MZ α β s y - ∑ i ∈ Finset.range X.L, X.c i * X.cov i v α β y
    linarith
  have hMX_eq : ∀ α β s y, MX α β s y = X.GMinv (fun α β s y => MZ α β s y - MS α β s y) α β s y := by
    intro α β s y
    have hGMeq : X.GM MX = fun α β s y => MZ α β s y - MS α β s y := by
      ext α' β' s' y'; exact hGM α' β' s' y'
    rw [← hGMeq, X.GMinv_GM hMX]
  have hMY_sq : ∀ i ∈ Finset.range X.L,
      X.trPair (MY i) (MY i) =
        X.trPair MX (X.PM i MX) + 2 * X.trPair MX (MT i) + X.trPair (MT i) (MT i) := by
    intro i hi
    have hiL : i < X.L := Finset.mem_range.mp hi
    have hPMX : TameM (X.PM i MX) := X.PM_tame hiL hMX
    have hMTi : TameM (MT i) := hMT i hiL
    have hMYeq : MY i = fun α β s y => X.PM i MX α β s y + MT i α β s y := by
      ext α β s y; exact X.pd_P_eq hiL hv α β s y
    rw [hMYeq, X.trPair_add_left hPMX hMTi (fun α β => TameS_add (hPMX α β) (hMTi α β)),
        X.trPair_add_right hPMX hPMX hMTi, X.trPair_add_right hMTi hPMX hMTi]
    have h1 : X.trPair (X.PM i MX) (X.PM i MX) = X.trPair MX (X.PM i MX) := by
      rw [← X.trPair_PM_left hiL hMX hMX, X.trPair_PM_comm hiL hMX hMX]
    have h2 : X.trPair (X.PM i MX) (MT i) = X.trPair MX (MT i) := by
      rw [X.trPair_PM_comm hiL hMX hMTi]
      exact X.trPair_congr (fun _ _ _ _ => rfl) (fun α β s y => X.PM_cov hiL v α β s y)
    have h3 : X.trPair (MT i) (X.PM i MX) = X.trPair MX (MT i) := by
      rw [X.trPair_symm, h2]
    rw [h1, h2, h3]
    ring
  have hsum_MY : X.trPair MX MX + ∑ i ∈ Finset.range X.L, X.c i * X.trPair (MY i) (MY i) =
      X.trPair MX (X.GM MX) + 2 * X.trPair MX MS +
        ∑ i ∈ Finset.range X.L, X.c i * X.trPair (MT i) (MT i) := by
    have hsplit : ∑ i ∈ Finset.range X.L, X.c i * X.trPair (MY i) (MY i) =
        (∑ i ∈ Finset.range X.L, X.c i * X.trPair MX (X.PM i MX)) +
        2 * (∑ i ∈ Finset.range X.L, X.c i * X.trPair MX (MT i)) +
        ∑ i ∈ Finset.range X.L, X.c i * X.trPair (MT i) (MT i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hMY_sq i hi]
      ring
    have hGM_pair : X.trPair MX (X.GM MX) =
        X.trPair MX MX + ∑ i ∈ Finset.range X.L, X.c i * X.trPair MX (X.PM i MX) := by
      have hsumPM : TameM (fun α β s y => ∑ i ∈ Finset.range X.L, X.c i * X.PM i MX α β s y) :=
        fun α β => TameS_sum (Finset.range X.L) fun i hi =>
          TameS_const_mul (X.c i) (X.PM_tame (Finset.mem_range.mp hi) hMX α β)
      have hPM' : ∀ i ∈ Finset.range X.L, TameM (fun α β s y => X.c i * X.PM i MX α β s y) :=
        fun i hi α β => TameS_const_mul (X.c i) (X.PM_tame (Finset.mem_range.mp hi) hMX α β)
      change X.trPair MX (fun α β s y => MX α β s y +
        ∑ i ∈ Finset.range X.L, X.c i * X.PM i MX α β s y) = _
      rw [X.trPair_add_right hMX hMX hsumPM, X.trPair_sum_right (Finset.range X.L) hPM' hMX]
      congr 1
      refine Finset.sum_congr rfl fun i _ => X.trPair_const_mul_right _ _ _
    have hMS_pair : X.trPair MX MS =
        ∑ i ∈ Finset.range X.L, X.c i * X.trPair MX (MT i) := by
      have hMT' : ∀ i ∈ Finset.range X.L, TameM (fun α β s y => X.c i * MT i α β s y) :=
        fun i hi α β => TameS_const_mul (X.c i) (hMT i (Finset.mem_range.mp hi) α β)
      change X.trPair MX (fun α β s y => ∑ i ∈ Finset.range X.L, X.c i * MT i α β s y) = _
      rw [X.trPair_sum_right (Finset.range X.L) hMT' hMX]
      refine Finset.sum_congr rfl fun i _ => X.trPair_const_mul_right _ _ _
    rw [hsplit, hGM_pair, hMS_pair]
    ring
  have hsq : X.trPair MX (X.GM MX) + 2 * X.trPair MX MS =
      X.trPair (X.GMinv MZ) MZ - X.trPair MS (X.GMinv MS) := by
    have h1 : X.trPair MX (X.GM MX) = X.trPair MX MZ - X.trPair MX MS := by
      rw [X.trPair_congr (fun _ _ _ _ => rfl) hGM, X.trPair_sub_right hMX hMZ hMS]
    have hGMinv_sub : ∀ α β s y,
        X.GMinv (fun α β s y => MZ α β s y - MS α β s y) α β s y =
          X.GMinv MZ α β s y - X.GMinv MS α β s y := by
      intro α β s y
      have hPM_sub : ∀ i ∈ Finset.range X.L,
          X.PM i (fun α β s y => MZ α β s y - MS α β s y) α β s y =
            X.PM i MZ α β s y - X.PM i MS α β s y := by
        intro i _
        by_cases h : X.lev α ≤ i ∧ X.lev β ≤ i
        · simp only [PM, if_pos h]
          exact X.cond_sub i (hMZ α β) (hMS α β) y
        · simp only [PM, if_neg h, sub_self]
      unfold GMinv
      have hsum : ∑ i ∈ Finset.range X.L,
          X.del i * X.PM i (fun α β s y => MZ α β s y - MS α β s y) α β s y =
          (∑ i ∈ Finset.range X.L, X.del i * X.PM i MZ α β s y) -
            ∑ i ∈ Finset.range X.L, X.del i * X.PM i MS α β s y := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hPM_sub i hi, mul_sub]
      rw [hsum]; ring
    have hMX_sub : ∀ α β s y, MX α β s y = X.GMinv MZ α β s y - X.GMinv MS α β s y :=
      fun α β s y => (hMX_eq α β s y).trans (hGMinv_sub α β s y)
    have hMX_Z : X.trPair MX MZ = X.trPair (X.GMinv MZ) MZ - X.trPair (X.GMinv MS) MZ := by
      rw [X.trPair_congr hMX_sub (fun _ _ _ _ => rfl),
          X.trPair_sub_left (X.GMinv_tame hMZ) (X.GMinv_tame hMS) hMZ]
    have hMX_S : X.trPair MX MS = X.trPair (X.GMinv MZ) MS - X.trPair (X.GMinv MS) MS := by
      rw [X.trPair_congr hMX_sub (fun _ _ _ _ => rfl),
          X.trPair_sub_left (X.GMinv_tame hMZ) (X.GMinv_tame hMS) hMS]
    have hcross : X.trPair (X.GMinv MZ) MS = X.trPair (X.GMinv MS) MZ := by
      rw [X.trPair_GMinv_comm hMZ hMS, X.trPair_symm]
    have hSS : X.trPair (X.GMinv MS) MS = X.trPair MS (X.GMinv MS) := X.trPair_symm _ _
    linarith
  have hZsym : ∀ α β s y, MZ α β s y = MZ β α s y := by
    intro α β s y
    exact congrFun (pd_comm (tame_contDiff2 (hf s)) β α) y
  have hpos : 0 ≤ X.trPair (X.GMinv MZ) MZ := X.trPair_GMinv_symm_nonneg hMZ hZsym
  rw [hRHS_X]
  simp_rw [hRHS_Y]
  rw [hcorr, hsum_MY, hsq]
  linarith

end SpinGlass.Chain
