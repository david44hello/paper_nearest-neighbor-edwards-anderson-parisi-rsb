-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.ChainShift
public import SpinGlass.Proofs.ChainPoincare
public import SpinGlass.Proofs.ChainSquare

/-! Density of the images of tame functions, and the dual form of the inequality. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass.Chain
variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] (X : Chain ι σ)

private lemma TameS.add {f g : Fn ι σ} (hf : TameS f) (hg : TameS g) :
    TameS (fun s y => f s y + g s y) :=
  fun s => (hf s).add (hg s)

private lemma TameS.sub {f g : Fn ι σ} (hf : TameS f) (hg : TameS g) :
    TameS (fun s y => f s y - g s y) :=
  fun s => (hf s).sub (hg s)

private lemma TameS.mul {f g : Fn ι σ} (hf : TameS f) (hg : TameS g) :
    TameS (fun s y => f s y * g s y) :=
  fun s => (hf s).mul (hg s)

private lemma TameS.const_mul {f : Fn ι σ} (hf : TameS f) (c : ℝ) :
    TameS (fun s y => c * f s y) :=
  fun s => (hf s).const_mul c

private lemma TameS.sq {f : Fn ι σ} (hf : TameS f) :
    TameS (fun s y => f s y ^ 2) := by
  have heq : (fun s y => f s y ^ 2) = (fun s y => f s y * f s y) := by
    ext s y; ring
  rw [heq]
  exact hf.mul hf

private lemma TameS.sum {κ : Type} (t : Finset κ) {F : κ → Fn ι σ}
    (h : ∀ k ∈ t, TameS (F k)) : TameS (fun s y => ∑ k ∈ t, F k s y) :=
  fun s => Reg.sum t (F := fun k y => F k s y) (fun k hk => h k hk s)

private lemma TameS.pd {f : Fn ι σ} (hf : TameS f) (α : ι) :
    TameS (fun s => pd α (f s)) :=
  fun s => (hf s).pd α

private lemma tameS_const (c : σ → ℝ) : TameS (fun (s : σ) (_ : ι → ℝ) => c s) :=
  fun s => reg_const (W := Finset.univ) (c s)

private lemma tameS_cond {i : ℕ} (hi : i < X.L) {f : Fn ι σ} (hf : TameS f) :
    TameS (fun _ : σ => X.cond i f) :=
  fun _ => X.cond_tame hi hf

private lemma tameS_pd_g {i : ℕ} (hi : i < X.L) (α : ι) :
    TameS (fun _ : σ => pd α (X.g i)) :=
  fun _ => (X.mild i hi).tame.pd α

private lemma tameS_P {i : ℕ} (hi : i < X.L) {v : ι → Fn ι σ} (hv : ∀ α, TameS (v α)) (α : ι) :
    TameS (X.P i v α) := by
  intro s
  unfold P
  by_cases hα : X.lev α ≤ i
  · simp only [if_pos hα]
    exact X.cond_tame hi (hv α)
  · simp only [if_neg hα]
    exact reg_const 0

private lemma pd_const (c : ℝ) (α : ι) (y : ι → ℝ) :
    pd α (fun _ : ι → ℝ => c) y = 0 := by
  simp [pd]

private lemma pd_const_mul {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (c : ℝ) (α : ι) (y : ι → ℝ) :
    pd α (fun z => c * f z) y = c * pd α f y := by
  rw [pd_mul ((reg_const (W := Finset.univ) c).contDiff 1) hf α y, pd_const]
  ring

private lemma pd_sub_tame {f g : (ι → ℝ) → ℝ} (hf : Tame f) (hg : Tame g)
    (α : ι) (y : ι → ℝ) :
    pd α (fun z => f z - g z) y = pd α f y - pd α g y := by
  have h : (fun z => f z - g z) = (fun z => f z + (-1 : ℝ) * g z) := by
    ext z; ring
  rw [h, pd_add (hf.contDiff 1) ((hg.const_mul (-1)).contDiff 1),
      pd_const_mul (hg.contDiff 1)]
  ring

private lemma E_zero : X.E (fun _ _ => 0) = 0 := by
  simp [E]

private lemma E_nonneg {f : Fn ι σ} (hf : ∀ s y, 0 ≤ f s y) : 0 ≤ X.E f :=
  Finset.sum_nonneg fun s _ =>
    integral_nonneg fun y => mul_nonneg (Real.exp_pos _).le (hf s y)

private lemma E_sq_nonneg (f : Fn ι σ) : 0 ≤ X.E (fun s y => f s y ^ 2) :=
  X.E_nonneg fun _ _ => sq_nonneg _

private lemma E_add {f g : Fn ι σ} (hf : TameS f) (hg : TameS g) :
    X.E (fun s y => f s y + g s y) = X.E f + X.E g := by
  simp only [E, mul_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact integral_add (X.integrable_E hf s) (X.integrable_E hg s)

private lemma E_sub {f g : Fn ι σ} (hf : TameS f) (hg : TameS g) :
    X.E (fun s y => f s y - g s y) = X.E f - X.E g := by
  simp only [E, mul_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact integral_sub (X.integrable_E hf s) (X.integrable_E hg s)

private lemma E_const_mul (c : ℝ) (f : Fn ι σ) :
    X.E (fun s y => c * f s y) = c * X.E f := by
  simp only [E, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have heq : (fun y => Real.exp (X.J s y) * (c * f s y)) =
      (fun y => c * (Real.exp (X.J s y) * f s y)) := by
    ext y; ring
  rw [heq, integral_const_mul]

private lemma E_sum {κ : Type} [DecidableEq κ] (t : Finset κ) {F : κ → Fn ι σ}
    (hF : ∀ k ∈ t, TameS (F k)) :
    X.E (fun s y => ∑ k ∈ t, F k s y) = ∑ k ∈ t, X.E (F k) := by
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact X.E_zero
  | @insert k r hk ih =>
    have hFr : ∀ j ∈ r, TameS (F j) := fun j hj => hF j (Finset.mem_insert_of_mem hj)
    have hFk : TameS (F k) := hF k (Finset.mem_insert_self k r)
    have heq : (fun s y => ∑ j ∈ insert k r, F j s y) =
        (fun s y => F k s y + ∑ j ∈ r, F j s y) := by
      ext s y; exact Finset.sum_insert hk
    rw [heq, X.E_add hFk (TameS.sum r hFr), ih hFr, Finset.sum_insert hk]

private lemma E_mono {f g : Fn ι σ} (hf : TameS f) (hg : TameS g)
    (h : ∀ s y, f s y ≤ g s y) : X.E f ≤ X.E g := by
  have hsub : 0 ≤ X.E (fun s y => g s y - f s y) :=
    X.E_nonneg fun s y => sub_nonneg.mpr (h s y)
  rw [X.E_sub hg hf] at hsub
  linarith

private lemma E_cauchy_schwarz_sq {f g : Fn ι σ} (hf : TameS f) (hg : TameS g) :
    X.E (fun s y => f s y * g s y) ^ 2 ≤
      X.E (fun s y => f s y ^ 2) * X.E (fun s y => g s y ^ 2) := by
  set a := X.E (fun s y => f s y ^ 2)
  set b := X.E (fun s y => f s y * g s y)
  set c := X.E (fun s y => g s y ^ 2)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * a + 2 * t * b + c := by
    intro t
    have h0 : 0 ≤ X.E (fun s y => (t * f s y + g s y) ^ 2) := X.E_sq_nonneg _
    have hexp : (fun s y => (t * f s y + g s y) ^ 2) =
        (fun s y => (t ^ 2 * (f s y ^ 2) + (2 * t) * (f s y * g s y)) + g s y ^ 2) := by
      ext s y; ring
    rw [hexp,
        X.E_add ((hf.sq.const_mul (t ^ 2)).add ((hf.mul hg).const_mul (2 * t))) hg.sq,
        X.E_add (hf.sq.const_mul (t ^ 2)) ((hf.mul hg).const_mul (2 * t)),
        X.E_const_mul, X.E_const_mul] at h0
    linarith
  have ha : 0 ≤ a := X.E_sq_nonneg f
  rcases ha.eq_or_lt with ha0 | hapos
  · have hb0 : b = 0 := by
      by_contra hb
      have h1 := hquad (-(c + 1) / (2 * b))
      have h2 : 2 * (-(c + 1) / (2 * b)) * b = -(c + 1) := by
        field_simp [hb]
      rw [← ha0, mul_zero, zero_add, h2] at h1
      linarith
    rw [hb0, ← ha0]; norm_num
  · have h1 := hquad (-b / a)
    have h2 : 0 ≤ a * ((-b / a) ^ 2 * a + 2 * (-b / a) * b + c) :=
      mul_nonneg hapos.le h1
    have h3 : a * ((-b / a) ^ 2 * a + 2 * (-b / a) * b + c) = a * c - b ^ 2 := by
      field_simp [hapos.ne']; ring
    linarith

private def N (f : Fn ι σ) : ℝ := Real.sqrt (X.E (fun s y => f s y ^ 2))

private lemma N_nonneg (f : Fn ι σ) : 0 ≤ X.N f := Real.sqrt_nonneg _

private lemma N_sq (f : Fn ι σ) : X.N f ^ 2 = X.E (fun s y => f s y ^ 2) :=
  Real.sq_sqrt (X.E_sq_nonneg f)

private lemma N_zero : X.N (fun _ _ => 0) = 0 := by
  simp [N, E]

private lemma N_const_mul (c : ℝ) (f : Fn ι σ) :
    X.N (fun s y => c * f s y) = |c| * X.N f := by
  simp only [N, mul_pow, X.E_const_mul]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma E_cauchy_schwarz {f g : Fn ι σ} (hf : TameS f) (hg : TameS g) :
    |X.E (fun s y => f s y * g s y)| ≤ X.N f * X.N g := by
  have h := Real.sqrt_le_sqrt (X.E_cauchy_schwarz_sq hf hg)
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (X.E_sq_nonneg f)] at h
  exact h

private lemma N_add_le {f g : Fn ι σ} (hf : TameS f) (hg : TameS g) :
    X.N (fun s y => f s y + g s y) ≤ X.N f + X.N g := by
  have hsq : X.N (fun s y => f s y + g s y) ^ 2 ≤ (X.N f + X.N g) ^ 2 := by
    rw [X.N_sq]
    have hexp : (fun s y => (f s y + g s y) ^ 2) =
        (fun s y => (f s y ^ 2 + 2 * (f s y * g s y)) + g s y ^ 2) := by
      ext s y; ring
    rw [hexp, X.E_add (hf.sq.add ((hf.mul hg).const_mul 2)) hg.sq,
        X.E_add hf.sq ((hf.mul hg).const_mul 2), X.E_const_mul]
    have hcs := le_trans (le_abs_self _) (X.E_cauchy_schwarz hf hg)
    have hf2 := X.N_sq f
    have hg2 := X.N_sq g
    nlinarith
  nlinarith [X.N_nonneg (fun s y => f s y + g s y), X.N_nonneg f, X.N_nonneg g]

private lemma N_sub_le {f g : Fn ι σ} (hf : TameS f) (hg : TameS g) :
    X.N (fun s y => f s y - g s y) ≤ X.N f + X.N g := by
  have heq : (fun s y => f s y - g s y) = (fun s y => f s y + (-1 : ℝ) * g s y) := by
    ext s y; ring
  rw [heq]
  have h := X.N_add_le hf (hg.const_mul (-1))
  rw [X.N_const_mul] at h
  simpa using h

private lemma N_sub_ge {f g : Fn ι σ} (hf : TameS f) (hg : TameS g) :
    X.N f - X.N g ≤ X.N (fun s y => f s y - g s y) := by
  have heq : f = fun s y => (f s y - g s y) + g s y := by ext s y; ring
  have h := X.N_add_le (hf.sub hg) hg
  rw [← heq] at h
  linarith

private lemma N_sum_le {κ : Type} [DecidableEq κ] (t : Finset κ) {F : κ → Fn ι σ}
    (hF : ∀ k ∈ t, TameS (F k)) :
    X.N (fun s y => ∑ k ∈ t, F k s y) ≤ ∑ k ∈ t, X.N (F k) := by
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [X.N_zero]
  | @insert k r hk ih =>
    have hFr : ∀ j ∈ r, TameS (F j) := fun j hj => hF j (Finset.mem_insert_of_mem hj)
    have hFk : TameS (F k) := hF k (Finset.mem_insert_self k r)
    have heq : (fun s y => ∑ j ∈ insert k r, F j s y) =
        (fun s y => F k s y + ∑ j ∈ r, F j s y) := by
      ext s y; exact Finset.sum_insert hk
    rw [heq, Finset.sum_insert hk]
    exact le_trans (X.N_add_le hFk (TameS.sum r hFr)) (add_le_add le_rfl (ih hFr))

private lemma N_cond_le {i : ℕ} (hi : i < X.L) {f : Fn ι σ} (hf : TameS f) :
    X.N (fun _ => X.cond i f) ≤ X.N f :=
  Real.sqrt_le_sqrt (X.E_cond_sq_le hi hf)

private lemma N_mul_bounded {h f : Fn ι σ} (hh : TameS h) (hf : TameS f) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ s y, |h s y| ≤ M) :
    X.N (fun s y => h s y * f s y) ≤ M * X.N f := by
  have hle : X.E (fun s y => (h s y * f s y) ^ 2) ≤ M ^ 2 * X.E (fun s y => f s y ^ 2) := by
    rw [← X.E_const_mul]
    refine X.E_mono (hh.mul hf).sq (hf.sq.const_mul (M ^ 2)) fun s y => ?_
    have hsq : h s y ^ 2 ≤ M ^ 2 := by
      have habs := hb s y
      have hnn := abs_nonneg (h s y)
      rw [← sq_abs (h s y)]
      nlinarith
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hsqrt := Real.sqrt_le_sqrt hle
  rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM] at hsqrt
  exact hsqrt

private def ND (f : Fn ι σ) : ℝ :=
  Real.sqrt (X.E (fun s y => ∑ α : ι, pd α (f s) y ^ 2))

private lemma ND_nonneg (f : Fn ι σ) : 0 ≤ X.ND f := Real.sqrt_nonneg _

private lemma ND_sq (f : Fn ι σ) :
    X.ND f ^ 2 = X.E (fun s y => ∑ α : ι, pd α (f s) y ^ 2) :=
  Real.sq_sqrt (X.E_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma N_pd_le_ND {f : Fn ι σ} (hf : TameS f) (α : ι) :
    X.N (fun s => pd α (f s)) ≤ X.ND f := by
  have hsq : X.N (fun s => pd α (f s)) ^ 2 ≤ X.ND f ^ 2 := by
    rw [X.N_sq, X.ND_sq,
        X.E_sum Finset.univ (F := fun β s y => pd β (f s) y ^ 2) (fun β _ => (hf.pd β).sq)]
    exact Finset.single_le_sum (fun β _ => X.E_sq_nonneg (fun s => pd β (f s))) (Finset.mem_univ α)
  nlinarith [X.N_nonneg (fun s => pd α (f s)), X.ND_nonneg f]

private lemma N_P_pd_le {i : ℕ} (hi : i < X.L) {f : Fn ι σ} (hf : TameS f) (α : ι) :
    X.N (X.P i (fun β s => pd β (f s)) α) ≤ X.ND f := by
  by_cases hα : X.lev α ≤ i
  · have hP : X.P i (fun β s => pd β (f s)) α = fun _ => X.cond i (fun s => pd α (f s)) := by
      ext s y; simp [P, hα]
    rw [hP]
    exact le_trans (X.N_cond_le hi (hf.pd α)) (X.N_pd_le_ND hf α)
  · have hP : X.P i (fun β s => pd β (f s)) α = fun _ _ => 0 := by
      ext s y; simp [P, hα]
    rw [hP, X.N_zero]
    exact X.ND_nonneg f

private def Centered (f : Fn ι σ) : Prop :=
  ∀ s, ∫ y, Real.exp (X.J s y) * f s y ∂stdG ι = 0

private lemma centered_zero : X.Centered (fun _ _ => 0) := by
  intro s; simp

private lemma centered_add {f g : Fn ι σ} (hf : TameS f) (hg : TameS g)
    (hf0 : X.Centered f) (hg0 : X.Centered g) :
    X.Centered (fun s y => f s y + g s y) := by
  intro s
  have heq : (fun y => Real.exp (X.J s y) * (f s y + g s y)) =
      (fun y => Real.exp (X.J s y) * f s y + Real.exp (X.J s y) * g s y) := by
    ext y; ring
  rw [heq, integral_add (X.integrable_E hf s) (X.integrable_E hg s), hf0 s, hg0 s, add_zero]

private lemma centered_sub {f g : Fn ι σ} (hf : TameS f) (hg : TameS g)
    (hf0 : X.Centered f) (hg0 : X.Centered g) :
    X.Centered (fun s y => f s y - g s y) := by
  intro s
  have heq : (fun y => Real.exp (X.J s y) * (f s y - g s y)) =
      (fun y => Real.exp (X.J s y) * f s y - Real.exp (X.J s y) * g s y) := by
    ext y; ring
  rw [heq, integral_sub (X.integrable_E hf s) (X.integrable_E hg s), hf0 s, hg0 s, sub_zero]

private lemma centered_const_mul (c : ℝ) {f : Fn ι σ} (hf0 : X.Centered f) :
    X.Centered (fun s y => c * f s y) := by
  intro s
  have heq : (fun y => Real.exp (X.J s y) * (c * f s y)) =
      (fun y => c * (Real.exp (X.J s y) * f s y)) := by
    ext y; ring
  rw [heq, integral_const_mul, hf0 s, mul_zero]

private lemma centered_sum {κ : Type} [DecidableEq κ] (t : Finset κ) {F : κ → Fn ι σ}
    (hFt : ∀ k ∈ t, TameS (F k)) (hF0 : ∀ k ∈ t, X.Centered (F k)) :
    X.Centered (fun s y => ∑ k ∈ t, F k s y) := by
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact X.centered_zero
  | @insert k r hk ih =>
    have hrt : ∀ j ∈ r, TameS (F j) := fun j hj => hFt j (Finset.mem_insert_of_mem hj)
    have hr0 : ∀ j ∈ r, X.Centered (F j) := fun j hj => hF0 j (Finset.mem_insert_of_mem hj)
    have heq : (fun s y => ∑ j ∈ insert k r, F j s y) =
        (fun s y => F k s y + ∑ j ∈ r, F j s y) := by
      ext s y; exact Finset.sum_insert hk
    rw [heq]
    exact X.centered_add (hFt k (Finset.mem_insert_self k r)) (TameS.sum r hrt)
      (hF0 k (Finset.mem_insert_self k r)) (ih hrt hr0)

private lemma Z_pos (s : σ) : 0 < ∫ y, Real.exp (X.J s y) ∂stdG ι := by
  have h1 : Integrable (fun y => Real.exp (X.J s y)) (stdG ι) :=
    (X.mild_J s).exp_tame.integrable
  have h2 : Integrable (fun y => Real.exp (-X.J s y)) (stdG ι) := by
    have hm : Mild ∅ (fun y => (-1 : ℝ) * X.J s y) := (X.mild_J s).const_mul (-1)
    simpa [neg_one_mul] using hm.exp_tame.integrable
  have h3 : Integrable (fun _ : ι → ℝ => (1 : ℝ)) (stdG ι) :=
    Tame.integrable (reg_const (W := Finset.univ) (1 : ℝ))
  have hbound : ∀ t : ℝ, 2 * t ≤ t ^ 2 * (∫ y, Real.exp (X.J s y) ∂stdG ι) +
      ∫ y, Real.exp (-X.J s y) ∂stdG ι := by
    intro t
    have hpt : ∀ y : ι → ℝ,
        0 ≤ t ^ 2 * Real.exp (X.J s y) - 2 * t * (1 : ℝ) + Real.exp (-X.J s y) := by
      intro y
      have he1 : Real.exp (X.J s y / 2) ^ 2 = Real.exp (X.J s y) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (-X.J s y / 2) ^ 2 = Real.exp (-X.J s y) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have he3 : Real.exp (X.J s y / 2) * Real.exp (-X.J s y / 2) = 1 := by
        rw [← Real.exp_add]; convert Real.exp_zero; ring
      calc 0 ≤ (t * Real.exp (X.J s y / 2) - Real.exp (-X.J s y / 2)) ^ 2 := sq_nonneg _
        _ = t ^ 2 * Real.exp (X.J s y / 2) ^ 2 -
              2 * t * (Real.exp (X.J s y / 2) * Real.exp (-X.J s y / 2)) +
              Real.exp (-X.J s y / 2) ^ 2 := by ring
        _ = t ^ 2 * Real.exp (X.J s y) - 2 * t * (1 : ℝ) + Real.exp (-X.J s y) := by
              rw [he1, he2, he3]
    have hsub_int : Integrable (fun y => t ^ 2 * Real.exp (X.J s y) - 2 * t * (1 : ℝ)) (stdG ι) :=
      (h1.const_mul (t ^ 2)).sub (h3.const_mul (2 * t))
    have hint :
        0 ≤ ∫ y, (t ^ 2 * Real.exp (X.J s y) - 2 * t * (1 : ℝ) + Real.exp (-X.J s y)) ∂stdG ι :=
      integral_nonneg hpt
    rw [integral_add hsub_int h2,
        integral_sub (h1.const_mul (t ^ 2)) (h3.const_mul (2 * t)),
        integral_const_mul, integral_const_mul] at hint
    have hone : ∫ _ : ι → ℝ, (1 : ℝ) ∂stdG ι = 1 := by simp [integral_const]
    rw [hone] at hint
    linarith
  by_contra hle
  push_neg at hle
  have h0 : 0 ≤ ∫ y, Real.exp (X.J s y) ∂stdG ι := integral_nonneg fun y => (Real.exp_pos _).le
  have hzero : ∫ y, Real.exp (X.J s y) ∂stdG ι = 0 := le_antisymm hle h0
  have hcontra := hbound (|∫ y, Real.exp (-X.J s y) ∂stdG ι| + 1)
  rw [hzero, mul_zero, zero_add] at hcontra
  have habs := le_abs_self (∫ y, Real.exp (-X.J s y) ∂stdG ι)
  have hnn := abs_nonneg (∫ y, Real.exp (-X.J s y) ∂stdG ι)
  linarith

private lemma del_pos {i : ℕ} (hi : i < X.L) : 0 < X.del i :=
  sub_pos.mpr (X.inc i hi)

private lemma sum_range_del (n : ℕ) :
    ∑ i ∈ Finset.range n, X.del i = X.a n - X.a 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, del]
    ring

private lemma sum_del : ∑ i ∈ Finset.range X.L, X.del i = 1 - X.a 0 := by
  rw [X.sum_range_del, X.top]

private lemma a_zero_le_one : X.a 0 ≤ 1 := by
  have h : 0 ≤ ∑ i ∈ Finset.range X.L, X.del i :=
    Finset.sum_nonneg fun i hi => (X.del_pos (Finset.mem_range.mp hi)).le
  rw [X.sum_del] at h
  linarith

private lemma cond_zero (i : ℕ) (y : ι → ℝ) : X.cond i (fun _ _ => 0) y = 0 := by
  simp [cond]

private lemma P_zero (i : ℕ) (α : ι) (s : σ) (y : ι → ℝ) :
    X.P i (fun _ _ _ => 0) α s y = 0 := by
  unfold P
  by_cases hα : X.lev α ≤ i
  · simp only [if_pos hα, X.cond_zero]
  · simp only [if_neg hα]

private lemma P_add {i : ℕ} {u v : ι → Fn ι σ} (hu : ∀ α, TameS (u α)) (hv : ∀ α, TameS (v α))
    (α : ι) (s : σ) (y : ι → ℝ) :
    X.P i (fun β s y => u β s y + v β s y) α s y = X.P i u α s y + X.P i v α s y := by
  unfold P
  by_cases hα : X.lev α ≤ i
  · simp only [if_pos hα]
    exact X.cond_add (hu α) (hv α) y
  · simp only [if_neg hα, add_zero]

private lemma Dstar_zero (s : σ) (y : ι → ℝ) :
    X.Dstar (fun _ _ _ => 0) s y = 0 := by
  unfold Dstar
  refine Finset.sum_eq_zero fun α _ => ?_
  rw [pd_const]
  ring

private lemma Dstar_add {u v : ι → Fn ι σ} (hu : ∀ α, TameS (u α)) (hv : ∀ α, TameS (v α))
    (s : σ) (y : ι → ℝ) :
    X.Dstar (fun α s y => u α s y + v α s y) s y = X.Dstar u s y + X.Dstar v s y := by
  unfold Dstar
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [pd_add ((hu α s).contDiff 1) ((hv α s).contDiff 1) α y]
  ring

private lemma Dstar_const_mul (c : ℝ) {v : ι → Fn ι σ} (hv : ∀ α, TameS (v α))
    (s : σ) (y : ι → ℝ) :
    X.Dstar (fun α s y => c * v α s y) s y = c * X.Dstar v s y := by
  unfold Dstar
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [pd_const_mul ((hv α s).contDiff 1) c α y]
  ring

private lemma Dstar_sub {u v : ι → Fn ι σ} (hu : ∀ α, TameS (u α)) (hv : ∀ α, TameS (v α))
    (s : σ) (y : ι → ℝ) :
    X.Dstar (fun α s y => u α s y - v α s y) s y = X.Dstar u s y - X.Dstar v s y := by
  unfold Dstar
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [pd_sub_tame (hu α s) (hv α s) α y]
  ring

private lemma Dstar_sum {κ : Type} [DecidableEq κ] (t : Finset κ) {V : κ → ι → Fn ι σ}
    (hV : ∀ k ∈ t, ∀ α, TameS (V k α)) (s : σ) (y : ι → ℝ) :
    X.Dstar (fun α s y => ∑ k ∈ t, V k α s y) s y = ∑ k ∈ t, X.Dstar (V k) s y := by
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact X.Dstar_zero s y
  | @insert k r hk ih =>
    have hkr : ∀ j ∈ r, ∀ α, TameS (V j α) := fun j hj => hV j (Finset.mem_insert_of_mem hj)
    have hVk : ∀ α, TameS (V k α) := hV k (Finset.mem_insert_self k r)
    have hVr : ∀ α, TameS (fun s y => ∑ j ∈ r, V j α s y) :=
      fun α => TameS.sum r (F := fun j => V j α) (fun j hj => hkr j hj α)
    have heq : (fun α s y => ∑ j ∈ insert k r, V j α s y) =
        (fun α s y => V k α s y + ∑ j ∈ r, V j α s y) := by
      ext α s y; exact Finset.sum_insert hk
    rw [heq, X.Dstar_add hVk hVr s y, ih hkr, Finset.sum_insert hk]

private lemma Dstar_centered {v : ι → Fn ι σ} (hv : ∀ α, TameS (v α)) :
    X.Centered (X.Dstar v) := by
  intro s
  have h1 : (fun y => Real.exp (X.J s y) * X.Dstar v s y) =
      (fun y => Real.exp (X.J s y) *
        (X.Dstar v s y * (fun (_ : σ) (_ : ι → ℝ) => (1 : ℝ)) s y)) := by
    ext y; dsimp only; ring
  have hadj := X.Dstar_adjoint hv (tameS_const (fun _ => (1 : ℝ))) s
  rw [h1, hadj]
  have h2 : (fun y => Real.exp (X.J s y) * ∑ α, v α s y * pd α (fun _ => (1 : ℝ)) y) =
      (fun _ => 0) := by
    ext y
    have hsum : ∑ α : ι, v α s y * pd α (fun _ => (1 : ℝ)) y = 0 :=
      Finset.sum_eq_zero fun α _ => by rw [pd_const]; ring
    rw [hsum, mul_zero]
  rw [h2, integral_zero]

private lemma Dstar_P_eq {i : ℕ} (hi : i < X.L) {v : ι → Fn ι σ} (hv : ∀ α, TameS (v α))
    (s : σ) (y : ι → ℝ) :
    X.Dstar (X.P i v) s y = X.cond i (X.Dstar v) y +
      ∑ α : ι, (pd α (X.g i) y - X.p α s y) * X.P i v α s y := by
  rw [X.cond_Dstar hi hv s y, Dstar, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => by ring

private def Lam (f : Fn ι σ) : Fn ι σ := X.Dstar (fun α s => pd α (f s))

private lemma Lam_tame {f : Fn ι σ} (hf : TameS f) : TameS (X.Lam f) :=
  X.Dstar_tame fun α => hf.pd α

private def Aop (r θ : ℝ) (f : Fn ι σ) : Fn ι σ := fun s y =>
  X.Lam f s y -
    θ * ∑ i ∈ Finset.range X.L, X.del i * X.Dstar (X.P i (fun α s => pd α (f s))) s y +
    (1 - θ) * r * f s y

private lemma Aop_tame (r θ : ℝ) {f : Fn ι σ} (hf : TameS f) : TameS (X.Aop r θ f) := by
  have hsum : TameS (fun s y => ∑ i ∈ Finset.range X.L,
      X.del i * X.Dstar (X.P i (fun α s => pd α (f s))) s y) :=
    TameS.sum (Finset.range X.L) fun i hi =>
      (X.Dstar_tame (X.tameS_P (Finset.mem_range.mp hi) (fun α => hf.pd α))).const_mul (X.del i)
  exact ((X.Lam_tame hf).sub (hsum.const_mul θ)).add (hf.const_mul ((1 - θ) * r))

private lemma Aop_zero (r θ : ℝ) (s : σ) (y : ι → ℝ) :
    X.Aop r θ (fun _ _ => 0) s y = 0 := by
  have hpd : (fun α (_ : σ) => pd α (fun _ : ι → ℝ => (0 : ℝ))) = (fun _ _ _ => 0) := by
    ext α s' y'; exact pd_const 0 α y'
  unfold Aop Lam
  rw [hpd, X.Dstar_zero]
  have hsum : ∑ i ∈ Finset.range X.L, X.del i * X.Dstar (X.P i (fun _ _ _ => 0)) s y = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hP : X.P i (fun _ _ _ => 0) = fun _ _ _ => 0 := by
      ext α s' y'; exact X.P_zero i α s' y'
    rw [hP, X.Dstar_zero, mul_zero]
  rw [hsum]
  ring

private lemma Aop_add (r θ : ℝ) {f g : Fn ι σ} (hf : TameS f) (hg : TameS g)
    (s : σ) (y : ι → ℝ) :
    X.Aop r θ (fun s y => f s y + g s y) s y = X.Aop r θ f s y + X.Aop r θ g s y := by
  have hpd : (fun α s => pd α (fun y => f s y + g s y)) =
      (fun α s y => pd α (f s) y + pd α (g s) y) := by
    ext α s' y'; exact pd_add ((hf s').contDiff 1) ((hg s').contDiff 1) α y'
  unfold Aop Lam
  rw [hpd, X.Dstar_add (fun α => hf.pd α) (fun α => hg.pd α)]
  have hsum :
      ∑ i ∈ Finset.range X.L,
        X.del i * X.Dstar (X.P i (fun α s y => pd α (f s) y + pd α (g s) y)) s y =
      (∑ i ∈ Finset.range X.L, X.del i * X.Dstar (X.P i (fun α s => pd α (f s))) s y) +
      ∑ i ∈ Finset.range X.L, X.del i * X.Dstar (X.P i (fun α s => pd α (g s))) s y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiL : i < X.L := Finset.mem_range.mp hi
    have hP : X.P i (fun α s y => pd α (f s) y + pd α (g s) y) =
        fun α s y => X.P i (fun β s => pd β (f s)) α s y + X.P i (fun β s => pd β (g s)) α s y := by
      ext α s' y'; exact X.P_add (fun β => hf.pd β) (fun β => hg.pd β) α s' y'
    rw [hP, X.Dstar_add (X.tameS_P hiL (fun β => hf.pd β)) (X.tameS_P hiL (fun β => hg.pd β)),
        mul_add]
  rw [hsum]
  ring

private lemma Aop_one (r : ℝ) {f : Fn ι σ} (hf : TameS f) (s : σ) (y : ι → ℝ) :
    X.Aop r 1 f s y = X.Dstar (X.lift f) s y := by
  have h1 : X.lift f = fun α s y =>
      pd α (f s) y - ∑ i ∈ Finset.range X.L, X.del i * X.P i (fun β s => pd β (f s)) α s y := rfl
  have hsum_tame : ∀ α, TameS (fun s y =>
      ∑ i ∈ Finset.range X.L, X.del i * X.P i (fun β s => pd β (f s)) α s y) := fun α =>
    TameS.sum (Finset.range X.L) fun i hi =>
      (X.tameS_P (Finset.mem_range.mp hi) (fun β => hf.pd β) α).const_mul (X.del i)
  rw [h1, X.Dstar_sub (fun α => hf.pd α) hsum_tame,
      X.Dstar_sum (Finset.range X.L)
        (V := fun i α s y => X.del i * X.P i (fun β s => pd β (f s)) α s y)
        (fun i hi α =>
          (X.tameS_P (Finset.mem_range.mp hi) (fun β => hf.pd β) α).const_mul (X.del i))]
  have hterm : ∑ i ∈ Finset.range X.L,
      X.Dstar (fun α s y => X.del i * X.P i (fun β s => pd β (f s)) α s y) s y =
      ∑ i ∈ Finset.range X.L, X.del i * X.Dstar (X.P i (fun β s => pd β (f s))) s y := by
    refine Finset.sum_congr rfl fun i hi => ?_
    exact X.Dstar_const_mul (X.del i)
      (X.tameS_P (Finset.mem_range.mp hi) (fun β => hf.pd β)) s y
  rw [hterm]
  unfold Aop Lam
  ring

private lemma Aop_centered (r θ : ℝ) {f : Fn ι σ} (hf : TameS f) (hf0 : X.Centered f) :
    X.Centered (X.Aop r θ f) := by
  have h1 : X.Centered (X.Lam f) := X.Dstar_centered fun α => hf.pd α
  have h2t : TameS (fun s y => ∑ i ∈ Finset.range X.L,
      X.del i * X.Dstar (X.P i (fun α s => pd α (f s))) s y) :=
    TameS.sum (Finset.range X.L)
      (F := fun i s y => X.del i * X.Dstar (X.P i (fun α s => pd α (f s))) s y)
      fun i hi =>
        (X.Dstar_tame (X.tameS_P (Finset.mem_range.mp hi) (fun α => hf.pd α))).const_mul (X.del i)
  have h2 : X.Centered (fun s y => ∑ i ∈ Finset.range X.L,
      X.del i * X.Dstar (X.P i (fun α s => pd α (f s))) s y) :=
    X.centered_sum (Finset.range X.L)
      (F := fun i s y => X.del i * X.Dstar (X.P i (fun α s => pd α (f s))) s y)
      (fun i hi =>
        (X.Dstar_tame (X.tameS_P (Finset.mem_range.mp hi) (fun α => hf.pd α))).const_mul (X.del i))
      (fun i hi => X.centered_const_mul (X.del i)
        (X.Dstar_centered (X.tameS_P (Finset.mem_range.mp hi) (fun α => hf.pd α))))
  have h12 : X.Centered (fun s y => X.Lam f s y - θ * ∑ i ∈ Finset.range X.L,
      X.del i * X.Dstar (X.P i (fun α s => pd α (f s))) s y) :=
    X.centered_sub (X.Lam_tame hf) (h2t.const_mul θ) h1 (X.centered_const_mul θ h2)
  have h3 : X.Centered (fun s y => ((1 - θ) * r) * f s y) :=
    X.centered_const_mul ((1 - θ) * r) hf0
  exact X.centered_add ((X.Lam_tame hf).sub (h2t.const_mul θ)) (hf.const_mul ((1 - θ) * r)) h12 h3

private def Bterm (f : Fn ι σ) : Fn ι σ := fun s y =>
  ∑ i ∈ Finset.range X.L, X.del i *
    ∑ α : ι, (pd α (X.g i) y - X.p α s y) * X.P i (fun β s => pd β (f s)) α s y

private lemma Bterm_tame {f : Fn ι σ} (hf : TameS f) : TameS (X.Bterm f) :=
  TameS.sum (Finset.range X.L) fun i hi =>
    (TameS.sum Finset.univ fun α _ =>
      ((X.tameS_pd_g (Finset.mem_range.mp hi) α).sub (X.tame_p α)).mul
        (X.tameS_P (Finset.mem_range.mp hi) (fun β => hf.pd β) α)).const_mul (X.del i)

private def Eterm (f : Fn ι σ) : Fn ι σ := fun _ y =>
  ∑ i ∈ Finset.range X.L, X.del i * X.cond i (X.Lam f) y

private lemma Eterm_tame {f : Fn ι σ} (hf : TameS f) : TameS (X.Eterm f) :=
  TameS.sum (Finset.range X.L) fun i hi =>
    (X.tameS_cond (Finset.mem_range.mp hi) (X.Lam_tame hf)).const_mul (X.del i)

private lemma Aop_decomp (r θ : ℝ) {f : Fn ι σ} (hf : TameS f) (s : σ) (y : ι → ℝ) :
    X.Aop r θ f s y =
      (X.Lam f s y - θ * X.Eterm f s y) - θ * X.Bterm f s y + (1 - θ) * r * f s y := by
  unfold Aop Eterm Bterm Lam
  have hsum :
      ∑ i ∈ Finset.range X.L, X.del i * X.Dstar (X.P i (fun α s => pd α (f s))) s y =
      (∑ i ∈ Finset.range X.L, X.del i * X.cond i (X.Dstar (fun α s => pd α (f s))) y) +
      ∑ i ∈ Finset.range X.L, X.del i *
        ∑ α : ι, (pd α (X.g i) y - X.p α s y) * X.P i (fun β s => pd β (f s)) α s y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [X.Dstar_P_eq (Finset.mem_range.mp hi) (fun α => hf.pd α) s y, mul_add]
  rw [hsum]
  ring

private lemma Aop_sub_theta (r θ θ' : ℝ) {f : Fn ι σ} (hf : TameS f) (s : σ) (y : ι → ℝ) :
    X.Aop r θ f s y - X.Aop r θ' f s y =
      (θ' - θ) * (X.Eterm f s y + X.Bterm f s y + r * f s y) := by
  rw [X.Aop_decomp r θ hf s y, X.Aop_decomp r θ' hf s y]
  ring

private lemma E_Lam_mul {f : Fn ι σ} (hf : TameS f) :
    X.E (fun s y => X.Lam f s y * f s y) = X.ND f ^ 2 := by
  rw [X.ND_sq]
  unfold E Lam
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [X.Dstar_adjoint (fun α => hf.pd α) hf s]
  have heq : (fun y => Real.exp (X.J s y) * ∑ α, pd α (f s) y * pd α (f s) y) =
      (fun y => Real.exp (X.J s y) * ∑ α, pd α (f s) y ^ 2) := by
    ext y; simp only [sq]
  rw [heq]

private lemma E_Dstar_P_mul_le {i : ℕ} (hi : i < X.L) {f : Fn ι σ} (hf : TameS f) :
    X.E (fun s y => X.Dstar (X.P i (fun α s => pd α (f s))) s y * f s y) ≤ X.ND f ^ 2 := by
  have hadj : X.E (fun s y => X.Dstar (X.P i (fun α s => pd α (f s))) s y * f s y) =
      X.E (fun s y => ∑ α : ι, X.P i (fun β s => pd β (f s)) α s y * pd α (f s) y) := by
    unfold E
    refine Finset.sum_congr rfl fun s _ => ?_
    exact X.Dstar_adjoint (X.tameS_P hi (fun α => hf.pd α)) hf s
  rw [hadj, X.ND_sq,
      X.E_sum Finset.univ (F := fun α s y => X.P i (fun β s => pd β (f s)) α s y * pd α (f s) y)
        (fun α _ => (X.tameS_P hi (fun β => hf.pd β) α).mul (hf.pd α)),
      X.E_sum Finset.univ (F := fun α s y => pd α (f s) y ^ 2) (fun α _ => (hf.pd α).sq)]
  refine Finset.sum_le_sum fun α _ => ?_
  by_cases hα : X.lev α ≤ i
  · have hP : (fun s y => X.P i (fun β s => pd β (f s)) α s y * pd α (f s) y) =
        (fun s y => X.cond i (fun s => pd α (f s)) y * pd α (f s) y) := by
      ext s y; simp [P, hα]
    rw [hP, X.E_cond_mul hi (hf.pd α) (hf.pd α)]
    simpa [sq] using X.E_cond_sq_le hi (hf.pd α)
  · have hP : (fun s y => X.P i (fun β s => pd β (f s)) α s y * pd α (f s) y) =
        (fun _ _ => 0) := by
      ext s y; simp [P, hα]
    rw [hP, X.E_zero]
    exact X.E_sq_nonneg _

private lemma E_Aop_mul_ge {r θ : ℝ} (hr : 0 ≤ r) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {f : Fn ι σ} (hf : TameS f) :
    X.a 0 * X.ND f ^ 2 ≤ X.E (fun s y => X.Aop r θ f s y * f s y) := by
  have hterm_tame : ∀ i ∈ Finset.range X.L,
      TameS (fun s y => X.del i * (X.Dstar (X.P i (fun α s => pd α (f s))) s y * f s y)) :=
    fun i hi =>
      ((X.Dstar_tame (X.tameS_P (Finset.mem_range.mp hi) (fun α => hf.pd α))).mul hf).const_mul
        (X.del i)
  have hsum_tame : TameS (fun s y => ∑ i ∈ Finset.range X.L,
      X.del i * (X.Dstar (X.P i (fun α s => pd α (f s))) s y * f s y)) :=
    TameS.sum (Finset.range X.L) hterm_tame
  have hexp : (fun s y => X.Aop r θ f s y * f s y) =
      (fun s y => (X.Lam f s y * f s y -
        θ * ∑ i ∈ Finset.range X.L,
          X.del i * (X.Dstar (X.P i (fun α s => pd α (f s))) s y * f s y)) +
        ((1 - θ) * r) * (f s y ^ 2)) := by
    ext s y
    have hsum : (∑ i ∈ Finset.range X.L,
        X.del i * X.Dstar (X.P i (fun α s => pd α (f s))) s y) * f s y =
        ∑ i ∈ Finset.range X.L,
          X.del i * (X.Dstar (X.P i (fun α s => pd α (f s))) s y * f s y) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    unfold Aop
    calc (X.Lam f s y - θ * ∑ i ∈ Finset.range X.L,
            X.del i * X.Dstar (X.P i (fun α s => pd α (f s))) s y + (1 - θ) * r * f s y) * f s y
        = X.Lam f s y * f s y - θ * ((∑ i ∈ Finset.range X.L,
            X.del i * X.Dstar (X.P i (fun α s => pd α (f s))) s y) * f s y) +
            ((1 - θ) * r) * (f s y ^ 2) := by ring
      _ = _ := by rw [hsum]
  rw [hexp,
      X.E_add (((X.Lam_tame hf).mul hf).sub (hsum_tame.const_mul θ)) (hf.sq.const_mul ((1 - θ) * r)),
      X.E_sub ((X.Lam_tame hf).mul hf) (hsum_tame.const_mul θ),
      X.E_const_mul, X.E_const_mul,
      X.E_sum (Finset.range X.L) hterm_tame,
      X.E_Lam_mul hf]
  have hPsum : ∑ i ∈ Finset.range X.L,
      X.E (fun s y => X.del i * (X.Dstar (X.P i (fun α s => pd α (f s))) s y * f s y)) ≤
      (1 - X.a 0) * X.ND f ^ 2 := by
    calc ∑ i ∈ Finset.range X.L,
          X.E (fun s y => X.del i * (X.Dstar (X.P i (fun α s => pd α (f s))) s y * f s y))
        = ∑ i ∈ Finset.range X.L,
          X.del i * X.E (fun s y => X.Dstar (X.P i (fun α s => pd α (f s))) s y * f s y) := by
          refine Finset.sum_congr rfl fun i _ => X.E_const_mul _ _
      _ ≤ ∑ i ∈ Finset.range X.L, X.del i * X.ND f ^ 2 := by
          refine Finset.sum_le_sum fun i hi =>
            mul_le_mul_of_nonneg_left (X.E_Dstar_P_mul_le (Finset.mem_range.mp hi) hf)
              (X.del_pos (Finset.mem_range.mp hi)).le
      _ = (1 - X.a 0) * X.ND f ^ 2 := by
          rw [← Finset.sum_mul, X.sum_del]
  have hθsum : θ * ∑ i ∈ Finset.range X.L,
      X.E (fun s y => X.del i * (X.Dstar (X.P i (fun α s => pd α (f s))) s y * f s y)) ≤
      (1 - X.a 0) * X.ND f ^ 2 := by
    calc θ * ∑ i ∈ Finset.range X.L,
          X.E (fun s y => X.del i * (X.Dstar (X.P i (fun α s => pd α (f s))) s y * f s y))
        ≤ θ * ((1 - X.a 0) * X.ND f ^ 2) := mul_le_mul_of_nonneg_left hPsum hθ0
      _ ≤ 1 * ((1 - X.a 0) * X.ND f ^ 2) :=
          mul_le_mul_of_nonneg_right hθ1 (mul_nonneg (sub_nonneg.mpr X.a_zero_le_one) (sq_nonneg _))
      _ = (1 - X.a 0) * X.ND f ^ 2 := one_mul _
  have hrterm : 0 ≤ (1 - θ) * r * X.E (fun s y => f s y ^ 2) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hθ1) hr) (X.E_sq_nonneg f)
  have hident : X.ND f ^ 2 - (1 - X.a 0) * X.ND f ^ 2 = X.a 0 * X.ND f ^ 2 := by ring
  linarith

private lemma ND_le_N_Aop {r θ : ℝ} (hr : 0 ≤ r) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {f : Fn ι σ} (hf : TameS f) (h0 : X.Centered f) :
    X.ND f ≤ (X.a 0)⁻¹ * X.N (X.Aop r θ f) := by
  have h1 := X.E_Aop_mul_ge hr hθ0 hθ1 hf
  have h2 := le_trans (le_abs_self _) (X.E_cauchy_schwarz (X.Aop_tame r θ hf) hf)
  have h3 : X.N f ≤ X.ND f := by
    have hp := X.poincare hf h0
    rw [← X.N_sq, ← X.ND_sq] at hp
    nlinarith [X.N_nonneg f, X.ND_nonneg f]
  have h4 : X.a 0 * X.ND f ^ 2 ≤ X.N (X.Aop r θ f) * X.ND f := by
    have := mul_le_mul_of_nonneg_left h3 (X.N_nonneg (X.Aop r θ f))
    linarith
  have h5 : X.a 0 * X.ND f ≤ X.N (X.Aop r θ f) := by
    rcases (X.ND_nonneg f).eq_or_lt with hND0 | hNDpos
    · rw [← hND0, mul_zero]; exact X.N_nonneg _
    · nlinarith
  have ha0 : 0 < X.a 0 := X.pos
  calc X.ND f = (X.a 0)⁻¹ * (X.a 0 * X.ND f) := by field_simp [ha0.ne']
    _ ≤ (X.a 0)⁻¹ * X.N (X.Aop r θ f) :=
      mul_le_mul_of_nonneg_left h5 (inv_nonneg.mpr ha0.le)

private lemma N_le_N_Aop {r θ : ℝ} (hr : 0 ≤ r) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {f : Fn ι σ} (hf : TameS f) (h0 : X.Centered f) :
    X.N f ≤ (X.a 0)⁻¹ * X.N (X.Aop r θ f) := by
  have hpoinc : X.N f ≤ X.ND f := by
    have hp := X.poincare hf h0
    rw [← X.N_sq, ← X.ND_sq] at hp
    nlinarith [X.N_nonneg f, X.ND_nonneg f]
  exact le_trans hpoinc (X.ND_le_N_Aop hr hθ0 hθ1 hf h0)

private lemma mild_pd_bounded {f : (ι → ℝ) → ℝ} (hf : Mild ∅ f) (α : ι) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ι → ℝ, |pd α f y| ≤ C := by
  obtain ⟨C, hC⟩ := (hf.2 α).grow
  refine ⟨max C 0, le_max_right _ _, fun y => ?_⟩
  have hy := hC y
  simp only [Finset.sum_empty, mul_zero, Real.exp_zero, mul_one] at hy
  exact le_trans hy (le_max_left _ _)

private lemma score_diff_bounded :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i ∈ Finset.range X.L, ∀ (α : ι) (s : σ) (y : ι → ℝ),
      |pd α (X.g i) y - X.p α s y| ≤ M := by
  have hg : ∀ i : ℕ, ∀ α : ι, ∃ C : ℝ, 0 ≤ C ∧ (i < X.L → ∀ y, |pd α (X.g i) y| ≤ C) := by
    intro i α
    by_cases hi : i < X.L
    · obtain ⟨C, hC0, hC⟩ := mild_pd_bounded (X.mild i hi) α
      exact ⟨C, hC0, fun _ => hC⟩
    · exact ⟨0, le_rfl, fun h => absurd h hi⟩
  have hp : ∀ (α : ι) (s : σ), ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |X.p α s y| ≤ C := fun α s =>
    mild_pd_bounded (X.mild_J s) α
  choose Cg hCg0 hCg using hg
  choose Cp hCp0 hCp using hp
  refine ⟨(∑ i ∈ Finset.range X.L, ∑ α : ι, Cg i α) + ∑ α : ι, ∑ s : σ, Cp α s, ?_, ?_⟩
  · exact add_nonneg
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun α _ => hCg0 i α)
      (Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun s _ => hCp0 α s)
  · intro i hi α s y
    have h1 : |pd α (X.g i) y| ≤ Cg i α := hCg i α (Finset.mem_range.mp hi) y
    have h2 : |X.p α s y| ≤ Cp α s := hCp α s y
    have h3 : Cg i α ≤ ∑ j ∈ Finset.range X.L, ∑ β : ι, Cg j β := by
      calc Cg i α ≤ ∑ β : ι, Cg i β :=
            Finset.single_le_sum (fun β _ => hCg0 i β) (Finset.mem_univ α)
        _ ≤ ∑ j ∈ Finset.range X.L, ∑ β : ι, Cg j β :=
            Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun β _ => hCg0 j β) hi
    have h4 : Cp α s ≤ ∑ β : ι, ∑ t : σ, Cp β t := by
      calc Cp α s ≤ ∑ t : σ, Cp α t :=
            Finset.single_le_sum (fun t _ => hCp0 α t) (Finset.mem_univ s)
        _ ≤ ∑ β : ι, ∑ t : σ, Cp β t :=
            Finset.single_le_sum (fun β _ => Finset.sum_nonneg fun t _ => hCp0 β t)
              (Finset.mem_univ α)
    calc |pd α (X.g i) y - X.p α s y|
        ≤ |pd α (X.g i) y| + |X.p α s y| := abs_sub _ _
      _ ≤ Cg i α + Cp α s := add_le_add h1 h2
      _ ≤ _ := add_le_add h3 h4

private lemma N_Bterm_le {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ i ∈ Finset.range X.L, ∀ (α : ι) (s : σ) (y : ι → ℝ),
      |pd α (X.g i) y - X.p α s y| ≤ M)
    {f : Fn ι σ} (hf : TameS f) :
    X.N (X.Bterm f) ≤ ((Fintype.card ι : ℝ) * M) * X.ND f := by
  have h1 : X.N (X.Bterm f) ≤ ∑ i ∈ Finset.range X.L,
      X.N (fun s y => X.del i * ∑ α : ι, (pd α (X.g i) y - X.p α s y) *
        X.P i (fun β s => pd β (f s)) α s y) :=
    X.N_sum_le (Finset.range X.L) fun i hi =>
      (TameS.sum Finset.univ fun α _ =>
        ((X.tameS_pd_g (Finset.mem_range.mp hi) α).sub (X.tame_p α)).mul
          (X.tameS_P (Finset.mem_range.mp hi) (fun β => hf.pd β) α)).const_mul (X.del i)
  have h2 : ∀ i ∈ Finset.range X.L,
      X.N (fun s y => X.del i * ∑ α : ι, (pd α (X.g i) y - X.p α s y) *
        X.P i (fun β s => pd β (f s)) α s y) ≤
      X.del i * (((Fintype.card ι : ℝ) * M) * X.ND f) := by
    intro i hi
    have hiL : i < X.L := Finset.mem_range.mp hi
    rw [X.N_const_mul, abs_of_pos (X.del_pos hiL)]
    refine mul_le_mul_of_nonneg_left ?_ (X.del_pos hiL).le
    calc X.N (fun s y => ∑ α : ι, (pd α (X.g i) y - X.p α s y) *
            X.P i (fun β s => pd β (f s)) α s y)
        ≤ ∑ α : ι, X.N (fun s y => (pd α (X.g i) y - X.p α s y) *
            X.P i (fun β s => pd β (f s)) α s y) :=
          X.N_sum_le Finset.univ fun α _ =>
            ((X.tameS_pd_g hiL α).sub (X.tame_p α)).mul
              (X.tameS_P hiL (fun β => hf.pd β) α)
      _ ≤ ∑ _α : ι, M * X.ND f := by
          refine Finset.sum_le_sum fun α _ => ?_
          calc X.N (fun s y => (pd α (X.g i) y - X.p α s y) *
                  X.P i (fun β s => pd β (f s)) α s y)
              ≤ M * X.N (X.P i (fun β s => pd β (f s)) α) :=
                X.N_mul_bounded ((X.tameS_pd_g hiL α).sub (X.tame_p α))
                  (X.tameS_P hiL (fun β => hf.pd β) α) hM0 (hM i hi α)
            _ ≤ M * X.ND f :=
                mul_le_mul_of_nonneg_left (X.N_P_pd_le hiL hf α) hM0
      _ = ((Fintype.card ι : ℝ) * M) * X.ND f := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  calc X.N (X.Bterm f)
      ≤ ∑ i ∈ Finset.range X.L, X.del i * (((Fintype.card ι : ℝ) * M) * X.ND f) :=
        le_trans h1 (Finset.sum_le_sum h2)
    _ = (1 - X.a 0) * (((Fintype.card ι : ℝ) * M) * X.ND f) := by
        rw [← Finset.sum_mul, X.sum_del]
    _ ≤ 1 * (((Fintype.card ι : ℝ) * M) * X.ND f) :=
        mul_le_mul_of_nonneg_right (by linarith [X.pos])
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hM0) (X.ND_nonneg f))
    _ = ((Fintype.card ι : ℝ) * M) * X.ND f := one_mul _

private lemma N_Eterm_le {f : Fn ι σ} (hf : TameS f) :
    X.N (X.Eterm f) ≤ (1 - X.a 0) * X.N (X.Lam f) := by
  have h1 : X.N (X.Eterm f) ≤ ∑ i ∈ Finset.range X.L,
      X.N (fun _ y => X.del i * X.cond i (X.Lam f) y) :=
    X.N_sum_le (Finset.range X.L) (F := fun i _ y => X.del i * X.cond i (X.Lam f) y)
      fun i hi => (X.tameS_cond (Finset.mem_range.mp hi) (X.Lam_tame hf)).const_mul (X.del i)
  calc X.N (X.Eterm f)
      ≤ ∑ i ∈ Finset.range X.L, X.N (fun _ y => X.del i * X.cond i (X.Lam f) y) := h1
    _ ≤ ∑ i ∈ Finset.range X.L, X.del i * X.N (X.Lam f) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hiL : i < X.L := Finset.mem_range.mp hi
        rw [X.N_const_mul, abs_of_pos (X.del_pos hiL)]
        exact mul_le_mul_of_nonneg_left (X.N_cond_le hiL (X.Lam_tame hf)) (X.del_pos hiL).le
    _ = (1 - X.a 0) * X.N (X.Lam f) := by
        rw [← Finset.sum_mul, X.sum_del]

private lemma N_sub_theta_Eterm_ge {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {f : Fn ι σ} (hf : TameS f) :
    X.a 0 * X.N (X.Lam f) ≤ X.N (fun s y => X.Lam f s y - θ * X.Eterm f s y) := by
  have hsub := X.N_sub_ge (X.Lam_tame hf) ((X.Eterm_tame hf).const_mul θ)
  rw [X.N_const_mul, abs_of_nonneg hθ0] at hsub
  have hE := X.N_Eterm_le hf
  have h1 : θ * X.N (X.Eterm f) ≤ (1 - X.a 0) * X.N (X.Lam f) := by
    have h2 : θ * X.N (X.Eterm f) ≤ θ * ((1 - X.a 0) * X.N (X.Lam f)) :=
      mul_le_mul_of_nonneg_left hE hθ0
    have h3 : 0 ≤ (1 - X.a 0) * X.N (X.Lam f) :=
      mul_nonneg (sub_nonneg.mpr X.a_zero_le_one) (X.N_nonneg _)
    nlinarith
  have hident : X.N (X.Lam f) - (1 - X.a 0) * X.N (X.Lam f) = X.a 0 * X.N (X.Lam f) := by ring
  linarith

private lemma exists_perturb_const {r : ℝ} (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ {θ θ' : ℝ}, 0 ≤ θ → θ ≤ 1 →
      ∀ {f : Fn ι σ}, TameS f → X.Centered f →
        X.N (fun s y => X.Aop r θ f s y - X.Aop r θ' f s y) ≤
          C * |θ - θ'| * X.N (X.Aop r θ f) := by
  obtain ⟨M, hM0, hM⟩ := X.score_diff_bounded
  let M₁ : ℝ := (Fintype.card ι : ℝ) * M
  have hM₁ : 0 ≤ M₁ := mul_nonneg (Nat.cast_nonneg _) hM0
  let CLam : ℝ := (X.a 0)⁻¹ * (1 + (M₁ + r) * (X.a 0)⁻¹)
  let C : ℝ := CLam + (M₁ + r) * (X.a 0)⁻¹ + 1
  have hinv_nn : 0 ≤ (X.a 0)⁻¹ := inv_nonneg.mpr X.pos.le
  have hCLam_nn : 0 ≤ CLam := mul_nonneg hinv_nn (by nlinarith)
  have hCpos : 0 < C := by
    dsimp only [C]
    have hmr : 0 ≤ (M₁ + r) * (X.a 0)⁻¹ := mul_nonneg (add_nonneg hM₁ hr) hinv_nn
    linarith
  refine ⟨C, hCpos, ?_⟩
  intro θ θ' hθ0 hθ1 f hf h0
  have hND : X.ND f ≤ (X.a 0)⁻¹ * X.N (X.Aop r θ f) := X.ND_le_N_Aop hr hθ0 hθ1 hf h0
  have hNf : X.N f ≤ (X.a 0)⁻¹ * X.N (X.Aop r θ f) := X.N_le_N_Aop hr hθ0 hθ1 hf h0
  have hB : X.N (X.Bterm f) ≤ M₁ * (X.a 0)⁻¹ * X.N (X.Aop r θ f) := by
    calc X.N (X.Bterm f) ≤ M₁ * X.ND f := X.N_Bterm_le hM0 hM hf
      _ ≤ M₁ * ((X.a 0)⁻¹ * X.N (X.Aop r θ f)) := mul_le_mul_of_nonneg_left hND hM₁
      _ = M₁ * (X.a 0)⁻¹ * X.N (X.Aop r θ f) := by ring
  have hrN : r * X.N f ≤ r * (X.a 0)⁻¹ * X.N (X.Aop r θ f) := by
    calc r * X.N f ≤ r * ((X.a 0)⁻¹ * X.N (X.Aop r θ f)) := mul_le_mul_of_nonneg_left hNf hr
      _ = r * (X.a 0)⁻¹ * X.N (X.Aop r θ f) := by ring
  have hLam_a0 : X.a 0 * X.N (X.Lam f) ≤
      (1 + (M₁ + r) * (X.a 0)⁻¹) * X.N (X.Aop r θ f) := by
    have h1 := X.N_sub_theta_Eterm_ge hθ0 hθ1 hf
    have hrew : (fun s y => X.Lam f s y - θ * X.Eterm f s y) =
        (fun s y => (X.Aop r θ f s y + θ * X.Bterm f s y) - ((1 - θ) * r) * f s y) := by
      ext s y; rw [X.Aop_decomp r θ hf s y]; ring
    have h2 : X.N (fun s y => X.Lam f s y - θ * X.Eterm f s y) ≤
        X.N (X.Aop r θ f) + θ * X.N (X.Bterm f) + ((1 - θ) * r) * X.N f := by
      rw [hrew]
      have hsub := X.N_sub_le ((X.Aop_tame r θ hf).add ((X.Bterm_tame hf).const_mul θ))
        (hf.const_mul ((1 - θ) * r))
      have hadd := X.N_add_le (X.Aop_tame r θ hf) ((X.Bterm_tame hf).const_mul θ)
      rw [X.N_const_mul, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hθ1) hr)] at hsub
      rw [X.N_const_mul, abs_of_nonneg hθ0] at hadd
      linarith
    have h3 : θ * X.N (X.Bterm f) ≤ M₁ * (X.a 0)⁻¹ * X.N (X.Aop r θ f) := by
      calc θ * X.N (X.Bterm f)
          ≤ 1 * X.N (X.Bterm f) := mul_le_mul_of_nonneg_right hθ1 (X.N_nonneg _)
        _ = X.N (X.Bterm f) := one_mul _
        _ ≤ M₁ * (X.a 0)⁻¹ * X.N (X.Aop r θ f) := hB
    have h4 : ((1 - θ) * r) * X.N f ≤ r * (X.a 0)⁻¹ * X.N (X.Aop r θ f) := by
      have h1θ : (1 - θ) * r ≤ r := by nlinarith
      calc ((1 - θ) * r) * X.N f
          ≤ r * X.N f := mul_le_mul_of_nonneg_right h1θ (X.N_nonneg _)
        _ ≤ r * (X.a 0)⁻¹ * X.N (X.Aop r θ f) := hrN
    have h5 : X.N (X.Aop r θ f) + M₁ * (X.a 0)⁻¹ * X.N (X.Aop r θ f) +
        r * (X.a 0)⁻¹ * X.N (X.Aop r θ f) =
        (1 + (M₁ + r) * (X.a 0)⁻¹) * X.N (X.Aop r θ f) := by ring
    linarith
  have hLam : X.N (X.Lam f) ≤ CLam * X.N (X.Aop r θ f) := by
    calc X.N (X.Lam f)
        = (X.a 0)⁻¹ * (X.a 0 * X.N (X.Lam f)) := by field_simp [X.pos.ne']
      _ ≤ (X.a 0)⁻¹ * ((1 + (M₁ + r) * (X.a 0)⁻¹) * X.N (X.Aop r θ f)) :=
          mul_le_mul_of_nonneg_left hLam_a0 hinv_nn
      _ = CLam * X.N (X.Aop r θ f) := by dsimp only [CLam]; ring
  have hEterm : X.N (X.Eterm f) ≤ CLam * X.N (X.Aop r θ f) := by
    calc X.N (X.Eterm f)
        ≤ (1 - X.a 0) * X.N (X.Lam f) := X.N_Eterm_le hf
      _ ≤ 1 * X.N (X.Lam f) := mul_le_mul_of_nonneg_right (by linarith [X.pos]) (X.N_nonneg _)
      _ = X.N (X.Lam f) := one_mul _
      _ ≤ CLam * X.N (X.Aop r θ f) := hLam
  have hrew : (fun s y => X.Aop r θ f s y - X.Aop r θ' f s y) =
      (fun s y => (θ' - θ) * ((X.Eterm f s y + X.Bterm f s y) + r * f s y)) := by
    ext s y; exact X.Aop_sub_theta r θ θ' hf s y
  rw [hrew, X.N_const_mul, abs_sub_comm]
  have hsum_le : X.N (fun s y => (X.Eterm f s y + X.Bterm f s y) + r * f s y) ≤
      C * X.N (X.Aop r θ f) := by
    have htri1 := X.N_add_le ((X.Eterm_tame hf).add (X.Bterm_tame hf)) (hf.const_mul r)
    have htri2 := X.N_add_le (X.Eterm_tame hf) (X.Bterm_tame hf)
    rw [X.N_const_mul, abs_of_nonneg hr] at htri1
    have hCeq : CLam * X.N (X.Aop r θ f) + M₁ * (X.a 0)⁻¹ * X.N (X.Aop r θ f) +
        r * (X.a 0)⁻¹ * X.N (X.Aop r θ f) + X.N (X.Aop r θ f) =
        C * X.N (X.Aop r θ f) := by dsimp only [C]; ring
    have hnn := X.N_nonneg (X.Aop r θ f)
    linarith
  calc |θ - θ'| * X.N (fun s y => (X.Eterm f s y + X.Bterm f s y) + r * f s y)
      ≤ |θ - θ'| * (C * X.N (X.Aop r θ f)) := mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
    _ = C * |θ - θ'| * X.N (X.Aop r θ f) := by ring

private def DenseAt (r θ : ℝ) : Prop :=
  ∀ w : Fn ι σ, TameS w → X.Centered w → ∀ δ > 0,
    ∃ f : Fn ι σ, TameS f ∧ X.Centered f ∧ X.N (fun s y => w s y - X.Aop r θ f s y) < δ

private lemma pow_three_fourths_le (n : ℕ) :
    (3 / 4 : ℝ) ^ n * (1 + (n : ℝ) / 3) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : (3 / 4 : ℝ) * (1 + ((n : ℝ) + 1) / 3) ≤ 1 + (n : ℝ) / 3 := by linarith
    have h2 : 0 ≤ (3 / 4 : ℝ) ^ n := by positivity
    calc (3 / 4 : ℝ) ^ (n + 1) * (1 + ((n : ℝ) + 1) / 3)
        = (3 / 4 : ℝ) ^ n * ((3 / 4 : ℝ) * (1 + ((n : ℝ) + 1) / 3)) := by ring
      _ ≤ (3 / 4 : ℝ) ^ n * (1 + (n : ℝ) / 3) := mul_le_mul_of_nonneg_left h1 h2
      _ ≤ 1 := ih

private lemma denseAt_step_once {r C θ θ' : ℝ}
    (hpert : ∀ {f : Fn ι σ}, TameS f → X.Centered f →
      X.N (fun s y => X.Aop r θ f s y - X.Aop r θ' f s y) ≤ C * |θ - θ'| * X.N (X.Aop r θ f))
    (hstep : C * |θ - θ'| ≤ 1 / 2)
    (hD : X.DenseAt r θ)
    {w : Fn ι σ} (hw : TameS w) (hw0 : X.Centered w) :
    ∃ f : Fn ι σ, TameS f ∧ X.Centered f ∧
      X.N (fun s y => w s y - X.Aop r θ' f s y) ≤ (3 / 4 : ℝ) * X.N w := by
  rcases (X.N_nonneg w).eq_or_lt with hNw0 | hNwpos
  · refine ⟨fun _ _ => 0, tameS_const (fun _ => 0), X.centered_zero, ?_⟩
    have heq : (fun s y => w s y - X.Aop r θ' (fun _ _ => 0) s y) = w := by
      ext s y; rw [X.Aop_zero]; ring
    rw [heq, ← hNw0]; norm_num
  · obtain ⟨f, hf, hf0, hclose⟩ := hD w hw hw0 (X.N w / 6) (by linarith)
    refine ⟨f, hf, hf0, ?_⟩
    have hNA : X.N (X.Aop r θ f) ≤ (7 / 6 : ℝ) * X.N w := by
      have htri : X.N (X.Aop r θ f) ≤ X.N w + X.N (fun s y => w s y - X.Aop r θ f s y) := by
        have heq : X.Aop r θ f = fun s y => w s y - (w s y - X.Aop r θ f s y) := by
          ext s y; ring
        have h := X.N_sub_le hw (hw.sub (X.Aop_tame r θ hf))
        rw [← heq] at h
        exact h
      linarith
    have htri2 : X.N (fun s y => w s y - X.Aop r θ' f s y) ≤
        X.N (fun s y => w s y - X.Aop r θ f s y) +
        X.N (fun s y => X.Aop r θ f s y - X.Aop r θ' f s y) := by
      have heq : (fun s y => w s y - X.Aop r θ' f s y) =
          (fun s y => (w s y - X.Aop r θ f s y) + (X.Aop r θ f s y - X.Aop r θ' f s y)) := by
        ext s y; ring
      rw [heq]
      exact X.N_add_le (hw.sub (X.Aop_tame r θ hf))
        ((X.Aop_tame r θ hf).sub (X.Aop_tame r θ' hf))
    have hp := hpert hf hf0
    have hmul : C * |θ - θ'| * X.N (X.Aop r θ f) ≤ (1 / 2 : ℝ) * ((7 / 6 : ℝ) * X.N w) := by
      calc C * |θ - θ'| * X.N (X.Aop r θ f)
          ≤ (1 / 2 : ℝ) * X.N (X.Aop r θ f) :=
            mul_le_mul_of_nonneg_right hstep (X.N_nonneg _)
        _ ≤ (1 / 2 : ℝ) * ((7 / 6 : ℝ) * X.N w) :=
            mul_le_mul_of_nonneg_left hNA (by norm_num)
    linarith

private lemma denseAt_step_iter {r C θ θ' : ℝ}
    (hpert : ∀ {f : Fn ι σ}, TameS f → X.Centered f →
      X.N (fun s y => X.Aop r θ f s y - X.Aop r θ' f s y) ≤ C * |θ - θ'| * X.N (X.Aop r θ f))
    (hstep : C * |θ - θ'| ≤ 1 / 2)
    (hD : X.DenseAt r θ) (n : ℕ) :
    ∀ {w : Fn ι σ}, TameS w → X.Centered w →
      ∃ f : Fn ι σ, TameS f ∧ X.Centered f ∧
        X.N (fun s y => w s y - X.Aop r θ' f s y) ≤ (3 / 4 : ℝ) ^ n * X.N w := by
  induction n with
  | zero =>
    intro w _ _
    refine ⟨fun _ _ => 0, tameS_const (fun _ => 0), X.centered_zero, ?_⟩
    have heq : (fun s y => w s y - X.Aop r θ' (fun _ _ => 0) s y) = w := by
      ext s y; rw [X.Aop_zero]; ring
    rw [heq]; simp
  | succ n ih =>
    intro w hw hw0
    obtain ⟨f₀, hf₀, hf₀0, h1⟩ := X.denseAt_step_once hpert hstep hD hw hw0
    let w₁ : Fn ι σ := fun s y => w s y - X.Aop r θ' f₀ s y
    have hw₁ : TameS w₁ := hw.sub (X.Aop_tame r θ' hf₀)
    have hw₁0 : X.Centered w₁ :=
      X.centered_sub hw (X.Aop_tame r θ' hf₀) hw0 (X.Aop_centered r θ' hf₀ hf₀0)
    obtain ⟨f₁, hf₁, hf₁0, h2⟩ := ih hw₁ hw₁0
    refine ⟨fun s y => f₀ s y + f₁ s y, hf₀.add hf₁, X.centered_add hf₀ hf₁ hf₀0 hf₁0, ?_⟩
    have heq : (fun s y => w s y - X.Aop r θ' (fun s y => f₀ s y + f₁ s y) s y) =
        (fun s y => w₁ s y - X.Aop r θ' f₁ s y) := by
      ext s y; rw [X.Aop_add r θ' hf₀ hf₁ s y]; dsimp only [w₁]; ring
    rw [heq]
    calc X.N (fun s y => w₁ s y - X.Aop r θ' f₁ s y)
        ≤ (3 / 4 : ℝ) ^ n * X.N w₁ := h2
      _ ≤ (3 / 4 : ℝ) ^ n * ((3 / 4 : ℝ) * X.N w) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (3 / 4 : ℝ) ^ (n + 1) * X.N w := by ring

private lemma denseAt_step {r C θ θ' : ℝ}
    (hpert : ∀ {f : Fn ι σ}, TameS f → X.Centered f →
      X.N (fun s y => X.Aop r θ f s y - X.Aop r θ' f s y) ≤ C * |θ - θ'| * X.N (X.Aop r θ f))
    (hstep : C * |θ - θ'| ≤ 1 / 2)
    (hD : X.DenseAt r θ) :
    X.DenseAt r θ' := by
  intro w hw hw0 δ hδ
  obtain ⟨n, hn⟩ := exists_nat_gt (3 * X.N w / δ)
  obtain ⟨f, hf, hf0, hbound⟩ := X.denseAt_step_iter hpert hstep hD n hw hw0
  refine ⟨f, hf, hf0, lt_of_le_of_lt hbound ?_⟩
  have h1 : X.N w < δ * (1 + (n : ℝ) / 3) := by
    have hmul : 3 * X.N w / δ * δ < (n : ℝ) * δ := mul_lt_mul_of_pos_right hn hδ
    have hsimp : 3 * X.N w / δ * δ = 3 * X.N w := by field_simp [hδ.ne']
    have hdist : δ * (1 + (n : ℝ) / 3) = δ + ((n : ℝ) * δ) / 3 := by ring
    linarith
  have hpow_pos : 0 < (3 / 4 : ℝ) ^ n := by positivity
  calc (3 / 4 : ℝ) ^ n * X.N w
      < (3 / 4 : ℝ) ^ n * (δ * (1 + (n : ℝ) / 3)) := mul_lt_mul_of_pos_left h1 hpow_pos
    _ = δ * ((3 / 4 : ℝ) ^ n * (1 + (n : ℝ) / 3)) := by ring
    _ ≤ δ * 1 := mul_le_mul_of_nonneg_left (pow_three_fourths_le n) hδ.le
    _ = δ := mul_one δ

private lemma denseAt_zero {r : ℝ}
    (hshift : ∀ w : Fn ι σ, TameS w → ∀ ε > 0, ∃ f : Fn ι σ, TameS f ∧
      X.E (fun s y => (w s y - (X.Dstar (fun α s => pd α (f s)) s y + r * f s y)) ^ 2) < ε) :
    X.DenseAt r 0 := by
  intro w hw hw0 δ hδ
  obtain ⟨f, hf, hclose⟩ := hshift w hw (δ ^ 2) (by positivity)
  let Z : σ → ℝ := fun s => ∫ y, Real.exp (X.J s y) ∂stdG ι
  let m : σ → ℝ := fun s => (∫ y, Real.exp (X.J s y) * f s y ∂stdG ι) / Z s
  let f' : Fn ι σ := fun s y => f s y - m s
  have hf' : TameS f' := hf.sub (tameS_const m)
  have hf'0 : X.Centered f' := by
    intro s
    have hZs : Z s ≠ 0 := (X.Z_pos s).ne'
    have heq : (fun y => Real.exp (X.J s y) * (f s y - m s)) =
        (fun y => Real.exp (X.J s y) * f s y - m s * Real.exp (X.J s y)) := by
      ext y; ring
    rw [heq,
        integral_sub (X.integrable_E hf s) ((X.mild_J s).exp_tame.integrable.const_mul (m s)),
        integral_const_mul]
    change (∫ y, Real.exp (X.J s y) * f s y ∂stdG ι) - m s * Z s = 0
    dsimp only [m]
    field_simp [hZs]; ring
  have hpd : ∀ (α : ι) (s : σ) (y : ι → ℝ), pd α (f' s) y = pd α (f s) y := by
    intro α s y
    have hsub := pd_sub_tame (hf s) (reg_const (W := Finset.univ) (m s)) α y
    rw [pd_const] at hsub
    linarith
  have hLam : ∀ s y, X.Lam f' s y = X.Lam f s y := by
    intro s y
    have hfun : (fun α s => pd α (f' s)) = (fun α s => pd α (f s)) := by
      ext α s' y'; exact hpd α s' y'
    unfold Lam; rw [hfun]
  have hAop : ∀ s y, X.Aop r 0 f' s y = X.Lam f s y + r * f s y - r * m s := by
    intro s y
    unfold Aop
    rw [hLam s y]
    dsimp only [f']
    ring
  let u : Fn ι σ := fun s y => w s y - X.Aop r 0 f' s y
  have hu : TameS u := hw.sub (X.Aop_tame r 0 hf')
  have hu0 : X.Centered u :=
    X.centered_sub hw (X.Aop_tame r 0 hf') hw0 (X.Aop_centered r 0 hf' hf'0)
  have hle : X.E (fun s y => u s y ^ 2) ≤
      X.E (fun s y => (w s y - (X.Dstar (fun α s => pd α (f s)) s y + r * f s y)) ^ 2) := by
    unfold E
    refine Finset.sum_le_sum fun s _ => ?_
    dsimp only
    have heq : (fun y => Real.exp (X.J s y) *
          (w s y - (X.Dstar (fun α s => pd α (f s)) s y + r * f s y)) ^ 2) =
        (fun y => (Real.exp (X.J s y) * u s y ^ 2 -
            (2 * (r * m s)) * (Real.exp (X.J s y) * u s y)) +
          ((r * m s) ^ 2) * Real.exp (X.J s y)) := by
      ext y
      have hdiff : w s y - (X.Dstar (fun α s => pd α (f s)) s y + r * f s y) =
          u s y - r * m s := by
        dsimp only [u]; rw [hAop s y]; unfold Lam; ring
      rw [hdiff]; ring
    have h1_int : Integrable (fun y => Real.exp (X.J s y) * u s y ^ 2) (stdG ι) :=
      X.integrable_E hu.sq s
    have h2_int : Integrable (fun y => (2 * (r * m s)) * (Real.exp (X.J s y) * u s y)) (stdG ι) :=
      (X.integrable_E hu s).const_mul (2 * (r * m s))
    have h3_int : Integrable (fun y => ((r * m s) ^ 2) * Real.exp (X.J s y)) (stdG ι) :=
      (X.mild_J s).exp_tame.integrable.const_mul ((r * m s) ^ 2)
    have h12_int : Integrable (fun y =>
        Real.exp (X.J s y) * u s y ^ 2 -
          (2 * (r * m s)) * (Real.exp (X.J s y) * u s y)) (stdG ι) :=
      h1_int.sub h2_int
    rw [heq, integral_add h12_int h3_int, integral_sub h1_int h2_int,
        integral_const_mul, integral_const_mul, hu0 s]
    have hterm : 0 ≤ (r * m s) ^ 2 * ∫ y, Real.exp (X.J s y) ∂stdG ι :=
      mul_nonneg (sq_nonneg _) (X.Z_pos s).le
    linarith
  refine ⟨f', hf', hf'0, ?_⟩
  have hlt : X.N (fun s y => w s y - X.Aop r 0 f' s y) ^ 2 < δ ^ 2 := by
    rw [X.N_sq]
    exact lt_of_le_of_lt hle hclose
  have hnn : 0 ≤ X.N (fun s y => w s y - X.Aop r 0 f' s y) := X.N_nonneg _
  nlinarith

theorem dense_images {w : Fn ι σ} (hw : TameS w)
    (h0 : ∀ s, ∫ y, Real.exp (X.J s y) * w s y ∂stdG ι = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : Fn ι σ, TameS f ∧ X.E (fun s y => (w s y - X.Dstar (X.lift f) s y) ^ 2) < ε := by
  obtain ⟨r₀, hr₀⟩ := X.dense_shifted
  let r : ℝ := max r₀ 0
  have hr_ge : r ≥ r₀ := le_max_left _ _
  have hr_nonneg : 0 ≤ r := le_max_right _ _
  have hD0 : X.DenseAt r 0 := X.denseAt_zero (hr₀ r hr_ge)
  obtain ⟨C, hCpos, hpert⟩ := X.exists_perturb_const hr_nonneg
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * C)
  have hKpos : (0 : ℝ) < K := lt_trans (by linarith) hK
  have hstep : C * (1 / (K : ℝ)) ≤ 1 / 2 := by
    have h1 : C * (1 / (K : ℝ)) ≤ (K : ℝ) / 2 * (1 / (K : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : (K : ℝ) / 2 * (1 / (K : ℝ)) = 1 / 2 := by field_simp [hKpos.ne']
    linarith
  have hDk : ∀ k : ℕ, k ≤ K → X.DenseAt r ((k : ℝ) / (K : ℝ)) := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa using hD0
    | succ k ih =>
      intro hk
      have hk' : k ≤ K := Nat.le_of_succ_le hk
      have hθ0 : 0 ≤ (k : ℝ) / (K : ℝ) := div_nonneg (Nat.cast_nonneg k) hKpos.le
      have hθ1 : (k : ℝ) / (K : ℝ) ≤ 1 := by
        have hk_real : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk'
        have h1 : (k : ℝ) * (K : ℝ)⁻¹ ≤ (K : ℝ) * (K : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hk_real (inv_nonneg.mpr hKpos.le)
        have h2 : (K : ℝ) * (K : ℝ)⁻¹ = 1 := by field_simp [hKpos.ne']
        rw [div_eq_mul_inv]; linarith
      have habs : |(k : ℝ) / (K : ℝ) - ((k + 1 : ℕ) : ℝ) / (K : ℝ)| = 1 / (K : ℝ) := by
        push_cast
        have hdiff : (k : ℝ) / (K : ℝ) - ((k : ℝ) + 1) / (K : ℝ) = -(1 / (K : ℝ)) := by
          rw [← sub_div]; ring
        rw [hdiff, abs_neg, abs_of_pos (one_div_pos.mpr hKpos)]
      refine X.denseAt_step (hpert (θ' := ((k + 1 : ℕ) : ℝ) / (K : ℝ)) hθ0 hθ1) ?_ (ih hk')
      rw [habs]
      exact hstep
  have hD1 : X.DenseAt r 1 := by
    have h := hDk K le_rfl
    have h1 : (K : ℝ) / (K : ℝ) = 1 := by field_simp [hKpos.ne']
    rwa [h1] at h
  obtain ⟨f, hf, _, hclose⟩ := hD1 w hw h0 (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
  refine ⟨f, hf, ?_⟩
  have heq : (fun s y => (w s y - X.Dstar (X.lift f) s y) ^ 2) =
      (fun s y => (w s y - X.Aop r 1 f s y) ^ 2) := by
    ext s y; rw [X.Aop_one r hf s y]
  rw [heq, ← X.N_sq]
  have hnn : 0 ≤ X.N (fun s y => w s y - X.Aop r 1 f s y) := X.N_nonneg _
  have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
  nlinarith

end SpinGlass.Chain
