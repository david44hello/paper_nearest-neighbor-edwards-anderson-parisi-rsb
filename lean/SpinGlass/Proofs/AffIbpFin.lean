-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.AffDefs
public import SpinGlass.Proofs.RegLog
public import SpinGlass.Proofs.RegIbp

/-! Gaussian integration by parts for the replicas of a finite system. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass.Aff
variable {S ι : Type} [Fintype S] [DecidableEq S] [Nonempty S] [Fintype ι] [DecidableEq ι]

/-- The covariance `∑ A_si A_ti` of the field `∑ A_si x_i`. -/
def rowCov (A : S → ι → ℝ) (s t : S) : ℝ := ∑ i, A s i * A t i
def rowField (A : S → ι → ℝ) (x : ι → ℝ) (s : S) : ℝ := ∑ i, A s i * x i
/-- The Gibbs weight. -/
def weight (w : S → ℝ) (A : S → ι → ℝ) (y : ℝ) (x : ι → ℝ) (s : S) : ℝ :=
  w s * Real.exp (wick (rowCov A) y (rowField A x) s) /
    ∑ t, w t * Real.exp (wick (rowCov A) y (rowField A x) t)

private def unnorm (w : S → ℝ) (A : S → ι → ℝ) (y : ℝ) (x : ι → ℝ) (s : S) : ℝ :=
  w s * Real.exp (wick (rowCov A) y (rowField A x) s)

private def partZ (w : S → ℝ) (A : S → ι → ℝ) (y : ℝ) (x : ι → ℝ) : ℝ :=
  ∑ t, unnorm w A y x t

private lemma unnorm_nonneg {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (A : S → ι → ℝ) (y : ℝ)
    (x : ι → ℝ) (s : S) : 0 ≤ unnorm w A y x s :=
  mul_nonneg (hw s) (Real.exp_pos _).le

private lemma partZ_pos {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (hw' : 0 < ∑ s, w s)
    (A : S → ι → ℝ) (y : ℝ) (x : ι → ℝ) : 0 < partZ w A y x := by
  have ⟨s₀, hs₀⟩ : ∃ s, 0 < w s := by
    by_contra h
    push_neg at h
    have hz : ∑ s, w s = 0 := Finset.sum_eq_zero fun s _ => le_antisymm (h s) (hw s)
    linarith
  have hterm : 0 < unnorm w A y x s₀ := mul_pos hs₀ (Real.exp_pos _)
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum (fun t _ => unnorm_nonneg hw A y x t) (Finset.mem_univ s₀))

private lemma weight_nonneg {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (hw' : 0 < ∑ s, w s)
    (A : S → ι → ℝ) (y : ℝ) (x : ι → ℝ) (s : S) : 0 ≤ weight w A y x s :=
  div_nonneg (unnorm_nonneg hw A y x s) (partZ_pos hw hw' A y x).le

private lemma weight_le_one {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (hw' : 0 < ∑ s, w s)
    (A : S → ι → ℝ) (y : ℝ) (x : ι → ℝ) (s : S) : weight w A y x s ≤ 1 := by
  change unnorm w A y x s / partZ w A y x ≤ 1
  rw [div_le_one (partZ_pos hw hw' A y x)]
  exact Finset.single_le_sum (fun t _ => unnorm_nonneg hw A y x t) (Finset.mem_univ s)

private lemma weight_sum {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (hw' : 0 < ∑ s, w s)
    (A : S → ι → ℝ) (y : ℝ) (x : ι → ℝ) : ∑ s, weight w A y x s = 1 := by
  change ∑ s, unnorm w A y x s / partZ w A y x = 1
  rw [← Finset.sum_div]
  exact div_self (partZ_pos hw hw' A y x).ne'

private lemma pd_const (c : ℝ) (i : ι) (x : ι → ℝ) :
    pd i (fun _ : ι → ℝ => c) x = 0 := by
  simp [pd, (hasFDerivAt_const c x).fderiv]

private lemma pd_const_mul {g : (ι → ℝ) → ℝ} (hg : ContDiff ℝ 1 g) (c : ℝ) (i : ι) (x : ι → ℝ) :
    pd i (fun x => c * g x) x = c * pd i g x := by
  rw [pd_mul contDiff_const hg, pd_const]
  ring

private lemma pd_sub {g₁ g₂ : (ι → ℝ) → ℝ} (h₁ : ContDiff ℝ 1 g₁) (h₂ : ContDiff ℝ 1 g₂)
    (i : ι) (x : ι → ℝ) :
    pd i (fun x => g₁ x - g₂ x) x = pd i g₁ x - pd i g₂ x := by
  have h : (fun x => g₁ x - g₂ x) = fun x => g₁ x + (-1 : ℝ) * g₂ x := by
    ext x; ring
  rw [h, pd_add h₁ (contDiff_const.mul h₂), pd_const_mul h₂]
  ring

private lemma pd_div {g₁ g₂ : (ι → ℝ) → ℝ} (h₁ : ContDiff ℝ 1 g₁) (h₂ : ContDiff ℝ 1 g₂)
    (hne : ∀ x, g₂ x ≠ 0) (i : ι) (x : ι → ℝ) :
    pd i (fun x => g₁ x / g₂ x) x =
      pd i g₁ x / g₂ x - (g₁ x / g₂ x) * (pd i g₂ x / g₂ x) := by
  have hq : ContDiff ℝ 1 (fun x => g₁ x / g₂ x) := h₁.div h₂ hne
  have hmul : (fun x => (g₁ x / g₂ x) * g₂ x) = g₁ := by
    ext z; exact div_mul_cancel₀ (g₁ z) (hne z)
  have hpd := pd_mul hq h₂ i x
  rw [hmul] at hpd
  apply mul_right_cancel₀ (hne x)
  calc
    pd i (fun x => g₁ x / g₂ x) x * g₂ x
        = pd i g₁ x - (g₁ x / g₂ x) * pd i g₂ x := by linarith
    _ = (pd i g₁ x / g₂ x - (g₁ x / g₂ x) * (pd i g₂ x / g₂ x)) * g₂ x := by
        rw [sub_mul, div_mul_cancel₀ _ (hne x), mul_assoc, div_mul_cancel₀ _ (hne x)]

private lemma contDiff_coord (j : ι) : ContDiff ℝ 1 (fun x : ι → ℝ => x j) :=
  (mild_coord (W := (∅ : Finset ι)) j).1

private lemma contDiff_finset_sum {τ : Type} (s : Finset τ) {g : τ → (ι → ℝ) → ℝ}
    (hg : ∀ t ∈ s, ContDiff ℝ 1 (g t)) :
    ContDiff ℝ 1 (fun x => ∑ t ∈ s, g t x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact contDiff_const
  | @insert a s ha ih =>
    have hfun : (fun x => ∑ t ∈ insert a s, g t x) = fun x => g a x + ∑ t ∈ s, g t x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun t ht => hg t (Finset.mem_insert_of_mem ht))

private lemma pd_finset_sum {τ : Type} (s : Finset τ) {g : τ → (ι → ℝ) → ℝ}
    (hg : ∀ t ∈ s, ContDiff ℝ 1 (g t)) (i : ι) (x : ι → ℝ) :
    pd i (fun x => ∑ t ∈ s, g t x) x = ∑ t ∈ s, pd i (g t) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, pd_const]
  | @insert a s ha ih =>
    have hfun : (fun x => ∑ t ∈ insert a s, g t x) = fun x => g a x + ∑ t ∈ s, g t x := by
      ext x; exact Finset.sum_insert ha
    have hgs : ∀ t ∈ s, ContDiff ℝ 1 (g t) := fun t ht => hg t (Finset.mem_insert_of_mem ht)
    rw [hfun, pd_add (hg a (Finset.mem_insert_self a s)) (contDiff_finset_sum s hgs),
      ih hgs, Finset.sum_insert ha]

private lemma contDiff_finset_prod {τ : Type} (s : Finset τ) {g : τ → (ι → ℝ) → ℝ}
    (hg : ∀ b ∈ s, ContDiff ℝ 1 (g b)) :
    ContDiff ℝ 1 (fun x => ∏ b ∈ s, g b x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact contDiff_const
  | @insert a s ha ih =>
    have hfun : (fun x => ∏ b ∈ insert a s, g b x) = fun x => g a x * ∏ b ∈ s, g b x := by
      ext x; exact Finset.prod_insert ha
    rw [hfun]
    exact (hg a (Finset.mem_insert_self a s)).mul
      (ih fun b hb => hg b (Finset.mem_insert_of_mem hb))

private lemma pd_finset_prod_of_mul {τ : Type} (s : Finset τ) (i : ι) {g h : τ → (ι → ℝ) → ℝ}
    (hg : ∀ b ∈ s, ContDiff ℝ 1 (g b))
    (hpd : ∀ b ∈ s, ∀ x, pd i (g b) x = g b x * h b x) (x : ι → ℝ) :
    pd i (fun x => ∏ b ∈ s, g b x) x =
      (∏ b ∈ s, g b x) * ∑ b ∈ s, h b x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty, mul_zero, pd_const]
  | @insert a s ha ih =>
    have hfun : (fun x => ∏ b ∈ insert a s, g b x) = fun x => g a x * ∏ b ∈ s, g b x := by
      ext x; exact Finset.prod_insert ha
    have hgs : ∀ b ∈ s, ContDiff ℝ 1 (g b) := fun b hb => hg b (Finset.mem_insert_of_mem hb)
    have hpds : ∀ b ∈ s, ∀ x, pd i (g b) x = g b x * h b x :=
      fun b hb => hpd b (Finset.mem_insert_of_mem hb)
    rw [hfun, pd_mul (hg a (Finset.mem_insert_self a s)) (contDiff_finset_prod s hgs),
      hpd a (Finset.mem_insert_self a s) x, ih hgs hpds, Finset.prod_insert ha,
      Finset.sum_insert ha]
    ring

private lemma mild_rowField (A : S → ι → ℝ) (s : S) :
    Mild (∅ : Finset ι) (fun x => rowField A x s) := by
  unfold rowField
  exact Mild.sum Finset.univ fun j _ => (mild_coord j).const_mul (A s j)

private lemma pd_rowField (A : S → ι → ℝ) (s : S) (i : ι) (x : ι → ℝ) :
    pd i (fun x => rowField A x s) x = A s i := by
  unfold rowField
  rw [pd_finset_sum Finset.univ (g := fun j x => A s j * x j)
    fun j _ => contDiff_const.mul (contDiff_coord j)]
  have hterm : ∀ j : ι, pd i (fun x => A s j * x j) x = if i = j then A s j else 0 := by
    intro j
    rw [pd_const_mul (contDiff_coord j), pd_coord]
    split_ifs <;> ring
  simp [hterm]

private lemma contDiff_wick (A : S → ι → ℝ) (y : ℝ) (s : S) :
    ContDiff ℝ 1 (fun x => wick (rowCov A) y (rowField A x) s) := by
  unfold wick
  exact (contDiff_const.mul (mild_rowField A s).1).sub contDiff_const

private lemma pd_wick (A : S → ι → ℝ) (y : ℝ) (s : S) (i : ι) (x : ι → ℝ) :
    pd i (fun x => wick (rowCov A) y (rowField A x) s) x = y * A s i := by
  unfold wick
  rw [pd_sub (contDiff_const.mul (mild_rowField A s).1) contDiff_const,
    pd_const_mul (mild_rowField A s).1, pd_rowField, pd_const, sub_zero]

private lemma contDiff_unnorm (w : S → ℝ) (A : S → ι → ℝ) (y : ℝ) (s : S) :
    ContDiff ℝ 1 (fun x => unnorm w A y x s) := by
  unfold unnorm
  have hexp : ContDiff ℝ 1 (fun x => Real.exp (wick (rowCov A) y (rowField A x) s)) :=
    Real.contDiff_exp.comp (contDiff_wick A y s)
  exact contDiff_const.mul hexp

private lemma pd_unnorm (w : S → ℝ) (A : S → ι → ℝ) (y : ℝ) (s : S) (i : ι) (x : ι → ℝ) :
    pd i (fun x => unnorm w A y x s) x = y * A s i * unnorm w A y x s := by
  unfold unnorm
  have hexp : ContDiff ℝ 1 (fun x => Real.exp (wick (rowCov A) y (rowField A x) s)) :=
    Real.contDiff_exp.comp (contDiff_wick A y s)
  rw [pd_const_mul hexp, pd_exp (contDiff_wick A y s), pd_wick]
  ring

private lemma contDiff_partZ (w : S → ℝ) (A : S → ι → ℝ) (y : ℝ) :
    ContDiff ℝ 1 (fun x => partZ w A y x) := by
  unfold partZ
  exact contDiff_finset_sum Finset.univ (g := fun t x => unnorm w A y x t)
    fun t _ => contDiff_unnorm w A y t

private lemma pd_partZ (w : S → ℝ) (A : S → ι → ℝ) (y : ℝ) (i : ι) (x : ι → ℝ) :
    pd i (fun x => partZ w A y x) x = ∑ t, y * A t i * unnorm w A y x t := by
  unfold partZ
  rw [pd_finset_sum Finset.univ (g := fun t x => unnorm w A y x t)
    fun t _ => contDiff_unnorm w A y t]
  exact Finset.sum_congr rfl fun t _ => pd_unnorm w A y t i x

private lemma contDiff_weight {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (hw' : 0 < ∑ s, w s)
    (A : S → ι → ℝ) (y : ℝ) (s : S) :
    ContDiff ℝ 1 (fun x => weight w A y x s) :=
  (contDiff_unnorm w A y s).div (contDiff_partZ w A y) fun x => (partZ_pos hw hw' A y x).ne'

private lemma pd_weight {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (hw' : 0 < ∑ s, w s)
    (A : S → ι → ℝ) (y : ℝ) (s : S) (i : ι) (x : ι → ℝ) :
    pd i (fun x => weight w A y x s) x =
      weight w A y x s * (y * (A s i - ∑ t, weight w A y x t * A t i)) := by
  change pd i (fun x => unnorm w A y x s / partZ w A y x) x = _
  rw [pd_div (contDiff_unnorm w A y s) (contDiff_partZ w A y)
    (fun z => (partZ_pos hw hw' A y z).ne'), pd_unnorm, pd_partZ]
  have hsum : (∑ t, y * A t i * unnorm w A y x t) / partZ w A y x =
      y * ∑ t, weight w A y x t * A t i := by
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    change y * A t i * unnorm w A y x t / partZ w A y x =
      y * ((unnorm w A y x t / partZ w A y x) * A t i)
    ring
  rw [hsum]
  change y * A s i * unnorm w A y x s / partZ w A y x -
      unnorm w A y x s / partZ w A y x * (y * ∑ t, weight w A y x t * A t i) =
    unnorm w A y x s / partZ w A y x * (y * (A s i - ∑ t, weight w A y x t * A t i))
  ring

private lemma grow_empty_of_bound {g : (ι → ℝ) → ℝ} (C : ℝ) (h : ∀ x, |g x| ≤ C) :
    Grow (∅ : Finset ι) g :=
  ⟨C, fun x => by simpa using h x⟩

private lemma grow_empty_const (c : ℝ) : Grow (∅ : Finset ι) (fun _ : ι → ℝ => c) :=
  grow_empty_of_bound |c| fun _ => le_rfl

private lemma grow_empty_add {g₁ g₂ : (ι → ℝ) → ℝ}
    (h₁ : Grow (∅ : Finset ι) g₁) (h₂ : Grow (∅ : Finset ι) g₂) :
    Grow (∅ : Finset ι) (fun x => g₁ x + g₂ x) := by
  rcases h₁ with ⟨C₁, hC₁⟩
  rcases h₂ with ⟨C₂, hC₂⟩
  simp only [Finset.sum_empty, mul_zero, Real.exp_zero, mul_one] at hC₁ hC₂
  exact grow_empty_of_bound (C₁ + C₂) fun x =>
    abs_le.mpr ⟨by linarith [(abs_le.mp (hC₁ x)).1, (abs_le.mp (hC₂ x)).1],
      by linarith [(abs_le.mp (hC₁ x)).2, (abs_le.mp (hC₂ x)).2]⟩

private lemma grow_empty_sub {g₁ g₂ : (ι → ℝ) → ℝ}
    (h₁ : Grow (∅ : Finset ι) g₁) (h₂ : Grow (∅ : Finset ι) g₂) :
    Grow (∅ : Finset ι) (fun x => g₁ x - g₂ x) := by
  rcases h₁ with ⟨C₁, hC₁⟩
  rcases h₂ with ⟨C₂, hC₂⟩
  simp only [Finset.sum_empty, mul_zero, Real.exp_zero, mul_one] at hC₁ hC₂
  exact grow_empty_of_bound (C₁ + C₂) fun x =>
    abs_le.mpr ⟨by linarith [(abs_le.mp (hC₁ x)).1, (abs_le.mp (hC₂ x)).2],
      by linarith [(abs_le.mp (hC₁ x)).2, (abs_le.mp (hC₂ x)).1]⟩

private lemma grow_empty_mul {g₁ g₂ : (ι → ℝ) → ℝ}
    (h₁ : Grow (∅ : Finset ι) g₁) (h₂ : Grow (∅ : Finset ι) g₂) :
    Grow (∅ : Finset ι) (fun x => g₁ x * g₂ x) := by
  rcases h₁ with ⟨C₁, hC₁⟩
  rcases h₂ with ⟨C₂, hC₂⟩
  simp only [Finset.sum_empty, mul_zero, Real.exp_zero, mul_one] at hC₁ hC₂
  have hC₁0 : 0 ≤ C₁ := (abs_nonneg (g₁ 0)).trans (hC₁ 0)
  exact grow_empty_of_bound (C₁ * C₂) fun x => by
    rw [abs_mul]
    exact mul_le_mul (hC₁ x) (hC₂ x) (abs_nonneg _) hC₁0

private lemma regN_empty_of_succ : ∀ {n : ℕ} {g : (ι → ℝ) → ℝ},
    RegN (∅ : Finset ι) (n + 1) g → RegN (∅ : Finset ι) n g
  | 0, _, ⟨hcd, hg, _⟩ => ⟨hcd.continuous, hg⟩
  | _ + 1, _, ⟨hcd, hg, hpd⟩ => ⟨hcd, hg, fun α => regN_empty_of_succ (hpd α)⟩

private lemma regN_empty_const : ∀ (n : ℕ) (c : ℝ),
    RegN (∅ : Finset ι) n (fun _ : ι → ℝ => c)
  | 0, c => ⟨continuous_const, grow_empty_const c⟩
  | n + 1, c => ⟨contDiff_const, grow_empty_const c, fun α => by
      have hpd : pd α (fun _ : ι → ℝ => c) = fun _ => 0 := funext (pd_const c α)
      rw [hpd]
      exact regN_empty_const n 0⟩

private lemma regN_empty_add : ∀ {n : ℕ} {g₁ g₂ : (ι → ℝ) → ℝ},
    RegN (∅ : Finset ι) n g₁ → RegN (∅ : Finset ι) n g₂ →
    RegN (∅ : Finset ι) n (fun x => g₁ x + g₂ x)
  | 0, _, _, ⟨hc₁, hg₁⟩, ⟨hc₂, hg₂⟩ => ⟨hc₁.add hc₂, grow_empty_add hg₁ hg₂⟩
  | _ + 1, g₁, g₂, ⟨hcd₁, hg₁, hpd₁⟩, ⟨hcd₂, hg₂, hpd₂⟩ =>
      ⟨hcd₁.add hcd₂, grow_empty_add hg₁ hg₂, fun α => by
        have hpd : pd α (fun x => g₁ x + g₂ x) = fun x => pd α g₁ x + pd α g₂ x :=
          funext (pd_add hcd₁ hcd₂ α)
        rw [hpd]
        exact regN_empty_add (hpd₁ α) (hpd₂ α)⟩

private lemma regN_empty_sub : ∀ {n : ℕ} {g₁ g₂ : (ι → ℝ) → ℝ},
    RegN (∅ : Finset ι) n g₁ → RegN (∅ : Finset ι) n g₂ →
    RegN (∅ : Finset ι) n (fun x => g₁ x - g₂ x)
  | 0, _, _, ⟨hc₁, hg₁⟩, ⟨hc₂, hg₂⟩ => ⟨hc₁.sub hc₂, grow_empty_sub hg₁ hg₂⟩
  | _ + 1, g₁, g₂, ⟨hcd₁, hg₁, hpd₁⟩, ⟨hcd₂, hg₂, hpd₂⟩ =>
      ⟨hcd₁.sub hcd₂, grow_empty_sub hg₁ hg₂, fun α => by
        have hpd : pd α (fun x => g₁ x - g₂ x) = fun x => pd α g₁ x - pd α g₂ x :=
          funext (pd_sub hcd₁ hcd₂ α)
        rw [hpd]
        exact regN_empty_sub (hpd₁ α) (hpd₂ α)⟩

private lemma regN_empty_mul : ∀ {n : ℕ} {g₁ g₂ : (ι → ℝ) → ℝ},
    RegN (∅ : Finset ι) n g₁ → RegN (∅ : Finset ι) n g₂ →
    RegN (∅ : Finset ι) n (fun x => g₁ x * g₂ x)
  | 0, _, _, ⟨hc₁, hg₁⟩, ⟨hc₂, hg₂⟩ => ⟨hc₁.mul hc₂, grow_empty_mul hg₁ hg₂⟩
  | _ + 1, g₁, g₂, ⟨hcd₁, hg₁, hpd₁⟩, ⟨hcd₂, hg₂, hpd₂⟩ =>
      ⟨hcd₁.mul hcd₂, grow_empty_mul hg₁ hg₂, fun α => by
        have hpd : pd α (fun x => g₁ x * g₂ x) =
            fun x => pd α g₁ x * g₂ x + g₁ x * pd α g₂ x :=
          funext (pd_mul hcd₁ hcd₂ α)
        rw [hpd]
        exact regN_empty_add
          (regN_empty_mul (hpd₁ α) (regN_empty_of_succ ⟨hcd₂, hg₂, hpd₂⟩))
          (regN_empty_mul (regN_empty_of_succ ⟨hcd₁, hg₁, hpd₁⟩) (hpd₂ α))⟩

private lemma regN_empty_sum {τ : Type} (s : Finset τ) {n : ℕ} {g : τ → (ι → ℝ) → ℝ}
    (hg : ∀ t ∈ s, RegN (∅ : Finset ι) n (g t)) :
    RegN (∅ : Finset ι) n (fun x => ∑ t ∈ s, g t x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact regN_empty_const n 0
  | @insert a s ha ih =>
    have hfun : (fun x => ∑ t ∈ insert a s, g t x) = fun x => g a x + ∑ t ∈ s, g t x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact regN_empty_add (hg a (Finset.mem_insert_self a s))
      (ih fun t ht => hg t (Finset.mem_insert_of_mem ht))

private lemma grow_empty_weight {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (hw' : 0 < ∑ s, w s)
    (A : S → ι → ℝ) (y : ℝ) (s : S) :
    Grow (∅ : Finset ι) (fun x => weight w A y x s) :=
  grow_empty_of_bound 1 fun x => by
    rw [abs_of_nonneg (weight_nonneg hw hw' A y x s)]
    exact weight_le_one hw hw' A y x s

private lemma regN_empty_weight {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (hw' : 0 < ∑ s, w s)
    (A : S → ι → ℝ) (y : ℝ) :
    ∀ (n : ℕ) (s : S), RegN (∅ : Finset ι) n (fun x => weight w A y x s)
  | 0, s => ⟨(contDiff_weight hw hw' A y s).continuous, grow_empty_weight hw hw' A y s⟩
  | n + 1, s =>
      ⟨contDiff_weight hw hw' A y s, grow_empty_weight hw hw' A y s, fun i => by
        have hpd : pd i (fun x => weight w A y x s) =
            fun x => weight w A y x s * (y * (A s i - ∑ t, weight w A y x t * A t i)) :=
          funext (pd_weight hw hw' A y s i)
        rw [hpd]
        exact regN_empty_mul (regN_empty_weight hw hw' A y n s)
          (regN_empty_mul (regN_empty_const n y)
            (regN_empty_sub (regN_empty_const n (A s i))
              (regN_empty_sum Finset.univ (g := fun t x => weight w A y x t * A t i)
                fun t _ => regN_empty_mul (regN_empty_weight hw hw' A y n t)
                  (regN_empty_const n (A t i)))))⟩

private lemma tame_weight {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (hw' : 0 < ∑ s, w s)
    (A : S → ι → ℝ) (y : ℝ) (s : S) :
    Tame (fun x => weight w A y x s) :=
  Reg.mono (Finset.empty_subset Finset.univ) fun n => regN_empty_weight hw hw' A y n s

private lemma tame_finset_prod {τ : Type} (s : Finset τ) {g : τ → (ι → ℝ) → ℝ}
    (hg : ∀ b ∈ s, Tame (g b)) :
    Tame (fun x => ∏ b ∈ s, g b x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact reg_const 1
  | @insert a s ha ih =>
    have hfun : (fun x => ∏ b ∈ insert a s, g b x) = fun x => g a x * ∏ b ∈ s, g b x := by
      ext x; exact Finset.prod_insert ha
    rw [hfun]
    exact (hg a (Finset.mem_insert_self a s)).mul
      (ih fun b hb => hg b (Finset.mem_insert_of_mem hb))

private lemma tame_prod_weight {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (hw' : 0 < ∑ s, w s)
    (A : S → ι → ℝ) (y : ℝ) {m : ℕ} (s : Fin m → S) :
    Tame (fun x => ∏ b : Fin m, weight w A y x (s b)) :=
  tame_finset_prod Finset.univ fun b _ => tame_weight hw hw' A y (s b)

private lemma pd_prod_weight {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (hw' : 0 < ∑ s, w s)
    (A : S → ι → ℝ) (y : ℝ) (l : ℕ) (s : Fin (l + 1) → S) (i : ι) (x : ι → ℝ) :
    pd i (fun x => ∏ b : Fin (l + 1), weight w A y x (s b)) x =
      (∏ b : Fin (l + 1), weight w A y x (s b)) *
        (y * ((∑ b : Fin (l + 1), A (s b) i) -
          ((l : ℝ) + 1) * ∑ t, weight w A y x t * A t i)) := by
  rw [pd_finset_prod_of_mul Finset.univ i
    (g := fun b x => weight w A y x (s b))
    (h := fun b x => y * (A (s b) i - ∑ t, weight w A y x t * A t i))
    (fun b _ => contDiff_weight hw hw' A y (s b))
    (fun b _ z => pd_weight hw hw' A y (s b) i z) x]
  congr 1
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rfl

private lemma sum_A_pd_prod_weight {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (hw' : 0 < ∑ s, w s)
    (A : S → ι → ℝ) (y : ℝ) (l : ℕ) (s : Fin (l + 1) → S) (x : ι → ℝ) :
    ∑ i : ι, A (s 0) i * pd i (fun x => ∏ b : Fin (l + 1), weight w A y x (s b)) x =
      y * rowCov A (s 0) (s 0) * (∏ b : Fin (l + 1), weight w A y x (s b)) +
      y * ((∑ b : Fin l, rowCov A (s 0) (s b.succ) -
        ((l : ℝ) + 1) * ∑ t, weight w A y x t * rowCov A (s 0) t) *
        (∏ b : Fin (l + 1), weight w A y x (s b))) := by
  set P : ℝ := ∏ b : Fin (l + 1), weight w A y x (s b)
  have h1 : ∑ i : ι, A (s 0) i * (∑ b : Fin (l + 1), A (s b) i) =
      rowCov A (s 0) (s 0) + ∑ b : Fin l, rowCov A (s 0) (s b.succ) := by
    calc
      ∑ i : ι, A (s 0) i * ∑ b : Fin (l + 1), A (s b) i
          = ∑ i : ι, ∑ b : Fin (l + 1), A (s 0) i * A (s b) i := by
            refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      _ = ∑ b : Fin (l + 1), ∑ i : ι, A (s 0) i * A (s b) i := Finset.sum_comm
      _ = ∑ b : Fin (l + 1), rowCov A (s 0) (s b) := rfl
      _ = rowCov A (s 0) (s 0) + ∑ b : Fin l, rowCov A (s 0) (s b.succ) :=
            Fin.sum_univ_succ (fun b => rowCov A (s 0) (s b))
  have h2 : ∑ i : ι, A (s 0) i * (∑ t : S, weight w A y x t * A t i) =
      ∑ t : S, weight w A y x t * rowCov A (s 0) t := by
    calc
      ∑ i : ι, A (s 0) i * ∑ t : S, weight w A y x t * A t i
          = ∑ i : ι, ∑ t : S, weight w A y x t * (A (s 0) i * A t i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun t _ => by ring
      _ = ∑ t : S, ∑ i : ι, weight w A y x t * (A (s 0) i * A t i) := Finset.sum_comm
      _ = ∑ t : S, weight w A y x t * ∑ i : ι, A (s 0) i * A t i := by
            refine Finset.sum_congr rfl fun t _ => by rw [Finset.mul_sum]
      _ = ∑ t : S, weight w A y x t * rowCov A (s 0) t := rfl
  have h0 : ∑ i : ι, A (s 0) i * pd i (fun x => ∏ b : Fin (l + 1), weight w A y x (s b)) x =
      y * P * (∑ i : ι, A (s 0) i * (∑ b : Fin (l + 1), A (s b) i)) -
      y * P * ((l : ℝ) + 1) * (∑ i : ι, A (s 0) i * (∑ t : S, weight w A y x t * A t i)) := by
    calc
      ∑ i : ι, A (s 0) i * pd i (fun x => ∏ b : Fin (l + 1), weight w A y x (s b)) x
          = ∑ i : ι, (y * P * (A (s 0) i * ∑ b : Fin (l + 1), A (s b) i) -
              y * P * ((l : ℝ) + 1) * (A (s 0) i * ∑ t : S, weight w A y x t * A t i)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [pd_prod_weight hw hw' A y l s i x]
            change A (s 0) i * (P * (y * ((∑ b : Fin (l + 1), A (s b) i) -
                ((l : ℝ) + 1) * ∑ t, weight w A y x t * A t i))) = _
            ring
      _ = (∑ i : ι, y * P * (A (s 0) i * ∑ b : Fin (l + 1), A (s b) i)) -
          (∑ i : ι, y * P * ((l : ℝ) + 1) * (A (s 0) i * ∑ t : S, weight w A y x t * A t i)) := by
            rw [Finset.sum_sub_distrib]
      _ = y * P * (∑ i : ι, A (s 0) i * ∑ b : Fin (l + 1), A (s b) i) -
          y * P * ((l : ℝ) + 1) * (∑ i : ι, A (s 0) i * ∑ t : S, weight w A y x t * A t i) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [h0, h1, h2]
  ring

private lemma ibp_tuple {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (hw' : 0 < ∑ s, w s)
    (A : S → ι → ℝ) (y : ℝ) (l : ℕ) (s : Fin (l + 1) → S) :
    ∫ x, (rowField A x (s 0) - y * rowCov A (s 0) (s 0)) *
        (∏ b, weight w A y x (s b)) ∂stdG ι =
      y * ∫ x, (∑ b : Fin l, rowCov A (s 0) (s b.succ) -
          ((l : ℝ) + 1) * ∑ t, weight w A y x t * rowCov A (s 0) t) *
        (∏ b, weight w A y x (s b)) ∂stdG ι := by
  let P : (ι → ℝ) → ℝ := fun x => ∏ b : Fin (l + 1), weight w A y x (s b)
  let R : (ι → ℝ) → ℝ := fun x =>
    (∑ b : Fin l, rowCov A (s 0) (s b.succ) -
      ((l : ℝ) + 1) * ∑ t, weight w A y x t * rowCov A (s 0) t) * P x
  have hP : Tame P := tame_prod_weight hw hw' A y s
  have hR : Tame R :=
    ((reg_const (∑ b : Fin l, rowCov A (s 0) (s b.succ))).sub
      ((Reg.sum Finset.univ fun t _ =>
        (tame_weight hw hw' A y t).mul (reg_const (rowCov A (s 0) t))).const_mul
        ((l : ℝ) + 1))).mul hP
  have hfield : ∫ x, rowField A x (s 0) * P x ∂stdG ι =
      ∫ x, (y * rowCov A (s 0) (s 0) * P x + y * R x) ∂stdG ι := by
    calc
      ∫ x, rowField A x (s 0) * P x ∂stdG ι
          = ∫ x, ∑ i : ι, A (s 0) i * (x i * P x) ∂stdG ι :=
            integral_congr_ae (Filter.Eventually.of_forall fun x => by
              change (∑ i : ι, A (s 0) i * x i) * P x = ∑ i : ι, A (s 0) i * (x i * P x)
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ => by ring)
      _ = ∑ i : ι, ∫ x, A (s 0) i * (x i * P x) ∂stdG ι :=
            integral_finset_sum Finset.univ fun i _ =>
              Tame.integrable (((reg_coord (Finset.mem_univ i)).mul hP).const_mul (A (s 0) i))
      _ = ∑ i : ι, A (s 0) i * ∫ x, x i * P x ∂stdG ι :=
            Finset.sum_congr rfl fun i _ => integral_const_mul _ _
      _ = ∑ i : ι, A (s 0) i * ∫ x, pd i P x ∂stdG ι :=
            Finset.sum_congr rfl fun i _ => by rw [← hP.ibp i]
      _ = ∑ i : ι, ∫ x, A (s 0) i * pd i P x ∂stdG ι :=
            Finset.sum_congr rfl fun i _ => (integral_const_mul _ _).symm
      _ = ∫ x, ∑ i : ι, A (s 0) i * pd i P x ∂stdG ι :=
            (integral_finset_sum Finset.univ fun i _ =>
              Tame.integrable ((hP.pd i).const_mul (A (s 0) i))).symm
      _ = ∫ x, (y * rowCov A (s 0) (s 0) * P x + y * R x) ∂stdG ι :=
            integral_congr_ae (Filter.Eventually.of_forall fun x =>
              sum_A_pd_prod_weight hw hw' A y l s x)
  have hleft : (fun x => (rowField A x (s 0) - y * rowCov A (s 0) (s 0)) * P x) =
      fun x => rowField A x (s 0) * P x - y * rowCov A (s 0) (s 0) * P x := by
    ext x; ring
  change ∫ x, (rowField A x (s 0) - y * rowCov A (s 0) (s 0)) * P x ∂stdG ι =
    y * ∫ x, R x ∂stdG ι
  rw [hleft, integral_sub (Tame.integrable ((mild_rowField A (s 0)).tame.mul hP))
      (Tame.integrable (hP.const_mul (y * rowCov A (s 0) (s 0)))),
    hfield, integral_add (Tame.integrable (hP.const_mul (y * rowCov A (s 0) (s 0))))
      (Tame.integrable (hR.const_mul y)),
    add_sub_cancel_left, integral_const_mul]

private def appendLast {m : ℕ} (s : Fin m → S) (t : S) : Fin (m + 1) → S :=
  fun i => if h : i.val < m then s ⟨i.val, h⟩ else t

private lemma appendLast_castSucc {m : ℕ} (s : Fin m → S) (t : S) (b : Fin m) :
    appendLast s t b.castSucc = s b := by
  simp [appendLast, b.isLt]

private lemma appendLast_last {m : ℕ} (s : Fin m → S) (t : S) :
    appendLast s t (Fin.last m) = t := by
  simp [appendLast]

private lemma appendLast_zero {m : ℕ} (s : Fin (m + 1) → S) (t : S) :
    appendLast s t 0 = s 0 := by
  have h : (0 : Fin (m + 1 + 1)) = (0 : Fin (m + 1)).castSucc := Fin.ext rfl
  rw [h, appendLast_castSucc]

private def snocEquiv (m : ℕ) : ((Fin m → S) × S) ≃ (Fin (m + 1) → S) where
  toFun p := appendLast p.1 p.2
  invFun s := (fun b => s b.castSucc, s (Fin.last m))
  left_inv p := Prod.ext (funext fun b => appendLast_castSucc p.1 p.2 b) (appendLast_last p.1 p.2)
  right_inv s := by
    funext i
    dsimp [appendLast]
    split_ifs with h
    · exact congrArg s (Fin.ext rfl)
    · exact congrArg s (Fin.ext (by simp only [Fin.val_last]; have := i.isLt; omega))

private lemma sum_snoc_identity {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (hw' : 0 < ∑ s, w s)
    (A : S → ι → ℝ) (y : ℝ) (l : ℕ) (f : (Fin (l + 1) → S) → ℝ) (x : ι → ℝ) :
    ∑ s : Fin (l + 1) → S, f s *
        (∑ b : Fin l, rowCov A (s 0) (s b.succ) -
          ((l : ℝ) + 1) * ∑ t, weight w A y x t * rowCov A (s 0) t) *
        ∏ b, weight w A y x (s b) =
      ∑ s : Fin (l + 2) → S, f (fun b => s b.castSucc) *
        (∑ b : Fin l, rowCov A (s 0) (s b.succ.castSucc) -
          ((l : ℝ) + 1) * rowCov A (s 0) (s (Fin.last (l + 1)))) *
        ∏ b, weight w A y x (s b) := by
  symm
  rw [← (snocEquiv (S := S) (l + 1)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hprod : ∀ t : S,
      ∏ b : Fin (l + 2), weight w A y x (appendLast s t b) =
        (∏ b : Fin (l + 1), weight w A y x (s b)) * weight w A y x t := by
    intro t
    rw [Fin.prod_univ_castSucc, appendLast_last]
    congr 1
    exact Finset.prod_congr rfl fun b _ => by rw [appendLast_castSucc]
  have hterm : ∀ t : S,
      f (fun b => appendLast s t b.castSucc) *
        (∑ b : Fin l, rowCov A (appendLast s t 0) (appendLast s t b.succ.castSucc) -
          ((l : ℝ) + 1) * rowCov A (appendLast s t 0) (appendLast s t (Fin.last (l + 1)))) *
        ∏ b : Fin (l + 2), weight w A y x (appendLast s t b) =
      f s * (∑ b : Fin l, rowCov A (s 0) (s b.succ)) *
        (∏ b : Fin (l + 1), weight w A y x (s b)) * weight w A y x t -
      f s * ((l : ℝ) + 1) * (∏ b : Fin (l + 1), weight w A y x (s b)) *
        (weight w A y x t * rowCov A (s 0) t) := by
    intro t
    have hfun : (fun b : Fin (l + 1) => appendLast s t b.castSucc) = s :=
      funext fun b => appendLast_castSucc s t b
    have hcov : ∑ b : Fin l, rowCov A (appendLast s t 0) (appendLast s t b.succ.castSucc) =
        ∑ b : Fin l, rowCov A (s 0) (s b.succ) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [appendLast_zero, appendLast_castSucc]
    rw [hfun, hcov, appendLast_zero, appendLast_last, hprod t]
    ring
  calc
    ∑ t : S, f (fun b => snocEquiv (l + 1) (s, t) b.castSucc) *
        (∑ b : Fin l, rowCov A (snocEquiv (l + 1) (s, t) 0)
            (snocEquiv (l + 1) (s, t) b.succ.castSucc) -
          ((l : ℝ) + 1) * rowCov A (snocEquiv (l + 1) (s, t) 0)
            (snocEquiv (l + 1) (s, t) (Fin.last (l + 1)))) *
        ∏ b : Fin (l + 2), weight w A y x (snocEquiv (l + 1) (s, t) b)
        = ∑ t : S, (f s * (∑ b : Fin l, rowCov A (s 0) (s b.succ)) *
            (∏ b : Fin (l + 1), weight w A y x (s b)) * weight w A y x t -
          f s * ((l : ℝ) + 1) * (∏ b : Fin (l + 1), weight w A y x (s b)) *
            (weight w A y x t * rowCov A (s 0) t)) :=
          Finset.sum_congr rfl fun t _ => hterm t
    _ = (∑ t : S, f s * (∑ b : Fin l, rowCov A (s 0) (s b.succ)) *
            (∏ b : Fin (l + 1), weight w A y x (s b)) * weight w A y x t) -
        (∑ t : S, f s * ((l : ℝ) + 1) * (∏ b : Fin (l + 1), weight w A y x (s b)) *
            (weight w A y x t * rowCov A (s 0) t)) := by
          rw [Finset.sum_sub_distrib]
    _ = f s * (∑ b : Fin l, rowCov A (s 0) (s b.succ)) *
            (∏ b : Fin (l + 1), weight w A y x (s b)) * (∑ t : S, weight w A y x t) -
        f s * ((l : ℝ) + 1) * (∏ b : Fin (l + 1), weight w A y x (s b)) *
            (∑ t : S, weight w A y x t * rowCov A (s 0) t) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ = f s * (∑ b : Fin l, rowCov A (s 0) (s b.succ) -
          ((l : ℝ) + 1) * ∑ t, weight w A y x t * rowCov A (s 0) t) *
        ∏ b : Fin (l + 1), weight w A y x (s b) := by
          rw [weight_sum hw hw' A y x]
          ring

theorem ibp_finite {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (hw' : 0 < ∑ s, w s) (A : S → ι → ℝ) (y : ℝ)
    (l : ℕ) (f : (Fin (l + 1) → S) → ℝ) :
    ∫ x, ∑ s : Fin (l + 1) → S, f s * (rowField A x (s 0) - y * rowCov A (s 0) (s 0)) *
        ∏ b, weight w A y x (s b) ∂stdG ι =
      y * ∫ x, ∑ s : Fin (l + 2) → S, f (fun b => s b.castSucc) *
        (∑ b : Fin l, rowCov A (s 0) (s b.succ.castSucc) -
          (l + 1) * rowCov A (s 0) (s (Fin.last (l + 1)))) *
        ∏ b, weight w A y x (s b) ∂stdG ι := by
  have hintL : ∀ s : Fin (l + 1) → S,
      Integrable (fun x => f s * (rowField A x (s 0) - y * rowCov A (s 0) (s 0)) *
        ∏ b, weight w A y x (s b)) (stdG ι) := fun s =>
    Tame.integrable
      ((((mild_rowField A (s 0)).tame.sub (reg_const (y * rowCov A (s 0) (s 0)))).const_mul (f s)).mul
        (tame_prod_weight hw hw' A y s))
  have hintR : ∀ s : Fin (l + 1) → S,
      Integrable (fun x => f s *
        (∑ b : Fin l, rowCov A (s 0) (s b.succ) -
          ((l : ℝ) + 1) * ∑ t, weight w A y x t * rowCov A (s 0) t) *
        ∏ b, weight w A y x (s b)) (stdG ι) := fun s =>
    Tame.integrable
      ((((reg_const (∑ b : Fin l, rowCov A (s 0) (s b.succ))).sub
        ((Reg.sum Finset.univ fun t _ =>
          (tame_weight hw hw' A y t).mul (reg_const (rowCov A (s 0) t))).const_mul
          ((l : ℝ) + 1))).const_mul (f s)).mul
        (tame_prod_weight hw hw' A y s))
  calc
    ∫ x, ∑ s : Fin (l + 1) → S, f s * (rowField A x (s 0) - y * rowCov A (s 0) (s 0)) *
        ∏ b, weight w A y x (s b) ∂stdG ι
        = ∑ s : Fin (l + 1) → S, ∫ x, f s * (rowField A x (s 0) - y * rowCov A (s 0) (s 0)) *
            ∏ b, weight w A y x (s b) ∂stdG ι :=
          integral_finset_sum Finset.univ fun s _ => hintL s
    _ = ∑ s : Fin (l + 1) → S, f s * ∫ x, (rowField A x (s 0) - y * rowCov A (s 0) (s 0)) *
            ∏ b, weight w A y x (s b) ∂stdG ι := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← integral_const_mul]
          exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
    _ = ∑ s : Fin (l + 1) → S, f s * (y * ∫ x,
            (∑ b : Fin l, rowCov A (s 0) (s b.succ) -
              ((l : ℝ) + 1) * ∑ t, weight w A y x t * rowCov A (s 0) t) *
            ∏ b, weight w A y x (s b) ∂stdG ι) :=
          Finset.sum_congr rfl fun s _ => by rw [ibp_tuple hw hw' A y l s]
    _ = y * ∑ s : Fin (l + 1) → S, ∫ x, f s *
            (∑ b : Fin l, rowCov A (s 0) (s b.succ) -
              ((l : ℝ) + 1) * ∑ t, weight w A y x t * rowCov A (s 0) t) *
            ∏ b, weight w A y x (s b) ∂stdG ι := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← mul_assoc, mul_comm (f s) y, mul_assoc, ← integral_const_mul]
          exact congrArg (y * ·) (integral_congr_ae (Filter.Eventually.of_forall fun x => by ring))
    _ = y * ∫ x, ∑ s : Fin (l + 1) → S, f s *
            (∑ b : Fin l, rowCov A (s 0) (s b.succ) -
              ((l : ℝ) + 1) * ∑ t, weight w A y x t * rowCov A (s 0) t) *
            ∏ b, weight w A y x (s b) ∂stdG ι := by
          rw [integral_finset_sum Finset.univ fun s _ => hintR s]
    _ = y * ∫ x, ∑ s : Fin (l + 2) → S, f (fun b => s b.castSucc) *
            (∑ b : Fin l, rowCov A (s 0) (s b.succ.castSucc) -
              (l + 1) * rowCov A (s 0) (s (Fin.last (l + 1)))) *
            ∏ b, weight w A y x (s b) ∂stdG ι :=
          congrArg (y * ·) (integral_congr_ae (Filter.Eventually.of_forall fun x =>
            sum_snoc_identity hw hw' A y l f x))

end SpinGlass.Aff
