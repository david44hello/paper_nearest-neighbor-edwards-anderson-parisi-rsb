-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.RecDefs

/-! One step of the recursion preserves the bounds on the first two derivatives. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass
variable {k : ℕ}

private lemma contDiff_finset_sum {ι : Type} [Fintype ι] [DecidableEq ι] {σ : Type*}
    (s : Finset σ) (g : σ → (ι → ℝ) → ℝ) (h : ∀ i ∈ s, ContDiff ℝ 1 (g i)) :
    ContDiff ℝ 1 (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const : ContDiff ℝ 1 fun _ : ι → ℝ => (0 : ℝ))
  | insert a t ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a t, g i x) = fun x => g a x + ∑ i ∈ t, g i x :=
      funext fun x => Finset.sum_insert ha
    rw [hfun]
    exact (h a (Finset.mem_insert_self a t)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma pd_const {ι : Type} [Fintype ι] [DecidableEq ι] (c : ℝ) (α : ι) (y : ι → ℝ) :
    pd α (fun _ : ι → ℝ => c) y = 0 := by
  simp [pd, (hasFDerivAt_const c y).fderiv]

private lemma pd_const_mul {ι : Type} [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (c : ℝ) (α : ι) (y : ι → ℝ) :
    pd α (fun y => c * f y) y = c * pd α f y := by
  rw [pd_mul contDiff_const hf, pd_const]
  ring

private lemma pd_sum {ι : Type} [Fintype ι] [DecidableEq ι] {σ : Type*} (S : Finset σ)
    {F : σ → (ι → ℝ) → ℝ} (hF : ∀ i ∈ S, ContDiff ℝ 1 (F i)) (α : ι) (y : ι → ℝ) :
    pd α (fun y => ∑ i ∈ S, F i y) y = ∑ i ∈ S, pd α (F i) y := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [pd_const]
  | insert a t ha ih =>
    have hfun : (fun y => ∑ i ∈ insert a t, F i y) = fun y => F a y + ∑ i ∈ t, F i y :=
      funext fun x => Finset.sum_insert ha
    have ht : ContDiff ℝ 1 (fun y => ∑ i ∈ t, F i y) :=
      contDiff_finset_sum t F fun i hi => hF i (Finset.mem_insert_of_mem hi)
    rw [hfun, pd_add (hF a (Finset.mem_insert_self a t)) ht, Finset.sum_insert ha,
      ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]

private lemma pd_log {ι : Type} [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (hpos : ∀ y, 0 < f y) (α : ι) (y : ι → ℝ) :
    pd α (fun y => Real.log (f y)) y = (f y)⁻¹ * pd α f y := by
  have hg : ContDiff ℝ 1 (fun y => Real.log (f y)) := hf.log fun x => (hpos x).ne'
  have h1 := pd_exp hg α y
  have heq : (fun x => Real.exp (Real.log (f x))) = f := funext fun x => Real.exp_log (hpos x)
  rw [heq, Real.exp_log (hpos y)] at h1
  rw [h1, ← mul_assoc, inv_mul_cancel₀ (hpos y).ne', one_mul]

private lemma pd_div {ι : Type} [Fintype ι] [DecidableEq ι] {f g : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hne : ∀ y, g y ≠ 0) (α : ι) (y : ι → ℝ) :
    pd α (fun y => f y / g y) y =
      pd α f y / g y - (f y / g y) * (pd α g y / g y) := by
  have hq : ContDiff ℝ 1 (fun y => f y / g y) := hf.div hg hne
  have h1 := pd_mul hq hg α y
  have heq : (fun x => f x / g x * g x) = f := funext fun x => div_mul_cancel₀ (f x) (hne x)
  rw [heq] at h1
  have hy : g y ≠ 0 := hne y
  have h2 : pd α (fun y => f y / g y) y * g y = pd α f y - (f y / g y) * pd α g y := by
    linarith
  calc
    pd α (fun y => f y / g y) y
        = (pd α (fun y => f y / g y) y * g y) / g y := (mul_div_cancel_right₀ _ hy).symm
    _ = (pd α f y - (f y / g y) * pd α g y) / g y := by rw [h2]
    _ = pd α f y / g y - (f y / g y) * (pd α g y / g y) := by rw [sub_div, mul_div_assoc]

private lemma inner_toLp (s : Vec k) (x : Fin k → ℝ) :
    inner ℝ s (WithLp.toLp 2 x) = ∑ i : Fin k, s i * x i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hx : (WithLp.toLp 2 x) i = x i := rfl
  rw [hx, RCLike.inner_apply]
  simp only [starRingEnd_apply, star_trivial] <;> ring

private lemma vec_sum_apply {α : Type*} (S : Finset α) (g : α → Vec k) (p : Fin k) :
    (∑ s ∈ S, g s) p = ∑ s ∈ S, g s p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

private lemma spinMean_apply (ν : FiniteLaw k) (h : Vec k → ℝ) (x : Fin k → ℝ) (p : Fin k) :
    ν.spinMean h (WithLp.toLp 2 x) p =
      (∑ s ∈ ν.supp, Real.exp (h s + ∑ i, s i * x i))⁻¹ *
        ∑ s ∈ ν.supp, Real.exp (h s + ∑ i, s i * x i) * s p := by
  simp [FiniteLaw.spinMean, inner_toLp, vec_sum_apply]

private lemma sum_sq_eq_norm_sq (s : Vec k) : ∑ i : Fin k, s i ^ 2 = ‖s‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq s, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [RCLike.inner_apply, sq]

private lemma sq_sum_mul_le (s : Vec k) (e : Fin k → ℝ) :
    (∑ i : Fin k, s i * e i) ^ 2 ≤ ‖s‖ ^ 2 * ∑ i : Fin k, e i ^ 2 := by
  have hcs : |inner ℝ s (WithLp.toLp 2 e)| ≤ ‖s‖ * ‖WithLp.toLp 2 e‖ :=
    abs_real_inner_le_norm s (WithLp.toLp 2 e)
  have hsq : (inner ℝ s (WithLp.toLp 2 e)) ^ 2 ≤ (‖s‖ * ‖WithLp.toLp 2 e‖) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
  rw [inner_toLp, mul_pow, ← sum_sq_eq_norm_sq (WithLp.toLp 2 e)] at hsq
  exact hsq

private def termArg (h : Vec k → ℝ) (s : Vec k) (x : Fin k → ℝ) : ℝ :=
  h s + ∑ i : Fin k, s i * x i

private def termZ (ν : FiniteLaw k) (h : Vec k → ℝ) (x : Fin k → ℝ) : ℝ :=
  ∑ s ∈ ν.supp, Real.exp (termArg h s x)

private def termW (ν : FiniteLaw k) (h : Vec k → ℝ) (s : Vec k) (x : Fin k → ℝ) : ℝ :=
  Real.exp (termArg h s x) / termZ ν h x

private lemma terminal_eq_log_termZ (ν : FiniteLaw k) (h : Vec k → ℝ) (x : Fin k → ℝ) :
    ν.terminal h (WithLp.toLp 2 x) = Real.log (termZ ν h x) := by
  simp only [FiniteLaw.terminal, termZ, termArg, inner_toLp]

private lemma termZ_pos (ν : FiniteLaw k) (h : Vec k → ℝ) (x : Fin k → ℝ) :
    0 < termZ ν h x :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ν.nonempty

private lemma termW_pos (ν : FiniteLaw k) (h : Vec k → ℝ) (s : Vec k) (x : Fin k → ℝ) :
    0 < termW ν h s x :=
  div_pos (Real.exp_pos _) (termZ_pos ν h x)

private lemma termW_sum (ν : FiniteLaw k) (h : Vec k → ℝ) (x : Fin k → ℝ) :
    ∑ s ∈ ν.supp, termW ν h s x = 1 := by
  simp only [termW, ← Finset.sum_div]
  exact div_self (termZ_pos ν h x).ne'

private lemma abs_termW_le_one (ν : FiniteLaw k) (h : Vec k → ℝ) {s : Vec k}
    (hs : s ∈ ν.supp) (x : Fin k → ℝ) :
    |termW ν h s x| ≤ 1 := by
  rw [abs_of_pos (termW_pos ν h s x), termW, div_le_one (termZ_pos ν h x), termZ]
  exact Finset.single_le_sum (f := fun t => Real.exp (termArg h t x))
    (fun _ _ => (Real.exp_pos _).le) hs

private lemma mild_termArg (h : Vec k → ℝ) (s : Vec k) : Mild ∅ (termArg h s) :=
  (mild_const (h s)).add <|
    Mild.sum Finset.univ fun i _ => (mild_coord i).const_mul (s i)

private lemma pd_termArg (h : Vec k → ℝ) (s : Vec k) (p : Fin k) (x : Fin k → ℝ) :
    pd p (termArg h s) x = s p := by
  have h1 : ∀ i : Fin k, ContDiff ℝ 1 (fun x : Fin k → ℝ => s i * x i) :=
    fun i => ((mild_coord (W := ∅) i).const_mul (s i)).contDiff 1
  have hsum : ContDiff ℝ 1 (fun x : Fin k → ℝ => ∑ i : Fin k, s i * x i) :=
    contDiff_finset_sum Finset.univ (fun i x => s i * x i) fun i _ => h1 i
  change pd p (fun x => h s + ∑ i : Fin k, s i * x i) x = s p
  rw [pd_add contDiff_const hsum, pd_const, zero_add, pd_sum Finset.univ (fun i _ => h1 i)]
  simp [pd_const_mul ((mild_coord (W := ∅) _).contDiff 1), pd_coord]

private lemma contDiff_termZ (ν : FiniteLaw k) (h : Vec k → ℝ) :
    ContDiff ℝ 1 (termZ ν h) :=
  contDiff_finset_sum ν.supp (fun s x => Real.exp (termArg h s x)) fun s _ =>
    ((mild_termArg h s).contDiff 1).exp

private lemma pd_termZ (ν : FiniteLaw k) (h : Vec k → ℝ) (p : Fin k) (x : Fin k → ℝ) :
    pd p (termZ ν h) x = ∑ s ∈ ν.supp, Real.exp (termArg h s x) * s p := by
  change pd p (fun x => ∑ s ∈ ν.supp, Real.exp (termArg h s x)) x = _
  rw [pd_sum ν.supp (fun s _ => ((mild_termArg h s).contDiff 1).exp)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [pd_exp ((mild_termArg h s).contDiff 1), pd_termArg]

private lemma contDiff_termW (ν : FiniteLaw k) (h : Vec k → ℝ) (s : Vec k) :
    ContDiff ℝ 1 (termW ν h s) :=
  (((mild_termArg h s).contDiff 1).exp).div (contDiff_termZ ν h) fun x => (termZ_pos ν h x).ne'

private lemma pd_termW (ν : FiniteLaw k) (h : Vec k → ℝ) (s : Vec k) (p : Fin k) (x : Fin k → ℝ) :
    pd p (termW ν h s) x =
      termW ν h s x * (s p - ∑ t ∈ ν.supp, termW ν h t x * t p) := by
  change pd p (fun x => Real.exp (termArg h s x) / termZ ν h x) x = _
  rw [pd_div ((mild_termArg h s).contDiff 1).exp (contDiff_termZ ν h)
    (fun y => (termZ_pos ν h y).ne'), pd_exp ((mild_termArg h s).contDiff 1),
    pd_termArg, pd_termZ]
  have hsum : (∑ t ∈ ν.supp, Real.exp (termArg h t x) * t p) / termZ ν h x =
      ∑ t ∈ ν.supp, termW ν h t x * t p := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [termW, mul_div_right_comm]
  rw [hsum]
  simp only [termW]
  ring

private lemma grow_empty_of_bound {ι : Type} [Fintype ι] {f : (ι → ℝ) → ℝ}
    {M : ℝ} (hf : ∀ y, |f y| ≤ M) : Grow (∅ : Finset ι) f :=
  ⟨M, fun y => by simpa using hf y⟩

private lemma grow_empty_add {ι : Type} [Fintype ι] {f g : (ι → ℝ) → ℝ}
    (hf : Grow (∅ : Finset ι) f) (hg : Grow (∅ : Finset ι) g) :
    Grow (∅ : Finset ι) (fun y => f y + g y) := by
  obtain ⟨C₁, h₁⟩ := hf
  obtain ⟨C₂, h₂⟩ := hg
  refine grow_empty_of_bound (M := C₁ + C₂) fun y => ?_
  have h1 : |f y| ≤ C₁ := by simpa using h₁ y
  have h2 : |g y| ≤ C₂ := by simpa using h₂ y
  exact (abs_add_le (f y) (g y)).trans (add_le_add h1 h2)

private lemma grow_empty_mul {ι : Type} [Fintype ι] {f g : (ι → ℝ) → ℝ}
    (hf : Grow (∅ : Finset ι) f) (hg : Grow (∅ : Finset ι) g) :
    Grow (∅ : Finset ι) (fun y => f y * g y) := by
  obtain ⟨C₁, h₁⟩ := hf
  obtain ⟨C₂, h₂⟩ := hg
  have hC₁ : 0 ≤ C₁ := le_trans (abs_nonneg (f 0)) (by simpa using h₁ 0)
  refine grow_empty_of_bound (M := C₁ * C₂) fun y => ?_
  have h1 : |f y| ≤ C₁ := by simpa using h₁ y
  have h2 : |g y| ≤ C₂ := by simpa using h₂ y
  rw [abs_mul]
  exact mul_le_mul h1 h2 (abs_nonneg _) hC₁

private lemma regN_of_succ {ι : Type} [Fintype ι] [DecidableEq ι] {W : Finset ι} :
    ∀ {n : ℕ} {f : (ι → ℝ) → ℝ}, RegN W (n + 1) f → RegN W n f
  | 0, _, ⟨hcd, hg, _⟩ => ⟨hcd.continuous, hg⟩
  | _ + 1, _, ⟨hcd, hg, hpd⟩ => ⟨hcd, hg, fun α => regN_of_succ (hpd α)⟩

private lemma regN_empty_add {ι : Type} [Fintype ι] [DecidableEq ι] :
    ∀ {n : ℕ} {f g : (ι → ℝ) → ℝ},
      RegN (∅ : Finset ι) n f → RegN (∅ : Finset ι) n g →
        RegN (∅ : Finset ι) n (fun y => f y + g y)
  | 0, _, _, ⟨hcf, hgf⟩, ⟨hcg, hgg⟩ => ⟨hcf.add hcg, grow_empty_add hgf hgg⟩
  | _ + 1, f, g, ⟨hcf, hgf, hpf⟩, ⟨hcg, hgg, hpg⟩ => by
    refine ⟨hcf.add hcg, grow_empty_add hgf hgg, fun α => ?_⟩
    have hpd : pd α (fun y => f y + g y) = fun y => pd α f y + pd α g y :=
      funext (pd_add hcf hcg α)
    rw [hpd]
    exact regN_empty_add (hpf α) (hpg α)

private lemma regN_empty_mul {ι : Type} [Fintype ι] [DecidableEq ι] :
    ∀ {n : ℕ} {f g : (ι → ℝ) → ℝ},
      RegN (∅ : Finset ι) n f → RegN (∅ : Finset ι) n g →
        RegN (∅ : Finset ι) n (fun y => f y * g y)
  | 0, _, _, ⟨hcf, hgf⟩, ⟨hcg, hgg⟩ => ⟨hcf.mul hcg, grow_empty_mul hgf hgg⟩
  | _ + 1, f, g, hf, hg => by
    rcases hf with ⟨hcf, hgf, hpf⟩
    rcases hg with ⟨hcg, hgg, hpg⟩
    refine ⟨hcf.mul hcg, grow_empty_mul hgf hgg, fun α => ?_⟩
    have hpd : pd α (fun y => f y * g y) = fun y => pd α f y * g y + f y * pd α g y :=
      funext (pd_mul hcf hcg α)
    rw [hpd]
    exact regN_empty_add
      (regN_empty_mul (hpf α) (regN_of_succ ⟨hcg, hgg, hpg⟩))
      (regN_empty_mul (regN_of_succ ⟨hcf, hgf, hpf⟩) (hpg α))

private lemma regN_empty_sub {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {f g : (ι → ℝ) → ℝ} (hf : RegN (∅ : Finset ι) n f) (hg : RegN (∅ : Finset ι) n g) :
    RegN (∅ : Finset ι) n (fun y => f y - g y) := by
  have hfun : (fun y => f y - g y) = fun y => f y + (-1 : ℝ) * g y :=
    funext fun _ => by ring
  rw [hfun]
  exact regN_empty_add hf (regN_empty_mul (reg_const (-1) n) hg)

private lemma regN_empty_sum {ι : Type} [Fintype ι] [DecidableEq ι] {σ : Type*}
    (S : Finset σ) {n : ℕ} {F : σ → (ι → ℝ) → ℝ} (h : ∀ i ∈ S, RegN (∅ : Finset ι) n (F i)) :
    RegN (∅ : Finset ι) n (fun y => ∑ i ∈ S, F i y) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using reg_const (W := (∅ : Finset ι)) (0 : ℝ) n
  | insert a t ha ih =>
    have hfun : (fun y => ∑ i ∈ insert a t, F i y) = fun y => F a y + ∑ i ∈ t, F i y :=
      funext fun x => Finset.sum_insert ha
    rw [hfun]
    exact regN_empty_add (h a (Finset.mem_insert_self a t))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma regN_termW (ν : FiniteLaw k) (h : Vec k → ℝ) :
    ∀ n : ℕ, ∀ s ∈ ν.supp, RegN (∅ : Finset (Fin k)) n (termW ν h s)
  | 0, s, hs =>
    ⟨(contDiff_termW ν h s).continuous, grow_empty_of_bound (abs_termW_le_one ν h hs)⟩
  | n + 1, s, hs => by
    refine ⟨contDiff_termW ν h s, grow_empty_of_bound (abs_termW_le_one ν h hs), fun p => ?_⟩
    have hpd : pd p (termW ν h s) =
        fun x => termW ν h s x * (s p - ∑ t ∈ ν.supp, termW ν h t x * t p) :=
      funext (pd_termW ν h s p)
    rw [hpd]
    exact regN_empty_mul (regN_termW ν h n s hs)
      (regN_empty_sub (reg_const (s p) n)
        (regN_empty_sum ν.supp fun t ht =>
          regN_empty_mul (regN_termW ν h n t ht) (reg_const (t p) n)))

private lemma reg_termW (ν : FiniteLaw k) (h : Vec k → ℝ) {s : Vec k} (hs : s ∈ ν.supp) :
    Reg ∅ (termW ν h s) :=
  fun n => regN_termW ν h n s hs

theorem terminal_grad (ν : FiniteLaw k) (h : Vec k → ℝ) (p : Fin k) (x : Fin k → ℝ) :
    pd p (fun x => ν.terminal h (WithLp.toLp 2 x)) x = ν.spinMean h (WithLp.toLp 2 x) p := by
  have hfun : (fun x => ν.terminal h (WithLp.toLp 2 x)) = fun x => Real.log (termZ ν h x) :=
    funext fun y => terminal_eq_log_termZ ν h y
  rw [hfun, pd_log (contDiff_termZ ν h) (termZ_pos ν h), pd_termZ, spinMean_apply]
  rfl

private lemma pd_terminal (ν : FiniteLaw k) (h : Vec k → ℝ) (p : Fin k) (x : Fin k → ℝ) :
    pd p (fun x => ν.terminal h (WithLp.toLp 2 x)) x =
      ∑ s ∈ ν.supp, termW ν h s x * s p := by
  rw [terminal_grad, spinMean_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [termW, termZ, termArg, div_eq_inv_mul]
  ring

private lemma gradForm_terminal (ν : FiniteLaw k) (h : Vec k → ℝ) (e x : Fin k → ℝ) :
    gradForm (fun x => ν.terminal h (WithLp.toLp 2 x)) e x =
      ∑ s ∈ ν.supp, termW ν h s x * ∑ i : Fin k, s i * e i := by
  unfold gradForm
  simp_rw [pd_terminal, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma pd_pd_terminal (ν : FiniteLaw k) (h : Vec k → ℝ) (p q : Fin k) (x : Fin k → ℝ) :
    pd p (pd q (fun x => ν.terminal h (WithLp.toLp 2 x))) x =
      (∑ s ∈ ν.supp, termW ν h s x * s p * s q) -
        (∑ t ∈ ν.supp, termW ν h t x * t p) * (∑ s ∈ ν.supp, termW ν h s x * s q) := by
  have hfun : pd q (fun x => ν.terminal h (WithLp.toLp 2 x)) =
      fun x => ∑ s ∈ ν.supp, termW ν h s x * s q :=
    funext (pd_terminal ν h q)
  rw [hfun, pd_sum ν.supp (fun s _ => (contDiff_termW ν h s).mul contDiff_const)]
  have hterm : ∀ s ∈ ν.supp,
      pd p (fun x => termW ν h s x * s q) x =
        termW ν h s x * s p * s q -
          (∑ t ∈ ν.supp, termW ν h t x * t p) * (termW ν h s x * s q) := fun s _ => by
    rw [pd_mul (contDiff_termW ν h s) contDiff_const, pd_const, pd_termW]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]

private lemma hessForm_terminal (ν : FiniteLaw k) (h : Vec k → ℝ) (e x : Fin k → ℝ) :
    hessForm (fun x => ν.terminal h (WithLp.toLp 2 x)) e x =
      (∑ s ∈ ν.supp, termW ν h s x * (∑ i : Fin k, s i * e i) ^ 2) -
        gradForm (fun x => ν.terminal h (WithLp.toLp 2 x)) e x ^ 2 := by
  unfold hessForm
  simp_rw [pd_pd_terminal, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · have h1 : ∀ i j : Fin k,
        e i * e j * ∑ s ∈ ν.supp, termW ν h s x * s i * s j =
          ∑ s ∈ ν.supp, termW ν h s x * ((s i * e i) * (s j * e j)) := fun i j => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by ring
    simp_rw [h1]
    have hswap : ∀ i : Fin k,
        ∑ j : Fin k, ∑ s ∈ ν.supp, termW ν h s x * ((s i * e i) * (s j * e j)) =
          ∑ s ∈ ν.supp, ∑ j : Fin k, termW ν h s x * ((s i * e i) * (s j * e j)) :=
      fun _ => Finset.sum_comm
    simp_rw [hswap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  · rw [sq, gradForm]
    simp_rw [pd_terminal]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring

theorem terminal_bound (ν : FiniteLaw k) (h : Vec k → ℝ) :
    HessBound ν.radius (fun x => ν.terminal h (WithLp.toLp 2 x)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, fun p => ?_⟩
    · have hfun : (fun x => ν.terminal h (WithLp.toLp 2 x)) = fun x => Real.log (termZ ν h x) :=
        funext (terminal_eq_log_termZ ν h)
      rw [hfun]
      exact (contDiff_termZ ν h).log fun x => (termZ_pos ν h x).ne'
    · have hpd : pd p (fun x => ν.terminal h (WithLp.toLp 2 x)) =
          fun x => ∑ s ∈ ν.supp, termW ν h s x * s p :=
        funext (pd_terminal ν h p)
      rw [hpd]
      exact Reg.sum ν.supp fun s hs => (reg_termW ν h hs).mul (reg_const (s p))
  · intro e x
    rw [hessForm_terminal]
    set μ := gradForm (fun x => ν.terminal h (WithLp.toLp 2 x)) e x
    have hμ : μ = ∑ s ∈ ν.supp, termW ν h s x * ∑ i : Fin k, s i * e i :=
      gradForm_terminal ν h e x
    have hvar :
        (∑ s ∈ ν.supp, termW ν h s x * (∑ i : Fin k, s i * e i) ^ 2) - μ ^ 2 =
          ∑ s ∈ ν.supp, termW ν h s x * ((∑ i : Fin k, s i * e i) - μ) ^ 2 := by
      have hexp : ∀ s ∈ ν.supp,
          termW ν h s x * ((∑ i : Fin k, s i * e i) - μ) ^ 2 =
            termW ν h s x * (∑ i : Fin k, s i * e i) ^ 2 -
              (2 * μ) * (termW ν h s x * ∑ i : Fin k, s i * e i) +
              termW ν h s x * μ ^ 2 := fun s _ => by ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, termW_sum ν h x, ← hμ]
      ring
    rw [hvar]
    exact Finset.sum_nonneg fun s _ => mul_nonneg (termW_pos ν h s x).le (sq_nonneg _)
  · intro e x
    rw [hessForm_terminal, sub_add_cancel]
    have hle : ∀ s ∈ ν.supp,
        termW ν h s x * (∑ i : Fin k, s i * e i) ^ 2 ≤
          termW ν h s x * (ν.radius ^ 2 * ∑ i : Fin k, e i ^ 2) := fun s hs => by
      refine mul_le_mul_of_nonneg_left ?_ (termW_pos ν h s x).le
      have hnorm : ‖s‖ ≤ ν.radius := Finset.le_sup' (fun s => ‖s‖) hs
      have hnorm_sq : ‖s‖ ^ 2 ≤ ν.radius ^ 2 := pow_le_pow_left₀ (norm_nonneg s) hnorm 2
      have he_nonneg : 0 ≤ ∑ i : Fin k, e i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (e i)
      exact (sq_sum_mul_le s e).trans (mul_le_mul_of_nonneg_right hnorm_sq he_nonneg)
    calc
      ∑ s ∈ ν.supp, termW ν h s x * (∑ i : Fin k, s i * e i) ^ 2
          ≤ ∑ s ∈ ν.supp, termW ν h s x * (ν.radius ^ 2 * ∑ i : Fin k, e i ^ 2) :=
            Finset.sum_le_sum hle
      _ = (∑ s ∈ ν.supp, termW ν h s x) * (ν.radius ^ 2 * ∑ i : Fin k, e i ^ 2) :=
            (Finset.sum_mul ..).symm
      _ = ν.radius ^ 2 * ∑ i : Fin k, e i ^ 2 := by rw [termW_sum ν h x, one_mul]

private lemma Mild.mono {ι : Type} [Fintype ι] [DecidableEq ι] {W W' : Finset ι}
    (h : W ⊆ W') {f : (ι → ℝ) → ℝ} (hf : Mild W f) : Mild W' f :=
  ⟨hf.1, fun α => (hf.2 α).mono h⟩

private lemma univ_disjSum_univ {ι κ : Type} [Fintype ι] [Fintype κ] :
    (Finset.univ : Finset ι).disjSum (Finset.univ : Finset κ) = Finset.univ := by
  ext x; cases x <;> simp

private def shiftMap (B : Mat k) (u : Fin k ⊕ Fin k → ℝ) : Fin k → ℝ :=
  fun i => u (Sum.inl i) + ∑ j : Fin k, B i j * u (Sum.inr j)

private def shiftMat (B : Mat k) : (Fin k ⊕ Fin k) → Fin k → ℝ
  | Sum.inl j, i => if j = i then 1 else 0
  | Sum.inr j, i => B i j

private lemma shiftMap_elim (B : Mat k) (x y : Fin k → ℝ) :
    shiftMap B (Sum.elim x y) = x + B.mulVec y := by
  ext i
  simp [shiftMap, Matrix.mulVec, dotProduct]

private lemma shiftMap_eq_affine (B : Mat k) (u : Fin k ⊕ Fin k → ℝ) :
    shiftMap B u = affine (shiftMat B) 0 u := by
  ext i
  simp [shiftMap, affine, shiftMat, Fintype.sum_sum_type]

private lemma shift_eq_affine (B : Mat k) (x y : Fin k → ℝ) :
    x + B.mulVec y = affine (fun j i => B i j) x y := by
  ext i
  simp [affine, Matrix.mulVec, dotProduct]

private lemma mild_shiftMap_coord (B : Mat k) (i : Fin k) :
    Mild (∅ : Finset (Fin k ⊕ Fin k)) (fun u => shiftMap B u i) :=
  (mild_coord (Sum.inl i)).add <|
    Mild.sum Finset.univ fun j _ => (mild_coord (Sum.inr j)).const_mul (B i j)

private lemma pd_inl_comp_shiftMap (B : Mat k) {g : (Fin k → ℝ) → ℝ} (hg : ContDiff ℝ 1 g)
    (p : Fin k) (u : Fin k ⊕ Fin k → ℝ) :
    pd (Sum.inl p) (fun u => g (shiftMap B u)) u = pd p g (shiftMap B u) := by
  have hfun : (fun u => g (shiftMap B u)) = fun u => g (affine (shiftMat B) 0 u) :=
    funext fun v => by rw [shiftMap_eq_affine]
  rw [hfun, pd_comp_affine hg (shiftMat B) 0 (Sum.inl p) u]
  simp [shiftMat, ← shiftMap_eq_affine]

private lemma integrable_tilt_mul {a : ℝ} (B : Mat k) {F φ : (Fin k → ℝ) → ℝ}
    (hF : Mild ∅ F) (hφ : Tame φ) (x : Fin k → ℝ) :
    Integrable (fun y => Real.exp (a * F (x + B.mulVec y)) * φ (x + B.mulVec y)) (stdG (Fin k)) := by
  have h1 : Tame (fun z => Real.exp (a * F z) * φ z) :=
    (hF.const_mul a).exp_tame.mul hφ
  have h2 : Tame (fun y => Real.exp (a * F (x + B.mulVec y)) * φ (x + B.mulVec y)) := by
    have heq : (fun y => Real.exp (a * F (x + B.mulVec y)) * φ (x + B.mulVec y)) =
        fun y => (fun z => Real.exp (a * F z) * φ z) (affine (fun j i => B i j) x y) :=
      funext fun y => by rw [shift_eq_affine]
    rw [heq]
    exact h1.comp_affine (fun j i => B i j) x
  exact h2.integrable

private def tiltOp (a : ℝ) (B : Mat k) (F F' φ : (Fin k → ℝ) → ℝ) (x : Fin k → ℝ) : ℝ :=
  Real.exp (-(a * F' x)) *
    ∫ y, Real.exp (a * F (x + B.mulVec y)) * φ (x + B.mulVec y) ∂stdG (Fin k)

private lemma tiltOp_const {a : ℝ} (B : Mat k) {F F' : (Fin k → ℝ) → ℝ}
    (hs : ∀ x, Real.exp (a * F' x) =
      ∫ y, Real.exp (a * F (x + B.mulVec y)) ∂stdG (Fin k))
    (c : ℝ) (x : Fin k → ℝ) :
    tiltOp a B F F' (fun _ => c) x = c := by
  unfold tiltOp
  rw [integral_mul_const, ← hs x, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
    one_mul]

private lemma tiltOp_add {a : ℝ} (B : Mat k) {F F' φ ψ : (Fin k → ℝ) → ℝ}
    (hF : Mild ∅ F) (hφ : Tame φ) (hψ : Tame ψ) (x : Fin k → ℝ) :
    tiltOp a B F F' (fun z => φ z + ψ z) x = tiltOp a B F F' φ x + tiltOp a B F F' ψ x := by
  unfold tiltOp
  have h1 : (fun y => Real.exp (a * F (x + B.mulVec y)) *
      (φ (x + B.mulVec y) + ψ (x + B.mulVec y))) =
      fun y => Real.exp (a * F (x + B.mulVec y)) * φ (x + B.mulVec y) +
        Real.exp (a * F (x + B.mulVec y)) * ψ (x + B.mulVec y) :=
    funext fun _ => mul_add _ _ _
  rw [h1, integral_add (integrable_tilt_mul B hF hφ x) (integrable_tilt_mul B hF hψ x), mul_add]

private lemma tiltOp_sub {a : ℝ} (B : Mat k) {F F' φ ψ : (Fin k → ℝ) → ℝ}
    (hF : Mild ∅ F) (hφ : Tame φ) (hψ : Tame ψ) (x : Fin k → ℝ) :
    tiltOp a B F F' (fun z => φ z - ψ z) x = tiltOp a B F F' φ x - tiltOp a B F F' ψ x := by
  unfold tiltOp
  have h1 : (fun y => Real.exp (a * F (x + B.mulVec y)) *
      (φ (x + B.mulVec y) - ψ (x + B.mulVec y))) =
      fun y => Real.exp (a * F (x + B.mulVec y)) * φ (x + B.mulVec y) -
        Real.exp (a * F (x + B.mulVec y)) * ψ (x + B.mulVec y) :=
    funext fun _ => mul_sub _ _ _
  rw [h1, integral_sub (integrable_tilt_mul B hF hφ x) (integrable_tilt_mul B hF hψ x), mul_sub]

private lemma tiltOp_const_mul {a : ℝ} (B : Mat k) {F F' φ : (Fin k → ℝ) → ℝ}
    (c : ℝ) (x : Fin k → ℝ) :
    tiltOp a B F F' (fun z => c * φ z) x = c * tiltOp a B F F' φ x := by
  unfold tiltOp
  have h1 : (fun y => Real.exp (a * F (x + B.mulVec y)) * (c * φ (x + B.mulVec y))) =
      fun y => c * (Real.exp (a * F (x + B.mulVec y)) * φ (x + B.mulVec y)) :=
    funext fun _ => by ring
  rw [h1, integral_const_mul]
  ring

private lemma tiltOp_sum {σ : Type} (S : Finset σ) {a : ℝ} (B : Mat k)
    {F F' : (Fin k → ℝ) → ℝ} {Φ : σ → (Fin k → ℝ) → ℝ}
    (hF : Mild ∅ F) (hΦ : ∀ i ∈ S, Tame (Φ i)) (x : Fin k → ℝ) :
    tiltOp a B F F' (fun z => ∑ i ∈ S, Φ i z) x = ∑ i ∈ S, tiltOp a B F F' (Φ i) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [tiltOp]
  | insert b t hb ih =>
    have hfun : (fun z => ∑ i ∈ insert b t, Φ i z) = fun z => Φ b z + ∑ i ∈ t, Φ i z :=
      funext fun z => Finset.sum_insert hb
    have ht : Tame (fun z => ∑ i ∈ t, Φ i z) :=
      Reg.sum t fun i hi => hΦ i (Finset.mem_insert_of_mem hi)
    rw [hfun, tiltOp_add B hF (hΦ b (Finset.mem_insert_self b t)) ht, Finset.sum_insert hb,
      ih fun i hi => hΦ i (Finset.mem_insert_of_mem hi)]

private lemma tiltOp_nonneg {a : ℝ} (B : Mat k) {F F' φ : (Fin k → ℝ) → ℝ}
    (hφ : ∀ z, 0 ≤ φ z) (x : Fin k → ℝ) :
    0 ≤ tiltOp a B F F' φ x := by
  unfold tiltOp
  exact mul_nonneg (Real.exp_pos _).le <|
    integral_nonneg fun y => mul_nonneg (Real.exp_pos _).le (hφ _)

private lemma tiltOp_mono {a : ℝ} (B : Mat k) {F F' φ ψ : (Fin k → ℝ) → ℝ}
    (hF : Mild ∅ F) (hφ : Tame φ) (hψ : Tame ψ) (hle : ∀ z, φ z ≤ ψ z) (x : Fin k → ℝ) :
    tiltOp a B F F' φ x ≤ tiltOp a B F F' ψ x := by
  unfold tiltOp
  exact mul_le_mul_of_nonneg_left
    (integral_mono (integrable_tilt_mul B hF hφ x) (integrable_tilt_mul B hF hψ x)
      fun y => mul_le_mul_of_nonneg_left (hle _) (Real.exp_pos _).le)
    (Real.exp_pos _).le

private lemma tiltOp_var_nonneg {a : ℝ} (B : Mat k) {F F' g : (Fin k → ℝ) → ℝ}
    (hF : Mild ∅ F) (hg : Tame g)
    (hs : ∀ x, Real.exp (a * F' x) =
      ∫ y, Real.exp (a * F (x + B.mulVec y)) ∂stdG (Fin k))
    (x : Fin k → ℝ) :
    0 ≤ tiltOp a B F F' (fun z => g z ^ 2) x - tiltOp a B F F' g x ^ 2 := by
  set m := tiltOp a B F F' g x
  have h1 : 0 ≤ tiltOp a B F F' (fun z => (g z - m) ^ 2) x :=
    tiltOp_nonneg B (fun z => sq_nonneg _) x
  have hexp : (fun z => (g z - m) ^ 2) =
      fun z => (g z ^ 2 - (2 * m) * g z) + m ^ 2 :=
    funext fun z => by ring
  have hg2 : Tame (fun z => g z ^ 2) := by
    have : (fun z => g z ^ 2) = fun z => g z * g z := funext fun z => sq (g z)
    rw [this]
    exact hg.mul hg
  rw [hexp, tiltOp_add B hF (hg2.sub (hg.const_mul (2 * m))) (reg_const (m ^ 2)),
    tiltOp_sub B hF hg2 (hg.const_mul (2 * m)), tiltOp_const_mul,
    tiltOp_const B hs (m ^ 2)] at h1
  change 0 ≤ tiltOp a B F F' (fun z => g z ^ 2) x - (2 * m) * m + m ^ 2 at h1
  have h2 : tiltOp a B F F' (fun z => g z ^ 2) x - (2 * m) * m + m ^ 2 =
      tiltOp a B F F' (fun z => g z ^ 2) x - m ^ 2 := by ring
  rw [h2] at h1
  exact h1

/-- The gradient is a tilted mean, and the Hessian is at least the tilted mean of the Hessian. -/
theorem step_bound {R a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (B : Mat k) {F F' : (Fin k → ℝ) → ℝ}
    (hF : HessBound R F) (hs : ∀ x, Real.exp (a * F' x) =
      ∫ y, Real.exp (a * F (x + B.mulVec y)) ∂stdG (Fin k)) :
    HessBound R F' ∧
    (∀ p x, pd p F' x = Real.exp (-(a * F' x)) *
      ∫ y, Real.exp (a * F (x + B.mulVec y)) * pd p F (x + B.mulVec y) ∂stdG (Fin k)) ∧
    ∀ e x, Real.exp (-(a * F' x)) *
      ∫ y, Real.exp (a * F (x + B.mulVec y)) * hessForm F e (x + B.mulVec y) ∂stdG (Fin k) ≤
        hessForm F' e x := by
  let G : (Fin k ⊕ Fin k → ℝ) → ℝ := fun u => a * F (shiftMap B u)
  have hF_shift : Mild ∅ (fun u => F (shiftMap B u)) := hF.mild.comp (mild_shiftMap_coord B)
  have hG_mild : Mild ∅ G := hF_shift.const_mul a
  have hb : ∀ β : Fin k, ∃ C, ∀ u, |pd (Sum.inr β) G u| ≤ C := fun β => by
    obtain ⟨C, hC⟩ := (hG_mild.2 (Sum.inr β)).grow
    exact ⟨C, fun u => by simpa using hC u⟩
  obtain ⟨_, hL_mild, hL_pd⟩ := mild_logIntegral (hG_mild.mono (Finset.empty_subset _)) hb
  let L : (Fin k → ℝ) → ℝ := fun x => Real.log (∫ y, Real.exp (G (Sum.elim x y)) ∂stdG (Fin k))
  have hs_G : ∀ x, ∫ y, Real.exp (G (Sum.elim x y)) ∂stdG (Fin k) = Real.exp (a * F' x) := fun x => by
    have hfun : (fun y => Real.exp (G (Sum.elim x y))) =
        fun y => Real.exp (a * F (x + B.mulVec y)) :=
      funext fun y => by simp only [G, shiftMap_elim]
    rw [hfun, ← hs x]
  have hF'_eq : F' = fun x => a⁻¹ * L x := by
    ext x
    simp only [L, hs_G x, Real.log_exp]
    rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  have hF'_mild : Mild ∅ F' := by
    rw [hF'_eq]
    exact hL_mild.const_mul a⁻¹
  have hG_pd : ∀ p u, pd (Sum.inl p) G u = a * pd p F (shiftMap B u) := fun p u => by
    change pd (Sum.inl p) (fun v => a * F (shiftMap B v)) u = _
    rw [pd_const_mul hF_shift.1, pd_inl_comp_shiftMap B hF.mild.1]
  have hgrad : ∀ p x, pd p F' x = tiltOp a B F F' (pd p F) x := fun p x => by
    have hpd : pd p F' x = a⁻¹ * pd p L x := by
      rw [hF'_eq]
      exact pd_const_mul hL_mild.1 a⁻¹ p x
    rw [hpd, hL_pd p x, hs_G x, ← Real.exp_neg]
    have hint :
        (∫ y, Real.exp (G (Sum.elim x y)) * pd (Sum.inl p) G (Sum.elim x y) ∂stdG (Fin k)) =
          a * ∫ y, Real.exp (a * F (x + B.mulVec y)) * pd p F (x + B.mulVec y) ∂stdG (Fin k) := by
      have hfun :
          (fun y => Real.exp (G (Sum.elim x y)) * pd (Sum.inl p) G (Sum.elim x y)) =
            fun y => a * (Real.exp (a * F (x + B.mulVec y)) * pd p F (x + B.mulVec y)) := by
        ext y
        rw [hG_pd p (Sum.elim x y)]
        simp only [G, shiftMap_elim]
        ring
      rw [hfun, integral_const_mul]
    rw [hint]
    unfold tiltOp
    have hmul : a⁻¹ * (Real.exp (-(a * F' x)) * (a *
        ∫ y, Real.exp (a * F (x + B.mulVec y)) * pd p F (x + B.mulVec y) ∂stdG (Fin k))) =
        (a⁻¹ * a) * (Real.exp (-(a * F' x)) *
        ∫ y, Real.exp (a * F (x + B.mulVec y)) * pd p F (x + B.mulVec y) ∂stdG (Fin k)) := by ring
    rw [hmul, inv_mul_cancel₀ ha.ne', one_mul]
  have hhess_pq : ∀ p q x, pd p (pd q F') x =
      tiltOp a B F F' (pd p (pd q F)) x +
        a * (tiltOp a B F F' (fun z => pd p F z * pd q F z) x - pd p F' x * pd q F' x) := by
    intro p q x
    let H : (Fin k ⊕ Fin k → ℝ) → ℝ := fun u => Real.exp (G u) * pd q F (shiftMap B u)
    let N : (Fin k → ℝ) → ℝ := fun x => ∫ y, H (Sum.elim x y) ∂stdG (Fin k)
    have hG_exp_tame : Tame (fun u => Real.exp (G u)) := hG_mild.exp_tame
    have hpdq_shift_tame : Tame (fun u => pd q F (shiftMap B u)) :=
      ((hF.mild.2 q).comp_bounded (mild_shiftMap_coord B)).mono (Finset.empty_subset _)
    have hH_tame : Tame H := hG_exp_tame.mul hpdq_shift_tame
    have hH_reg : Reg ((Finset.univ : Finset (Fin k)).disjSum Finset.univ) H := by
      rwa [univ_disjSum_univ]
    obtain ⟨hN_tame, hN_pd⟩ := reg_integral hH_reg
    have hN_eq : ∀ z, N z =
        ∫ y, Real.exp (a * F (z + B.mulVec y)) * pd q F (z + B.mulVec y) ∂stdG (Fin k) :=
      fun z => by
        simp only [N, H, G, shiftMap_elim]
    have hpdq_eq : pd q F' = fun z => Real.exp (-(a * F' z)) * N z := by
      ext z
      rw [hgrad q z, tiltOp, hN_eq z]
    have hneg_eq : (fun z => -(a * F' z)) = fun z => (-a) * F' z := funext fun _ => by ring
    have hneg_cd : ContDiff ℝ 1 (fun z => -(a * F' z)) := by
      rw [hneg_eq]
      exact contDiff_const.mul hF'_mild.1
    have hneg_pd : pd p (fun z => -(a * F' z)) x = (-a) * pd p F' x := by
      rw [hneg_eq]
      exact pd_const_mul hF'_mild.1 (-a) p x
    have hH_pd : ∀ u, pd (Sum.inl p) H u =
        Real.exp (G u) * pd p (pd q F) (shiftMap B u) +
          a * (Real.exp (G u) * (pd p F (shiftMap B u) * pd q F (shiftMap B u))) := fun u => by
      change pd (Sum.inl p) (fun v => Real.exp (G v) * pd q F (shiftMap B v)) u = _
      rw [pd_mul (hG_exp_tame.contDiff 1) (hpdq_shift_tame.contDiff 1),
        pd_exp hG_mild.1, hG_pd, pd_inl_comp_shiftMap B ((hF.mild.2 q).contDiff 1)]
      ring
    have hN_pd_x : pd p N x =
        (∫ y, Real.exp (a * F (x + B.mulVec y)) * pd p (pd q F) (x + B.mulVec y) ∂stdG (Fin k)) +
          a * ∫ y, Real.exp (a * F (x + B.mulVec y)) *
            (pd p F (x + B.mulVec y) * pd q F (x + B.mulVec y)) ∂stdG (Fin k) := by
      rw [hN_pd p x]
      have hfun : (fun y => pd (Sum.inl p) H (Sum.elim x y)) =
          fun y => Real.exp (a * F (x + B.mulVec y)) * pd p (pd q F) (x + B.mulVec y) +
            a * (Real.exp (a * F (x + B.mulVec y)) *
              (pd p F (x + B.mulVec y) * pd q F (x + B.mulVec y))) := by
        ext y
        rw [hH_pd (Sum.elim x y)]
        simp only [G, shiftMap_elim]
      have hint1 : Integrable
          (fun y => Real.exp (a * F (x + B.mulVec y)) * pd p (pd q F) (x + B.mulVec y))
          (stdG (Fin k)) :=
        integrable_tilt_mul B hF.mild (((hF.mild.2 q).pd p).mono (Finset.empty_subset _)) x
      have hint2 : Integrable
          (fun y => a * (Real.exp (a * F (x + B.mulVec y)) *
            (pd p F (x + B.mulVec y) * pd q F (x + B.mulVec y))))
          (stdG (Fin k)) :=
        (integrable_tilt_mul B hF.mild
          (((hF.mild.2 p).mono (Finset.empty_subset _)).mul
            ((hF.mild.2 q).mono (Finset.empty_subset _))) x).const_mul a
      rw [hfun, integral_add hint1 hint2, integral_const_mul]
    rw [hpdq_eq, pd_mul hneg_cd.exp (hN_tame.contDiff 1), pd_exp hneg_cd, hneg_pd, hN_pd_x]
    unfold tiltOp
    dsimp only [N]
    ring
  have hform : ∀ e x,
      gradForm F' e x = tiltOp a B F F' (gradForm F e) x ∧
      hessForm F' e x = tiltOp a B F F' (hessForm F e) x +
        a * (tiltOp a B F F' (fun z => gradForm F e z ^ 2) x -
          tiltOp a B F F' (gradForm F e) x ^ 2) := by
    intro e x
    have hgrad_e : gradForm F' e x = tiltOp a B F F' (gradForm F e) x := by
      unfold gradForm
      simp_rw [hgrad]
      have h1 : ∀ i : Fin k, e i * tiltOp a B F F' (pd i F) x =
          tiltOp a B F F' (fun z => e i * pd i F z) x :=
        fun i => (tiltOp_const_mul B (e i) x).symm
      simp_rw [h1]
      rw [← tiltOp_sum Finset.univ B hF.mild
        (fun i _ => ((hF.mild.2 i).mono (Finset.empty_subset _)).const_mul (e i)) x]
    refine ⟨hgrad_e, ?_⟩
    have hsplit : ∀ i j : Fin k,
        e i * e j * pd i (pd j F') x =
          e i * e j * tiltOp a B F F' (pd i (pd j F)) x +
            a * (e i * e j * tiltOp a B F F' (fun z => pd i F z * pd j F z) x -
              e i * e j * (pd i F' x * pd j F' x)) := fun i j => by
      rw [hhess_pq i j x]
      ring
    have hsum1 :
        ∑ i : Fin k, ∑ j : Fin k, e i * e j * tiltOp a B F F' (pd i (pd j F)) x =
          tiltOp a B F F' (hessForm F e) x := by
      have hinner : ∀ i : Fin k,
          ∑ j : Fin k, e i * e j * tiltOp a B F F' (pd i (pd j F)) x =
            tiltOp a B F F' (fun z => ∑ j : Fin k, e i * e j * pd i (pd j F) z) x := fun i => by
        have h1 : ∀ j : Fin k, e i * e j * tiltOp a B F F' (pd i (pd j F)) x =
            tiltOp a B F F' (fun z => e i * e j * pd i (pd j F) z) x :=
          fun j => (tiltOp_const_mul B (e i * e j) x).symm
        simp_rw [h1]
        rw [← tiltOp_sum Finset.univ B hF.mild
          (fun j _ => (((hF.mild.2 j).pd i).mono (Finset.empty_subset _)).const_mul (e i * e j)) x]
      simp_rw [hinner]
      rw [← tiltOp_sum Finset.univ B hF.mild
        (fun i _ => Reg.sum Finset.univ fun j _ =>
          (((hF.mild.2 j).pd i).mono (Finset.empty_subset _)).const_mul (e i * e j)) x]
      rfl
    have hsum2 :
        ∑ i : Fin k, ∑ j : Fin k, e i * e j * tiltOp a B F F' (fun z => pd i F z * pd j F z) x =
          tiltOp a B F F' (fun z => gradForm F e z ^ 2) x := by
      have hinner : ∀ i : Fin k,
          ∑ j : Fin k, e i * e j * tiltOp a B F F' (fun z => pd i F z * pd j F z) x =
            tiltOp a B F F' (fun z => ∑ j : Fin k, e i * e j * (pd i F z * pd j F z)) x :=
        fun i => by
          have h1 : ∀ j : Fin k,
              e i * e j * tiltOp a B F F' (fun z => pd i F z * pd j F z) x =
                tiltOp a B F F' (fun z => e i * e j * (pd i F z * pd j F z)) x :=
            fun j => (tiltOp_const_mul B (e i * e j) x).symm
          simp_rw [h1]
          rw [← tiltOp_sum Finset.univ B hF.mild
            (fun j _ => (((hF.mild.2 i).mono (Finset.empty_subset _)).mul
              ((hF.mild.2 j).mono (Finset.empty_subset _))).const_mul (e i * e j)) x]
      simp_rw [hinner]
      rw [← tiltOp_sum Finset.univ B hF.mild
        (fun i _ => Reg.sum Finset.univ fun j _ =>
          (((hF.mild.2 i).mono (Finset.empty_subset _)).mul
            ((hF.mild.2 j).mono (Finset.empty_subset _))).const_mul (e i * e j)) x]
      have hfun : (fun z => ∑ i : Fin k, ∑ j : Fin k, e i * e j * (pd i F z * pd j F z)) =
          fun z => gradForm F e z ^ 2 := by
        ext z
        unfold gradForm
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfun]
    have hsum3 :
        ∑ i : Fin k, ∑ j : Fin k, e i * e j * (pd i F' x * pd j F' x) =
          tiltOp a B F F' (gradForm F e) x ^ 2 := by
      rw [← hgrad_e]
      unfold gradForm
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    change ∑ i : Fin k, ∑ j : Fin k, e i * e j * pd i (pd j F') x = _
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    rw [hsum1, hsum2, hsum3]
  have hhess_ge : ∀ e x, tiltOp a B F F' (hessForm F e) x ≤ hessForm F' e x := fun e x => by
    have hg_tame : Tame (gradForm F e) :=
      Reg.sum Finset.univ fun i _ => ((hF.mild.2 i).mono (Finset.empty_subset _)).const_mul (e i)
    have hvar := tiltOp_var_nonneg B hF.mild hg_tame hs x
    have hfe := (hform e x).2
    have hprod : 0 ≤ a * (tiltOp a B F F' (fun z => gradForm F e z ^ 2) x -
        tiltOp a B F F' (gradForm F e) x ^ 2) := mul_nonneg ha.le hvar
    linarith
  refine ⟨⟨hF'_mild, ?_, ?_⟩, hgrad, hhess_ge⟩
  · intro e x
    exact (tiltOp_nonneg B (hF.lower e) x).trans (hhess_ge e x)
  · intro e x
    have hg_tame : Tame (gradForm F e) :=
      Reg.sum Finset.univ fun i _ => ((hF.mild.2 i).mono (Finset.empty_subset _)).const_mul (e i)
    have hg2_tame : Tame (fun z => gradForm F e z ^ 2) := by
      have : (fun z => gradForm F e z ^ 2) = fun z => gradForm F e z * gradForm F e z :=
        funext fun z => sq (gradForm F e z)
      rw [this]
      exact hg_tame.mul hg_tame
    have hH_tame : Tame (hessForm F e) :=
      Reg.sum Finset.univ fun i _ => Reg.sum Finset.univ fun j _ =>
        (((hF.mild.2 j).pd i).mono (Finset.empty_subset _)).const_mul (e i * e j)
    have hvar := tiltOp_var_nonneg B hF.mild hg_tame hs x
    have ⟨hge, hhe⟩ := hform e x
    have hav : a * (tiltOp a B F F' (fun z => gradForm F e z ^ 2) x -
        tiltOp a B F F' (gradForm F e) x ^ 2) ≤
        tiltOp a B F F' (fun z => gradForm F e z ^ 2) x -
          tiltOp a B F F' (gradForm F e) x ^ 2 := by
      simpa using mul_le_mul_of_nonneg_right ha' hvar
    have hle_tilt :
        tiltOp a B F F' (fun z => hessForm F e z + gradForm F e z ^ 2) x ≤
          tiltOp a B F F' (fun _ => R ^ 2 * ∑ i : Fin k, e i ^ 2) x :=
      tiltOp_mono B hF.mild (hH_tame.add hg2_tame) (reg_const _) (hF.upper e) x
    rw [tiltOp_add B hF.mild hH_tame hg2_tame, tiltOp_const B hs] at hle_tilt
    rw [hge, hhe]
    linarith

end SpinGlass
