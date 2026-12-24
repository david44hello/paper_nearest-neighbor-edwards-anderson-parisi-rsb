-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.RecDefs
public import SpinGlass.Proofs.RecGauss
public import SpinGlass.Proofs.VarDefs

/-! The recursion is smooth jointly in the position and in the parameter of a segment
of covariances and fields. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass
variable {k : ℕ}

/-- The covariances at the parameter `θ`. -/
def rotQ (Q₀ Q₁ : ℕ → Mat k) (θ : ℝ) (m : ℕ) : Mat k :=
  Real.cos θ ^ 2 • Q₀ m + Real.sin θ ^ 2 • Q₁ m
/-- The field at the parameter `θ`. -/
def rotH (h η : Vec k → ℝ) (θ : ℝ) (s : Vec k) : ℝ := h s + Real.sin θ ^ 2 * η s

private lemma contDiff_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ : Type*} (s : Finset τ) (g : τ → E → ℝ) (h : ∀ i ∈ s, ContDiff ℝ 1 (g i)) :
    ContDiff ℝ 1 (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const : ContDiff ℝ 1 (fun _ : E => (0 : ℝ)))
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, g i x) = fun x => g a x + ∑ i ∈ s, g i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma hasDerivAt_line_pd {σ : Type} [Fintype σ] [DecidableEq σ]
    {f : (σ → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (α : σ) (y : σ → ℝ) :
    HasDerivAt (fun r : ℝ => f (y + r • Pi.single α (1 : ℝ))) (pd α f y) 0 := by
  have h2 : HasDerivAt (fun r : ℝ => r • Pi.single α (1 : ℝ)) (Pi.single α (1 : ℝ)) 0 := by
    have h2' := (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single α (1 : ℝ) : σ → ℝ)
    rw [one_smul] at h2'
    exact h2'
  have hline : HasDerivAt (fun r : ℝ => y + r • Pi.single α (1 : ℝ)) (Pi.single α (1 : ℝ)) 0 :=
    h2.const_add y
  have hzero : y + (0 : ℝ) • Pi.single α (1 : ℝ) = y := by simp
  have hf' : HasFDerivAt f (fderiv ℝ f (y + (0 : ℝ) • Pi.single α (1 : ℝ)))
      (y + (0 : ℝ) • Pi.single α (1 : ℝ)) :=
    (hf.differentiable (by simp) _).hasFDerivAt
  have hcomp := hf'.comp_hasDerivAt 0 hline
  rw [hzero] at hcomp
  exact hcomp

private lemma pd_const {σ : Type} [Fintype σ] [DecidableEq σ] (c : ℝ) (α : σ) (y : σ → ℝ) :
    pd α (fun _ : σ → ℝ => c) y = 0 := by
  simp [pd, (hasFDerivAt_const c y).fderiv]

private lemma pd_const_mul {σ : Type} [Fintype σ] [DecidableEq σ] (c : ℝ) {f : (σ → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (α : σ) (y : σ → ℝ) :
    pd α (fun x => c * f x) y = c * pd α f y := by
  rw [pd_mul contDiff_const hf α y, pd_const]
  simp

private lemma pd_neg {σ : Type} [Fintype σ] [DecidableEq σ] {f : (σ → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (α : σ) (y : σ → ℝ) :
    pd α (fun x => -f x) y = -pd α f y := by
  have h : (fun x => -f x) = fun x => (-1 : ℝ) * f x := by ext x; ring
  rw [h, pd_const_mul (-1) hf α y]
  ring

private lemma pd_finset_sum {σ τ : Type} [Fintype σ] [DecidableEq σ]
    (s : Finset τ) (g : τ → (σ → ℝ) → ℝ) (hg : ∀ i ∈ s, ContDiff ℝ 1 (g i))
    (α : σ) (u : σ → ℝ) :
    pd α (fun y => ∑ i ∈ s, g i y) u = ∑ i ∈ s, pd α (g i) u := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [pd, (hasFDerivAt_const (0 : ℝ) u).fderiv]
  | insert a s ha ih =>
    have hfun : (fun y => ∑ i ∈ insert a s, g i y) = fun y => g a y + ∑ i ∈ s, g i y := by
      ext y; exact Finset.sum_insert ha
    rw [hfun, pd_add (hg a (Finset.mem_insert_self a s))
      (contDiff_finset_sum s g fun i hi => hg i (Finset.mem_insert_of_mem hi)) α u,
      ih fun i hi => hg i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma pd_div {σ : Type} [Fintype σ] [DecidableEq σ] {f g : (σ → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (h0 : ∀ x, g x ≠ 0) (α : σ) (y : σ → ℝ) :
    pd α (fun x => f x / g x) y = (pd α f y * g y - f y * pd α g y) / g y ^ 2 := by
  have hdiv : ContDiff ℝ 1 (fun x => f x / g x) := hf.div hg h0
  have h1 := hasDerivAt_line_pd hdiv α y
  have h2 := (hasDerivAt_line_pd hf α y).div (hasDerivAt_line_pd hg α y) (by simpa using h0 y)
  have heq := h1.unique h2
  have hzero : y + (0 : ℝ) • Pi.single α (1 : ℝ) = y := by simp
  rw [hzero] at heq
  exact heq

private lemma pd_log {σ : Type} [Fintype σ] [DecidableEq σ] {g : (σ → ℝ) → ℝ}
    (hg : ContDiff ℝ 1 g) (h0 : ∀ x, g x ≠ 0) (α : σ) (y : σ → ℝ) :
    pd α (fun x => Real.log (g x)) y = pd α g y / g y := by
  have h1 := hasDerivAt_line_pd (hg.log h0) α y
  have h2 := (hasDerivAt_line_pd hg α y).log (by simpa using h0 y)
  simpa using h1.unique h2

private lemma pd_comp {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) {l : ι → (κ → ℝ) → ℝ}
    (hl : ∀ α, ContDiff ℝ 1 (l α)) (β : κ) (y : κ → ℝ) :
    pd β (fun y => f (fun α => l α y)) y =
      ∑ α : ι, pd α f (fun α => l α y) * pd β (l α) y := by
  have hL : HasDerivAt (fun r : ℝ => fun α : ι => l α (y + r • Pi.single β (1 : ℝ)))
      (fun α : ι => pd β (l α) y) 0 :=
    hasDerivAt_pi.mpr fun α => hasDerivAt_line_pd (hl α) β y
  have hzero : (fun α : ι => l α (y + (0 : ℝ) • Pi.single β (1 : ℝ))) = fun α => l α y := by
    ext α; simp
  have hf' : HasFDerivAt f (fderiv ℝ f (fun α => l α (y + (0 : ℝ) • Pi.single β (1 : ℝ))))
      (fun α => l α (y + (0 : ℝ) • Pi.single β (1 : ℝ))) :=
    (hf.differentiable (by simp) _).hasFDerivAt
  have h1 : HasDerivAt (fun r : ℝ => f (fun α => l α (y + r • Pi.single β (1 : ℝ))))
      (fderiv ℝ f (fun α => l α y) (fun α => pd β (l α) y)) 0 := by
    have h1' := hf'.comp_hasDerivAt 0 hL
    rw [hzero] at h1'
    exact h1'
  have hcomp_cd : ContDiff ℝ 1 (fun y => f (fun α => l α y)) :=
    hf.comp (contDiff_pi.mpr hl)
  have h2 := hasDerivAt_line_pd hcomp_cd β y
  have heq : pd β (fun y => f (fun α => l α y)) y =
      fderiv ℝ f (fun α => l α y) (fun α => pd β (l α) y) := h2.unique h1
  rw [heq]
  have hvec : (fun α : ι => pd β (l α) y) = ∑ α : ι, pd β (l α) y • Pi.single α (1 : ℝ) := by
    ext α
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  rw [hvec, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

private lemma pd_sin_coord {σ : Type} [Fintype σ] [DecidableEq σ] (α β : σ) (y : σ → ℝ) :
    pd α (fun x : σ → ℝ => Real.sin (x β)) y = if α = β then Real.cos (y β) else 0 := by
  have hcoord : ContDiff ℝ 1 (fun x : σ → ℝ => x β) := (mild_coord β (W := ∅)).1
  have hsin : ContDiff ℝ 1 (fun x : σ → ℝ => Real.sin (x β)) := Real.contDiff_sin.comp hcoord
  have h1 := hasDerivAt_line_pd hsin α y
  have h2 := (hasDerivAt_line_pd hcoord α y).sin
  have heq := h1.unique h2
  have hzero : y + (0 : ℝ) • Pi.single α (1 : ℝ) = y := by simp
  rw [hzero] at heq
  rw [heq, pd_coord]
  split_ifs <;> simp

private lemma pd_cos_coord {σ : Type} [Fintype σ] [DecidableEq σ] (α β : σ) (y : σ → ℝ) :
    pd α (fun x : σ → ℝ => Real.cos (x β)) y = if α = β then -Real.sin (y β) else 0 := by
  have hcoord : ContDiff ℝ 1 (fun x : σ → ℝ => x β) := (mild_coord β (W := ∅)).1
  have hcos : ContDiff ℝ 1 (fun x : σ → ℝ => Real.cos (x β)) := Real.contDiff_cos.comp hcoord
  have h1 := hasDerivAt_line_pd hcos α y
  have h2 := (hasDerivAt_line_pd hcoord α y).cos
  have heq := h1.unique h2
  have hzero : y + (0 : ℝ) • Pi.single α (1 : ℝ) = y := by simp
  rw [hzero] at heq
  rw [heq, pd_coord]
  split_ifs <;> simp

private lemma grow_empty_of_bound {σ : Type} [Fintype σ] {f : (σ → ℝ) → ℝ}
    {M : ℝ} (hf : ∀ y, |f y| ≤ M) : Grow (∅ : Finset σ) f :=
  ⟨M, fun y => by simpa using hf y⟩

private lemma bound_of_grow_empty {σ : Type} [Fintype σ] {f : (σ → ℝ) → ℝ}
    (hf : Grow (∅ : Finset σ) f) : ∃ M : ℝ, ∀ y, |f y| ≤ M := by
  rcases hf with ⟨C, hC⟩
  exact ⟨C, fun y => by simpa using hC y⟩

private lemma grow_empty_neg {σ : Type} [Fintype σ] {f : (σ → ℝ) → ℝ}
    (hf : Grow (∅ : Finset σ) f) : Grow (∅ : Finset σ) (fun y => -f y) := by
  rcases bound_of_grow_empty hf with ⟨M, hM⟩
  exact grow_empty_of_bound fun y => by simpa [abs_neg] using hM y

private lemma grow_empty_add {σ : Type} [Fintype σ] {f g : (σ → ℝ) → ℝ}
    (hf : Grow (∅ : Finset σ) f) (hg : Grow (∅ : Finset σ) g) :
    Grow (∅ : Finset σ) (fun y => f y + g y) := by
  rcases bound_of_grow_empty hf with ⟨M₁, hM₁⟩
  rcases bound_of_grow_empty hg with ⟨M₂, hM₂⟩
  exact grow_empty_of_bound fun y =>
    (abs_add_le (f y) (g y)).trans (add_le_add (hM₁ y) (hM₂ y))

private lemma grow_empty_mul {σ : Type} [Fintype σ] {f g : (σ → ℝ) → ℝ}
    (hf : Grow (∅ : Finset σ) f) (hg : Grow (∅ : Finset σ) g) :
    Grow (∅ : Finset σ) (fun y => f y * g y) := by
  rcases bound_of_grow_empty hf with ⟨M₁, hM₁⟩
  rcases bound_of_grow_empty hg with ⟨M₂, hM₂⟩
  have hM₁_nn : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ 0)
  exact grow_empty_of_bound fun y => by
    rw [abs_mul]
    exact mul_le_mul (hM₁ y) (hM₂ y) (abs_nonneg _) hM₁_nn

private lemma regN_empty_of_succ {σ : Type} [Fintype σ] [DecidableEq σ] :
    ∀ {n : ℕ} {f : (σ → ℝ) → ℝ}, RegN (∅ : Finset σ) (n + 1) f → RegN (∅ : Finset σ) n f
  | 0, _, ⟨hcd, hg, _⟩ => ⟨hcd.continuous, hg⟩
  | _ + 1, _, ⟨hcd, hg, hpd⟩ => ⟨hcd, hg, fun α => regN_empty_of_succ (hpd α)⟩

private lemma regN_empty_neg {σ : Type} [Fintype σ] [DecidableEq σ] :
    ∀ {n : ℕ} {f : (σ → ℝ) → ℝ}, RegN (∅ : Finset σ) n f →
      RegN (∅ : Finset σ) n (fun y => -f y)
  | 0, _, ⟨hc, hg⟩ => ⟨hc.neg, grow_empty_neg hg⟩
  | _ + 1, f, ⟨hcd, hg, hpd⟩ => ⟨hcd.neg, grow_empty_neg hg, fun α => by
      have h : pd α (fun y => -f y) = fun y => -pd α f y := funext (pd_neg hcd α)
      rw [h]
      exact regN_empty_neg (hpd α)⟩

private lemma regN_empty_add {σ : Type} [Fintype σ] [DecidableEq σ] :
    ∀ {n : ℕ} {f g : (σ → ℝ) → ℝ}, RegN (∅ : Finset σ) n f → RegN (∅ : Finset σ) n g →
      RegN (∅ : Finset σ) n (fun y => f y + g y)
  | 0, _, _, ⟨hcf, hgf⟩, ⟨hcg, hgg⟩ => ⟨hcf.add hcg, grow_empty_add hgf hgg⟩
  | _ + 1, f, g, ⟨hcf, hgf, hpf⟩, ⟨hcg, hgg, hpg⟩ =>
      ⟨hcf.add hcg, grow_empty_add hgf hgg, fun α => by
        have h : pd α (fun y => f y + g y) = fun y => pd α f y + pd α g y :=
          funext (pd_add hcf hcg α)
        rw [h]
        exact regN_empty_add (hpf α) (hpg α)⟩

private lemma regN_empty_sub {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ}
    {f g : (σ → ℝ) → ℝ} (hf : RegN (∅ : Finset σ) n f) (hg : RegN (∅ : Finset σ) n g) :
    RegN (∅ : Finset σ) n (fun y => f y - g y) := by
  have h : (fun y => f y - g y) = fun y => f y + -g y := by ext y; ring
  rw [h]
  exact regN_empty_add hf (regN_empty_neg hg)

private lemma regN_empty_mul {σ : Type} [Fintype σ] [DecidableEq σ] :
    ∀ {n : ℕ} {f g : (σ → ℝ) → ℝ}, RegN (∅ : Finset σ) n f → RegN (∅ : Finset σ) n g →
      RegN (∅ : Finset σ) n (fun y => f y * g y)
  | 0, _, _, ⟨hcf, hgf⟩, ⟨hcg, hgg⟩ => ⟨hcf.mul hcg, grow_empty_mul hgf hgg⟩
  | _ + 1, f, g, hf, hg => by
      rcases hf with ⟨hcf, hgf, hpf⟩
      rcases hg with ⟨hcg, hgg, hpg⟩
      refine ⟨hcf.mul hcg, grow_empty_mul hgf hgg, fun α => ?_⟩
      have h : pd α (fun y => f y * g y) = fun y => pd α f y * g y + f y * pd α g y :=
        funext (pd_mul hcf hcg α)
      rw [h]
      exact regN_empty_add
        (regN_empty_mul (hpf α) (regN_empty_of_succ ⟨hcg, hgg, hpg⟩))
        (regN_empty_mul (regN_empty_of_succ ⟨hcf, hgf, hpf⟩) (hpg α))

private lemma regN_sin_cos_coord {ι : Type} [Fintype ι] [DecidableEq ι] (β : ι) :
    ∀ n, RegN (∅ : Finset ι) n (fun x : ι → ℝ => Real.sin (x β)) ∧
         RegN (∅ : Finset ι) n (fun x : ι → ℝ => Real.cos (x β))
  | 0 =>
    ⟨⟨(Real.contDiff_sin.comp (mild_coord β (W := ∅)).1).continuous,
      grow_empty_of_bound (M := 1) fun x => Real.abs_sin_le_one (x β)⟩,
     ⟨(Real.contDiff_cos.comp (mild_coord β (W := ∅)).1).continuous,
      grow_empty_of_bound (M := 1) fun x => Real.abs_cos_le_one (x β)⟩⟩
  | n + 1 => by
    obtain ⟨hsin, hcos⟩ := regN_sin_cos_coord β n
    refine ⟨⟨Real.contDiff_sin.comp (mild_coord β (W := ∅)).1,
        grow_empty_of_bound (M := 1) fun x => Real.abs_sin_le_one (x β), fun α => ?_⟩,
      ⟨Real.contDiff_cos.comp (mild_coord β (W := ∅)).1,
        grow_empty_of_bound (M := 1) fun x => Real.abs_cos_le_one (x β), fun α => ?_⟩⟩
    · have hpd : pd α (fun x : ι → ℝ => Real.sin (x β)) =
          fun x => if α = β then Real.cos (x β) else 0 := funext (pd_sin_coord α β)
      rw [hpd]
      by_cases h : α = β
      · simp [h, hcos]
      · simp [h, reg_const (W := (∅ : Finset ι)) (0 : ℝ) n]
    · have hpd : pd α (fun x : ι → ℝ => Real.cos (x β)) =
          fun x => if α = β then -Real.sin (x β) else 0 := funext (pd_cos_coord α β)
      rw [hpd]
      by_cases h : α = β
      · simp [h, regN_empty_neg hsin]
      · simp [h, reg_const (W := (∅ : Finset ι)) (0 : ℝ) n]

private lemma reg_sin_coord {ι : Type} [Fintype ι] [DecidableEq ι] (β : ι) :
    Reg (∅ : Finset ι) (fun x : ι → ℝ => Real.sin (x β)) :=
  fun n => (regN_sin_cos_coord β n).1

private lemma reg_cos_coord {ι : Type} [Fintype ι] [DecidableEq ι] (β : ι) :
    Reg (∅ : Finset ι) (fun x : ι → ℝ => Real.cos (x β)) :=
  fun n => (regN_sin_cos_coord β n).2

private def lse {σ : Type} [Fintype σ] (u : σ → ℝ) : ℝ :=
  Real.log (∑ t : σ, Real.exp (u t))

private def smWeight {σ : Type} [Fintype σ] (s : σ) (u : σ → ℝ) : ℝ :=
  Real.exp (u s) / ∑ t : σ, Real.exp (u t)

private lemma sum_exp_pos {σ : Type} [Fintype σ] [Nonempty σ] (u : σ → ℝ) :
    0 < ∑ t : σ, Real.exp (u t) :=
  Finset.sum_pos (fun t _ => Real.exp_pos (u t)) Finset.univ_nonempty

private lemma sum_exp_ne_zero {σ : Type} [Fintype σ] [Nonempty σ] (u : σ → ℝ) :
    ∑ t : σ, Real.exp (u t) ≠ 0 :=
  (sum_exp_pos u).ne'

private lemma contDiff_sum_exp {σ : Type} [Fintype σ] [DecidableEq σ] :
    ContDiff ℝ 1 (fun u : σ → ℝ => ∑ t : σ, Real.exp (u t)) :=
  contDiff_finset_sum Finset.univ _ fun t _ => ((mild_coord t (W := ∅)).exp_tame 1).1

private lemma contDiff_smWeight {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] (s : σ) :
    ContDiff ℝ 1 (smWeight s) :=
  ((mild_coord s (W := ∅)).exp_tame 1).1.div contDiff_sum_exp sum_exp_ne_zero

private lemma grow_smWeight {σ : Type} [Fintype σ] [Nonempty σ] (s : σ) :
    Grow (∅ : Finset σ) (smWeight s) := by
  refine grow_empty_of_bound (M := 1) fun u => ?_
  have hpos := sum_exp_pos u
  have hnn : 0 ≤ smWeight s u := div_nonneg (Real.exp_pos (u s)).le hpos.le
  rw [abs_of_nonneg hnn]
  exact (div_le_one hpos).mpr
    (Finset.single_le_sum (f := fun t => Real.exp (u t))
      (fun t _ => (Real.exp_pos (u t)).le) (Finset.mem_univ s))

private lemma pd_sum_exp {σ : Type} [Fintype σ] [DecidableEq σ] (t : σ) (u : σ → ℝ) :
    pd t (fun u : σ → ℝ => ∑ r : σ, Real.exp (u r)) u = Real.exp (u t) := by
  rw [pd_finset_sum Finset.univ _ fun r _ => ((mild_coord r (W := ∅)).exp_tame 1).1]
  rw [Finset.sum_eq_single t]
  · rw [pd_exp (mild_coord t (W := ∅)).1, pd_coord]
    simp
  · intro r _ hrt
    rw [pd_exp (mild_coord r (W := ∅)).1, pd_coord]
    simp [Ne.symm hrt]
  · intro ht
    exact absurd (Finset.mem_univ t) ht

private lemma pd_smWeight {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    (s t : σ) (u : σ → ℝ) :
    pd t (smWeight s) u = smWeight s u * ((if t = s then (1 : ℝ) else 0) - smWeight t u) := by
  have hnum : ContDiff ℝ 1 (fun u : σ → ℝ => Real.exp (u s)) :=
    ((mild_coord s (W := ∅)).exp_tame 1).1
  have hpd_num : pd t (fun u : σ → ℝ => Real.exp (u s)) u =
      Real.exp (u s) * (if t = s then 1 else 0) := by
    rw [pd_exp (mild_coord s (W := ∅)).1, pd_coord]
  have hne : ∑ r : σ, Real.exp (u r) ≠ 0 := sum_exp_ne_zero u
  change pd t (fun u : σ → ℝ => Real.exp (u s) / ∑ r : σ, Real.exp (u r)) u = _
  rw [pd_div hnum contDiff_sum_exp sum_exp_ne_zero t u, hpd_num, pd_sum_exp t u]
  simp only [smWeight]
  split_ifs <;> field_simp <;> ring

private lemma regN_smWeight {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] :
    ∀ n (s : σ), RegN (∅ : Finset σ) n (smWeight s)
  | 0, s => ⟨(contDiff_smWeight s).continuous, grow_smWeight s⟩
  | n + 1, s => by
    refine ⟨contDiff_smWeight s, grow_smWeight s, fun t => ?_⟩
    have hpd : pd t (smWeight s) =
        fun u => smWeight s u * ((if t = s then (1 : ℝ) else 0) - smWeight t u) :=
      funext (pd_smWeight s t)
    rw [hpd]
    exact regN_empty_mul (regN_smWeight n s)
      (regN_empty_sub (reg_const (W := (∅ : Finset σ)) (if t = s then (1 : ℝ) else 0) n)
        (regN_smWeight n t))

private lemma reg_smWeight {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] (s : σ) :
    Reg (∅ : Finset σ) (smWeight s) :=
  fun n => regN_smWeight n s

private lemma pd_lse {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    (t : σ) (u : σ → ℝ) : pd t lse u = smWeight t u := by
  change pd t (fun u : σ → ℝ => Real.log (∑ r : σ, Real.exp (u r))) u = _
  rw [pd_log contDiff_sum_exp sum_exp_ne_zero t u, pd_sum_exp t u]
  rfl

private lemma mild_lse {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] :
    Mild (∅ : Finset σ) (lse (σ := σ)) := by
  refine ⟨contDiff_sum_exp.log sum_exp_ne_zero, fun t => ?_⟩
  have hpd : pd t (lse (σ := σ)) = smWeight t := funext (pd_lse t)
  rw [hpd]
  exact reg_smWeight t

open scoped MatrixOrder in
private lemma exists_sq_of_posSemidef {Q : Mat k} (hQ : Q.PosSemidef) :
    ∃ B : Mat k, ∀ i j : Fin k, ∑ β : Fin k, B β i * B β j = Q i j := by
  have hQ0 : (0 : Mat k) ≤ Q := Matrix.nonneg_iff_posSemidef.mpr hQ
  let B : Mat k := CFC.sqrt Q
  have hB_mul : B * B = Q := CFC.sqrt_mul_sqrt_self Q hQ0
  have hB_psd : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)
  have hB_sym : ∀ i j : Fin k, B j i = B i j := fun i j => by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hB_psd.isHermitian i) j
  refine ⟨B, fun i j => ?_⟩
  have hij := congr_fun (congr_fun hB_mul i) j
  rw [← hij, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [hB_sym i β]

theorem terminal_mild (ν : FiniteLaw k) (h η : Vec k → ℝ) :
    Mild ∅ (fun x : Option (Fin k) → ℝ =>
      ν.terminal (rotH h η (x none)) (WithLp.toLp 2 fun i => x (some i))) := by
  classical
  rcases ν.nonempty with ⟨s₀, hs₀⟩
  haveI : Nonempty ↥ν.supp := ⟨⟨s₀, hs₀⟩⟩
  let l : ↥ν.supp → (Option (Fin k) → ℝ) → ℝ := fun s x =>
    h s.1 + Real.sin (x none) ^ 2 * η s.1 + ∑ i : Fin k, s.1 i * x (some i)
  have hsin2 : Mild (∅ : Finset (Option (Fin k))) (fun x => Real.sin (x none) ^ 2) := by
    have h := ((reg_sin_coord (ι := Option (Fin k)) none).mul
      (reg_sin_coord (ι := Option (Fin k)) none)).mild
    simpa [sq] using h
  have hl : ∀ s : ↥ν.supp, Mild (∅ : Finset (Option (Fin k))) (l s) := by
    intro s
    have h1 : Mild (∅ : Finset (Option (Fin k))) (fun _ => h s.1) := mild_const (h s.1)
    have h2 : Mild (∅ : Finset (Option (Fin k))) (fun x => Real.sin (x none) ^ 2 * η s.1) := by
      have h2' := hsin2.const_mul (η s.1)
      have heq : (fun x : Option (Fin k) → ℝ => η s.1 * Real.sin (x none) ^ 2) =
          fun x => Real.sin (x none) ^ 2 * η s.1 := by ext x; ring
      rwa [heq] at h2'
    have h3 : Mild (∅ : Finset (Option (Fin k))) (fun x => ∑ i : Fin k, s.1 i * x (some i)) :=
      Mild.sum Finset.univ fun i _ => (mild_coord (some i) (W := ∅)).const_mul (s.1 i)
    exact (h1.add h2).add h3
  have hfun : (fun x : Option (Fin k) → ℝ =>
      ν.terminal (rotH h η (x none)) (WithLp.toLp 2 fun i => x (some i))) =
      fun x => lse fun s : ↥ν.supp => l s x := by
    ext x
    simp only [FiniteLaw.terminal, rotH, lse, l]
    apply congr_arg Real.log
    rw [← Finset.sum_coe_sort ν.supp]
    refine Finset.sum_congr rfl fun s _ => ?_
    apply congr_arg Real.exp
    apply congr_arg ((h s.1 + Real.sin (x none) ^ 2 * η s.1) + ·)
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
    ring
  rw [hfun]
  exact (mild_lse (σ := ↥ν.supp)).comp hl

theorem logStep_mild {a : ℝ} (ha : 0 < a) {Q₀ Q₁ : Mat k} (h₀ : Q₀.PosSemidef)
    (h₁ : Q₁.PosSemidef) {F : (Option (Fin k) → ℝ) → ℝ} (hF : Mild ∅ F) :
    Mild ∅ (fun x : Option (Fin k) → ℝ =>
      logStep a (Real.cos (x none) ^ 2 • Q₀ + Real.sin (x none) ^ 2 • Q₁)
        (fun v => F (pt (x none) v.ofLp)) (WithLp.toLp 2 fun i => x (some i))) := by
  obtain ⟨B₀, hQ₀⟩ := exists_sq_of_posSemidef h₀
  obtain ⟨B₁, hQ₁⟩ := exists_sq_of_posSemidef h₁
  let M : ℝ → (Fin k ⊕ Fin k) → Fin k → ℝ := fun θ β i =>
    Sum.elim (fun j => Real.cos θ * B₀ j i) (fun j => Real.sin θ * B₁ j i) β
  have hM : ∀ θ i j, ∑ β : Fin k ⊕ Fin k, M θ β i * M θ β j =
      (Real.cos θ ^ 2 • Q₀ + Real.sin θ ^ 2 • Q₁) i j := by
    intro θ i j
    rw [Fintype.sum_sum_type]
    simp only [M, Sum.elim_inl, Sum.elim_inr]
    have hs₀ : ∑ β : Fin k, (Real.cos θ * B₀ β i) * (Real.cos θ * B₀ β j) =
        Real.cos θ ^ 2 * Q₀ i j := by
      rw [← hQ₀ i j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => by ring
    have hs₁ : ∑ β : Fin k, (Real.sin θ * B₁ β i) * (Real.sin θ * B₁ β j) =
        Real.sin θ ^ 2 * Q₁ i j := by
      rw [← hQ₁ i j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => by ring
    rw [hs₀, hs₁]
    simp [Matrix.add_apply, Matrix.smul_apply]
  let W : Finset (Option (Fin k) ⊕ (Fin k ⊕ Fin k)) :=
    (∅ : Finset (Option (Fin k))).disjSum Finset.univ
  let l : Option (Fin k) → (Option (Fin k) ⊕ (Fin k ⊕ Fin k) → ℝ) → ℝ := fun o z =>
    match o with
    | none => z (Sum.inl none)
    | some i => z (Sum.inl (some i)) +
        ((∑ β : Fin k, B₀ β i * (Real.cos (z (Sum.inl none)) * z (Sum.inr (Sum.inl β)))) +
         (∑ β : Fin k, B₁ β i * (Real.sin (z (Sum.inl none)) * z (Sum.inr (Sum.inr β)))))
  let Φ : (Option (Fin k) ⊕ (Fin k ⊕ Fin k) → ℝ) → ℝ :=
    fun z => a * F (fun o => l o z)
  have hcosW : Reg W (fun z : Option (Fin k) ⊕ (Fin k ⊕ Fin k) → ℝ =>
      Real.cos (z (Sum.inl none))) :=
    (reg_cos_coord (Sum.inl none)).mono (Finset.empty_subset W)
  have hsinW : Reg W (fun z : Option (Fin k) ⊕ (Fin k ⊕ Fin k) → ℝ =>
      Real.sin (z (Sum.inl none))) :=
    (reg_sin_coord (Sum.inl none)).mono (Finset.empty_subset W)
  have hl : ∀ o : Option (Fin k), Mild W (l o) := by
    intro o
    cases o with
    | none => exact mild_coord (Sum.inl none)
    | some i =>
      have h0 : Mild W (fun z => z (Sum.inl (some i))) := mild_coord (Sum.inl (some i))
      have hs₀ : Mild W (fun z => ∑ β : Fin k,
          B₀ β i * (Real.cos (z (Sum.inl none)) * z (Sum.inr (Sum.inl β)))) :=
        Mild.sum Finset.univ fun β _ =>
          (hcosW.mul (reg_coord (W := W) (α := Sum.inr (Sum.inl β)) (by simp [W]))).mild.const_mul
            (B₀ β i)
      have hs₁ : Mild W (fun z => ∑ β : Fin k,
          B₁ β i * (Real.sin (z (Sum.inl none)) * z (Sum.inr (Sum.inr β)))) :=
        Mild.sum Finset.univ fun β _ =>
          (hsinW.mul (reg_coord (W := W) (α := Sum.inr (Sum.inr β)) (by simp [W]))).mild.const_mul
            (B₁ β i)
      exact h0.add (hs₀.add hs₁)
  have hΦ : Mild W Φ := (hF.comp hl).const_mul a
  have hcd_cos : ContDiff ℝ 1 (fun z : Option (Fin k) ⊕ (Fin k ⊕ Fin k) → ℝ =>
      Real.cos (z (Sum.inl none))) := (hcosW 1).1
  have hcd_sin : ContDiff ℝ 1 (fun z : Option (Fin k) ⊕ (Fin k ⊕ Fin k) → ℝ =>
      Real.sin (z (Sum.inl none))) := (hsinW 1).1
  have hpd_l_bound : ∀ (γ : Fin k ⊕ Fin k) (o : Option (Fin k)),
      ∃ C : ℝ, ∀ z, |pd (Sum.inr γ) (l o) z| ≤ C := by
    intro γ o
    cases o with
    | none =>
      refine ⟨0, fun z => ?_⟩
      change |pd (Sum.inr γ) (fun z => z (Sum.inl none)) z| ≤ 0
      rw [pd_coord]
      simp
    | some i =>
      refine ⟨(∑ β : Fin k, |B₀ β i|) + ∑ β : Fin k, |B₁ β i|, fun z => ?_⟩
      have hprod₀_cd : ∀ β : Fin k, ContDiff ℝ 1 (fun z : Option (Fin k) ⊕ (Fin k ⊕ Fin k) → ℝ =>
          Real.cos (z (Sum.inl none)) * z (Sum.inr (Sum.inl β))) := fun β =>
        hcd_cos.mul (mild_coord (Sum.inr (Sum.inl β)) (W := W)).1
      have hprod₁_cd : ∀ β : Fin k, ContDiff ℝ 1 (fun z : Option (Fin k) ⊕ (Fin k ⊕ Fin k) → ℝ =>
          Real.sin (z (Sum.inl none)) * z (Sum.inr (Sum.inr β))) := fun β =>
        hcd_sin.mul (mild_coord (Sum.inr (Sum.inr β)) (W := W)).1
      have ht₀_cd : ∀ β : Fin k, ContDiff ℝ 1 (fun z : Option (Fin k) ⊕ (Fin k ⊕ Fin k) → ℝ =>
          B₀ β i * (Real.cos (z (Sum.inl none)) * z (Sum.inr (Sum.inl β)))) := fun β =>
        contDiff_const.mul (hprod₀_cd β)
      have ht₁_cd : ∀ β : Fin k, ContDiff ℝ 1 (fun z : Option (Fin k) ⊕ (Fin k ⊕ Fin k) → ℝ =>
          B₁ β i * (Real.sin (z (Sum.inl none)) * z (Sum.inr (Sum.inr β)))) := fun β =>
        contDiff_const.mul (hprod₁_cd β)
      have hs₀_cd := contDiff_finset_sum Finset.univ _ fun β _ => ht₀_cd β
      have hs₁_cd := contDiff_finset_sum Finset.univ _ fun β _ => ht₁_cd β
      have hs01_cd : ContDiff ℝ 1 (fun z : Option (Fin k) ⊕ (Fin k ⊕ Fin k) → ℝ =>
          (∑ β : Fin k, B₀ β i * (Real.cos (z (Sum.inl none)) * z (Sum.inr (Sum.inl β)))) +
          (∑ β : Fin k, B₁ β i * (Real.sin (z (Sum.inl none)) * z (Sum.inr (Sum.inr β))))) :=
        hs₀_cd.add hs₁_cd
      have hpd_eq : pd (Sum.inr γ) (l (some i)) z =
          (∑ β : Fin k, B₀ β i * (Real.cos (z (Sum.inl none)) *
            if γ = Sum.inl β then (1 : ℝ) else 0)) +
          (∑ β : Fin k, B₁ β i * (Real.sin (z (Sum.inl none)) *
            if γ = Sum.inr β then (1 : ℝ) else 0)) := by
        change pd (Sum.inr γ) (fun z => z (Sum.inl (some i)) +
          ((∑ β : Fin k, B₀ β i * (Real.cos (z (Sum.inl none)) * z (Sum.inr (Sum.inl β)))) +
           (∑ β : Fin k, B₁ β i * (Real.sin (z (Sum.inl none)) * z (Sum.inr (Sum.inr β)))))) z = _
        rw [pd_add (mild_coord (Sum.inl (some i)) (W := W)).1 hs01_cd,
          pd_coord, if_neg (by simp), zero_add, pd_add hs₀_cd hs₁_cd,
          pd_finset_sum Finset.univ _ fun β _ => ht₀_cd β,
          pd_finset_sum Finset.univ _ fun β _ => ht₁_cd β]
        apply congr_arg₂ (· + ·)
        · refine Finset.sum_congr rfl fun β _ => ?_
          rw [pd_const_mul (B₀ β i) (hprod₀_cd β),
            pd_mul hcd_cos (mild_coord (Sum.inr (Sum.inl β)) (W := W)).1,
            pd_cos_coord, pd_coord]
          simp
        · refine Finset.sum_congr rfl fun β _ => ?_
          rw [pd_const_mul (B₁ β i) (hprod₁_cd β),
            pd_mul hcd_sin (mild_coord (Sum.inr (Sum.inr β)) (W := W)).1,
            pd_sin_coord, pd_coord]
          simp
      rw [hpd_eq]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ => ?_)
        rw [abs_mul, abs_mul]
        have h1 : |Real.cos (z (Sum.inl none))| ≤ 1 := Real.abs_cos_le_one _
        have h2 : |if γ = Sum.inl β then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
        calc |B₀ β i| * (|Real.cos (z (Sum.inl none))| * |if γ = Sum.inl β then (1 : ℝ) else 0|)
            ≤ |B₀ β i| * (1 * 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one) (abs_nonneg _)
          _ = |B₀ β i| := by ring
      · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ => ?_)
        rw [abs_mul, abs_mul]
        have h1 : |Real.sin (z (Sum.inl none))| ≤ 1 := Real.abs_sin_le_one _
        have h2 : |if γ = Sum.inr β then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
        calc |B₁ β i| * (|Real.sin (z (Sum.inl none))| * |if γ = Sum.inr β then (1 : ℝ) else 0|)
            ≤ |B₁ β i| * (1 * 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one) (abs_nonneg _)
          _ = |B₁ β i| := by ring
  have hF_bd : ∀ o : Option (Fin k), ∃ M : ℝ, ∀ u, |pd o F u| ≤ M :=
    fun o => bound_of_grow_empty (hF.2 o).grow
  choose M_F hM_F using hF_bd
  have hb : ∀ γ : Fin k ⊕ Fin k, ∃ C : ℝ, ∀ z, |pd (Sum.inr γ) Φ z| ≤ C := by
    intro γ
    choose C hC using hpd_l_bound γ
    refine ⟨|a| * ∑ o : Option (Fin k), M_F o * C o, fun z => ?_⟩
    have hcomp_cd : ContDiff ℝ 1 (fun z => F (fun o => l o z)) := (hF.comp hl).1
    have hpdΦ : pd (Sum.inr γ) Φ z =
        a * ∑ o : Option (Fin k), pd o F (fun o' => l o' z) * pd (Sum.inr γ) (l o) z := by
      change pd (Sum.inr γ) (fun z => a * F (fun o => l o z)) z = _
      rw [pd_const_mul a hcomp_cd, pd_comp hF.1 (fun o => (hl o).1)]
    rw [hpdΦ, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg a)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun o _ => ?_)
    rw [abs_mul]
    have hM_nn : 0 ≤ M_F o := (abs_nonneg _).trans (hM_F o 0)
    exact mul_le_mul (hM_F o _) (hC o z) (abs_nonneg _) hM_nn
  have hfun : (fun x : Option (Fin k) → ℝ =>
      logStep a (Real.cos (x none) ^ 2 • Q₀ + Real.sin (x none) ^ 2 • Q₁)
        (fun v => F (pt (x none) v.ofLp)) (WithLp.toLp 2 fun i => x (some i))) =
      fun x => a⁻¹ * Real.log (∫ y, Real.exp (Φ (Sum.elim x y)) ∂stdG (Fin k ⊕ Fin k)) := by
    ext x
    simp only [logStep, if_neg ha.ne']
    apply congr_arg (a⁻¹ * ·)
    apply congr_arg Real.log
    have hcont_pt : Continuous (fun z : Vec k =>
        pt (x none) ((WithLp.toLp 2 fun i => x (some i)) + z).ofLp) := by
      refine continuous_pi fun o => ?_
      cases o with
      | none => exact continuous_const
      | some i =>
        have hproj : (fun z : Vec k =>
            pt (x none) ((WithLp.toLp 2 fun j => x (some j)) + z).ofLp (some i)) =
            fun z : Vec k =>
              x (some i) + inner ℝ (WithLp.toLp 2 (Pi.single i (1 : ℝ) : Fin k → ℝ)) z := by
          ext z
          change ((WithLp.toLp 2 fun j => x (some j)) + z).ofLp i = _
          have hadd : ((WithLp.toLp 2 fun j => x (some j)) + z).ofLp i =
              x (some i) + z.ofLp i := by simp
          rw [hadd]
          apply congr_arg (x (some i) + ·)
          rw [PiLp.inner_apply, Finset.sum_eq_single i]
          · simp
          · intro j _ hji
            simp [Pi.single_apply, hji, hji.symm]
          · intro hi
            exact absurd (Finset.mem_univ i) hi
        rw [hproj]
        exact continuous_const.add (continuous_const.inner continuous_id)
    have hcont : Continuous (fun z : Vec k =>
        Real.exp (a * F (pt (x none) ((WithLp.toLp 2 fun i => x (some i)) + z).ofLp))) :=
      Real.continuous_exp.comp (continuous_const.mul (hF.1.continuous.comp hcont_pt))
    rw [integral_gauss (M (x none)) (hM (x none)) hcont]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    apply congr_arg Real.exp
    dsimp only [Φ]
    apply congr_arg (a * ·)
    apply congr_arg F
    ext o
    cases o with
    | none =>
      dsimp only [pt, l]
      simp
    | some i =>
      change ((WithLp.toLp 2 fun j => x (some j)) +
          WithLp.toLp 2 (affine (M (x none)) 0 y)).ofLp i =
        x (some i) +
          ((∑ β : Fin k, B₀ β i * (Real.cos (x none) * y (Sum.inl β))) +
           (∑ β : Fin k, B₁ β i * (Real.sin (x none) * y (Sum.inr β))))
      have hadd : ((WithLp.toLp 2 fun j => x (some j)) +
          WithLp.toLp 2 (affine (M (x none)) 0 y)).ofLp i =
          x (some i) + affine (M (x none)) 0 y i := by simp
      rw [hadd]
      simp only [affine, Pi.zero_apply, zero_add]
      rw [Fintype.sum_sum_type]
      simp only [M, Sum.elim_inl, Sum.elim_inr]
      apply congr_arg (x (some i) + ·)
      apply congr_arg₂ (· + ·)
      · refine Finset.sum_congr rfl fun β _ => by ring
      · refine Finset.sum_congr rfl fun β _ => by ring
  rw [hfun]
  exact (mild_logIntegral hΦ hb).2.1.const_mul a⁻¹

theorem climb_mild (ν : FiniteLaw k) (h η : Vec k → ℝ) {a : ℕ → ℝ} {Q₀ Q₁ : ℕ → Mat k}
    (h₀ : ∀ m, (Q₀ m).PosSemidef) (h₁ : ∀ m, (Q₁ m).PosSemidef) (n m : ℕ)
    (ha : ∀ i, m ≤ i → i < m + n → 0 < a i) :
    Mild ∅ (fun x : Option (Fin k) → ℝ =>
      climb a (rotQ Q₀ Q₁ (x none)) (ν.terminal (rotH h η (x none))) n m
        (WithLp.toLp 2 fun i => x (some i))) := by
  induction n generalizing m with
  | zero => exact terminal_mild ν h η
  | succ n ih =>
    exact logStep_mild (ha m le_rfl (by omega)) (h₀ m) (h₁ m)
      (ih (m + 1) fun i h1 h2 => ha i (by omega) (by omega))

end SpinGlass
