-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.ChainTower

/-! Conditional expectations on coordinate prefixes. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass.Chain
variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] (X : Chain ι σ)
variable {b b' : Fn ι σ} {i j : ℕ}

private lemma pd_const (c : ℝ) (α : ι) (y : ι → ℝ) :
    pd α (fun _ : ι → ℝ => c) y = 0 := by
  have h : HasFDerivAt (fun _ : ι → ℝ => c) (0 : (ι → ℝ) →L[ℝ] ℝ) y := hasFDerivAt_const c y
  simp [pd, h.fderiv]

private lemma pd_const_mul {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (c : ℝ) (α : ι) (y : ι → ℝ) :
    pd α (fun y => c * f y) y = c * pd α f y := by
  rw [pd_mul contDiff_const hf, pd_const, zero_mul, zero_add]

private lemma pd_neg {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (α : ι) (y : ι → ℝ) :
    pd α (fun y => -f y) y = -pd α f y := by
  have h : (fun y => -f y) = (fun y => (-1 : ℝ) * f y) := by ext u; ring
  rw [h, pd_const_mul hf]
  ring

private lemma pd_sub {f g : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (α : ι) (y : ι → ℝ) :
    pd α (fun y => f y - g y) y = pd α f y - pd α g y := by
  have h : (fun y => f y - g y) = (fun y => f y + (-1 : ℝ) * g y) := by ext u; ring
  rw [h, pd_add hf (contDiff_const.mul hg), pd_const_mul hg]
  ring

private lemma pd_sum_aux {κ : Type*} (s : Finset κ) {F : κ → (ι → ℝ) → ℝ}
    (hF : ∀ k ∈ s, ContDiff ℝ 1 (F k)) (α : ι) (y : ι → ℝ) :
    ContDiff ℝ 1 (fun y => ∑ k ∈ s, F k y) ∧
    pd α (fun y => ∑ k ∈ s, F k y) y = ∑ k ∈ s, pd α (F k) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_⟩
    · simpa using (contDiff_const : ContDiff ℝ 1 fun _ : ι → ℝ => (0 : ℝ))
    · simpa using pd_const (0 : ℝ) α y
  | @insert k s hk ih =>
    have h1 : ContDiff ℝ 1 (F k) := hF k (Finset.mem_insert_self k s)
    obtain ⟨h2, h2pd⟩ := ih fun j hj => hF j (Finset.mem_insert_of_mem hj)
    have heq : (fun y => ∑ j ∈ insert k s, F j y) = (fun y => F k y + ∑ j ∈ s, F j y) := by
      ext u; exact Finset.sum_insert hk
    rw [heq]
    refine ⟨h1.add h2, ?_⟩
    rw [pd_add h1 h2, Finset.sum_insert hk, h2pd]

private lemma pd_eq_zero_of_line_const {f : (ι → ℝ) → ℝ} {α : ι} {y : ι → ℝ}
    (hf : ∀ t : ℝ, f (y + t • Pi.single α (1 : ℝ)) = f y) :
    pd α f y = 0 := by
  by_cases hd : DifferentiableAt ℝ f y
  · have hγ : HasDerivAt (fun t : ℝ => y + t • Pi.single α (1 : ℝ)) (Pi.single α (1 : ℝ)) 0 := by
      simpa [one_smul] using
        HasDerivAt.const_add y ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single α (1 : ℝ)))
    have hf' : HasFDerivAt f (fderiv ℝ f y) (y + (0 : ℝ) • Pi.single α (1 : ℝ)) := by
      simpa using hd.hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ => f (y + t • Pi.single α (1 : ℝ)))
        (fderiv ℝ f y (Pi.single α (1 : ℝ))) 0 :=
      hf'.comp_hasDerivAt 0 hγ
    have hconst : HasDerivAt (fun t : ℝ => f (y + t • Pi.single α (1 : ℝ))) 0 0 := by
      simpa only [hf] using hasDerivAt_const (0 : ℝ) (f y)
    exact hcomp.unique hconst
  · simp [pd, fderiv_zero_of_not_differentiableAt hd]

private def spliceMat (i : ℕ) : (ι ⊕ ι) → ι → ℝ
  | Sum.inl δ, γ => if X.lev γ ≤ i ∧ δ = γ then 1 else 0
  | Sum.inr δ, γ => if ¬X.lev γ ≤ i ∧ δ = γ then 1 else 0

private lemma affine_spliceMat (i : ℕ) (y z : ι → ℝ) :
    affine (X.spliceMat i) 0 (Sum.elim y z) = X.splice i y z := by
  ext γ
  simp only [affine, Pi.zero_apply, zero_add, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    spliceMat, splice]
  by_cases hγ : X.lev γ ≤ i <;> simp [hγ, ite_mul]

private lemma pd_splice_integral {f : (ι → ℝ) → ℝ} (hf : Tame f) (α : ι) (hα : X.lev α ≤ i) :
    Tame (fun y => ∫ z, f (X.splice i y z) ∂stdG ι) ∧
    ∀ y, pd α (fun y => ∫ z, f (X.splice i y z) ∂stdG ι) y =
      ∫ z, pd α f (X.splice i y z) ∂stdG ι := by
  let F : (ι ⊕ ι → ℝ) → ℝ := fun u => f (affine (X.spliceMat i) 0 u)
  have hF_tame : Tame F := hf.comp_affine (X.spliceMat i) 0
  have huniv : (Finset.univ : Finset ι).disjSum (Finset.univ : Finset ι) = Finset.univ := by
    ext x; cases x <;> simp
  have hF_reg : Reg ((Finset.univ : Finset ι).disjSum Finset.univ) F := by
    rwa [huniv]
  obtain ⟨hreg, hpd⟩ := reg_integral hF_reg
  have heq : (fun y => ∫ z, F (Sum.elim y z) ∂stdG ι) =
      (fun y => ∫ z, f (X.splice i y z) ∂stdG ι) := by
    ext y
    congr 1
    ext z
    exact congrArg f (X.affine_spliceMat i y z)
  rw [heq] at hreg hpd
  refine ⟨hreg, fun y => ?_⟩
  rw [hpd α y]
  congr 1
  ext z
  dsimp only [F]
  rw [pd_comp_affine (hf.contDiff 1) (X.spliceMat i) 0 (Sum.inl α) (Sum.elim y z)]
  have hcond : ∀ γ : ι, (X.lev γ ≤ i ∧ α = γ) ↔ α = γ :=
    fun γ => ⟨fun h => h.2, fun h => ⟨h ▸ hα, h⟩⟩
  simp [spliceMat, hcond, ite_mul, X.affine_spliceMat i y z]

private lemma cond_neg (i : ℕ) (b : Fn ι σ) (y : ι → ℝ) :
    X.cond i (fun s u => -b s u) y = -X.cond i b y := by
  simp [cond, mul_neg, integral_neg, Finset.sum_neg_distrib]

private lemma pd_p (α β : ι) (s : σ) (y : ι → ℝ) :
    pd α (X.p β s) y = -X.H α β y := by
  have hJ : X.J s = fun u => (X.base s + ∑ γ : ι, X.slope s γ * u γ) -
      ∑ k ∈ Finset.range X.L, X.c k * X.g k u := by
    ext u
    simpa [c] using X.J_eq s u
  have hlin_aux : ∀ u, ContDiff ℝ 1 (fun v : ι → ℝ => ∑ γ : ι, X.slope s γ * v γ) ∧
      pd β (fun v : ι → ℝ => ∑ γ : ι, X.slope s γ * v γ) u =
        ∑ γ : ι, pd β (fun v : ι → ℝ => X.slope s γ * v γ) u := fun u =>
    pd_sum_aux (Finset.univ : Finset ι)
      (F := fun γ v => X.slope s γ * v γ)
      (fun γ _ => ((mild_coord (W := (∅ : Finset ι)) γ).const_mul (X.slope s γ)).contDiff 1) β u
  have hg_aux : ∀ u, ContDiff ℝ 1 (fun v : ι → ℝ => ∑ k ∈ Finset.range X.L, X.c k * X.g k v) ∧
      pd β (fun v : ι → ℝ => ∑ k ∈ Finset.range X.L, X.c k * X.g k v) u =
        ∑ k ∈ Finset.range X.L, pd β (fun v : ι → ℝ => X.c k * X.g k v) u := fun u =>
    pd_sum_aux (Finset.range X.L)
      (F := fun k v => X.c k * X.g k v)
      (fun k hk => ((X.mild k (Finset.mem_range.mp hk)).const_mul (X.c k)).contDiff 1) β u
  have hp_eq : X.p β s = fun u => X.slope s β -
      ∑ k ∈ Finset.range X.L, X.c k * pd β (X.g k) u := by
    ext u
    change pd β (X.J s) u = _
    rw [hJ]
    have h1 : ContDiff ℝ 1 (fun v : ι → ℝ => X.base s + ∑ γ : ι, X.slope s γ * v γ) :=
      contDiff_const.add (hlin_aux u).1
    rw [pd_sub h1 (hg_aux u).1, pd_add contDiff_const (hlin_aux u).1, pd_const, zero_add,
      (hlin_aux u).2, (hg_aux u).2]
    have hlin_val : ∑ γ : ι, pd β (fun v : ι → ℝ => X.slope s γ * v γ) u = X.slope s β := by
      have hterm : ∀ γ : ι, pd β (fun v : ι → ℝ => X.slope s γ * v γ) u =
          if β = γ then X.slope s γ else 0 := by
        intro γ
        rw [pd_const_mul ((mild_coord (W := (∅ : Finset ι)) γ).contDiff 1), pd_coord]
        split_ifs <;> ring
      simp [hterm]
    have hg_val : ∑ k ∈ Finset.range X.L, pd β (fun v : ι → ℝ => X.c k * X.g k v) u =
        ∑ k ∈ Finset.range X.L, X.c k * pd β (X.g k) u := by
      refine Finset.sum_congr rfl fun k hk => ?_
      exact pd_const_mul ((X.mild k (Finset.mem_range.mp hk)).contDiff 1) (X.c k) β u
    rw [hlin_val, hg_val]
  rw [hp_eq]
  have hB_aux := pd_sum_aux (Finset.range X.L)
    (F := fun k v => X.c k * pd β (X.g k) v)
    (fun k hk => (((X.mild k (Finset.mem_range.mp hk)).2 β).const_mul (X.c k)).contDiff 1) α y
  rw [pd_sub contDiff_const hB_aux.1, pd_const, zero_sub, hB_aux.2]
  unfold H B
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  exact pd_const_mul (((X.mild k (Finset.mem_range.mp hk)).2 β).contDiff 1) (X.c k) α y

/-- `D (E_i b) = E_i D b + Cov_i (b, p)` on the prefix. -/
theorem pd_cond (hi : i < X.L) (hb : TameS b) (α : ι) (hα : X.lev α ≤ i) (y : ι → ℝ) :
    pd α (X.cond i b) y = X.cond i (fun s => pd α (b s)) y +
      X.cond i (fun s y => b s y * X.p α s y) y - X.cond i b y * pd α (X.g i) y := by
  let I : σ → (ι → ℝ) → ℝ := fun s y =>
    ∫ z, Real.exp (X.J s (X.splice i y z)) * b s (X.splice i y z) ∂stdG ι
  have hI : ∀ s : σ, Tame (I s) ∧
      ∀ u, pd α (I s) u = ∫ z, Real.exp (X.J s (X.splice i u z)) *
        (pd α (b s) (X.splice i u z) + b s (X.splice i u z) * X.p α s (X.splice i u z)) ∂stdG ι := by
    intro s
    have hf : Tame (fun u => Real.exp (X.J s u) * b s u) :=
      (X.mild_J s).exp_tame.mul (hb s)
    obtain ⟨hreg, hpd⟩ := X.pd_splice_integral hf α hα
    refine ⟨hreg, fun u => ?_⟩
    rw [hpd u]
    congr 1
    ext z
    have hJ1 : ContDiff ℝ 1 (X.J s) := (X.mild_J s).contDiff 1
    have hexp1 : ContDiff ℝ 1 (fun v => Real.exp (X.J s v)) := (X.mild_J s).exp_tame.contDiff 1
    have hb1 : ContDiff ℝ 1 (b s) := (hb s).contDiff 1
    rw [pd_mul hexp1 hb1, pd_exp hJ1]
    change (Real.exp (X.J s (X.splice i u z)) * X.p α s (X.splice i u z)) * b s (X.splice i u z) +
      Real.exp (X.J s (X.splice i u z)) * pd α (b s) (X.splice i u z) = _
    ring
  have hN_aux := pd_sum_aux (Finset.univ : Finset σ) (F := I) (fun s _ => (hI s).1.contDiff 1) α y
  have hN1 : ContDiff ℝ 1 (fun u => ∑ s : σ, I s u) := hN_aux.1
  have hNpd : pd α (fun u => ∑ s : σ, I s u) y =
      ∑ s : σ, ∫ z, Real.exp (X.J s (X.splice i y z)) *
        (pd α (b s) (X.splice i y z) + b s (X.splice i y z) * X.p α s (X.splice i y z)) ∂stdG ι := by
    rw [hN_aux.2]
    exact Finset.sum_congr rfl fun s _ => (hI s).2 y
  have hneg_eq : (fun u => -X.g i u) = (fun u => (-1 : ℝ) * X.g i u) := by ext u; ring
  have hneg1 : ContDiff ℝ 1 (fun u => -X.g i u) := by
    rw [hneg_eq]; exact ((X.mild i hi).const_mul (-1)).contDiff 1
  have hexpg_eq : (fun u => Real.exp (-X.g i u)) = fun u => Real.exp ((-1 : ℝ) * X.g i u) := by
    ext u; congr 1; ring
  have hexpg1 : ContDiff ℝ 1 (fun u => Real.exp (-X.g i u)) := by
    rw [hexpg_eq]; exact ((X.mild i hi).const_mul (-1)).exp_tame.contDiff 1
  have hcond_eq : X.cond i b = fun u => Real.exp (-X.g i u) * ∑ s : σ, I s u := rfl
  rw [hcond_eq, pd_mul hexpg1 hN1, pd_exp hneg1, pd_neg ((X.mild i hi).contDiff 1), hNpd]
  have hsplit : Real.exp (-X.g i y) *
      ∑ s : σ, ∫ z, Real.exp (X.J s (X.splice i y z)) *
        (pd α (b s) (X.splice i y z) + b s (X.splice i y z) * X.p α s (X.splice i y z)) ∂stdG ι =
      X.cond i (fun s => pd α (b s)) y + X.cond i (fun s u => b s u * X.p α s u) y := by
    exact X.cond_add (i := i) (fun s => (hb s).pd α) (fun s => (hb s).mul (X.tame_p α s)) y
  rw [hsplit]
  change (Real.exp (-X.g i y) * -pd α (X.g i) y) * ∑ s : σ, I s y +
    (X.cond i (fun s => pd α (b s)) y + X.cond i (fun s u => b s u * X.p α s u) y) =
    X.cond i (fun s => pd α (b s)) y + X.cond i (fun s u => b s u * X.p α s u) y -
    (Real.exp (-X.g i y) * ∑ s : σ, I s y) * pd α (X.g i) y
  ring

theorem pd_cond_later (hi : i < X.L) (b : Fn ι σ) (α : ι) (hα : i < X.lev α) (y : ι → ℝ) :
    pd α (X.cond i b) y = 0 := by
  refine pd_eq_zero_of_line_const fun t => X.cond_prefix hi b _ y fun β hβ => ?_
  have hne : β ≠ α := fun h => by subst h; omega
  simp [Pi.single_eq_of_ne hne]

theorem pd_g_later (hi : i < X.L) (α : ι) (hα : i < X.lev α) (y : ι → ℝ) :
    pd α (X.g i) y = 0 := by
  refine pd_eq_zero_of_line_const fun t => X.prefix_only i hi _ y fun β hβ => ?_
  have hne : β ≠ α := fun h => by subst h; omega
  simp [Pi.single_eq_of_ne hne]

/-- The score of the prefix is the conditional expectation of the score. -/
theorem cond_score (hi : i < X.L) (α : ι) (hα : X.lev α ≤ i) (y : ι → ℝ) :
    X.cond i (X.p α) y = pd α (X.g i) y := by
  have h := X.pd_cond hi (b := fun _ _ => 1) (fun _ => reg_const 1) α hα y
  have h1 : X.cond i (fun _ _ => 1) = fun _ => 1 := funext (X.cond_one hi)
  have h0 : (fun _ : σ => pd α (fun _ : ι → ℝ => (1 : ℝ))) = fun _ _ => 0 := by
    ext _ u; exact pd_const 1 α u
  have hc0 : X.cond i (fun _ _ => 0) y = 0 := by simp [cond]
  rw [h1, pd_const, h0, hc0] at h
  simp only [one_mul, zero_add] at h
  change 0 = X.cond i (X.p α) y - pd α (X.g i) y at h
  linarith

/-- `Cov_i (p) = B_i + P_i H`. -/
theorem cond_score_cov (hi : i < X.L) (α β : ι) (hα : X.lev α ≤ i) (hβ : X.lev β ≤ i)
    (y : ι → ℝ) :
    X.cond i (fun s y => X.p α s y * X.p β s y) y - pd α (X.g i) y * pd β (X.g i) y =
      X.B i α β y + X.cond i (fun _ => X.H α β) y := by
  have h := X.pd_cond hi (X.tame_p β) α hα y
  have hscoreβ : X.cond i (X.p β) = pd β (X.g i) := funext (X.cond_score hi β hβ)
  have hpd_p : (fun s => pd α (X.p β s)) = fun _ u => -X.H α β u := by
    ext s u; exact X.pd_p α β s u
  have hcomm : (fun s u => X.p β s u * X.p α s u) = fun s u => X.p α s u * X.p β s u := by
    ext s u; ring
  rw [hscoreβ, hpd_p, X.cond_neg i (fun _ => X.H α β) y, hcomm,
    mul_comm (pd β (X.g i) y) (pd α (X.g i) y)] at h
  change X.B i α β y = -X.cond i (fun _ => X.H α β) y +
    X.cond i (fun s u => X.p α s u * X.p β s u) y - pd α (X.g i) y * pd β (X.g i) y at h
  linarith

end SpinGlass.Chain
