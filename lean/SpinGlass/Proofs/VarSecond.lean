-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.VarScore
public import SpinGlass.Proofs.VarDual

/-! The two derivatives of the value along a segment of covariances and fields. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass.Flow
variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] (Y : Flow ι σ)

private lemma hasDerivAt_finset_sum {τ : Type} (s : Finset τ) {f : τ → ℝ → ℝ}
    {f' : τ → ℝ} {θ : ℝ} (h : ∀ k ∈ s, HasDerivAt (f k) (f' k) θ) :
    HasDerivAt (fun t => ∑ k ∈ s, f k t) (∑ k ∈ s, f' k) θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const θ (0 : ℝ)
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

private lemma pd_const {κ : Type} [Fintype κ] [DecidableEq κ] (c : ℝ) (α : κ) (x : κ → ℝ) :
    pd α (fun _ => c) x = 0 := by
  simp [pd, (hasFDerivAt_const c x).fderiv]

private lemma pd_const_mul {κ : Type} [Fintype κ] [DecidableEq κ] {f : (κ → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (c : ℝ) (α : κ) (x : κ → ℝ) :
    pd α (fun x => c * f x) x = c * pd α f x := by
  rw [pd_mul contDiff_const hf, pd_const, zero_mul, zero_add]

private lemma pd_sub {κ : Type} [Fintype κ] [DecidableEq κ] {f g : (κ → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (α : κ) (x : κ → ℝ) :
    pd α (fun x => f x - g x) x = pd α f x - pd α g x := by
  have h : (fun x => f x - g x) = fun x => f x + (-1 : ℝ) * g x := by ext x; ring
  rw [h, pd_add hf (contDiff_const.mul hg), pd_const_mul hg]
  ring

private lemma contDiff_sum {κ τ : Type} [Fintype κ] [DecidableEq κ] (s : Finset τ)
    {F : τ → (κ → ℝ) → ℝ} (hF : ∀ k ∈ s, ContDiff ℝ 1 (F k)) :
    ContDiff ℝ 1 (fun x => ∑ k ∈ s, F k x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun k hk => hF k (Finset.mem_insert_of_mem hk))

private lemma pd_sum {κ τ : Type} [Fintype κ] [DecidableEq κ] (s : Finset τ)
    {F : τ → (κ → ℝ) → ℝ} (hF : ∀ k ∈ s, ContDiff ℝ 1 (F k)) (α : κ) (x : κ → ℝ) :
    pd α (fun x => ∑ k ∈ s, F k x) x = ∑ k ∈ s, pd α (F k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pd_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [pd_add (hF a (Finset.mem_insert_self a s))
      (contDiff_sum s fun k hk => hF k (Finset.mem_insert_of_mem hk)),
      ih fun k hk => hF k (Finset.mem_insert_of_mem hk)]

private lemma hasDerivAt_line {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 1 F) (α : ι) (y : ι → ℝ) :
    HasDerivAt (fun t : ℝ => F (y + t • Pi.single α (1 : ℝ))) (pd α F y) 0 := by
  let e : ι → ℝ := Pi.single α (1 : ℝ)
  have hline : HasDerivAt (fun t : ℝ => y + t • e) e 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • e) ((1 : ℝ) • e) 0 :=
      (hasDerivAt_id' (0 : ℝ)).smul_const e
    have h2 := (hasDerivAt_const (0 : ℝ) y).add h1
    have hfun : ((fun _ : ℝ => y) + fun t : ℝ => t • e) = fun t : ℝ => y + t • e := by
      ext t β; simp
    rw [hfun, zero_add, one_smul] at h2
    exact h2
  have h0 : y + (0 : ℝ) • e = y := by simp
  have hdiff : HasFDerivAt F (fderiv ℝ F y) (y + (0 : ℝ) • e) := by
    rw [h0]
    exact (hF.differentiable (by simp) y).hasFDerivAt
  exact hdiff.comp_hasDerivAt 0 hline

private lemma pd_prefix {X : Chain ι σ} {i : ℕ} {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 1 F)
    (hpre : ∀ y z, (∀ α, X.lev α ≤ i → y α = z α) → F y = F z)
    (α : ι) {y z : ι → ℝ} (hyz : ∀ γ, X.lev γ ≤ i → y γ = z γ) :
    pd α F y = pd α F z := by
  have heq : (fun t : ℝ => F (y + t • Pi.single α (1 : ℝ))) =
      fun t : ℝ => F (z + t • Pi.single α (1 : ℝ)) := by
    ext t
    refine hpre _ _ fun γ hγ => ?_
    simp [hyz γ hγ]
  exact (hasDerivAt_line hF α y).unique (by rw [heq]; exact hasDerivAt_line hF α z)

private lemma pd_eq_zero_of_prefix {X : Chain ι σ} {i : ℕ} {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 1 F)
    (hpre : ∀ y z, (∀ α, X.lev α ≤ i → y α = z α) → F y = F z)
    {α : ι} (hα : i < X.lev α) (y : ι → ℝ) :
    pd α F y = 0 := by
  have hconst : (fun t : ℝ => F (y + t • Pi.single α (1 : ℝ))) = fun _ => F y := by
    ext t
    refine hpre _ _ fun γ hγ => ?_
    have hne : γ ≠ α := fun h => by subst h; exact Nat.not_lt_of_ge hγ hα
    simp [Pi.single_eq_of_ne hne]
  exact (hasDerivAt_line hF α y).unique (by rw [hconst]; exact hasDerivAt_const 0 (F y))

private lemma E_congr {X : Chain ι σ} {f g : Chain.Fn ι σ} (h : ∀ s y, f s y = g s y) :
    X.E f = X.E g := by
  have hfg : f = g := funext fun s => funext fun y => h s y
  rw [hfg]

private lemma E_const {X : Chain ι σ} (c : ℝ) : X.E (fun _ _ => c) = c := by
  simp only [Chain.E]
  have h : ∀ s, ∫ y, Real.exp (X.J s y) * c ∂stdG ι = (∫ y, Real.exp (X.J s y) ∂stdG ι) * c :=
    fun s => integral_mul_const c _
  simp_rw [h, ← Finset.sum_mul, X.total, one_mul]

private lemma E_add {X : Chain ι σ} {f g : Chain.Fn ι σ}
    (hf : Chain.TameS f) (hg : Chain.TameS g) :
    X.E (fun s y => f s y + g s y) = X.E f + X.E g := by
  simp only [Chain.E]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp_rw [mul_add]
  exact integral_add (X.integrable_E hf s) (X.integrable_E hg s)

private lemma E_sub {X : Chain ι σ} {f g : Chain.Fn ι σ}
    (hf : Chain.TameS f) (hg : Chain.TameS g) :
    X.E (fun s y => f s y - g s y) = X.E f - X.E g := by
  simp only [Chain.E]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp_rw [mul_sub]
  exact integral_sub (X.integrable_E hf s) (X.integrable_E hg s)

private lemma E_const_mul {X : Chain ι σ} (c : ℝ) (f : Chain.Fn ι σ) :
    X.E (fun s y => c * f s y) = c * X.E f := by
  simp only [Chain.E, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : (fun y => Real.exp (X.J s y) * (c * f s y)) =
      fun y => c * (Real.exp (X.J s y) * f s y) := by
    ext y; ring
  rw [h, integral_const_mul]

private lemma E_sum {X : Chain ι σ} {τ : Type} (s : Finset τ) {F : τ → Chain.Fn ι σ}
    (hF : ∀ k ∈ s, Chain.TameS (F k)) :
    X.E (fun t y => ∑ k ∈ s, F k t y) = ∑ k ∈ s, X.E (F k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Chain.E]
  | insert a s ha ih =>
    have hsum : Chain.TameS (fun t y => ∑ k ∈ s, F k t y) := fun t =>
      Reg.sum s fun k hk => hF k (Finset.mem_insert_of_mem hk) t
    simp_rw [Finset.sum_insert ha]
    rw [E_add (hF a (Finset.mem_insert_self a s)) hsum,
        ih fun k hk => hF k (Finset.mem_insert_of_mem hk)]

private lemma pd_J_eq {X : Chain ι σ} (s : σ) (β : ι) (y : ι → ℝ) :
    pd β (X.J s) y = X.slope s β - ∑ i ∈ Finset.range X.L, X.c i * pd β (X.g i) y := by
  have hJ : X.J s = fun y => (X.base s + ∑ γ, X.slope s γ * y γ) -
      ∑ i ∈ Finset.range X.L, X.c i * X.g i y := by
    ext z; exact X.J_eq s z
  have hlin : ContDiff ℝ 1 (fun y : ι → ℝ => ∑ γ, X.slope s γ * y γ) :=
    contDiff_sum Finset.univ fun γ _ =>
      contDiff_const.mul ((mild_coord (W := (∅ : Finset ι)) γ).contDiff 1)
  have hsumg : ContDiff ℝ 1 (fun y : ι → ℝ => ∑ i ∈ Finset.range X.L, X.c i * X.g i y) :=
    contDiff_sum (Finset.range X.L) fun i hi =>
      contDiff_const.mul ((X.mild i (Finset.mem_range.mp hi)).contDiff 1)
  rw [hJ, pd_sub (contDiff_const.add hlin) hsumg, pd_add contDiff_const hlin, pd_const, zero_add]
  rw [pd_sum Finset.univ (fun γ _ =>
        contDiff_const.mul ((mild_coord (W := (∅ : Finset ι)) γ).contDiff 1))]
  rw [pd_sum (Finset.range X.L) (fun i hi =>
        contDiff_const.mul ((X.mild i (Finset.mem_range.mp hi)).contDiff 1))]
  congr 1
  · have h1 : (∑ γ, pd β (fun y : ι → ℝ => X.slope s γ * y γ) y) =
        ∑ γ, X.slope s γ * if β = γ then 1 else 0 :=
      Finset.sum_congr rfl fun γ _ => by
        rw [pd_const_mul ((mild_coord (W := (∅ : Finset ι)) γ).contDiff 1), pd_coord]
    rw [h1]
    simp [mul_ite]
  · refine Finset.sum_congr rfl fun i hi => ?_
    exact pd_const_mul ((X.mild i (Finset.mem_range.mp hi)).contDiff 1) _ _ _

private lemma pd_pd_J {X : Chain ι σ} (s : σ) (α β : ι) (y : ι → ℝ) :
    pd α (pd β (X.J s)) y = -X.H α β y := by
  have hp : pd β (X.J s) = fun y => X.slope s β - ∑ i ∈ Finset.range X.L, X.c i * pd β (X.g i) y :=
    funext (pd_J_eq s β)
  have hsum : ContDiff ℝ 1 (fun y : ι → ℝ => ∑ i ∈ Finset.range X.L, X.c i * pd β (X.g i) y) :=
    contDiff_sum (Finset.range X.L) fun i hi =>
      contDiff_const.mul (((X.mild i (Finset.mem_range.mp hi)).2 β).contDiff 1)
  rw [hp, pd_sub contDiff_const hsum, pd_const, zero_sub]
  rw [pd_sum (Finset.range X.L) fun i hi =>
    contDiff_const.mul (((X.mild i (Finset.mem_range.mp hi)).2 β).contDiff 1)]
  simp only [Chain.H, Chain.B]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  exact pd_const_mul (((X.mild i (Finset.mem_range.mp hi)).2 β).contDiff 1) _ _ _

private lemma trSq_neg {X : Chain ι σ} (A : X.Direction) (M : ι → ι → ℝ) :
    A.trSq (fun α β => -M α β) = A.trSq M := by
  simp only [Chain.Direction.trSq]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
    Finset.sum_congr rfl fun α' _ => Finset.sum_congr rfl fun β' _ => by ring

private lemma at'_eq_affine (θ : ℝ) :
    Y.at' θ = affine (fun β o => o.elim 0 (Y.M θ β)) (fun o => o.elim θ 0) := by
  ext y o
  cases o with
  | none => simp [Rot.at', pt, affine]
  | some α => simp [Rot.at', pt, affine]

private lemma tame_comp_at' {f : (Option ι → ℝ) → ℝ} (hf : Tame f) (θ : ℝ) :
    Tame (fun y => f (Y.at' θ y)) := by
  simp_rw [Y.at'_eq_affine θ]
  exact hf.comp_affine _ _

private lemma om_at' (θ : ℝ) (y : ι → ℝ) :
    Rot.om (Y.at' θ y) = Real.sin θ * Real.cos θ := by
  simp [Rot.om, Rot.at', pt]

private lemma at'_none (θ : ℝ) (y : ι → ℝ) : Y.at' θ y none = θ := rfl

private lemma c_eq (θ : ℝ) (i : ℕ) : (Y.X θ).c i = Y.c i := by
  simp [Chain.c, Flow.c, Y.a_eq θ]

private lemma tame_dot_half {K : (Option ι → ℝ) → ℝ} (hK : Mild ∅ K) :
    Tame (fun x => Y.dot K K x / 2) := by
  have h : (fun x => Y.dot K K x / 2) = fun x => (2 : ℝ)⁻¹ * Y.dot K K x := by
    ext x; ring
  rw [h]
  exact (Y.toRot.dot_tame hK hK.tame).const_mul (2 : ℝ)⁻¹

private lemma tame_lap {u : (Option ι → ℝ) → ℝ} (hu : Tame u) : Tame (Y.lap u) := by
  unfold Rot.lap
  exact Reg.sum Finset.univ fun α _ =>
    Reg.sum Finset.univ fun α' _ =>
      ((hu.pd (some α')).pd (some α)).const_mul (Y.D α α')

private lemma tame_heatOp_at' {u : (Option ι → ℝ) → ℝ} (hu : Tame u) (θ : ℝ) :
    Tame (fun y => Y.heatOp u (Y.at' θ y)) := by
  have h : (fun y => Y.heatOp u (Y.at' θ y)) =
      fun y => pd none u (Y.at' θ y) + (Real.sin θ * Real.cos θ) * Y.lap u (Y.at' θ y) := by
    ext y; simp [Rot.heatOp, Y.om_at']
  rw [h]
  exact (Y.tame_comp_at' (hu.pd none) θ).add
    ((Y.tame_comp_at' (Y.tame_lap hu) θ).const_mul (Real.sin θ * Real.cos θ))

private lemma tame_tr2 {u : (Option ι → ℝ) → ℝ} (hu : Mild ∅ u) : Tame (Y.tr2 u) := by
  unfold Rot.tr2
  have hpd : ∀ α β, Tame (pd (some α) (pd (some β) u)) := fun α β =>
    ((hu.2 (some β)).pd (some α)).mono (Finset.empty_subset _)
  exact Reg.sum Finset.univ fun α _ =>
    Reg.sum Finset.univ fun β _ =>
      Reg.sum Finset.univ fun α' _ =>
        Reg.sum Finset.univ fun β' _ =>
          (((hpd β α').const_mul (Y.D α β)).mul (reg_const (Y.D α' β'))).mul (hpd β' α)

private def V_fun (s : σ) (x : Option ι → ℝ) : ℝ :=
  Y.η s + (Y.dot (Y.J s) (Y.J s) x / 2 +
    ∑ i ∈ Finset.range Y.L, Y.c i * (Y.dot (Y.G i) (Y.G i) x / 2))

private lemma V_fun_at' (θ : ℝ) (s : σ) (y : ι → ℝ) :
    Y.V_fun s (Y.at' θ y) = Y.V θ s y := by
  simp only [V_fun, Flow.V, Y.U_at]
  have hsum : ∑ i ∈ Finset.range Y.L, Y.c i * (Y.dot (Y.G i) (Y.G i) (Y.at' θ y) / 2) =
      (∑ i ∈ Finset.range Y.L, Y.c i * Y.dot (Y.G i) (Y.G i) (Y.at' θ y)) / 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]; ring

private lemma tame_V_fun (s : σ) : Tame (Y.V_fun s) := by
  unfold V_fun
  refine (reg_const (Y.η s)).add ((Y.tame_dot_half (Y.J_mild s)).add ?_)
  exact Reg.sum (Finset.range Y.L) fun i hi =>
    (Y.tame_dot_half (Y.G_mild i (Finset.mem_range.mp hi))).const_mul (Y.c i)

private lemma tame_V (θ : ℝ) : Chain.TameS (Y.V θ) := fun s => by
  have h : Y.V θ s = fun y => Y.V_fun s (Y.at' θ y) :=
    funext fun y => (Y.V_fun_at' θ s y).symm
  rw [h]
  exact Y.tame_comp_at' (Y.tame_V_fun s) θ

private lemma lap_const (c : ℝ) (x : Option ι → ℝ) : Y.lap (fun _ => c) x = 0 := by
  unfold Rot.lap
  refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun α' _ => ?_
  have h0 : pd (some α') (fun _ : Option ι → ℝ => c) = fun _ => 0 :=
    funext (pd_const c (some α'))
  rw [h0, pd_const, mul_zero]

private lemma heatOp_const (c : ℝ) (x : Option ι → ℝ) : Y.heatOp (fun _ => c) x = 0 := by
  simp [Rot.heatOp, pd_const, Y.lap_const]

private lemma lap_add {u v : (Option ι → ℝ) → ℝ} (hu : Tame u) (hv : Tame v)
    (x : Option ι → ℝ) :
    Y.lap (fun x => u x + v x) x = Y.lap u x + Y.lap v x := by
  unfold Rot.lap
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun α' _ => ?_
  have h1 : pd (some α') (fun x => u x + v x) = fun x => pd (some α') u x + pd (some α') v x :=
    funext (pd_add (hu.contDiff 1) (hv.contDiff 1) (some α'))
  rw [h1, pd_add ((hu.pd (some α')).contDiff 1) ((hv.pd (some α')).contDiff 1), mul_add]

private lemma heatOp_add {u v : (Option ι → ℝ) → ℝ} (hu : Tame u) (hv : Tame v)
    (x : Option ι → ℝ) :
    Y.heatOp (fun x => u x + v x) x = Y.heatOp u x + Y.heatOp v x := by
  simp only [Rot.heatOp]
  rw [pd_add (hu.contDiff 1) (hv.contDiff 1), Y.lap_add hu hv]
  ring

private lemma lap_const_mul {u : (Option ι → ℝ) → ℝ} (hu : Tame u) (c : ℝ) (x : Option ι → ℝ) :
    Y.lap (fun x => c * u x) x = c * Y.lap u x := by
  unfold Rot.lap
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun α' _ => ?_
  have h1 : pd (some α') (fun x => c * u x) = fun x => c * pd (some α') u x :=
    funext (pd_const_mul (hu.contDiff 1) c (some α'))
  rw [h1, pd_const_mul ((hu.pd (some α')).contDiff 1)]
  ring

private lemma heatOp_const_mul {u : (Option ι → ℝ) → ℝ} (hu : Tame u) (c : ℝ) (x : Option ι → ℝ) :
    Y.heatOp (fun x => c * u x) x = c * Y.heatOp u x := by
  simp only [Rot.heatOp]
  rw [pd_const_mul (hu.contDiff 1), Y.lap_const_mul hu]
  ring

private lemma heatOp_sum {τ : Type} (s : Finset τ) {F : τ → (Option ι → ℝ) → ℝ}
    (hF : ∀ k ∈ s, Tame (F k)) (x : Option ι → ℝ) :
    Y.heatOp (fun x => ∑ k ∈ s, F k x) x = ∑ k ∈ s, Y.heatOp (F k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Y.heatOp_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hsum : Tame (fun x => ∑ k ∈ s, F k x) :=
      Reg.sum s fun k hk => hF k (Finset.mem_insert_of_mem hk)
    rw [Y.heatOp_add (hF a (Finset.mem_insert_self a s)) hsum,
        ih fun k hk => hF k (Finset.mem_insert_of_mem hk)]

private lemma dot_const_right (u : (Option ι → ℝ) → ℝ) (c : ℝ) (x : Option ι → ℝ) :
    Y.dot u (fun _ => c) x = 0 := by
  unfold Rot.dot
  refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun α' _ => ?_
  rw [pd_const, mul_zero]

private lemma dot_add_right {u v w : (Option ι → ℝ) → ℝ}
    (hv : ContDiff ℝ 1 v) (hw : ContDiff ℝ 1 w) (x : Option ι → ℝ) :
    Y.dot u (fun x => v x + w x) x = Y.dot u v x + Y.dot u w x := by
  unfold Rot.dot
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun α' _ => ?_
  rw [pd_add hv hw, mul_add]

private lemma dot_const_mul_right {u v : (Option ι → ℝ) → ℝ}
    (hv : ContDiff ℝ 1 v) (c : ℝ) (x : Option ι → ℝ) :
    Y.dot u (fun x => c * v x) x = c * Y.dot u v x := by
  unfold Rot.dot
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun α' _ => ?_
  rw [pd_const_mul hv]; ring

private lemma dot_sum_right {τ : Type} (u : (Option ι → ℝ) → ℝ) (s : Finset τ)
    {F : τ → (Option ι → ℝ) → ℝ} (hF : ∀ k ∈ s, ContDiff ℝ 1 (F k)) (x : Option ι → ℝ) :
    Y.dot u (fun x => ∑ k ∈ s, F k x) x = ∑ k ∈ s, Y.dot u (F k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Y.dot_const_right]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hsum : ContDiff ℝ 1 (fun x => ∑ k ∈ s, F k x) :=
      contDiff_sum s fun k hk => hF k (Finset.mem_insert_of_mem hk)
    rw [Y.dot_add_right (hF a (Finset.mem_insert_self a s)) hsum,
        ih fun k hk => hF k (Finset.mem_insert_of_mem hk)]

private lemma differentiableAt_φ (θ : ℝ) : DifferentiableAt ℝ Y.φ θ := by
  let e : Option ι → ℝ := Pi.single (none : Option ι) (1 : ℝ)
  have hline : HasDerivAt (fun t : ℝ => t • e) e θ := by
    have h := (hasDerivAt_id' θ).smul_const e
    rwa [one_smul] at h
  have hdiff : DifferentiableAt ℝ (fun x : Option ι → ℝ => Y.φ (x none)) (θ • e) :=
    (Y.φ_mild.1.differentiable (by simp)) _
  have hcomp : DifferentiableAt ℝ
      ((fun x : Option ι → ℝ => Y.φ (x none)) ∘ fun t : ℝ => t • e) θ :=
    hdiff.comp θ hline.differentiableAt
  have heq : ((fun x : Option ι → ℝ => Y.φ (x none)) ∘ fun t : ℝ => t • e) = Y.φ := by
    ext t; simp [e]
  rwa [heq] at hcomp

private lemma rate_sum_at (θ : ℝ) (s : σ) (y : ι → ℝ) :
    Y.rate (Y.J s) (Y.at' θ y) +
      ∑ i ∈ Finset.range (Y.X θ).L, (Y.X θ).c i *
        (Y.X θ).cond i (fun s y => Y.rate (Y.J s) (Y.at' θ y)) y =
      2 * (Real.sin θ * Real.cos θ) * Y.V θ s y - deriv Y.φ θ := by
  have h := Y.rate_sum s (Y.at' θ y)
  rw [Y.om_at', ← Y.U_at, Y.at'_none] at h
  rw [show Y.V θ s y = Y.η s + (Y.dir θ).U s y from rfl, ← h, Y.L_eq θ]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Y.c_eq θ i, Y.cond_rate θ (Finset.mem_range.mp hi) y]

private lemma E_dot_J_eq_E_dot_G (θ : ℝ) {i : ℕ} (hi : i < Y.L)
    {f : (Option ι → ℝ) → ℝ} (hf : Tame f)
    (hpre : ∀ y z, (∀ α, (Y.X θ).lev α ≤ i → y α = z α) → f (Y.at' θ y) = f (Y.at' θ z)) :
    (Y.X θ).E (fun s y => Y.dot (Y.J s) f (Y.at' θ y)) =
      (Y.X θ).E (fun _ y => Y.dot (Y.G i) f (Y.at' θ y)) := by
  set X := Y.X θ
  set A := Y.dir θ
  set F : (ι → ℝ) → ℝ := fun y => f (Y.at' θ y)
  have hiX : i < X.L := by simpa [X, Y.L_eq θ] using hi
  have hF_tame : Tame F := Y.tame_comp_at' hf θ
  have hF_cd : ContDiff ℝ 1 F := hF_tame.contDiff 1
  have hJ_eq : ∀ s, (fun y => Y.J s (Y.at' θ y)) = X.J s :=
    fun s => funext fun y => (Y.J_at θ s y).symm
  have hG_eq : (fun y => Y.G i (Y.at' θ y)) = X.g i :=
    funext fun y => (Y.g_eq θ i hi y).symm
  have hL : X.E (fun s y => Y.dot (Y.J s) f (Y.at' θ y)) =
      X.E (fun s y => ∑ β, ∑ β', A.A β β' * X.p β s y * pd β' F y) := by
    refine E_congr fun s y => ?_
    rw [Y.dot_at ((Y.J_mild s).contDiff 1) (hf.contDiff 1) θ y, hJ_eq s]
    rfl
  have hR : X.E (fun _ y => Y.dot (Y.G i) f (Y.at' θ y)) =
      X.E (fun _ y => ∑ β, ∑ β', A.A β β' * pd β (X.g i) y * pd β' F y) := by
    refine E_congr fun _ y => ?_
    rw [Y.dot_at ((Y.G_mild i hi).contDiff 1) (hf.contDiff 1) θ y, hG_eq]
  rw [hL, hR]
  have hpg : ∀ β, Tame (pd β (X.g i)) := fun β =>
    ((X.mild i hiX).2 β).mono (Finset.empty_subset _)
  have htermL : ∀ β β', Chain.TameS (fun s y => A.A β β' * X.p β s y * pd β' F y) :=
    fun β β' s => ((X.tame_p β s).const_mul (A.A β β')).mul (hF_tame.pd β')
  have htermR : ∀ β β', Chain.TameS (fun (_ : σ) y => A.A β β' * pd β (X.g i) y * pd β' F y) :=
    fun β β' _ => ((hpg β).const_mul (A.A β β')).mul (hF_tame.pd β')
  rw [E_sum Finset.univ (fun β _ s => Reg.sum Finset.univ fun β' _ => htermL β β' s),
      E_sum Finset.univ (fun β _ s => Reg.sum Finset.univ fun β' _ => htermR β β' s)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [E_sum Finset.univ (fun β' _ => htermL β β'),
      E_sum Finset.univ (fun β' _ => htermR β β')]
  refine Finset.sum_congr rfl fun β' _ => ?_
  by_cases hβ' : X.lev β' ≤ i
  · by_cases hlev : X.lev β = X.lev β'
    · have hβ : X.lev β ≤ i := hlev ▸ hβ'
      let h : (ι → ℝ) → ℝ := fun y => A.A β β' * pd β' F y
      have hh_tame : Tame h := (hF_tame.pd β').const_mul (A.A β β')
      have hh_pre : ∀ y z, (∀ α, X.lev α ≤ i → y α = z α) → h y = h z := fun y z hyz => by
        simp only [h]
        congr 1
        exact pd_prefix hF_cd hpre β' hyz
      have h1 : X.E (fun s y => A.A β β' * X.p β s y * pd β' F y) =
          X.E (fun s y => h y * X.p β s y) :=
        E_congr fun s y => by simp only [h]; ring
      rw [h1, ← X.E_cond hiX (fun s => hh_tame.mul (X.tame_p β s))]
      refine E_congr fun _ y => ?_
      rw [X.cond_pull h hh_pre (X.p β) y, X.cond_score hiX β hβ y]
      simp only [h]; ring
    · have hA0 : A.A β β' = 0 := A.block β β' hlev
      refine E_congr fun s y => by simp [hA0]
  · have hlt : i < X.lev β' := Nat.lt_of_not_le hβ'
    have hpd0 : ∀ y, pd β' F y = 0 := fun y => pd_eq_zero_of_prefix hF_cd hpre hlt y
    refine E_congr fun s y => by simp [hpd0 y]

private lemma dot_G_half_prefix (θ : ℝ) {i : ℕ} (hi : i < Y.L)
    (y z : ι → ℝ) (hyz : ∀ α, (Y.X θ).lev α ≤ i → y α = z α) :
    Y.dot (Y.G i) (Y.G i) (Y.at' θ y) / 2 = Y.dot (Y.G i) (Y.G i) (Y.at' θ z) / 2 := by
  have hiX : i < (Y.X θ).L := by rw [Y.L_eq θ]; exact hi
  have hG_eq : (fun u => Y.G i (Y.at' θ u)) = (Y.X θ).g i :=
    funext fun u => (Y.g_eq θ i hi u).symm
  have hcd : ContDiff ℝ 1 ((Y.X θ).g i) := ((Y.X θ).mild i hiX).contDiff 1
  have hpre : ∀ u v, (∀ α, (Y.X θ).lev α ≤ i → u α = v α) → (Y.X θ).g i u = (Y.X θ).g i v :=
    (Y.X θ).prefix_only i hiX
  rw [Y.dot_at ((Y.G_mild i hi).contDiff 1) ((Y.G_mild i hi).contDiff 1) θ y,
      Y.dot_at ((Y.G_mild i hi).contDiff 1) ((Y.G_mild i hi).contDiff 1) θ z, hG_eq]
  congr 1
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun β' _ => ?_
  rw [pd_prefix hcd hpre β hyz, pd_prefix hcd hpre β' hyz]

private lemma rate_G_prefix (θ : ℝ) {i : ℕ} (hi : i < Y.L)
    (y z : ι → ℝ) (hyz : ∀ α, (Y.X θ).lev α ≤ i → y α = z α) :
    Y.rate (Y.G i) (Y.at' θ y) = Y.rate (Y.G i) (Y.at' θ z) := by
  have hiX : i < (Y.X θ).L := by rw [Y.L_eq θ]; exact hi
  rw [← Y.cond_rate θ hi y, ← Y.cond_rate θ hi z]
  exact (Y.X θ).cond_prefix hiX _ y z hyz

private lemma E_heat_plus_dot_V (θ : ℝ) :
    (Y.X θ).E (fun s y =>
      Y.heatOp (Y.V_fun s) (Y.at' θ y) +
        2 * (Real.sin θ * Real.cos θ) * Y.dot (Y.J s) (Y.V_fun s) (Y.at' θ y)) =
    (Y.X θ).E (fun s y =>
      Y.dot (Y.J s) (Y.rate (Y.J s)) (Y.at' θ y) +
        ∑ i ∈ Finset.range Y.L, Y.c i * Y.dot (Y.J s) (Y.rate (Y.G i)) (Y.at' θ y)) +
    (Real.sin θ * Real.cos θ) *
      (Y.X θ).E (fun s y =>
        Y.tr2 (Y.J s) (Y.at' θ y) +
          ∑ i ∈ Finset.range Y.L, Y.c i * Y.tr2 (Y.G i) (Y.at' θ y)) := by
  set X := Y.X θ
  set ω := Real.sin θ * Real.cos θ
  set b₀ : σ → (Option ι → ℝ) → ℝ := fun s x => Y.dot (Y.J s) (Y.J s) x / 2
  set bG : ℕ → (Option ι → ℝ) → ℝ := fun i x => Y.dot (Y.G i) (Y.G i) x / 2
  have hb₀ : ∀ s, Tame (b₀ s) := fun s => Y.tame_dot_half (Y.J_mild s)
  have hbG : ∀ i ∈ Finset.range Y.L, Tame (bG i) := fun i hi =>
    Y.tame_dot_half (Y.G_mild i (Finset.mem_range.mp hi))
  have hsumG_tame : Tame (fun x => ∑ i ∈ Finset.range Y.L, Y.c i * bG i x) :=
    Reg.sum (Finset.range Y.L) fun i hi => (hbG i hi).const_mul (Y.c i)
  have h_exp : ∀ s y,
      Y.heatOp (Y.V_fun s) (Y.at' θ y) + 2 * ω * Y.dot (Y.J s) (Y.V_fun s) (Y.at' θ y) =
      (Y.heatOp (b₀ s) (Y.at' θ y) + 2 * ω * Y.dot (Y.J s) (b₀ s) (Y.at' θ y)) +
        ∑ i ∈ Finset.range Y.L, Y.c i *
          (Y.heatOp (bG i) (Y.at' θ y) + 2 * ω * Y.dot (Y.J s) (bG i) (Y.at' θ y)) := by
    intro s y
    have hheat : Y.heatOp (Y.V_fun s) (Y.at' θ y) =
        Y.heatOp (b₀ s) (Y.at' θ y) +
          ∑ i ∈ Finset.range Y.L, Y.c i * Y.heatOp (bG i) (Y.at' θ y) := by
      unfold V_fun
      rw [Y.heatOp_add (reg_const (Y.η s)) ((hb₀ s).add hsumG_tame),
          Y.heatOp_const, zero_add,
          Y.heatOp_add (hb₀ s) hsumG_tame,
          Y.heatOp_sum (Finset.range Y.L) fun i hi => (hbG i hi).const_mul (Y.c i)]
      congr 1
      exact Finset.sum_congr rfl fun i hi => Y.heatOp_const_mul (hbG i hi) (Y.c i) _
    have hdot : Y.dot (Y.J s) (Y.V_fun s) (Y.at' θ y) =
        Y.dot (Y.J s) (b₀ s) (Y.at' θ y) +
          ∑ i ∈ Finset.range Y.L, Y.c i * Y.dot (Y.J s) (bG i) (Y.at' θ y) := by
      unfold V_fun
      rw [Y.dot_add_right contDiff_const ((hb₀ s).add hsumG_tame |>.contDiff 1),
          Y.dot_const_right, zero_add,
          Y.dot_add_right ((hb₀ s).contDiff 1) (hsumG_tame.contDiff 1),
          Y.dot_sum_right (Y.J s) (Finset.range Y.L) fun i hi =>
            ((hbG i hi).const_mul (Y.c i)).contDiff 1]
      congr 1
      exact Finset.sum_congr rfl fun i hi =>
        Y.dot_const_mul_right ((hbG i hi).contDiff 1) (Y.c i) _
    rw [hheat, hdot, mul_add, Finset.mul_sum]
    have hcomb : (∑ i ∈ Finset.range Y.L, Y.c i * Y.heatOp (bG i) (Y.at' θ y)) +
        ∑ i ∈ Finset.range Y.L, 2 * ω * (Y.c i * Y.dot (Y.J s) (bG i) (Y.at' θ y)) =
        ∑ i ∈ Finset.range Y.L, Y.c i *
          (Y.heatOp (bG i) (Y.at' θ y) + 2 * ω * Y.dot (Y.J s) (bG i) (Y.at' θ y)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    linarith
  have h0_tame : Chain.TameS (fun s y =>
      Y.heatOp (b₀ s) (Y.at' θ y) + 2 * ω * Y.dot (Y.J s) (b₀ s) (Y.at' θ y)) := fun s =>
    (Y.tame_heatOp_at' (hb₀ s) θ).add
      ((Y.tame_comp_at' (Y.toRot.dot_tame (Y.J_mild s) (hb₀ s)) θ).const_mul (2 * ω))
  have hGi_tame : ∀ i ∈ Finset.range Y.L, Chain.TameS (fun s y =>
      Y.heatOp (bG i) (Y.at' θ y) + 2 * ω * Y.dot (Y.J s) (bG i) (Y.at' θ y)) := fun i hi s =>
    (Y.tame_heatOp_at' (hbG i hi) θ).add
      ((Y.tame_comp_at' (Y.toRot.dot_tame (Y.J_mild s) (hbG i hi)) θ).const_mul (2 * ω))
  have h0_E :
      X.E (fun s y => Y.heatOp (b₀ s) (Y.at' θ y) + 2 * ω * Y.dot (Y.J s) (b₀ s) (Y.at' θ y)) =
      X.E (fun s y => Y.dot (Y.J s) (Y.rate (Y.J s)) (Y.at' θ y)) +
        ω * X.E (fun s y => Y.tr2 (Y.J s) (Y.at' θ y)) := by
    have hpt : ∀ s y,
        Y.heatOp (b₀ s) (Y.at' θ y) + 2 * ω * Y.dot (Y.J s) (b₀ s) (Y.at' θ y) =
        Y.dot (Y.J s) (Y.rate (Y.J s)) (Y.at' θ y) + ω * Y.tr2 (Y.J s) (Y.at' θ y) := by
      intro s y
      have hb := Y.toRot.bochner (Y.J_mild s) (Y.at' θ y)
      rwa [Y.om_at'] at hb
    rw [E_congr hpt,
        E_add (fun s => Y.tame_comp_at' (Y.toRot.dot_tame (Y.J_mild s)
          (Y.toRot.rate_tame (Y.J_mild s))) θ)
          (fun s => (Y.tame_comp_at' (Y.tame_tr2 (Y.J_mild s)) θ).const_mul ω),
        E_const_mul]
  have hG_E : ∀ i ∈ Finset.range Y.L,
      X.E (fun s y => Y.heatOp (bG i) (Y.at' θ y) + 2 * ω * Y.dot (Y.J s) (bG i) (Y.at' θ y)) =
      X.E (fun s y => Y.dot (Y.J s) (Y.rate (Y.G i)) (Y.at' θ y)) +
        ω * X.E (fun _ y => Y.tr2 (Y.G i) (Y.at' θ y)) := by
    intro i hi
    have hi' : i < Y.L := Finset.mem_range.mp hi
    rw [E_add (fun _ => Y.tame_heatOp_at' (hbG i hi) θ)
          (fun s => (Y.tame_comp_at' (Y.toRot.dot_tame (Y.J_mild s) (hbG i hi)) θ).const_mul (2 * ω)),
        E_const_mul,
        Y.E_dot_J_eq_E_dot_G θ hi' (hbG i hi) (Y.dot_G_half_prefix θ hi'),
        ← E_const_mul (2 * ω),
        ← E_add (fun _ => Y.tame_heatOp_at' (hbG i hi) θ)
          (fun _ => (Y.tame_comp_at' (Y.toRot.dot_tame (Y.G_mild i hi') (hbG i hi)) θ).const_mul (2 * ω))]
    have hpt : ∀ (_ : σ) y,
        Y.heatOp (bG i) (Y.at' θ y) + 2 * ω * Y.dot (Y.G i) (bG i) (Y.at' θ y) =
        Y.dot (Y.G i) (Y.rate (Y.G i)) (Y.at' θ y) + ω * Y.tr2 (Y.G i) (Y.at' θ y) := by
      intro _ y
      have hb := Y.toRot.bochner (Y.G_mild i hi') (Y.at' θ y)
      rwa [Y.om_at'] at hb
    rw [E_congr hpt,
        E_add (fun _ => Y.tame_comp_at' (Y.toRot.dot_tame (Y.G_mild i hi')
          (Y.toRot.rate_tame (Y.G_mild i hi'))) θ)
          (fun _ => (Y.tame_comp_at' (Y.tame_tr2 (Y.G_mild i hi')) θ).const_mul ω),
        E_const_mul,
        ← Y.E_dot_J_eq_E_dot_G θ hi' (Y.toRot.rate_tame (Y.G_mild i hi')) (Y.rate_G_prefix θ hi')]
  rw [E_congr h_exp,
      E_add h0_tame (fun s => Reg.sum (Finset.range Y.L) fun i hi => (hGi_tame i hi s).const_mul (Y.c i)),
      h0_E,
      E_sum (Finset.range Y.L) fun i hi s => (hGi_tame i hi s).const_mul (Y.c i)]
  have hsumL : (∑ i ∈ Finset.range Y.L,
      X.E (fun s y => Y.c i * (Y.heatOp (bG i) (Y.at' θ y) + 2 * ω * Y.dot (Y.J s) (bG i) (Y.at' θ y)))) =
      ∑ i ∈ Finset.range Y.L, Y.c i *
        (X.E (fun s y => Y.dot (Y.J s) (Y.rate (Y.G i)) (Y.at' θ y)) +
          ω * X.E (fun _ y => Y.tr2 (Y.G i) (Y.at' θ y))) :=
    Finset.sum_congr rfl fun i hi => by rw [E_const_mul, hG_E i hi]
  rw [hsumL]
  have hR1 : X.E (fun s y => Y.dot (Y.J s) (Y.rate (Y.J s)) (Y.at' θ y) +
      ∑ i ∈ Finset.range Y.L, Y.c i * Y.dot (Y.J s) (Y.rate (Y.G i)) (Y.at' θ y)) =
      X.E (fun s y => Y.dot (Y.J s) (Y.rate (Y.J s)) (Y.at' θ y)) +
      ∑ i ∈ Finset.range Y.L, Y.c i * X.E (fun s y => Y.dot (Y.J s) (Y.rate (Y.G i)) (Y.at' θ y)) := by
    rw [E_add
          (fun s => Y.tame_comp_at' (Y.toRot.dot_tame (Y.J_mild s)
            (Y.toRot.rate_tame (Y.J_mild s))) θ)
          (fun s => Reg.sum (Finset.range Y.L) fun i hi =>
            (Y.tame_comp_at' (Y.toRot.dot_tame (Y.J_mild s)
              (Y.toRot.rate_tame (Y.G_mild i (Finset.mem_range.mp hi)))) θ).const_mul (Y.c i)),
        E_sum (Finset.range Y.L) fun i hi s =>
          (Y.tame_comp_at' (Y.toRot.dot_tame (Y.J_mild s)
            (Y.toRot.rate_tame (Y.G_mild i (Finset.mem_range.mp hi)))) θ).const_mul (Y.c i)]
    congr 1
    exact Finset.sum_congr rfl fun i _ => E_const_mul (Y.c i) _
  have hR2 : X.E (fun s y => Y.tr2 (Y.J s) (Y.at' θ y) +
      ∑ i ∈ Finset.range Y.L, Y.c i * Y.tr2 (Y.G i) (Y.at' θ y)) =
      X.E (fun s y => Y.tr2 (Y.J s) (Y.at' θ y)) +
      ∑ i ∈ Finset.range Y.L, Y.c i * X.E (fun _ y => Y.tr2 (Y.G i) (Y.at' θ y)) := by
    rw [E_add
          (fun s => Y.tame_comp_at' (Y.tame_tr2 (Y.J_mild s)) θ)
          (fun _ => Reg.sum (Finset.range Y.L) fun i hi =>
            (Y.tame_comp_at' (Y.tame_tr2 (Y.G_mild i (Finset.mem_range.mp hi))) θ).const_mul (Y.c i)),
        E_sum (Finset.range Y.L) fun i hi _ =>
          (Y.tame_comp_at' (Y.tame_tr2 (Y.G_mild i (Finset.mem_range.mp hi))) θ).const_mul (Y.c i)]
    congr 1
    exact Finset.sum_congr rfl fun i _ => E_const_mul (Y.c i) _
  rw [hR1, hR2]
  simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have hswap : ∀ i ∈ Finset.range Y.L,
      Y.c i * (ω * X.E (fun _ y => Y.tr2 (Y.G i) (Y.at' θ y))) =
        ω * (Y.c i * X.E (fun _ y => Y.tr2 (Y.G i) (Y.at' θ y))) :=
    fun i _ => by ring
  rw [Finset.sum_congr rfl hswap]
  ring

private lemma E_tr2_eq_T (θ : ℝ) :
    (Y.X θ).E (fun s y =>
      Y.tr2 (Y.J s) (Y.at' θ y) +
        ∑ i ∈ Finset.range Y.L, Y.c i * Y.tr2 (Y.G i) (Y.at' θ y)) =
    (Y.dir θ).T := by
  unfold Chain.Direction.T
  refine E_congr fun s y => ?_
  have hJ : (fun u => Y.J s (Y.at' θ u)) = (Y.X θ).J s :=
    funext fun u => (Y.J_at θ s u).symm
  rw [Y.tr2_at ((Y.J_mild s).contDiff 2) θ y, hJ]
  have hH : (fun α β => pd α (pd β ((Y.X θ).J s)) y) = fun α β => -(Y.X θ).H α β y := by
    ext α β; exact pd_pd_J s α β y
  rw [hH, trSq_neg, Y.L_eq θ]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < Y.L := Finset.mem_range.mp hi
  have hG : (fun u => Y.G i (Y.at' θ u)) = (Y.X θ).g i :=
    funext fun u => (Y.g_eq θ i hi' u).symm
  rw [Y.c_eq θ i, Y.tr2_at ((Y.G_mild i hi').contDiff 2) θ y, hG]
  rfl

private lemma E_dot_rate_sum_eq (θ : ℝ) :
    (Y.X θ).E (fun s y =>
      Y.dot (Y.J s) (Y.rate (Y.J s)) (Y.at' θ y) +
        ∑ i ∈ Finset.range Y.L, Y.c i * Y.dot (Y.J s) (Y.rate (Y.G i)) (Y.at' θ y)) =
    2 * (Real.sin θ * Real.cos θ) * (-(Y.dir θ).T) := by
  set ω := Real.sin θ * Real.cos θ
  have hpt : ∀ s y,
      Y.dot (Y.J s) (Y.rate (Y.J s)) (Y.at' θ y) +
        ∑ i ∈ Finset.range Y.L, Y.c i * Y.dot (Y.J s) (Y.rate (Y.G i)) (Y.at' θ y) =
      (2 * ω) * ∑ α, ∑ β, (Y.dir θ).A α β * (Y.X θ).p α s y * pd β ((Y.dir θ).U s) y := by
    intro s y
    let R : (Option ι → ℝ) → ℝ := fun x =>
      Y.rate (Y.J s) x + ∑ i ∈ Finset.range Y.L, Y.c i * Y.rate (Y.G i) x
    have hR_sum_tame : Tame (fun x => ∑ i ∈ Finset.range Y.L, Y.c i * Y.rate (Y.G i) x) :=
      Reg.sum (Finset.range Y.L) fun i hi =>
        (Y.toRot.rate_tame (Y.G_mild i (Finset.mem_range.mp hi))).const_mul (Y.c i)
    have hR_tame : Tame R := (Y.toRot.rate_tame (Y.J_mild s)).add hR_sum_tame
    have hdotR : Y.dot (Y.J s) R (Y.at' θ y) =
        Y.dot (Y.J s) (Y.rate (Y.J s)) (Y.at' θ y) +
          ∑ i ∈ Finset.range Y.L, Y.c i * Y.dot (Y.J s) (Y.rate (Y.G i)) (Y.at' θ y) := by
      dsimp only [R]
      rw [Y.dot_add_right ((Y.toRot.rate_tame (Y.J_mild s)).contDiff 1) (hR_sum_tame.contDiff 1),
          Y.dot_sum_right (Y.J s) (Finset.range Y.L) fun i hi =>
            ((Y.toRot.rate_tame (Y.G_mild i (Finset.mem_range.mp hi))).const_mul (Y.c i)).contDiff 1]
      congr 1
      exact Finset.sum_congr rfl fun i hi =>
        Y.dot_const_mul_right
          ((Y.toRot.rate_tame (Y.G_mild i (Finset.mem_range.mp hi))).contDiff 1) (Y.c i) _
    rw [← hdotR, Y.dot_at ((Y.J_mild s).contDiff 1) (hR_tame.contDiff 1) θ y]
    have hJ : (fun u => Y.J s (Y.at' θ u)) = (Y.X θ).J s :=
      funext fun u => (Y.J_at θ s u).symm
    have hR_at : (fun u => R (Y.at' θ u)) =
        fun u => (2 * ω) * (Y.η s + (Y.dir θ).U s u) - deriv Y.φ θ := by
      ext u
      dsimp only [R]
      have h := Y.rate_sum s (Y.at' θ u)
      rw [Y.om_at', ← Y.U_at, Y.at'_none] at h
      exact h
    have hU_cd : ContDiff ℝ 1 ((Y.dir θ).U s) := by
      have hU_eq : (Y.dir θ).U s = fun u => Y.V θ s u - Y.η s := by
        ext u; simp [Flow.V]
      rw [hU_eq]
      exact ((Y.tame_V θ s).sub (reg_const (Y.η s))).contDiff 1
    rw [hJ, hR_at]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [pd_sub (contDiff_const.mul (contDiff_const.add hU_cd)) contDiff_const,
        pd_const, sub_zero, pd_const_mul (contDiff_const.add hU_cd),
        pd_add contDiff_const hU_cd, pd_const, zero_add]
    change (Y.dir θ).A α β * (Y.X θ).p α s y * (2 * ω * pd β ((Y.dir θ).U s) y) =
      2 * ω * ((Y.dir θ).A α β * (Y.X θ).p α s y * pd β ((Y.dir θ).U s) y)
    ring
  rw [E_congr hpt, E_const_mul, (Y.X θ).score_U (Y.dir θ)]

theorem deriv_one (θ : ℝ) :
    HasDerivAt Y.φ (2 * (Real.sin θ * Real.cos θ) * (Y.X θ).E (Y.V θ)) θ := by
  have hdiff : DifferentiableAt ℝ Y.φ θ := Y.differentiableAt_φ θ
  set X := Y.X θ
  set w : Chain.Fn ι σ := fun s y => Y.rate (Y.J s) (Y.at' θ y)
  have hw : Chain.TameS w := fun s => Y.tame_comp_at' (Y.toRot.rate_tame (Y.J_mild s)) θ
  have hsum_tame : Chain.TameS (fun (_ : σ) y => ∑ i ∈ Finset.range X.L, X.c i * X.cond i w y) :=
    fun _ => Reg.sum (Finset.range X.L) fun i hi =>
      (X.cond_tame (Finset.mem_range.mp hi) hw).const_mul (X.c i)
  have hL : X.E (fun s y => w s y + ∑ i ∈ Finset.range X.L, X.c i * X.cond i w y) = 0 := by
    rw [E_add hw hsum_tame, E_sum (Finset.range X.L) fun i hi (_ : σ) =>
      (X.cond_tame (Finset.mem_range.mp hi) hw).const_mul (X.c i)]
    have h0 : X.E w = 0 := Y.E_rate θ
    rw [h0, zero_add]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [E_const_mul, X.E_cond (Finset.mem_range.mp hi) hw, h0, mul_zero]
  have hR : X.E (fun s y => 2 * (Real.sin θ * Real.cos θ) * Y.V θ s y - deriv Y.φ θ) =
      2 * (Real.sin θ * Real.cos θ) * X.E (Y.V θ) - deriv Y.φ θ := by
    have hV_mul : Chain.TameS (fun s y => 2 * (Real.sin θ * Real.cos θ) * Y.V θ s y) :=
      fun s => (Y.tame_V θ s).const_mul (2 * (Real.sin θ * Real.cos θ))
    have hphi_const : Chain.TameS (fun (_ : σ) (_ : ι → ℝ) => deriv Y.φ θ) :=
      fun _ => reg_const (deriv Y.φ θ)
    rw [E_sub hV_mul hphi_const, E_const_mul, E_const]
  have heq : X.E (fun s y => w s y + ∑ i ∈ Finset.range X.L, X.c i * X.cond i w y) =
      X.E (fun s y => 2 * (Real.sin θ * Real.cos θ) * Y.V θ s y - deriv Y.φ θ) :=
    E_congr (Y.rate_sum_at θ)
  have hderiv : deriv Y.φ θ = 2 * (Real.sin θ * Real.cos θ) * X.E (Y.V θ) := by
    linarith
  rw [← hderiv]
  exact hdiff.hasDerivAt

theorem deriv_two (θ : ℝ) :
    HasDerivAt (fun θ => (Y.X θ).E (Y.V θ))
      (2 * (Real.sin θ * Real.cos θ) * ((Y.X θ).dual (Y.V θ) - (Y.dir θ).T / 2)) θ := by
  have hsum := hasDerivAt_finset_sum Finset.univ fun s _ =>
    Y.toRot.weighted_heat (Y.J_mild s) (Y.tame_V_fun s) θ
  have hfn : (fun t => ∑ s, ∫ y, Real.exp (Y.J s (Y.at' t y)) * Y.V_fun s (Y.at' t y) ∂stdG ι) =
      fun t => (Y.X t).E (Y.V t) := by
    ext t
    simp only [Chain.E]
    refine Finset.sum_congr rfl fun s _ =>
      integral_congr_ae (Filter.Eventually.of_forall fun y => by
        dsimp only
        rw [Y.J_at, Y.V_fun_at'])
  rw [hfn] at hsum
  set ω := Real.sin θ * Real.cos θ
  have hval :
      (∑ s, ∫ y, Real.exp (Y.J s (Y.at' θ y)) *
        (Y.V_fun s (Y.at' θ y) * Y.rate (Y.J s) (Y.at' θ y) +
          Y.heatOp (Y.V_fun s) (Y.at' θ y) +
          2 * Rot.om (Y.at' θ y) * Y.dot (Y.J s) (Y.V_fun s) (Y.at' θ y)) ∂stdG ι) =
      2 * ω * ((Y.X θ).dual (Y.V θ) - (Y.dir θ).T / 2) := by
    have hE :
        (∑ s, ∫ y, Real.exp (Y.J s (Y.at' θ y)) *
          (Y.V_fun s (Y.at' θ y) * Y.rate (Y.J s) (Y.at' θ y) +
            Y.heatOp (Y.V_fun s) (Y.at' θ y) +
            2 * Rot.om (Y.at' θ y) * Y.dot (Y.J s) (Y.V_fun s) (Y.at' θ y)) ∂stdG ι) =
        (Y.X θ).E (fun s y =>
          Y.V θ s y * Y.rate (Y.J s) (Y.at' θ y) +
            (Y.heatOp (Y.V_fun s) (Y.at' θ y) +
              2 * ω * Y.dot (Y.J s) (Y.V_fun s) (Y.at' θ y))) := by
      simp only [Chain.E]
      refine Finset.sum_congr rfl fun s _ =>
        integral_congr_ae (Filter.Eventually.of_forall fun y => by
          dsimp only
          rw [Y.J_at, Y.V_fun_at', Y.om_at', add_assoc])
    rw [hE]
    have hw : Chain.TameS (fun s y => Y.rate (Y.J s) (Y.at' θ y)) := fun s =>
      Y.tame_comp_at' (Y.toRot.rate_tame (Y.J_mild s)) θ
    have h1 : Chain.TameS (fun s y => Y.V θ s y * Y.rate (Y.J s) (Y.at' θ y)) := fun s =>
      (Y.tame_V θ s).mul (hw s)
    have h2 : Chain.TameS (fun s y =>
        Y.heatOp (Y.V_fun s) (Y.at' θ y) + 2 * ω * Y.dot (Y.J s) (Y.V_fun s) (Y.at' θ y)) :=
      fun s => (Y.tame_heatOp_at' (Y.tame_V_fun s) θ).add
        ((Y.tame_comp_at' (Y.toRot.dot_tame (Y.J_mild s) (Y.tame_V_fun s)) θ).const_mul (2 * ω))
    rw [E_add h1 h2]
    have hdual := (Y.X θ).dual_split hw (Y.tame_V θ) (2 * ω) (deriv Y.φ θ)
      (Y.rate_sum_at θ) (Y.E_rate θ)
    rw [hdual, Y.E_heat_plus_dot_V θ, Y.E_dot_rate_sum_eq θ, Y.E_tr2_eq_T θ]
    ring
  rwa [hval] at hsum

end SpinGlass.Flow
