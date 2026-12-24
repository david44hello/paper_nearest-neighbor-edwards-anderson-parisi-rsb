-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.ChainPrefix
public import SpinGlass.Proofs.ChainPolarForms

/-! The quadratic form on vector fields and the key inequality. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass.Chain
variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] (X : Chain ι σ)

/-- The algebra of tame functions. -/
private def tameAlg (ι σ : Type) [Fintype ι] [DecidableEq ι] [Fintype σ] :
    Subalgebra ℝ (σ → (ι → ℝ) → ℝ) where
  carrier := {b | TameS b}
  mul_mem' := fun ha hb s => (ha s).mul (hb s)
  add_mem' := fun ha hb s => (ha s).add (hb s)
  algebraMap_mem' := fun r _ => reg_const r

/-- Evaluation at a point. -/
private def ev (s : σ) (y : ι → ℝ) : tameAlg ι σ →ₐ[ℝ] ℝ :=
  ((Pi.evalAlgHom ℝ (fun _ : ι → ℝ => ℝ) y).comp
    (Pi.evalAlgHom ℝ (fun _ : σ => (ι → ℝ) → ℝ) s)).comp (tameAlg ι σ).val

private lemma ev_apply (s : σ) (y : ι → ℝ) (b : tameAlg ι σ) : ev s y b = b.1 s y := rfl

/-- The masses of the chain. -/
private def masses : PolarMasses where
  L := X.L
  a := X.a
  pos := by
    intro i
    induction i with
    | zero => exact fun _ => X.pos
    | succ i ih => exact fun hi => (ih (Nat.le_of_succ_le hi)).trans (X.inc i hi)
  inc := X.inc
  top := X.top

/-- The conditional expectation at a point, as a linear functional. -/
private def condL (i : ℕ) (y : ι → ℝ) : tameAlg ι σ →ₗ[ℝ] ℝ where
  toFun b := X.cond i b.1 y
  map_add' b b' := X.cond_add b.2 b'.2 y
  map_smul' t b := X.cond_pull (fun _ => t) (fun _ _ _ => rfl) b.1 y

private lemma cond_nonneg {i : ℕ} {b : Fn ι σ} (hb : ∀ s y, 0 ≤ b s y) (y : ι → ℝ) :
    0 ≤ X.cond i b y :=
  mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun s _ => integral_nonneg fun _ =>
    mul_nonneg (Real.exp_pos _).le (hb s _))

/-- Conditional expectation on tame functions, the identity from `L` on. -/
private def PA (i : ℕ) : tameAlg ι σ →ₗ[ℝ] tameAlg ι σ :=
  if hi : i < X.L then
    { toFun := fun b => ⟨fun _ => X.cond i b.1, fun _ => X.cond_tame hi b.2⟩
      map_add' := fun b b' => Subtype.ext (funext fun _ => funext fun y => (X.condL i y).map_add b b')
      map_smul' := fun t b =>
        Subtype.ext (funext fun _ => funext fun y => (X.condL i y).map_smul t b) }
  else LinearMap.id

private lemma PA_lt {i : ℕ} (hi : i < X.L) (b : tameAlg ι σ) :
    X.PA i b = ⟨fun _ => X.cond i b.1, fun _ => X.cond_tame hi b.2⟩ := by
  unfold PA; rw [dite_eq_left hi]; rfl
private lemma PA_ge {i : ℕ} (hi : ¬ i < X.L) (b : tameAlg ι σ) : X.PA i b = b := by
  unfold PA; rw [dite_eq_right hi]; rfl

private lemma PA_val {i : ℕ} (hi : i < X.L) (b : tameAlg ι σ) (s : σ) (y : ι → ℝ) :
    (X.PA i b).1 s y = X.cond i b.1 y := by rw [X.PA_lt hi]

/-- Expectation on tame functions. -/
private def EA : tameAlg ι σ →ₗ[ℝ] ℝ where
  toFun b := X.E b.1
  map_add' b b' := by
    unfold E
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← integral_add (X.integrable_E b.2 s) (X.integrable_E b'.2 s)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => mul_add _ _ _)
  map_smul' t b := by
    unfold E
    rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => mul_left_comm _ _ _)

/-- Two conditionally independent copies: `E (∑ f_r ⊗ g_r)² ≥ 0`. -/
private lemma two_copies {ρ : Type} [Fintype ρ] (l : tameAlg ι σ →ₗ[ℝ] ℝ)
    (hl : ∀ b : tameAlg ι σ, (∀ s y, 0 ≤ b.1 s y) → 0 ≤ l b) (f g : ρ → tameAlg ι σ) :
    0 ≤ ∑ r, ∑ r', l (f r * f r') * l (g r * g r') := by
  have h1 : ∑ r, ∑ r', l (f r * f r') * l (g r * g r') =
      l (∑ r, ∑ r', l (g r * g r') • (f r * f r')) := by
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => mul_comm _ _
  rw [h1]
  refine hl _ fun s y => ?_
  have h2 : (∑ r, ∑ r', l (g r * g r') • (f r * f r')).1 s y =
      l ((∑ r, (f r).1 s y • g r) * ∑ r', (f r').1 s y • g r') := by
    rw [← ev_apply]
    simp only [map_sum, map_smul, map_mul, smul_eq_mul, Finset.sum_mul_sum, smul_mul_smul_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => mul_comm _ _
  rw [h2]
  exact hl _ fun s y => mul_self_nonneg _

private lemma B_later {i : ℕ} (hi : i < X.L) (α β : ι) (h : ¬(X.lev α ≤ i ∧ X.lev β ≤ i)) (y : ι → ℝ) :
    X.B i α β y = 0 := by
  have hz : ∀ α, pd α (fun _ : ι → ℝ => (0 : ℝ)) = fun _ => 0 := by
    intro α; funext y; simp [pd]
  have h0 : ∀ α, ¬ X.lev α ≤ i → pd α (X.g i) = fun _ => 0 :=
    fun α hα => funext fun y => X.pd_g_later hi α (not_le.mp hα) y
  unfold B
  by_cases hβ : X.lev β ≤ i
  · have hα : ¬ X.lev α ≤ i := fun hα => h ⟨hα, hβ⟩
    rw [pd_comm ((X.mild i hi).contDiff 2), h0 α hα, hz]
  · rw [h0 β hβ, hz]

private lemma B_prefix {i : ℕ} (hi : i < X.L) (α β : ι) (y z : ι → ℝ)
    (h : ∀ α, X.lev α ≤ i → y α = z α) : X.B i α β y = X.B i α β z := by
  by_cases hc : X.lev α ≤ i ∧ X.lev β ≤ i
  · have h1 := X.cond_score_cov hi α β hc.1 hc.2 y
    have h2 := X.cond_score_cov hi α β hc.1 hc.2 z
    rw [← X.cond_score hi α hc.1, ← X.cond_score hi β hc.2] at h1 h2
    rw [X.cond_prefix hi _ y z h, X.cond_prefix hi (X.p α) y z h, X.cond_prefix hi (X.p β) y z h,
      X.cond_prefix hi (fun _ => X.H α β) y z h] at h1
    linarith
  · rw [X.B_later hi α β hc, X.B_later hi α β hc]

private lemma cond_B {i : ℕ} (hi : i < X.L) (α β : ι) (y : ι → ℝ) :
    X.cond i (fun _ => X.B i α β) y = X.B i α β y := by
  have h := X.cond_pull (i := i) (X.B i α β) (X.B_prefix hi α β) (fun _ _ => 1) y
  simpa only [mul_one, X.cond_one hi] using h

/-- The Hessian of prefix `i` as a tame function. -/
private def BA (i : ℕ) (α β : ι) : tameAlg ι σ :=
  if hi : i < X.L then ⟨fun _ => X.B i α β,
    fun _ => Reg.mono (Finset.empty_subset _) (((X.mild i hi).2 β).pd α)⟩ else 0

private lemma BA_val {i : ℕ} (hi : i < X.L) (α β : ι) : (X.BA i α β).1 = fun _ => X.B i α β := by
  unfold BA; rw [dite_eq_left hi]

private lemma sum_val {κ : Type} (t : Finset κ) (f : κ → tameAlg ι σ) (s : σ) (y : ι → ℝ) :
    (∑ x ∈ t, f x).1 s y = ∑ x ∈ t, (f x).1 s y := map_sum (ev s y) f t

private lemma HA_val (α β : ι) : (∑ l ∈ Finset.range X.L, X.c l • X.BA l α β).1 = fun _ => X.H α β := by
  funext s y
  rw [sum_val]
  exact Finset.sum_congr rfl fun l hl =>
    congrArg (X.c l * ·) (congrFun (congrFun (X.BA_val (Finset.mem_range.mp hl) α β) s) y)

/-- The chain as a tower of projections on the tame functions. -/
private def tw : PolarTower (tameAlg ι σ) ι where
  toPolarMasses := X.masses
  P := X.PA
  E := X.EA
  tower := by
    intro i j x
    by_cases hj : j < X.L
    · by_cases hi : i < X.L
      · refine Subtype.ext (funext fun s => funext fun y => ?_)
        rw [X.PA_val hi, X.PA_lt hj, X.PA_val (lt_of_le_of_lt (min_le_left i j) hi)]
        rcases le_total i j with h | h
        · rw [min_eq_left h]; exact X.cond_cond h hj x.2 y
        · rw [min_eq_right h]; exact X.cond_cond' h hi x.2 y
      · rw [X.PA_ge hi, min_eq_right (hj.le.trans (not_lt.mp hi))]
    · rw [X.PA_ge hj]
      by_cases hi : i < X.L
      · rw [min_eq_left (hi.le.trans (not_lt.mp hj))]
      · rw [X.PA_ge hi, X.PA_ge (not_lt.mpr (le_min (not_lt.mp hi) (not_lt.mp hj)))]
  pull := by
    intro i x y
    by_cases hi : i < X.L
    · refine Subtype.ext (funext fun s => funext fun z => ?_)
      rw [X.PA_val hi, X.PA_lt hi x, X.PA_lt hi y]
      exact X.cond_pull (X.cond i x.1) (X.cond_prefix hi x.1) y.1 z
    · rw [X.PA_ge hi, X.PA_ge hi, X.PA_ge hi]
  E_P := by
    intro i x
    by_cases hi : i < X.L
    · rw [X.PA_lt hi]; exact X.E_cond hi x.2
    · rw [X.PA_ge hi]
  P_top := X.PA_ge (lt_irrefl _)
  square := by
    intro i hi f g
    refine Finset.sum_nonneg fun s _ => integral_nonneg fun y => ?_
    refine mul_nonneg (Real.exp_pos _).le ?_
    have h := two_copies (X.condL i y) (fun b hb => X.cond_nonneg hb y) f g
    simp only [sum_val]
    refine h.trans_eq (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_)
    rw [X.PA_lt hi, X.PA_lt hi]
    rfl
  lev := X.lev
  p := fun α => ⟨X.p α, X.tame_p α⟩
  B := X.BA
  B_cut := by
    intro i hi α β h
    refine Subtype.ext ?_
    rw [X.BA_val hi]
    exact funext fun _ => funext fun y => X.B_later hi α β h y
  B_fix := by
    intro i hi α β
    refine Subtype.ext (funext fun s => funext fun y => ?_)
    rw [X.PA_val hi, X.BA_val hi]
    exact X.cond_B hi α β y
  score := by
    intro i hi α β h
    refine Subtype.ext (funext fun s => funext fun y => ?_)
    have h0 := X.cond_score_cov hi α β h.1 h.2 y
    rw [← X.cond_score hi α h.1, ← X.cond_score hi β h.2] at h0
    rw [X.PA_lt hi, X.PA_lt hi, X.PA_lt hi, X.PA_lt hi]
    refine h0.trans ?_
    have h1 := X.HA_val α β
    have h2 := X.BA_val hi α β
    change _ = (X.BA i α β).1 s y + X.cond i (∑ l ∈ Finset.range X.L, X.c l • X.BA l α β).1 y
    rw [h1, h2]

section Match
variable {v : ι → Fn ι σ} (hv : ∀ α, TameS (v α))

/-- The vector field in the algebra. -/
private def vA (α : ι) : tameAlg ι σ := ⟨v α, hv α⟩

private lemma cutP_val {i : ℕ} (hi : i < X.L) (α : ι) (s : σ) (y : ι → ℝ) :
    (X.tw.cutP i (vA hv) α).1 s y = X.P i v α s y := by
  unfold PolarTower.cutP P
  by_cases h : X.lev α ≤ i
  · have h' : X.tw.lev α ≤ i := h
    rw [ite_eq_left h, ite_eq_left h']; exact X.PA_val hi _ s y
  · have h' : ¬ X.tw.lev α ≤ i := h
    rw [ite_eq_right h, ite_eq_right h']; rfl

private lemma energy_match : X.energy v = X.tw.energy (vA hv) := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  refine congrArg (X.c i * ·) (congrArg X.E (funext fun s => funext fun y => ?_))
  rw [sum_val]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [sum_val]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [← X.cutP_val hv hi' α s y, ← X.cutP_val hv hi' β s y,
    ← congrFun (congrFun (X.BA_val hi' α β) s) y]
  rfl

private lemma cov_val {i : ℕ} (hi : i < X.L) (α β : ι) (s : σ) (y : ι → ℝ) :
    (X.tw.cov i (vA hv) α β).1 s y = X.cov i v α β y := by
  unfold PolarTower.cov cov
  by_cases h : X.lev α ≤ i ∧ X.lev β ≤ i
  · have h' : X.tw.Cut i α β := h
    rw [ite_eq_left h, ite_eq_left h']
    change (X.PA i _).1 s y - (X.PA i _).1 s y * (X.PA i _).1 s y = _
    rw [X.PA_val hi, X.PA_val hi, X.PA_val hi]
    rfl
  · have h' : ¬ X.tw.Cut i α β := h
    rw [ite_eq_right h, ite_eq_right h']; rfl

private lemma covSum_val (α β : ι) : (X.tw.covSum (vA hv) α β).1 = fun _ => X.covSum v α β := by
  funext s y
  unfold PolarTower.covSum
  rw [sum_val]
  exact Finset.sum_congr rfl fun i hi =>
    congrArg (X.c i * ·) (X.cov_val hv (Finset.mem_range.mp hi) α β s y)

private lemma corr_match : X.corr v = X.tw.corr (vA hv) := by
  unfold corr PolarTower.corr
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    refine congrArg (X.c i * ·) (congrArg X.E (funext fun s => funext fun y => ?_))
    rw [sum_val]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [sum_val]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← X.cov_val hv (Finset.mem_range.mp hi) α β s y,
      ← X.cov_val hv (Finset.mem_range.mp hi) β α s y]
    rfl
  · refine congrArg X.E (funext fun s => funext fun y => ?_)
    rw [sum_val]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [sum_val]
    refine Finset.sum_congr rfl fun β _ => ?_
    have h1 : ∀ α β, X.covSum v α β y = (X.tw.covSum (vA hv) α β).1 s y :=
      fun α β => (congrFun (congrFun (X.covSum_val hv α β) s) y).symm
    have h2 : ∑ i ∈ Finset.range X.L, X.del i *
        (if X.lev α ≤ i ∧ X.lev β ≤ i then X.cond i (fun _ => X.covSum v β α) y else 0) =
        (∑ i ∈ Finset.range X.tw.L, X.tw.del i • if X.tw.Cut i α β then
          X.tw.P i (X.tw.covSum (vA hv) β α) else 0).1 s y := by
      rw [sum_val]
      refine Finset.sum_congr rfl fun i hi => congrArg (X.del i * ·) ?_
      by_cases h : X.lev α ≤ i ∧ X.lev β ≤ i
      · have h' : X.tw.Cut i α β := h
        rw [ite_eq_left h, ite_eq_left h', ← X.covSum_val hv β α]
        exact (X.PA_val (Finset.mem_range.mp hi) _ s y).symm
      · have h' : ¬ X.tw.Cut i α β := h
        rw [ite_eq_right h, ite_eq_right h']; rfl
    rw [h1 α β, h1 β α, h2]
    rfl

private lemma cross_match (A : X.Direction) : A.cross v = X.tw.cross A.A (vA hv) := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  refine congrArg (X.c i * ·) (congrArg X.E (funext fun s => funext fun y => ?_))
  rw [sum_val]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [sum_val]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [sum_val]
  refine Finset.sum_congr rfl fun β' _ => ?_
  rw [← X.cov_val hv hi' α β s y, ← congrFun (congrFun (X.BA_val hi' β' α) s) y]
  change _ = A.A β β' * ((X.tw.cov i (vA hv) α β).1 s y * (X.BA i β' α).1 s y)
  ring

end Match

private lemma trSq_val (A : X.Direction) (N : ι → ι → tameAlg ι σ) (s : σ) (y : ι → ℝ) :
    (PolarTower.trSq A.A N).1 s y = A.trSq fun α β => (N α β).1 s y := by
  unfold PolarTower.trSq Direction.trSq
  rw [sum_val]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [sum_val]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [sum_val]
  refine Finset.sum_congr rfl fun α' _ => ?_
  rw [sum_val]
  refine Finset.sum_congr rfl fun β' _ => ?_
  change (A.A α β * A.A α' β') * ((N β α').1 s y * (N β' α).1 s y) = _
  ring

private lemma T_match (A : X.Direction) : A.T = X.tw.trace A.A := by
  have h : X.tw.trace A.A = X.EA
      (PolarTower.trSq A.A (fun α β => ∑ l ∈ Finset.range X.L, X.c l • X.BA l α β) +
        ∑ i ∈ Finset.range X.L, X.c i • PolarTower.trSq A.A (X.BA i)) := by
    rw [map_add, map_sum]
    simp only [map_smul, smul_eq_mul]
    rfl
  rw [h]
  refine congrArg X.E (funext fun s => funext fun y => ?_)
  change _ = (PolarTower.trSq A.A (fun α β => ∑ l ∈ Finset.range X.L, X.c l • X.BA l α β)).1 s y +
    (∑ i ∈ Finset.range X.L, X.c i • PolarTower.trSq A.A (X.BA i)).1 s y
  rw [sum_val, X.trSq_val]
  simp only [X.HA_val]
  congr 1
  refine Finset.sum_congr rfl fun i hi => congrArg (X.c i * ·) ?_
  rw [X.trSq_val]
  simp only [X.BA_val (Finset.mem_range.mp hi)]

/-- Positivity by conditional increments, polarized against `A p`. -/
theorem polarized (A : X.Direction) {v : ι → Fn ι σ} (hv : ∀ α, TameS (v α)) (t : ℝ) :
    0 ≤ X.energy v + X.corr v + 4 * t * A.cross v + 2 * t ^ 2 * A.T := by
  rw [X.energy_match hv, X.corr_match hv, X.cross_match hv, X.T_match]
  exact X.tw.polarized A.symm A.block (vA hv) t
theorem corr_le {v : ι → Fn ι σ} (hv : ∀ α, TameS (v α)) : X.corr v ≤ X.energy v := by
  rw [X.energy_match hv, X.corr_match hv]
  exact X.tw.corr_le (vA hv)

end SpinGlass.Chain
