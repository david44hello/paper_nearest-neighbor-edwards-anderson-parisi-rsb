-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.RecChain
public import SpinGlass.Proofs.ChainScore

/-! The trace `T` and the mean of `U` in the levels of the recursion. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass
variable {k : ℕ}

/-- The cross terms of the levels cancel in the sum of the squares. -/
theorem telescope_form {V : Type*} [AddCommGroup V] [Module ℝ V] (b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hb : ∀ v w, b v w = b w v) {L : ℕ} {a : ℕ → ℝ} (ha : ∀ m ≤ L, 0 < a m) (top : a L = 1)
    (v : ℕ → V) :
    b (∑ l ∈ Finset.range L, (a (l + 1) - a l) • v l)
        (∑ l ∈ Finset.range L, (a (l + 1) - a l) • v l) +
      ∑ i ∈ Finset.range L, ((a i)⁻¹ - (a (i + 1))⁻¹) *
        b (a i • v i - ∑ l ∈ Finset.range i, (a (l + 1) - a l) • v l)
          (a i • v i - ∑ l ∈ Finset.range i, (a (l + 1) - a l) • v l) =
      ∑ i ∈ Finset.range L, (a (i + 1) - a i) * b (v i) (v i) := by
  have key : ∀ j ≤ L, (a j)⁻¹ * b (∑ l ∈ Finset.range j, (a (l + 1) - a l) • v l)
        (∑ l ∈ Finset.range j, (a (l + 1) - a l) • v l) +
      ∑ i ∈ Finset.range j, ((a i)⁻¹ - (a (i + 1))⁻¹) *
        b (a i • v i - ∑ l ∈ Finset.range i, (a (l + 1) - a l) • v l)
          (a i • v i - ∑ l ∈ Finset.range i, (a (l + 1) - a l) • v l) =
      ∑ i ∈ Finset.range j, (a (i + 1) - a i) * b (v i) (v i) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have h1 := (ha j (by omega)).ne'
      have h2 := (ha (j + 1) hj).ne'
      rw [Finset.sum_range_succ (fun i => (a (i + 1) - a i) * b (v i) (v i)), ← ih (by omega),
        Finset.sum_range_succ (fun l => (a (l + 1) - a l) • v l), Finset.sum_range_succ]
      generalize ∑ l ∈ Finset.range j, (a (l + 1) - a l) • v l = s
      simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul, hb s (v j)]
      field_simp
      ring
  have h := key L le_rfl
  rwa [top, inv_one, one_mul] at h

private lemma pd_const {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (α : ι) (y : ι → ℝ) : pd α (fun _ : ι → ℝ => c) y = 0 := by
  simp [pd, (hasFDerivAt_const c y).fderiv]

private lemma pd_const_mul {ι : Type} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (c : ℝ) (α : ι) (y : ι → ℝ) :
    pd α (fun x => c * f x) y = c * pd α f y := by
  have h := pd_mul (contDiff_const : ContDiff ℝ 1 (fun _ : ι → ℝ => c)) hf α y
  rw [pd_const] at h
  simpa using h

private lemma pd_sub {ι : Type} [Fintype ι] [DecidableEq ι]
    {f g : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (α : ι) (y : ι → ℝ) :
    pd α (fun x => f x - g x) y = pd α f y - pd α g y := by
  have h : (fun x => f x - g x) = fun x => f x + (-1 : ℝ) * g x := funext fun x => by ring
  rw [h, pd_add hf (contDiff_const.mul hg), pd_const_mul hg]
  ring

private lemma pd_finset_sum_aux {ι σ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq σ]
    (s : Finset σ) {F : σ → (ι → ℝ) → ℝ} (hF : ∀ i ∈ s, ContDiff ℝ 1 (F i))
    (α : ι) (y : ι → ℝ) :
    ContDiff ℝ 1 (fun x => ∑ i ∈ s, F i x) ∧
    pd α (fun x => ∑ i ∈ s, F i x) y = ∑ i ∈ s, pd α (F i) y := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using (contDiff_const : ContDiff ℝ 1 (fun _ : ι → ℝ => (0 : ℝ))), ?_⟩
    simpa using pd_const (0 : ℝ) α y
  | insert a s ha ih =>
    have ha' : ContDiff ℝ 1 (F a) := hF a (Finset.mem_insert_self a s)
    have hs' : ∀ i ∈ s, ContDiff ℝ 1 (F i) := fun i hi => hF i (Finset.mem_insert_of_mem hi)
    obtain ⟨hcd, hpd⟩ := ih hs'
    have hfun : (fun x => ∑ i ∈ insert a s, F i x) =
        fun x => F a x + ∑ i ∈ s, F i x := funext fun x => Finset.sum_insert ha
    rw [hfun]
    refine ⟨ha'.add hcd, ?_⟩
    rw [pd_add ha' hcd α y, hpd, Finset.sum_insert ha]

private lemma E_add {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
    (X : Chain ι σ) {b b' : Chain.Fn ι σ} (hb : Chain.TameS b) (hb' : Chain.TameS b') :
    X.E (fun s y => b s y + b' s y) = X.E b + X.E b' := by
  unfold Chain.E
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have heq : (fun y => Real.exp (X.J s y) * (b s y + b' s y)) =
      fun y => Real.exp (X.J s y) * b s y + Real.exp (X.J s y) * b' s y :=
    funext fun y => mul_add _ _ _
  rw [heq, integral_add (X.integrable_E hb s) (X.integrable_E hb' s)]

private lemma E_sub {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
    (X : Chain ι σ) {b b' : Chain.Fn ι σ} (hb : Chain.TameS b) (hb' : Chain.TameS b') :
    X.E (fun s y => b s y - b' s y) = X.E b - X.E b' := by
  unfold Chain.E
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have heq : (fun y => Real.exp (X.J s y) * (b s y - b' s y)) =
      fun y => Real.exp (X.J s y) * b s y - Real.exp (X.J s y) * b' s y :=
    funext fun y => mul_sub _ _ _
  rw [heq, integral_sub (X.integrable_E hb s) (X.integrable_E hb' s)]

private lemma E_const_mul {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
    (X : Chain ι σ) (c : ℝ) (b : Chain.Fn ι σ) :
    X.E (fun s y => c * b s y) = c * X.E b := by
  unfold Chain.E
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have heq : (fun y => Real.exp (X.J s y) * (c * b s y)) =
      fun y => c * (Real.exp (X.J s y) * b s y) := funext fun y => by ring
  rw [heq, integral_const_mul]

private lemma E_finset_sum {ι σ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
    [DecidableEq τ] (X : Chain ι σ) (t : Finset τ) (f : τ → Chain.Fn ι σ)
    (hf : ∀ i ∈ t, Chain.TameS (f i)) :
    X.E (fun s y => ∑ i ∈ t, f i s y) = ∑ i ∈ t, X.E (f i) := by
  induction t using Finset.induction_on with
  | empty => simp [Chain.E]
  | insert a t ha ih =>
    have hfun : (fun s y => ∑ i ∈ insert a t, f i s y) =
        fun s y => f a s y + ∑ i ∈ t, f i s y :=
      funext fun s => funext fun y => Finset.sum_insert ha
    have ha' : Chain.TameS (f a) := hf a (Finset.mem_insert_self a t)
    have ht' : ∀ i ∈ t, Chain.TameS (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum : Chain.TameS (fun s y => ∑ i ∈ t, f i s y) :=
      fun s => Reg.sum t fun i hi => ht' i hi s
    rw [hfun, E_add X ha' hsum, ih ht', Finset.sum_insert ha]

private lemma sum_by_parts_zero (a φ : ℕ → ℝ) :
    ∀ j : ℕ, (∀ m ≤ j, a m ≠ 0) →
      ∑ i ∈ Finset.range j, ((a i)⁻¹ - (a (i + 1))⁻¹) *
        (a i * φ i - ∑ l ∈ Finset.range i, (a (l + 1) - a l) * φ l) =
      (a j)⁻¹ * ∑ l ∈ Finset.range j, (a (l + 1) - a l) * φ l
  | 0, _ => by simp
  | j + 1, ha => by
    have hj : a j ≠ 0 := ha j (Nat.le_succ j)
    have hj1 : a (j + 1) ≠ 0 := ha (j + 1) le_rfl
    have ih := sum_by_parts_zero a φ j (fun m hm => ha m (hm.trans (Nat.le_succ j)))
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    generalize ∑ l ∈ Finset.range j, (a (l + 1) - a l) * φ l = S
    field_simp
    ring

private lemma vec_sum_apply {σ : Type*} (t : Finset σ) (f : σ → Vec k) (p : Fin k) :
    (∑ s ∈ t, f s) p = ∑ s ∈ t, f s p := by
  induction t using Finset.cons_induction with
  | empty => rfl
  | cons a t ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    change f a p + (∑ s ∈ t, f s) p = f a p + ∑ s ∈ t, f s p
    rw [ih]

private lemma inner_toLp (s : Vec k) (x : Fin k → ℝ) :
    inner ℝ s (WithLp.toLp 2 x) = ∑ r : Fin k, s r * x r := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [RCLike.inner_apply, mul_comm]

private def matForm {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
    {X : Chain ι σ} (A : X.Direction) :
    (ι → ι → ℝ) →ₗ[ℝ] (ι → ι → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun M M' => ∑ α, ∑ β, ∑ α', ∑ β', A.A α β * M β α' * A.A α' β' * M' β' α)
    (fun M₁ M₂ M' => by
      simp only [Pi.add_apply]
      simp_rw [mul_add, add_mul, Finset.sum_add_distrib])
    (fun c M M' => by
      simp only [Pi.smul_apply, smul_eq_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
        Finset.sum_congr rfl fun α' _ => Finset.sum_congr rfl fun β' _ => by ring)
    (fun M M₁ M₂ => by
      simp only [Pi.add_apply]
      simp_rw [mul_add, Finset.sum_add_distrib])
    (fun c M M' => by
      simp only [Pi.smul_apply, smul_eq_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
        Finset.sum_congr rfl fun α' _ => Finset.sum_congr rfl fun β' _ => by ring)

private lemma matForm_symm {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
    {X : Chain ι σ} (A : X.Direction) (M M' : ι → ι → ℝ) :
    matForm A M M' = matForm A M' M := by
  change (∑ α, ∑ β, ∑ α', ∑ β', A.A α β * M β α' * A.A α' β' * M' β' α) =
    ∑ α', ∑ β', ∑ α, ∑ β, A.A α' β' * M' β' α * A.A α β * M β α'
  have h1 : (∑ α, ∑ β, ∑ α', ∑ β', A.A α β * M β α' * A.A α' β' * M' β' α) =
      ∑ α, ∑ α', ∑ β, ∑ β', A.A α β * M β α' * A.A α' β' * M' β' α :=
    Finset.sum_congr rfl fun α _ => Finset.sum_comm
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun α' _ => ?_
  have h2 : (∑ α, ∑ β, ∑ β', A.A α β * M β α' * A.A α' β' * M' β' α) =
      ∑ α, ∑ β', ∑ β, A.A α β * M β α' * A.A α' β' * M' β' α :=
    Finset.sum_congr rfl fun α _ => Finset.sum_comm
  rw [h2, Finset.sum_comm]
  exact Finset.sum_congr rfl fun β' _ => Finset.sum_congr rfl fun α _ =>
    Finset.sum_congr rfl fun β _ => by ring

private def vecForm {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
    {X : Chain ι σ} (A : X.Direction) :
    (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun u v => ∑ α, ∑ β, A.A α β * u α * v β)
    (fun u₁ u₂ v => by
      simp only [Pi.add_apply]
      simp_rw [mul_add, add_mul, Finset.sum_add_distrib])
    (fun c u v => by
      simp only [Pi.smul_apply, smul_eq_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring)
    (fun u v₁ v₂ => by
      simp only [Pi.add_apply]
      simp_rw [mul_add, Finset.sum_add_distrib])
    (fun c u v => by
      simp only [Pi.smul_apply, smul_eq_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring)

private lemma vecForm_symm {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
    {X : Chain ι σ} (A : X.Direction) (u v : ι → ℝ) :
    vecForm A u v = vecForm A v u := by
  change (∑ α, ∑ β, A.A α β * u α * v β) = ∑ β, ∑ α, A.A β α * v β * u α
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
  rw [A.symm α β]
  ring

private lemma sum_mul_sum_trace {ι κ : Type} [Fintype ι] [Fintype κ]
    (f g : ι → κ → ℝ) :
    ∑ α : ι, ∑ α' : ι, (∑ p : κ, f α p * g α' p) * (∑ q : κ, f α' q * g α q) =
    ∑ q : κ, ∑ p : κ, (∑ α : ι, g α q * f α p) * (∑ α' : ι, g α' p * f α' q) := by
  calc
    ∑ α : ι, ∑ α' : ι, (∑ p : κ, f α p * g α' p) * (∑ q : κ, f α' q * g α q)
      = ∑ α : ι, ∑ α' : ι, ∑ p : κ, ∑ q : κ, (g α q * f α p) * (g α' p * f α' q) := by
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun α' _ => ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    _ = ∑ x : ι × ι, ∑ y : κ × κ, (g x.1 y.2 * f x.1 y.1) * (g x.2 y.1 * f x.2 y.2) := by
          simp only [Fintype.sum_prod_type]
    _ = ∑ y : κ × κ, ∑ x : ι × ι, (g x.1 y.2 * f x.1 y.1) * (g x.2 y.1 * f x.2 y.2) :=
          Finset.sum_comm
    _ = ∑ p : κ, ∑ q : κ, ∑ α : ι, ∑ α' : ι, (g α q * f α p) * (g α' p * f α' q) := by
          simp only [Fintype.sum_prod_type]
    _ = ∑ q : κ, ∑ p : κ, ∑ α : ι, ∑ α' : ι, (g α q * f α p) * (g α' p * f α' q) :=
          Finset.sum_comm
    _ = ∑ q : κ, ∑ p : κ, (∑ α : ι, g α q * f α p) * (∑ α' : ι, g α' p * f α' q) := by
          refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum]

private lemma vecForm_sum_smat {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
    {X : Chain ι σ} (A : X.Direction) (m₁ m₂ : ι → Fin k → ℝ) (x₁ x₂ : Fin k → ℝ) :
    vecForm A (fun α => ∑ p, m₁ α p * x₁ p) (fun β => ∑ q, m₂ β q * x₂ q) =
      ∑ p, ∑ q, (∑ α, ∑ β, m₁ α p * A.A α β * m₂ β q) * (x₁ p * x₂ q) := by
  calc
    vecForm A (fun α => ∑ p, m₁ α p * x₁ p) (fun β => ∑ q, m₂ β q * x₂ q)
      = ∑ α, ∑ β, ∑ p, ∑ q, (m₁ α p * A.A α β * m₂ β q) * (x₁ p * x₂ q) := by
          change (∑ α, ∑ β, A.A α β * (∑ p, m₁ α p * x₁ p) * (∑ q, m₂ β q * x₂ q)) = _
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
          rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← mul_assoc, Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ => by ring
    _ = ∑ x : ι × ι, ∑ y : Fin k × Fin k,
          (m₁ x.1 y.1 * A.A x.1 x.2 * m₂ x.2 y.2) * (x₁ y.1 * x₂ y.2) := by
          simp only [Fintype.sum_prod_type]
    _ = ∑ y : Fin k × Fin k, ∑ x : ι × ι,
          (m₁ x.1 y.1 * A.A x.1 x.2 * m₂ x.2 y.2) * (x₁ y.1 * x₂ y.2) :=
          Finset.sum_comm
    _ = ∑ p, ∑ q, ∑ α, ∑ β, (m₁ α p * A.A α β * m₂ β q) * (x₁ p * x₂ q) := by
          simp only [Fintype.sum_prod_type]
    _ = ∑ p, ∑ q, (∑ α, ∑ β, m₁ α p * A.A α β * m₂ β q) * (x₁ p * x₂ q) := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          simp_rw [Finset.sum_mul]

namespace Tower
variable {ν : FiniteLaw k} {L : ℕ} (W : Tower ν L)

/-- The direction of the covariance of the position after the increment `i`. -/
def aplus (A : W.chain.Direction) (i : ℕ) : Mat k := Matrix.of fun p q => ∑ α, ∑ β,
  if (α.1 : ℕ) ≤ i ∧ (β.1 : ℕ) ≤ i then W.B α.1 p α.2 * A.A α β * W.B β.1 q β.2 else 0

private def smat (m : ℕ) (α : Fin L × Fin k) (p : Fin k) : ℝ :=
  if (α.1 : ℕ) < m then W.B α.1 p α.2 else 0

private lemma S_eq_affine (m : ℕ) (y : Fin L × Fin k → ℝ) :
    W.S m y = affine (W.smat m) 0 y := by
  ext p
  simp only [Tower.S, affine, smat, Pi.zero_apply, zero_add]
  refine Finset.sum_congr rfl fun α _ => ?_
  split_ifs <;> ring

private lemma S_coord_mild (m : ℕ) (p : Fin k) :
    Mild (∅ : Finset (Fin L × Fin k)) (fun y => W.S m y p) := by
  have h : (fun y => W.S m y p) = fun y => ∑ α : Fin L × Fin k, W.smat m α p * y α :=
    funext fun y => by
      simp only [Tower.S, smat]
      refine Finset.sum_congr rfl fun α _ => ?_
      split_ifs <;> ring
  rw [h]
  exact Mild.sum Finset.univ fun α _ => (mild_coord α).const_mul (W.smat m α p)

private lemma phi_mild {l : ℕ} (hl : l < L) :
    Mild (∅ : Finset (Fin L × Fin k)) (fun y => W.F (l + 1) (W.S (l + 1) y)) :=
  (W.bound (l + 1) (by omega)).mild.comp (W.S_coord_mild (l + 1))

private lemma pd_F_tame {m : ℕ} (hm : m ≤ L) (p : Fin k) : Tame (pd p (W.F m)) :=
  ((W.bound m hm).mild.2 p).mono (Finset.empty_subset _)

private lemma pd_F_S_tame {m : ℕ} (hm : m ≤ L) (p : Fin k) :
    Tame (fun y => pd p (W.F m) (W.S m y)) := by
  have h : (fun y => pd p (W.F m) (W.S m y)) = fun y => pd p (W.F m) (affine (W.smat m) 0 y) :=
    funext fun y => congrArg (pd p (W.F m)) (W.S_eq_affine m y)
  rw [h]
  exact (W.pd_F_tame hm p).comp_affine (W.smat m) 0

private lemma pd_S (m : ℕ) (p : Fin k) (α : Fin L × Fin k) (y : Fin L × Fin k → ℝ) :
    pd α (fun u => W.S m u p) y = W.smat m α p := by
  have h : (fun u => W.S m u p) = fun u => ∑ γ : Fin L × Fin k, W.smat m γ p * u γ :=
    funext fun u => by
      simp only [Tower.S, smat]
      refine Finset.sum_congr rfl fun γ _ => ?_
      split_ifs <;> ring
  rw [h]
  have hcd : ∀ γ ∈ (Finset.univ : Finset (Fin L × Fin k)),
      ContDiff ℝ 1 (fun u : Fin L × Fin k → ℝ => W.smat m γ p * u γ) :=
    fun γ _ => ((mild_coord (W := ∅) γ).const_mul (W.smat m γ p)).1
  rw [(pd_finset_sum_aux Finset.univ hcd α y).2, Finset.sum_eq_single α]
  · rw [pd_const_mul (mild_coord (W := ∅) α).1, pd_coord, if_pos rfl, mul_one]
  · intro γ _ hγα
    rw [pd_const_mul (mild_coord (W := ∅) γ).1, pd_coord, if_neg (Ne.symm hγα), mul_zero]
  · intro h; exact absurd (Finset.mem_univ α) h

private lemma pd_phi {l : ℕ} (hl : l < L) (β : Fin L × Fin k) (y : Fin L × Fin k → ℝ) :
    pd β (fun u => W.F (l + 1) (W.S (l + 1) u)) y =
      ∑ q : Fin k, W.smat (l + 1) β q * pd q (W.F (l + 1)) (W.S (l + 1) y) := by
  have hS : (fun u => W.F (l + 1) (W.S (l + 1) u)) =
      fun u => W.F (l + 1) (affine (W.smat (l + 1)) 0 u) :=
    funext fun u => congrArg (W.F (l + 1)) (W.S_eq_affine (l + 1) u)
  rw [hS, pd_comp_affine (W.bound (l + 1) (by omega)).mild.1]
  simp_rw [← W.S_eq_affine (l + 1) y]

private lemma pd_pd_phi {l : ℕ} (hl : l < L) (α β : Fin L × Fin k) (y : Fin L × Fin k → ℝ) :
    pd α (pd β (fun u => W.F (l + 1) (W.S (l + 1) u))) y =
      ∑ p : Fin k, ∑ q : Fin k,
        W.smat (l + 1) α p * W.smat (l + 1) β q * W.hess (l + 1) (W.S (l + 1) y) p q := by
  have h1 : pd β (fun u => W.F (l + 1) (W.S (l + 1) u)) =
      fun u => ∑ q : Fin k, W.smat (l + 1) β q * pd q (W.F (l + 1)) (W.S (l + 1) u) :=
    funext (W.pd_phi hl β)
  rw [h1]
  have hcd : ∀ q ∈ (Finset.univ : Finset (Fin k)),
      ContDiff ℝ 1 (fun u => W.smat (l + 1) β q * pd q (W.F (l + 1)) (W.S (l + 1) u)) :=
    fun q _ => contDiff_const.mul (W.pd_F_S_tame (by omega) q).mild.1
  rw [(pd_finset_sum_aux Finset.univ hcd α y).2]
  have hterm : ∀ q : Fin k,
      pd α (fun u => W.smat (l + 1) β q * pd q (W.F (l + 1)) (W.S (l + 1) u)) y =
        ∑ p : Fin k, W.smat (l + 1) α p * W.smat (l + 1) β q *
          W.hess (l + 1) (W.S (l + 1) y) p q := by
    intro q
    rw [pd_const_mul (W.pd_F_S_tame (by omega) q).mild.1]
    have hS : (fun u => pd q (W.F (l + 1)) (W.S (l + 1) u)) =
        fun u => pd q (W.F (l + 1)) (affine (W.smat (l + 1)) 0 u) :=
      funext fun u => congrArg (pd q (W.F (l + 1))) (W.S_eq_affine (l + 1) u)
    rw [hS, pd_comp_affine ((W.bound (l + 1) (by omega)).mild.2 q).mild.1, Finset.mul_sum]
    simp_rw [← W.S_eq_affine (l + 1) y]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Tower.hess, Matrix.of_apply]
    ring
  simp_rw [hterm]
  exact Finset.sum_comm

private lemma pd_g {i : ℕ} (hi : i < L) (β : Fin L × Fin k) (y : Fin L × Fin k → ℝ) :
    pd β (W.g i) y = W.a i * pd β (fun u => W.F (i + 1) (W.S (i + 1) u)) y -
      ∑ l ∈ Finset.range i, (W.a (l + 1) - W.a l) *
        pd β (fun u => W.F (l + 1) (W.S (l + 1) u)) y := by
  unfold Tower.g
  have h1 : ContDiff ℝ 1 (fun u => W.a i * W.F (i + 1) (W.S (i + 1) u)) :=
    contDiff_const.mul (W.phi_mild hi).1
  have h2 : ∀ l ∈ Finset.range i,
      ContDiff ℝ 1 (fun u => (W.a (l + 1) - W.a l) * W.F (l + 1) (W.S (l + 1) u)) :=
    fun l hl => contDiff_const.mul (W.phi_mild (by have := Finset.mem_range.mp hl; omega)).1
  have h2_aux := pd_finset_sum_aux (Finset.range i) h2 β y
  rw [pd_sub (h1.sub h2_aux.1) contDiff_const, pd_const, sub_zero,
    pd_sub h1 h2_aux.1, pd_const_mul (W.phi_mild hi).1, h2_aux.2]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [pd_const_mul (W.phi_mild (by have := Finset.mem_range.mp hl; omega)).1]

private lemma pd_pd_g {i : ℕ} (hi : i < L) (α β : Fin L × Fin k) (y : Fin L × Fin k → ℝ) :
    pd α (pd β (W.g i)) y = W.a i * pd α (pd β (fun u => W.F (i + 1) (W.S (i + 1) u))) y -
      ∑ l ∈ Finset.range i, (W.a (l + 1) - W.a l) *
        pd α (pd β (fun u => W.F (l + 1) (W.S (l + 1) u))) y := by
  have hg : pd β (W.g i) = fun u => W.a i * pd β (fun u => W.F (i + 1) (W.S (i + 1) u)) u -
      ∑ l ∈ Finset.range i, (W.a (l + 1) - W.a l) *
        pd β (fun u => W.F (l + 1) (W.S (l + 1) u)) u := funext (W.pd_g hi β)
  rw [hg]
  have h1 : ContDiff ℝ 1 (fun u => W.a i * pd β (fun u => W.F (i + 1) (W.S (i + 1) u)) u) :=
    contDiff_const.mul ((W.phi_mild hi).2 β).mild.1
  have h2 : ∀ l ∈ Finset.range i,
      ContDiff ℝ 1 (fun u => (W.a (l + 1) - W.a l) * pd β (fun u => W.F (l + 1) (W.S (l + 1) u)) u) :=
    fun l hl => contDiff_const.mul
      ((W.phi_mild (by have := Finset.mem_range.mp hl; omega)).2 β).mild.1
  have h2_aux := pd_finset_sum_aux (Finset.range i) h2 α y
  rw [pd_sub h1 h2_aux.1, pd_const_mul ((W.phi_mild hi).2 β).mild.1, h2_aux.2]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [pd_const_mul ((W.phi_mild (by have := Finset.mem_range.mp hl; omega)).2 β).mild.1]

private lemma pd_J (s : ν.supp) (α : Fin L × Fin k) (y : Fin L × Fin k → ℝ) :
    W.chain.p α s y = (∑ p : Fin k, W.smat L α p * (s : Vec k) p) -
      ∑ l ∈ Finset.range L, (W.a (l + 1) - W.a l) *
        pd α (fun u => W.F (l + 1) (W.S (l + 1) u)) y := by
  change pd α (W.J s) y = _
  unfold Tower.J
  have hlin : ∀ p ∈ (Finset.univ : Finset (Fin k)),
      ContDiff ℝ 1 (fun u : Fin L × Fin k → ℝ => (s : Vec k) p * W.S L u p) :=
    fun p _ => ((W.S_coord_mild L p).const_mul _).1
  have hlin_aux := pd_finset_sum_aux Finset.univ hlin α y
  have hphi : ∀ l ∈ Finset.range L,
      ContDiff ℝ 1 (fun u : Fin L × Fin k → ℝ =>
        (W.a (l + 1) - W.a l) * W.F (l + 1) (W.S (l + 1) u)) :=
    fun l hl => ((W.phi_mild (Finset.mem_range.mp hl)).const_mul _).1
  have hphi_aux := pd_finset_sum_aux (Finset.range L) hphi α y
  have h1 : ContDiff ℝ 1 (fun u : Fin L × Fin k → ℝ => W.h s + ∑ p, (s : Vec k) p * W.S L u p) :=
    contDiff_const.add hlin_aux.1
  rw [pd_sub (h1.sub hphi_aux.1) contDiff_const, pd_const, sub_zero,
    pd_sub h1 hphi_aux.1, pd_add contDiff_const hlin_aux.1, pd_const, zero_add,
    hlin_aux.2, hphi_aux.2]
  congr 1
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [pd_const_mul (W.S_coord_mild L p).1, W.pd_S L p α y, mul_comm]
  · refine Finset.sum_congr rfl fun l hl => ?_
    rw [pd_const_mul (W.phi_mild (Finset.mem_range.mp hl)).1]

private lemma H_eq (α β : Fin L × Fin k) (y : Fin L × Fin k → ℝ) :
    W.chain.H α β y = ∑ l ∈ Finset.range L, (W.a (l + 1) - W.a l) *
      pd α (pd β (fun u => W.F (l + 1) (W.S (l + 1) u))) y := by
  change (∑ i ∈ Finset.range L, ((W.a i)⁻¹ - (W.a (i + 1))⁻¹) * pd α (pd β (W.g i)) y) = _
  have h1 : (∑ i ∈ Finset.range L, ((W.a i)⁻¹ - (W.a (i + 1))⁻¹) * pd α (pd β (W.g i)) y) =
      ∑ i ∈ Finset.range L, ((W.a i)⁻¹ - (W.a (i + 1))⁻¹) *
        (W.a i * pd α (pd β (fun u => W.F (i + 1) (W.S (i + 1) u))) y -
          ∑ l ∈ Finset.range i, (W.a (l + 1) - W.a l) *
            pd α (pd β (fun u => W.F (l + 1) (W.S (l + 1) u))) y) :=
    Finset.sum_congr rfl fun i hi => by rw [W.pd_pd_g (Finset.mem_range.mp hi)]
  rw [h1, sum_by_parts_zero W.a (fun l => pd α (pd β (fun u => W.F (l + 1) (W.S (l + 1) u))) y)
    L (fun m hm => (W.times.pos_all m hm).ne'), W.times.top, inv_one, one_mul]

private lemma sum_smat_A_smat (A : W.chain.Direction) {l i : ℕ} (hli : l ≤ i) (p q : Fin k) :
    ∑ α, ∑ β, W.smat (l + 1) α p * A.A α β * W.smat (i + 1) β q = W.aplus A l p q := by
  simp only [Tower.aplus, Matrix.of_apply]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  by_cases hα : (α.1 : ℕ) ≤ l
  · by_cases hβ : (β.1 : ℕ) ≤ l
    · have hα' : (α.1 : ℕ) < l + 1 := by omega
      have hβ' : (β.1 : ℕ) < i + 1 := by omega
      simp [smat, hα, hβ, hα', hβ']
    · have hne : W.chain.lev α ≠ W.chain.lev β := by
        change (α.1 : ℕ) ≠ (β.1 : ℕ)
        omega
      rw [A.block α β hne]
      simp [hβ]
  · have hα' : ¬ (α.1 : ℕ) < l + 1 := by omega
    simp [smat, hα, hα']

private lemma sum_smat_L_A_smat_L (A : W.chain.Direction) (p q : Fin k) :
    ∑ α, ∑ β, W.smat L α p * A.A α β * W.smat L β q = W.aplus A (L - 1) p q := by
  by_cases hL : L = 0
  · subst hL
    simp only [Tower.aplus, Matrix.of_apply]
    exact Finset.sum_congr rfl fun α _ => Fin.elim0 α.1
  · have h : L - 1 + 1 = L := by omega
    have h' := W.sum_smat_A_smat A (le_refl (L - 1)) p q
    rwa [h] at h'

private lemma sum_smat_L_A_smat (A : W.chain.Direction) {i : ℕ} (hi : i < L) (p q : Fin k) :
    ∑ α, ∑ β, W.smat L α p * A.A α β * W.smat (i + 1) β q = W.aplus A i p q := by
  simp only [Tower.aplus, Matrix.of_apply]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  by_cases hβ : (β.1 : ℕ) ≤ i
  · by_cases hα : (α.1 : ℕ) ≤ i
    · have hαL : (α.1 : ℕ) < L := α.1.2
      have hβ' : (β.1 : ℕ) < i + 1 := by omega
      simp [smat, hα, hβ, hαL, hβ']
    · have hne : W.chain.lev α ≠ W.chain.lev β := by
        change (α.1 : ℕ) ≠ (β.1 : ℕ)
        omega
      rw [A.block α β hne]
      simp [hα]
  · have hβ' : ¬ (β.1 : ℕ) < i + 1 := by omega
    simp [smat, hβ, hβ']

private lemma pull_pd (p : Fin k) (n m : ℕ) (hmn : m + n ≤ L) (x : Fin k → ℝ) :
    W.pull (pd p (W.F (m + n))) n m x = pd p (W.F m) x := by
  induction n generalizing m x with
  | zero => simp [Tower.pull]
  | succ n ih =>
    have hm : m < L := by omega
    have hidx : m + (n + 1) = (m + 1) + n := by omega
    rw [hidx, Tower.pull]
    have hfun : W.pull (pd p (W.F ((m + 1) + n))) n (m + 1) = pd p (W.F (m + 1)) :=
      funext (ih (m + 1) (by omega))
    rw [hfun]
    exact ((step_bound (W.times.pos_all m (by omega)) (W.times.le_one m (by omega)) (W.B m)
      (W.bound (m + 1) (by omega)) (W.step m hm)).2.1 p x).symm

private def rightSpliceMat (i : ℕ) (β α : Fin L × Fin k) : ℝ :=
  if ¬ (α.1 : ℕ) ≤ i ∧ β = α then 1 else 0

private lemma splice_eq_affine (i : ℕ) (y z : Fin L × Fin k → ℝ) :
    W.chain.splice i y z =
      affine (rightSpliceMat (k := k) (L := L) i)
        (fun α => if (α.1 : ℕ) ≤ i then y α else 0) z := by
  ext α
  change (if (α.1 : ℕ) ≤ i then y α else z α) =
    (if (α.1 : ℕ) ≤ i then y α else 0) +
      ∑ β : Fin L × Fin k, (if ¬ (α.1 : ℕ) ≤ i ∧ β = α then (1 : ℝ) else 0) * z β
  by_cases hα : (α.1 : ℕ) ≤ i
  · simp [hα]
  · rw [if_neg hα, if_neg hα, zero_add, Finset.sum_eq_single α]
    · simp [hα]
    · intro β _ hβα; simp [hβα]
    · intro h; exact absurd (Finset.mem_univ α) h

private lemma tame_comp_splice {f : (Fin L × Fin k → ℝ) → ℝ} (hf : Tame f)
    (i : ℕ) (y : Fin L × Fin k → ℝ) :
    Tame (fun z => f (W.chain.splice i y z)) := by
  have h : (fun z => f (W.chain.splice i y z)) =
      fun z => f (affine (rightSpliceMat (k := k) (L := L) i)
        (fun α => if (α.1 : ℕ) ≤ i then y α else 0) z) :=
    funext fun z => congrArg f (W.splice_eq_affine i y z)
  rw [h]
  exact hf.comp_affine _ _

private lemma sum_exp_J_mul_spin (p : Fin k) (u : Fin L × Fin k → ℝ) :
    ∑ s : ν.supp, Real.exp (W.J s u) * (s : Vec k) p =
      ∑ s : ν.supp, Real.exp (W.J s u) * pd p (W.F L) (W.S L u) := by
  let x := W.S L u
  let C := (∑ l ∈ Finset.range L, (W.a (l + 1) - W.a l) * W.F (l + 1) (W.S (l + 1) u)) +
    W.a 0 * W.F 0 0
  let w : Vec k → ℝ := fun s => Real.exp (W.h s + inner ℝ s (WithLp.toLp 2 x))
  have hJ : ∀ s : ν.supp, Real.exp (W.J s u) = Real.exp (-C) * w s := by
    intro s
    have h1 : W.J s u = (W.h s + inner ℝ (s : Vec k) (WithLp.toLp 2 x)) + (-C) := by
      rw [inner_toLp]
      unfold Tower.J
      dsimp only [x, C]
      ring
    rw [h1, Real.exp_add, mul_comm]
  have hFL : W.F L = fun z => ν.terminal W.h (WithLp.toLp 2 z) := funext W.last
  have hgrad : pd p (W.F L) x = (∑ s ∈ ν.supp, w s)⁻¹ * ∑ s ∈ ν.supp, w s * s p := by
    rw [hFL, terminal_grad]
    unfold FiniteLaw.spinMean
    change (∑ s ∈ ν.supp, w s)⁻¹ * (∑ s ∈ ν.supp, w s • s) p = _
    rw [vec_sum_apply]
    rfl
  have hZ : 0 < ∑ s ∈ ν.supp, w s :=
    Finset.sum_pos (fun s _ => Real.exp_pos _) ν.nonempty
  calc
    ∑ s : ν.supp, Real.exp (W.J s u) * (s : Vec k) p
      = ∑ s : ν.supp, Real.exp (-C) * (w s * (s : Vec k) p) :=
          Finset.sum_congr rfl fun s _ => by rw [hJ s, mul_assoc]
    _ = Real.exp (-C) * ∑ s : ν.supp, w s * (s : Vec k) p := (Finset.mul_sum _ _ _).symm
    _ = Real.exp (-C) * ∑ s ∈ ν.supp, w s * s p := by
          rw [Finset.sum_coe_sort ν.supp (fun s => w s * s p)]
    _ = Real.exp (-C) * ((∑ s ∈ ν.supp, w s) * ((∑ s ∈ ν.supp, w s)⁻¹ * ∑ s ∈ ν.supp, w s * s p)) := by
          rw [mul_inv_cancel_left₀ hZ.ne']
    _ = Real.exp (-C) * ((∑ s : ν.supp, w s) * pd p (W.F L) x) := by
          rw [← hgrad, Finset.sum_coe_sort ν.supp w]
    _ = ∑ s : ν.supp, Real.exp (-C) * w s * pd p (W.F L) x := by
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => by ring
    _ = ∑ s : ν.supp, Real.exp (W.J s u) * pd p (W.F L) (W.S L u) :=
          Finset.sum_congr rfl fun s _ => by rw [hJ s]

/-- The conditional mean of the spin is the gradient of the level. -/
theorem cond_spin {i : ℕ} (hi : i < L) (p : Fin k) (y : Fin L × Fin k → ℝ) :
    W.chain.cond i (fun s _ => (s : Vec k) p) y = pd p (W.F (i + 1)) (W.S (i + 1) y) := by
  have heq : W.chain.cond i (fun s _ => (s : Vec k) p) y =
      W.chain.cond i (fun _ u => pd p (W.F L) (W.S L u)) y := by
    unfold Chain.cond
    congr 1
    have hint1 : ∀ s ∈ (Finset.univ : Finset ν.supp),
        Integrable (fun z => Real.exp (W.chain.J s (W.chain.splice i y z)) * (s : Vec k) p)
          (stdG (Fin L × Fin k)) := fun s _ =>
      (W.tame_comp_splice (((W.chain.mild_J s).exp_tame).mul (reg_const _)) i y).integrable
    have hint2 : ∀ s ∈ (Finset.univ : Finset ν.supp),
        Integrable (fun z => Real.exp (W.chain.J s (W.chain.splice i y z)) *
            pd p (W.F L) (W.S L (W.chain.splice i y z)))
          (stdG (Fin L × Fin k)) := fun s _ =>
      (W.tame_comp_splice
        (((W.chain.mild_J s).exp_tame).mul (W.pd_F_S_tame le_rfl p)) i y).integrable
    rw [← integral_finset_sum Finset.univ hint1, ← integral_finset_sum Finset.univ hint2]
    congr 1
    ext z
    exact W.sum_exp_J_mul_spin p (W.chain.splice i y z)
  rw [heq]
  have hj1 : (L - 1) + 1 = L := by omega
  have hS : W.chain.cond i (fun _ u => pd p (W.F L) (W.S L u)) y =
      W.chain.cond i (fun _ u => pd p (W.F L) (W.S ((L - 1) + 1) u)) y := by
    simp only [hj1]
  rw [hS, W.cond_S (W.pd_F_tame le_rfl p) (by omega) (by omega) y]
  have hp := W.pull_pd p (L - 1 - i) (i + 1) (by omega) (W.S (i + 1) y)
  have hidx : (i + 1) + (L - 1 - i) = L := by omega
  rwa [hidx] at hp

private lemma trSq_phi_eq (A : W.chain.Direction) {i : ℕ} (hi : i < L) (y : Fin L × Fin k → ℝ) :
    A.trSq (fun α β => pd α (pd β (fun u => W.F (i + 1) (W.S (i + 1) u))) y) =
      (W.aplus A i * W.hess (i + 1) (W.S (i + 1) y) *
        W.aplus A i * W.hess (i + 1) (W.S (i + 1) y)).trace := by
  let v : (Fin L × Fin k) → (Fin L × Fin k) → ℝ :=
    fun α β => pd α (pd β (fun u => W.F (i + 1) (W.S (i + 1) u))) y
  let m : (Fin L × Fin k) → Fin k → ℝ := W.smat (i + 1)
  let M : Mat k := W.hess (i + 1) (W.S (i + 1) y)
  let P : Mat k := W.aplus A i
  let R : (Fin L × Fin k) → Fin k → ℝ := fun α p₂ => ∑ β, ∑ q₁, A.A α β * m β q₁ * M q₁ p₂
  let N : (Fin L × Fin k) → (Fin L × Fin k) → ℝ := fun α α' => ∑ β, A.A α β * v β α'
  have hv : ∀ β α', v β α' = ∑ q₁, ∑ p₂, m β q₁ * m α' p₂ * M q₁ p₂ :=
    fun β α' => W.pd_pd_phi hi β α' y
  have hN : ∀ α α', N α α' = ∑ p₂, R α p₂ * m α' p₂ := fun α α' => by
    calc
      N α α' = ∑ β, A.A α β * ∑ q₁, ∑ p₂, m β q₁ * m α' p₂ * M q₁ p₂ :=
          Finset.sum_congr rfl fun β _ => by rw [hv]
      _ = ∑ β, ∑ q₁, ∑ p₂, (A.A α β * m β q₁ * M q₁ p₂) * m α' p₂ := by
          refine Finset.sum_congr rfl fun β _ => ?_
          simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun p₂ _ => by ring
      _ = ∑ β, ∑ p₂, ∑ q₁, (A.A α β * m β q₁ * M q₁ p₂) * m α' p₂ :=
          Finset.sum_congr rfl fun β _ => Finset.sum_comm
      _ = ∑ p₂, ∑ β, ∑ q₁, (A.A α β * m β q₁ * M q₁ p₂) * m α' p₂ := Finset.sum_comm
      _ = ∑ p₂, R α p₂ * m α' p₂ := by
          refine Finset.sum_congr rfl fun p₂ _ => ?_
          simp only [R, Finset.sum_mul]
  have hR : ∀ p₁ p₂, ∑ α, m α p₁ * R α p₂ = (P * M) p₁ p₂ := fun p₁ p₂ => by
    calc
      ∑ α, m α p₁ * R α p₂
        = ∑ α, ∑ β, ∑ q₁, (m α p₁ * A.A α β * m β q₁) * M q₁ p₂ := by
            refine Finset.sum_congr rfl fun α _ => ?_
            simp only [R, Finset.mul_sum]
            exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun q₁ _ => by ring
      _ = ∑ α, ∑ q₁, ∑ β, (m α p₁ * A.A α β * m β q₁) * M q₁ p₂ :=
            Finset.sum_congr rfl fun α _ => Finset.sum_comm
      _ = ∑ q₁, ∑ α, ∑ β, (m α p₁ * A.A α β * m β q₁) * M q₁ p₂ := Finset.sum_comm
      _ = ∑ q₁, P p₁ q₁ * M q₁ p₂ := by
            refine Finset.sum_congr rfl fun q₁ _ => ?_
            have hP : P p₁ q₁ = ∑ α, ∑ β, m α p₁ * A.A α β * m β q₁ :=
              (W.sum_smat_A_smat A (le_refl i) p₁ q₁).symm
            rw [hP, Finset.sum_mul]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.sum_mul]
      _ = (P * M) p₁ p₂ := Matrix.mul_apply.symm
  have htr : A.trSq v = ∑ α, ∑ α', N α α' * N α' α := by
    unfold Chain.Direction.trSq
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α' _ => ?_
    dsimp only [N]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun β' _ => by ring
  have htrM : (P * M * P * M).trace = ∑ p₁, ∑ p₂, (P * M) p₁ p₂ * (P * M) p₂ p₁ := by
    rw [Matrix.mul_assoc (P * M) P M]
    change ∑ p₁, ((P * M) * (P * M)) p₁ p₁ = _
    simp only [Matrix.mul_apply]
  change A.trSq v = (P * M * P * M).trace
  rw [htr, htrM]
  simp_rw [hN]
  rw [sum_mul_sum_trace R m]
  simp_rw [hR]

theorem T_eq (A : W.chain.Direction) :
    A.T = ∑ i ∈ Finset.range L, (W.a (i + 1) - W.a i) * W.chain.E fun _ y =>
      (W.aplus A i * W.hess (i + 1) (W.S (i + 1) y) *
        W.aplus A i * W.hess (i + 1) (W.S (i + 1) y)).trace := by
  unfold Chain.Direction.T
  change W.chain.E (fun _ y => A.trSq (fun α β => W.chain.H α β y) +
      ∑ i ∈ Finset.range L, W.chain.c i * A.trSq (fun α β => W.chain.B i α β y)) = _
  have hpt : (fun (_ : ν.supp) y => A.trSq (fun α β => W.chain.H α β y) +
        ∑ i ∈ Finset.range L, W.chain.c i * A.trSq (fun α β => W.chain.B i α β y)) =
      fun _ y => ∑ i ∈ Finset.range L, (W.a (i + 1) - W.a i) *
        (W.aplus A i * W.hess (i + 1) (W.S (i + 1) y) *
          W.aplus A i * W.hess (i + 1) (W.S (i + 1) y)).trace := by
    funext _ y
    let v : ℕ → (Fin L × Fin k) → (Fin L × Fin k) → ℝ :=
      fun l α β => pd α (pd β (fun u => W.F (l + 1) (W.S (l + 1) u))) y
    have hH : (fun α β => W.chain.H α β y) =
        ∑ l ∈ Finset.range L, (W.a (l + 1) - W.a l) • v l := by
      ext α β
      rw [W.H_eq α β y]
      simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hB : ∀ i ∈ Finset.range L, (fun α β => W.chain.B i α β y) =
        W.a i • v i - ∑ l ∈ Finset.range i, (W.a (l + 1) - W.a l) • v l := by
      intro i hi
      ext α β
      change pd α (pd β (W.g i)) y = _
      rw [W.pd_pd_g (Finset.mem_range.mp hi) α β y]
      simp only [v, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have htel := telescope_form (matForm A) (matForm_symm A) W.times.pos_all W.times.top v
    have hL : A.trSq (fun α β => W.chain.H α β y) +
        ∑ i ∈ Finset.range L, W.chain.c i * A.trSq (fun α β => W.chain.B i α β y) =
        ∑ i ∈ Finset.range L, (W.a (i + 1) - W.a i) * A.trSq (v i) := by
      rw [hH]
      have hsum : (∑ i ∈ Finset.range L, W.chain.c i * A.trSq (fun α β => W.chain.B i α β y)) =
          ∑ i ∈ Finset.range L, ((W.a i)⁻¹ - (W.a (i + 1))⁻¹) *
            A.trSq (W.a i • v i - ∑ l ∈ Finset.range i, (W.a (l + 1) - W.a l) • v l) :=
        Finset.sum_congr rfl fun i hi => by rw [hB i hi]; rfl
      rw [hsum]
      exact htel
    rw [hL]
    exact Finset.sum_congr rfl fun i hi => by rw [W.trSq_phi_eq A (Finset.mem_range.mp hi) y]
  rw [hpt]
  have htame : ∀ i ∈ Finset.range L, Chain.TameS (fun (_ : ν.supp) y => (W.a (i + 1) - W.a i) *
      (W.aplus A i * W.hess (i + 1) (W.S (i + 1) y) *
        W.aplus A i * W.hess (i + 1) (W.S (i + 1) y)).trace) := by
    intro i hi _
    have hi' := Finset.mem_range.mp hi
    refine Reg.const_mul ?_ _
    have hfun : (fun y => (W.aplus A i * W.hess (i + 1) (W.S (i + 1) y) *
          W.aplus A i * W.hess (i + 1) (W.S (i + 1) y)).trace) =
        fun y => A.trSq (fun α β => pd α (pd β (fun u => W.F (i + 1) (W.S (i + 1) u))) y) :=
      funext fun y => (W.trSq_phi_eq A hi' y).symm
    rw [hfun]
    unfold Chain.Direction.trSq
    refine Reg.sum Finset.univ fun α _ => Reg.sum Finset.univ fun β _ =>
      Reg.sum Finset.univ fun α' _ => Reg.sum Finset.univ fun β' _ => ?_
    have h1 : Tame (pd β (pd α' (fun u => W.F (i + 1) (W.S (i + 1) u)))) :=
      (((W.phi_mild hi').2 α').pd β).mono (Finset.empty_subset _)
    have h2 : Tame (pd β' (pd α (fun u => W.F (i + 1) (W.S (i + 1) u)))) :=
      (((W.phi_mild hi').2 α).pd β').mono (Finset.empty_subset _)
    exact ((h1.const_mul (A.A α β)).mul (reg_const (A.A α' β'))).mul h2
  rw [E_finset_sum W.chain (Finset.range L) _ htame]
  exact Finset.sum_congr rfl fun i _ => E_const_mul W.chain _ _

private lemma E_spin_mul_pd {i : ℕ} (hi : i < L) (p q : Fin k) :
    W.chain.E (fun s y => (s : Vec k) p * pd q (W.F (i + 1)) (W.S (i + 1) y)) =
      W.chain.E (fun _ y => pd p (W.F (i + 1)) (W.S (i + 1) y) *
        pd q (W.F (i + 1)) (W.S (i + 1) y)) := by
  let h : (Fin L × Fin k → ℝ) → ℝ := fun y => pd q (W.F (i + 1)) (W.S (i + 1) y)
  have hpre : ∀ y z, (∀ α, W.chain.lev α ≤ i → y α = z α) → h y = h z := by
    intro y z hyz
    have hS : W.S (i + 1) y = W.S (i + 1) z := by
      ext r
      simp only [Tower.S]
      refine Finset.sum_congr rfl fun α _ => ?_
      split_ifs with hα
      · rw [hyz α (by change (α.1 : ℕ) ≤ i; omega)]
      · rfl
    exact congrArg (pd q (W.F (i + 1))) hS
  have hcomm : (fun (s : ν.supp) y => (s : Vec k) p * h y) =
      fun (s : ν.supp) y => h y * (s : Vec k) p :=
    funext fun s => funext fun y => mul_comm _ _
  have htame : Chain.TameS (fun (s : ν.supp) y => h y * (s : Vec k) p) :=
    fun s => (W.pd_F_S_tame (by omega) q).mul (reg_const _)
  change W.chain.E (fun s y => (s : Vec k) p * h y) = _
  rw [hcomm, ← W.chain.E_cond hi htame]
  congr 1
  funext _ y
  rw [W.chain.cond_pull h hpre (fun (s : ν.supp) _ => (s : Vec k) p) y, W.cond_spin hi p y, mul_comm]

private lemma U_eq (A : W.chain.Direction) (s : ν.supp) (y : Fin L × Fin k → ℝ) :
    A.U s y = (1 / 2 : ℝ) *
      ((∑ p : Fin k, ∑ q : Fin k, W.aplus A (L - 1) p q * ((s : Vec k) p * (s : Vec k) q)) -
       ∑ i ∈ Finset.range L, (W.a (i + 1) - W.a i) *
         (2 * (∑ p : Fin k, ∑ q : Fin k, W.aplus A i p q *
                 ((s : Vec k) p * pd q (W.F (i + 1)) (W.S (i + 1) y))) -
          ∑ p : Fin k, ∑ q : Fin k, W.aplus A i p q *
            (pd p (W.F (i + 1)) (W.S (i + 1) y) * pd q (W.F (i + 1)) (W.S (i + 1) y)))) := by
  let st : (Fin L × Fin k) → ℝ := fun α => ∑ p : Fin k, W.smat L α p * (s : Vec k) p
  let v : ℕ → (Fin L × Fin k) → ℝ :=
    fun l α => pd α (fun u => W.F (l + 1) (W.S (l + 1) u)) y
  let w : (Fin L × Fin k) → ℝ := ∑ l ∈ Finset.range L, (W.a (l + 1) - W.a l) • v l
  have hp : (fun α => W.chain.p α s y) = st - w := by
    ext α
    rw [W.pd_J s α y]
    simp only [st, w, v, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hgi : ∀ i ∈ Finset.range L, (fun α => pd α (W.g i) y) =
      W.a i • v i - ∑ l ∈ Finset.range i, (W.a (l + 1) - W.a l) • v l := by
    intro i hi
    ext α
    rw [W.pd_g (Finset.mem_range.mp hi) α y]
    simp only [v, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hU : A.U s y = (vecForm A (st - w) (st - w) +
      ∑ i ∈ Finset.range L, ((W.a i)⁻¹ - (W.a (i + 1))⁻¹) *
        vecForm A (W.a i • v i - ∑ l ∈ Finset.range i, (W.a (l + 1) - W.a l) • v l)
          (W.a i • v i - ∑ l ∈ Finset.range i, (W.a (l + 1) - W.a l) • v l)) / 2 := by
    unfold Chain.Direction.U
    congr 1
    change vecForm A (fun α => W.chain.p α s y) (fun α => W.chain.p α s y) +
      ∑ i ∈ Finset.range L, ((W.a i)⁻¹ - (W.a (i + 1))⁻¹) *
        vecForm A (fun α => pd α (W.g i) y) (fun α => pd α (W.g i) y) = _
    rw [hp]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [hgi i hi]
  have hsub : vecForm A (st - w) (st - w) = vecForm A st st - 2 * vecForm A st w + vecForm A w w := by
    simp only [map_sub, LinearMap.sub_apply, vecForm_symm A w st]
    ring
  have htel := telescope_form (vecForm A) (vecForm_symm A) W.times.pos_all W.times.top v
  have hsw : vecForm A st w = ∑ i ∈ Finset.range L, (W.a (i + 1) - W.a i) * vecForm A st (v i) := by
    simp only [w, map_sum, map_smul, smul_eq_mul]
  have hstst : vecForm A st st =
      ∑ p : Fin k, ∑ q : Fin k, W.aplus A (L - 1) p q * ((s : Vec k) p * (s : Vec k) q) := by
    rw [vecForm_sum_smat A (W.smat L) (W.smat L)]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
      rw [W.sum_smat_L_A_smat_L A p q]
  have hstvi : ∀ i ∈ Finset.range L, vecForm A st (v i) =
      ∑ p : Fin k, ∑ q : Fin k, W.aplus A i p q *
        ((s : Vec k) p * pd q (W.F (i + 1)) (W.S (i + 1) y)) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hvi : v i = fun β => ∑ q : Fin k, W.smat (i + 1) β q *
        pd q (W.F (i + 1)) (W.S (i + 1) y) := funext fun β => W.pd_phi hi' β y
    rw [hvi, vecForm_sum_smat A (W.smat L) (W.smat (i + 1))]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
      rw [W.sum_smat_L_A_smat A hi' p q]
  have hvivi : ∀ i ∈ Finset.range L, vecForm A (v i) (v i) =
      ∑ p : Fin k, ∑ q : Fin k, W.aplus A i p q *
        (pd p (W.F (i + 1)) (W.S (i + 1) y) * pd q (W.F (i + 1)) (W.S (i + 1) y)) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hvi : v i = fun β => ∑ q : Fin k, W.smat (i + 1) β q *
        pd q (W.F (i + 1)) (W.S (i + 1) y) := funext fun β => W.pd_phi hi' β y
    rw [hvi, vecForm_sum_smat A (W.smat (i + 1)) (W.smat (i + 1))]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
      rw [W.sum_smat_A_smat A (le_refl i) p q]
  have hcomb : vecForm A (st - w) (st - w) +
      ∑ i ∈ Finset.range L, ((W.a i)⁻¹ - (W.a (i + 1))⁻¹) *
        vecForm A (W.a i • v i - ∑ l ∈ Finset.range i, (W.a (l + 1) - W.a l) • v l)
          (W.a i • v i - ∑ l ∈ Finset.range i, (W.a (l + 1) - W.a l) • v l) =
      vecForm A st st -
        ∑ i ∈ Finset.range L, (W.a (i + 1) - W.a i) * (2 * vecForm A st (v i) - vecForm A (v i) (v i)) := by
    have h1 : vecForm A st st - 2 * vecForm A st w + vecForm A w w +
        ∑ i ∈ Finset.range L, ((W.a i)⁻¹ - (W.a (i + 1))⁻¹) *
          vecForm A (W.a i • v i - ∑ l ∈ Finset.range i, (W.a (l + 1) - W.a l) • v l)
            (W.a i • v i - ∑ l ∈ Finset.range i, (W.a (l + 1) - W.a l) • v l) =
        vecForm A st st - 2 * vecForm A st w +
          ∑ i ∈ Finset.range L, (W.a (i + 1) - W.a i) * vecForm A (v i) (v i) := by
      linarith [htel]
    have h2 : 2 * ∑ i ∈ Finset.range L, (W.a (i + 1) - W.a i) * vecForm A st (v i) -
        ∑ i ∈ Finset.range L, (W.a (i + 1) - W.a i) * vecForm A (v i) (v i) =
        ∑ i ∈ Finset.range L, (W.a (i + 1) - W.a i) * (2 * vecForm A st (v i) - vecForm A (v i) (v i)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsub, h1, hsw]
    linarith [h2]
  rw [hU, hcomb, hstst]
  have hsum : (∑ i ∈ Finset.range L, (W.a (i + 1) - W.a i) * (2 * vecForm A st (v i) - vecForm A (v i) (v i))) =
      ∑ i ∈ Finset.range L, (W.a (i + 1) - W.a i) *
        (2 * (∑ p : Fin k, ∑ q : Fin k, W.aplus A i p q *
                ((s : Vec k) p * pd q (W.F (i + 1)) (W.S (i + 1) y))) -
         ∑ p : Fin k, ∑ q : Fin k, W.aplus A i p q *
           (pd p (W.F (i + 1)) (W.S (i + 1) y) * pd q (W.F (i + 1)) (W.S (i + 1) y))) :=
    Finset.sum_congr rfl fun i hi => by rw [hstvi i hi, hvivi i hi]
  rw [hsum]
  ring

theorem U_mean (A : W.chain.Direction) :
    W.chain.E A.U = (dotM (W.aplus A (L - 1))
        (Matrix.of fun p q => W.chain.E fun s _ => (s : Vec k) p * (s : Vec k) q) -
      ∑ i ∈ Finset.range L, (W.a (i + 1) - W.a i) * dotM (W.aplus A i)
        (Matrix.of fun p q => W.pull
          (fun x => pd p (W.F (i + 1)) x * pd q (W.F (i + 1)) x) (i + 1) 0 0)) / 2 := by
  let T1 : Chain.Fn (Fin L × Fin k) ν.supp :=
    fun s _ => ∑ p : Fin k, ∑ q : Fin k, W.aplus A (L - 1) p q * ((s : Vec k) p * (s : Vec k) q)
  let T2a : ℕ → Chain.Fn (Fin L × Fin k) ν.supp :=
    fun i s y => ∑ p : Fin k, ∑ q : Fin k, W.aplus A i p q *
      ((s : Vec k) p * pd q (W.F (i + 1)) (W.S (i + 1) y))
  let T2b : ℕ → Chain.Fn (Fin L × Fin k) ν.supp :=
    fun i _ y => ∑ p : Fin k, ∑ q : Fin k, W.aplus A i p q *
      (pd p (W.F (i + 1)) (W.S (i + 1) y) * pd q (W.F (i + 1)) (W.S (i + 1) y))
  let T2 : ℕ → Chain.Fn (Fin L × Fin k) ν.supp :=
    fun i s y => (W.a (i + 1) - W.a i) * (2 * T2a i s y - T2b i s y)
  have hT1_tame : Chain.TameS T1 := fun s => reg_const _
  have hT2a_tame : ∀ i ∈ Finset.range L, Chain.TameS (T2a i) := by
    intro i hi s
    have hi' := Finset.mem_range.mp hi
    exact Reg.sum Finset.univ fun p _ => Reg.sum Finset.univ fun q _ =>
      ((W.pd_F_S_tame (by omega) q).const_mul _).const_mul _
  have hT2b_tame : ∀ i ∈ Finset.range L, Chain.TameS (T2b i) := by
    intro i hi _
    have hi' := Finset.mem_range.mp hi
    exact Reg.sum Finset.univ fun p _ => Reg.sum Finset.univ fun q _ =>
      ((W.pd_F_S_tame (by omega) p).mul (W.pd_F_S_tame (by omega) q)).const_mul _
  have hT2_tame : ∀ i ∈ Finset.range L, Chain.TameS (T2 i) :=
    fun i hi s => (((hT2a_tame i hi s).const_mul 2).sub (hT2b_tame i hi s)).const_mul _
  have hT2sum_tame : Chain.TameS (fun s y => ∑ i ∈ Finset.range L, T2 i s y) :=
    fun s => Reg.sum (Finset.range L) fun i hi => hT2_tame i hi s
  have hU : A.U = fun s y => (1 / 2 : ℝ) * (T1 s y - ∑ i ∈ Finset.range L, T2 i s y) :=
    funext fun s => funext fun y => W.U_eq A s y
  have hET1 : W.chain.E T1 = dotM (W.aplus A (L - 1))
      (Matrix.of fun p q => W.chain.E fun s _ => (s : Vec k) p * (s : Vec k) q) := by
    simp only [dotM, Matrix.of_apply]
    dsimp only [T1]
    rw [E_finset_sum W.chain Finset.univ _ (fun p _ s => reg_const _)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [E_finset_sum W.chain Finset.univ _ (fun q _ s => reg_const _)]
    exact Finset.sum_congr rfl fun q _ => E_const_mul W.chain _ _
  have hET2 : ∀ i ∈ Finset.range L, W.chain.E (T2 i) = (W.a (i + 1) - W.a i) *
      dotM (W.aplus A i) (Matrix.of fun p q => W.pull
        (fun x => pd p (W.F (i + 1)) x * pd q (W.F (i + 1)) x) (i + 1) 0 0) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    dsimp only [T2]
    rw [E_const_mul, E_sub W.chain (fun s => (hT2a_tame i hi s).const_mul 2) (hT2b_tame i hi),
      E_const_mul]
    congr 1
    have hEa : W.chain.E (T2a i) = dotM (W.aplus A i) (Matrix.of fun p q => W.pull
        (fun x => pd p (W.F (i + 1)) x * pd q (W.F (i + 1)) x) (i + 1) 0 0) := by
      simp only [dotM, Matrix.of_apply]
      dsimp only [T2a]
      rw [E_finset_sum W.chain Finset.univ _ (fun p _ s =>
        Reg.sum Finset.univ fun q _ => ((W.pd_F_S_tame (by omega) q).const_mul _).const_mul _)]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [E_finset_sum W.chain Finset.univ _ (fun q _ s =>
        ((W.pd_F_S_tame (by omega) q).const_mul _).const_mul _)]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [E_const_mul, W.E_spin_mul_pd hi' p q]
      congr 1
      exact W.E_S ((W.pd_F_tame (by omega) p).mul (W.pd_F_tame (by omega) q)) (by omega)
    have hEb : W.chain.E (T2b i) = dotM (W.aplus A i) (Matrix.of fun p q => W.pull
        (fun x => pd p (W.F (i + 1)) x * pd q (W.F (i + 1)) x) (i + 1) 0 0) := by
      simp only [dotM, Matrix.of_apply]
      dsimp only [T2b]
      rw [E_finset_sum W.chain Finset.univ _ (fun p _ _ =>
        Reg.sum Finset.univ fun q _ =>
          ((W.pd_F_S_tame (by omega) p).mul (W.pd_F_S_tame (by omega) q)).const_mul _)]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [E_finset_sum W.chain Finset.univ _ (fun q _ _ =>
        ((W.pd_F_S_tame (by omega) p).mul (W.pd_F_S_tame (by omega) q)).const_mul _)]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [E_const_mul]
      congr 1
      exact W.E_S ((W.pd_F_tame (by omega) p).mul (W.pd_F_tame (by omega) q)) (by omega)
    rw [hEa, hEb]
    ring
  rw [hU, E_const_mul, E_sub W.chain hT1_tame hT2sum_tame, hET1,
    E_finset_sum W.chain (Finset.range L) T2 hT2_tame]
  have hsum : (∑ i ∈ Finset.range L, W.chain.E (T2 i)) =
      ∑ i ∈ Finset.range L, (W.a (i + 1) - W.a i) * dotM (W.aplus A i)
        (Matrix.of fun p q => W.pull
          (fun x => pd p (W.F (i + 1)) x * pd q (W.F (i + 1)) x) (i + 1) 0 0) :=
    Finset.sum_congr rfl hET2
  rw [hsum]
  ring

end Tower
end SpinGlass
