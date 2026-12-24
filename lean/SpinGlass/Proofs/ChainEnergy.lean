-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.ChainPrefix

/-! The quadratic form on vector fields and the key inequality. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass.Chain
variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] (X : Chain ι σ)

private lemma TameS.of_tame {f : (ι → ℝ) → ℝ} (hf : Tame f) :
    TameS (fun _ : σ => f) :=
  fun _ => hf

private lemma TameS.sub {b b' : Fn ι σ} (hb : TameS b) (hb' : TameS b') :
    TameS (fun s y => b s y - b' s y) :=
  fun s => (hb s).sub (hb' s)

private lemma TameS.mul {b b' : Fn ι σ} (hb : TameS b) (hb' : TameS b') :
    TameS (fun s y => b s y * b' s y) :=
  fun s => (hb s).mul (hb' s)

private lemma TameS.const_mul {b : Fn ι σ} (hb : TameS b) (r : ℝ) :
    TameS (fun s y => r * b s y) :=
  fun s => (hb s).const_mul r

private lemma TameS.sq {b : Fn ι σ} (hb : TameS b) :
    TameS (fun s y => b s y ^ 2) := by
  have h : (fun s y => b s y ^ 2) = fun s y => b s y * b s y := by
    funext s y; ring
  rw [h]
  exact hb.mul hb

private lemma TameS.sum {κ : Type} (t : Finset κ) {F : κ → Fn ι σ}
    (h : ∀ k ∈ t, TameS (F k)) : TameS (fun s y => ∑ k ∈ t, F k s y) :=
  fun s => Reg.sum t fun k hk => h k hk s

private lemma E_sub {b b' : Fn ι σ} (hb : TameS b) (hb' : TameS b') :
    X.E (fun s y => b s y - b' s y) = X.E b - X.E b' := by
  simp only [E, mul_sub]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact integral_sub (X.integrable_E hb s) (X.integrable_E hb' s)

private lemma E_const_mul (r : ℝ) (b : Fn ι σ) :
    X.E (fun s y => r * b s y) = r * X.E b := by
  simp only [E, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : (fun y => Real.exp (X.J s y) * (r * b s y)) =
      fun y => r * (Real.exp (X.J s y) * b s y) := by
    ext y; ring
  rw [h, integral_const_mul]

private lemma E_sum {κ : Type} (t : Finset κ) {F : κ → Fn ι σ}
    (h : ∀ k ∈ t, TameS (F k)) :
    X.E (fun s y => ∑ k ∈ t, F k s y) = ∑ k ∈ t, X.E (F k) := by
  simp only [E]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 : (fun y => Real.exp (X.J s y) * ∑ k ∈ t, F k s y) =
      fun y => ∑ k ∈ t, Real.exp (X.J s y) * F k s y := by
    ext y; rw [Finset.mul_sum]
  rw [h1]
  exact integral_finset_sum t fun k hk => X.integrable_E (h k hk) s

private lemma E_mono {b b' : Fn ι σ} (hb : TameS b) (hb' : TameS b')
    (hle : ∀ s y, b s y ≤ b' s y) : X.E b ≤ X.E b' := by
  simp only [E]
  refine Finset.sum_le_sum fun s _ => ?_
  exact integral_mono (X.integrable_E hb s) (X.integrable_E hb' s) fun y =>
    mul_le_mul_of_nonneg_left (hle s y) (Real.exp_nonneg _)

private lemma E_nonneg {b : Fn ι σ} (h0 : ∀ s y, 0 ≤ b s y) : 0 ≤ X.E b := by
  simp only [E]
  refine Finset.sum_nonneg fun s _ => ?_
  exact integral_nonneg fun y => mul_nonneg (Real.exp_nonneg _) (h0 s y)

private lemma pd_prefix_eq {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) {i : ℕ}
    (hpref : ∀ y z, (∀ γ, X.lev γ ≤ i → y γ = z γ) → f y = f z) (α : ι) (x : ι → ℝ) :
    pd α f x = if X.lev α ≤ i then
      pd α f (fun γ => if X.lev γ ≤ i then x γ else 0) else 0 := by
  let A : ι → ι → ℝ := fun β γ => if β = γ ∧ X.lev γ ≤ i then 1 else 0
  have haff : ∀ y, affine A (fun _ => 0) y = fun γ => if X.lev γ ≤ i then y γ else 0 := by
    intro y
    funext γ
    simp only [affine, A, zero_add]
    by_cases hγ : X.lev γ ≤ i
    · rw [if_pos hγ, Finset.sum_eq_single γ]
      · simp [hγ]
      · intro β _ hβγ; simp [hβγ]
      · intro hmem; exact absurd (Finset.mem_univ γ) hmem
    · rw [if_neg hγ]
      refine Finset.sum_eq_zero fun β _ => ?_
      simp [hγ]
  have hfeq : (fun y => f (affine A (fun _ => 0) y)) = f := by
    funext y
    apply hpref
    intro γ hγ
    rw [haff]
    dsimp only
    exact if_pos hγ
  have h := pd_comp_affine hf A (fun _ => 0) α x
  rw [hfeq] at h
  rw [h, haff]
  by_cases hα : X.lev α ≤ i
  · rw [if_pos hα, Finset.sum_eq_single α]
    · have hA : A α α = 1 := if_pos ⟨rfl, hα⟩
      rw [hA, one_mul]
    · intro γ _ hγα
      have hA : A α γ = 0 := if_neg (fun h' => hγα h'.1.symm)
      rw [hA, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ α) hmem
  · rw [if_neg hα]
    refine Finset.sum_eq_zero fun γ _ => ?_
    have hA : A α γ = 0 := if_neg (by rintro ⟨rfl, hγ⟩; exact hα hγ)
    rw [hA, zero_mul]

private lemma pd_prefix {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) {i : ℕ}
    (hpref : ∀ y z, (∀ γ, X.lev γ ≤ i → y γ = z γ) → f y = f z)
    (α : ι) (y z : ι → ℝ) (hyz : ∀ γ, X.lev γ ≤ i → y γ = z γ) :
    pd α f y = pd α f z := by
  rw [X.pd_prefix_eq hf hpref α y, X.pd_prefix_eq hf hpref α z]
  have hcut : (fun γ => if X.lev γ ≤ i then y γ else 0) =
      (fun γ => if X.lev γ ≤ i then z γ else 0) := by
    funext γ
    by_cases hγ : X.lev γ ≤ i
    · rw [if_pos hγ, if_pos hγ, hyz γ hγ]
    · rw [if_neg hγ, if_neg hγ]
  rw [hcut]

private lemma B_tame {i : ℕ} (hi : i < X.L) (α β : ι) : Tame (X.B i α β) :=
  ((X.mild i hi).tame.pd β).pd α

private lemma B_prefix {i : ℕ} (hi : i < X.L) (α β : ι) (y z : ι → ℝ)
    (hyz : ∀ γ, X.lev γ ≤ i → y γ = z γ) : X.B i α β y = X.B i α β z := by
  have hg1 : ContDiff ℝ 1 (X.g i) := by simpa using (X.mild i hi).contDiff 1
  have hpd_pref : ∀ y' z', (∀ γ, X.lev γ ≤ i → y' γ = z' γ) →
      pd β (X.g i) y' = pd β (X.g i) z' :=
    X.pd_prefix hg1 (X.prefix_only i hi) β
  have hpd1 : ContDiff ℝ 1 (pd β (X.g i)) := by
    simpa using ((X.mild i hi).tame.pd β).contDiff 1
  exact X.pd_prefix hpd1 hpd_pref α y z hyz

private lemma B_eq_zero_left {i : ℕ} (hi : i < X.L) (α β : ι)
    (hα : i < X.lev α) (y : ι → ℝ) : X.B i α β y = 0 := by
  have hg1 : ContDiff ℝ 1 (X.g i) := by simpa using (X.mild i hi).contDiff 1
  have hpd_pref : ∀ y' z', (∀ γ, X.lev γ ≤ i → y' γ = z' γ) →
      pd β (X.g i) y' = pd β (X.g i) z' :=
    X.pd_prefix hg1 (X.prefix_only i hi) β
  have hpd1 : ContDiff ℝ 1 (pd β (X.g i)) := by
    simpa using ((X.mild i hi).tame.pd β).contDiff 1
  rw [B, X.pd_prefix_eq hpd1 hpd_pref α y, if_neg (not_le.mpr hα)]

private lemma B_eq_zero_right {i : ℕ} (hi : i < X.L) (α β : ι)
    (hβ : i < X.lev β) (y : ι → ℝ) : X.B i α β y = 0 := by
  have hg2 : ContDiff ℝ 2 (X.g i) := by simpa using (X.mild i hi).contDiff 2
  have hcomm : X.B i α β y = X.B i β α y := congrFun (pd_comm hg2 α β) y
  rw [hcomm]
  exact X.B_eq_zero_left hi β α hβ y

private def condL (j : ℕ) (b : Fn ι σ) : Fn ι σ :=
  if j < X.L then fun _ y => X.cond j b y else b

private def diffL (m : ℕ) (b : Fn ι σ) : Fn ι σ :=
  fun s y => X.condL (m + 1) b s y - X.condL m b s y

private lemma condL_tame {j : ℕ} (hj : j ≤ X.L) {b : Fn ι σ} (hb : TameS b) :
    TameS (X.condL j b) := by
  unfold condL
  split_ifs with h
  · exact fun _ => X.cond_tame h hb
  · exact hb

private lemma diffL_tame {m : ℕ} (hm : m < X.L) {b : Fn ι σ} (hb : TameS b) :
    TameS (X.diffL m b) :=
  (X.condL_tame (Nat.succ_le_of_lt hm) hb).sub (X.condL_tame (le_of_lt hm) hb)

private lemma E_h_condL_mul {k j : ℕ} (hkj : k ≤ j) (hj : j ≤ X.L)
    {h : (ι → ℝ) → ℝ} (hh : Tame h)
    (hpref : ∀ y z, (∀ γ, X.lev γ ≤ k → y γ = z γ) → h y = h z)
    {b b' : Fn ι σ} (hb : TameS b) (hb' : TameS b') :
    X.E (fun s y => h y * X.condL k b s y * X.condL j b' s y) =
      X.E (fun s y => h y * X.condL k b s y * X.condL k b' s y) := by
  by_cases hk : k < X.L
  · have hhb : TameS (fun s y => h y * b s y) := fun s => hh.mul (hb s)
    have hpull : ∀ y, h y * X.cond k b y = X.cond k (fun s y => h y * b s y) y :=
      fun y => (X.cond_pull h hpref b y).symm
    have hcond_j : ∀ y, X.cond k (X.condL j b') y = X.cond k b' y := by
      intro y
      unfold condL
      split_ifs with hj'
      · exact X.cond_cond hkj hj' hb' y
      · rfl
    have hk_val : ∀ (f : Fn ι σ) s y, X.condL k f s y = X.cond k f y := by
      intro f s y; simp [condL, hk]
    have h1 : (fun s y => h y * X.condL k b s y * X.condL j b' s y) =
        fun s y => X.cond k (fun s y => h y * b s y) y * X.condL j b' s y := by
      funext s y
      rw [hk_val, hpull]
    have h2 : (fun s y => h y * X.condL k b s y * X.condL k b' s y) =
        fun _ y => X.cond k (fun s y => h y * b s y) y * X.cond k (X.condL j b') y := by
      funext s y
      rw [hk_val, hk_val, hpull, hcond_j]
    rw [h1, h2]
    exact X.E_cond_mul hk hhb (X.condL_tame hj hb')
  · have hkeq : k = j := by omega
    subst hkeq
    rfl

private lemma E_h_condL_diff_mul {k j : ℕ} (hkj : k ≤ j) (hj : j ≤ X.L)
    {h : (ι → ℝ) → ℝ} (hh : Tame h)
    (hpref : ∀ y z, (∀ γ, X.lev γ ≤ k → y γ = z γ) → h y = h z)
    {b b' : Fn ι σ} (hb : TameS b) (hb' : TameS b') :
    X.E (fun s y => h y * (X.condL j b s y - X.condL k b s y) *
        (X.condL j b' s y - X.condL k b' s y)) =
      X.E (fun s y => h y * X.condL j b s y * X.condL j b' s y) -
      X.E (fun s y => h y * X.condL k b s y * X.condL k b' s y) := by
  have hhs : TameS (fun _ : σ => h) := fun _ => hh
  have hjb : TameS (X.condL j b) := X.condL_tame hj hb
  have hkb : TameS (X.condL k b) := X.condL_tame (hkj.trans hj) hb
  have hjb' : TameS (X.condL j b') := X.condL_tame hj hb'
  have hkb' : TameS (X.condL k b') := X.condL_tame (hkj.trans hj) hb'
  have hexp : (fun s y => h y * (X.condL j b s y - X.condL k b s y) *
        (X.condL j b' s y - X.condL k b' s y)) =
      fun s y => (h y * X.condL j b s y * X.condL j b' s y -
        h y * X.condL j b s y * X.condL k b' s y) -
        (h y * X.condL k b s y * X.condL j b' s y -
        h y * X.condL k b s y * X.condL k b' s y) := by
    funext s y; ring
  rw [hexp,
    X.E_sub (((hhs.mul hjb).mul hjb').sub ((hhs.mul hjb).mul hkb'))
      (((hhs.mul hkb).mul hjb').sub ((hhs.mul hkb).mul hkb')),
    X.E_sub ((hhs.mul hjb).mul hjb') ((hhs.mul hjb).mul hkb'),
    X.E_sub ((hhs.mul hkb).mul hjb') ((hhs.mul hkb).mul hkb')]
  have hkj1 : X.E (fun s y => h y * X.condL k b s y * X.condL j b' s y) =
      X.E (fun s y => h y * X.condL k b s y * X.condL k b' s y) :=
    X.E_h_condL_mul hkj hj hh hpref hb hb'
  have hkj2 : X.E (fun s y => h y * X.condL j b s y * X.condL k b' s y) =
      X.E (fun s y => h y * X.condL k b s y * X.condL k b' s y) := by
    have hs1 : (fun s y => h y * X.condL j b s y * X.condL k b' s y) =
        fun s y => h y * X.condL k b' s y * X.condL j b s y := by funext s y; ring
    have hs2 : (fun s y => h y * X.condL k b s y * X.condL k b' s y) =
        fun s y => h y * X.condL k b' s y * X.condL k b s y := by funext s y; ring
    rw [hs1, hs2]
    exact X.E_h_condL_mul hkj hj hh hpref hb' hb
  rw [hkj1, hkj2]
  ring

private lemma sum_range_ite_sub (f : ℕ → ℝ) {i n : ℕ} (hin : i ≤ n) :
    ∑ m ∈ Finset.range n, (if i ≤ m then f (m + 1) - f m else 0) = f n - f i := by
  induction n with
  | zero =>
    have hi : i = 0 := by omega
    subst hi
    simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    by_cases hik : i ≤ k
    · rw [ih hik, if_pos hik]
      ring
    · have hi : i = k + 1 := by omega
      subst hi
      rw [if_neg (by omega), add_zero, sub_self]
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [Finset.mem_range] at hm
      exact if_neg (by omega)

private lemma sum_range_ite_le (F : ℕ → ℝ) {m L : ℕ} (hm : m < L) :
    ∑ i ∈ Finset.range L, (if i ≤ m then F i else 0) = ∑ i ∈ Finset.range (m + 1), F i := by
  symm
  calc ∑ i ∈ Finset.range (m + 1), F i
      = ∑ i ∈ Finset.range (m + 1), (if i ≤ m then F i else 0) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        exact (if_pos (by omega)).symm
    _ = ∑ i ∈ Finset.range L, (if i ≤ m then F i else 0) := by
        refine Finset.sum_subset (fun i hi => by rw [Finset.mem_range] at hi ⊢; omega)
          fun i hi hni => ?_
        rw [Finset.mem_range] at hi hni
        exact if_neg (by omega)

private lemma E_h_condL_diff_sum {i : ℕ} (hi : i ≤ X.L)
    {h : (ι → ℝ) → ℝ} (hh : Tame h)
    (hpref : ∀ y z, (∀ γ, X.lev γ ≤ i → y γ = z γ) → h y = h z)
    {b b' : Fn ι σ} (hb : TameS b) (hb' : TameS b') :
    X.E (fun s y => h y * (X.condL X.L b s y - X.condL i b s y) *
        (X.condL X.L b' s y - X.condL i b' s y)) =
      ∑ m ∈ Finset.range X.L, if i ≤ m then
        X.E (fun s y => h y * X.diffL m b s y * X.diffL m b' s y) else 0 := by
  rw [X.E_h_condL_diff_mul hi le_rfl hh hpref hb hb']
  rw [← sum_range_ite_sub
    (fun m => X.E (fun s y => h y * X.condL m b s y * X.condL m b' s y)) hi]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_range] at hm
  by_cases him : i ≤ m
  · rw [if_pos him, if_pos him]
    have hpref_m : ∀ y z, (∀ γ, X.lev γ ≤ m → y γ = z γ) → h y = h z :=
      fun y z hyz => hpref y z fun γ hγ => hyz γ (hγ.trans him)
    exact (X.E_h_condL_diff_mul (Nat.le_succ m) (Nat.succ_le_of_lt hm) hh hpref_m hb hb').symm
  · rw [if_neg him, if_neg him]

private lemma sum_diffL_sq_le {b : Fn ι σ} (hb : TameS b) :
    ∑ m ∈ Finset.range X.L, X.E (fun s y => X.diffL m b s y ^ 2) ≤
      X.E (fun s y => b s y ^ 2) := by
  have hstep : ∀ m ∈ Finset.range X.L,
      X.E (fun s y => X.diffL m b s y ^ 2) =
        X.E (fun s y => X.condL (m + 1) b s y ^ 2) -
        X.E (fun s y => X.condL m b s y ^ 2) := by
    intro m hm
    rw [Finset.mem_range] at hm
    have h1 : (fun s y => X.diffL m b s y ^ 2) =
        fun s y => (1 : ℝ) * (X.condL (m + 1) b s y - X.condL m b s y) *
          (X.condL (m + 1) b s y - X.condL m b s y) := by
      funext s y; simp only [diffL]; ring
    have h2 : (fun s y => X.condL (m + 1) b s y ^ 2) =
        fun s y => (1 : ℝ) * X.condL (m + 1) b s y * X.condL (m + 1) b s y := by
      funext s y; ring
    have h3 : (fun s y => X.condL m b s y ^ 2) =
        fun s y => (1 : ℝ) * X.condL m b s y * X.condL m b s y := by
      funext s y; ring
    rw [h1, h2, h3]
    exact X.E_h_condL_diff_mul (Nat.le_succ m) (Nat.succ_le_of_lt hm)
      (reg_const (W := Finset.univ) 1) (fun _ _ _ => rfl) hb hb
  have hsum : ∑ m ∈ Finset.range X.L, X.E (fun s y => X.diffL m b s y ^ 2) =
      X.E (fun s y => X.condL X.L b s y ^ 2) - X.E (fun s y => X.condL 0 b s y ^ 2) := by
    calc ∑ m ∈ Finset.range X.L, X.E (fun s y => X.diffL m b s y ^ 2)
        = ∑ m ∈ Finset.range X.L, (if 0 ≤ m then
            X.E (fun s y => X.condL (m + 1) b s y ^ 2) -
            X.E (fun s y => X.condL m b s y ^ 2) else 0) := by
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [if_pos (Nat.zero_le m), hstep m hm]
      _ = X.E (fun s y => X.condL X.L b s y ^ 2) -
          X.E (fun s y => X.condL 0 b s y ^ 2) :=
          sum_range_ite_sub (fun m => X.E (fun s y => X.condL m b s y ^ 2)) (Nat.zero_le X.L)
  rw [hsum]
  have hL : (fun s y => X.condL X.L b s y ^ 2) = fun s y => b s y ^ 2 := by
    funext s y; simp [condL]
  rw [hL]
  have h0 : 0 ≤ X.E (fun s y => X.condL 0 b s y ^ 2) :=
    X.E_nonneg fun s y => sq_nonneg _
  linarith

private lemma energy_eq_sum_diffL {v : ι → Fn ι σ} (hv : ∀ α, TameS (v α)) :
    X.energy v = ∑ m ∈ Finset.range X.L, X.E fun s y =>
      ∑ i ∈ Finset.range (m + 1), X.c i *
        ∑ α, ∑ β, X.B i α β y * X.diffL m (v α) s y * X.diffL m (v β) s y := by
  have hterm : ∀ i ∈ Finset.range X.L,
      X.c i * X.E (fun s y => ∑ α, ∑ β, X.B i α β y * (v α s y - X.P i v α s y) *
        (v β s y - X.P i v β s y)) =
      ∑ m ∈ Finset.range X.L, if i ≤ m then
        X.c i * X.E (fun s y => ∑ α, ∑ β,
          X.B i α β y * X.diffL m (v α) s y * X.diffL m (v β) s y) else 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hP : (fun s y => ∑ α, ∑ β, X.B i α β y * (v α s y - X.P i v α s y) *
          (v β s y - X.P i v β s y)) =
        fun s y => ∑ α, ∑ β, X.B i α β y * (X.condL X.L (v α) s y - X.condL i (v α) s y) *
          (X.condL X.L (v β) s y - X.condL i (v β) s y) := by
      funext s y
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      by_cases hα : X.lev α ≤ i
      · by_cases hβ : X.lev β ≤ i
        · simp [P, condL, hi, hα, hβ]
        · rw [X.B_eq_zero_right hi α β (by omega) y]; ring
      · rw [X.B_eq_zero_left hi α β (by omega) y]; ring
    have hdiff_tame : ∀ α, TameS (fun s y => X.condL X.L (v α) s y - X.condL i (v α) s y) :=
      fun α => (X.condL_tame le_rfl (hv α)).sub (X.condL_tame (le_of_lt hi) (hv α))
    have hE1 : X.E (fun s y => ∑ α, ∑ β, X.B i α β y *
          (X.condL X.L (v α) s y - X.condL i (v α) s y) *
          (X.condL X.L (v β) s y - X.condL i (v β) s y)) =
        ∑ α, ∑ β, X.E (fun s y => X.B i α β y *
          (X.condL X.L (v α) s y - X.condL i (v α) s y) *
          (X.condL X.L (v β) s y - X.condL i (v β) s y)) := by
      rw [X.E_sum Finset.univ fun α _ =>
        TameS.sum Finset.univ fun β _ =>
          ((TameS.of_tame (X.B_tame hi α β)).mul (hdiff_tame α)).mul (hdiff_tame β)]
      refine Finset.sum_congr rfl fun α _ => ?_
      exact X.E_sum Finset.univ fun β _ =>
        ((TameS.of_tame (X.B_tame hi α β)).mul (hdiff_tame α)).mul (hdiff_tame β)
    have hE2 : (∑ α, ∑ β, X.E (fun s y => X.B i α β y *
          (X.condL X.L (v α) s y - X.condL i (v α) s y) *
          (X.condL X.L (v β) s y - X.condL i (v β) s y))) =
        ∑ m ∈ Finset.range X.L, if i ≤ m then
          X.E (fun s y => ∑ α, ∑ β,
            X.B i α β y * X.diffL m (v α) s y * X.diffL m (v β) s y) else 0 := by
      calc (∑ α, ∑ β, X.E (fun s y => X.B i α β y *
              (X.condL X.L (v α) s y - X.condL i (v α) s y) *
              (X.condL X.L (v β) s y - X.condL i (v β) s y)))
          = ∑ α, ∑ β, ∑ m ∈ Finset.range X.L, if i ≤ m then
              X.E (fun s y => X.B i α β y * X.diffL m (v α) s y * X.diffL m (v β) s y) else 0 := by
            refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
            exact X.E_h_condL_diff_sum (le_of_lt hi) (X.B_tame hi α β) (X.B_prefix hi α β)
              (hv α) (hv β)
        _ = ∑ α, ∑ m ∈ Finset.range X.L, ∑ β, if i ≤ m then
              X.E (fun s y => X.B i α β y * X.diffL m (v α) s y * X.diffL m (v β) s y) else 0 := by
            refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
        _ = ∑ m ∈ Finset.range X.L, ∑ α, ∑ β, if i ≤ m then
              X.E (fun s y => X.B i α β y * X.diffL m (v α) s y * X.diffL m (v β) s y) else 0 :=
            Finset.sum_comm
        _ = ∑ m ∈ Finset.range X.L, if i ≤ m then
              X.E (fun s y => ∑ α, ∑ β,
                X.B i α β y * X.diffL m (v α) s y * X.diffL m (v β) s y) else 0 := by
            refine Finset.sum_congr rfl fun m hm => ?_
            rw [Finset.mem_range] at hm
            by_cases him : i ≤ m
            · simp only [if_pos him]
              symm
              rw [X.E_sum Finset.univ fun α _ =>
                TameS.sum Finset.univ fun β _ =>
                  ((TameS.of_tame (X.B_tame hi α β)).mul (X.diffL_tame hm (hv α))).mul
                    (X.diffL_tame hm (hv β))]
              refine Finset.sum_congr rfl fun α _ => ?_
              exact X.E_sum Finset.univ fun β _ =>
                ((TameS.of_tame (X.B_tame hi α β)).mul (X.diffL_tame hm (hv α))).mul
                  (X.diffL_tame hm (hv β))
            · simp [him]
    rw [hP, hE1, hE2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases him : i ≤ m <;> simp [him]
  calc X.energy v
      = ∑ i ∈ Finset.range X.L, ∑ m ∈ Finset.range X.L, if i ≤ m then
          X.c i * X.E (fun s y => ∑ α, ∑ β,
            X.B i α β y * X.diffL m (v α) s y * X.diffL m (v β) s y) else 0 := by
        unfold energy
        exact Finset.sum_congr rfl hterm
    _ = ∑ m ∈ Finset.range X.L, ∑ i ∈ Finset.range X.L, if i ≤ m then
          X.c i * X.E (fun s y => ∑ α, ∑ β,
            X.B i α β y * X.diffL m (v α) s y * X.diffL m (v β) s y) else 0 :=
        Finset.sum_comm
    _ = ∑ m ∈ Finset.range X.L, ∑ i ∈ Finset.range (m + 1),
          X.c i * X.E (fun s y => ∑ α, ∑ β,
            X.B i α β y * X.diffL m (v α) s y * X.diffL m (v β) s y) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_range] at hm
        exact sum_range_ite_le _ hm
    _ = ∑ m ∈ Finset.range X.L, X.E fun s y =>
          ∑ i ∈ Finset.range (m + 1), X.c i *
            ∑ α, ∑ β, X.B i α β y * X.diffL m (v α) s y * X.diffL m (v β) s y := by
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_range] at hm
        symm
        rw [X.E_sum (Finset.range (m + 1)) fun i hi => by
          rw [Finset.mem_range] at hi
          exact (TameS.sum Finset.univ fun α _ =>
            TameS.sum Finset.univ fun β _ =>
              ((TameS.of_tame (X.B_tame (by omega) α β)).mul (X.diffL_tame hm (hv α))).mul
                (X.diffL_tame hm (hv β))).const_mul (X.c i)]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact X.E_const_mul (X.c i) _

theorem energy_le {v : ι → Fn ι σ} (hv : ∀ α, TameS (v α)) :
    X.energy v ≤ X.K * X.E fun s y => ∑ α, v α s y ^ 2 := by
  rw [X.energy_eq_sum_diffL hv]
  have hstep : ∀ m ∈ Finset.range X.L,
      X.E (fun s y => ∑ i ∈ Finset.range (m + 1), X.c i *
        ∑ α, ∑ β, X.B i α β y * X.diffL m (v α) s y * X.diffL m (v β) s y) ≤
      X.K * ∑ α, X.E (fun s y => X.diffL m (v α) s y ^ 2) := by
    intro m hm
    rw [Finset.mem_range] at hm
    have hpt : ∀ s y,
        (∑ i ∈ Finset.range (m + 1), X.c i *
          ∑ α, ∑ β, X.B i α β y * X.diffL m (v α) s y * X.diffL m (v β) s y) ≤
        X.K * ∑ α, X.diffL m (v α) s y ^ 2 := by
      intro s y
      let x : ι → ℝ := fun α => if X.lev α ≤ m then X.diffL m (v α) s y else 0
      have hx : ∀ α, m + 1 ≤ X.lev α → x α = 0 := by
        intro α hα
        exact if_neg (by omega)
      have hup := X.upper (m + 1) (Nat.succ_le_of_lt hm) y x hx
      have hlhs : (∑ i ∈ Finset.range (m + 1), X.c i *
            ∑ α, ∑ β, X.B i α β y * X.diffL m (v α) s y * X.diffL m (v β) s y) =
          ∑ i ∈ Finset.range (m + 1), ((X.a i)⁻¹ - (X.a (i + 1))⁻¹) *
            ∑ α, ∑ β, x α * x β * pd α (pd β (X.g i)) y := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [c]
        congr 1
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        change X.B i α β y * X.diffL m (v α) s y * X.diffL m (v β) s y =
          x α * x β * X.B i α β y
        by_cases hα : X.lev α ≤ m
        · by_cases hβ : X.lev β ≤ m
          · simp only [x, if_pos hα, if_pos hβ]; ring
          · rw [X.B_eq_zero_right (by omega) α β (by omega) y]; ring
        · rw [X.B_eq_zero_left (by omega) α β (by omega) y]; ring
      have hrhs : X.K * ∑ α, x α ^ 2 ≤ X.K * ∑ α, X.diffL m (v α) s y ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ X.K_nonneg
        refine Finset.sum_le_sum fun α _ => ?_
        by_cases hα : X.lev α ≤ m
        · simp only [x, if_pos hα]; exact le_rfl
        · have hx0 : x α = 0 := if_neg hα
          have h0 : (0 : ℝ) ^ 2 = 0 := by norm_num
          rw [hx0, h0]
          exact sq_nonneg _
      rw [hlhs]
      exact hup.trans hrhs
    have hlhs_tame : TameS (fun s y => ∑ i ∈ Finset.range (m + 1), X.c i *
        ∑ α, ∑ β, X.B i α β y * X.diffL m (v α) s y * X.diffL m (v β) s y) :=
      TameS.sum (Finset.range (m + 1)) fun i hi => by
        rw [Finset.mem_range] at hi
        exact (TameS.sum Finset.univ fun α _ =>
          TameS.sum Finset.univ fun β _ =>
            ((TameS.of_tame (X.B_tame (by omega) α β)).mul (X.diffL_tame hm (hv α))).mul
              (X.diffL_tame hm (hv β))).const_mul (X.c i)
    have hrhs_tame : TameS (fun s y => X.K * ∑ α, X.diffL m (v α) s y ^ 2) :=
      (TameS.sum Finset.univ fun α _ => (X.diffL_tame hm (hv α)).sq).const_mul X.K
    calc X.E (fun s y => ∑ i ∈ Finset.range (m + 1), X.c i *
            ∑ α, ∑ β, X.B i α β y * X.diffL m (v α) s y * X.diffL m (v β) s y)
        ≤ X.E (fun s y => X.K * ∑ α, X.diffL m (v α) s y ^ 2) :=
          X.E_mono hlhs_tame hrhs_tame hpt
      _ = X.K * X.E (fun s y => ∑ α, X.diffL m (v α) s y ^ 2) :=
          X.E_const_mul X.K _
      _ = X.K * ∑ α, X.E (fun s y => X.diffL m (v α) s y ^ 2) := by
          rw [X.E_sum Finset.univ fun α _ => (X.diffL_tame hm (hv α)).sq]
  calc ∑ m ∈ Finset.range X.L, X.E (fun s y => ∑ i ∈ Finset.range (m + 1), X.c i *
          ∑ α, ∑ β, X.B i α β y * X.diffL m (v α) s y * X.diffL m (v β) s y)
      ≤ ∑ m ∈ Finset.range X.L, X.K * ∑ α, X.E (fun s y => X.diffL m (v α) s y ^ 2) :=
        Finset.sum_le_sum hstep
    _ = X.K * ∑ m ∈ Finset.range X.L, ∑ α, X.E (fun s y => X.diffL m (v α) s y ^ 2) := by
        rw [← Finset.mul_sum]
    _ = X.K * ∑ α, ∑ m ∈ Finset.range X.L, X.E (fun s y => X.diffL m (v α) s y ^ 2) := by
        rw [Finset.sum_comm]
    _ ≤ X.K * ∑ α, X.E (fun s y => v α s y ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ X.K_nonneg
        exact Finset.sum_le_sum fun α _ => X.sum_diffL_sq_le (hv α)
    _ = X.K * X.E fun s y => ∑ α, v α s y ^ 2 := by
        rw [X.E_sum Finset.univ fun α _ => (hv α).sq]

end SpinGlass.Chain
