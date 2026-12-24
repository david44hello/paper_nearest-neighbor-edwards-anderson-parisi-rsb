-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.ChainKey
public import SpinGlass.Proofs.ChainImages

/-! Density of the images of tame functions, and the dual form of the inequality. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass.Chain
variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] (X : Chain ι σ)

private lemma a_pos : ∀ i ≤ X.L, 0 < X.a i := by
  intro i
  induction i with
  | zero => intro _; exact X.pos
  | succ i ih =>
    intro hi
    exact lt_trans (ih (Nat.le_of_succ_le hi)) (X.inc i (Nat.lt_of_succ_le hi))

private lemma del_pos (i : ℕ) (hi : i < X.L) : 0 < X.del i :=
  sub_pos.mpr (X.inc i hi)

private lemma c_pos (i : ℕ) (hi : i < X.L) : 0 < X.c i := by
  have ha0 : 0 < X.a i := X.a_pos i hi.le
  have ha1 : 0 < X.a (i + 1) := lt_trans ha0 (X.inc i hi)
  have h : X.c i = (X.a (i + 1) - X.a i) / (X.a i * X.a (i + 1)) := by
    rw [c]
    field_simp [ha0.ne', ha1.ne']
  rw [h]
  exact div_pos (sub_pos.mpr (X.inc i hi)) (mul_pos ha0 ha1)

private lemma sum_del (n : ℕ) : ∑ i ∈ Finset.range n, X.del i = X.a n - X.a 0 := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, del]; ring

private lemma sum_del_L : ∑ i ∈ Finset.range X.L, X.del i = 1 - X.a 0 := by
  rw [X.sum_del, X.top]

private lemma sum_range_split {n i : ℕ} (hi : i ≤ n) (f g : ℕ → ℝ) (v : ℝ)
    (h1 : ∀ j < i, f j = g j) (h2 : ∀ j, i ≤ j → j < n → f j = X.del j * v) :
    ∑ j ∈ Finset.range n, f j = (∑ j ∈ Finset.range i, g j) + (X.a n - X.a i) * v := by
  induction n with
  | zero =>
    have hi0 : i = 0 := Nat.le_zero.mp hi
    subst hi0
    simp
  | succ m ih =>
    rcases eq_or_lt_of_le hi with rfl | hlt
    · simp only [sub_self, zero_mul, add_zero]
      exact Finset.sum_congr rfl fun j hj => h1 j (Finset.mem_range.mp hj)
    · have him : i ≤ m := Nat.lt_succ_iff.mp hlt
      rw [Finset.sum_range_succ, ih him (fun j hj1 hj2 => h2 j hj1 (Nat.lt_succ_of_lt hj2)),
        h2 m him (Nat.lt_succ_self m), del]
      ring

private lemma sum_c_weighted (n : ℕ) (hn : n ≤ X.L) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range n, X.c i * (X.a i * f i - ∑ j ∈ Finset.range i, X.del j * f j) =
      (X.a n)⁻¹ * ∑ j ∈ Finset.range n, X.del j * f j := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hm : m ≤ X.L := Nat.le_of_succ_le hn
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih hm]
    have ha0 : X.a m ≠ 0 := (X.a_pos m hm).ne'
    have ha1 : X.a (m + 1) ≠ 0 := (X.a_pos (m + 1) hn).ne'
    simp only [c, del]
    field_simp [ha0, ha1]
    ring

private lemma tameS_const (r : ℝ) : TameS (fun (_ : σ) (_ : ι → ℝ) => r) :=
  fun _ => reg_const r

private lemma tameS_of_fn (η : σ → ℝ) : TameS (fun s (_ : ι → ℝ) => η s) :=
  fun s => reg_const (η s)

private lemma tameS_add {b b' : Fn ι σ} (hb : TameS b) (hb' : TameS b') :
    TameS (fun s y => b s y + b' s y) :=
  fun s => (hb s).add (hb' s)

private lemma tameS_sub {b b' : Fn ι σ} (hb : TameS b) (hb' : TameS b') :
    TameS (fun s y => b s y - b' s y) :=
  fun s => (hb s).sub (hb' s)

private lemma tameS_mul {b b' : Fn ι σ} (hb : TameS b) (hb' : TameS b') :
    TameS (fun s y => b s y * b' s y) :=
  fun s => (hb s).mul (hb' s)

private lemma tameS_const_mul (r : ℝ) {b : Fn ι σ} (hb : TameS b) :
    TameS (fun s y => r * b s y) :=
  fun s => (hb s).const_mul r

private lemma tameS_sq {b : Fn ι σ} (hb : TameS b) : TameS (fun s y => b s y ^ 2) :=
  fun s => by simpa only [sq] using (hb s).mul (hb s)

private lemma tameS_sum {τ : Type} (t : Finset τ) {F : τ → Fn ι σ}
    (h : ∀ j ∈ t, TameS (F j)) : TameS (fun s y => ∑ j ∈ t, F j s y) :=
  fun s => Reg.sum t fun j hj => h j hj s

private lemma tameS_cond {i : ℕ} (hi : i < X.L) {b : Fn ι σ} (hb : TameS b) :
    TameS (fun (_ : σ) => X.cond i b) :=
  fun _ => X.cond_tame hi hb

private lemma E_one : X.E (fun _ _ => 1) = 1 := by
  simp [E, X.total]

private lemma E_const_mul (r : ℝ) (b : Fn ι σ) :
    X.E (fun s y => r * b s y) = r * X.E b := by
  simp only [E, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← integral_const_mul]
  congr 1; ext y; ring

private lemma E_const (r : ℝ) : X.E (fun _ _ => r) = r := by
  simpa [X.E_one] using X.E_const_mul r (fun _ _ => 1)

private lemma E_add {b b' : Fn ι σ} (hb : TameS b) (hb' : TameS b') :
    X.E (fun s y => b s y + b' s y) = X.E b + X.E b' := by
  simp only [E, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← integral_add (X.integrable_E hb s) (X.integrable_E hb' s)]
  congr 1; ext y; ring

private lemma E_sub {b b' : Fn ι σ} (hb : TameS b) (hb' : TameS b') :
    X.E (fun s y => b s y - b' s y) = X.E b - X.E b' := by
  simp only [E, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← integral_sub (X.integrable_E hb s) (X.integrable_E hb' s)]
  congr 1; ext y; ring

private lemma E_sum {τ : Type} (t : Finset τ) {F : τ → Fn ι σ}
    (h : ∀ j ∈ t, TameS (F j)) :
    X.E (fun s y => ∑ j ∈ t, F j s y) = ∑ j ∈ t, X.E (F j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [E]
  | insert a s ha ih =>
    have h1 : (fun s' y' => ∑ j ∈ insert a s, F j s' y') =
        (fun s' y' => F a s' y' + ∑ j ∈ s, F j s' y') := by
      ext s' y'; exact Finset.sum_insert ha
    rw [h1, X.E_add (h a (Finset.mem_insert_self a s))
        (tameS_sum s fun j hj => h j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => h j (Finset.mem_insert_of_mem hj), Finset.sum_insert ha]

private lemma E_nonneg {b : Fn ι σ} (h : ∀ s y, 0 ≤ b s y) : 0 ≤ X.E b := by
  unfold E
  exact Finset.sum_nonneg fun s _ => integral_nonneg fun y => mul_nonneg (Real.exp_nonneg _) (h s y)

private lemma E_sq_nonneg (b : Fn ι σ) : 0 ≤ X.E (fun s y => b s y ^ 2) :=
  X.E_nonneg fun s y => sq_nonneg (b s y)

private lemma E_le {b b' : Fn ι σ} (hb : TameS b) (hb' : TameS b')
    (h : ∀ s y, b s y ≤ b' s y) : X.E b ≤ X.E b' := by
  have h0 := X.E_nonneg (b := fun s y => b' s y - b s y) fun s y => sub_nonneg.mpr (h s y)
  rw [X.E_sub hb' hb] at h0
  linarith

private lemma E_mul_sq_le {b b' : Fn ι σ} (hb : TameS b) (hb' : TameS b') :
    X.E (fun s y => b s y * b' s y) ^ 2 ≤
      X.E (fun s y => b s y ^ 2) * X.E (fun s y => b' s y ^ 2) := by
  set P := X.E (fun s y => b s y ^ 2)
  set Q := X.E (fun s y => b s y * b' s y)
  set R := X.E (fun s y => b' s y ^ 2)
  have hquad : ∀ t : ℝ, 0 ≤ P + 2 * t * Q + t ^ 2 * R := by
    intro t
    have h0 : 0 ≤ X.E (fun s y => (b s y + t * b' s y) ^ 2) := X.E_sq_nonneg _
    have hexp : (fun s y => (b s y + t * b' s y) ^ 2) =
        (fun s y => (b s y ^ 2 + (2 * t) * (b s y * b' s y)) + t ^ 2 * b' s y ^ 2) := by
      ext s y; ring
    rw [hexp, X.E_add (tameS_add (tameS_sq hb) (tameS_const_mul _ (tameS_mul hb hb')))
        (tameS_const_mul _ (tameS_sq hb')),
      X.E_add (tameS_sq hb) (tameS_const_mul _ (tameS_mul hb hb')),
      X.E_const_mul, X.E_const_mul] at h0
    linarith
  have hR : 0 ≤ R := X.E_sq_nonneg b'
  rcases hR.eq_or_lt with hR0 | hRpos
  · have hQ0 : Q = 0 := by
      by_contra hQ
      have h1 := hquad (-(P + 1) / (2 * Q))
      rw [← hR0] at h1
      have h2 : 2 * (-(P + 1) / (2 * Q)) * Q = -(P + 1) := by
        field_simp [hQ]
      linarith
    rw [hQ0, ← hR0]; simp
  · have h1 := hquad (-Q / R)
    have h2 : P + 2 * (-Q / R) * Q + (-Q / R) ^ 2 * R = (P * R - Q ^ 2) / R := by
      field_simp [hRpos.ne']; ring
    rw [h2] at h1
    have h3 : 0 ≤ P * R - Q ^ 2 := by
      have := mul_nonneg h1 hRpos.le
      rwa [div_mul_cancel₀ _ hRpos.ne'] at this
    linarith

private lemma cond_const_mul (i : ℕ) (r : ℝ) (b : Fn ι σ) (y : ι → ℝ) :
    X.cond i (fun s y => r * b s y) y = r * X.cond i b y :=
  X.cond_pull (fun _ => r) (fun _ _ _ => rfl) b y

private lemma cond_const {i : ℕ} (hi : i < X.L) (r : ℝ) (y : ι → ℝ) :
    X.cond i (fun _ _ => r) y = r := by
  have h := X.cond_const_mul i r (fun _ _ => 1) y
  simpa [X.cond_one hi y] using h

private lemma cond_sub (i : ℕ) {b b' : Fn ι σ} (hb : TameS b) (hb' : TameS b') (y : ι → ℝ) :
    X.cond i (fun s y => b s y - b' s y) y = X.cond i b y - X.cond i b' y := by
  have h : (fun s y => b s y - b' s y) = (fun s y => b s y + (-1) * b' s y) := by
    ext s y; ring
  rw [h, X.cond_add hb (tameS_const_mul (-1) hb') y, X.cond_const_mul i (-1) b' y]
  ring

private lemma cond_sum {τ : Type} (i : ℕ) (t : Finset τ) {F : τ → Fn ι σ}
    (h : ∀ j ∈ t, TameS (F j)) (y : ι → ℝ) :
    X.cond i (fun s y => ∑ j ∈ t, F j s y) y = ∑ j ∈ t, X.cond i (F j) y := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [cond]
  | insert a s ha ih =>
    have h1 : (fun s' y' => ∑ j ∈ insert a s, F j s' y') =
        (fun s' y' => F a s' y' + ∑ j ∈ s, F j s' y') := by
      ext s' y'; exact Finset.sum_insert ha
    rw [h1, X.cond_add (h a (Finset.mem_insert_self a s))
        (tameS_sum s fun j hj => h j (Finset.mem_insert_of_mem hj)) y,
      ih fun j hj => h j (Finset.mem_insert_of_mem hj), Finset.sum_insert ha]

private def dualB (x z : Fn ι σ) : ℝ :=
  X.E (fun s y => x s y * z s y) -
  ∑ i ∈ Finset.range X.L, X.del i * X.E (fun _ y => X.cond i x y * X.cond i z y) -
  X.a 0 * X.E x * X.E z

private lemma dual_eq_dualB (x : Fn ι σ) : X.dual x = X.dualB x x := by
  simp only [dual, dualB, sq, mul_assoc]

private lemma dualB_symm (x z : Fn ι σ) : X.dualB x z = X.dualB z x := by
  unfold dualB
  have h1 : (fun s y => x s y * z s y) = (fun s y => z s y * x s y) := by
    ext s y; ring
  have h2 : ∑ i ∈ Finset.range X.L, X.del i * X.E (fun _ y => X.cond i x y * X.cond i z y) =
      ∑ i ∈ Finset.range X.L, X.del i * X.E (fun _ y => X.cond i z y * X.cond i x y) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2; ext _ y; ring
  rw [h1, h2]
  ring

private lemma dualB_add_left {x x' z : Fn ι σ} (hx : TameS x) (hx' : TameS x') (hz : TameS z) :
    X.dualB (fun s y => x s y + x' s y) z = X.dualB x z + X.dualB x' z := by
  unfold dualB
  have h1 : X.E (fun s y => (x s y + x' s y) * z s y) =
      X.E (fun s y => x s y * z s y) + X.E (fun s y => x' s y * z s y) := by
    rw [← X.E_add (tameS_mul hx hz) (tameS_mul hx' hz)]
    congr 1; ext s y; ring
  have h2 : ∑ i ∈ Finset.range X.L,
        X.del i * X.E (fun _ y => X.cond i (fun s y => x s y + x' s y) y * X.cond i z y) =
      (∑ i ∈ Finset.range X.L, X.del i * X.E (fun _ y => X.cond i x y * X.cond i z y)) +
      (∑ i ∈ Finset.range X.L, X.del i * X.E (fun _ y => X.cond i x' y * X.cond i z y)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < X.L := Finset.mem_range.mp hi
    have hE : X.E (fun _ y => X.cond i (fun s y => x s y + x' s y) y * X.cond i z y) =
        X.E (fun _ y => X.cond i x y * X.cond i z y) +
        X.E (fun _ y => X.cond i x' y * X.cond i z y) := by
      rw [← X.E_add (tameS_mul (X.tameS_cond hi' hx) (X.tameS_cond hi' hz))
        (tameS_mul (X.tameS_cond hi' hx') (X.tameS_cond hi' hz))]
      congr 1; ext _ y
      rw [X.cond_add hx hx' y]
      ring
    rw [hE, mul_add]
  rw [h1, h2, X.E_add hx hx']
  ring

private lemma dualB_add_right {x z z' : Fn ι σ} (hx : TameS x) (hz : TameS z) (hz' : TameS z') :
    X.dualB x (fun s y => z s y + z' s y) = X.dualB x z + X.dualB x z' := by
  rw [X.dualB_symm, X.dualB_add_left hz hz' hx, X.dualB_symm z x, X.dualB_symm z' x]

private lemma dualB_smul_left (r : ℝ) (x z : Fn ι σ) :
    X.dualB (fun s y => r * x s y) z = r * X.dualB x z := by
  unfold dualB
  have h1 : X.E (fun s y => r * x s y * z s y) = r * X.E (fun s y => x s y * z s y) := by
    rw [← X.E_const_mul r]
    congr 1; ext s y; ring
  have h2 : ∑ i ∈ Finset.range X.L,
        X.del i * X.E (fun _ y => X.cond i (fun s y => r * x s y) y * X.cond i z y) =
      r * ∑ i ∈ Finset.range X.L, X.del i * X.E (fun _ y => X.cond i x y * X.cond i z y) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hE : X.E (fun _ y => X.cond i (fun s y => r * x s y) y * X.cond i z y) =
        r * X.E (fun _ y => X.cond i x y * X.cond i z y) := by
      rw [← X.E_const_mul r]
      congr 1; ext _ y
      rw [X.cond_const_mul i r x y]
      ring
    rw [hE]; ring
  rw [h1, h2, X.E_const_mul]
  ring

private lemma dualB_smul_right (r : ℝ) (x z : Fn ι σ) :
    X.dualB x (fun s y => r * z s y) = r * X.dualB x z := by
  rw [X.dualB_symm, X.dualB_smul_left, X.dualB_symm]

private lemma dualB_sub_left {x x' z : Fn ι σ} (hx : TameS x) (hx' : TameS x') (hz : TameS z) :
    X.dualB (fun s y => x s y - x' s y) z = X.dualB x z - X.dualB x' z := by
  have h : (fun s y => x s y - x' s y) = (fun s y => x s y + (-1) * x' s y) := by
    ext s y; ring
  rw [h, X.dualB_add_left hx (tameS_const_mul (-1) hx') hz, X.dualB_smul_left (-1) x' z]
  ring

private lemma dualB_sub_right {x z z' : Fn ι σ} (hx : TameS x) (hz : TameS z) (hz' : TameS z') :
    X.dualB x (fun s y => z s y - z' s y) = X.dualB x z - X.dualB x z' := by
  rw [X.dualB_symm, X.dualB_sub_left hz hz' hx, X.dualB_symm z x, X.dualB_symm z' x]

private lemma dualB_sum_left {τ : Type} (t : Finset τ) {F : τ → Fn ι σ}
    (hF : ∀ j ∈ t, TameS (F j)) {z : Fn ι σ} (hz : TameS z) :
    X.dualB (fun s y => ∑ j ∈ t, F j s y) z = ∑ j ∈ t, X.dualB (F j) z := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp [dualB, E, cond]
  | insert a s ha ih =>
    have h1 : (fun s' y' => ∑ j ∈ insert a s, F j s' y') =
        (fun s' y' => F a s' y' + ∑ j ∈ s, F j s' y') := by
      ext s' y'; exact Finset.sum_insert ha
    rw [h1, X.dualB_add_left (hF a (Finset.mem_insert_self a s))
        (tameS_sum s fun j hj => hF j (Finset.mem_insert_of_mem hj)) hz,
      ih fun j hj => hF j (Finset.mem_insert_of_mem hj), Finset.sum_insert ha]

private lemma dualB_const_left (r : ℝ) {z : Fn ι σ} (hz : TameS z) :
    X.dualB (fun _ _ => r) z = 0 := by
  unfold dualB
  have h1 : X.E (fun s y => r * z s y) = r * X.E z := X.E_const_mul r z
  have h2 : ∑ i ∈ Finset.range X.L,
        X.del i * X.E (fun _ y => X.cond i (fun _ _ => r) y * X.cond i z y) =
      (1 - X.a 0) * (r * X.E z) := by
    calc ∑ i ∈ Finset.range X.L,
          X.del i * X.E (fun _ y => X.cond i (fun _ _ => r) y * X.cond i z y)
        = ∑ i ∈ Finset.range X.L, X.del i * (r * X.E z) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' : i < X.L := Finset.mem_range.mp hi
          have hE : X.E (fun _ y => X.cond i (fun _ _ => r) y * X.cond i z y) = r * X.E z := by
            calc X.E (fun _ y => X.cond i (fun _ _ => r) y * X.cond i z y)
                = X.E (fun _ y => r * X.cond i z y) := by
                  congr 1; ext _ y; rw [X.cond_const hi' r y]
              _ = r * X.E (fun _ => X.cond i z) := X.E_const_mul r (fun _ => X.cond i z)
              _ = r * X.E z := by rw [X.E_cond hi' hz]
          rw [hE]
      _ = (∑ i ∈ Finset.range X.L, X.del i) * (r * X.E z) := by rw [← Finset.sum_mul]
      _ = (1 - X.a 0) * (r * X.E z) := by rw [X.sum_del_L]
  rw [h1, h2, X.E_const]
  ring

private lemma dual_add {x z : Fn ι σ} (hx : TameS x) (hz : TameS z) :
    X.dual (fun s y => x s y + z s y) = X.dual x + 2 * X.dualB x z + X.dual z := by
  rw [X.dual_eq_dualB, X.dualB_add_left hx hz (tameS_add hx hz),
    X.dualB_add_right hx hx hz, X.dualB_add_right hz hx hz,
    X.dualB_symm z x, ← X.dual_eq_dualB, ← X.dual_eq_dualB]
  ring

private lemma dual_nonneg {x : Fn ι σ} (hx : TameS x) : 0 ≤ X.dual x := by
  set m : ℝ := X.E x
  set xm : Fn ι σ := fun s y => x s y - m
  have hxm : TameS xm := tameS_sub hx (tameS_const m)
  have hExm : X.E xm = 0 := by
    calc X.E xm = X.E (fun s y => x s y - m) := rfl
      _ = X.E x - X.E (fun _ _ => m) := X.E_sub hx (tameS_const m)
      _ = 0 := by rw [X.E_const]; ring
  have hshift : X.dual x = X.dual xm := by
    symm
    calc X.dual xm
        = X.dualB (fun s y => x s y - m) xm := X.dual_eq_dualB xm
      _ = X.dualB x xm - X.dualB (fun _ _ => m) xm := X.dualB_sub_left hx (tameS_const m) hxm
      _ = X.dualB x (fun s y => x s y - m) := by rw [X.dualB_const_left m hxm, sub_zero]
      _ = X.dualB x x - X.dualB x (fun _ _ => m) := X.dualB_sub_right hx hx (tameS_const m)
      _ = X.dual x := by
          rw [X.dualB_symm x (fun _ _ => m), X.dualB_const_left m hx, sub_zero, ← X.dual_eq_dualB]
  rw [hshift]
  unfold dual
  have hsum : ∑ i ∈ Finset.range X.L, X.del i * X.E (fun _ y => X.cond i xm y ^ 2) ≤
      (1 - X.a 0) * X.E (fun s y => xm s y ^ 2) := by
    calc ∑ i ∈ Finset.range X.L, X.del i * X.E (fun _ y => X.cond i xm y ^ 2)
        ≤ ∑ i ∈ Finset.range X.L, X.del i * X.E (fun s y => xm s y ^ 2) :=
          Finset.sum_le_sum fun i hi =>
            mul_le_mul_of_nonneg_left (X.E_cond_sq_le (Finset.mem_range.mp hi) hxm)
              (X.del_pos i (Finset.mem_range.mp hi)).le
      _ = (∑ i ∈ Finset.range X.L, X.del i) * X.E (fun s y => xm s y ^ 2) := by
          rw [← Finset.sum_mul]
      _ = (1 - X.a 0) * X.E (fun s y => xm s y ^ 2) := by
          rw [X.sum_del_L]
  have hsq : 0 ≤ X.E (fun s y => xm s y ^ 2) := X.E_sq_nonneg xm
  have ha0 : 0 ≤ X.a 0 * X.E (fun s y => xm s y ^ 2) := mul_nonneg X.pos.le hsq
  rw [hExm]
  linarith

private lemma sq_le_young (a b t : ℝ) (ht : 0 < t) :
    b ^ 2 ≤ (1 + t) * a ^ 2 + (1 + t⁻¹) * (b - a) ^ 2 := by
  have h1 : 0 ≤ (t * a - (b - a)) ^ 2 := sq_nonneg _
  have h2 : (t * a - (b - a)) ^ 2 =
      t * ((1 + t) * a ^ 2 + (1 + t⁻¹) * (b - a) ^ 2 - b ^ 2) := by
    field_simp [ht.ne']
    ring
  rw [h2] at h1
  have h3 : 0 ≤ (1 + t) * a ^ 2 + (1 + t⁻¹) * (b - a) ^ 2 - b ^ 2 :=
    nonneg_of_mul_nonneg_right h1 ht
  linarith

private lemma cost_le_young {w g : Fn ι σ} (hw : TameS w) (hg : TameS g) {t : ℝ} (ht : 0 < t) :
    X.cost g ≤ (1 + t) * X.cost w + (1 + t⁻¹) * X.cost (fun s y => w s y - g s y) := by
  unfold cost
  have h0 : X.E (fun s y => g s y ^ 2) ≤
      (1 + t) * X.E (fun s y => w s y ^ 2) +
      (1 + t⁻¹) * X.E (fun s y => (w s y - g s y) ^ 2) := by
    have hle := X.E_le (tameS_sq hg)
      (tameS_add (tameS_const_mul (1 + t) (tameS_sq hw))
        (tameS_const_mul (1 + t⁻¹) (tameS_sq (tameS_sub hw hg))))
      fun s y => by
        have hy := sq_le_young (w s y) (g s y) t ht
        have hsq : (g s y - w s y) ^ 2 = (w s y - g s y) ^ 2 := by ring
        linarith
    rw [X.E_add (tameS_const_mul _ (tameS_sq hw))
        (tameS_const_mul _ (tameS_sq (tameS_sub hw hg))),
      X.E_const_mul, X.E_const_mul] at hle
    exact hle
  have hsum : ∑ i ∈ Finset.range X.L, X.c i * X.E (fun _ y => X.cond i g y ^ 2) ≤
      (1 + t) * (∑ i ∈ Finset.range X.L, X.c i * X.E (fun _ y => X.cond i w y ^ 2)) +
      (1 + t⁻¹) * (∑ i ∈ Finset.range X.L, X.c i *
        X.E (fun _ y => X.cond i (fun s y => w s y - g s y) y ^ 2)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : i < X.L := Finset.mem_range.mp hi
    have hci : 0 ≤ X.c i := (X.c_pos i hi').le
    have hle := X.E_le (tameS_sq (X.tameS_cond hi' hg))
      (tameS_add (tameS_const_mul (1 + t) (tameS_sq (X.tameS_cond hi' hw)))
        (tameS_const_mul (1 + t⁻¹) (tameS_sq (X.tameS_cond hi' (tameS_sub hw hg)))))
      fun _ y => by
        have hy := sq_le_young (X.cond i w y) (X.cond i g y) t ht
        have hsub : X.cond i (fun s y => w s y - g s y) y = X.cond i w y - X.cond i g y :=
          X.cond_sub i hw hg y
        have hsq : (X.cond i g y - X.cond i w y) ^ 2 = (X.cond i w y - X.cond i g y) ^ 2 := by
          ring
        rw [hsub]; linarith
    rw [X.E_add (tameS_const_mul _ (tameS_sq (X.tameS_cond hi' hw)))
        (tameS_const_mul _ (tameS_sq (X.tameS_cond hi' (tameS_sub hw hg)))),
      X.E_const_mul, X.E_const_mul] at hle
    calc X.c i * X.E (fun _ y => X.cond i g y ^ 2)
        ≤ X.c i * ((1 + t) * X.E (fun _ y => X.cond i w y ^ 2) +
            (1 + t⁻¹) * X.E (fun _ y => X.cond i (fun s y => w s y - g s y) y ^ 2)) :=
          mul_le_mul_of_nonneg_left hle hci
      _ = (1 + t) * (X.c i * X.E (fun _ y => X.cond i w y ^ 2)) +
            (1 + t⁻¹) * (X.c i * X.E (fun _ y => X.cond i (fun s y => w s y - g s y) y ^ 2)) := by
          ring
  linarith

private lemma exists_stationary (A : X.Direction) :
    ∃ η : σ → ℝ, ∀ u : σ → ℝ,
      X.dualB (fun s _ => u s) (fun s y => η s + A.U s y) = 0 := by
  classical
  let e : σ → σ → ℝ := fun s s' => if s' = s then 1 else 0
  have hu_eq : ∀ u : σ → ℝ,
      (fun (s' : σ) (_ : ι → ℝ) => u s') =
      (fun s' _ => ∑ s : σ, u s * e s s') := by
    intro u
    ext s' _
    rw [Finset.sum_eq_single s']
    · simp [e]
    · intro s _ hs; simp [e, Ne.symm hs]
    · intro h; exact absurd (Finset.mem_univ s') h
  have hdualB_expand : ∀ (u : σ → ℝ) {z : Fn ι σ}, TameS z →
      X.dualB (fun s _ => u s) z =
        ∑ s : σ, u s * X.dualB (fun s' _ => e s s') z := by
    intro u z hz
    rw [hu_eq u, X.dualB_sum_left Finset.univ
      (F := fun s s' _ => u s * e s s')
      (fun s _ => tameS_const_mul (u s) (tameS_of_fn (e s))) hz]
    refine Finset.sum_congr rfl fun s _ => ?_
    exact X.dualB_smul_left (u s) (fun s' _ => e s s') z
  let dot : (σ → ℝ) → (σ → ℝ) → ℝ := fun u v => ∑ s, u s * v s
  have hdot_symm : ∀ u v, dot u v = dot v u := fun u v => by
    simp only [dot, mul_comm]
  have hdot_zero : ∀ {v : σ → ℝ}, dot v v = 0 → v = 0 := by
    intro v hv
    ext s
    have hnn : ∀ s' ∈ (Finset.univ : Finset σ), 0 ≤ v s' * v s' :=
      fun s' _ => mul_self_nonneg (v s')
    have hs := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hv s (Finset.mem_univ s)
    exact mul_self_eq_zero.mp hs
  let T : (σ → ℝ) →ₗ[ℝ] (σ → ℝ) :=
    { toFun := fun v s => X.dualB (fun s' _ => e s s') (fun s' _ => v s')
      map_add' := fun v₁ v₂ => by
        ext s
        exact X.dualB_add_right (tameS_of_fn (e s)) (tameS_of_fn v₁) (tameS_of_fn v₂)
      map_smul' := fun r v => by
        ext s
        simpa only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] using
          X.dualB_smul_right r (fun s' _ => e s s') (fun s' _ => v s') }
  have hdot_T : ∀ u v, dot u (T v) = X.dualB (fun s _ => u s) (fun s _ => v s) := by
    intro u v
    rw [hdualB_expand u (tameS_of_fn v)]
    rfl
  have hT_symm : ∀ u v, dot (T u) v = dot u (T v) := by
    intro u v
    rw [hdot_symm, hdot_T, X.dualB_symm, ← hdot_T]
  let b : σ → ℝ := fun s => -X.dualB (fun s' _ => e s s') A.U
  have hdot_b : ∀ u, dot u b = -X.dualB (fun s _ => u s) A.U := by
    intro u
    rw [hdualB_expand u (X.U_tame A)]
    simp only [dot, b, mul_neg, Finset.sum_neg_distrib]
  have hb_orth : ∀ k, T k = 0 → dot k b = 0 := by
    intro k hk
    rw [hdot_b, neg_eq_zero]
    have hkk : X.dual (fun s _ => k s) = 0 := by
      rw [X.dual_eq_dualB, ← hdot_T, hk]
      simp [dot]
    have hquad : ∀ t : ℝ, 0 ≤ 2 * t * X.dualB (fun s _ => k s) A.U + X.dual A.U := by
      intro t
      have hnn := X.dual_nonneg (tameS_add (tameS_const_mul t (tameS_of_fn k)) (X.U_tame A))
      rw [X.dual_add (tameS_const_mul t (tameS_of_fn k)) (X.U_tame A),
        X.dual_eq_dualB (fun s _ => t * k s),
        X.dualB_smul_left t (fun s _ => k s) (fun s _ => t * k s),
        X.dualB_smul_right t (fun s _ => k s) (fun s _ => k s),
        ← X.dual_eq_dualB, hkk,
        X.dualB_smul_left t (fun s _ => k s) A.U] at hnn
      linarith
    by_contra hℓ
    have h1 := hquad (-(X.dual A.U + 1) / (2 * X.dualB (fun s _ => k s) A.U))
    have h2 : 2 * (-(X.dual A.U + 1) / (2 * X.dualB (fun s _ => k s) A.U)) *
        X.dualB (fun s _ => k s) A.U = -(X.dual A.U + 1) := by
      field_simp [hℓ]
    linarith
  have hKR : LinearMap.ker T ⊓ LinearMap.range T = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro v ⟨hvK, ⟨u, rfl⟩⟩
    apply hdot_zero
    rw [hT_symm, LinearMap.mem_ker.mp hvK]
    simp [dot]
  have htop : LinearMap.ker T ⊔ LinearMap.range T = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker T) (LinearMap.range T)
    have h2 := LinearMap.finrank_range_add_finrank_ker T
    have hbot : Module.finrank ℝ ↥(⊥ : Submodule ℝ (σ → ℝ)) = 0 := by simp
    rw [hKR, hbot, add_zero] at h1
    omega
  have hb_mem : b ∈ LinearMap.ker T ⊔ LinearMap.range T := by
    rw [htop]; exact Submodule.mem_top
  rcases Submodule.mem_sup.mp hb_mem with ⟨k, hk, r, hr, hkr⟩
  rcases hr with ⟨η, rfl⟩
  have hk0 : k = 0 := by
    apply hdot_zero
    have h1 : dot k b = 0 := hb_orth k (LinearMap.mem_ker.mp hk)
    have h2 : dot k (T η) = 0 := by
      rw [← hT_symm, LinearMap.mem_ker.mp hk]
      simp [dot]
    have h3 : dot k b = dot k k + dot k (T η) := by
      rw [← hkr]
      simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    linarith
  rw [hk0, zero_add] at hkr
  refine ⟨η, fun u => ?_⟩
  rw [X.dualB_add_right (tameS_of_fn u) (tameS_of_fn η) (X.U_tame A),
    ← hdot_T, hkr, hdot_b]
  ring

private lemma T_nonneg_aux (A : X.Direction) : 0 ≤ A.T := by
  let v0 : ι → Fn ι σ := fun _ _ _ => 0
  have hv0 : ∀ α, TameS (v0 α) := fun _ => tameS_const 0
  have hP : ∀ i α s y, X.P i v0 α s y = 0 := by
    intro i α s y
    simp [P, v0, cond]
  have hcov : ∀ i α β y, X.cov i v0 α β y = 0 := by
    intro i α β y
    simp [cov, v0, cond]
  have hcovSum : ∀ α β y, X.covSum v0 α β y = 0 := by
    intro α β y
    simp [covSum, hcov]
  have henergy : X.energy v0 = 0 := by
    simp [energy, v0, hP, E]
  have hcorr : X.corr v0 = 0 := by
    simp [corr, hcov, hcovSum, E]
  have hcross : A.cross v0 = 0 := by
    simp [Direction.cross, hcov, E]
  have hpol := X.polarized A hv0 1
  rw [henergy, hcorr, hcross] at hpol
  linarith

/-- The key inequality: a change of the terminal field makes the dual form of
`U` at most `K / (1 + 2K) T`. -/
theorem key_dual (A : X.Direction) :
    ∃ η : σ → ℝ, X.dual (fun s y => η s + A.U s y) ≤ X.K / (1 + 2 * X.K) * A.T := by
  obtain ⟨η, hη⟩ := X.exists_stationary A
  refine ⟨η, ?_⟩
  set x : Fn ι σ := fun s y => η s + A.U s y
  have hx : TameS x := tameS_add (tameS_of_fn η) (X.U_tame A)
  set m : ℝ := X.E x
  set xm : Fn ι σ := fun s y => x s y - m
  have hxm : TameS xm := tameS_sub hx (tameS_const m)
  have hExm : X.E xm = 0 := by
    calc X.E xm = X.E (fun s y => x s y - m) := rfl
      _ = X.E x - X.E (fun _ _ => m) := X.E_sub hx (tameS_const m)
      _ = 0 := by rw [X.E_const]; ring
  set w : Fn ι σ := fun s y => xm s y - ∑ i ∈ Finset.range X.L, X.del i * X.cond i xm y
  have hw : TameS w :=
    tameS_sub hxm
      (tameS_sum (Finset.range X.L) (F := fun i _ y => X.del i * X.cond i xm y)
        fun i hi => tameS_const_mul (X.del i) (X.tameS_cond (Finset.mem_range.mp hi) hxm))
  have hE_w_mul : ∀ {z : Fn ι σ}, TameS z → X.E (fun s y => w s y * z s y) = X.dualB x z := by
    intro z hz
    have hwz : (fun s y => w s y * z s y) =
        (fun s y => xm s y * z s y -
          ∑ i ∈ Finset.range X.L, X.del i * (X.cond i xm y * z s y)) := by
      ext s y
      dsimp [w]
      rw [sub_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hTsum : TameS (fun s y => ∑ i ∈ Finset.range X.L, X.del i * (X.cond i xm y * z s y)) :=
      tameS_sum (Finset.range X.L) (F := fun i s y => X.del i * (X.cond i xm y * z s y))
        fun i hi => tameS_const_mul (X.del i)
          (tameS_mul (X.tameS_cond (Finset.mem_range.mp hi) hxm) hz)
    have hE1 : X.E (fun s y => w s y * z s y) = X.dualB xm z := by
      rw [hwz, X.E_sub (tameS_mul hxm hz) hTsum,
        X.E_sum (Finset.range X.L) (F := fun i s y => X.del i * (X.cond i xm y * z s y))
          fun i hi => tameS_const_mul (X.del i)
            (tameS_mul (X.tameS_cond (Finset.mem_range.mp hi) hxm) hz)]
      unfold dualB
      have hsum_eq : ∑ i ∈ Finset.range X.L, X.E (fun s y => X.del i * (X.cond i xm y * z s y)) =
          ∑ i ∈ Finset.range X.L, X.del i * X.E (fun _ y => X.cond i xm y * X.cond i z y) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [X.E_const_mul, X.E_cond_mul (Finset.mem_range.mp hi) hxm hz]
      rw [hsum_eq, hExm]
      ring
    calc X.E (fun s y => w s y * z s y)
        = X.dualB (fun s y => x s y - m) z := hE1
      _ = X.dualB x z - X.dualB (fun _ _ => m) z := X.dualB_sub_left hx (tameS_const m) hz
      _ = X.dualB x z := by rw [X.dualB_const_left m hz, sub_zero]
  have h0 : ∀ s, ∫ y, Real.exp (X.J s y) * w s y ∂stdG ι = 0 := by
    classical
    intro s
    let ind : σ → ℝ := fun s' => if s' = s then 1 else 0
    have h1 : X.E (fun s' y => w s' y * ind s') =
        ∫ y, Real.exp (X.J s y) * w s y ∂stdG ι := by
      unfold E
      rw [Finset.sum_eq_single s]
      · simp [ind]
      · intro s' _ hs'; simp [ind, hs']
      · intro h; exact absurd (Finset.mem_univ s) h
    rw [← h1, hE_w_mul (tameS_of_fn ind), X.dualB_symm, hη ind]
  have hwU : X.E (fun s y => w s y * A.U s y) = X.dual x := by
    have h1 : X.dualB x A.U = X.dualB x (fun s y => x s y - η s) := by
      congr 1; ext s y; dsimp [x]; ring
    rw [hE_w_mul (X.U_tame A), h1, X.dualB_sub_right hx hx (tameS_of_fn η),
      ← X.dual_eq_dualB, X.dualB_symm x (fun s _ => η s), hη η, sub_zero]
  have hwxm : X.E (fun s y => w s y * xm s y) = X.dual x := by
    calc X.E (fun s y => w s y * xm s y)
        = X.dualB x (fun s y => x s y - m) := hE_w_mul hxm
      _ = X.dualB x x - X.dualB x (fun _ _ => m) := X.dualB_sub_right hx hx (tameS_const m)
      _ = X.dual x := by
          rw [X.dualB_symm x (fun _ _ => m), X.dualB_const_left m hx, sub_zero, ← X.dual_eq_dualB]
  have hcond_w : ∀ i < X.L, ∀ y,
      X.cond i w y = X.a i * X.cond i xm y - ∑ j ∈ Finset.range i, X.del j * X.cond j xm y := by
    intro i hi y
    have hsub : X.cond i w y = X.cond i xm y -
        X.cond i (fun _ y => ∑ j ∈ Finset.range X.L, X.del j * X.cond j xm y) y :=
      X.cond_sub i hxm
        (tameS_sum (Finset.range X.L) (F := fun j _ y => X.del j * X.cond j xm y)
          fun j hj => tameS_const_mul (X.del j) (X.tameS_cond (Finset.mem_range.mp hj) hxm)) y
    have hcsum : X.cond i (fun _ y => ∑ j ∈ Finset.range X.L, X.del j * X.cond j xm y) y =
        ∑ j ∈ Finset.range X.L, X.del j * X.cond i (fun _ => X.cond j xm) y := by
      rw [X.cond_sum i (Finset.range X.L) (F := fun j _ y => X.del j * X.cond j xm y)
        (fun j hj => tameS_const_mul (X.del j) (X.tameS_cond (Finset.mem_range.mp hj) hxm)) y]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact X.cond_const_mul i (X.del j) (fun _ => X.cond j xm) y
    have hsplit := X.sum_range_split hi.le
      (fun j => X.del j * X.cond i (fun _ => X.cond j xm) y)
      (fun j => X.del j * X.cond j xm y)
      (X.cond i xm y)
      (fun j hji => by rw [X.cond_cond' (Nat.le_of_lt hji) hi hxm y])
      (fun j hij hjL => by rw [X.cond_cond hij hjL hxm y])
    rw [hsub, hcsum, hsplit, X.top]
    ring
  have hG : ∀ s y, w s y + ∑ i ∈ Finset.range X.L, X.c i * X.cond i w y = xm s y := by
    intro s y
    have hsum : ∑ i ∈ Finset.range X.L, X.c i * X.cond i w y =
        ∑ j ∈ Finset.range X.L, X.del j * X.cond j xm y := by
      calc ∑ i ∈ Finset.range X.L, X.c i * X.cond i w y
          = ∑ i ∈ Finset.range X.L,
              X.c i * (X.a i * X.cond i xm y - ∑ j ∈ Finset.range i, X.del j * X.cond j xm y) :=
            Finset.sum_congr rfl fun i hi => by rw [hcond_w i (Finset.mem_range.mp hi) y]
        _ = (X.a X.L)⁻¹ * ∑ j ∈ Finset.range X.L, X.del j * X.cond j xm y :=
            X.sum_c_weighted X.L le_rfl (fun j => X.cond j xm y)
        _ = ∑ j ∈ Finset.range X.L, X.del j * X.cond j xm y := by rw [X.top, inv_one, one_mul]
    rw [hsum]
    dsimp [w]
    ring
  have hcost_w : X.cost w = X.dual x := by
    unfold cost
    have hterm : ∀ i ∈ Finset.range X.L,
        X.c i * X.E (fun _ y => X.cond i w y ^ 2) =
        X.E (fun s y => w s y * (X.c i * X.cond i w y)) := by
      intro i hi
      have hi' : i < X.L := Finset.mem_range.mp hi
      have h1 := X.E_cond_mul hi' hw hw
      have h2 : X.E (fun _ y => X.cond i w y ^ 2) = X.E (fun s y => w s y * X.cond i w y) := by
        calc X.E (fun _ y => X.cond i w y ^ 2)
            = X.E (fun _ y => X.cond i w y * X.cond i w y) := by congr 1; ext _ y; ring
          _ = X.E (fun s y => X.cond i w y * w s y) := h1.symm
          _ = X.E (fun s y => w s y * X.cond i w y) := by congr 1; ext s y; ring
      rw [h2, ← X.E_const_mul (X.c i)]
      congr 1; ext s y; ring
    have hTsum : TameS (fun s y => ∑ i ∈ Finset.range X.L, w s y * (X.c i * X.cond i w y)) :=
      tameS_sum (Finset.range X.L) (F := fun i s y => w s y * (X.c i * X.cond i w y))
        fun i hi => tameS_mul hw (tameS_const_mul (X.c i) (X.tameS_cond (Finset.mem_range.mp hi) hw))
    calc X.E (fun s y => w s y ^ 2) +
            ∑ i ∈ Finset.range X.L, X.c i * X.E (fun _ y => X.cond i w y ^ 2)
        = X.E (fun s y => w s y * w s y) +
            ∑ i ∈ Finset.range X.L, X.E (fun s y => w s y * (X.c i * X.cond i w y)) := by
          congr 1
          · congr 1; ext s y; ring
          · exact Finset.sum_congr rfl hterm
      _ = X.E (fun s y => w s y * w s y) +
            X.E (fun s y => ∑ i ∈ Finset.range X.L, w s y * (X.c i * X.cond i w y)) := by
          rw [X.E_sum (Finset.range X.L) (F := fun i s y => w s y * (X.c i * X.cond i w y))
            fun i hi => tameS_mul hw
              (tameS_const_mul (X.c i) (X.tameS_cond (Finset.mem_range.mp hi) hw))]
      _ = X.E (fun s y => w s y * (w s y + ∑ i ∈ Finset.range X.L, X.c i * X.cond i w y)) := by
          rw [← X.E_add (tameS_mul hw hw) hTsum]
          congr 1; ext s y; rw [mul_add, Finset.mul_sum]
      _ = X.E (fun s y => w s y * xm s y) := by
          congr 1; ext s y; rw [hG s y]
      _ = X.dual x := hwxm
  set κ : ℝ := X.K / (1 + 2 * X.K)
  have hκ : 0 ≤ κ := div_nonneg X.K_nonneg (by linarith [X.K_nonneg])
  have hT : 0 ≤ A.T := X.T_nonneg_aux A
  have hκT : 0 ≤ κ * A.T := mul_nonneg hκ hT
  set D : ℝ := X.dual x
  have hD_nonneg : 0 ≤ D := X.dual_nonneg hx
  set M : ℝ := 1 + ∑ i ∈ Finset.range X.L, X.c i
  have hsum_c : 0 ≤ ∑ i ∈ Finset.range X.L, X.c i :=
    Finset.sum_nonneg fun i hi => (X.c_pos i (Finset.mem_range.mp hi)).le
  have hM : 0 ≤ M := by linarith
  set B : ℝ := X.E (fun s y => A.U s y ^ 2)
  have hB : 0 ≤ B := X.E_sq_nonneg A.U
  have hcost_le : ∀ {z : Fn ι σ}, TameS z → X.cost z ≤ M * X.E (fun s y => z s y ^ 2) := by
    intro z hz
    unfold cost
    have hsum : ∑ i ∈ Finset.range X.L, X.c i * X.E (fun _ y => X.cond i z y ^ 2) ≤
        ∑ i ∈ Finset.range X.L, X.c i * X.E (fun s y => z s y ^ 2) :=
      Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (X.E_cond_sq_le (Finset.mem_range.mp hi) hz)
          (X.c_pos i (Finset.mem_range.mp hi)).le
    rw [← Finset.sum_mul] at hsum
    dsimp only [M]
    linarith
  have hD_sq : D ^ 2 ≤ κ * A.T * D := by
    apply le_of_forall_pos_le_add
    intro δ hδ
    set C1 : ℝ := κ * A.T * D
    have hC1 : 0 ≤ C1 := mul_nonneg hκT hD_nonneg
    set t : ℝ := min 1 (δ / (6 * (C1 + 1)))
    have ht_pos : 0 < t := lt_min one_pos (div_pos hδ (by linarith))
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have ht_le2 : t ≤ δ / (6 * (C1 + 1)) := min_le_right _ _
    have ht1 : 0 < 1 + t := by linarith
    have ht_inv : 0 < 1 + t⁻¹ := add_pos one_pos (inv_pos.mpr ht_pos)
    set C2 : ℝ := (1 + t) * (1 + t⁻¹) * (κ * A.T) * M + (1 + t⁻¹) * B
    have hC2 : 0 ≤ C2 := by
      have h1 : 0 ≤ (1 + t) * (1 + t⁻¹) * (κ * A.T) * M :=
        mul_nonneg (mul_nonneg (mul_nonneg ht1.le ht_inv.le) hκT) hM
      have h2 : 0 ≤ (1 + t⁻¹) * B := mul_nonneg ht_inv.le hB
      linarith
    set ε : ℝ := δ / (2 * (C2 + 1))
    have hε : 0 < ε := div_pos hδ (by linarith)
    obtain ⟨f, hf, hfe⟩ := X.dense_images hw h0 hε
    set g : Fn ι σ := X.Dstar (X.lift f)
    have hg : TameS g := X.Dstar_tame fun α => X.lift_tame hf α
    set e : ℝ := X.E (fun s y => (w s y - g s y) ^ 2)
    have hkey : X.E (fun s y => g s y * A.U s y) ^ 2 ≤ κ * A.T * X.cost g :=
      X.key_tame A hf
    have hdiff : X.E (fun s y => w s y * A.U s y) - X.E (fun s y => g s y * A.U s y) =
        X.E (fun s y => (w s y - g s y) * A.U s y) := by
      rw [← X.E_sub (tameS_mul hw (X.U_tame A)) (tameS_mul hg (X.U_tame A))]
      congr 1; ext s y; ring
    have hdiff_sq : (X.E (fun s y => w s y * A.U s y) -
        X.E (fun s y => g s y * A.U s y)) ^ 2 ≤ e * B := by
      rw [hdiff]
      exact X.E_mul_sq_le (tameS_sub hw hg) (X.U_tame A)
    have h1 : D ^ 2 ≤ (1 + t) * X.E (fun s y => g s y * A.U s y) ^ 2 +
        (1 + t⁻¹) * (e * B) := by
      rw [← hwU]
      have hy := sq_le_young (X.E (fun s y => g s y * A.U s y))
        (X.E (fun s y => w s y * A.U s y)) t ht_pos
      have hmul := mul_le_mul_of_nonneg_left hdiff_sq ht_inv.le
      linarith
    have hcost_g : X.cost g ≤ (1 + t) * D + (1 + t⁻¹) * (M * e) := by
      rw [← hcost_w]
      have hc1 := X.cost_le_young hw hg ht_pos
      have hc2 : X.cost (fun s y => w s y - g s y) ≤ M * e := hcost_le (tameS_sub hw hg)
      have hc3 := mul_le_mul_of_nonneg_left hc2 ht_inv.le
      linarith
    have h2 : D ^ 2 ≤ (1 + t) ^ 2 * C1 + C2 * e := by
      have hstep1 : (1 + t) * X.E (fun s y => g s y * A.U s y) ^ 2 ≤
          (1 + t) * (κ * A.T * X.cost g) :=
        mul_le_mul_of_nonneg_left hkey ht1.le
      have hstep2 : (1 + t) * (κ * A.T * X.cost g) ≤
          (1 + t) * (κ * A.T * ((1 + t) * D + (1 + t⁻¹) * (M * e))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcost_g hκT) ht1.le
      have hring : (1 + t) * (κ * A.T * ((1 + t) * D + (1 + t⁻¹) * (M * e))) +
          (1 + t⁻¹) * (e * B) = (1 + t) ^ 2 * C1 + C2 * e := by
        dsimp only [C1, C2]; ring
      linarith
    have hterm1 : (1 + t) ^ 2 * C1 ≤ C1 + δ / 2 := by
      have ht_sq : t ^ 2 ≤ t := by nlinarith
      have h2t : (2 * t + t ^ 2) * C1 ≤ 3 * t * C1 :=
        mul_le_mul_of_nonneg_right (by linarith) hC1
      have hpos : 0 < 6 * (C1 + 1) := by linarith
      have ht_mul : t * (6 * (C1 + 1)) ≤ δ := (le_div_iff₀ hpos).mp ht_le2
      have h3t : 3 * t * C1 ≤ δ / 2 := by linarith
      have hexp : (1 + t) ^ 2 * C1 = C1 + (2 * t + t ^ 2) * C1 := by ring
      linarith
    have hterm2 : C2 * e ≤ δ / 2 := by
      have hpos : 0 < 2 * (C2 + 1) := by linarith
      have hε_eq : ε * (2 * (C2 + 1)) = δ := div_mul_cancel₀ δ hpos.ne'
      have hCe : C2 * e ≤ C2 * ε := mul_le_mul_of_nonneg_left hfe.le hC2
      linarith
    linarith
  rcases hD_nonneg.eq_or_lt with hD0 | hDpos
  · rw [← hD0]; exact hκT
  · exact le_of_mul_le_mul_right (by simpa only [sq] using hD_sq) hDpos

theorem T_nonneg (A : X.Direction) : 0 ≤ A.T :=
  X.T_nonneg_aux A

end SpinGlass.Chain
