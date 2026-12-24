-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.RecChain
public import SpinGlass.Proofs.RecJoint
public import SpinGlass.Proofs.RecGauss

/-! The recursion of a field `h` with positive definite covariances as a tower. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass
variable {k : ℕ}

open scoped MatrixOrder in
/-- The positive root of a covariance. -/
def root (Q : Mat k) : Mat k := CFC.sqrt Q

open scoped MatrixOrder in
private lemma root_mul_transpose_aux {Q : Mat k} (hQ : Q.PosSemidef) :
    root Q * (root Q).transpose = Q := by
  have hsymm : (CFC.sqrt Q).transpose = CFC.sqrt Q := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian
  rw [root, hsymm]
  exact CFC.sqrt_mul_sqrt_self Q hQ.nonneg

theorem root_mul_transpose {Q : Mat k} (hQ : Q.PosSemidef) :
    root Q * (root Q).transpose = Q :=
  root_mul_transpose_aux hQ

private lemma integral_gauss_root {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Mat k} (hQ : Q.PosSemidef) {f : Vec k → E} (hf : Continuous f) :
    ∫ z, f z ∂gauss Q = ∫ y, f (WithLp.toLp 2 ((root Q).mulVec y)) ∂stdG (Fin k) := by
  conv_lhs => rw [← root_mul_transpose hQ]
  exact integral_gauss_factor (root Q) hf

private lemma continuous_ofLp : Continuous (fun v : Vec k => v.ofLp) :=
  continuous_pi fun i => (EuclideanSpace.proj i : Vec k →L[ℝ] ℝ).continuous

private lemma toLp_sum (s : Finset (Fin k)) (f : Fin k → Fin k → ℝ) :
    WithLp.toLp 2 (∑ q ∈ s, f q) = ∑ q ∈ s, WithLp.toLp 2 (f q) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma vec_eq_sum_single (w : Vec k) :
    w = ∑ q : Fin k, w.ofLp q • WithLp.toLp 2 (Pi.single q (1 : ℝ)) := by
  have h1 : w.ofLp = ∑ q : Fin k, w.ofLp q • Pi.single q (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  calc w = WithLp.toLp 2 w.ofLp := rfl
    _ = WithLp.toLp 2 (∑ q : Fin k, w.ofLp q • Pi.single q (1 : ℝ)) :=
        congrArg (WithLp.toLp 2) h1
    _ = ∑ q : Fin k, w.ofLp q • WithLp.toLp 2 (Pi.single q (1 : ℝ)) := by
        rw [toLp_sum]
        simp only [WithLp.toLp_smul]

private lemma mild_shift_mulVec {F : (Fin k → ℝ) → ℝ} (hF : Mild ∅ F)
    (B : Mat k) (x : Fin k → ℝ) :
    Mild ∅ (fun y => F (x + B.mulVec y)) := by
  have hl : ∀ i : Fin k, Mild (∅ : Finset (Fin k)) (fun y => (x + B.mulVec y) i) := fun i => by
    have heq : (fun y : Fin k → ℝ => (x + B.mulVec y) i) =
        fun y => x i + ∑ j, B i j * y j := by
      ext y; simp [Matrix.mulVec, dotProduct]
    rw [heq]
    exact (mild_const (x i)).add
      (Mild.sum Finset.univ fun j _ => (mild_coord j).const_mul (B i j))
  exact hF.comp hl

private lemma tame_shift_mulVec {φ : (Fin k → ℝ) → ℝ} (hφ : Tame φ)
    (B : Mat k) (x : Fin k → ℝ) :
    Tame (fun y => φ (x + B.mulVec y)) := by
  change Tame (fun y => φ (affine B.transpose x y))
  exact hφ.comp_affine B.transpose x

private lemma integral_exp_pos_stdG {g : (Fin k → ℝ) → ℝ}
    (hg : Integrable (fun y => Real.exp (g y)) (stdG (Fin k))) :
    0 < ∫ y, Real.exp (g y) ∂stdG (Fin k) := by
  rw [integral_pos_iff_support_of_nonneg (fun y => (Real.exp_pos _).le) hg]
  have hsupp : Function.support (fun y => Real.exp (g y)) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun y => (Real.exp_pos _).ne'
  rw [hsupp, measure_univ]
  simp

private lemma stage_succ (a : ℕ → ℝ) (Q : ℕ → Mat k) (f : Vec k → ℝ) {L m : ℕ} (hm : m < L) :
    stage a Q f L m = logStep (a m) (Q m) (stage a Q f L (m + 1)) := by
  unfold stage
  have hsub : L - m = (L - (m + 1)) + 1 := by omega
  rw [hsub]
  rfl

private lemma logStep_exp_eq {a : ℝ} (ha : 0 < a) {Q : Mat k} (hQ : Q.PosSemidef)
    {f : Vec k → ℝ} (hf : Mild ∅ (fun x : Fin k → ℝ => f (WithLp.toLp 2 x))) (x : Fin k → ℝ) :
    Real.exp (a * logStep a Q f (WithLp.toLp 2 x)) =
      ∫ y, Real.exp (a * f (WithLp.toLp 2 (x + (root Q).mulVec y))) ∂stdG (Fin k) := by
  have hcont_f : Continuous f := hf.1.continuous.comp continuous_ofLp
  have hcont : Continuous (fun z : Vec k => Real.exp (a * f (WithLp.toLp 2 x + z))) :=
    Real.continuous_exp.comp
      (continuous_const.mul (hcont_f.comp (continuous_const.add continuous_id)))
  have hI : ∫ z, Real.exp (a * f (WithLp.toLp 2 x + z)) ∂gauss Q =
      ∫ y, Real.exp (a * f (WithLp.toLp 2 (x + (root Q).mulVec y))) ∂stdG (Fin k) := by
    rw [integral_gauss_root hQ hcont]
    simp only [← WithLp.toLp_add]
  have hint : Integrable (fun y => Real.exp (a * f (WithLp.toLp 2 (x + (root Q).mulVec y))))
      (stdG (Fin k)) :=
    Tame.integrable (((mild_shift_mulVec hf (root Q) x).const_mul a).exp_tame)
  have hpos : 0 < ∫ y, Real.exp (a * f (WithLp.toLp 2 (x + (root Q).mulVec y))) ∂stdG (Fin k) :=
    integral_exp_pos_stdG hint
  rw [logStep, if_neg ha.ne', ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul, hI, Real.exp_log hpos]

private lemma climb_bound_aux (ν : FiniteLaw k) {L : ℕ} {a : ℕ → ℝ} (ha : Times L a)
    {Q : ℕ → Mat k} (hQ : ∀ m, (Q m).PosSemidef) (h : Vec k → ℝ) :
    ∀ n m, m + n = L →
      HessBound ν.radius (fun x => stage a Q (ν.terminal h) L m (WithLp.toLp 2 x))
  | 0, m, hm => by
      have : stage a Q (ν.terminal h) L m = ν.terminal h := by
        simp [stage, show L - m = 0 by omega, climb]
      rw [this]
      exact terminal_bound ν h
  | n + 1, m, hm => by
      have hnext := climb_bound_aux ν ha hQ h n (m + 1) (by omega)
      have hstep : ∀ x, Real.exp (a m * stage a Q (ν.terminal h) L m (WithLp.toLp 2 x)) =
          ∫ y, Real.exp (a m * stage a Q (ν.terminal h) L (m + 1)
            (WithLp.toLp 2 (x + (root (Q m)).mulVec y))) ∂stdG (Fin k) := fun x => by
        rw [stage_succ a Q (ν.terminal h) (show m < L by omega)]
        exact logStep_exp_eq (ha.pos_all m (by omega)) (hQ m) hnext.mild x
      exact (step_bound (ha.pos_all m (by omega)) (ha.le_one m (by omega)) (root (Q m))
        hnext hstep).1

theorem climb_step (ν : FiniteLaw k) {L : ℕ} {a : ℕ → ℝ} (ha : Times L a) {Q : ℕ → Mat k}
    (hQ : ∀ m, (Q m).PosSemidef) (h : Vec k → ℝ) {m : ℕ} (hm : m < L) (x : Fin k → ℝ) :
    Real.exp (a m * stage a Q (ν.terminal h) L m (WithLp.toLp 2 x)) =
      ∫ y, Real.exp (a m * stage a Q (ν.terminal h) L (m + 1)
        (WithLp.toLp 2 (x + (root (Q m)).mulVec y))) ∂stdG (Fin k) := by
  have hnext := climb_bound_aux ν ha hQ h (L - (m + 1)) (m + 1) (by omega)
  rw [stage_succ a Q (ν.terminal h) hm]
  exact logStep_exp_eq (ha.pos_all m (by omega)) (hQ m) hnext.mild x

theorem climb_bound (ν : FiniteLaw k) {L : ℕ} {a : ℕ → ℝ} (ha : Times L a) {Q : ℕ → Mat k}
    (hQ : ∀ m, (Q m).PosSemidef) (h : Vec k → ℝ) {m : ℕ} (hm : m ≤ L) :
    HessBound ν.radius (fun x => stage a Q (ν.terminal h) L m (WithLp.toLp 2 x)) := by
  have key : ∀ n m, m + n = L →
      HessBound ν.radius (fun x => stage a Q (ν.terminal h) L m (WithLp.toLp 2 x)) := by
    intro n
    induction n with
    | zero =>
      intro m hm
      have : stage a Q (ν.terminal h) L m = ν.terminal h := by
        simp [stage, show L - m = 0 by omega, climb]
      rw [this]
      exact terminal_bound ν h
    | succ n ih =>
      intro m hm
      exact (step_bound (ha.pos_all m (by omega)) (ha.le_one m (by omega)) (root (Q m))
        (ih (m + 1) (by omega)) fun x => climb_step ν ha hQ h (show m < L by omega) x).1
  exact key (L - m) m (by omega)

/-- The tower of a recursion. -/
def siteTower (ν : FiniteLaw k) {L : ℕ} {a : ℕ → ℝ} (ha : Times L a) {Q : ℕ → Mat k}
    (hQ : ∀ m, (Q m).PosSemidef) (h : Vec k → ℝ) : Tower ν L where
  a := a
  times := ha
  h := h
  B := fun m => root (Q m)
  F := fun m x => stage a Q (ν.terminal h) L m (WithLp.toLp 2 x)
  bound := fun _ hm => climb_bound ν ha hQ h hm
  last := fun x => by simp [stage, climb]
  step := fun _ hm x => climb_step ν ha hQ h hm x

private lemma integral_gauss_exp_stage (ν : FiniteLaw k) {L : ℕ} {a : ℕ → ℝ} (ha : Times L a)
    {Q : ℕ → Mat k} (hQ : ∀ m, (Q m).PosSemidef) (h : Vec k → ℝ)
    {m : ℕ} (hm : m < L) (x : Fin k → ℝ) :
    ∫ z, Real.exp (a m * stage a Q (ν.terminal h) L (m + 1) (WithLp.toLp 2 x + z)) ∂gauss (Q m) =
      Real.exp (a m * (siteTower ν ha hQ h).F m x) := by
  have hcont_f : Continuous (stage a Q (ν.terminal h) L (m + 1)) :=
    ((siteTower ν ha hQ h).bound (m + 1) (by omega)).mild.1.continuous.comp continuous_ofLp
  have hcont : Continuous (fun z : Vec k =>
      Real.exp (a m * stage a Q (ν.terminal h) L (m + 1) (WithLp.toLp 2 x + z))) :=
    Real.continuous_exp.comp
      (continuous_const.mul (hcont_f.comp (continuous_const.add continuous_id)))
  rw [integral_gauss_root (hQ m) hcont]
  simp only [← WithLp.toLp_add]
  exact ((siteTower ν ha hQ h).step m hm x).symm

private lemma pull_tame {ν : FiniteLaw k} {L : ℕ} (W : Tower ν L) :
    ∀ n m, m + n ≤ L → ∀ {φ : (Fin k → ℝ) → ℝ}, Tame φ → Tame (W.pull φ n m)
  | 0, _, _, _, hφ => hφ
  | n + 1, m, hmn, _, hφ => W.tilt_tame (by omega) (pull_tame W n (m + 1) (by omega) hφ)

private lemma pull_eq_tower_pull (ν : FiniteLaw k) {L : ℕ} {a : ℕ → ℝ} (ha : Times L a)
    {Q : ℕ → Mat k} (hQ : ∀ m, (Q m).PosSemidef) (h : Vec k → ℝ) :
    ∀ n m, m + n ≤ L → ∀ {φ : (Fin k → ℝ) → ℝ}, Tame φ → ∀ x : Fin k → ℝ,
      pull a Q (stage a Q (ν.terminal h) L) (fun v => φ v.ofLp) n m (WithLp.toLp 2 x) =
        (siteTower ν ha hQ h).pull φ n m x
  | 0, _, _, _, _, _ => rfl
  | n + 1, m, hmn, φ, hφ, x => by
    let W := siteTower ν ha hQ h
    have hm : m < L := by omega
    have hcont_f : Continuous (stage a Q (ν.terminal h) L (m + 1)) :=
      (W.bound (m + 1) (by omega)).mild.1.continuous.comp continuous_ofLp
    have hψ : Tame (W.pull φ n (m + 1)) := pull_tame W n (m + 1) (by omega) hφ
    have hgeq : pull a Q (stage a Q (ν.terminal h) L) (fun v => φ v.ofLp) n (m + 1) =
        fun v => W.pull φ n (m + 1) v.ofLp := by
      funext v
      exact pull_eq_tower_pull ν ha hQ h n (m + 1) (by omega) hφ v.ofLp
    have hcont_g :
        Continuous (pull a Q (stage a Q (ν.terminal h) L) (fun v => φ v.ofLp) n (m + 1)) := by
      rw [hgeq]
      exact (hψ 0).1.comp continuous_ofLp
    have hcont_num : Continuous (fun z : Vec k =>
        Real.exp (a m * stage a Q (ν.terminal h) L (m + 1) (WithLp.toLp 2 x + z)) •
          pull a Q (stage a Q (ν.terminal h) L) (fun v => φ v.ofLp) n (m + 1)
            (WithLp.toLp 2 x + z)) :=
      (Real.continuous_exp.comp
        (continuous_const.mul (hcont_f.comp (continuous_const.add continuous_id)))).smul
        (hcont_g.comp (continuous_const.add continuous_id))
    have hnum : ∫ z,
        Real.exp (a m * stage a Q (ν.terminal h) L (m + 1) (WithLp.toLp 2 x + z)) •
          pull a Q (stage a Q (ν.terminal h) L) (fun v => φ v.ofLp) n (m + 1)
            (WithLp.toLp 2 x + z) ∂gauss (Q m) =
        ∫ y, Real.exp (a m * W.F (m + 1) (x + (root (Q m)).mulVec y)) *
          W.pull φ n (m + 1) (x + (root (Q m)).mulVec y) ∂stdG (Fin k) := by
      rw [integral_gauss_root (hQ m) hcont_num]
      simp only [smul_eq_mul, ← WithLp.toLp_add, hgeq]
      rfl
    change tiltStep (a m) (Q m) (stage a Q (ν.terminal h) L (m + 1))
        (pull a Q (stage a Q (ν.terminal h) L) (fun v => φ v.ofLp) n (m + 1))
        (WithLp.toLp 2 x) =
      W.tilt m (W.pull φ n (m + 1)) x
    rw [tiltStep, smul_eq_mul, integral_gauss_exp_stage ν ha hQ h hm x, ← Real.exp_neg, hnum]
    rfl

section
variable (ν : FiniteLaw k) {L : ℕ} {a : ℕ → ℝ} (ha : Times L a) {Q : ℕ → Mat k}
  (hQ : ∀ m, (Q m).PosSemidef) (h : Vec k → ℝ)

theorem siteTower_total : (siteTower ν ha hQ h).total = ∑ l ∈ Finset.range L, (Q l).trace := by
  dsimp [Tower.total, siteTower]
  refine Finset.sum_congr rfl fun l _ => ?_
  calc ∑ i, ∑ j, root (Q l) i j ^ 2
      = ∑ i, (root (Q l) * (root (Q l)).transpose) i i := by
          simp [Matrix.mul_apply, sq]
    _ = (root (Q l) * (root (Q l)).transpose).trace := rfl
    _ = (Q l).trace := congrArg Matrix.trace (root_mul_transpose (hQ l))

/-- The conditional mean of the spin is the gradient. -/
theorem mean_eq_grad {j : ℕ} (hj : j ≤ L) (x : Fin k → ℝ) (p : Fin k) :
    ν.mean a Q L h j (WithLp.toLp 2 x) p = pd p ((siteTower ν ha hQ h).F j) x := by
  let W := siteTower ν ha hQ h
  have key : ∀ n j, j + n = L → ∀ x p,
      ν.mean a Q L h j (WithLp.toLp 2 x) p = pd p (W.F j) x := by
    intro n
    induction n with
    | zero =>
      intro j hj x p
      have hsub : L - j = 0 := by omega
      have hmean : ν.mean a Q L h j = ν.spinMean h := by
        simp [FiniteLaw.mean, hsub, pull]
      have hF : W.F j = fun u => ν.terminal h (WithLp.toLp 2 u) := by
        funext u
        simp [W, siteTower, stage, hsub, climb]
      rw [hmean, hF]
      exact (terminal_grad ν h p x).symm
    | succ n ih =>
      intro j hj x p
      have hjm : j < L := by omega
      have hmean : ν.mean a Q L h j =
          tiltStep (a j) (Q j) (stage a Q (ν.terminal h) L (j + 1))
            (ν.mean a Q L h (j + 1)) := by
        unfold FiniteLaw.mean
        have hsub : L - j = (L - (j + 1)) + 1 := by omega
        rw [hsub]
        rfl
      have hF1 : HessBound ν.radius (W.F (j + 1)) := W.bound (j + 1) (by omega)
      have hcont_f : Continuous (stage a Q (ν.terminal h) L (j + 1)) :=
        hF1.mild.1.continuous.comp continuous_ofLp
      have hcont_g : Continuous (ν.mean a Q L h (j + 1)) := by
        have hsum : ν.mean a Q L h (j + 1) = fun v =>
            ∑ q : Fin k, pd q (W.F (j + 1)) v.ofLp • WithLp.toLp 2 (Pi.single q (1 : ℝ)) := by
          funext v
          rw [vec_eq_sum_single (ν.mean a Q L h (j + 1) v)]
          refine Finset.sum_congr rfl fun q _ => ?_
          congr 1
          exact ih (j + 1) (by omega) v.ofLp q
        rw [hsum]
        exact continuous_finset_sum _ fun q _ =>
          ((hF1.mild.2 q 0).1.comp continuous_ofLp).smul continuous_const
      have hcont_H : Continuous (fun z : Vec k =>
          Real.exp (a j * stage a Q (ν.terminal h) L (j + 1) (WithLp.toLp 2 x + z)) •
            ν.mean a Q L h (j + 1) (WithLp.toLp 2 x + z)) :=
        (Real.continuous_exp.comp
          (continuous_const.mul (hcont_f.comp (continuous_const.add continuous_id)))).smul
          (hcont_g.comp (continuous_const.add continuous_id))
      have hint_K : Integrable (fun y : Fin k → ℝ =>
          Real.exp (a j * W.F (j + 1) (x + (root (Q j)).mulVec y)) •
            ν.mean a Q L h (j + 1) (WithLp.toLp 2 (x + (root (Q j)).mulVec y)))
          (stdG (Fin k)) := by
        have hK : (fun y : Fin k → ℝ =>
            Real.exp (a j * W.F (j + 1) (x + (root (Q j)).mulVec y)) •
              ν.mean a Q L h (j + 1) (WithLp.toLp 2 (x + (root (Q j)).mulVec y))) =
            fun y => ∑ q : Fin k,
              (Real.exp (a j * W.F (j + 1) (x + (root (Q j)).mulVec y)) *
                pd q (W.F (j + 1)) (x + (root (Q j)).mulVec y)) •
                WithLp.toLp 2 (Pi.single q (1 : ℝ)) := by
          funext y
          rw [vec_eq_sum_single (Real.exp (a j * W.F (j + 1) (x + (root (Q j)).mulVec y)) •
            ν.mean a Q L h (j + 1) (WithLp.toLp 2 (x + (root (Q j)).mulVec y)))]
          refine Finset.sum_congr rfl fun q _ => ?_
          congr 1
          show (EuclideanSpace.proj q : Vec k →L[ℝ] ℝ)
            (Real.exp (a j * W.F (j + 1) (x + (root (Q j)).mulVec y)) •
              ν.mean a Q L h (j + 1) (WithLp.toLp 2 (x + (root (Q j)).mulVec y))) = _
          rw [map_smul, smul_eq_mul]
          congr 1
          simpa using ih (j + 1) (by omega) (x + (root (Q j)).mulVec y) q
        rw [hK]
        refine integrable_finset_sum Finset.univ fun q _ => ?_
        have ht1 : Tame (fun y => Real.exp (a j * W.F (j + 1) (x + (root (Q j)).mulVec y))) :=
          ((mild_shift_mulVec hF1.mild (root (Q j)) x).const_mul (a j)).exp_tame
        have ht2 : Tame (fun y => pd q (W.F (j + 1)) (x + (root (Q j)).mulVec y)) :=
          tame_shift_mulVec ((hF1.mild.2 q).mono (Finset.empty_subset _)) (root (Q j)) x
        exact (Tame.integrable (ht1.mul ht2)).smul_const _
      have hnum : (EuclideanSpace.proj p : Vec k →L[ℝ] ℝ)
          (∫ z, Real.exp (a j * stage a Q (ν.terminal h) L (j + 1) (WithLp.toLp 2 x + z)) •
            ν.mean a Q L h (j + 1) (WithLp.toLp 2 x + z) ∂gauss (Q j)) =
          ∫ y, Real.exp (a j * W.F (j + 1) (x + (root (Q j)).mulVec y)) *
            pd p (W.F (j + 1)) (x + (root (Q j)).mulVec y) ∂stdG (Fin k) := by
        rw [integral_gauss_root (hQ j) hcont_H]
        simp only [← WithLp.toLp_add]
        change (EuclideanSpace.proj p : Vec k →L[ℝ] ℝ)
            (∫ y, Real.exp (a j * W.F (j + 1) (x + (root (Q j)).mulVec y)) •
              ν.mean a Q L h (j + 1) (WithLp.toLp 2 (x + (root (Q j)).mulVec y)) ∂stdG (Fin k)) = _
        rw [← ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj p : Vec k →L[ℝ] ℝ) hint_K]
        congr 1
        funext y
        rw [map_smul, smul_eq_mul]
        congr 1
        simpa using ih (j + 1) (by omega) (x + (root (Q j)).mulVec y) p
      rw [hmean]
      change (EuclideanSpace.proj p : Vec k →L[ℝ] ℝ)
        (tiltStep (a j) (Q j) (stage a Q (ν.terminal h) L (j + 1))
          (ν.mean a Q L h (j + 1)) (WithLp.toLp 2 x)) = pd p (W.F j) x
      rw [tiltStep, map_smul, smul_eq_mul, integral_gauss_exp_stage ν ha hQ h hjm x,
        ← Real.exp_neg, hnum]
      exact ((step_bound (ha.pos_all j (by omega)) (ha.le_one j (by omega)) (root (Q j))
        hF1 (W.step j hjm)).2.1 p x).symm
  exact key (L - j) j (by omega) x p

theorem mom_eq_pull {j : ℕ} (hj : j ≤ L) (p q : Fin k) :
    ν.mom a Q L h j p q = (siteTower ν ha hQ h).pull
      (fun x => pd p ((siteTower ν ha hQ h).F j) x * pd q ((siteTower ν ha hQ h).F j) x) j 0 0 := by
  let W := siteTower ν ha hQ h
  let φ : (Fin k → ℝ) → ℝ := fun x => pd p (W.F j) x * pd q (W.F j) x
  have hφ : Tame φ :=
    (((W.bound j hj).mild.2 p).mono (Finset.empty_subset _)).mul
      (((W.bound j hj).mild.2 q).mono (Finset.empty_subset _))
  have hfn : (fun v : Vec k => ν.mean a Q L h j v p * ν.mean a Q L h j v q) =
      fun v => φ v.ofLp := by
    funext v
    exact congrArg₂ (· * ·) (mean_eq_grad ν ha hQ h hj v.ofLp p)
      (mean_eq_grad ν ha hQ h hj v.ofLp q)
  change pull a Q (stage a Q (ν.terminal h) L)
      (fun v => ν.mean a Q L h j v p * ν.mean a Q L h j v q) j 0 (WithLp.toLp 2 0) =
    W.pull φ j 0 0
  rw [hfn]
  exact pull_eq_tower_pull ν ha hQ h j 0 (by omega) hφ 0

end
end SpinGlass
