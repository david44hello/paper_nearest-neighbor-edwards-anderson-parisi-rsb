-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimNear
public import SpinGlass.Proofs.SegSlope
public import SpinGlass.Proofs.LimOrder
public import SpinGlass.Proofs.CovSpan

/-! The slope is Lipschitz: first for positive definite increments, where there is room in
all directions, then in the limit. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open Set Filter Topology
namespace SpinGlass
variable {k L : ℕ}

/-- The quadratic form of a matrix. -/
def qform (A : Mat k) (x : Fin k → ℝ) : ℝ := x ⬝ᵥ A.mulVec x

theorem qform_eq (A : Mat k) (x : Fin k → ℝ) : qform A x = ∑ i, ∑ j, x i * x j * A i j := by
  simp only [qform, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem qform_add (A B : Mat k) (x : Fin k → ℝ) : qform (A + B) x = qform A x + qform B x := by
  simp only [qform_eq, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
theorem qform_sub (A B : Mat k) (x : Fin k → ℝ) : qform (A - B) x = qform A x - qform B x := by
  simp only [qform_eq, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
theorem qform_smul (c : ℝ) (A : Mat k) (x : Fin k → ℝ) : qform (c • A) x = c * qform A x := by
  simp only [qform_eq, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem abs_qform_le (A : Mat k) {c : ℝ} (hc : 0 ≤ c) (h : dotM A A ≤ c ^ 2) (x : Fin k → ℝ) :
    |qform A x| ≤ c * ∑ i, x i ^ 2 := by
  have hn : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : qform A x ^ 2 ≤ (∑ i, x i ^ 2) ^ 2 * dotM A A := by
    rw [qform_eq, ← Finset.sum_product' (s := Finset.univ) (t := Finset.univ)
      (f := fun i j => x i * x j * A i j)]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ (fun p : Fin k × Fin k => x p.1 * x p.2)
      fun p => A p.1 p.2).trans (le_of_eq ?_)
    rw [Finset.sum_product' (f := fun i j => (x i * x j) ^ 2),
      Finset.sum_product' (f := fun i j => A i j ^ 2)]
    congr 1
    · rw [sq (∑ i, x i ^ 2), Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg hc hn)
  calc _ ≤ (∑ i, x i ^ 2) ^ 2 * dotM A A := h1
    _ ≤ (∑ i, x i ^ 2) ^ 2 * c ^ 2 := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by ring

theorem posDef_of_qform {A : Mat k} (hA : A.IsHermitian) {c : ℝ} (hc : 0 < c)
    (h : ∀ x, c * ∑ i, x i ^ 2 ≤ qform A x) : A.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hA fun x hx => ?_
  rw [star_trivial]
  refine lt_of_lt_of_le (mul_pos hc ?_) (h x)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i,
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (by simpa using hi)))⟩

theorem exists_coercive {Q : Mat k} (hQ : Q.PosDef) :
    ∃ c > 0, ∀ x, c * ∑ i, x i ^ 2 ≤ qform Q x := by
  obtain ⟨B, hB⟩ := exists_factor hQ.posSemidef
  have hu : IsUnit B := by
    have h1 := hQ.isUnit
    rw [hB, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul] at h1
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_right h1)
  have hq : ∀ x, qform Q x = ∑ i, B.mulVec x i ^ 2 := by
    intro x
    rw [qform, hB, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose]
    simp [dotProduct, sq]
  set N := ∑ i, ∑ j, B⁻¹ i j ^ 2 with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨(1 + N)⁻¹, by positivity, fun x => ?_⟩
  have hx : B⁻¹.mulVec (B.mulVec x) = x := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
      Matrix.one_mulVec]
  have h1 : ∑ i, x i ^ 2 ≤ N * ∑ i, B.mulVec x i ^ 2 := by
    rw [hN, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => B⁻¹ i j) (B.mulVec x)
    calc x i ^ 2 = (∑ j, B⁻¹ i j * B.mulVec x j) ^ 2 := by
          conv_lhs => rw [← hx]
          rfl
      _ ≤ _ := this
  have h2 : 0 ≤ ∑ i, B.mulVec x i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [hq, inv_mul_le_iff₀ (by positivity)]
  nlinarith

/-- A common positive lower bound for finitely many conditions. -/
theorem exists_common {P : ℕ → ℝ → Prop} (h : ∀ l, ∃ c > 0, P l c)
    (mono : ∀ l c c', 0 < c' → c' ≤ c → P l c → P l c') (n : ℕ) : ∃ c > 0, ∀ l < n, P l c := by
  induction n with
  | zero => exact ⟨1, one_pos, fun l hl => absurd hl (Nat.not_lt_zero l)⟩
  | succ n ih =>
    obtain ⟨c, hc, h1⟩ := ih
    obtain ⟨d, hd, h2⟩ := h n
    refine ⟨min c d, lt_min hc hd, fun l hl => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hl with h3 | rfl
    · exact mono l c _ (lt_min hc hd) (min_le_left _ _) (h1 l h3)
    · exact mono l d _ (lt_min hc hd) (min_le_right _ _) h2

/-- The covariances of the increments of a path with the values `v 0, v 1, ...`. -/
def steps (v : ℕ → Mat k) : ℕ → Mat k
  | 0 => (2 : ℝ) • v 0
  | l + 1 => (2 : ℝ) • (v (l + 1) - v l)

theorem cum_steps (v : ℕ → Mat k) (j : ℕ) : cum (steps v) (j + 1) = v j := by
  induction j with
  | zero => simp only [cum, Finset.sum_range_succ, Finset.sum_range_zero, steps]; module
  | succ j ih =>
    have : cum (steps v) (j + 1 + 1) = cum (steps v) (j + 1) + (1 / 2 : ℝ) • steps v (j + 1) := by
      simp only [cum, Finset.sum_range_succ _ (j + 1), smul_add]
    rw [this, ih, steps]
    module

theorem steps_cum (Q : ℕ → Mat k) : steps (fun i => cum Q (i + 1)) = Q := by
  funext l
  cases l with
  | zero => simp only [cum, Finset.sum_range_succ, Finset.sum_range_zero, steps]; module
  | succ l => simp only [steps, cum, Finset.sum_range_succ _ (l + 1)]; module

theorem steps_line (v w : ℕ → Mat k) (t : ℝ) (l : ℕ) :
    steps (v + t • (w - v)) l = (1 - t) • steps v l + t • steps w l := by
  cases l <;> simp only [steps, Pi.add_apply, Pi.smul_apply, Pi.sub_apply] <;> module

/-- The part of the change of an increment that belongs to the previous value. -/
def prev (v : ℕ → Mat k) : ℕ → Mat k
  | 0 => 0
  | l + 1 => v l

theorem steps_sub (v w : ℕ → Mat k) (l : ℕ) :
    steps (v - w) l = steps v l - ((2 : ℝ) • w l - (2 : ℝ) • prev w l) := by
  cases l <;> simp only [steps, prev, Pi.sub_apply] <;> module

theorem dotM_add_right_h4 (A B C : Mat k) : dotM A (B + C) = dotM A B + dotM A C := by
  simp [dotM, mul_add, Finset.sum_add_distrib]
theorem dotM_smul_right_h4 (c : ℝ) (A C : Mat k) : dotM A (c • C) = c * dotM A C := by
  simp [dotM, Finset.mul_sum, mul_left_comm]

/-- The weighted pairing of the values. -/
def tform (a : ℕ → ℝ) (L : ℕ) : (ℕ → Mat k) →ₗ[ℝ] (ℕ → Mat k) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v w => timeSum a L fun i => dotM (v i) (w i))
    (fun v v' w => by
      simp only [timeSum, Pi.add_apply, dotM_add_left_h4, mul_add, Finset.sum_add_distrib])
    (fun c v w => by
      simp only [timeSum, Pi.smul_apply, dotM_smul_left_h4, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun v w w' => by
      simp only [timeSum, Pi.add_apply, dotM_add_right_h4, mul_add, Finset.sum_add_distrib])
    (fun c v w => by
      simp only [timeSum, Pi.smul_apply, dotM_smul_right_h4, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)

theorem tform_apply (a : ℕ → ℝ) (v w : ℕ → Mat k) :
    tform a L v w = timeSum a L fun i => dotM (v i) (w i) := rfl

theorem dotM_self_nonneg_h4 (A : Mat k) : 0 ≤ dotM A A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem timeSum_congr {a : ℕ → ℝ} {u v : ℕ → ℝ} (h : ∀ i < L, u i = v i) :
    timeSum a L u = timeSum a L v :=
  Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

theorem mom_unique (ν : FiniteLaw k) {a : ℕ → ℝ} (ha : Times₀ L a) {Q : ℕ → Mat k}
    {h h' : Vec k → ℝ} (hh : ν.IsMin a Q L h) (hh' : ν.IsMin a Q L h') {j : ℕ} (hj : j ≤ L) :
    ν.mom a Q L h' j = ν.mom a Q L h j := by
  have hn : ∀ m < L, 0 ≤ a m := fun m hm => ha.toNonneg m hm.le
  obtain ⟨c, hc⟩ := ν.isMin_unique hn Q hh hh'
  exact (ν.shift_const hn Q hc).2 j hj

theorem index_slope_posDef (ν : FiniteLaw k) {a : ℕ → ℝ} (ha : Times₀ L a) {Q₀ Q₁ : ℕ → Mat k}
    (h₀ : ∀ m, (Q₀ m).PosDef) (h₁ : ∀ m, (Q₁ m).PosDef) {h h' : Vec k → ℝ}
    (hh : ν.IsMin a Q₀ L h) (hh' : ν.IsMin a Q₁ L h') :
    (timeSum a L fun i =>
      dotM (ν.mom a Q₁ L h' (i + 1) - ν.mom a Q₀ L h (i + 1))
        (ν.mom a Q₁ L h' (i + 1) - ν.mom a Q₀ L h (i + 1))) ≤
      (2 * ν.radius ^ 4) ^ 2 * timeSum a L fun i => dotM (dirAt Q₀ Q₁ i) (dirAt Q₀ Q₁ i) := by
  have hn : ∀ m < L, 0 ≤ a m := fun m hm => ha.toNonneg m hm.le
  have hdel : ∀ i ∈ Finset.range L, 0 ≤ a (i + 1) - a i := fun i hi =>
    sub_nonneg.mpr (ha.inc i (Finset.mem_range.mp hi)).le
  choose sel hsel using fun Q : ℕ → Mat k => ν.exists_isMin (L := L) (a := a) hn Q
  let p : (ℕ → Mat k) → ℕ → Mat k := fun v i =>
    if i < L then ν.mom a (steps v) L (sel (steps v)) (i + 1) else 0
  let U : Set (ℕ → Mat k) := {v | ∀ l, (steps v l).PosDef}
  let x : ℕ → Mat k := fun i => cum Q₀ (i + 1)
  let y : ℕ → Mat k := fun i => cum Q₁ (i + 1)
  have sx : steps x = Q₀ := steps_cum Q₀
  have sy : steps y = Q₁ := steps_cum Q₁
  have hx : x ∈ U := fun l => by rw [sx]; exact h₀ l
  have hy : y ∈ U := fun l => by rw [sy]; exact h₁ l
  have pherm : ∀ v ∈ U, ∀ i, (p v i).IsHermitian := by
    intro v hv i
    by_cases hi : i < L
    · simp only [p, hi, ite_true]
      exact ((index_order ν ha (fun m => (hv m).posSemidef) (hsel (steps v))).1 (i + 1) hi).1.1
    · simp only [p, hi, ite_false]
      exact Matrix.isHermitian_zero
  obtain ⟨Z, hZ, hZZ⟩ := exists_cov_root ν
  have rem : ∀ v ∈ U, ∀ w ∈ U,
      0 ≤ ν.psi a (steps w) L - ν.psi a (steps v) L - tform a L (p v) (w - v) ∧
      ν.psi a (steps w) L - ν.psi a (steps v) L - tform a L (p v) (w - v) ≤
        ν.radius ^ 4 * tform a L (w - v) (w - v) := by
    intro v hv w hw
    have hb := index_bounds ν ha (fun m => (hv m).posSemidef) (fun m => (hw m).posSemidef) hZ hZZ
      (le_max_left _ _)
      (le_max_right (∑ i ∈ Finset.range L, (steps v i).trace) _) (hsel (steps v))
    have d : ∀ i, dirAt (steps v) (steps w) i = (w - v) i := fun i => by
      rw [dirAt, cum_steps, cum_steps, Pi.sub_apply]
    have e1 : tform a L (p v) (w - v) = timeSum a L fun i =>
        dotM (ν.mom a (steps v) L (sel (steps v)) (i + 1)) (dirAt (steps v) (steps w) i) := by
      rw [tform_apply]
      exact timeSum_congr fun i hi => by rw [d]; simp only [p, hi, ite_true]
    have e2 : tform a L (w - v) (w - v) = timeSum a L fun i =>
        dotM (dirAt (steps v) (steps w) i) (dirAt (steps v) (steps w) i) := by
      rw [tform_apply]
      exact timeSum_congr fun i _ => by rw [d]
    rw [← e1, ← e2] at hb
    refine ⟨le_trans (mul_nonneg ?_ ?_) hb.1, hb.2⟩
    · have : 0 ≤ max (∑ i ∈ Finset.range L, (steps v i).trace)
          (∑ i ∈ Finset.range L, (steps w i).trace) :=
        le_max_of_le_left (Finset.sum_nonneg fun i _ => (hv i).posSemidef.trace_nonneg)
      unfold damp; positivity
    · exact Finset.sum_nonneg fun i hi => mul_nonneg (hdel i hi) (dotM_self_nonneg_h4 _)
  have coer : ∀ Q : ℕ → Mat k, (∀ l, (Q l).PosDef) →
      ∃ c > 0, ∀ l < L + 1, ∀ z, c * ∑ i, z i ^ 2 ≤ qform (Q l) z := fun Q hQ =>
    exists_common (P := fun l c => ∀ z, c * ∑ i, z i ^ 2 ≤ qform (Q l) z)
      (fun l => exists_coercive (hQ l))
      (fun l c c' _ hcc h z => (mul_le_mul_of_nonneg_right hcc
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (h z)) (L + 1)
  obtain ⟨c₀, hc₀, k₀⟩ := coer Q₀ h₀
  obtain ⟨c₁, hc₁, k₁⟩ := coer Q₁ h₁
  obtain ⟨d, hd, kd⟩ := exists_common (P := fun l c => l < L → c ≤ a (l + 1) - a l)
    (fun l => by
      by_cases hl : l < L
      · exact ⟨_, sub_pos.mpr (ha.inc l hl), fun _ => le_rfl⟩
      · exact ⟨1, one_pos, fun h => absurd h hl⟩)
    (fun l c c' _ hcc h hl => hcc.trans (h hl)) L
  set lam := min c₀ c₁ with hlam
  have hl0 : 0 < lam := lt_min hc₀ hc₁
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ l < L + 1, ∀ z, lam * ∑ i, z i ^ 2 ≤
      qform (steps (x + t • (y - x)) l) z := by
    intro t ht l hl z
    have hs : 0 ≤ ∑ i, z i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [steps_line, qform_add, qform_smul, qform_smul, sx, sy]
    have i₀ := (mul_le_mul_of_nonneg_right (min_le_left c₀ c₁) hs).trans (k₀ l hl z)
    have i₁ := (mul_le_mul_of_nonneg_right (min_le_right c₀ c₁) hs).trans (k₁ l hl z)
    have j₀ := mul_le_mul_of_nonneg_left i₀ (sub_nonneg.mpr ht.2)
    have j₁ := mul_le_mul_of_nonneg_left i₁ ht.1
    rw [← hlam] at j₀ j₁
    linarith
  have hsegU : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ U := by
    intro t ht l
    rw [steps_line, sx, sy]
    rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0]; simpa using h₀ l
    · rw [add_comm]
      exact ((h₁ l).smul h0).add_posSemidef ((h₀ l).posSemidef.smul (sub_nonneg.mpr ht.2))
  have key := slope_lipschitz (tform a L) (U := U) (ψ := fun v => ν.psi a (steps v) L) (p := p)
    (C := ν.radius ^ 4) (x := x) (y := y) (r := Real.sqrt d * (lam / 8))
    (fun v w => by
      rw [tform_apply, tform_apply]; exact timeSum_congr fun i _ => dotM_comm_h4 _ _)
    (fun v => Finset.sum_nonneg fun i hi => mul_nonneg (hdel i hi) (dotM_self_nonneg_h4 _))
    (by positivity) rem hsegU (by positivity) (by
      intro t ht v hv w hw c hc l
      set u := p w - p v with hu
      have uh : ∀ i, (u i).IsHermitian := fun i => (pherm w hw i).sub (pherm v hv i)
      have u0 : ∀ i, ¬ i < L → u i = 0 := fun i hi => by simp [hu, p, hi]
      have ub : ∀ i z, |qform ((c • u) i) z| ≤ lam / 8 * ∑ j, z j ^ 2 := by
        intro i
        refine abs_qform_le _ (by positivity) ?_
        by_cases hi : i < L
        · have h1 : (a (i + 1) - a i) * dotM ((c • u) i) ((c • u) i) ≤
              tform a L (c • u) (c • u) := by
            rw [tform_apply]
            exact Finset.single_le_sum (f := fun i => (a (i + 1) - a i) *
              dotM ((c • u) i) ((c • u) i))
              (fun i hi => mul_nonneg (hdel i hi) (dotM_self_nonneg_h4 _)) (Finset.mem_range.mpr hi)
          have h2 := h1.trans hc
          rw [mul_pow, Real.sq_sqrt hd.le] at h2
          have h3 := mul_le_mul_of_nonneg_right (kd i hi hi) (dotM_self_nonneg_h4 ((c • u) i))
          exact le_of_mul_le_mul_left (h3.trans h2) hd
        · rw [Pi.smul_apply, u0 i hi, smul_zero]
          simp only [dotM, Matrix.zero_apply, mul_zero, Finset.sum_const_zero]
          positivity
      have cu : ∀ i, ((c • u) i).IsHermitian := fun i => by
        change ((c • u) i).conjTranspose = _
        rw [Pi.smul_apply, Matrix.conjTranspose_smul, (uh i).eq, star_trivial]
      rw [steps_sub]
      by_cases hl : l < L + 1
      · have prevb : ∀ z, |qform (prev (c • u) l) z| ≤ lam / 8 * ∑ j, z j ^ 2 := by
          intro z
          cases l with
          | zero =>
            have hs : 0 ≤ ∑ i, z i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
            simp only [prev, qform_eq, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, abs_zero]
            positivity
          | succ l => exact ub l z
        have prevh : (prev (c • u) l).IsHermitian := by
          cases l with
          | zero => exact Matrix.isHermitian_zero
          | succ l => exact cu l
        refine posDef_of_qform (c := lam / 2) ?_ (by positivity) fun z => ?_
        · refine (hsegU t ht l).1.sub (Matrix.IsHermitian.sub ?_ ?_)
          · change ((2 : ℝ) • (c • u) l).conjTranspose = _
            rw [Matrix.conjTranspose_smul, (cu l).eq, star_trivial]
          · change ((2 : ℝ) • prev (c • u) l).conjTranspose = _
            rw [Matrix.conjTranspose_smul, prevh.eq, star_trivial]
        · rw [qform_sub, qform_sub, qform_smul, qform_smul]
          have b1 := hseg t ht l hl z
          have b2 := (abs_le.mp (ub l z)).2
          have b3 := (abs_le.mp (prevb z)).1
          linarith
      · have e1 : (c • u) l = 0 := by rw [Pi.smul_apply, u0 l (by omega), smul_zero]
        have e2 : prev (c • u) l = 0 := by
          cases l with
          | zero => rfl
          | succ l =>
            change (c • u) l = 0
            rw [Pi.smul_apply, u0 l (by omega), smul_zero]
        rw [e1, e2, smul_zero, sub_zero, sub_zero]
        exact hsegU t ht l)
  have eleft : tform a L (p y - p x) (p y - p x) = timeSum a L fun i =>
      dotM (ν.mom a Q₁ L h' (i + 1) - ν.mom a Q₀ L h (i + 1))
        (ν.mom a Q₁ L h' (i + 1) - ν.mom a Q₀ L h (i + 1)) := by
    rw [tform_apply]
    refine timeSum_congr fun i hi => ?_
    have m0 : p x i = ν.mom a Q₀ L h (i + 1) := by
      simp only [p, hi, ite_true, sx]
      exact mom_unique ν ha hh (hsel Q₀) hi
    have m1 : p y i = ν.mom a Q₁ L h' (i + 1) := by
      simp only [p, hi, ite_true, sy]
      exact mom_unique ν ha hh' (hsel Q₁) hi
    rw [Pi.sub_apply, m0, m1]
  rw [eleft] at key
  exact key

theorem index_slope (ν : FiniteLaw k) {a : ℕ → ℝ} (ha : Times₀ L a) {Q₀ Q₁ : ℕ → Mat k}
    (h₀ : ∀ m, (Q₀ m).PosSemidef) (h₁ : ∀ m, (Q₁ m).PosSemidef) {h h' : Vec k → ℝ}
    (hh : ν.IsMin a Q₀ L h) (hh' : ν.IsMin a Q₁ L h') :
    (timeSum a L fun i =>
      dotM (ν.mom a Q₁ L h' (i + 1) - ν.mom a Q₀ L h (i + 1))
        (ν.mom a Q₁ L h' (i + 1) - ν.mom a Q₀ L h (i + 1))) ≤
      (2 * ν.radius ^ 4) ^ 2 * timeSum a L fun i => dotM (dirAt Q₀ Q₁ i) (dirAt Q₀ Q₁ i) := by
  have hn : ∀ m ≤ L, 0 ≤ a m := ha.toNonneg
  have h1 : ∀ m ≤ L, a m ≤ 1 := by
    have key : ∀ n m, m + n = L → a m ≤ 1 := by
      intro n
      induction n with
      | zero => intro m hm; rw [show m = L by omega, ha.top]
      | succ n ih => exact fun m hm => (ha.inc m (by omega)).le.trans (ih (m + 1) (by omega))
    exact fun m hm => key (L - m) m (by omega)
  have data : ∀ Q : ℕ → Mat k, (∀ m, (Q m).PosSemidef) →
      FiniteLaw.DataLim L (fun _ => a) (fun n => nearQ Q n) a Q := by
    intro Q hQ
    refine ⟨fun _ m hm => ⟨hn m hm.le, h1 m hm.le⟩, fun _ _ => tendsto_const_nhds, fun m _ => ?_⟩
    have hf := factor_lim (hQ m) (hQ m) (t := fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩)
      (fun n => (eps_pos n).le) ⟨le_rfl, zero_le_one⟩ le_rfl tendsto_const_nhds eps_tendsto
    simp only [sub_zero, one_smul, zero_smul, add_zero] at hf
    exact hf
  choose g₀ hg₀ using fun n => ν.exists_isMin (L := L) (a := a) (fun m hm => hn m hm.le) (nearQ Q₀ n)
  choose g₁ hg₁ using fun n => ν.exists_isMin (L := L) (a := a) (fun m hm => hn m hm.le) (nearQ Q₁ n)
  have m₀ := (ν.min_tendsto (data Q₀ h₀) hg₀ hh).2
  have m₁ := (ν.min_tendsto (data Q₁ h₁) hg₁ hh').2
  have main := fun n => index_slope_posDef ν ha (nearQ_posDef h₀ n) (nearQ_posDef h₁ n) (hg₀ n) (hg₁ n)
  simp only [dirAt_nearQ] at main
  refine le_of_tendsto' (timeSum_tendsto (a := fun _ => a) (fun _ => tendsto_const_nhds)
    fun i hi => ?_) main
  have hd := (m₁ (i + 1) hi).sub (m₀ (i + 1) hi)
  exact dotM_tendsto hd hd

end SpinGlass
