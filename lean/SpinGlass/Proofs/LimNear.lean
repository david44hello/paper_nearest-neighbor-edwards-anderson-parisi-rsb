-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.SegBounds
public import SpinGlass.Proofs.LimData

/-! Positive definite covariances and positive exponents that tend to given data, and the
two sides of the supporting inequality in the limit. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open Set Filter Topology
namespace SpinGlass
variable {k L : ℕ}

theorem Times₀.toNonneg {a : ℕ → ℝ} (h : Times₀ L a) : ∀ m ≤ L, 0 ≤ a m := by
  intro m
  induction m with
  | zero => exact fun _ => h.nonneg
  | succ m ih => exact fun hm => (ih (by omega)).trans (h.inc m (by omega)).le

/-- A null sequence. -/
def eps (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

theorem eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity
theorem eps_lt (n : ℕ) : eps n < 1 := by
  unfold eps
  rw [div_lt_one (by positivity)]
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
theorem eps_tendsto : Tendsto eps atTop (𝓝 0) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 2)
  refine h.congr fun n => ?_
  simp [eps]

/-- Positive exponents near `a`. -/
def nearTimes (a : ℕ → ℝ) (n m : ℕ) : ℝ := if m = 0 ∧ a 0 = 0 then eps n * a 1 else a m

theorem nearTimes_times {a : ℕ → ℝ} (ha : Times₀ L a) (n : ℕ) : Times L (nearTimes a n) := by
  by_cases h0 : a 0 = 0
  · have hL : 0 < L := by
      rcases Nat.eq_zero_or_pos L with h | h
      · have := ha.top; rw [h, h0] at this; exact absurd this zero_ne_one
      · exact h
    have h1 : 0 < a 1 := by have := ha.inc 0 hL; rwa [h0] at this
    refine ⟨?_, ?_, ?_⟩
    · simpa [nearTimes, h0] using mul_pos (eps_pos n) h1
    · intro i hi
      cases i with
      | zero =>
        simp only [nearTimes, h0, and_self, if_true, zero_add, one_ne_zero, false_and, if_false]
        nlinarith [eps_lt n]
      | succ i => simpa [nearTimes] using ha.inc (i + 1) hi
    · simpa [nearTimes, hL.ne'] using ha.top
  · have e : nearTimes a n = a := by funext m; simp [nearTimes, h0]
    rw [e]
    exact ⟨lt_of_le_of_ne ha.nonneg (Ne.symm h0), ha.inc, ha.top⟩

theorem nearTimes_tendsto (a : ℕ → ℝ) (m : ℕ) :
    Tendsto (fun n => nearTimes a n m) atTop (𝓝 (a m)) := by
  by_cases h : m = 0 ∧ a 0 = 0
  · obtain ⟨rfl, h0⟩ := h
    simp only [nearTimes, h0, and_self, if_true]
    simpa using eps_tendsto.mul_const (a 1)
  · simp only [nearTimes, h, if_false]
    exact tendsto_const_nhds

open scoped MatrixOrder in
theorem exists_factor {Q : Mat k} (h : Q.PosSemidef) : ∃ B : Mat k, Q = B.conjTranspose * B :=
  CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg

theorem factor_lim {Q₀ Q₁ : Mat k} (h₀ : Q₀.PosSemidef) (h₁ : Q₁.PosSemidef) {t e : ℕ → ℝ}
    {t₀ e₀ : ℝ} (ht : ∀ n, 0 ≤ t n ∧ t n ≤ 1) (he : ∀ n, 0 ≤ e n) (ht₀ : 0 ≤ t₀ ∧ t₀ ≤ 1)
    (he₀ : 0 ≤ e₀) (tl : Tendsto t atTop (𝓝 t₀)) (el : Tendsto e atTop (𝓝 e₀)) :
    FactorLim (fun n => (1 - t n) • Q₀ + t n • Q₁ + e n • (1 : Mat k))
      ((1 - t₀) • Q₀ + t₀ • Q₁ + e₀ • (1 : Mat k)) := by
  obtain ⟨B₀, rfl⟩ := exists_factor h₀
  obtain ⟨B₁, rfl⟩ := exists_factor h₁
  let row : ℝ → ℝ → (Fin k ⊕ Fin k ⊕ Fin k) → Fin k → ℝ := fun t e =>
    Sum.elim (fun β i => Real.sqrt (1 - t) * B₀ β i)
      (Sum.elim (fun β i => Real.sqrt t * B₁ β i) fun β i => Real.sqrt e * if β = i then 1 else 0)
  have gram : ∀ t e : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ e → ∀ i j, ∑ β, row t e β i * row t e β j =
      ((1 - t) • (B₀.conjTranspose * B₀) + t • (B₁.conjTranspose * B₁) + e • (1 : Mat k)) i j := by
    intro t e h1 h2 h3 i j
    have s1 := Real.mul_self_sqrt (sub_nonneg.mpr h2)
    have s2 := Real.mul_self_sqrt h1
    have s3 := Real.mul_self_sqrt h3
    have c1 : ∑ β, Real.sqrt (1 - t) * B₀ β i * (Real.sqrt (1 - t) * B₀ β j) =
        (1 - t) * ∑ β, B₀ β i * B₀ β j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun β _ => by linear_combination (B₀ β i * B₀ β j) * s1
    have c2 : ∑ β, Real.sqrt t * B₁ β i * (Real.sqrt t * B₁ β j) =
        t * ∑ β, B₁ β i * B₁ β j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun β _ => by linear_combination (B₁ β i * B₁ β j) * s2
    have c3 : ∑ β : Fin k, (Real.sqrt e * if β = i then 1 else 0) *
        (Real.sqrt e * if β = j then 1 else 0) = e * (1 : Mat k) i j := by
      rw [Finset.sum_eq_single i (fun β _ hβ => by simp [hβ]) (by simp)]
      rw [Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        simp only [if_true, mul_one]
        exact s3
      · simp [hij]
    simp only [row, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, c1, c2, c3]
    simp [Matrix.mul_apply, add_assoc]
  have hrow : ∀ β i, Tendsto (fun n => row (t n) (e n) β i) atTop (𝓝 (row t₀ e₀ β i)) := by
    rintro (β | β | β) i
    · exact ((Real.continuous_sqrt.tendsto _).comp (tl.const_sub 1)).mul_const _
    · exact ((Real.continuous_sqrt.tendsto _).comp tl).mul_const _
    · exact ((Real.continuous_sqrt.tendsto _).comp el).mul_const _
  let q := Fintype.equivFin (Fin k ⊕ Fin k ⊕ Fin k)
  refine ⟨_, fun n β => row (t n) (e n) (q.symm β), fun β => row t₀ e₀ (q.symm β), ?_, ?_,
    fun β i => hrow _ i⟩
  · intro n i j
    exact (Equiv.sum_comp q.symm fun β => row (t n) (e n) β i * row (t n) (e n) β j).trans
      (gram _ _ (ht n).1 (ht n).2 (he n) i j)
  · intro i j
    exact (Equiv.sum_comp q.symm fun β => row t₀ e₀ β i * row t₀ e₀ β j).trans
      (gram _ _ ht₀.1 ht₀.2 he₀ i j)

/-- Positive definite covariances near `Q`. -/
def nearQ (Q : ℕ → Mat k) (n m : ℕ) : Mat k := Q m + eps n • (1 : Mat k)

theorem nearQ_posDef {Q : ℕ → Mat k} (h : ∀ m, (Q m).PosSemidef) (n m : ℕ) :
    (nearQ Q n m).PosDef := by
  unfold nearQ
  rw [add_comm]
  exact (Matrix.PosDef.one.smul (eps_pos n)).add_posSemidef (h m)

theorem seg_nearQ (Q₀ Q₁ : ℕ → Mat k) (n : ℕ) (t : ℝ) (m : ℕ) :
    segQ (nearQ Q₀ n) (nearQ Q₁ n) t m = (1 - t) • Q₀ m + t • Q₁ m + eps n • (1 : Mat k) := by
  simp only [segQ, nearQ]
  module

theorem dirAt_nearQ (Q₀ Q₁ : ℕ → Mat k) (n i : ℕ) :
    dirAt (nearQ Q₀ n) (nearQ Q₁ n) i = dirAt Q₀ Q₁ i := by
  simp only [dirAt, cum, nearQ, Finset.sum_add_distrib, smul_add]
  abel

theorem dotM_tendsto {A B : ℕ → Mat k} {A₀ B₀ : Mat k} (hA : Tendsto A atTop (𝓝 A₀))
    (hB : Tendsto B atTop (𝓝 B₀)) : Tendsto (fun n => dotM (A n) (B n)) atTop (𝓝 (dotM A₀ B₀)) := by
  unfold dotM
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (((continuous_apply_apply i j).tendsto _).comp hA).mul
      (((continuous_apply_apply i j).tendsto _).comp hB)

theorem timeSum_tendsto {a : ℕ → ℕ → ℝ} {a₀ : ℕ → ℝ} (ha : ∀ m, Tendsto (fun n => a n m) atTop (𝓝 (a₀ m)))
    {u : ℕ → ℕ → ℝ} {v : ℕ → ℝ} (hu : ∀ i < L, Tendsto (fun n => u n i) atTop (𝓝 (v i))) :
    Tendsto (fun n => timeSum (a n) L (u n)) atTop (𝓝 (timeSum a₀ L v)) := by
  unfold timeSum
  exact tendsto_finsetSum _ fun i hi =>
    ((ha (i + 1)).sub (ha i)).mul (hu i (Finset.mem_range.mp hi))

/-- The data at the parameters `t n → t₀` of the segment converge. -/
theorem near_data {a : ℕ → ℝ} (ha : Times₀ L a) {Q₀ Q₁ : ℕ → Mat k}
    (h₀ : ∀ m, (Q₀ m).PosSemidef) (h₁ : ∀ m, (Q₁ m).PosSemidef) {t : ℕ → ℝ} {t₀ : ℝ}
    (ht : ∀ n, 0 ≤ t n ∧ t n ≤ 1) (ht₀ : 0 ≤ t₀ ∧ t₀ ≤ 1) (tl : Tendsto t atTop (𝓝 t₀)) :
    FiniteLaw.DataLim L (nearTimes a) (fun n => segQ (nearQ Q₀ n) (nearQ Q₁ n) (t n)) a
      (segQ Q₀ Q₁ t₀) := by
  refine ⟨fun n m hm => ⟨((nearTimes_times ha n).pos_all m hm.le).le,
    (nearTimes_times ha n).le_one m hm.le⟩, fun m _ => nearTimes_tendsto a m, fun m _ => ?_⟩
  have h := factor_lim (h₀ m) (h₁ m) ht (fun n => (eps_pos n).le) ht₀ le_rfl tl eps_tendsto
  rw [zero_smul, add_zero] at h
  have e : (fun n => segQ (nearQ Q₀ n) (nearQ Q₁ n) (t n) m) =
      fun n => (1 - t n) • Q₀ m + t n • Q₁ m + eps n • (1 : Mat k) :=
    funext fun n => seg_nearQ Q₀ Q₁ n (t n) m
  rw [e]
  exact h

theorem near_cum {Q₀ Q₁ : ℕ → Mat k} {t : ℕ → ℝ} {t₀ : ℝ} (tl : Tendsto t atTop (𝓝 t₀)) (j : ℕ) :
    Tendsto (fun n => cum (segQ (nearQ Q₀ n) (nearQ Q₁ n) (t n)) j) atTop
      (𝓝 (cum (segQ Q₀ Q₁ t₀) j)) := by
  unfold cum
  refine (tendsto_finsetSum _ fun m _ => ?_).const_smul _
  simp only [seg_nearQ]
  have h := (((tl.const_sub 1).smul_const (Q₀ m)).add (tl.smul_const (Q₁ m))).add
    (eps_tendsto.smul_const (1 : Mat k))
  simpa only [segQ, zero_smul, add_zero] using h

/-- Values of `ψ` and moments at minimizers converge along the segment. -/
theorem near_psi (ν : FiniteLaw k) {a : ℕ → ℝ} (ha : Times₀ L a) {Q₀ Q₁ : ℕ → Mat k}
    (h₀ : ∀ m, (Q₀ m).PosSemidef) (h₁ : ∀ m, (Q₁ m).PosSemidef) {t : ℕ → ℝ} {t₀ : ℝ}
    (ht : ∀ n, 0 ≤ t n ∧ t n ≤ 1) (ht₀ : 0 ≤ t₀ ∧ t₀ ≤ 1) (tl : Tendsto t atTop (𝓝 t₀))
    {h : ℕ → Vec k → ℝ} {g : Vec k → ℝ}
    (hh : ∀ n, ν.IsMin (nearTimes a n) (segQ (nearQ Q₀ n) (nearQ Q₁ n) (t n)) L (h n))
    (hg : ν.IsMin a (segQ Q₀ Q₁ t₀) L g) :
    Tendsto (fun n => ν.psi (nearTimes a n) (segQ (nearQ Q₀ n) (nearQ Q₁ n) (t n)) L) atTop
      (𝓝 (ν.psi a (segQ Q₀ Q₁ t₀) L)) ∧
    ∀ j ≤ L, Tendsto (fun n =>
      ν.mom (nearTimes a n) (segQ (nearQ Q₀ n) (nearQ Q₁ n) (t n)) L (h n) j) atTop
        (𝓝 (ν.mom a (segQ Q₀ Q₁ t₀) L g j)) := by
  obtain ⟨h1, h2⟩ := ν.min_tendsto (near_data ha h₀ h₁ ht ht₀ tl) hh hg
  refine ⟨?_, h2⟩
  rw [ν.psi_eq hg]
  simp only [fun n => ν.psi_eq (hh n)]
  exact (dotM_tendsto (near_cum tl L) tendsto_const_nhds).sub h1

theorem damp_tendsto {R B : ℝ} (hB : 0 ≤ B) {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 B)) :
    Tendsto (fun n => damp R (u n)) atTop (𝓝 (damp R B)) := by
  have h : ContinuousAt (damp R) B := by
    unfold damp
    refine ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)
  exact h.tendsto.comp hu

theorem segQ_zero (Q₀ Q₁ : ℕ → Mat k) : segQ Q₀ Q₁ 0 = Q₀ := by funext m; simp [segQ]
theorem segQ_one (Q₀ Q₁ : ℕ → Mat k) : segQ Q₀ Q₁ 1 = Q₁ := by funext m; simp [segQ]

variable (ν : FiniteLaw k) {a : ℕ → ℝ} (ha : Times₀ L a) {Q₀ Q₁ : ℕ → Mat k}
  (h₀ : ∀ m, (Q₀ m).PosSemidef) (h₁ : ∀ m, (Q₁ m).PosSemidef)

include ha h₀ h₁ in
theorem index_bounds {Z : Mat k} (hZ : Z.PosSemidef) (hZZ : Z * Z = ν.cov) {B : ℝ}
    (hB₀ : ∑ l ∈ Finset.range L, (Q₀ l).trace ≤ B) (hB₁ : ∑ l ∈ Finset.range L, (Q₁ l).trace ≤ B)
    {h : Vec k → ℝ} (hh : ν.IsMin a Q₀ L h) :
    damp ν.radius B * (timeSum a L fun i =>
        dotM (Z * dirAt Q₀ Q₁ i * Z) (Z * dirAt Q₀ Q₁ i * Z)) ≤
      ν.psi a Q₁ L - ν.psi a Q₀ L -
        (timeSum a L fun i => dotM (ν.mom a Q₀ L h (i + 1)) (dirAt Q₀ Q₁ i)) ∧
    ν.psi a Q₁ L - ν.psi a Q₀ L -
        (timeSum a L fun i => dotM (ν.mom a Q₀ L h (i + 1)) (dirAt Q₀ Q₁ i)) ≤
      ν.radius ^ 4 * (timeSum a L fun i => dotM (dirAt Q₀ Q₁ i) (dirAt Q₀ Q₁ i)) := by
  have hB : 0 ≤ B := (Finset.sum_nonneg fun l _ => (h₀ l).trace_nonneg).trans hB₀
  let t : ℕ → ℝ := eps
  let u : ℕ → ℝ := fun n => 1 - eps n
  have ht : ∀ n, 0 ≤ t n ∧ t n ≤ 1 := fun n => ⟨(eps_pos n).le, (eps_lt n).le⟩
  have hu : ∀ n, 0 ≤ u n ∧ u n ≤ 1 := fun n =>
    ⟨by have := eps_lt n; simp only [u]; linarith, by have := eps_pos n; simp only [u]; linarith⟩
  have tl : Tendsto t atTop (𝓝 0) := eps_tendsto
  have ul : Tendsto u atTop (𝓝 1) := by simpa using eps_tendsto.const_sub (1 : ℝ)
  have ex : ∀ (n : ℕ) (Q : ℕ → Mat k), ∃ g, ν.IsMin (nearTimes a n) Q L g := fun n Q =>
    ν.exists_isMin (fun m hm => ((nearTimes_times ha n).pos_all m hm.le).le) Q
  choose hs hhs using fun n => ex n (segQ (nearQ Q₀ n) (nearQ Q₁ n) (t n))
  choose gs hgs using fun n => ex n (segQ (nearQ Q₀ n) (nearQ Q₁ n) (u n))
  obtain ⟨g, hg⟩ := ν.exists_isMin (L := L) (a := a) (fun m hm => ha.toNonneg m hm.le) Q₁
  obtain ⟨p1, m1⟩ := near_psi ν ha h₀ h₁ ht ⟨le_rfl, zero_le_one⟩ tl hhs
    (by rw [segQ_zero]; exact hh)
  obtain ⟨p2, -⟩ := near_psi ν ha h₀ h₁ hu ⟨zero_le_one, le_rfl⟩ ul hgs
    (by rw [segQ_one]; exact hg)
  rw [segQ_zero] at p1 m1
  rw [segQ_one] at p2
  let Bn : ℕ → ℝ := fun n => B + eps n * (L * k)
  have Bl : Tendsto Bn atTop (𝓝 B) := by
    simpa using (eps_tendsto.mul_const ((L : ℝ) * k)).const_add B
  have trn : ∀ (n : ℕ) (Q : ℕ → Mat k), ∑ l ∈ Finset.range L, (Q l).trace ≤ B →
      ∑ l ∈ Finset.range L, (nearQ Q n l).trace ≤ Bn n := by
    intro n Q hQ
    simp only [nearQ, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, smul_eq_mul, Bn]
    nlinarith
  have hut : Tendsto (fun n => u n - t n) atTop (𝓝 1) := by simpa using ul.sub tl
  have main := fun n => segment_bounds ν (nearTimes_times ha n) (nearQ_posDef h₀ n)
    (nearQ_posDef h₁ n) hZ hZZ (trn n Q₀ hB₀) (trn n Q₁ hB₁)
    (t := t n) (u := u n) ⟨eps_pos n, eps_lt n⟩
    ⟨by have := eps_lt n; simp only [u]; linarith, by have := eps_pos n; simp only [u]; linarith⟩
    (hhs n)
  simp only [dirAt_nearQ] at main
  have sl : Tendsto (fun n => timeSum (nearTimes a n) L fun i => dotM
      (ν.mom (nearTimes a n) (segQ (nearQ Q₀ n) (nearQ Q₁ n) (t n)) L (hs n) (i + 1))
        (dirAt Q₀ Q₁ i)) atTop
      (𝓝 (timeSum a L fun i => dotM (ν.mom a Q₀ L h (i + 1)) (dirAt Q₀ Q₁ i))) :=
    timeSum_tendsto (nearTimes_tendsto a) fun i hi =>
      dotM_tendsto (m1 (i + 1) (by omega)) tendsto_const_nhds
  have cs : ∀ v : ℕ → ℝ, Tendsto (fun n => timeSum (nearTimes a n) L v) atTop
      (𝓝 (timeSum a L v)) := fun v =>
    timeSum_tendsto (nearTimes_tendsto a) fun _ _ => tendsto_const_nhds
  have middle := (p2.sub p1).sub (hut.mul sl)
  rw [one_mul] at middle
  constructor
  · have left := ((damp_tendsto (R := ν.radius) hB Bl).mul (cs fun i =>
      dotM (Z * dirAt Q₀ Q₁ i * Z) (Z * dirAt Q₀ Q₁ i * Z))).mul (hut.pow 2)
    rw [one_pow, mul_one] at left
    exact le_of_tendsto_of_tendsto' left middle fun n => (main n).1
  · have right := ((cs fun i => dotM (dirAt Q₀ Q₁ i) (dirAt Q₀ Q₁ i)).const_mul
      (ν.radius ^ 4)).mul (hut.pow 2)
    rw [one_pow, mul_one] at right
    exact le_of_tendsto_of_tendsto' middle right fun n => (main n).2

end SpinGlass
