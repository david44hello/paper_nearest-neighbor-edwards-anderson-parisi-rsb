-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.AffObj
public import SpinGlass.Proofs.AffRows

/-! From synchronization at few rows to the mean of the quadratic form of the overlap. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass.Aff

/-- The finite form of the estimate: `U` minus its conditional mean `G`. -/
private lemma drift_core {P : Type} [Fintype P] {n : ℕ} (hn : 0 < n) (S : Fin n → Fin n → ℝ)
    {w : P → ℝ} (hw : ∀ p, 0 ≤ w p) (hw1 : ∑ p, w p = 1) {U G : P → Fin n → Fin 2 → Fin 2 → ℝ}
    (hU : ∀ p x a b, |U p x a b| ≤ 1) (hG : ∀ p x a b, |G p x a b| ≤ 1)
    (orth : ∀ x y a b, ∑ p, w p * ((U p x a b - G p x a b) * G p y a b) = 0)
    {T : Finset (Fin n)} {ω : Fin n → ℝ} (h0 : ∀ x, 0 ≤ ω x) (hT : ∀ x, x ∉ T → ω x = 0)
    (h1 : ∑ x, ω x = 1) {ρ K : ℝ}
    (hω : ∀ u : Fin n → ℝ, (∀ x, |u x| ≤ 1) →
      (∑ x, act S u x ^ 2) / n ≤ ∑ x, ω x * act S u x ^ 2 + ρ)
    (hrow : ∀ x ∈ T, ∑ p, w p * ∑ a, ∑ b, (∑ y, S x y * (U p y a b - G p y a b)) ^ 2 ≤ K) :
    (∑ x, ∑ y, S x y * ∑ p, w p * ∑ a, ∑ b, G p x a b * G p y a b) / n -
        Real.sqrt (4 * (K + 16 * ρ)) ≤
      (∑ x, ∑ y, S x y * ∑ p, w p * ∑ a, ∑ b, U p x a b * U p y a b) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let V : P → Fin n → Fin 2 → Fin 2 → ℝ := fun p x a b => U p x a b - G p x a b
  let E : P → Fin n → Fin 2 → Fin 2 → ℝ := fun p x a b => ∑ y, S x y * V p y a b
  have split : ∀ x y, ∑ p, w p * ∑ a, ∑ b, U p x a b * U p y a b =
      ∑ p, w p * ∑ a, ∑ b, V p x a b * V p y a b +
        ∑ p, w p * ∑ a, ∑ b, G p x a b * G p y a b := by
    intro x y
    have h : ∑ p, w p * ∑ a, ∑ b, U p x a b * U p y a b -
        (∑ p, w p * ∑ a, ∑ b, V p x a b * V p y a b +
          ∑ p, w p * ∑ a, ∑ b, G p x a b * G p y a b) =
        ∑ a, ∑ b, (∑ p, w p * ((U p x a b - G p x a b) * G p y a b) +
          ∑ p, w p * ((U p y a b - G p y a b) * G p x a b)) := by
      simp only [Fin.sum_univ_two, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ => by simp only [V]; ring
    simp only [orth, add_zero, Finset.sum_const_zero] at h
    linarith
  -- the mean of the form of `V`
  let D : ℝ := (∑ x, ∑ y, S x y * ∑ p, w p * ∑ a, ∑ b, V p x a b * V p y a b) / n
  have hD : (∑ x, ∑ y, S x y * ∑ p, w p * ∑ a, ∑ b, U p x a b * U p y a b) / n =
      D + (∑ x, ∑ y, S x y * ∑ p, w p * ∑ a, ∑ b, G p x a b * G p y a b) / n := by
    simp only [D, ← add_div, ← Finset.sum_add_distrib, ← mul_add, split]
  have hDE : D = ∑ q : P × Fin n × Fin 2 × Fin 2,
      w q.1 / n * (V q.1 q.2.1 q.2.2.1 q.2.2.2 * E q.1 q.2.1 q.2.2.1 q.2.2.2) := by
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simp only [D, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Finset.mul_sum, Finset.sum_div, E]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y _ => by ring
  have hCS : D ^ 2 ≤ (∑ q : P × Fin n × Fin 2 × Fin 2,
      w q.1 / n * V q.1 q.2.1 q.2.2.1 q.2.2.2 ^ 2) *
      ∑ q : P × Fin n × Fin 2 × Fin 2, w q.1 / n * E q.1 q.2.1 q.2.2.1 q.2.2.2 ^ 2 := by
    rw [hDE]
    exact Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul _
      (fun q _ => mul_nonneg (div_nonneg (hw _) hn'.le) (sq_nonneg _))
      (fun q _ => mul_nonneg (div_nonneg (hw _) hn'.le) (sq_nonneg _)) (fun q _ => by ring)
  have hA : ∑ q : P × Fin n × Fin 2 × Fin 2, w q.1 / n * V q.1 q.2.1 q.2.2.1 q.2.2.2 ^ 2 ≤ 4 := by
    have e : ∑ q : P × Fin n × Fin 2 × Fin 2, w q.1 / n * V q.1 q.2.1 q.2.2.1 q.2.2.2 ^ 2 =
        ∑ x : Fin n, (∑ p, w p * ∑ a, ∑ b, V p x a b * V p x a b) / n := by
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => by ring
    have hx : ∀ x : Fin n, (∑ p, w p * ∑ a, ∑ b, V p x a b * V p x a b) / n ≤ 4 / n := by
      intro x
      refine div_le_div_of_nonneg_right ?_ hn'.le
      have h2 : 0 ≤ ∑ p, w p * ∑ a, ∑ b, G p x a b * G p x a b :=
        Finset.sum_nonneg fun p _ => mul_nonneg (hw p) (Finset.sum_nonneg fun a _ =>
          Finset.sum_nonneg fun b _ => mul_self_nonneg _)
      have h3 : ∑ p, w p * ∑ a, ∑ b, U p x a b * U p x a b ≤ ∑ p, w p * 4 := by
        refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hw p)
        have h4 : ∀ a b, U p x a b * U p x a b ≤ 1 := fun a b => by
          have := abs_le.mp (hU p x a b)
          nlinarith [this.1, this.2]
        simp only [Fin.sum_univ_two]
        linarith [h4 0 0, h4 0 1, h4 1 0, h4 1 1]
      rw [← Finset.sum_mul, hw1, one_mul] at h3
      linarith [split x x]
    rw [e]
    refine (Finset.sum_le_sum fun x _ => hx x).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hB : ∑ q : P × Fin n × Fin 2 × Fin 2, w q.1 / n * E q.1 q.2.1 q.2.2.1 q.2.2.2 ^ 2 ≤
      K + 16 * ρ := by
    have e : ∑ q : P × Fin n × Fin 2 × Fin 2, w q.1 / n * E q.1 q.2.1 q.2.2.1 q.2.2.2 ^ 2 =
        ∑ p, w p * ∑ a, ∑ b, (∑ x, E p x a b ^ 2) / n := by
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => by ring
    have h2 : ∀ p a b, (∑ x, E p x a b ^ 2) / n ≤ ∑ x, ω x * E p x a b ^ 2 + 4 * ρ := by
      intro p a b
      have h3 := hω (fun x => V p x a b / 2) fun x => by
        have h4 := abs_le.mp (hU p x a b)
        have h5 := abs_le.mp (hG p x a b)
        rw [abs_le]
        constructor <;> simp only [V] <;> linarith [h4.1, h4.2, h5.1, h5.2]
      have h4 : ∀ x, act S (fun x => V p x a b / 2) x ^ 2 = E p x a b ^ 2 / 4 := fun x => by
        have : act S (fun x => V p x a b / 2) x = E p x a b / 2 := by
          simp only [act, E, Finset.sum_div]
          exact Finset.sum_congr rfl fun y _ => by ring
        rw [this]; ring
      simp only [h4] at h3
      have h5 : (∑ x, E p x a b ^ 2 / 4) / (n : ℝ) = (∑ x, E p x a b ^ 2) / n / 4 := by
        rw [← Finset.sum_div]; ring
      have h6 : ∑ x, ω x * (E p x a b ^ 2 / 4) = (∑ x, ω x * E p x a b ^ 2) / 4 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun y _ => by ring
      rw [h5, h6] at h3
      linarith
    rw [e]
    calc _ ≤ ∑ p, w p * ∑ a, ∑ b, (∑ x, ω x * E p x a b ^ 2 + 4 * ρ) :=
          Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
            Finset.sum_le_sum fun b _ => h2 p a b) (hw p)
      _ = ∑ p, (∑ x, ω x * (w p * ∑ a, ∑ b, E p x a b ^ 2) + w p * (16 * ρ)) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          have h3 : ∑ x, ω x * (w p * ∑ a, ∑ b, E p x a b ^ 2) =
              w p * ∑ a, ∑ b, ∑ x, ω x * E p x a b ^ 2 := by
            simp only [Fin.sum_univ_two, ← Finset.sum_add_distrib]
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ => by ring
          rw [h3]
          simp only [Fin.sum_univ_two]
          ring
      _ = ∑ x, ω x * ∑ p, w p * ∑ a, ∑ b, E p x a b ^ 2 + 16 * ρ := by
          rw [Finset.sum_add_distrib, Finset.sum_comm, ← Finset.sum_mul, hw1, one_mul]
          simp only [Finset.mul_sum]
      _ ≤ ∑ x, ω x * K + 16 * ρ := by
          refine add_le_add_left (Finset.sum_le_sum fun x _ => ?_) _
          by_cases hx : x ∈ T
          · exact mul_le_mul_of_nonneg_left (hrow x hx) (h0 x)
          · rw [hT x hx, zero_mul, zero_mul]
      _ = K + 16 * ρ := by rw [← Finset.sum_mul, h1, one_mul]
  have hB0 : 0 ≤ ∑ q : P × Fin n × Fin 2 × Fin 2, w q.1 / n * E q.1 q.2.1 q.2.2.1 q.2.2.2 ^ 2 :=
    Finset.sum_nonneg fun q _ => mul_nonneg (div_nonneg (hw _) hn'.le) (sq_nonneg _)
  have h2 : D ^ 2 ≤ 4 * (K + 16 * ρ) := hCS.trans (mul_le_mul hA hB hB0 (by norm_num))
  have h3 := (abs_le.mp (Real.abs_le_sqrt h2)).1
  rw [hD]
  linarith

section Triples
variable (c : FiniteLevels) {k : ℕ}

/-- The depth of the meet and the states of the first two replicas. -/
private def trip (s : ℕ → Joint c k) : Fin (c.r + 1) × Fin k × Fin k :=
  (c.meet (s 0).1 (s 1).1, (s 0).2, (s 1).2)

private lemma trip_meas : Measurable (trip c (k := k)) := by
  have h : Measurable fun z : Joint c k × Joint c k =>
      ((c.meet z.1.1 z.2.1, z.1.2, z.2.2) : Fin (c.r + 1) × Fin k × Fin k) :=
    measurable_of_countable _
  have h2 : Measurable fun s : ℕ → Joint c k => (s 0, s 1) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  exact h.comp h2

variable [NeZero k] (Q : ℕ → Mat k)

private def wt (p : Fin (c.r + 1) × Fin k × Fin k) : ℝ :=
  (replicaLaw c Q).real (trip c ⁻¹' {p})

private lemma mean_trip (F : Fin (c.r + 1) × Fin k × Fin k → ℝ) :
    ∫ s, F (trip c s) ∂replicaLaw c Q = ∑ p, wt c Q p * F p := by
  have := replicaLaw_prob c Q
  have := (Measure.isProbabilityMeasure_map_iff (trip_meas c).aemeasurable).mpr this
  rw [← integral_map (φ := trip c) (f := F) (trip_meas c).aemeasurable
    (measurable_of_countable F).aestronglyMeasurable, integral_fintype Integrable.of_finite]
  exact Finset.sum_congr rfl fun p _ => by
    rw [map_measureReal_apply (trip_meas c) (measurableSet_singleton p), smul_eq_mul, wt]

private lemma lev_pos {j : ℕ} (hj : j ≤ c.r) : 0 < mass c j := by
  unfold mass times
  rcases Nat.eq_zero_or_pos j with h | h
  · subst h
    have h1 : c.m 0 < c.m ⟨0 + 1, by omega⟩ := c.mono (by simp [Fin.lt_def])
    rw [c.first] at h1
    simpa using h1
  · have h1 : j + 1 < c.r + 2 := by omega
    have h2 : j - 1 + 1 < c.r + 2 := by omega
    rw [dite_eq_left h1, dite_eq_left h2, ite_eq_right h.ne']
    exact sub_pos.mpr (c.mono (by simp only [Fin.lt_def]; omega))

private lemma wt_eq (j : Fin (c.r + 1)) (i i' : Fin k) :
    wt c Q (j, i, i') = mass c j * pairMass c Q j i i' := by
  have h := (lev_pos c (Nat.lt_succ_iff.mp j.2)).ne'
  simp only [pairMass, Matrix.of_apply]
  rw [mul_div_cancel₀ _ h, wt]
  congr 1
  ext s
  simp only [Set.mem_preimage, Set.mem_singleton_iff, trip, Prod.mk.injEq, Fin.ext_iff,
    Set.mem_ofPred_eq]

private lemma wt_level (C : CascadeRecursion) (hc : 1 ≤ c.r) (j : Fin (c.r + 1)) :
    ∑ i, ∑ i', wt c Q (j, i, i') = mass c j := by
  have h := mean_trip c Q fun p => if p.1 = j then 1 else 0
  have h1 : ∫ s, (if (trip c s).1 = j then (1 : ℝ) else 0) ∂replicaLaw c Q = mass c j := by
    rw [← meet_prob c C hc Q (Nat.lt_succ_iff.mp j.2)]
    have hA : MeasurableSet {s : ℕ → Joint c k | (c.meet (s 0).1 (s 1).1 : ℕ) = j} :=
      (measurable_of_countable (fun p : Fin (c.r + 1) × Fin k × Fin k => (p.1 : ℕ))).comp
        (trip_meas c) (measurableSet_singleton (j : ℕ))
    rw [← integral_indicator_one hA]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    by_cases h2 : (c.meet (s 0).1 (s 1).1 : ℕ) = j <;>
      simp [Set.indicator, trip, Fin.ext_iff, h2]
  rw [h1] at h
  rw [h, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · simp only [Fintype.sum_prod_type, if_true, mul_one]
  · intro b _ hb
    simp [hb]
  · simp

end Triples

theorem drift_bound (C : CascadeRecursion) (N : Network) (c : FiniteLevels) (hc : 1 ≤ c.r) {k : ℕ}
    [NeZero k] (β : ℝ) {v : Fin k → Site N → Vec 2} (hv : ∀ i x, v i x ∈ spinPairs)
    {Q : ℕ → Mat k} (hQ : ∀ m, (Q m).PosSemidef) {T : Finset (Site N)} {ω : Site N → ℝ}
    (h0 : ∀ x, 0 ≤ ω x) (hT : ∀ x, x ∉ T → ω x = 0) (h1 : ∑ x, ω x = 1) {ρ K : ℝ}
    (hω : ∀ u : Site N → ℝ, (∀ x, |u x| ≤ 1) →
      (∑ x, act N.S u x ^ 2) / N.n ≤ ∑ x, ω x * act N.S u x ^ 2 + ρ)
    (hrow : ∀ x ∈ T, ∫ s, (
      let E := rowOver N c v x (s 0) (s 1) - actS N (slopeAt N c v Q) x (c.meet (s 0).1 (s 1).1)
      dotM E E) ∂replicaLaw c Q ≤ K) :
    β ^ 2 / 4 * stepForm N c (slopeAt N c v Q) (slopeAt N c v Q) -
        β ^ 2 / 4 * Real.sqrt (4 * (K + 16 * ρ)) ≤
      ∫ s, meetForm N c β v (s 0) (s 1) ∂replicaLaw c Q := by
  have := replicaLaw_prob c Q
  have hn : 0 < N.n := N.positive
  -- the overlap and its conditional mean as functions of the depth and the two states
  let U : Fin (c.r + 1) × Fin k × Fin k → Site N → Fin 2 → Fin 2 → ℝ := fun p x a b =>
    if (p.1 : ℕ) = 0 then 0 else ovl N v p.2.1 p.2.2 x a b
  let G : Fin (c.r + 1) × Fin k × Fin k → Site N → Fin 2 → Fin 2 → ℝ := fun p x a b =>
    slopeAt N c v Q x p.1 a b
  have hw : ∀ p, 0 ≤ wt c Q p := fun p => measureReal_nonneg
  have hw1 : ∑ p, wt c Q p = 1 := by
    have h := mean_trip c Q fun _ => 1
    simpa using h.symm
  have hone : ∀ i i' x a b, |ovl N v i i' x a b| ≤ 1 := fun i i' x a b => by
    simp only [ovl, outer, Matrix.of_apply]
    rcases hv i x a with h | h <;> rcases hv i' x b with h' | h' <;> rw [h, h'] <;> norm_num
  have hU : ∀ p x a b, |U p x a b| ≤ 1 := fun p x a b => by
    simp only [U]
    split_ifs
    · simp
    · exact hone _ _ _ _ _
  have hent : ∀ (x : Site N) (j : Fin (c.r + 1)) a b, (j : ℕ) ≠ 0 →
      slopeAt N c v Q x j a b = ∑ i, ∑ i', pairMass c Q j i i' * ovl N v i i' x a b := by
    intro x j a b hj
    rw [slopeAt, ite_eq_right hj, min_eq_left (Nat.lt_succ_iff.mp j.2)]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hsum : ∀ (x : Site N) (j : Fin (c.r + 1)) a b, (j : ℕ) ≠ 0 →
      ∑ i, ∑ i', wt c Q (j, i, i') * ovl N v i i' x a b = mass c j * slopeAt N c v Q x j a b := by
    intro x j a b hj
    rw [hent x j a b hj]
    simp only [Finset.mul_sum, wt_eq, mul_assoc]
  have hG : ∀ p x a b, |G p x a b| ≤ 1 := fun p x a b => by
    simp only [G]
    by_cases hj : (p.1 : ℕ) = 0
    · simp [slopeAt, hj]
    · have hm := lev_pos c (Nat.lt_succ_iff.mp p.1.2)
      have h2 : |∑ i, ∑ i', wt c Q (p.1, i, i') * ovl N v i i' x a b| ≤ mass c p.1 := by
        rw [← wt_level c Q C hc p.1]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i' _ => ?_)
        rw [abs_mul, abs_of_nonneg (hw _)]
        exact mul_le_of_le_one_right (hw _) (hone _ _ _ _ _)
      rw [hsum x p.1 a b hj, abs_mul, abs_of_pos hm] at h2
      exact le_of_mul_le_mul_left (by linarith) hm
  have orth : ∀ x y a b, ∑ p, wt c Q p * ((U p x a b - G p x a b) * G p y a b) = 0 := by
    intro x y a b
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [U, G]
    by_cases hj : (j : ℕ) = 0
    · simp [slopeAt, hj]
    · simp only [if_neg hj]
      have h2 : ∑ i, ∑ i', wt c Q (j, i, i') * ((ovl N v i i' x a b - slopeAt N c v Q x j a b) *
          slopeAt N c v Q y j a b) = (∑ i, ∑ i', wt c Q (j, i, i') * ovl N v i i' x a b -
            (∑ i, ∑ i', wt c Q (j, i, i')) * slopeAt N c v Q x j a b) *
              slopeAt N c v Q y j a b := by
        simp only [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
      rw [h2, hsum x j a b hj, wt_level c Q C hc, sub_self, zero_mul]
  have hrow' : ∀ x ∈ T, ∑ p, wt c Q p *
      ∑ a, ∑ b, (∑ y, N.S x y * (U p y a b - G p y a b)) ^ 2 ≤ K := by
    intro x hx
    refine le_trans (le_of_eq ?_) (hrow x hx)
    rw [← mean_trip c Q fun p => ∑ a, ∑ b, (∑ y, N.S x y * (U p y a b - G p y a b)) ^ 2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    have h2 : ∀ a b, ∑ y, N.S x y * (U (trip c s) y a b - G (trip c s) y a b) =
        (rowOver N c v x (s 0) (s 1) -
          actS N (slopeAt N c v Q) x (c.meet (s 0).1 (s 1).1)) a b := by
      intro a b
      simp only [U, G, trip, rowOver, actS, actM, Matrix.sub_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
      split_ifs <;> simp [Matrix.sum_apply]
    simp only [h2, dotM, sq]
  have core := drift_core hn N.S hw hw1 hU hG orth h0 hT h1 hω hrow'
  have eU : ∫ s, meetForm N c β v (s 0) (s 1) ∂replicaLaw c Q = β ^ 2 / 4 *
      ((∑ x, ∑ y, N.S x y * ∑ p, wt c Q p * ∑ a, ∑ b, U p x a b * U p y a b) / N.n) := by
    have h2 : ∀ s : ℕ → Joint c k, meetForm N c β v (s 0) (s 1) = β ^ 2 / 4 *
        ((∑ x, ∑ y, N.S x y * ∑ a, ∑ b, U (trip c s) x a b * U (trip c s) y a b) / N.n) := by
      intro s
      simp only [meetForm, avg]
      congr 2
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [U, trip]
      split_ifs
      · simp
      · simp only [dotM, actM, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Fin.sum_univ_two, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ => by ring
    simp only [h2]
    rw [mean_trip c Q fun p => β ^ 2 / 4 *
      ((∑ x, ∑ y, N.S x y * ∑ a, ∑ b, U p x a b * U p y a b) / N.n)]
    simp only [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun p _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have eG : stepForm N c (slopeAt N c v Q) (slopeAt N c v Q) =
      (∑ x, ∑ y, N.S x y * ∑ p, wt c Q p * ∑ a, ∑ b, G p x a b * G p y a b) / N.n := by
    simp only [stepForm, avg, stepPair]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    have h2 : ∀ y, ∑ p, wt c Q p * ∑ a, ∑ b, G p x a b * G p y a b =
        ∑ j : Fin (c.r + 1), mass c j *
          ∑ a, ∑ b, slopeAt N c v Q x j a b * slopeAt N c v Q y j a b := by
      intro y
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fintype.sum_prod_type]
      simp only [G, ← Finset.sum_mul, wt_level c Q C hc]
    simp only [h2]
    rw [Finset.sum_range fun j => mass c j * dotM (slopeAt N c v Q x j)
      (actS N (slopeAt N c v Q) x j)]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [dotM, actS, actM, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [eU, eG, ← mul_sub]
  exact mul_le_mul_of_nonneg_left core (by positivity)

end SpinGlass.Aff
