-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.AffReplicaGG
public import SpinGlass.Proofs.AffRowKer
public import SpinGlass.Proofs.AffSync

/-! Synchronization of the local overlap matrix at one site with the depth of the tree. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open OAI.SphericalPerceptron
namespace SpinGlass.Aff

/-- The covariance `Q` has a component `y² δ`, `δ` of tree covariance `D`, with `y ≥ y₀`, and
the free energy grows at most linearly near the amplitude `y`, up to a constant. -/
def Tuned (c : FiniteLevels) {k : ℕ} (Q : ℕ → Mat k) (y₀ : ℝ) (D : Joint c k → Joint c k → ℝ) :
    Prop :=
  ∃ (R δ : ℕ → Mat k) (y a : ℝ), (∀ m, (R m).PosSemidef) ∧ (∀ m, (δ m).PosSemidef) ∧
    (∀ i, tot δ c.r i i ≤ 1) ∧ (∀ s s', treeCov c δ s s' = D s s') ∧ y₀ ≤ y ∧
    (∀ m, Q m = R m + y ^ 2 • δ m) ∧
    Phi c (fun m => R m + (y + 1) ^ 2 • δ m) ≤ Phi c Q + a + 16 ∧
    Phi c (fun m => R m + (y - 1) ^ 2 • δ m) ≤ Phi c Q - a + 16

private lemma times_zero_pos (c : FiniteLevels) : 0 < times c 0 := by
  have h1 : c.m 0 < c.m ⟨0 + 1, by omega⟩ := c.mono (by simp [Fin.lt_def])
  rw [c.first] at h1
  simpa [times] using h1

section Arrays
variable (c : FiniteLevels) {k : ℕ}

/-- The array of the values of a function of two states. -/
private def arr (F : Joint c k → Joint c k → ℝ × ℝ) (s : ℕ → Joint c k) : PairedOverlapArray :=
  fun a b => F (s a) (s b)

private lemma arr_meas (F : Joint c k → Joint c k → ℝ × ℝ) : Measurable (arr c F) := by
  refine Measurable.of_eval fun a => Measurable.of_eval fun b => ?_
  have h2 : Measurable fun s : ℕ → Joint c k => (s a, s b) :=
    (measurable_pi_apply a).prodMk (measurable_pi_apply b)
  exact (measurable_of_countable fun z : Joint c k × Joint c k => F z.1 z.2).comp h2

private lemma entry_meas (a b : ℕ) : Measurable fun Q : PairedOverlapArray => Q a b :=
  (measurable_pi_apply b).comp (measurable_pi_apply a)

private lemma arr_swap [NeZero k] (Q : ℕ → Mat k) (F : Joint c k → Joint c k → ℝ × ℝ) :
    PairedSwapInvariant ((replicaLaw c Q).map (arr c F)) := by
  intro a b
  have h := replica_swap c Q a b
  have hm : Measurable (pairedRelabel (Equiv.swap a b)) :=
    Measurable.of_eval fun i => Measurable.of_eval fun j => entry_meas _ _
  refine ⟨hm, ?_⟩
  rw [Measure.map_map hm (arr_meas c F),
    show pairedRelabel (Equiv.swap a b) ∘ arr c F =
      arr c F ∘ fun (s : ℕ → Joint c k) j => s (Equiv.swap a b j) from rfl,
    ← Measure.map_map (arr_meas c F) h.measurable, h.map_eq]

private lemma ae_arr [NeZero k] (Q : ℕ → Mat k) (F : Joint c k → Joint c k → ℝ × ℝ)
    {p : PairedOverlapArray → Prop} (hp : MeasurableSet {A | p A})
    (h : ∀ s, p (arr c F s)) : ∀ᵐ A ∂(replicaLaw c Q).map (arr c F), p A :=
  (ae_map_iff (arr_meas c F).aemeasurable hp).mpr (Filter.Eventually.of_forall h)

private lemma approx_arr [NeZero k] (C : CascadeRecursion) (hc : 1 ≤ c.r) {Q : ℕ → Mat k} {y₀ : ℝ}
    (hy : 0 < y₀) (F : Joint c k → Joint c k → ℝ × ℝ) {ϕ : ℝ × ℝ → ℝ × ℝ} (hϕ : Measurable ϕ) {d : ℕ}
    (hQ : ∀ p q, p ≤ d → q ≤ d → 1 ≤ p + q →
      Tuned c Q y₀ fun s s' => mono p q (ϕ (F s s'))) :
    ApproxGG ϕ d ((68 + 16 * Real.log 2 / times c 0) / y₀)
      ((replicaLaw c Q).map (arr c F)) := by
  intro n hn hnd p q hp hq hpq f hf hf1
  obtain ⟨R, δ, y, a, hR, hδ, h1, hD, hyy, hQe, hup, hdn⟩ := hQ p q hp hq hpq
  obtain ⟨l, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by omega⟩
  have hQ' : Q = fun m => R m + y ^ 2 • δ m := funext hQe
  have hy0 : 0 < y := lt_of_lt_of_le hy hyy
  rw [hQ'] at hup hdn
  have key := replica_gg c C hc hR hδ h1 hy0 hup hdn l
    (f := fun s => f fun a b => F (s a) (s b)) fun s => hf1 _
  rw [← hQ'] at key
  simp only [hD] at key
  have hmono : Measurable (mono p q) := by
    unfold mono
    fun_prop
  have hM : ∀ b, Measurable fun A : PairedOverlapArray => mono p q (ϕ (A 0 b)) := fun b =>
    hmono.comp (hϕ.comp (entry_meas 0 b))
  have hB : Measurable (pairedBlock (l + 1)) :=
    Measurable.of_eval fun i => Measurable.of_eval fun j => entry_meas _ _
  have hfB : Measurable fun A : PairedOverlapArray => f (pairedBlock (l + 1) A) := hf.comp hB
  have hS : Measurable fun A : PairedOverlapArray =>
      ∑ b ∈ Finset.Ico 1 (l + 1), mono p q (ϕ (A 0 b)) :=
    Finset.measurable_sum _ fun b _ => hM b
  have hAm := (arr_meas c F).aemeasurable (μ := replicaLaw c Q)
  have e1 : ∫ A, f (pairedBlock (l + 1) A) * (((l + 1 : ℕ) : ℝ) * mono p q (ϕ (A 0 (l + 1))) -
      ∑ b ∈ Finset.Ico 1 (l + 1), mono p q (ϕ (A 0 b))) ∂(replicaLaw c Q).map (arr c F) =
      ∫ s, f (fun a b => F (s a) (s b)) * (((l : ℝ) + 1) * mono p q (ϕ (F (s 0) (s (l + 1)))) -
        ∑ b ∈ Finset.range l, mono p q (ϕ (F (s 0) (s (b + 1))))) ∂replicaLaw c Q := by
    have hm : Measurable fun A : PairedOverlapArray => f (pairedBlock (l + 1) A) *
        (((l + 1 : ℕ) : ℝ) * mono p q (ϕ (A 0 (l + 1))) -
          ∑ b ∈ Finset.Ico 1 (l + 1), mono p q (ϕ (A 0 b))) :=
      hfB.mul (((hM (l + 1)).const_mul _).sub hS)
    rw [integral_map hAm hm.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    simp only [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
      add_comm 1]
    rfl
  have e2 : ∫ A, f (pairedBlock (l + 1) A) ∂(replicaLaw c Q).map (arr c F) =
      ∫ s, f (fun a b => F (s a) (s b)) ∂replicaLaw c Q :=
    integral_map hAm hfB.aestronglyMeasurable
  have e3 : ∫ A, mono p q (ϕ (A 0 1)) ∂(replicaLaw c Q).map (arr c F) =
      ∫ s, mono p q (ϕ (F (s 0) (s 1))) ∂replicaLaw c Q :=
    integral_map hAm (hM 1).aestronglyMeasurable
  rw [e1, e2, e3]
  refine key.trans (div_le_div_of_nonneg_left ?_ hy hyy)
  have := times_zero_pos c
  have := Real.log_nonneg (one_le_two (α := ℝ))
  positivity

end Arrays

private lemma skew_meas : Measurable skewPair := by
  unfold skewPair
  fun_prop

/-- The identities for all monomials at one site give the approximate identities of the
array of observables. -/
theorem row_approx (C : CascadeRecursion) (N : Network) (c : FiniteLevels) (hc : 1 ≤ c.r) {k : ℕ}
    [NeZero k] {v : Fin k → Site N → Vec 2} (hv : ∀ i x, v i x ∈ spinPairs) (x : Site N)
    {Q : ℕ → Mat k} {y₀ : ℝ} (hy : 0 < y₀) (g : Fin 4) {d : ℕ}
    (hQ : ∀ p q, p ≤ d → q ≤ d → 1 ≤ p + q →
      Tuned c Q y₀ fun s s' => mono p q (pairOf N c v x g s s')) :
    (g ≠ 3 → ApproxGG id d ((68 + 16 * Real.log 2 / times c 0) / y₀)
        ((replicaLaw c Q).map fun s a b => pairOf N c v x g (s a) (s b))) ∧
      (g = 3 → ApproxGG skewPair d ((68 + 16 * Real.log 2 / times c 0) / y₀)
        ((replicaLaw c Q).map fun s a b => rawOf N c v x (s a) (s b))) := by
  constructor
  · intro _
    exact approx_arr c C hc hy (pairOf N c v x g) measurable_id hQ
  · intro hg
    subst hg
    exact approx_arr c C hc hy (rawOf N c v x) skew_meas fun p q hp hq hpq => by
      have h := hQ p q hp hq hpq
      simp only [pairOf_three] at h
      exact h

/-! ### Means over the two states at a fixed depth -/

section Means
variable (c : FiniteLevels) {k : ℕ} [NeZero k]

private lemma triple_meas_row : Measurable fun a : ℕ → Joint c k =>
    ((c.meet (a 0).1 (a 1).1, (a 0).2, (a 1).2) : Fin (c.r + 1) × Fin k × Fin k) := by
  have h2 : Measurable fun a : ℕ → Joint c k => (a 0, a 1) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  let F : Joint c k × Joint c k → Fin (c.r + 1) × Fin k × Fin k :=
    fun z => (c.meet z.1.1 z.2.1, z.1.2, z.2.2)
  exact (measurable_of_countable F).comp h2

private lemma mass_pos_row {j : ℕ} (hj : j ≤ c.r) : 0 < mass c j := by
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

/-- The mean over the pairs of states at depth `j`. -/
private def lm (Q : ℕ → Mat k) (j : ℕ) (H : Fin k → Fin k → ℝ) : ℝ :=
  ∑ z : Fin k × Fin k, pairMass c Q j z.1 z.2 * H z.1 z.2

private lemma triple_mean_row (Q : ℕ → Mat k) (f : ℕ → Fin k → Fin k → ℝ) :
    ∫ a, f (c.meet (a 0).1 (a 1).1) (a 0).2 (a 1).2 ∂replicaLaw c Q =
      ∑ j ∈ Finset.range (c.r + 1), mass c j * lm c Q j (f j) := by
  have := replicaLaw_prob c Q
  set g : (ℕ → Joint c k) → Fin (c.r + 1) × Fin k × Fin k :=
    fun a => (c.meet (a 0).1 (a 1).1, (a 0).2, (a 1).2) with hg
  have hgm : Measurable g := triple_meas_row c
  let F : Fin (c.r + 1) × Fin k × Fin k → ℝ := fun z => f z.1 z.2.1 z.2.2
  have hp : IsFiniteMeasure ((replicaLaw c Q).map g) := inferInstance
  have h1 : ∫ a, F (g a) ∂replicaLaw c Q = ∫ z, F z ∂(replicaLaw c Q).map g :=
    (integral_map hgm.aemeasurable (measurable_of_countable F).aestronglyMeasurable).symm
  change ∫ a, F (g a) ∂replicaLaw c Q = _
  rw [h1, integral_fintype Integrable.of_finite, Fintype.sum_prod_type, Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hm := mass_pos_row c (Nat.lt_succ_iff.mp j.2)
  rw [smul_eq_mul, map_measureReal_apply hgm (measurableSet_singleton _), ← mul_assoc]
  simp only [pairMass, Matrix.of_apply, F]
  rw [mul_div_cancel₀ _ hm.ne']
  congr 2
  ext a
  simp [hg, Prod.ext_iff, Fin.ext_iff]

private lemma level_mean (Q : ℕ → Mat k) (f : ℕ → Fin k → Fin k → ℝ) {j : ℕ} (hj : j ≤ c.r) :
    ∫ a, (if (c.meet (a 0).1 (a 1).1 : ℕ) = j then
        f (c.meet (a 0).1 (a 1).1) (a 0).2 (a 1).2 else 0) ∂replicaLaw c Q =
      mass c j * lm c Q j (f j) := by
  rw [triple_mean_row c Q fun j' i i' => if j' = j then f j' i i' else 0,
    Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj))]
  · simp
  · intro j' _ hne
    simp [lm, hne]

private lemma lm_nonneg (Q : ℕ → Mat k) {j : ℕ} (hj : j ≤ c.r) (z : Fin k × Fin k) :
    0 ≤ pairMass c Q j z.1 z.2 :=
  div_nonneg measureReal_nonneg (mass_pos_row c hj).le

private lemma lm_total (C : CascadeRecursion) (hc : 1 ≤ c.r) (Q : ℕ → Mat k) {j : ℕ}
    (hj : j ≤ c.r) : ∑ z : Fin k × Fin k, pairMass c Q j z.1 z.2 = 1 := by
  have := replicaLaw_prob c Q
  have hm := mass_pos_row c hj
  have h1 := level_mean c Q (fun _ _ _ => 1) hj
  have hs : MeasurableSet {a : ℕ → Joint c k | (c.meet (a 0).1 (a 1).1 : ℕ) = j} :=
    (Set.to_countable {z : Fin (c.r + 1) × Fin k × Fin k | (z.1 : ℕ) = j}).measurableSet.preimage
      (triple_meas_row c)
  have h2 : ∫ a, (if (c.meet (a 0).1 (a 1).1 : ℕ) = j then (1 : ℝ) else 0) ∂replicaLaw c Q =
      mass c j := by
    rw [← meet_prob c C hc Q hj, ← integral_indicator_one hs]
    refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    simp [Set.indicator]
  rw [h2] at h1
  simp only [lm, mul_one] at h1
  exact mul_left_cancel₀ hm.ne' (by rw [← h1, mul_one])

end Means

private lemma var_eq {ι : Type} [Fintype ι] {p : ι → ℝ} (h1 : ∑ i, p i = 1) (f : ι → ℝ) :
    ∑ i, p i * (f i - ∑ j, p j * f j) ^ 2 = ∑ i, p i * f i ^ 2 - (∑ i, p i * f i) ^ 2 := by
  set m := ∑ j, p j * f j with hm
  have h : ∀ i, p i * (f i - m) ^ 2 = p i * f i ^ 2 - 2 * m * (p i * f i) + m ^ 2 * p i :=
    fun i => by ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, ← hm]
  ring

/-- The variances of the four entries from three quadratic forms and the skew part. -/
private lemma var_alg {ι : Type} [Fintype ι] {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (a b c d : ι → ℝ) :
    ∑ i, p i * ((a i - ∑ j, p j * a j) ^ 2 + (b i - ∑ j, p j * b j) ^ 2 +
      (c i - ∑ j, p j * c j) ^ 2 + (d i - ∑ j, p j * d j) ^ 2) ≤
      (∑ i, p i * a i ^ 2 - (∑ i, p i * a i) ^ 2) + (∑ i, p i * d i ^ 2 - (∑ i, p i * d i) ^ 2) +
      (3 * (16 * (∑ i, p i * ((a i + b i + c i + d i) / 4) ^ 2 -
          (∑ i, p i * ((a i + b i + c i + d i) / 4)) ^ 2) +
        (∑ i, p i * a i ^ 2 - (∑ i, p i * a i) ^ 2) +
        (∑ i, p i * d i ^ 2 - (∑ i, p i * d i) ^ 2)) + ∑ i, p i * (b i - c i) ^ 2) / 2 := by
  have hw : ∑ i, p i * (b i - c i - ∑ j, p j * (b j - c j)) ^ 2 ≤ ∑ i, p i * (b i - c i) ^ 2 := by
    rw [var_eq h1 fun i => b i - c i]
    linarith [sq_nonneg (∑ i, p i * (b i - c i))]
  rw [← var_eq h1 a, ← var_eq h1 d, ← var_eq h1 fun i => (a i + b i + c i + d i) / 4]
  have e1 : ∑ j, p j * (b j - c j) = ∑ j, p j * b j - ∑ j, p j * c j := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  have e2 : ∑ j, p j * ((a j + b j + c j + d j) / 4) =
      (∑ j, p j * a j + ∑ j, p j * b j + ∑ j, p j * c j + ∑ j, p j * d j) / 4 := by
    simp only [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e1] at hw
  rw [e2]
  set ma := ∑ j, p j * a j
  set mb := ∑ j, p j * b j
  set mc := ∑ j, p j * c j
  set md := ∑ j, p j * d j
  have hle : ∑ i, p i * ((a i - ma) ^ 2 + (b i - mb) ^ 2 + (c i - mc) ^ 2 + (d i - md) ^ 2) ≤
      ∑ i, p i * ((a i - ma) ^ 2 + (d i - md) ^ 2 +
        (3 * (16 * ((a i + b i + c i + d i) / 4 - (ma + mb + mc + md) / 4) ^ 2 +
          (a i - ma) ^ 2 + (d i - md) ^ 2) + (b i - c i - (mb - mc)) ^ 2) / 2) := by
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i)
    set a' := a i - ma
    set b' := b i - mb
    set c' := c i - mc
    set d' := d i - md
    have h4 : (a i + b i + c i + d i) / 4 - (ma + mb + mc + md) / 4 = (a' + b' + c' + d') / 4 := by
      simp only [a', b', c', d']
      ring
    have h5 : b i - c i - (mb - mc) = b' - c' := by
      simp only [b', c']
      ring
    rw [h4, h5]
    nlinarith [sq_nonneg (a' - d'), sq_nonneg ((a' + b' + c' + d') + a'),
      sq_nonneg ((a' + b' + c' + d') + d')]
  refine hle.trans ?_
  have h6 : ∀ i, p i * ((a i - ma) ^ 2 + (d i - md) ^ 2 +
        (3 * (16 * ((a i + b i + c i + d i) / 4 - (ma + mb + mc + md) / 4) ^ 2 +
          (a i - ma) ^ 2 + (d i - md) ^ 2) + (b i - c i - (mb - mc)) ^ 2) / 2) =
      5 / 2 * (p i * (a i - ma) ^ 2) + 5 / 2 * (p i * (d i - md) ^ 2) +
        24 * (p i * ((a i + b i + c i + d i) / 4 - (ma + mb + mc + md) / 4) ^ 2) +
        1 / 2 * (p i * (b i - c i - (mb - mc)) ^ 2) := fun i => by ring
  simp only [h6, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

private lemma uniform_mass {r j : ℕ} (hj : j ≤ r) : mass (uniform r) j = 1 / ((r : ℝ) + 1) := by
  have hr : (r : ℝ) + 1 ≠ 0 := by positivity
  have ht : ∀ m, m ≤ r → times (uniform r) m = ((m : ℝ) + 1) / (r + 1) := fun m hm => by
    have h : m + 1 < (uniform r).r + 2 := by
      change m + 1 < r + 2
      omega
    rw [times, dite_eq_left h]
    simp [uniform]
  rcases Nat.eq_zero_or_pos j with h | h
  · subst h
    simp [mass, ht 0 (Nat.zero_le _)]
  · rw [mass, ite_eq_right h.ne', ht j hj, ht (j - 1) (by omega), Nat.cast_sub h]
    field_simp
    push_cast
    ring

private lemma pairOf_snd (N : Network) (c : FiniteLevels) {k : ℕ} (v : Fin k → Site N → Vec 2)
    (x : Site N) {g : Fin 4} (hg : g ≠ 3) (s s' : Joint c k) :
    (pairOf N c v x g s s').2 = ((c.meet s.1 s'.1 : ℕ) : ℝ) / c.r := by
  by_cases h0 : g = 0
  · simp [pairOf, h0]
  by_cases h1 : g = 1
  · simp [pairOf, h1]
  by_cases h2 : g = 2
  · simp [pairOf, h2]
  · omega

/-- The local overlap matrix as a function of the depth and the two states. -/
private def loc (N : Network) {k : ℕ} (v : Fin k → Site N → Vec 2) (x : Site N) (j : ℕ)
    (i i' : Fin k) : Mat 2 := if j = 0 then 0 else actM N (ovl N v i i') x

private lemma slope_loc (N : Network) (c : FiniteLevels) {k : ℕ} [NeZero k]
    (v : Fin k → Site N → Vec 2) (x : Site N) (Q : ℕ → Mat k) {j : ℕ} (hj : j ≤ c.r)
    (a b : Fin 2) :
    actS N (slopeAt N c v Q) x j a b = lm c Q j fun i i' => loc N v x j i i' a b := by
  by_cases h0 : j = 0
  · simp [actS, actM, slopeAt, lm, loc, h0]
  · simp only [actS, actM, slopeAt, lm, loc, h0, ↓reduceIte, min_eq_left hj, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun y _ => by ring

/-- The variance bound for one of the three quadratic forms. -/
private lemma form_bound {r : ℕ} (hr : 1 ≤ r) {k : ℕ} [NeZero k] (C : CascadeRecursion)
    (Q : ℕ → Mat k) {d : ℕ} {η L : ℝ}
    (hsync : ∀ (μ : Measure PairedOverlapArray) [IsProbabilityMeasure μ], PairedSwapInvariant μ →
      ApproxGG id d η μ → Boxed 1 μ →
      (∀ᵐ Q ∂μ, ∀ n, Matrix.PosSemidef (overlapBlock id n (scalarArray Prod.fst Q))) →
      (∀ᵐ Q ∂μ, ∀ n, Matrix.PosSemidef (overlapBlock id n (scalarArray Prod.snd Q))) →
      (∀ᵐ Q ∂μ, ∃ j ≤ r, (Q 0 1).2 = (j : ℝ) / r) →
      (∀ j ≤ r, μ.real {Q | (Q 0 1).2 = (j : ℝ) / r} = 1 / ((r : ℝ) + 1)) →
      ∑ j ∈ Finset.range (r + 1),
        (∫ Q, (if (Q 0 1).2 = (j : ℝ) / r then (Q 0 1).1 ^ 2 else 0) ∂μ -
          (r + 1) * (∫ Q, (if (Q 0 1).2 = (j : ℝ) / r then (Q 0 1).1 else 0) ∂μ) ^ 2) ≤ L)
    (N : Network) {v : Fin k → Site N → Vec 2} (hv : ∀ i x, v i x ∈ spinPairs) (x : Site N)
    {g : Fin 4} (hg : g ≠ 3)
    (hGG : ApproxGG id d η ((replicaLaw (uniform r) Q).map (arr (uniform r)
      (pairOf N (uniform r) v x g))))
    {X : ℕ → Fin k → Fin k → ℝ}
    (hX : ∀ s s' : Joint (uniform r) k, (pairOf N (uniform r) v x g s s').1 =
      X ((uniform r).meet s.1 s'.1) s.2 s'.2) :
    ∑ j ∈ Finset.range (r + 1), 1 / ((r : ℝ) + 1) *
      (lm (uniform r) Q j (fun i i' => X j i i' ^ 2) - lm (uniform r) Q j (X j) ^ 2) ≤ L := by
  have hc : 1 ≤ (uniform r).r := hr
  have hPp := replicaLaw_prob (uniform r) Q
  have hr0 : (r : ℝ) ≠ 0 := by
    have : r ≠ 0 := by omega
    exact_mod_cast this
  have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
  set c := uniform r with hcdef
  have hcr : c.r = r := rfl
  set F := pairOf N c v x g with hF
  have hAm := (arr_meas c F).aemeasurable (μ := replicaLaw c Q)
  have hprob : IsProbabilityMeasure ((replicaLaw c Q).map (arr c F)) := inferInstance
  have hlev : ∀ (s s' : Joint c k) (j : ℕ), (F s s').2 = (j : ℝ) / r ↔
      (c.meet s.1 s'.1 : ℕ) = j := fun s s' j => by
    rw [hF, pairOf_snd N c v x hg]
    change ((c.meet s.1 s'.1 : ℕ) : ℝ) / (r : ℝ) = (j : ℝ) / r ↔ _
    rw [div_left_inj' hr0]
    exact Nat.cast_inj
  have hset : ∀ j : ℕ, MeasurableSet {A : PairedOverlapArray | (A 0 1).2 = (j : ℝ) / r} :=
    fun j => measurableSet_eq_fun (measurable_snd.comp (entry_meas 0 1)) measurable_const
  have hbx : MeasurableSet {A : PairedOverlapArray | ∀ a b, |(A a b).1| ≤ 1 ∧ |(A a b).2| ≤ 1} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_
    exact (measurableSet_le (measurable_fst.comp (entry_meas a b)).abs measurable_const).inter
      (measurableSet_le (measurable_snd.comp (entry_meas a b)).abs measurable_const)
  have h := hsync _ (arr_swap c Q F) hGG
    (ae_arr c Q F hbx fun s a b => pairOf_abs_le N c hv x hc g _ _)
    (ae_arr c Q F (measurableSet_gram_arrays.preimage (scalarArray_measurable measurable_fst))
      fun s n => (row_psd N c hv x hc hg s n).1)
    (ae_arr c Q F (measurableSet_gram_arrays.preimage (scalarArray_measurable measurable_snd))
      fun s n => (row_psd N c hv x hc hg s n).2)
    (ae_arr c Q F (by
      have : {A : PairedOverlapArray | ∃ j ≤ r, (A 0 1).2 = (j : ℝ) / r} =
          ⋃ j ∈ Finset.Iic r, {A : PairedOverlapArray | (A 0 1).2 = (j : ℝ) / r} := by
        ext A
        simp
      rw [this]
      exact Finset.measurableSet_biUnion _ fun j _ => hset j)
      fun s => ⟨(c.meet (s 0).1 (s 1).1 : ℕ), Nat.lt_succ_iff.mp (c.meet (s 0).1 (s 1).1).2,
        (hlev _ _ _).mpr rfl⟩)
    (fun j hj => by
      rw [map_measureReal_apply (arr_meas c F) (hset j), ← uniform_mass hj,
        ← meet_prob c C hc Q hj]
      congr 1
      ext s
      exact hlev _ _ _)
  refine le_of_eq_of_le (Finset.sum_congr rfl fun j hj => ?_) h
  have hj' : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hfst : Measurable fun A : PairedOverlapArray => (A 0 1).1 :=
    measurable_fst.comp (entry_meas 0 1)
  have e : ∀ (G : ℝ → ℝ), Measurable G →
      ∫ A, (if (A 0 1).2 = (j : ℝ) / r then G (A 0 1).1 else 0)
        ∂(replicaLaw c Q).map (arr c F) = 1 / ((r : ℝ) + 1) * lm c Q j fun i i' => G (X j i i') := by
    intro G hG
    have hm : Measurable fun A : PairedOverlapArray =>
        if (A 0 1).2 = (j : ℝ) / r then G (A 0 1).1 else 0 :=
      Measurable.ite (hset j) (hG.comp hfst) measurable_const
    rw [integral_map hAm hm.aestronglyMeasurable, ← uniform_mass hj',
      ← level_mean c Q (fun j i i' => G (X j i i')) hj']
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    change (if (F (s 0) (s 1)).2 = (j : ℝ) / r then G (F (s 0) (s 1)).1 else 0) = _
    simp only [hlev, hX]
  rw [e (fun t => t ^ 2) (by fun_prop), e (fun t => t) measurable_id]
  field_simp

private lemma sum_comb (t : Finset ℕ) (a b c d : ℕ → ℝ) :
    ∑ j ∈ t, (5 / 2 * a j + 5 / 2 * b j + 24 * c j + 1 / 2 * d j) =
      5 / 2 * ∑ j ∈ t, a j + 5 / 2 * ∑ j ∈ t, b j + 24 * ∑ j ∈ t, c j + 1 / 2 * ∑ j ∈ t, d j := by
  simp only [Finset.sum_add_distrib, Finset.mul_sum]

theorem row_sync (C : CascadeRecursion) {r : ℕ} (hr : 1 ≤ r) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (d : ℕ) (y₀ : ℝ), 0 < y₀ ∧ ∀ (N : Network) (k : ℕ) [NeZero k]
      (v : Fin k → Site N → Vec 2), (∀ i x, v i x ∈ spinPairs) → ∀ (x : Site N) (Q : ℕ → Mat k),
      (∀ (g : Fin 4) (p q : ℕ), p ≤ d → q ≤ d → 1 ≤ p + q →
        Tuned (uniform r) Q y₀ fun s s' => mono p q (pairOf N (uniform r) v x g s s')) →
      ∫ s, (let E := rowOver N (uniform r) v x (s 0) (s 1) -
          actS N (slopeAt N (uniform r) v Q) x ((uniform r).meet (s 0).1 (s 1).1)
        dotM E E) ∂replicaLaw (uniform r) Q ≤ 224 / ((r : ℝ) + 1) + δ := by
  have hδ' : 0 < δ / 40 := by positivity
  obtain ⟨d₁, η₁, hη₁, H₁⟩ := sync_level hr hδ'
  obtain ⟨d₂, η₂, hη₂, H₂⟩ := sync_skew hδ'
  have ht0 := times_zero_pos (uniform r)
  set K := 68 + 16 * Real.log 2 / times (uniform r) 0 with hK
  have hK0 : 0 < K := by
    have := Real.log_nonneg (one_le_two (α := ℝ))
    positivity
  have hη : 0 < min η₁ η₂ := lt_min hη₁ hη₂
  have hy : 0 < K / min η₁ η₂ := div_pos hK0 hη
  refine ⟨max d₁ d₂, K / min η₁ η₂, hy, ?_⟩
  intro N k _ v hv x Q hT
  have hKy : K / (K / min η₁ η₂) = min η₁ η₂ := by field_simp
  set c := uniform r with hcdef
  have hc : 1 ≤ c.r := hr
  have hcr : c.r = r := rfl
  have hPp := replicaLaw_prob c Q
  have hA := fun g => row_approx C N c hc hv x hy g (d := max d₁ d₂) (hT g)
  rw [← hK, hKy] at hA
  have hrow : ∀ s s' : Joint c k,
      rowOver N c v x s s' = loc N v x (c.meet s.1 s'.1) s.2 s'.2 := fun s s' => rfl
  let A : ℕ → Fin k → Fin k → Fin 2 → Fin 2 → ℝ := fun j i i' a b => loc N v x j i i' a b
  have V0 := form_bound hr C Q H₁ N hv x (g := 0) (by decide)
    (((hA 0).1 (by decide)).weaken (le_max_left _ _) (min_le_left _ _))
    (X := fun j i i' => A j i i' 0 0) (fun s s' => by simp [pairOf]; rfl)
  have V1 := form_bound hr C Q H₁ N hv x (g := 1) (by decide)
    (((hA 1).1 (by decide)).weaken (le_max_left _ _) (min_le_left _ _))
    (X := fun j i i' => A j i i' 1 1) (fun s s' => by simp [pairOf]; rfl)
  have V2 := form_bound hr C Q H₁ N hv x (g := 2) (by decide)
    (((hA 2).1 (by decide)).weaken (le_max_left _ _) (min_le_left _ _))
    (X := fun j i i' => (A j i i' 0 0 + A j i i' 0 1 + A j i i' 1 0 + A j i i' 1 1) / 4)
    (fun s s' => by simp [pairOf]; rfl)
  have hAm := (arr_meas c (rawOf N c v x)).aemeasurable (μ := replicaLaw c Q)
  have hprob : IsProbabilityMeasure ((replicaLaw c Q).map (arr c (rawOf N c v x))) := inferInstance
  have W := H₂ ((replicaLaw c Q).map (arr c (rawOf N c v x))) (arr_swap c Q _)
    (((hA 3).2 rfl).weaken (le_max_right _ _) (min_le_right _ _))
    (ae_arr c Q _ (by
      simp only [Set.ofPred_forall]
      refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_
      exact (measurableSet_le (measurable_fst.comp (entry_meas a b)).abs measurable_const).inter
        (measurableSet_le (measurable_snd.comp (entry_meas a b)).abs measurable_const))
      fun s a b => rawOf_abs_le N c hv x _ _)
    (ae_arr c Q _ (by
      simp only [Set.ofPred_forall]
      refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_
      exact (measurableSet_eq_fun (measurable_fst.comp (entry_meas b a))
        (measurable_fst.comp (entry_meas a b))).inter
        (measurableSet_eq_fun (measurable_snd.comp (entry_meas b a))
          (measurable_snd.comp (entry_meas a b)).neg))
      fun s a b => rawOf_swap N c x _ _)
    (ae_arr c Q _ (by
      apply IsClosed.measurableSet
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun n => isClosed_iInter fun y => isClosed_iInter fun z =>
        isClosed_le continuous_const ?_
      have he : ∀ a b : ℕ, Continuous fun Q : PairedOverlapArray => Q a b := fun a b =>
        (continuous_apply b).comp (continuous_apply a)
      refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
      exact ((continuous_fst.comp (he a b)).mul continuous_const).add
        ((continuous_snd.comp (he a b)).mul continuous_const))
      fun s n y z => raw_psd N c x hc s n y z)
  have hm2 : Measurable fun A : PairedOverlapArray => (A 0 1).2 ^ 2 :=
    (measurable_snd.comp (entry_meas 0 1)).pow_const 2
  rw [integral_map hAm hm2.aestronglyMeasurable] at W
  have hWe : ∫ s, (arr c (rawOf N c v x) s 0 1).2 ^ 2 ∂replicaLaw c Q =
      ∑ j ∈ Finset.range (r + 1), 1 / ((r : ℝ) + 1) *
        lm c Q j fun i i' => (A j i i' 0 1 - A j i i' 1 0) ^ 2 := by
    refine (triple_mean_row c Q fun j i i' => (A j i i' 0 1 - A j i i' 1 0) ^ 2).trans ?_
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [uniform_mass (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  change ∫ s, (arr c (rawOf N c v x) s 0 1).2 ^ 2 ∂replicaLaw c Q ≤ δ / 40 at W
  rw [hWe] at W
  have hE : ∫ s, dotM (rowOver N c v x (s 0) (s 1) -
      actS N (slopeAt N c v Q) x (c.meet (s 0).1 (s 1).1)) (rowOver N c v x (s 0) (s 1) -
      actS N (slopeAt N c v Q) x (c.meet (s 0).1 (s 1).1)) ∂replicaLaw c Q = ∑ j ∈ Finset.range (r + 1), 1 / ((r : ℝ) + 1) *
        lm c Q j fun i i' => ((A j i i' 0 0 - lm c Q j fun i i' => A j i i' 0 0) ^ 2 +
          (A j i i' 0 1 - lm c Q j fun i i' => A j i i' 0 1) ^ 2 +
          (A j i i' 1 0 - lm c Q j fun i i' => A j i i' 1 0) ^ 2 +
          (A j i i' 1 1 - lm c Q j fun i i' => A j i i' 1 1) ^ 2) := by
    refine (triple_mean_row c Q fun j i i' =>
      dotM (loc N v x j i i' - actS N (slopeAt N c v Q) x j)
        (loc N v x j i i' - actS N (slopeAt N c v Q) x j)).trans ?_
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [uniform_mass hj']
    congr 2
    funext i i'
    simp only [dotM, Fin.sum_univ_two, Matrix.sub_apply, slope_loc N c v x Q (j := j) hj', A]
    ring
  refine hE.trans_le ?_
  have hfin : ∀ j ∈ Finset.range (r + 1), 1 / ((r : ℝ) + 1) *
        lm c Q j (fun i i' => ((A j i i' 0 0 - lm c Q j fun i i' => A j i i' 0 0) ^ 2 +
          (A j i i' 0 1 - lm c Q j fun i i' => A j i i' 0 1) ^ 2 +
          (A j i i' 1 0 - lm c Q j fun i i' => A j i i' 1 0) ^ 2 +
          (A j i i' 1 1 - lm c Q j fun i i' => A j i i' 1 1) ^ 2)) ≤
      5 / 2 * (1 / ((r : ℝ) + 1) * (lm c Q j (fun i i' => A j i i' 0 0 ^ 2) -
        lm c Q j (fun i i' => A j i i' 0 0) ^ 2)) +
      5 / 2 * (1 / ((r : ℝ) + 1) * (lm c Q j (fun i i' => A j i i' 1 1 ^ 2) -
        lm c Q j (fun i i' => A j i i' 1 1) ^ 2)) +
      24 * (1 / ((r : ℝ) + 1) * (lm c Q j (fun i i' =>
          ((A j i i' 0 0 + A j i i' 0 1 + A j i i' 1 0 + A j i i' 1 1) / 4) ^ 2) -
        lm c Q j (fun i i' =>
          (A j i i' 0 0 + A j i i' 0 1 + A j i i' 1 0 + A j i i' 1 1) / 4) ^ 2)) +
      1 / 2 * (1 / ((r : ℝ) + 1) * lm c Q j fun i i' => (A j i i' 0 1 - A j i i' 1 0) ^ 2) := by
    intro j hj
    have hj' : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have := var_alg (lm_nonneg c Q (j := j) hj') (lm_total c C hc Q (j := j) hj')
      (fun z => A j z.1 z.2 0 0) (fun z => A j z.1 z.2 0 1) (fun z => A j z.1 z.2 1 0)
      (fun z => A j z.1 z.2 1 1)
    have hq : (0 : ℝ) ≤ 1 / ((r : ℝ) + 1) := by positivity
    refine (mul_le_mul_of_nonneg_left this hq).trans (le_of_eq ?_)
    simp only [lm]
    ring
  refine (Finset.sum_le_sum hfin).trans ((sum_comb _ _ _ _ _).trans_le ?_)
  simp only [← hcdef] at V0 V1 V2
  have hpos : 0 ≤ 1 / ((r : ℝ) + 1) := by positivity
  have e4 : 4 / ((r : ℝ) + 1) = 4 * (1 / ((r : ℝ) + 1)) := by ring
  have e224 : 224 / ((r : ℝ) + 1) = 224 * (1 / ((r : ℝ) + 1)) := by ring
  rw [e4] at V0 V1 V2
  rw [e224]
  linarith

end SpinGlass.Aff
