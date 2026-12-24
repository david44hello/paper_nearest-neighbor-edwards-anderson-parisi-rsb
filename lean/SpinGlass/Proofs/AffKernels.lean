-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.AffPairMass

/-! Nonnegativity and size of the covariances of a network, averages of step paths, and the
order of the conditional overlaps. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass.Aff
variable (N : Network) {k : ℕ} {v : Fin k → Site N → Vec 2}

private lemma timeKer_eq (β : ℝ) (v : Fin k → Site N → Vec 2) (i j : Fin k) :
    timeKer N β v i j = β ^ 2 / 2 * ∑ x, ∑ y, N.S x y *
      ((v i x 0 * v i y 0 + v i x 1 * v i y 1) * (v j x 0 * v j y 0 + v j x 1 * v j y 1)) := by
  simp only [timeKer, Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [dotM, actM, ovl, outer, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply,
    Fin.sum_univ_two, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem timeKer_psd (β : ℝ) (v : Fin k → Site N → Vec 2) : (timeKer N β v).PosSemidef := by
  have h : timeKer N β v = ∑ x, ∑ y, (β ^ 2 / 2 * N.S x y) •
      Matrix.vecMulVec (fun i => v i x 0 * v i y 0 + v i x 1 * v i y 1)
        (star fun i => v i x 0 * v i y 0 + v i x 1 * v i y 1) := by
    ext i j
    rw [timeKer_eq, Finset.mul_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, star_trivial,
      smul_eq_mul]
    ring
  rw [h]
  exact Matrix.posSemidef_sum _ fun x _ => Matrix.posSemidef_sum _ fun y _ =>
    (Matrix.posSemidef_vecMulVec_self_star _).smul (mul_nonneg (by positivity) (N.nonneg x y))

private lemma spin_sq {s : Vec 2} (hs : s ∈ spinPairs) (a : Fin 2) : s a * s a = 1 := by
  rcases hs a with h | h <;> rw [h] <;> norm_num

theorem timeKer_diag (β : ℝ) (hv : ∀ i x, v i x ∈ spinPairs) (i : Fin k) :
    timeKer N β v i i ≤ 2 * β ^ 2 * N.n := by
  rw [timeKer_eq]
  have h : ∑ x, ∑ y, N.S x y * ((v i x 0 * v i y 0 + v i x 1 * v i y 1) *
      (v i x 0 * v i y 0 + v i x 1 * v i y 1)) ≤ ∑ _x : Site N, (4 : ℝ) := by
    refine Finset.sum_le_sum fun x _ => ?_
    calc _ ≤ ∑ y, N.S x y * 4 := by
          refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (N.nonneg x y)
          rcases hv i x 0 with h1 | h1 <;> rcases hv i x 1 with h2 | h2 <;>
            rcases hv i y 0 with h3 | h3 <;> rcases hv i y 1 with h4 | h4 <;>
            rw [h1, h2, h3, h4] <;> norm_num
      _ = 4 := by rw [← Finset.sum_mul, N.row, one_mul]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have h2 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ β ^ 2 / 2)
  linarith

/-- The matrix whose rows are the vectors of the states. -/
private def rowsOf {n : ℕ} (w : Fin n → Vec 2) : Matrix (Fin n) (Fin 2) ℝ :=
  Matrix.of fun i a => w i a

theorem siteKer_psd (v : Fin k → Site N → Vec 2) {q : Site N → Mat 2}
    (hq : ∀ x, (q x).PosSemidef) : (siteKer N v q).PosSemidef := by
  have h : siteKer N v q = ∑ x, (2 : ℝ) •
      (rowsOf (fun i => v i x) * q x * (rowsOf fun i => v i x).conjTranspose) := by
    ext i j
    rw [Matrix.sum_apply]
    simp only [siteKer, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [dotM, ovl, outer, rowsOf, Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply,
      Matrix.conjTranspose_apply, star_trivial, Fin.sum_univ_two, smul_eq_mul]
    ring
  rw [h]
  exact Matrix.posSemidef_sum _ fun x _ => ((hq x).mul_mul_conjTranspose_same _).smul (by norm_num)

private lemma actM_psd {q : Site N → Mat 2} (hq : ∀ y, (q y).PosSemidef) (x : Site N) :
    (actM N q x).PosSemidef :=
  Matrix.posSemidef_sum _ fun y _ => (hq y).smul (N.nonneg x y)

theorem actS_steps {r : ℕ} {B : ℝ} {u : Site N → ℕ → Mat 2} (hu : ∀ x, Steps r B (u x))
    (x : Site N) : Steps r B (actS N u x) := by
  refine ⟨?_, fun m => ?_, fun m hm => ?_, ?_⟩
  · simp [actS, actM, fun y => (hu y).zero]
  · have h : actS N u x (m + 1) - actS N u x m = actM N (fun y => u y (m + 1) - u y m) x := by
      simp only [actS, actM, smul_sub, Finset.sum_sub_distrib]
    rw [h]
    exact actM_psd N (fun y => (hu y).inc m) x
  · simp only [actS, actM]
    exact Finset.sum_congr rfl fun y _ => by rw [(hu y).rest m hm]
  · have h : B • (1 : Mat 2) - actS N u x r = actM N (fun y => B • (1 : Mat 2) - u y r) x := by
      simp only [actS, actM, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, N.row, one_smul]
    rw [h]
    exact actM_psd N (fun y => (hu y).top) x

theorem Steps.add {r : ℕ} {B B' : ℝ} {p q : ℕ → Mat 2} (hp : Steps r B p) (hq : Steps r B' q)
    {t : ℝ} (ht : 0 ≤ t) : Steps r (B + t * B') fun m => p m + t • q m := by
  refine ⟨by simp [hp.zero, hq.zero], fun m => ?_, fun m hm => ?_, ?_⟩
  · have h : p (m + 1) + t • q (m + 1) - (p m + t • q m) =
        (p (m + 1) - p m) + t • (q (m + 1) - q m) := by rw [smul_sub]; abel
    rw [h]
    exact (hp.inc m).add ((hq.inc m).smul ht)
  · simp only [hp.rest m hm, hq.rest m hm]
  · have h : (B + t * B') • (1 : Mat 2) - (p r + t • q r) =
        (B • (1 : Mat 2) - p r) + t • (B' • (1 : Mat 2) - q r) := by
      rw [smul_sub, add_smul, mul_smul]; abel
    rw [h]
    exact hp.top.add (hq.top.smul ht)

theorem netQ_psd (β : ℝ) (v : Fin k → Site N → Vec 2) {r : ℕ} {B t : ℝ} (ht : 0 ≤ t)
    {u : Site N → ℕ → Mat 2} (hu : ∀ x, Steps r B (u x)) (m : ℕ) :
    (netQ N β v t u m).PosSemidef := by
  refine Matrix.PosSemidef.add ?_ (siteKer_psd N v fun x => (actS_steps N hu x).inc m)
  split_ifs
  · exact (timeKer_psd N β v).smul ht
  · exact Matrix.PosSemidef.zero

private lemma mass_pos (c : FiniteLevels) {j : ℕ} (hj : j ≤ c.r) : 0 < mass c j := by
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

/-- The slope as a conjugation of the pair mass. -/
private lemma slopeAt_eq (c : FiniteLevels) [NeZero k] (Q : ℕ → Mat k) (x : Site N) {j : ℕ}
    (hj : j ≠ 0) : slopeAt N c v Q x j = (rowsOf fun i => v i x).conjTranspose *
      pairMass c Q (min j c.r) * rowsOf fun i => v i x := by
  ext a b
  rw [slopeAt, ite_eq_right hj]
  simp only [Matrix.sum_apply, Matrix.smul_apply, ovl, outer, Matrix.of_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, rowsOf, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring

private lemma pairMass_total (C : CascadeRecursion) (c : FiniteLevels) (hc : 1 ≤ c.r) [NeZero k]
    (Q : ℕ → Mat k) : ∑ i, ∑ i', pairMass c Q c.r i i' = 1 := by
  have := replicaLaw_prob c Q
  have hm := mass_pos c (le_refl c.r)
  have hmeas : ∀ p : Joint c k × Joint c k → Prop,
      MeasurableSet {s : ℕ → Joint c k | p (s 0, s 1)} := fun p =>
    (Set.to_countable {z | p z}).measurableSet.preimage
      ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
  let f : (ℕ → Joint c k) → Fin k × Fin k := fun s => ((s 0).2, (s 1).2)
  have hf : Measurable f := (measurable_snd.comp (measurable_pi_apply 0)).prodMk
    (measurable_snd.comp (measurable_pi_apply 1))
  let A : Set (ℕ → Joint c k) := {s | (c.meet (s 0).1 (s 1).1 : ℕ) = c.r}
  have hA : MeasurableSet A := hmeas fun z => (c.meet z.1.1 z.2.1 : ℕ) = c.r
  have h1 : ∑ p : Fin k × Fin k, ((replicaLaw c Q).restrict A).real (f ⁻¹' {p}) =
      ((replicaLaw c Q).restrict A).real (f ⁻¹' (Finset.univ : Finset (Fin k × Fin k))) :=
    sum_measureReal_preimage_singleton _ fun p _ => hf (measurableSet_singleton p)
  have h2 : ((replicaLaw c Q).restrict A).real (f ⁻¹' (Finset.univ : Finset (Fin k × Fin k))) =
      mass c c.r := by
    rw [Finset.coe_univ, Set.preimage_univ, measureReal_restrict_apply MeasurableSet.univ,
      Set.univ_inter]
    exact meet_prob c C hc Q le_rfl
  have h3 : ∀ i i', pairMass c Q c.r i i' =
      ((replicaLaw c Q).restrict A).real (f ⁻¹' {(i, i')}) / mass c c.r := fun i i' => by
    rw [measureReal_restrict_apply (hf (measurableSet_singleton _))]
    simp only [pairMass, Matrix.of_apply]
    congr 2
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      Prod.mk.injEq, f, A]
    tauto
  simp only [h3, ← Finset.sum_div]
  rw [← Fintype.sum_prod_type (f := fun p : Fin k × Fin k =>
    ((replicaLaw c Q).restrict A).real (f ⁻¹' {p})), h1, h2, div_self hm.ne']

theorem slope_steps (C : CascadeRecursion) (c : FiniteLevels) (hc : 1 ≤ c.r) [NeZero k]
    (hv : ∀ i x, v i x ∈ spinPairs) {Q : ℕ → Mat k} (hQ : ∀ m, (Q m).PosSemidef) (x : Site N) :
    Steps c.r 2 (slopeAt N c v Q x) := by
  obtain ⟨ho, hi⟩ := pairMass_order c C hc hQ
  have hmono : ∀ j, 1 ≤ j → j ≤ c.r → (pairMass c Q j).PosSemidef := by
    intro j h1
    induction j, h1 using Nat.le_induction with
    | base => exact fun _ => ho
    | succ j h1 ih =>
      intro h2
      have := (hi j h1 (by omega)).add (ih (by omega))
      rwa [sub_add_cancel] at this
  refine ⟨by simp [slopeAt], fun m => ?_, fun m hm => ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos m with h | h
    · subst h
      have h0 : slopeAt N c v Q x 0 = 0 := by simp [slopeAt]
      rw [h0, sub_zero, slopeAt_eq N c Q x (by omega), min_eq_left (by omega)]
      exact ho.conjTranspose_mul_mul_same _
    · rw [slopeAt_eq N c Q x (by omega), slopeAt_eq N c Q x (by omega)]
      rcases lt_or_ge m c.r with h1 | h1
      · rw [min_eq_left (by omega), min_eq_left (by omega), ← Matrix.sub_mul, ← Matrix.mul_sub]
        exact (hi m h h1).conjTranspose_mul_mul_same _
      · rw [min_eq_right (by omega), min_eq_right (by omega), sub_self]
        exact Matrix.PosSemidef.zero
  · rw [slopeAt_eq N c Q x (by omega), slopeAt_eq N c Q x (by omega), min_eq_right hm, min_self]
  · have hr : c.r ≠ 0 := by omega
    have hP : (slopeAt N c v Q x c.r).PosSemidef := by
      rw [slopeAt_eq N c Q x hr, min_self]
      exact (hmono c.r hc le_rfl).conjTranspose_mul_mul_same _
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun e => ?_
    · exact Matrix.IsHermitian.sub (by simp [Matrix.IsHermitian, Matrix.conjTranspose_smul]) hP.1
    · let g : Fin k → ℝ := fun i => v i x 0 * e 0 + v i x 1 * e 1
      have hg : ∀ i, g i ^ 2 ≤ 2 * (e 0 ^ 2 + e 1 ^ 2) := fun i => by
        have h0 := spin_sq (hv i x) 0
        have h1 := spin_sq (hv i x) 1
        simp only [g]
        nlinarith [sq_nonneg (v i x 0 * e 1 - v i x 1 * e 0)]
      have h1 : star e ⬝ᵥ (((2 : ℝ) • (1 : Mat 2) - slopeAt N c v Q x c.r).mulVec e) =
          2 * (e 0 ^ 2 + e 1 ^ 2) - ∑ i, ∑ i', pairMass c Q c.r i i' * (g i * g i') := by
        have h2 : ∀ a b, slopeAt N c v Q x c.r a b =
            ∑ i, ∑ i', pairMass c Q c.r i i' * (v i x a * v i' x b) := fun a b => by
          rw [slopeAt, ite_eq_right hr]
          simp [Matrix.sum_apply, ovl, outer]
        have h3 : ∑ i, ∑ i', pairMass c Q c.r i i' * (g i * g i') =
            e 0 * e 0 * slopeAt N c v Q x c.r 0 0 + e 0 * e 1 * slopeAt N c v Q x c.r 0 1 +
              (e 1 * e 0 * slopeAt N c v Q x c.r 1 0 +
                e 1 * e 1 * slopeAt N c v Q x c.r 1 1) := by
          simp only [h2, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by
            simp only [g]; ring
        rw [h3]
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        norm_num
        ring
      rw [h1, sub_nonneg]
      have hpos : ∀ i i', 0 ≤ pairMass c Q c.r i i' := fun i i' =>
        div_nonneg measureReal_nonneg (mass_pos c le_rfl).le
      calc ∑ i, ∑ i', pairMass c Q c.r i i' * (g i * g i')
          ≤ ∑ i, ∑ i', pairMass c Q c.r i i' * (2 * (e 0 ^ 2 + e 1 ^ 2)) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' _ =>
              mul_le_mul_of_nonneg_left ?_ (hpos i i')
            nlinarith [hg i, hg i', sq_nonneg (g i - g i')]
        _ = 2 * (e 0 ^ 2 + e 1 ^ 2) := by
            simp only [← Finset.sum_mul]
            rw [pairMass_total C c hc Q, one_mul]

end SpinGlass.Aff
