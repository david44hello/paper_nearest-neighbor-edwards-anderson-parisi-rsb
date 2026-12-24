-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import OAI.Probability.SphericalField.Positivity.JointLaw

/-! A complex Hermitian Gram array whose trace part and modulus satisfy the
Ghirlanda--Guerra identities has no skew part. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open OAI.SphericalPerceptron
namespace SpinGlass.Aff

/-- For `z = (c, w)` the pair `c / 2`, `|c + i w|² / 4`. -/
def skewPair (z : ℝ × ℝ) : ℝ × ℝ := (z.1 / 2, (z.1 ^ 2 + z.2 ^ 2) / 4)

/-- In a tournament on `2^m` points there are `m` points in transitive order. -/
theorem exists_chain (s : ℕ → ℕ → Prop) (m : ℕ) (A : Finset ℕ) (hA : 2 ^ m ≤ A.card)
    (hs : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → s a b ∨ s b a) :
    ∃ e : Fin m → ℕ, Function.Injective e ∧ (∀ i, e i ∈ A) ∧ ∀ i j, i < j → s (e i) (e j) := by
  classical
  induction m generalizing A with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ m ih =>
    obtain ⟨a, ha⟩ : A.Nonempty := Finset.card_pos.1 (lt_of_lt_of_le (by positivity) hA)
    let O := (A.erase a).filter fun b => s a b
    let I := (A.erase a).filter fun b => ¬s a b
    have hcard : O.card + I.card = A.card - 1 := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem ha]
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    have hO : ∀ b ∈ O, b ∈ A ∧ b ≠ a ∧ s a b := fun b hb => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hb
      exact ⟨Finset.mem_of_mem_erase h1, Finset.ne_of_mem_erase h1, h2⟩
    have hI : ∀ b ∈ I, b ∈ A ∧ b ≠ a ∧ s b a := fun b hb => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hb
      have h3 := Finset.mem_of_mem_erase h1
      have h4 := Finset.ne_of_mem_erase h1
      exact ⟨h3, h4, (hs a ha b h3 h4.symm).resolve_left h2⟩
    have hpos : 0 < 2 ^ m := by positivity
    rcases (by omega : 2 ^ m ≤ O.card ∨ 2 ^ m ≤ I.card) with h | h
    · obtain ⟨e, he, hm, hlt⟩ := ih O h fun x hx y hy => hs x (hO x hx).1 y (hO y hy).1
      refine ⟨Fin.cons a e, ?_, ?_, ?_⟩
      · exact Fin.cons_injective_iff.2 ⟨fun ⟨i, hi⟩ => (hO _ (hm i)).2.1 hi, he⟩
      · refine Fin.cases ha fun i => ?_
        simpa using (hO _ (hm i)).1
      · intro i j hij
        induction j using Fin.cases with
        | zero => exact absurd hij (Fin.not_lt_zero i)
        | succ j =>
          induction i using Fin.cases with
          | zero => simpa using (hO _ (hm j)).2.2
          | succ i => simpa using hlt i j (Fin.succ_lt_succ_iff.1 hij)
    · obtain ⟨e, he, hm, hlt⟩ := ih I h fun x hx y hy => hs x (hI x hx).1 y (hI y hy).1
      refine ⟨Fin.snoc e a, ?_, ?_, ?_⟩
      · exact Fin.snoc_injective_iff.2 ⟨he, fun ⟨i, hi⟩ => (hI _ (hm i)).2.1 hi⟩
      · refine Fin.lastCases (by simpa using ha) fun i => ?_
        simpa using (hI _ (hm i)).1
      · intro i j hij
        induction i using Fin.lastCases with
        | last => exact absurd hij (Fin.le_last j).not_gt
        | cast i =>
          induction j using Fin.lastCases with
          | last => simpa using (hI _ (hm i)).2.2
          | cast j => simpa using hlt i j (Fin.castSucc_lt_castSucc_iff.1 hij)

private theorem clique_measurable {t : Set (ℝ × ℝ)} (ht : MeasurableSet t) (n : ℕ) :
    MeasurableSet {Q : PairedOverlapArray | ∀ a b, a < n → b < n → a ≠ b → Q a b ∈ t} := by
  have h : {Q : PairedOverlapArray | ∀ a b, a < n → b < n → a ≠ b → Q a b ∈ t} =
      ⋂ a, ⋂ b, ⋂ (_ : a < n), ⋂ (_ : b < n), ⋂ (_ : a ≠ b), {Q | Q a b ∈ t} := by
    ext Q; simp
  rw [h]
  refine .iInter fun a => .iInter fun b => .iInter fun _ => .iInter fun _ => .iInter fun _ => ?_
  exact ((measurable_pi_apply b).comp (measurable_pi_apply a)) ht

/-- Any window which contains one pair with positive probability contains with positive
probability all pairs among `n` replicas. -/
theorem clique_pos {ν : Measure PairedOverlapArray} [IsProbabilityMeasure ν]
    (hGG : JointGhirlandaGuerra ν) (hsym : ∀ᵐ Q ∂ν, ∀ a b, Q b a = Q a b) {t : Set (ℝ × ℝ)}
    (ht : MeasurableSet t) (hpos : 0 < ν.real {Q | Q 0 1 ∈ t}) (n : ℕ) :
    0 < ν.real {Q | ∀ a b, a < n → b < n → a ≠ b → Q a b ∈ t} := by
  classical
  let E : ℕ → Set PairedOverlapArray := fun n => {Q | ∀ a b, a < n → b < n → a ≠ b → Q a b ∈ t}
  set u := ν.real {Q | Q 0 1 ∈ t} with hu
  have hsmall : ∀ n ≤ 1, 0 < ν.real (E n) := fun n hn => by
    have h : E n = Set.univ := Set.eq_univ_of_forall fun Q a b ha hb hab => by omega
    rw [h]; simp
  have htwo : 0 < ν.real (E 2) := by
    have h : ν.real (E 2) = u := by
      refine measureReal_congr ?_
      filter_upwards [hsym] with Q hQ
      refine propext ⟨fun h => h 0 1 (by norm_num) (by norm_num) (by norm_num), fun h a b ha hb hab => ?_⟩
      have h0 : Q 0 1 ∈ t := h
      interval_cases a <;> interval_cases b <;> first | exact absurd rfl hab | exact h0 | skip
      rw [hQ 0 1]
      exact h0
    rw [h]; exact hpos
  have hstep : ∀ n, 2 ≤ n → 0 < ν.real (E n) → 0 < ν.real (E (n + 1)) := fun n hn hp => by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    let s : Set (PairedOverlapBlock n) := {B | ∀ a b : Fin n, a ≠ b → B a b ∈ t}
    have hs : MeasurableSet s := by
      have h : s = ⋂ a : Fin n, ⋂ b : Fin n, ⋂ (_ : a ≠ b), {B | B a b ∈ t} := by ext B; simp [s]
      rw [h]
      refine .iInter fun a => .iInter fun b => .iInter fun _ => ?_
      exact ((measurable_pi_apply b).comp (measurable_pi_apply a)) ht
    have hE : pairedBlock n ⁻¹' s = E n := by
      ext Q
      refine ⟨fun h a b ha hb hab => h ⟨a, ha⟩ ⟨b, hb⟩ fun h' => hab (congrArg Fin.val h'),
        fun h a b hab => h a b a.2 b.2 fun h' => hab (Fin.ext h')⟩
    have hT : ∀ i : Fin n, MeasurableSet {Q : PairedOverlapArray | Q i n ∈ t} := fun i =>
      ((measurable_pi_apply n).comp (measurable_pi_apply (i : ℕ))) ht
    have hrow : ∀ i : Fin n, ν.real (E n ∩ {Q | Q i n ∈ t}) = ν.real (E n) * (u + (n - 1)) / n :=
      fun i => by
        have h := hGG n hn i s hs t ht
        rw [hE] at h
        have h1 : ∀ j ∈ Finset.univ.erase i, ν.real (E n ∩ {Q | Q i j ∈ t}) = ν.real (E n) :=
          fun j hj => by
            congr 1
            refine Set.inter_eq_left.2 fun Q hQ => ?_
            exact hQ i j i.2 j.2 fun h' => Finset.ne_of_mem_erase hj (Fin.ext h'.symm)
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one,
          ← hu] at h
        rw [h]; ring
    have hbad : ∀ i : Fin n, ν.real (E n \ {Q | Q i n ∈ t}) = ν.real (E n) * (1 - u) / n := fun i => by
      have h := measureReal_inter_add_sdiff (μ := ν) (s := E n) (hT i)
      rw [hrow i] at h
      have h2 : ν.real (E n \ {Q | Q i n ∈ t}) = ν.real (E n) - ν.real (E n) * (u + (n - 1)) / n := by
        linarith
      rw [h2]; field_simp; ring
    have hunion : ν.real (E n) - ∑ i : Fin n, ν.real (E n \ {Q | Q i n ∈ t}) ≤
        ν.real (E n ∩ ⋂ i : Fin n, {Q | Q i n ∈ t}) := by
      have h1 : E n ⊆ (E n ∩ ⋂ i : Fin n, {Q | Q i n ∈ t}) ∪ ⋃ i : Fin n, E n \ {Q | Q i n ∈ t} :=
        fun Q hQ => by
          by_cases h : ∀ i : Fin n, Q i n ∈ t
          · exact Or.inl ⟨hQ, Set.mem_iInter.2 h⟩
          · push Not at h
            obtain ⟨i, hi⟩ := h
            exact Or.inr (Set.mem_iUnion.2 ⟨i, hQ, hi⟩)
      have h2 := (measureReal_mono h1 (measure_ne_top ν _)).trans (measureReal_union_le _ _)
      have h3 := measureReal_iUnion_fintype_le (μ := ν) fun i : Fin n => E n \ {Q | Q i n ∈ t}
      linarith
    simp only [hbad, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hunion
    have h4 : ν.real (E n) - n * (ν.real (E n) * (1 - u) / n) = u * ν.real (E n) := by
      field_simp; ring
    rw [h4] at hunion
    refine lt_of_lt_of_le (mul_pos hpos hp) (hunion.trans ?_)
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hsym] with Q hQ h a b ha hb hab
    obtain ⟨h5, h6⟩ := h
    have h6' : ∀ i : Fin n, Q i n ∈ t := Set.mem_iInter.1 h6
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha' | rfl
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hb with hb' | rfl
      · exact h5 a b ha' hb' hab
      · exact h6' ⟨a, ha'⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hb with hb' | rfl
      · rw [hQ b a]; exact h6' ⟨b, hb'⟩
      · exact absurd rfl hab
  rcases Nat.lt_or_ge n 2 with h | h
  · exact hsmall n (by omega)
  · induction n, h using Nat.le_induction with
    | base => exact htwo
    | succ n hn ih => exact hstep n hn ih

/-- The four unit vectors. -/
private def vx : Fin 4 → ℝ := ![1, 0, -1, 0]
private def vy : Fin 4 → ℝ := ![0, -1, 0, 1]

/-- The upper bound of one term. -/
private def cap (c₀ w₀ : ℝ) (p q : Fin 4) : ℝ :=
  (if p < q then vx p * vy q - vy p * vx q else if q < p then -(vx p * vy q - vy p * vx q) else 0) *
      w₀ + |vx p * vy q - vy p * vx q| * (w₀ / 16) +
    (vx p * vx q + vy p * vy q) * c₀ + |vx p * vx q + vy p * vy q| * (w₀ / 16)

private theorem cap_sum (c₀ w₀ : ℝ) : ∑ p, ∑ q, cap c₀ w₀ p q = -3 * w₀ := by
  have h01 : (0 : Fin 4) < 1 := by decide
  have h02 : (0 : Fin 4) < 2 := by decide
  have h03 : (0 : Fin 4) < 3 := by decide
  have h12 : (1 : Fin 4) < 2 := by decide
  have h13 : (1 : Fin 4) < 3 := by decide
  have h23 : (2 : Fin 4) < 3 := by decide
  simp only [Fin.sum_univ_four, cap, h01, h02, h03, h12, h13, h23, h01.not_gt, h02.not_gt, h03.not_gt,
    h12.not_gt, h13.not_gt, h23.not_gt, lt_self_iff_false, if_true, if_false]
  simp [vx, vy]
  ring

private theorem sum_points {n m : ℕ} (e : Fin m → ℕ) (he : ∀ i, e i < n) (u : Fin m → ℝ)
    (F : ℕ → ℝ) : ∑ a : Fin n, (∑ i, if e i = a then u i else 0) * F a = ∑ i, u i * F (e i) := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (⟨e i, he i⟩ : Fin n)]
  · simp
  · intro b _ hb
    rw [if_neg fun h => hb (Fin.ext h.symm), zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- A finite Hermitian Gram matrix with nearly constant trace part `c₀` and nearly constant
modulus `w₀` of the skew part off the diagonal must be small. -/
theorem no_large_window {n g : ℕ} {c w : ℕ → ℕ → ℝ} {c₀ w₀ : ℝ} (hw₀ : 0 < w₀)
    (hg : 8 / w₀ < g) (hn : 2 ^ (4 * g) ≤ n)
    (hanti : ∀ a b, w b a = -w a b) (hdiag : ∀ a, |c a a| ≤ 2) (hc₀ : |c₀| ≤ 2)
    (hc : ∀ a b, a < n → b < n → a ≠ b → |c a b - c₀| ≤ w₀ / 16)
    (hw : ∀ a b, a < n → b < n → a ≠ b → |(|w a b|) - w₀| ≤ w₀ / 16)
    (hpsd : ∀ x y : Fin n → ℝ, 0 ≤ ∑ a : Fin n, ∑ b : Fin n,
      (c a b * (x a * x b + y a * y b) + w a b * (x a * y b - y a * x b))) : False := by
  have hg0 : (0 : ℝ) < g := lt_trans (by positivity) hg
  have hgw : 8 < g * w₀ := by rwa [div_lt_iff₀ hw₀] at hg
  obtain ⟨e, hinj, hmem, hord⟩ := exists_chain (fun a b => 0 < w a b) (4 * g) (Finset.range n)
    (by simpa using hn) fun a ha b hb hab => by
      have h1 := (abs_le.1 (hw a b (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) hab)).1
      have h2 : 0 < |w a b| := by linarith
      rcases lt_or_gt_of_ne (abs_pos.1 h2) with h3 | h3
      · exact Or.inr (by rw [hanti a b]; linarith)
      · exact Or.inl h3
  have hlt : ∀ i, e i < n := fun i => Finset.mem_range.1 (hmem i)
  let E : Fin 4 × Fin g → ℕ := fun z => e (finProdFinEquiv z)
  have hE : ∀ z, E z < n := fun z => hlt _
  have hEinj : ∀ z z', z ≠ z' → E z ≠ E z' := fun z z' h h' => h (finProdFinEquiv.injective (hinj h'))
  have hEpos : ∀ z z' : Fin 4 × Fin g, z.1 < z'.1 → 0 < w (E z) (E z') := fun z z' h => by
    refine hord _ _ (Fin.lt_def.2 ?_)
    simp only [finProdFinEquiv_apply_val]
    have h1 : (z.1 : ℕ) + 1 ≤ z'.1 := h
    have h2 := z.2.2
    calc (z.2 : ℕ) + g * z.1 < g + g * z.1 := by omega
      _ = g * (z.1 + 1) := by ring
      _ ≤ g * z'.1 := Nat.mul_le_mul_left g h1
      _ ≤ z'.2 + g * z'.1 := Nat.le_add_left _ _
  -- the form at the chain
  let x : Fin n → ℝ := fun a => ∑ i, if e i = a then vx (finProdFinEquiv.symm i).1 else 0
  let y : Fin n → ℝ := fun a => ∑ i, if e i = a then vy (finProdFinEquiv.symm i).1 else 0
  have key : ∀ (K : ℕ → ℕ → ℝ) (u v : Fin 4 → ℝ),
      ∑ a : Fin n, ∑ b : Fin n, (∑ i, if e i = a then u (finProdFinEquiv.symm i).1 else 0) *
        ((∑ i, if e i = b then v (finProdFinEquiv.symm i).1 else 0) * K a b) =
      ∑ z : Fin 4 × Fin g, ∑ z' : Fin 4 × Fin g, u z.1 * (v z'.1 * K (E z) (E z')) := fun K u v => by
    simp only [← Finset.mul_sum]
    rw [sum_points e hlt (fun i => u (finProdFinEquiv.symm i).1)
      fun a => ∑ b : Fin n, (∑ i, if e i = b then v (finProdFinEquiv.symm i).1 else 0) * K a b]
    rw [← finProdFinEquiv.sum_comp]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Equiv.symm_apply_apply,
      sum_points e hlt (fun i => v (finProdFinEquiv.symm i).1) fun b => K (e (finProdFinEquiv z)) b,
      ← finProdFinEquiv.sum_comp]
    congr 1
    exact Finset.sum_congr rfl fun z' _ => by rw [Equiv.symm_apply_apply]
  have hform : 0 ≤ ∑ z : Fin 4 × Fin g, ∑ z' : Fin 4 × Fin g,
      (c (E z) (E z') * (vx z.1 * vx z'.1 + vy z.1 * vy z'.1) +
        w (E z) (E z') * (vx z.1 * vy z'.1 - vy z.1 * vx z'.1)) := by
    refine (hpsd x y).trans (le_of_eq ?_)
    have h1 : ∀ a b : Fin n, c a b * (x a * x b + y a * y b) + w a b * (x a * y b - y a * x b) =
        x a * (x b * c a b) + y a * (y b * c a b) + x a * (y b * w a b) - y a * (x b * w a b) :=
      fun a b => by ring
    simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [x, y]
    rw [key c vx vx, key c vy vy, key w vx vy, key w vy vx]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => by ring
  have hterm : ∀ z z' : Fin 4 × Fin g,
      c (E z) (E z') * (vx z.1 * vx z'.1 + vy z.1 * vy z'.1) +
        w (E z) (E z') * (vx z.1 * vy z'.1 - vy z.1 * vx z'.1) ≤
      cap c₀ w₀ z.1 z'.1 + if z = z' then 4 else 0 := fun z z' => by
    set R := vx z.1 * vx z'.1 + vy z.1 * vy z'.1 with hR
    set I := vx z.1 * vy z'.1 - vy z.1 * vx z'.1 with hI
    have h1 : w (E z) (E z') * I ≤
        (if z.1 < z'.1 then I else if z'.1 < z.1 then -I else 0) * w₀ + |I| * (w₀ / 16) := by
      rcases lt_trichotomy z.1 z'.1 with h | h | h
      · rw [if_pos h]
        have h2 := hw _ _ (hE z) (hE z') (hEinj _ _ fun h' => h.ne (congrArg Prod.fst h'))
        rw [abs_of_pos (hEpos z z' h)] at h2
        have h3 : (w (E z) (E z') - w₀) * I ≤ |I| * (w₀ / 16) := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        linarith
      · have h2 : I = 0 := by rw [hI, h]; ring
        rw [h2, h]; simp
      · rw [if_neg h.not_gt, if_pos h]
        have h2 := hw _ _ (hE z') (hE z) (hEinj _ _ fun h' => h.ne (congrArg Prod.fst h'))
        rw [abs_of_pos (hEpos z' z h)] at h2
        have h3 : (w (E z') (E z) - w₀) * -I ≤ |I| * (w₀ / 16) := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul, abs_neg, mul_comm]
          exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        rw [hanti (E z') (E z)]
        linarith
    have h4 : c (E z) (E z') * R ≤ R * c₀ + |R| * (w₀ / 16) + if z = z' then 4 else 0 := by
      split_ifs with h
      · subst h
        have h5 : R = 1 := by
          rw [hR]
          have : ∀ p, vx p * vx p + vy p * vy p = 1 := fun p => by
            fin_cases p <;> simp [vx, vy]
          exact this _
        rw [h5, abs_one]
        have h6 := (abs_le.1 (hdiag (E z))).2
        have h7 := (abs_le.1 hc₀).1
        linarith
      · have h2 := hc _ _ (hE z) (hE z') (hEinj _ _ h)
        have h3 : (c (E z) (E z') - c₀) * R ≤ |R| * (w₀ / 16) := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        linarith
    rw [cap]
    linarith
  have htotal := hform.trans (Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun z' _ => hterm z z')
  have h1 : ∑ z : Fin 4 × Fin g, ∑ z' : Fin 4 × Fin g,
      (cap c₀ w₀ z.1 z'.1 + if z = z' then 4 else 0) = (g : ℝ) ^ 2 * (-3 * w₀) + 16 * g := by
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    rw [← cap_sum c₀ w₀, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    push_cast
    ring
  rw [h1] at htotal
  nlinarith

theorem skew_zero {μ : Measure PairedOverlapArray} [IsProbabilityMeasure μ]
    (hGG : JointGhirlandaGuerra (μ.map fun Q a b => skewPair (Q a b)))
    (hsym : ∀ᵐ Q ∂μ, ∀ a b, (Q b a).1 = (Q a b).1 ∧ (Q b a).2 = -(Q a b).2)
    (hbox : ∀ᵐ Q ∂μ, ∀ a b, |(Q a b).1| ≤ 2 ∧ |(Q a b).2| ≤ 2)
    (hpsd : ∀ᵐ Q ∂μ, ∀ (n : ℕ) (x y : Fin n → ℝ), 0 ≤ ∑ a : Fin n, ∑ b : Fin n,
      ((Q a b).1 * (x a * x b + y a * y b) + (Q a b).2 * (x a * y b - y a * x b))) :
    ∀ᵐ Q ∂μ, (Q 0 1).2 = 0 := by
  by_contra hcon
  have hpair : ∀ a b : ℕ, Measurable fun Q : PairedOverlapArray => Q a b := fun a b =>
    (measurable_pi_apply b).comp (measurable_pi_apply a)
  have hskew : Measurable skewPair := by unfold skewPair; fun_prop
  let Φ : PairedOverlapArray → PairedOverlapArray := fun Q a b => skewPair (Q a b)
  have hΦ : Measurable Φ := Measurable.of_eval fun a => Measurable.of_eval fun b =>
    hskew.comp (hpair a b)
  haveI : IsProbabilityMeasure (μ.map Φ) :=
    (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).mpr inferInstance
  -- a point of the support with nonzero skew part
  let ψ : PairedOverlapArray → ℝ × ℝ := fun Q => ((Q 0 1).1, |(Q 0 1).2|)
  have hψ : Measurable ψ := ((hpair 0 1).fst).prodMk ((hpair 0 1).snd.norm)
  have hsupp : ∀ᵐ Q ∂μ, ψ Q ∈ (μ.map ψ).support :=
    ae_of_ae_map hψ.aemeasurable Measure.support_mem_ae
  obtain ⟨Q₀, hQ₀, hQs, hQb⟩ := (Filter.not_eventually.1 hcon |>.and_eventually
    (hsupp.and hbox)).exists
  set c₀ := (Q₀ 0 1).1 with hc₀
  set w₀ := |(Q₀ 0 1).2| with hw₀
  have hw0 : 0 < w₀ := abs_pos.2 hQ₀
  set ε := w₀ / 16 with hε
  have hε0 : 0 < ε := by positivity
  let t : Set (ℝ × ℝ) := {z | |2 * z.1 - c₀| < ε ∧ |Real.sqrt (4 * z.2 - 4 * z.1 ^ 2) - w₀| < ε}
  have ht : MeasurableSet t := by
    have h1 : IsOpen {z : ℝ × ℝ | |2 * z.1 - c₀| < ε} := isOpen_lt (by fun_prop) continuous_const
    have h2 : IsOpen {z : ℝ × ℝ | |Real.sqrt (4 * z.2 - 4 * z.1 ^ 2) - w₀| < ε} :=
      isOpen_lt (by fun_prop) continuous_const
    exact (h1.inter h2).measurableSet
  let U : Set (ℝ × ℝ) := {z | |z.1 - c₀| < ε ∧ |z.2 - w₀| < ε}
  have hU : IsOpen U := by
    have h1 : IsOpen {z : ℝ × ℝ | |z.1 - c₀| < ε} := isOpen_lt (by fun_prop) continuous_const
    have h2 : IsOpen {z : ℝ × ℝ | |z.2 - w₀| < ε} := isOpen_lt (by fun_prop) continuous_const
    exact h1.inter h2
  have htz : ∀ z : ℝ × ℝ, skewPair z ∈ t ↔ |z.1 - c₀| < ε ∧ |(|z.2|) - w₀| < ε := fun z => by
    have h1 : 2 * (z.1 / 2) = z.1 := by ring
    have h2 : 4 * ((z.1 ^ 2 + z.2 ^ 2) / 4) - 4 * (z.1 / 2) ^ 2 = z.2 ^ 2 := by ring
    simp only [t, skewPair, Set.mem_setOf_eq, h1, h2, Real.sqrt_sq_eq_abs]
  have hpos : 0 < (μ.map Φ).real {Q | Q 0 1 ∈ t} := by
    have h1 : MeasurableSet {Q : PairedOverlapArray | Q 0 1 ∈ t} := hpair 0 1 ht
    have h2 : 0 < (μ.map ψ) U := by
      refine (Measure.mem_support_iff_forall _).1 hQs _ (hU.mem_nhds ?_)
      simp [U, ψ, ← hc₀, ← hw₀, hε0]
    rw [Measure.map_apply hψ hU.measurableSet] at h2
    rw [measureReal_def, Measure.map_apply hΦ h1]
    refine ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le h2 (measure_mono fun Q hQ => ?_)))
      (measure_ne_top _ _)
    exact (htz _).2 hQ
  have hsymΦ : ∀ᵐ Q ∂μ.map Φ, ∀ a b, Q b a = Q a b := by
    have hm : MeasurableSet {Q : PairedOverlapArray | ∀ a b, Q b a = Q a b} := by
      have h : {Q : PairedOverlapArray | ∀ a b, Q b a = Q a b} =
          ⋂ a, ⋂ b, {Q | Q b a = Q a b} := by ext Q; simp
      rw [h]
      exact .iInter fun a => .iInter fun b => measurableSet_eq_fun (hpair b a) (hpair a b)
    refine (ae_map_iff hΦ.aemeasurable hm).2 ?_
    filter_upwards [hsym] with Q hQ a b
    simp only [Φ, skewPair, (hQ a b).1, (hQ a b).2, neg_sq]
  obtain ⟨g, hg⟩ := exists_nat_gt (8 / w₀)
  have hcl := clique_pos hGG hsymΦ ht hpos (2 ^ (4 * g))
  have hex : ∃ Q : PairedOverlapArray, (∀ a b, a < 2 ^ (4 * g) → b < 2 ^ (4 * g) → a ≠ b →
      Φ Q a b ∈ t) ∧ (∀ a b, (Q b a).1 = (Q a b).1 ∧ (Q b a).2 = -(Q a b).2) ∧
      (∀ a b, |(Q a b).1| ≤ 2 ∧ |(Q a b).2| ≤ 2) ∧
      ∀ (n : ℕ) (x y : Fin n → ℝ), 0 ≤ ∑ a : Fin n, ∑ b : Fin n,
        ((Q a b).1 * (x a * x b + y a * y b) + (Q a b).2 * (x a * y b - y a * x b)) := by
    by_contra hno
    push Not at hno
    have h1 : ∀ᵐ Q ∂μ, Φ Q ∉ {Q : PairedOverlapArray | ∀ a b, a < 2 ^ (4 * g) → b < 2 ^ (4 * g) →
        a ≠ b → Q a b ∈ t} := by
      filter_upwards [hsym, hbox, hpsd] with Q h2 h3 h4 h5
      obtain ⟨n, x, y, h6⟩ := hno Q h5 h2 h3
      exact absurd (h4 n x y) (not_le.2 h6)
    have h2 : (μ.map Φ) {Q : PairedOverlapArray | ∀ a b, a < 2 ^ (4 * g) → b < 2 ^ (4 * g) →
        a ≠ b → Q a b ∈ t} = 0 := by
      rw [Measure.map_apply hΦ (clique_measurable ht _)]
      exact measure_eq_zero_iff_ae_notMem.2 h1
    rw [measureReal_def, h2] at hcl
    simp at hcl
  obtain ⟨Q, h1, h2, h3, h4⟩ := hex
  refine no_large_window (n := 2 ^ (4 * g)) (g := g) (c := fun a b => (Q a b).1)
    (w := fun a b => (Q a b).2) (c₀ := c₀) hw0 hg le_rfl (fun a b => (h2 a b).2)
    (fun a => (h3 a a).1) (hQb 0 1).1 (fun a b ha hb hab => ?_) (fun a b ha hb hab => ?_) (h4 _)
  · exact ((htz _).1 (h1 a b ha hb hab)).1.le
  · exact ((htz _).1 (h1 a b ha hb hab)).2.le

end SpinGlass.Aff
