module

public import SpinGlass.Proofs.AffSlope
public import SpinGlass.Proofs.AffFlow
public import SpinGlass.Proofs.LimSlope

/-! The conditional law of two states given that their replicas meet at depth `j` is a
nonnegative matrix which increases with `j`. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
namespace SpinGlass.Aff
variable (c : FiniteLevels) {k : ℕ} [NeZero k]

private lemma mass_pos_aux {j : ℕ} (hj : j ≤ c.r) : 0 < mass c j := by
  by_cases hzero : j = 0
  · subst j
    simpa [mass] using (times_spec c).pos
  · have hlt : j - 1 < c.r := by omega
    have hstep := (times_spec c).inc (j - 1) hlt
    have hs : j - 1 + 1 = j := by omega
    rw [hs] at hstep
    simpa only [mass, if_neg hzero] using sub_pos.mpr hstep

private lemma finite_integral_aux {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω => ∑ i ∈ s, f i ω) μ ∧
      (∫ ω, (∑ i ∈ s, f i ω) ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  revert hf
  induction s using Finset.induction_on with
  | empty =>
      intro hf
      simp
  | @insert i s hi ih =>
      intro hf
      have hfi : Integrable (f i) μ := hf i (by simp)
      have hfs : ∀ j ∈ s, Integrable (f j) μ := by
        intro j hj
        exact hf j (Finset.mem_insert.mpr (Or.inr hj))
      obtain ⟨hs, hsum⟩ := ih hfs
      constructor
      · refine (hfi.add hs).congr ?_
        filter_upwards [] with ω
        simp only [Pi.add_apply, Finset.sum_insert hi]
      · simp only [Finset.sum_insert hi]
        rw [integral_add hfi hs, hsum]

private lemma treeCov_pairMass_aux (Q δ : ℕ → Mat k) :
    (∫ s, treeCov c δ (s 0) (s 1) ∂replicaLaw c Q) =
      ∑ j ∈ Finset.range (c.r + 1),
        mass c j * dotM (tot δ j) (pairMass c Q j) := by
  classical
  let μ := replicaLaw c Q
  letI : IsProbabilityMeasure μ := replicaLaw_prob c Q
  let A (j : ℕ) (p q : Fin k) : Set (ℕ → Joint c k) :=
    {s | (c.meet (s 0).1 (s 1).1 : ℕ) = j ∧
      (s 0).2 = p ∧ (s 1).2 = q}
  have hA (j : ℕ) (p q : Fin k) : MeasurableSet (A j p q) := by
    let B : Set (Joint c k × Joint c k) :=
      {z | (c.meet z.1.1 z.2.1 : ℕ) = j ∧ z.1.2 = p ∧ z.2.2 = q}
    have hB : MeasurableSet B := (Set.to_countable B).measurableSet
    have hpair : Measurable (fun s : ℕ → Joint c k => (s 0, s 1)) :=
      (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
    exact hB.preimage hpair
  let F (j : ℕ) (p q : Fin k) (s : ℕ → Joint c k) : ℝ :=
    if s ∈ A j p q then tot δ j p q else 0
  have hFI (j : ℕ) (p q : Fin k) : Integrable (F j p q) μ := by
    refine ((integrable_const (tot δ j p q) :
      Integrable (fun _ : ℕ → Joint c k => tot δ j p q) μ).indicator
        (hA j p q)).congr ?_
    filter_upwards [] with s
    by_cases hs : s ∈ A j p q <;> simp [F, Set.indicator, hs]
  have hFint (j : ℕ) (p q : Fin k) :
      (∫ s, F j p q s ∂μ) = tot δ j p q * μ.real (A j p q) := by
    calc
      (∫ s, F j p q s ∂μ) =
          ∫ s, tot δ j p q *
            (A j p q).indicator (1 : (ℕ → Joint c k) → ℝ) s ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with s
        by_cases hs : s ∈ A j p q <;> simp [F, hs, Set.indicator]
      _ = tot δ j p q *
          ∫ s, (A j p q).indicator (1 : (ℕ → Joint c k) → ℝ) s ∂μ :=
        integral_const_mul _ _
      _ = tot δ j p q * μ.real (A j p q) := by
        rw [integral_indicator_one (hA j p q)]
  have hsumq (j : ℕ) (p : Fin k) (s : ℕ → Joint c k) :
      (∑ q : Fin k, F j p q s) =
        if (c.meet (s 0).1 (s 1).1 : ℕ) = j ∧ (s 0).2 = p then
          tot δ j p (s 1).2 else 0 := by
    by_cases hj : (c.meet (s 0).1 (s 1).1 : ℕ) = j
    · by_cases hp : (s 0).2 = p
      · simp [F, A, hj, hp]
      · simp [F, A, hj, hp]
    · simp [F, A, hj]
  have hsump (j : ℕ) (s : ℕ → Joint c k) :
      (∑ p : Fin k, ∑ q : Fin k, F j p q s) =
        if (c.meet (s 0).1 (s 1).1 : ℕ) = j then
          tot δ j (s 0).2 (s 1).2 else 0 := by
    simp_rw [hsumq]
    by_cases hj : (c.meet (s 0).1 (s 1).1 : ℕ) = j <;> simp [hj]
  have hpoint (s : ℕ → Joint c k) :
      treeCov c δ (s 0) (s 1) =
        ∑ j ∈ Finset.range (c.r + 1), ∑ p : Fin k, ∑ q : Fin k, F j p q s := by
    simp_rw [hsump]
    have hmem : (c.meet (s 0).1 (s 1).1 : ℕ) < c.r + 1 :=
      (c.meet (s 0).1 (s 1).1).isLt
    simp [treeCov, hmem]
  have hiq (j : ℕ) (p : Fin k) :=
    finite_integral_aux μ Finset.univ (F j p) (fun q _ => hFI j p q)
  have hip (j : ℕ) :=
    finite_integral_aux μ Finset.univ
      (fun p s => ∑ q : Fin k, F j p q s) (fun p _ => (hiq j p).1)
  have hij :=
    finite_integral_aux μ (Finset.range (c.r + 1))
      (fun j s => ∑ p : Fin k, ∑ q : Fin k, F j p q s)
      (fun j _ => (hip j).1)
  have hmass {j : ℕ} (hj : j ≤ c.r) (p q : Fin k) :
      mass c j * pairMass c Q j p q = μ.real (A j p q) := by
    change mass c j * (μ.real (A j p q) / mass c j) = μ.real (A j p q)
    field_simp [ne_of_gt (mass_pos_aux c hj)] <;> ring
  change (∫ s, treeCov c δ (s 0) (s 1) ∂μ) = _
  calc
    (∫ s, treeCov c δ (s 0) (s 1) ∂μ) =
        ∫ s, (∑ j ∈ Finset.range (c.r + 1),
          ∑ p : Fin k, ∑ q : Fin k, F j p q s) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with s
      exact hpoint s
    _ = ∑ j ∈ Finset.range (c.r + 1),
        ∫ s, (∑ p : Fin k, ∑ q : Fin k, F j p q s) ∂μ := hij.2
    _ = ∑ j ∈ Finset.range (c.r + 1),
        ∑ p : Fin k, ∑ q : Fin k, tot δ j p q * μ.real (A j p q) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [(hip j).2]
      apply Finset.sum_congr rfl
      intro p hp
      rw [(hiq j p).2]
      apply Finset.sum_congr rfl
      intro q hq
      exact hFint j p q
    _ = ∑ j ∈ Finset.range (c.r + 1),
        mass c j * dotM (tot δ j) (pairMass c Q j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjr : j ≤ c.r := by
        have := Finset.mem_range.mp hj
        omega
      simp only [dotM, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr rfl
      intro q hq
      rw [← hmass hjr p q]
      ring

private lemma pairMass_symm_aux (Q : ℕ → Mat k) (j : ℕ) (i i' : Fin k) :
    pairMass c Q j i i' = pairMass c Q j i' i := by
  classical
  let A (p q : Fin k) : Set (ℕ → Joint c k) :=
    {s | (c.meet (s 0).1 (s 1).1 : ℕ) = j ∧
      (s 0).2 = p ∧ (s 1).2 = q}
  have hA (p q : Fin k) : MeasurableSet (A p q) := by
    let B : Set (Joint c k × Joint c k) :=
      {z | (c.meet z.1.1 z.2.1 : ℕ) = j ∧
        z.1.2 = p ∧ z.2.2 = q}
    have hB : MeasurableSet B := (Set.to_countable B).measurableSet
    have hpair : Measurable (fun s : ℕ → Joint c k => (s 0, s 1)) :=
      (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
    exact hB.preimage hpair
  let T : (ℕ → Joint c k) → (ℕ → Joint c k) :=
    fun s l => s (Equiv.swap (0 : ℕ) 1 l)
  have hT : MeasurePreserving T (replicaLaw c Q) (replicaLaw c Q) :=
    replica_swap c Q 0 1
  have hpre : T ⁻¹' A i i' = A i' i := by
    ext s
    simp only [Set.mem_preimage, A, T, Set.mem_setOf_eq,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [meet_comm c (s 1).1 (s 0).1]
    tauto
  have hprob :
      (replicaLaw c Q) (A i i') = (replicaLaw c Q) (A i' i) := by
    calc
      (replicaLaw c Q) (A i i') =
          ((replicaLaw c Q).map T) (A i i') := by rw [hT.map_eq]
      _ = (replicaLaw c Q) (T ⁻¹' A i i') :=
        Measure.map_apply hT.measurable (hA i i')
      _ = (replicaLaw c Q) (A i' i) := by rw [hpre]
  change
    (replicaLaw c Q).real (A i i') / mass c j =
      (replicaLaw c Q).real (A i' i) / mass c j
  exact congrArg (fun a : ℝ => a / mass c j) (congrArg ENNReal.toReal hprob)

private lemma mom_symm_aux (ν : FiniteLaw k) (a : ℕ → ℝ) (Q : ℕ → Mat k)
    (L : ℕ) (h : Vec k → ℝ) (j : ℕ) (i i' : Fin k) :
    ν.mom a Q L h j i i' = ν.mom a Q L h j i' i := by
  have hfun :
      (fun x : Vec k => ν.mean a Q L h j x i * ν.mean a Q L h j x i') =
        (fun x : Vec k => ν.mean a Q L h j x i' * ν.mean a Q L h j x i) :=
    funext fun _ => mul_comm _ _
  exact congrArg
    (fun f : Vec k → ℝ =>
      pull a Q (stage a Q (ν.terminal h) L) f j 0 0) hfun

private lemma matrix_eq_zero_of_quadratic_aux (M : Mat k)
    (hsymm : ∀ p q, M p q = M q p)
    (h : ∀ x : Fin k → ℝ, (∑ p, ∑ q, x p * x q * M p q) = 0) :
    M = 0 := by
  classical
  have hdiag (p : Fin k) : M p p = 0 := by
    simpa [Pi.single_apply, mul_ite, ite_mul] using h (Pi.single p (1 : ℝ))
  ext p q
  have hpq := h (Pi.single p (1 : ℝ) + Pi.single q (1 : ℝ))
  simp [Pi.single_apply, add_mul, mul_add, Finset.sum_add_distrib,
    ite_mul, mul_ite] at hpq
  have hpp := hdiag p
  have hqq := hdiag q
  have hqp := hsymm q p
  change M p q = 0
  linarith

private def rankDirection_aux (m : ℕ) (x : Fin k → ℝ) (l : ℕ) : Mat k :=
  if l = m then outer (WithLp.toLp 2 x) (WithLp.toLp 2 x) else 0

private lemma tot_rankDirection_aux (m j : ℕ) (x : Fin k → ℝ) :
    tot (rankDirection_aux m x) j =
      if m < j then outer (WithLp.toLp 2 x) (WithLp.toLp 2 x) else 0 := by
  classical
  simp [tot, rankDirection_aux, Finset.mem_range]

private lemma dotM_smul_right_pair_aux (t : ℝ) (A B : Mat k) :
    dotM A (t • B) = t * dotM A B := by
  rw [dotM_comm_h4 A (t • B), dotM_smul_left_h4, dotM_comm_h4 B A]

private lemma dotM_sub_right_pair_aux (A B D : Mat k) :
    dotM A (B - D) = dotM A B - dotM A D := by
  rw [dotM_comm_h4 A (B - D), dotM_sub_left_h4,
    dotM_comm_h4 B A, dotM_comm_h4 D A]

private lemma quadratic_sum_aux (s : Finset ℕ) (D : ℕ → Mat k)
    (x : Fin k → ℝ) :
    (∑ p, ∑ q, x p * x q * (∑ j ∈ s, D j) p q) =
      ∑ j ∈ s, dotM (outer (WithLp.toLp 2 x) (WithLp.toLp 2 x)) (D j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [dotM]
  | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      change
        (∑ p, ∑ q, x p * x q * (D j p q + (∑ l ∈ s, D l) p q)) =
          dotM (outer (WithLp.toLp 2 x) (WithLp.toLp 2 x)) (D j) +
            ∑ l ∈ s, dotM (outer (WithLp.toLp 2 x) (WithLp.toLp 2 x)) (D l)
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [ih]
      rfl

private lemma tot_add_pair_aux (Q D : ℕ → Mat k) (j : ℕ) :
    tot (fun l => Q l + D l) j = tot Q j + tot D j := by
  simp only [tot, Finset.sum_add_distrib]

private lemma tot_sub_pair_aux (Q D : ℕ → Mat k) (j : ℕ) :
    tot (fun l => Q l - D l) j = tot Q j - tot D j := by
  simp only [tot, Finset.sum_sub_distrib]

private lemma tot_smul_pair_aux (a : ℝ) (D : ℕ → Mat k) (j : ℕ) :
    tot (fun l => a • D l) j = a • tot D j := by
  simp only [tot, Finset.smul_sum]

private lemma rankDirection_perturb_aux {Q : ℕ → Mat k}
    (hQ : ∀ l, (Q l).PosDef) {m : ℕ} (hm : m < c.r)
    (x : Fin k → ℝ) :
    ∃ κ : ℝ, 0 < κ ∧
      (∀ l, (κ • rankDirection_aux m x l).PosSemidef) ∧
      (∀ l, (Q l - κ • rankDirection_aux m x l).PosDef) ∧
      (∀ l, (Q l + κ • rankDirection_aux m x l).PosDef) := by
  classical
  let R : Mat k := outer (WithLp.toLp 2 x) (WithLp.toLp 2 x)
  obtain ⟨a, ha, hcoer⟩ := exists_coercive (hQ m)
  let b : ℝ := |dotM R R| + 1
  have hb : 0 < b := by
    dsimp only [b]
    positivity
  have hbR : dotM R R ≤ b ^ 2 := by
    have hle := le_abs_self (dotM R R)
    have hnonneg := abs_nonneg (dotM R R)
    dsimp only [b]
    nlinarith
  have hquad (y : Fin k → ℝ) :
      -(b * ∑ i, y i ^ 2) ≤ qform R y ∧
        qform R y ≤ b * ∑ i, y i ^ 2 :=
    abs_le.mp (abs_qform_le R (le_of_lt hb) hbR y)
  let κ : ℝ := a / (2 * (b + 1))
  have hden : 0 < 2 * (b + 1) := by positivity
  have hκ : 0 < κ := div_pos ha hden
  have hκeq : κ * (2 * (b + 1)) = a := by
    dsimp only [κ]
    exact div_mul_cancel₀ a (ne_of_gt hden)
  have hκb : κ * b ≤ a / 2 := by
    nlinarith
  have hκR : (κ • R).PosSemidef := by
    let v : Fin k → ℝ := fun p => Real.sqrt κ * x p
    have heq : κ • R = Matrix.vecMulVec v (star v) := by
      ext p q
      change κ * (x p * x q) = v p * star (v q)
      simp only [star_trivial]
      change κ * (x p * x q) =
        (Real.sqrt κ * x p) * (Real.sqrt κ * x q)
      calc
        κ * (x p * x q) =
            (Real.sqrt κ * Real.sqrt κ) * (x p * x q) := by
          rw [Real.mul_self_sqrt (le_of_lt hκ)]
        _ = (Real.sqrt κ * x p) * (Real.sqrt κ * x q) := by ring
    rw [heq]
    exact Matrix.posSemidef_vecMulVec_self_star v
  have hminus : (Q m - κ • R).PosDef := by
    refine posDef_of_qform ((hQ m).isHermitian.sub hκR.isHermitian)
      (c := a / 2) (by positivity) ?_
    intro y
    have hS : 0 ≤ ∑ i, y i ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hbase := hcoer y
    have hu := mul_le_mul_of_nonneg_left (hquad y).2 (le_of_lt hκ)
    have hv := mul_le_mul_of_nonneg_right hκb hS
    rw [qform_sub, qform_smul]
    nlinarith only [hbase, hu, hv]
  have hplus : (Q m + κ • R).PosDef := by
    refine posDef_of_qform ((hQ m).isHermitian.add hκR.isHermitian)
      (c := a / 2) (by positivity) ?_
    intro y
    have hS : 0 ≤ ∑ i, y i ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hbase := hcoer y
    have hu := mul_le_mul_of_nonneg_left (hquad y).1 (le_of_lt hκ)
    have hv := mul_le_mul_of_nonneg_right hκb hS
    rw [qform_add, qform_smul]
    nlinarith only [hbase, hu, hv]
  refine ⟨κ, hκ, ?_, ?_, ?_⟩
  · intro l
    by_cases hl : l = m
    · subst l
      simpa [rankDirection_aux, R] using hκR
    · simp only [rankDirection_aux, if_neg hl, smul_zero]
      exact Matrix.PosSemidef.zero
  · intro l
    by_cases hl : l = m
    · subst l
      simpa [rankDirection_aux, R] using hminus
    · simpa only [rankDirection_aux, if_neg hl, smul_zero, sub_zero] using hQ l
  · intro l
    by_cases hl : l = m
    · subst l
      simpa [rankDirection_aux, R] using hplus
    · simpa only [rankDirection_aux, if_neg hl, smul_zero, add_zero] using hQ l

private lemma rank_one_response_aux (C : CascadeRecursion) (hc : 1 ≤ c.r)
    {Q : ℕ → Mat k} (hQ : ∀ m, (Q m).PosDef) {m : ℕ} (hm : m < c.r)
    (x : Fin k → ℝ) :
    (∫ s, treeCov c (rankDirection_aux m x) (s 0) (s 1) ∂replicaLaw c Q) =
      ∑ j ∈ Finset.range (c.r + 1),
        mass c j * dotM (tot (rankDirection_aux m x) j)
          ((unitLaw k).mom (times c) Q c.r (diagField (tot Q c.r)) j) := by
  classical
  let D : ℕ → Mat k := rankDirection_aux m x
  let M : ℕ → Mat k :=
    (unitLaw k).mom (times c) Q c.r (diagField (tot Q c.r))
  let A : ℝ := ∫ s, treeCov c D (s 0) (s 1) ∂replicaLaw c Q
  let B : ℝ :=
    ∑ j ∈ Finset.range (c.r + 1), mass c j * dotM (tot D j) (M j)
  obtain ⟨κ, hκ, hκD, hminus, hplus⟩ :=
    rankDirection_perturb_aux c hQ hm x
  let Q₀ : ℕ → Mat k := fun l => Q l - κ • D l
  let Q₁ : ℕ → Mat k := fun l => Q l + κ • D l
  have h₀ : ∀ l, (Q₀ l).PosDef := hminus
  have h₁ : ∀ l, (Q₁ l).PosDef := hplus
  have hmid : segQ Q₀ Q₁ (1 / 2 : ℝ) = Q := by
    funext l
    ext p q
    change
      (1 - (1 / 2 : ℝ)) * (Q l p q - κ * D l p q) +
          (1 / 2 : ℝ) * (Q l p q + κ * D l p q) = Q l p q
    ring
  have hpath (h : ℝ) :
      segQ Q₀ Q₁ ((1 / 2 : ℝ) + h / 2) =
        fun l => Q l + h • (κ • D l) := by
    funext l
    ext p q
    change
      (1 - ((1 / 2 : ℝ) + h / 2)) * (Q l p q - κ * D l p q) +
          ((1 / 2 : ℝ) + h / 2) * (Q l p q + κ * D l p q) =
        Q l p q + h * (κ * D l p q)
    ring
  have hdtot (j : ℕ) :
      tot Q₁ j - tot Q₀ j = (2 * κ) • tot D j := by
    change
      tot (fun l => Q l + κ • D l) j -
          tot (fun l => Q l - κ • D l) j = (2 * κ) • tot D j
    simp only [tot_add_pair_aux, tot_sub_pair_aux, tot_smul_pair_aux]
    ext p q
    change
      (tot Q j p q + κ * tot D j p q) -
          (tot Q j p q - κ * tot D j p q) =
        (2 * κ) * tot D j p q
    ring
  have hB0 : mass c 0 * dotM (tot D 0) (M 0) = 0 := by
    simp [tot, dotM]
  have hBshift :
      B = ∑ i ∈ Finset.range c.r, mass c (i + 1) * dotM (tot D (i + 1)) (M (i + 1)) := by
    change
      (∑ j ∈ Finset.range (c.r + 1), mass c j * dotM (tot D j) (M j)) = _
    rw [Finset.sum_range_succ', hB0, add_zero]
  have hsum :
      (∑ i ∈ Finset.range c.r,
        (times c (i + 1) - times c i) *
          dotM (tot Q₁ (i + 1) - tot Q₀ (i + 1)) (M (i + 1))) =
        (2 * κ) * B := by
    rw [hBshift, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hdtot (i + 1), dotM_smul_left_h4]
    have hmass : times c (i + 1) - times c i = mass c (i + 1) := by
      simp [mass]
    rw [hmass]
    ring
  have hstart (R : ℕ → Mat k) :
      start c R = (unitLaw k).terminal (diagField (tot R c.r)) := by
    funext y
    exact (unit_terminal (tot R c.r) y).symm
  have hPhi (R : ℕ → Mat k) :
      Phi c R =
        climb (times c) R ((unitLaw k).terminal (diagField (tot R c.r))) c.r 0 0 := by
    rw [Phi_eq c C hc R, hstart R]
  let G : ℝ → ℝ := fun t => Phi c (segQ Q₀ Q₁ t)
  have hdG : HasDerivAt G (-κ * B) (1 / 2 : ℝ) := by
    have hd :=
      flow_slope (times_spec c) h₀ h₁ (t := (1 / 2 : ℝ)) (by
        constructor <;> norm_num)
    rw [hmid] at hd
    have hG :
        (fun t => climb (times c) (segQ Q₀ Q₁ t)
          ((unitLaw k).terminal (diagField (tot (segQ Q₀ Q₁ t) c.r))) c.r 0 0) = G := by
      funext t
      exact (hPhi (segQ Q₀ Q₁ t)).symm
    rw [hG] at hd
    change HasDerivAt G
      (-(∑ i ∈ Finset.range c.r,
        (times c (i + 1) - times c i) *
          dotM (tot Q₁ (i + 1) - tot Q₀ (i + 1)) (M (i + 1))) / 2)
      (1 / 2 : ℝ) at hd
    rw [hsum] at hd
    convert hd using 1 <;> ring
  have hdH :
      HasDerivAt (fun h : ℝ => Phi c (fun l => Q l + h • (κ • D l)))
        ((-κ * B) * (1 / 2 : ℝ)) 0 := by
    have hlin :
        HasDerivAt (fun h : ℝ => (1 / 2 : ℝ) + h / 2) (1 / 2 : ℝ) 0 := by
      simpa using
        (((hasDerivAt_id (0 : ℝ)).div_const (2 : ℝ)).const_add (1 / 2 : ℝ))
    have hdG' :
        HasDerivAt G (-κ * B) ((1 / 2 : ℝ) + (0 : ℝ) / 2) := by
      simpa only [zero_div, add_zero] using hdG
    have hd := hdG'.comp (0 : ℝ) hlin
    simpa only [Function.comp_def, G, hpath] using hd
  have htree (s t : Joint c k) :
      treeCov c (fun l => κ • D l) s t = κ * treeCov c D s t := by
    unfold treeCov
    rw [tot_smul_pair_aux]
    simp only [Matrix.smul_apply, smul_eq_mul]
  have htree0 (s t : Joint c k) :
      treeCov c (fun _ : ℕ => (0 : Mat k)) s t = 0 := by
    simp [treeCov, tot]
  have hright :=
    Phi_slope c (Q := Q) (δ := fun l => κ • D l) (ε := fun _ => 0)
      (fun l => (hQ l).posSemidef) hκD
      (fun _ => Matrix.PosSemidef.zero)
      (fun l => by simpa only [sub_zero] using (hQ l).posSemidef)
  have hright' :
      Tendsto
        (fun h : ℝ =>
          (Phi c (fun l => Q l + h • (κ • D l)) - Phi c Q) / h)
        (𝓝[>] 0) (𝓝 (-(κ * A) / 2)) := by
    simpa only [sub_zero, htree, htree0, integral_const_mul] using hright
  have hleft :
      Tendsto
        (fun h : ℝ =>
          (Phi c (fun l => Q l + h • (κ • D l)) - Phi c Q) / h)
        (𝓝[>] 0) (𝓝 ((-κ * B) * (1 / 2 : ℝ))) := by
    simpa only [zero_add, zero_smul, add_zero, smul_eq_mul,
      div_eq_mul_inv, mul_comm] using hdH.tendsto_slope_zero_right
  have heq : -(κ * A) / 2 = (-κ * B) * (1 / 2 : ℝ) :=
    tendsto_nhds_unique hright' hleft
  change A = B
  apply mul_left_cancel₀ (ne_of_gt hκ)
  nlinarith only [heq]

private lemma weighted_tail_quadratic_aux (C : CascadeRecursion) (hc : 1 ≤ c.r)
    {Q : ℕ → Mat k} (hQ : ∀ m, (Q m).PosDef) {m : ℕ} (hm : m < c.r)
    (x : Fin k → ℝ) :
    (∑ p, ∑ q, x p * x q *
      (∑ j ∈ Finset.range (c.r + 1),
        if m < j then
          mass c j •
            (pairMass c Q j -
              (unitLaw k).mom (times c) Q c.r (diagField (tot Q c.r)) j)
        else 0) p q) = 0 := by
  classical
  have heq := rank_one_response_aux c C hc hQ hm x
  rw [treeCov_pairMass_aux c Q (rankDirection_aux m x)] at heq
  rw [quadratic_sum_aux]
  calc
    _ =
        (∑ j ∈ Finset.range (c.r + 1),
          mass c j * dotM (tot (rankDirection_aux m x) j) (pairMass c Q j)) -
        ∑ j ∈ Finset.range (c.r + 1),
          mass c j * dotM (tot (rankDirection_aux m x) j)
            ((unitLaw k).mom (times c) Q c.r (diagField (tot Q c.r)) j) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases h : m < j
      · simp only [if_pos h, tot_rankDirection_aux,
          dotM_smul_right_pair_aux, dotM_sub_right_pair_aux, mul_sub]
      · simp [h, tot_rankDirection_aux, dotM]
    _ = 0 := sub_eq_zero.mpr heq

private lemma weighted_tail_eq_aux (C : CascadeRecursion) (hc : 1 ≤ c.r)
    {Q : ℕ → Mat k} (hQ : ∀ m, (Q m).PosDef) {m : ℕ} (hm : m < c.r) :
    (∑ j ∈ Finset.range (c.r + 1),
      if m < j then
        mass c j •
          (pairMass c Q j -
            (unitLaw k).mom (times c) Q c.r (diagField (tot Q c.r)) j)
      else 0) = 0 := by
  classical
  let D : ℕ → Mat k := fun l =>
    if m < l then
      mass c l •
        (pairMass c Q l -
          (unitLaw k).mom (times c) Q c.r (diagField (tot Q c.r)) l)
    else 0
  have hD (l : ℕ) (p q : Fin k) : D l p q = D l q p := by
    dsimp only [D]
    by_cases hl : m < l
    · simp only [if_pos hl]
      change
        mass c l *
            (pairMass c Q l p q -
              (unitLaw k).mom (times c) Q c.r (diagField (tot Q c.r)) l p q) =
          mass c l *
            (pairMass c Q l q p -
              (unitLaw k).mom (times c) Q c.r (diagField (tot Q c.r)) l q p)
      rw [pairMass_symm_aux c Q l p q,
        mom_symm_aux (unitLaw k) (times c) Q c.r
          (diagField (tot Q c.r)) l p q]
    · simp only [if_neg hl]
      rfl
  have hsum (s : Finset ℕ) (p q : Fin k) :
      (∑ l ∈ s, D l) p q = (∑ l ∈ s, D l) q p := by
    induction s using Finset.induction_on with
    | empty =>
        rfl
    | @insert l s hl ih =>
        simp only [Finset.sum_insert hl]
        change
          D l p q + (∑ a ∈ s, D a) p q =
            D l q p + (∑ a ∈ s, D a) q p
        rw [hD l p q, ih]
  apply matrix_eq_zero_of_quadratic_aux
  · intro p q
    change
      (∑ l ∈ Finset.range (c.r + 1), D l) p q =
        (∑ l ∈ Finset.range (c.r + 1), D l) q p
    exact hsum _ p q
  · intro x
    exact weighted_tail_quadratic_aux c C hc hQ hm x

/-- For definite covariances the masses are the moments of the recursion. -/
theorem pairMass_eq_mom (C : CascadeRecursion) (hc : 1 ≤ c.r) {Q : ℕ → Mat k}
    (hQ : ∀ m, (Q m).PosDef) {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ c.r) :
    pairMass c Q j = (unitLaw k).mom (times c) Q c.r (diagField (tot Q c.r)) j := by
  classical
  let D : ℕ → Mat k := fun l =>
    mass c l •
      (pairMass c Q l -
        (unitLaw k).mom (times c) Q c.r (diagField (tot Q c.r)) l)
  have htail (m : ℕ) (hm : m < c.r) :
      (∑ l ∈ Finset.range (c.r + 1), if m < l then D l else 0) = 0 := by
    simpa only [D] using weighted_tail_eq_aux c C hc hQ hm
  have hprev :
      (∑ l ∈ Finset.range (c.r + 1), if j - 1 < l then D l else 0) = 0 :=
    htail (j - 1) (by omega)
  have hnext :
      (∑ l ∈ Finset.range (c.r + 1), if j < l then D l else 0) = 0 := by
    by_cases hlt : j < c.r
    · exact htail j hlt
    · apply Finset.sum_eq_zero
      intro l hl
      have hlr := Finset.mem_range.mp hl
      have hnot : ¬j < l := by omega
      simp only [if_neg hnot]
  have hsingle :
      (∑ l ∈ Finset.range (c.r + 1), if l = j then D j else 0) = D j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hlj
      simp only [if_neg hlj]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (by omega))).elim
  have hsplit :
      (∑ l ∈ Finset.range (c.r + 1), if j - 1 < l then D l else 0) =
        D j + ∑ l ∈ Finset.range (c.r + 1), if j < l then D l else 0 := by
    calc
      (∑ l ∈ Finset.range (c.r + 1), if j - 1 < l then D l else 0) =
          ∑ l ∈ Finset.range (c.r + 1),
            ((if l = j then D j else 0) + (if j < l then D l else 0)) := by
        apply Finset.sum_congr rfl
        intro l _
        by_cases heq : l = j
        · subst l
          have hlt : j - 1 < j := by omega
          simp [hlt]
        · by_cases hlt : j < l
          · have hprevlt : j - 1 < l := by omega
            simp [heq, hlt, hprevlt]
          · have hprevnot : ¬j - 1 < l := by omega
            simp [heq, hlt, hprevnot]
      _ = D j + ∑ l ∈ Finset.range (c.r + 1), if j < l then D l else 0 := by
        rw [Finset.sum_add_distrib, hsingle]
  have hz :
      mass c j •
        (pairMass c Q j -
          (unitLaw k).mom (times c) Q c.r (diagField (tot Q c.r)) j) = 0 := by
    change D j = 0
    simpa only [hprev, hnext, add_zero] using hsplit.symm
  exact sub_eq_zero.mp
    ((smul_eq_zero.mp hz).resolve_left (ne_of_gt (mass_pos_aux c hj)))

private lemma pairMass_order_posDef_aux (C : CascadeRecursion) (hc : 1 ≤ c.r)
    {Q : ℕ → Mat k} (hQ : ∀ m, (Q m).PosDef) :
    (pairMass c Q 1).PosSemidef ∧
      ∀ j, 1 ≤ j → j < c.r →
        (pairMass c Q (j + 1) - pairMass c Q j).PosSemidef := by
  have hmom :=
    mom_increase (unitLaw k) (times_spec c) hQ (diagField (tot Q c.r))
  constructor
  · rw [pairMass_eq_mom c C hc hQ (j := 1) (by omega) hc]
    exact hmom.1 1 hc
  · intro j h1 hj
    rw [pairMass_eq_mom c C hc hQ (j := j + 1) (by omega) (by omega),
      pairMass_eq_mom c C hc hQ (j := j) h1 (by omega)]
    exact hmom.2 j hj

private lemma pairMass_nearQ_bound_aux {Q : ℕ → Mat k}
    (hQ : ∀ m, (Q m).PosSemidef) {j : ℕ} (hj : j ≤ c.r)
    (n : ℕ) (i i' : Fin k) :
    |pairMass c (nearQ Q n) j i i' - pairMass c Q j i i'| ≤
      100 * Real.exp (10 * (c.r : ℝ)) * Real.sqrt (eps n) / mass c j := by
  classical
  let A : Set (ℕ → Joint c k) :=
    {s | (c.meet (s 0).1 (s 1).1 : ℕ) = j ∧
      (s 0).2 = i ∧ (s 1).2 = i'}
  let B : Set (Joint c k × Joint c k) :=
    {p | (c.meet p.1.1 p.2.1 : ℕ) = j ∧
      p.1.2 = i ∧ p.2.2 = i'}
  have hB : MeasurableSet B := (Set.to_countable B).measurableSet
  have hpair : Measurable (fun s : ℕ → Joint c k => (s 0, s 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hA : MeasurableSet A := hB.preimage hpair
  let f : (Fin 2 → Joint c k) → ℝ := fun s =>
    if (c.meet (s 0).1 (s 1).1 : ℕ) = j ∧
      (s 0).2 = i ∧ (s 1).2 = i' then 1 else 0
  have hf (s : Fin 2 → Joint c k) : |f s| ≤ 1 := by
    dsimp [f]
    split_ifs <;> norm_num
  have hint (R : ℕ → Mat k) :
      (∫ s, f (fun b => s b) ∂replicaLaw c R) =
        (replicaLaw c R).real A := by
    calc
      (∫ s, f (fun b => s b) ∂replicaLaw c R) =
          ∫ s, A.indicator (1 : (ℕ → Joint c k) → ℝ) s ∂replicaLaw c R := by
        apply integral_congr_ae
        filter_upwards [] with s
        simp [f, A, Set.indicator]
      _ = (replicaLaw c R).real A := integral_indicator_one hA
  have hV (p : Fin k) :
      tot (fun _ : ℕ => (1 : Mat k)) c.r p p ≤ (c.r : ℝ) := by
    simp [tot, Finset.sum_apply]
  have hchange :=
    pair_change c (Q := Q) (δ := fun _ : ℕ => (1 : Mat k))
      hQ (fun _ => Matrix.PosSemidef.one) hV
      (le_of_lt (eps_pos n)) (le_of_lt (eps_lt n)) hf
  rw [hint, hint] at hchange
  change
    |(replicaLaw c (nearQ Q n)).real A / mass c j -
      (replicaLaw c Q).real A / mass c j| ≤ _
  rw [← sub_div, abs_div, abs_of_pos (mass_pos_aux c hj)]
  exact div_le_div_of_nonneg_right hchange (le_of_lt (mass_pos_aux c hj))

private lemma pairMass_nearQ_tendsto_aux {Q : ℕ → Mat k}
    (hQ : ∀ m, (Q m).PosSemidef) {j : ℕ} (hj : j ≤ c.r) :
    Tendsto (fun n => pairMass c (nearQ Q n) j) atTop
      (𝓝 (pairMass c Q j)) := by
  refine tendsto_pi_nhds.2 fun i => ?_
  refine tendsto_pi_nhds.2 fun i' => ?_
  have hs :
      Tendsto (fun n : ℕ => Real.sqrt (eps n)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto (0 : ℝ)).comp eps_tendsto
  have hb :
      Tendsto
        (fun n : ℕ =>
          100 * Real.exp (10 * (c.r : ℝ)) * Real.sqrt (eps n) / mass c j)
        atTop (𝓝 (0 : ℝ)) := by
    have hh := hs.const_mul (100 * Real.exp (10 * (c.r : ℝ)))
    simpa only [mul_zero, zero_div] using hh.div_const (mass c j)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he :
      ∀ᶠ n : ℕ in atTop,
        100 * Real.exp (10 * (c.r : ℝ)) * Real.sqrt (eps n) / mass c j < ε :=
    (tendsto_order.mp hb).2 ε hε
  filter_upwards [he] with n hn
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (pairMass_nearQ_bound_aux c hQ hj n i i') hn

theorem pairMass_order (C : CascadeRecursion) (hc : 1 ≤ c.r) {Q : ℕ → Mat k}
    (hQ : ∀ m, (Q m).PosSemidef) :
    (pairMass c Q 1).PosSemidef ∧
      ∀ j, 1 ≤ j → j < c.r → (pairMass c Q (j + 1) - pairMass c Q j).PosSemidef := by
  have hp (n : ℕ) :=
    pairMass_order_posDef_aux c C hc (fun m => nearQ_posDef hQ n m)
  have hl (j : ℕ) (hj : j ≤ c.r) :
      Tendsto (fun n => pairMass c (nearQ Q n) j) atTop
        (𝓝 (pairMass c Q j)) :=
    pairMass_nearQ_tendsto_aux c hQ hj
  constructor
  · exact posSemidef_of_tendsto (hl 1 hc) (fun n => (hp n).1)
  · intro j h1 hj
    exact posSemidef_of_tendsto
      ((hl (j + 1) (by omega)).sub (hl j (by omega)))
      (fun n => (hp n).2 j h1 hj)

end SpinGlass.Aff
