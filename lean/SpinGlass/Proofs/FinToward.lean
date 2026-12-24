-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.FinDefs

/-! Measures with finitely many levels are dense. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass

private def levelPt (n : ℕ) (j : Fin (n + 1)) : Level :=
  ⟨(j.val : ℝ) / ((n : ℝ) + 1),
    div_nonneg (Nat.cast_nonneg _) (by positivity),
    (div_le_one (by positivity)).mpr (by
      have h : (j.val : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr j.isLt.le
      simpa using h)⟩

private lemma strictMono_levelPt (n : ℕ) : StrictMono (levelPt n) := by
  intro i j hij
  show ((levelPt n i : Level) : ℝ) < ((levelPt n j : Level) : ℝ)
  simp only [levelPt]
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (by positivity)

private def prefixSet (n : ℕ) (i : Fin (n + 2)) : Set Level :=
  if i.val = 0 then ∅ else {x : Level | (x : ℝ) ≤ (i.val : ℝ) / ((n : ℝ) + 1)}

private lemma prefixSet_zero (n : ℕ) : prefixSet n 0 = ∅ := by
  simp [prefixSet]

private lemma prefixSet_last (n : ℕ) : prefixSet n (Fin.last (n + 1)) = Set.univ := by
  unfold prefixSet
  rw [Fin.val_last, if_neg (Nat.succ_ne_zero n)]
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
  have hne : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [Nat.cast_add, Nat.cast_one, div_self hne]
  exact x.2.2

private lemma prefixSet_mono (n : ℕ) : Monotone (prefixSet n) := by
  intro i j hij
  unfold prefixSet
  split_ifs with hi hj
  · exact Set.Subset.rfl
  · exact Set.empty_subset _
  · exfalso
    have hval : i.val ≤ j.val := hij
    omega
  · intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    have hval : i.val ≤ j.val := hij
    have hle : (i.val : ℝ) ≤ (j.val : ℝ) := Nat.cast_le.mpr hval
    have hpos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    exact le_trans hx (div_le_div_of_nonneg_right hle hpos)

private lemma measurableSet_prefixSet (n : ℕ) (i : Fin (n + 2)) :
    MeasurableSet (prefixSet n i) := by
  unfold prefixSet
  split_ifs
  · exact MeasurableSet.empty
  · exact measurableSet_le measurable_subtype_coe measurable_const

private def cell (n : ℕ) (j : Fin (n + 1)) : Set Level :=
  prefixSet n j.succ \ prefixSet n j.castSucc

private lemma measurableSet_cell (n : ℕ) (j : Fin (n + 1)) : MeasurableSet (cell n j) :=
  (measurableSet_prefixSet n j.succ).diff (measurableSet_prefixSet n j.castSucc)

private lemma disjoint_cell (n : ℕ) {i j : Fin (n + 1)} (hij : i ≠ j) :
    Disjoint (cell n i) (cell n j) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  rcases lt_or_gt_of_ne hij with h | h
  · have hle : i.succ ≤ j.castSucc := by
      simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
      exact h
    exact hxj.2 (prefixSet_mono n hle hxi.1)
  · have hle : j.succ ≤ i.castSucc := by
      simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
      exact h
    exact hxi.2 (prefixSet_mono n hle hxj.1)

private lemma exists_mem_cell (n : ℕ) (x : Level) : ∃ j : Fin (n + 1), x ∈ cell n j := by
  have h : ∀ (k : ℕ) (hk : k ≤ n + 1), x ∈ prefixSet n ⟨k, Nat.lt_succ_of_le hk⟩ →
      ∃ j : Fin (n + 1), x ∈ cell n j := by
    intro k
    induction k with
    | zero =>
      intro _ hx
      exfalso
      have h0 : (⟨0, Nat.succ_pos _⟩ : Fin (n + 2)) = 0 := rfl
      rw [h0, prefixSet_zero] at hx
      exact hx
    | succ k ih =>
      intro hk hx
      by_cases hprev : x ∈ prefixSet n ⟨k, by omega⟩
      · exact ih (by omega) hprev
      · exact ⟨⟨k, by omega⟩, hx, hprev⟩
  exact h (n + 1) le_rfl (by
    have hlast : (⟨n + 1, Nat.lt_succ_self (n + 1)⟩ : Fin (n + 2)) = Fin.last (n + 1) := rfl
    rw [hlast, prefixSet_last]
    trivial)

private lemma dist_levelPt_le_of_mem_cell (n : ℕ) (j : Fin (n + 1)) {x : Level}
    (hx : x ∈ cell n j) : dist (levelPt n j) x ≤ 1 / ((n : ℝ) + 1) := by
  have hupper : (x : ℝ) ≤ (j.val : ℝ) / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by
    have h1 : x ∈ prefixSet n j.succ := hx.1
    unfold prefixSet at h1
    rw [Fin.val_succ, if_neg (Nat.succ_ne_zero j.val)] at h1
    simpa [Nat.cast_add, Nat.cast_one, add_div] using h1
  have hlower : (j.val : ℝ) / ((n : ℝ) + 1) ≤ (x : ℝ) := by
    by_cases hj : j.val = 0
    · rw [hj, Nat.cast_zero, zero_div]
      exact x.2.1
    · have h2 : x ∉ prefixSet n j.castSucc := hx.2
      unfold prefixSet at h2
      rw [Fin.val_castSucc, if_neg hj] at h2
      simp only [Set.mem_setOf_eq, not_le] at h2
      exact h2.le
  rw [Subtype.dist_eq, Real.dist_eq]
  show |(j.val : ℝ) / ((n : ℝ) + 1) - (x : ℝ)| ≤ 1 / ((n : ℝ) + 1)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlower)]
  linarith

private def approx (ν : ProbabilityMeasure Level) (n : ℕ) : FiniteLevels where
  r := n
  m i :=
    (1 - 1 / ((n : ℝ) + 2)) * (ν : Measure Level).real (prefixSet n i) +
      (1 / ((n : ℝ) + 2)) * ((i.val : ℝ) / ((n : ℝ) + 1))
  first := by
    rw [prefixSet_zero]
    simp
  last := by
    rw [prefixSet_last]
    have h1 : (ν : Measure Level).real Set.univ = 1 := by
      simp [Measure.real]
    have h2 : ((Fin.last (n + 1)).val : ℝ) / ((n : ℝ) + 1) = 1 := by
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      rw [Fin.val_last, Nat.cast_add, Nat.cast_one, div_self hne]
    rw [h1, h2]
    ring
  mono := by
    intro i j hij
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have ht0 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have ht1 : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
      have : 1 / ((n : ℝ) + 2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      linarith
    have hμ : (ν : Measure Level).real (prefixSet n i) ≤
        (ν : Measure Level).real (prefixSet n j) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (prefixSet_mono n hij.le))
    have hterm1 : (1 - 1 / ((n : ℝ) + 2)) * (ν : Measure Level).real (prefixSet n i) ≤
        (1 - 1 / ((n : ℝ) + 2)) * (ν : Measure Level).real (prefixSet n j) :=
      mul_le_mul_of_nonneg_left hμ ht1
    have hterm2 : (1 / ((n : ℝ) + 2)) * ((i.val : ℝ) / ((n : ℝ) + 1)) <
        (1 / ((n : ℝ) + 2)) * ((j.val : ℝ) / ((n : ℝ) + 1)) :=
      mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (by positivity)) ht0
    linarith
  q := levelPt n
  levels := strictMono_levelPt n

private lemma approx_weight (ν : ProbabilityMeasure Level) (n : ℕ) (j : Fin (n + 1)) :
    (approx ν n).m j.succ - (approx ν n).m j.castSucc =
      (1 - 1 / ((n : ℝ) + 2)) * (ν : Measure Level).real (cell n j) +
        (1 / ((n : ℝ) + 2)) * (1 / ((n : ℝ) + 1)) := by
  have hunion : (ν : Measure Level) (prefixSet n j.succ) =
      (ν : Measure Level) (cell n j) + (ν : Measure Level) (prefixSet n j.castSucc) := by
    have hsub : prefixSet n j.castSucc ⊆ prefixSet n j.succ :=
      prefixSet_mono n j.castSucc_lt_succ.le
    conv_lhs => rw [← Set.diff_union_of_subset hsub]
    exact measure_union disjoint_sdiff_self_left (measurableSet_prefixSet n j.castSucc)
  have hdiff : (ν : Measure Level).real (prefixSet n j.succ) -
      (ν : Measure Level).real (prefixSet n j.castSucc) =
      (ν : Measure Level).real (cell n j) := by
    simp only [Measure.real]
    rw [hunion, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    ring
  have hnum : ((j.val : ℝ) + 1) / ((n : ℝ) + 1) - (j.val : ℝ) / ((n : ℝ) + 1) =
      1 / ((n : ℝ) + 1) := by
    rw [add_div]
    ring
  dsimp only [approx]
  rw [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  calc
    (1 - 1 / ((n : ℝ) + 2)) * (ν : Measure Level).real (prefixSet n j.succ) +
        1 / ((n : ℝ) + 2) * (((j.val : ℝ) + 1) / ((n : ℝ) + 1)) -
      ((1 - 1 / ((n : ℝ) + 2)) * (ν : Measure Level).real (prefixSet n j.castSucc) +
        1 / ((n : ℝ) + 2) * ((j.val : ℝ) / ((n : ℝ) + 1)))
      = (1 - 1 / ((n : ℝ) + 2)) * ((ν : Measure Level).real (prefixSet n j.succ) -
          (ν : Measure Level).real (prefixSet n j.castSucc)) +
        1 / ((n : ℝ) + 2) * (((j.val : ℝ) + 1) / ((n : ℝ) + 1) -
          (j.val : ℝ) / ((n : ℝ) + 1)) := by ring
    _ = (1 - 1 / ((n : ℝ) + 2)) * (ν : Measure Level).real (cell n j) +
        1 / ((n : ℝ) + 2) * (1 / ((n : ℝ) + 1)) := by rw [hdiff, hnum]

private lemma integrable_bcf (f : BoundedContinuousFunction Level ℝ) (ρ : Measure Level)
    [IsFiniteMeasure ρ] : Integrable f ρ :=
  (integrable_const ‖f‖).mono' f.continuous.aestronglyMeasurable
    (Eventually.of_forall fun x => f.norm_coe_le_norm x)

private lemma integrable_finset_sum_measure' {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (f : α → ℝ)
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add_measure
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_measure' {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (f : α → ℝ)
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    rw [integral_add_measure (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_measure' s μ f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_finiteLevels (c : FiniteLevels) (f : BoundedContinuousFunction Level ℝ) :
    ∫ x, f x ∂(c.measure : Measure Level) =
      ∑ j : Fin (c.r + 1), (c.m j.succ - c.m j.castSucc) * f (c.q j) := by
  change ∫ x, f x ∂(∑ j : Fin (c.r + 1),
      ENNReal.ofReal (c.m j.succ - c.m j.castSucc) • Measure.dirac (c.q j)) = _
  rw [integral_finset_sum_measure' Finset.univ _ _ fun j _ =>
    (integrable_bcf f (Measure.dirac (c.q j))).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (c.mono j.castSucc_lt_succ).le)]

private lemma tendsto_approx_measure (ν : ProbabilityMeasure Level) :
    Tendsto (fun n => (approx ν n).measure) atTop (𝓝 ν) := by
  haveI : CompactSpace Level := isCompact_iff_compactSpace.mp isCompact_Icc
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous f.continuous)
      (ε / 2) (half_pos hε)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / δ)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (4 * ‖f‖ / ε)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  let t : ℝ := 1 / ((n : ℝ) + 2)
  have ht0 : 0 < t := by positivity
  have ht1 : 0 ≤ 1 - t := by
    have : t ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  have hn_δ : 1 / ((n : ℝ) + 1) < δ := by
    have h1 : 1 / δ < (n : ℝ) + 1 := by
      have : (N₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left _ _) hn)
      linarith
    rw [div_lt_iff₀ (by positivity)]
    simpa [mul_comm] using (div_lt_iff₀ hδ_pos).mp h1
  have hn_ε : t * (2 * ‖f‖) < ε / 2 := by
    have h2 : 4 * ‖f‖ / ε < (n : ℝ) + 2 := by
      have : (N₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right _ _) hn)
      linarith
    have h3 : 4 * ‖f‖ < ((n : ℝ) + 2) * ε := (div_lt_iff₀ hε).mp h2
    have h4 : ε / 2 * ((n : ℝ) + 2) = (((n : ℝ) + 2) * ε) / 2 := by ring
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    rw [show t * (2 * ‖f‖) = (2 * ‖f‖) / ((n : ℝ) + 2) by dsimp only [t]; ring,
      div_lt_iff₀ hpos]
    linarith
  let g : Level → ℝ := fun x =>
    ∑ j : Fin (n + 1), (cell n j).indicator (fun _ => f (levelPt n j)) x
  have hg_eq : ∀ (j : Fin (n + 1)) {x : Level}, x ∈ cell n j → g x = f (levelPt n j) := by
    intro j x hx
    dsimp only [g]
    rw [Finset.sum_eq_single j]
    · exact Set.indicator_of_mem hx _
    · intro k _ hkj
      have hkx : x ∉ cell n k := fun h => Set.disjoint_left.mp (disjoint_cell n hkj) h hx
      unfold Set.indicator
      rw [if_neg hkx]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  have hg_int : Integrable g (ν : Measure Level) :=
    integrable_finset_sum Finset.univ fun j _ =>
      (integrable_const (f (levelPt n j))).indicator (measurableSet_cell n j)
  have hg_integral : ∫ x, g x ∂(ν : Measure Level) =
      ∑ j : Fin (n + 1), (ν : Measure Level).real (cell n j) * f (levelPt n j) := by
    dsimp only [g]
    rw [integral_finset_sum Finset.univ fun j _ =>
      (integrable_const (f (levelPt n j))).indicator (measurableSet_cell n j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [integral_indicator (measurableSet_cell n j), setIntegral_const, smul_eq_mul,
      Measure.real]
  have hmeas : ∫ x, f x ∂((approx ν n).measure : Measure Level) =
      (1 - t) * ∫ x, g x ∂(ν : Measure Level) +
        t * ((∑ j : Fin (n + 1), f (levelPt n j)) / ((n : ℝ) + 1)) := by
    rw [integral_finiteLevels, hg_integral]
    have hsum :
        ∑ j : Fin (n + 1),
          ((approx ν n).m j.succ - (approx ν n).m j.castSucc) * f ((approx ν n).q j) =
        ∑ j : Fin (n + 1),
          ((1 - t) * ((ν : Measure Level).real (cell n j) * f (levelPt n j)) +
            t * (f (levelPt n j) / ((n : ℝ) + 1))) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [approx_weight ν n j]
      change ((1 - t) * (ν : Measure Level).real (cell n j) +
          t * (1 / ((n : ℝ) + 1))) * f (levelPt n j) = _
      ring
    change ∑ j : Fin (n + 1),
        ((approx ν n).m j.succ - (approx ν n).m j.castSucc) * f ((approx ν n).q j) = _
    rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div]
  have hdiff_eq :
      ∫ x, f x ∂((approx ν n).measure : Measure Level) - ∫ x, f x ∂(ν : Measure Level) =
        (1 - t) * ∫ x, (g x - f x) ∂(ν : Measure Level) +
          t * ((∑ j : Fin (n + 1), f (levelPt n j)) / ((n : ℝ) + 1) -
            ∫ x, f x ∂(ν : Measure Level)) := by
    rw [hmeas, integral_sub hg_int (integrable_bcf f (ν : Measure Level))]
    ring
  have hgf : ∀ x : Level, |g x - f x| ≤ ε / 2 := by
    intro x
    obtain ⟨j, hj⟩ := exists_mem_cell n x
    rw [hg_eq j hj]
    have hd : dist (levelPt n j) x < δ := lt_of_le_of_lt (dist_levelPt_le_of_mem_cell n j hj) hn_δ
    have hfdist := hδ hd
    rw [Real.dist_eq] at hfdist
    exact hfdist.le
  have hbound1 : |∫ x, (g x - f x) ∂(ν : Measure Level)| ≤ ε / 2 := by
    calc
      |∫ x, (g x - f x) ∂(ν : Measure Level)|
        ≤ ∫ x, |g x - f x| ∂(ν : Measure Level) := abs_integral_le_integral_abs
      _ ≤ ∫ _ : Level, (ε / 2) ∂(ν : Measure Level) :=
          integral_mono
            (by
              have h := (hg_int.sub (integrable_bcf f (ν : Measure Level))).norm
              simpa only [Real.norm_eq_abs, Pi.sub_apply] using h)
            (integrable_const _) hgf
      _ = ε / 2 := by
          simp only [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one,
            one_mul]
  have hbound2 : |(∑ j : Fin (n + 1), f (levelPt n j)) / ((n : ℝ) + 1)| ≤ ‖f‖ := by
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    calc
      |∑ j : Fin (n + 1), f (levelPt n j)|
        ≤ ∑ j : Fin (n + 1), |f (levelPt n j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin (n + 1), ‖f‖ :=
          Finset.sum_le_sum fun j _ => by
            simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm (levelPt n j)
      _ = ‖f‖ * ((n : ℝ) + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one, mul_comm]
  have hbound3 : |∫ x, f x ∂(ν : Measure Level)| ≤ ‖f‖ := by
    calc
      |∫ x, f x ∂(ν : Measure Level)|
        ≤ ∫ x, |f x| ∂(ν : Measure Level) := abs_integral_le_integral_abs
      _ ≤ ∫ _ : Level, ‖f‖ ∂(ν : Measure Level) :=
          integral_mono
            (by simpa only [Real.norm_eq_abs] using (integrable_bcf f _).norm)
            (integrable_const _)
            (fun x => by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x)
      _ = ‖f‖ := by
          simp only [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one,
            one_mul]
  rw [hdiff_eq]
  calc
    |(1 - t) * ∫ x, (g x - f x) ∂(ν : Measure Level) +
        t * ((∑ j : Fin (n + 1), f (levelPt n j)) / ((n : ℝ) + 1) -
          ∫ x, f x ∂(ν : Measure Level))|
      ≤ |(1 - t) * ∫ x, (g x - f x) ∂(ν : Measure Level)| +
        |t * ((∑ j : Fin (n + 1), f (levelPt n j)) / ((n : ℝ) + 1) -
          ∫ x, f x ∂(ν : Measure Level))| := abs_add_le _ _
    _ = (1 - t) * |∫ x, (g x - f x) ∂(ν : Measure Level)| +
        t * |(∑ j : Fin (n + 1), f (levelPt n j)) / ((n : ℝ) + 1) -
          ∫ x, f x ∂(ν : Measure Level)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ht1, abs_of_nonneg ht0.le]
    _ ≤ 1 * (ε / 2) + t * (2 * ‖f‖) := by
          have hsub : |(∑ j : Fin (n + 1), f (levelPt n j)) / ((n : ℝ) + 1) -
              ∫ x, f x ∂(ν : Measure Level)| ≤ 2 * ‖f‖ := by
            calc
              |(∑ j : Fin (n + 1), f (levelPt n j)) / ((n : ℝ) + 1) -
                  ∫ x, f x ∂(ν : Measure Level)|
                ≤ |(∑ j : Fin (n + 1), f (levelPt n j)) / ((n : ℝ) + 1)| +
                  |∫ x, f x ∂(ν : Measure Level)| := abs_sub _ _
              _ ≤ ‖f‖ + ‖f‖ := add_le_add hbound2 hbound3
              _ = 2 * ‖f‖ := by ring
          exact add_le_add
            (mul_le_mul (by linarith) hbound1 (abs_nonneg _) zero_le_one)
            (mul_le_mul_of_nonneg_left hsub ht0.le)
    _ < ε := by linarith

theorem toward_neBot (ν : ProbabilityMeasure Level) : (toward ν).NeBot := by
  have hc : Filter.map (approx ν) atTop ≤ toward ν :=
    tendsto_comap_iff.mpr (tendsto_approx_measure ν)
  exact Filter.neBot_of_le hc

end SpinGlass
