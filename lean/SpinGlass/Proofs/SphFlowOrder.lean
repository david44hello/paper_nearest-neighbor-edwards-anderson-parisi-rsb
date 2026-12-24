-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.SphFlow

/-! Order and approximation of the solutions. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Sph

variable {b : ℝ → ℝ → ℝ} {K : ℝ}

/-- Gronwall's inequality for continuous functions, by a maximum with an exponential weight. -/
private lemma gron {D : ℝ → ℝ} {c d a K : ℝ} (hK : 0 ≤ K) (hD : ContinuousOn D (Set.Icc c d))
    (h : ∀ s ∈ Set.Icc c d, D s ≤ a + K * ∫ v in c..s, D v) :
    ∀ s ∈ Set.Icc c d, D s ≤ a * Real.exp (K * (s - c)) := by
  intro s hs
  have hcont : ContinuousOn (fun v => D v * Real.exp (-(K * (v - c)))) (Set.Icc c d) :=
    hD.mul (by fun_prop)
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨s, hs⟩ hcont
  obtain ⟨M, hM⟩ : ∃ M, M = D m * Real.exp (-(K * (m - c))) := ⟨_, rfl⟩
  have hle : ∀ v ∈ Set.Icc c d, D v ≤ M * Real.exp (K * (v - c)) := fun v hv => by
    have h1 : D v * Real.exp (-(K * (v - c))) ≤ M := hM ▸ hmax hv
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (K * (v - c))).le
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h2
  have hDm : D m = M * Real.exp (K * (m - c)) := by
    rw [hM, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hint : ∫ v in c..m, K * Real.exp (K * (v - c)) = Real.exp (K * (m - c)) - 1 := by
    have hd : ∀ v ∈ Set.uIcc c m, HasDerivAt (fun v => Real.exp (K * (v - c)))
        (K * Real.exp (K * (v - c))) v := fun v _ => by
      have := (((hasDerivAt_id v).sub_const c).const_mul K).exp
      convert! this using 1
      simp only [id_eq]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp
  have hI : K * ∫ v in c..m, D v ≤ M * (Real.exp (K * (m - c)) - 1) := by
    have h1 : ∫ v in c..m, D v ≤ ∫ v in c..m, M * Real.exp (K * (v - c)) := by
      refine intervalIntegral.integral_mono_on hm.1 ?_ (Continuous.intervalIntegrable (by fun_prop) _ _)
        fun v hv => hle v ⟨hv.1, hv.2.trans hm.2⟩
      refine ContinuousOn.intervalIntegrable (hD.mono ?_)
      rw [Set.uIcc_of_le hm.1]
      exact Set.Icc_subset_Icc_right hm.2
    refine (mul_le_mul_of_nonneg_left h1 hK).trans_eq ?_
    rw [← hint, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun v _ => by ring
  have hMa : M ≤ a := by
    have := h m hm
    linarith
  exact (hle s hs).trans (mul_le_mul_of_nonneg_right hMa (Real.exp_pos _).le)

private lemma drift_nonneg (hb : Drift b K) : 0 ≤ K :=
  (abs_nonneg _).trans (hb.bound 0 ⟨le_rfl, zero_le_one⟩ 0)

private lemma drift_int (hb : Drift b K) {x : ℝ → ℝ} (hx : ContinuousOn x (Set.Icc 0 1)) :
    IntegrableOn (fun s => b s (x s)) (Set.Icc 0 1) :=
  Integrable.of_bound (hb.meas x hx) K
    ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun s hs => hb.bound s hs _))

private lemma drift_int' (hb : Drift b K) {x : ℝ → ℝ} (hx : ContinuousOn x (Set.Icc 0 1))
    {c d : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun s => b s (x s)) volume c d :=
  ((drift_int hb hx).mono_set (Set.uIcc_subset_Icc hc hd)).intervalIntegrable

/-- Two solutions with the same increments of the path after time `s` keep their order. -/
theorem flow_order (hb : Drift b K) {z z' x x' : ℝ → ℝ} (h : Flow b z x) (h' : Flow b z' x')
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hz : ∀ v ∈ Set.Icc s 1, z' v - z' s = z v - z s)
    (h0 : x s ≤ x' s) : ∀ t ∈ Set.Icc s 1, x t ≤ x' t := by
  have hK := drift_nonneg hb
  have hsub : Set.Icc s 1 ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc_left hs.1
  have h00 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hE : ContinuousOn (fun v => max (x v - x' v) 0) (Set.Icc s 1) :=
    ((h.1.sub h'.1).mono hsub).sup continuousOn_const
  intro t ht
  have hg := gron (a := 0) hK hE (fun v hv => ?_) t ht
  · rw [zero_mul] at hg
    have := (le_max_left _ _).trans hg
    linarith
  · have hv1 := hsub hv
    have hint : IntervalIntegrable (fun w => K * max (x w - x' w) 0) volume s v := by
      refine ContinuousOn.intervalIntegrable (continuousOn_const.mul (hE.mono ?_))
      rw [Set.uIcc_of_le hv.1]
      exact Set.Icc_subset_Icc_right hv.2
    have hi : ∫ w in s..v, (b w (x w) - b w (x' w)) ≤ ∫ w in s..v, K * max (x w - x' w) 0 := by
      refine intervalIntegral.integral_mono_on hv.1 ((drift_int' hb h.1 hs hv1).sub
        (drift_int' hb h'.1 hs hv1)) hint fun w hw => ?_
      have hw1 : w ∈ Set.Icc (0 : ℝ) 1 := hsub ⟨hw.1, hw.2.trans hv.2⟩
      rcases le_total (x w) (x' w) with hx | hx
      · have := (hb.slope w hw1 _ _ hx).1
        exact (by linarith : b w (x w) - b w (x' w) ≤ 0).trans
          (mul_nonneg hK (le_max_right _ _))
      · exact (hb.slope w hw1 _ _ hx).2.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hK)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (drift_int' hb h.1 hs hv1) (drift_int' hb h'.1 hs hv1),
      ← intervalIntegral.integral_interval_sub_left (drift_int' hb h.1 h00 hv1)
        (drift_int' hb h.1 h00 hs),
      ← intervalIntegral.integral_interval_sub_left (drift_int' hb h'.1 h00 hv1)
        (drift_int' hb h'.1 h00 hs)] at hi
    have hn : 0 ≤ K * ∫ w in s..v, max (x w - x' w) 0 :=
      mul_nonneg hK (intervalIntegral.integral_nonneg hv.1 fun w _ => le_max_right _ _)
    have e1 := h.2 v hv1
    have e2 := h'.2 v hv1
    have e3 := h.2 s hs
    have e4 := h'.2 s hs
    have e5 := hz v hv
    rw [zero_add]
    exact max_le (by linarith) hn

/-- The Bernstein polynomial with the values `a k` at the times `t k/(N+1)`. -/
private def bern (t : ℝ) (N : ℕ) (a : ℕ → ℝ) (s : ℝ) : ℝ :=
  ∑ k : Fin (N + 1 + 1), bernstein (N + 1) k (Set.projIcc 0 1 zero_le_one (s / t)) * a k

private lemma bern_cont (t : ℝ) (N : ℕ) (a : ℕ → ℝ) : Continuous (bern t N a) := by
  refine continuous_finsetSum _ fun k _ => Continuous.mul ?_ continuous_const
  exact (bernstein (N + 1) k).continuous.comp
    (continuous_projIcc.comp (continuous_id.div_const t))

private lemma bern_dist (t : ℝ) (N : ℕ) (a a' : ℕ → ℝ) (s : ℝ) :
    |bern t N a s - bern t N a' s| ≤ ∑ k : Fin (N + 1 + 1), |a k - a' k| := by
  unfold bern
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have h1 : bernstein (N + 1) k (Set.projIcc 0 1 zero_le_one (s / t)) ≤ 1 := by
    have h := Finset.single_le_sum
      (f := fun k : Fin (N + 1 + 1) => bernstein (N + 1) k (Set.projIcc 0 1 zero_le_one (s / t)))
      (fun _ _ => bernstein_nonneg) (Finset.mem_univ k)
    exact h.trans_eq (bernstein.probability _ _)
  rw [← mul_sub, abs_mul, abs_of_nonneg bernstein_nonneg]
  exact mul_le_of_le_one_left (abs_nonneg _) h1

private lemma bern_lim {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {z : ℝ → ℝ}
    (hz : ContinuousOn z (Set.Icc 0 1)) : ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ (N : ℕ), ∀ s ∈ Set.Icc 0 t,
        |bern t N (fun k => z (t * (min k (N + 1) : ℕ) / (N + 1))) s - z s| ≤ e N := by
  let f : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun u => z (t * u), hz.comp_continuous (by fun_prop)
    fun u => ⟨mul_nonneg ht.1 u.2.1, mul_le_one₀ ht.2 u.2.1 u.2.2⟩⟩
  have hl := (bernsteinApproximation_uniform f).comp (tendsto_add_atTop_nat 1)
  refine ⟨fun N => dist (bernsteinApproximation (N + 1) f) f, tendsto_iff_dist_tendsto_zero.mp hl,
    fun N s hs => ?_⟩
  have hu : s / t ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hs.1 ht.1, div_le_one_of_le₀ hs.2 ht.1⟩
  have hts : t * (s / t) = s := by
    rcases eq_or_ne t 0 with h | h
    · subst h
      have : s = 0 := le_antisymm hs.2 hs.1
      simp [this]
    · field_simp
  have h1 : bern t N (fun k => z (t * (min k (N + 1) : ℕ) / (N + 1))) s =
      bernsteinApproximation (N + 1) f ⟨s / t, hu⟩ := by
    rw [bernsteinApproximation.apply, bern, Set.projIcc_of_mem zero_le_one hu]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : min (k : ℕ) (N + 1) = k := min_eq_left (Nat.lt_succ_iff.mp k.2)
    rw [hk, smul_eq_mul, mul_div_assoc]
    simp [f, bernstein.z]
  have h2 : z s = f ⟨s / t, hu⟩ := by
    change z s = z (t * (s / t))
    rw [hts]
  rw [h1, h2, ← Real.dist_eq]
  exact ContinuousMap.dist_apply_le_dist _

/-- The solution at time `t` is a limit of continuous functions of the values of the path at
finitely many times up to `t`. -/
theorem flow_approx (hb : Drift b K) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ g : ℕ → (ℕ → ℝ) → ℝ, (∀ N, Continuous (g N)) ∧
      ∀ z x : ℝ → ℝ, ContinuousOn z (Set.Icc 0 1) → Flow b z x →
        Tendsto (fun N : ℕ => g N fun k => z (t * (min k (N + 1) : ℕ) / (N + 1))) atTop
          (𝓝 (x t)) := by
  choose X hX using fun (N : ℕ) (a : ℕ → ℝ) =>
    flow_exists hb (bern_cont t N a).continuousOn
  have htt : t ∈ Set.Icc 0 t := ⟨ht.1, le_rfl⟩
  refine ⟨fun N a => X N a t, fun N => continuous_iff_continuousAt.mpr fun a => ?_,
    fun z x hz hx => ?_⟩
  · refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun a' =>
      flow_dist hb (hX N a') (hX N a) ht (fun s _ => bern_dist t N a' a s) t htt) ?_)
    have hc : Continuous fun a' : ℕ → ℝ =>
        (∑ k : Fin (N + 1 + 1), |a' k - a k|) * Real.exp K := by fun_prop
    have := hc.tendsto a
    simpa using this
  · obtain ⟨e, he, hle⟩ := bern_lim ht hz
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun N =>
      flow_dist hb (hX N _) hx ht (hle N) t htt) ?_)
    simpa using he.mul_const (Real.exp K)

end SpinGlass.Sph
