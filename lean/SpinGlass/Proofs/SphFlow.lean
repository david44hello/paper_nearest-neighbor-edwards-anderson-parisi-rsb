-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.SphDefs

/-! Existence and stability of the solution for a given path. -/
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

private lemma drift_lip (hb : Drift b K) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (x y : ℝ) :
    |b s x - b s y| ≤ K * |x - y| := by
  rcases le_total x y with h | h
  · obtain ⟨h1, h2⟩ := hb.slope s hs x y h
    rw [abs_sub_comm, abs_of_nonneg h1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact h2
  · obtain ⟨h1, h2⟩ := hb.slope s hs y x h
    rw [abs_of_nonneg h1, abs_of_nonneg (sub_nonneg.mpr h)]
    exact h2

/-- Stability in the sup norm, up to any time `t`. In particular the solution is unique. -/
theorem flow_dist (hb : Drift b K) {z z' x x' : ℝ → ℝ} (h : Flow b z x) (h' : Flow b z' x')
    {t ε : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (he : ∀ s ∈ Set.Icc 0 t, |z s - z' s| ≤ ε) :
    ∀ s ∈ Set.Icc 0 t, |x s - x' s| ≤ ε * Real.exp K := by
  intro s hs
  have hK := drift_nonneg hb
  have hsub : Set.Icc 0 t ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc_right ht.2
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hD : ContinuousOn (fun s => |x s - x' s|) (Set.Icc 0 t) :=
    ((h.1.sub h'.1).mono hsub).abs
  have hg := gron (a := ε) hK hD (fun r hr => ?_) s hs
  · refine hg.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      ((abs_nonneg _).trans (he s hs)))
    have := (hsub hs).2
    nlinarith [(hsub hs).1]
  · have hr1 := hsub hr
    have hi : ‖∫ v in (0 : ℝ)..r, (b v (x v) - b v (x' v))‖ ≤
        ∫ v in (0 : ℝ)..r, K * |x v - x' v| := by
      refine intervalIntegral.norm_integral_le_of_norm_le hr.1 (ae_of_all _ fun v hv =>
        drift_lip hb ⟨hv.1.le, hv.2.trans hr1.2⟩ _ _) ?_
      refine ContinuousOn.intervalIntegrable (continuousOn_const.mul (hD.mono ?_))
      rw [Set.uIcc_of_le hr.1]
      exact Set.Icc_subset_Icc_right hr.2
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (drift_int' hb h.1 h0 hr1) (drift_int' hb h'.1 h0 hr1), Real.norm_eq_abs] at hi
    have h1 := h.2 r hr1
    have h2 := h'.2 r hr1
    have h3 : x r - x' r = (z r - z' r) + ((∫ v in (0 : ℝ)..r, b v (x v)) -
        ∫ v in (0 : ℝ)..r, b v (x' v)) := by rw [h1, h2]; ring
    change |x r - x' r| ≤ _
    rw [h3]
    exact (abs_add_le _ _).trans (add_le_add (he r hr) hi)

/-- The path with the weight `exp (-2Ks)` taken off. -/
private def unweight (K : ℝ) (y : C(Set.Icc (0 : ℝ) 1, ℝ)) (s : ℝ) : ℝ :=
  Real.exp (2 * K * s) * y (Set.projIcc 0 1 zero_le_one s)

private lemma unweight_cont (K : ℝ) (y : C(Set.Icc (0 : ℝ) 1, ℝ)) : Continuous (unweight K y) :=
  (by fun_prop : Continuous fun s => Real.exp (2 * K * s)).mul
    (y.continuous.comp continuous_projIcc)

private lemma picard_cont (hb : Drift b K) {z : ℝ → ℝ} (hz : ContinuousOn z (Set.Icc 0 1))
    (y : C(Set.Icc (0 : ℝ) 1, ℝ)) : ContinuousOn (fun t => Real.exp (-(2 * K * t)) *
      (z t + ∫ s in (0 : ℝ)..t, b s (unweight K y s))) (Set.Icc 0 1) := by
  refine ContinuousOn.mul (by fun_prop) (hz.add ?_)
  have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := (0 : ℝ)) (b := 1)
    (f := fun s => b s (unweight K y s))
    (by rw [Set.uIcc_of_le zero_le_one]; exact drift_int hb (unweight_cont K y).continuousOn)
  rwa [Set.uIcc_of_le zero_le_one] at h

private def picard (hb : Drift b K) {z : ℝ → ℝ} (hz : ContinuousOn z (Set.Icc 0 1))
    (y : C(Set.Icc (0 : ℝ) 1, ℝ)) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨_, continuousOn_iff_continuous_restrict.mp (picard_cont hb hz y)⟩

private lemma picard_apply (hb : Drift b K) {z : ℝ → ℝ} (hz : ContinuousOn z (Set.Icc 0 1))
    (y : C(Set.Icc (0 : ℝ) 1, ℝ)) (t : Set.Icc (0 : ℝ) 1) : picard hb hz y t =
      Real.exp (-(2 * K * t)) * (z t + ∫ s in (0 : ℝ)..t, b s (unweight K y s)) := rfl

private lemma picard_contract (hb : Drift b K) {z : ℝ → ℝ} (hz : ContinuousOn z (Set.Icc 0 1)) :
    ContractingWith (1 / 2) (picard hb hz) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun y y' => ?_⟩
  have hK := drift_nonneg hb
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine (ContinuousMap.dist_le (by positivity)).mpr fun t => ?_
  obtain ⟨t, ht⟩ := t
  have hint : ∫ v in (0 : ℝ)..t, K * (Real.exp (2 * K * v) * dist y y') =
      (Real.exp (2 * K * t) - 1) / 2 * dist y y' := by
    have hd : ∀ v ∈ Set.uIcc 0 t, HasDerivAt (fun v => Real.exp (2 * K * v) / 2 * dist y y')
        (K * (Real.exp (2 * K * v) * dist y y')) v := fun v _ => by
      have := ((((hasDerivAt_id v).const_mul (2 * K)).exp).div_const 2).mul_const (dist y y')
      convert! this using 1
      simp only [id_eq]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [mul_zero, Real.exp_zero]
    ring
  have hi : ‖∫ v in (0 : ℝ)..t, (b v (unweight K y v) - b v (unweight K y' v))‖ ≤
      ∫ v in (0 : ℝ)..t, K * (Real.exp (2 * K * v) * dist y y') := by
    refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (ae_of_all _ fun v hv =>
      (drift_lip hb ⟨hv.1.le, hv.2.trans ht.2⟩ _ _).trans ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    refine mul_le_mul_of_nonneg_left ?_ hK
    rw [unweight, unweight, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _), ← Real.dist_eq]
    exact mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist _) (Real.exp_pos _).le
  rw [hint, intervalIntegral.integral_sub (drift_int' hb (unweight_cont K y).continuousOn h0 ht)
    (drift_int' hb (unweight_cont K y').continuousOn h0 ht)] at hi
  rw [picard_apply, picard_apply, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _),
    add_sub_add_left_eq_sub]
  refine (mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le).trans ?_
  have he : Real.exp (-(2 * K * t)) * Real.exp (2 * K * t) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h1 := Real.exp_pos (-(2 * K * t))
  have h2 : Real.exp (-(2 * K * t)) * ((Real.exp (2 * K * t) - 1) / 2 * dist y y') =
      (1 - Real.exp (-(2 * K * t))) / 2 * dist y y' := by
    linear_combination (dist y y' / 2) * he
  rw [h2]
  have h3 : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [h3]
  exact mul_le_mul_of_nonneg_right (by linarith) dist_nonneg

theorem flow_exists (hb : Drift b K) {z : ℝ → ℝ} (hz : ContinuousOn z (Set.Icc 0 1)) :
    ∃ x, Flow b z x := by
  have hc := picard_contract hb hz
  have hf := hc.fixedPoint_isFixedPt
  set y := ContractingWith.fixedPoint (picard hb hz) hc with hy
  refine ⟨unweight K y, (unweight_cont K y).continuousOn, fun t ht => ?_⟩
  have h1 : y ⟨t, ht⟩ = _ := (congrArg (fun f : C(Set.Icc (0 : ℝ) 1, ℝ) => f ⟨t, ht⟩) hf.symm).trans
    (picard_apply hb hz y ⟨t, ht⟩)
  have h2 : unweight K y t = Real.exp (2 * K * t) * y ⟨t, ht⟩ := by
    rw [unweight, Set.projIcc_of_mem zero_le_one ht]
  rw [h2, h1, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

end SpinGlass.Sph
