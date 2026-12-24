-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.HopfGridOrder

/-! The projections converge to the path. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass
variable {k : ℕ}

theorem trace_le_frob (A : Mat k) : A.trace ≤ frob A * frob (1 : Mat k) := by
  rw [trace_eq_dotM]; exact (le_abs_self _).trans (abs_dotM_le _ _)

namespace UGrid
variable {K : ℕ}

/-- If `q` stays within `δ` of a matrix on a cell, so does its average. -/
theorem cell_average_bound (hK : 0 < K) {q : Path k} (h2 : L2P q) (hs : ∀ s, (q s).IsSymm)
    (j : Fin K) (Q : Mat k) {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ s ∈ cell K j, frob (q s - Q) ≤ δ) :
    frob (block (proj K q) j - Q) ≤ δ := by
  have hpos : (0 : ℝ) < K := by exact_mod_cast hK
  set A := block (proj K q) j - Q with hA
  have hi : IntegrableOn (fun s => dotM (q s) A) (cell K j) :=
    (dotM_integrable (q := fun _ => A) h2 fun _ _ => memLp_const _).mono_set (cell_subset j)
  have hc : ∀ c : ℝ, IntegrableOn (fun _ : ℝ => c) (cell K j) := fun c =>
    integrableOn_const (by simp [cell])
  have h1 : dotM A A = K * ∫ s in cell K j, dotM (q s - Q) A := by
    have e1 : ∫ s in cell K j, dotM (q s - Q) A
        = (∫ s in cell K j, dotM (q s) A) - ∫ s in cell K j, dotM Q A := by
      simp only [dotM_sub_left]; exact integral_sub hi (hc _)
    rw [e1, mul_sub, ← dotM_block_proj h2 hs, setIntegral_const, cell_volume hK, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, ← dotM_sub_left]
  have h3 : ∫ s in cell K j, dotM (q s - Q) A ≤ ∫ s in cell K j, δ * frob A := by
    refine setIntegral_mono_on ?_ (hc _) (cell_meas j) fun s hsj => ?_
    · simp only [dotM_sub_left]; exact hi.sub (hc _)
    · exact (le_abs_self _).trans ((abs_dotM_le _ _).trans
        (mul_le_mul_of_nonneg_right (h s hsj) (frob_nonneg _)))
  rw [setIntegral_const, cell_volume hK, smul_eq_mul] at h3
  have h4 : frob A ^ 2 ≤ δ * frob A := by
    rw [frob_sq, h1]
    calc K * ∫ s in cell K j, dotM (q s - Q) A ≤ K * ((K : ℝ)⁻¹ * (δ * frob A)) :=
          mul_le_mul_of_nonneg_left h3 hpos.le
      _ = δ * frob A := by rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  rcases (frob_nonneg A).eq_or_lt with h0 | h0
  · rw [← h0]; exact hδ
  · exact le_of_mul_le_mul_right (by rwa [sq] at h4) h0

theorem lift_proj_bound (hK : 0 < K) {p : Path k} (hp : Qinf p) {B : ℝ}
    (hB : ∀ s ∈ unitTime, frob (p s) ≤ B) :
    ∀ s ∈ unitTime, frob (lift (proj K p) s) ≤ B := by
  intro s hs
  obtain ⟨j, hj⟩ := exists_cell hK hs
  have h1 := cell_average_bound hK hp.l2 hp.ordered.symm j 0 ((frob_nonneg _).trans (hB s hs))
    fun r hr => by rw [sub_zero]; exact hB r (cell_subset j hr)
  rw [sub_zero] at h1
  rwa [lift_apply _ hj]

theorem proj_sub (hK : 0 < K) {p q : Path k} (hp : L2P p) (hq : L2P q)
    (hps : ∀ s, (p s).IsSymm) (hqs : ∀ s, (q s).IsSymm) :
    proj K (p - q) = proj K p - proj K q := by
  refine block_ext fun j => ?_
  ext a b
  have hi : ∀ {r : Path k}, L2P r → IntegrableOn (fun s => r s a b) (cell K j) := fun hr =>
    IntegrableOn.mono_set ((hr a b).integrable one_le_two) (cell_subset j)
  rw [block_sub, Matrix.sub_apply, block_proj hps, block_proj hqs,
    block_proj (q := p - q) (fun s => (hps s).sub (hqs s)), ← mul_sub]
  congr 1
  exact integral_sub (hi hp) (hi hq)

/-- The projection does not increase the norm. -/
theorem lift_proj_contract (hK : 0 < K) {q : Path k} (h2 : L2P q) (hs : ∀ s, (q s).IsSymm) :
    normTwo (lift (proj K q)) ≤ normTwo q := by
  have h1 := (le_abs_self _).trans (abs_pair_le h2 (lift_l2 (proj K q)))
  rw [pair_lift hK h2 hs, ← pair_lift_lift hK, ← normTwo_sq] at h1
  rcases (normTwo_nonneg (lift (proj K q))).eq_or_lt with h0 | h0
  · rw [← h0]; exact normTwo_nonneg _
  · exact le_of_mul_le_mul_right (by rwa [sq] at h1) h0

/-- The rate for bounded paths. -/
theorem lift_proj_rate (hK : 0 < K) {q : Path k} (hq : Qinf q) {T : ℝ}
    (hT : ∀ s ∈ unitTime, (q s).trace ≤ T) :
    normTwo (lift (proj K q) - q) ^ 2 ≤ 4 * T ^ 2 * (1 / (K : ℝ)) := by
  have hpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hT0 : 0 ≤ T := (hq.ordered.psd 0).trace_nonneg.trans (hT 0 ⟨le_rfl, one_pos⟩)
  -- the traces at the grid points
  let τ : ℕ → ℝ := fun j => if j < K then (q ((j : ℝ) / K)).trace else T
  have hin : ∀ j : ℕ, j < K → (j : ℝ) / K ∈ unitTime := fun j hj =>
    ⟨by positivity, (div_lt_one hpos).2 (by exact_mod_cast hj)⟩
  have hstep : ∀ j : Fin K, ∀ s ∈ cell K j, frob (q s - q ((j : ℝ) / K)) ≤ τ (j + 1) - τ j := by
    intro j s hs
    have hsu := cell_subset j hs
    have h1 := frob_le_trace (hq.ordered.2.2 _ (hin j j.2) s hsu hs.1)
    rw [Matrix.trace_sub] at h1
    have h2 : τ j = (q ((j : ℝ) / K)).trace := if_pos j.2
    have h3 : (q s).trace ≤ τ (j + 1) := by
      by_cases h : (j : ℕ) + 1 < K
      · have h4 := trace_mono (hq.ordered.2.2 s hsu _ (hin _ h) (by push_cast; exact hs.2.le))
        simpa only [τ, if_pos h] using h4
      · simpa only [τ, if_neg h] using hT s hsu
    linarith
  have hδ0 : ∀ j : Fin K, 0 ≤ τ (j + 1) - τ j := fun j =>
    (frob_nonneg _).trans (hstep j ((j : ℝ) / K) ⟨le_rfl, by gcongr; linarith⟩)
  have hτ0 : ∀ j, 0 ≤ τ j := fun j => by
    simp only [τ]; split_ifs
    · exact (hq.ordered.psd _).trace_nonneg
    · exact hT0
  have hτT : ∀ j, τ j ≤ T := fun j => by
    simp only [τ]; split_ifs with h
    · exact hT _ (hin j h)
    · exact le_rfl
  have hcell : ∀ j : Fin K, ∫ s in cell K j,
      dotM ((lift (proj K q) - q) s) ((lift (proj K q) - q) s)
        ≤ (K : ℝ)⁻¹ * (4 * T * (τ (j + 1) - τ j)) := by
    intro j
    have hav := cell_average_bound hK hq.l2 hq.ordered.symm j (q ((j : ℝ) / K)) (hδ0 j) (hstep j)
    have hd := (lift_l2 (proj K q)).sub hq.l2
    have h1 := setIntegral_mono_on ((dotM_integrable hd hd).mono_set (cell_subset j))
      (integrableOn_const (C := 4 * T * (τ (j + 1) - τ j)) (by simp [cell])) (cell_meas j)
      fun s hs => by
        have h2 : frob ((lift (proj K q) - q) s) ≤ 2 * (τ (j + 1) - τ j) := by
          have he : (lift (proj K q) - q) s
              = (block (proj K q) j - q ((j : ℝ) / K)) - (q s - q ((j : ℝ) / K)) := by
            rw [Pi.sub_apply, lift_apply _ hs]; abel
          rw [he]
          exact (frob_sub_le _ _).trans (by linarith [hstep j s hs])
        have h3 : τ (j + 1) - τ j ≤ T := by linarith [hτT (j + 1), hτ0 j]
        rw [← frob_sq]
        calc frob ((lift (proj K q) - q) s) ^ 2 ≤ (2 * (τ (j + 1) - τ j)) ^ 2 :=
              pow_le_pow_left₀ (frob_nonneg _) h2 2
          _ ≤ 4 * T * (τ (j + 1) - τ j) := by nlinarith [hδ0 j]
    rwa [setIntegral_const, cell_volume hK, smul_eq_mul] at h1
  have hd := (lift_l2 (proj K q)).sub hq.l2
  rw [normTwo_sq, pair, integral_cells hK (dotM_integrable hd hd)]
  refine (Finset.sum_le_sum fun j _ => hcell j).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j => τ (j + 1) - τ j) K,
    Finset.sum_range_sub]
  have h4 : τ K - τ 0 ≤ T := by linarith [hτT K, hτ0 0]
  have h5 : (K : ℝ)⁻¹ * (4 * T * (τ K - τ 0)) ≤ (K : ℝ)⁻¹ * (4 * T * T) := by gcongr
  refine h5.trans (le_of_eq ?_)
  rw [one_div]; ring
end UGrid

/-- The path stopped at time `c`. -/
def stopPath (q : Path k) (c : ℝ) : Path k := unitTime.indicator fun s => q (min s c)

theorem stopPath_apply (q : Path k) (c : ℝ) {s : ℝ} (hs : s ∈ unitTime) :
    stopPath q c s = q (min s c) := indicator_of_mem hs _

theorem stopPath_qinf {q : Path k} (hq : OrderedPath q) {c : ℝ} (hc : c ∈ unitTime) :
    Qinf (stopPath q c) := by
  have hm : ∀ s ∈ unitTime, min s c ∈ unitTime := fun s hs =>
    ⟨le_min hs.1 hc.1, (min_le_left _ _).trans_lt hs.2⟩
  refine ⟨⟨fun s hs => indicator_of_notMem hs _, fun s hs => ⟨?_, ?_⟩, fun s hs r hr hsr => ?_⟩,
    (q c).trace, fun s hs => ?_⟩
  · have h1 : ContinuousWithinAt (fun r => q (min r c)) (Ici s) s :=
      ContinuousWithinAt.comp (t := Ici (min s c)) (hq.2.1 _ (hm s hs)).1
        (by fun_prop : Continuous fun r : ℝ => min r c).continuousWithinAt
        fun r hr => min_le_min_right c hr
    refine h1.congr_of_eventuallyEq ?_ (stopPath_apply q c hs)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs.2)]
      with r h1 h2
    exact stopPath_apply q c ⟨hs.1.trans h1, h2⟩
  · rw [stopPath_apply q c hs]; exact hq.psd _
  · rw [stopPath_apply q c hs, stopPath_apply q c hr]
    exact hq.2.2 _ (hm s hs) _ (hm r hr) (min_le_min_right c hsr)
  · rw [stopPath_apply q c hs]
    exact frob_le_of_box (hq.psd _) (hq.2.2 _ (hm s hs) c hc (min_le_right _ _))

/-- Stopped paths tend to the path in `L²`. -/
theorem stopPath_tendsto {q : Path k} (hq : Q2 q) :
    Tendsto (fun n : ℕ => normTwo (stopPath q (1 - 1 / ((n : ℝ) + 1)) - q)) atTop (𝓝 0) := by
  have hc : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 1) ∈ unitTime := fun n => by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one hn).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by linarith, by linarith [one_div_pos.2 hn]⟩
  have hl := fun n : ℕ => (stopPath_qinf hq.ordered (hc n)).l2.sub hq.l2
  have h1 : Tendsto (fun n : ℕ => pair (stopPath q (1 - 1 / ((n : ℝ) + 1)) - q)
      (stopPath q (1 - 1 / ((n : ℝ) + 1)) - q)) atTop (𝓝 (∫ _ in unitTime, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun s => frob (1 : Mat k) ^ 2 * dotM (q s) (q s))
      (fun n => (dotM_integrable (hl n) (hl n)).aestronglyMeasurable)
      ((dotM_integrable hq.l2 hq.l2).const_mul _) (fun n => ?_) ?_
    · filter_upwards [ae_restrict_mem unitTime_meas] with s hs
      have hm : min s (1 - 1 / ((n : ℝ) + 1)) ∈ unitTime :=
        ⟨le_min hs.1 (hc n).1, (min_le_left _ _).trans_lt hs.2⟩
      rw [← frob_sq, ← frob_sq, Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
      refine pow_le_pow_left₀ (frob_nonneg _) ?_ 2
      rw [Pi.sub_apply, stopPath_apply _ _ hs, frob_sub_comm]
      refine (frob_le_trace (hq.ordered.2.2 _ hm s hs (min_le_left _ _))).trans ?_
      rw [Matrix.trace_sub, mul_comm]
      exact (sub_le_self _ (hq.ordered.psd _).trace_nonneg).trans (trace_le_frob _)
    · filter_upwards [ae_restrict_mem unitTime_meas] with s hs
      refine tendsto_const_nhds.congr' ?_
      have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (gt_mem_nhds (sub_pos.2 hs.2))
      filter_upwards [h2] with n hn
      rw [Pi.sub_apply, stopPath_apply _ _ hs, min_eq_left (by linarith), sub_self, dotM_zero_left]
  rw [integral_zero] at h1
  have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
  rw [Real.sqrt_zero] at h2
  exact h2

namespace UGrid
theorem lift_proj_tendsto {q : Path k} (hq : Q2 q) :
    Tendsto (fun K : ℕ => normTwo (lift (proj K q) - q)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun K =>
    ha.trans_le (normTwo_nonneg _), fun ε hε => ?_⟩
  obtain ⟨n, hn, hn1⟩ : ∃ n : ℕ, normTwo (stopPath q (1 - 1 / ((n : ℝ) + 1)) - q) < ε / 3 ∧
      1 - 1 / ((n : ℝ) + 1) ∈ unitTime := by
    obtain ⟨n, hn⟩ := ((stopPath_tendsto hq).eventually
      (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 3))).exists
    have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one hp).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨n, hn, by linarith, by linarith [one_div_pos.2 hp]⟩
  set w := stopPath q (1 - 1 / ((n : ℝ) + 1)) with hw
  have hwi : Qinf w := stopPath_qinf hq.ordered hn1
  obtain ⟨B, hB⟩ := hwi.2
  have hT : ∀ s ∈ unitTime, (w s).trace ≤ B * frob (1 : Mat k) := fun s hs =>
    (trace_le_frob _).trans (mul_le_mul_of_nonneg_right (hB s hs) (frob_nonneg _))
  have hrate : Tendsto (fun K : ℕ => 4 * (B * frob (1 : Mat k)) ^ 2 * (1 / (K : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (4 * (B * frob (1 : Mat k)) ^ 2)
  filter_upwards [hrate.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (ε / 3) ^ 2)),
    eventually_gt_atTop 0] with K h1 hK
  have h2 : normTwo (lift (proj K w) - w) < ε / 3 :=
    lt_of_pow_lt_pow_left₀ 2 (by linarith) ((lift_proj_rate hK hwi hT).trans_lt h1)
  have hd := hq.l2.sub hwi.l2
  have hds : ∀ s, ((q - w) s).IsSymm := fun s => (hq.ordered.symm s).sub (hwi.ordered.symm s)
  have h3 := lift_proj_contract hK hd hds
  rw [proj_sub hK hq.l2 hwi.l2 hq.ordered.symm hwi.ordered.symm, lift_sub,
    normTwo_sub_comm q w] at h3
  have he : lift (proj K q) - q
      = (lift (proj K q) - lift (proj K w)) + ((lift (proj K w) - w) + (w - q)) := by abel
  have l1 := (lift_l2 (proj K q)).sub (lift_l2 (proj K w))
  have l2 := (lift_l2 (proj K w)).sub hwi.l2
  have l3 := hwi.l2.sub hq.l2
  rw [he]
  have h4 := normTwo_add_le l1 (l2.add l3)
  have h5 := normTwo_add_le l2 l3
  linarith
end UGrid

end SpinGlass
