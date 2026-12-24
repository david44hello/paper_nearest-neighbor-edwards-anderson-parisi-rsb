-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.HopfCone

/-! Separation by rank-one matrices on terminal intervals, and strictness of the time ramp. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass
variable {k : ℕ}

/-- A function with zero integral over every terminal interval is zero. -/
theorem zero_of_tails {f : ℝ → ℝ} (hf : IntegrableOn f unitTime)
    (h : ∀ a, 0 ≤ a → a < 1 → ∫ s in Ico a 1, f s = 0) :
    ∀ᵐ s ∂volume.restrict unitTime, f s = 0 := by
  set g := unitTime.indicator f with hg
  have hgi : Integrable g := hf.integrable_indicator unitTime_meas
  have hz : ∀ x ∈ Ioo (0 : ℝ) 1, ∫ t in (0 : ℝ)..x, g t = 0 := fun x hx => by
    rw [intervalIntegral.integral_of_le hx.1.le, ← integral_Ico_eq_integral_Ioc]
    have h1 : ∫ t in Ico 0 x, g t = ∫ t in Ico 0 x, f t :=
      setIntegral_congr_fun measurableSet_Ico fun t ht =>
        indicator_of_mem (show t ∈ unitTime from ⟨ht.1, ht.2.trans hx.2⟩) f
    have h2 : ∫ t in Ico 0 1, f t = (∫ t in Ico 0 x, f t) + ∫ t in Ico x 1, f t := by
      rw [← Ico_union_Ico_eq_Ico hx.1.le hx.2.le]
      exact setIntegral_union (Ico_disjoint_Ico_same) measurableSet_Ico
        (hf.mono_set (Ico_subset_Ico_right hx.2.le)) (hf.mono_set (Ico_subset_Ico_left hx.1.le))
    rw [h 0 le_rfl one_pos, h x hx.1.le hx.2, add_zero] at h2
    rw [h1, ← h2]
  rw [ae_restrict_iff' unitTime_meas]
  filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral hgi.locallyIntegrable,
    compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with x hx hx0 hxu
  have hx1 : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hxu.1 (Ne.symm hx0), hxu.2⟩
  have h3 : HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, g t) 0 x :=
    (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [Ioo_mem_nhds hx1.1 hx1.2] with y hy using hz y hy)
  have h4 := (hx 0).unique h3
  rwa [hg, indicator_of_mem hxu] at h4

theorem pair_tail (d : Path k) (v : Vec k) {a : ℝ} (ha : 0 ≤ a) :
    pair d (tailPath v a) = ∫ s in Ico a 1, dotM (d s) (outer v v) := by
  have h1 : ∀ s, dotM (d s) (tailPath v a s)
      = (Ico a 1).indicator (fun s => dotM (d s) (outer v v)) s := fun s => by
    by_cases h : s ∈ Ico a 1 <;> simp [tailPath, h]
  simp only [pair, h1]
  rw [setIntegral_indicator measurableSet_Ico]
  congr 2
  exact inter_eq_right.2 fun s hs => ⟨ha.trans hs.1, hs.2⟩

/-- A symmetric field that is orthogonal to every rank-one terminal path is zero. -/
theorem tail_separates {d : Path k} (hd : SymL2 d)
    (h : ∀ (v : Vec k) (a : ℝ), 0 ≤ a → a < 1 → pair d (tailPath v a) = 0) :
    d =ᵐ[volume.restrict unitTime] 0 := by
  have h1 : ∀ v : Vec k, ∀ᵐ s ∂volume.restrict unitTime, dotM (d s) (outer v v) = 0 := fun v =>
    zero_of_tails (dotM_integrable (q := fun _ => outer v v) hd.l2 fun _ _ => memLp_const _)
      fun a ha ha1 => by rw [← pair_tail d v ha]; exact h v a ha ha1
  have h2 : ∀ᵐ s ∂volume.restrict unitTime, ∀ i j : Fin k, d s i j = 0 := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    filter_upwards [hd.1, h1 (EuclideanSpace.single i 1 + EuclideanSpace.single j 1),
      h1 (EuclideanSpace.single i 1), h1 (EuclideanSpace.single j 1)] with s hs e1 e2 e3
    rw [entry_polar hs i j, e1, e2, e3]; simp
  exact h2.mono fun s hs => by ext i j; exact hs i j

/-- A continuous increasing field of positive semidefinite matrices is a bounded path. -/
theorem qinf_of_continuous {f : ℝ → Mat k} (hf : Continuous f) (h0 : (f 0).PosSemidef)
    (hinc : ∀ s r, 0 ≤ s → s ≤ r → (f r - f s).PosSemidef) : Qinf (unitTime.indicator f) := by
  have hin : ∀ s ∈ unitTime, unitTime.indicator f s = f s := fun s hs => indicator_of_mem hs f
  have hpsd : ∀ s, 0 ≤ s → (f s).PosSemidef := fun s hs => by
    have := (hinc 0 s le_rfl hs).add h0
    rwa [sub_add_cancel] at this
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (frob_continuous.comp hf).continuousOn
  refine ⟨⟨fun s hs => indicator_of_notMem hs f, fun s hs => ⟨?_, ?_⟩, fun s hs r hr hsr => ?_⟩,
    B, fun s hs => ?_⟩
  · refine hf.continuousWithinAt.congr_of_eventuallyEq ?_ (hin s hs)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs.2)]
      with r h1 h2
    exact hin r ⟨hs.1.trans h1, h2⟩
  · rw [hin s hs]; exact hpsd s hs.1
  · rw [hin s hs, hin r hr]; exact hinc s r hs.1 hsr
  · rw [hin s hs]; exact (le_abs_self _).trans (hB s ⟨hs.1, hs.2.le⟩)

/-- The clamp of a real number to `[0, 1]`. -/
def clamp (x : ℝ) : ℝ := min 1 (max 0 x)
theorem clamp_continuous : Continuous clamp := by unfold clamp; fun_prop
theorem clamp_nonneg (x : ℝ) : 0 ≤ clamp x := le_min zero_le_one (le_max_left _ _)
theorem clamp_le_one (x : ℝ) : clamp x ≤ 1 := min_le_left _ _
theorem clamp_mono {x y : ℝ} (h : x ≤ y) : clamp x ≤ clamp y :=
  min_le_min le_rfl (max_le_max le_rfl h)
theorem clamp_sub {x y : ℝ} (h : x ≤ y) : clamp y - clamp x ≤ y - x := by
  unfold clamp
  rcases max_cases 0 x with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> rcases max_cases 0 y with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
    rw [h1, h2] <;> simp only [min_def] <;> split_ifs <;> linarith
theorem clamp_of_nonpos {x : ℝ} (h : x ≤ 0) : clamp x = 0 := by
  simp [clamp, max_eq_left h]
theorem clamp_of_one_le {x : ℝ} (h : 1 ≤ x) : clamp x = 1 := by
  simp [clamp, max_eq_right (zero_le_one.trans h), min_eq_left h]

/-- A field in the dual cone that is orthogonal to `s ↦ s I` is zero. -/
theorem ramp_strict {d : Path k} (hd : SymL2 d) (h : PathDual d)
    (h0 : pair d (rampPath k) = 0) : d =ᵐ[volume.restrict unitTime] 0 := by
  refine tail_separates hd fun v a ha ha1 => ?_
  set W := outer v v with hW
  have hWp : W.PosSemidef := outer_posSemidef v
  -- the clamped ramps `u n` tend to the terminal path
  let u : ℕ → Path k := fun n =>
    unitTime.indicator fun s => clamp ((s - a) * ((n : ℝ) + 1)) • W
  have hn : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  have hu : ∀ n, Qinf (u n) := fun n => by
    refine qinf_of_continuous ?_ (hWp.smul (clamp_nonneg _)) fun s r hs hsr => ?_
    · exact (clamp_continuous.comp (by fun_prop)).smul continuous_const
    · rw [← sub_smul]
      exact hWp.smul (sub_nonneg.2 (clamp_mono
        (mul_le_mul_of_nonneg_right (by linarith) (hn n).le)))
  have hv : ∀ n : ℕ, Qinf ((W.trace * ((n : ℝ) + 1)) • rampPath k - u n) := fun n => by
    have he : (W.trace * ((n : ℝ) + 1)) • rampPath k - u n = unitTime.indicator fun s =>
        (W.trace * ((n : ℝ) + 1)) • (s • (1 : Mat k)) - clamp ((s - a) * ((n : ℝ) + 1)) • W := by
      funext s
      by_cases hs : s ∈ unitTime <;> simp [rampPath, u, hs]
    rw [he]
    refine qinf_of_continuous ?_ ?_ fun s r hs hsr => ?_
    · exact (by fun_prop : Continuous fun s : ℝ => (W.trace * ((n : ℝ) + 1)) • (s • (1 : Mat k))).sub
        ((clamp_continuous.comp (by fun_prop)).smul continuous_const)
    · rw [clamp_of_nonpos (by nlinarith [hn n])]
      simpa using Matrix.PosSemidef.zero
    · have h1 := clamp_sub (x := (s - a) * ((n : ℝ) + 1)) (y := (r - a) * ((n : ℝ) + 1))
        (mul_le_mul_of_nonneg_right (by linarith) (hn n).le)
      have h2 := ((trace_sub_psd hWp).smul
        (mul_nonneg (sub_nonneg.2 hsr) (hn n).le)).add (hWp.smul (sub_nonneg.2 h1))
      convert h2 using 1
      module
  have hzero : ∀ n, pair (u n) d = 0 := fun n => by
    have h1 := h _ (hv n).q2
    have h2 := h _ (hu n).q2
    rw [pair_sub_right hd.l2 (ramp_qinf.l2.smul _) (hu n).l2, pair_smul_right, h0] at h1
    rw [pair_comm]; linarith
  have hlim : Tendsto (fun n => pair (u n) d) atTop (𝓝 (pair (tailPath v a) d)) := by
    refine tendsto_pair_of_ae (B := frob W) (fun n => (hu n).l2) (fun n s hs => ?_) hd.l2 ?_
    · simp only [u, indicator_of_mem hs]
      rw [frob_smul, abs_of_nonneg (clamp_nonneg _)]
      exact mul_le_of_le_one_left (frob_nonneg _) (clamp_le_one _)
    · have hne : ∀ᵐ s ∂volume.restrict unitTime, s ≠ a :=
        ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton a))
      filter_upwards [hne, ae_restrict_mem unitTime_meas] with s hsa hs
      rcases lt_or_gt_of_ne hsa with hlt | hgt
      · have h1 : ∀ n, u n s = tailPath v a s := fun n => by
          simp only [u, indicator_of_mem hs]
          rw [clamp_of_nonpos (by nlinarith [hn n]), zero_smul, tailPath,
            indicator_of_notMem fun h' => absurd h'.1 (not_le.2 hlt)]
        simp only [h1]; exact tendsto_const_nhds
      · obtain ⟨m, hm⟩ := exists_nat_gt (1 / (s - a))
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop m] with n hnm
        have h2 : (m : ℝ) ≤ n := by exact_mod_cast hnm
        have h3 : 0 < s - a := sub_pos.2 hgt
        have h4 : 1 ≤ (s - a) * ((n : ℝ) + 1) := by
          rw [div_lt_iff₀ h3] at hm; nlinarith
        simp only [u, indicator_of_mem hs]
        rw [clamp_of_one_le h4, one_smul, tailPath, indicator_of_mem (show s ∈ Ico a 1 from ⟨hgt.le, hs.2⟩)]
  simp only [hzero] at hlim
  rw [pair_comm]
  exact (tendsto_nhds_unique hlim tendsto_const_nhds)

end SpinGlass
