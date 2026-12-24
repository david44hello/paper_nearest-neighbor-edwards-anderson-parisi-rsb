-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.HopfPair

/-! The cone of ordered paths: algebra, integrability, special paths. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
namespace SpinGlass
variable {k : ℕ}

theorem OrderedPath.psd {q : Path k} (h : OrderedPath q) (s : ℝ) : (q s).PosSemidef := by
  by_cases hs : s ∈ unitTime
  · exact (h.2.1 s hs).2
  · rw [h.1 s hs]; exact Matrix.PosSemidef.zero
theorem OrderedPath.symm {q : Path k} (h : OrderedPath q) (s : ℝ) : (q s).IsSymm :=
  psd_symm (h.psd s)

theorem OrderedPath.monotoneOn {q : Path k} (h : OrderedPath q) (v : Vec k) :
    MonotoneOn (fun s => dotM (q s) (outer v v)) unitTime := fun s hs r hr hsr => by
  have := (psd_iff.mp (h.2.2 s hs r hr hsr)).2 v
  rw [dotM_sub_left] at this
  linarith

theorem OrderedPath.aemeasurable {q : Path k} (h : OrderedPath q) (i j : Fin k) :
    AEMeasurable (fun s => q s i j) (volume.restrict unitTime) := by
  have hv := fun v : Vec k =>
    aemeasurable_restrict_of_monotoneOn (μ := volume) unitTime_meas (h.monotoneOn v)
  have he : (fun s => q s i j) = _ := funext fun s => entry_polar (h.symm s) i j
  rw [he]
  exact (((hv _).sub (hv _)).sub (hv _)).div_const 2

theorem OrderedPath.l2_of {q : Path k} (h : OrderedPath q)
    (hi : IntegrableOn (fun s => dotM (q s) (q s)) unitTime) : L2P q := fun i j => by
  have hm := (h.aemeasurable i j).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm]
  refine Integrable.mono' hi (hm.pow 2) (Eventually.of_forall fun s => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← frob_sq]
  exact sq_le_sq' (abs_le.mp (abs_entry_le _ i j)).1 (abs_le.mp (abs_entry_le _ i j)).2

theorem Q2.ordered {q : Path k} (h : Q2 q) : OrderedPath q := h.1.1
theorem Q2.l2 {q : Path k} (h : Q2 q) : L2P q := h.ordered.l2_of h.2
theorem q2_of_l2 {q : Path k} (h : OrderedPath q) (h2 : L2P q) : Q2 q :=
  ⟨⟨h, frob_integrable h2⟩, dotM_integrable h2 h2⟩

theorem OrderedPath.l2_bdd {q : Path k} (h : OrderedPath q) {B : ℝ}
    (hB : ∀ s ∈ unitTime, frob (q s) ≤ B) : L2P q := fun i j =>
  MemLp.of_bound (h.aemeasurable i j).aestronglyMeasurable B
    ((ae_restrict_mem unitTime_meas).mono fun s hs => (abs_entry_le _ i j).trans (hB s hs))
theorem Qinf.ordered {q : Path k} (h : Qinf q) : OrderedPath q := h.1
theorem Qinf.l2 {q : Path k} (h : Qinf q) : L2P q := by
  obtain ⟨h1, B, hB⟩ := h; exact h1.l2_bdd hB
theorem Qinf.q2 {q : Path k} (h : Qinf q) : Q2 q := q2_of_l2 h.1 h.l2

theorem OrderedPath.zero : OrderedPath (0 : Path k) :=
  ⟨fun _ _ => rfl, fun _ _ => ⟨continuousWithinAt_const, Matrix.PosSemidef.zero⟩,
    fun _ _ _ _ _ => by simpa using Matrix.PosSemidef.zero⟩
theorem OrderedPath.add {p q : Path k} (hp : OrderedPath p) (hq : OrderedPath q) :
    OrderedPath (p + q) := by
  refine ⟨fun s hs => by simp [hp.1 s hs, hq.1 s hs], fun s hs =>
    ⟨(hp.2.1 s hs).1.add (hq.2.1 s hs).1, (hp.2.1 s hs).2.add (hq.2.1 s hs).2⟩,
    fun s hs r hr hsr => ?_⟩
  have := (hp.2.2 s hs r hr hsr).add (hq.2.2 s hs r hr hsr)
  convert this using 1
  simp only [Pi.add_apply]; abel
theorem OrderedPath.smul {p : Path k} (hp : OrderedPath p) {c : ℝ} (hc : 0 ≤ c) :
    OrderedPath (c • p) := by
  refine ⟨fun s hs => by simp [hp.1 s hs], fun s hs =>
    ⟨(hp.2.1 s hs).1.const_smul c, (hp.2.1 s hs).2.smul hc⟩, fun s hs r hr hsr => ?_⟩
  have := (hp.2.2 s hs r hr hsr).smul hc
  rwa [smul_sub] at this

theorem Q2.zero : Q2 (0 : Path k) := q2_of_l2 .zero .zero
theorem Q2.add {p q : Path k} (hp : Q2 p) (hq : Q2 q) : Q2 (p + q) :=
  q2_of_l2 (hp.ordered.add hq.ordered) (hp.l2.add hq.l2)
theorem Q2.smul {p : Path k} (hp : Q2 p) {c : ℝ} (hc : 0 ≤ c) : Q2 (c • p) :=
  q2_of_l2 (hp.ordered.smul hc) (hp.l2.smul c)
theorem Qinf.zero : Qinf (0 : Path k) := ⟨.zero, 0, fun _ _ => by simp⟩
theorem Qinf.add {p q : Path k} (hp : Qinf p) (hq : Qinf q) : Qinf (p + q) := by
  obtain ⟨hp, B, hB⟩ := hp; obtain ⟨hq, C, hC⟩ := hq
  exact ⟨hp.add hq, B + C, fun s hs => (frob_add_le _ _).trans (add_le_add (hB s hs) (hC s hs))⟩
theorem Qinf.smul {p : Path k} (hp : Qinf p) {c : ℝ} (hc : 0 ≤ c) : Qinf (c • p) := by
  obtain ⟨hp, B, hB⟩ := hp
  refine ⟨hp.smul hc, c * B, fun s hs => ?_⟩
  rw [Pi.smul_apply, frob_smul, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (hB s hs) hc

/-- The point `y + θ (z - y)` of a segment is in the cone. -/
theorem Q2.segment {y z : Path k} (hy : Q2 y) (hz : Q2 z) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Q2 (y + θ • (z - y)) := by
  have : y + θ • (z - y) = (1 - θ) • y + θ • z := by module
  rw [this]; exact (hy.smul (by linarith)).add (hz.smul h0)
theorem Qinf.segment {y z : Path k} (hy : Qinf y) (hz : Qinf z) {θ : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ ≤ 1) : Qinf (y + θ • (z - y)) := by
  have : y + θ • (z - y) = (1 - θ) • y + θ • z := by module
  rw [this]; exact (hy.smul (by linarith)).add (hz.smul h0)

theorem pair_nonneg {p q : Path k} (hp : OrderedPath p) (hq : OrderedPath q) : 0 ≤ pair p q :=
  integral_nonneg fun s => dotM_nonneg (hp.psd s) (hq.psd s)

/-- Paths between `0` and `D` are bounded by the trace of `D`. -/
theorem box_bound {D : Mat k} {p : Path k} (hp : OrderedPath p)
    (hD : ∀ s ∈ unitTime, (D - p s).PosSemidef) : ∀ s ∈ unitTime, frob (p s) ≤ D.trace :=
  fun s hs => frob_le_of_box (hp.psd s) (hD s hs)
theorem box_qinf {D : Mat k} {p : Path k} (hp : OrderedPath p)
    (hD : ∀ s ∈ unitTime, (D - p s).PosSemidef) : Qinf p := ⟨hp, _, box_bound hp hD⟩

theorem tail_qinf (v : Vec k) {a : ℝ} (ha : 0 ≤ a) : Qinf (tailPath v a) := by
  have hv := outer_posSemidef v
  have hin : ∀ s ∈ unitTime, tailPath v a s = if a ≤ s then outer v v else 0 := fun s hs => by
    simp only [tailPath, indicator, mem_Ico, hs.2, and_true]
  refine ⟨⟨fun s hs => ?_, fun s hs => ⟨?_, ?_⟩, fun s hs r hr hsr => ?_⟩, frob (outer v v),
    fun s hs => ?_⟩
  · exact indicator_of_notMem (fun h => hs ⟨ha.trans h.1, h.2⟩) _
  · by_cases h : a ≤ s
    · refine continuousWithinAt_const.congr_of_eventuallyEq (f := fun _ => outer v v) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs.2)]
          with r h1 h2
        exact indicator_of_mem (show r ∈ Ico a 1 from ⟨h.trans h1, h2⟩) _
      · exact indicator_of_mem (show s ∈ Ico a 1 from ⟨h, hs.2⟩) _
    · refine continuousWithinAt_const.congr_of_eventuallyEq (f := fun _ => (0 : Mat k)) ?_ ?_
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (not_le.mp h))] with r h2
        exact indicator_of_notMem (fun h' => absurd h'.1 (not_le.mpr h2)) _
      · exact indicator_of_notMem (fun h' => h h'.1) _
  · rw [hin s hs]; split_ifs
    exacts [hv, .zero]
  · rw [hin s hs, hin r hr]
    split_ifs with h1 h2 h2
    · simpa using Matrix.PosSemidef.zero
    · simpa using hv
    · exact absurd (h2.trans hsr) h1
    · simpa using Matrix.PosSemidef.zero
  · rw [hin s hs]; split_ifs
    exacts [le_rfl, by simpa using frob_nonneg _]

theorem ramp_qinf : Qinf (rampPath k) := by
  have hin : ∀ s ∈ unitTime, rampPath k s = s • (1 : Mat k) := fun s hs => indicator_of_mem hs _
  refine ⟨⟨fun s hs => indicator_of_notMem hs _, fun s hs => ⟨?_, ?_⟩, fun s hs r hr hsr => ?_⟩,
    frob (1 : Mat k), fun s hs => ?_⟩
  · refine ContinuousWithinAt.congr_of_eventuallyEq (f := fun s : ℝ => s • (1 : Mat k))
      (by fun_prop) ?_ (hin s hs)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs.2)]
      with r h1 h2
    exact hin r ⟨hs.1.trans h1, h2⟩
  · rw [hin s hs]; exact Matrix.PosSemidef.one.smul hs.1
  · rw [hin s hs, hin r hr, ← sub_smul]; exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hsr)
  · rw [hin s hs, frob_smul, abs_of_nonneg hs.1]
    exact mul_le_of_le_one_left (frob_nonneg _) hs.2.le

/-- A closed condition that holds almost everywhere holds at every time, by right-continuity. -/
theorem forall_of_ae {f : ℝ → Mat k} {S : Set (Mat k)} (hS : IsClosed S)
    (hf : ∀ s ∈ unitTime, ContinuousWithinAt f (Ici s) s)
    (h : ∀ᵐ s ∂volume.restrict unitTime, f s ∈ S) : ∀ s ∈ unitTime, f s ∈ S := by
  intro s hs
  have hfr : ∃ᶠ r in 𝓝[>] s, f r ∈ S := by
    intro hcon
    have h1 : ∀ᶠ r in 𝓝[>] s, r < 1 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs.2)
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hcon.and h1)
    have hu' : s < u := hu
    rw [ae_restrict_iff' unitTime_meas, ae_iff] at h
    have h2 : volume (Ioo s u) ≤ 0 := by
      rw [← h]
      refine measure_mono fun r hr => ?_
      have := hsub hr
      simp only [mem_ofPred_eq, Classical.not_imp]
      exact ⟨⟨hs.1.trans hr.1.le, this.2⟩, this.1⟩
    rw [Real.volume_Ioo, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h2
    linarith
  have hc : Tendsto f (𝓝[>] s) (𝓝 (f s)) := (hf s hs).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  exact hS.mem_of_frequently_of_tendsto hfr hc

/-- Two ordered paths that agree almost everywhere are equal. -/
theorem ordered_ext {p q : Path k} (hp : OrderedPath p) (hq : OrderedPath q)
    (h : p =ᵐ[volume.restrict unitTime] q) : p = q := by
  have h1 := forall_of_ae (f := fun s => p s - q s) (S := {0}) isClosed_singleton
    (fun s hs => (hp.2.1 s hs).1.sub (hq.2.1 s hs).1) (h.mono fun s hs => by simp [hs])
  funext s
  by_cases hs : s ∈ unitTime
  · exact sub_eq_zero.mp (h1 s hs)
  · rw [hp.1 s hs, hq.1 s hs]

end SpinGlass
