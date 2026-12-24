-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.GapDefs
public import SpinGlass.Proofs.ExtDense

/-! Bounded almost everywhere convergence of paths, and pairings of scalar paths. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass.Gap

theorem dotM_tendsto {k : ℕ} {A : ℕ → Mat k} {D : Mat k} (h : Tendsto A atTop (𝓝 D)) :
    Tendsto (fun n => dotM (A n) (A n)) atTop (𝓝 (dotM D D)) := by
  have he : ∀ i j, Tendsto (fun n => A n i j) atTop (𝓝 (D i j)) := fun i j => by
    have hc : Continuous fun M : Mat k => M i j := by fun_prop
    exact hc.continuousAt.tendsto.comp h
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (he i j).mul (he i j)

/-- Bounded almost everywhere convergence implies convergence in the norm. -/
theorem normTwo_tendsto {k : ℕ} {q : ℕ → Path k} {r : Path k} {B : ℝ} (hq : ∀ n, L2P (q n))
    (hr : L2P r) (hB : ∀ n, ∀ s ∈ unitTime, frob (q n s) ≤ B)
    (h : ∀ᵐ s ∂volume.restrict unitTime, Tendsto (fun n => q n s) atTop (𝓝 (r s))) :
    Tendsto (fun n => normTwo (q n - r)) atTop (𝓝 0) := by
  have h1 := tendsto_pair_of_ae hq hB hr h
  have h2 : Tendsto (fun n => pair (q n) (q n)) atTop (𝓝 (pair r r)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B * B)
      (fun n => (dotM_integrable (hq n) (hq n)).aestronglyMeasurable) (integrable_const _)
      (fun n => ?_) (h.mono fun s hs => ?_)
    · filter_upwards [ae_restrict_mem unitTime_meas] with s hs
      rw [Real.norm_eq_abs]
      exact (abs_dotM_le _ _).trans (mul_le_mul (hB n s hs) (hB n s hs) (frob_nonneg _)
        ((frob_nonneg _).trans (hB n s hs)))
    · exact dotM_tendsto hs
  have h3 : Tendsto (fun n => pair (q n - r) (q n - r)) atTop (𝓝 0) := by
    have h4 := (h2.sub (h1.const_mul 2)).add_const (pair r r)
    have h5 : pair r r - 2 * pair r r + pair r r = 0 := by ring
    rw [h5] at h4
    refine h4.congr fun n => ?_
    rw [pair_sub_left (hq n) hr ((hq n).sub hr), pair_sub_right (hq n) (hq n) hr,
      pair_sub_right hr (hq n) hr, pair_comm r (q n)]
    ring
  have h6 := h3.sqrt
  rwa [Real.sqrt_zero] at h6

theorem pair_onePath (f g : ℝ → ℝ) :
    pair (onePath f) (onePath g) = ∫ s in unitTime, f s * g s := by
  refine setIntegral_congr_fun unitTime_meas fun s hs => ?_
  simp only [onePath, indicator_of_mem hs]
  simp [dotM]

/-- The scalar path of a path of matrices of size one. -/
theorem onePath_entry {q : Path 1} (hq : OrderedPath q) : q = onePath fun s => q s 0 0 := by
  funext s
  by_cases hs : s ∈ unitTime
  · rw [onePath, indicator_of_mem hs]
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp
  · rw [onePath, indicator_of_notMem hs, hq.1 s hs]

/-- Weak limits: the slope of a limit. -/
theorem eq_of_tendsto {k : ℕ} {q : ℕ → Path k} {r r' : Path k} (hq : ∀ n, L2P (q n))
    (hr : L2P r) (hr' : L2P r') (h : Tendsto (fun n => normTwo (q n - r)) atTop (𝓝 0))
    (h' : Tendsto (fun n => normTwo (q n - r')) atTop (𝓝 0)) (ho : OrderedPath r)
    (ho' : OrderedPath r') : r = r' := by
  have h1 : normTwo (r - r') = 0 := by
    have h0 := h.add h'
    rw [add_zero] at h0
    refine le_antisymm (ge_of_tendsto h0 (Eventually.of_forall fun n => ?_)) (normTwo_nonneg _)
    have h2 := normTwo_add_le (hr.sub (hq n)) ((hq n).sub hr')
    rwa [sub_add_sub_cancel, normTwo_sub_comm r (q n)] at h2
  have h2 : pair (r - r') (r - r') = 0 := by rw [← normTwo_sq, h1]; norm_num
  refine ordered_ext ho ho' ?_
  have h3 := (setIntegral_eq_zero_iff_of_nonneg_ae (μ := volume) (s := unitTime)
    (Eventually.of_forall fun s => dotM_self_nonneg ((r - r') s))
    (dotM_integrable (hr.sub hr') (hr.sub hr'))).mp h2
  filter_upwards [h3] with s hs
  have h4 : frob ((r - r') s) = 0 := by rw [frob, hs]; simp
  exact sub_eq_zero.mp (frob_eq_zero h4)

end SpinGlass.Gap
