-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.HopfGrid

/-! Order properties of the lift and the projection. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass
variable {k : ℕ}

namespace UGrid
variable {K : ℕ}

theorem cell_le {i j : Fin K} {s r : ℝ} (hs : s ∈ cell K i) (hr : r ∈ cell K j) (h : s ≤ r) :
    i ≤ j := by
  have hK := i.pos
  have hpos : (0 : ℝ) < K := by exact_mod_cast hK
  rw [mem_cell_iff hK] at hs hr
  have h1 : ((i : ℕ) : ℝ) < (j : ℕ) + 1 := by nlinarith [hs.1, hr.2]
  have h2 : (i : ℕ) < (j : ℕ) + 1 := by exact_mod_cast h1
  exact Fin.le_def.2 (by omega)

theorem lift_qinf (hK : 0 < K) {x : UGrid k K} (hx : x ∈ cone k K) : Qinf (lift x) := by
  refine ⟨⟨fun s hs => lift_outside x hs, fun s hs => ?_, fun s hs r hr hsr => ?_⟩,
    ∑ j, frob (block x j), fun s hs => ?_⟩
  · obtain ⟨j, hj⟩ := exists_cell hK hs
    refine ⟨?_, by rw [lift_apply x hj]; exact hx.1 j⟩
    refine continuousWithinAt_const.congr_of_eventuallyEq (f := fun _ => block x j) ?_
      (lift_apply x hj)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hj.2)]
      with r h1 h2
    exact lift_apply x (show r ∈ cell K j from ⟨hj.1.trans h1, h2⟩)
  · obtain ⟨i, hi⟩ := exists_cell hK hs
    obtain ⟨j, hj⟩ := exists_cell hK hr
    rw [lift_apply x hi, lift_apply x hj]
    exact hx.2 i j (cell_le hi hj hsr)
  · obtain ⟨j, hj⟩ := exists_cell hK hs
    rw [lift_apply x hj]
    exact Finset.single_le_sum (f := fun j => frob (block x j)) (fun _ _ => frob_nonneg _)
      (Finset.mem_univ j)

theorem proj_mem (hK : 0 < K) {q : Path k} (hq : Q2 q) : proj K q ∈ cone k K := by
  have hpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hint : ∀ (j : Fin K) (v : Vec k),
      IntegrableOn (fun s => dotM (q s) (outer v v)) (cell K j) := fun j v =>
    (dotM_integrable (q := fun _ => outer v v) hq.l2 (fun _ _ => memLp_const _)).mono_set
      (cell_subset j)
  refine ⟨fun j => psd_iff.2 ⟨block_symm _ j, fun v => ?_⟩, fun i j hij =>
    psd_iff.2 ⟨(block_symm _ j).sub (block_symm _ i), fun v => ?_⟩⟩
  · rw [dotM_block_proj hq.l2 hq.ordered.symm]
    exact mul_nonneg hpos.le (integral_nonneg fun s =>
      dotM_nonneg (hq.ordered.psd s) (outer_posSemidef v))
  · rw [dotM_sub_left, dotM_block_proj hq.l2 hq.ordered.symm,
      dotM_block_proj hq.l2 hq.ordered.symm, ← mul_sub]
    refine mul_nonneg hpos.le (sub_nonneg.2 ?_)
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    have hm := hq.ordered.monotoneOn v
    set c := dotM (q ((j : ℝ) / K)) (outer v v) with hc
    have hj0 : (j : ℝ) / K ∈ cell K j := ⟨le_rfl, by gcongr; linarith⟩
    have h1 : ∫ s in cell K i, dotM (q s) (outer v v) ≤ ∫ s in cell K i, c := by
      refine setIntegral_mono_on (hint i v) (integrableOn_const (by simp [cell]))
        (cell_meas _) fun s hs => hm (cell_subset i hs) (cell_subset j hj0) ?_
      refine hs.2.le.trans ?_
      gcongr
      exact_mod_cast Fin.lt_def.1 hlt
    have h2 : ∫ s in cell K j, c ≤ ∫ s in cell K j, dotM (q s) (outer v v) :=
      setIntegral_mono_on (integrableOn_const (by simp [cell])) (hint j v)
        (cell_meas _) fun s hs => hm (cell_subset j hj0) (cell_subset j hs) hs.1
    rw [setIntegral_const, cell_volume hK] at h1 h2
    exact h1.trans h2

/-- The covariance inequality on one cell. -/
theorem cell_covariance (hK : 0 < K) {z q : Path k} (hz : Q2 z) (hq : Q2 q) (j : Fin K) :
    dotM (block (proj K z) j) (block (proj K q) j) ≤ K * ∫ s in cell K j, dotM (z s) (q s) := by
  have hpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hres : ∀ {p r : Path k}, L2P p → L2P r →
      IntegrableOn (fun s => dotM (p s) (r s)) (cell K j) := fun hp hr =>
    (dotM_integrable hp hr).mono_set (cell_subset j)
  have hconst : ∀ A : Mat k, L2P (fun _ => A) := fun A _ _ => memLp_const _
  set Z := block (proj K z) j with hZ
  set Q := block (proj K q) j with hQ
  set c := ∫ s in cell K j, dotM (z s) (q s) with hc
  have hz1 : ∀ A, ∫ s in cell K j, dotM (z s) A = (K : ℝ)⁻¹ * dotM Z A := fun A => by
    rw [hZ, dotM_block_proj hz.l2 hz.ordered.symm, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  have hq1 : ∀ A, ∫ s in cell K j, dotM A (q s) = (K : ℝ)⁻¹ * dotM A Q := fun A => by
    simp only [dotM_comm A]
    rw [hQ, dotM_block_proj hq.l2 hq.ordered.symm, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  -- the integral in `s` for fixed `r`
  have h1 : ∀ r ∈ cell K j, 0 ≤ c - (K : ℝ)⁻¹ * dotM Z (q r) - (K : ℝ)⁻¹ * dotM (z r) Q
      + (K : ℝ)⁻¹ * dotM (z r) (q r) := by
    intro r hr
    have h0 : 0 ≤ ∫ s in cell K j, (dotM (z s) (q s) - dotM (z s) (q r) - dotM (z r) (q s)
        + dotM (z r) (q r)) := by
      refine setIntegral_nonneg (cell_meas _) fun s hs => ?_
      have he : dotM (z s) (q s) - dotM (z s) (q r) - dotM (z r) (q s) + dotM (z r) (q r)
          = dotM (z s - z r) (q s - q r) := by
        rw [dotM_sub_left, dotM_sub_right, dotM_sub_right]; ring
      rw [he]
      have hs' := cell_subset j hs
      have hr' := cell_subset j hr
      rcases le_total r s with h | h
      · exact dotM_nonneg (hz.ordered.2.2 r hr' s hs' h) (hq.ordered.2.2 r hr' s hs' h)
      · have := dotM_nonneg (hz.ordered.2.2 s hs' r hr' h) (hq.ordered.2.2 s hs' r hr' h)
        rw [dotM_sub_left, dotM_sub_right, dotM_sub_right] at this ⊢
        linarith
    have i1 := hres hz.l2 hq.l2
    have i2 := hres hz.l2 (hconst (q r))
    have i3 := hres (hconst (z r)) hq.l2
    have i4 : IntegrableOn (fun _ : ℝ => dotM (z r) (q r)) (cell K j) :=
      integrableOn_const (by simp [cell])
    have e1 := integral_add ((i1.sub i2).sub i3) i4
    have e2 := integral_sub (i1.sub i2) i3
    have e3 := integral_sub i1 i2
    simp only [Pi.sub_apply] at e1 e2 e3
    rw [e1, e2, e3, hz1, hq1, setIntegral_const, cell_volume hK, smul_eq_mul] at h0
    exact h0
  -- the integral in `r`
  have h2 : 0 ≤ ∫ r in cell K j, (c - (K : ℝ)⁻¹ * dotM Z (q r) - (K : ℝ)⁻¹ * dotM (z r) Q
      + (K : ℝ)⁻¹ * dotM (z r) (q r)) := setIntegral_nonneg (cell_meas _) h1
  have j0 : IntegrableOn (fun _ : ℝ => c) (cell K j) := integrableOn_const (by simp [cell])
  have j1 := (hres (hconst Z) hq.l2).const_mul (K : ℝ)⁻¹
  have j2 := (hres hz.l2 (hconst Q)).const_mul (K : ℝ)⁻¹
  have j3 := (hres hz.l2 hq.l2).const_mul (K : ℝ)⁻¹
  have e1 := integral_add ((j0.sub j1).sub j2) j3
  have e2 := integral_sub (j0.sub j1) j2
  have e3 := integral_sub j0 j1
  simp only [Pi.sub_apply] at e1 e2 e3
  rw [e1, e2, e3, integral_const_mul, integral_const_mul, integral_const_mul, hq1, hz1,
    setIntegral_const, cell_volume hK, smul_eq_mul, ← hc] at h2
  have h3 : 0 ≤ (K : ℝ)⁻¹ * (c - (K : ℝ)⁻¹ * dotM Z Q) := by linarith
  have h4 := nonneg_of_mul_nonneg_right h3 (inv_pos.2 hpos)
  have h5 : (K : ℝ)⁻¹ * dotM Z Q ≤ c := by linarith
  rwa [inv_mul_le_iff₀ hpos] at h5

/-- `z - P_K z` is in the dual cone. -/
theorem sub_proj_dual (hK : 0 < K) {z : Path k} (hz : Q2 z) :
    PathDual (z - lift (proj K z)) := by
  have hpos : (0 : ℝ) < K := by exact_mod_cast hK
  intro q hq
  rw [pair_sub_left hz.l2 (lift_l2 _) hq.l2, pair_comm (lift _), pair_lift hK hq.l2 hq.ordered.symm,
    real_inner_comm, inner_eq hK, pair, integral_cells hK (dotM_integrable hz.l2 hq.l2),
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun j _ => sub_nonneg.2 ?_
  rw [inv_mul_le_iff₀ hpos]
  exact cell_covariance hK hz hq j

/-- The dual cone of the grid cone goes into the dual cone of the paths. -/
theorem dual_lift (hK : 0 < K) {x y : UGrid k K} (h : x - y ∈ dualCone (cone k K)) :
    PathDual (lift x - lift y) := by
  intro q hq
  rw [← lift_sub, pair_comm, pair_lift hK hq.l2 hq.ordered.symm, real_inner_comm]
  exact h _ (proj_mem hK hq)
end UGrid

end SpinGlass
