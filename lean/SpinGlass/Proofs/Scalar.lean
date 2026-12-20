-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Defs.TwoSpin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The continued moment and its increasing inverse. -/
public section
noncomputable section
open Filter Set Topology
namespace SpinGlass

variable {S : Scalar}

theorem gamma_derivative (h : Heat S) {t : ℝ} (ht : S.Q ≤ t) :
    0 < deriv S.Γ t ∧ deriv S.Γ t ≤ 1 := by
  rw [(h.ito t ht).deriv]
  have hβ : 0 < S.β := lt_trans zero_lt_one S.cold
  have hdec : S.decay t ≤ 1 := by
    unfold Scalar.decay
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sub_nonneg.mpr ht))
      (by norm_num)
  have hbound := (h.translated t ht).trans
    (mul_le_of_le_one_left (h.positive S.Q le_rfl).le hdec)
  exact ⟨mul_pos (pow_pos hβ 2) (h.positive t ht),
    (mul_le_mul_of_nonneg_left hbound (sq_nonneg S.β)).trans h.atQ⟩

theorem gamma_strict (h : Heat S) : StrictMonoOn S.Γ (Ici S.Q) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici S.Q)
    (fun t ht => (h.ito t ht).continuousAt.continuousWithinAt)
  exact fun t ht => (gamma_derivative h (interior_subset ht)).1

theorem gamma_limit (h : Heat S) : Tendsto S.Γ atTop (𝓝 1) := by
  have hβ : 0 < S.β := lt_trans zero_lt_one S.cold
  have shift : Tendsto (fun t : ℝ => t - S.Q) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (b+S.Q)] with t ht
    exact le_sub_iff_add_le.mpr ht
  have hdec : Tendsto S.decay atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((shift.const_mul_atTop_of_neg (show -(S.β^2) < 0 by exact neg_neg_of_pos (pow_pos hβ 2))).atBot_div_const
        (show (0:ℝ) < 2 by norm_num))
  have hsmall : Tendsto (fun t => S.decay t * (1 - S.Q)) atTop (𝓝 0) := by
    simpa using hdec.mul_const (1 - S.Q)
  have hg : Tendsto (fun t => 1 - S.Γ t) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsmall
      ((eventually_ge_atTop S.Q).mono fun t ht => (h.gap t ht).1)
      ((eventually_ge_atTop S.Q).mono fun t ht => (h.gap t ht).2)
  simpa only [sub_zero, sub_sub_cancel] using hg.const_sub 1

theorem gamma_contact (h : Heat S) : S.Γ S.Q = S.Q :=
  h.fixed S.Q ⟨S.interior.1.le,le_rfl⟩

private theorem gamma_mono (h : Heat S) : StrictMonoOn S.Γ (Ici 0) := by
  intro x hx y hy hxy
  rcases le_or_gt x S.Q with hxQ | hxQ
  · rw [h.fixed x ⟨hx,hxQ⟩]
    rcases le_or_gt y S.Q with hyQ | hyQ
    · rwa [h.fixed y ⟨hy,hyQ⟩]
    · have hgt := gamma_strict h ((mem_Ici.mpr le_rfl)) (mem_Ici.mpr hyQ.le) hyQ
      rw [gamma_contact h] at hgt
      exact hxQ.trans_lt hgt
  · exact gamma_strict h hxQ.le (hxQ.trans hxy).le hxy

theorem gamma_deficit (h : Heat S) : MonotoneOn (fun t => t - S.Γ t) (Ici 0) := by
  have above : MonotoneOn (fun t => t - S.Γ t) (Ici S.Q) := by
    intro x hx y hy hxy
    have b : ∀ t ∈ Ici S.Q, ‖deriv S.Γ t‖ ≤ 1 := by
      intro t ht
      rw [Real.norm_eq_abs, abs_of_pos (gamma_derivative h ht).1]
      exact (gamma_derivative h ht).2
    have hr := (convex_Ici S.Q).norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (h.ito t ht).differentiableAt) b hx hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy)] at hr
    linarith [le_abs_self (S.Γ y - S.Γ x)]
  intro x hx y hy hxy
  change x - S.Γ x ≤ y - S.Γ y
  rcases le_or_gt x S.Q with hxQ | hxQ
  · rw [h.fixed x ⟨hx,hxQ⟩]
    rcases le_or_gt y S.Q with hyQ | hyQ
    · simp [h.fixed y ⟨hy,hyQ⟩]
    · simpa only [gamma_contact h, sub_self] using
        above (mem_Ici.mpr le_rfl) (mem_Ici.mpr hyQ.le) hyQ.le
  · exact above hxQ.le (hxQ.le.trans hxy) hxy

theorem gamma_surjective (h : Heat S) (v : ℝ) (hv : v ∈ Ico (0:ℝ) 1) :
    ∃ x : ℝ, 0 ≤ x ∧ S.Γ x = v := by
  rcases le_or_gt v S.Q with hvQ | hvQ
  · exact ⟨v,hv.1,h.fixed v ⟨hv.1,hvQ⟩⟩
  obtain ⟨b, hb, hgb⟩ :=
    ((eventually_ge_atTop S.Q).and ((gamma_limit h).eventually (lt_mem_nhds hv.2))).exists
  have hcont : ContinuousOn S.Γ (Icc S.Q b) :=
    fun t ht => (h.ito t ht.1).continuousAt.continuousWithinAt
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc hb hcont
    (show v ∈ Icc (S.Γ S.Q) (S.Γ b) from ⟨(gamma_contact h).trans_le hvQ.le, hgb.le⟩)
  exact ⟨x,S.interior.1.le.trans hx.1,he⟩

theorem inverse_excess (S : Scalar) (h : Heat S) :
    ∃ t : ℝ → ℝ, (∀ v ∈ Ico (0:ℝ) 1,
      0 ≤ t v ∧ S.Γ (t v) = v ∧ (∀ x ≥ 0, S.Γ x = v → x = t v) ∧
      0 ≤ t v - v ∧ (v ≤ S.Q → t v - v = 0)) ∧
    MonotoneOn (fun v => t v - v) (Ico 0 1) := by
  classical
  have allv (v : ℝ) : ∃ x : ℝ, v ∈ Ico (0:ℝ) 1 → 0 ≤ x ∧ S.Γ x = v := by
    by_cases hv : v ∈ Ico (0:ℝ) 1
    · obtain ⟨x,hx⟩ := gamma_surjective h v hv
      exact ⟨x, fun _ => hx⟩
    exact ⟨0, fun hp => (hv hp).elim⟩
  choose t ht using allv
  refine ⟨t, ?_, ?_⟩
  · intro v hv
    obtain ⟨hx, he⟩ := ht v hv
    have uniq : ∀ x ≥ 0, S.Γ x = v → x = t v :=
      fun x h0 hg => (gamma_mono h).injOn h0 hx (hg.trans he.symm)
    refine ⟨hx,he,uniq,?_,?_⟩
    · simpa only [he, h.fixed 0 ⟨le_rfl,S.interior.1.le⟩, sub_self] using
        gamma_deficit h (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
    · intro hvQ
      exact sub_eq_zero.mpr (uniq v hv.1 (h.fixed v ⟨hv.1,hvQ⟩)).symm
  · intro v hv w hw hvw
    obtain ⟨hv0,hev⟩ := ht v hv
    obtain ⟨hw0,hew⟩ := ht w hw
    have htw : t v ≤ t w := by
      by_contra! hn
      have hlt := gamma_mono h hw0 hv0 hn
      linarith
    simpa only [hev,hew] using gamma_deficit h hv0 hw0 htw

end SpinGlass
