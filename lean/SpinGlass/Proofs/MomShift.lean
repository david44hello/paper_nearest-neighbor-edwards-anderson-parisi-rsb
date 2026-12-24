-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.MomDefs

/-! Rounding finitely many profiles with a common shift, so that few edges are cut. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass

/-- The integral over the shift of the change of the integer part. -/
theorem floor_shift (p q : ℝ) :
    ∫ u in (0 : ℝ)..1, (if ⌊p + u⌋ = ⌊q + u⌋ then (0 : ℝ) else 1) ≤ |p - q| := by
  wlog h : p ≤ q generalizing p q
  · have := this q p (not_le.mp h).le
    rw [abs_sub_comm]
    simpa [eq_comm] using this
  -- the integral of the integer part
  have hmeas : ∀ r : ℝ, Measurable fun u : ℝ => (⌊r + u⌋ : ℝ) := fun r =>
    (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
      (Int.measurable_floor.comp (measurable_const.add measurable_id))
  have hfr : ∀ r : ℝ, IntervalIntegrable (fun u : ℝ => Int.fract (r + u)) volume 0 1 := by
    intro r
    refine IntervalIntegrable.mono_fun' (g := fun _ => (1 : ℝ)) intervalIntegrable_const
      (measurable_fract.comp (measurable_const.add measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun u => ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  have hlin : ∀ r : ℝ, IntervalIntegrable (fun u : ℝ => r + u) volume 0 1 :=
    fun r => (continuous_const.add continuous_id).intervalIntegrable _ _
  have hfe : ∀ r u : ℝ, (⌊r + u⌋ : ℝ) = (r + u) - Int.fract (r + u) := fun r u =>
    (Int.self_sub_fract (r + u)).symm
  have hfi : ∀ r : ℝ, IntervalIntegrable (fun u : ℝ => (⌊r + u⌋ : ℝ)) volume 0 1 := by
    intro r
    simp only [hfe]
    exact (hlin r).sub (hfr r)
  have hper : ∀ r : ℝ, ∫ u in (0 : ℝ)..1, Int.fract (r + u) = ∫ u in (0 : ℝ)..1, Int.fract u := by
    intro r
    have h1 := intervalIntegral.integral_comp_add_left (fun u : ℝ => Int.fract u) (a := 0) (b := 1) r
    rw [h1, add_zero]
    have h2 : Function.Periodic (fun u : ℝ => Int.fract u) 1 := fun u => Int.fract_add_one u
    have h3 := h2.intervalIntegral_add_eq r 0
    simpa using h3
  have hint : ∀ r : ℝ, ∫ u in (0 : ℝ)..1, (⌊r + u⌋ : ℝ) =
      r + (∫ u in (0 : ℝ)..1, u) - ∫ u in (0 : ℝ)..1, Int.fract u := by
    intro r
    simp only [hfe]
    rw [intervalIntegral.integral_sub (hlin r) (hfr r), hper r,
      intervalIntegral.integral_add (g := fun u : ℝ => u) intervalIntegrable_const
        (continuous_id.intervalIntegrable _ _)]
    simp
  have hle : ∀ u : ℝ, (if ⌊p + u⌋ = ⌊q + u⌋ then (0 : ℝ) else 1) ≤ ⌊q + u⌋ - ⌊p + u⌋ := by
    intro u
    have h1 : ⌊p + u⌋ ≤ ⌊q + u⌋ := Int.floor_le_floor (by linarith)
    split_ifs with h2
    · rw [h2]; simp
    · have h3 : ⌊p + u⌋ + 1 ≤ ⌊q + u⌋ := lt_of_le_of_ne h1 h2
      have h4 : ((⌊p + u⌋ : ℤ) : ℝ) + 1 ≤ ⌊q + u⌋ := by exact_mod_cast h3
      linarith
  have hif : IntervalIntegrable (fun u : ℝ => if ⌊p + u⌋ = ⌊q + u⌋ then (0 : ℝ) else 1) volume 0 1 := by
    refine IntervalIntegrable.mono_fun' (g := fun _ => (1 : ℝ)) intervalIntegrable_const
      (Measurable.aestronglyMeasurable (Measurable.ite ?_ measurable_const measurable_const))
      (Eventually.of_forall fun u => ?_)
    · exact measurableSet_eq_fun (Int.measurable_floor.comp (measurable_const.add measurable_id))
        (Int.measurable_floor.comp (measurable_const.add measurable_id))
    · dsimp only; split_ifs <;> simp
  calc _ ≤ ∫ u in (0 : ℝ)..1, ((⌊q + u⌋ : ℝ) - ⌊p + u⌋) :=
        intervalIntegral.integral_mono_on zero_le_one hif ((hfi q).sub (hfi p)) fun u _ => hle u
    _ = q - p := by rw [intervalIntegral.integral_sub (hfi q) (hfi p), hint, hint]; ring
    _ ≤ |p - q| := by rw [abs_sub_comm]; exact le_abs_self _

theorem exists_shift {n : ℕ} {Q : Type} [Fintype Q] (w : Q → Fin n → ℝ)
    (P : Fin n → Fin n → ℝ) (hP : ∀ x y, 0 ≤ P x y) :
    ∃ u ∈ Set.Icc (0 : ℝ) 1, ∀ D : Fin n → Fin n → ℝ,
      (∀ x y, (∀ a, ⌊w a x + u⌋ = ⌊w a y + u⌋) → D x y ≤ 0) → (∀ x y, D x y ≤ P x y) →
        ∑ x, ∑ y, D x y ≤ ∑ a, ∑ x, ∑ y, P x y * |w a x - w a y| := by
  let one : Q → Fin n → Fin n → ℝ → ℝ := fun a x y u =>
    if ⌊w a x + u⌋ = ⌊w a y + u⌋ then 0 else 1
  have hone : ∀ a x y u, 0 ≤ one a x y u := fun a x y u => by simp only [one]; split_ifs <;> simp
  have hi : ∀ a x y, IntervalIntegrable (one a x y) volume 0 1 := by
    intro a x y
    refine IntervalIntegrable.mono_fun' (g := fun _ => (1 : ℝ)) intervalIntegrable_const
      (Measurable.aestronglyMeasurable (Measurable.ite ?_ measurable_const measurable_const))
      (Eventually.of_forall fun u => ?_)
    · exact measurableSet_eq_fun (Int.measurable_floor.comp (measurable_const.add measurable_id))
        (Int.measurable_floor.comp (measurable_const.add measurable_id))
    · dsimp only [one]; split_ifs <;> simp
  let G : ℝ → ℝ := fun u => ∑ a, ∑ x, ∑ y, P x y * one a x y u
  have hsumi : ∀ {J : Type} (S : Finset J) (f : J → ℝ → ℝ),
      (∀ j ∈ S, IntervalIntegrable (f j) volume 0 1) →
        IntervalIntegrable (fun u => ∑ j ∈ S, f j u) volume 0 1 := by
    intro J S f hf
    have h := IntervalIntegrable.sum S hf
    have e : (fun u => ∑ j ∈ S, f j u) = ∑ j ∈ S, f j := by funext u; simp
    rw [e]; exact h
  have hG1 : ∀ a x, IntervalIntegrable (fun u => ∑ y, P x y * one a x y u) volume 0 1 := fun a x =>
    hsumi _ _ fun y _ => (hi a x y).const_mul _
  have hG2 : ∀ a, IntervalIntegrable (fun u => ∑ x, ∑ y, P x y * one a x y u) volume 0 1 := fun a =>
    hsumi _ _ fun x _ => hG1 a x
  have hGi : IntervalIntegrable G volume 0 1 := hsumi _ _ fun a _ => hG2 a
  set B := ∑ a, ∑ x, ∑ y, P x y * |w a x - w a y| with hB
  have hint : ∫ u in (0 : ℝ)..1, G u ≤ B := by
    simp only [G]
    rw [intervalIntegral.integral_finsetSum fun a _ => hG2 a]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [intervalIntegral.integral_finsetSum fun x _ => hG1 a x]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [intervalIntegral.integral_finsetSum fun y _ => (hi a x y).const_mul _]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (floor_shift _ _) (hP x y)
  -- some shift is at most the mean
  have hex : ∃ u ∈ Set.Icc (0 : ℝ) 1, G u ≤ B := by
    by_contra hcon
    push Not at hcon
    have h1 : 0 < ∫ u in (0 : ℝ)..1, (G u - B) := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on (hGi.sub intervalIntegrable_const)
        (fun u hu => sub_pos.mpr (hcon u ⟨hu.1.le, hu.2.le⟩)) one_pos
    rw [intervalIntegral.integral_sub hGi intervalIntegrable_const] at h1
    simp at h1
    linarith
  obtain ⟨u, hu, hGu⟩ := hex
  refine ⟨u, hu, fun D hD0 hDP => le_trans ?_ hGu⟩
  have h1 : ∀ x y, D x y ≤ ∑ a, P x y * one a x y u := by
    intro x y
    have h0 : ∀ a ∈ Finset.univ, 0 ≤ P x y * one a x y u :=
      fun a _ => mul_nonneg (hP x y) (hone a x y u)
    by_cases h : ∀ a, ⌊w a x + u⌋ = ⌊w a y + u⌋
    · exact (hD0 x y h).trans (Finset.sum_nonneg h0)
    · push Not at h
      obtain ⟨a, ha⟩ := h
      refine (hDP x y).trans (le_trans ?_ (Finset.single_le_sum h0 (Finset.mem_univ a)))
      simp only [one, ha, ite_false, mul_one, le_refl]
  calc _ ≤ ∑ x, ∑ y, ∑ a, P x y * one a x y u :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => h1 x y
    _ = G u := by
        simp only [G]
        exact (Finset.sum_comm.trans (Finset.sum_congr rfl fun x _ => Finset.sum_comm)).symm

end SpinGlass
