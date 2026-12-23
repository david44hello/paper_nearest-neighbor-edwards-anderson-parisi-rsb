-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.MomNorm

/-! The deterministic step from a profile that is almost fixed by `S` to the local overlap. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass

theorem sync_det (N : Network) {z r : Site N → ℝ} (hz : ∀ x, |z x| ≤ 1) (hr : ∀ x, |r x| ≤ 1)
    {ε u : ℝ} (hε : sqNorm N (act N.S fun x => z x - r x) ≤ ε)
    (hu : sqNorm N (fun x => r x - act N.S r x) ≤ u) :
    |sqNorm N (act N.S z) - quad N N.S z| ≤ 4 * Real.sqrt ε + 3 * Real.sqrt u ∧
      edgeSq N z ≤ 4 * Real.sqrt ε + 6 * Real.sqrt u := by
  have hSz : ∀ x, |act N.S z x| ≤ 1 := abs_act_le N.isKernel hz
  have h1 : Real.sqrt (sqNorm N (act N.S fun x => z x - r x)) ≤ Real.sqrt ε := Real.sqrt_le_sqrt hε
  have h2 : Real.sqrt (sqNorm N (fun x => r x - act N.S r x)) ≤ Real.sqrt u := Real.sqrt_le_sqrt hu
  -- the local overlap is close to the profile
  have h3 : Real.sqrt (sqNorm N fun x => act N.S z x - r x) ≤ Real.sqrt ε + Real.sqrt u := by
    have h := sqrt_sqNorm_add N (act N.S fun x => z x - r x) fun x => -(r x - act N.S r x)
    rw [sqNorm_neg] at h
    have e : (fun x => act N.S (fun x => z x - r x) x + -(r x - act N.S r x)) =
        fun x => act N.S z x - r x := by funext x; rw [act_sub]; ring
    rw [e] at h
    linarith
  constructor
  · have ha : |sqNorm N (act N.S z) - sqNorm N r| ≤ 2 * (Real.sqrt ε + Real.sqrt u) := by
      have e : sqNorm N (act N.S z) - sqNorm N r =
          avg N fun x => (act N.S z x - r x) * (act N.S z x + r x) := by
        unfold sqNorm; rw [← avg_sub]; congr 1; funext x; ring
      rw [e]
      calc _ ≤ avg N fun x => |(act N.S z x - r x) * (act N.S z x + r x)| := abs_avg_le N _
        _ ≤ avg N fun x => 2 * |act N.S z x - r x| := avg_mono N fun x => by
            rw [abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
              (by linarith [hSz x, hr x])) (abs_nonneg _)
        _ ≤ _ := by
            rw [avg_mul]
            exact mul_le_mul_of_nonneg_left ((avg_abs_le_sqrt N _).trans h3) zero_le_two
    have hb : |sqNorm N r - quad N N.S r| ≤ Real.sqrt u := by
      have e : sqNorm N r - quad N N.S r = avg N fun x => r x * (r x - act N.S r x) := by
        unfold sqNorm quad; rw [← avg_sub]; congr 1; funext x; ring
      rw [e]
      calc _ ≤ avg N fun x => |r x * (r x - act N.S r x)| := abs_avg_le N _
        _ ≤ avg N fun x => |r x - act N.S r x| := avg_mono N fun x => by
            rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hr x)
        _ ≤ _ := (avg_abs_le_sqrt N _).trans h2
    have hc := (quad_close N N.isKernel hz hr).trans (mul_le_mul_of_nonneg_left h1 zero_le_two)
    rw [abs_le] at ha hb hc ⊢
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2]
  · rw [edgeSq_eq]
    set w : Site N → ℝ := fun x => act N.S z x - r x with hw
    have h4 : Real.sqrt (sqNorm N fun x => act N.S z x - act N.S (act N.S z) x) ≤
        2 * Real.sqrt ε + 3 * Real.sqrt u := by
      have h5 := sqrt_sqNorm_add N (fun x => r x - act N.S r x) fun x => w x - act N.S w x
      have h6 := sqrt_sqNorm_add N w fun x => -act N.S w x
      rw [sqNorm_neg] at h6
      have h7 := Real.sqrt_le_sqrt (sqNorm_act_le N N.isKernel w)
      have e : (fun x => r x - act N.S r x + (w x - act N.S w x)) =
          fun x => act N.S z x - act N.S (act N.S z) x := by
        funext x; simp only [hw]; rw [act_sub]; ring
      have e' : (fun x => w x + -act N.S w x) = fun x => w x - act N.S w x := by
        funext x; ring
      rw [e] at h5
      rw [e'] at h6
      linarith
    have h5 : avg N (fun x => act N.S z x * (act N.S z x - act N.S (act N.S z) x)) ≤
        avg N fun x => |act N.S z x - act N.S (act N.S z) x| := avg_mono N fun x => by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hSz x)
    have h6 := avg_abs_le_sqrt N fun x => act N.S z x - act N.S (act N.S z) x
    linarith

end SpinGlass
