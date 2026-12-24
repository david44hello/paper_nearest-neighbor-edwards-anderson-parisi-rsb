-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.GapGood
public import SpinGlass.Proofs.GapDefs

/-! The gain (5.5) near the ends of the interval. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass.Gap

/-- The slope at a point of the segment gives a better lower bound. -/
theorem segment_bound {k : ℕ} {ν : FiniteLaw k} {ψ : Path k → ℝ} {p : Path k → Path k}
    (hc : Convex ν ψ p) {y q : Path k} (hy : Q2 y) (hq : Q2 q) {t : ℝ} (ht : 1 < t) :
    ψ y + pair (p y) (q - y) +
      (ψ q - ψ (q + t⁻¹ • (y - q)) - pair (p (q + t⁻¹ • (y - q))) (q - (q + t⁻¹ • (y - q)))) ≤
      ψ q := by
  have ht0 : 0 < t := by linarith
  set z := q + t⁻¹ • (y - q) with hz
  have hti : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht
  have hti0 : 0 < t⁻¹ := inv_pos.mpr ht0
  have hzQ : Q2 z := by
    have h1 : z = y + (1 - t⁻¹) • (q - y) := by rw [hz]; module
    rw [h1]; exact Q2.segment hy hq (by linarith) (by linarith)
  have hd : L2P (q - y) := hq.l2.sub hy.l2
  have hpy := hc.slope_l2 hy
  have hpz := hc.slope_l2 hzQ
  have e1 : z - y = (1 - t⁻¹) • (q - y) := by rw [hz]; module
  have e2 : y - z = -(1 - t⁻¹) • (q - y) := by rw [hz]; module
  have e3 : q - z = t⁻¹ • (q - y) := by rw [hz]; module
  have h1 := hc.support y z hy hzQ
  have h2 := hc.support z y hzQ hy
  rw [e1, pair_smul_right] at h1
  rw [e2, pair_smul_right] at h2
  rw [e3, pair_smul_right]
  have h3 : pair (p y) (q - y) ≤ pair (p z) (q - y) := by
    have : 0 ≤ (1 - t⁻¹) * (pair (p z) (q - y) - pair (p y) (q - y)) := by linarith
    have := nonneg_of_mul_nonneg_right this (by linarith)
    linarith
  nlinarith

theorem bad_gain {κ : ℝ} (hκ : 0 < κ) : ∃ η : ℝ, 0 < η ∧ ∀ v t : ℝ, |v| < 1 → 2 ≤ t →
    ∀ (ψ : Path 2 → ℝ) (p : Path 2 → Path 2), Convex (pairLaw v) ψ p →
    ∀ y q : Path 2, Q2 y → Q2 q → TraceBound y (2 * κ * t) →
      (∀ s ∈ Ico (1 / 2 : ℝ) 1, y s = (κ * t) • sym2 1 (sg v)) →
      (∀ s ∈ unitTime, ((2 * κ) • (1 : Mat 2) - q s).PosSemidef) →
      ψ y + pair (p y) (q - y) + η ≤ ψ q := by
  have hmod := modulus_pos (R := Real.sqrt 2) (b := 6 * κ) (by positivity)
  refine ⟨modulus (Real.sqrt 2) (6 * κ) * (κ ^ 2 / 2), by positivity, ?_⟩
  intro v t hv ht ψ p hc y q hy hq hyt hyu hqb
  have ht0 : 0 < t := by linarith
  have hti0 : 0 < t⁻¹ := inv_pos.mpr ht0
  have hti : t⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) ht
  have htt : t⁻¹ * t = 1 := inv_mul_cancel₀ ht0.ne'
  have hseg := segment_bound hc hy hq (t := t) (by linarith)
  set z := q + t⁻¹ • (y - q) with hz
  have hzQ : Q2 z := by
    have h1 : z = y + (1 - t⁻¹) • (q - y) := by rw [hz]; module
    rw [h1]; exact Q2.segment hy hq (by linarith) (by linarith)
  have hqtr : TraceBound q (4 * κ) := fun s hs => by
    have h1 := (hqb s hs).trace_nonneg
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one] at h1
    simp only [Fintype.card_fin, smul_eq_mul] at h1
    push_cast at h1
    linarith
  have hztr : TraceBound z (6 * κ) := fun s hs => by
    have h1 : z s = (1 - t⁻¹) • q s + t⁻¹ • y s := by
      simp only [hz, Pi.add_apply, Pi.smul_apply, Pi.sub_apply]; module
    rw [h1, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    have h2 := (hq.ordered.psd s).trace_nonneg
    have h3 := mul_le_mul_of_nonneg_left (hyt s hs) hti0.le
    have h4 : t⁻¹ * (2 * κ * t) = 2 * κ := by linear_combination (2 * κ) * htt
    have h5 := hqtr s hs
    nlinarith
  obtain ⟨W, hW, hWW, -, h2⟩ := exists_root hv.le
  have h3 := hc.lower z q hzQ hq (6 * κ) hztr (fun s hs => (hqtr s hs).trans (by linarith)) W hW hWW
  rw [pairLaw_radius] at h3
  have hd : L2P (q - z) := hq.l2.sub hzQ.l2
  have hsub : Ico (1 / 2 : ℝ) 1 ⊆ unitTime := fun s hs => ⟨by linarith [hs.1], hs.2⟩
  have hi := dotM_integrable (l2_conj W hd) (l2_conj W hd)
  have h4 : κ ^ 2 / 2 ≤ compressSq W (q - z) := by
    have h5 := setIntegral_ge_of_const_le_real (μ := volume) (s := Ico (1 / 2 : ℝ) 1)
      (f := fun s => dotM (W * (q - z) s * W) (W * (q - z) s * W)) (c := κ ^ 2) measurableSet_Ico
      (by simp) (fun s hs => ?_) ((show IntegrableOn _ unitTime from hi).mono_set hsub)
    · have h6 := setIntegral_mono_set hi
        (Eventually.of_forall fun s => dotM_self_nonneg (W * (q - z) s * W)) hsub.eventuallyLE
      rw [Real.volume_real_Ico_of_le (by norm_num)] at h5
      calc κ ^ 2 / 2 = κ ^ 2 * (1 - 1 / 2) := by ring
        _ ≤ _ := h5.trans h6
    · have hsym : ((q - z) s).IsSymm := (hq.ordered.symm s).sub (hzQ.ordered.symm s)
      refine le_trans ?_ (h2 _ hsym)
      have hsg : sg v * sg v = 1 := by unfold sg; split_ifs <;> norm_num
      have hx := (psd_iff.mp (hqb s (hsub hs))).2 (WithLp.toLp 2 ![1, sg v])
      have hx1 : dotM ((2 * κ) • (1 : Mat 2) - q s)
          (outer (WithLp.toLp 2 ![1, sg v]) (WithLp.toLp 2 ![1, sg v])) =
          2 * κ * (1 + sg v * sg v) -
            (q s 0 0 + sg v * q s 0 1 + sg v * q s 1 0 + sg v * sg v * q s 1 1) := by
        simp [dotM, outer, Fin.sum_univ_two, Matrix.one_apply]; ring
      rw [hx1, hsg, (hq.ordered.symm s).apply 0 1] at hx
      have hl : ((q - z) s 0 0 + 2 * sg v * (q - z) s 0 1 + (q - z) s 1 1) / 2 =
          t⁻¹ * ((q s 0 0 + 2 * sg v * q s 0 1 + q s 1 1) / 2) - 2 * κ := by
        have hzs : (q - z) s = t⁻¹ • (q s - (κ * t) • sym2 1 (sg v)) := by
          simp only [hz, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, hyu s hs]; module
        rw [hzs]
        simp [sym2]
        linear_combination (-(κ * (1 + sg v * sg v))) * htt - κ * hsg
      rw [hl, mul_pow]
      set L := (q s 0 0 + 2 * sg v * q s 0 1 + q s 1 1) / 2 with hLdef
      have hL : L ≤ 2 * κ := by rw [hLdef]; linarith
      have h7 : t⁻¹ * L ≤ κ := by
        rcases le_total L 0 with h8 | h8
        · have : t⁻¹ * L ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hti0.le h8
          linarith
        · calc t⁻¹ * L ≤ 1 / 2 * (2 * κ) := mul_le_mul hti hL h8 (by norm_num)
            _ = κ := by ring
      have h9 : κ ^ 2 ≤ (t⁻¹ * L - 2 * κ) ^ 2 := by nlinarith
      have h10 : 1 ≤ (1 + |v|) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg v])
      nlinarith [sq_nonneg (t⁻¹ * L - 2 * κ)]
  have h11 := mul_le_mul_of_nonneg_left h4 hmod.le
  linarith

end SpinGlass.Gap
