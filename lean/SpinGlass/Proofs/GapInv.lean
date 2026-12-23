-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.GapOneLim

/-! In the limit the second moment is the level, up to the last level. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass.Gap

variable {κ Q u : ℝ} {a : ℝ → ℝ} {ψ : Path 1 → ℝ} {p : Path 1 → Path 1} {b : ℕ → Levels}

theorem gam_time_mono {l : Levels} (hl : Ok 0 0 l) {V W : ℝ} (hV : 0 ≤ V) (hVW : V ≤ W) :
    gam 0 l V 0 ≤ gam 0 l W 0 := gam_mono hl (hl.nonneg le_rfl) hV hVW 0

theorem levelAt_mono : ∀ {l : Levels} {a' p' : ℝ}, Ok a' p' l →
    (∀ s, p' ≤ levelAt p' l s) ∧ Monotone (levelAt p' l)
  | [], _, p', _ => ⟨fun _ => le_rfl, fun _ _ _ => le_rfl⟩
  | (m, q) :: l, _, p', hl => by
    obtain ⟨h1, h2⟩ := levelAt_mono hl.2.2.2
    refine ⟨fun s => ?_, fun s r hsr => ?_⟩
    · simp only [levelAt]; split_ifs
      · exact le_rfl
      · exact hl.2.2.1.trans (h1 s)
    · simp only [levelAt]; split_ifs with h3 h4 h4
      · exact le_rfl
      · exact hl.2.2.1.trans (h1 r)
      · linarith
      · exact h2 hsr

/-- After the last exponent the level is the last level. -/
theorem levelAt_top : ∀ {l : Levels} {p' s : ℝ}, (∀ e ∈ l, e.1 ≤ s) → levelAt p' l s = top p' l
  | [], _, _, _ => rfl
  | (m, q) :: l, _, s, h => by
    rw [levelAt, if_neg (not_lt.mpr (h (m, q) (by simp))), top]
    exact levelAt_top fun e he => h e (by simp [he])

theorem gam_level_measurable (l : Levels) (hl : Ok 0 0 l) :
    Monotone fun s => gam 0 l (levelAt 0 l s) 0 := fun _ _ hsr =>
  gam_time_mono hl ((levelAt_mono hl).1 _) ((levelAt_mono hl).2 hsr)

/-- Almost every time is a good time. -/
theorem near_point (h : ParisiPath κ Q u a ψ p) (hb : Approx κ Q u a b) {s₁ s₂ : ℝ}
    (h0 : 0 ≤ s₁) (h1 : s₁ < s₂) (h2 : s₂ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ s ∈ Ioo s₁ s₂, |levelAt 0 (b n) s / 2 - κ * a s| < κ * ε ∧
      |gam 0 (b n) (levelAt 0 (b n) s) 0 - a s| < ε := by
  obtain ⟨hQ, hlim⟩ := grid_limit h hb
  have hq := onePath_Q2 h.quant h.κ_pos.le
  have hκ := h.κ_pos
  have hlen : 0 < s₂ - s₁ := by linarith
  have hsq := (hlim.pow 2).add (moment_limit h hb)
  rw [zero_pow two_ne_zero, add_zero] at hsq
  have hc : 0 < min ((κ * ε) ^ 2) (ε ^ 2) * (s₂ - s₁) := by positivity
  filter_upwards [hsq.eventually_lt_const hc] with n hn
  by_contra hcon
  push_neg at hcon
  have ham : AEMeasurable a (volume.restrict unitTime) :=
    aemeasurable_restrict_of_monotoneOn unitTime_meas h.quant.mono
  have hA : AEMeasurable (fun s => gam 0 (b n) (levelAt 0 (b n) s) 0) (volume.restrict unitTime) :=
    (gam_level_measurable _ (hb.ok n)).measurable.aemeasurable
  have hi2 : IntegrableOn (fun s => (gam 0 (b n) (levelAt 0 (b n) s) 0 - a s) ^ 2) unitTime := by
    refine Integrable.of_bound ((hA.sub ham).pow_const 2).aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem unitTime_meas] with s hs
    have h3 := (gam_bounded ((hb.ok n).nonneg le_rfl) 0 (levelAt 0 (b n) s)).2 0
    have h4 := h.quant.mem s hs
    rw [Real.norm_eq_abs, abs_pow, sq_le_one_iff₀ (abs_nonneg _), abs_le]
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  have hd : ∀ s ∈ unitTime, dotM (((oneGrid (b n)).path - onePath fun s => κ * a s) s)
      (((oneGrid (b n)).path - onePath fun s => κ * a s) s) =
      (levelAt 0 (b n) s / 2 - κ * a s) ^ 2 := fun s hs => by
    rw [Pi.sub_apply, onePath_path _ hs, onePath, indicator_of_mem hs, ← sub_smul]
    simp [dotM]; ring
  have hi1 : IntegrableOn (fun s => (levelAt 0 (b n) s / 2 - κ * a s) ^ 2) unitTime :=
    (dotM_integrable ((hQ n).l2.sub hq.l2) ((hQ n).l2.sub hq.l2)).congr
      ((ae_restrict_mem unitTime_meas).mono hd)
  have h5 : normTwo ((oneGrid (b n)).path - onePath fun s => κ * a s) ^ 2 =
      ∫ s in unitTime, (levelAt 0 (b n) s / 2 - κ * a s) ^ 2 := by
    rw [normTwo_sq]; exact setIntegral_congr_fun unitTime_meas hd
  rw [h5, ← integral_add hi1 hi2] at hn
  have hsub : Ioo s₁ s₂ ⊆ unitTime := fun s hs => ⟨h0.trans hs.1.le, hs.2.trans_le h2⟩
  have h6 : min ((κ * ε) ^ 2) (ε ^ 2) * (s₂ - s₁) ≤ ∫ s in Ioo s₁ s₂,
      ((levelAt 0 (b n) s / 2 - κ * a s) ^ 2 +
        (gam 0 (b n) (levelAt 0 (b n) s) 0 - a s) ^ 2) := by
    have h7 := setIntegral_ge_of_const_le_real (μ := volume) (s := Ioo s₁ s₂)
      (c := min ((κ * ε) ^ 2) (ε ^ 2)) measurableSet_Ioo (by simp) (fun s hs => ?_)
      ((hi1.add hi2).mono_set hsub)
    · rwa [Real.volume_real_Ioo_of_le h1.le] at h7
    · by_cases h8 : |levelAt 0 (b n) s / 2 - κ * a s| < κ * ε
      · refine (min_le_right _ _).trans ((?_ : ε ^ 2 ≤ _).trans (le_add_of_nonneg_left (sq_nonneg _)))
        have h10 := pow_le_pow_left₀ hε.le (hcon s hs h8) 2
        rwa [sq_abs] at h10
      · refine (min_le_left _ _).trans ((?_ : (κ * ε) ^ 2 ≤ _).trans (le_add_of_nonneg_right (sq_nonneg _)))
        have h10 := pow_le_pow_left₀ (by positivity) (not_lt.mp h8) 2
        rwa [sq_abs] at h10
  have h9 := setIntegral_mono_set (hi1.add hi2)
    (Eventually.of_forall fun s => add_nonneg (sq_nonneg _) (sq_nonneg _)) hsub.eventuallyLE
  exact absurd (h6.trans h9) (not_le.mpr hn)

theorem inverse_limit (h : ParisiPath κ Q u a ψ p) (hb : Approx κ Q u a b) {x : ℝ} (h0 : 0 < x)
    (hx : x ≤ Q) : Tendsto (fun n => gam 0 (b n) (2 * κ * x) 0) atTop (𝓝 x) := by
  have hκ := h.κ_pos
  have lower : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, x - ε < gam 0 (b n) (2 * κ * x) 0 := by
    intro ε hε
    have hy : max 0 (x - ε / 2) < x := max_lt h0 (by linarith)
    set y := max 0 (x - ε / 2)
    have hy0 : 0 ≤ y := le_max_left _ _
    have hy1 : x - ε / 2 ≤ y := le_max_right _ _
    obtain ⟨s₁, s₂, h1, h2, h3, h4⟩ := h.dense y ((x + y) / 2) hy0 (by linarith) (by linarith)
    have hδ : 0 < min (ε / 2) ((x - y) / 2) := lt_min (by linarith) (by linarith)
    filter_upwards [near_point h hb h1 h2 h3 hδ] with n ⟨s, hs, h5, h6⟩
    obtain ⟨h7, h8⟩ := h4 s hs
    have h9 : κ * min (ε / 2) ((x - y) / 2) ≤ κ * ((x - y) / 2) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hκ.le
    have h10 : levelAt 0 (b n) s ≤ 2 * κ * x := by
      have := (abs_lt.mp h5).2
      nlinarith
    have h11 := gam_time_mono (hb.ok n) ((levelAt_mono (hb.ok n)).1 s) h10
    have h12 := (abs_lt.mp h6).1
    linarith [min_le_left (ε / 2) ((x - y) / 2)]
  have upper : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, gam 0 (b n) (2 * κ * x) 0 < x + ε := by
    intro ε hε
    rcases hx.lt_or_eq with hxQ | rfl
    · set y := min Q (x + ε / 2)
      have hy : x < y := lt_min hxQ (by linarith)
      have hy1 : y ≤ x + ε / 2 := min_le_right _ _
      obtain ⟨s₁, s₂, h1, h2, h3, h4⟩ := h.dense ((x + y) / 2) y (by linarith) (by linarith)
        (min_le_left _ _)
      have hδ : 0 < min (ε / 2) ((y - x) / 2) := lt_min (by linarith) (by linarith)
      filter_upwards [near_point h hb h1 h2 h3 hδ] with n ⟨s, hs, h5, h6⟩
      obtain ⟨h7, h8⟩ := h4 s hs
      have h9 : κ * min (ε / 2) ((y - x) / 2) ≤ κ * ((y - x) / 2) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hκ.le
      have h10 : 2 * κ * x ≤ levelAt 0 (b n) s := by
        have := (abs_lt.mp h5).1
        nlinarith
      have h11 := gam_time_mono (hb.ok n) (by positivity) h10
      have h12 := (abs_lt.mp h6).2
      linarith [min_le_left (ε / 2) ((y - x) / 2)]
    · filter_upwards [near_point h hb h.u_pos.le h.u_lt le_rfl hε] with n ⟨s, hs, _, h6⟩
      have h7 : levelAt 0 (b n) s = 2 * κ * x := by
        rw [levelAt_top fun e he => (hb.le_u n e he).trans hs.1.le, hb.last n]
      rw [h7, h.eq s ⟨hs.1.le, hs.2⟩] at h6
      linarith [(abs_lt.mp h6).2]
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((lower ε hε).and (upper ε hε))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hN n hn.le
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end SpinGlass.Gap
