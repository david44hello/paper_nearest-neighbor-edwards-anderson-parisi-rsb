-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.GapClock
public import SpinGlass.Proofs.GapPathLim
public import SpinGlass.Proofs.GapNorm

/-! The supporting slope of the two-spin functional on the limit path. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass.Gap

variable {κ Q u : ℝ} {a : ℝ → ℝ} {ψ : Path 1 → ℝ} {p : Path 1 → Path 1} {b : ℕ → Levels}

theorem sg_cases (v : ℝ) : sg v = 1 ∨ sg v = -1 := by
  unfold sg; split_ifs <;> simp

theorem sg_mul_abs (v : ℝ) : sg v * |v| = v := by
  unfold sg; split_ifs with h
  · rw [abs_of_nonneg h, one_mul]
  · rw [abs_of_neg (not_le.mp h)]; ring

theorem Approx.comp (hb : Approx κ Q u a b) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Approx κ Q u a (b ∘ φ) :=
  ⟨fun n => hb.ok _, fun n => hb.last _, fun n => hb.le_u _, fun n => hb.mem _,
    hb.lim.mono fun _ hs => hs.comp hφ.tendsto_atTop⟩

theorem pairPath_Q2 (ha : IsQuant a) {v t : ℝ}
    (ht : t = |v| ∨ |v| ≤ t ∧ ∀ s ∈ unitTime, a s ≤ |v|) : Q2 (pairPath a v t) := by
  have ho := pairPath_ordered ha ht
  have ht0 : 0 ≤ t := by
    rcases ht with h | h
    · rw [h]; exact abs_nonneg v
    · exact (abs_nonneg v).trans h.1
  refine (Qinf.q2 ⟨ho, 2 * (max t 1), fun s hs => ?_⟩)
  refine (frob_le_trace (ho.psd s)).trans ?_
  rw [pairPath, indicator_of_mem hs, Matrix.trace_fin_two]
  have hb : diagAt a |v| t s ≤ max t 1 := by
    unfold diagAt; split_ifs with h
    · exact (min_le_left _ _).trans ((ha.mem _ ⟨by linarith [hs.1], by linarith⟩).2.trans
        (le_max_right _ _))
    · exact max_le_max le_rfl (ha.mem s hs).2
  simp only [sym2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val', Matrix.cons_val_fin_one]
  linarith

/-- Lemma 5.3 for `|v| < 1`: the slope at `y_v = κ (pairPath a v t)` is `p_v`, and the value. Here
`t` is `|v|`, or `Q ≤ |v| ≤ t`, and it is a limit of times `τ n` at which the second moment of the
step approximation `b n` is `|v|`. -/
theorem pair_support (h : ParisiPath κ Q u a ψ p) (hb : Approx κ Q u a b) {v t : ℝ}
    (hv : |v| < 1) {τ : ℕ → ℝ} (hτ : ∀ n, 0 ≤ τ n ∧ gam 0 (b n) (2 * κ * τ n) 0 = |v|)
    (hlim : Tendsto τ atTop (𝓝 t)) (ht : t = |v| ∨ Q ≤ |v| ∧ |v| ≤ t)
    {ψ₂ : Path 2 → ℝ} {p₂ : Path 2 → Path 2} (h₂ : Convex (pairLaw v) ψ₂ p₂) :
    Q2 (κ • pairPath a v t) ∧ p₂ (κ • pairPath a v t) = pairPath a v |v| ∧
      ψ₂ (κ • pairPath a v t) = 2 * ψ (onePath fun s => κ * a s) + 2 * κ * t * |v| := by
  have hκ := h.κ_pos
  have hσ := sg_cases v
  have ht' : t = |v| ∨ |v| ≤ t ∧ ∀ s ∈ unitTime, a s ≤ |v| :=
    ht.imp id fun h1 => ⟨h1.2, fun s hs => (h.le s hs).trans h1.1⟩
  have hy : Q2 (κ • pairPath a v t) := (pairPath_Q2 h.quant ht').smul hκ.le
  have hP : Q2 (pairPath a v |v|) := pairPath_Q2 h.quant (Or.inl rfl)
  set y : ℕ → Path 2 := fun n => (pairGrid (sg v) (2 * κ * τ n) (b n)).path with hydef
  have hV : ∀ n, 0 ≤ 2 * κ * τ n := fun n => by have := (hτ n).1; positivity
  have hval := fun n => pairGrid_valid hσ (hb.ok n) (hV n)
  have hyQ : ∀ n, Q2 (y n) := fun n => Grid.path_Q2 (hval n)
  have hyl : Tendsto (fun n => normTwo (y n - κ • pairPath a v t)) atTop (𝓝 0) :=
    grid_tendsto h.quant h.le hb hκ (fun n => (hτ n).1) hlim ht
  have hlev := fun n => pair_level hσ (hb.ok n) (hV n) (by rw [(hτ n).2]; exact hv)
  simp only [(hτ _).2, sg_mul_abs] at hlev
  -- the slopes
  have hm : ∀ n, ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → gam 0 (b n) x 0 ≤ gam 0 (b n) y 0 := fun n _ _ h1 h2 =>
    gam_time_mono (hb.ok n) h1 h2
  have hlv0 : ∀ n s, 0 ≤ levelAt 0 (b n) s := fun n => (levelAt_mono (hb.ok n)).1
  have hmin : ∀ n, ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y →
      gam 0 (b n) (min x y) 0 = min (gam 0 (b n) x 0) (gam 0 (b n) y 0) := fun n x y h1 h2 => by
    rcases le_total x y with h3 | h3
    · rw [min_eq_left h3, min_eq_left (hm n h1 h3)]
    · rw [min_eq_right h3, min_eq_right (hm n h2 h3)]
  have hmax : ∀ n, ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y →
      gam 0 (b n) (max x y) 0 = max (gam 0 (b n) x 0) (gam 0 (b n) y 0) := fun n x y h1 h2 => by
    rcases le_total x y with h3 | h3
    · rw [max_eq_right h3, max_eq_right (hm n h1 h3)]
    · rw [max_eq_left h3, max_eq_left (hm n h2 h3)]
  have hslope : ∀ n, p₂ (y n) =
      pairPath (fun s => gam 0 (b n) (levelAt 0 (b n) s) 0) v |v| := fun n => by
    funext s
    by_cases hs : s ∈ unitTime
    · rw [h₂.slope_step _ (hval n) _ (hlev n).1 s hs, (hlev n).2.2 s hs, pairPath,
        indicator_of_mem hs]
      congr 1
      · unfold diagAt; split_ifs
        · rw [hmin n (hlv0 n _) (le_max_of_le_left (hV n)), hmax n (hV n) (hlv0 n _), (hτ n).2]
        · rw [hmax n (hV n) (hlv0 n _), (hτ n).2]
      · unfold offAt; split_ifs
        · rw [hmin n (hV n) (hlv0 n _), (hτ n).2]
        · rw [(hτ n).2]
    · rw [(h₂.slope _ (hyQ n)).1.1 s hs, pairPath, indicator_of_notMem hs]
  have hpl : Tendsto (fun n => normTwo (p₂ (y n) - pairPath a v |v|)) atTop (𝓝 0) := by
    simp only [hslope]
    exact pairPath_tendsto h.quant (fun n => (gam_level_measurable _ (hb.ok n)).monotoneOn _)
      (fun n s _ => (gam_bounded ((hb.ok n).nonneg le_rfl) 0 _).2 0) (moment_limit h hb) v |v|
  have hL : ∀ x, Q2 x → L2P (p₂ x) := fun x hx =>
    (h₂.slope x hx).1.l2_bdd (box_bound (h₂.slope x hx).1 (h₂.slope x hx).2)
  have hpl' : Tendsto (fun n => normTwo (p₂ (y n) - p₂ (κ • pairPath a v t))) atTop (𝓝 0) := by
    have h5 := hyl.const_mul (2 * (pairLaw v).radius ^ 4)
    rw [mul_zero] at h5
    exact squeeze_zero (fun n => normTwo_nonneg _) (fun n => h₂.slope_lip _ _ hy (hyQ n)) h5
  refine ⟨hy, eq_of_tendsto (fun n => hL _ (hyQ n)) (hL _ hy) hP.l2 hpl' hpl
    (h₂.slope _ hy).1 hP.ordered, ?_⟩
  -- the values
  have hv1 : Tendsto (fun n => ψ₂ (y n)) atTop (𝓝 (ψ₂ (κ • pairPath a v t))) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have h5 := hyl.const_mul ((pairLaw v).radius ^ 2)
    rw [mul_zero] at h5
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) h5
    rw [Real.dist_eq]
    exact (h₂.lip _ _ hy.1 (hyQ n).1).trans (mul_le_mul_of_nonneg_left
      (normOne_le_normTwo ((hyQ n).l2.sub hy.l2)) (sq_nonneg _))
  have hv2 : Tendsto (fun n => ψ₂ (y n)) atTop
      (𝓝 (2 * ψ (onePath fun s => κ * a s) + 2 * κ * t * |v|)) := by
    have h6 := ((value_limit h hb).const_mul 2).add ((hlim.const_mul (2 * κ)).mul_const |v|)
    refine h6.congr fun n => ?_
    simp only [hydef]
    rw [h₂.step _ (hval n), (hlev n).2.1, hb.last n]
    ring
  exact tendsto_nhds_unique hv1 hv2

end SpinGlass.Gap
