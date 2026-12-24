-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.GapLimit
public import SpinGlass.Proofs.GapGood
public import SpinGlass.Proofs.GapBad
public import SpinGlass.Proofs.GapLawSym
public import SpinGlass.Proofs.GapApprox

/-! The two lower bounds (5.5) and (5.6) for the values on step paths. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass.Gap

variable {κ Q u : ℝ} {a : ℝ → ℝ} {ψ : Path 1 → ℝ} {p : Path 1 → Path 1} {b : ℕ → Levels}

theorem last_ge {k : ℕ} : ∀ {l : Grid k} {t : ℝ} {P : Mat k}, Grid.After t P l →
    (Grid.last P l - P).PosSemidef
  | [], _, P, _ => by simpa [Grid.last] using Matrix.PosSemidef.zero
  | (a, q) :: l, _, P, h => by
    have h1 := (last_ge h.2.2.2).add h.2.2.1
    rwa [sub_add_sub_cancel] at h1

theorem last_ge_valueAt {k : ℕ} (s : ℝ) : ∀ {l : Grid k} {t : ℝ} {P : Mat k}, Grid.After t P l →
    (Grid.last P l - Grid.valueAt P l s).PosSemidef
  | [], _, P, _ => by simpa [Grid.last, Grid.valueAt] using Matrix.PosSemidef.zero
  | (a, q) :: l, _, P, h => by
    simp only [Grid.valueAt]; split_ifs
    · exact last_ge h
    · exact last_ge_valueAt s h.2.2.2

theorem gridBox_path {k : ℕ} {B : ℝ} {l : Grid k} (h : GridBox B l) :
    ∀ s ∈ unitTime, (B • (1 : Mat k) - l.path s).PosSemidef := fun s hs => by
  have h1 : (Grid.last 0 l - Grid.valueAt 0 l s).PosSemidef := by
    obtain ⟨hl, -⟩ := h
    cases l with
    | nil => simpa [Grid.last, Grid.valueAt] using Matrix.PosSemidef.zero
    | cons e l =>
      refine last_ge_valueAt (t := e.1 - 1) s ⟨by linarith, hl.2.1, ?_, hl.2.2.2⟩
      rw [sub_zero]; exact hl.2.2.1
  have h2 := h.2.add h1
  rw [sub_add_sub_cancel] at h2
  rwa [Grid.path, indicator_of_mem hs]

theorem box_trace {q : Path 2} {B : ℝ} (h : ∀ s ∈ unitTime, (B • (1 : Mat 2) - q s).PosSemidef) :
    TraceBound q (2 * B) := fun s hs => by
  have h1 := (h s hs).trace_nonneg
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one] at h1
  simp only [Fintype.card_fin, smul_eq_mul] at h1
  push_cast at h1
  linarith

/-- The intercept does not depend on `v`. -/
theorem intercept_eq {c P : ℝ} (ha : IsQuant a) {v : ℝ} (hv : |v| ≤ 1) :
    intercept c P a v = -2 * P + 2 * c - 2 * c * sqInt a := by
  rw [intercept, pairPath_sq ha hv]; ring

theorem pairPath_trace (ha : IsQuant a) (hκ : 0 ≤ κ) {v t M : ℝ} (ht : t ≤ M) (hM : 1 ≤ M) :
    TraceBound (κ • pairPath a v t) (2 * κ * M) := fun s hs => by
  have hb : diagAt a |v| t s ≤ M := by
    unfold diagAt; split_ifs with h
    · exact (min_le_left _ _).trans ((ha.mem _ ⟨by linarith [hs.1], by linarith⟩).2.trans hM)
    · exact max_le ht ((ha.mem s hs).2.trans hM)
  rw [Pi.smul_apply, pairPath, indicator_of_mem hs, Matrix.trace_smul, Matrix.trace_fin_two]
  simp only [sym2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val', Matrix.cons_val_fin_one, smul_eq_mul]
  nlinarith

/-- The value and slope at the supporting point, in the form in which they are used. -/
theorem support_intercept (h : ParisiPath κ Q u a ψ p) {c P : ℝ} (hc : κ = 2 * c)
    (hP : P = c * (1 + sqInt a) - ψ (onePath fun s => κ * a s)) {v t : ℝ} (hv : |v| ≤ 1)
    (ht : t = |v| ∨ Q ≤ |v| ∧ |v| ≤ t) {x : ℝ}
    (hx : x = 2 * ψ (onePath fun s => κ * a s) + 2 * κ * t * |v|) :
    x - pair (pairPath a v |v|) (κ • pairPath a v t) = intercept c P a v := by
  have ht' : t = |v| ∨ |v| ≤ t ∧ ∀ s ∈ unitTime, a s ≤ |v| :=
    ht.imp id fun h1 => ⟨h1.2, fun s hs => (h.le s hs).trans h1.1⟩
  have hp := (pairPath_Q2 h.quant (v := v) (t := |v|) (Or.inl rfl)).l2
  have hq := (pairPath_Q2 h.quant ht').l2
  have h1 : pair (pairPath a v |v|) (pairPath a v t) =
      pair (pairPath a v |v|) (pairPath a v |v|) + 2 * |v| * (t - |v|) := by
    rcases ht with h2 | h2
    · rw [h2]; ring
    · have h3 := pairPath_tail (a := a) ht'
      have hd : tailOf (t - |v|) v = pairPath a v t - pairPath a v |v| := by rw [h3]; abel
      have h4 := pair_tail (a := a) (v := v) (t - |v|) fun s hs => (h.le s hs).trans h2.1
      rw [hd, pair_sub_right hp hq hp] at h4
      linarith
  rw [pair_smul_right, h1, intercept_eq h.quant hv, pairPath_sq h.quant hv, hx, hP, hc]
  linear_combination (4 * c) * sq_abs v

theorem pair_input (C : Cited) {β : ℝ} (hβ : 1 < β) {μ : ProbabilityMeasure Level}
    (hμ : IsParisiMeasure β μ) :
    ∃ (a g : ℝ → ℝ) (v₀ η K G : ℝ), IsQuant a ∧ 0 ≤ v₀ ∧ v₀ < 1 ∧ 0 < η ∧ 0 ≤ K ∧
      MonotoneOn g (Icc 0 v₀) ∧ (∀ v ∈ Icc 0 v₀, 0 ≤ g v ∧ g v ≤ G) ∧
      (∀ v, |v| ≤ v₀ → ∀ h : Path 2, L2P h → ∀ l : Grid 2, GridBox (β ^ 2) l →
        intercept (β ^ 2 / 4) (parisi β μ) a v -
          pair h ((β ^ 2 / 2) • (pairPath a v |v| + tailOf (g |v|) v)) - K * pair h h ≤
          (pairLaw v).stepValue l - pair (pairPath a v |v| + h) l.path) ∧
      ∀ v, v₀ ≤ |v| → |v| ≤ 1 → ∀ l : Grid 2, GridBox (β ^ 2) l →
        intercept (β ^ 2 / 4) (parisi β μ) a v + η ≤
          (pairLaw v).stepValue l - pair (pairPath a v |v|) l.path := by
  obtain ⟨Q, u, a, ψ, p, h, hP⟩ := exists_parisiPath C hβ hμ
  set κ := β ^ 2 / 2 with hκd
  have hκ := h.κ_pos
  obtain ⟨b, hb⟩ := exists_approx hκ h.u_pos h.u_lt h.quant h.le h.eq
  obtain ⟨τ, T, h1, h2, h3, h4, h5⟩ := exists_clock h hb
  obtain ⟨v₀, hv₀, h6⟩ := h5 2
  have hQ := h.Q_pos
  have hsub : Icc 0 v₀ ⊆ Ico 0 1 := fun v hv => ⟨hv.1, hv.2.trans_lt hv₀.2⟩
  have hT0 : T 0 = 0 := h3 0 ⟨le_rfl, hQ.le⟩
  have hge : ∀ v ∈ Ico (0 : ℝ) 1, v ≤ T v := fun v hv => by
    have := h4 (show (0 : ℝ) ∈ Ico (0 : ℝ) 1 from ⟨le_rfl, one_pos⟩) hv hv.1
    simp only [hT0] at this
    linarith
  -- the supporting point for `|v| < 1`
  have key : ∀ v, |v| < 1 → ∀ (ψ₂ : Path 2 → ℝ) (p₂ : Path 2 → Path 2),
      Convex (pairLaw v) ψ₂ p₂ → (T |v| = |v| ∨ Q ≤ |v| ∧ |v| ≤ T |v|) ∧
      Q2 (κ • pairPath a v (T |v|)) ∧ p₂ (κ • pairPath a v (T |v|)) = pairPath a v |v| ∧
      ψ₂ (κ • pairPath a v (T |v|)) - pair (pairPath a v |v|) (κ • pairPath a v (T |v|)) =
        intercept (β ^ 2 / 4) (parisi β μ) a v := fun v hv ψ₂ p₂ h₂ => by
    have hm : |v| ∈ Ico (0 : ℝ) 1 := ⟨abs_nonneg v, hv⟩
    obtain ⟨φ, hφ, hlim⟩ := h2 |v| hm
    have ht : T |v| = |v| ∨ Q ≤ |v| ∧ |v| ≤ T |v| := by
      rcases le_total |v| Q with h7 | h7
      · exact Or.inl (h3 _ ⟨abs_nonneg v, h7⟩)
      · exact Or.inr ⟨h7, hge _ hm⟩
    obtain ⟨h8, h9, h10⟩ := pair_support h (hb.comp hφ) hv (fun n => h1 (φ n) _ hm) hlim ht h₂
    exact ⟨ht, h8, h9, support_intercept h (by rw [hκd]; ring) hP hv.le ht h10⟩
  have hβκ : β ^ 2 = 2 * κ := by rw [hκd]; ring
  set M := 1 + (T v₀ - v₀)
  have hM0 : 0 ≤ T v₀ - v₀ := sub_nonneg.mpr (hge _ ⟨(hQ.trans hv₀.1).le, hv₀.2⟩)
  obtain ⟨K, hK, hgood⟩ := good_gain hv₀.2 (4 * κ * M)
  obtain ⟨η, hη, hbad⟩ := bad_gain hκ
  have bad : ∀ v, v₀ ≤ |v| → |v| < 1 → ∀ l : Grid 2, GridBox (β ^ 2) l →
      intercept (β ^ 2 / 4) (parisi β μ) a v + η ≤
        (pairLaw v).stepValue l - pair (pairPath a v |v|) l.path := fun v hv hv1 l hl => by
    obtain ⟨ψ₂, p₂, h₂⟩ := exists_convex (pairLaw v)
    obtain ⟨ht, hy, hp, hi⟩ := key v hv1 ψ₂ p₂ h₂
    have ht2 : 2 ≤ T |v| := h6 _ ⟨hv, hv1⟩
    have hq := Grid.path_Q2 hl.1
    have h7 := hbad v (T |v|) hv1 ht2 ψ₂ p₂ h₂ _ l.path hy hq
      (pairPath_trace h.quant hκ.le le_rfl (by linarith)) (fun s hs => ?_)
      (by rw [← hβκ]; exact gridBox_path hl)
    · rw [hp, pair_sub_right (pairPath_Q2 h.quant (Or.inl rfl)).l2 hq.l2 hy.l2,
        h₂.step _ hl.1] at h7
      linarith
    · have hsu : s ∈ unitTime := ⟨by linarith [hs.1], hs.2⟩
      have h8 : ¬ s < 1 / 2 := not_lt.mpr hs.1
      have h9 : max (T |v|) (a s) = T |v| := max_eq_left (by linarith [(h.quant.mem s hsu).2])
      rw [Pi.smul_apply, pairPath, indicator_of_mem hsu, diagAt, offAt, ite_eq_right h8,
        ite_eq_right h8, h9]
      ext i j; fin_cases i <;> fin_cases j <;> simp [sym2] <;> ring
  refine ⟨a, fun v => T v - v, v₀, η, K, T v₀ - v₀, h.quant, (hQ.trans hv₀.1).le, hv₀.2, hη, hK,
    h4.mono hsub, fun v hv => ⟨sub_nonneg.mpr (hge v (hsub hv)),
      h4 (hsub hv) (hsub ⟨hv.1.trans hv.2, le_rfl⟩) hv.2⟩, fun v hv h' hh' l hl => ?_,
    fun v hv hv1 l hl => ?_⟩
  · have hv1 : |v| < 1 := hv.trans_lt hv₀.2
    obtain ⟨ψ₂, p₂, h₂⟩ := exists_convex (pairLaw v)
    obtain ⟨ht, hy, hp, hi⟩ := key v hv1 ψ₂ p₂ h₂
    have ht' : T |v| = |v| ∨ |v| ≤ T |v| ∧ ∀ s ∈ unitTime, a s ≤ |v| :=
      ht.imp id fun h1 => ⟨h1.2, fun s hs => (h.le s hs).trans h1.1⟩
    have hTM : T |v| ≤ M := by
      have := h4 (hsub ⟨abs_nonneg v, hv⟩) (hsub ⟨(hQ.trans hv₀.1).le, le_rfl⟩) hv
      simp only at this
      simp only [M]
      linarith
    have hM1 : 1 ≤ M := by simp only [M]; linarith
    have h7 := hgood v hv ψ₂ p₂ h₂ _ l.path h' hy (Grid.path_Q2 hl.1) hh'
      (fun s hs => (pairPath_trace h.quant hκ.le hTM hM1 s hs).trans (by nlinarith))
      (fun s hs => (box_trace (gridBox_path hl) s hs).trans (by rw [hβκ]; nlinarith))
    rw [hp, h₂.step _ hl.1, hi, pairPath_tail ht'] at h7
    exact h7
  · rcases hv1.lt_or_eq with hv2 | hv2
    · exact bad v hv hv2 l hl
    -- the end points, by a limit
    have hq := (Grid.path_Q2 hl.1).l2
    have hle : ∀ᶠ s in 𝓝[<] (1 : ℝ), intercept (β ^ 2 / 4) (parisi β μ) a v + η ≤
        (1 + s * v) / 2 * (pairLaw 1).stepValue l + (1 - s * v) / 2 * (pairLaw (-1)).stepValue l -
          pair (pairPath a v |v|) l.path + Real.sqrt (2 * (1 - s) ^ 2) * normTwo l.path := by
      filter_upwards [Ioo_mem_nhdsLT hv₀.2] with s hs
      have hs0 : 0 < s := (hQ.trans hv₀.1).trans hs.1
      have habs : |s * v| = s := by rw [abs_mul, hv2, mul_one, abs_of_pos hs0]
      have h7 := bad (s * v) (by rw [habs]; exact hs.1.le) (by rw [habs]; exact hs.2) l hl
      have h8 := pairLaw_convex (v := s * v) (by rw [habs]; exact hs.2.le) hl.1
      rw [intercept_eq h.quant (by rw [habs]; exact hs.2.le), ← intercept_eq h.quant hv1] at h7
      have hp1 := (pairPath_Q2 h.quant (v := s * v) (t := |s * v|) (Or.inl rfl)).l2
      have hp2 := (pairPath_Q2 h.quant (v := v) (t := |v|) (Or.inl rfl)).l2
      have h9 := abs_pair_le (hp2.sub hp1) hq
      have h10 : normTwo (pairPath a v |v| - pairPath a (s * v) |s * v|) ≤
          Real.sqrt (2 * (1 - s) ^ 2) := by
        refine Real.sqrt_le_sqrt ((pairPath_dist h.quant hv1 (by rw [habs]; exact hs.2.le)).trans
          (le_of_eq ?_))
        have : v ^ 2 = 1 := by rw [← sq_abs, hv2, one_pow]
        linear_combination (2 * (1 - s) ^ 2) * this
      have h11 := (le_abs_self _).trans (h9.trans
        (mul_le_mul_of_nonneg_right h10 (normTwo_nonneg _)))
      rw [pair_sub_left hp2 hp1 hq] at h11
      linarith
    have hlim : Tendsto (fun s : ℝ => (1 + s * v) / 2 * (pairLaw 1).stepValue l +
        (1 - s * v) / 2 * (pairLaw (-1)).stepValue l - pair (pairPath a v |v|) l.path +
          Real.sqrt (2 * (1 - s) ^ 2) * normTwo l.path) (𝓝[<] 1)
        (𝓝 ((1 + 1 * v) / 2 * (pairLaw 1).stepValue l +
        (1 - 1 * v) / 2 * (pairLaw (-1)).stepValue l - pair (pairPath a v |v|) l.path +
          Real.sqrt (2 * (1 - 1) ^ 2) * normTwo l.path)) := by
      refine (Continuous.tendsto ?_ 1).mono_left nhdsWithin_le_nhds
      fun_prop
    have h12 := ge_of_tendsto hlim hle
    have h13 : Real.sqrt (2 * (1 - 1) ^ 2) = 0 := by norm_num
    rw [h13, zero_mul, add_zero, one_mul] at h12
    rcases (abs_eq zero_le_one).mp hv2 with rfl | rfl
    · norm_num at h12 ⊢; linarith
    · norm_num at h12 ⊢; linarith

end SpinGlass.Gap
