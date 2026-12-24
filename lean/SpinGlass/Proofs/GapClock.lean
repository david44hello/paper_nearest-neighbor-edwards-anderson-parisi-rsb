-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.GapSlope
public import SpinGlass.Proofs.GapConc
public import SpinGlass.Proofs.GapCont
public import SpinGlass.Proofs.GapTime

/-! The times at which the second moment has a given value, and their limits. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass.Gap

variable {κ Q u : ℝ} {a : ℝ → ℝ} {ψ : Path 1 → ℝ} {p : Path 1 → Path 1} {b : ℕ → Levels}

theorem gam_zero {l : Levels} (hl : Ok 0 0 l) : gam 0 l 0 0 = 0 := by
  have h := mean_odd 0 l 0
  rw [neg_zero] at h
  rw [gam_start hl, show mean 0 l 0 = 0 by linarith]
  norm_num

/-- Every value in `[0,1)` is taken. -/
theorem exists_level {l : Levels} (hl : Ok 0 0 l) {v : ℝ} (h0 : 0 ≤ v) (h1 : v < 1) :
    ∃ V, 0 ≤ V ∧ gam 0 l V 0 = v := by
  have htop := hl.top_le
  set R := top 0 l + 2 * (-Real.log (1 - v))
  have hlog : 0 ≤ -Real.log (1 - v) := by
    have := Real.log_nonpos (by linarith : 0 ≤ 1 - v) (by linarith)
    linarith
  have hR : top 0 l ≤ R := by simp only [R]; linarith
  have h2 := gam_tail_ge hl hR
  have h3 : Real.exp (-((R - top 0 l) / 2)) = 1 - v := by
    have : -((R - top 0 l) / 2) = Real.log (1 - v) := by simp only [R]; ring
    rw [this, Real.exp_log (by linarith)]
  rw [h3] at h2
  have hc : ContinuousOn (fun V => gam 0 l V 0) (Icc 0 R) :=
    (gam_continuousOn hl (hl.nonneg le_rfl) 0).mono Icc_subset_Ici_self
  obtain ⟨V, hV, hv⟩ := intermediate_value_Icc (htop.trans hR) hc
    (show v ∈ Icc (gam 0 l 0 0) (gam 0 l R 0) from ⟨by rw [gam_zero hl]; exact h0, by linarith⟩)
  exact ⟨V, hV.1, hv⟩

theorem exists_clock (h : ParisiPath κ Q u a ψ p) (hb : Approx κ Q u a b) :
    ∃ (τ : ℕ → ℝ → ℝ) (T : ℝ → ℝ),
      (∀ n, ∀ v ∈ Ico (0 : ℝ) 1, 0 ≤ τ n v ∧ gam 0 (b n) (2 * κ * τ n v) 0 = v) ∧
      (∀ v ∈ Ico (0 : ℝ) 1, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun j => τ (φ j) v) atTop (𝓝 (T v))) ∧
      (∀ v ∈ Icc 0 Q, T v = v) ∧ MonotoneOn (fun v => T v - v) (Ico 0 1) ∧
      ∀ R : ℝ, ∃ v₀ ∈ Ioo Q 1, ∀ v ∈ Ico v₀ 1, R ≤ T v := by
  have hκ := h.κ_pos
  have hQ := h.Q_pos
  have hex : ∀ n, ∀ v, ∃ t, v ∈ Ico (0 : ℝ) 1 → 0 ≤ t ∧ gam 0 (b n) (2 * κ * t) 0 = v := by
    intro n v
    by_cases hv : v ∈ Ico (0 : ℝ) 1
    · obtain ⟨V, h1, h2⟩ := exists_level (hb.ok n) hv.1 hv.2
      refine ⟨V / (2 * κ), fun _ => ⟨by positivity, ?_⟩⟩
      rw [mul_div_cancel₀ _ (by positivity)]
      exact h2
    · exact ⟨0, fun h' => absurd h' hv⟩
  choose τ hτ using hex
  set G : ℕ → ℝ → ℝ := fun n r => gam 0 (b n) (2 * κ * r) 0
  have hconc : ∀ n, ConcaveOn ℝ (Ici Q) (G n) := fun n => by
    have h1 := gam_concave (hb.ok n)
    rw [hb.last n] at h1
    refine ⟨convex_Ici Q, fun x hx y hy i j hi hj hij => ?_⟩
    have h2 := h1.2 (x := 2 * κ * x) (mem_Ici.mpr (by have := mem_Ici.mp hx; nlinarith))
      (y := 2 * κ * y) (mem_Ici.mpr (by have := mem_Ici.mp hy; nlinarith)) hi hj hij
    simp only [G, smul_eq_mul] at h2 ⊢
    rwa [show 2 * κ * (i * x + j * y) = i * (2 * κ * x) + j * (2 * κ * y) by ring]
  have hin : ∀ x ∈ Ioc 0 Q, Tendsto (fun n => G n x) atTop (𝓝 x) := fun x hx =>
    inverse_limit h hb hx.1 hx.2
  obtain ⟨T, h1, h2, h3, h4⟩ := exists_time (G := G) hκ hQ h.Q_lt
    (fun n x hx y _ hxy => gam_time_mono (hb.ok n) (by have := mem_Ici.mp hx; positivity)
      (by nlinarith))
    hconc hin
    (fun t hQt ht η hη => value_le hQt hconc (hin Q ⟨hQ, le_rfl⟩)
      (fun J hJ η' hη' => beyond_sum h hb hQt ht hJ hη') hη)
    (fun n r hr => by
      have h5 := gam_tail_ge (hb.ok n) (V := 2 * κ * r) (by rw [hb.last n]; nlinarith)
      rw [hb.last n] at h5
      rwa [show (2 * κ * r - 2 * κ * Q) / 2 = κ * (r - Q) by ring] at h5)
    (fun R hR => by
      obtain ⟨k, hk, h5⟩ := gam_tail_le (w := 2 * κ * R) (by positivity)
      refine ⟨k, hk, fun n => ?_⟩
      have h6 := h5 (b n) (hb.ok n)
      rw [hb.last n] at h6
      simpa only [G, mul_add] using h6)
    (τ := τ) (fun n v hv => hτ n v hv)
  exact ⟨τ, T, fun n v hv => hτ n v hv, h1, h2, h3, h4⟩

end SpinGlass.Gap
