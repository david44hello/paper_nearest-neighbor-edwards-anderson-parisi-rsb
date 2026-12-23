-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.MomTilt
public import SpinGlass.Proofs.MomReal

/-! The pressure of any network with small entries, and the limit of the first moment of the
form `(z, S z)_n` from the derivative in the temperature. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass

variable {β : ℝ} {μ : ProbabilityMeasure Level}

theorem pressure_near (C : Cited) (hβ : 0 < β) (hμ : IsParisiMeasure β μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ N : Network, (∀ x y, N.S x y ≤ b) →
      |pressure β 0 N - parisi β μ| ≤ ε := by
  obtain ⟨P, hP, hK⟩ := C.profilePressure
  have h0 : P β 0 = parisi β μ :=
    tendsto_nhds_unique (hP β 0 hβ.le) ((C.parisiFormula β hβ).2 μ hμ)
  obtain ⟨b, hb, h⟩ := hK {(β, 0)} isCompact_singleton
    (fun z hz => by rw [Set.mem_singleton_iff.mp hz]; exact hβ.le) ε hε
  exact ⟨b, hb, fun N hN => h0 ▸ h N hN (β, 0) rfl⟩

theorem moment_tendsto (C : Cited) (hβ : 0 < β) (hμ : IsParisiMeasure β μ) {N : ℕ → Network}
    (hN : diffuse N) :
    Tendsto (fun m => annMean β (N m) fun ρ : Fin 2 → Spin (N m) =>
      quad (N m) (N m).S (spinProd (N m) (ρ 0) (ρ 1))) atTop
        (𝓝 (∫ q, (q : ℝ) ^ 2 ∂(μ : Measure Level))) := by
  obtain ⟨P, hP, hK⟩ := C.profilePressure
  set m₂ := ∫ q, (q : ℝ) ^ 2 ∂(μ : Measure Level)
  have hd := C.activeDerivative (fun b => P b 0) (fun b hb => hP b 0 hb.le) β hβ μ hμ
  have hlim : ∀ u ∈ Set.Ioo (β - β) (β + β),
      Tendsto (fun m => pressure u 0 (N m)) atTop (𝓝 (P u 0)) := by
    intro u hu
    have hu0 : 0 ≤ u := by linarith [hu.1]
    refine Metric.tendsto_atTop'.mpr fun ε hε => ?_
    obtain ⟨b, hb, h⟩ := hK {(u, 0)} isCompact_singleton
      (fun z hz => by rw [Set.mem_singleton_iff.mp hz]; exact hu0) (ε / 2) (by linarith)
    obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (hN b hb)
    refine ⟨m₀, fun m hm => ?_⟩
    rw [Real.dist_eq]
    have := h (N m) (hm₀ m hm.le) (u, 0) rfl
    simp only at this
    linarith
  have h := convex_deriv_tendsto hβ (fun m => (pressure_deriv (N m)).1)
    (fun m => (pressure_deriv (N m)).2 β) hlim hd
  have h2 := (h.const_mul (2 / β)).const_sub 1
  have hb : β ≠ 0 := hβ.ne'
  have e1 : (1 : ℝ) - 2 / β * (β * (1 - m₂) / 2) = m₂ := by field_simp; ring
  rw [e1] at h2
  refine h2.congr fun m => ?_
  field_simp
  ring

/-- `exp (-c n) ≤ τ` when the entries are at most `c τ`. -/
theorem exp_small (N : Network) {b c τ : ℝ} (h : ∀ x y, N.S x y ≤ b) (hc : 0 < c)
    (hτ : 0 < τ) (hb : b ≤ c * τ) : Real.exp (-c * N.n) ≤ τ := by
  have h1 := one_le_mul N h
  have hn := N_pos N
  have h2 : 1 ≤ c * N.n * τ := by nlinarith
  have h3 := Real.add_one_le_exp (c * N.n)
  have h4 : 0 < c * N.n := by positivity
  rw [neg_mul, Real.exp_neg]
  refine inv_le_of_inv_le₀ hτ ?_
  rw [inv_le_iff_one_le_mul₀ hτ]
  nlinarith

end SpinGlass
