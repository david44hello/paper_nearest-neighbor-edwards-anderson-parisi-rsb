-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.GapPhi
public import SpinGlass.Proofs.GapSupp
public import SpinGlass.Proofs.GapL2

/-! The Parisi measure as a fixed point of the slope. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass.Gap

theorem IsQuant.of_ordered {q : Path 1} (hq : OrderedPath q)
    (h1 : ∀ s ∈ unitTime, ((1 : Mat 1) - q s).PosSemidef) : IsQuant fun s => q s 0 0 where
  mono := fun s hs r hr hsr => by
    have h := (hq.2.2 s hs r hr hsr).diag_nonneg (i := 0)
    rw [Matrix.sub_apply] at h
    simp only
    linarith
  right := fun s hs => by
    have h : Continuous fun A : Mat 1 => A 0 0 := by fun_prop
    exact h.continuousAt.comp_continuousWithinAt (hq.2.1 s hs).1
  mem := fun s hs => by
    have h := (hq.psd s).diag_nonneg (i := 0)
    have h' := (h1 s hs).diag_nonneg (i := 0)
    rw [Matrix.sub_apply, Matrix.one_apply_eq] at h'
    exact ⟨h, by linarith⟩

theorem sqInt_eq (a : ℝ → ℝ) : sqInt a = pair (onePath a) (onePath a) := by
  rw [pair_onePath, sqInt]
  simp only [sq]

theorem parisi_min {β : ℝ} {μ : ProbabilityMeasure Level} (hμ : IsParisiMeasure β μ)
    {ψ : Path 1 → ℝ} {p : Path 1 → Path 1} (hc : Convex coin ψ p) {g : ℝ → ℝ} (hg : IsQuant g) :
    β ^ 2 / 2 / 2 * sqInt (quant μ) - ψ (onePath fun s => β ^ 2 / 2 * quant μ s) ≤
      β ^ 2 / 2 / 2 * sqInt g - ψ (onePath fun s => β ^ 2 / 2 * g s) := by
  obtain ⟨ν, hν⟩ := exists_quant hg
  have h := hμ ν
  rw [parisi_quant hc, parisi_quant hc] at h
  have h1 : sqInt (quant ν) = sqInt g :=
    setIntegral_congr_fun unitTime_meas fun s hs => by simp only [hν s hs]
  have h2 : (onePath fun s => β ^ 2 / 2 * quant ν s) = onePath fun s => β ^ 2 / 2 * g s :=
    indicator_congr fun s hs => by simp only [hν s hs]
  rw [h1, h2] at h
  linarith

/-- The slope itself is a competitor, so it is the quantile function. -/
theorem slope_fixed {κ : ℝ} (hκ : 0 < κ) {a : ℝ → ℝ} (ha : IsQuant a)
    {ψ : Path 1 → ℝ} {p : Path 1 → Path 1} (hc : Convex coin ψ p)
    (hmin : ∀ g, IsQuant g → κ / 2 * sqInt a - ψ (onePath fun s => κ * a s) ≤
      κ / 2 * sqInt g - ψ (onePath fun s => κ * g s)) :
    p (onePath fun s => κ * a s) = onePath a := by
  have hQ := onePath_Q2 ha hκ.le
  obtain ⟨ho, h1⟩ := hc.slope _ hQ
  rw [coin_second] at h1
  have hg := IsQuant.of_ordered ho h1
  have he := onePath_entry ho
  set g : ℝ → ℝ := fun s => p (onePath fun s => κ * a s) s 0 0
  have ho' : OrderedPath (onePath a) := by simpa using onePath_ordered ha zero_le_one
  have hA : L2P (onePath a) := by simpa using (onePath_Q2 ha zero_le_one).l2
  have hG : L2P (onePath g) := by simpa using (onePath_Q2 hg zero_le_one).l2
  have hs : ∀ f : ℝ → ℝ, (onePath fun s => κ * f s) = κ • onePath f := fun f => by
    funext s
    by_cases hs : s ∈ unitTime
    · rw [Pi.smul_apply, onePath, onePath, indicator_of_mem hs, indicator_of_mem hs, mul_smul]
    · rw [Pi.smul_apply, onePath, onePath, indicator_of_notMem hs, indicator_of_notMem hs,
        smul_zero]
  have h2 := hc.support _ _ hQ (onePath_Q2 hg hκ.le)
  have h3 := hmin g hg
  rw [he, hs, hs, pair_sub_right hG (hG.smul κ) (hA.smul κ), pair_smul_right,
    pair_smul_right] at h2
  rw [hs, hs, sqInt_eq, sqInt_eq] at h3
  have h4 : pair (onePath g - onePath a) (onePath g - onePath a) ≤ 0 := by
    rw [pair_sub_left hG hA (hG.sub hA), pair_sub_right hG hG hA, pair_sub_right hA hG hA,
      pair_comm (onePath a) (onePath g)]
    nlinarith
  rw [he]
  have h5 : normTwo (onePath g - onePath a) = 0 := by
    rw [normTwo, le_antisymm h4 (pair_self_nonneg _), Real.sqrt_zero]
  refine eq_of_tendsto (q := fun _ => onePath a) (fun _ => hA) hG hA ?_ ?_ (he ▸ ho) ho'
  · rw [normTwo_sub_comm, h5]; exact tendsto_const_nhds
  · simp

theorem exists_parisiPath (C : Cited) {β : ℝ} (hβ : 1 < β) {μ : ProbabilityMeasure Level}
    (hμ : IsParisiMeasure β μ) : ∃ (Q u : ℝ) (a : ℝ → ℝ) (ψ : Path 1 → ℝ) (p : Path 1 → Path 1),
    ParisiPath (β ^ 2 / 2) Q u a ψ p ∧
    parisi β μ = β ^ 2 / 4 * (1 + sqInt a) - ψ (onePath fun s => β ^ 2 / 2 * a s) := by
  obtain ⟨ψ, p, hc⟩ := exists_convex coin
  obtain ⟨Q, u, h1, h2, h3, h4, h5, h6, h7⟩ := quant_support C hβ hμ
  have hκ : 0 < β ^ 2 / 2 := by positivity
  exact ⟨Q, u, quant μ, ψ, p, ⟨hc, hκ, h1, h2, h3, h4, quant_isQuant μ, h5, h6, h7,
    slope_fixed hκ (quant_isQuant μ) hc fun g hg => parisi_min hμ hc hg,
    fun g hg => parisi_min hμ hc hg⟩, parisi_quant hc β μ⟩

end SpinGlass.Gap
