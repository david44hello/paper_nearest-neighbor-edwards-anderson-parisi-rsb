-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.MomLocal

/-! Sections 6.1 to 6.3: synchronization of neighboring local overlaps under the original
measure, and the local spin moments. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass

variable {β : ℝ} {μ : ProbabilityMeasure Level}

/-- Synchronization: the second moment of the local overlap at a uniform root, and its mean
square change along one step of the `S`-walk. -/
theorem overlap_sync (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ)
    (N : ℕ → Network) (hN : diffuse N) :
    Tendsto (fun m => avg (N m) fun o =>
      arrayMean β (N m) ![o] fun R => (R 0 (rowPair 0) : ℝ) ^ 2) atTop
        (𝓝 (∫ q, (q : ℝ) ^ 2 ∂(μ : Measure Level))) ∧
    Tendsto (fun m => avg (N m) fun o => ∑ u, (N m).S o u *
      arrayMean β (N m) ![o, u] fun R => ((R 0 (rowPair 0) : ℝ) - R 1 (rowPair 0)) ^ 2) atTop
        (𝓝 0) :=
  sync_limit C hβ hμ N hN

/-- The local spin moments (6.7). The width `η₀` depends only on `β`, the groups and `ε`. -/
theorem local_moments (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ)
    {I : Type} [Fintype I] [DecidableEq I] (γ : I → Bool) {k : ℕ} (hγ : Groups γ k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      ∀ A : Finset I, A.Nonempty → ∀ r s : ℝ, |r| ≤ s → s ≤ 1 →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : I → ℝ≥0 → Ω → ℝ) (X : I → ℝ → Ω → ℝ),
        ScalarPaths P β μ (groupMatrix γ |r| s) W X →
      ∀ N : ℕ → Network, diffuse N →
        Tendsto (fun m => avg (N m) fun o => ∫ g,
          (Measure.pi fun _ : I => (gibbsLaw β (N m) g : Measure (Spin (N m)))).real
            {σ | (∀ a b, a ≠ b → |siteOverlap (N m) o (σ a) (σ b) - groupMatrix γ r s a b| < η) ∧
              ε < |act (N m).S (fun x => ∏ a ∈ A, signVal (σ a x)) o - signMoment P X γ r A|}
          ∂noiseLaw (N m)) atTop (𝓝 0) :=
  local_limit C hβ hμ γ hγ hε

end SpinGlass
