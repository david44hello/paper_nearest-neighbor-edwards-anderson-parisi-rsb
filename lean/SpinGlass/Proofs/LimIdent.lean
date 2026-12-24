-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimSite
public import SpinGlass.Proofs.LimMean
public import SpinGlass.Proofs.LimMoment

/-! The limit model has all identities. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Cav

variable {β : ℝ} {μ : ProbabilityMeasure Level} {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁]
  [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁]
  [IsProbabilityMeasure P₂] {G : Ω₁ → ProbabilityMeasure Hil} {Y : Ω₂ → Hil → ℝ}
  {G' : Ω₁ × Ω₂ → ProbabilityMeasure Hil}

theorem identities_of_limit (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ) {N : ℕ → Network}
    (hN : diffuse N) (hc : Cavity β P₁ P₂ G Y G') (h : CavityLimit β N P₁ P₂ G Y)
    (h' : SpinLimit β N P₁ P₂ Y G') : Identities β μ P₁ P₂ G Y G' where
  toCavity := hc
  energy := energy_limit C hβ hμ hN h'
  site _ _ hij _ hF hi := site_limit hc h' hij hF hi
  moments _ _ _ γ _ hγ _ hε := moment_limit C hβ hμ hN hc h' γ hγ hε
  mean := mean_limit C hβ hμ hN hc h
  flip := flip_limit hc h'

end SpinGlass.Cav
