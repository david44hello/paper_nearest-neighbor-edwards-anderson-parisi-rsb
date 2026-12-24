-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.HopfApprox
public import SpinGlass.Proofs.HopfInit
public import SpinGlass.Proofs.HopfSlope

/-! The properties of `φ_ν` for every law on the support. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass
variable {k : ℕ}

theorem phiGood (hk : 0 < k) (chi22 : CHI_Lemma_2_2) (chi52 : CHI_Definition_5_2)
    (chi61 : CHI_Proposition_6_1) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Mat k → ℝ} {X : ∀ N : ℕ, (Fin N → Vec k) → Ω → ℝ}
    (hξ : CovarianceAssumptions ξ X P) {lam : Measure (Vec k)} [IsProbabilityMeasure lam]
    (hlam : InUnitBall lam) {ν : Measure (Vec k)} (hν : ν ∈ LawsOn lam) : PhiGood ν := by
  obtain ⟨η, hη, hW, hD⟩ := finite_approx hlam hν
  have hL : ∀ i, (η i).toMeasure ∈ LawsOn lam := fun i => (η i).lawsOn (hη i)
  obtain ⟨h0, -, hlip, hmono, -⟩ := chi22 k hk lam hlam ν hν
  exact ⟨h0, hlip, hmono, fun y hy => slope_limit (fun i => finite_good hk chi22 hlam (η i) (hη i))
    (fun q hq => phi_tendsto hk chi22 chi52 chi61 hξ hlam hν hL hW hq) hD hy⟩

end SpinGlass
