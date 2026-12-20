-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Proofs.Selection
public import SpinGlass.Proofs.StrictTie

/-! Reduced hypotheses for the vector results. The order, separation,
pairing and strictness facts available for the concrete path cone are
inserted below. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
namespace SpinGlass.Vector.Proofs
variable {k : ℕ}

structure EvolutionInputs (F : Flow k) : Prop where
  firstVariance : ∀ A B : Mat k, A.PosSemidef → B.PosSemidef →
    ∃ V : ℝ, 0 ≤ V ∧ V = F.ξ (A+B) - F.ξ A
  mixedVariance : ∀ A B C : Mat k, A.PosSemidef → B.PosSemidef → C.PosSemidef →
    ∃ V : ℝ, 0 ≤ V ∧ V = F.ξ (A+C+B) - F.ξ (A+C) - F.ξ (A+B) + F.ξ A
  finiteApprox : ∀ ν, supported F.μ ν → ∃ S : ℕ → Site k, ∃ c : ℕ → ℝ,
    (∀ i, SiteAnalysis (S i)) ∧ ∀ q, Q2 q →
      Tendsto (fun i => (S i).ψ q - c i) atTop (𝓝 (F.φ ν q))
  chenXia : ∀ ν, supported F.μ ν → ProperCov F.ξ → ConvexInitial (F.φ ν) →
    IsLUB (lowerSet F ν QInf QInf) (F.solution ν)
  chenHoIssa : ∃ v : ℝ, Tendsto F.energy atTop (𝓝 v) ∧ IsLeast (entropic F F.solution) v

structure SelectionInputs (F : Flow k) (ν : Law k) : Prop where
  slopeLimits : ∀ y, Q2 y → Box (secondLaw ν) (F.g ν y) ∧
    ∃ S : ℕ → Site k, ∃ c : ℕ → ℝ,
      (∀ i, SiteAnalysis (S i) ∧ (S i).R^4 ≤ 1) ∧
      ∀ z, Q2 z → Tendsto (fun i => (S i).ψ z - c i) atTop (𝓝 (F.φ ν z)) ∧
        Tendsto (fun i => pair (z-y) ((S i).p y)) atTop
          (𝓝 (pair z (F.g ν y) - pair y (F.g ν y)))
  density : ∀ p, QInf p → ∀ z, Q2 z →
    ∃ u : ℕ → Path k, (∀ i, QInf (u i)) ∧
      Tendsto (fun i => F.pay ν p (u i)) atTop (𝓝 (F.pay ν p z))
  compact : ∀ u : ℕ → Path k, (∀ i, Box (secondLaw ν) (u i)) →
    ∃ p, Box (secondLaw ν) p ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun i => tie (u (σ i))) atTop (𝓝 (tie p)) ∧
      ∀ z, Q2 z → Tendsto (fun i => F.pay ν (u (σ i)) z) atTop (𝓝 (F.pay ν p z))
  derivative : ∀ p r, Box (secondLaw ν) p → Box (secondLaw ν) r →
    HasDerivWithinAt (fun a => F.t * F.H (mix a p r))
      ((pair (F.shift p) r - pair F.q r) - (pair (F.shift p) p - pair F.q p)) (Ici 0) 0
  gradientMaximum : IsGreatest
    {r : ℝ | ∃ A : Mat k, A.PosSemidef ∧ (secondLaw ν - A).PosSemidef ∧ r = frob (F.grad A)}
    (F.gradBound ν)
  admissible : ProperCov F.ξ → ∀ p, Box (secondLaw ν) p →
    Q2 (F.shift p) ∧ Restricted F ν (F.shift p)
  mean : ProperCov F.ξ → ∀ p r, Box (secondLaw ν) p → Box (secondLaw ν) r →
    ∃ u, Q2 u ∧ F.H r - F.H p = pair u r - pair u p

theorem use_evolution {F : Flow k} (h : EvolutionInputs F) : Evolution F :=
  ⟨concrete_cone k, h.firstVariance, h.mixedVariance, h.finiteApprox, h.chenXia, h.chenHoIssa⟩

theorem use_selection {F : Flow k} {ν : Law k} (h : SelectionInputs F ν) : Selection F ν where
  slopeLimits := h.slopeLimits
  ambientLeft := fun _ _ _ => PathCone.ambient_left
  ambientScale := fun y p _ _ => PathCone.pair_scale y p
  separates := fun _ _ => PathCone.separates
  density := h.density
  rankOne := PathCone.rank_one ν
  compact := h.compact
  strict := fun _ _ => PathCone.strict_tie
  derivative := h.derivative
  gradientMaximum := h.gradientMaximum
  admissible := h.admissible
  mean := h.mean

theorem vector_formulas (F : Flow k) (h : EvolutionInputs F) :
    Outer F ∧ ∀ ν, supported F.μ ν → Hopf F ν (F.solution ν) := by
  have e := use_evolution h
  exact ⟨outer_minimum F e,fixed_law F e⟩

theorem vector_maximum (F : Flow k) (h : EvolutionInputs F)
    (ν : Law k) (hν : supported F.μ ν) (r : SelectionInputs F ν) :
    (∀ y, Q2 y → Box (secondLaw ν) (F.g ν y) ∧ IsSlope (F.φ ν) y (F.g ν y) ∧
      ∀ p, SymmetricL2 p → IsSlope (F.φ ν) y p → p =ᵐ[volume.restrict unitTime] F.g ν y) ∧
    MaxOver F ν (fun _ => True) ∧
    (∃ y p, Q2 y ∧ Box (secondLaw ν) p ∧ y = F.shift p ∧ p = F.g ν y ∧ F.trial ν y = F.solution ν) ∧
    MaxOver F ν (Fixed F ν) ∧ MaxOver F ν (Restricted F ν) ∧
    MaxOver F ν (fun y => Fixed F ν y ∧ Restricted F ν y) := by
  have e := use_evolution h
  have s := use_selection r
  obtain ⟨hgrad,hmax⟩ := single_maximum F e ν hν s
  exact ⟨hgrad,hmax,stationary_maximizer F e ν hν s,restricted_maxima F e ν hν s⟩

end SpinGlass.Vector.Proofs
