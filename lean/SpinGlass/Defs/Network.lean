-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Definitions

/-! Section 1.1 of the paper: symmetric stochastic variance profiles, the
unperturbed Gibbs measure, the local overlap array and its conditional law,
walks and tori. Replicas are numbered from 0. -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
namespace SpinGlass

/-! ### Profiles and the Gibbs measure -/

/-! ### Overlap arrays -/

theorem measurable_localArray (N : Network) (x : Site N) : Measurable (localArray N x) := by
  refine Measurable.of_eval fun p => ?_
  have h : Measurable fun q : Spin N × Spin N =>
      (⟨siteOverlap N x q.1 q.2, siteOverlap_mem N x _ _⟩ : Set.Icc (-1 : ℝ) 1) :=
    measurable_of_countable _
  have hp : Measurable fun σ : ℕ → Spin N => (σ p.1.1, σ p.1.2) :=
    (measurable_pi_apply p.1.1).prodMk (measurable_pi_apply p.1.2)
  exact h.comp hp

/-! ### Roots and walks -/

/-! ### Tori -/

end SpinGlass
