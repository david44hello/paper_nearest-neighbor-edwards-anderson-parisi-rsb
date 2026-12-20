-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Defs.Vector
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import SpinGlass.Proofs.TraceGrid
public import SpinGlass.Proofs.KernelTests
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set

namespace SpinGlass.Vector.Proofs
variable {k : ℕ}

/-- Obtain the directional input required by KernelSegment without
assuming either of the trace inequalities. The tilted law is also the
single-copy space for the conditional increment identities. -/
theorem test_of_trace {S : Site k} {G : StepGrid k} {b : ℝ} {J : SecondData k} {v : Path k}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (D : TraceData S G b J v Ω μ)
    {E : Type} [AddCommGroup E] [Module ℝ E]
    (A : FiltrationData E) (U : CopyFields Ω k) (B : CopyEquations A U)
    (levels : G.levels = A.n + 1)
    (masses : ∀ i ≤ A.n, A.a i = G.mass (i+1))
    (increments : ∀ i < A.n, U.direction i = (2:ℝ) • (v (G.mass (i+1)) - v (G.mass i)))
    (cross : B.cross = -J.score v v)
    (trace : B.traceValue = J.T v v)
    (precision : ℝ) (bochner : precision + B.energy + B.correction ≤ J.score v v)
    (cost : ℕ → ℝ) (term : ℕ → ℕ → ℝ)
    (cost_nonneg : ∀ j ≤ A.n, 0 ≤ cost j)
    (orthogonal : (∑ j ∈ Finset.range (A.n+1), cost j) ≤ precision)
    (prefix_bound : ∀ j ≤ A.n, ∀ i < j, term j i ≤ 2 * S.R^2 * b * cost j)
    (decomposition : B.energy = ∑ j ∈ Finset.range (A.n+1),
      (A.a j)⁻¹ * ∑ i ∈ Finset.range j, A.delta i * term j i) :
    Nonempty (KernelTest S G b J v) := by
  obtain ⟨hu,hl⟩ := trace_of_grid D
  exact ⟨{ E := E, Ω := Ω, A := A, U := U, B := B,
           levels := levels, masses := masses, increments := increments,
           cross := cross, trace := trace, trace_upper := hu, trace_lower := hl,
           precision := precision, bochner := bochner, cost := cost, term := term,
           cost_nonneg := cost_nonneg, orthogonal := orthogonal, prefix_bound := prefix_bound,
           decomposition := decomposition }⟩

end SpinGlass.Vector.Proofs
