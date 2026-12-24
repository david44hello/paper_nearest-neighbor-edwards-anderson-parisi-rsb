-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Definitions
public import SpinGlass.Defs.Cascade

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass

section Marks
variable (c : FiniteLevels) {E : Fin c.r → Type} [∀ k, MeasurableSpace (E k)]

end Marks

end SpinGlass
