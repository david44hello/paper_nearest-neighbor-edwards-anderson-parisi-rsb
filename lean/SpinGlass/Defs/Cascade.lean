-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Definitions
public import SpinGlass.Defs.Network

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace SpinGlass
namespace FiniteLevels
variable (c : FiniteLevels)

end FiniteLevels

theorem measurable_signFlip : Measurable fun z : Arr × (ℕ → Bool) => signFlip z.2 z.1 := by
  refine Measurable.of_eval fun p => Measurable.subtype_mk ?_
  have h (a : ℕ) : Measurable fun z : Arr × (ℕ → Bool) => signVal (z.2 a) :=
    (measurable_of_countable signVal).comp ((measurable_pi_apply a).comp measurable_snd)
  exact ((h _).mul (h _)).mul
    (measurable_subtype_coe.comp ((measurable_pi_apply p).comp measurable_fst))

end SpinGlass
