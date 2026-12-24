-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.NetDefs

/-! Blocks and permutations of replica labels, symmetries of a network. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass

/-- The array of the replicas `i, (m+1)+i, 2(m+1)+i, …`. For `i < m` these blocks of labels
are disjoint. -/
def block (m i : ℕ) (r : Arr) : Arr := fun p =>
  r ⟨((m + 1) * p.1.1 + i, (m + 1) * p.1.2 + i),
    Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left p.2 m.succ_pos) i⟩

theorem continuous_block (m i : ℕ) : Continuous (block m i) :=
  continuous_pi fun _ => continuous_apply _

/-- The array after a permutation of the replicas. -/
def relabel (π : Equiv.Perm ℕ) (r : Arr) : Arr := fun p =>
  if h : π p.1.1 < π p.1.2 then r ⟨(π p.1.1, π p.1.2), h⟩
  else r ⟨(π p.1.2, π p.1.1),
    lt_of_le_of_ne (not_lt.mp h) fun e => p.2.ne (π.injective e.symm)⟩

theorem continuous_relabel (π : Equiv.Perm ℕ) : Continuous (relabel π) := by
  refine continuous_pi fun p => ?_
  unfold relabel
  split_ifs <;> exact continuous_apply _

/-- A permutation of the sites that preserves the entries of `S`. -/
def IsAut (N : Network) (φ : Equiv.Perm (Site N)) : Prop := ∀ x y, N.S (φ x) (φ y) = N.S x y

/-- Symmetries lead from every site to every site, and from every directed edge to every
directed edge. -/
def Homogeneous (N : Network) : Prop :=
  (∀ u v, ∃ φ, IsAut N φ ∧ φ u = v) ∧
  ∀ u v u' v', 0 < N.S u v → 0 < N.S u' v' → ∃ φ, IsAut N φ ∧ φ u = u' ∧ φ v = v'

end SpinGlass
