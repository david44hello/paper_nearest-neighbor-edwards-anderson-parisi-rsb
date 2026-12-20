-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Proofs.KernelOrder
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set

namespace SpinGlass.Vector.Proofs


variable {k : ℕ}

/-- Charge the Hessian terms in each martingale increment to its
precision cost. The blockwise estimate and orthogonality are separate
inputs. The coefficient sum is computed here. -/
theorem energy_charge {E : Type} [AddCommGroup E] [Module ℝ E] (A : FiltrationData E)
    {K p e : ℝ} (hK : 0 ≤ K) (cost : ℕ → ℝ) (term : ℕ → ℕ → ℝ)
    (hcost : ∀ j ≤ A.n, 0 ≤ cost j)
    (horth : (∑ j ∈ Finset.range (A.n+1), cost j) ≤ p)
    (hterm : ∀ j ≤ A.n, ∀ i < j, term j i ≤ K * cost j)
    (he : e = ∑ j ∈ Finset.range (A.n+1),
        (A.a j)⁻¹ * ∑ i ∈ Finset.range j, A.delta i * term j i) :
    e ≤ K * p := by
  rw [he]
  apply le_trans _ (mul_le_mul_of_nonneg_left horth hK)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hj0 := A.pos j hj'
  have hd : (∑ i ∈ Finset.range j, A.delta i) ≤ A.a j := by
    unfold FiltrationData.delta
    rw [Finset.sum_range_sub]
    exact sub_le_self _ (A.pos 0 (Nat.zero_le _)).le
  rw [inv_mul_le_iff₀ hj0]
  apply le_trans _ (mul_le_mul_of_nonneg_right hd (mul_nonneg hK (hcost j hj')))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hij := Finset.mem_range.mp hi
  exact mul_le_mul_of_nonneg_left (hterm j hj' i hij)
    (sub_nonneg.mpr (A.inc i (hij.trans_le hj')).le)

/-- A conditional realization for one direction at one interior point.
The active masses begin after the zero segment. The same data identify
the cross term and trace in the second derivative. -/
structure KernelTest (S : Site k) (G : StepGrid k) (b : ℝ) (J : SecondData k) (v : Path k) where
  E : Type
  [grp : AddCommGroup E]
  [modR : Module ℝ E]
  Ω : Type
  [meas : MeasurableSpace Ω]
  A : FiltrationData E
  U : CopyFields Ω k
  B : CopyEquations A U
  levels : G.levels = A.n + 1
  masses : ∀ i ≤ A.n, A.a i = G.mass (i+1)
  increments : ∀ i < A.n, U.direction i = (2:ℝ) • (v (G.mass (i+1)) - v (G.mass i))
  cross : B.cross = -J.score v v
  trace : B.traceValue = J.T v v
  trace_upper : J.T v v ≤ 4 * S.R^4 * normTwo v ^2
  trace_lower : ∀ W : Mat k, W.PosSemidef → W * W = S.cov →
    4 * damping S.R b * compressSq W v ≤ J.T v v
  precision : ℝ
  bochner : precision + B.energy + B.correction ≤ J.score v v
  cost : ℕ → ℝ
  term : ℕ → ℕ → ℝ
  cost_nonneg : ∀ j ≤ A.n, 0 ≤ cost j
  orthogonal : (∑ j ∈ Finset.range (A.n+1), cost j) ≤ precision
  prefix_bound : ∀ j ≤ A.n, ∀ i < j, term j i ≤ 2 * S.R^2 * b * cost j
  decomposition : B.energy = ∑ j ∈ Finset.range (A.n+1),
    (A.a j)⁻¹ * ∑ i ∈ Finset.range j, A.delta i * term j i

theorem variation_of_kernel {S : Site k} {G : StepGrid k} {b : ℝ}
    {J : SecondData k} {v : Path k} (hb : 0 ≤ b)
    (D : KernelTest S G b J v) : Variation S b J v := by
  let := D.grp
  let := D.modR
  let := D.meas
  have hp : 0 ≤ D.precision := le_trans
    (Finset.sum_nonneg (fun i hi => D.cost_nonneg i
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))) D.orthogonal
  have ha := D.B.abs_correction
  have hs : 0 ≤ J.score v v := by
    linarith only [hp, D.bochner, (abs_le.mp ha).1]
  refine ⟨D.trace ▸ D.B.trace_nonneg,hs,D.trace_upper,D.trace_lower,
    D.precision,D.B.energy,D.B.correction,hp,D.bochner,ha,?_,?_⟩
  · exact energy_charge D.A (by positivity) D.cost D.term
      D.cost_nonneg D.orthogonal D.prefix_bound D.decomposition
  · intro x
    have hx := D.B.polarized x
    rw [D.cross,D.trace] at hx
    linarith only [hx]

/-- Alternative data for an approximating segment. The analytic and
geometric inputs are the same as in GridSegment except that the
variation inequalities are replaced by conditional increment data on
the actual grid. No Hessian at a singular limiting path is used. -/
structure KernelSegment (S : Site k) (q z : Path k) (b : ℝ) (J : ℝ → SecondData k) : Prop where
  grid : Step q ∧ Step z
  bound : 0 ≤ b ∧ TraceBound q b ∧ TraceBound z b
  valueDeriv : ∀ a ∈ Icc (0:ℝ) 1,
    HasDerivWithinAt (fun t => S.ψ (mix t q z))
      (pair (z-q) (S.p (mix a q z))) (Icc 0 1) a
  slopeDeriv : ∀ a ∈ Icc (0:ℝ) 1, ∀ x y : ℝ,
    let v := x • (z-q) + y • (S.p z - S.p q)
    HasDerivWithinAt (fun t => pair v (S.p (mix t q z)))
      ((J a).H (z-q) v) (Icc 0 1) a
  increments : ∀ a ∈ Ioo (0:ℝ) 1, ∀ x y : ℝ,
    Nonempty (KernelTest S (S.grid (mix a q z)) b (J a)
      (x • (z-q) + y • (S.p z - S.p q)))
  pairing : pair (S.p z - S.p q) (S.p z) - pair (S.p z - S.p q) (S.p q) =
    normTwo (S.p z - S.p q)^2

theorem segment_of_kernel {S : Site k} {q z : Path k} {b : ℝ} {J : ℝ → SecondData k}
    (D : KernelSegment S q z b J) : GridSegment S q z b J := by
  refine ⟨D.grid, D.bound, D.valueDeriv, D.slopeDeriv, ?_, D.pairing⟩
  intro a ha x y
  obtain ⟨test⟩ := D.increments a ha x y
  exact variation_of_kernel D.bound.1 test

end SpinGlass.Vector.Proofs
