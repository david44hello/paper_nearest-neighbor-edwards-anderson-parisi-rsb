-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Proofs.KernelWeights
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.MeasureTheory.Measure.Prod
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set

namespace SpinGlass.Vector.Proofs


variable {E : Type} [AddCommGroup E] [Module ℝ E]

variable {Ω : Type} [MeasurableSpace Ω] {d : ℕ}

/-- Two samples conditionally independent given the first i+1 blocks
have a swap-invariant joint law. Conditional factorization itself enters
through the four trace identities in CopyEquations. The fields p and v
are martingale differences, indexed by increment, outcome and block. -/
structure CopyFields (Ω : Type) [MeasurableSpace Ω] (d : ℕ) where
  μ : ℕ → Measure (Ω × Ω)
  swap : ∀ i, MeasurePreserving Prod.swap (μ i) (μ i)
  p : ℕ → Ω → ℕ → Spin d
  v : ℕ → Ω → ℕ → Spin d
  direction : ℕ → Mat d
  symm : ∀ l a b, direction l a b = direction l b a

namespace CopyFields
variable (U : CopyFields Ω d)

/-- Old coordinates only, before either increment. -/
def X (j k i : ℕ) (ω : Ω × Ω) :=
  ∑ l ∈ Finset.range (i+1), dotProduct (U.v j ω.1 l) (U.p k ω.2 l)

def Y (j k i : ℕ) (ω : Ω × Ω) := U.X k j i ω.swap

/-- The polarized direction Ap uses one symmetric matrix per
old block, shared by both copies. -/
def Z (j k i : ℕ) (ω : Ω × Ω) :=
  ∑ l ∈ Finset.range (i+1), ∑ a, ∑ b, U.p j ω.1 l a * U.direction l a b * U.p k ω.2 l b

/-- With one active level the terminal pair retains the first block. -/
theorem first_prefix (ω : Ω × Ω) :
    U.X 1 1 0 ω = dotProduct (U.v 1 ω.1 0) (U.p 1 ω.2 0) ∧
    U.Z 1 1 0 ω = ∑ a, ∑ b, U.p 1 ω.1 0 a * U.direction 0 a b * U.p 1 ω.2 0 b := by
  simp [X, Z]

theorem Z_swap (j k i : ℕ) (ω : Ω × Ω) :
    U.Z k j i ω.swap = U.Z j k i ω := by
  unfold Z
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [U.symm l b a]
  simp only [Prod.fst_swap, Prod.snd_swap]
  ring

def xx (j k i : ℕ) := ∫ ω, U.X j k i ω ^ 2 ∂U.μ i
def yy (j k i : ℕ) := ∫ ω, U.Y j k i ω ^ 2 ∂U.μ i
def xy (j k i : ℕ) := ∫ ω, U.X j k i ω * U.Y j k i ω ∂U.μ i
def xz (j k i : ℕ) := ∫ ω, U.X j k i ω * U.Z j k i ω ∂U.μ i
def yz (j k i : ℕ) := ∫ ω, U.Y j k i ω * U.Z j k i ω ∂U.μ i
def zz (j k i : ℕ) := ∫ ω, U.Z j k i ω ^ 2 ∂U.μ i

theorem yy_swap (j k i : ℕ) : U.yy j k i = U.xx k j i :=
  (U.swap i).integral_comp (MeasurableEquiv.prodComm (α := Ω) (β := Ω)).measurableEmbedding
    (fun ω => U.X k j i ω ^ 2)

theorem yz_swap (j k i : ℕ) : U.yz j k i = U.xz k j i := by
  have he := (U.swap i).integral_comp (MeasurableEquiv.prodComm (α := Ω) (β := Ω)).measurableEmbedding
    (fun ω => U.X k j i ω * U.Z k j i ω)
  simpa only [yz, Y, xz, U.Z_swap] using he

def Products (j k i : ℕ) : Prop :=
  Integrable (fun ω => U.X j k i ω ^ 2) (U.μ i) ∧
  Integrable (fun ω => U.Y j k i ω ^ 2) (U.μ i) ∧
  Integrable (fun ω => U.X j k i ω * U.Y j k i ω) (U.μ i) ∧
  Integrable (fun ω => U.X j k i ω * U.Z j k i ω) (U.μ i) ∧
  Integrable (fun ω => U.Y j k i ω * U.Z j k i ω) (U.μ i) ∧
  Integrable (fun ω => U.Z j k i ω ^ 2) (U.μ i)

theorem minus_square {j k i : ℕ} (h : U.Products j k i) :
    0 ≤ U.xx j k i + U.yy j k i - 2 * U.xy j k i := by
  obtain ⟨ha,hb,hc,_⟩ := h
  unfold xx yy xy
  rw [← integral_add ha hb, ← integral_const_mul, ← integral_sub (ha.fun_add hb) (hc.const_mul 2)]
  apply integral_nonneg
  intro ω
  simp only [Pi.zero_apply]
  linarith only [sq_nonneg (U.X j k i ω - U.Y j k i ω)]

theorem plus_square {j k i : ℕ} (h : U.Products j k i) (t : ℝ) :
    0 ≤ U.xx j k i + U.yy j k i + 2 * U.xy j k i +
        (4*t) * (U.xz j k i + U.yz j k i) + (4*t^2) * U.zz j k i := by
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := h
  unfold xx yy xy xz yz zz
  rw [← integral_add ha hb, ← integral_add hd he, ← integral_const_mul,
      ← integral_const_mul, ← integral_const_mul]
  have h1 := (ha.fun_add hb).fun_add (hc.const_mul 2)
  have h2 := (hd.fun_add he).const_mul (4*t)
  rw [← integral_add (ha.fun_add hb) (hc.const_mul 2), ← integral_add h1 h2,
    ← integral_add (h1.fun_add h2) (hf.const_mul (4*t^2))]
  apply integral_nonneg
  intro ω
  simp only [Pi.zero_apply]
  linarith only [sq_nonneg (U.X j k i ω + U.Y j k i ω + 2*t*U.Z j k i ω)]

end CopyFields

end SpinGlass.Vector.Proofs
