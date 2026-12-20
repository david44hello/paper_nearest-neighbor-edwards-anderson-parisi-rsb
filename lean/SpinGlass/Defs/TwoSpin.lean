-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Defs.Vector
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Scalar continuation and two-spin supports. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace SpinGlass

structure Scalar where
  β : ℝ
  cold : 1 < β
  Q : ℝ
  interior : 0 < Q ∧ Q < 1
  Γ : ℝ → ℝ
  a : ℝ → ℝ
  quantile : MonotoneOn a (Set.Ici 0)
  bounds : ∀ s ∈ Set.Ico (0:ℝ) 1, a s ∈ Set.Icc 0 Q
  extension : ∀ s, 1 ≤ s → a s = 1
  Φ : ℝ
  P : ℝ

def Scalar.c (S : Scalar) := S.β^2 / 4
def Scalar.mass (S : Scalar) := ∫ s in Vector.unitTime, S.a s ^ 2
def Scalar.decay (S : Scalar) (t : ℝ) := Real.exp (-S.β^2 * (t-S.Q) / 2)

/-- The tilted heat estimates and the Itô differentiation are inputs. -/
structure Heat (S : Scalar) where
  sech4 : ℝ → ℝ
  fixed : ∀ t ∈ Set.Icc (0:ℝ) S.Q, S.Γ t = t
  ito : ∀ t ≥ S.Q, HasDerivAt S.Γ (S.β^2 * sech4 t) t
  positive : ∀ t ≥ S.Q, 0 < sech4 t
  atQ : S.β^2 * sech4 S.Q ≤ 1
  translated : ∀ t ≥ S.Q, sech4 t ≤ S.decay t * sech4 S.Q
  gap : ∀ t ≥ S.Q, 0 ≤ 1 - S.Γ t ∧ 1 - S.Γ t ≤ S.decay t * (1 - S.Q)

def diagonalEntry (S : Scalar) (v s : ℝ) :=
  min (S.a (2*s)) (max |v| (S.a s))

def offEntry (S : Scalar) (v s : ℝ) :=
  (if 0 ≤ v then (1:ℝ) else -1) * min |v| (S.a (2*s))

def equalDiag (a b : ℝ) : Vector.Mat 2 := Matrix.of fun i j => if i = j then a else b

def slope (S : Scalar) (v : ℝ) : Vector.Path 2 :=
  Vector.unitTime.indicator fun s => equalDiag (diagonalEntry S v s) (offEntry S v s)

def splitPath (S : Scalar) (t : ℝ → ℝ) (v : ℝ) : Vector.Path 2 :=
  Vector.unitTime.indicator fun s =>
    (2 * S.c) • (slope S v s + if 1/2 ≤ s then
      (t |v| - |v|) • equalDiag 1 (if 0 ≤ v then 1 else -1) else 0)

def matSq (A : Vector.Mat 2) := Vector.dotM A A
def pathSq (p : Vector.Path 2) := Vector.pair p p
def secondPair (v : ℝ) := equalDiag 1 v

/-- Data from the scalar split recursion, before subtraction of the pairing. -/
structure Split (S : Scalar) (v : ℝ) (t : ℝ → ℝ) (A : Vector.Site 2) : Prop where
  inverse : ∀ u ∈ Set.Ico (0:ℝ) 1, 0 ≤ t u ∧ S.Γ (t u) = u
  law : A.second = secondPair v
  symmetric : A.centroid = 0
  spins : ∀ i j, |A.spin i j| = 1
  input : Vector.SiteAnalysis A
  admissible : Vector.Q2 (splitPath S t v)
  moments : A.p (splitPath S t v) = slope S v
  parisi : S.P = S.Φ - S.c * (1 - S.mass)
  recursion : A.ψ (splitPath S t v) = -2*S.Φ + 4*S.c*(1 + t |v| * |v|)
  pairing : Vector.pair (slope S v) (splitPath S t v) =
    2*S.c*pathSq (slope S v) + 4*S.c * |v| * (t |v| - |v|)

end SpinGlass
