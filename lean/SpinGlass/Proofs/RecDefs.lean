-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.RegLog
public import SpinGlass.Proofs.RegIbp

/-! The one-site recursion with numbered levels. The step `m` has the exponent `a m`
and the covariance `Q m`, and leads from the level `m + 1` to the level `m`. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass
variable {k : ℕ}

/-- `n` steps of the recursion, the last one with number `m`. -/
def climb (a : ℕ → ℝ) (Q : ℕ → Mat k) (f : Vec k → ℝ) : ℕ → ℕ → Vec k → ℝ
  | 0, _ => f
  | n + 1, m => logStep (a m) (Q m) (climb a Q f n (m + 1))

/-- The function `F_m` when `f` stands at the level `L`. -/
def stage (a : ℕ → ℝ) (Q : ℕ → Mat k) (f : Vec k → ℝ) (L m : ℕ) : Vec k → ℝ :=
  climb a Q f (L - m) m

/-- `n` tilted means of `G`, the last one with number `m`, for the levels `F`. -/
def pull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ℕ → ℝ) (Q : ℕ → Mat k)
    (F : ℕ → Vec k → ℝ) (G : Vec k → E) : ℕ → ℕ → Vec k → E
  | 0, _ => G
  | n + 1, m => tiltStep (a m) (Q m) (F (m + 1)) (pull a Q F G n (m + 1))

/-- The value `q_j = (Q_0 + ... + Q_{j-1}) / 2` of the path after `j` increments. -/
def cum (Q : ℕ → Mat k) (j : ℕ) : Mat k := (1 / 2 : ℝ) • ∑ l ∈ Finset.range j, Q l

/-- Positive increasing exponents, up to `a L = 1`. -/
structure Times (L : ℕ) (a : ℕ → ℝ) : Prop where
  pos : 0 < a 0
  inc : ∀ i < L, a i < a (i + 1)
  top : a L = 1

/-- The same, where the first exponent may vanish. -/
structure Times₀ (L : ℕ) (a : ℕ → ℝ) : Prop where
  nonneg : 0 ≤ a 0
  inc : ∀ i < L, a i < a (i + 1)
  top : a L = 1

namespace FiniteLaw
variable (ν : FiniteLaw k)

/-- `F_0(0) - ν h`. -/
def obj (a : ℕ → ℝ) (Q : ℕ → Mat k) (L : ℕ) (h : Vec k → ℝ) : ℝ :=
  climb a Q (ν.terminal h) L 0 0 - ν.field h

/-- `h` minimizes the objective. -/
def IsMin (a : ℕ → ℝ) (Q : ℕ → Mat k) (L : ℕ) (h : Vec k → ℝ) : Prop :=
  ∀ h', ν.obj a Q L h ≤ ν.obj a Q L h'

/-- The conditional mean of the spin at the level `j`. -/
def mean (a : ℕ → ℝ) (Q : ℕ → Mat k) (L : ℕ) (h : Vec k → ℝ) (j : ℕ) : Vec k → Vec k :=
  pull a Q (stage a Q (ν.terminal h) L) (ν.spinMean h) (L - j) j

/-- The second moment of the conditional mean at the level `j`. -/
def mom (a : ℕ → ℝ) (Q : ℕ → Mat k) (L : ℕ) (h : Vec k → ℝ) (j : ℕ) : Mat k :=
  Matrix.of fun p q => pull a Q (stage a Q (ν.terminal h) L)
    (fun x => ν.mean a Q L h j x p * ν.mean a Q L h j x q) j 0 0

end FiniteLaw

/-- `eᵀ D²F e`. -/
def hessForm (F : (Fin k → ℝ) → ℝ) (e x : Fin k → ℝ) : ℝ :=
  ∑ i, ∑ j, e i * e j * pd i (pd j F) x
/-- `e · DF`. -/
def gradForm (F : (Fin k → ℝ) → ℝ) (e x : Fin k → ℝ) : ℝ := ∑ i, e i * pd i F x

/-- Bounded derivatives, `0 ≤ D²F` and `D²F + DF DFᵀ ≤ R²`. -/
structure HessBound (R : ℝ) (F : (Fin k → ℝ) → ℝ) : Prop where
  mild : Mild ∅ F
  lower : ∀ e x, 0 ≤ hessForm F e x
  upper : ∀ e x, hessForm F e x + gradForm F e x ^ 2 ≤ R ^ 2 * ∑ i, e i ^ 2

/-- The levels `F 0, ..., F L` of a recursion with positive exponents, in Gaussian
coordinates. The increment `m` is `B m y` with a standard Gaussian `y`. -/
structure Tower (ν : FiniteLaw k) (L : ℕ) where
  a : ℕ → ℝ
  times : Times L a
  h : Vec k → ℝ
  B : ℕ → Mat k
  F : ℕ → (Fin k → ℝ) → ℝ
  bound : ∀ m ≤ L, HessBound ν.radius (F m)
  last : ∀ x, F L x = ν.terminal h (WithLp.toLp 2 x)
  step : ∀ m < L, ∀ x, Real.exp (a m * F m x) =
    ∫ y, Real.exp (a m * F (m + 1) (x + (B m).mulVec y)) ∂stdG (Fin k)

namespace Tower
variable {ν : FiniteLaw k} {L : ℕ} (W : Tower ν L)

/-- The position `S_m` after the first `m` increments. -/
def S (m : ℕ) (y : Fin L × Fin k → ℝ) : Fin k → ℝ :=
  fun i => ∑ α : Fin L × Fin k, if (α.1 : ℕ) < m then W.B α.1 i α.2 * y α else 0

/-- The log density of the increments up to number `i`. -/
def g (i : ℕ) (y : Fin L × Fin k → ℝ) : ℝ :=
  W.a i * W.F (i + 1) (W.S (i + 1) y) -
    ∑ l ∈ Finset.range i, (W.a (l + 1) - W.a l) * W.F (l + 1) (W.S (l + 1) y) - W.a 0 * W.F 0 0

/-- The log density of the increments and the spin. -/
def J (s : ν.supp) (y : Fin L × Fin k → ℝ) : ℝ :=
  W.h s + ∑ i, (s : Vec k) i * W.S L y i -
    ∑ l ∈ Finset.range L, (W.a (l + 1) - W.a l) * W.F (l + 1) (W.S (l + 1) y) - W.a 0 * W.F 0 0

/-- The mean of `φ` after the step `m`, tilted by `exp (a_m F_{m+1})`. -/
def tilt (m : ℕ) (φ : (Fin k → ℝ) → ℝ) (x : Fin k → ℝ) : ℝ :=
  Real.exp (-(W.a m * W.F m x)) *
    ∫ y, Real.exp (W.a m * W.F (m + 1) (x + (W.B m).mulVec y)) *
      φ (x + (W.B m).mulVec y) ∂stdG (Fin k)

/-- `n` tilted means, the last one with number `m`. -/
def pull (φ : (Fin k → ℝ) → ℝ) : ℕ → ℕ → (Fin k → ℝ) → ℝ
  | 0, _ => φ
  | n + 1, m => W.tilt m (pull φ n (m + 1))

/-- The sum of the squared entries of the matrices `B`, that is the trace of all covariances. -/
def total : ℝ := ∑ l ∈ Finset.range L, ∑ i, ∑ j, W.B l i j ^ 2

/-- The Hessian of `F_m` as a matrix. -/
def hess (m : ℕ) (x : Fin k → ℝ) : Mat k := Matrix.of fun p q => pd p (pd q (W.F m)) x

end Tower
end SpinGlass
