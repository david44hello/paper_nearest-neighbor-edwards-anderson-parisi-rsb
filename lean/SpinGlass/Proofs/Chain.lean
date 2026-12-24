-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.RegLog
public import SpinGlass.Proofs.RegIbp

/-! A Gaussian law tilted along a filtration of coordinate prefixes, with a
finite terminal variable. The conclusions of this part do not mention spins. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass

/-- Masses `a 0 < ... < a L = 1`. The coordinate `α` belongs to the block
`lev α < L`, and prefix `i` consists of the blocks up to `i`. `g i` is the log
density of prefix `i`, and `J s y` below is the log density of the whole law. -/
structure Chain (ι σ : Type) [Fintype ι] [DecidableEq ι] [Fintype σ] where
  L : ℕ
  a : ℕ → ℝ
  pos : 0 < a 0
  inc : ∀ i < L, a i < a (i + 1)
  top : a L = 1
  lev : ι → ℕ
  lev_lt : ∀ α, lev α < L
  g : ℕ → (ι → ℝ) → ℝ
  mild : ∀ i < L, Mild ∅ (g i)
  prefix_only : ∀ i < L, ∀ y z, (∀ α, lev α ≤ i → y α = z α) → g i y = g i z
  base : σ → ℝ
  slope : σ → ι → ℝ
  J : σ → (ι → ℝ) → ℝ
  J_eq : ∀ s y, J s y = base s + ∑ α, slope s α * y α -
    ∑ i ∈ Finset.range L, ((a i)⁻¹ - (a (i + 1))⁻¹) * g i y
  total : ∑ s, ∫ y, Real.exp (J s y) ∂stdG ι = 1
  marginal : ∀ i < L, ∀ y, Real.exp (g i y) =
    ∑ s, ∫ z, Real.exp (J s fun α => if lev α ≤ i then y α else z α) ∂stdG ι
  psd : ∀ j ≤ L, ∀ y (x : ι → ℝ), 0 ≤ ∑ i ∈ Finset.range j,
    ((a i)⁻¹ - (a (i + 1))⁻¹) * ∑ α, ∑ β, x α * x β * pd α (pd β (g i)) y
  K : ℝ
  K_nonneg : 0 ≤ K
  upper : ∀ j ≤ L, ∀ y (x : ι → ℝ), (∀ α, j ≤ lev α → x α = 0) →
    ∑ i ∈ Finset.range j, ((a i)⁻¹ - (a (i + 1))⁻¹) * ∑ α, ∑ β, x α * x β * pd α (pd β (g i)) y ≤
      K * ∑ α, x α ^ 2

namespace Chain
variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] (X : Chain ι σ)

/-- Functions of the terminal variable and the coordinates. -/
abbrev Fn (ι σ : Type) := σ → (ι → ℝ) → ℝ
def TameS (b : Fn ι σ) : Prop := ∀ s, Tame (b s)

def c (i : ℕ) : ℝ := (X.a i)⁻¹ - (X.a (i + 1))⁻¹
def del (i : ℕ) : ℝ := X.a (i + 1) - X.a i
def splice (i : ℕ) (y z : ι → ℝ) : ι → ℝ := fun α => if X.lev α ≤ i then y α else z α

/-- Expectation under the law with density `exp J`. -/
def E (b : Fn ι σ) : ℝ := ∑ s, ∫ y, Real.exp (X.J s y) * b s y ∂stdG ι
/-- Conditional expectation given prefix `i`. -/
def cond (i : ℕ) (b : Fn ι σ) (y : ι → ℝ) : ℝ :=
  Real.exp (-X.g i y) * ∑ s, ∫ z, Real.exp (X.J s (X.splice i y z)) * b s (X.splice i y z) ∂stdG ι

/-- The score of the whole law. -/
def p (α : ι) : Fn ι σ := fun s => pd α (X.J s)
/-- The Hessian of the log density of prefix `i`. -/
def B (i : ℕ) (α β : ι) (y : ι → ℝ) : ℝ := pd α (pd β (X.g i)) y
/-- Minus the Hessian of `J`. -/
def H (α β : ι) (y : ι → ℝ) : ℝ := ∑ i ∈ Finset.range X.L, X.c i * X.B i α β y

/-- Conditional expectation of a vector field, cut to the prefix. -/
def P (i : ℕ) (v : ι → Fn ι σ) : ι → Fn ι σ :=
  fun α _ y => if X.lev α ≤ i then X.cond i (v α) y else 0

/-- The adjoint of the gradient for the whole law. -/
def Dstar (v : ι → Fn ι σ) : Fn ι σ := fun s y =>
  ∑ α, (-pd α (v α s) y + y α * v α s y - X.p α s y * v α s y)

/-- `v = G⁻¹ D f = D f - ∑ δ_i P_i D f`. -/
def lift (f : Fn ι σ) : ι → Fn ι σ := fun α s y =>
  pd α (f s) y - ∑ i ∈ Finset.range X.L, X.del i * X.P i (fun β s => pd β (f s)) α s y

/-- `E w² + ∑ c_i E (E_i w)²`. -/
def cost (w : Fn ι σ) : ℝ := X.E (fun s y => w s y ^ 2) +
  ∑ i ∈ Finset.range X.L, X.c i * X.E fun _ y => X.cond i w y ^ 2

/-- The dual form `E x² - ∑ δ_i E (E_i x)² - a_0 (E x)²`. -/
def dual (x : Fn ι σ) : ℝ := X.E (fun s y => x s y ^ 2) -
  ∑ i ∈ Finset.range X.L, X.del i * X.E (fun _ y => X.cond i x y ^ 2) - X.a 0 * X.E x ^ 2

/-- The covariance `T_i = Cov_i (v, p)` on the prefix. -/
def cov (i : ℕ) (v : ι → Fn ι σ) (α β : ι) (y : ι → ℝ) : ℝ :=
  if X.lev α ≤ i ∧ X.lev β ≤ i then
    X.cond i (fun s y => v α s y * X.p β s y) y - X.cond i (v α) y * X.cond i (X.p β) y
  else 0

/-- `S = ∑ c_i T_i`. -/
def covSum (v : ι → Fn ι σ) (α β : ι) (y : ι → ℝ) : ℝ :=
  ∑ i ∈ Finset.range X.L, X.c i * X.cov i v α β y

/-- The energy `e(v)`. -/
def energy (v : ι → Fn ι σ) : ℝ := ∑ i ∈ Finset.range X.L, X.c i * X.E fun s y =>
  ∑ α, ∑ β, X.B i α β y * (v α s y - X.P i v α s y) * (v β s y - X.P i v β s y)

/-- The correction `r(v)`. -/
def corr (v : ι → Fn ι σ) : ℝ :=
  (∑ i ∈ Finset.range X.L, X.c i * X.E fun _ y => ∑ α, ∑ β, X.cov i v α β y * X.cov i v β α y) -
  X.E fun _ y => ∑ α, ∑ β, X.covSum v α β y * (X.covSum v β α y -
    ∑ i ∈ Finset.range X.L, X.del i *
      if X.lev α ≤ i ∧ X.lev β ≤ i then X.cond i (fun _ => X.covSum v β α) y else 0)

/-- A direction: a symmetric matrix that respects the blocks. -/
structure Direction where
  A : ι → ι → ℝ
  symm : ∀ α β, A α β = A β α
  block : ∀ α β, X.lev α ≠ X.lev β → A α β = 0

variable {X}

/-- `U = (pᵀ A p + ∑ c_i p_iᵀ A p_i) / 2`. -/
def Direction.U (A : X.Direction) : Fn ι σ := fun s y =>
  ((∑ α, ∑ β, A.A α β * X.p α s y * X.p β s y) + ∑ i ∈ Finset.range X.L, X.c i *
    ∑ α, ∑ β, A.A α β * pd α (X.g i) y * pd β (X.g i) y) / 2

/-- `tr ((A M)²)`. -/
def Direction.trSq (A : X.Direction) (M : ι → ι → ℝ) : ℝ :=
  ∑ α, ∑ β, ∑ α', ∑ β', A.A α β * M β α' * A.A α' β' * M β' α

/-- `T = E tr ((A H)² + ∑ c_i (A B_i)²)`. -/
def Direction.T (A : X.Direction) : ℝ := X.E fun _ y => A.trSq (fun α β => X.H α β y) +
  ∑ i ∈ Finset.range X.L, X.c i * A.trSq (fun α β => X.B i α β y)

/-- `∑ c_i E tr (T_i A B_i)`. -/
def Direction.cross (A : X.Direction) (v : ι → Fn ι σ) : ℝ :=
  ∑ i ∈ Finset.range X.L, X.c i * X.E fun _ y =>
    ∑ α, ∑ β, ∑ β', X.cov i v α β y * A.A β β' * X.B i β' α y

end Chain
end SpinGlass
