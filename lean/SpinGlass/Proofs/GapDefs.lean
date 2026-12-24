-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.NetDefs
public import SpinGlass.Proofs.HopfCone
public import SpinGlass.Paper.PathConvexity

/-! Definitions for Section 5: the scalar recursion with terminal function `log (2 cosh x)`,
the paths of two spins, and the two laws. Scalar levels are variances. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass.Gap

/-! ### The scalar recursion -/

/-- `log (2 cosh x)`. -/
def lcosh (x : ℝ) : ℝ := Real.log (2 * Real.cosh x)

/-- Lipschitz with constant one. -/
def Lip1 (f : ℝ → ℝ) : Prop := ∀ x y, |f x - f y| ≤ |x - y|

/-- The mean of `g` after a Gaussian increment of variance `v`, tilted by `exp (m f)`. -/
def tilt (m v : ℝ) (f g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ z, Real.exp (m * f (x + z)) ∂gaussianReal 0 v.toNNReal)⁻¹ *
    ∫ z, Real.exp (m * f (x + z)) * g (x + z) ∂gaussianReal 0 v.toNNReal

/-- A scalar step function, as a list of pairs (exponent, level): it has the level `q` from
time `m` until the next time of the list. -/
abbrev Levels := List (ℝ × ℝ)

/-- Strictly increasing exponents in `(a, 1)` and nondecreasing levels, from `p` on. -/
def Ok : ℝ → ℝ → Levels → Prop
  | _, _, [] => True
  | a, p, (m, q) :: l => a < m ∧ m < 1 ∧ p ≤ q ∧ Ok m q l

/-- Nondecreasing exponents in `[a, 1]` and nondecreasing levels, from `p` on. -/
def Weak : ℝ → ℝ → Levels → Prop
  | _, _, [] => True
  | a, p, (m, q) :: l => a ≤ m ∧ m ≤ 1 ∧ p ≤ q ∧ Weak m q l

/-- The last level. -/
def top : ℝ → Levels → ℝ
  | p, [] => p
  | _, (_, q) :: l => top q l

/-- The level at time `s`, starting from the level `p`. -/
def levelAt : ℝ → Levels → ℝ → ℝ
  | p, [], _ => p
  | p, (m, q) :: l, s => if s < m then p else levelAt q l s

/-- The recursion with terminal function `log (2 cosh x)`, started at the level `p`. The
increment at `(m, q)` has the exponent `m` and the variance `q` minus the previous level. -/
def val : ℝ → Levels → ℝ → ℝ
  | _, [] => lcosh
  | p, (m, q) :: l => hopf m (q - p) (val q l)

/-- The conditional mean of `tanh` of the terminal position, given the position at level `p`.
It is the derivative of `val`. -/
def mean : ℝ → Levels → ℝ → ℝ
  | _, [] => Real.tanh
  | p, (m, q) :: l => tilt m (q - p) (val q l) (mean q l)

/-- The second moment of the conditional mean at the level `V`, given the position `x` at
the level `p ≤ V`. Beyond the last level the exponent is one. -/
def gam : ℝ → Levels → ℝ → ℝ → ℝ
  | p, [], V => tilt 1 (V - p) lcosh fun x => Real.tanh x ^ 2
  | p, (m, q) :: l, V =>
      if V ≤ q then tilt m (V - p) (hopf m (q - V) (val q l)) fun x =>
        tilt m (q - V) (val q l) (mean q l) x ^ 2
      else tilt m (q - p) (val q l) (gam q l V)

/-- The same recursion with an arbitrary terminal function. -/
def valFrom (f : ℝ → ℝ) : ℝ → Levels → ℝ → ℝ
  | _, [] => f
  | p, (m, q) :: l => hopf m (q - p) (valFrom f q l)

/-- The conditional mean of `g` of the terminal position, for the recursion `valFrom f`. -/
def carry (f : ℝ → ℝ) : ℝ → Levels → (ℝ → ℝ) → ℝ → ℝ
  | _, [], g => g
  | p, (m, q) :: l, g => tilt m (q - p) (valFrom f q l) (carry f q l g)

theorem val_eq (p : ℝ) (l : Levels) : val p l = valFrom lcosh p l := by
  induction l generalizing p with
  | nil => rfl
  | cons e l ih => rw [val, valFrom, ih]

theorem mean_eq (p : ℝ) (l : Levels) : mean p l = carry lcosh p l Real.tanh := by
  induction l generalizing p with
  | nil => rfl
  | cons e l ih => rw [mean, carry, ih, val_eq]

/-- Even continuous nonnegative functions which are nonincreasing on the half line. -/
structure Bump (φ : ℝ → ℝ) : Prop where
  cont : Continuous φ
  even : ∀ x, φ (-x) = φ x
  anti : AntitoneOn φ (Ici 0)
  nonneg : ∀ x, 0 ≤ φ x

/-! ### Paths of one and two spins -/

/-- The scalar path as a path of matrices of size one. -/
def onePath (a : ℝ → ℝ) : Path 1 := unitTime.indicator fun s => a s • (1 : Mat 1)

/-- The step path of one spin with the levels `q / 2`. -/
def oneGrid (l : Levels) : Grid 1 := l.map fun e => (e.1, (e.2 / 2) • (1 : Mat 1))

/-- The matrix with diagonal `b` and off-diagonal `e`. -/
def sym2 (b e : ℝ) : Mat 2 := !![b, e; e, b]

/-- The sign with value `1` at zero. -/
def sg (v : ℝ) : ℝ := if 0 ≤ v then 1 else -1

/-- The diagonal `min (a (2s)) (max v (a s))` below time `1/2`, then `max t (a s)`. -/
def diagAt (a : ℝ → ℝ) (v t s : ℝ) : ℝ :=
  if s < 1 / 2 then min (a (2 * s)) (max v (a s)) else max t (a s)

/-- The off-diagonal `min v (a (2s))` below time `1/2`, then `t`. -/
def offAt (a : ℝ → ℝ) (v t s : ℝ) : ℝ := if s < 1 / 2 then min v (a (2 * s)) else t

/-- For `t = |v|` this is the path `p_v` of (5.2). With `t = t(|v|)` it is `y_v / (2c)`. -/
def pairPath (a : ℝ → ℝ) (v t : ℝ) : Path 2 :=
  unitTime.indicator fun s => sym2 (diagAt a |v| t s) (sg v * offAt a |v| t s)

/-- The path with value `g M(v)` from time `1/2` on, and `0` before. -/
def tailOf (g v : ℝ) : Path 2 := (Ico (1 / 2) 1).indicator fun _ => sym2 g (sg v * g)

/-- The step path of two spins which split at the level `V`, after the split. -/
def sepGrid (σ V : ℝ) : Levels → Grid 2
  | [] => []
  | (m, q) :: l => (m, sym2 (q / 2) (σ * (V / 2))) :: sepGrid σ V l

/-- The step path of two spins with sign `σ` which share the increments up to the level `V`.
Shared increments have half the exponent. -/
def pairGrid (σ V : ℝ) : Levels → Grid 2
  | [] => [(1 / 2, sym2 (V / 2) (σ * (V / 2)))]
  | (m, q) :: l =>
      if V ≤ q then (m / 2, sym2 (V / 2) (σ * (V / 2))) ::
        (m, sym2 (q / 2) (σ * (V / 2))) :: sepGrid σ V l
      else (m / 2, sym2 (q / 2) (σ * (q / 2))) :: pairGrid σ V l

/-- `log (2 cosh x₁) + log (2 cosh x₂)`. -/
def twoL (x : Vec 2) : ℝ := lcosh (x 0) + lcosh (x 1)

/-- `(tanh x₁, tanh x₂)`. -/
def twoT (x : Vec 2) : Vec 2 := WithLp.toLp 2 ![Real.tanh (x 0), Real.tanh (x 1)]

/-- The direction `(1, σ)` of the shared increments. -/
def dir (σ : ℝ) : Vec 2 := WithLp.toLp 2 ![1, σ]

/-! ### The laws -/

/-- The uniform law of one spin. -/
def coin : FiniteLaw 1 where
  supp := Finset.univ.image fun b : Bool => WithLp.toLp 2 fun _ => signVal b
  weight := fun _ => 1 / 2
  pos := fun _ _ => by norm_num
  total := by
    rw [Finset.sum_image]
    · simp
    · intro b _ d _ h
      have := congrFun (congrArg WithLp.ofLp h) 0
      revert this
      cases b <;> cases d <;> simp [signVal] <;> norm_num

/-- The point of the plane with two given signs. -/
def corner (b : Bool × Bool) : Vec 2 := WithLp.toLp 2 ![signVal b.1, signVal b.2]

theorem corner_inj : Function.Injective corner := by
  rintro ⟨b, d⟩ ⟨b', d'⟩ h
  have h0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 := congrFun (congrArg WithLp.ofLp h) 1
  revert h0 h1
  cases b <;> cases d <;> cases b' <;> cases d' <;> simp [corner, signVal] <;> norm_num

/-- The restriction of a number to `[-1,1]`. -/
def clip (v : ℝ) : ℝ := max (-1) (min v 1)

theorem clip_eq {v : ℝ} (h : |v| ≤ 1) : clip v = v := by
  rw [abs_le] at h
  rw [clip, min_eq_left h.2, max_eq_right h.1]

theorem clip_mem (v : ℝ) : -1 ≤ clip v ∧ clip v ≤ 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

/-- The weight `(1 + v s₁ s₂) / 4`. -/
def pairWeight (v : ℝ) (s : Vec 2) : ℝ := (1 + clip v * (s 0 * s 1)) / 4

theorem pairWeight_nonneg (v : ℝ) (b : Bool × Bool) : 0 ≤ pairWeight v (corner b) := by
  have := clip_mem v
  rcases b with ⟨b, d⟩
  cases b <;> cases d <;> simp [pairWeight, corner, signVal] <;> linarith

theorem pairWeight_sum (v : ℝ) : ∑ b, pairWeight v (corner b) = 1 := by
  simp [Fintype.sum_prod_type, pairWeight, corner, signVal]
  ring

open Classical in
/-- The law `ν_v`: symmetric under a flip of both spins, with product mean `v`. -/
def pairLaw (v : ℝ) : FiniteLaw 2 where
  supp := (Finset.univ.image corner).filter fun s => 0 < pairWeight v s
  weight := pairWeight v
  pos := fun _ hs => (Finset.mem_filter.mp hs).2
  total := by
    rw [Finset.sum_filter_of_ne, Finset.sum_image corner_inj.injOn, pairWeight_sum]
    intro s hs h
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hs
    exact lt_of_le_of_ne (pairWeight_nonneg v b) (Ne.symm h)

/-! ### The functional of Theorem 2.1 -/

/-- What is used of the functional `ψ` and the slope `p` of Theorem 2.1. -/
structure Convex {k : ℕ} (ν : FiniteLaw k) (ψ : Path k → ℝ) (p : Path k → Path k) : Prop where
  exists_min : ∀ l : Grid k, l.Valid → ∃ h, ∀ h', ν.objective l h ≤ ν.objective l h'
  step : ∀ l : Grid k, l.Valid → ψ l.path = ν.stepValue l
  lip : ∀ q q', Q1 q → Q1 q' → |ψ q' - ψ q| ≤ ν.radius ^ 2 * normOne (q' - q)
  slope : ∀ q, Q2 q → OrderedPath (p q) ∧ ∀ s ∈ unitTime, (ν.second - p q s).PosSemidef
  slope_lip : ∀ q q', Q2 q → Q2 q' →
    normTwo (p q' - p q) ≤ 2 * ν.radius ^ 4 * normTwo (q' - q)
  support : ∀ q q', Q2 q → Q2 q' → ψ q + pair (p q) (q' - q) ≤ ψ q'
  lower : ∀ q q', Q2 q → Q2 q' → ∀ b, TraceBound q b → TraceBound q' b →
    ∀ W : Mat k, W.PosSemidef → W * W = ν.cov →
      ψ q + pair (p q) (q' - q) + modulus ν.radius b * compressSq W (q' - q) ≤ ψ q'
  slope_step : ∀ l : Grid k, l.Valid → ∀ h, (∀ h', ν.objective l h ≤ ν.objective l h') →
    ∀ s ∈ unitTime, p l.path s = ν.spinMoment l h s

theorem exists_convex {k : ℕ} (ν : FiniteLaw k) : ∃ ψ p, Convex ν ψ p := by
  obtain ⟨ψ, p, h1, h2, -, h4, h5, h6, h7, h8⟩ := path_convexity ν
  refine ⟨ψ, p, fun l hl => (h1 l hl).1, fun l hl => (h1 l hl).2, h2, h4, h5, ?_, ?_, h8⟩
  · intro q q' hq hq'
    have := (h6 q q' hq hq').1
    rw [remainder] at this
    linarith
  · intro q q' hq hq' b hb hb' W hW hWW
    have := h7 q q' hq hq' b hb hb' W hW hWW
    rw [remainder] at this
    linarith

/-- The value of a step path is a lower bound of the functional at every field. -/
theorem Convex.stepValue_ge {k : ℕ} {ν : FiniteLaw k} {ψ : Path k → ℝ} {p : Path k → Path k}
    (hc : Convex ν ψ p) {l : Grid k} (hl : l.Valid) (h : Vec k → ℝ) :
    dotM (Grid.last 0 l) ν.second - ν.objective l h ≤ ν.stepValue l := by
  obtain ⟨h₀, h0⟩ := hc.exists_min l hl
  have : (⨅ h, ν.objective l h) ≤ ν.objective l h :=
    ciInf_le ⟨ν.objective l h₀, by rintro _ ⟨h', rfl⟩; exact h0 h'⟩ h
  rw [FiniteLaw.stepValue]
  linarith

/-- At a minimizing field the infimum is attained. -/
theorem stepValue_eq {k : ℕ} (ν : FiniteLaw k) {l : Grid k} {h : Vec k → ℝ}
    (hh : ∀ h', ν.objective l h ≤ ν.objective l h') :
    ν.stepValue l = dotM (Grid.last 0 l) ν.second - ν.objective l h := by
  have : (⨅ h, ν.objective l h) = ν.objective l h :=
    le_antisymm (ciInf_le ⟨ν.objective l h, by rintro _ ⟨h', rfl⟩; exact hh h'⟩ h)
      (le_ciInf hh)
  rw [FiniteLaw.stepValue, this]

/-! ### The Parisi measure as a path -/

/-- The quantile function of a probability on `[0,1]`, right-continuous on `[0,1)`: the
length of the set of times with distribution function at most `s`. -/
def quant (ν : ProbabilityMeasure Level) (s : ℝ) : ℝ :=
  volume.real {t : ℝ | t ∈ Ico (0 : ℝ) 1 ∧ cdf ν t ≤ s}

/-- Quantile functions: monotone and right-continuous on `[0,1)`, with values in `[0,1]`. -/
structure IsQuant (a : ℝ → ℝ) : Prop where
  mono : MonotoneOn a unitTime
  right : ∀ s ∈ unitTime, ContinuousWithinAt a (Ici s) s
  mem : ∀ s ∈ unitTime, a s ∈ Icc (0 : ℝ) 1

/-- Step functions `b n` with positive exponents at most `u` and last level `2 κ Q`, whose
levels tend to `2 κ a`. -/
structure Approx (κ Q u : ℝ) (a : ℝ → ℝ) (b : ℕ → Levels) : Prop where
  ok : ∀ n, Ok 0 0 (b n)
  last : ∀ n, top 0 (b n) = 2 * κ * Q
  le_u : ∀ n, ∀ e ∈ b n, e.1 ≤ u
  mem : ∀ n, ∀ s ∈ unitTime, levelAt 0 (b n) s ∈ Icc 0 (2 * κ * Q)
  lim : ∀ᵐ s ∂volume.restrict unitTime,
    Tendsto (fun n => levelAt 0 (b n) s) atTop (𝓝 (2 * κ * a s))

/-- `∫ a²` over the unit interval. -/
def sqInt (a : ℝ → ℝ) : ℝ := ∫ s in unitTime, a s ^ 2

/-- What is used of the Parisi measure: its quantile function `a`, with maximum `Q` taken from
time `u` on and without gaps below `Q`, is the slope of the one-spin functional at `κ a`, and
it minimizes the Parisi functional in the form `κ/2 ∫ g² - ψ(κ g)`. -/
structure ParisiPath (κ Q u : ℝ) (a : ℝ → ℝ) (ψ : Path 1 → ℝ) (p : Path 1 → Path 1) : Prop where
  convex : Convex coin ψ p
  κ_pos : 0 < κ
  Q_pos : 0 < Q
  Q_lt : Q < 1
  u_pos : 0 < u
  u_lt : u < 1
  quant : IsQuant a
  le : ∀ s ∈ unitTime, a s ≤ Q
  eq : ∀ s ∈ Ico u 1, a s = Q
  dense : ∀ x y, 0 ≤ x → x < y → y ≤ Q → ∃ s₁ s₂, 0 ≤ s₁ ∧ s₁ < s₂ ∧ s₂ ≤ 1 ∧
    ∀ s ∈ Ioo s₁ s₂, x < a s ∧ a s < y
  fixed : p (onePath fun s => κ * a s) = onePath a
  min : ∀ g, IsQuant g → κ / 2 * sqInt a - ψ (onePath fun s => κ * a s) ≤
    κ / 2 * sqInt g - ψ (onePath fun s => κ * g s)

/-- The intercept `ℓ_v` of (5.3), for the pressure `P`. -/
def intercept (c P : ℝ) (a : ℝ → ℝ) (v : ℝ) : ℝ :=
  -2 * P + c * (2 + 2 * v ^ 2) - c * pair (pairPath a v |v|) (pairPath a v |v|)

end SpinGlass.Gap
