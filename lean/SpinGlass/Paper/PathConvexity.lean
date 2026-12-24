-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Defs.OneSite
public import SpinGlass.Proofs.GridFacts
public import SpinGlass.Proofs.ExtMain
public import SpinGlass.Proofs.CovSpan

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass

/-- Theorem 2.1, for a probability `ν` on a finite subset of `ℝ^k`, where `R` is the largest norm of
its points. The functional `ψ_ν`, given on step paths by the one-site recursion, has a unique
continuous extension to integrable paths. It is Lipschitz with constant `R²`. On square-integrable
paths there is a slope `p_ν(q)` in the cone, below `D_ν`, with the stated Lipschitz bound, the upper
bound for the quadratic remainder and, for two paths with trace at most `b`, the lower bound, and on
a step path it is the second moment of the conditional spin mean at a minimizing field. -/
theorem path_convexity {k : ℕ} (ν : FiniteLaw k) :
    ∃ (ψ : Path k → ℝ) (p : Path k → Path k),
      -- the value on step paths, with a true and attained infimum
      (∀ l : Grid k, l.Valid →
        (∃ h, ∀ h', ν.objective l h ≤ ν.objective l h') ∧ ψ l.path = ν.stepValue l) ∧
      -- the extension and its uniqueness
      (∀ q q', Q1 q → Q1 q' → |ψ q' - ψ q| ≤ ν.radius ^ 2 * normOne (q' - q)) ∧
      (∀ f : Path k → ℝ, (∀ l : Grid k, l.Valid → f l.path = ν.stepValue l) →
        FiniteLaw.L1Continuous f → ∀ q, Q1 q → f q = ψ q) ∧
      -- the slope
      (∀ q, Q2 q → OrderedPath (p q) ∧ ∀ s ∈ unitTime, (ν.second - p q s).PosSemidef) ∧
      (∀ q q', Q2 q → Q2 q' →
        normTwo (p q' - p q) ≤ 2 * ν.radius ^ 4 * normTwo (q' - q)) ∧
      -- both sides of the supporting inequality
      (∀ q q', Q2 q → Q2 q' → 0 ≤ remainder ψ (p q) q q' ∧
        remainder ψ (p q) q q' ≤ ν.radius ^ 4 * normTwo (q' - q) ^ 2) ∧
      -- the lower modulus, with `W` the positive root of the covariance
      (∀ q q', Q2 q → Q2 q' → ∀ b, TraceBound q b → TraceBound q' b →
        ∀ W : Mat k, W.PosSemidef → W * W = ν.cov →
          modulus ν.radius b * compressSq W (q' - q) ≤ remainder ψ (p q) q q') ∧
      -- the slope on each interval of a step path
      (∀ l : Grid k, l.Valid → ∀ h, (∀ h', ν.objective l h ≤ ν.objective l h') →
        ∀ s ∈ unitTime, p l.path s = ν.spinMoment l h s) := by
  obtain ⟨P, h1, hmom, h2, h3, h4⟩ := grid_facts ν
  obtain ⟨ψ, p, hstep, hlip, huniq, hp, hplip, hrem, hlow⟩ :=
    extension (V := ν.stepValue) (P := P) (second_trace_le ν) h1 h2 h3 h4
  exact ⟨ψ, p, fun l hl => ⟨grid_exists_min ν hl, (hstep l hl).1⟩, hlip, huniq, hp, hplip, hrem,
    hlow, fun l hl h hh s hs => by rw [(hstep l hl).2]; exact hmom l hl h hh s hs⟩

/-- Theorem 2.1, last part. The range of the covariance is the span of the spin
differences, and the covariance is positive definite there. -/
theorem covariance_span {k : ℕ} (ν : FiniteLaw k) :
    LinearMap.range (Matrix.toEuclideanLin ν.cov) =
      Submodule.span ℝ {v | ∃ s ∈ ν.supp, ∃ t ∈ ν.supp, v = s - t} ∧
    ∀ v ∈ Submodule.span ℝ {v | ∃ s ∈ ν.supp, ∃ t ∈ ν.supp, v = s - t},
      v ≠ 0 → 0 < inner ℝ v (Matrix.toEuclideanLin ν.cov v) :=
  covariance_span_aux ν

end SpinGlass
