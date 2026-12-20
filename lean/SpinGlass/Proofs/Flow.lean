-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Defs.Vector
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import SpinGlass.Proofs.Grid
public import Mathlib.Tactic.Module
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set

namespace SpinGlass.Vector.Proofs
variable {k : ℕ}

theorem cov_proper {F : Flow k} (e : Evolution F) : ProperCov F.ξ := by
  intro A B ha hb
  obtain ⟨V,hV,h1⟩ := e.firstVariance A B ha hb
  refine ⟨by linarith only [hV,h1],?_⟩
  intro C hc
  obtain ⟨W,hW,h2⟩ := e.mixedVariance A B C ha hb hc
  linarith only [hW, h2]

private theorem scale_left (a : ℝ) (q p : Path k) :
    pair (a • q) p = a * pair q p := by
  unfold pair
  rw [← integral_const_mul]
  congr 1
  funext s
  simp only [dotM, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Combine the two supports based at the interpolated point. No derivative
of the infinite-law functional is required to pass this inequality to the limit. -/
private theorem site_convex (C : ConeFacts k) (S : Site k) (h : SiteAnalysis S) :
    ConvexInitial S.ψ := by
  intro q z hq hz a ha
  have hm := C.mix2 q z hq hz a ha
  have hl := (path_remainders S h _ q hm hq).1
  have hr := (path_remainders S h _ z hm hz).1
  unfold remAt at hl hr
  have hx : q - mix a q z = a • (q-z) := by unfold mix; module
  have hy : z - mix a q z = (a-1) • (q-z) := by unfold mix; module
  rw [hx, scale_left] at hl
  rw [hy, scale_left] at hr
  linarith only [mul_nonneg (sub_nonneg.mpr ha.2) hl, mul_nonneg ha.1 hr]

theorem initial_convex {F : Flow k} (e : Evolution F) {ν : Law k} (hν : supported F.μ ν) :
    ConvexInitial (F.φ ν) := by
  obtain ⟨S,c,hs,hl⟩ := e.finiteApprox ν hν
  intro q z hq hz a ha
  refine le_of_tendsto_of_tendsto' (hl _ (e.cone.mix2 q z hq hz a ha))
    (((hl q hq).const_mul (1-a)).add ((hl z hz).const_mul a)) ?_
  intro i
  linarith only [site_convex e.cone (S i) (hs i) q z hq hz a ha]

theorem fixed_law {k : ℕ} (F : Flow k) (e : Evolution F) :
    ∀ ν, supported F.μ ν → Hopf F ν (F.solution ν) := by
  intro ν hν
  exact e.chenXia ν hν (cov_proper e) (initial_convex e hν)

theorem outer_minimum {k : ℕ} (F : Flow k) (e : Evolution F) :
    Outer F := by
  exact ⟨F.solution, fixed_law F e, e.chenHoIssa⟩

end SpinGlass.Vector.Proofs
