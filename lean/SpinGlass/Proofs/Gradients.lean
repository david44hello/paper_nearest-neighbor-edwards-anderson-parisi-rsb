-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Defs.Vector
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import SpinGlass.Proofs.Flow
public import Mathlib.Topology.Order.IsLUB
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set

namespace SpinGlass.Vector.Proofs
variable {k : ℕ}

variable {F : Flow k} {ν : Law k} {p r y : Path k}

/-- The supporting plane and its error bound are closed under the
specified finite-law approximation. Constants cancel from differences. -/
theorem gradient_data (s : Selection F ν) (hy : Q2 y) :
    Box (secondLaw ν) (F.g ν y) ∧ IsSlope (F.φ ν) y (F.g ν y) := by
  obtain ⟨hb, S, c, hs, hlim⟩ := s.slopeLimits y hy
  refine ⟨hb, ?_⟩
  intro z hz
  have ht := (((hlim z hz).1).sub (hlim y hy).1).sub (hlim z hz).2
  refine ⟨ge_of_tendsto' ht ?_, le_of_tendsto' ht ?_⟩
  · intro i
    have hl := (path_remainders (S i) (hs i).1 y z hy hz).1
    unfold remAt at hl
    linarith only [hl]
  · intro i
    have hu := (path_remainders (S i) (hs i).1 y z hy hz).2
    unfold remAt at hu
    linarith only [hu, mul_le_mul_of_nonneg_right (hs i).2 (sq_nonneg (normTwo (z-y)))]

def Supports (φ : Path k → ℝ) (y p : Path k) :=
  ∀ z, Q2 z → 0 ≤ φ z - φ y - (pair z p - pair y p)

/-- Linear tests needed to compare both ambient and bounded gradients. -/
structure TestLinear (y p : Path k) : Prop where
  along : ∀ z, Q2 z → ∀ a : ℝ,
    pair (mix a y z) p = (1-a)*pair y p + a*pair z p
  radial : ∀ a : ℝ, pair (a • y) p = a * pair y p

theorem cone_linear (C : ConeFacts k) (hy : Q2 y) (hp : QInf p) :
    TestLinear y p :=
  ⟨fun z hz => C.left y z p hy hz hp, C.scalePair y p hy hp⟩

/-- Compare a supporting plane to a quadratic expansion on feasible
segments. The derivative inequality first gives a normal at y. Testing
at 0 and 2y then removes its constant part. -/
theorem support_order {φ : Path k → ℝ} (C : ConeFacts k) (hy : Q2 y)
    (lp : TestLinear y p) (lr : TestLinear y r) (hp : Supports φ y p) (hr : IsSlope φ y r) :
    pair y p = pair y r ∧ dualLE p r := by
  have hseg : ∀ z, Q2 z → pair z p - pair y p ≤ pair z r - pair y r := by
    intro z hz
    let D := pair z p - pair y p - (pair z r - pair y r)
    have hlim : Tendsto (fun a : ℝ => a * normTwo (z-y)^2) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ))
        (s := Ioi 0))).mul_const (normTwo (z-y)^2)
    suffices D ≤ 0 from sub_nonpos.mp this
    apply ge_of_tendsto hlim
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with a ha
    have ha' := C.mix2 y z hy hz a ⟨ha.1.le, ha.2⟩
    have h1 := hp _ ha'
    have h2 := (hr _ ha').2
    rw [lp.along z hz a] at h1
    rw [lr.along z hz a, C.segment y z hy hz a ⟨ha.1.le, ha.2⟩] at h2
    apply (mul_le_mul_iff_of_pos_left ha.1).mp
    dsimp only [D]
    linarith only [h1,h2]
  have hrad : ∀ a : ℝ, 0 ≤ a →
      a * pair y p - pair y p ≤ a * pair y r - pair y r := by
    intro a ha
    rw [← lp.radial, ← lr.radial]
    exact hseg _ (C.scale y hy a ha)
  have heq : pair y p = pair y r := by
    linarith only [hrad 0 le_rfl, hrad 2 (by norm_num)]
  refine ⟨heq, fun z hz => ?_⟩
  linarith only [heq, hseg z hz]

theorem gradient_unique (C : ConeFacts k) (s : Selection F ν) (hy : Q2 y)
    (hp : SymmetricL2 p) (hs : IsSlope (F.φ ν) y p) :
    p =ᵐ[volume.restrict unitTime] F.g ν y := by
  obtain ⟨hb,hg⟩ := gradient_data s hy
  have lp : TestLinear y p :=
    ⟨fun z hz => s.ambientLeft y z p hy hz hp, s.ambientScale y p hy hp⟩
  have lg := cone_linear C hy hb.1
  have hpg := (support_order C hy lp lg (fun z hz => (hs z hz).1) hg).2
  have hgp := (support_order C hy lg lp (fun z hz => (hg z hz).1) hs).2
  exact s.separates p _ hp hb.1 (fun z hz => le_antisymm (hpg z hz) (hgp z hz))

theorem trial_le (e : Evolution F) (hν : supported F.μ ν) (s : Selection F ν) (hy : Q2 y) :
    F.trial ν y ≤ F.solution ν := by
  obtain ⟨hb, hg⟩ := gradient_data s hy
  apply (fixed_law F e ν hν).1
  refine ⟨F.g ν y, hb.1, ?_⟩
  intro z hz
  unfold Flow.trial Flow.pay
  linarith only [(hg z hz.1).1]

end SpinGlass.Vector.Proofs
