-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.HopfMaxBox
public import SpinGlass.Proofs.HopfEnergyMono

/-! The fixed-point equation at a maximizer. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass
variable {k : ℕ}

variable {ξ : Mat k → ℝ} {ν : Measure (Vec k)} {t V : ℝ} {q p : Path k}

private lemma maxBox_small_step_nonneg {a b : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → 0 ≤ a + ε * b) : 0 ≤ a := by
  by_contra hn
  have ha : a < 0 := lt_of_not_ge hn
  let ε : ℝ := min 1 (-a / (2 * (|b| + 1)))
  have hden : 0 < 2 * (|b| + 1) := by positivity
  have hε : 0 < ε := by
    dsimp only [ε]
    exact lt_min zero_lt_one (div_pos (neg_pos.mpr ha) hden)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεb : ε * (2 * (|b| + 1)) ≤ -a := by
    apply (le_div_iff₀ hden).mp
    exact min_le_right _ _
  have habs : ε * b ≤ ε * |b| :=
    mul_le_mul_of_nonneg_left (le_abs_self b) hε.le
  have h' := h ε hε hε1
  nlinarith

private lemma maxBox_segment_bound {p r : Path k} {Bp Br ε : ℝ}
    (hp : ∀ s ∈ unitTime, frob (p s) ≤ Bp)
    (hr : ∀ s ∈ unitTime, frob (r s) ≤ Br)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∀ s ∈ unitTime, frob ((p + ε • (r - p)) s) ≤ 2 * |Bp| + |Br| := by
  intro s hs
  change frob (p s + ε • (r s - p s)) ≤ 2 * |Bp| + |Br|
  have hεf : ε * frob (r s - p s) ≤ frob (r s - p s) := by
    calc
      ε * frob (r s - p s) ≤ 1 * frob (r s - p s) :=
        mul_le_mul_of_nonneg_right hε1 (frob_nonneg _)
      _ = frob (r s - p s) := one_mul _
  calc
    frob (p s + ε • (r s - p s)) ≤
        frob (p s) + frob (ε • (r s - p s)) := frob_add_le _ _
    _ = frob (p s) + ε * frob (r s - p s) := by
      rw [frob_smul, abs_of_nonneg hε0]
    _ ≤ frob (p s) + frob (r s - p s) := add_le_add le_rfl hεf
    _ ≤ 2 * |Bp| + |Br| := by
      have hp' := (hp s hs).trans (le_abs_self Bp)
      have hr' := (hr s hs).trans (le_abs_self Br)
      have hf := frob_sub_le (r s) (p s)
      linarith

/-- A maximizer `p` supports `φ_ν` at `y = q + t ∇ξ(p)`. -/
theorem max_supports (hξ : XiGood ξ) (hφ : PhiGood ν) (ht : 0 ≤ t) (hq : Q2 q) (hp : Qinf p)
    (hV : InnerGE ξ ν t q V p) (hmax : ∀ g W, Qinf g → InnerGE ξ ν t q W g → W ≤ V) :
    ∀ z, Q2 z → 0 ≤ remainder (phi ν) p (q + t • gradPath ξ p) z := by
  let y : Path k := q + t • gradPath ξ p
  have hG : Qinf (gradPath ξ p) := gradPath_qinf hξ hp
  have hy : Q2 y := hq.add (hG.q2.smul ht)
  obtain ⟨r, hrO, hrBox, hs⟩ := hφ.slope y hy
  have hr : Qinf r := box_qinf hrO hrBox
  let δ : Path k := r - p
  have hδ : L2P δ := hr.l2.sub hp.l2
  let c : ℝ := pair q p + t * pathEnergy ξ p - V
  let c' : ℝ := pair y r - phi ν y
  have hpBound : ∀ z, Q2 z → pair z p - phi ν z ≤ c := by
    intro z hz
    have hv := hV z hz
    change V ≤ phi ν z + pair (q - z) p + t * pathEnergy ξ p at hv
    rw [pair_sub_left hq.l2 hz.l2 hp.l2] at hv
    dsimp only [c]
    linarith only [hv]
  have hrBound : ∀ z, Q2 z → pair z r - phi ν z ≤ c' := by
    intro z hz
    have hh := (hs z hz).1
    change 0 ≤ phi ν z - phi ν y - pair r (z - y) at hh
    rw [pair_sub_right hr.l2 hz.l2 hy.l2, pair_comm r z, pair_comm r y] at hh
    dsimp only [c']
    linarith only [hh]
  obtain ⟨Bp, hBp⟩ := hp.2
  obtain ⟨Br, hBr⟩ := hr.2
  let B : ℝ := 2 * |Bp| + |Br|
  have hpB : ∀ s ∈ unitTime, frob (p s) ≤ B := by
    intro s hs
    have hh := (hBp s hs).trans (le_abs_self Bp)
    have h₁ := abs_nonneg Bp
    have h₂ := abs_nonneg Br
    dsimp only [B]
    linarith
  obtain ⟨M, hM, hTaylor⟩ := pathEnergy_expand hξ B
  have hyδ : pair y δ = pair q δ + t * pair (gradPath ξ p) δ := by
    change pair (q + t • gradPath ξ p) δ = _
    rw [pair_add_left hq.l2 (L2P.smul t hG.l2) hδ, pair_smul_left]
  have hlimit : 0 ≤ c' - c - pair y δ := by
    apply maxBox_small_step_nonneg (b := t * M * normTwo δ ^ 2)
    intro ε hε0 hε1
    let pe : Path k := p + ε • δ
    have hpe : Qinf pe := hp.segment hr hε0.le hε1
    have hpeB : ∀ s ∈ unitTime, frob (pe s) ≤ B :=
      maxBox_segment_bound hBp hBr hε0.le hε1
    have hde : pe - p = ε • δ := by
      dsimp only [pe]
      abel
    have hstep : InnerGE ξ ν t q
        (pair q pe + t * pathEnergy ξ pe - ((1 - ε) * c + ε * c')) pe := by
      intro z hz
      have hcomb : pair z pe - phi ν z ≤ (1 - ε) * c + ε * c' := by
        have h₁ := mul_le_mul_of_nonneg_left (hpBound z hz) (sub_nonneg.mpr hε1)
        have h₂ := mul_le_mul_of_nonneg_left (hrBound z hz) hε0.le
        have hpair : pair z pe = pair z p + ε * (pair z r - pair z p) := by
          change pair z (p + ε • (r - p)) = _
          rw [pair_add_right hz.l2 hp.l2 (L2P.smul ε hδ), pair_smul_right,
            pair_sub_right hz.l2 hr.l2 hp.l2]
        rw [hpair]
        nlinarith only [h₁, h₂]
      dsimp only [trialValue]
      rw [pair_sub_left hq.l2 hz.l2 hpe.l2]
      linarith only [hcomb]
    have hm := hmax pe _ hpe hstep
    have he := hTaylor p pe hp hpe hpB hpeB
    have hnorm : normTwo (pe - p) ^ 2 = ε ^ 2 * normTwo δ ^ 2 := by
      rw [hde, normTwo_sq, pair_smul_left, pair_smul_right, normTwo_sq]
      ring
    rw [hnorm, hde, pair_smul_right] at he
    have het := mul_le_mul_of_nonneg_left he ht
    have hqp : pair q pe = pair q p + ε * pair q δ := by
      change pair q (p + ε • δ) = _
      rw [pair_add_right hq.l2 hp.l2 (L2P.smul ε hδ), pair_smul_right]
    rw [hqp] at hm
    have hc : pair q p + t * pathEnergy ξ p - c = V := by
      dsimp only [c]
      ring
    have hquad :
        0 ≤ ε * (c' - c - pair y δ + ε * (t * M * normTwo δ ^ 2)) := by
      rw [hyδ]
      nlinarith only [hm, het, hc]
    exact nonneg_of_mul_nonneg_left (by simpa only [mul_comm] using hquad) hε0
  have hcy : c ≤ pair y p - phi ν y := by
    have hh := hlimit
    change 0 ≤ c' - c - pair y (r - p) at hh
    rw [pair_sub_right hy.l2 hr.l2 hp.l2] at hh
    dsimp only [c'] at hh
    linarith only [hh]
  intro z hz
  have hb := (hpBound z hz).trans hcy
  change 0 ≤ phi ν z - phi ν y - pair p (z - y)
  rw [pair_sub_right hp.l2 hz.l2 hy.l2, pair_comm p z, pair_comm p y]
  linarith only [hb]

/-- A support and the slope at one point differ by an element of the dual cone that is
orthogonal to the point. -/
theorem support_dual {y g : Path k} (hy : Q2 y) (hp : L2P p) (hg : L2P g)
    (h : ∀ z, Q2 z → 0 ≤ remainder (phi ν) p y z) (hs : IsSlope ν y g) :
    PathDual (g - p) ∧ pair (g - p) y = 0 := by
  have hd : L2P (g - p) := hg.sub hp
  have hdir : ∀ z, Q2 z → 0 ≤ pair (g - p) (z - y) := by
    intro z hz
    have hzy : L2P (z - y) := hz.l2.sub hy.l2
    apply maxBox_small_step_nonneg (b := pair (z - y) (z - y))
    intro θ hθ hθ1
    let x : Path k := y + θ • (z - y)
    have hx : Q2 x := hy.segment hz hθ.le hθ1
    have hdiff : x - y = θ • (z - y) := by
      dsimp only [x]
      abel
    have hlo := h x hx
    have hup := (hs x hx).2
    change 0 ≤ phi ν x - phi ν y - pair p (x - y) at hlo
    change phi ν x - phi ν y - pair g (x - y) ≤ normTwo (x - y) ^ 2 at hup
    simp only [hdiff, normTwo_sq, pair_smul_left, pair_smul_right] at hlo hup
    rw [pair_sub_left hg hp hzy]
    have hmul :
        0 ≤ θ * (pair g (z - y) - pair p (z - y) +
          θ * pair (z - y) (z - y)) := by
      nlinarith only [hlo, hup]
    exact nonneg_of_mul_nonneg_left (by simpa only [mul_comm] using hmul) hθ
  have hzero : pair (g - p) (0 : Path k) = 0 := by
    rw [pair_comm, pair_zero_left]
  have hz0 := hdir 0 Q2.zero
  rw [pair_sub_right hd L2P.zero hy.l2, hzero] at hz0
  have hz2 := hdir ((2 : ℝ) • y) (hy.smul (by norm_num))
  rw [pair_sub_right hd (L2P.smul 2 hy.l2) hy.l2, pair_smul_right] at hz2
  have horth : pair (g - p) y = 0 := by
    linarith only [hz0, hz2]
  refine ⟨?_, horth⟩
  intro z hz
  have hh := hdir z hz
  rw [pair_sub_right hd hz.l2 hy.l2, horth, sub_zero] at hh
  exact hh

theorem max_fixed (hξ : XiGood ξ) (hφ : PhiGood ν) (ht : 0 ≤ t) (hq : Q2 q) (hp : Qinf p)
    (hV : InnerGE ξ ν t q V p) (hmax : ∀ g W, Qinf g → InnerGE ξ ν t q W g → W ≤ V)
    (hA : ∀ g, Qinf g → InnerGE ξ ν t q V g → pair g (rampPath k) ≤ pair p (rampPath k))
    {g : Path k} (hg : Qinf g) (hs : IsSlope ν (q + t • gradPath ξ p) g) : g = p := by
  let y : Path k := q + t • gradPath ξ p
  have hG : Qinf (gradPath ξ p) := gradPath_qinf hξ hp
  have hy : Q2 y := hq.add (hG.q2.smul ht)
  have hsupport : ∀ z, Q2 z → 0 ≤ remainder (phi ν) p y z :=
    max_supports hξ hφ ht hq hp hV hmax
  obtain ⟨hd, horth⟩ := support_dual hy hp.l2 hg.l2 hsupport hs
  have htrial : trialValue ξ ν t q y p ≤ trialValue ξ ν t q y g := by
    have hpair : pair (q - y) g - pair (q - y) p = pair (g - p) q := by
      calc
        pair (q - y) g - pair (q - y) p = pair (q - y) (g - p) :=
          (pair_sub_right (hq.l2.sub hy.l2) hg.l2 hp.l2).symm
        _ = pair (g - p) (q - y) := pair_comm _ _
        _ = pair (g - p) q - pair (g - p) y :=
          pair_sub_right (hg.l2.sub hp.l2) hq.l2 hy.l2
        _ = pair (g - p) q := by rw [horth, sub_zero]
    have hpdq := hd q hq
    have hE := mul_le_mul_of_nonneg_left (pathEnergy_mono hξ hp hg hd) ht
    dsimp only [trialValue]
    linarith only [hpair, hpdq, hE]
  have hbase : InnerGE ξ ν t q (trialValue ξ ν t q y g) g :=
    innerGE_slope hq hy hg hs
  have hIg : InnerGE ξ ν t q V g := by
    intro z hz
    exact ((hV y hy).trans htrial).trans (hbase z hz)
  have hramp : Qinf (rampPath k) := ramp_qinf
  have hRamp : pair (g - p) (rampPath k) = 0 := by
    have hplus := hd (rampPath k) hramp.q2
    have hminus := hA g hg hIg
    rw [pair_sub_left hg.l2 hp.l2 hramp.l2] at hplus ⊢
    linarith only [hplus, hminus]
  have hdSym : SymL2 (g - p) := by
    refine ⟨?_, hg.l2.sub hp.l2⟩
    filter_upwards [] with s
    change Matrix.transpose (g s - p s) = g s - p s
    rw [Matrix.transpose_sub]
    exact congrArg₂ (fun A B : Mat k => A - B)
      (hg.ordered.symm s) (hp.ordered.symm s)
  have hae := ramp_strict hdSym hd hRamp
  apply ordered_ext hg.ordered hp.ordered
  filter_upwards [hae] with s hs0
  change g s - p s = 0 at hs0
  exact sub_eq_zero.mp hs0

end SpinGlass
