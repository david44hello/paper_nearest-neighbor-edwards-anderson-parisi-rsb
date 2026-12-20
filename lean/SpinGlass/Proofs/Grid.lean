-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Defs.Vector
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set

namespace SpinGlass.Vector.Proofs
variable {k : ℕ}

/-- The discriminant controls the squared score. The precision term is
retained in the second estimate, including when the score is zero. -/
private theorem score_bound {T d e r p K : ℝ} (hT : 0 ≤ T) (hd : 0 ≤ d) (hK : 0 ≤ K)
    (hp : p + e + r ≤ d) (hr : |r| ≤ e) (he : 2*e ≤ K*p)
    (hquad : ∀ x : ℝ, 0 ≤ e + r - 4*x*d + 2*x^2*T) :
    T ≤ (1+K) * (T - 2*d) := by
  have hq : discrim (2*T) (-4*d) (e+r) ≤ 0 := by
    apply discrim_le_zero
    intro x
    linarith only [hquad x]
  unfold discrim at hq
  have h1 : 2*d^2 ≤ T*(e+r) := by linarith only [hq]
  have h2 : (1+K)*(e+r) ≤ K*d := by
    linarith only [mul_le_mul_of_nonneg_left hp hK, (abs_le.mp hr).2, he]
  rcases hd.eq_or_lt with hzero | hpos
  · rw [← hzero]
    linarith only [mul_nonneg hK hT]
  have h3 : 2*(1+K)*d ≤ K*T := by
    apply (mul_le_mul_iff_of_pos_right hpos).mp
    linarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1+K by linarith),
      mul_le_mul_of_nonneg_left h2 hT]
  linarith only [h3]

variable {S : Site k} {b : ℝ} {q z v : Path k}

private theorem second_bounds {J : SecondData k} (hb : 0 ≤ b) (hv : Variation S b J v) :
    0 ≤ J.H v v ∧ J.H v v ≤ 2*S.R^4*normTwo v ^2 ∧
    ∀ W : Mat k, W.PosSemidef → W * W = S.cov →
      modulus S.R b * compressSq W v ≤ J.H v v / 2 := by
  obtain ⟨hT, hd, hu, hl, p, e, r, _, hp, hr, he, hquad⟩ := hv
  have hK : 0 ≤ 4*S.R^2*b := by positivity
  have hden : 0 < 1+4*S.R^2*b := by positivity
  have hh := score_bound hT hd hK hp hr (by linarith only [he]) hquad
  rw [J.identity]
  refine ⟨?_, by linarith only [hd, hu], ?_⟩
  · apply (mul_le_mul_iff_of_pos_left hden).mp
    linarith only [hh, hT]
  · intro W hw heq
    unfold modulus
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    linarith only [hh, hl W hw heq]

/-- Rolle's theorem on the tangent-line prediction at the right endpoint,
with the squared remaining distance as correction. -/
private theorem second_point {f g h : ℝ → ℝ}
    (hf : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (g t) (Icc 0 1) t)
    (hg : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt g (h t) (Icc 0 1) t) :
    ∃ c ∈ Ioo (0:ℝ) 1, f 1 - f 0 - g 0 = h c / 2 := by
  let R := f 1 - f 0 - g 0
  let F := fun t : ℝ => f t + (1-t)*g t + R*(1-t)^2
  have hF : ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt F ((1-t)*(h t - 2*R)) (Icc 0 1) t := by
    intro t ht
    have dx : HasDerivWithinAt (fun a : ℝ => 1-a) (-1) (Icc 0 1) t :=
      (hasDerivAt_id' t).hasDerivWithinAt.const_sub 1
    have hm := ((hf t ht).add (dx.mul (hg t ht))).add ((dx.pow 2).const_mul R)
    convert hm using 1
    norm_num
    ring
  obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_zero zero_lt_one
    (show ContinuousOn F (Icc (0:ℝ) 1) from fun t ht => (hF t ht).continuousWithinAt)
    (show F 0 = F 1 by simp [F, R])
    (fun t ht => (hF t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  refine ⟨c,hc,?_⟩
  have hz := (mul_eq_zero.mp heq).resolve_left (sub_pos.mpr hc.2).ne'
  dsimp [R] at hz
  linarith only [hz]

private theorem grid_point {J : ℝ → SecondData k} (G : GridSegment S q z b J) :
    ∃ c ∈ Ioo (0:ℝ) 1, remAt S.ψ S.p q z = (J c).H (z-q) (z-q) / 2 := by
  have hg : ∀ a ∈ Icc (0:ℝ) 1, HasDerivWithinAt
      (fun t => pair (z-q) (S.p (mix t q z))) ((J a).H (z-q) (z-q)) (Icc 0 1) a := by
    intro a ha
    simpa only [one_smul, zero_smul, add_zero] using G.slopeDeriv a ha 1 0
  simpa [remAt, mix] using second_point G.valueDeriv hg

private theorem grid_bounds {J : ℝ → SecondData k} (G : GridSegment S q z b J) :
    0 ≤ remAt S.ψ S.p q z ∧ remAt S.ψ S.p q z ≤ S.R^4 * normTwo (z-q)^2 ∧
    ∀ W : Mat k, W.PosSemidef → W * W = S.cov →
      modulus S.R b * compressSq W (z-q) ≤ remAt S.ψ S.p q z := by
  obtain ⟨c, hc, hrem⟩ := grid_point G
  have hv : Variation S b (J c) (z-q) := by simpa using G.variation c hc 1 0
  obtain ⟨hn, hu, hl⟩ := second_bounds G.bound.1 hv
  rw [hrem]
  exact ⟨by linarith, by linarith, hl⟩


theorem path_remainders {k : ℕ} (S : Site k) (h : SiteAnalysis S) :
    ∀ q z, Q2 q → Q2 z → 0 ≤ remAt S.ψ S.p q z ∧
      remAt S.ψ S.p q z ≤ S.R^4 * normTwo (z-q)^2 := by
  intro q z hq hz
  obtain ⟨u, v, b, hg, _, _, hn, _, hr, _, _⟩ := h.smoothApprox q z hq hz
  refine ⟨ge_of_tendsto' hr ?_, le_of_tendsto_of_tendsto' hr
    ((hn.pow 2).const_mul (S.R^4)) ?_⟩
  · intro i
    obtain ⟨J, G⟩ := hg i
    exact (grid_bounds G).1
  · intro i
    obtain ⟨J, G⟩ := hg i
    exact (grid_bounds G).2.1

theorem path_compression {k : ℕ} (S : Site k) (h : SiteAnalysis S) :
    ∀ q z, Q2 q → Q2 z → ∀ b, TraceBound q b → TraceBound z b →
    ∀ W : Mat k, W.PosSemidef → W * W = S.cov →
    0 < modulus S.R b ∧
    modulus S.R b * compressSq W (z-q) ≤ remAt S.ψ S.p q z := by
  intro q z hq hz b hqb hzb W hw heq
  obtain ⟨u, v, B, hg, _, _, _, _, hr, hc, hB⟩ := h.boundedApprox q z hq hz b hqb hzb
  have hlim := hB b rfl
  have hb : 0 ≤ b := ge_of_tendsto' hlim fun i => (hg i).choose_spec.bound.1
  have hden : 0 < 1 + 4*S.R^2*b := by positivity
  have hm : Tendsto (fun i => modulus S.R (B i)) atTop (𝓝 (modulus S.R b)) := by
    unfold modulus damping
    exact (((hlim.const_mul (-32*S.R^2)).sub
      ((hlim.const_mul 2).sqrt.const_mul (4*S.R))).rexp).div
        ((hlim.const_mul (4*S.R^2)).const_add 1) hden.ne'
  refine ⟨div_pos (Real.exp_pos _) hden, le_of_tendsto_of_tendsto' (hm.mul (hc W)) hr ?_⟩
  intro i
  obtain ⟨J, G⟩ := hg i
  exact (grid_bounds G).2.2 W hw heq

/-- The same Hessian controls the cross term by polarization. -/
private theorem mixed_bound {J : SecondData k} {d u : Path k} (hb : 0 ≤ b)
    (hv : ∀ x y : ℝ, Variation S b J (x • d + y • u))
    (hdu : J.H d u = normTwo u ^2) :
    normTwo u ≤ 2*S.R^4*normTwo d := by
  obtain ⟨hd, hd', _⟩ := second_bounds hb (show Variation S b J d by simpa using hv 1 0)
  obtain ⟨hu, hu', _⟩ := second_bounds hb (show Variation S b J u by simpa using hv 0 1)
  have hdisc : discrim (J.H d d) (2 * J.H d u) (J.H u u) ≤ 0 := by
    apply discrim_le_zero
    intro x
    have hm := (second_bounds hb (hv x 1)).1
    simp only [one_smul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, J.symm u d] at hm
    linarith only [hm]
  unfold discrim at hdisc
  rw [hdu] at hdisc
  have hn : 0 ≤ normTwo u := Real.sqrt_nonneg _
  have hdn : 0 ≤ normTwo d := Real.sqrt_nonneg _
  have hprod := mul_le_mul hd' hu' hu (le_trans hd hd')
  rcases hn.eq_or_lt with hh | hh
  · rw [← hh]
    positivity
  apply (mul_self_le_mul_self_iff hn (by positivity)).mpr
  apply (mul_le_mul_iff_of_pos_right (pow_pos hh 2)).mp
  linarith only [hdisc, hprod]

private theorem grid_slope {J : ℝ → SecondData k} (G : GridSegment S q z b J) :
    normTwo (S.p z - S.p q) ≤ 2*S.R^4*normTwo (z-q) := by
  let d := z-q
  let u := S.p z - S.p q
  have hu : ∀ a ∈ Icc (0:ℝ) 1, HasDerivWithinAt
      (fun t => pair u (S.p (mix t q z))) ((J a).H d u) (Icc 0 1) a := by
    intro a ha
    simpa only [one_smul, zero_smul, zero_add] using G.slopeDeriv a ha 0 1
  obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope _ (fun a => (J a).H d u) zero_lt_one
    (fun a ha => (hu a ha).continuousWithinAt)
    (fun a ha => (hu a (Ioo_subset_Icc_self ha)).hasDerivAt (Icc_mem_nhds ha.1 ha.2))
  apply mixed_bound G.bound.1 (G.variation c hc)
  simpa [mix, d, u, G.pairing] using h

private theorem factor_psd {A : Mat k} (h : GramFactor A) : A.PosSemidef := by
  obtain ⟨B, rfl⟩ := h
  exact Matrix.posSemidef_self_mul_conjTranspose B


theorem path_slope {k : ℕ} (S : Site k) (h : SiteAnalysis S) :
    (∀ q, Q2 q → Box S.second (S.p q)) ∧
    ∀ q z, Q2 q → Q2 z →
      normTwo (S.p z - S.p q) ≤ 2 * S.R^4 * normTwo (z-q) := by
  constructor
  · intro q hq
    obtain ⟨off, val, inc, hi, hj, hb⟩ := h.rep q hq
    refine ⟨⟨⟨⟨⟨off, ?_, ?_⟩, hi⟩, hj⟩, hb⟩, ?_⟩
    · exact fun s hs => ⟨(val s hs).1, factor_psd (val s hs).2.1⟩
    · exact fun s hs r hr hsr => factor_psd (inc s hs r hr hsr)
    · exact fun s hs => factor_psd (val s hs).2.2
  · intro q z hq hz
    obtain ⟨u,v,b,hg,_,_,hn,hp,_,_,_⟩ := h.smoothApprox q z hq hz
    refine le_of_tendsto_of_tendsto' hp (hn.const_mul (2*S.R^4)) ?_
    intro i
    obtain ⟨J,G⟩ := hg i
    exact grid_slope G

theorem path_extension {k : ℕ} (S : Site k) (h : SiteAnalysis S) :
    ContinuousExtension S S.ψ ∧
    (∀ f, ContinuousExtension S f → ∀ q, Q1 q → f q = S.ψ q) ∧
    ∀ q z, Q1 q → Q1 z → |S.ψ z - S.ψ q| ≤ S.R^2 * normOne (z-q) := by
  have hlip : ∀ q z, Q1 q → Q1 z → |S.ψ z - S.ψ q| ≤ S.R^2 * normOne (z-q) := by
    intro q z hq hz
    obtain ⟨u,hu,he⟩ := h.first q z hq hz
    rw [he]
    exact h.dual _ _ (h.diff q z hq hz) hu
  have ext : ContinuousExtension S S.ψ := by
    refine ⟨h.step, ?_⟩
    intro q hq u hu hlim
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (h := fun i => S.R^2 * normOne (u i - q))
      (tendsto_const_nhds (x := (0:ℝ))) ?_ (fun _ => norm_nonneg _) ?_
    · simpa using hlim.const_mul (S.R^2)
    · intro i
      simpa only [Real.norm_eq_abs] using hlip q (u i) hq (hu i)
  refine ⟨ext, ?_, hlip⟩
  intro f hf q hq
  obtain ⟨u, hu, hlim⟩ := h.approx q hq
  have hi : ∀ i, Q1 (u i) := fun i => (hu i).1.1
  exact tendsto_nhds_unique_of_eventuallyEq (hf.2 q hq u hi hlim) (ext.2 q hq u hi hlim)
    (Eventually.of_forall fun i => (hf.1 _ (hu i)).trans (h.step _ (hu i)).symm)

theorem step_moment {k : ℕ} (S : Site k) (h : SiteAnalysis S) :
    ∀ q, Step q → ∀ s ∈ unitTime, S.p q s = S.moment q s := by
  intro q hq s hs
  obtain ⟨i, hi⟩ := h.cover q hq s hs
  let G := S.grid q
  have hc : (G.mass (i+1) - G.mass i) • S.p q s = G.heatTerm (i+1) - G.heatTerm i :=
    h.changeCoordinates q hq i s hi
  have hx := h.hessian q hq i hi.1
  have ha := h.heat q hq i hi.1.le
  have hb := h.heat q hq (i+1) hi.1
  dsimp only at hx ha hb
  rw [(h.interval q hq i s hi).2]
  change S.p q s = G.moment i
  ext j l
  apply mul_left_cancel₀ (sub_pos.mpr (G.increasing i hi.1)).ne'
  change (G.mass (i+1) - G.mass i) * (S.p q s j l) = _
  have hh := congrArg (fun A : Mat k => A j l) hc
  dsimp only [G] at hh ⊢
  rw [ha, hb, hx] at hh
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul] at hh
  linarith only [hh]

end SpinGlass.Vector.Proofs
