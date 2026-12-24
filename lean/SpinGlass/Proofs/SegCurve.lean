-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Mathlib

/-! One-dimensional analysis: the infimum of a family of functions with controlled
second derivatives, and the Lipschitz bound of a slope with two-sided remainder. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open Set Filter Topology
namespace SpinGlass

private lemma div_le_div_of_mul_le {a b c d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (h : a * d ≤ c * b) : a / b ≤ c / d := by
  have h1 : a / b * (b * d) = a * d := by
    rw [← mul_assoc, div_mul_cancel₀ _ hb.ne']
  have h2 : c / d * (b * d) = c * b := by
    rw [mul_comm b d, ← mul_assoc, div_mul_cancel₀ _ hd.ne']
  nlinarith [mul_pos hb hd]

private lemma convexOn_slope_le {g : ℝ → ℝ} (hg : ConvexOn ℝ (Ioo 0 1) g)
    {x y z : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hz : z ∈ Ioo (0 : ℝ) 1)
    (hxy : x < y) (hyz : y < z) :
    (g y - g x) / (y - x) ≤ (g z - g x) / (z - x) ∧
    (g z - g x) / (z - x) ≤ (g z - g y) / (z - y) := by
  have hxz : 0 < z - x := by linarith
  have hxy' : 0 < y - x := by linarith
  have hyz' : 0 < z - y := by linarith
  set a := (z - y) / (z - x)
  set b := (y - x) / (z - x)
  have ha : 0 ≤ a := div_nonneg hyz'.le hxz.le
  have hb : 0 ≤ b := div_nonneg hxy'.le hxz.le
  have hab : a + b = 1 := by
    dsimp [a, b]
    rw [← add_div]
    have hnum : z - y + (y - x) = z - x := by ring
    rw [hnum, div_self hxz.ne']
  have hy_eq : a * x + b * z = y := by
    dsimp [a, b]
    have h1 : (z - y) / (z - x) * x + (y - x) / (z - x) * z =
        ((z - y) * x + (y - x) * z) / (z - x) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    rw [h1]
    have h2 : (z - y) * x + (y - x) * z = y * (z - x) := by ring
    rw [h2, mul_div_cancel_right₀ y hxz.ne']
  have hconv := hg.2 hx hz ha hb hab
  simp only [smul_eq_mul] at hconv
  rw [hy_eq] at hconv
  have hmul : (z - x) * g y ≤ (z - y) * g x + (y - x) * g z := by
    have h1 := mul_le_mul_of_nonneg_left hconv hxz.le
    have hrhs : (z - x) * (a * g x + b * g z) = (z - y) * g x + (y - x) * g z := by
      dsimp [a, b]
      have hstep : (z - x) * ((z - y) / (z - x) * g x + (y - x) / (z - x) * g z) =
          ((z - y) / (z - x) * (z - x)) * g x + ((y - x) / (z - x) * (z - x)) * g z := by ring
      rw [hstep, div_mul_cancel₀ _ hxz.ne', div_mul_cancel₀ _ hxz.ne']
    linarith
  constructor
  · exact div_le_div_of_mul_le hxy' hxz (by nlinarith)
  · exact div_le_div_of_mul_le hxz hyz' (by nlinarith)

private lemma convexOn_continuousOn_Ioo {g : ℝ → ℝ} (hg : ConvexOn ℝ (Ioo 0 1) g) :
    ContinuousOn g (Ioo 0 1) := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  rw [Metric.continuousAt_iff]
  intro ε hε
  set x₁ := t / 2
  set x₂ := (t + 1) / 2
  have hx₁_mem : x₁ ∈ Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [x₁]; linarith [ht.1], by dsimp [x₁]; linarith [ht.2]⟩
  have hx₂_mem : x₂ ∈ Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [x₂]; linarith [ht.1], by dsimp [x₂]; linarith [ht.2]⟩
  have hx₁t : x₁ < t := by dsimp [x₁]; linarith [ht.1]
  have htx₂ : t < x₂ := by dsimp [x₂]; linarith [ht.2]
  set s₁ := (g t - g x₁) / (t - x₁)
  set s₂ := (g x₂ - g t) / (x₂ - t)
  set M := max |s₁| |s₂| + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨min (min (t - x₁) (x₂ - t)) (ε / M), ?_, ?_⟩
  · have h1 : 0 < t - x₁ := sub_pos.mpr hx₁t
    have h2 : 0 < x₂ - t := sub_pos.mpr htx₂
    positivity
  · intro u hu
    rw [Real.dist_eq] at hu ⊢
    have hu_x₁ : x₁ < u := by
      have h1 : |u - t| < t - x₁ :=
        lt_of_lt_of_le hu (le_trans (min_le_left _ _) (min_le_left _ _))
      linarith [(abs_lt.mp h1).1]
    have hu_x₂ : u < x₂ := by
      have h1 : |u - t| < x₂ - t :=
        lt_of_lt_of_le hu (le_trans (min_le_left _ _) (min_le_right _ _))
      linarith [(abs_lt.mp h1).2]
    have hu_ε : |u - t| < ε / M := lt_of_lt_of_le hu (min_le_right _ _)
    have hu_mem : u ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hx₁_mem.1 hu_x₁, lt_trans hu_x₂ hx₂_mem.2⟩
    have hbound : |g u - g t| ≤ M * |u - t| := by
      rcases lt_trichotomy u t with hut | rfl | htu
      · have hs_lo : s₁ ≤ (g t - g u) / (t - u) :=
          (convexOn_slope_le hg hx₁_mem ht hu_x₁ hut).2
        have hs_hi : (g t - g u) / (t - u) ≤ s₂ := by
          have h12 := convexOn_slope_le hg hu_mem hx₂_mem hut htx₂
          exact le_trans h12.1 h12.2
        have htu_pos : 0 < t - u := sub_pos.mpr hut
        have hmul : g t - g u = (g t - g u) / (t - u) * (t - u) :=
          (div_mul_cancel₀ _ htu_pos.ne').symm
        have habs_s1 : -M ≤ s₁ := by
          have := neg_abs_le s₁
          have := le_max_left |s₁| |s₂|
          linarith
        have habs_s2 : s₂ ≤ M := by
          have := le_abs_self s₂
          have := le_max_right |s₁| |s₂|
          linarith
        have habs_ut : |u - t| = t - u := by
          rw [abs_of_neg (sub_neg.mpr hut)]; ring
        rw [habs_ut, abs_le]
        constructor <;> nlinarith
      · simp
      · have hs_lo : s₁ ≤ (g u - g t) / (u - t) := by
          have h12 := convexOn_slope_le hg hx₁_mem hu_mem hx₁t htu
          exact le_trans h12.1 h12.2
        have hs_hi : (g u - g t) / (u - t) ≤ s₂ :=
          (convexOn_slope_le hg ht hx₂_mem htu hu_x₂).1
        have htu_pos : 0 < u - t := sub_pos.mpr htu
        have hmul : g u - g t = (g u - g t) / (u - t) * (u - t) :=
          (div_mul_cancel₀ _ htu_pos.ne').symm
        have habs_s1 : -M ≤ s₁ := by
          have := neg_abs_le s₁
          have := le_max_left |s₁| |s₂|
          linarith
        have habs_s2 : s₂ ≤ M := by
          have := le_abs_self s₂
          have := le_max_right |s₁| |s₂|
          linarith
        have habs_ut : |u - t| = u - t := abs_of_pos htu_pos
        rw [habs_ut, abs_le]
        constructor <;> nlinarith
    have hMε : M * |u - t| < ε := by
      have h1 := mul_lt_mul_of_pos_left hu_ε hM_pos
      rwa [mul_comm M (ε / M), div_mul_cancel₀ _ hM_pos.ne'] at h1
    exact lt_of_le_of_lt hbound hMε

private lemma convexOn_of_second_deriv_nonneg {ψ ψ₁ ψ₂ : ℝ → ℝ}
    (h1 : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt ψ (ψ₁ t) t)
    (h2 : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt ψ₁ (ψ₂ t) t)
    (hnn : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ ψ₂ t) :
    ConvexOn ℝ (Ioo 0 1) ψ := by
  have hmono : ∀ ⦃x y : ℝ⦄, x ∈ Ioo (0 : ℝ) 1 → y ∈ Ioo (0 : ℝ) 1 → x < y → ψ₁ x ≤ ψ₁ y := by
    intro x y hx hy hxy
    have hsub : Icc x y ⊆ Ioo (0 : ℝ) 1 := fun u hu =>
      ⟨lt_of_lt_of_le hx.1 hu.1, lt_of_le_of_lt hu.2 hy.2⟩
    have hcont : ContinuousOn ψ₁ (Icc x y) := fun u hu =>
      (h2 u (hsub hu)).continuousAt.continuousWithinAt
    have hder : ∀ u ∈ Ioo x y, HasDerivAt ψ₁ (ψ₂ u) u := fun u hu =>
      h2 u (hsub ⟨hu.1.le, hu.2.le⟩)
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope ψ₁ ψ₂ hxy hcont hder
    have hnn_c : 0 ≤ ψ₂ c := hnn c (hsub ⟨hc.1.le, hc.2.le⟩)
    have hmul : ψ₁ y - ψ₁ x = ψ₂ c * (y - x) := by
      rw [hc_eq, div_mul_cancel₀ _ (sub_ne_zero.mpr hxy.ne')]
    nlinarith
  have haux : ∀ {x y a b : ℝ}, x ∈ Ioo (0 : ℝ) 1 → y ∈ Ioo (0 : ℝ) 1 → x < y →
      0 < a → 0 < b → a + b = 1 → ψ (a * x + b * y) ≤ a * ψ x + b * ψ y := by
    intro x y a b hx hy hxy ha hb hab
    set z := a * x + b * y
    have hzx : z - x = b * (y - x) := by dsimp [z]; linear_combination x * hab
    have hyz : y - z = a * (y - x) := by dsimp [z]; linear_combination -y * hab
    have hxz_lt : x < z := by nlinarith
    have hzy_lt : z < y := by nlinarith
    have hsub : Icc x y ⊆ Ioo (0 : ℝ) 1 := fun u hu =>
      ⟨lt_of_lt_of_le hx.1 hu.1, lt_of_le_of_lt hu.2 hy.2⟩
    have hcont_xz : ContinuousOn ψ (Icc x z) := fun u hu =>
      (h1 u (hsub ⟨hu.1, le_trans hu.2 hzy_lt.le⟩)).continuousAt.continuousWithinAt
    have hder_xz : ∀ u ∈ Ioo x z, HasDerivAt ψ (ψ₁ u) u := fun u hu =>
      h1 u (hsub ⟨hu.1.le, le_trans hu.2.le hzy_lt.le⟩)
    obtain ⟨c₁, hc₁, hc₁_eq⟩ := exists_hasDerivAt_eq_slope ψ ψ₁ hxz_lt hcont_xz hder_xz
    have hcont_zy : ContinuousOn ψ (Icc z y) := fun u hu =>
      (h1 u (hsub ⟨le_trans hxz_lt.le hu.1, hu.2⟩)).continuousAt.continuousWithinAt
    have hder_zy : ∀ u ∈ Ioo z y, HasDerivAt ψ (ψ₁ u) u := fun u hu =>
      h1 u (hsub ⟨le_trans hxz_lt.le hu.1.le, hu.2.le⟩)
    obtain ⟨c₂, hc₂, hc₂_eq⟩ := exists_hasDerivAt_eq_slope ψ ψ₁ hzy_lt hcont_zy hder_zy
    have hc₁_mem : c₁ ∈ Ioo (0 : ℝ) 1 := hsub ⟨hc₁.1.le, le_trans hc₁.2.le hzy_lt.le⟩
    have hc₂_mem : c₂ ∈ Ioo (0 : ℝ) 1 := hsub ⟨le_trans hxz_lt.le hc₂.1.le, hc₂.2.le⟩
    have hle_c : ψ₁ c₁ ≤ ψ₁ c₂ := hmono hc₁_mem hc₂_mem (lt_trans hc₁.2 hc₂.1)
    have hmul₁ : ψ z - ψ x = ψ₁ c₁ * (z - x) := by
      rw [hc₁_eq, div_mul_cancel₀ _ (sub_ne_zero.mpr hxz_lt.ne')]
    have hmul₂ : ψ y - ψ z = ψ₁ c₂ * (y - z) := by
      rw [hc₂_eq, div_mul_cancel₀ _ (sub_ne_zero.mpr hzy_lt.ne')]
    have hkey : a * (ψ z - ψ x) ≤ b * (ψ y - ψ z) := by
      have hL : a * (ψ z - ψ x) = a * b * (y - x) * ψ₁ c₁ := by
        rw [hmul₁, hzx]; ring
      have hR : b * (ψ y - ψ z) = a * b * (y - x) * ψ₁ c₂ := by
        rw [hmul₂, hyz]; ring
      have hab_pos : 0 < a * b * (y - x) := by
        have : 0 < y - x := sub_pos.mpr hxy
        positivity
      rw [hL, hR]
      exact mul_le_mul_of_nonneg_left hle_c hab_pos.le
    have hsum : ψ z = a * ψ z + b * ψ z := by linear_combination -(ψ z) * hab
    linarith
  refine ⟨convex_Ioo 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simp
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact haux hx hy hxy ha_pos hb_pos hab
  · have hz : a * x + b * x = x := by linear_combination x * hab
    rw [hz]
    have hsum : a * ψ x + b * ψ x = ψ x := by linear_combination ψ x * hab
    linarith
  · have hba : b + a = 1 := by linarith
    have h1 := haux hy hx hyx hb_pos ha_pos hba
    have hcomm1 : b * y + a * x = a * x + b * y := by ring
    rw [hcomm1] at h1
    linarith

private lemma concave_of_touching_aux {l : ℝ → ℝ} {m m' : ℝ} (hc : ContinuousOn l (Ioo 0 1))
    (hm' : m' < m)
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ (φ φ₁ : ℝ → ℝ) (φ₂ : ℝ), φ t = l t ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, l u ≤ φ u) ∧ (∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (φ₁ u) u) ∧
      HasDerivAt φ₁ φ₂ t ∧ φ₂ ≤ -(2 * m))
    {x y a b : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) (hxy : x < y)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    a * (l x + m' * x ^ 2) + b * (l y + m' * y ^ 2) ≤
      l (a * x + b * y) + m' * (a * x + b * y) ^ 2 := by
  by_contra hlt
  push_neg at hlt
  let g : ℝ → ℝ := fun u => l u + m' * u ^ 2
  let s₀ : ℝ := (g y - g x) / (y - x)
  let A : ℝ → ℝ := fun u => g x + s₀ * (u - x)
  let G : ℝ → ℝ := fun u => g u - A u
  let z : ℝ := a * x + b * y
  have hsub : Icc x y ⊆ Ioo (0 : ℝ) 1 := fun u hu =>
    ⟨lt_of_lt_of_le hx.1 hu.1, lt_of_le_of_lt hu.2 hy.2⟩
  have hAx : A x = g x := by dsimp [A]; ring
  have hAy : A y = g y := by
    dsimp [A, s₀]
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hxy.ne')]
    ring
  have hzx : z - x = b * (y - x) := by
    dsimp [z]
    linear_combination x * hab
  have hyz : y - z = a * (y - x) := by
    dsimp [z]
    linear_combination -y * hab
  have hAz : A z = a * g x + b * g y := by
    dsimp [A, s₀]
    rw [hzx, mul_comm b (y - x), ← mul_assoc, div_mul_cancel₀ _ (sub_ne_zero.mpr hxy.ne')]
    linear_combination -(g x) * hab
  have hGx : G x = 0 := by dsimp [G]; linarith
  have hGy : G y = 0 := by dsimp [G]; linarith
  have hGz : G z < 0 := by
    have hlt' : g z < a * g x + b * g y := hlt
    dsimp [G]
    linarith
  have hz_mem : z ∈ Icc x y := ⟨by nlinarith [hzx], by nlinarith [hyz]⟩
  have hg_cont : ContinuousOn g (Icc x y) :=
    (hc.mono hsub).add (continuousOn_const.mul (continuousOn_id.pow 2))
  have hA_cont : ContinuousOn A (Icc x y) :=
    continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hG_cont : ContinuousOn G (Icc x y) := hg_cont.sub hA_cont
  obtain ⟨t, ht_mem, ht_min⟩ := isCompact_Icc.exists_isMinOn ⟨x, left_mem_Icc.mpr hxy.le⟩ hG_cont
  have hGt_neg : G t < 0 := lt_of_le_of_lt (ht_min hz_mem) hGz
  have hxt : x < t := lt_of_le_of_ne ht_mem.1 (by rintro rfl; linarith)
  have hty : t < y := lt_of_le_of_ne ht_mem.2 (by rintro rfl; linarith)
  have ht01 : t ∈ Ioo (0 : ℝ) 1 := hsub ht_mem
  obtain ⟨φ, φ₁, φ₂, hφt, hφle, hφd, hφ₁d, hφ₂le⟩ := h t ht01
  let Ψ : ℝ → ℝ := fun u => φ u + m' * u ^ 2 - A u
  let Ψ₁ : ℝ → ℝ := fun u => φ₁ u + 2 * m' * u - s₀
  have hΨt : Ψ t = G t := by dsimp [Ψ, G, g]; rw [hφt]
  have hΨ_min : ∀ u ∈ Icc x y, Ψ t ≤ Ψ u := by
    intro u hu
    have h1 : G t ≤ G u := ht_min hu
    have h2 : l u ≤ φ u := hφle u (hsub hu)
    dsimp [Ψ, G, g] at hΨt ⊢
    linarith
  have hΨd : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt Ψ (Ψ₁ u) u := by
    intro u hu
    have h1 : HasDerivAt φ (φ₁ u) u := hφd u hu
    have h2 : HasDerivAt (fun v : ℝ => m' * v ^ 2) (2 * m' * u) u := by
      convert HasDerivAt.const_mul m' (hasDerivAt_pow 2 u) using 1
      norm_num
      ring
    have h3 : HasDerivAt A s₀ u := by
      have h3' : HasDerivAt (fun v : ℝ => s₀ * (v - x)) (s₀ * 1) u :=
        HasDerivAt.const_mul s₀ ((hasDerivAt_id' u).sub_const x)
      convert (hasDerivAt_const u (g x)).add h3' using 1
      ring
    exact (h1.add h2).sub h3
  have hΨ₁d : HasDerivAt Ψ₁ (φ₂ + 2 * m') t := by
    have h2 : HasDerivAt (fun v : ℝ => 2 * m' * v) (2 * m' * 1) t :=
      HasDerivAt.const_mul (2 * m') (hasDerivAt_id' t)
    convert (hφ₁d.add h2).sub_const s₀ using 1
    ring
  have hΨ₁_le : Ψ₁ t ≤ 0 := by
    by_contra hpos
    push_neg at hpos
    have hslope := (hasDerivAt_iff_tendsto_slope.mp (hΨd t ht01)).eventually (Ioi_mem_nhds hpos)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hslope
    obtain ⟨δ, hδ_pos, hδ⟩ := hslope
    set u := t - min ((t - x) / 2) (δ / 2)
    have hut : u < t := by
      have htx_pos : 0 < t - x := sub_pos.mpr hxt
      have : 0 < min ((t - x) / 2) (δ / 2) := by positivity
      dsimp [u]; linarith
    have hxu : x < u := by
      have : min ((t - x) / 2) (δ / 2) ≤ (t - x) / 2 := min_le_left _ _
      dsimp [u]; linarith
    have hdist : dist u t < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hut)]
      have : min ((t - x) / 2) (δ / 2) ≤ δ / 2 := min_le_right _ _
      dsimp [u]; linarith
    have hpos_slope : 0 < slope Ψ t u := hδ hdist hut.ne
    rw [slope_def_field] at hpos_slope
    have hmin_u : Ψ t ≤ Ψ u := hΨ_min u ⟨hxu.le, (lt_trans hut hty).le⟩
    have hmul : Ψ u - Ψ t = (Ψ u - Ψ t) / (u - t) * (u - t) :=
      (div_mul_cancel₀ _ (sub_ne_zero.mpr hut.ne)).symm
    nlinarith
  have hd_neg : φ₂ + 2 * m' < 0 := by linarith
  have hslope2 := (hasDerivAt_iff_tendsto_slope.mp hΨ₁d).eventually (Iio_mem_nhds hd_neg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hslope2
  obtain ⟨δ, hδ_pos, hδ⟩ := hslope2
  set b' := t + min ((y - t) / 2) (δ / 2)
  have htb' : t < b' := by
    have hyt_pos : 0 < y - t := sub_pos.mpr hty
    have : 0 < min ((y - t) / 2) (δ / 2) := by positivity
    dsimp [b']; linarith
  have hb'y : b' < y := by
    have : min ((y - t) / 2) (δ / 2) ≤ (y - t) / 2 := min_le_left _ _
    dsimp [b']; linarith
  have hsub_tb' : Icc t b' ⊆ Icc x y := fun u hu =>
    ⟨le_trans hxt.le hu.1, le_trans hu.2 hb'y.le⟩
  have hΨ_cont : ContinuousOn Ψ (Icc t b') := fun u hu =>
    (hΨd u (hsub (hsub_tb' hu))).continuousAt.continuousWithinAt
  have hΨ_deriv : ∀ u ∈ Ioo t b', HasDerivAt Ψ (Ψ₁ u) u := fun u hu =>
    hΨd u (hsub (hsub_tb' ⟨hu.1.le, hu.2.le⟩))
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope Ψ Ψ₁ htb' hΨ_cont hΨ_deriv
  have hdist_c : dist c t < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc.1)]
    have : min ((y - t) / 2) (δ / 2) ≤ δ / 2 := min_le_right _ _
    have hc2 : c < b' := hc.2
    dsimp [b'] at hc2
    linarith
  have hneg_slope : slope Ψ₁ t c < 0 := hδ hdist_c hc.1.ne'
  rw [slope_def_field] at hneg_slope
  have hmul_c : Ψ₁ c - Ψ₁ t = (Ψ₁ c - Ψ₁ t) / (c - t) * (c - t) :=
    (div_mul_cancel₀ _ (sub_ne_zero.mpr hc.1.ne')).symm
  have hΨ₁c_neg : Ψ₁ c < 0 := by nlinarith [hc.1]
  have hΨb'_ge : Ψ t ≤ Ψ b' := hΨ_min b' (hsub_tb' (right_mem_Icc.mpr htb'.le))
  have hΨ₁c_nonneg : 0 ≤ Ψ₁ c := by
    rw [hc_eq]
    exact div_nonneg (sub_nonneg.mpr hΨb'_ge) (sub_pos.mpr htb').le
  linarith

private lemma convexOn_supporting_line_of_touching {g φ : ℝ → ℝ} {t d : ℝ}
    (hg : ConvexOn ℝ (Ioo 0 1) g) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hφt : φ t = g t) (hφle : ∀ v ∈ Ioo (0 : ℝ) 1, g v ≤ φ v) (hφd : HasDerivAt φ d t) :
    ∀ u ∈ Ioo (0 : ℝ) 1, d * (u - t) ≤ g u - g t := by
  intro u hu
  rcases lt_trichotomy u t with hut | rfl | htu
  · by_contra hlt
    push_neg at hlt
    have htu_pos : 0 < t - u := sub_pos.mpr hut
    have hd_lt : d < (g t - g u) / (t - u) := by
      have hmul : d * (t - u) < g t - g u := by linarith
      have h1 : (g t - g u) / (t - u) * (t - u) = g t - g u :=
        div_mul_cancel₀ _ htu_pos.ne'
      nlinarith
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hφd).eventually (Iio_mem_nhds hd_lt)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hslope
    obtain ⟨δ, hδ_pos, hδ⟩ := hslope
    set w := t + min ((1 - t) / 2) (δ / 2)
    have htw : t < w := by
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      have : 0 < min ((1 - t) / 2) (δ / 2) := by positivity
      dsimp [w]; linarith
    have hw1 : w < 1 := by
      have : min ((1 - t) / 2) (δ / 2) ≤ (1 - t) / 2 := min_le_left _ _
      dsimp [w]; linarith
    have hw_mem : w ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans ht.1 htw, hw1⟩
    have hdist : dist w t < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr htw)]
      have : min ((1 - t) / 2) (δ / 2) ≤ δ / 2 := min_le_right _ _
      dsimp [w]; linarith
    have hsl_lt : slope φ t w < (g t - g u) / (t - u) := hδ hdist htw.ne'
    rw [slope_def_field] at hsl_lt
    have hconv12 := convexOn_slope_le hg hu hw_mem hut htw
    have hconv_le : (g t - g u) / (t - u) ≤ (g w - g t) / (w - t) :=
      le_trans hconv12.1 hconv12.2
    have hgw_le : (g w - g t) / (w - t) ≤ (φ w - φ t) / (w - t) :=
      div_le_div_of_nonneg_right (by linarith [hφle w hw_mem, hφt]) (sub_pos.mpr htw).le
    linarith
  · simp
  · by_contra hlt
    push_neg at hlt
    have htu_pos : 0 < u - t := sub_pos.mpr htu
    have hd_gt : (g u - g t) / (u - t) < d := by
      have h1 : (g u - g t) / (u - t) * (u - t) = g u - g t :=
        div_mul_cancel₀ _ htu_pos.ne'
      nlinarith
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hφd).eventually (Ioi_mem_nhds hd_gt)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hslope
    obtain ⟨δ, hδ_pos, hδ⟩ := hslope
    set w := t - min (t / 2) (δ / 2)
    have hwt : w < t := by
      have ht0 : 0 < t := ht.1
      have : 0 < min (t / 2) (δ / 2) := by positivity
      dsimp [w]; linarith
    have hw0 : 0 < w := by
      have : min (t / 2) (δ / 2) ≤ t / 2 := min_le_left _ _
      dsimp [w]; linarith
    have hw_mem : w ∈ Ioo (0 : ℝ) 1 := ⟨hw0, lt_trans hwt ht.2⟩
    have hdist : dist w t < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hwt)]
      have : min (t / 2) (δ / 2) ≤ δ / 2 := min_le_right _ _
      dsimp [w]; linarith
    have hsl_gt : (g u - g t) / (u - t) < slope φ t w := hδ hdist hwt.ne
    rw [slope_def_field] at hsl_gt
    have hconv12 := convexOn_slope_le hg hw_mem hu hwt htu
    have hconv_le : (g t - g w) / (t - w) ≤ (g u - g t) / (u - t) :=
      le_trans hconv12.1 hconv12.2
    have hrew : (φ w - φ t) / (w - t) = (φ t - φ w) / (t - w) := by
      rw [← neg_div_neg_eq (φ w - φ t) (w - t)]
      congr 1 <;> ring
    have hgw_le : (φ t - φ w) / (t - w) ≤ (g t - g w) / (t - w) :=
      div_le_div_of_nonneg_right (by linarith [hφle w hw_mem, hφt]) (sub_pos.mpr hwt).le
    linarith

private lemma concaveOn_supporting_line_of_touching {k φ : ℝ → ℝ} {t d : ℝ}
    (hk : ConcaveOn ℝ (Ioo 0 1) k) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hφt : φ t = k t) (hφle : ∀ v ∈ Ioo (0 : ℝ) 1, k v ≤ φ v) (hφd : HasDerivAt φ d t) :
    ∀ u ∈ Ioo (0 : ℝ) 1, k u - k t ≤ d * (u - t) := by
  have hneg_k : ConvexOn ℝ (Ioo 0 1) (fun v => -k v) := by
    refine ⟨hk.1, ?_⟩
    intro x hx y hy a b ha hb hab
    have h1 := hk.2 hx hy ha hb hab
    simp only [smul_eq_mul] at h1 ⊢
    linarith
  intro u hu
  rcases lt_trichotomy u t with hut | rfl | htu
  · by_contra hlt
    push_neg at hlt
    have htu_pos : 0 < t - u := sub_pos.mpr hut
    have hd_gt : (k t - k u) / (t - u) < d := by
      have hmul : k t - k u < d * (t - u) := by linarith
      have h1 : (k t - k u) / (t - u) * (t - u) = k t - k u :=
        div_mul_cancel₀ _ htu_pos.ne'
      nlinarith
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hφd).eventually (Ioi_mem_nhds hd_gt)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hslope
    obtain ⟨δ, hδ_pos, hδ⟩ := hslope
    set w := t - min ((t - u) / 2) (δ / 2)
    have hwt : w < t := by
      have : 0 < min ((t - u) / 2) (δ / 2) := by positivity
      dsimp [w]; linarith
    have huw : u < w := by
      have : min ((t - u) / 2) (δ / 2) ≤ (t - u) / 2 := min_le_left _ _
      dsimp [w]; linarith
    have hw_mem : w ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hu.1 huw, lt_trans hwt ht.2⟩
    have hdist : dist w t < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hwt)]
      have : min ((t - u) / 2) (δ / 2) ≤ δ / 2 := min_le_right _ _
      dsimp [w]; linarith
    have hsl_gt : (k t - k u) / (t - u) < slope φ t w := hδ hdist hwt.ne
    rw [slope_def_field] at hsl_gt
    have hconv12 := convexOn_slope_le hneg_k hu ht huw hwt
    have hconv_neg : (-k t - -k u) / (t - u) ≤ (-k t - -k w) / (t - w) := hconv12.2
    have hconv_le : (k t - k w) / (t - w) ≤ (k t - k u) / (t - u) := by
      have h1 : (-k t - -k u) / (t - u) = -((k t - k u) / (t - u)) := by ring
      have h2 : (-k t - -k w) / (t - w) = -((k t - k w) / (t - w)) := by ring
      linarith
    have hrew : (φ w - φ t) / (w - t) = (φ t - φ w) / (t - w) := by
      rw [← neg_div_neg_eq (φ w - φ t) (w - t)]
      congr 1 <;> ring
    have hkw_le : (φ t - φ w) / (t - w) ≤ (k t - k w) / (t - w) :=
      div_le_div_of_nonneg_right (by linarith [hφle w hw_mem, hφt]) (sub_pos.mpr hwt).le
    linarith
  · simp
  · by_contra hlt
    push_neg at hlt
    have htu_pos : 0 < u - t := sub_pos.mpr htu
    have hd_lt : d < (k u - k t) / (u - t) := by
      have h1 : (k u - k t) / (u - t) * (u - t) = k u - k t :=
        div_mul_cancel₀ _ htu_pos.ne'
      nlinarith
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hφd).eventually (Iio_mem_nhds hd_lt)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hslope
    obtain ⟨δ, hδ_pos, hδ⟩ := hslope
    set w := t + min ((u - t) / 2) (δ / 2)
    have htw : t < w := by
      have : 0 < min ((u - t) / 2) (δ / 2) := by positivity
      dsimp [w]; linarith
    have hwu : w < u := by
      have : min ((u - t) / 2) (δ / 2) ≤ (u - t) / 2 := min_le_left _ _
      dsimp [w]; linarith
    have hw_mem : w ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans ht.1 htw, lt_trans hwu hu.2⟩
    have hdist : dist w t < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr htw)]
      have : min ((u - t) / 2) (δ / 2) ≤ δ / 2 := min_le_right _ _
      dsimp [w]; linarith
    have hsl_lt : slope φ t w < (k u - k t) / (u - t) := hδ hdist htw.ne'
    rw [slope_def_field] at hsl_lt
    have hconv12 := convexOn_slope_le hneg_k ht hu htw hwu
    have hconv_neg : (-k w - -k t) / (w - t) ≤ (-k u - -k t) / (u - t) := hconv12.1
    have hconv_le : (k u - k t) / (u - t) ≤ (k w - k t) / (w - t) := by
      have h1 : (-k w - -k t) / (w - t) = -((k w - k t) / (w - t)) := by ring
      have h2 : (-k u - -k t) / (u - t) = -((k u - k t) / (u - t)) := by ring
      linarith
    have hkw_le : (k w - k t) / (w - t) ≤ (φ w - φ t) / (w - t) :=
      div_le_div_of_nonneg_right (by linarith [hφle w hw_mem, hφt]) (sub_pos.mpr htw).le
    linarith

/-- Touching from above by functions of strictly negative second derivative gives concavity. -/
theorem concave_of_touching {l : ℝ → ℝ} {m : ℝ} (hc : ContinuousOn l (Ioo 0 1))
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ (φ φ₁ : ℝ → ℝ) (φ₂ : ℝ), φ t = l t ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, l u ≤ φ u) ∧ (∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (φ₁ u) u) ∧
      HasDerivAt φ₁ φ₂ t ∧ φ₂ ≤ -(2 * m)) :
    ConcaveOn ℝ (Ioo 0 1) (fun t => l t + m * t ^ 2) := by
  refine ⟨convex_Ioo 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  by_contra hlt
  push_neg at hlt
  have ha_pos : 0 < a := by
    rcases eq_or_lt_of_le ha with rfl | hpos
    · have hb1 : b = 1 := by linarith
      subst hb1
      simp at hlt
    · exact hpos
  have hb_pos : 0 < b := by
    rcases eq_or_lt_of_le hb with rfl | hpos
    · have ha1 : a = 1 := by linarith
      subst ha1
      simp at hlt
    · exact hpos
  have hxy_ne : x ≠ y := by
    intro heq
    subst heq
    have hz : a * x + b * x = x := by linear_combination x * hab
    rw [hz] at hlt
    have hlhs : a * (l x + m * x ^ 2) + b * (l x + m * x ^ 2) = l x + m * x ^ 2 := by
      linear_combination (l x + m * x ^ 2) * hab
    linarith
  set z := a * x + b * y
  have hP_eq : a * x ^ 2 + b * y ^ 2 - z ^ 2 = a * b * (x - y) ^ 2 := by
    dsimp [z]
    linear_combination -(a * x ^ 2 + b * y ^ 2) * hab
  have hP_pos : 0 < a * x ^ 2 + b * y ^ 2 - z ^ 2 := by
    rw [hP_eq]
    have hsq : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy_ne)
    positivity
  set Δ := a * (l x + m * x ^ 2) + b * (l y + m * y ^ 2) - (l z + m * z ^ 2)
  have hΔ_pos : 0 < Δ := sub_pos.mpr hlt
  set P := a * x ^ 2 + b * y ^ 2 - z ^ 2
  set m' := m - Δ / (2 * P)
  have hm' : m' < m := by
    have : 0 < Δ / (2 * P) := by positivity
    linarith
  have hlt' : l z + m' * z ^ 2 < a * (l x + m' * x ^ 2) + b * (l y + m' * y ^ 2) := by
    have hdiff : a * (l x + m' * x ^ 2) + b * (l y + m' * y ^ 2) - (l z + m' * z ^ 2) =
        Δ - (Δ / (2 * P)) * P := by
      dsimp only [m', Δ, P]
      ring
    have hsimp : (Δ / (2 * P)) * P = Δ / 2 := by
      rw [div_mul_eq_mul_div, mul_div_mul_right Δ 2 hP_pos.ne']
    linarith
  rcases lt_or_gt_of_ne hxy_ne with hxy | hyx
  · exact absurd (concave_of_touching_aux hc hm' h hx hy hxy ha_pos hb_pos hab) (not_le.mpr hlt')
  · have hba : b + a = 1 := by linarith
    have hcomm : b * y + a * x = z := by dsimp [z]; ring
    have hle' := concave_of_touching_aux hc hm' h hy hx hyx hb_pos ha_pos hba
    rw [hcomm] at hle'
    linarith

/-- The infimum `l` over fields of a function `f t h` whose second derivatives along lines
are at least `-2C`, and at most `-2m` for a suitable line through each minimizer. -/
theorem two_sided {H : Type*} [AddCommGroup H] [Module ℝ H] {f : ℝ → H → ℝ} {l s : ℝ → ℝ}
    {C m : ℝ}
    (hmin : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ h : H, f t h = l t ∧
      HasDerivAt (fun u => f u h) (s t) t ∧ ∃ (η : H) (φ₁ : ℝ → ℝ) (φ₂ : ℝ),
        (∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun u => f u (h + (u - t) • η)) (φ₁ u) u) ∧
        HasDerivAt φ₁ φ₂ t ∧ φ₂ ≤ -(2 * m))
    (hle : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ h, l t ≤ f t h)
    (hline : ∀ h η : H, ∃ φ₁ φ₂ : ℝ → ℝ, ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun u => f u (h + u • η)) (φ₁ t) t ∧ HasDerivAt φ₁ (φ₂ t) t ∧
        -(2 * C) ≤ φ₂ t) :
    ∀ t ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Ioo (0 : ℝ) 1,
      m * (u - t) ^ 2 ≤ -(l u - l t - s t * (u - t)) ∧
      -(l u - l t - s t * (u - t)) ≤ C * (u - t) ^ 2 := by
  have hg_conv : ConvexOn ℝ (Ioo 0 1) (fun t => l t + C * t ^ 2) := by
    refine ⟨convex_Ioo 0 1, ?_⟩
    intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul]
    by_cases hxy : x = y
    · subst hxy
      have hz : a * x + b * x = x := by linear_combination x * hab
      rw [hz]
      have hlhs : a * (l x + C * x ^ 2) + b * (l x + C * x ^ 2) = l x + C * x ^ 2 := by
        linear_combination (l x + C * x ^ 2) * hab
      linarith
    · obtain ⟨hx_h, hx_eq, _, _⟩ := hmin x hx
      obtain ⟨hy_h, hy_eq, _, _⟩ := hmin y hy
      let η : H := (y - x)⁻¹ • (hy_h - hx_h)
      let h₀ : H := hx_h - x • η
      have hh_x : h₀ + x • η = hx_h := by
        dsimp [h₀]
        abel
      have hh_y : h₀ + y • η = hy_h := by
        dsimp [h₀, η]
        have hne : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
        have hadd : (-x + y : ℝ) = y - x := by ring
        calc
          hx_h - x • (y - x)⁻¹ • (hy_h - hx_h) + y • (y - x)⁻¹ • (hy_h - hx_h)
              = hx_h + (y - x) • (y - x)⁻¹ • (hy_h - hx_h) := by
                rw [sub_eq_add_neg, add_assoc, ← neg_smul, ← add_smul, hadd]
          _ = hx_h + ((y - x) * (y - x)⁻¹) • (hy_h - hx_h) := by rw [smul_smul]
          _ = hx_h + (1 : ℝ) • (hy_h - hx_h) := by rw [mul_inv_cancel₀ hne]
          _ = hy_h := by rw [one_smul]; abel
      obtain ⟨φ₁, φ₂, hline_h⟩ := hline h₀ η
      let ψ : ℝ → ℝ := fun u => f u (h₀ + u • η) + C * u ^ 2
      let ψ₁ : ℝ → ℝ := fun u => φ₁ u + 2 * C * u
      let ψ₂ : ℝ → ℝ := fun u => φ₂ u + 2 * C
      have hψ_conv : ConvexOn ℝ (Ioo 0 1) ψ := by
        apply convexOn_of_second_deriv_nonneg (ψ₁ := ψ₁) (ψ₂ := ψ₂)
        · intro t ht
          have h1 := (hline_h t ht).1
          have h2 : HasDerivAt (fun v : ℝ => C * v ^ 2) (2 * C * t) t := by
            convert HasDerivAt.const_mul C (hasDerivAt_pow 2 t) using 1
            norm_num
            ring
          exact h1.add h2
        · intro t ht
          have h1 := (hline_h t ht).2.1
          have h2 : HasDerivAt (fun v : ℝ => 2 * C * v) (2 * C * 1) t :=
            HasDerivAt.const_mul (2 * C) (hasDerivAt_id' t)
          convert h1.add h2 using 1
          ring
        · intro t ht
          dsimp [ψ₂]
          linarith [(hline_h t ht).2.2]
      have hψ_ineq := hψ_conv.2 hx hy ha hb hab
      simp only [smul_eq_mul] at hψ_ineq
      have hz_mem : a * x + b * y ∈ Ioo (0 : ℝ) 1 := by
        have hmem := convex_Ioo (0 : ℝ) 1 hx hy ha hb hab
        simpa only [smul_eq_mul] using hmem
      have hlz_le : l (a * x + b * y) + C * (a * x + b * y) ^ 2 ≤ ψ (a * x + b * y) := by
        dsimp [ψ]
        linarith [hle (a * x + b * y) hz_mem (h₀ + (a * x + b * y) • η)]
      have hψx : ψ x = l x + C * x ^ 2 := by dsimp [ψ]; rw [hh_x, hx_eq]
      have hψy : ψ y = l y + C * y ^ 2 := by dsimp [ψ]; rw [hh_y, hy_eq]
      rw [hψx, hψy] at hψ_ineq
      exact le_trans hlz_le hψ_ineq
  have hl_cont : ContinuousOn l (Ioo 0 1) := by
    have hg_cont : ContinuousOn (fun t => l t + C * t ^ 2) (Ioo 0 1) :=
      convexOn_continuousOn_Ioo hg_conv
    have hsub_cont : ContinuousOn (fun t => (l t + C * t ^ 2) - C * t ^ 2) (Ioo 0 1) :=
      hg_cont.sub (continuousOn_const.mul (continuousOn_id.pow 2))
    convert hsub_cont using 1
    ext t
    ring
  have hk_conc : ConcaveOn ℝ (Ioo 0 1) (fun t => l t + m * t ^ 2) := by
    apply concave_of_touching hl_cont
    intro t ht
    obtain ⟨h, hf_eq, _, η, φ₁, φ₂, hφd, hφ₁d, hφ₂le⟩ := hmin t ht
    refine ⟨fun u => f u (h + (u - t) • η), φ₁, φ₂, ?_, ?_, hφd, hφ₁d, hφ₂le⟩
    · simp [hf_eq]
    · intro u hu
      exact hle u hu (h + (u - t) • η)
  intro t ht u hu
  obtain ⟨h, hf_eq, hf_d, _⟩ := hmin t ht
  have hφg_d : HasDerivAt (fun v => f v h + C * v ^ 2) (s t + 2 * C * t) t := by
    have h2 : HasDerivAt (fun v : ℝ => C * v ^ 2) (2 * C * t) t := by
      convert HasDerivAt.const_mul C (hasDerivAt_pow 2 t) using 1
      norm_num
      ring
    exact hf_d.add h2
  have hφk_d : HasDerivAt (fun v => f v h + m * v ^ 2) (s t + 2 * m * t) t := by
    have h2 : HasDerivAt (fun v : ℝ => m * v ^ 2) (2 * m * t) t := by
      convert HasDerivAt.const_mul m (hasDerivAt_pow 2 t) using 1
      norm_num
      ring
    exact hf_d.add h2
  have hg_eq : (fun v => f v h + C * v ^ 2) t = (fun v => l v + C * v ^ 2) t := by
    change f t h + C * t ^ 2 = l t + C * t ^ 2
    rw [hf_eq]
  have hg_le : ∀ v ∈ Ioo (0 : ℝ) 1,
      (fun v => l v + C * v ^ 2) v ≤ (fun v => f v h + C * v ^ 2) v := by
    intro v hv
    change l v + C * v ^ 2 ≤ f v h + C * v ^ 2
    linarith [hle v hv h]
  have hg_bound : (s t + 2 * C * t) * (u - t) ≤ (l u + C * u ^ 2) - (l t + C * t ^ 2) :=
    convexOn_supporting_line_of_touching hg_conv ht hg_eq hg_le hφg_d u hu
  have hk_eq : (fun v => f v h + m * v ^ 2) t = (fun v => l v + m * v ^ 2) t := by
    change f t h + m * t ^ 2 = l t + m * t ^ 2
    rw [hf_eq]
  have hk_le : ∀ v ∈ Ioo (0 : ℝ) 1,
      (fun v => l v + m * v ^ 2) v ≤ (fun v => f v h + m * v ^ 2) v := by
    intro v hv
    change l v + m * v ^ 2 ≤ f v h + m * v ^ 2
    linarith [hle v hv h]
  have hk_bound : (l u + m * u ^ 2) - (l t + m * t ^ 2) ≤ (s t + 2 * m * t) * (u - t) :=
    concaveOn_supporting_line_of_touching hk_conc ht hk_eq hk_le hφk_d u hu
  constructor
  · have hid : (l u + m * u ^ 2) - (l t + m * t ^ 2) - (s t + 2 * m * t) * (u - t) =
        l u - l t - s t * (u - t) + m * (u - t) ^ 2 := by ring
    linarith
  · have hid : (l u + C * u ^ 2) - (l t + C * t ^ 2) - (s t + 2 * C * t) * (u - t) =
        l u - l t - s t * (u - t) + C * (u - t) ^ 2 := by ring
    linarith

end SpinGlass
