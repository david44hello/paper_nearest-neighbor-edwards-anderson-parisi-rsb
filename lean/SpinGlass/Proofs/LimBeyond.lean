-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimIto
public import SpinGlass.Proofs.LimSech

/-! The second moment of the magnetization beyond the top of the support. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Cav

/-! ### The test function sech⁴ -/

/-- The function `1 / cosh`. -/
private def sch (x : ℝ) : ℝ := (Real.cosh x)⁻¹

private theorem sch_pos (x : ℝ) : 0 < sch x := inv_pos.mpr (Real.cosh_pos x)
private theorem sch_le (x : ℝ) : sch x ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh x)

private theorem sch_deriv (x : ℝ) : HasDerivAt sch (-(sch x * Real.tanh x)) x := by
  have h := (Real.hasDerivAt_cosh x).inv (Real.cosh_pos x).ne'
  refine h.congr_deriv ?_
  have := (Real.cosh_pos x).ne'
  unfold sch
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp

private theorem tanh_deriv (x : ℝ) : HasDerivAt Real.tanh (sch x ^ 2) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have h1 : Real.tanh = fun x => Real.sinh x / Real.cosh x :=
    funext fun x => Real.tanh_eq_sinh_div_cosh x
  rw [h1]
  refine h.congr_deriv ?_
  have := (Real.cosh_pos x).ne'
  unfold sch
  have h2 := Real.cosh_sq x
  field_simp
  linarith

private theorem tanh_sq (x : ℝ) : Real.tanh x ^ 2 = 1 - sch x ^ 2 := by
  have := (Real.cosh_pos x).ne'
  unfold sch
  rw [Real.tanh_eq_sinh_div_cosh]
  have h2 := Real.cosh_sq x
  field_simp
  linarith

private def ph (x : ℝ) : ℝ := sch x ^ 4
private def ph₁ (x : ℝ) : ℝ := -4 * sch x ^ 4 * Real.tanh x
private def ph₂ (x : ℝ) : ℝ := 16 * sch x ^ 4 - 20 * sch x ^ 6

private theorem ph_deriv (x : ℝ) : HasDerivAt ph (ph₁ x) x := by
  refine ((sch_deriv x).pow 4).congr_deriv ?_
  unfold ph₁; push_cast; ring

private theorem ph₁_deriv (x : ℝ) : HasDerivAt ph₁ (ph₂ x) x := by
  have h := (((sch_deriv x).pow 4).const_mul (-4)).mul (tanh_deriv x)
  refine h.congr_deriv ?_
  unfold ph₂
  have h1 := tanh_sq x
  simp only [Pi.pow_apply]
  push_cast
  calc _ = 16 * sch x ^ 4 * Real.tanh x ^ 2 - 4 * sch x ^ 6 := by ring
    _ = _ := by rw [h1]; ring

private theorem ph₂_deriv (x : ℝ) :
    HasDerivAt ph₂ (-64 * sch x ^ 4 * Real.tanh x + 120 * sch x ^ 6 * Real.tanh x) x := by
  refine ((((sch_deriv x).pow 4).const_mul 16).sub (((sch_deriv x).pow 6).const_mul 20)).congr_deriv ?_
  push_cast; ring

private theorem pow_sch (x : ℝ) (n : ℕ) : 0 ≤ sch x ^ n ∧ sch x ^ n ≤ 1 :=
  ⟨pow_nonneg (sch_pos x).le n, pow_le_one₀ (sch_pos x).le (sch_le x)⟩

private theorem abs_mul_tanh {a c x : ℝ} (h : |a| ≤ c) : |a * Real.tanh x| ≤ c := by
  rw [abs_mul]
  exact (mul_le_mul h (Real.abs_tanh_lt_one x).le (abs_nonneg _) ((abs_nonneg _).trans h)).trans
    (mul_one c).le

private theorem ph_bounds (x : ℝ) : |ph x| ≤ 200 ∧ |ph₁ x| ≤ 200 ∧ |ph₂ x| ≤ 200 := by
  obtain ⟨h1, h2⟩ := pow_sch x 4
  obtain ⟨h3, h4⟩ := pow_sch x 6
  refine ⟨?_, ?_, ?_⟩
  · unfold ph; rw [abs_le]; constructor <;> linarith
  · unfold ph₁
    refine abs_mul_tanh ?_
    rw [abs_le]; constructor <;> linarith
  · unfold ph₂; rw [abs_le]; constructor <;> linarith

private theorem ph₂_lip (x y : ℝ) : |ph₂ x - ph₂ y| ≤ 200 * |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := ph₂) (s := Set.univ) (C := 200)
    (fun x _ => (ph₂_deriv x).hasDerivWithinAt) (fun x _ => ?_) convex_univ
    (Set.mem_univ y) (Set.mem_univ x)
  · simpa only [Real.norm_eq_abs] using h
  · obtain ⟨h1, h2⟩ := pow_sch x 4
    obtain ⟨h3, h4⟩ := pow_sch x 6
    rw [Real.norm_eq_abs]
    have h5 : |-64 * sch x ^ 4 * Real.tanh x| ≤ 64 :=
      abs_mul_tanh (by rw [abs_le]; constructor <;> linarith)
    have h6 : |120 * sch x ^ 6 * Real.tanh x| ≤ 120 :=
      abs_mul_tanh (by rw [abs_le]; constructor <;> linarith)
    exact (abs_add_le _ _).trans (by linarith)

/-! ### Decay of the fourth moment -/

/-- A sequence with contraction and a small error in each step. -/
private theorem step_sum {g : ℕ → ℝ} {q e : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1) (he : 0 ≤ e) {n : ℕ}
    (h : ∀ i < n, g (i + 1) ≤ q * g i + e) : ∀ i ≤ n, g i ≤ q ^ i * g 0 + i * e := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have h1 := h i (by omega)
    have h2 := mul_le_mul_of_nonneg_left (ih (by omega)) hq0
    have h3 : q * (i * e) ≤ i * e := mul_le_of_le_one_left (by positivity) hq
    push_cast
    calc _ ≤ q * g i + e := h1
      _ ≤ q ^ (i + 1) * g 0 + (i + 1) * e := by
        rw [pow_succ]
        nlinarith

variable {β : ℝ} {μ : ProbabilityMeasure Level} {Ω₀ : Type} [MeasurableSpace Ω₀]
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {W₀ : ℝ≥0 → Ω₀ → ℝ} {X₀ : ℝ → Ω₀ → ℝ}

theorem beyond_top (C : Cited) (hβ : 0 < β) (hμ : IsParisiMeasure β μ) {Q : Level}
    (hQ : IsGreatest (μ : Measure Level).support Q) (hQ0 : 0 < (Q : ℝ))
    (M : Sph.Model β μ P₀ W₀ X₀) {t : ℝ} (hQt : (Q : ℝ) < t) (h1 : t ≤ 1) :
    ∫ ω, slopeU β μ t (X₀ t ω) ^ 2 ∂P₀ < t := by
  obtain ⟨htop, hrest⟩ := C.scalarIdentities β hβ μ hμ Q hQ
  obtain ⟨hsupp, -, hder⟩ := hrest Ω₀ P₀ W₀ X₀ M.brown M.measW M.solves
  obtain ⟨hQ1, hQ2⟩ := hsupp Q hQ.1
  have hT : ∀ s ∈ Set.Icc (Q : ℝ) 1, ∀ x, cdf μ s = 1 ∧ slopeU β μ s x = Real.tanh x :=
    fun s hs x => ⟨(htop s hs.1 hs.2).1, ((htop s hs.1 hs.2).2 x).2⟩
  -- the curvature is sech²
  have hV : ∀ s ∈ Set.Icc (Q : ℝ) 1, ∀ x, curveV β μ s x = sch x ^ 2 := fun s hs x => by
    have h2 : slopeU β μ s = Real.tanh := funext fun x => (hT s hs x).2
    rw [curveV, h2, (tanh_deriv x).deriv]
  let g : ℝ → ℝ := fun s => ∫ ω, ph (X₀ s ω) ∂P₀
  have hgV : ∀ s ∈ Set.Icc (Q : ℝ) 1, ∫ ω, curveV β μ s (X₀ s ω) ^ 2 ∂P₀ = g s := fun s hs =>
    integral_congr_ae (Eventually.of_forall fun ω => by
      simp only [hV s hs, ph]; ring)
  have hschc : Continuous sch := Real.continuous_cosh.inv₀ fun x => (Real.cosh_pos x).ne'
  have hphm : ∀ s, Measurable fun ω => ph (X₀ s ω) := fun s =>
    (hschc.pow 4).measurable.comp (M.measX s)
  have hphi : ∀ s, Integrable (fun ω => ph (X₀ s ω)) P₀ := fun s =>
    Integrable.of_bound (hphm s).aestronglyMeasurable 200
      (Eventually.of_forall fun ω => (ph_bounds _).1)
  have hg0 : ∀ s, 0 < g s := fun s => by
    refine (integral_pos_iff_support_of_nonneg (fun ω => (pow_pos (sch_pos _) 4).le) (hphi s)).mpr ?_
    have h2 : (Function.support fun ω => sch (X₀ s ω) ^ 4) = Set.univ :=
      Set.eq_univ_of_forall fun ω => (pow_pos (sch_pos _) 4).ne'
    rw [h2, measure_univ]
    exact one_pos
  -- one step
  obtain ⟨B₀, hB₀⟩ := step_expand C hβ hQ0.le hT M ph_deriv ph₁_deriv ph_bounds ph₂_lip
  set B := max B₀ 0
  have hB : 0 ≤ B := le_max_right _ _
  have hstep : ∀ s h : ℝ, (Q : ℝ) ≤ s → 0 ≤ h → s + h ≤ 1 →
      g (s + h) ≤ (1 - β ^ 2 / 2 * h) * g s + B * (h * Real.sqrt h) := fun s h hs hh hsh => by
    have h2 := (abs_le.mp (hB₀ s h hs hh hsh)).2
    have h3 := sech_drift C hβ hμ hQ M (hQ0.trans_le hs) hs (by linarith)
    have h4 : ∫ ω, (ph₂ (X₀ s ω) / 2 + Real.tanh (X₀ s ω) * ph₁ (X₀ s ω)) ∂P₀ =
        ∫ ω, (4 * (Real.cosh (X₀ s ω))⁻¹ ^ 4 - 6 * (Real.cosh (X₀ s ω))⁻¹ ^ 6) ∂P₀ := by
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      set x := X₀ s ω
      change ph₂ x / 2 + Real.tanh x * ph₁ x = 4 * sch x ^ 4 - 6 * sch x ^ 6
      unfold ph₂ ph₁
      calc _ = 8 * sch x ^ 4 - 10 * sch x ^ 6 - 4 * sch x ^ 4 * Real.tanh x ^ 2 := by ring
        _ = _ := by rw [tanh_sq]; ring
    rw [h4] at h2
    have h5 : ∫ ω, (Real.cosh (X₀ s ω))⁻¹ ^ 4 ∂P₀ = g s := rfl
    rw [h5] at h3
    have h6 : B₀ * (h * Real.sqrt h) ≤ B * (h * Real.sqrt h) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have h7 : h * (β ^ 2 * ∫ ω, (4 * (Real.cosh (X₀ s ω))⁻¹ ^ 4 -
        6 * (Real.cosh (X₀ s ω))⁻¹ ^ 6) ∂P₀) ≤ h * (β ^ 2 * (-(1 / 2) * g s)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (sq_nonneg β)) hh
    have h8 : ∫ ω, ph (X₀ (s + h) ω) ∂P₀ - ∫ ω, ph (X₀ s ω) ∂P₀ = g (s + h) - g s := rfl
    rw [h8] at h2
    nlinarith
  -- the decay
  have hdecay : ∀ s ∈ Set.Icc (Q : ℝ) 1, g s ≤ Real.exp (-(β ^ 2 / 2 * (s - Q))) * g Q :=
    fun s hs => by
      set a := β ^ 2 / 2
      set L := s - Q with hL
      have hL0 : 0 ≤ L := sub_nonneg.mpr hs.1
      have ha : 0 ≤ a := by positivity
      have hbound : ∀ᶠ n : ℕ in atTop, g s ≤ Real.exp (-(a * L)) * g Q +
          L * B * Real.sqrt (L / n) := by
        filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop ⌈a * L⌉₊] with n hn hn'
        have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        set h := L / n with hh
        have hh0 : 0 ≤ h := div_nonneg hL0 hn0.le
        have hnh : n * h = L := by rw [hh]; field_simp
        have hah : a * h ≤ 1 := by
          rw [hh, ← mul_div_assoc, div_le_one hn0]
          exact (Nat.le_ceil _).trans (by exact_mod_cast hn')
        have h2 := step_sum (g := fun i => g (Q + i * h)) (q := 1 - a * h)
          (e := B * (h * Real.sqrt h)) (by linarith) (by nlinarith) (by positivity) (n := n)
          (fun i hi => by
            have h3 : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
            have h4 := mul_le_mul_of_nonneg_right h3 hh0
            have h5 := hstep (Q + i * h) h (by nlinarith [mul_nonneg (Nat.cast_nonneg i : (0:ℝ) ≤ i) hh0])
              hh0 (by nlinarith [hs.2])
            have h6 : (Q : ℝ) + (i + 1 : ℕ) * h = Q + i * h + h := by push_cast; ring
            simp only [h6]
            exact h5) n le_rfl
        have h7 : (Q : ℝ) + n * h = s := by rw [hnh, hL]; ring
        have h8 : (Q : ℝ) + (0 : ℕ) * h = Q := by simp
        simp only [h7, h8] at h2
        refine h2.trans (add_le_add ?_ (le_of_eq ?_))
        · refine mul_le_mul_of_nonneg_right ?_ (hg0 Q).le
          calc (1 - a * h) ^ n ≤ Real.exp (-(a * h)) ^ n :=
                pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-(a * h))]) n
            _ = _ := by rw [← Real.exp_nat_mul, ← hnh]; ring_nf
        · calc _ = (n * h) * B * Real.sqrt h := by ring
            _ = _ := by rw [hnh]
      have hlim : Tendsto (fun n : ℕ => Real.exp (-(a * L)) * g Q + L * B * Real.sqrt (L / n)) atTop
          (𝓝 (Real.exp (-(a * L)) * g Q + L * B * Real.sqrt 0)) := by
        refine tendsto_const_nhds.add (tendsto_const_nhds.mul ?_)
        exact (Real.continuous_sqrt.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat L)
      rw [Real.sqrt_zero, mul_zero, add_zero] at hlim
      exact ge_of_tendsto hlim hbound
  -- the derivative of the second moment is below one beyond the top
  let Γ : ℝ → ℝ := fun s => ∫ ω, slopeU β μ s (X₀ s ω) ^ 2 ∂P₀
  have hQ01 : (Q : ℝ) ∈ Set.Icc (Q : ℝ) 1 := ⟨le_rfl, Q.2.2⟩
  have hgQ : β ^ 2 * g Q ≤ 1 := by rw [← hgV Q hQ01]; exact hQ2
  have hslope : ∀ s ∈ Set.Ioc (Q : ℝ) 1, β ^ 2 * g s < 1 := fun s hs => by
    have h2 := hdecay s ⟨hs.1.le, hs.2⟩
    have h3 : Real.exp (-(β ^ 2 / 2 * (s - Q))) < 1 := by
      rw [Real.exp_lt_one_iff]
      have := mul_pos (show 0 < β ^ 2 / 2 by positivity) (sub_pos.mpr hs.1)
      linarith
    have h4 : Real.exp (-(β ^ 2 / 2 * (s - Q))) * g Q < g Q := mul_lt_of_lt_one_left (hg0 Q) h3
    have h5 := mul_lt_mul_of_pos_left (h2.trans_lt h4) (show 0 < β ^ 2 by positivity)
    linarith
  have hanti : StrictAntiOn (fun s => Γ s - s) (Set.Icc (Q : ℝ) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ?_ fun s hs => ?_
    · intro s hs
      have h2 := (hder s ⟨hQ0.le.trans hs.1, hs.2⟩).continuousWithinAt
      exact (h2.mono (Set.Icc_subset_Icc_left hQ0.le)).sub continuousWithinAt_id
    · rw [interior_Icc] at hs
      have hs' : s ∈ Set.Icc (Q : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
      have h2 := (hder s ⟨hQ0.le.trans hs.1.le, hs.2.le⟩).hasDerivAt
        (Icc_mem_nhds (hQ0.trans hs.1) hs.2)
      rw [hgV s hs'] at h2
      have h3 := h2.sub (hasDerivAt_id s)
      rw [show deriv (fun s => Γ s - s) s = β ^ 2 * g s - 1 from h3.deriv]
      linarith [hslope s ⟨hs.1, hs.2.le⟩]
  have h2 := hanti hQ01 ⟨hQt.le, h1⟩ hQt
  have h3 : Γ Q = Q := hQ1
  simp only [h3, sub_self] at h2
  change Γ t < t
  linarith

end SpinGlass.Cav
