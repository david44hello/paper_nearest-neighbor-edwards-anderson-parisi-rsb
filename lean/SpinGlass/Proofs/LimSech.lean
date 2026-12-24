-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.SphModel

/-! The drift of the fourth power of sech beyond the top of the support. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Cav

variable {β : ℝ} {μ : ProbabilityMeasure Level} {Ω₀ : Type} [MeasurableSpace Ω₀]
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {W₀ : ℝ≥0 → Ω₀ → ℝ} {X₀ : ℝ → Ω₀ → ℝ}

private theorem sech_deriv (x : ℝ) :
    HasDerivAt (fun x => (Real.cosh x)⁻¹) (-((Real.cosh x)⁻¹ * Real.tanh x)) x := by
  refine ((Real.hasDerivAt_cosh x).fun_inv (Real.cosh_pos x).ne').congr_deriv ?_
  have h0 := (Real.cosh_pos x).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp

private theorem tanh_deriv' (x : ℝ) : HasDerivAt Real.tanh ((Real.cosh x)⁻¹ ^ 2) x := by
  have he : (fun y => Real.sinh y / Real.cosh y) = Real.tanh :=
    funext fun y => (Real.tanh_eq_sinh_div_cosh y).symm
  rw [← he]
  refine (HasDerivAt.fun_div (Real.hasDerivAt_sinh x) (Real.hasDerivAt_cosh x)
    (Real.cosh_pos x).ne').congr_deriv ?_
  rw [show Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 by
    nlinarith [Real.cosh_sq x], inv_pow, one_div]

private theorem tanh_sq' (x : ℝ) : Real.tanh x ^ 2 = 1 - (Real.cosh x)⁻¹ ^ 2 := by
  have h0 := (Real.cosh_pos x).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp
  linarith [Real.cosh_sq x]

private theorem gone_deriv (x : ℝ) :
    HasDerivAt (fun x => -3 * (Real.cosh x)⁻¹ ^ 3 * Real.tanh x)
      (9 * (Real.cosh x)⁻¹ ^ 3 - 12 * (Real.cosh x)⁻¹ ^ 5) x := by
  refine ((((sech_deriv x).fun_pow 3).const_mul (-3)).fun_mul (tanh_deriv' x)).congr_deriv ?_
  have h := tanh_sq' x
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, Nat.reduceSub]
  linear_combination 9 * (Real.cosh x)⁻¹ ^ 3 * h

/-- The analytic core: one integration by parts. -/
private theorem parts {U p : ℝ → ℝ} {c L : ℝ} (hc : 0 < c) (hL : 0 ≤ L)
    (hU : ContDiff ℝ 2 U) (hs : ∀ x, |deriv U x| ≤ L * |x|) (ht : ∀ x, 0 ≤ Real.tanh x * deriv U x)
    (hp : ∀ x, p x = c * Real.cosh x * Real.exp (-U x)) (hi : Integrable p) :
    ∫ x, (4 * (Real.cosh x)⁻¹ ^ 4 - 6 * (Real.cosh x)⁻¹ ^ 6) * p x ≤
      -(1 / 2) * ∫ x, (Real.cosh x)⁻¹ ^ 4 * p x := by
  set S : ℝ → ℝ := fun x => (Real.cosh x)⁻¹ with hS
  have S0 : ∀ x, 0 < S x := fun x => inv_pos.2 (Real.cosh_pos x)
  have S1 : ∀ x, S x ≤ 1 := fun x => inv_le_one_of_one_le₀ (Real.one_le_cosh x)
  have cS : Continuous S := Real.continuous_cosh.inv₀ fun x => (Real.cosh_pos x).ne'
  have cT : Continuous Real.tanh :=
    continuous_iff_continuousAt.2 fun x => (tanh_deriv' x).continuousAt
  have T1 : ∀ x, |Real.tanh x| ≤ 1 := fun x => (Real.abs_tanh_lt_one x).le
  have cU : Continuous U := hU.continuous
  have cU' : Continuous (deriv U) := hU.continuous_deriv one_le_two
  have dU : ∀ x, HasDerivAt U (deriv U x) x := fun x =>
    (hU.differentiable two_ne_zero x).hasDerivAt
  have p0 : ∀ x, 0 ≤ p x := fun x => by rw [hp]; have := Real.cosh_pos x; positivity
  set k : ℝ → ℝ := fun x => Real.exp (-U x) with hk
  have ck : Continuous k := Real.continuous_exp.comp cU.neg
  have hkp : ∀ x, k x = c⁻¹ * (S x * p x) := fun x => by
    have := (Real.cosh_pos x).ne'
    simp only [hk, hS, hp]
    field_simp
  -- bounded functions against `p`
  have bd : ∀ (f : ℝ → ℝ) (B : ℝ), Continuous f → (∀ x, |f x| ≤ B) →
      Integrable (fun x => f x * p x) := fun f B hf hB =>
    hi.bdd_mul (c := B) hf.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hB x)
  have Sn : ∀ (nn : ℕ) x, |S x ^ nn| ≤ 1 := fun nn x => by
    rw [abs_of_nonneg (pow_nonneg (S0 x).le _)]; exact pow_le_one₀ (S0 x).le (S1 x)
  have xS : ∀ x, |x| * S x ≤ 1 := fun x => by
    have h1 : |x| ≤ Real.cosh x := by
      rw [← Real.cosh_abs x]
      exact (Real.self_le_sinh_iff.2 (abs_nonneg x)).trans (Real.sinh_lt_cosh _).le
    rw [hS]
    exact (div_le_one (Real.cosh_pos x)).2 h1
  set g1 : ℝ → ℝ := fun x => -3 * S x ^ 3 * Real.tanh x with hg1
  set g2 : ℝ → ℝ := fun x => 9 * S x ^ 3 - 12 * S x ^ 5 with hg2
  have i1 : Integrable (fun x => k x * g2 x) := by
    refine ((bd (fun x => c⁻¹ * (S x * g2 x)) (c⁻¹ * 21) (by fun_prop) fun x => ?_).congr
      (Eventually.of_forall fun x => ?_))
    · rw [abs_mul, abs_of_pos (inv_pos.2 hc), abs_mul, abs_of_pos (S0 x)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hc).le
      have h1 : |g2 x| ≤ 21 := by
        have h3 := abs_le.1 (Sn 3 x); have h5 := abs_le.1 (Sn 5 x)
        have h30 := pow_nonneg (S0 x).le 3; have h50 := pow_nonneg (S0 x).le 5
        rw [abs_le]; constructor <;> simp only [hg2] <;> linarith [h3.1, h3.2, h5.1, h5.2]
      calc S x * |g2 x| ≤ 1 * 21 := mul_le_mul (S1 x) h1 (abs_nonneg _) zero_le_one
        _ = 21 := one_mul _
    · simp only [hkp]; ring
  have gb : ∀ x, |g1 x| ≤ 3 := fun x => by
    simp only [hg1]
    rw [abs_mul, abs_mul]
    have := mul_le_mul (Sn 3 x) (T1 x) (abs_nonneg _) zero_le_one
    rw [show |(-3 : ℝ)| = 3 by norm_num]
    linarith
  have i2 : Integrable (fun x => k x * g1 x) := by
    refine ((bd (fun x => c⁻¹ * (S x * g1 x)) (c⁻¹ * 3) (by fun_prop) fun x => ?_).congr
      (Eventually.of_forall fun x => ?_))
    · rw [abs_mul, abs_of_pos (inv_pos.2 hc), abs_mul, abs_of_pos (S0 x)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hc).le
      calc S x * |g1 x| ≤ 1 * 3 := mul_le_mul (S1 x) (gb x) (abs_nonneg _) zero_le_one
        _ = 3 := one_mul _
    · simp only [hkp]; ring
  have i3 : Integrable (fun x => -deriv U x * k x * g1 x) := by
    refine ((bd (fun x => c⁻¹ * (-deriv U x * S x * g1 x)) (c⁻¹ * (L * 3)) (by fun_prop)
      fun x => ?_).congr (Eventually.of_forall fun x => ?_))
    · rw [abs_mul, abs_of_pos (inv_pos.2 hc), abs_mul, abs_mul, abs_neg, abs_of_pos (S0 x)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hc).le
      refine mul_le_mul ?_ (gb x) (abs_nonneg _) hL
      calc |deriv U x| * S x ≤ L * |x| * S x := mul_le_mul_of_nonneg_right (hs x) (S0 x).le
        _ = L * (|x| * S x) := by ring
        _ ≤ L * 1 := mul_le_mul_of_nonneg_left (xS x) hL
        _ = L := mul_one L
    · simp only [hkp]; ring
  have key : ∫ x, k x * g2 x = -∫ x, -deriv U x * k x * g1 x :=
    integral_mul_deriv_eq_deriv_mul_of_integrable (u := k) (v := g1)
      (u' := fun x => -deriv U x * k x) (v' := g2)
      (fun x _ => (dU x).fun_neg.exp.congr_deriv (by simp only [hk]; ring))
      (fun x _ => gone_deriv x) i1 i3 i2
  have hle : ∫ x, k x * g2 x ≤ 0 := by
    rw [key, neg_nonpos]
    refine integral_nonneg fun x => ?_
    have h1 : -deriv U x * k x * g1 x = 3 * S x ^ 3 * k x * (Real.tanh x * deriv U x) := by
      simp only [hg1]; ring
    simp only [Pi.zero_apply]
    rw [h1]
    have := S0 x
    have h2 : 0 < k x := Real.exp_pos _
    exact mul_nonneg (by positivity) (ht x)
  have j4 := bd (fun x => S x ^ 4) 1 (by fun_prop) (Sn 4)
  have j6 := bd (fun x => S x ^ 6) 1 (by fun_prop) (Sn 6)
  have j46 : Integrable (fun x => (4 * S x ^ 4 - 6 * S x ^ 6) * p x) :=
    ((j4.const_mul 4).sub (j6.const_mul 6)).congr (Eventually.of_forall fun x => by
      simp only [Pi.sub_apply]; ring)
  have hsum : (∫ x, (4 * S x ^ 4 - 6 * S x ^ 6) * p x) + 1 / 2 * ∫ x, S x ^ 4 * p x =
      c / 2 * ∫ x, k x * g2 x := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add j46 (j4.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have := hc.ne'
    simp only [hkp, hg2]
    field_simp
    ring
  have := mul_nonpos_of_nonneg_of_nonpos (half_pos hc).le hle
  simp only [hS] at hsum
  linarith

theorem sech_drift (C : Cited) (hβ : 0 < β) (hμ : IsParisiMeasure β μ) {Q : Level}
    (hQ : IsGreatest (μ : Measure Level).support Q) (M : Sph.Model β μ P₀ W₀ X₀) {t : ℝ}
    (h0 : 0 < t) (hQt : (Q : ℝ) ≤ t) (h1 : t ≤ 1) :
    ∫ ω, (4 * (Real.cosh (X₀ t ω))⁻¹ ^ 4 - 6 * (Real.cosh (X₀ t ω))⁻¹ ^ 6) ∂P₀ ≤
      -(1 / 2) * ∫ ω, (Real.cosh (X₀ t ω))⁻¹ ^ 4 ∂P₀ := by
  obtain ⟨hcdf, hPhi⟩ := (C.scalarIdentities β hβ μ hμ Q hQ).1 t hQt h1
  obtain ⟨p, hps, hp0, hlaw, hU⟩ := C.forwardDensity β hβ μ t h0 h1 Ω₀ P₀ W₀ X₀ M.brown M.solves
  set U : ℝ → ℝ := fun x => cdf μ t * Phi β μ t x - Real.log (p x) with hUd
  obtain ⟨hUs, hUe, hU2, -⟩ := hU U fun x => rfl
  have hU2s : ContDiff ℝ 2 U := hUs.of_le (by
    change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
    exact_mod_cast le_top)
  have dU : ∀ x, HasDerivAt U (deriv U x) x := fun x =>
    (hU2s.differentiable two_ne_zero x).hasDerivAt
  have ddU : ∀ x, HasDerivAt (deriv U) (iteratedDeriv 2 U x) x := fun x => by
    have h2 : ContDiff ℝ 1 (deriv U) := by
      have h3 : ContDiff ℝ (1 + 1) U := by norm_num; exact hU2s
      exact (contDiff_succ_iff_deriv.1 h3).2.2
    have := (h2.differentiable one_ne_zero x).hasDerivAt
    rwa [iteratedDeriv_succ, iteratedDeriv_one]
  have hodd : deriv U 0 = 0 := by
    have h2 : deriv (fun x => U (-x)) 0 = -deriv U (-0) := deriv_comp_neg U 0
    rw [show (fun x => U (-x)) = U from funext hUe, neg_zero] at h2
    linarith
  have hlam : 0 < 1 / (β ^ 2 * t) := by positivity
  set L := 1 / (β ^ 2 * t) + cdf μ t with hLd
  have hL : 0 ≤ L := by rw [hLd, hcdf]; positivity
  have hs : ∀ x, |deriv U x| ≤ L * |x| := fun x => by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ) (f := deriv U)
      (f' := iteratedDeriv 2 U) (C := L) (x := 0) (y := x)
      (fun x _ => (ddU x).hasDerivWithinAt)
      (fun x _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hlam.le.trans (hU2 x).1)]; exact (hU2 x).2)
      convex_univ (Set.mem_univ _) (Set.mem_univ _)
    simpa [Real.norm_eq_abs, hodd] using h
  have hmono : Monotone (deriv U) :=
    monotone_of_deriv_nonneg (fun x => (ddU x).differentiableAt) fun x => by
      rw [(ddU x).deriv]; exact hlam.le.trans (hU2 x).1
  have hsign : ∀ x, 0 ≤ Real.tanh x * deriv U x := fun x => by
    rcases le_total 0 x with hx | hx
    · have h2 := hmono hx
      rw [hodd] at h2
      refine mul_nonneg ?_ h2
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonneg (Real.sinh_nonneg_iff.2 hx) (Real.cosh_pos x).le
    · have h2 := hmono hx
      rw [hodd] at h2
      refine mul_nonneg_of_nonpos_of_nonpos ?_ h2
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonpos_of_nonpos_of_nonneg (Real.sinh_nonpos_iff.2 hx) (Real.cosh_pos x).le
  set c := 2 * Real.exp (β ^ 2 * (1 - t) / 2) with hc
  have hpU : ∀ x, p x = c * Real.cosh x * Real.exp (-U x) := fun x => by
    simp only [hUd]
    rw [hcdf, (hPhi x).1, one_mul, neg_sub, Real.exp_sub, Real.exp_log (hp0 x), Real.exp_add,
      Real.exp_log (by have := Real.cosh_pos x; positivity), hc]
    have := Real.cosh_pos x
    have h3 := Real.exp_pos (β ^ 2 * (1 - t) / 2)
    field_simp
  have cp : Continuous p := hps.continuous
  have hi : Integrable p := by
    refine ⟨cp.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => (hp0 x).le)]
    have h2 : (P₀.map (X₀ t)) Set.univ = ∫⁻ x, ENNReal.ofReal (p x) := by
      rw [hlaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [← h2, Measure.map_apply (M.measX t) MeasurableSet.univ]
    simp
  have hE : ∀ f : ℝ → ℝ, Continuous f → ∫ ω, f (X₀ t ω) ∂P₀ = ∫ x, f x * p x := fun f hf => by
    rw [← integral_map (M.measX t).aemeasurable hf.aestronglyMeasurable, hlaw,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [ENNReal.toReal_ofReal (hp0 x).le, smul_eq_mul]
    exact mul_comm _ _
  have cS : Continuous fun x => (Real.cosh x)⁻¹ :=
    Real.continuous_cosh.inv₀ fun x => (Real.cosh_pos x).ne'
  rw [hE (fun x => 4 * (Real.cosh x)⁻¹ ^ 4 - 6 * (Real.cosh x)⁻¹ ^ 6) (by fun_prop),
    hE (fun x => (Real.cosh x)⁻¹ ^ 4) (by fun_prop)]
  exact parts (by positivity) hL hU2s hs hsign hpU hi

end SpinGlass.Cav
