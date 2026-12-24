-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.GapHeat
public import SpinGlass.Proofs.GapUni

/-! The second moment is concave beyond the last level. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass.Gap

/-- Change of variable to a standard Gaussian. -/
theorem integral_std {w : ℝ} (hw : 0 ≤ w) (F : ℝ → ℝ) (hF : Continuous F) :
    ∫ z, F z ∂gaussianReal 0 w.toNNReal = ∫ z, F (Real.sqrt w * z) ∂gaussianReal 0 1 := by
  have h1 : (gaussianReal 0 1).map (fun z => Real.sqrt w * z) = gaussianReal 0 w.toNNReal := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      simp [Real.sq_sqrt hw, Real.coe_toNNReal w hw]
  rw [← h1, integral_map (by fun_prop) hF.aestronglyMeasurable]

theorem tanh_cont : Continuous Real.tanh := by
  have h : Real.tanh = fun y => Real.sinh y / Real.cosh y :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [h]
  exact Real.continuous_sinh.div Real.continuous_cosh fun y => (Real.cosh_pos y).ne'

theorem exp_lcosh (x : ℝ) : Real.exp (1 * lcosh x) = 2 * Real.cosh x := by
  rw [one_mul, lcosh, Real.exp_log (by have := Real.cosh_pos x; positivity)]

/-- `1 - tanh²` after a step with exponent one. -/
theorem tilt_sech {w : ℝ} (hw : 0 ≤ w) (x : ℝ) :
    1 - tilt 1 w lcosh (fun y => Real.tanh y ^ 2) x = Real.exp (-(w / 2)) * (Real.cosh x)⁻¹ *
      ∫ z, (Real.cosh (x + Real.sqrt w * z))⁻¹ ∂gaussianReal 0 1 := by
  have hc : ∀ y, Real.cosh y ≠ 0 := fun y => (Real.cosh_pos y).ne'
  have h1 : Continuous fun y => Real.tanh y ^ 2 := tanh_cont.pow 2
  have h2 := tilt_linear 1 w lcosh_lip (g := fun _ => 1) continuous_const (C := 1) (by simp) h1
    (D := 1) (fun y => by
      rw [abs_pow, sq_le_one_iff₀ (abs_nonneg _)]
      exact (Real.abs_tanh_lt_one y).le) 1 (-1) x
  rw [tilt_const 1 w lcosh_lip] at h2
  have h3 : (fun y => 1 * (1 : ℝ) + -1 * Real.tanh y ^ 2) = fun y => (Real.cosh y)⁻¹ ^ 2 := by
    funext y
    rw [Real.tanh_eq_sinh_div_cosh]
    have := hc y
    field_simp
    linarith [Real.cosh_sq y]
  rw [h3] at h2
  have h4 : 1 - tilt 1 w lcosh (fun y => Real.tanh y ^ 2) x =
      tilt 1 w lcosh (fun y => (Real.cosh y)⁻¹ ^ 2) x := by rw [h2]; ring
  rw [h4, tilt]
  have h5 : ∫ z, Real.exp (1 * lcosh (x + z)) ∂gaussianReal 0 w.toNNReal =
      2 * Real.cosh x * Real.exp (w / 2) := by
    rw [← exp_hopf one_ne_zero w lcosh_lip x, hopf_one_lcosh hw, one_mul, Real.exp_add,
      ← exp_lcosh x, one_mul]
  have h6 : ∀ z, Real.exp (1 * lcosh (x + z)) * (Real.cosh (x + z))⁻¹ ^ 2 =
      2 * (Real.cosh (x + z))⁻¹ := fun z => by
    rw [exp_lcosh]; have := hc (x + z); field_simp
  rw [h5]
  simp only [h6]
  rw [integral_const_mul, integral_std hw (fun z => (Real.cosh (x + z))⁻¹)
    ((Real.continuous_cosh.comp (continuous_const.add continuous_id)).inv₀ fun z => hc _),
    Real.exp_neg]
  have h7 := hc x
  have h8 := (Real.exp_pos (w / 2)).ne'
  field_simp

theorem gam_concave {l : Levels} (hl : Ok 0 0 l) :
    ConcaveOn ℝ (Ici (top 0 l)) fun V => gam 0 l V 0 := by
  obtain ⟨ρ, hρ, -, hcar⟩ := carry_uni hl
  have hconv := heat_convex hρ
  set S : ℝ → ℝ := fun w => Real.exp (-(w / 2)) *
    ∫ x, ∫ z, (Real.cosh (x + Real.sqrt w * z))⁻¹ ∂gaussianReal 0 1 ∂ρ with hS
  have hg : Continuous fun y => Real.tanh y ^ 2 := tanh_cont.pow 2
  have hgb : ∀ y, |Real.tanh y ^ 2| ≤ 1 := fun y => by
    rw [abs_pow, sq_le_one_iff₀ (abs_nonneg _)]
    exact (Real.abs_tanh_lt_one y).le
  have key : ∀ V ∈ Ici (top 0 l), gam 0 l V 0 = 1 - S (V - top 0 l) := fun V hV => by
    have hw : 0 ≤ V - top 0 l := sub_nonneg.mpr hV
    have ht := tilt_bounded 1 (V - top 0 l) lcosh_lip hg hgb
    have h1 := carry_affine lcosh_lip (hl.nonneg le_rfl) 0 ht.1 ht.2 1 1 0
    have h2 := hcar (fun y => 1 - 1 * tilt 1 (V - top 0 l) lcosh (fun y => Real.tanh y ^ 2) y) 2
      (continuous_const.sub (continuous_const.mul ht.1)) (fun y => by
        have := abs_le.mp (ht.2 y)
        rw [abs_le]; constructor <;> linarith)
    rw [h1] at h2
    have h3 : ∀ x, (1 - 1 * tilt 1 (V - top 0 l) lcosh (fun y => Real.tanh y ^ 2) x) *
        Real.cosh x = Real.exp (-((V - top 0 l) / 2)) *
          ∫ z, (Real.cosh (x + Real.sqrt (V - top 0 l) * z))⁻¹ ∂gaussianReal 0 1 := fun x => by
      rw [one_mul, tilt_sech hw]
      have := (Real.cosh_pos x).ne'
      field_simp
    simp only [h3] at h2
    rw [integral_const_mul] at h2
    rw [gam_beyond hl hV]
    simp only [hS]
    linarith
  refine ⟨convex_Ici _, fun x hx y hy i j hi hj hij => ?_⟩
  have hz : i • x + j • y ∈ Ici (top 0 l) := convex_Ici _ hx hy hi hj hij
  have h1 := hconv.2 (x := x - top 0 l) (mem_Ici.mpr (sub_nonneg.mpr hx)) (y := y - top 0 l)
    (mem_Ici.mpr (sub_nonneg.mpr hy)) hi hj hij
  simp only [key _ hx, key _ hy, key _ hz]
  simp only [smul_eq_mul] at h1 ⊢
  rw [show i * (x - top 0 l) + j * (y - top 0 l) = i * x + j * y - top 0 l by
    linear_combination (-(top 0 l)) * hij] at h1
  simp only [hS] at h1 ⊢
  nlinarith

end SpinGlass.Gap
