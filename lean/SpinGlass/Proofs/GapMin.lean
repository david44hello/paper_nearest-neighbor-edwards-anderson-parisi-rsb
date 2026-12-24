-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimStep
public import SpinGlass.Proofs.GapDefs

/-! A field with the right induced spin law is a minimizer. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass.Gap

variable {k : ℕ}

/-- The conditional mean of a real function `g` of the terminal position. -/
def lift (f g : Vec k → ℝ) : Mat k → Grid k → Vec k → ℝ
  | _, [] => g
  | p, (a, q) :: l => tiltStep a ((2 : ℝ) • (q - p)) (Grid.recursion f q l) (lift f g q l)

private lemma isProbabilityMeasure_gauss (Q : Mat k) : IsProbabilityMeasure (gauss Q) := by
  have h0 : LipW (0 : ℝ) (fun _ : Vec k => (0 : ℝ)) := fun _ _ => by simp
  have h1 := logStep_add_const (le_refl (0 : ℝ)) Q h0 1 0
  rw [logStep, if_pos rfl, logStep, if_pos rfl] at h1
  simp only [zero_add, integral_const, smul_eq_mul, mul_one, integral_zero] at h1
  have h2 : (gauss Q Set.univ).toReal = 1 := by
    simp only [mul_zero, zero_add, Measure.real] at h1
    exact h1
  refine ⟨?_⟩
  have hne : gauss Q Set.univ ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.toReal_top] at h2
    norm_num at h2
  rw [← ENNReal.ofReal_toReal hne, h2, ENNReal.ofReal_one]

private lemma lipW_continuous {R : ℝ} {f : Vec k → ℝ} (hf : LipW R f) : Continuous f := by
  refine Metric.continuous_iff.mpr fun x ε hε => ?_
  refine ⟨ε / (|R| + 1), by positivity, fun y hy => ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hy
  calc |f y - f x| ≤ R * ‖y - x‖ := hf y x
    _ ≤ |R| * ‖y - x‖ := mul_le_mul_of_nonneg_right (le_abs_self R) (norm_nonneg _)
    _ ≤ (|R| + 1) * ‖y - x‖ := by nlinarith [norm_nonneg (y - x)]
    _ < (|R| + 1) * (ε / (|R| + 1)) := mul_lt_mul_of_pos_left hy (by positivity)
    _ = ε := by rw [mul_comm]; exact div_mul_cancel₀ ε (by positivity)

private lemma integral_pos_of_pos {μ : Measure (Vec k)} [IsProbabilityMeasure μ]
    {h : Vec k → ℝ} (hpos : ∀ z, 0 < h z) (hint : Integrable h μ) :
    0 < ∫ z, h z ∂μ := by
  rw [integral_pos_iff_support_of_nonneg (fun z => (hpos z).le) hint]
  have hsupp : Function.support h = Set.univ := by
    ext z; simp [(hpos z).ne']
  rw [hsupp, measure_univ]
  exact zero_lt_one

private lemma integral_exp_pos {R : ℝ} {f : Vec k → ℝ} (hf : LipW R f)
    (a : ℝ) (Q : Mat k) (x : Vec k) :
    0 < ∫ z, Real.exp (a * f (x + z)) ∂gauss Q := by
  haveI : IsProbabilityMeasure (gauss Q) := isProbabilityMeasure_gauss Q
  exact integral_pos_of_pos (fun _ => Real.exp_pos _) (hf.integrable_exp a Q x)

private lemma integrable_exp_mul {R C : ℝ} {f g : Vec k → ℝ} (hf : LipW R f)
    (hg : Continuous g) (hb : ∀ x, |g x| ≤ C) (a : ℝ) (Q : Mat k) (x : Vec k) :
    Integrable (fun z => Real.exp (a * f (x + z)) * g (x + z)) (gauss Q) := by
  refine ((hf.integrable_exp a Q x).const_mul C).mono' ?_ (Eventually.of_forall fun z => ?_)
  · exact ((Real.continuous_exp.comp (continuous_const.mul
      ((lipW_continuous hf).comp (continuous_const.add continuous_id)))).mul
      (hg.comp (continuous_const.add continuous_id))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm C]
    exact mul_le_mul_of_nonneg_left (hb (x + z)) (Real.exp_pos _).le

/-- The step at `f'` lies above its tangent at `f`. -/
theorem logStep_tangent {R C a : ℝ} (ha : 0 ≤ a) (Q : Mat k) {f f' g : Vec k → ℝ}
    (hf : LipW R f) (hf' : LipW R f') (hg : Continuous g) (hb : ∀ x, |g x| ≤ C)
    (h : ∀ x, f x + g x ≤ f' x) (x : Vec k) :
    logStep a Q f x + tiltStep a Q f g x ≤ logStep a Q f' x := by
  haveI : IsProbabilityMeasure (gauss Q) := isProbabilityMeasure_gauss Q
  by_cases ha0 : a = 0
  · subst ha0
    rw [logStep, if_pos rfl, logStep, if_pos rfl, tiltStep]
    simp only [zero_mul, Real.exp_zero, smul_eq_mul, one_mul, integral_const,
      Measure.real, measure_univ, ENNReal.toReal_one, inv_one]
    have hg_int : Integrable (fun z => g (x + z)) (gauss Q) :=
      Integrable.of_bound
        (hg.comp (continuous_const.add continuous_id)).aestronglyMeasurable C
        (Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hb (x + z))
    rw [← integral_add (hf.integrable Q x) hg_int]
    exact integral_mono ((hf.integrable Q x).add hg_int) (hf'.integrable Q x) fun z => h (x + z)
  · have hE := hf.integrable_exp a Q x
    have hE' := hf'.integrable_exp a Q x
    have hEg := integrable_exp_mul hf hg hb a Q x
    set D : ℝ := ∫ z, Real.exp (a * f (x + z)) ∂gauss Q with hD_def
    have hD : 0 < D := integral_exp_pos hf a Q x
    set t : ℝ := tiltStep a Q f g x
    have htD : D * t = ∫ z, Real.exp (a * f (x + z)) * g (x + z) ∂gauss Q := by
      simp only [t, tiltStep, smul_eq_mul, ← hD_def]
      exact mul_inv_cancel_left₀ hD.ne' _
    have hL_int : Integrable (fun z => Real.exp (a * t) *
        ((1 - a * t) * Real.exp (a * f (x + z)) +
          a * (Real.exp (a * f (x + z)) * g (x + z)))) (gauss Q) :=
      ((hE.const_mul (1 - a * t)).add (hEg.const_mul a)).const_mul (Real.exp (a * t))
    have hL_eq : (∫ z, Real.exp (a * t) *
        ((1 - a * t) * Real.exp (a * f (x + z)) +
          a * (Real.exp (a * f (x + z)) * g (x + z))) ∂gauss Q) =
        Real.exp (a * t) * D := by
      rw [integral_const_mul, integral_add (hE.const_mul _) (hEg.const_mul _),
        integral_const_mul, integral_const_mul, ← hD_def, ← htD]
      ring
    have hL_le : ∀ z, Real.exp (a * t) *
        ((1 - a * t) * Real.exp (a * f (x + z)) +
          a * (Real.exp (a * f (x + z)) * g (x + z))) ≤ Real.exp (a * f' (x + z)) := by
      intro z
      have h1 : 1 + a * (g (x + z) - t) ≤ Real.exp (a * (g (x + z) - t)) := by
        linarith [Real.add_one_le_exp (a * (g (x + z) - t))]
      calc Real.exp (a * t) *
            ((1 - a * t) * Real.exp (a * f (x + z)) +
              a * (Real.exp (a * f (x + z)) * g (x + z)))
          = (Real.exp (a * t) * Real.exp (a * f (x + z))) * (1 + a * (g (x + z) - t)) := by ring
        _ ≤ (Real.exp (a * t) * Real.exp (a * f (x + z))) * Real.exp (a * (g (x + z) - t)) :=
            mul_le_mul_of_nonneg_left h1 (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
        _ = Real.exp (a * (f (x + z) + g (x + z))) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1; ring
        _ ≤ Real.exp (a * f' (x + z)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h (x + z)) ha)
    have hInt : Real.exp (a * t) * D ≤ ∫ z, Real.exp (a * f' (x + z)) ∂gauss Q := by
      rw [← hL_eq]
      exact integral_mono hL_int hE' hL_le
    have hLog : a * t + Real.log D ≤ Real.log (∫ z, Real.exp (a * f' (x + z)) ∂gauss Q) := by
      have := Real.log_le_log (mul_pos (Real.exp_pos _) hD) hInt
      rwa [Real.log_mul (Real.exp_pos _).ne' hD.ne', Real.log_exp] at this
    rw [logStep, if_neg ha0, logStep, if_neg ha0, ← hD_def]
    have hmul := mul_le_mul_of_nonneg_left hLog (inv_nonneg.mpr ha)
    have hEq : a⁻¹ * (a * t + Real.log D) = a⁻¹ * Real.log D + t := by
      rw [mul_add, inv_mul_cancel_left₀ ha0, add_comm]
    linarith

private lemma continuous_integral_exp_mul {R C a : ℝ} (Q : Mat k) {f g : Vec k → ℝ}
    (hf : LipW R f) (hg : Continuous g) (hb : ∀ x, |g x| ≤ C) :
    Continuous (fun x => ∫ z, Real.exp (a * f (x + z)) * g (x + z) ∂gauss Q) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  have hbound_int :
      Integrable (fun z => (C * Real.exp (|a| * |R|)) * Real.exp (a * f (x₀ + z))) (gauss Q) :=
    (hf.integrable_exp a Q x₀).const_mul (C * Real.exp (|a| * |R|))
  refine continuousAt_of_dominated ?_ ?_ hbound_int ?_
  · exact Eventually.of_forall fun x =>
      ((Real.continuous_exp.comp (continuous_const.mul
        ((lipW_continuous hf).comp (continuous_const.add continuous_id)))).mul
        (hg.comp (continuous_const.add continuous_id))).aestronglyMeasurable
  · refine eventually_of_mem (Metric.ball_mem_nhds x₀ zero_lt_one) fun x hx =>
      Eventually.of_forall fun z => ?_
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hdiff : |f (x + z) - f (x₀ + z)| ≤ |R| := by
      calc |f (x + z) - f (x₀ + z)|
          ≤ R * ‖(x + z) - (x₀ + z)‖ := hf (x + z) (x₀ + z)
        _ = R * ‖x - x₀‖ := by rw [add_sub_add_right_eq_sub]
        _ ≤ |R| * ‖x - x₀‖ := mul_le_mul_of_nonneg_right (le_abs_self R) (norm_nonneg _)
        _ ≤ |R| * 1 := mul_le_mul_of_nonneg_left hx.le (abs_nonneg R)
        _ = |R| := mul_one _
    have hexp : Real.exp (a * f (x + z)) ≤
        Real.exp (|a| * |R|) * Real.exp (a * f (x₀ + z)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : a * (f (x + z) - f (x₀ + z)) ≤ |a| * |R| :=
        calc a * (f (x + z) - f (x₀ + z))
            ≤ |a * (f (x + z) - f (x₀ + z))| := le_abs_self _
          _ = |a| * |f (x + z) - f (x₀ + z)| := abs_mul _ _
          _ ≤ |a| * |R| := mul_le_mul_of_nonneg_left hdiff (abs_nonneg a)
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (a * f (x + z)) * |g (x + z)|
        ≤ (Real.exp (|a| * |R|) * Real.exp (a * f (x₀ + z))) * C :=
          mul_le_mul hexp (hb (x + z)) (abs_nonneg _) (by positivity)
      _ = (C * Real.exp (|a| * |R|)) * Real.exp (a * f (x₀ + z)) := by ring
  · exact Eventually.of_forall fun z =>
      ((Real.continuous_exp.comp (continuous_const.mul
        ((lipW_continuous hf).comp (continuous_id.add continuous_const)))).mul
        (hg.comp (continuous_id.add continuous_const))).continuousAt

private lemma tiltStep_continuous_and_bounded {R C a : ℝ} (Q : Mat k)
    {f g : Vec k → ℝ} (hf : LipW R f) (hg : Continuous g) (hb : ∀ x, |g x| ≤ C) :
    Continuous (tiltStep a Q f g) ∧ ∀ x, |tiltStep a Q f g x| ≤ C := by
  constructor
  · have hnum : Continuous (fun x => ∫ z, Real.exp (a * f (x + z)) * g (x + z) ∂gauss Q) :=
      continuous_integral_exp_mul Q hf hg hb
    have hden : Continuous (fun x => ∫ z, Real.exp (a * f (x + z)) ∂gauss Q) := by
      have h1 := continuous_integral_exp_mul (C := 1) (a := a) (g := fun _ => (1 : ℝ))
        Q hf continuous_const (fun _ => by norm_num)
      simpa only [mul_one] using h1
    have hne : ∀ x, (∫ z, Real.exp (a * f (x + z)) ∂gauss Q) ≠ 0 :=
      fun x => (integral_exp_pos hf a Q x).ne'
    change Continuous fun x => tiltStep a Q f g x
    simp only [tiltStep, smul_eq_mul]
    exact (hden.inv₀ hne).mul hnum
  · intro x
    have hD : 0 < ∫ z, Real.exp (a * f (x + z)) ∂gauss Q := integral_exp_pos hf a Q x
    have hE := hf.integrable_exp a Q x
    have hEg := integrable_exp_mul hf hg hb a Q x
    have hEg_abs : Integrable (fun z => |Real.exp (a * f (x + z)) * g (x + z)|) (gauss Q) := by
      simpa only [Real.norm_eq_abs] using hEg.norm
    have hI : |∫ z, Real.exp (a * f (x + z)) * g (x + z) ∂gauss Q| ≤
        C * ∫ z, Real.exp (a * f (x + z)) ∂gauss Q := by
      calc |∫ z, Real.exp (a * f (x + z)) * g (x + z) ∂gauss Q|
          ≤ ∫ z, |Real.exp (a * f (x + z)) * g (x + z)| ∂gauss Q :=
            abs_integral_le_integral_abs
        _ ≤ ∫ z, C * Real.exp (a * f (x + z)) ∂gauss Q := by
            refine integral_mono hEg_abs (hE.const_mul C) fun z => ?_
            rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm C]
            exact mul_le_mul_of_nonneg_left (hb (x + z)) (Real.exp_pos _).le
        _ = C * ∫ z, Real.exp (a * f (x + z)) ∂gauss Q := integral_const_mul C _
    simp only [tiltStep, smul_eq_mul]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hD)]
    calc (∫ z, Real.exp (a * f (x + z)) ∂gauss Q)⁻¹ *
          |∫ z, Real.exp (a * f (x + z)) * g (x + z) ∂gauss Q|
        ≤ (∫ z, Real.exp (a * f (x + z)) ∂gauss Q)⁻¹ *
          (C * ∫ z, Real.exp (a * f (x + z)) ∂gauss Q) :=
          mul_le_mul_of_nonneg_left hI (inv_pos.mpr hD).le
      _ = C := by rw [mul_left_comm, inv_mul_cancel₀ hD.ne', mul_one]

private lemma tiltStep_const_mul (a : ℝ) (Q : Mat k) (f g : Vec k → ℝ) (c : ℝ) (x : Vec k) :
    tiltStep a Q f (fun y => c * g y) x = c * tiltStep a Q f g x := by
  simp only [tiltStep, smul_eq_mul]
  have h : (fun z => Real.exp (a * f (x + z)) * (c * g (x + z))) =
      fun z => c * (Real.exp (a * f (x + z)) * g (x + z)) := by
    ext z; ring
  rw [h, integral_const_mul]
  ring

private lemma tiltStep_add {R C₁ C₂ a : ℝ} (Q : Mat k) {f g₁ g₂ : Vec k → ℝ}
    (hf : LipW R f) (hg₁ : Continuous g₁) (hb₁ : ∀ x, |g₁ x| ≤ C₁)
    (hg₂ : Continuous g₂) (hb₂ : ∀ x, |g₂ x| ≤ C₂) (x : Vec k) :
    tiltStep a Q f (fun y => g₁ y + g₂ y) x = tiltStep a Q f g₁ x + tiltStep a Q f g₂ x := by
  simp only [tiltStep, smul_eq_mul]
  have h : (fun z => Real.exp (a * f (x + z)) * (g₁ (x + z) + g₂ (x + z))) =
      fun z => Real.exp (a * f (x + z)) * g₁ (x + z) +
        Real.exp (a * f (x + z)) * g₂ (x + z) := by
    ext z; ring
  rw [h, integral_add (integrable_exp_mul hf hg₁ hb₁ a Q x) (integrable_exp_mul hf hg₂ hb₂ a Q x),
    mul_add]

private lemma grid_after_nonneg {t : ℝ} (ht : 0 ≤ t) {p : Mat k} {l : Grid k}
    (hl : Grid.After t p l) : ∀ e ∈ l, 0 ≤ e.1 := by
  induction l generalizing t p with
  | nil => intro e he; simp at he
  | cons e l ih =>
    rcases e with ⟨a, q⟩
    rcases hl with ⟨hta, -, -, hrest⟩
    have ha : 0 ≤ a := le_trans ht hta.le
    intro e' he'
    rcases List.mem_cons.mp he' with rfl | hmem
    · exact ha
    · exact ih ha hrest e' hmem

private lemma grid_valid_nonneg {l : Grid k} (hl : l.Valid) : ∀ e ∈ l, 0 ≤ e.1 := by
  cases l with
  | nil => intro e he; simp at he
  | cons e l =>
    rcases e with ⟨a, q⟩
    rcases hl with ⟨ha, -, -, hrest⟩
    intro e' he'
    rcases List.mem_cons.mp he' with rfl | hmem
    · exact ha
    · exact grid_after_nonneg ha hrest e' hmem

private lemma recursion_lip {R : ℝ} {f : Vec k → ℝ} (hf : LipW R f)
    {l : Grid k} (hl : ∀ e ∈ l, 0 ≤ e.1) :
    ∀ p : Mat k, LipW R (Grid.recursion f p l) := by
  induction l with
  | nil => intro _; exact hf
  | cons e l ih =>
    rcases e with ⟨a, q⟩
    intro p
    have ha : 0 ≤ a := hl (a, q) (by simp)
    have hl' : ∀ e' ∈ l, 0 ≤ e'.1 := fun e' he' => hl e' (by simp [he'])
    exact logStep_lip ha ((2 : ℝ) • (q - p)) (ih hl' q)

private lemma exists_bound_finset_sum {ι : Type*} (S : Finset ι) (c : ι → ℝ)
    (φ : ι → Vec k → ℝ) (hb : ∀ s ∈ S, ∃ B, ∀ x, |φ s x| ≤ B) :
    ∃ C, ∀ x, |∑ s ∈ S, c s * φ s x| ≤ C := by
  classical
  revert hb
  refine Finset.induction_on S ?_ ?_
  · intro _
    exact ⟨0, fun _ => by simp⟩
  · intro s₀ S hs₀ ih hb
    obtain ⟨B₀, hB₀⟩ := hb s₀ (Finset.mem_insert_self s₀ S)
    obtain ⟨B, hB⟩ := ih fun s hs => hb s (Finset.mem_insert_of_mem hs)
    refine ⟨|c s₀| * B₀ + B, fun x => ?_⟩
    rw [Finset.sum_insert hs₀]
    calc |c s₀ * φ s₀ x + ∑ s ∈ S, c s * φ s x|
        ≤ |c s₀ * φ s₀ x| + |∑ s ∈ S, c s * φ s x| := abs_add_le _ _
      _ = |c s₀| * |φ s₀ x| + |∑ s ∈ S, c s * φ s x| := by rw [abs_mul]
      _ ≤ |c s₀| * B₀ + B :=
          add_le_add (mul_le_mul_of_nonneg_left (hB₀ x) (abs_nonneg _)) (hB x)

private lemma lift_continuous_and_bounded {R C : ℝ} {f g : Vec k → ℝ}
    (hf : LipW R f) {l : Grid k} (hl : ∀ e ∈ l, 0 ≤ e.1)
    (hg : Continuous g) (hb : ∀ x, |g x| ≤ C) :
    ∀ p : Mat k, Continuous (lift f g p l) ∧ ∀ x, |lift f g p l x| ≤ C := by
  induction l with
  | nil => intro _; exact ⟨hg, hb⟩
  | cons e l ih =>
    rcases e with ⟨a, q⟩
    intro p
    have hl' : ∀ e' ∈ l, 0 ≤ e'.1 := fun e' he' => hl e' (by simp [he'])
    obtain ⟨hc, hbd⟩ := ih hl' q
    exact tiltStep_continuous_and_bounded ((2 : ℝ) • (q - p)) (recursion_lip hf hl' q) hc hbd

private lemma lift_zero (f : Vec k → ℝ) (l : Grid k) :
    ∀ (p : Mat k) (x : Vec k), lift f (fun _ => 0) p l x = 0 := by
  induction l with
  | nil => intro _ _; rfl
  | cons e l ih =>
    rcases e with ⟨a, q⟩
    intro p x
    have hfun : lift f (fun _ => 0) q l = fun _ => 0 := funext (ih q)
    simp [lift, hfun, tiltStep]

private lemma lift_const_mul (f g : Vec k → ℝ) (c : ℝ) (l : Grid k) :
    ∀ (p : Mat k) (x : Vec k), lift f (fun y => c * g y) p l x = c * lift f g p l x := by
  induction l with
  | nil => intro _ _; rfl
  | cons e l ih =>
    rcases e with ⟨a, q⟩
    intro p x
    have hfun : lift f (fun y => c * g y) q l = fun y => c * lift f g q l y := funext (ih q)
    simp only [lift, hfun]
    exact tiltStep_const_mul a ((2 : ℝ) • (q - p)) (Grid.recursion f q l) (lift f g q l) c x

private lemma lift_add {R C₁ C₂ : ℝ} {f g₁ g₂ : Vec k → ℝ}
    (hf : LipW R f) {l : Grid k} (hl : ∀ e ∈ l, 0 ≤ e.1)
    (hg₁ : Continuous g₁) (hb₁ : ∀ x, |g₁ x| ≤ C₁)
    (hg₂ : Continuous g₂) (hb₂ : ∀ x, |g₂ x| ≤ C₂) :
    ∀ (p : Mat k) (x : Vec k),
      lift f (fun y => g₁ y + g₂ y) p l x = lift f g₁ p l x + lift f g₂ p l x := by
  induction l with
  | nil => intro _ _; rfl
  | cons e l ih =>
    rcases e with ⟨a, q⟩
    intro p x
    have hl' : ∀ e' ∈ l, 0 ≤ e'.1 := fun e' he' => hl e' (by simp [he'])
    have hfun : lift f (fun y => g₁ y + g₂ y) q l =
        fun y => lift f g₁ q l y + lift f g₂ q l y := funext (ih hl' q)
    simp only [lift, hfun]
    obtain ⟨hc₁, hbd₁⟩ := lift_continuous_and_bounded hf hl' hg₁ hb₁ q
    obtain ⟨hc₂, hbd₂⟩ := lift_continuous_and_bounded hf hl' hg₂ hb₂ q
    exact tiltStep_add ((2 : ℝ) • (q - p)) (recursion_lip hf hl' q) hc₁ hbd₁ hc₂ hbd₂ x

private lemma lift_finset_sum {ι : Type*} {R : ℝ} {f : Vec k → ℝ} (hf : LipW R f)
    {l : Grid k} (hl : ∀ e ∈ l, 0 ≤ e.1) (S : Finset ι) (c : ι → ℝ) (φ : ι → Vec k → ℝ)
    (hcont : ∀ s ∈ S, Continuous (φ s)) (hb : ∀ s ∈ S, ∃ B, ∀ x, |φ s x| ≤ B)
    (p : Mat k) (x : Vec k) :
    lift f (fun y => ∑ s ∈ S, c s * φ s y) p l x = ∑ s ∈ S, c s * lift f (φ s) p l x := by
  classical
  revert hcont hb
  refine Finset.induction_on S ?_ ?_
  · intro _ _
    simp [lift_zero]
  · intro s₀ S hs₀ ih hcont hb
    have hcont₀ : Continuous (φ s₀) := hcont s₀ (Finset.mem_insert_self s₀ S)
    have hcontS : ∀ s ∈ S, Continuous (φ s) := fun s hs => hcont s (Finset.mem_insert_of_mem hs)
    obtain ⟨B₀, hB₀⟩ := hb s₀ (Finset.mem_insert_self s₀ S)
    have hbS : ∀ s ∈ S, ∃ B, ∀ x, |φ s x| ≤ B := fun s hs => hb s (Finset.mem_insert_of_mem hs)
    obtain ⟨B, hB⟩ := exists_bound_finset_sum S c φ hbS
    have hg₁ : Continuous (fun y => c s₀ * φ s₀ y) := continuous_const.mul hcont₀
    have hb₁ : ∀ y, |c s₀ * φ s₀ y| ≤ |c s₀| * B₀ := fun y => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hB₀ y) (abs_nonneg _)
    have hg₂ : Continuous (fun y => ∑ s ∈ S, c s * φ s y) :=
      continuous_finset_sum S fun s hs => continuous_const.mul (hcontS s hs)
    have hsum : (fun y => ∑ s ∈ insert s₀ S, c s * φ s y) =
        fun y => c s₀ * φ s₀ y + ∑ s ∈ S, c s * φ s y := by
      ext y; exact Finset.sum_insert hs₀
    rw [hsum, Finset.sum_insert hs₀]
    rw [lift_add hf hl hg₁ hb₁ hg₂ hB p x]
    rw [lift_const_mul, ih hcontS hbS]

private lemma recursion_tangent {R C : ℝ} {f f' g : Vec k → ℝ}
    (hf : LipW R f) (hf' : LipW R f') (hg : Continuous g) (hb : ∀ x, |g x| ≤ C)
    (hfg : ∀ x, f x + g x ≤ f' x) {l : Grid k} (hl : ∀ e ∈ l, 0 ≤ e.1) :
    ∀ (p : Mat k) (x : Vec k),
      Grid.recursion f p l x + lift f g p l x ≤ Grid.recursion f' p l x := by
  induction l with
  | nil => intro _ x; exact hfg x
  | cons e l ih =>
    rcases e with ⟨a, q⟩
    intro p x
    have ha : 0 ≤ a := hl (a, q) (by simp)
    have hl' : ∀ e' ∈ l, 0 ≤ e'.1 := fun e' he' => hl e' (by simp [he'])
    obtain ⟨hc, hbd⟩ := lift_continuous_and_bounded hf hl' hg hb q
    exact logStep_tangent ha ((2 : ℝ) • (q - p))
      (recursion_lip hf hl' q) (recursion_lip hf' hl' q) hc hbd (ih hl' q) x

private lemma terminal_sum_pos (ν : FiniteLaw k) (h : Vec k → ℝ) (x : Vec k) :
    0 < ∑ s ∈ ν.supp, Real.exp (h s + inner ℝ s x) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ν.nonempty

private lemma terminal_lip (ν : FiniteLaw k) (h : Vec k → ℝ) :
    LipW ν.radius (ν.terminal h) := by
  have hle : ∀ x y : Vec k, ν.terminal h x - ν.terminal h y ≤ ν.radius * ‖x - y‖ := by
    intro x y
    have hsum : ∑ s ∈ ν.supp, Real.exp (h s + inner ℝ s x) ≤
        Real.exp (ν.radius * ‖x - y‖) * ∑ s ∈ ν.supp, Real.exp (h s + inner ℝ s y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s hs => ?_
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsR : ‖s‖ ≤ ν.radius := Finset.le_sup' (fun s : Vec k => ‖s‖) hs
      have hinner : inner ℝ s x - inner ℝ s y ≤ ν.radius * ‖x - y‖ := by
        calc inner ℝ s x - inner ℝ s y
            = inner ℝ s (x - y) := (inner_sub_right s x y).symm
          _ ≤ |inner ℝ s (x - y)| := le_abs_self _
          _ = ‖inner ℝ s (x - y)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖s‖ * ‖x - y‖ := norm_inner_le_norm s (x - y)
          _ ≤ ν.radius * ‖x - y‖ := mul_le_mul_of_nonneg_right hsR (norm_nonneg _)
      linarith
    have hlog := Real.log_le_log (terminal_sum_pos ν h x) hsum
    rw [Real.log_mul (Real.exp_pos _).ne' (terminal_sum_pos ν h y).ne', Real.log_exp] at hlog
    change Real.log (∑ s ∈ ν.supp, Real.exp (h s + inner ℝ s x)) -
      Real.log (∑ s ∈ ν.supp, Real.exp (h s + inner ℝ s y)) ≤ ν.radius * ‖x - y‖
    linarith
  intro x y
  refine abs_sub_le_iff.mpr ⟨hle x y, ?_⟩
  simpa only [norm_sub_rev] using hle y x

private lemma terminal_weights_sum (ν : FiniteLaw k) (h : Vec k → ℝ) (x : Vec k) :
    ∑ s ∈ ν.supp, Real.exp (h s + inner ℝ s x - ν.terminal h x) = 1 := by
  have hZ : 0 < ∑ s ∈ ν.supp, Real.exp (h s + inner ℝ s x) := terminal_sum_pos ν h x
  have hterm : ∀ s ∈ ν.supp, Real.exp (h s + inner ℝ s x - ν.terminal h x) =
      Real.exp (h s + inner ℝ s x) / ∑ t ∈ ν.supp, Real.exp (h t + inner ℝ t x) := by
    intro s _
    rw [Real.exp_sub, FiniteLaw.terminal, Real.exp_log hZ]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, div_self hZ.ne']

private lemma terminal_tangent (ν : FiniteLaw k) (h h' : Vec k → ℝ) (x : Vec k) :
    ν.terminal h x + ∑ s ∈ ν.supp, (h' s - h s) *
      Real.exp (h s + inner ℝ s x - ν.terminal h x) ≤ ν.terminal h' x := by
  set w : Vec k → ℝ := fun s => Real.exp (h s + inner ℝ s x - ν.terminal h x)
  set m : ℝ := ∑ s ∈ ν.supp, (h' s - h s) * w s with hm_def
  have hZ : 0 < ∑ s ∈ ν.supp, Real.exp (h s + inner ℝ s x) := terminal_sum_pos ν h x
  have hZ' : 0 < ∑ s ∈ ν.supp, Real.exp (h' s + inner ℝ s x) := terminal_sum_pos ν h' x
  have hw_sum : ∑ s ∈ ν.supp, w s = 1 := terminal_weights_sum ν h x
  have hw_pos : ∀ s, 0 < w s := fun _ => Real.exp_pos _
  have hstep : ∀ s ∈ ν.supp, Real.exp m * (w s + (h' s - h s) * w s - m * w s) ≤
      w s * Real.exp (h' s - h s) := by
    intro s _
    have h1 : 1 + ((h' s - h s) - m) ≤ Real.exp ((h' s - h s) - m) := by
      linarith [Real.add_one_le_exp ((h' s - h s) - m)]
    calc Real.exp m * (w s + (h' s - h s) * w s - m * w s)
        = (Real.exp m * w s) * (1 + ((h' s - h s) - m)) := by ring
      _ ≤ (Real.exp m * w s) * Real.exp ((h' s - h s) - m) :=
          mul_le_mul_of_nonneg_left h1 (mul_pos (Real.exp_pos _) (hw_pos s)).le
      _ = w s * Real.exp (h' s - h s) := by
          rw [mul_comm (Real.exp m) (w s), mul_assoc, ← Real.exp_add]
          congr 2; ring
  have hsum_le : Real.exp m ≤ ∑ s ∈ ν.supp, w s * Real.exp (h' s - h s) := by
    have hsum := Finset.sum_le_sum hstep
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hw_sum, ← hm_def] at hsum
    have : Real.exp m * (1 + m - m * 1) = Real.exp m := by ring
    linarith
  have hratio : ∑ s ∈ ν.supp, w s * Real.exp (h' s - h s) =
      (∑ s ∈ ν.supp, Real.exp (h' s + inner ℝ s x)) /
        (∑ s ∈ ν.supp, Real.exp (h s + inner ℝ s x)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [w]
    rw [← Real.exp_add, show h s + inner ℝ s x - ν.terminal h x + (h' s - h s) =
      (h' s + inner ℝ s x) - ν.terminal h x by ring,
      Real.exp_sub, FiniteLaw.terminal, Real.exp_log hZ]
  rw [hratio] at hsum_le
  have hlog : m ≤ Real.log ((∑ s ∈ ν.supp, Real.exp (h' s + inner ℝ s x)) /
      (∑ s ∈ ν.supp, Real.exp (h s + inner ℝ s x))) :=
    (Real.le_log_iff_exp_le (div_pos hZ' hZ)).mpr hsum_le
  rw [Real.log_div hZ'.ne' hZ.ne'] at hlog
  change ν.terminal h x + m ≤ ν.terminal h' x
  simp only [FiniteLaw.terminal]
  linarith

/-- If the mean of the conditional probability of every spin is its weight, then the field is
a minimizer. -/
theorem isMin_of_lift (ν : FiniteLaw k) {l : Grid k} (hl : l.Valid) (h : Vec k → ℝ)
    (hm : ∀ s ∈ ν.supp, lift (ν.terminal h)
      (fun x => Real.exp (h s + inner ℝ s x - ν.terminal h x)) 0 l 0 = ν.weight s) :
    ∀ h', ν.objective l h ≤ ν.objective l h' := by
  intro h'
  set f : Vec k → ℝ := ν.terminal h
  set f' : Vec k → ℝ := ν.terminal h'
  set w : Vec k → Vec k → ℝ := fun s x => Real.exp (h s + inner ℝ s x - f x)
  set c : Vec k → ℝ := fun s => h' s - h s
  set g : Vec k → ℝ := fun x => ∑ s ∈ ν.supp, c s * w s x
  have hf : LipW ν.radius f := terminal_lip ν h
  have hf' : LipW ν.radius f' := terminal_lip ν h'
  have hl0 : ∀ e ∈ l, 0 ≤ e.1 := grid_valid_nonneg hl
  have hw_cont : ∀ s ∈ ν.supp, Continuous (w s) := fun s _ =>
    Real.continuous_exp.comp
      ((continuous_const.add (continuous_const.inner continuous_id)).sub (lipW_continuous hf))
  have hw_bound : ∀ s ∈ ν.supp, ∃ B, ∀ x, |w s x| ≤ B := by
    intro s hs
    refine ⟨1, fun x => ?_⟩
    have hwpos : ∀ t, 0 < w t x := fun _ => Real.exp_pos _
    rw [abs_of_pos (hwpos s)]
    calc w s x ≤ ∑ t ∈ ν.supp, w t x :=
          Finset.single_le_sum (fun t _ => (hwpos t).le) hs
      _ = 1 := terminal_weights_sum ν h x
  have hg_cont : Continuous g :=
    continuous_finset_sum ν.supp fun s hs => continuous_const.mul (hw_cont s hs)
  obtain ⟨C, hC⟩ := exists_bound_finset_sum ν.supp c w hw_bound
  have hfg : ∀ x, f x + g x ≤ f' x := fun x => terminal_tangent ν h h' x
  have htan : Grid.recursion f 0 l 0 + lift f g 0 l 0 ≤ Grid.recursion f' 0 l 0 :=
    recursion_tangent hf hf' hg_cont hC hfg hl0 0 0
  have hlin : lift f g 0 l 0 = ∑ s ∈ ν.supp, c s * lift f (w s) 0 l 0 :=
    lift_finset_sum hf hl0 ν.supp c w hw_cont hw_bound 0 0
  have hfield : ∑ s ∈ ν.supp, c s * lift f (w s) 0 l 0 = ν.field h' - ν.field h := by
    have h1 : ∑ s ∈ ν.supp, c s * lift f (w s) 0 l 0 = ∑ s ∈ ν.supp, c s * ν.weight s := by
      refine Finset.sum_congr rfl fun s hs => ?_
      have hm' : lift f (w s) 0 l 0 = ν.weight s := hm s hs
      rw [hm']
    rw [h1, FiniteLaw.field, FiniteLaw.field, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by simp only [c]; ring
  rw [hlin, hfield] at htan
  change Grid.recursion f 0 l 0 - ν.field h ≤ Grid.recursion f' 0 l 0 - ν.field h'
  linarith

end SpinGlass.Gap
