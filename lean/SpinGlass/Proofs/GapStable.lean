-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.GapCarry

/-! A small change of the exponent of the last step. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass.Gap

private theorem exp_abs_int (t w : ℝ) (ht : 0 ≤ t) :
    Integrable (fun z => Real.exp (t * |z|)) (gaussianReal 0 w.toNNReal) := by
  refine ((integrable_exp_mul_gaussianReal t).add (integrable_exp_mul_gaussianReal (-t))).mono'
    (by fun_prop) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rcases abs_cases z with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [mul_neg, ← neg_mul]; exact le_add_of_nonneg_left (Real.exp_pos _).le

private theorem exp_sub_le (u v : ℝ) (B : ℝ) (hu : |u| ≤ B) (hv : |v| ≤ B) :
    |Real.exp u - Real.exp v| ≤ |u - v| * Real.exp B := by
  have key : ∀ u v : ℝ, |u| ≤ B → v ≤ u → Real.exp u - Real.exp v ≤ (u - v) * Real.exp B := by
    intro u v hu huv
    have h1 : Real.exp v = Real.exp u * Real.exp (v - u) := by rw [← Real.exp_add]; ring_nf
    have h2 := Real.add_one_le_exp (v - u)
    have h3 : Real.exp u ≤ Real.exp B := Real.exp_le_exp.mpr ((le_abs_self u).trans hu)
    have h4 := (Real.exp_pos u).le
    calc Real.exp u - Real.exp v ≤ (u - v) * Real.exp u := by rw [h1]; nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by linarith)
  rcases le_total v u with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)), abs_of_nonneg (by linarith)]
    exact key u v hu h
  · rw [abs_sub_comm, abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)),
      abs_of_nonneg (by linarith)]
    exact key v u hv h

private theorem log_sub_le {i j e : ℝ} (he : 0 < e) (hi : e ≤ i) (hj : e ≤ j) :
    |Real.log i - Real.log j| ≤ |i - j| / e := by
  have key : ∀ i j : ℝ, e ≤ i → e ≤ j → Real.log i - Real.log j ≤ |i - j| / e := by
    intro i j hi hj
    have hi0 := he.trans_le hi
    have hj0 := he.trans_le hj
    rw [← Real.log_div hi0.ne' hj0.ne']
    calc Real.log (i / j) ≤ i / j - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ = (i - j) / j := by field_simp
      _ ≤ |i - j| / j := div_le_div_of_nonneg_right (le_abs_self _) hj0.le
      _ ≤ |i - j| / e := div_le_div_of_nonneg_left (abs_nonneg _) he hj
  have h1 := key i j hi hj
  have h2 := key j i hj hi
  rw [abs_sub_comm] at h2
  rw [abs_le]; constructor <;> linarith

/-- One step with exponents `1 - δ` and `1`. -/
theorem step_close {w : ℝ} (hw : 0 ≤ w) : ∃ K : ℝ, 0 ≤ K ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 / 2 →
    (∀ x, |hopf 1 w lcosh x - hopf (1 - δ) w lcosh x| ≤ K * δ) ∧
    ∀ x, |tilt (1 - δ) w lcosh (fun y => Real.tanh y ^ 2) x -
      tilt 1 w lcosh (fun y => Real.tanh y ^ 2) x| ≤ K * δ := by
  set γ := gaussianReal 0 w.toNNReal with hγ
  set A := ∫ z, Real.exp (2 * |z|) ∂γ
  set E := ∫ z, Real.exp (1 * |z|) ∂γ
  have hnegint : Integrable (fun z => Real.exp (-|z|)) γ := by
    refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith [abs_nonneg z])
  set e₀ := ∫ z, Real.exp (-|z|) ∂γ
  have he₀ : 0 < e₀ := integral_exp_pos hnegint
  have hA : 0 ≤ A := integral_nonneg fun _ => (Real.exp_pos _).le
  have hAint := exp_abs_int 2 w zero_le_two
  have hEint := exp_abs_int 1 w zero_le_one
  refine ⟨2 * A / e₀ + 2 * (|Real.log e₀| + |Real.log E|), by positivity, fun δ h0 h1 => ?_⟩
  set m := 1 - δ with hm
  have hm0 : 1 / 2 ≤ m := by linarith
  have hm1 : m ≤ 1 := by linarith
  -- one position `x`
  have main : ∀ x, ∃ g : ℝ → ℝ, Continuous g ∧ (∀ z, |g z| ≤ |z|) ∧
      ∀ z, lcosh (x + z) = lcosh x + g z := fun x =>
    ⟨fun z => lcosh (x + z) - lcosh x, (lcosh_lip.cont.comp (continuous_const.add
      continuous_id)).sub continuous_const, fun z => by simpa using lcosh_lip (x + z) x,
      fun z => by ring⟩
  have hI : ∀ (g : ℝ → ℝ), Continuous g → (∀ z, |g z| ≤ |z|) → ∀ c : ℝ, 0 ≤ c → c ≤ 1 →
      Integrable (fun z => Real.exp (c * g z)) γ ∧ e₀ ≤ ∫ z, Real.exp (c * g z) ∂γ ∧
        ∫ z, Real.exp (c * g z) ∂γ ≤ E := fun g hg hgb c hc hc1 => by
    have h2 : ∀ z, -|z| ≤ c * g z ∧ c * g z ≤ 1 * |z| := fun z => by
      have h3 := abs_le.mp (hgb z)
      have h4 := abs_nonneg z
      constructor <;> nlinarith
    have hint : Integrable (fun z => Real.exp (c * g z)) γ :=
      hEint.mono' (by fun_prop) (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (h2 z).2)
    exact ⟨hint, integral_mono hnegint hint fun z => Real.exp_le_exp.mpr (h2 z).1,
      integral_mono hint hEint fun z => Real.exp_le_exp.mpr (h2 z).2⟩
  have hdiff : ∀ (g : ℝ → ℝ), (∀ z, |g z| ≤ |z|) → ∀ z,
      |Real.exp (1 * g z) - Real.exp (m * g z)| ≤ δ * Real.exp (2 * |z|) := fun g hgb z => by
    have h2 := exp_sub_le (1 * g z) (m * g z) |z| (by rw [one_mul]; exact hgb z) (by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ m)]
      nlinarith [hgb z, abs_nonneg (g z)])
    have h3 : |1 * g z - m * g z| = δ * |g z| := by
      rw [show 1 * g z - m * g z = δ * g z by rw [hm]; ring, abs_mul, abs_of_nonneg h0]
    rw [h3] at h2
    have h4 : |z| ≤ Real.exp |z| := by linarith [Real.add_one_le_exp |z|]
    have h5 : Real.exp (2 * |z|) = Real.exp |z| * Real.exp |z| := by rw [← Real.exp_add]; ring_nf
    rw [h5]
    refine h2.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ((hgb z).trans h4)
      (Real.exp_pos _).le) h0
  have hint2 : ∀ (g h : ℝ → ℝ), Continuous g → (∀ z, |g z| ≤ |z|) → Continuous h →
      (∀ z, |h z| ≤ 1) → ∀ c : ℝ, 0 ≤ c → c ≤ 1 →
      Integrable (fun z => Real.exp (c * g z) * h z) γ := fun g h hg hgb hh hhb c hc hc1 =>
    (hI g hg hgb c hc hc1).1.mul_bdd (c := 1) hh.aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hhb z)
  have hN : ∀ (g h : ℝ → ℝ), Continuous g → (∀ z, |g z| ≤ |z|) → Continuous h →
      (∀ z, |h z| ≤ 1) → |∫ z, Real.exp (1 * g z) * h z ∂γ - ∫ z, Real.exp (m * g z) * h z ∂γ| ≤
        δ * A := fun g h hg hgb hh hhb => by
    rw [← integral_sub (hint2 g h hg hgb hh hhb 1 zero_le_one le_rfl)
      (hint2 g h hg hgb hh hhb m (by linarith) hm1), ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hAint.const_mul δ) (Eventually.of_forall fun z => ?_)
    rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc _ ≤ δ * Real.exp (2 * |z|) * 1 := mul_le_mul (hdiff g hgb z) (hhb z) (abs_nonneg _)
          (mul_nonneg h0 (Real.exp_pos _).le)
      _ = _ := mul_one _
  have hfac : ∀ (x : ℝ) (g : ℝ → ℝ), (∀ z, lcosh (x + z) = lcosh x + g z) → ∀ (c : ℝ) (h : ℝ → ℝ),
      ∫ z, Real.exp (c * lcosh (x + z)) * h z ∂γ =
        Real.exp (c * lcosh x) * ∫ z, Real.exp (c * g z) * h z ∂γ := fun x g hx c h => by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [hx z, mul_add, Real.exp_add]; ring
  constructor
  · intro x
    obtain ⟨g, hg, hgb, hx⟩ := main x
    have h2 := hI g hg hgb 1 zero_le_one le_rfl
    have h3 := hI g hg hgb m (by linarith) hm1
    have hval : ∀ c : ℝ, 0 < c → c ≤ 1 → hopf c w lcosh x =
        lcosh x + c⁻¹ * Real.log (∫ z, Real.exp (c * g z) ∂γ) := fun c hc hc1 => by
      have h4 := exp_hopf hc.ne' w lcosh_lip x
      have h5 := hfac x g hx c fun _ => 1
      simp only [mul_one] at h5
      rw [← hγ, h5] at h4
      have h6 := congrArg Real.log h4
      rw [Real.log_exp, Real.log_mul (Real.exp_pos _).ne'
        (he₀.trans_le (hI g hg hgb c hc.le hc1).2.1).ne', Real.log_exp] at h6
      field_simp
      linarith
    rw [hval 1 one_pos le_rfl, hval m (by linarith) hm1]
    have h4 := log_sub_le he₀ h2.2.1 h3.2.1
    have h5 := hN g (fun _ => 1) hg hgb continuous_const (by simp)
    simp only [mul_one] at h5
    set I₁ := ∫ z, Real.exp (1 * g z) ∂γ
    set Im := ∫ z, Real.exp (m * g z) ∂γ
    have h6 : |Real.log Im| ≤ |Real.log e₀| + |Real.log E| := by
      have h7 := Real.log_le_log he₀ h3.2.1
      have h8 := Real.log_le_log (he₀.trans_le h3.2.1) h3.2.2
      have h9 := neg_abs_le (Real.log e₀)
      have h10 := le_abs_self (Real.log E)
      have h11 := abs_nonneg (Real.log e₀)
      have h12 := abs_nonneg (Real.log E)
      rw [abs_le]; constructor <;> linarith
    have h7 : |1 - m⁻¹| ≤ 2 * δ := by
      have hmp : 0 < m := by linarith
      have h8 : 1 - m⁻¹ = -(δ / m) := by
        have h9 : δ = 1 - m := by rw [hm]; ring
        rw [h9]; field_simp; ring
      rw [h8, abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ hmp]
      nlinarith
    have h8 : lcosh x + 1⁻¹ * Real.log I₁ - (lcosh x + m⁻¹ * Real.log Im) =
        (Real.log I₁ - Real.log Im) + (1 - m⁻¹) * Real.log Im := by ring
    rw [h8]
    calc _ ≤ |Real.log I₁ - Real.log Im| + |(1 - m⁻¹) * Real.log Im| := abs_add_le _ _
      _ ≤ δ * A / e₀ + 2 * δ * (|Real.log e₀| + |Real.log E|) := by
          refine add_le_add (h4.trans (div_le_div_of_nonneg_right h5 he₀.le)) ?_
          rw [abs_mul]
          exact mul_le_mul h7 h6 (abs_nonneg _) (by linarith)
      _ ≤ _ := by
          have h9 : 0 ≤ A / e₀ * δ := by positivity
          have h10 : δ * A / e₀ = A / e₀ * δ := by ring
          have h11 : 2 * A / e₀ = 2 * (A / e₀) := by ring
          rw [h10, h11]
          nlinarith
  · intro x
    obtain ⟨g, hg, hgb, hx⟩ := main x
    have h2 := hI g hg hgb 1 zero_le_one le_rfl
    have h3 := hI g hg hgb m (by linarith) hm1
    have hh : Continuous fun z => Real.tanh (x + z) ^ 2 :=
      tanh_sq_bounded.1.comp (continuous_const.add continuous_id)
    have hhb : ∀ z, |Real.tanh (x + z) ^ 2| ≤ 1 := fun z => tanh_sq_bounded.2 _
    have ht : ∀ c : ℝ, tilt c w lcosh (fun y => Real.tanh y ^ 2) x =
        (∫ z, Real.exp (c * g z) ∂γ)⁻¹ * ∫ z, Real.exp (c * g z) * Real.tanh (x + z) ^ 2 ∂γ :=
      fun c => by
        have h5 := hfac x g hx c fun _ => 1
        simp only [mul_one] at h5
        rw [tilt, ← hγ, h5, hfac x g hx c fun z => Real.tanh (x + z) ^ 2, mul_inv]
        have := (Real.exp_pos (c * lcosh x)).ne'
        field_simp
    rw [ht, ht]
    have h5 := hN g (fun _ => 1) hg hgb continuous_const (by simp)
    simp only [mul_one] at h5
    have h6 := hN g _ hg hgb hh hhb
    have h7 : 0 ≤ ∫ z, Real.exp (1 * g z) * Real.tanh (x + z) ^ 2 ∂γ :=
      integral_nonneg fun z => by positivity
    have h8 : ∫ z, Real.exp (1 * g z) * Real.tanh (x + z) ^ 2 ∂γ ≤ ∫ z, Real.exp (1 * g z) ∂γ :=
      integral_mono (hint2 g _ hg hgb hh hhb 1 zero_le_one le_rfl) h2.1 fun z =>
        mul_le_of_le_one_right (Real.exp_pos _).le (abs_le.mp (hhb z)).2
    set I₁ := ∫ z, Real.exp (1 * g z) ∂γ
    set Im := ∫ z, Real.exp (m * g z) ∂γ
    set N₁ := ∫ z, Real.exp (1 * g z) * Real.tanh (x + z) ^ 2 ∂γ
    set Nm := ∫ z, Real.exp (m * g z) * Real.tanh (x + z) ^ 2 ∂γ
    have hI₁ : 0 < I₁ := he₀.trans_le h2.2.1
    have hIm : 0 < Im := he₀.trans_le h3.2.1
    have h9 : Im⁻¹ * Nm - I₁⁻¹ * N₁ = Im⁻¹ * (Nm - N₁) + Im⁻¹ * (I₁⁻¹ * N₁) * (I₁ - Im) := by
      field_simp; ring
    have h10 : 0 ≤ I₁⁻¹ * N₁ := by positivity
    have h11 : I₁⁻¹ * N₁ ≤ 1 := by rw [inv_mul_le_iff₀ hI₁, mul_one]; exact h8
    have h12 : Im⁻¹ ≤ e₀⁻¹ := inv_anti₀ he₀ h3.2.1
    have h13 : 0 ≤ Im⁻¹ := (inv_pos.mpr hIm).le
    rw [abs_sub_comm] at h6
    rw [h9]
    calc _ ≤ |Im⁻¹ * (Nm - N₁)| + |Im⁻¹ * (I₁⁻¹ * N₁) * (I₁ - Im)| := abs_add_le _ _
      _ ≤ e₀⁻¹ * (δ * A) + e₀⁻¹ * 1 * (δ * A) := by
          refine add_le_add ?_ ?_
          · rw [abs_mul, abs_of_nonneg h13]
            exact mul_le_mul h12 h6 (abs_nonneg _) (by positivity)
          · rw [abs_mul, abs_mul, abs_of_nonneg h13, abs_of_nonneg h10]
            exact mul_le_mul (mul_le_mul h12 h11 h10 (by positivity)) h5 (abs_nonneg _)
              (by positivity)
      _ = 2 * A / e₀ * δ := by field_simp; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ h0
          have : 0 ≤ |Real.log e₀| + |Real.log E| := by positivity
          linarith

private theorem top_app (p m q : ℝ) (l : Levels) : top p (l ++ [(m, q)]) = q := by
  induction l generalizing p with
  | nil => rfl
  | cons e l ih => exact ih _

private theorem val_app {m w : ℝ} {p : ℝ} {l : Levels} :
    val p (l ++ [(m, top p l + w)]) = valFrom (hopf m w lcosh) p l := by
  induction l generalizing p with
  | nil => simp [val, valFrom, top]
  | cons e l ih =>
    simp only [List.cons_append, val, valFrom, top]
    rw [ih]

private theorem gam_app {a p m w : ℝ} {l : Levels} (hl : Ok a p (l ++ [(m, top p l + w)])) (x : ℝ) :
    gam p (l ++ [(m, top p l + w)]) (top p l + w) x =
      carry (hopf m w lcosh) p l (tilt m w lcosh fun y => Real.tanh y ^ 2) x := by
  induction l generalizing a p x with
  | nil =>
    simp only [List.nil_append, gam, top, le_refl, ite_true, add_sub_cancel_left, sub_self, carry,
      val, mean]
    rw [show hopf m 0 lcosh = lcosh from funext fun y => hopf_zero_var _ _ _]
    simp only [tilt_zero_var]
  | cons e l ih =>
    obtain ⟨m', q⟩ := e
    simp only [top, List.cons_append] at hl ⊢
    have h1 : q ≤ top q l + w := by
      have := hl.2.2.2.top_le
      rwa [top_app] at this
    rw [gam_cons hl h1, val_app]
    simp only [carry]
    rw [show gam q (l ++ [(m, top q l + w)]) (top q l + w) =
      carry (hopf m w lcosh) q l (tilt m w lcosh fun y => Real.tanh y ^ 2) from
        funext fun y => ih hl.2.2.2 y]

theorem gam_append {l : Levels} {m w : ℝ} (hw : 0 ≤ w) (hl : Ok 0 0 (l ++ [(m, top 0 l + w)])) :
    gam 0 (l ++ [(m, top 0 l + w)]) (top 0 l + w) 0 =
      carry (hopf m w lcosh) 0 l (tilt m w lcosh fun y => Real.tanh y ^ 2) 0 := gam_app hl 0

/-- A constant in the terminal function changes no conditional mean. -/
theorem carry_add_const {f : ℝ → ℝ} (hf : Lip1 f) (k : ℝ) {l : Levels} (h0 : ∀ e ∈ l, 0 ≤ e.1)
    (p : ℝ) (g : ℝ → ℝ) : valFrom (fun y => f y + k) p l = (fun y => valFrom f p l y + k) ∧
      carry (fun y => f y + k) p l g = carry f p l g := by
  induction l generalizing p with
  | nil => exact ⟨rfl, rfl⟩
  | cons e l ih =>
    have h1 : ∀ e' ∈ l, 0 ≤ e'.1 := fun e' he => h0 e' (by simp [he])
    obtain ⟨h2, h3⟩ := ih h1 e.2
    constructor
    · funext y
      simp only [valFrom]
      rw [h2]
      exact hopf_add_const _ _ (valFrom_lip hf h1 _) k y
    · funext y
      simp only [carry]
      rw [h2, h3]
      exact tilt_add_const _ _ _ _ k y

private theorem ok_app {a p m q : ℝ} {l : Levels} (hl : Ok a p l) (h0 : ∀ e ∈ l, e.1 < m)
    (h1 : a < m) (h2 : m < 1) (h3 : top p l ≤ q) : Ok a p (l ++ [(m, q)]) := by
  induction l generalizing a p with
  | nil => exact ⟨h1, h2, h3, trivial⟩
  | cons e l ih =>
    exact ⟨hl.1, hl.2.1, hl.2.2.1, ih hl.2.2.2 (fun e' he => h0 e' (by simp [he]))
      (h0 e (by simp)) h3⟩

theorem gam_stable {w : ℝ} (hw : 0 ≤ w) : ∃ K : ℝ, 0 ≤ K ∧ ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∀ l : Levels, Ok 0 0 l → (∀ e ∈ l, e.1 < 1 - δ) →
      |gam 0 (l ++ [(1 - δ, top 0 l + w)]) (top 0 l + w) 0 - gam 0 l (top 0 l + w) 0| ≤
        K * δ := by
  obtain ⟨K, hK, hstep⟩ := step_close hw
  refine ⟨K + 2 * K * Real.exp K + 2, by positivity, fun δ h0 h1 l hl hexp => ?_⟩
  have hnn := hl.nonneg le_rfl
  have hok : Ok 0 0 (l ++ [(1 - δ, top 0 l + w)]) :=
    ok_app hl hexp (by linarith) (by linarith) (by linarith)
  by_cases hδ : δ ≤ 1 / 2
  · obtain ⟨h2, h3⟩ := hstep δ h0.le hδ
    have hF' : Lip1 (hopf (1 - δ) w lcosh) := hopf_lip (by linarith) w lcosh_lip
    have hF : Lip1 (hopf 1 w lcosh) := hopf_lip zero_le_one w lcosh_lip
    have hh := tilt_bounded 1 w lcosh_lip tanh_sq_bounded.1 tanh_sq_bounded.2
    have hh' := tilt_bounded (1 - δ) w lcosh_lip tanh_sq_bounded.1 tanh_sq_bounded.2
    have hh0 : ∀ y, 0 ≤ tilt 1 w lcosh (fun y => Real.tanh y ^ 2) y := fun y =>
      mul_nonneg (inv_nonneg.mpr (integral_nonneg fun _ => (Real.exp_pos _).le))
        (integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    rw [gam_append hw hok, gam_beyond hl (V := top 0 l + w) (by linarith), add_sub_cancel_left]
    have h4 : carry lcosh 0 l (tilt 1 w lcosh fun y => Real.tanh y ^ 2) =
        carry (hopf 1 w lcosh) 0 l (tilt 1 w lcosh fun y => Real.tanh y ^ 2) := by
      rw [show hopf 1 w lcosh = fun y => lcosh y + w / 2 from funext (hopf_one_lcosh hw)]
      exact (carry_add_const lcosh_lip (w / 2) hnn 0 _).2.symm
    rw [h4]
    set h := tilt 1 w lcosh fun y => Real.tanh y ^ 2
    set h' := tilt (1 - δ) w lcosh fun y => Real.tanh y ^ 2
    have h5 := carry_close hF hF' h2 hl hh.1 hh0 fun y => (abs_le.mp (hh.2 y)).2
    have hKδ : 0 ≤ K * δ := mul_nonneg hK h0.le
    -- replace `h'` by `h` in the first mean
    have h6 : |carry (hopf (1 - δ) w lcosh) 0 l h' 0 - carry (hopf (1 - δ) w lcosh) 0 l h 0| ≤
        K * δ := by
      have hb1 : ∀ (j : ℝ), |j| ≤ K * δ → ∀ y, |j - (-1) * h y| ≤ K * δ + 1 := fun j hj y => by
        have h7 := abs_le.mp (hh.2 y)
        have h8 := abs_le.mp hj
        rw [abs_le]; constructor <;> linarith
      have hc1 : ∀ j : ℝ, Continuous fun y => j - (-1) * h y := fun j =>
        continuous_const.sub (continuous_const.mul hh.1)
      have hb2 : ∀ y, |h' y| ≤ K * δ + 1 := fun y => (hh'.2 y).trans (by linarith)
      have h7 := carry_mono hF' hnn 0 hh'.1 (hc1 (K * δ)) hb2
        (hb1 _ (by rw [abs_of_nonneg hKδ])) (fun y => by
          have := (abs_le.mp (h3 y)).2
          linarith) 0
      have h8 := carry_mono hF' hnn 0 (hc1 (-(K * δ))) hh'.1
        (hb1 _ (by rw [abs_neg, abs_of_nonneg hKδ])) hb2 (fun y => by
          have := (abs_le.mp (h3 y)).1
          linarith) 0
      rw [carry_affine hF' hnn 0 hh.1 hh.2] at h7 h8
      rw [abs_le]; constructor <;> linarith
    have h9 : Real.exp (2 * (K * δ)) - 1 ≤ 2 * (K * δ) * Real.exp K := by
      have h10 := exp_sub_le (2 * (K * δ)) 0 K (by
        rw [abs_of_nonneg (by linarith)]; nlinarith) (by simpa using hK)
      rw [Real.exp_zero, sub_zero, abs_of_nonneg (by linarith : 0 ≤ 2 * (K * δ))] at h10
      exact (le_abs_self _).trans h10
    have h11 := abs_le.mp h5
    have h12 := abs_le.mp h6
    rw [abs_le]
    constructor <;> nlinarith
  · have h2 := (gam_bounded (hok.nonneg le_rfl) 0 (top 0 l + w)).2 0
    have h3 := (gam_bounded hnn 0 (top 0 l + w)).2 0
    have h4 : 1 ≤ (K + 2 * K * Real.exp K + 2) * δ := by
      have : 0 ≤ (K + 2 * K * Real.exp K) * δ := by positivity
      nlinarith [not_le.mp hδ]
    rw [abs_le]
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

end SpinGlass.Gap
