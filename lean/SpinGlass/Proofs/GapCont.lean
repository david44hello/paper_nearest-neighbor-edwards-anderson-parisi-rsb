-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.GapVal

/-! The second moment is continuous in the level. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass.Gap

private theorem cont_lip {f : ℝ → ℝ} (hf : Lip1 f) : Continuous f :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
    simpa [Real.dist_eq] using hf x y).continuous

/-- Change of variable to a standard Gaussian. -/
private theorem to_std (w : ℝ) {F : ℝ → ℝ} (hF : Continuous F) :
    ∫ z, F z ∂gaussianReal 0 w.toNNReal =
      ∫ z, F (Real.sqrt (max w 0) * z) ∂gaussianReal 0 1 := by
  have h1 : (gaussianReal 0 1).map (fun z => Real.sqrt (max w 0) * z) =
      gaussianReal 0 w.toNNReal := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      simp [Real.sq_sqrt (le_max_right w 0), Real.coe_toNNReal']
  rw [← h1, integral_map (by fun_prop) hF.aestronglyMeasurable]

/-- Continuity of Gaussian integrals with a parameter, for functions of exponential growth. -/
private theorem param_continuous {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {H : X → ℝ → ℝ} {w y : X → ℝ} (hH : Continuous fun z : X × ℝ => H z.1 z.2) (hw : Continuous w)
    (hy : Continuous y) {A : X → ℝ} (hA : Continuous A) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ i z, |H i (y i + z)| ≤ Real.exp (A i + B * |z|)) :
    Continuous fun i => ∫ z, H i (y i + z) ∂gaussianReal 0 (w i).toNNReal := by
  have hHi : ∀ i, Continuous (H i) := fun i => hH.comp (continuous_const.prodMk continuous_id)
  have heq : (fun i => ∫ z, H i (y i + z) ∂gaussianReal 0 (w i).toNNReal) = fun i =>
      ∫ z, H i (y i + Real.sqrt (max (w i) 0) * z) ∂gaussianReal 0 1 := funext fun i =>
    to_std (w i) ((hHi i).comp (continuous_const.add continuous_id))
  rw [heq, continuous_iff_continuousAt]
  intro i₀
  set r : X → ℝ := fun i => Real.sqrt (max (w i) 0) with hr
  have hrc : Continuous r := Real.continuous_sqrt.comp (hw.max continuous_const)
  have hr0 : ∀ i, 0 ≤ r i := fun i => Real.sqrt_nonneg _
  have hev : ∀ᶠ i in 𝓝 i₀, A i < A i₀ + 1 ∧ r i < r i₀ + 1 :=
    (hA.continuousAt.eventually_lt_const (by linarith)).and
      (hrc.continuousAt.eventually_lt_const (by linarith))
  have hdom : Integrable (fun z => Real.exp (A i₀ + 1 + B * (r i₀ + 1) * |z|))
      (gaussianReal 0 1) := by
    set t := B * (r i₀ + 1)
    have h1 := ((integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t).add
      (integrable_exp_mul_gaussianReal (-t))).const_mul (Real.exp (A i₀ + 1))
    refine h1.mono' (by fun_prop) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    simp only [Pi.add_apply]
    rcases abs_choice z with h | h <;> rw [h]
    · exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [mul_neg, ← neg_mul]; exact le_add_of_nonneg_left (Real.exp_pos _).le
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun i => ((hHi i).comp (by fun_prop)).aestronglyMeasurable) ?_ hdom
    (Eventually.of_forall fun z => ?_)
  · filter_upwards [hev] with i ⟨h1, h2⟩
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs]
    refine (hb i _).trans (Real.exp_le_exp.mpr ?_)
    rw [abs_mul, abs_of_nonneg (hr0 i)]
    have h3 : r i * |z| ≤ (r i₀ + 1) * |z| := mul_le_mul_of_nonneg_right h2.le (abs_nonneg z)
    have h4 := mul_le_mul_of_nonneg_left h3 hB
    linarith
  · have h1 : Continuous fun i => H i (y i + r i * z) :=
      hH.comp (continuous_id.prodMk (hy.add (hrc.mul continuous_const)))
    exact h1.tendsto i₀

private theorem lip_growth {f : ℝ → ℝ} (hf : Lip1 f) (y z : ℝ) : |f (y + z)| ≤ |f y| + |z| := by
  have h1 := hf (y + z) y
  rw [add_sub_cancel_left] at h1
  have h2 := abs_sub_abs_le_abs_sub (f (y + z)) (f y)
  linarith

private theorem exp_growth {f : ℝ → ℝ} (hf : Lip1 f) (m y z : ℝ) :
    m * f (y + z) ≤ |m| * |f y| + |m| * |z| := by
  calc m * f (y + z) ≤ |m * f (y + z)| := le_abs_self _
    _ = |m| * |f (y + z)| := abs_mul _ _
    _ ≤ |m| * (|f y| + |z|) := mul_le_mul_of_nonneg_left (lip_growth hf y z) (abs_nonneg m)
    _ = _ := by ring

/-- Continuity of the tilted mean in the variance, the function and the position. -/
theorem tilt_continuous {m : ℝ} {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {f g : X → ℝ → ℝ} {w y : X → ℝ} (hf : ∀ i, Lip1 (f i)) (hfc : Continuous fun z : X × ℝ => f z.1 z.2)
    {C : ℝ} (hg : ∀ i x, |g i x| ≤ C) (hgc : Continuous fun z : X × ℝ => g z.1 z.2)
    (hw : Continuous w) (hy : Continuous y) :
    Continuous fun i => tilt m (w i) (f i) (g i) (y i) := by
  have hfy : Continuous fun i => f i (y i) := hfc.comp (continuous_id.prodMk hy)
  have h1 : Continuous fun i => ∫ z, Real.exp (m * f i (y i + z))
      ∂gaussianReal 0 (w i).toNNReal :=
    param_continuous (H := fun i x => Real.exp (m * f i x))
      (Real.continuous_exp.comp (continuous_const.mul hfc)) hw hy
      (A := fun i => |m| * |f i (y i)|) (by fun_prop) (abs_nonneg m) fun i z => by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (exp_growth (hf i) m _ _)
  have h2 : Continuous fun i => ∫ z, Real.exp (m * f i (y i + z)) * g i (y i + z)
      ∂gaussianReal 0 (w i).toNNReal :=
    param_continuous (H := fun i x => Real.exp (m * f i x) * g i x)
      ((Real.continuous_exp.comp (continuous_const.mul hfc)).mul hgc) hw hy
      (A := fun i => |C| + |m| * |f i (y i)|) (by fun_prop) (abs_nonneg m) fun i z => by
        rw [abs_mul, abs_of_pos (Real.exp_pos _), add_assoc, Real.exp_add |C|, mul_comm]
        have h3 : |g i (y i + z)| ≤ Real.exp |C| :=
          (hg i _).trans ((le_abs_self C).trans (by linarith [Real.add_one_le_exp |C|]))
        exact mul_le_mul h3 (Real.exp_le_exp.mpr (exp_growth (hf i) m _ _))
          (Real.exp_pos _).le (Real.exp_pos _).le
  exact (h1.inv₀ fun i => (integral_exp_pos ((hf i).integrable_exp m (w i) (y i))).ne').mul h2

/-- Joint continuity of a step in the variance and the position. -/
theorem hopf_continuous (m : ℝ) {f : ℝ → ℝ} (hf : Lip1 f) :
    Continuous fun z : ℝ × ℝ => hopf m z.1 f z.2 := by
  have hc := cont_lip hf
  unfold hopf
  split_ifs with hm
  · refine param_continuous (X := ℝ × ℝ) (H := fun _ => f) (w := fun z => z.1) (y := fun z => z.2)
      (hc.comp continuous_snd) continuous_fst continuous_snd (A := fun z => |f z.2|)
      (hc.comp continuous_snd).abs zero_le_one fun z x => ?_
    have h1 := lip_growth hf z.2 x
    have h2 := Real.add_one_le_exp (|f z.2| + 1 * |x|)
    linarith
  · have h1 : Continuous fun z : ℝ × ℝ => ∫ x, Real.exp (m * f (z.2 + x))
        ∂gaussianReal 0 z.1.toNNReal :=
      param_continuous (X := ℝ × ℝ) (H := fun _ x => Real.exp (m * f x)) (w := fun z => z.1)
        (y := fun z => z.2) (by fun_prop) continuous_fst continuous_snd
        (A := fun z => |m| * |f z.2|) (by fun_prop) (abs_nonneg m) fun z x => by
          rw [abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr (exp_growth hf m _ _)
    exact continuous_const.mul (h1.log fun z =>
      (integral_exp_pos (hf.integrable_exp m z.1 z.2)).ne')

private theorem tanh_cont_aux : Continuous Real.tanh := by
  rw [show Real.tanh = fun y => Real.sinh y / Real.cosh y from funext Real.tanh_eq_sinh_div_cosh]
  exact Real.continuous_sinh.div Real.continuous_cosh fun y => (Real.cosh_pos y).ne'

/-- Joint continuity in the level and the position, with the level cut off at the start. -/
private theorem gam_joint : ∀ {l : Levels} {a p : ℝ}, Ok a p l → (∀ e ∈ l, 0 ≤ e.1) →
    Continuous fun z : ℝ × ℝ => gam p l (max z.1 p) z.2
  | [], _, p, _, _ => by
    simp only [gam]
    exact tilt_continuous (X := ℝ × ℝ) (f := fun _ => lcosh) (g := fun _ x => Real.tanh x ^ 2)
      (C := 1) (fun _ => lcosh_lip) ((cont_lip lcosh_lip).comp continuous_snd) (fun _ x => by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_tanh_lt_one x).le)
      ((tanh_cont_aux.comp continuous_snd).pow 2) (by fun_prop) continuous_snd
  | (m, q) :: l, a, p, hl, h0 => by
    have hm : 0 ≤ m := h0 (m, q) (by simp)
    have hnn : ∀ e ∈ l, 0 ≤ e.1 := fun e he => h0 e (by simp [he])
    have hΦ := val_lip hnn q
    have hmb := mean_bounded hnn q
    have hih := gam_joint hl.2.2.2 hnn
    -- the inner mean and the inner recursion
    have hu : Continuous fun z : ℝ × ℝ => tilt m (q - z.1) (val q l) (mean q l) z.2 :=
      tilt_continuous (X := ℝ × ℝ) (f := fun _ => val q l) (g := fun _ => mean q l) (C := 1)
        (fun _ => hΦ) ((cont_lip hΦ).comp continuous_snd) (fun _ => hmb.2)
        (hmb.1.comp continuous_snd) (continuous_const.sub continuous_fst) continuous_snd
    have hh : Continuous fun z : ℝ × ℝ => hopf m (q - z.1) (val q l) z.2 :=
      (hopf_continuous m hΦ).comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)
    have hfst : Continuous fun z : ℝ × ℝ => max z.1 p := continuous_fst.max continuous_const
    have h1 : Continuous fun z : ℝ × ℝ => tilt m (max z.1 p - p)
        (hopf m (q - max z.1 p) (val q l))
        (fun x => tilt m (q - max z.1 p) (val q l) (mean q l) x ^ 2) z.2 :=
      tilt_continuous (X := ℝ × ℝ) (f := fun z => hopf m (q - max z.1 p) (val q l))
        (g := fun z x => tilt m (q - max z.1 p) (val q l) (mean q l) x ^ 2) (C := 1)
        (fun _ => hopf_lip hm _ hΦ)
        (hh.comp ((hfst.comp continuous_fst).prodMk continuous_snd))
        (fun z x => by
          rw [abs_pow]
          exact pow_le_one₀ (abs_nonneg _) ((tilt_bounded m _ hΦ hmb.1 hmb.2).2 x))
        ((hu.comp ((hfst.comp continuous_fst).prodMk continuous_snd)).pow 2)
        (hfst.sub continuous_const) continuous_snd
    have h2 : Continuous fun z : ℝ × ℝ => tilt m (q - p) (val q l) (gam q l (max z.1 q)) z.2 :=
      tilt_continuous (X := ℝ × ℝ) (f := fun _ => val q l) (g := fun z => gam q l (max z.1 q))
        (C := 1) (fun _ => hΦ) ((cont_lip hΦ).comp continuous_snd) (fun z x => by
          have h3 := (gam_bounded hnn q (max z.1 q)).2 x
          rw [abs_of_nonneg h3.1]; exact h3.2)
        (hih.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
        continuous_const continuous_snd
    have heq : (fun z : ℝ × ℝ => gam p ((m, q) :: l) (max z.1 p) z.2) = fun z =>
        if z.1 ≤ q then tilt m (max z.1 p - p) (hopf m (q - max z.1 p) (val q l))
          (fun x => tilt m (q - max z.1 p) (val q l) (mean q l) x ^ 2) z.2
        else tilt m (q - p) (val q l) (gam q l (max z.1 q)) z.2 := funext fun z => by
      split_ifs with h
      · simp only [gam, ite_eq_left (max_le h hl.2.2.1)]
      · have h3 := (not_le.mp h).le
        rw [max_eq_left (hl.2.2.1.trans h3), max_eq_left h3, gam_cons hl h3]
    rw [heq]
    refine Continuous.if_le h1 h2 continuous_fst continuous_const fun z hz => ?_
    rw [hz, max_eq_left hl.2.2.1, max_self, ← gam_cons hl le_rfl]
    simp only [gam, ite_eq_left (le_refl q)]

theorem gam_continuousOn {a p : ℝ} {l : Levels} (hl : Ok a p l) (h0 : ∀ e ∈ l, 0 ≤ e.1) (x : ℝ) :
    ContinuousOn (fun V => gam p l V x) (Ici p) := by
  have h1 : Continuous fun V : ℝ => gam p l (max V p) x :=
    (gam_joint hl h0).comp (continuous_id.prodMk continuous_const)
  exact h1.continuousOn.congr fun V hV => by simp only [max_eq_left (mem_Ici.mp hV)]

end SpinGlass.Gap
