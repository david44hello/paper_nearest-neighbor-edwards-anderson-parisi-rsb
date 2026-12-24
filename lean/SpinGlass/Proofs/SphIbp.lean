-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.SphIbpFin

/-! Gaussian integration by parts under the reweighted measure, for fixed samples. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace SpinGlass.Sph

variable {β Q : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : Ω → Hil → ℝ}

/-! Helpers. Those that SphModelIbp needs too are public, in the namespace `Ibp`. -/
namespace Ibp

/-! ### Elementary bounds -/

theorem cosh_le (x : ℝ) : Real.cosh x ≤ Real.exp |x| := by
  rw [← Real.cosh_abs, Real.cosh_eq]
  have : Real.exp (-|x|) ≤ Real.exp |x| := Real.exp_le_exp.mpr (by linarith [abs_nonneg x])
  linarith

theorem sinh_le (x : ℝ) : |Real.sinh x| ≤ Real.cosh x := by
  rw [abs_le]
  constructor
  · have := Real.exp_pos x
    rw [Real.sinh_eq, Real.cosh_eq]; linarith
  · exact (Real.sinh_lt_cosh x).le

theorem field_left (hY : IsField β P Y) (v : Hil) : Measurable fun ω => Y ω v :=
  hY.meas.comp measurable_prodMk_right

theorem field_right (hY : IsField β P Y) (ω : Ω) : Measurable (Y ω) :=
  hY.meas.comp measurable_prodMk_left

theorem inner_meas (v : Hil) : Measurable fun w : Hil => (inner ℝ v w : ℝ) :=
  (continuous_const.inner continuous_id).measurable

theorem inner_bound {v w : Hil} (hv : ‖v‖ ^ 2 = Q) (hw : ‖w‖ ^ 2 = Q) :
    |(inner ℝ v w : ℝ)| ≤ Q := by
  refine (abs_real_inner_le_norm v w).trans ?_
  nlinarith [sq_nonneg (‖v‖ - ‖w‖)]

/-! ### The normalization -/

/-- For almost every field the normalization is finite. -/
theorem cosh_integrable (hY : IsField β P Y) (G : Measure Hil) [IsProbabilityMeasure G]
    (hG : ∀ᵐ w ∂G, ‖w‖ ^ 2 = Q) : ∀ᵐ ω ∂P, Integrable (fun w => Real.cosh (Y ω w)) G := by
  have hm : Measurable fun z : Ω × Hil => Real.cosh (Y z.1 z.2) :=
    Real.measurable_cosh.comp hY.meas
  have hle (w : Hil) (ω : Ω) : ‖Real.cosh (Y ω w)‖ ≤ Real.exp (1 * |Y ω w|) := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _), one_mul]
    exact cosh_le _
  have hi (w : Hil) : Integrable (fun ω => Real.cosh (Y ω w)) P :=
    (field_exp hY 1 w).1.mono' (hm.comp measurable_prodMk_right).aestronglyMeasurable
      (Eventually.of_forall (hle w))
  have h : Integrable (fun z : Ω × Hil => Real.cosh (Y z.1 z.2)) (P.prod G) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall hi, ?_⟩
    refine Integrable.of_bound (hm.aestronglyMeasurable.norm.prod_swap.integral_prod_right')
      (2 * Real.exp (1 ^ 2 * β ^ 2 * Q / 2)) ?_
    filter_upwards [hG] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun ω => norm_nonneg _), ← hw]
    exact (integral_mono (hi w).norm (field_exp hY 1 w).1 (hle w)).trans (field_exp hY 1 w).2
  exact h.prod_right_ae

theorem one_le_norm {G : Measure Hil} [IsProbabilityMeasure G] {y : Hil → ℝ}
    (h : Integrable (fun w => Real.cosh (y w)) G) : 1 ≤ ∫ w, Real.cosh (y w) ∂G := by
  calc (1 : ℝ) = ∫ _, (1 : ℝ) ∂G := by simp
    _ ≤ _ := integral_mono (integrable_const _) h fun w => Real.one_le_cosh _

/-! ### A sequence of points along which the means converge -/

theorem lln (G : Measure Hil) [IsProbabilityMeasure G] {φ : Hil → ℝ} (hm : Measurable φ)
    (hφ : Integrable φ G) : ∀ᵐ w ∂Measure.infinitePi fun _ : ℕ => G,
      Tendsto (fun N : ℕ => (∑ l ∈ Finset.range N, φ (w l)) / N) atTop (𝓝 (∫ x, φ x ∂G)) := by
  have he (l : ℕ) := measurePreserving_eval_infinitePi (fun _ : ℕ => G) l
  have hint : Integrable (fun w : ℕ → Hil => φ (w 0)) (Measure.infinitePi fun _ : ℕ => G) :=
    (he 0).integrable_comp_of_integrable hφ
  have hind : iIndepFun (fun (l : ℕ) (w : ℕ → Hil) => φ (w l))
      (Measure.infinitePi fun _ : ℕ => G) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => G) (X := fun _ => φ) fun _ => hm
  have h := strong_law_ae_real (fun (l : ℕ) (w : ℕ → Hil) => φ (w l)) hint
    (fun a b hab => hind.indepFun hab) fun l => by
      refine ⟨(hm.comp (measurable_pi_apply l)).aemeasurable,
        (hm.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
      have (l : ℕ) : (Measure.infinitePi fun _ : ℕ => G).map (fun w => φ (w l)) = G.map φ := by
        rw [← (he l).map_eq, Measure.map_map hm (measurable_pi_apply l), (he l).map_eq]
        rfl
      rw [this l, this 0]
  have h0 : ∫ w, φ (w 0) ∂(Measure.infinitePi fun _ : ℕ => G) = ∫ x, φ x ∂G := by
    conv_rhs => rw [← (he 0).map_eq]
    exact (integral_map (measurable_pi_apply 0).aemeasurable
      (by rw [(he 0).map_eq]; exact hm.aestronglyMeasurable)).symm
  rw [h0] at h
  exact h

/-- The mean of `k+1` values. -/
def mean (φ : Hil → ℝ) (w : ℕ → Hil) (k : ℕ) : ℝ :=
  (∑ l : Fin (k + 1), φ (w l)) / ((k + 1 : ℕ) : ℝ)

theorem good_points (hY : IsField β P Y) (G : Measure Hil) [IsProbabilityMeasure G]
    (hG : ∀ᵐ w ∂G, ‖w‖ ^ 2 = Q) (e : Hil) (he : ‖e‖ ^ 2 = Q) :
    ∃ w : ℕ → Hil, (∀ l, ‖w l‖ ^ 2 = Q) ∧ ∀ᵐ ω ∂P,
      Tendsto (mean (fun x => Real.cosh (Y ω x)) w) atTop (𝓝 (∫ x, Real.cosh (Y ω x) ∂G)) ∧
      Tendsto (mean (fun x => inner ℝ e x * Real.sinh (Y ω x)) w) atTop
        (𝓝 (∫ x, inner ℝ e x * Real.sinh (Y ω x) ∂G)) := by
  have hc : Measurable fun z : Ω × Hil => Real.cosh (Y z.1 z.2) :=
    Real.measurable_cosh.comp hY.meas
  have hs : Measurable fun z : Ω × Hil => (inner ℝ e z.2 : ℝ) * Real.sinh (Y z.1 z.2) :=
    ((inner_meas e).comp measurable_snd).mul (Real.measurable_sinh.comp hY.meas)
  have key {φ : Ω × Hil → ℝ} (hφ : Measurable φ)
      (hi : ∀ᵐ ω ∂P, Integrable (fun x => φ (ω, x)) G) :
      ∀ᵐ w ∂Measure.infinitePi fun _ : ℕ => G, ∀ᵐ ω ∂P,
        Tendsto (mean (fun x => φ (ω, x)) w) atTop (𝓝 (∫ x, φ (ω, x) ∂G)) := by
    have h1 : ∀ᵐ ω ∂P, ∀ᵐ w ∂Measure.infinitePi fun _ : ℕ => G,
        Tendsto (mean (fun x => φ (ω, x)) w) atTop (𝓝 (∫ x, φ (ω, x) ∂G)) := by
      filter_upwards [hi] with ω hω
      filter_upwards [lln G (hφ.comp measurable_prodMk_left) hω] with w hw
      refine (hw.comp (tendsto_add_atTop_nat 1)).congr fun k => ?_
      simp only [Function.comp_apply, mean]
      rw [Finset.sum_range fun l => φ (ω, w l)]
    refine (Measure.ae_ae_comm ?_).mp h1
    refine measurableSet_tendsto_fun (fun k => ?_)
      ((hφ.stronglyMeasurable.integral_prod_right').measurable.comp measurable_fst)
    refine Measurable.div_const (Finset.measurable_fun_sum _ fun l _ => ?_) _
    exact hφ.comp (measurable_fst.prodMk ((measurable_pi_apply _).comp measurable_snd))
  have h1 := key hc (cosh_integrable hY G hG)
  have h2 := key hs (by
    filter_upwards [cosh_integrable hY G hG] with ω hω
    refine (hω.const_mul Q).mono' (hs.comp measurable_prodMk_left).aestronglyMeasurable ?_
    filter_upwards [hG] with w hw
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (inner_bound he hw) (sinh_le _) (abs_nonneg _)
      ((abs_nonneg _).trans (inner_bound he hw)))
  have h3 : ∀ᵐ w ∂Measure.infinitePi fun _ : ℕ => G, ∀ l, ‖w l‖ ^ 2 = Q :=
    ae_all_iff.mpr fun l =>
      (measurePreserving_eval_infinitePi (fun _ : ℕ => G) l).quasiMeasurePreserving.ae hG
  obtain ⟨w, w1, w2, w3⟩ := (h1.and (h2.and h3)).exists
  exact ⟨w, w3, w1.and w2⟩

theorem mean_cosh (y : Hil → ℝ) (w : ℕ → Hil) (k : ℕ) :
    1 ≤ mean (fun x => Real.cosh (y x)) w k := by
  have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  rw [mean, le_div_iff₀ hk, one_mul]
  calc ((k + 1 : ℕ) : ℝ) = ∑ _l : Fin (k + 1), (1 : ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun l _ => Real.one_le_cosh _

theorem mean_sinh {e : Hil} (he : ‖e‖ ^ 2 = Q) (y : Hil → ℝ) {w : ℕ → Hil}
    (hw : ∀ l, ‖w l‖ ^ 2 = Q) (k : ℕ) :
    |mean (fun x => inner ℝ e x * Real.sinh (y x)) w k| ≤
      Q * mean (fun x => Real.cosh (y x)) w k := by
  have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  rw [mean, mean, abs_div, abs_of_pos hk, ← mul_div_assoc, Finset.mul_sum]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun l _ => ?_)) hk.le
  rw [abs_mul]
  exact mul_le_mul (inner_bound he (hw l)) (sinh_le _) (abs_nonneg _)
    ((abs_nonneg _).trans (inner_bound he (hw l)))

/-! ### The envelope -/

theorem envelope_le {n : ℕ} [Nonempty (Fin n)] {K : ℝ} (hK : 0 ≤ K) (y : Fin n → ℝ) :
    Real.exp (K * ∑ k, |y k|) ≤ ∑ k, Real.exp (K * n * |y k|) := by
  obtain ⟨m, hmax⟩ := Finite.exists_max fun k => |y k|
  have h1 : ∑ k, |y k| ≤ n * |y m| := by
    calc ∑ k, |y k| ≤ ∑ _k : Fin n, |y m| := Finset.sum_le_sum fun k _ => hmax k
      _ = n * |y m| := by simp
  calc Real.exp (K * ∑ k, |y k|) ≤ Real.exp (K * n * |y m|) :=
        Real.exp_le_exp.mpr (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 hK)
    _ ≤ _ := Finset.single_le_sum (f := fun k => Real.exp (K * n * |y k|))
        (fun k _ => (Real.exp_pos _).le) (Finset.mem_univ m)

theorem envelope (hY : IsField β P Y) {n : ℕ} (v : Fin n → Hil) (i : Fin n) {K : ℝ}
    (hK : 0 ≤ K) : Integrable (fun ω => Real.exp (K * ∑ k, |Y ω (v k)|)) P := by
  have hm : Measurable fun ω => Real.exp (K * ∑ k, |Y ω (v k)|) :=
    Real.measurable_exp.comp ((Finset.measurable_fun_sum _ fun k _ =>
      continuous_abs.measurable.comp (field_left hY (v k))).const_mul K)
  have : Nonempty (Fin n) := ⟨i⟩
  refine (integrable_finsetSum Finset.univ fun k _ => (field_exp hY (K * n) (v k)).1).mono'
    hm.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp]
  exact envelope_le hK fun k => Y ω (v k)

theorem prod_cosh_le {n : ℕ} (y : Fin n → ℝ) :
    ∏ k, Real.cosh (y k) ≤ Real.exp (∑ k, |y k|) := by
  rw [Real.exp_sum]
  gcongr with k
  exact cosh_le _

theorem envelope_bound (hY : IsField β P Y) {n : ℕ} (v : Fin n → Hil) (hv : ∀ k, ‖v k‖ ^ 2 = Q)
    (i : Fin n) {K : ℝ} (hK : 0 ≤ K) :
    ∫ ω, Real.exp (K * ∑ k, |Y ω (v k)|) ∂P ≤
      n * (2 * Real.exp ((K * n) ^ 2 * β ^ 2 * Q / 2)) := by
  have : Nonempty (Fin n) := ⟨i⟩
  calc ∫ ω, Real.exp (K * ∑ k, |Y ω (v k)|) ∂P
      ≤ ∫ ω, ∑ k, Real.exp (K * n * |Y ω (v k)|) ∂P := by
        refine integral_mono (envelope hY v i hK)
          (integrable_finsetSum Finset.univ fun k _ => (field_exp hY (K * n) (v k)).1) fun ω => ?_
        exact envelope_le hK fun k => Y ω (v k)
    _ = ∑ k, ∫ ω, Real.exp (K * n * |Y ω (v k)|) ∂P :=
        integral_finsetSum _ fun k _ => (field_exp hY (K * n) (v k)).1
    _ ≤ ∑ _k : Fin n, 2 * Real.exp ((K * n) ^ 2 * β ^ 2 * Q / 2) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h := (field_exp hY (K * n) (v k)).2
        rwa [hv k] at h
    _ = _ := by simp

theorem measurable_tanh : Measurable Real.tanh := by
  have : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [this]
  exact Real.measurable_sinh.div Real.measurable_cosh

/-! Bounds of the three integrands by the envelope. -/

section Terms
variable {f : ℝ → ℝ} {D : ℝ} {m : ℕ}

theorem le_total (y : Fin m → ℝ) (k : Fin m) : |y k| ≤ ∑ k, |y k| :=
  Finset.single_le_sum (f := fun k => |y k|) (fun k _ => abs_nonneg _) (Finset.mem_univ k)

theorem test_le (hD0 : 0 ≤ D) (hD : ∀ x, |f x| ≤ D * Real.exp (D * |x|)) (y : Fin m → ℝ)
    (j : Fin m) : |f (y j)| ≤ D * Real.exp (D * ∑ k, |y k|) :=
  (hD _).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_total y j) hD0)) hD0)

theorem first_le (hD0 : 0 ≤ D) (hD : ∀ x, |f x| ≤ D * Real.exp (D * |x|)) (y : Fin m → ℝ)
    (i j : Fin m) : |y i * f (y j)| ≤ D * Real.exp ((D + 1) * ∑ k, |y k|) := by
  have h1 : |y i| ≤ Real.exp (∑ k, |y k|) :=
    (le_total y i).trans (by linarith [Real.add_one_le_exp (∑ k, |y k|)])
  rw [abs_mul]
  calc |y i| * |f (y j)| ≤ Real.exp (∑ k, |y k|) * (D * Real.exp (D * ∑ k, |y k|)) :=
        mul_le_mul h1 (test_le hD0 hD y j) (abs_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [add_mul, one_mul, Real.exp_add]; ring

theorem second_le (hQ : 0 ≤ Q) (hD0 : 0 ≤ D) (hD : ∀ x, |f x| ≤ D * Real.exp (D * |x|))
    {f' : ℝ → ℝ} (hD' : ∀ x, |f' x| ≤ D * Real.exp (D * |x|)) (y : Fin m → ℝ) (j : Fin m) {n : ℕ}
    {a : ℝ} (ha : |a| ≤ Q) {b t : Fin n → ℝ} (hb : ∀ l, |b l| ≤ Q) :
    |a * f' (y j) + f (y j) * ∑ l, b l * Real.tanh (t l)| ≤
      (Q * D + D * (n * Q)) * Real.exp (D * ∑ k, |y k|) := by
  have h2 : |∑ l, b l * Real.tanh (t l)| ≤ n * Q := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ l, |b l * Real.tanh (t l)| ≤ ∑ _l : Fin n, Q := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_tanh_lt_one _).le).trans (hb l)
      _ = n * Q := by simp
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  calc |a| * |f' (y j)| + |f (y j)| * |∑ l, b l * Real.tanh (t l)|
      ≤ Q * (D * Real.exp (D * ∑ k, |y k|)) + D * Real.exp (D * ∑ k, |y k|) * (n * Q) :=
        add_le_add (mul_le_mul ha (test_le hD0 hD' y j) (abs_nonneg _) hQ)
          (mul_le_mul (test_le hD0 hD y j) h2 (abs_nonneg _) (by positivity))
    _ = _ := by ring

end Terms

/-- Dominated convergence for a bounded factor. -/
theorem limit_bounded {a : Ω → ℝ} (ha : Integrable a P) {q : ℕ → Ω → ℝ} {q' : Ω → ℝ}
    (hq : ∀ k, Measurable (q k)) {B : ℝ} (hB : ∀ k ω, |q k ω| ≤ B)
    (hl : ∀ᵐ ω ∂P, Tendsto (fun k => q k ω) atTop (𝓝 (q' ω))) :
    Tendsto (fun k => ∫ ω, a ω * q k ω ∂P) atTop (𝓝 (∫ ω, a ω * q' ω ∂P)) := by
  refine tendsto_integral_of_dominated_convergence (fun ω => |a ω| * B)
    (fun k => ha.aestronglyMeasurable.mul (hq k).aestronglyMeasurable) (ha.abs.mul_const B)
    (fun k => Eventually.of_forall fun ω => ?_) (hl.mono fun ω hω => hω.const_mul _)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hB k ω) (abs_nonneg _)

end Ibp

open Ibp

/-- The derivative of the normalization brings one more sample `w`. -/
theorem field_ibp (hY : IsField β P Y) (G : Measure Hil) [IsProbabilityMeasure G]
    (hG : ∀ᵐ w ∂G, ‖w‖ ^ 2 = Q) {n : ℕ} (v : Fin n → Hil) (hv : ∀ k, ‖v k‖ ^ 2 = Q)
    (i j : Fin n) {f : ℝ → ℝ} (hf : Test f) :
    ∫ ω, Y ω (v i) * f (Y ω (v j)) * boostDensity G (Y ω) v ∂P =
      β ^ 2 * (∫ ω, (inner ℝ (v i) (v j) * deriv f (Y ω (v j)) +
          f (Y ω (v j)) * ∑ l, inner ℝ (v i) (v l) * Real.tanh (Y ω (v l))) *
            boostDensity G (Y ω) v ∂P -
        n * ∫ ω, ∫ w, f (Y ω (v j)) * (inner ℝ (v i) w * Real.tanh (Y ω w)) *
          boostDensity G (Y ω) (Fin.snoc v w : Fin (n + 1) → Hil) ∂G ∂P) := by
  obtain ⟨w, hw, hlim⟩ := good_points hY G hG (v i) (hv i)
  have hf' := hf
  obtain ⟨hfc, -, D, hD⟩ := hf
  have hD0 : 0 ≤ D := by
    have := (abs_nonneg _).trans (hD 0).1
    simpa using this
  have hQ : 0 ≤ Q := (sq_nonneg _).trans_eq (hv i)
  have mY (k : Fin n) : Measurable fun ω => Y ω (v k) := field_left hY (v k)
  have mf : Measurable fun ω => f (Y ω (v j)) := hfc.continuous.measurable.comp (mY j)
  have mf' : Measurable fun ω => deriv f (Y ω (v j)) :=
    (hfc.continuous_deriv le_rfl).measurable.comp (mY j)
  have mZ (k : ℕ) : Measurable fun ω => mean (fun x => Real.cosh (Y ω x)) w k :=
    (Finset.measurable_fun_sum _ fun l _ =>
      Real.measurable_cosh.comp (field_left hY _)).div_const _
  have mS (k : ℕ) : Measurable fun ω => mean (fun x => inner ℝ (v i) x * Real.sinh (Y ω x)) w k :=
    (Finset.measurable_fun_sum _ fun l _ =>
      (Real.measurable_sinh.comp (field_left hY _)).const_mul _).div_const _
  let S : Ω → ℝ := fun ω => ∑ k, |Y ω (v k)|
  have hS0 (ω : Ω) : 0 ≤ S ω := Finset.sum_nonneg fun k _ => abs_nonneg _
  let c : Ω → ℝ := fun ω => ∏ k, Real.cosh (Y ω (v k))
  have mc : Measurable c := Finset.measurable_prod _ fun k _ => Real.measurable_cosh.comp (mY k)
  have hc0 (ω : Ω) : 0 ≤ c ω := Finset.prod_nonneg fun k _ => (Real.cosh_pos _).le
  have hc1 (ω : Ω) : c ω ≤ Real.exp (S ω) := prod_cosh_le _
  -- the three integrands without the normalization
  let a₁ : Ω → ℝ := fun ω => Y ω (v i) * f (Y ω (v j)) * c ω
  let a₂ : Ω → ℝ := fun ω => (inner ℝ (v i) (v j) * deriv f (Y ω (v j)) +
    f (Y ω (v j)) * ∑ l, inner ℝ (v i) (v l) * Real.tanh (Y ω (v l))) * c ω
  let a₃ : Ω → ℝ := fun ω => f (Y ω (v j)) * c ω
  have hDf := fun x => (hD x).1
  have hDf' := fun x => (hD x).2
  have i₁ : Integrable a₁ P := by
    refine ((envelope hY v i (K := D + 2) (by linarith)).const_mul D).mono'
      (((mY i).mul mf).mul mc).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc0 ω)]
    refine (mul_le_mul (first_le hD0 hDf (fun k => Y ω (v k)) i j) (hc1 ω) (hc0 ω)
      (by positivity)).trans (le_of_eq ?_)
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    simp only [S]
    ring
  have i₃ : Integrable a₃ P := by
    refine ((envelope hY v i (K := D + 1) (by linarith)).const_mul D).mono'
      (mf.mul mc).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc0 ω)]
    refine (mul_le_mul (test_le hD0 hDf (fun k => Y ω (v k)) j) (hc1 ω) (hc0 ω)
      (by positivity)).trans (le_of_eq ?_)
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    simp only [S]
    ring
  have i₂ : Integrable a₂ P := by
    have ms : Measurable fun ω => ∑ l, (inner ℝ (v i) (v l) : ℝ) * Real.tanh (Y ω (v l)) :=
      Finset.measurable_fun_sum _ fun l _ => (measurable_tanh.comp (mY l)).const_mul _
    refine ((envelope hY v i (K := D + 1) (by linarith)).const_mul (Q * D + D * (n * Q))).mono'
      ((((mf'.const_mul _).add (mf.mul ms))).mul mc).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc0 ω)]
    refine (mul_le_mul (second_le hQ hD0 hDf hDf' (fun k => Y ω (v k)) j
      (inner_bound (hv i) (hv j)) (t := fun l => Y ω (v l)) fun l => inner_bound (hv i) (hv l))
      (hc1 ω) (hc0 ω) (by positivity)).trans (le_of_eq ?_)
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    simp only [S]
    ring
  -- the identity for finitely many points
  have hfin (k : ℕ) : ∫ ω, a₁ ω * (mean (fun x => Real.cosh (Y ω x)) w k ^ n)⁻¹ ∂P =
      β ^ 2 * (∫ ω, a₂ ω * (mean (fun x => Real.cosh (Y ω x)) w k ^ n)⁻¹ ∂P -
        n * ∫ ω, a₃ ω * (mean (fun x => inner ℝ (v i) x * Real.sinh (Y ω x)) w k *
          (mean (fun x => Real.cosh (Y ω x)) w k ^ (n + 1))⁻¹) ∂P) := by
    have h := field_ibp_points hY k.succ_pos v (fun l : Fin (k + 1) => w l) i j hf'
      (Z := fun ω => mean (fun x => Real.cosh (Y ω x)) w k) fun _ => rfl
    have e1 : ∫ ω, a₁ ω * (mean (fun x => Real.cosh (Y ω x)) w k ^ n)⁻¹ ∂P =
        ∫ ω, Y ω (v i) * f (Y ω (v j)) * ((∏ k, Real.cosh (Y ω (v k))) /
          mean (fun x => Real.cosh (Y ω x)) w k ^ n) ∂P :=
      integral_congr_ae (Eventually.of_forall fun ω => by simp only [a₁, c]; ring)
    rw [e1, h]
    congr 2
    · exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [a₂, c]; ring)
    · congr 1
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [a₃, c, mean]
      ring
  -- the limits
  have hZ1 (k : ℕ) (ω : Ω) : 1 ≤ mean (fun x => Real.cosh (Y ω x)) w k := mean_cosh (Y ω) w k
  have hZn (m k : ℕ) (ω : Ω) : |(mean (fun x => Real.cosh (Y ω x)) w k ^ m)⁻¹| ≤ 1 := by
    have h := one_le_pow₀ (n := m) (hZ1 k ω)
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ h
  have hci := cosh_integrable hY G hG
  have lZ (m : ℕ) : ∀ᵐ ω ∂P, Tendsto (fun k => (mean (fun x => Real.cosh (Y ω x)) w k ^ m)⁻¹)
      atTop (𝓝 ((∫ x, Real.cosh (Y ω x) ∂G) ^ m)⁻¹) := by
    filter_upwards [hlim, hci] with ω h1 h2
    have : (∫ x, Real.cosh (Y ω x) ∂G) ^ m ≠ 0 :=
      pow_ne_zero _ (one_pos.trans_le (one_le_norm h2)).ne'
    exact (h1.1.pow m).inv₀ this
  have t₁ := limit_bounded i₁ (fun k => ((mZ k).pow_const n).inv) (hZn n) (lZ n)
  have t₂ := limit_bounded i₂ (fun k => ((mZ k).pow_const n).inv) (hZn n) (lZ n)
  have t₃ := limit_bounded i₃ (q := fun k ω => mean (fun x => inner ℝ (v i) x *
    Real.sinh (Y ω x)) w k * (mean (fun x => Real.cosh (Y ω x)) w k ^ (n + 1))⁻¹)
    (fun k => (mS k).mul ((mZ k).pow_const (n + 1)).inv) (B := Q)
    (q' := fun ω => (∫ x, inner ℝ (v i) x * Real.sinh (Y ω x) ∂G) *
      ((∫ x, Real.cosh (Y ω x) ∂G) ^ (n + 1))⁻¹) (fun k ω => by
      have h1 := mean_sinh (hv i) (Y ω) hw k
      have h2 := hZ1 k ω
      have h3 := hZn n k ω
      have h0 : (0 : ℝ) < mean (fun x => Real.cosh (Y ω x)) w k := one_pos.trans_le h2
      rw [abs_of_nonneg (by positivity)] at h3
      rw [abs_mul, abs_of_nonneg (a := (mean (fun x => Real.cosh (Y ω x)) w k ^ (n + 1))⁻¹)
        (by positivity)]
      calc _ ≤ Q * mean (fun x => Real.cosh (Y ω x)) w k *
            (mean (fun x => Real.cosh (Y ω x)) w k ^ (n + 1))⁻¹ :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = Q * (mean (fun x => Real.cosh (Y ω x)) w k ^ n)⁻¹ := by
            rw [pow_succ]; field_simp
        _ ≤ Q := mul_le_of_le_one_right hQ h3) (by
      filter_upwards [hlim, lZ (n + 1)] with ω h1 h2
      exact h1.2.mul h2)
  have huniq := tendsto_nhds_unique t₁ (((t₂.sub (t₃.const_mul (n : ℝ))).const_mul
    (β ^ 2)).congr fun k => (hfin k).symm)
  -- back to the density
  have e1 : ∫ ω, Y ω (v i) * f (Y ω (v j)) * boostDensity G (Y ω) v ∂P =
      ∫ ω, a₁ ω * ((∫ x, Real.cosh (Y ω x) ∂G) ^ n)⁻¹ ∂P :=
    integral_congr_ae (Eventually.of_forall fun ω => by simp only [a₁, c, boostDensity]; ring)
  rw [e1, huniq]
  congr 2
  · exact integral_congr_ae (Eventually.of_forall fun ω => by
      simp only [a₂, c, boostDensity]; ring)
  · congr 1
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only
    have e (x : Hil) : f (Y ω (v j)) * (inner ℝ (v i) x * Real.tanh (Y ω x)) *
        boostDensity G (Y ω) (Fin.snoc v x : Fin (n + 1) → Hil) =
        a₃ ω * ((∫ x, Real.cosh (Y ω x) ∂G) ^ (n + 1))⁻¹ *
          (inner ℝ (v i) x * Real.sinh (Y ω x)) := by
      have h1 : Real.tanh (Y ω x) * Real.cosh (Y ω x) = Real.sinh (Y ω x) := by
        rw [Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ (Real.cosh_pos _).ne']
      simp only [boostDensity, a₃, c, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      rw [← h1]
      ring
    simp only [e]
    rw [integral_const_mul]
    ring

end SpinGlass.Sph
