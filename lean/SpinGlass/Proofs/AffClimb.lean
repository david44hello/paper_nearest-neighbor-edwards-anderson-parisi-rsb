-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.AffDefs

/-! Simple rules for the recursion with numbered levels, and its behavior under addition of
two terminal exponentials. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass.Aff
variable {k : ℕ}

/-- Continuous functions of at most linear growth. -/
def Moderate (F : Vec k → ℝ) : Prop := Continuous F ∧ ∃ K, ∀ x, |F x| ≤ K * (1 + ‖x‖)

private lemma Moderate.bound {F : Vec k → ℝ} (hF : Moderate F) :
    ∃ K, 0 ≤ K ∧ ∀ x, |F x| ≤ K * (1 + ‖x‖) := by
  obtain ⟨_, K, hK⟩ := hF
  refine ⟨K, ?_, hK⟩
  have := (abs_nonneg _).trans (hK 0)
  simpa using this

private lemma Moderate.smul {F : Vec k → ℝ} (hF : Moderate F) {a : ℝ} (ha : 0 < a) :
    Moderate fun x => a * F x := by
  obtain ⟨hc, K, hK⟩ := hF
  refine ⟨continuous_const.mul hc, a * K, fun x => ?_⟩
  rw [abs_mul, abs_of_pos ha, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hK x) ha.le

theorem Moderate.log_add {F G : Vec k → ℝ} (hF : Moderate F) (hG : Moderate G) :
    Moderate fun x => Real.log (Real.exp (F x) + Real.exp (G x)) := by
  obtain ⟨K, hK0, hK⟩ := hF.bound
  obtain ⟨L, hL0, hL⟩ := hG.bound
  have hpos : ∀ x, 0 < Real.exp (F x) + Real.exp (G x) := fun x => by positivity
  refine ⟨((Real.continuous_exp.comp hF.1).add (Real.continuous_exp.comp hG.1)).log
    fun x => (hpos x).ne', K + L + Real.log 2, fun x => ?_⟩
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hx := norm_nonneg x
  have h1 : F x ≤ Real.log (Real.exp (F x) + Real.exp (G x)) := by
    rw [Real.le_log_iff_exp_le (hpos x)]
    linarith [Real.exp_pos (G x)]
  have h3 : Real.log (Real.exp (F x) + Real.exp (G x)) ≤ |F x| + |G x| + Real.log 2 := by
    rw [Real.log_le_iff_le_exp (hpos x), Real.exp_add, Real.exp_log (by norm_num)]
    have e1 : Real.exp (F x) ≤ Real.exp (|F x| + |G x|) :=
      Real.exp_le_exp.mpr (by linarith [le_abs_self (F x), abs_nonneg (G x)])
    have e2 : Real.exp (G x) ≤ Real.exp (|F x| + |G x|) :=
      Real.exp_le_exp.mpr (by linarith [le_abs_self (G x), abs_nonneg (F x)])
    linarith
  have h4 := hK x
  have h5 := hL x
  have h6 : Real.log 2 ≤ Real.log 2 * (1 + ‖x‖) := by nlinarith
  rw [abs_le]
  constructor
  · nlinarith [neg_abs_le (F x), abs_nonneg (G x)]
  · nlinarith

private instance gauss_gaussian (Q : Mat k) : IsGaussian (gauss Q) := by
  unfold gauss; infer_instance

private lemma exp_norm_integrable (Q : Mat k) (K : ℝ) :
    Integrable (fun z => Real.exp (K * ‖z‖)) (gauss Q) := by
  obtain ⟨C, hC, hi⟩ := IsGaussian.exists_integrable_exp_sq (gauss Q)
  refine (hi.const_mul (Real.exp (K ^ 2 / (4 * C)))).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h : K ^ 2 / (4 * C) + C * ‖z‖ ^ 2 - K * ‖z‖ = (K - 2 * C * ‖z‖) ^ 2 / (4 * C) := by
    field_simp
    ring
  have h2 : 0 ≤ (K - 2 * C * ‖z‖) ^ 2 / (4 * C) := by positivity
  linarith

private lemma upper {F : Vec k → ℝ} {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x, |F x| ≤ K * (1 + ‖x‖))
    {x : Vec k} {R : ℝ} (hx : ‖x‖ ≤ R) (z : Vec k) :
    Real.exp (F (x + z)) ≤ Real.exp (K * (1 + R)) * Real.exp (K * ‖z‖) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ((hK _).trans ?_))
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith [norm_add_le x z]) hK0

/-- Exponentials of moderate functions are integrable for every Gaussian law. -/
theorem Moderate.integrable_exp {F : Vec k → ℝ} (hF : Moderate F) (Q : Mat k) (x : Vec k) :
    Integrable (fun z => Real.exp (F (x + z))) (gauss Q) := by
  obtain ⟨K, hK0, hK⟩ := hF.bound
  have hc := hF.1
  refine ((exp_norm_integrable Q K).const_mul (Real.exp (K * (1 + ‖x‖)))).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact upper hK0 hK le_rfl z

private lemma step_moderate {a : ℝ} (ha : 0 < a) (Q : Mat k) {F : Vec k → ℝ} (hF : Moderate F) :
    Moderate (logStep a Q F) := by
  have hG := hF.smul ha
  obtain ⟨K, hK0, hK⟩ := hG.bound
  have hc := hG.1
  set I : Vec k → ℝ := fun x => ∫ z, Real.exp (a * F (x + z)) ∂gauss Q
  have hI : ∀ x, 0 < I x := fun x => integral_exp_pos (hG.integrable_exp Q x)
  have he : logStep a Q F = fun x => a⁻¹ * Real.log (I x) := by
    funext x
    rw [logStep, if_neg ha.ne']
  have hcI : Continuous I := by
    rw [continuous_iff_continuousAt]
    intro x₀
    refine continuousAt_of_dominated
      (bound := fun z => Real.exp (K * (1 + (‖x₀‖ + 1))) * Real.exp (K * ‖z‖))
      (Filter.Eventually.of_forall fun x => (hG.integrable_exp Q x).aestronglyMeasurable) ?_
      ((exp_norm_integrable Q K).const_mul _) (Filter.Eventually.of_forall fun z => ?_)
    · filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
      refine Filter.Eventually.of_forall fun z => ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine upper hK0 hK ?_ z
      rw [Metric.mem_ball, dist_eq_norm] at hx
      have := norm_add_le (x - x₀) x₀
      rw [sub_add_cancel] at this
      linarith
    · exact (Real.continuous_exp.comp (hc.comp (continuous_id.add continuous_const))).continuousAt
  rw [he]
  refine ⟨continuous_const.mul (hcI.log fun x => (hI x).ne'), ?_⟩
  set J := ∫ z : Vec k, Real.exp (K * ‖z‖) ∂gauss Q
  set J' := ∫ z : Vec k, Real.exp (-K * ‖z‖) ∂gauss Q
  have hJ : 0 < J := integral_exp_pos (exp_norm_integrable Q K)
  have hJ' : 0 < J' := integral_exp_pos (exp_norm_integrable Q (-K))
  have h1 : ∀ x, Real.log (I x) ≤ K * (1 + ‖x‖) + Real.log J := fun x => by
    rw [← Real.log_exp (K * (1 + ‖x‖)), ← Real.log_mul (Real.exp_pos _).ne' hJ.ne']
    refine Real.log_le_log (hI x) ?_
    simp only [J, ← integral_const_mul]
    exact integral_mono (hG.integrable_exp Q x) ((exp_norm_integrable Q K).const_mul _)
      fun z => upper hK0 hK le_rfl z
  have h2 : ∀ x, -(K * (1 + ‖x‖)) + Real.log J' ≤ Real.log (I x) := fun x => by
    rw [← Real.log_exp (-(K * (1 + ‖x‖))), ← Real.log_mul (Real.exp_pos _).ne' hJ'.ne']
    refine Real.log_le_log (mul_pos (Real.exp_pos _) hJ') ?_
    simp only [J', ← integral_const_mul]
    refine integral_mono ((exp_norm_integrable Q (-K)).const_mul _) (hG.integrable_exp Q x)
      fun z => ?_
    simp only
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have e1 := (abs_le.mp (hK (x + z))).1
    have e2 := mul_le_mul_of_nonneg_left (norm_add_le x z) hK0
    linarith
  refine ⟨a⁻¹ * (K + |Real.log J| + |Real.log J'|), fun x => ?_⟩
  rw [abs_mul, abs_of_pos (inv_pos.mpr ha), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr ha).le
  have hx := norm_nonneg x
  have m1 := mul_nonneg (abs_nonneg (Real.log J)) hx
  have m2 := mul_nonneg (abs_nonneg (Real.log J')) hx
  rw [abs_le]
  constructor
  · nlinarith [h2 x, neg_abs_le (Real.log J'), abs_nonneg (Real.log J)]
  · nlinarith [h1 x, le_abs_self (Real.log J), abs_nonneg (Real.log J')]

private lemma exp_logStep {a : ℝ} (ha : 0 < a) (Q : Mat k) {F : Vec k → ℝ} (hF : Moderate F)
    (x : Vec k) : Real.exp (a * logStep a Q F x) = ∫ z, Real.exp (a * F (x + z)) ∂gauss Q := by
  rw [logStep, if_neg ha.ne', ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul,
    Real.exp_log (integral_exp_pos ((hF.smul ha).integrable_exp Q x))]

variable {a : ℕ → ℝ} (Q : ℕ → Mat k) {F G : Vec k → ℝ}

theorem climb_moderate {n m : ℕ} (ha : ∀ i, m ≤ i → i < m + n → 0 < a i) (hF : Moderate F) :
    Moderate (climb a Q F n m) := by
  induction n generalizing m with
  | zero => exact hF
  | succ n ih =>
    exact step_moderate (ha m le_rfl (by omega)) _
      (ih fun i h1 h2 => ha i (by omega) (by omega))

theorem climb_mono {n m : ℕ} (ha : ∀ i, m ≤ i → i < m + n → 0 < a i) (hF : Moderate F)
    (hG : Moderate G) (h : ∀ x, F x ≤ G x) (x : Vec k) : climb a Q F n m x ≤ climb a Q G n m x := by
  induction n generalizing m x with
  | zero => exact h x
  | succ n ih =>
    have hs := ha m le_rfl (by omega)
    have ha' : ∀ i, m + 1 ≤ i → i < m + 1 + n → 0 < a i := fun i h1 h2 =>
      ha i (by omega) (by omega)
    have hf := climb_moderate Q ha' hF
    have hg := climb_moderate Q ha' hG
    have h1 : Real.exp (a m * climb a Q F (n + 1) m x) ≤
        Real.exp (a m * climb a Q G (n + 1) m x) := by
      rw [climb, climb, exp_logStep hs _ hf, exp_logStep hs _ hg]
      exact integral_mono ((hf.smul hs).integrable_exp _ x) ((hg.smul hs).integrable_exp _ x)
        fun z => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ih ha' _) hs.le)
    exact le_of_mul_le_mul_left (Real.exp_le_exp.mp h1) hs

theorem climb_shift {n m : ℕ} (ha : ∀ i, m ≤ i → i < m + n → 0 < a i) (hF : Moderate F) (t : ℝ)
    (x : Vec k) : climb a Q (fun x => F x + t) n m x = climb a Q F n m x + t := by
  induction n generalizing m x with
  | zero => rfl
  | succ n ih =>
    have hs := ha m le_rfl (by omega)
    have ha' : ∀ i, m + 1 ≤ i → i < m + 1 + n → 0 < a i := fun i h1 h2 =>
      ha i (by omega) (by omega)
    have hf := climb_moderate Q ha' hF
    have hI := integral_exp_pos ((hf.smul hs).integrable_exp (Q m) x)
    rw [climb, climb, funext (ih ha'), logStep, logStep, if_neg hs.ne', if_neg hs.ne']
    simp only [mul_add, Real.exp_add]
    rw [integral_mul_const, Real.log_mul hI.ne' (Real.exp_pos _).ne', Real.log_exp, mul_add,
      ← mul_assoc _ (a m) t, inv_mul_cancel₀ hs.ne', one_mul]

private lemma power_add {s b u v w : ℝ} (hs : 0 < s) (hsb : s ≤ b)
    (hw : w ≤ b⁻¹ * Real.log (Real.exp (b * u) + Real.exp (b * v))) :
    Real.exp (s * w) ≤ Real.exp (s * u) + Real.exp (s * v) := by
  have hb := hs.trans_le hsb
  have hp : 0 < Real.exp (b * u) + Real.exp (b * v) := by positivity
  have h1 : Real.exp (s * w) ≤ (Real.exp (b * u) + Real.exp (b * v)) ^ (s / b) := by
    rw [Real.rpow_def_of_pos hp]
    refine Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hw hs.le).trans (le_of_eq ?_))
    ring
  have h2 : ∀ t, Real.exp (b * t) ^ (s / b) = Real.exp (s * t) := fun t => by
    rw [← Real.exp_mul]
    congr 1
    field_simp
  have h3 := Real.rpow_add_le_add_rpow (Real.exp_pos (b * u)).le (Real.exp_pos (b * v)).le
    (div_pos hs hb).le ((div_le_one hb).mpr hsb)
  rw [h2, h2] at h3
  exact h1.trans h3

/-- The recursion is subadditive in the sense of the power `a 0 ≤ 1`. -/
theorem climb_add {L : ℕ} (ha : Times L a) (hF : Moderate F) (hG : Moderate G) :
    climb a Q (fun x => Real.log (Real.exp (F x) + Real.exp (G x))) L 0 0 ≤
      (a 0)⁻¹ * Real.log (Real.exp (a 0 * climb a Q F L 0 0) +
        Real.exp (a 0 * climb a Q G L 0 0)) := by
  have hpos : ∀ i, i ≤ L → 0 < a i := by
    intro i
    induction i with
    | zero => exact fun _ => ha.pos
    | succ i ih => exact fun h => (ih (by omega)).trans (ha.inc i (by omega))
  have key : ∀ n m, m + n = L → ∀ x,
      climb a Q (fun x => Real.log (Real.exp (F x) + Real.exp (G x))) n m x ≤
        (a m)⁻¹ * Real.log (Real.exp (a m * climb a Q F n m x) +
          Real.exp (a m * climb a Q G n m x)) := by
    intro n
    induction n with
    | zero =>
      intro m hm x
      rw [show a m = 1 by rw [← ha.top]; congr 1]
      simp [climb]
    | succ n ih =>
      intro m hm x
      have hs := hpos m (by omega)
      have ha' : ∀ i, m + 1 ≤ i → i < m + 1 + n → 0 < a i := fun i h1 h2 => hpos i (by omega)
      have hf := climb_moderate Q ha' hF
      have hg := climb_moderate Q ha' hG
      have hw := climb_moderate Q ha' (hF.log_add hG)
      have h1 : Real.exp (a m * climb a Q
          (fun x => Real.log (Real.exp (F x) + Real.exp (G x))) (n + 1) m x) ≤
          Real.exp (a m * climb a Q F (n + 1) m x) + Real.exp (a m * climb a Q G (n + 1) m x) := by
        rw [climb, climb, climb, exp_logStep hs _ hf, exp_logStep hs _ hg, exp_logStep hs _ hw,
          ← integral_add ((hf.smul hs).integrable_exp _ x) ((hg.smul hs).integrable_exp _ x)]
        exact integral_mono ((hw.smul hs).integrable_exp _ x)
          (((hf.smul hs).integrable_exp _ x).add ((hg.smul hs).integrable_exp _ x))
          fun z => power_add hs (ha.inc m (by omega)).le (ih (m + 1) (by omega) (x + z))
      rw [le_inv_mul_iff₀ hs, Real.le_log_iff_exp_le (by positivity)]
      exact h1
  exact key L 0 (by omega) 0

end SpinGlass.Aff
