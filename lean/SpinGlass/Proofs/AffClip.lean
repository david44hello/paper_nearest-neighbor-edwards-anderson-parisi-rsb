-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.AffGridOf
public import SpinGlass.Proofs.AffRec
public import SpinGlass.Paper.PathConvexity

/-! Bounded fields which nearly attain the value of a step path, uniformly in the law. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass.Aff

/-- The recursion at one site with the compensator. -/
def siteRec (c : FiniteLevels) (ν : FiniteLaw 2) (q : ℕ → Mat 2) (h : Vec 2 → ℝ) : ℝ :=
  climb (times c) (fun m => (2 : ℝ) • (q (m + 1) - q m))
    (ν.terminal fun s => h s - dotM (q c.r) (outer s s)) c.r 0 0

/-! ### The quadratic form of a matrix -/

private def qf {k : ℕ} (A : Mat k) (s : Vec k) : ℝ := dotM A (outer s s)

private lemma qf_sum {k : ℕ} (A : Mat k) (s : Vec k) :
    qf A s = ∑ i, ∑ j, A i j * (s i * s j) := rfl

private lemma qf_dot {k : ℕ} (A : Mat k) (s : Vec k) : qf A s = s.ofLp ⬝ᵥ A.mulVec s.ofLp := by
  simp only [qf_sum, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma qf_nonneg {k : ℕ} {A : Mat k} (hA : A.PosSemidef) (s : Vec k) : 0 ≤ qf A s := by
  rw [qf_dot]
  simpa using hA.dotProduct_mulVec_nonneg s.ofLp

private lemma qf_sub {k : ℕ} (A B : Mat k) (s : Vec k) : qf (A - B) s = qf A s - qf B s := by
  simp only [qf_sum, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma qf_smul {k : ℕ} (t : ℝ) (A : Mat k) (s : Vec k) : qf (t • A) s = t * qf A s := by
  simp only [qf_sum, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private lemma qf_zero {k : ℕ} (s : Vec k) : qf (0 : Mat k) s = 0 := by
  simp [qf_sum]

private lemma qf_smul_vec {k : ℕ} (A : Mat k) (t : ℝ) (s : Vec k) :
    qf A (t • s) = t ^ 2 * qf A s := by
  simp only [qf_sum, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-! ### Exponential moments -/

private instance gauss_prob' {k : ℕ} (Q : Mat k) : IsProbabilityMeasure (gauss Q) := by
  unfold gauss
  infer_instance

private lemma gauss_exp {k : ℕ} {Q : Mat k} (hQ : Q.PosSemidef) (s : Vec k) :
    Integrable (fun z : Vec k => Real.exp (inner ℝ s z)) (gauss Q) ∧
      ∫ z, Real.exp (inner ℝ s z) ∂gauss Q = Real.exp (qf Q s / 2) := by
  have hG : IsGaussian (gauss Q) := by unfold gauss; infer_instance
  have h1 : HasGaussianLaw (fun z : Vec k => inner ℝ s z) (gauss Q) :=
    (IsGaussian.hasGaussianLaw_id (μ := gauss Q)).map (innerSL ℝ s)
  have hm : ∫ z, inner ℝ s z ∂gauss Q = 0 := by
    have h := integral_inner (𝕜 := ℝ) (IsGaussian.integrable_id (μ := gauss Q)) s
    refine h.trans ?_
    have h0 : ∫ z, id z ∂gauss Q = 0 := by
      unfold gauss
      exact integral_id_multivariateGaussian
    rw [h0, inner_zero_right]
  have hv : Var[fun z : Vec k => inner ℝ s z; gauss Q] = qf Q s := by
    rw [← covarianceBilin_self (IsGaussian.memLp_two_id (μ := gauss Q)) s, qf_dot]
    unfold gauss
    exact covarianceBilin_multivariateGaussian hQ s s
  have h2 := h1.map_eq_gaussianReal
  rw [hm, hv] at h2
  have h3 := mgf_gaussianReal (X := fun z : Vec k => inner ℝ s z) (p := gauss Q)
    ⟨h1.aemeasurable, h2⟩ 1
  have h4 : ∫ z, Real.exp (inner ℝ s z) ∂gauss Q = Real.exp (qf Q s / 2) := by
    have h5 : mgf (fun z : Vec k => inner ℝ s z) (gauss Q) 1 =
        ∫ z, Real.exp (inner ℝ s z) ∂gauss Q := by simp [mgf]
    rw [← h5, h3, Real.coe_toNNReal _ (qf_nonneg hQ s)]
    congr 1
    ring
  refine ⟨?_, h4⟩
  by_contra hn
  rw [integral_undef hn] at h4
  exact (Real.exp_pos _).ne h4

/-! ### Terminal functions -/
section Terminal
variable {k : ℕ} (ν : FiniteLaw k)

private lemma sum_pos' (h : Vec k → ℝ) (x : Vec k) :
    0 < ∑ s ∈ ν.supp, Real.exp (h s + inner ℝ s x) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ν.nonempty

private lemma exp_terminal (h : Vec k → ℝ) (x : Vec k) :
    Real.exp (ν.terminal h x) = ∑ s ∈ ν.supp, Real.exp (h s + inner ℝ s x) :=
  Real.exp_log (sum_pos' ν h x)

private lemma terminal_ge (h : Vec k → ℝ) {s : Vec k} (hs : s ∈ ν.supp) (x : Vec k) :
    h s + inner ℝ s x ≤ ν.terminal h x := by
  rw [← Real.exp_le_exp, exp_terminal]
  exact Finset.single_le_sum (f := fun s => Real.exp (h s + inner ℝ s x))
    (fun _ _ => (Real.exp_pos _).le) hs

private lemma terminal_moderate (h : Vec k → ℝ) : Moderate (ν.terminal h) := by
  refine ⟨?_, ?_⟩
  · unfold FiniteLaw.terminal
    refine Continuous.log ?_ fun x => (sum_pos' ν h x).ne'
    exact continuous_finsetSum _ fun s _ => by fun_prop
  let A : ℝ := ∑ s ∈ ν.supp, (|h s| + ‖s‖)
  have hA : ∀ s ∈ ν.supp, |h s| + ‖s‖ ≤ A := fun s hs =>
    Finset.single_le_sum (f := fun s => |h s| + ‖s‖) (fun _ _ => by positivity) hs
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => by positivity
  have hb : ∀ s ∈ ν.supp, ∀ x : Vec k, |h s + inner ℝ s x| ≤ A * (1 + ‖x‖) := fun s hs x => by
    have h1 := abs_real_inner_le_norm s x
    have h2 := hA s hs
    have h3 := abs_add_le (h s) (inner ℝ s x)
    nlinarith [norm_nonneg x, norm_nonneg s, abs_nonneg (h s)]
  have hc : (1 : ℝ) ≤ ν.supp.card := by exact_mod_cast ν.nonempty.card_pos
  have hl := Real.log_nonneg hc
  refine ⟨A + Real.log ν.supp.card, fun x => abs_le.mpr ⟨?_, ?_⟩⟩
  · obtain ⟨s, hs⟩ := ν.nonempty
    have h1 := (abs_le.mp (hb s hs x)).1
    have h2 := terminal_ge ν h hs x
    nlinarith [norm_nonneg x, mul_nonneg hl (norm_nonneg x)]
  · have h1 : ν.terminal h x ≤ Real.log (ν.supp.card * Real.exp (A * (1 + ‖x‖))) := by
      refine Real.log_le_log (sum_pos' ν h x) ?_
      rw [← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun s hs =>
        Real.exp_le_exp.mpr ((le_abs_self _).trans (hb s hs x))
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h1
    nlinarith [norm_nonneg x, mul_nonneg hl (norm_nonneg x)]

private lemma moderate_mul {F : Vec k → ℝ} (hF : Moderate F) (b : ℝ) :
    Moderate fun x => b * F x := by
  obtain ⟨hc, K, hK⟩ := hF
  refine ⟨continuous_const.mul hc, |b| * K, fun x => ?_⟩
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hK x) (abs_nonneg b)

private lemma terminal_mean {Q : Mat k} (hQ : Q.PosSemidef) (h : Vec k → ℝ) (x : Vec k) :
    ∫ z, Real.exp (ν.terminal h (x + z)) ∂gauss Q =
      Real.exp (ν.terminal (fun s => h s + qf Q s / 2) x) := by
  have h1 : ∀ z, Real.exp (ν.terminal h (x + z)) =
      ∑ s ∈ ν.supp, Real.exp (h s + inner ℝ s x) * Real.exp (inner ℝ s z) := fun z => by
    rw [exp_terminal]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Real.exp_add, inner_add_right, add_assoc]
  simp only [h1]
  rw [integral_finsetSum _ fun s _ => (gauss_exp hQ s).1.const_mul _, exp_terminal]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_const_mul, (gauss_exp hQ s).2, ← Real.exp_add]
  congr 1
  ring

/-- One step with an exponent at most `1` is at most the step with the exponent `1`. -/
private lemma terminal_step {Q : Mat k} (hQ : Q.PosSemidef) {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (h : Vec k → ℝ) (x : Vec k) :
    logStep b Q (ν.terminal h) x ≤ ν.terminal (fun s => h s + qf Q s / 2) x := by
  have hF := terminal_moderate ν h
  have i1 := hF.integrable_exp Q x
  have i2 : Integrable (fun z => Real.exp (b * ν.terminal h (x + z))) (gauss Q) :=
    (moderate_mul hF b).integrable_exp Q x
  have he : ∀ z, Real.exp (ν.terminal h (x + z)) ^ b = Real.exp (b * ν.terminal h (x + z)) :=
    fun z => by rw [← Real.exp_mul, mul_comm]
  have hJ := ConcaveOn.le_map_integral (μ := gauss Q) (Real.concaveOn_rpow hb.le hb1)
    (Real.continuous_rpow_const hb.le).continuousOn isClosed_Ici
    (ae_of_all _ fun z => (Real.exp_pos (ν.terminal h (x + z))).le) i1
    (i2.congr (ae_of_all _ fun z => (he z).symm))
  simp only [he] at hJ
  rw [terminal_mean ν hQ, ← Real.exp_mul] at hJ
  rw [logStep, if_neg hb.ne', inv_mul_le_iff₀ hb]
  have h2 := Real.log_le_log (integral_exp_pos i2) hJ
  rwa [Real.log_exp, mul_comm _ b] at h2

variable {a : ℕ → ℝ} {Q : ℕ → Mat k} {L : ℕ}

private lemma climb_upper (ha : ∀ i < L, 0 < a i ∧ a i ≤ 1) (hQ : ∀ m, (Q m).PosSemidef)
    (h : Vec k → ℝ) : ∀ n m, m + n ≤ L → ∀ x, climb a Q (ν.terminal h) n m x ≤
      ν.terminal (fun s => h s + ∑ l ∈ Finset.Ico m (m + n), qf (Q l) s / 2) x := by
  intro n
  induction n with
  | zero =>
    intro m _ x
    simp [climb]
  | succ n ih =>
    intro m hm x
    have h1 : climb a Q (ν.terminal h) (n + 1) m x =
        climb a Q (climb a Q (ν.terminal h) n (m + 1)) 1 m x := rfl
    have h2 := climb_mono Q (n := 1) (m := m) (F := climb a Q (ν.terminal h) n (m + 1))
      (G := ν.terminal fun s => h s + ∑ l ∈ Finset.Ico (m + 1) (m + 1 + n), qf (Q l) s / 2)
      (fun i h1 h2 => (ha i (by omega)).1)
      (climb_moderate Q (fun i h1 h2 => (ha i (by omega)).1) (terminal_moderate ν h))
      (terminal_moderate ν _) (ih (m + 1) (by omega)) x
    have h3 := terminal_step ν (hQ m) (ha m (by omega)).1 (ha m (by omega)).2
      (fun s => h s + ∑ l ∈ Finset.Ico (m + 1) (m + 1 + n), qf (Q l) s / 2) x
    rw [h1]
    refine h2.trans (h3.trans_eq ?_)
    congr 1
    funext s
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : m < m + (n + 1))]
    have h4 : m + (n + 1) = m + 1 + n := by omega
    rw [h4]
    ring

private lemma climb_linear (ha : ∀ i < L, 0 < a i ∧ a i ≤ 1) (hQ : ∀ m, (Q m).PosSemidef)
    (s : Vec k) : ∀ n m, m + n ≤ L → ∃ t, 0 ≤ t ∧
      ∀ x, climb a Q (fun x => inner ℝ s x) n m x = inner ℝ s x + t := by
  intro n
  induction n with
  | zero => exact fun m _ => ⟨0, le_rfl, fun x => by simp [climb]⟩
  | succ n ih =>
    intro m hm
    obtain ⟨t, ht, hx⟩ := ih (m + 1) (by omega)
    obtain ⟨hb, -⟩ := ha m (by omega)
    have hq := qf_nonneg (hQ m) s
    refine ⟨t + a m * qf (Q m) s / 2, by positivity, fun x => ?_⟩
    change logStep (a m) (Q m) (climb a Q (fun x => inner ℝ s x) n (m + 1)) x = _
    rw [logStep, if_neg hb.ne']
    have h1 : ∀ z, Real.exp (a m * climb a Q (fun x => inner ℝ s x) n (m + 1) (x + z)) =
        Real.exp (a m * (inner ℝ s x + t)) * Real.exp (inner ℝ (a m • s) z) := fun z => by
      rw [hx, ← Real.exp_add, inner_add_right, real_inner_smul_left]
      congr 1
      ring
    simp only [h1]
    rw [integral_const_mul, (gauss_exp (hQ m) _).2, ← Real.exp_add, Real.log_exp, qf_smul_vec]
    field_simp
    ring

end Terminal

private lemma linear_moderate {k : ℕ} (s : Vec k) : Moderate fun x : Vec k => inner ℝ s x := by
  refine ⟨by fun_prop, ‖s‖, fun x => (abs_real_inner_le_norm s x).trans ?_⟩
  nlinarith [norm_nonneg s, norm_nonneg x]

private lemma times_mem (c : FiniteLevels) : ∀ i ≤ c.r, 0 < times c i ∧ times c i ≤ 1 := by
  have h := times_spec c
  have h1 : ∀ i ≤ c.r, 0 < times c i := fun i => by
    induction i with
    | zero => exact fun _ => h.pos
    | succ n ih => exact fun hn => (ih (by omega)).trans (h.inc n (by omega))
  have h2 : ∀ j ≤ c.r, times c (c.r - j) ≤ 1 := fun j => by
    induction j with
    | zero => exact fun _ => h.top.le
    | succ n ih =>
      intro hn
      have h3 := h.inc (c.r - (n + 1)) (by omega)
      have h4 : c.r - (n + 1) + 1 = c.r - n := by omega
      rw [h4] at h3
      exact h3.le.trans (ih (by omega))
  intro i hi
  refine ⟨h1 i hi, ?_⟩
  have h3 := h2 (c.r - i) (by omega)
  rwa [Nat.sub_sub_self hi] at h3

/-! ### Laws on the four spins -/

private lemma spin_card (ν : FiniteLaw 2) (hν : ∀ s ∈ ν.supp, s ∈ spinPairs) :
    ν.supp.card ≤ 4 := by
  let T : Finset (Vec 2) := {!₂[(1 : ℝ), 1], !₂[(1 : ℝ), -1], !₂[(-1 : ℝ), 1], !₂[(-1 : ℝ), -1]}
  have hT : ν.supp ⊆ T := fun s hs => by
    have h1 : s = !₂[s 0, s 1] := by
      ext i
      fin_cases i <;> rfl
    rcases hν s hs 0 with h | h <;> rcases hν s hs 1 with h' | h' <;>
      · rw [h1, h, h']
        simp [T]
  exact (Finset.card_le_card hT).trans Finset.card_le_four

private lemma spin_qf_one {s : Vec 2} (hs : s ∈ spinPairs) : qf (1 : Mat 2) s = 2 := by
  have h : ∀ a, s a * s a = 1 := fun a => by
    rcases hs a with h | h <;> rw [h] <;> norm_num
  simp only [qf_sum, Fin.sum_univ_two]
  simp [h]
  norm_num

private lemma steps_qf {r : ℕ} {B : ℝ} {q : ℕ → Mat 2} (hq : Steps r B q) {s : Vec 2}
    (hs : s ∈ spinPairs) : 0 ≤ qf (q r) s ∧ qf (q r) s ≤ 2 * B := by
  constructor
  · have h : ∀ m, 0 ≤ qf (q m) s := fun m => by
      induction m with
      | zero => rw [hq.zero, qf_zero]
      | succ m ih =>
        have := qf_nonneg (hq.inc m) s
        rw [qf_sub] at this
        linarith
    exact h r
  · have := qf_nonneg hq.top s
    rw [qf_sub, qf_smul, spin_qf_one hs] at this
    linarith

private lemma dotM_second {k : ℕ} (ν : FiniteLaw k) (A : Mat k) :
    dotM A ν.second = ν.field fun s => qf A s := by
  unfold FiniteLaw.field dotM FiniteLaw.second
  simp only [qf_sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, outer,
    Matrix.of_apply]
  rw [Finset.sum_comm (s := ν.supp)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (s := ν.supp)]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => by ring

private lemma tele {r : ℕ} {B : ℝ} {q : ℕ → Mat 2} (hq : Steps r B q) (s : Vec 2) :
    ∑ l ∈ Finset.Ico 0 (0 + r), qf ((2 : ℝ) • (q (l + 1) - q l)) s / 2 = qf (q r) s := by
  have h1 : ∀ l, qf ((2 : ℝ) • (q (l + 1) - q l)) s / 2 = qf (q (l + 1)) s - qf (q l) s :=
    fun l => by rw [qf_smul, qf_sub]; ring
  simp only [h1, zero_add, Nat.Ico_zero_eq_range]
  rw [Finset.sum_range_sub (fun l => qf (q l) s), hq.zero, qf_zero, sub_zero]

/-- A cutoff level for which the error is at most `η`. -/
private lemma exists_level {a η : ℝ} (ha : 0 < a) (hη : 0 < η) (T : ℝ) : ∃ M : ℝ, 1 ≤ M ∧
    ∀ X Y : ℝ, 0 ≤ X → Y ≤ -M + T →
      a⁻¹ * Real.log (Real.exp (a * X) + Real.exp (a * Y)) ≤ X + η := by
  refine ⟨1 + |T| + (a ^ 2 * η)⁻¹, by
    have : 0 < (a ^ 2 * η)⁻¹ := by positivity
    have := abs_nonneg T
    linarith, fun X Y hX hY => ?_⟩
  rw [inv_mul_le_iff₀ ha, Real.log_le_iff_le_exp (by positivity), mul_add, Real.exp_add]
  have hd : 0 < (a ^ 2 * η)⁻¹ := by positivity
  have h1 : a * Y ≤ a * X - (a * η)⁻¹ := by
    have h2 : Y ≤ -(a ^ 2 * η)⁻¹ := by linarith [le_abs_self T]
    have h3 : a * (a ^ 2 * η)⁻¹ = (a * η)⁻¹ := by field_simp
    nlinarith
  have h4 : Real.exp (-(a * η)⁻¹) ≤ a * η := by
    rw [Real.exp_neg]
    refine inv_le_of_inv_le₀ (by positivity) ?_
    linarith [Real.add_one_le_exp (a * η)⁻¹]
  have h5 : Real.exp (a * Y) ≤ Real.exp (a * X) * (a * η) := by
    refine (Real.exp_le_exp.mpr h1).trans ?_
    rw [sub_eq_add_neg, Real.exp_add]
    exact mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
  have h6 := Real.add_one_le_exp (a * η)
  nlinarith [Real.exp_pos (a * X)]

private lemma terminal_shift {k : ℕ} (ν : FiniteLaw k) (h : Vec k → ℝ) (t : ℝ) (x : Vec k) :
    ν.terminal (fun s => h s + t) x = ν.terminal h x + t := by
  rw [← Real.exp_eq_exp, Real.exp_add, exp_terminal, exp_terminal, Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => by rw [← Real.exp_add]; congr 1; ring

private lemma field_shift {k : ℕ} (ν : FiniteLaw k) (h : Vec k → ℝ) (t : ℝ) :
    ν.field (fun s => h s + t) = ν.field h + t := by
  simp only [FiniteLaw.field, mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, ν.total, one_mul]

theorem exists_bounded_field (c : FiniteLevels) (hc : 1 ≤ c.r) {B η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ ν : FiniteLaw 2, (∀ s ∈ ν.supp, s ∈ spinPairs) →
      ∀ q : ℕ → Mat 2, Steps c.r B q → ∃ h : Vec 2 → ℝ, (∀ s, |h s| ≤ M) ∧
        siteRec c ν q h - ν.field h ≤ -ν.stepValue (gridOf c q) + η := by
  classical
  have hT := times_spec c
  obtain ⟨M₀, hM1, hM⟩ := exists_level hT.pos hη (Real.log 4 + 2 * B)
  refine ⟨M₀ + 2 * |B|, by linarith [abs_nonneg B], fun ν hν q hq => ?_⟩
  set Q : ℕ → Mat 2 := fun m => (2 : ℝ) • (q (m + 1) - q m) with hQdef
  have hQ : ∀ m, (Q m).PosSemidef := fun m => (hq.inc m).smul (by norm_num)
  have ha : ∀ i < c.r, 0 < times c i ∧ times c i ≤ 1 := fun i hi => times_mem c i hi.le
  have ha' : ∀ i, 0 ≤ i → i < 0 + c.r → 0 < times c i := fun i _ hi => (ha i (by omega)).1
  let rec' : (Vec 2 → ℝ) → ℝ := fun h => climb (times c) Q (ν.terminal h) c.r 0 0
  have hobj : ∀ h, ν.objective (gridOf c q) h = rec' h - ν.field h := fun h => by
    unfold FiniteLaw.objective
    rw [gridOf_recursion c hq]
  -- a minimizer with maximum zero
  obtain ⟨ψ, p, hψ, -⟩ := path_convexity ν
  obtain ⟨h₀, hmin⟩ := (hψ _ (gridOf_box c hq).1).1
  obtain ⟨s₀, hs₀, hmax⟩ := Finset.exists_max_image ν.supp h₀ ν.nonempty
  let h' : Vec 2 → ℝ := fun s => h₀ s + -h₀ s₀
  have hrec' : rec' h' = rec' h₀ + -h₀ s₀ := by
    have h1 : ν.terminal h' = fun x => ν.terminal h₀ x + -h₀ s₀ :=
      funext fun x => terminal_shift ν h₀ _ x
    simp only [rec', h1]
    exact climb_shift Q ha' (terminal_moderate ν h₀) _ 0
  have hmin' : ∀ g, ν.objective (gridOf c q) h' ≤ ν.objective (gridOf c q) g := fun g => by
    refine le_trans (le_of_eq ?_) (hmin g)
    rw [hobj, hobj, hrec', field_shift]
    ring
  have hval : ν.stepValue (gridOf c q) = dotM (q c.r) ν.second - (rec' h' - ν.field h') := by
    unfold FiniteLaw.stepValue
    rw [gridOf_last c hq, ← hobj]
    congr 1
    exact le_antisymm (ciInf_le ⟨_, Set.forall_mem_range.mpr hmin'⟩ h') (le_ciInf hmin')
  have hle : ∀ s ∈ ν.supp, h' s ≤ 0 := fun s hs => by
    have := hmax s hs
    simp only [h']
    linarith
  have hX : 0 ≤ rec' h' := by
    obtain ⟨t, ht, hx⟩ := climb_linear ha hQ s₀ c.r 0 (by omega)
    have h1 := climb_mono Q ha' (linear_moderate s₀) (terminal_moderate ν h') (fun x => by
      have := terminal_ge ν h' hs₀ x
      simpa [h'] using this) 0
    rw [hx, inner_zero_right, zero_add] at h1
    exact ht.trans h1
  -- the cutoff
  let h₁ : Vec 2 → ℝ := fun s => max (h' s) (-M₀)
  have hY : climb (times c) Q (fun x => ν.terminal (fun _ => 0) x + -M₀) c.r 0 0 ≤
      -M₀ + (Real.log 4 + 2 * B) := by
    rw [climb_shift Q ha' (terminal_moderate ν _)]
    have h1 := climb_upper ν ha hQ (fun _ => 0) c.r 0 (by omega) 0
    have h2 : ν.terminal (fun s => 0 + ∑ l ∈ Finset.Ico 0 (0 + c.r), qf (Q l) s / 2) 0 ≤
        Real.log 4 + 2 * B := by
      rw [← Real.log_exp (2 * B), ← Real.log_mul (by norm_num) (Real.exp_pos _).ne']
      refine Real.log_le_log (sum_pos' ν _ _) ?_
      have h3 : ∀ s ∈ ν.supp, Real.exp (0 + ∑ l ∈ Finset.Ico 0 (0 + c.r), qf (Q l) s / 2 +
          inner ℝ s (0 : Vec 2)) ≤ Real.exp (2 * B) := fun s hs => by
        rw [inner_zero_right, add_zero, zero_add, tele hq]
        exact Real.exp_le_exp.mpr (steps_qf hq (hν s hs)).2
      refine (Finset.sum_le_card_nsmul _ _ _ h3).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast spin_card ν hν) (Real.exp_pos _).le
    linarith
  have hG : Moderate fun x => ν.terminal (fun _ => 0) x + -M₀ := by
    have h1 := terminal_moderate ν fun s => (fun _ : Vec 2 => (0 : ℝ)) s + -M₀
    have h2 : ν.terminal (fun s => (fun _ : Vec 2 => (0 : ℝ)) s + -M₀) =
        fun x => ν.terminal (fun _ => 0) x + -M₀ := funext fun x => terminal_shift ν _ _ x
    rwa [h2] at h1
  have hcut : rec' h₁ ≤ rec' h' + η := by
    have h1 := climb_mono Q ha' (terminal_moderate ν h₁)
      ((terminal_moderate ν h').log_add hG) (fun x => ?_) 0
    · exact h1.trans ((climb_add Q hT (terminal_moderate ν h') hG).trans (hM _ _ hX hY))
    · rw [← Real.exp_le_exp, Real.exp_log (by positivity), ← terminal_shift, exp_terminal,
        exp_terminal, exp_terminal, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun s _ => ?_
      rcases max_choice (h' s) (-M₀) with h | h
      · simp only [h₁, h]
        exact le_add_of_nonneg_right (Real.exp_pos _).le
      · simp only [h₁, h, zero_add]
        exact le_add_of_nonneg_left (Real.exp_pos _).le
  let h : Vec 2 → ℝ := fun s => if s ∈ ν.supp then h₁ s + qf (q c.r) s else 0
  have hsite : siteRec c ν q h = rec' h₁ := by
    have h1 : ν.terminal (fun s => h s - dotM (q c.r) (outer s s)) = ν.terminal h₁ := by
      funext x
      unfold FiniteLaw.terminal
      congr 1
      refine Finset.sum_congr rfl fun s hs => ?_
      simp only [h, if_pos hs, qf, add_sub_cancel_right]
    unfold siteRec
    rw [h1]
  have hfield : ν.field h = ν.field h₁ + dotM (q c.r) ν.second := by
    rw [dotM_second]
    unfold FiniteLaw.field
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    simp only [h, if_pos hs, mul_add]
  have hmono : ν.field h' ≤ ν.field h₁ :=
    Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (le_max_left _ _) (ν.pos s hs).le
  refine ⟨h, fun s => ?_, ?_⟩
  · by_cases hs : s ∈ ν.supp
    · simp only [h, if_pos hs]
      obtain ⟨h1, h2⟩ := steps_qf hq (hν s hs)
      have h3 : -M₀ ≤ h₁ s := le_max_right _ _
      have h4 : h₁ s ≤ 0 := max_le (hle s hs) (by linarith)
      rw [abs_le]
      constructor <;> linarith [le_abs_self B, abs_nonneg B]
    · simp only [h, if_neg hs, abs_zero]
      linarith [abs_nonneg B]
  · rw [hsite, hfield, hval]
    linarith

end SpinGlass.Aff
