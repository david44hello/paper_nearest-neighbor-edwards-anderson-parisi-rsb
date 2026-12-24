-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.AffClip
public import SpinGlass.Proofs.AffPhi

/-! Without interaction the recursion factorizes over the sites. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass.Aff

/-! ### Tools for terminal functions -/

private instance gauss_prob' {k : ℕ} (Q : Mat k) : IsProbabilityMeasure (gauss Q) := by
  unfold gauss
  infer_instance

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

end Terminal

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

/-! ### The field at the states as a linear image of the fields at the sites -/
section Linear
variable (N : Network) {k : ℕ} (v : Fin k → Site N → Vec 2)

private def lin (y : Site N → Vec 2) : Vec k := WithLp.toLp 2 fun i => ∑ x, inner ℝ (y x) (v i x)

private lemma lin_add (y z : Site N → Vec 2) : lin N v (y + z) = lin N v y + lin N v z := by
  ext i
  simp only [lin, PiLp.add_apply, Pi.add_apply, inner_add_left, Finset.sum_add_distrib]

private lemma lin_zero : lin N v 0 = 0 := by
  ext i
  simp [lin]

private lemma lin_cont : Continuous (lin N v) := by
  unfold lin
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  exact continuous_finsetSum _ fun x _ => by fun_prop

/-- The states at the site `x` as the rows of a matrix. -/
private def rows (x : Site N) : Matrix (Fin k) (Fin 2) ℝ := Matrix.of fun i a => v i x a

private lemma siteKer_eq (D : Site N → Mat 2) : siteKer N v D =
    ∑ x, rows N v x * ((2 : ℝ) • D x) * (rows N v x).transpose := by
  ext i j
  rw [Matrix.sum_apply]
  simp only [siteKer, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [dotM, ovl, outer, rows, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
    Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two]
  ring

/-- The combination of the states at `x` with the coefficients `t`. -/
private def comb (t : Vec k) (x : Site N) : Vec 2 :=
  WithLp.toLp 2 ((rows N v x).transpose.mulVec t.ofLp)

private lemma siteKer_form (D : Site N → Mat 2) (t : Vec k) :
    t.ofLp ⬝ᵥ (siteKer N v D).mulVec t.ofLp =
      ∑ x, (comb N v t x).ofLp ⬝ᵥ ((2 : ℝ) • D x).mulVec (comb N v t x).ofLp := by
  rw [siteKer_eq, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]
  rfl

private lemma siteKer_psd' {D : Site N → Mat 2} (hD : ∀ x, (D x).PosSemidef) :
    (siteKer N v D).PosSemidef := by
  rw [siteKer_eq]
  refine Matrix.posSemidef_sum _ fun x _ => ?_
  have h := ((hD x).smul (by norm_num : (0 : ℝ) ≤ 2)).mul_mul_conjTranspose_same (rows N v x)
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h

private lemma lin_inner (y : Site N → Vec 2) (t : Vec k) :
    inner ℝ (lin N v y) t = ∑ x, inner ℝ (y x) (comb N v t x) := by
  simp only [PiLp.inner_apply, lin, comb, RCLike.inner_apply, conj_trivial, rows, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring

/-- The Gaussian law at the states is the image of the independent laws at the sites. -/
private lemma lin_law {D : Site N → Mat 2} (hD : ∀ x, (D x).PosSemidef) :
    (Measure.pi fun x => gauss ((2 : ℝ) • D x)).map (lin N v) = gauss (siteKer N v D) := by
  have hm : Measurable (lin N v) := (lin_cont N v).measurable
  have hp : IsProbabilityMeasure
      ((Measure.pi fun x => gauss ((2 : ℝ) • D x)).map (lin N v)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have h1 : ∀ x, ∫ z : Vec 2, Complex.exp (((inner ℝ z (comb N v t x) : ℝ) : ℂ) * Complex.I)
      ∂gauss ((2 : ℝ) • D x) = Complex.exp (-((((comb N v t x).ofLp ⬝ᵥ
        ((2 : ℝ) • D x).mulVec (comb N v t x).ofLp : ℝ) : ℂ)) / 2) := fun x => by
    have h := charFun_multivariateGaussian (μ := (0 : Vec 2))
      ((hD x).smul (by norm_num : (0 : ℝ) ≤ 2)) (comb N v t x)
    rw [charFun_apply] at h
    refine h.trans ?_
    rw [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, neg_div]
  have h2 : charFun (gauss (siteKer N v D)) t = Complex.exp (-(((t.ofLp ⬝ᵥ
      (siteKer N v D).mulVec t.ofLp : ℝ) : ℂ)) / 2) := by
    have h := charFun_multivariateGaussian (μ := (0 : Vec k)) (siteKer_psd' N v hD) t
    refine h.trans ?_
    rw [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, neg_div]
  rw [h2, charFun_apply, integral_map hm.aemeasurable (by fun_prop), siteKer_form]
  have h3 : ∀ y : Site N → Vec 2, Complex.exp (((inner ℝ (lin N v y) t : ℝ) : ℂ) * Complex.I) =
      ∏ x, Complex.exp (((inner ℝ (y x) (comb N v t x) : ℝ) : ℂ) * Complex.I) := fun y => by
    rw [lin_inner, ← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.sum_mul]
  simp only [h3]
  rw [integral_fintype_prod_eq_prod (fun x (z : Vec 2) =>
    Complex.exp (((inner ℝ z (comb N v t x) : ℝ) : ℂ) * Complex.I))]
  simp only [h1]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [← Finset.sum_div, Finset.sum_neg_distrib]

/-- One step of the recursion at the states against one step at each site. -/
private lemma step_bound {D : Site N → Mat 2} (hD : ∀ x, (D x).PosSemidef) {b : ℝ} (hb : 0 < b)
    {S : Vec k → ℝ} (hS : Moderate S) {G : Site N → Vec 2 → ℝ} (hG : ∀ x, Moderate (G x)) {a : ℝ}
    (h : ∀ y, S (lin N v y) ≤ -a + ∑ x, G x (y x)) (y : Site N → Vec 2) :
    logStep b (siteKer N v D) S (lin N v y) ≤
      -a + ∑ x, logStep b ((2 : ℝ) • D x) (G x) (y x) := by
  simp only [logStep, if_neg hb.ne']
  have hc : Continuous fun w => Real.exp (b * S (lin N v y + w)) :=
    Real.continuous_exp.comp (continuous_const.mul (hS.1.comp (continuous_const.add continuous_id)))
  have hJ : ∀ x, Integrable (fun z => Real.exp (b * G x (y x + z))) (gauss ((2 : ℝ) • D x)) :=
    fun x => (moderate_mul (hG x) b).integrable_exp _ _
  have hJ0 : ∀ x, 0 < ∫ z, Real.exp (b * G x (y x + z)) ∂gauss ((2 : ℝ) • D x) := fun x =>
    integral_exp_pos (hJ x)
  have hI0 : 0 < ∫ w, Real.exp (b * S (lin N v y + w)) ∂gauss (siteKer N v D) :=
    integral_exp_pos ((moderate_mul hS b).integrable_exp _ _)
  have hI : ∫ w, Real.exp (b * S (lin N v y + w)) ∂gauss (siteKer N v D) ≤
      Real.exp (-(b * a)) * ∏ x, ∫ z, Real.exp (b * G x (y x + z)) ∂gauss ((2 : ℝ) • D x) := by
    rw [← lin_law N v hD, integral_map (lin_cont N v).measurable.aemeasurable
      hc.aestronglyMeasurable, ← integral_fintype_prod_eq_prod (fun x (z : Vec 2) =>
        Real.exp (b * G x (y x + z))), ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun z => (Real.exp_pos _).le)
      ((Integrable.fintype_prod (f := fun x (z : Vec 2) => Real.exp (b * G x (y x + z))) hJ).const_mul _)
      (ae_of_all _ fun z => ?_)
    simp only
    rw [← lin_add, ← Real.exp_sum, ← Real.exp_add, Real.exp_le_exp, ← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left (h (y + z)) hb.le
    simp only [Pi.add_apply] at h1
    linarith
  have hl := Real.log_le_log hI0 hI
  rw [Real.log_mul (Real.exp_pos _).ne' (Finset.prod_pos fun x _ => hJ0 x).ne', Real.log_exp,
    Real.log_prod fun x _ => (hJ0 x).ne'] at hl
  rw [← Finset.mul_sum, inv_mul_le_iff₀ hb, mul_add, mul_inv_cancel_left₀ hb.ne']
  linarith

end Linear

/-- The diagonal of the sum of the covariances. -/
private lemma tot_diag (N : Network) {r k : ℕ} {B : ℝ} (v : Fin k → Site N → Vec 2)
    {q : Site N → ℕ → Mat 2} (hq : ∀ x, Steps r B (q x)) (i : Fin k) :
    tot (fun m => siteKer N v fun x => q x (m + 1) - q x m) r i i / 2 =
      ∑ x, dotM (q x r) (outer (v i x) (v i x)) := by
  have h1 : ∀ x l, dotM (q x (l + 1) - q x l) (outer (v i x) (v i x)) =
      dotM (q x (l + 1)) (outer (v i x) (v i x)) - dotM (q x l) (outer (v i x) (v i x)) :=
    fun x l => by simp only [dotM, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
  have h2 : ∀ x, dotM (q x 0) (outer (v i x) (v i x)) = 0 := fun x => by
    rw [(hq x).zero]; simp [dotM]
  simp only [tot, Matrix.sum_apply, siteKer, Matrix.of_apply, ovl, h1]
  rw [← Finset.mul_sum, Finset.sum_comm, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_range_sub fun l => dotM (q x l) (outer (v i x) (v i x)), h2, sub_zero]

/-- The sum over the states is at most the product of the sums over the supports. -/
private lemma start_bound (N : Network) (c : FiniteLevels) {k : ℕ} [NeZero k]
    {v : Fin k → Site N → Vec 2} (hinj : Function.Injective v) {B : ℝ} {q : Site N → ℕ → Mat 2}
    (hq : ∀ x, Steps c.r B (q x)) (ν : Site N → FiniteLaw 2) (hν : ∀ i x, v i x ∈ (ν x).supp)
    (h : Site N → Vec 2 → ℝ) {a : ℝ} (ha : ∀ i, a ≤ ∑ x, h x (v i x)) (y : Site N → Vec 2) :
    start c (fun m => siteKer N v fun x => q x (m + 1) - q x m) (lin N v y) ≤
      -a + ∑ x, (ν x).terminal (fun s => h x s - dotM (q x c.r) (outer s s)) (y x) := by
  classical
  have hpos : 0 < ∑ i, Real.exp (lin N v y i -
      tot (fun m => siteKer N v fun x => q x (m + 1) - q x m) c.r i i / 2) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  unfold start
  rw [Real.log_le_iff_le_exp hpos, Real.exp_add, Real.exp_sum]
  simp only [exp_terminal]
  let e : Site N → Vec 2 → ℝ := fun x s =>
    Real.exp (h x s - dotM (q x c.r) (outer s s) + inner ℝ s (y x))
  have h1 : ∀ i, Real.exp (lin N v y i -
      tot (fun m => siteKer N v fun x => q x (m + 1) - q x m) c.r i i / 2) ≤
      Real.exp (-a) * ∏ x, e x (v i x) := fun i => by
    rw [tot_diag N v hq, ← Real.exp_sum, ← Real.exp_add, Real.exp_le_exp]
    have h2 : lin N v y i = ∑ x, inner ℝ (v i x) (y x) := by
      change (∑ x, inner ℝ (y x) (v i x)) = _
      exact Finset.sum_congr rfl fun x _ => real_inner_comm _ _
    rw [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linarith [ha i]
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  change _ ≤ ∏ x, ∑ s ∈ (ν x).supp, e x s
  rw [Finset.prod_univ_sum, ← Finset.sum_image (f := fun p : Site N → Vec 2 => ∏ x, e x (p x))
    (g := v) hinj.injOn]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
    fun p _ _ => Finset.prod_nonneg fun x _ => (Real.exp_pos _).le
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
  exact Fintype.mem_piFinset.mpr (hν i)

theorem init_bound (C : CascadeRecursion) (N : Network) (c : FiniteLevels) (hc : 1 ≤ c.r) {k : ℕ}
    [NeZero k] {v : Fin k → Site N → Vec 2} (hinj : Function.Injective v) {B : ℝ}
    {q : Site N → ℕ → Mat 2} (hq : ∀ x, Steps c.r B (q x)) (ν : Site N → FiniteLaw 2)
    (hν : ∀ i x, v i x ∈ (ν x).supp) (h : Site N → Vec 2 → ℝ) {a : ℝ}
    (ha : ∀ i, a ≤ ∑ x, h x (v i x)) :
    Phi c (fun m => siteKer N v fun x => q x (m + 1) - q x m) ≤
      -a + ∑ x, siteRec c (ν x) (q x) (h x) := by
  rw [Phi_eq c C hc]
  set Q : ℕ → Mat k := fun m => siteKer N v fun x => q x (m + 1) - q x m with hQ
  let F : Site N → Vec 2 → ℝ := fun x =>
    (ν x).terminal fun s => h x s - dotM (q x c.r) (outer s s)
  have hF : ∀ x, Moderate (F x) := fun x => terminal_moderate _ _
  have hpos : ∀ n m, m + n = c.r → ∀ i, m ≤ i → i < m + n → 0 < times c i := fun n m hm i _ hi =>
    (times_mem c i (by omega)).1
  have key : ∀ n m, m + n = c.r → ∀ y : Site N → Vec 2,
      climb (times c) Q (start c Q) n m (lin N v y) ≤
        -a + ∑ x, climb (times c) (fun m => (2 : ℝ) • (q x (m + 1) - q x m)) (F x) n m (y x) := by
    intro n
    induction n with
    | zero => exact fun m _ y => start_bound N c hinj hq ν hν h ha y
    | succ n ih =>
      intro m hm y
      have hm' : m + 1 + n = c.r := by omega
      exact step_bound N v (fun x => (hq x).inc m) (times_mem c m (by omega)).1
        (climb_moderate Q (hpos n (m + 1) hm') (start_moderate c Q))
        (fun x => climb_moderate _ (hpos n (m + 1) hm') (hF x)) (ih (m + 1) hm') y
  have h0 := key c.r 0 (by omega) 0
  rw [lin_zero] at h0
  exact h0

end SpinGlass.Aff
