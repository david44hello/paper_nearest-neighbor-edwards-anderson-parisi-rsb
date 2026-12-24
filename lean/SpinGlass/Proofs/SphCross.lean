-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.SphField

/-! The cross identity for a sphere model. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Sph

variable {β Q : ℝ} {p : ℝ → Measure (ℝ × ℝ)} {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁]
  [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁]
  [IsProbabilityMeasure P₂] {G : Ω₁ → ProbabilityMeasure Hil} {Y : Ω₂ → Hil → ℝ}
  {G' : Ω₁ × Ω₂ → ProbabilityMeasure Hil}


/-- At most exponential growth in both variables. -/
private def Growth (ψ : ℝ × ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ x, |ψ x| ≤ C * Real.exp (C * (|x.1| + |x.2|))

private lemma test_const {f : ℝ → ℝ} (hf : Test f) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ x, |f x| ≤ C * Real.exp (C * |x|) ∧ |deriv f x| ≤ C * Real.exp (C * |x|) := by
  obtain ⟨C, hC⟩ := hf.2.2
  refine ⟨C, ?_, hC⟩
  have := (abs_nonneg _).trans (hC 0).1
  simpa using this

private lemma growth_step {C a b : ℝ} (hC : 0 ≤ C) :
    C * Real.exp (C * |b|) ≤ (C + 1) * Real.exp ((C + 1) * (|a| + |b|)) := by
  refine mul_le_mul (by linarith) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by linarith)
  nlinarith [abs_nonneg a, abs_nonneg b, mul_nonneg hC (abs_nonneg a)]

private lemma growth_tanh {f : ℝ → ℝ} (hf : Test f) :
    Growth fun x => Real.tanh x.1 * f x.2 := by
  obtain ⟨C, h0, hC⟩ := test_const hf
  refine ⟨C + 1, fun x => ?_⟩
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_tanh_lt_one _).le).trans
    ((hC _).1.trans (growth_step h0))

private lemma growth_deriv {f : ℝ → ℝ} (hf : Test f) : Growth fun x => deriv f x.2 := by
  obtain ⟨C, h0, hC⟩ := test_const hf
  exact ⟨C + 1, fun x => (hC _).2.trans (growth_step h0)⟩

private lemma growth_fst {f : ℝ → ℝ} (hf : Test f) : Growth fun x => x.1 * f x.2 := by
  obtain ⟨C, h0, hC⟩ := test_const hf
  refine ⟨C + 1, fun x => ?_⟩
  rw [abs_mul]
  have h1 : |x.1| ≤ Real.exp |x.1| := by linarith [Real.add_one_le_exp |x.1|]
  have h2 : (C + 1) * Real.exp ((C + 1) * (|x.1| + |x.2|)) =
      Real.exp |x.1| * ((C + 1) * Real.exp (C * |x.1| + (C + 1) * |x.2|)) := by
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  rw [h2]
  refine mul_le_mul h1 ((hC _).1.trans ?_) (abs_nonneg _) (Real.exp_pos _).le
  refine mul_le_mul (by linarith) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by linarith)
  nlinarith [abs_nonneg x.1, abs_nonneg x.2, mul_nonneg h0 (abs_nonneg x.1)]

private lemma growth_split {C : ℝ} (hC : 0 ≤ C) (a b : ℝ) : C * Real.exp (C * (|a| + |b|)) ≤
    C * (Real.exp (2 * C * |a|) + Real.exp (2 * C * |b|)) := by
  refine mul_le_mul_of_nonneg_left ?_ hC
  have h1 : ∀ a : ℝ, Real.exp (2 * C * a) = Real.exp (C * a) ^ 2 := fun a => by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [mul_add, Real.exp_add, h1, h1]
  nlinarith [sq_nonneg (Real.exp (C * |a|) - Real.exp (C * |b|)), Real.exp_pos (C * |a|),
    Real.exp_pos (C * |b|)]

private lemma growth_nonneg {C : ℝ} {ψ : ℝ × ℝ → ℝ}
    (hC : ∀ x, |ψ x| ≤ C * Real.exp (C * (|x.1| + |x.2|))) : 0 ≤ C := by
  have := (abs_nonneg _).trans (hC (0, 0))
  simpa using this

/-- Functions of exponential growth have bounded integrals under all pair laws. -/
private lemma pair_bound {lam : Measure ℝ} (hl : PairFacts Q p lam) {ψ : ℝ × ℝ → ℝ}
    (hψ : Measurable ψ) (hg : Growth ψ) :
    ∃ B, ∀ r, |r| ≤ Q → |∫ x, ψ x ∂p r| ≤ B := by
  obtain ⟨C, hC⟩ := hg
  have h0 := growth_nonneg hC
  refine ⟨C * (∫ x, Real.exp (2 * C * |x|) ∂lam + ∫ x, Real.exp (2 * C * |x|) ∂lam), fun r hr => ?_⟩
  have hm := hl.moment (2 * C)
  have hc : ∀ {ν : Measure ℝ}, AEStronglyMeasurable (fun x : ℝ => Real.exp (2 * C * |x|)) ν :=
    fun {ν} => (by fun_prop : Continuous fun x : ℝ => Real.exp (2 * C * |x|)).aestronglyMeasurable
  have i1 : Integrable (fun x : ℝ × ℝ => Real.exp (2 * C * |x.1|)) (p r) :=
    (integrable_map_measure hc measurable_fst.aemeasurable).mp (by rw [hl.fst r hr]; exact hm)
  have i2 : Integrable (fun x : ℝ × ℝ => Real.exp (2 * C * |x.2|)) (p r) :=
    (integrable_map_measure hc measurable_snd.aemeasurable).mp (by rw [hl.snd r hr]; exact hm)
  have e1 : ∫ x : ℝ × ℝ, Real.exp (2 * C * |x.1|) ∂p r = ∫ x, Real.exp (2 * C * |x|) ∂lam := by
    rw [← hl.fst r hr, integral_map measurable_fst.aemeasurable hc]
  have e2 : ∫ x : ℝ × ℝ, Real.exp (2 * C * |x.2|) ∂p r = ∫ x, Real.exp (2 * C * |x|) ∂lam := by
    rw [← hl.snd r hr, integral_map measurable_snd.aemeasurable hc]
  have i3 : Integrable (fun x : ℝ × ℝ =>
      C * (Real.exp (2 * C * |x.1|) + Real.exp (2 * C * |x.2|))) (p r) := (i1.add i2).const_mul C
  have h1 := norm_integral_le_of_norm_le (f := ψ) i3
    (ae_of_all (p r) fun x => (hC x).trans (growth_split h0 x.1 x.2))
  refine h1.trans_eq ?_
  rw [integral_const_mul, integral_add i1 i2, e1, e2]

private lemma pair_meas (hp : Measurable p) (hp' : ∀ r, IsProbabilityMeasure (p r))
    {ψ : ℝ × ℝ → ℝ} (hψ : Measurable ψ) : Measurable fun r => ∫ x, ψ x ∂p r := by
  have hκ : IsMarkovKernel (Kernel.mk p hp) := ⟨hp'⟩
  exact (hψ.stronglyMeasurable.integral_kernel (κ := Kernel.mk p hp)).measurable

private lemma pair_neg {lam : Measure ℝ} (hl : PairFacts Q p lam) {ψ : ℝ × ℝ → ℝ}
    (hψ : Measurable ψ) {r : ℝ} (hr : r ∈ Set.Icc 0 Q) :
    ∫ x, ψ x ∂p (-r) = ∫ x, ψ (x.1, -x.2) ∂p r := by
  rw [hl.neg r hr, integral_map (by fun_prop) hψ.aestronglyMeasurable]

private lemma gram_meas : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => gram z.2 :=
  measurable_gram.comp measurable_snd

private lemma entry_meas (a b : ℕ) : Measurable fun R : Matrices => R a b :=
  (measurable_pi_apply b).comp (measurable_pi_apply a)

private lemma value_meas (M : SphereModel β Q p P₁ P₂ G Y G') (i : ℕ) :
    Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => Y z.1.2 (z.2 i) :=
  M.measY.comp ((measurable_snd.comp measurable_fst).prodMk
    ((measurable_pi_apply i).comp measurable_snd))

private lemma growth_int (hQ : 0 < Q) (M : SphereModel β Q p P₁ P₂ G Y G') (a b : ℕ)
    {F : Matrices → ℝ} (hF : boundedBorel F) {ψ : ℝ × ℝ → ℝ} (hψ : Measurable ψ)
    (hg : Growth ψ) : Integrable (fun z : (Ω₁ × Ω₂) × (ℕ → Hil) =>
      F (gram z.2) * ψ (Y z.1.2 (z.2 a), Y z.1.2 (z.2 b))) (sampled (P₁.prod P₂) G') := by
  obtain ⟨B, hB⟩ := hF.2
  obtain ⟨C, hC⟩ := hg
  have h0 := growth_nonneg hC
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  refine Integrable.mono' (((exp_integrable hQ M (2 * C) a).add
    (exp_integrable hQ M (2 * C) b)).const_mul (B * C))
    ((hF.1.comp gram_meas).mul (hψ.comp ((value_meas M a).prodMk
      (value_meas M b)))).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, mul_assoc]
  exact mul_le_mul (hB _) ((hC _).trans (growth_split h0 _ _)) (abs_nonneg _) hB0

/-- The field identity for all pairs of labels, also equal ones. -/
private lemma star (hQ : 0 < Q) (hp : Measurable p) (hp' : ∀ r, IsProbabilityMeasure (p r))
    {lam : Measure ℝ} (hl : PairFacts Q p lam) (M : SphereModel β Q p P₁ P₂ G Y G') (a b : ℕ)
    {F : Matrices → ℝ} (hF : boundedBorel F) {ψ : ℝ × ℝ → ℝ} (hψ : Measurable ψ)
    (hg : Growth ψ) :
    ∫ z, F (gram z.2) * ψ (Y z.1.2 (z.2 a), Y z.1.2 (z.2 b)) ∂sampled (P₁.prod P₂) G' =
      ∫ z, F (gram z.2) * ∫ x, ψ x ∂p (gram z.2 a b) ∂sampled (P₁.prod P₂) G' := by
  rcases ne_or_eq a b with hab | hab
  · exact field_integral hQ hp hp' M hab hF hψ hg
  subst hab
  have hdiag : Measurable fun x : ℝ × ℝ => ψ (x.1, x.1) := by fun_prop
  have hgd : Growth fun x : ℝ × ℝ => ψ (x.1, x.1) := by
    obtain ⟨C, hC⟩ := hg
    have h0 := growth_nonneg hC
    refine ⟨2 * C, fun x => (hC _).trans ?_⟩
    refine mul_le_mul (by linarith) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by linarith)
    simp only
    nlinarith [mul_nonneg h0 (abs_nonneg x.2)]
  have h1 := field_integral hQ hp hp' M (Nat.succ_ne_self a).symm hF hdiag hgd
  have hO := overlaps_of_model hQ M
  refine h1.trans (integral_congr_ae ?_)
  filter_upwards [ae_of_ae_map gram_meas.aemeasurable hO.bound,
    ae_of_ae_map gram_meas.aemeasurable hO.diag] with z h2 h3
  have hc : Measurable fun x : ℝ => ψ (x, x) := by fun_prop
  have h4 : ∫ x, ψ (x.1, x.1) ∂p (gram z.2 a a.succ) = ∫ x, ψ (x, x) ∂lam := by
    rw [← hl.fst _ (h2 a a.succ), integral_map measurable_fst.aemeasurable hc.aestronglyMeasurable]
  have h5 : ∫ x, ψ x ∂p (gram z.2 a a) = ∫ x, ψ (x, x) ∂lam := by
    rw [h3 a, hl.top, integral_map (by fun_prop) hψ.aestronglyMeasurable]
  simp only [h4, h5]

/-- An entry of the matrix, cut off at `±Q`. -/
private def clip (Q : ℝ) (c d : ℕ) (R : Matrices) : ℝ := max (-Q) (min Q (R c d))

private lemma clip_bdd (hQ : 0 < Q) {F : Matrices → ℝ} (hF : boundedBorel F) (c d : ℕ) :
    boundedBorel fun R => F R * clip Q c d R := by
  obtain ⟨B, hB⟩ := hF.2
  refine ⟨hF.1.mul (measurable_const.max (measurable_const.min (entry_meas c d))), B * Q,
    fun R => ?_⟩
  rw [abs_mul]
  refine mul_le_mul (hB R) (abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)
    (abs_nonneg _) ((abs_nonneg _).trans (hB R))

private lemma clip_eq {R : Matrices} {c d : ℕ} (h : |R c d| ≤ Q) : clip Q c d R = R c d := by
  rw [clip, min_eq_right (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]

private lemma bound_ae (hQ : 0 < Q) (M : SphereModel β Q p P₁ P₂ G Y G') :
    ∀ᵐ z ∂sampled (P₁.prod P₂) G', ∀ a b, |gram z.2 a b| ≤ Q :=
  ae_of_ae_map gram_meas.aemeasurable (overlaps_of_model hQ M).bound

/-- The field identity with an additional entry as a factor. -/
private lemma star_entry (hQ : 0 < Q) (hp : Measurable p) (hp' : ∀ r, IsProbabilityMeasure (p r))
    {lam : Measure ℝ} (hl : PairFacts Q p lam) (M : SphereModel β Q p P₁ P₂ G Y G')
    (a b c d : ℕ) {F : Matrices → ℝ} (hF : boundedBorel F) {ψ : ℝ × ℝ → ℝ} (hψ : Measurable ψ)
    (hg : Growth ψ) :
    Integrable (fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => F (gram z.2) * (gram z.2 c d *
      ψ (Y z.1.2 (z.2 a), Y z.1.2 (z.2 b)))) (sampled (P₁.prod P₂) G') ∧
    ∫ z, F (gram z.2) * (gram z.2 c d * ψ (Y z.1.2 (z.2 a), Y z.1.2 (z.2 b)))
        ∂sampled (P₁.prod P₂) G' =
      ∫ z, F (gram z.2) * (gram z.2 c d * ∫ x, ψ x ∂p (gram z.2 a b))
        ∂sampled (P₁.prod P₂) G' := by
  have hF' := clip_bdd hQ hF c d
  have h1 := star hQ hp hp' hl M a b hF' hψ hg
  have h2 := growth_int hQ M a b hF' hψ hg
  have e1 : (fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => F (gram z.2) * clip Q c d (gram z.2) *
      ψ (Y z.1.2 (z.2 a), Y z.1.2 (z.2 b))) =ᵐ[sampled (P₁.prod P₂) G'] fun z =>
      F (gram z.2) * (gram z.2 c d * ψ (Y z.1.2 (z.2 a), Y z.1.2 (z.2 b))) := by
    filter_upwards [bound_ae hQ M] with z hz
    rw [clip_eq (hz c d), mul_assoc]
  refine ⟨h2.congr e1, (integral_congr_ae e1.symm).trans (h1.trans (integral_congr_ae ?_))⟩
  filter_upwards [bound_ae hQ M] with z hz
  simp only [clip_eq (hz c d), mul_assoc]

/-- Bounded functions of the entries are integrable. -/
private lemma entry_int (hQ : 0 < Q) (M : SphereModel β Q p P₁ P₂ G Y G') {F : Matrices → ℝ}
    (hF : boundedBorel F) {g : ℝ → ℝ} (hg : Measurable g) (hb : ∃ B, ∀ r, |r| ≤ Q → |g r| ≤ B)
    (a b c d : ℕ) :
    Integrable (fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => F (gram z.2) * g (gram z.2 a b))
      (sampled (P₁.prod P₂) G') ∧
    Integrable (fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => F (gram z.2) * (gram z.2 c d *
      g (gram z.2 a b))) (sampled (P₁.prod P₂) G') := by
  have hprob := sampled_prob (P := P₁.prod P₂) M.measG'
  obtain ⟨B, hB⟩ := hb
  obtain ⟨A, hA⟩ := hF.2
  have m1 : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => F (gram z.2) := hF.1.comp gram_meas
  have m2 : ∀ a b, Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => gram z.2 a b := fun a b =>
    (entry_meas a b).comp gram_meas
  constructor
  · refine Integrable.of_bound (m1.mul (hg.comp (m2 a b))).aestronglyMeasurable (A * B) ?_
    filter_upwards [bound_ae hQ M] with z hz
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hA _) (hB _ (hz a b)) (abs_nonneg _) ((abs_nonneg _).trans (hA 0))
  · refine Integrable.of_bound (m1.mul ((m2 c d).mul (hg.comp (m2 a b)))).aestronglyMeasurable
      (A * (Q * B)) ?_
    filter_upwards [bound_ae hQ M] with z hz
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul (hA _) (mul_le_mul (hz c d) (hB _ (hz a b)) (abs_nonneg _) hQ.le)
      (by positivity) ((abs_nonneg _).trans (hA 0))

private lemma test_even {f : ℝ → ℝ} (hf : Test f) (x : ℝ) : deriv f (-x) = deriv f x := by
  have h1 := deriv_comp_neg f x
  have h2 : (fun x => f (-x)) = fun x => -f x := funext hf.2.1
  rw [h2, deriv.fun_neg] at h1
  linarith

private lemma tanh_cont : Continuous Real.tanh :=
  (Real.continuous_sinh.div Real.continuous_cosh fun x => (Real.cosh_pos x).ne').congr
    fun x => (Real.tanh_eq_sinh_div_cosh x).symm

theorem cross_of_model (hβ : 0 < β) (hQ : 0 < Q) (hp : Measurable p)
    (hp' : ∀ r, IsProbabilityMeasure (p r)) {lam : Measure ℝ} (hl : PairFacts Q p lam)
    (M : SphereModel β Q p P₁ P₂ G Y G') {f : ℝ → ℝ} (hf : Test f) :
    Cross Q ((sampled (P₁.prod P₂) G').map fun z => gram z.2) (crossMean p f)
      (fieldMean β p f) := by
  have cf : Continuous f := hf.1.continuous
  have cf' : Continuous (deriv f) := hf.1.continuous_deriv le_rfl
  have m1 : Measurable fun x : ℝ × ℝ => Real.tanh x.1 * f x.2 :=
    ((tanh_cont.comp continuous_fst).mul (cf.comp continuous_snd)).measurable
  have m2 : Measurable fun x : ℝ × ℝ => x.1 * f x.2 :=
    (continuous_fst.mul (cf.comp continuous_snd)).measurable
  have m3 : Measurable fun x : ℝ × ℝ => deriv f x.2 := (cf'.comp continuous_snd).measurable
  have mH : Measurable (crossMean p f) := pair_meas hp hp' m1
  have mD : Measurable fun r => ∫ x, deriv f x.2 ∂p r := pair_meas hp hp' m3
  have mΦ : Measurable fun r => ∫ x, x.1 * f x.2 ∂p r := pair_meas hp hp' m2
  have mK : Measurable (fieldMean β p f) := (mΦ.const_mul _).sub (measurable_id.mul mD)
  obtain ⟨BH, hBH⟩ := pair_bound hl m1 (growth_tanh hf)
  obtain ⟨BΦ, hBΦ⟩ := pair_bound hl m2 (growth_fst hf)
  obtain ⟨BD, hBD⟩ := pair_bound hl m3 (growth_deriv hf)
  have hKb : ∀ r, |r| ≤ Q → |fieldMean β p f r| ≤ (β ^ 2)⁻¹ * BΦ + Q * BD := fun r hr => by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hBΦ r hr) (by positivity)
    · rw [abs_mul]
      exact mul_le_mul hr (hBD r hr) (abs_nonneg _) hQ.le
  refine ⟨mH, mK, fun r hr => ?_, fun r hr => ?_, ?_, ?_⟩
  · unfold crossMean
    rw [pair_neg hl m1 hr, ← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only [hf.2.1, mul_neg])
  · unfold fieldMean
    rw [pair_neg hl m2 hr, pair_neg hl m3 hr]
    have h1 : ∫ x : ℝ × ℝ, x.1 * f (-x.2) ∂p r = -∫ x : ℝ × ℝ, x.1 * f x.2 ∂p r := by
      rw [← integral_neg]
      exact integral_congr_ae (ae_of_all _ fun x => by simp only [hf.2.1, mul_neg])
    simp only [h1, test_even hf]
    ring
  · refine ⟨max BH ((β ^ 2)⁻¹ * BΦ + Q * BD), fun r hr => ?_⟩
    have hr' := abs_le.mpr hr
    exact ⟨(hBH r hr').trans (le_max_left _ _), (hKb r hr').trans (le_max_right _ _)⟩
  intro n i j hi hj F hF
  have hsymm := ae_of_ae_map gram_meas.aemeasurable (overlaps_of_model hQ M).symm
  let S := sampled (P₁.prod P₂) G'
  let T : ℕ → ℝ := fun l => ∫ z, F (gram z.2) * (gram z.2 i l * crossMean p f (gram z.2 j l)) ∂S
  have hT : ∀ l, Integrable (fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => F (gram z.2) * (gram z.2 i l *
      (Real.tanh (Y z.1.2 (z.2 l)) * f (Y z.1.2 (z.2 j))))) S ∧
      ∫ z, F (gram z.2) * (gram z.2 i l *
        (Real.tanh (Y z.1.2 (z.2 l)) * f (Y z.1.2 (z.2 j)))) ∂S = T l := fun l => by
    obtain ⟨h1, h2⟩ := star_entry hQ hp hp' hl M l j i l hF.1 m1 (growth_tanh hf)
    refine ⟨h1, h2.trans (integral_congr_ae ?_)⟩
    filter_upwards [hsymm] with z hz
    rw [hz l j]
    rfl
  obtain ⟨iD, eD⟩ := star_entry hQ hp hp' hl M i j i j hF.1 m3 (growth_deriv hf)
  have eΦ := star hQ hp hp' hl M i j hF.1 m2 (growth_fst hf)
  have hibp := sampled_ibp hQ M hi hj hF hf
  have jT : ∀ l, Integrable (fun z : (Ω₁ × Ω₂) × (ℕ → Hil) =>
      F (gram z.2) * (gram z.2 i l * crossMean p f (gram z.2 j l))) S := fun l =>
    (entry_int hQ M hF.1 mH ⟨BH, hBH⟩ j l i l).2
  have jΦ := (entry_int hQ M hF.1 mΦ ⟨BΦ, hBΦ⟩ i j i j).1
  have jD := (entry_int hQ M hF.1 mD ⟨BD, hBD⟩ i j i j).2
  -- the right side of the integration by parts
  have hR : ∫ z, F (gram z.2) * (gram z.2 i j * deriv f (Y z.1.2 (z.2 j)) +
      f (Y z.1.2 (z.2 j)) * ∑ l ∈ Finset.range n, gram z.2 i l * Real.tanh (Y z.1.2 (z.2 l))) ∂S =
      ∫ z, F (gram z.2) * (gram z.2 i j * deriv f (Y z.1.2 (z.2 j))) ∂S +
        ∑ l ∈ Finset.range n, T l := by
    have h1 : ∀ z : (Ω₁ × Ω₂) × (ℕ → Hil), F (gram z.2) * (gram z.2 i j *
        deriv f (Y z.1.2 (z.2 j)) + f (Y z.1.2 (z.2 j)) * ∑ l ∈ Finset.range n,
          gram z.2 i l * Real.tanh (Y z.1.2 (z.2 l))) =
        F (gram z.2) * (gram z.2 i j * deriv f (Y z.1.2 (z.2 j))) + ∑ l ∈ Finset.range n,
          F (gram z.2) * (gram z.2 i l *
            (Real.tanh (Y z.1.2 (z.2 l)) * f (Y z.1.2 (z.2 j)))) := fun z => by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun l _ => by ring
    simp only [h1]
    rw [integral_add iD (integrable_finsetSum _ fun l _ => (hT l).1),
      integral_finsetSum _ fun l _ => (hT l).1]
    exact congrArg _ (Finset.sum_congr rfl fun l _ => (hT l).2)
  have hN : ∫ z, F (gram z.2) * (f (Y z.1.2 (z.2 j)) *
      (gram z.2 i n * Real.tanh (Y z.1.2 (z.2 n)))) ∂S = T n := by
    rw [← (hT n).2]
    exact integral_congr_ae (ae_of_all _ fun z => by simp only; ring)
  -- the right side of the claim
  have hC : ∫ z, F (gram z.2) * (∑ l ∈ Finset.range n, gram z.2 i l *
      crossMean p f (gram z.2 j l) - fieldMean β p f (gram z.2 i j)) ∂S =
      ∑ l ∈ Finset.range n, T l - ((β ^ 2)⁻¹ *
        ∫ z, F (gram z.2) * ∫ x, x.1 * f x.2 ∂p (gram z.2 i j) ∂S -
        ∫ z, F (gram z.2) * (gram z.2 i j * ∫ x, deriv f x.2 ∂p (gram z.2 i j)) ∂S) := by
    have h1 : ∀ z : (Ω₁ × Ω₂) × (ℕ → Hil), F (gram z.2) * (∑ l ∈ Finset.range n, gram z.2 i l *
        crossMean p f (gram z.2 j l) - fieldMean β p f (gram z.2 i j)) =
        ∑ l ∈ Finset.range n, F (gram z.2) * (gram z.2 i l * crossMean p f (gram z.2 j l)) -
          ((β ^ 2)⁻¹ * (F (gram z.2) * ∫ x, x.1 * f x.2 ∂p (gram z.2 i j)) -
            F (gram z.2) * (gram z.2 i j * ∫ x, deriv f x.2 ∂p (gram z.2 i j))) := fun z => by
      rw [mul_sub, Finset.mul_sum, fieldMean]
      ring
    simp only [h1]
    have j3 : Integrable (fun z : (Ω₁ × Ω₂) × (ℕ → Hil) =>
        (β ^ 2)⁻¹ * (F (gram z.2) * ∫ x, x.1 * f x.2 ∂p (gram z.2 i j)) -
          F (gram z.2) * (gram z.2 i j * ∫ x, deriv f x.2 ∂p (gram z.2 i j))) S :=
      (jΦ.const_mul _).sub jD
    rw [integral_sub (integrable_finsetSum _ fun l _ => jT l) j3,
      integral_finsetSum _ fun l _ => jT l, integral_sub (jΦ.const_mul _) jD, integral_const_mul]
  have mF := hF.1.1
  have mL : Measurable fun R : Matrices => F R * (R i n * crossMean p f (R j n)) :=
    mF.mul ((entry_meas i n).mul (mH.comp (entry_meas j n)))
  have mR : Measurable fun R : Matrices => F R * (∑ l ∈ Finset.range n, R i l *
      crossMean p f (R j l) - fieldMean β p f (R i j)) :=
    mF.mul ((Finset.measurable_sum _ fun l _ => (entry_meas i l).mul
      (mH.comp (entry_meas j l))).sub (mK.comp (entry_meas i j)))
  rw [integral_map gram_meas.aemeasurable mL.aestronglyMeasurable,
    integral_map gram_meas.aemeasurable mR.aestronglyMeasurable]
  refine Eq.trans ?_ hC.symm
  change (n : ℝ) * T n = _
  have e1 : ∫ z, F (gram z.2) * ∫ x, x.1 * f x.2 ∂p (gram z.2 i j) ∂S =
      β ^ 2 * (∫ z, F (gram z.2) * (gram z.2 i j * ∫ x, deriv f x.2 ∂p (gram z.2 i j)) ∂S +
        ∑ l ∈ Finset.range n, T l - n * T n) := by
    rw [← eD, ← hR, ← hN]
    exact eΦ.symm.trans hibp
  rw [e1, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  ring

end SpinGlass.Sph
