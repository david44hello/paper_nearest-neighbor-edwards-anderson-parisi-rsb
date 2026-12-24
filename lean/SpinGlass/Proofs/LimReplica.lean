-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimDefs

/-! The normalizer is replaced by a mean over further replicas. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Cav

/-! ### Elementary inequalities -/

private theorem inv_pow_diff {s t : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) (n : ℕ) :
    |(s ^ n)⁻¹ - (t ^ n)⁻¹| ≤ n * |s - t| := by
  have h0 : 0 < s := one_pos.trans_le hs
  have h1 : 0 < t := one_pos.trans_le ht
  have ha : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
  have hb : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  have ha0 : 0 ≤ s⁻¹ := (inv_pos.mpr h0).le
  have hb0 : 0 ≤ t⁻¹ := (inv_pos.mpr h1).le
  have hd : |s⁻¹ - t⁻¹| ≤ |s - t| := by
    have h2 : s⁻¹ - t⁻¹ = (t - s) * (s⁻¹ * t⁻¹) := by field_simp
    rw [h2, abs_mul, abs_sub_comm t s, abs_of_nonneg (mul_nonneg ha0 hb0)]
    exact mul_le_of_le_one_right (abs_nonneg _) ((mul_le_mul ha hb hb0 zero_le_one).trans (one_mul 1).le)
  rw [← inv_pow, ← inv_pow]
  induction n with
  | zero => simp
  | succ n ih =>
    have h3 : s⁻¹ ^ (n + 1) - t⁻¹ ^ (n + 1) =
        s⁻¹ ^ n * (s⁻¹ - t⁻¹) + t⁻¹ * (s⁻¹ ^ n - t⁻¹ ^ n) := by ring
    have h4 : |s⁻¹ ^ n * (s⁻¹ - t⁻¹)| ≤ |s - t| := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg ha0 n)]
      calc _ ≤ 1 * |s⁻¹ - t⁻¹| := mul_le_mul_of_nonneg_right (pow_le_one₀ ha0 ha) (abs_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact hd
    have h5 : |t⁻¹ * (s⁻¹ ^ n - t⁻¹ ^ n)| ≤ n * |s - t| := by
      rw [abs_mul, abs_of_nonneg hb0]
      calc _ ≤ 1 * |s⁻¹ ^ n - t⁻¹ ^ n| := mul_le_mul_of_nonneg_right hb (abs_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact ih
    rw [h3]
    push_cast
    refine (abs_add_le _ _).trans ?_
    linarith

private theorem cosh_le (x : ℝ) : Real.cosh x ≤ Real.exp |x| := by
  rw [← Real.cosh_abs, Real.cosh_eq]
  have : Real.exp (-|x|) ≤ Real.exp |x| := Real.exp_le_exp.mpr (by linarith [abs_nonneg x])
  linarith

section one
variable {E : Type} [MeasurableSpace E] {ν : Measure E} [IsProbabilityMeasure ν] {z : E → ℝ}

private theorem cosh_integrable (hz : Measurable z)
    (hi : ∀ c : ℝ, Integrable (fun x => Real.exp (c * |z x|)) ν) :
    Integrable (fun x => Real.cosh (z x)) ν := by
  refine (hi 1).mono' (Real.continuous_cosh.measurable.comp hz).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _), one_mul]
  exact cosh_le _

private theorem one_le_mean (hz : Measurable z)
    (hi : ∀ c : ℝ, Integrable (fun x => Real.exp (c * |z x|)) ν) :
    1 ≤ ∫ x, Real.cosh (z x) ∂ν := by
  have h := integral_mono (integrable_const 1) (cosh_integrable hz hi) fun x => Real.one_le_cosh (z x)
  simpa using h

/-- Jensen's inequality for powers. -/
private theorem pow_mean_le {g : E → ℝ} (h0 : ∀ x, 0 ≤ g x) (n : ℕ) (hg : Integrable g ν)
    (hgn : Integrable (fun x => g x ^ n) ν) : (∫ x, g x ∂ν) ^ n ≤ ∫ x, g x ^ n ∂ν :=
  (convexOn_pow n).map_integral_le (continuous_pow n).continuousOn isClosed_Ici
    (Eventually.of_forall h0) hg hgn

/-- The mean of the normalizer is close to its limit. -/
private theorem mean_dist (hz : Measurable z)
    (hi : ∀ c : ℝ, Integrable (fun x => Real.exp (c * |z x|)) ν) {M : ℕ} (hM : 0 < M) :
    Integrable (fun y : Fin M → E => |(∑ j, Real.cosh (z (y j))) / M - ∫ x, Real.cosh (z x) ∂ν|)
      (Measure.pi fun _ => ν) ∧
    ∫ y : Fin M → E, |(∑ j, Real.cosh (z (y j))) / M - ∫ x, Real.cosh (z x) ∂ν|
      ∂Measure.pi (fun _ => ν) ≤ Real.sqrt (∫ x, Real.exp (2 * |z x|) ∂ν) / Real.sqrt M := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hcm : Measurable fun x => Real.cosh (z x) := Real.continuous_cosh.measurable.comp hz
  have hci := cosh_integrable hz hi
  have hsq : Integrable (fun x => Real.cosh (z x) ^ 2) ν := by
    refine (hi 2).mono' (hcm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc _ ≤ Real.exp |z x| ^ 2 := pow_le_pow_left₀ (Real.cosh_pos _).le (cosh_le _) 2
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hL2 : MemLp (fun x => Real.cosh (z x)) 2 ν :=
    (memLp_two_iff_integrable_sq hcm.aestronglyMeasurable).mpr hsq
  set Z := ∫ x, Real.cosh (z x) ∂ν with hZ
  let X : (Fin M → E) → ℝ := fun y => ∑ j, Real.cosh (z (y j))
  have hcoord : ∀ j : Fin M, MeasurePreserving (fun y : Fin M → E => y j)
      (Measure.pi fun _ => ν) ν := fun j => measurePreserving_eval (fun _ => ν) j
  have hXj : ∀ j : Fin M, MemLp (fun y : Fin M → E => Real.cosh (z (y j))) 2
      (Measure.pi fun _ => ν) := fun j => hL2.comp_measurePreserving (hcoord j)
  have hXL : MemLp X 2 (Measure.pi fun _ => ν) := memLp_finsetSum _ fun j _ => hXj j
  have hXm : ∫ y, X y ∂Measure.pi (fun _ : Fin M => ν) = M * Z := by
    simp only [X]
    rw [integral_finsetSum _ fun j _ => (hXj j).integrable one_le_two]
    have h1 : ∀ j : Fin M, ∫ y : Fin M → E, Real.cosh (z (y j)) ∂Measure.pi (fun _ => ν) = Z :=
      fun j => integral_comp_eval (μ := fun _ : Fin M => ν) (i := j)
        (f := fun x => Real.cosh (z x)) hcm.aestronglyMeasurable
    simp [h1]
  have hvar : Var[X; Measure.pi fun _ : Fin M => ν] ≤ M * ∫ x, Real.exp (2 * |z x|) ∂ν := by
    have h1 := variance_sum_pi (μ := fun _ : Fin M => ν) (X := fun _ x => Real.cosh (z x))
      fun _ => hL2
    have h2 : Var[fun x => Real.cosh (z x); ν] ≤ ∫ x, Real.exp (2 * |z x|) ∂ν := by
      refine (variance_le_expectation_sq hcm.aestronglyMeasurable).trans
        (integral_mono hsq (hi 2) fun x => ?_)
      calc _ ≤ Real.exp |z x| ^ 2 := pow_le_pow_left₀ (Real.cosh_pos _).le (cosh_le _) 2
        _ = _ := by rw [← Real.exp_nat_mul]; norm_num
    have h3 : X = ∑ j : Fin M, fun y : Fin M → E => Real.cosh (z (y j)) := by
      funext y; simp [X]
    rw [h3, h1]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left h2 hM'.le
  -- the centered mean
  let Δ : (Fin M → E) → ℝ := fun y => X y / M - Z
  have hΔ : ∀ y, Δ y = (X y - M * Z) / M := fun y => by simp only [Δ]; field_simp
  have hΔL : MemLp Δ 2 (Measure.pi fun _ => ν) := by
    have h1 : Δ = fun y => (M : ℝ)⁻¹ * X y - Z := by funext y; simp only [Δ]; ring
    rw [h1]
    exact (hXL.const_mul (M : ℝ)⁻¹).sub (memLp_const Z)
  have hΔ2 : ∫ y, Δ y ^ 2 ∂Measure.pi (fun _ : Fin M => ν) ≤ (∫ x, Real.exp (2 * |z x|) ∂ν) / M := by
    have h1 : ∫ y, Δ y ^ 2 ∂Measure.pi (fun _ : Fin M => ν) =
        Var[X; Measure.pi fun _ : Fin M => ν] / (M : ℝ) ^ 2 := by
      rw [variance_eq_integral hXL.aestronglyMeasurable.aemeasurable, hXm, ← integral_div]
      exact integral_congr_ae (Eventually.of_forall fun y => by simp only [hΔ, div_pow])
    rw [h1, div_le_div_iff₀ (by positivity) hM']
    calc _ ≤ (M * ∫ x, Real.exp (2 * |z x|) ∂ν) * M := mul_le_mul_of_nonneg_right hvar hM'.le
      _ = _ := by ring
  have hΔi : Integrable (fun y => |Δ y|) (Measure.pi fun _ : Fin M => ν) :=
    (hΔL.integrable one_le_two).abs
  refine ⟨hΔi, ?_⟩
  have h2 : (∫ y, |Δ y| ∂Measure.pi (fun _ : Fin M => ν)) ^ 2 ≤
      ∫ y, Δ y ^ 2 ∂Measure.pi (fun _ : Fin M => ν) := by
    have h3 := pow_mean_le (ν := Measure.pi fun _ : Fin M => ν) (g := fun y => |Δ y|)
      (fun _ => abs_nonneg _) 2 hΔi (by simpa only [sq_abs] using hΔL.integrable_sq)
    simpa only [sq_abs] using h3
  rw [← Real.sqrt_div' _ hM'.le]
  exact Real.le_sqrt_of_sq_le (h2.trans hΔ2)

end one

theorem replica_approx {E : Type} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    {z : E → ℝ} (hz : Measurable z) (hi : ∀ c : ℝ, Integrable (fun x => Real.exp (c * |z x|)) ν)
    {n M : ℕ} (hM : 0 < M) {D B : ℝ} (hD : 0 ≤ D) {φ : Fin n → ℝ → ℝ} (hφ : ∀ a, Growth D (φ a))
    {f : (Fin n → E) → ℝ} (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) :
    |∫ w : Rep n M → E, f (fun a => w (.inl a)) * quot φ (fun i => z (w i))
        ∂Measure.pi (fun _ => ν) -
      (∫ x : Fin n → E, f x * ∏ a, φ a (z (x a)) ∂Measure.pi fun _ => ν) /
        (∫ x, Real.cosh (z x) ∂ν) ^ n| ≤
      B * D ^ n * n * (∫ x, Real.exp ((2 * n * D + 4) * |z x|) ∂ν) / Real.sqrt M := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  obtain ⟨x₀⟩ : Nonempty E := nonempty_of_isProbabilityMeasure ν
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB fun _ => x₀)
  set Z := ∫ x, Real.cosh (z x) ∂ν with hZdef
  have hZ : 1 ≤ Z := one_le_mean hz hi
  let S : (Fin M → E) → ℝ := fun y => (∑ j, Real.cosh (z (y j))) / M
  have hS1 : ∀ y, 1 ≤ S y := fun y => by
    simp only [S]
    rw [le_div_iff₀ hM', one_mul]
    calc (M : ℝ) = ∑ _j : Fin M, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun j _ => Real.one_le_cosh _
  have hSm : Measurable S := (Finset.measurable_sum _ fun j _ =>
    Real.continuous_cosh.measurable.comp (hz.comp (measurable_pi_apply j))).div_const _
  let a : (Fin n → E) → ℝ := fun x => f x * ∏ a, φ a (z (x a))
  let b : (Fin M → E) → ℝ := fun y => (S y ^ n)⁻¹
  -- the integral splits
  have hsplit : ∫ w : Rep n M → E, f (fun a => w (.inl a)) * quot φ (fun i => z (w i))
      ∂Measure.pi (fun _ => ν) = (∫ x, a x ∂Measure.pi fun _ : Fin n => ν) *
        ∫ y, b y ∂Measure.pi fun _ : Fin M => ν := by
    have h := measurePreserving_sumPiEquivProdPi (X := fun _ : Fin n ⊕ Fin M => E) fun _ => ν
    refine Eq.trans ?_ (integral_prod_mul (μ := Measure.pi fun _ : Fin n => ν)
      (ν := Measure.pi fun _ : Fin M => ν) a b)
    have h' : ∫ w, (fun q : (Fin n → E) × (Fin M → E) => a q.1 * b q.2)
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin M => E) w) ∂Measure.pi (fun _ => ν) =
        ∫ q, a q.1 * b q.2 ∂(Measure.pi fun _ : Fin n => ν).prod (Measure.pi fun _ : Fin M => ν) :=
      MeasurePreserving.integral_comp' h fun q : (Fin n → E) × (Fin M → E) => a q.1 * b q.2
    refine Eq.trans ?_ h'
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [a, b, S, quot]
    rw [div_eq_mul_inv, ← mul_assoc]
    rfl
  rw [hsplit, div_eq_mul_inv, ← mul_sub, abs_mul]
  -- the numerator
  set A₁ := ∫ x, Real.exp (D * |z x|) ∂ν
  have ha : |∫ x, a x ∂Measure.pi fun _ : Fin n => ν| ≤ B * (D ^ n * A₁ ^ n) := by
    have h1 : Integrable (fun x : Fin n → E => ∏ k, D * Real.exp (D * |z (x k)|))
        (Measure.pi fun _ => ν) :=
      Integrable.fintype_prod (f := fun _ : Fin n => fun x => D * Real.exp (D * |z x|))
        fun _ => (hi D).const_mul D
    have h2 : ∫ x : Fin n → E, ∏ k, D * Real.exp (D * |z (x k)|) ∂Measure.pi (fun _ => ν) =
        D ^ n * A₁ ^ n := by
      rw [integral_fintype_prod_eq_prod fun _ : Fin n => fun x => D * Real.exp (D * |z x|)]
      simp only [integral_const_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [mul_pow]
    rw [← h2, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (f := a) (h1.const_mul B) (Eventually.of_forall fun x => ?_)
    simp only [a]
    rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
    exact mul_le_mul (hB x) (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun k _ => (hφ k).2 _)
      (Finset.prod_nonneg fun _ _ => abs_nonneg _) hB0
  -- the denominator
  obtain ⟨hdi, hd⟩ := mean_dist hz hi hM
  set A₂ := ∫ x, Real.exp (2 * |z x|) ∂ν
  have hbm : Measurable b := (hSm.pow_const n).inv
  have hbi : Integrable b (Measure.pi fun _ : Fin M => ν) := by
    refine Integrable.of_bound hbm.aestronglyMeasurable 1 (Eventually.of_forall fun y => ?_)
    have h1 : 1 ≤ S y ^ n := one_le_pow₀ (hS1 y)
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans h1))]
    exact inv_le_one_of_one_le₀ h1
  have hb : |∫ y, b y ∂Measure.pi (fun _ : Fin M => ν) - (Z ^ n)⁻¹| ≤
      n * (Real.sqrt A₂ / Real.sqrt M) := by
    have h1 : ∫ y, b y ∂Measure.pi (fun _ : Fin M => ν) - (Z ^ n)⁻¹ =
        ∫ y, (b y - (Z ^ n)⁻¹) ∂Measure.pi (fun _ : Fin M => ν) := by
      rw [integral_sub hbi (integrable_const _)]; simp
    rw [h1]
    refine (norm_integral_le_of_norm_le (f := fun y => b y - (Z ^ n)⁻¹) (hdi.const_mul (n : ℝ))
      (Eventually.of_forall fun y => inv_pow_diff (hS1 y) hZ n)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg n)
  set A := ∫ x, Real.exp ((2 * n * D + 4) * |z x|) ∂ν
  have hA₂1 : 1 ≤ A₂ := by
    have h := integral_mono (integrable_const 1) (hi 2) fun x =>
      Real.one_le_exp (show 0 ≤ 2 * |z x| by positivity)
    simpa using h
  -- the product of the moments
  have hmom : 0 < n → A₁ ^ n * Real.sqrt A₂ ≤ A := fun hn => by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hexp : ∀ (c : ℝ) (k : ℕ) x, Real.exp (c * |z x|) ^ k = Real.exp (k * c * |z x|) :=
      fun c k x => by rw [← Real.exp_nat_mul]; ring_nf
    have hmono : ∀ {c d : ℝ}, c ≤ d → ∫ x, Real.exp (c * |z x|) ∂ν ≤ ∫ x, Real.exp (d * |z x|) ∂ν :=
      fun hcd => integral_mono (hi _) (hi _) fun x =>
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcd (abs_nonneg _))
    have h1 : (A₁ ^ n) ^ 2 ≤ A := by
      rw [← pow_mul]
      refine (pow_mean_le (fun x => (Real.exp_pos _).le) (n * 2) (hi D)
        (by simp only [hexp]; exact hi _)).trans ?_
      simp only [hexp]
      refine hmono ?_
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hD]
    have h2 : A₂ ^ 2 ≤ A := by
      refine (pow_mean_le (fun x => (Real.exp_pos _).le) 2 (hi 2)
        (by simp only [hexp]; exact hi _)).trans ?_
      simp only [hexp]
      refine hmono ?_
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hD]
    have h3 : Real.sqrt A₂ ≤ A₂ := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    have h4 : 0 ≤ A₁ ^ n := pow_nonneg (integral_nonneg fun x => (Real.exp_pos _).le) n
    have h5 := mul_le_mul_of_nonneg_left h3 h4
    nlinarith [sq_nonneg (A₁ ^ n - A₂)]
  have hA0 : 0 ≤ A := integral_nonneg fun x => (Real.exp_pos _).le
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM'
  have hA₁0 : 0 ≤ A₁ := integral_nonneg fun x => (Real.exp_pos _).le
  calc _ ≤ B * (D ^ n * A₁ ^ n) * (n * (Real.sqrt A₂ / Real.sqrt M)) :=
        mul_le_mul ha hb (abs_nonneg _) (by positivity)
    _ = B * D ^ n * n * (A₁ ^ n * Real.sqrt A₂) / Real.sqrt M := by ring
    _ ≤ _ := by
        rcases Nat.eq_zero_or_pos n with hn | hn
        · subst hn; simp
        · refine div_le_div_of_nonneg_right ?_ hsM.le
          exact mul_le_mul_of_nonneg_left (hmom hn) (by positivity)

end SpinGlass.Cav
