-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.AffMix

/-! A small Gaussian field: the logarithm of the mixture to first order in the variance, and
the change of the mean over two samples. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass.Aff
variable {S Ω : Type} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
  [Nonempty S] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω → S → ℝ}
  {D : S → S → ℝ} {V : ℝ} (μ : Measure S) [IsProbabilityMeasure μ]

/-! ### Elementary calculus and exponential inequalities -/

private lemma monotoneOn_of_hasDerivAt_nonneg {D : Set ℝ} (hD : Convex ℝ D)
    {f f' : ℝ → ℝ} (hf : ∀ x ∈ D, HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ D, 0 ≤ f' x) : MonotoneOn f D :=
  monotoneOn_of_deriv_nonneg hD
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(hf x (interior_subset hx)).deriv]; exact hpos x (interior_subset hx))

private lemma antitoneOn_of_hasDerivAt_nonpos {D : Set ℝ} (hD : Convex ℝ D)
    {f f' : ℝ → ℝ} (hf : ∀ x ∈ D, HasDerivAt f (f' x) x)
    (hneg : ∀ x ∈ D, f' x ≤ 0) : AntitoneOn f D :=
  antitoneOn_of_deriv_nonpos hD
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(hf x (interior_subset hx)).deriv]; exact hneg x (interior_subset hx))

private lemma abs_exp_sub_one_le (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hx)), abs_of_nonneg hx]
    have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have h2 : (1 - x) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
    linarith
  · push_neg at hx
    have hle : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hx.le
    rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_of_neg hx]
    have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have h2 : 1 ≤ Real.exp (-x) := Real.one_le_exp (by linarith)
    nlinarith

private lemma abs_exp_sub_one_sub_le (x : ℝ) : |Real.exp x - 1 - x| ≤ x ^ 2 * Real.exp |x| := by
  have hnonneg : 0 ≤ Real.exp x - 1 - x := by linarith [Real.add_one_le_exp x]
  rw [abs_of_nonneg hnonneg]
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    let q : ℝ → ℝ := fun t => t ^ 2 / 2 - (1 - Real.exp (-t) - t * Real.exp (-t))
    have hq_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt q (t * (1 - Real.exp (-t))) t := by
      intro t _
      have hsq : HasDerivAt (fun y : ℝ => y ^ 2 / 2) t t :=
        ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by norm_num)
      have he : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-t) * (-1)) t :=
        (hasDerivAt_id t).neg.exp
      have hte : HasDerivAt (fun y : ℝ => y * Real.exp (-y))
          (1 * Real.exp (-t) + t * (Real.exp (-t) * (-1))) t :=
        (hasDerivAt_id t).mul he
      exact (hsq.sub (((hasDerivAt_const t (1 : ℝ)).sub he).sub hte)).congr_deriv (by ring)
    have hq_mono : MonotoneOn q (Set.Ici (0 : ℝ)) :=
      monotoneOn_of_hasDerivAt_nonneg (convex_Ici _) hq_deriv fun t ht =>
        mul_nonneg ht (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)))
    have hq0 : 0 ≤ x ^ 2 / 2 - (1 - Real.exp (-x) - x * Real.exp (-x)) := by
      have := hq_mono (le_rfl : (0 : ℝ) ≤ 0) hx hx
      simpa [q] using this
    have hmul : (1 - Real.exp (-x) - x * Real.exp (-x)) * Real.exp x ≤ (x ^ 2 / 2) * Real.exp x :=
      mul_le_mul_of_nonneg_right (by linarith [hq0]) (Real.exp_pos x).le
    have hsimp : (1 - Real.exp (-x) - x * Real.exp (-x)) * Real.exp x = Real.exp x - 1 - x := by
      have hinv : Real.exp (-x) * Real.exp x = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      linear_combination -(1 + x) * hinv
    rw [hsimp] at hmul
    nlinarith [sq_nonneg x, Real.exp_pos x]
  · push_neg at hx
    rw [abs_of_neg hx]
    let q : ℝ → ℝ := fun t => t ^ 2 / 2 - (Real.exp t - 1 - t)
    have hq_deriv : ∀ t ∈ Set.Iic (0 : ℝ), HasDerivAt q (t + 1 - Real.exp t) t := by
      intro t _
      have hsq : HasDerivAt (fun y : ℝ => y ^ 2 / 2) t t :=
        ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by norm_num)
      have he := ((Real.hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id t)
      exact (hsq.sub he).congr_deriv (by ring)
    have hq_anti : AntitoneOn q (Set.Iic (0 : ℝ)) :=
      antitoneOn_of_hasDerivAt_nonpos (convex_Iic _) hq_deriv fun t _ => by
        linarith [Real.add_one_le_exp t]
    have hq0 : 0 ≤ x ^ 2 / 2 - (Real.exp x - 1 - x) := by
      have := hq_anti hx.le (le_rfl : (0 : ℝ) ≤ 0) hx.le
      simpa [q] using this
    have h1 : 1 ≤ Real.exp (-x) := Real.one_le_exp (by linarith)
    nlinarith [sq_nonneg x]

private lemma exp_fourth_moment_le {v : ℝ} (hv : 0 ≤ v) :
    Real.exp (6 * v) - 4 * Real.exp (3 * v) + 6 * Real.exp v - 3 ≤
      21 * v ^ 2 * Real.exp (6 * v) := by
  let f : ℝ → ℝ := fun u => Real.exp (6 * u) - 4 * Real.exp (3 * u) + 6 * Real.exp u - 3
  let f' : ℝ → ℝ := fun u => 6 * Real.exp (6 * u) - 12 * Real.exp (3 * u) + 6 * Real.exp u
  let f'' : ℝ → ℝ := fun u => 36 * Real.exp (6 * u) - 36 * Real.exp (3 * u) + 6 * Real.exp u
  have hf_deriv : ∀ u : ℝ, HasDerivAt f (f' u) u := fun u => by
    have h6 : HasDerivAt (fun y : ℝ => Real.exp (6 * y)) (Real.exp (6 * u) * 6) u :=
      (((hasDerivAt_id u).const_mul 6).exp).congr_deriv (by dsimp only [id]; ring)
    have h3 : HasDerivAt (fun y : ℝ => Real.exp (3 * y)) (Real.exp (3 * u) * 3) u :=
      (((hasDerivAt_id u).const_mul 3).exp).congr_deriv (by dsimp only [id]; ring)
    exact ((((h6.sub (h3.const_mul 4)).add ((Real.hasDerivAt_exp u).const_mul 6)).sub_const 3)).congr_deriv
      (by simp only [f']; ring)
  have hf'_deriv : ∀ u : ℝ, HasDerivAt f' (f'' u) u := fun u => by
    have h6 : HasDerivAt (fun y : ℝ => Real.exp (6 * y)) (Real.exp (6 * u) * 6) u :=
      (((hasDerivAt_id u).const_mul 6).exp).congr_deriv (by dsimp only [id]; ring)
    have h3 : HasDerivAt (fun y : ℝ => Real.exp (3 * y)) (Real.exp (3 * u) * 3) u :=
      (((hasDerivAt_id u).const_mul 3).exp).congr_deriv (by dsimp only [id]; ring)
    exact (((h6.const_mul 6).sub (h3.const_mul 12)).add ((Real.hasDerivAt_exp u).const_mul 6)).congr_deriv
      (by simp only [f'']; ring)
  have hf''_le : ∀ u ∈ Set.Icc (0 : ℝ) v, f'' u ≤ 42 * Real.exp (6 * v) := fun u hu => by
    have h1 : Real.exp (6 * u) ≤ Real.exp (6 * v) := Real.exp_le_exp.mpr (by linarith [hu.2])
    have h2 : Real.exp u ≤ Real.exp (6 * v) := Real.exp_le_exp.mpr (by linarith [hu.1, hu.2])
    have h3 : 0 ≤ Real.exp (3 * u) := (Real.exp_pos _).le
    simp only [f'']; linarith
  let g₁ : ℝ → ℝ := fun u => 42 * Real.exp (6 * v) * u - f' u
  have hg₁_mono : MonotoneOn g₁ (Set.Icc 0 v) :=
    monotoneOn_of_hasDerivAt_nonneg (convex_Icc 0 v)
      (f' := fun u => 42 * Real.exp (6 * v) - f'' u)
      (fun u _ => (((hasDerivAt_id u).const_mul (42 * Real.exp (6 * v))).sub (hf'_deriv u)).congr_deriv
        (by ring))
      (fun u hu => by linarith [hf''_le u hu])
  have hf'_le : ∀ u ∈ Set.Icc (0 : ℝ) v, f' u ≤ 42 * Real.exp (6 * v) * u := fun u hu => by
    have hmono : 0 ≤ 42 * Real.exp (6 * v) * u - f' u := by
      have h1 := hg₁_mono ⟨le_rfl, hv⟩ hu hu.1
      have hg0 : g₁ 0 = 0 := by simp only [g₁, f', mul_zero, Real.exp_zero]; ring
      rw [hg0] at h1
      exact h1
    linarith
  let g₂ : ℝ → ℝ := fun u => 21 * Real.exp (6 * v) * u ^ 2 - f u
  have hg₂_mono : MonotoneOn g₂ (Set.Icc 0 v) :=
    monotoneOn_of_hasDerivAt_nonneg (convex_Icc 0 v)
      (f' := fun u => 42 * Real.exp (6 * v) * u - f' u)
      (fun u _ => by
        have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * u) u :=
          (hasDerivAt_pow 2 u).congr_deriv (by norm_num)
        exact ((hsq.const_mul (21 * Real.exp (6 * v))).sub (hf_deriv u)).congr_deriv (by ring))
      (fun u hu => by linarith [hf'_le u hu])
  have hmono : 0 ≤ 21 * Real.exp (6 * v) * v ^ 2 - f v := by
    have h1 := hg₂_mono ⟨le_rfl, hv⟩ ⟨hv, le_rfl⟩ hv
    have hg20 : g₂ 0 = 0 := by
      simp only [g₂, f, mul_zero, zero_pow (by norm_num : 2 ≠ 0), Real.exp_zero]
      ring
    rw [hg20] at h1
    exact h1
  dsimp only [f] at hmono
  have hrhs : 21 * Real.exp (6 * v) * v ^ 2 = 21 * v ^ 2 * Real.exp (6 * v) := by ring
  linarith

/-! ### Measure-theoretic and moment helpers -/

private lemma integrable_fun_add {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} (hf : Integrable f ν) (hg : Integrable g ν) :
    Integrable (fun x => f x + g x) ν := hf.add hg

private lemma integrable_fun_sub {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} (hf : Integrable f ν) (hg : Integrable g ν) :
    Integrable (fun x => f x - g x) ν := hf.sub hg

private lemma integrable_fun_abs {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → ℝ} (hf : Integrable f ν) :
    Integrable (fun x => |f x|) ν := by
  simpa only [Real.norm_eq_abs] using hf.norm

private lemma abs_integral_le {α : Type*} [MeasurableSpace α] {ν : Measure α} {f : α → ℝ} :
    |∫ x, f x ∂ν| ≤ ∫ x, |f x| ∂ν := by
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f

private lemma diag_nonneg (hg : GaussField P g D) (s : S) : 0 ≤ D s s := by
  have h := hg.psd {s} (fun _ => 1)
  simpa using h

private lemma V_nonneg [Nonempty S] (hD : ∀ s t : S, |D s t| ≤ V) : 0 ≤ V :=
  (abs_nonneg _).trans (hD (Classical.arbitrary S) (Classical.arbitrary S))

private lemma measurable_wick (hg : GaussField P g D) (y : ℝ) (s : S) :
    Measurable fun ω => wick D y (g ω) s :=
  ((hg.meas s).const_mul y).sub measurable_const

private lemma measurable_prod_countable {α β : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] [MeasurableSpace β]
    {F : Ω → α → β} (hF : ∀ a, Measurable fun ω => F ω a) :
    Measurable fun p : Ω × α => F p.1 p.2 := by
  intro u hu
  have heq : (fun p : Ω × α => F p.1 p.2) ⁻¹' u =
      ⋃ a : α, ((fun ω => F ω a) ⁻¹' u) ×ˢ ({a} : Set α) := by
    ext ⟨ω, a⟩; simp
  rw [heq]
  exact MeasurableSet.iUnion fun a => (hF a hu).prod (MeasurableSet.singleton a)

private lemma integrable_prod_of_bound {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (ν : Measure α) [IsProbabilityMeasure ν]
    {F : Ω → α → ℝ} (hmeas : ∀ a, Measurable fun ω => F ω a)
    (hint : ∀ a, Integrable (fun ω => F ω a) P)
    {C : ℝ} (hC : ∀ a, ∫ ω, |F ω a| ∂P ≤ C) :
    Integrable (Function.uncurry F) (P.prod ν) := by
  have hm : Measurable (Function.uncurry F) := measurable_prod_countable hmeas
  refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    ⟨Filter.Eventually.of_forall hint, ?_⟩
  refine (integrable_const (max C 0)).mono'
    (measurable_of_countable _).aestronglyMeasurable
    (Filter.Eventually.of_forall fun a => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have h1 : ∫ ω, ‖F ω a‖ ∂P ≤ C := by simpa [Real.norm_eq_abs] using hC a
  exact h1.trans (le_max_left C 0)

private lemma integrable_integral_of_prod {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν]
    {F : Ω → α → ℝ} (hp : Integrable (Function.uncurry F) (P.prod ν)) :
    Integrable (fun ω => ∫ a, F ω a ∂ν) P :=
  ((integrable_prod_iff hp.aestronglyMeasurable).mp hp).2.mono'
    hp.aestronglyMeasurable.integral_prod_right'
    (Filter.Eventually.of_forall fun ω => norm_integral_le_integral_norm _)

private lemma ae_integrable_of_prod {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν]
    {F : Ω → α → ℝ} (hp : Integrable (Function.uncurry F) (P.prod ν)) :
    ∀ᵐ ω ∂P, Integrable (fun a => F ω a) ν :=
  ((integrable_prod_iff hp.aestronglyMeasurable).mp hp).1

private lemma integrable_mul_of_sq {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {f g : α → ℝ} (hf : AEStronglyMeasurable f ν) (hg : AEStronglyMeasurable g ν)
    (hf2 : Integrable (fun x => f x ^ 2) ν) (hg2 : Integrable (fun x => g x ^ 2) ν) :
    Integrable (fun x => f x * g x) ν :=
  ((integrable_fun_add hf2 hg2).const_mul (1 / 2 : ℝ)).mono' (hf.mul hg)
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x)])

private lemma cauchy_schwarz {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {f g : α → ℝ} (hf : AEStronglyMeasurable f ν) (hg : AEStronglyMeasurable g ν)
    (hf2 : Integrable (fun x => f x ^ 2) ν) (hg2 : Integrable (fun x => g x ^ 2) ν) :
    |∫ x, f x * g x ∂ν| ≤ Real.sqrt (∫ x, f x ^ 2 ∂ν) * Real.sqrt (∫ x, g x ^ 2 ∂ν) := by
  have hfg : Integrable (fun x => f x * g x) ν := integrable_mul_of_sq ν hf hg hf2 hg2
  set A := ∫ x, f x ^ 2 ∂ν
  set B := ∫ x, f x * g x ∂ν
  set C := ∫ x, g x ^ 2 ∂ν
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hC : 0 ≤ C := integral_nonneg fun _ => sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := fun t => by
    have h0 : 0 ≤ ∫ x, (t * f x - g x) ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
    have hfun : (fun x => (t * f x - g x) ^ 2) =
        fun x => t ^ 2 * f x ^ 2 - (2 * t) * (f x * g x) + g x ^ 2 := by
      ext x; ring
    rw [hfun, integral_add (integrable_fun_sub (hf2.const_mul _) (hfg.const_mul _)) hg2,
      integral_sub (hf2.const_mul _) (hfg.const_mul _),
      integral_const_mul, integral_const_mul] at h0
    linarith
  have hB2 : B ^ 2 ≤ A * C := by
    by_cases hA0 : A = 0
    · have hB0 : B = 0 := by
        by_contra hne
        have h := hquad ((C + 1) / (2 * B))
        rw [hA0, mul_zero, zero_sub] at h
        have hcalc : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by
          field_simp [hne]
        linarith
      rw [hA0, hB0]; norm_num
    · have h := hquad (B / A)
      have hmul := mul_le_mul_of_nonneg_right h hA
      have hcalc : ((B / A) ^ 2 * A - 2 * (B / A) * B + C) * A = A * C - B ^ 2 := by
        field_simp [hA0]; ring
      rw [zero_mul, hcalc] at hmul
      linarith
  have hprod : (Real.sqrt A * Real.sqrt C) ^ 2 = A * C := by
    rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hC]
  have hnn : 0 ≤ Real.sqrt A * Real.sqrt C := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq_eq_abs]
  exact (Real.sqrt_le_sqrt (hB2.trans_eq hprod.symm)).trans_eq (Real.sqrt_sq hnn)

private lemma sq_integral_le {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {f : α → ℝ} (hf : Integrable f ν)
    (hf2 : Integrable (fun x => f x ^ 2) ν) :
    (∫ x, f x ∂ν) ^ 2 ≤ ∫ x, f x ^ 2 ∂ν := by
  set m := ∫ x, f x ∂ν
  have h0 : 0 ≤ ∫ x, (f x - m) ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  have hfun : (fun x => (f x - m) ^ 2) = fun x => f x ^ 2 - (2 * m) * f x + m ^ 2 := by
    ext x; ring
  have hconst : ∫ _ : α, m ^ 2 ∂ν = m ^ 2 := by simp
  rw [hfun, integral_add (integrable_fun_sub hf2 (hf.const_mul _)) (integrable_const _),
    integral_sub hf2 (hf.const_mul _), integral_const_mul, hconst] at h0
  linarith

private lemma pow_four_integral_le {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {f : α → ℝ} (hf : Integrable f ν)
    (hf2 : Integrable (fun x => f x ^ 2) ν) (hf4 : Integrable (fun x => f x ^ 4) ν) :
    (∫ x, f x ∂ν) ^ 4 ≤ ∫ x, f x ^ 4 ∂ν := by
  have h1 : (∫ x, f x ∂ν) ^ 2 ≤ ∫ x, f x ^ 2 ∂ν := sq_integral_le ν hf hf2
  have h2 : (∫ x, f x ^ 2 ∂ν) ^ 2 ≤ ∫ x, (f x ^ 2) ^ 2 ∂ν :=
    sq_integral_le ν hf2 (hf4.congr (Filter.Eventually.of_forall fun x => by ring))
  have h4 : (fun x => (f x ^ 2) ^ 2) = fun x => f x ^ 4 := by ext x; ring
  rw [h4] at h2
  have h1sq : ((∫ x, f x ∂ν) ^ 2) ^ 2 ≤ (∫ x, f x ^ 2 ∂ν) ^ 2 := by
    simpa only [sq] using mul_self_le_mul_self (sq_nonneg _) h1
  linarith [show (∫ x, f x ∂ν) ^ 4 = ((∫ x, f x ∂ν) ^ 2) ^ 2 by ring]

private lemma inv_pow_four_le_integral_exp {u : S → ℝ}
    (h1 : Integrable (fun s => Real.exp (u s)) μ)
    (hm1 : Integrable (fun s => Real.exp (-u s)) μ)
    (hm2 : Integrable (fun s => Real.exp (-2 * u s)) μ)
    (hm4 : Integrable (fun s => Real.exp (-4 * u s)) μ) :
    (∫ s, Real.exp (u s) ∂μ)⁻¹ ^ 4 ≤ ∫ s, Real.exp (-4 * u s) ∂μ := by
  have hsq1 : (fun s => Real.exp (u s / 2) ^ 2) = fun s => Real.exp (u s) := by
    ext s; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hsq2 : (fun s => Real.exp (-u s / 2) ^ 2) = fun s => Real.exp (-u s) := by
    ext s; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hcs := cauchy_schwarz μ
    (measurable_of_countable (fun s => Real.exp (u s / 2))).aestronglyMeasurable
    (measurable_of_countable (fun s => Real.exp (-u s / 2))).aestronglyMeasurable
    (by rwa [hsq1]) (by rwa [hsq2])
  have hprod : (fun s => Real.exp (u s / 2) * Real.exp (-u s / 2)) = fun _ => (1 : ℝ) := by
    ext s; rw [← Real.exp_add, show u s / 2 + -u s / 2 = 0 by ring, Real.exp_zero]
  rw [hprod, hsq1, hsq2] at hcs
  have hone : (∫ _ : S, (1 : ℝ) ∂μ) = 1 := by simp
  rw [hone, abs_one] at hcs
  have hZ_nonneg : 0 ≤ ∫ s, Real.exp (u s) ∂μ := integral_nonneg fun _ => (Real.exp_pos _).le
  have hM_nonneg : 0 ≤ ∫ s, Real.exp (-u s) ∂μ := integral_nonneg fun _ => (Real.exp_pos _).le
  have hmul : 1 ≤ (∫ s, Real.exp (u s) ∂μ) * ∫ s, Real.exp (-u s) ∂μ := by
    have hsq := mul_self_le_mul_self zero_le_one hcs
    have hrhs : (Real.sqrt (∫ s, Real.exp (u s) ∂μ) * Real.sqrt (∫ s, Real.exp (-u s) ∂μ)) *
        (Real.sqrt (∫ s, Real.exp (u s) ∂μ) * Real.sqrt (∫ s, Real.exp (-u s) ∂μ)) =
        (∫ s, Real.exp (u s) ∂μ) * ∫ s, Real.exp (-u s) ∂μ := by
      calc _ = (Real.sqrt (∫ s, Real.exp (u s) ∂μ) ^ 2) *
                (Real.sqrt (∫ s, Real.exp (-u s) ∂μ) ^ 2) := by ring
        _ = _ := by rw [Real.sq_sqrt hZ_nonneg, Real.sq_sqrt hM_nonneg]
    linarith
  have hZ_pos : 0 < ∫ s, Real.exp (u s) ∂μ := by
    by_contra hle
    have hZ0 : ∫ s, Real.exp (u s) ∂μ = 0 := le_antisymm (not_lt.mp hle) hZ_nonneg
    rw [hZ0, zero_mul] at hmul; linarith
  have hinv_le : (∫ s, Real.exp (u s) ∂μ)⁻¹ ≤ ∫ s, Real.exp (-u s) ∂μ := by
    have := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hZ_pos.le)
    rw [mul_one, ← mul_assoc, inv_mul_cancel₀ hZ_pos.ne', one_mul] at this
    exact this
  have hm2eq : (fun s => Real.exp (-u s) ^ 2) = fun s => Real.exp (-2 * u s) := by
    ext s; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hm4eq : (fun s => Real.exp (-u s) ^ 4) = fun s => Real.exp (-4 * u s) := by
    ext s; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h4 := pow_four_integral_le μ hm1 (by rwa [hm2eq]) (by rwa [hm4eq])
  rw [hm4eq] at h4
  have hinv4 : (∫ s, Real.exp (u s) ∂μ)⁻¹ ^ 4 ≤ (∫ s, Real.exp (-u s) ∂μ) ^ 4 := by
    have hinv_nn : 0 ≤ (∫ s, Real.exp (u s) ∂μ)⁻¹ := inv_nonneg.mpr hZ_pos.le
    have h2 := mul_self_le_mul_self hinv_nn hinv_le
    have h4' := mul_self_le_mul_self (mul_nonneg hinv_nn hinv_nn) h2
    linarith [show (∫ s, Real.exp (u s) ∂μ)⁻¹ ^ 4 =
        ((∫ s, Real.exp (u s) ∂μ)⁻¹ * (∫ s, Real.exp (u s) ∂μ)⁻¹) *
        ((∫ s, Real.exp (u s) ∂μ)⁻¹ * (∫ s, Real.exp (u s) ∂μ)⁻¹) by ring,
      show (∫ s, Real.exp (-u s) ∂μ) ^ 4 =
        ((∫ s, Real.exp (-u s) ∂μ) * (∫ s, Real.exp (-u s) ∂μ)) *
        ((∫ s, Real.exp (-u s) ∂μ) * (∫ s, Real.exp (-u s) ∂μ)) by ring]
  exact hinv4.trans h4

private lemma map_pair_pi_two (ν : Measure S) [IsProbabilityMeasure ν] :
    (Measure.pi fun _ : Fin 2 => ν).map (fun s : Fin 2 → S => (s 0, s 1)) = ν.prod ν := by
  symm
  refine Measure.prod_eq fun A B hA hB => ?_
  rw [Measure.map_apply (measurable_of_countable _) (hA.prod hB)]
  have hpre : (fun s : Fin 2 → S => (s 0, s 1)) ⁻¹' (A ×ˢ B) = Set.univ.pi ![A, B] := by
    ext s
    simp [Set.mem_pi, Fin.forall_fin_two]
  rw [hpre, Measure.pi_pi, Fin.prod_univ_two]
  rfl

private lemma samples_two_eq_prod (ν : Measure S) [IsProbabilityMeasure ν]
    (f : (Fin 2 → S) → ℝ) :
    samples ν 2 f = ∫ p, f ![p.1, p.2] ∂(ν.prod ν) := by
  unfold samples
  rw [← map_pair_pi_two ν, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  congr 1; ext s
  congr 1; ext i; fin_cases i <;> rfl

private lemma integrable_mul_prod_self {f : S → ℝ} (hf : Integrable f μ) :
    Integrable (fun p : S × S => f p.1 * f p.2) (μ.prod μ) :=
  (integrable_prod_iff (measurable_of_countable _).aestronglyMeasurable).mpr
    ⟨Filter.Eventually.of_forall fun x => hf.const_mul (f x),
     by simpa [norm_mul, integral_const_mul] using hf.norm.mul_const (∫ y, ‖f y‖ ∂μ)⟩

private lemma exp_wick_pair (hg : GaussField P g D) {h : ℝ} (h0 : 0 ≤ h) (p q : ℝ) (s t : S) :
    Integrable (fun ω => Real.exp (p * wick D (Real.sqrt h) (g ω) s +
        q * wick D (Real.sqrt h) (g ω) t)) P ∧
      ∫ ω, Real.exp (p * wick D (Real.sqrt h) (g ω) s +
          q * wick D (Real.sqrt h) (g ω) t) ∂P =
        Real.exp ((p * (p - 1) * h * D s s + 2 * p * q * h * D s t +
          q * (q - 1) * h * D t t) / 2) := by
  have hsq : Real.sqrt h ^ 2 = h := Real.sq_sqrt h0
  have hmul : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt h0
  have heq : (fun ω => Real.exp (p * wick D (Real.sqrt h) (g ω) s +
      q * wick D (Real.sqrt h) (g ω) t)) =
      fun ω => Real.exp (-(p * h * D s s + q * h * D t t) / 2) *
        Real.exp ((p * Real.sqrt h) * g ω s + (q * Real.sqrt h) * g ω t) := by
    ext ω
    rw [← Real.exp_add]
    congr 1
    simp only [wick, hsq]
    ring
  have hp := exp_pair hg (p * Real.sqrt h) (q * Real.sqrt h) s t
  rw [heq]
  refine ⟨hp.1.const_mul _, ?_⟩
  rw [integral_const_mul, hp.2, ← Real.exp_add]
  congr 1
  have h1 : (p * Real.sqrt h) ^ 2 = p ^ 2 * h := by rw [mul_pow, hsq]
  have h2 : (q * Real.sqrt h) ^ 2 = q ^ 2 * h := by rw [mul_pow, hsq]
  have h3 : 2 * (p * Real.sqrt h) * (q * Real.sqrt h) = 2 * p * q * h := by
    calc 2 * (p * Real.sqrt h) * (q * Real.sqrt h)
        = 2 * p * q * (Real.sqrt h * Real.sqrt h) := by ring
      _ = 2 * p * q * h := by rw [hmul]
  rw [h1, h2, h3]
  ring

private lemma exp_wick_single (hg : GaussField P g D) {h : ℝ} (h0 : 0 ≤ h) (p : ℝ) (s : S) :
    Integrable (fun ω => Real.exp (p * wick D (Real.sqrt h) (g ω) s)) P ∧
      ∫ ω, Real.exp (p * wick D (Real.sqrt h) (g ω) s) ∂P =
        Real.exp (p * (p - 1) * h * D s s / 2) := by
  have h1 := exp_wick_pair hg h0 p 0 s s
  simpa using h1

private lemma exp_wick_prod_integrable (hg : GaussField P g D) (hD : ∀ s t, |D s t| ≤ V)
    {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (p : ℝ) :
    Integrable (Function.uncurry fun ω s => Real.exp (p * wick D (Real.sqrt h) (g ω) s))
      (P.prod μ) := by
  have hV := V_nonneg hD
  refine integrable_prod_of_bound μ
    (fun s => Real.continuous_exp.measurable.comp ((measurable_wick hg (Real.sqrt h) s).const_mul p))
    (fun s => (exp_wick_single hg h0 p s).1)
    (C := Real.exp (|p * (p - 1)| * V / 2)) fun s => ?_
  have hpos : ∀ ω, |Real.exp (p * wick D (Real.sqrt h) (g ω) s)| =
      Real.exp (p * wick D (Real.sqrt h) (g ω) s) := fun ω => abs_of_pos (Real.exp_pos _)
  simp_rw [hpos]
  rw [(exp_wick_single hg h0 p s).2]
  apply Real.exp_le_exp.mpr
  have hDs : 0 ≤ D s s := diag_nonneg hg s
  have hDsV : D s s ≤ V := (le_abs_self _).trans (hD s s)
  have hbound : p * (p - 1) * h * D s s ≤ |p * (p - 1)| * V := by
    calc p * (p - 1) * h * D s s
        ≤ |p * (p - 1)| * (h * D s s) := by
          have := mul_le_mul_of_nonneg_right (le_abs_self (p * (p - 1))) (mul_nonneg h0 hDs)
          linarith
      _ ≤ |p * (p - 1)| * V := mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
  linarith

private lemma inv_fourth_moment_Z (hg : GaussField P g D) (hD : ∀ s t, |D s t| ≤ V)
    {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    let Z : Ω → ℝ := fun ω => ∫ s, Real.exp (wick D (Real.sqrt h) (g ω) s) ∂μ
    Integrable Z P ∧ (∫ ω, Z ω ∂P = 1) ∧
      Integrable (fun ω => (Z ω)⁻¹ ^ 4) P ∧ ∫ ω, (Z ω)⁻¹ ^ 4 ∂P ≤ Real.exp (10 * V) := by
  intro Z
  have hV := V_nonneg hD
  have hp1 := exp_wick_prod_integrable μ hg hD h0 h1 1
  have hpm1 := exp_wick_prod_integrable μ hg hD h0 h1 (-1)
  have hpm2 := exp_wick_prod_integrable μ hg hD h0 h1 (-2)
  have hpm4 := exp_wick_prod_integrable μ hg hD h0 h1 (-4)
  have hp1' : Integrable (Function.uncurry fun ω s => Real.exp (wick D (Real.sqrt h) (g ω) s))
      (P.prod μ) := by
    simpa only [one_mul] using hp1
  have hZ_int : Integrable Z P := integrable_integral_of_prod μ hp1'
  have hZ_mean : ∫ ω, Z ω ∂P = 1 := by
    change ∫ ω, ∫ s, Real.exp (wick D (Real.sqrt h) (g ω) s) ∂μ ∂P = 1
    rw [integral_integral_swap hp1']
    have hinner : ∀ s : S, ∫ ω, Real.exp (wick D (Real.sqrt h) (g ω) s) ∂P = 1 := fun s => by
      have := (exp_wick_single hg h0 1 s).2
      simpa using this
    simp [hinner]
  have hM4_int : Integrable (fun ω => ∫ s, Real.exp (-4 * wick D (Real.sqrt h) (g ω) s) ∂μ) P :=
    integrable_integral_of_prod μ hpm4
  have hM4_bound :
      ∫ ω, (∫ s, Real.exp (-4 * wick D (Real.sqrt h) (g ω) s) ∂μ) ∂P ≤ Real.exp (10 * V) := by
    rw [integral_integral_swap hpm4]
    have hle : ∀ s : S,
        ∫ ω, Real.exp (-4 * wick D (Real.sqrt h) (g ω) s) ∂P ≤ Real.exp (10 * V) := fun s => by
      rw [(exp_wick_single hg h0 (-4) s).2]
      apply Real.exp_le_exp.mpr
      have hDs : 0 ≤ D s s := diag_nonneg hg s
      have hDsV : D s s ≤ V := (le_abs_self _).trans (hD s s)
      nlinarith
    have hint_s : Integrable (fun s => ∫ ω, Real.exp (-4 * wick D (Real.sqrt h) (g ω) s) ∂P) μ :=
      (integrable_const (Real.exp (10 * V))).mono' (measurable_of_countable _).aestronglyMeasurable
        (Filter.Eventually.of_forall fun s => by
          rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le)]
          exact hle s)
    calc ∫ s, ∫ ω, Real.exp (-4 * wick D (Real.sqrt h) (g ω) s) ∂P ∂μ
        ≤ ∫ _ : S, Real.exp (10 * V) ∂μ := integral_mono hint_s (integrable_const _) hle
      _ = Real.exp (10 * V) := by simp
  have hae : ∀ᵐ ω ∂P,
      (Z ω)⁻¹ ^ 4 ≤ ∫ s, Real.exp (-4 * wick D (Real.sqrt h) (g ω) s) ∂μ := by
    filter_upwards [ae_integrable_of_prod μ hp1', ae_integrable_of_prod μ hpm1,
      ae_integrable_of_prod μ hpm2, ae_integrable_of_prod μ hpm4] with ω h1ω hm1ω hm2ω hm4ω
    exact inv_pow_four_le_integral_exp μ h1ω (by simpa only [neg_one_mul] using hm1ω) hm2ω hm4ω
  have hZinv4_asm : AEStronglyMeasurable (fun ω => (Z ω)⁻¹ ^ 4) P :=
    (hZ_int.aemeasurable.inv.pow_const 4).aestronglyMeasurable
  have hZinv4_int : Integrable (fun ω => (Z ω)⁻¹ ^ 4) P :=
    hM4_int.mono' hZinv4_asm (hae.mono fun ω hω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hω)
  have hZinv4_bound : ∫ ω, (Z ω)⁻¹ ^ 4 ∂P ≤ Real.exp (10 * V) :=
    (integral_mono_ae hZinv4_int hM4_int hae).trans hM4_bound
  exact ⟨hZ_int, hZ_mean, hZinv4_int, hZinv4_bound⟩

private lemma integral_tilted_real {u g : S → ℝ} :
    ∫ s, g s ∂(μ.tilted u) = (∫ s, Real.exp (u s) ∂μ)⁻¹ * ∫ s, Real.exp (u s) * g s ∂μ := by
  rw [integral_tilted]
  simp only [smul_eq_mul, div_eq_inv_mul, mul_assoc, integral_const_mul, integral_mul_const]
  all_goals try (rw [show (fun s => Real.exp (u s) * ((∫ y, Real.exp (u y) ∂μ)⁻¹ * g s)) =
    fun s => (∫ y, Real.exp (u y) ∂μ)⁻¹ * (Real.exp (u s) * g s) by ext s; ring,
    integral_const_mul])
  all_goals try ring

private lemma samples_two_tilted {u : S → ℝ}
    (hu : Integrable (fun s => Real.exp (u s)) μ)
    {f : (Fin 2 → S) → ℝ} (hf : ∀ s, |f s| ≤ 1) :
    samples (boost μ u : Measure S) 2 f =
      (∫ p, f ![p.1, p.2] * Real.exp (u p.1 + u p.2) ∂(μ.prod μ)) /
        (∫ s, Real.exp (u s) ∂μ) ^ 2 := by
  have hp : IsProbabilityMeasure (μ.tilted u) := isProbabilityMeasure_tilted hu
  have hboost : (boost μ u : Measure S) = μ.tilted u := by
    simp [boost, hp]
  rw [hboost, samples_two_eq_prod (μ.tilted u) f]
  have hf_tilt : Integrable (fun p : S × S => f ![p.1, p.2]) ((μ.tilted u).prod (μ.tilted u)) :=
    (integrable_const (1 : ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hf ![p.1, p.2])
  rw [integral_prod _ hf_tilt]
  have hinner : ∀ s : S,
      ∫ t, f ![s, t] ∂(μ.tilted u) =
        (∫ t, Real.exp (u t) ∂μ)⁻¹ * ∫ t, Real.exp (u t) * f ![s, t] ∂μ :=
    fun s => integral_tilted_real μ
  simp_rw [hinner]
  rw [integral_const_mul, integral_tilted_real μ]
  have hpush : ∀ s : S,
      Real.exp (u s) * ∫ t, Real.exp (u t) * f ![s, t] ∂μ =
        ∫ t, f ![s, t] * Real.exp (u s + u t) ∂μ := fun s => by
    rw [← integral_const_mul]
    congr 1; ext t
    rw [Real.exp_add]; ring
  simp_rw [hpush]
  have hprod_int : Integrable (fun p : S × S => f ![p.1, p.2] * Real.exp (u p.1 + u p.2))
      (μ.prod μ) := by
    refine (integrable_mul_prod_self μ hu).mono'
      (measurable_of_countable _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_add]
    have h1 := hf ![p.1, p.2]
    have hexp_pos : 0 < Real.exp (u p.1) * Real.exp (u p.2) :=
      mul_pos (Real.exp_pos _) (Real.exp_pos _)
    nlinarith
  rw [← integral_prod _ hprod_int, div_eq_mul_inv, ← inv_pow]
  ring

/-! ### Main theorems -/

theorem log_taylor {t : ℝ} (ht : -1 < t) :
    |Real.log (1 + t) - t + t ^ 2 / 2| ≤ |t| ^ 3 * (1 + (1 + t)⁻¹) := by
  let φ : ℝ → ℝ := fun x => Real.log (1 + x) - x + x ^ 2 / 2
  have hφ_deriv : ∀ x : ℝ, -1 < x → HasDerivAt φ (x ^ 2 / (1 + x)) x := fun x hx => by
    have h1 : (1 : ℝ) + x ≠ 0 := by linarith
    have hlog : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x :=
      ((hasDerivAt_id x).const_add 1).log h1
    have hsq : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x :=
      ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by norm_num)
    exact ((hlog.sub (hasDerivAt_id x)).add hsq).congr_deriv (by field_simp; ring)
  have hφ_mono : MonotoneOn φ (Set.Ioi (-1 : ℝ)) :=
    monotoneOn_of_hasDerivAt_nonneg (convex_Ioi _)
      (fun x hx => hφ_deriv x hx)
      (fun x hx => div_nonneg (sq_nonneg x) (by linarith [Set.mem_Ioi.mp hx]))
  have hφ0 : φ 0 = 0 := by simp [φ]
  by_cases ht0 : 0 ≤ t
  · have hlo : 0 ≤ φ t := by
      rw [← hφ0]
      exact hφ_mono (by simp) ht ht0
    let ψ : ℝ → ℝ := fun x => x ^ 3 - φ x
    have hψ_deriv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt ψ (x ^ 2 * (2 + 3 * x) / (1 + x)) x := by
      intro x hx
      have hx0 : 0 ≤ x := hx
      have h1 : (1 : ℝ) + x ≠ 0 := by linarith
      have hc : HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x :=
        (hasDerivAt_pow 3 x).congr_deriv (by norm_num)
      exact (hc.sub (hφ_deriv x (by linarith))).congr_deriv (by field_simp; ring)
    have hψ_mono : MonotoneOn ψ (Set.Ici (0 : ℝ)) :=
      monotoneOn_of_hasDerivAt_nonneg (convex_Ici _) hψ_deriv fun x hx => by
        have hx0 : 0 ≤ x := hx
        exact div_nonneg (mul_nonneg (sq_nonneg x) (by linarith)) (by linarith)
    have hhi : φ t ≤ t ^ 3 := by
      have hmono := hψ_mono (le_rfl : (0 : ℝ) ≤ 0) ht0 ht0
      simp only [ψ, hφ0, zero_pow (by norm_num : 3 ≠ 0), sub_zero] at hmono
      linarith
    change |φ t| ≤ |t| ^ 3 * (1 + (1 + t)⁻¹)
    rw [abs_of_nonneg hlo, abs_of_nonneg ht0]
    have hinv : 0 ≤ (1 + t)⁻¹ := inv_nonneg.mpr (by linarith)
    nlinarith [pow_nonneg ht0 3]
  · push_neg at ht0
    have hhi : φ t ≤ 0 := by
      rw [← hφ0]
      exact hφ_mono ht (by simp) ht0.le
    let ψ : ℝ → ℝ := fun x => φ x - x ^ 3 / (1 + x)
    have hψ_deriv : ∀ x ∈ Set.Ioc (-1 : ℝ) 0,
        HasDerivAt ψ (-(x ^ 2 * (2 + x)) / (1 + x) ^ 2) x := by
      intro x hx
      have h1 : (1 : ℝ) + x ≠ 0 := by linarith [hx.1]
      have hc : HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x :=
        (hasDerivAt_pow 3 x).congr_deriv (by norm_num)
      have hd : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
      have hq := hc.div hd h1
      exact ((hφ_deriv x hx.1).sub hq).congr_deriv (by field_simp; ring)
    have hψ_anti : AntitoneOn ψ (Set.Ioc (-1 : ℝ) 0) :=
      antitoneOn_of_hasDerivAt_nonpos (convex_Ioc _ _) hψ_deriv fun x hx => by
        have h2 : 0 ≤ x ^ 2 * (2 + x) := mul_nonneg (sq_nonneg x) (by linarith [hx.1])
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h2) (sq_nonneg _)
    have hlo : t ^ 3 / (1 + t) ≤ φ t := by
      have hanti := hψ_anti ⟨ht, ht0.le⟩ ⟨by norm_num, le_rfl⟩ ht0.le
      simp only [ψ, hφ0, zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_zero] at hanti
      linarith
    change |φ t| ≤ |t| ^ 3 * (1 + (1 + t)⁻¹)
    rw [abs_of_nonpos hhi, abs_of_neg ht0]
    have hneg_pos : 0 ≤ (-t) ^ 3 := pow_nonneg (by linarith) 3
    have hstep : -φ t ≤ (-t) ^ 3 * (1 + t)⁻¹ := by
      have hcube : (-t) ^ 3 = -(t ^ 3) := by ring
      rw [hcube, ← div_eq_mul_inv, neg_div]
      linarith
    linarith

theorem mix_first_order (hg : GaussField P g D) (hD : ∀ s t, |D s t| ≤ V) {h : ℝ} (h0 : 0 ≤ h)
    (h1 : h ≤ 1) :
    |∫ ω, logMean μ (wick D (Real.sqrt h) (g ω)) ∂P + h / 2 * samples μ 2 fun s => D (s 0) (s 1)| ≤
      100 * Real.exp (10 * V) * (h * Real.sqrt h) := by
  have hV : 0 ≤ V := V_nonneg hD
  have hV_le_exp : V ≤ Real.exp V := by linarith [Real.add_one_le_exp V]
  have hV2_le_exp : V ^ 2 ≤ Real.exp (2 * V) := by
    have hsq := mul_self_le_mul_self hV hV_le_exp
    rw [← Real.exp_add, show V + V = 2 * V by ring] at hsq
    simpa only [sq] using hsq
  have hsqrt_h_nn : 0 ≤ Real.sqrt h := Real.sqrt_nonneg h
  have h_le_sqrt : h ≤ Real.sqrt h := by
    have hle1 : Real.sqrt h ≤ 1 := (Real.sqrt_le_sqrt h1).trans_eq Real.sqrt_one
    have := mul_le_mul_of_nonneg_left hle1 hsqrt_h_nn
    rw [Real.mul_self_sqrt h0, mul_one] at this
    exact this
  have hh2_le : h ^ 2 ≤ h * Real.sqrt h := by
    have := mul_le_mul_of_nonneg_left h_le_sqrt h0
    simpa only [sq] using this
  let X : Ω → S → ℝ := fun ω s => wick D (Real.sqrt h) (g ω) s
  let Z : Ω → ℝ := fun ω => ∫ s, Real.exp (X ω s) ∂μ
  let T : Ω → ℝ := fun ω => Z ω - 1
  have hZ_all := inv_fourth_moment_Z μ hg hD h0 h1
  have hZ_int : Integrable Z P := hZ_all.1
  have hZ_mean : ∫ ω, Z ω ∂P = 1 := hZ_all.2.1
  have hZinv4_int : Integrable (fun ω => (Z ω)⁻¹ ^ 4) P := hZ_all.2.2.1
  have hZinv4_bound : ∫ ω, (Z ω)⁻¹ ^ 4 ∂P ≤ Real.exp (10 * V) := hZ_all.2.2.2
  have hT_int : Integrable T P := integrable_fun_sub hZ_int (integrable_const 1)
  have hT_mean : ∫ ω, T ω ∂P = 0 := by
    change ∫ ω, (Z ω - 1) ∂P = 0
    rw [integral_sub hZ_int (integrable_const 1), hZ_mean]
    simp
  have hZ_aem : AEMeasurable Z P := hZ_int.aemeasurable
  have hT_aem : AEMeasurable T P := hT_int.aemeasurable
  -- Second moment of T and comparison with h * samples μ 2 D
  let F₂ : Ω → S × S → ℝ := fun ω p => Real.exp (X ω p.1 + X ω p.2)
  have hF₂_eval : ∀ p : S × S,
      Integrable (fun ω => F₂ ω p) P ∧ ∫ ω, F₂ ω p ∂P = Real.exp (h * D p.1 p.2) := fun p => by
    have hp := exp_wick_pair hg h0 1 1 p.1 p.2
    have hfun : (fun ω => Real.exp (1 * X ω p.1 + 1 * X ω p.2)) = fun ω => F₂ ω p := by
      ext ω; simp only [F₂, one_mul]
    rw [hfun] at hp
    refine ⟨hp.1, hp.2.trans ?_⟩
    congr 1; ring
  have hF₂_prod : Integrable (Function.uncurry F₂) (P.prod (μ.prod μ)) := by
    refine integrable_prod_of_bound (μ.prod μ)
      (fun p => Real.continuous_exp.measurable.comp
        ((measurable_wick hg (Real.sqrt h) p.1).add (measurable_wick hg (Real.sqrt h) p.2)))
      (fun p => (hF₂_eval p).1)
      (C := Real.exp V) fun p => ?_
    have hpos : ∀ ω, |F₂ ω p| = F₂ ω p := fun ω => abs_of_pos (Real.exp_pos _)
    simp_rw [hpos]
    rw [(hF₂_eval p).2]
    apply Real.exp_le_exp.mpr
    have hDp : D p.1 p.2 ≤ V := (le_abs_self _).trans (hD p.1 p.2)
    nlinarith
  have hZ2_eq : ∀ ω, Z ω ^ 2 = ∫ p, F₂ ω p ∂(μ.prod μ) := fun ω => by
    change (∫ s, Real.exp (X ω s) ∂μ) ^ 2 = ∫ p, Real.exp (X ω p.1 + X ω p.2) ∂(μ.prod μ)
    rw [sq, ← integral_prod_mul]
    congr 1; ext p; exact (Real.exp_add _ _).symm
  have hZ2_int : Integrable (fun ω => Z ω ^ 2) P := by
    simp_rw [hZ2_eq]
    exact integrable_integral_of_prod (μ.prod μ) hF₂_prod
  have hZ2_mean : ∫ ω, Z ω ^ 2 ∂P = ∫ p, Real.exp (h * D p.1 p.2) ∂(μ.prod μ) := by
    simp_rw [hZ2_eq]
    rw [integral_integral_swap hF₂_prod]
    congr 1; ext p; exact (hF₂_eval p).2
  have hT2_eq : (fun ω => T ω ^ 2) = fun ω => Z ω ^ 2 - 2 * Z ω + 1 := by
    ext ω; simp only [T]; ring
  have hZ2_sub_2Z_int : Integrable (fun ω => Z ω ^ 2 - 2 * Z ω) P :=
    integrable_fun_sub hZ2_int (hZ_int.const_mul 2)
  have hT2_int : Integrable (fun ω => T ω ^ 2) P := by
    rw [hT2_eq]
    exact integrable_fun_add hZ2_sub_2Z_int (integrable_const 1)
  have hExpD_int : Integrable (fun p : S × S => Real.exp (h * D p.1 p.2)) (μ.prod μ) :=
    (integrable_const (Real.exp V)).mono' (measurable_of_countable _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_exp.mpr
        have hDp : D p.1 p.2 ≤ V := (le_abs_self _).trans (hD p.1 p.2)
        nlinarith)
  have hExpD_sub1_int : Integrable (fun p : S × S => Real.exp (h * D p.1 p.2) - 1) (μ.prod μ) :=
    integrable_fun_sub hExpD_int (integrable_const 1)
  have hD_int : Integrable (fun p : S × S => D p.1 p.2) (μ.prod μ) :=
    (integrable_const V).mono' (measurable_of_countable _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hD p.1 p.2)
  have hT2_mean : ∫ ω, T ω ^ 2 ∂P = ∫ p, (Real.exp (h * D p.1 p.2) - 1) ∂(μ.prod μ) := by
    rw [hT2_eq, integral_add hZ2_sub_2Z_int (integrable_const 1),
      integral_sub hZ2_int (hZ_int.const_mul 2), integral_const_mul, hZ2_mean, hZ_mean]
    have h1P : ∫ _ : Ω, (1 : ℝ) ∂P = 1 := by simp
    have h1μ : ∫ _ : S × S, (1 : ℝ) ∂(μ.prod μ) = 1 := by simp
    rw [h1P, integral_sub hExpD_int (integrable_const 1), h1μ]
    ring
  have hT2_bound : ∫ ω, T ω ^ 2 ∂P ≤ h * Real.exp (2 * V) := by
    rw [hT2_mean]
    have hle : ∀ p : S × S, Real.exp (h * D p.1 p.2) - 1 ≤ h * V * Real.exp V := fun p => by
      have habs := abs_exp_sub_one_le (h * D p.1 p.2)
      have h1' : |h * D p.1 p.2| ≤ h * V := by
        rw [abs_mul, abs_of_nonneg h0]
        exact mul_le_mul_of_nonneg_left (hD p.1 p.2) h0
      have h2' : Real.exp |h * D p.1 p.2| ≤ Real.exp V :=
        Real.exp_le_exp.mpr (by nlinarith)
      calc Real.exp (h * D p.1 p.2) - 1
          ≤ |Real.exp (h * D p.1 p.2) - 1| := le_abs_self _
        _ ≤ |h * D p.1 p.2| * Real.exp |h * D p.1 p.2| := habs
        _ ≤ (h * V) * Real.exp V :=
          mul_le_mul h1' h2' (Real.exp_pos _).le (mul_nonneg h0 hV)
    have hstep : ∫ p, (Real.exp (h * D p.1 p.2) - 1) ∂(μ.prod μ) ≤ h * (V * Real.exp V) := by
      calc ∫ p, (Real.exp (h * D p.1 p.2) - 1) ∂(μ.prod μ)
          ≤ ∫ _ : S × S, h * V * Real.exp V ∂(μ.prod μ) :=
            integral_mono hExpD_sub1_int (integrable_const _) hle
        _ = h * (V * Real.exp V) := by simp [mul_assoc]
    have hVexp : V * Real.exp V ≤ Real.exp (2 * V) := by
      have := mul_le_mul_of_nonneg_right hV_le_exp (Real.exp_pos V).le
      rwa [← Real.exp_add, show V + V = 2 * V by ring] at this
    exact hstep.trans (mul_le_mul_of_nonneg_left hVexp h0)
  have hT2_approx :
      |∫ ω, T ω ^ 2 ∂P - h * samples μ 2 fun s => D (s 0) (s 1)| ≤
        h ^ 2 * Real.exp (3 * V) := by
    have hsamples : samples μ 2 (fun s => D (s 0) (s 1)) = ∫ p, D p.1 p.2 ∂(μ.prod μ) :=
      samples_two_eq_prod μ (fun s => D (s 0) (s 1))
    rw [hT2_mean, hsamples, ← integral_const_mul,
      ← integral_sub hExpD_sub1_int (hD_int.const_mul h)]
    have hle : ∀ p : S × S,
        |Real.exp (h * D p.1 p.2) - 1 - h * D p.1 p.2| ≤ h ^ 2 * V ^ 2 * Real.exp V := fun p => by
      have habs := abs_exp_sub_one_sub_le (h * D p.1 p.2)
      have h1' : (h * D p.1 p.2) ^ 2 ≤ h ^ 2 * V ^ 2 := by
        rw [mul_pow]
        have hD2 : D p.1 p.2 ^ 2 ≤ V ^ 2 := by
          have hsq : |D p.1 p.2| ^ 2 ≤ V ^ 2 := by
            simpa only [sq] using mul_self_le_mul_self (abs_nonneg (D p.1 p.2)) (hD p.1 p.2)
          rwa [sq_abs] at hsq
        exact mul_le_mul_of_nonneg_left hD2 (sq_nonneg h)
      have h2' : Real.exp |h * D p.1 p.2| ≤ Real.exp V := by
        apply Real.exp_le_exp.mpr
        rw [abs_mul, abs_of_nonneg h0]
        have := mul_le_mul_of_nonneg_left (hD p.1 p.2) h0
        nlinarith
      exact habs.trans (mul_le_mul h1' h2' (Real.exp_pos _).le (mul_nonneg (sq_nonneg h) (sq_nonneg V)))
    have hstep :
        |∫ p, (Real.exp (h * D p.1 p.2) - 1 - h * D p.1 p.2) ∂(μ.prod μ)| ≤
          h ^ 2 * (V ^ 2 * Real.exp V) := by
      calc |∫ p, (Real.exp (h * D p.1 p.2) - 1 - h * D p.1 p.2) ∂(μ.prod μ)|
          ≤ ∫ p, |Real.exp (h * D p.1 p.2) - 1 - h * D p.1 p.2| ∂(μ.prod μ) :=
            abs_integral_le
        _ ≤ ∫ _ : S × S, h ^ 2 * V ^ 2 * Real.exp V ∂(μ.prod μ) :=
            integral_mono (integrable_fun_abs (integrable_fun_sub hExpD_sub1_int (hD_int.const_mul h)))
              (integrable_const _) hle
        _ = h ^ 2 * (V ^ 2 * Real.exp V) := by simp [mul_assoc]
    have hV2exp : V ^ 2 * Real.exp V ≤ Real.exp (3 * V) := by
      have := mul_le_mul_of_nonneg_right hV2_le_exp (Real.exp_pos V).le
      rwa [← Real.exp_add, show 2 * V + V = 3 * V by ring] at this
    exact hstep.trans (mul_le_mul_of_nonneg_left hV2exp (sq_nonneg h))
  -- Fourth moment of T
  let F₄ : Ω → S → ℝ := fun ω s => (Real.exp (X ω s) - 1) ^ 4
  have hF₄_eval : ∀ s : S,
      Integrable (fun ω => F₄ ω s) P ∧
        ∫ ω, F₄ ω s ∂P ≤ 25 * h ^ 2 * Real.exp (8 * V) := fun s => by
    have h1 := exp_wick_single hg h0 1 s
    have h2 := exp_wick_single hg h0 2 s
    have h3 := exp_wick_single hg h0 3 s
    have h4 := exp_wick_single hg h0 4 s
    have hexpand : (fun ω => F₄ ω s) = fun ω =>
        Real.exp (4 * X ω s) - 4 * Real.exp (3 * X ω s) +
          6 * Real.exp (2 * X ω s) - 4 * Real.exp (1 * X ω s) + 1 := by
      ext ω
      simp only [F₄]
      have he4 : Real.exp (X ω s) ^ 4 = Real.exp (4 * X ω s) := by
        rw [← Real.exp_nat_mul]; congr 1
      have he3 : Real.exp (X ω s) ^ 3 = Real.exp (3 * X ω s) := by
        rw [← Real.exp_nat_mul]; congr 1
      have he2 : Real.exp (X ω s) ^ 2 = Real.exp (2 * X ω s) := by
        rw [← Real.exp_nat_mul]; congr 1
      have he1 : Real.exp (1 * X ω s) = Real.exp (X ω s) := by rw [one_mul]
      rw [he1, ← he4, ← he3, ← he2]; ring
    have h43 : Integrable (fun ω => Real.exp (4 * X ω s) - 4 * Real.exp (3 * X ω s)) P :=
      integrable_fun_sub h4.1 (h3.1.const_mul 4)
    have h432 : Integrable (fun ω => Real.exp (4 * X ω s) - 4 * Real.exp (3 * X ω s) +
        6 * Real.exp (2 * X ω s)) P :=
      integrable_fun_add h43 (h2.1.const_mul 6)
    have h4321 : Integrable (fun ω => Real.exp (4 * X ω s) - 4 * Real.exp (3 * X ω s) +
        6 * Real.exp (2 * X ω s) - 4 * Real.exp (1 * X ω s)) P :=
      integrable_fun_sub h432 (h1.1.const_mul 4)
    have hint : Integrable (fun ω => F₄ ω s) P := by
      rw [hexpand]
      exact integrable_fun_add h4321 (integrable_const 1)
    refine ⟨hint, ?_⟩
    rw [hexpand,
      integral_add h4321 (integrable_const 1),
      integral_sub h432 (h1.1.const_mul 4),
      integral_add h43 (h2.1.const_mul 6),
      integral_sub h4.1 (h3.1.const_mul 4),
      integral_const_mul, integral_const_mul, integral_const_mul,
      h4.2, h3.2, h2.2, h1.2]
    have hconst1 : ∫ _ : Ω, (1 : ℝ) ∂P = 1 := by simp
    rw [hconst1]
    set v := h * D s s
    have hv_nn : 0 ≤ v := mul_nonneg h0 (diag_nonneg hg s)
    have hv_le : v ≤ h * V := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hD s s)) h0
    have h4c : 4 * (4 - 1) * h * D s s / 2 = 6 * v := by simp only [v]; ring
    have h3c : 3 * (3 - 1) * h * D s s / 2 = 3 * v := by simp only [v]; ring
    have h2c : 2 * (2 - 1) * h * D s s / 2 = v := by simp only [v]; ring
    have h1c : 1 * (1 - 1) * h * D s s / 2 = 0 := by ring
    rw [h4c, h3c, h2c, h1c, Real.exp_zero]
    have hmain := exp_fourth_moment_le hv_nn
    have hstep1 : 21 * v ^ 2 * Real.exp (6 * v) ≤ 21 * (h ^ 2 * (V ^ 2 * Real.exp (6 * V))) := by
      have hv2 : v ^ 2 ≤ (h * V) ^ 2 := by
        simpa only [sq] using mul_self_le_mul_self hv_nn hv_le
      have hexp : Real.exp (6 * v) ≤ Real.exp (6 * V) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hmul := mul_le_mul hv2 hexp (Real.exp_pos _).le (sq_nonneg _)
      rw [mul_pow] at hmul
      have h21 := mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 21)
      have hl : 21 * v ^ 2 * Real.exp (6 * v) = 21 * (v ^ 2 * Real.exp (6 * v)) := by ring
      have hr : 21 * (h ^ 2 * V ^ 2 * Real.exp (6 * V)) =
          21 * (h ^ 2 * (V ^ 2 * Real.exp (6 * V))) := by ring
      linarith
    have hV2exp : V ^ 2 * Real.exp (6 * V) ≤ Real.exp (8 * V) := by
      have := mul_le_mul_of_nonneg_right hV2_le_exp (Real.exp_pos (6 * V)).le
      rwa [← Real.exp_add, show 2 * V + 6 * V = 8 * V by ring] at this
    have hstep2 : 21 * (h ^ 2 * (V ^ 2 * Real.exp (6 * V))) ≤ 25 * h ^ 2 * Real.exp (8 * V) := by
      have hmul : h ^ 2 * (V ^ 2 * Real.exp (6 * V)) ≤ h ^ 2 * Real.exp (8 * V) :=
        mul_le_mul_of_nonneg_left hV2exp (sq_nonneg h)
      have hrhs : 25 * h ^ 2 * Real.exp (8 * V) = 25 * (h ^ 2 * Real.exp (8 * V)) := by ring
      have hnn : 0 ≤ h ^ 2 * Real.exp (8 * V) := mul_nonneg (sq_nonneg h) (Real.exp_pos _).le
      linarith
    linarith
  have hF₄_prod : Integrable (Function.uncurry F₄) (P.prod μ) := by
    refine integrable_prod_of_bound μ
      (fun s => ((Real.continuous_exp.measurable.comp
        (measurable_wick hg (Real.sqrt h) s)).sub measurable_const).pow_const 4)
      (fun s => (hF₄_eval s).1)
      (C := 25 * h ^ 2 * Real.exp (8 * V)) fun s => ?_
    have hnn : ∀ ω, |F₄ ω s| = F₄ ω s := fun ω => abs_of_nonneg (by positivity)
    simp_rw [hnn]
    exact (hF₄_eval s).2
  have hF₄_int : Integrable (fun ω => ∫ s, F₄ ω s ∂μ) P :=
    integrable_integral_of_prod μ hF₄_prod
  have hF₄_bound : ∫ ω, (∫ s, F₄ ω s ∂μ) ∂P ≤ 25 * h ^ 2 * Real.exp (8 * V) := by
    rw [integral_integral_swap hF₄_prod]
    have hint_s : Integrable (fun s => ∫ ω, F₄ ω s ∂P) μ :=
      (integrable_const (25 * h ^ 2 * Real.exp (8 * V))).mono'
        (measurable_of_countable _).aestronglyMeasurable
        (Filter.Eventually.of_forall fun s => by
          rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => by positivity)]
          exact (hF₄_eval s).2)
    calc ∫ s, ∫ ω, F₄ ω s ∂P ∂μ
        ≤ ∫ _ : S, 25 * h ^ 2 * Real.exp (8 * V) ∂μ :=
          integral_mono hint_s (integrable_const _) fun s => (hF₄_eval s).2
      _ = 25 * h ^ 2 * Real.exp (8 * V) := by simp
  have hT4_ae : ∀ᵐ ω ∂P, T ω ^ 4 ≤ ∫ s, F₄ ω s ∂μ := by
    have hp1 := exp_wick_prod_integrable μ hg hD h0 h1 1
    have hp2 := exp_wick_prod_integrable μ hg hD h0 h1 2
    filter_upwards [ae_integrable_of_prod μ hp1, ae_integrable_of_prod μ hp2,
      ae_integrable_of_prod μ hF₄_prod] with ω h1ω h2ω h4ω
    have h1ω' : Integrable (fun s => Real.exp (X ω s)) μ := by
      simpa only [one_mul] using h1ω
    have hg1 : Integrable (fun s => Real.exp (X ω s) - 1) μ :=
      integrable_fun_sub h1ω' (integrable_const 1)
    have hg2 : Integrable (fun s => (Real.exp (X ω s) - 1) ^ 2) μ := by
      have heq : (fun s => (Real.exp (X ω s) - 1) ^ 2) =
          fun s => Real.exp (2 * X ω s) - 2 * Real.exp (X ω s) + 1 := by
        ext s
        have he2 : Real.exp (X ω s) ^ 2 = Real.exp (2 * X ω s) := by
          rw [← Real.exp_nat_mul]; congr 1
        rw [← he2]; ring
      rw [heq]
      exact integrable_fun_add (integrable_fun_sub h2ω (h1ω'.const_mul 2)) (integrable_const 1)
    have hT_eq : T ω = ∫ s, (Real.exp (X ω s) - 1) ∂μ := by
      change Z ω - 1 = ∫ s, (Real.exp (X ω s) - 1) ∂μ
      rw [integral_sub h1ω' (integrable_const 1)]
      simp [Z]
    rw [hT_eq]
    exact pow_four_integral_le μ hg1 hg2 h4ω
  have hT4_asm : AEStronglyMeasurable (fun ω => T ω ^ 4) P :=
    (hT_aem.pow_const 4).aestronglyMeasurable
  have hT4_int : Integrable (fun ω => T ω ^ 4) P :=
    hF₄_int.mono' hT4_asm (hT4_ae.mono fun ω hω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hω)
  have hT4_bound : ∫ ω, T ω ^ 4 ∂P ≤ 25 * h ^ 2 * Real.exp (8 * V) :=
    (integral_mono_ae hT4_int hF₄_int hT4_ae).trans hF₄_bound
  -- Square-root moment bounds
  have hsqrt_T2 : Real.sqrt (∫ ω, T ω ^ 2 ∂P) ≤ Real.sqrt h * Real.exp V := by
    have hsq : (Real.sqrt h * Real.exp V) ^ 2 = h * Real.exp (2 * V) := by
      rw [mul_pow, Real.sq_sqrt h0, sq, ← Real.exp_add, show V + V = 2 * V by ring]
    exact (Real.sqrt_le_sqrt (hT2_bound.trans_eq hsq.symm)).trans_eq
      (Real.sqrt_sq (mul_nonneg hsqrt_h_nn (Real.exp_pos _).le))
  have hsqrt_T4 : Real.sqrt (∫ ω, T ω ^ 4 ∂P) ≤ 5 * h * Real.exp (4 * V) := by
    have hsq : (5 * h * Real.exp (4 * V)) ^ 2 = 25 * h ^ 2 * Real.exp (8 * V) := by
      have he : Real.exp (4 * V) ^ 2 = Real.exp (8 * V) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      calc (5 * h * Real.exp (4 * V)) ^ 2 = 25 * h ^ 2 * Real.exp (4 * V) ^ 2 := by ring
        _ = 25 * h ^ 2 * Real.exp (8 * V) := by rw [he]
    exact (Real.sqrt_le_sqrt (hT4_bound.trans_eq hsq.symm)).trans_eq
      (Real.sqrt_sq (by positivity))
  have hsqrt_Zinv4 : Real.sqrt (∫ ω, (Z ω)⁻¹ ^ 4 ∂P) ≤ Real.exp (5 * V) := by
    have hsq : Real.exp (5 * V) ^ 2 = Real.exp (10 * V) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    exact (Real.sqrt_le_sqrt (hZinv4_bound.trans_eq hsq.symm)).trans_eq
      (Real.sqrt_sq (Real.exp_pos _).le)
  -- Bound E |T|^3
  have hAbsT_asm : AEStronglyMeasurable (fun ω => |T ω|) P := hT_aem.abs.aestronglyMeasurable
  have hT2_asm : AEStronglyMeasurable (fun ω => T ω ^ 2) P :=
    (hT_aem.pow_const 2).aestronglyMeasurable
  have hT3_eq : (fun ω => |T ω| ^ 3) = fun ω => |T ω| * T ω ^ 2 := by
    ext ω; rw [← sq_abs (T ω)]; ring
  have hT3_int : Integrable (fun ω => |T ω| ^ 3) P := by
    rw [hT3_eq]
    exact integrable_mul_of_sq P hAbsT_asm hT2_asm
      (by simpa only [sq_abs] using hT2_int)
      (hT4_int.congr (Filter.Eventually.of_forall fun ω => by ring))
  have hT3_bound : ∫ ω, |T ω| ^ 3 ∂P ≤ 5 * (Real.exp (10 * V) * (h * Real.sqrt h)) := by
    have hcs := cauchy_schwarz P hAbsT_asm hT2_asm
      (by simpa only [sq_abs] using hT2_int)
      (hT4_int.congr (Filter.Eventually.of_forall fun ω => by ring))
    have h4eq : (fun ω => (T ω ^ 2) ^ 2) = fun ω => T ω ^ 4 := by ext ω; ring
    have h2eq : (fun ω => |T ω| ^ 2) = fun ω => T ω ^ 2 := by ext ω; exact sq_abs _
    rw [← hT3_eq, h2eq, h4eq, abs_of_nonneg (integral_nonneg fun _ => by positivity)] at hcs
    have hmul := mul_le_mul hsqrt_T2 hsqrt_T4 (Real.sqrt_nonneg _)
      (mul_nonneg hsqrt_h_nn (Real.exp_pos _).le)
    have hprod : (Real.sqrt h * Real.exp V) * (5 * h * Real.exp (4 * V)) =
        5 * (Real.exp (5 * V) * (h * Real.sqrt h)) := by
      have he : Real.exp V * Real.exp (4 * V) = Real.exp (5 * V) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (Real.sqrt h * Real.exp V) * (5 * h * Real.exp (4 * V))
          = 5 * ((Real.exp V * Real.exp (4 * V)) * (h * Real.sqrt h)) := by ring
        _ = 5 * (Real.exp (5 * V) * (h * Real.sqrt h)) := by rw [he]
    have hexp_le : Real.exp (5 * V) ≤ Real.exp (10 * V) := Real.exp_le_exp.mpr (by linarith)
    calc ∫ ω, |T ω| ^ 3 ∂P
        ≤ 5 * (Real.exp (5 * V) * (h * Real.sqrt h)) := hcs.trans (hmul.trans_eq hprod)
      _ ≤ 5 * (Real.exp (10 * V) * (h * Real.sqrt h)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hexp_le (mul_nonneg h0 hsqrt_h_nn)) (by norm_num)
  -- Bound E (T^2 * Z⁻¹^2) and E (|T|^3 * Z⁻¹)
  have hZinv2_asm : AEStronglyMeasurable (fun ω => (Z ω)⁻¹ ^ 2) P :=
    (hZ_aem.inv.pow_const 2).aestronglyMeasurable
  have hTZ2_int : Integrable (fun ω => T ω ^ 2 * (Z ω)⁻¹ ^ 2) P :=
    integrable_mul_of_sq P hT2_asm hZinv2_asm
      (hT4_int.congr (Filter.Eventually.of_forall fun ω => by ring))
      (hZinv4_int.congr (Filter.Eventually.of_forall fun ω => by ring))
  have hTZ2_bound : ∫ ω, T ω ^ 2 * (Z ω)⁻¹ ^ 2 ∂P ≤ 9 * h * Real.exp (10 * V) := by
    have hcs := cauchy_schwarz P hT2_asm hZinv2_asm
      (hT4_int.congr (Filter.Eventually.of_forall fun ω => by ring))
      (hZinv4_int.congr (Filter.Eventually.of_forall fun ω => by ring))
    have h4eq1 : (fun ω => (T ω ^ 2) ^ 2) = fun ω => T ω ^ 4 := by ext ω; ring
    have h4eq2 : (fun ω => ((Z ω)⁻¹ ^ 2) ^ 2) = fun ω => (Z ω)⁻¹ ^ 4 := by ext ω; ring
    rw [h4eq1, h4eq2, abs_of_nonneg (integral_nonneg fun _ => by positivity)] at hcs
    have hmul := mul_le_mul hsqrt_T4 hsqrt_Zinv4 (Real.sqrt_nonneg _) (by positivity)
    have hprod : (5 * h * Real.exp (4 * V)) * Real.exp (5 * V) = 5 * (h * Real.exp (9 * V)) := by
      have he : Real.exp (4 * V) * Real.exp (5 * V) = Real.exp (9 * V) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (5 * h * Real.exp (4 * V)) * Real.exp (5 * V)
          = 5 * (h * (Real.exp (4 * V) * Real.exp (5 * V))) := by ring
        _ = 5 * (h * Real.exp (9 * V)) := by rw [he]
    have hexp_le : Real.exp (9 * V) ≤ Real.exp (10 * V) := Real.exp_le_exp.mpr (by linarith)
    have hstep1 : 5 * (h * Real.exp (9 * V)) ≤ 5 * (h * Real.exp (10 * V)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le h0) (by norm_num)
    have hnn : 0 ≤ h * Real.exp (10 * V) := mul_nonneg h0 (Real.exp_pos _).le
    have h9 : 9 * h * Real.exp (10 * V) = 9 * (h * Real.exp (10 * V)) := by ring
    calc ∫ ω, T ω ^ 2 * (Z ω)⁻¹ ^ 2 ∂P
        ≤ 5 * (h * Real.exp (9 * V)) := hcs.trans (hmul.trans_eq hprod)
      _ ≤ 9 * h * Real.exp (10 * V) := by linarith
  have hsqrt_TZ2 : Real.sqrt (∫ ω, T ω ^ 2 * (Z ω)⁻¹ ^ 2 ∂P) ≤
      3 * Real.sqrt h * Real.exp (5 * V) := by
    have hsq : (3 * Real.sqrt h * Real.exp (5 * V)) ^ 2 = 9 * h * Real.exp (10 * V) := by
      have he : Real.exp (5 * V) ^ 2 = Real.exp (10 * V) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      calc (3 * Real.sqrt h * Real.exp (5 * V)) ^ 2
          = 9 * Real.sqrt h ^ 2 * Real.exp (5 * V) ^ 2 := by ring
        _ = 9 * h * Real.exp (10 * V) := by rw [Real.sq_sqrt h0, he]
    exact (Real.sqrt_le_sqrt (hTZ2_bound.trans_eq hsq.symm)).trans_eq
      (Real.sqrt_sq (by positivity))
  have hTZ1_asm : AEStronglyMeasurable (fun ω => |T ω| * (Z ω)⁻¹) P :=
    (hT_aem.abs.mul hZ_aem.inv).aestronglyMeasurable
  have hT3Z_eq : (fun ω => |T ω| ^ 3 * (Z ω)⁻¹) = fun ω => T ω ^ 2 * (|T ω| * (Z ω)⁻¹) := by
    ext ω; rw [← sq_abs (T ω)]; ring
  have hTZ1_sq : (fun ω => (|T ω| * (Z ω)⁻¹) ^ 2) = fun ω => T ω ^ 2 * (Z ω)⁻¹ ^ 2 := by
    ext ω; rw [mul_pow, sq_abs]
  have hT3Z_int : Integrable (fun ω => |T ω| ^ 3 * (Z ω)⁻¹) P := by
    rw [hT3Z_eq]
    exact integrable_mul_of_sq P hT2_asm hTZ1_asm
      (hT4_int.congr (Filter.Eventually.of_forall fun ω => by ring))
      (by rwa [hTZ1_sq])
  have hT3Z_bound :
      ∫ ω, |T ω| ^ 3 * (Z ω)⁻¹ ∂P ≤ 15 * (Real.exp (10 * V) * (h * Real.sqrt h)) := by
    have hcs := cauchy_schwarz P hT2_asm hTZ1_asm
      (hT4_int.congr (Filter.Eventually.of_forall fun ω => by ring))
      (by rwa [hTZ1_sq])
    have h4eq : (fun ω => (T ω ^ 2) ^ 2) = fun ω => T ω ^ 4 := by ext ω; ring
    rw [← hT3Z_eq, h4eq, hTZ1_sq] at hcs
    have hZ_nn : ∀ ω, 0 ≤ |T ω| ^ 3 * (Z ω)⁻¹ := fun ω =>
      mul_nonneg (by positivity) (inv_nonneg.mpr (integral_nonneg fun _ => (Real.exp_pos _).le))
    rw [abs_of_nonneg (integral_nonneg hZ_nn)] at hcs
    have hmul := mul_le_mul hsqrt_T4 hsqrt_TZ2 (Real.sqrt_nonneg _) (by positivity)
    have hprod : (5 * h * Real.exp (4 * V)) * (3 * Real.sqrt h * Real.exp (5 * V)) =
        15 * (Real.exp (9 * V) * (h * Real.sqrt h)) := by
      have he : Real.exp (4 * V) * Real.exp (5 * V) = Real.exp (9 * V) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (5 * h * Real.exp (4 * V)) * (3 * Real.sqrt h * Real.exp (5 * V))
          = 15 * ((Real.exp (4 * V) * Real.exp (5 * V)) * (h * Real.sqrt h)) := by ring
        _ = 15 * (Real.exp (9 * V) * (h * Real.sqrt h)) := by rw [he]
    have hexp_le : Real.exp (9 * V) ≤ Real.exp (10 * V) := Real.exp_le_exp.mpr (by linarith)
    calc ∫ ω, |T ω| ^ 3 * (Z ω)⁻¹ ∂P
        ≤ 15 * (Real.exp (9 * V) * (h * Real.sqrt h)) := hcs.trans (hmul.trans_eq hprod)
      _ ≤ 15 * (Real.exp (10 * V) * (h * Real.sqrt h)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hexp_le (mul_nonneg h0 hsqrt_h_nn)) (by norm_num)
  -- Apply log_taylor pointwise a.e. and integrate
  have hlog_int : Integrable (fun ω => logMean μ (X ω)) P := (mix_log μ hg hD (Real.sqrt h)).1
  have hlog_sub_T : Integrable (fun ω => logMean μ (X ω) - T ω) P :=
    integrable_fun_sub hlog_int hT_int
  have hT2_div : Integrable (fun ω => T ω ^ 2 / 2) P := hT2_int.div_const 2
  have hdiff_int : Integrable (fun ω => logMean μ (X ω) - T ω + T ω ^ 2 / 2) P :=
    integrable_fun_add hlog_sub_T hT2_div
  have hdiff_ae : ∀ᵐ ω ∂P,
      |logMean μ (X ω) - T ω + T ω ^ 2 / 2| ≤ |T ω| ^ 3 + |T ω| ^ 3 * (Z ω)⁻¹ := by
    filter_upwards [mix_integrable μ hg hD (Real.sqrt h) 0] with ω hω
    have hZpos : 0 < Z ω := hω.2.2
    have ht : -1 < T ω := by simp only [T]; linarith
    have h1T : 1 + T ω = Z ω := by simp only [T]; ring
    have hlt := log_taylor ht
    rw [h1T, mul_add, mul_one] at hlt
    exact hlt
  have hlog_step :
      |∫ ω, logMean μ (X ω) ∂P + (∫ ω, T ω ^ 2 ∂P) / 2| ≤
        20 * (Real.exp (10 * V) * (h * Real.sqrt h)) := by
    have hdiv_int : ∫ ω, T ω ^ 2 / 2 ∂P = (∫ ω, T ω ^ 2 ∂P) / 2 := by
      have heq : (fun ω => T ω ^ 2 / 2) = fun ω => (2 : ℝ)⁻¹ * T ω ^ 2 := by
        ext ω; ring
      rw [heq, integral_const_mul]
      ring
    have heq : ∫ ω, logMean μ (X ω) ∂P + (∫ ω, T ω ^ 2 ∂P) / 2 =
        ∫ ω, (logMean μ (X ω) - T ω + T ω ^ 2 / 2) ∂P := by
      rw [integral_add hlog_sub_T hT2_div,
        integral_sub hlog_int hT_int, hdiv_int, hT_mean, sub_zero]
    rw [heq]
    calc |∫ ω, (logMean μ (X ω) - T ω + T ω ^ 2 / 2) ∂P|
        ≤ ∫ ω, |logMean μ (X ω) - T ω + T ω ^ 2 / 2| ∂P := abs_integral_le
      _ ≤ ∫ ω, (|T ω| ^ 3 + |T ω| ^ 3 * (Z ω)⁻¹) ∂P :=
          integral_mono_ae (integrable_fun_abs hdiff_int)
            (integrable_fun_add hT3_int hT3Z_int) hdiff_ae
      _ = (∫ ω, |T ω| ^ 3 ∂P) + ∫ ω, |T ω| ^ 3 * (Z ω)⁻¹ ∂P := integral_add hT3_int hT3Z_int
      _ ≤ 20 * (Real.exp (10 * V) * (h * Real.sqrt h)) := by linarith
  have hT2_half :
      |(∫ ω, T ω ^ 2 ∂P) / 2 - h / 2 * samples μ 2 fun s => D (s 0) (s 1)| ≤
        Real.exp (10 * V) * (h * Real.sqrt h) := by
    have heq : (∫ ω, T ω ^ 2 ∂P) / 2 - h / 2 * samples μ 2 (fun s => D (s 0) (s 1)) =
        (∫ ω, T ω ^ 2 ∂P - h * samples μ 2 fun s => D (s 0) (s 1)) / 2 := by ring
    rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hexp_le : Real.exp (3 * V) ≤ Real.exp (10 * V) := Real.exp_le_exp.mpr (by linarith)
    have hprod : h ^ 2 * Real.exp (3 * V) ≤ Real.exp (10 * V) * (h * Real.sqrt h) := by
      have := mul_le_mul hh2_le hexp_le (Real.exp_pos _).le (mul_nonneg h0 hsqrt_h_nn)
      linarith [mul_comm (h * Real.sqrt h) (Real.exp (10 * V))]
    have hnn : 0 ≤ Real.exp (10 * V) * (h * Real.sqrt h) := by positivity
    linarith
  have htri :
      |∫ ω, logMean μ (X ω) ∂P + h / 2 * samples μ 2 fun s => D (s 0) (s 1)| ≤
        |∫ ω, logMean μ (X ω) ∂P + (∫ ω, T ω ^ 2 ∂P) / 2| +
          |(∫ ω, T ω ^ 2 ∂P) / 2 - h / 2 * samples μ 2 fun s => D (s 0) (s 1)| := by
    have heq : ∫ ω, logMean μ (X ω) ∂P + h / 2 * samples μ 2 (fun s => D (s 0) (s 1)) =
        (∫ ω, logMean μ (X ω) ∂P + (∫ ω, T ω ^ 2 ∂P) / 2) +
          -(((∫ ω, T ω ^ 2 ∂P) / 2) - h / 2 * samples μ 2 fun s => D (s 0) (s 1)) := by ring
    rw [heq]
    exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
  have hpos_rhs : 0 ≤ Real.exp (10 * V) * (h * Real.sqrt h) := by positivity
  have h100 : 100 * Real.exp (10 * V) * (h * Real.sqrt h) =
      100 * (Real.exp (10 * V) * (h * Real.sqrt h)) := by ring
  linarith

theorem mix_two (hg : GaussField P g D) (hD : ∀ s t, |D s t| ≤ V) {h : ℝ} (h0 : 0 ≤ h)
    (h1 : h ≤ 1) {f : (Fin 2 → S) → ℝ} (hf : ∀ s, |f s| ≤ 1) :
    |∫ ω, samples (boost μ (wick D (Real.sqrt h) (g ω)) : Measure S) 2 f ∂P - samples μ 2 f| ≤
      100 * Real.exp (10 * V) * Real.sqrt h := by
  have hV : 0 ≤ V := V_nonneg hD
  have hV_le_exp : V ≤ Real.exp V := by linarith [Real.add_one_le_exp V]
  have hsqrt_h_nn : 0 ≤ Real.sqrt h := Real.sqrt_nonneg h
  let X : Ω → S → ℝ := fun ω s => wick D (Real.sqrt h) (g ω) s
  let Z : Ω → ℝ := fun ω => ∫ s, Real.exp (X ω s) ∂μ
  let F₂ : Ω → S × S → ℝ := fun ω p => Real.exp (X ω p.1 + X ω p.2)
  let G₂ : Ω → S × S → ℝ := fun ω p => (Real.exp (X ω p.1 + X ω p.2) - 1) ^ 2
  let H₂ : Ω → S × S → ℝ := fun ω p => f ![p.1, p.2] * Real.exp (X ω p.1 + X ω p.2)
  let W : Ω → ℝ := fun ω => ∫ p, |F₂ ω p - 1| ∂(μ.prod μ)
  have hZ_all := inv_fourth_moment_Z μ hg hD h0 h1
  have hZ_int : Integrable Z P := hZ_all.1
  have hZinv4_int : Integrable (fun ω => (Z ω)⁻¹ ^ 4) P := hZ_all.2.2.1
  have hZinv4_bound : ∫ ω, (Z ω)⁻¹ ^ 4 ∂P ≤ Real.exp (10 * V) := hZ_all.2.2.2
  have hZ_aem : AEMeasurable Z P := hZ_int.aemeasurable
  -- Integrability of F₂, H₂, |F₂ - 1|, and G₂ on P × (μ × μ)
  have hF₂_eval : ∀ p : S × S,
      Integrable (fun ω => F₂ ω p) P ∧ ∫ ω, F₂ ω p ∂P = Real.exp (h * D p.1 p.2) := fun p => by
    have hp := exp_wick_pair hg h0 1 1 p.1 p.2
    have hfun : (fun ω => Real.exp (1 * X ω p.1 + 1 * X ω p.2)) = fun ω => F₂ ω p := by
      ext ω; simp only [F₂, one_mul]
    rw [hfun] at hp
    refine ⟨hp.1, hp.2.trans ?_⟩
    congr 1; ring
  have hF₂_meas : ∀ p : S × S, Measurable fun ω => F₂ ω p := fun p =>
    Real.continuous_exp.measurable.comp
      ((measurable_wick hg (Real.sqrt h) p.1).add (measurable_wick hg (Real.sqrt h) p.2))
  have hF₂_prod : Integrable (Function.uncurry F₂) (P.prod (μ.prod μ)) := by
    refine integrable_prod_of_bound (μ.prod μ) hF₂_meas (fun p => (hF₂_eval p).1)
      (C := Real.exp V) fun p => ?_
    have hpos : ∀ ω, |F₂ ω p| = F₂ ω p := fun ω => abs_of_pos (Real.exp_pos _)
    simp_rw [hpos]
    rw [(hF₂_eval p).2]
    apply Real.exp_le_exp.mpr
    have hDp : D p.1 p.2 ≤ V := (le_abs_self _).trans (hD p.1 p.2)
    nlinarith
  have hH₂_prod : Integrable (Function.uncurry H₂) (P.prod (μ.prod μ)) := by
    refine integrable_prod_of_bound (μ.prod μ)
      (fun p => (hF₂_meas p).const_mul (f ![p.1, p.2]))
      (fun p => (hF₂_eval p).1.const_mul _)
      (C := Real.exp V) fun p => ?_
    have hle : ∀ ω, |H₂ ω p| ≤ F₂ ω p := fun ω => by
      simp only [H₂]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1' := hf ![p.1, p.2]
      nlinarith [Real.exp_pos (X ω p.1 + X ω p.2)]
    calc ∫ ω, |H₂ ω p| ∂P
        ≤ ∫ ω, F₂ ω p ∂P :=
          integral_mono (integrable_fun_abs ((hF₂_eval p).1.const_mul _)) (hF₂_eval p).1 hle
      _ = Real.exp (h * D p.1 p.2) := (hF₂_eval p).2
      _ ≤ Real.exp V := by
          apply Real.exp_le_exp.mpr
          have hDp : D p.1 p.2 ≤ V := (le_abs_self _).trans (hD p.1 p.2)
          nlinarith
  have hW_prod : Integrable (Function.uncurry fun ω p => |F₂ ω p - 1|) (P.prod (μ.prod μ)) := by
    refine integrable_prod_of_bound (μ.prod μ)
      (fun p => ((hF₂_meas p).sub measurable_const).abs)
      (fun p => integrable_fun_abs (integrable_fun_sub (hF₂_eval p).1 (integrable_const 1)))
      (C := Real.exp V + 1) fun p => ?_
    have hle : ∀ ω, |(|F₂ ω p - 1|)| ≤ F₂ ω p + 1 := fun ω => by
      rw [abs_abs]
      have hpos : 0 < F₂ ω p := Real.exp_pos _
      have h1' := abs_add_le (F₂ ω p) (-1 : ℝ)
      rw [abs_of_pos hpos, abs_neg, abs_one, ← sub_eq_add_neg] at h1'
      exact h1'
    calc ∫ ω, |(|F₂ ω p - 1|)| ∂P
        ≤ ∫ ω, (F₂ ω p + 1) ∂P :=
          integral_mono
            (integrable_fun_abs (integrable_fun_abs (integrable_fun_sub (hF₂_eval p).1 (integrable_const 1))))
            (integrable_fun_add (hF₂_eval p).1 (integrable_const 1)) hle
      _ = Real.exp (h * D p.1 p.2) + 1 := by
          rw [integral_add (hF₂_eval p).1 (integrable_const 1), (hF₂_eval p).2]; simp
      _ ≤ Real.exp V + 1 := by
          have : Real.exp (h * D p.1 p.2) ≤ Real.exp V := by
            apply Real.exp_le_exp.mpr
            have hDp : D p.1 p.2 ≤ V := (le_abs_self _).trans (hD p.1 p.2)
            nlinarith
          linarith
  have hW_int : Integrable W P := integrable_integral_of_prod (μ.prod μ) hW_prod
  have hG₂_eval : ∀ p : S × S,
      Integrable (fun ω => G₂ ω p) P ∧ ∫ ω, G₂ ω p ∂P ≤ 9 * h * Real.exp (8 * V) := fun p => by
    have hp2 := exp_wick_pair hg h0 2 2 p.1 p.2
    have hp1 := hF₂_eval p
    have hexp : (fun ω => G₂ ω p) =
        fun ω => Real.exp (2 * X ω p.1 + 2 * X ω p.2) - 2 * F₂ ω p + 1 := by
      ext ω
      simp only [G₂, F₂]
      have he2 : Real.exp (X ω p.1 + X ω p.2) ^ 2 = Real.exp (2 * X ω p.1 + 2 * X ω p.2) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [← he2]; ring
    have hsub : Integrable (fun ω => Real.exp (2 * X ω p.1 + 2 * X ω p.2) - 2 * F₂ ω p) P :=
      integrable_fun_sub hp2.1 (hp1.1.const_mul 2)
    have hint : Integrable (fun ω => G₂ ω p) P := by
      rw [hexp]
      exact integrable_fun_add hsub (integrable_const 1)
    refine ⟨hint, ?_⟩
    rw [hexp, integral_add hsub (integrable_const 1),
      integral_sub hp2.1 (hp1.1.const_mul 2), integral_const_mul, hp2.2, hp1.2]
    have hconst1 : ∫ _ : Ω, (1 : ℝ) ∂P = 1 := by simp
    rw [hconst1]
    have hD11 : D p.1 p.1 ≤ V := (le_abs_self _).trans (hD p.1 p.1)
    have hD22 : D p.2 p.2 ≤ V := (le_abs_self _).trans (hD p.2 p.2)
    have hD12_hi : D p.1 p.2 ≤ V := (le_abs_self _).trans (hD p.1 p.2)
    have hD12_lo : -V ≤ D p.1 p.2 := (abs_le.mp (hD p.1 p.2)).1
    have hterm1 :
        Real.exp ((2 * (2 - 1) * h * D p.1 p.1 + 2 * 2 * 2 * h * D p.1 p.2 +
          2 * (2 - 1) * h * D p.2 p.2) / 2) ≤ Real.exp (6 * h * V) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have hterm2 : Real.exp (-(h * V)) ≤ Real.exp (h * D p.1 p.2) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have h6 : Real.exp (6 * h * V) - 1 ≤ 6 * (h * (V * Real.exp (6 * V))) := by
      have habs := abs_exp_sub_one_le (6 * h * V)
      have hnn : 0 ≤ 6 * h * V := by positivity
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hnn)), abs_of_nonneg hnn] at habs
      have hexp_le : Real.exp (6 * h * V) ≤ Real.exp (6 * V) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hmul := habs.trans (mul_le_mul_of_nonneg_left hexp_le hnn)
      have hr : 6 * h * V * Real.exp (6 * V) = 6 * (h * (V * Real.exp (6 * V))) := by ring
      linarith
    have hneg : 1 - Real.exp (-(h * V)) ≤ h * V := by
      linarith [Real.add_one_le_exp (-(h * V))]
    have h1_le : 1 ≤ Real.exp (6 * V) := Real.one_le_exp (by linarith)
    have h2hv : 2 * (h * V) ≤ 2 * (h * (V * Real.exp (6 * V))) := by
      have h1' := mul_le_mul_of_nonneg_left h1_le (mul_nonneg h0 hV)
      have hr : h * V * Real.exp (6 * V) = h * (V * Real.exp (6 * V)) := by ring
      linarith
    have hVexp : V * Real.exp (6 * V) ≤ Real.exp (8 * V) := by
      have h1' := mul_le_mul_of_nonneg_right hV_le_exp (Real.exp_pos (6 * V)).le
      rw [← Real.exp_add, show V + 6 * V = 7 * V by ring] at h1'
      exact h1'.trans (Real.exp_le_exp.mpr (by linarith))
    have h8 : 8 * (h * (V * Real.exp (6 * V))) ≤ 9 * h * Real.exp (8 * V) := by
      have hmul : h * (V * Real.exp (6 * V)) ≤ h * Real.exp (8 * V) :=
        mul_le_mul_of_nonneg_left hVexp h0
      have hr : 9 * h * Real.exp (8 * V) = 9 * (h * Real.exp (8 * V)) := by ring
      have hnn : 0 ≤ h * Real.exp (8 * V) := mul_nonneg h0 (Real.exp_pos _).le
      linarith
    linarith
  have hG₂_prod : Integrable (Function.uncurry G₂) (P.prod (μ.prod μ)) := by
    refine integrable_prod_of_bound (μ.prod μ)
      (fun p => ((hF₂_meas p).sub measurable_const).pow_const 2)
      (fun p => (hG₂_eval p).1)
      (C := 9 * h * Real.exp (8 * V)) fun p => ?_
    have hnn : ∀ ω, |G₂ ω p| = G₂ ω p := fun ω => abs_of_nonneg (sq_nonneg _)
    simp_rw [hnn]
    exact (hG₂_eval p).2
  have hG₂_int : Integrable (fun ω => ∫ p, G₂ ω p ∂(μ.prod μ)) P :=
    integrable_integral_of_prod (μ.prod μ) hG₂_prod
  have hG₂_bound : ∫ ω, (∫ p, G₂ ω p ∂(μ.prod μ)) ∂P ≤ 9 * h * Real.exp (8 * V) := by
    rw [integral_integral_swap hG₂_prod]
    have hint_p : Integrable (fun p => ∫ ω, G₂ ω p ∂P) (μ.prod μ) :=
      (integrable_const (9 * h * Real.exp (8 * V))).mono'
        (measurable_of_countable _).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
          exact (hG₂_eval p).2)
    calc ∫ p, ∫ ω, G₂ ω p ∂P ∂(μ.prod μ)
        ≤ ∫ _ : S × S, 9 * h * Real.exp (8 * V) ∂(μ.prod μ) :=
          integral_mono hint_p (integrable_const _) fun p => (hG₂_eval p).2
      _ = 9 * h * Real.exp (8 * V) := by simp
  have hW2_ae : ∀ᵐ ω ∂P, W ω ^ 2 ≤ ∫ p, G₂ ω p ∂(μ.prod μ) := by
    filter_upwards [ae_integrable_of_prod (μ.prod μ) hW_prod,
      ae_integrable_of_prod (μ.prod μ) hG₂_prod] with ω hWω hGω
    have hW2ω : Integrable (fun p => |F₂ ω p - 1| ^ 2) (μ.prod μ) :=
      hGω.congr (Filter.Eventually.of_forall fun p => (sq_abs (F₂ ω p - 1)).symm)
    have hsq := sq_integral_le (μ.prod μ) hWω hW2ω
    have heq : (fun p => |F₂ ω p - 1| ^ 2) = fun p => G₂ ω p := by
      ext p; exact sq_abs _
    rw [heq] at hsq
    exact hsq
  have hW2_int : Integrable (fun ω => W ω ^ 2) P :=
    hG₂_int.mono' (hW_int.aemeasurable.pow_const 2).aestronglyMeasurable
      (hW2_ae.mono fun ω hω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hω)
  have hW2_bound : ∫ ω, W ω ^ 2 ∂P ≤ 9 * h * Real.exp (8 * V) :=
    (integral_mono_ae hW2_int hG₂_int hW2_ae).trans hG₂_bound
  -- Pointwise identity and difference bound for boost μ (X ω)
  have hH₂_int : Integrable (fun ω => ∫ p, H₂ ω p ∂(μ.prod μ)) P :=
    integrable_integral_of_prod (μ.prod μ) hH₂_prod
  have hf_int : Integrable (fun p : S × S => f ![p.1, p.2]) (μ.prod μ) :=
    (integrable_const (1 : ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hf ![p.1, p.2])
  have hboost_eq_ae : ∀ᵐ ω ∂P,
      samples (boost μ (X ω) : Measure S) 2 f = (∫ p, H₂ ω p ∂(μ.prod μ)) / Z ω ^ 2 := by
    filter_upwards [mix_integrable μ hg hD (Real.sqrt h) 0] with ω hω
    exact samples_two_tilted μ hω.1 hf
  have hboost_int : Integrable (fun ω => samples (boost μ (X ω) : Measure S) 2 f) P := by
    have hasm : AEStronglyMeasurable (fun ω => samples (boost μ (X ω) : Measure S) 2 f) P :=
      (hH₂_int.aemeasurable.mul (hZ_aem.pow_const 2).inv).aestronglyMeasurable.congr
        (hboost_eq_ae.mono fun ω hω => by
          simp only [Pi.mul_apply, Pi.inv_apply]
          rw [hω, div_eq_mul_inv])
    refine (integrable_const (1 : ℝ)).mono' hasm (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    unfold samples
    let ν : Measure (Fin 2 → S) := Measure.pi fun _ : Fin 2 => (boost μ (X ω) : Measure S)
    haveI : IsProbabilityMeasure ν := by dsimp only [ν]; infer_instance
    have hfab : Integrable (fun s => |f s|) ν :=
      (integrable_const (1 : ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
        (Filter.Eventually.of_forall fun s => by simpa [Real.norm_eq_abs] using hf s)
    calc |∫ s, f s ∂ν|
        ≤ ∫ s, |f s| ∂ν := abs_integral_le
      _ ≤ ∫ _ : Fin 2 → S, (1 : ℝ) ∂ν := integral_mono hfab (integrable_const 1) hf
      _ = 1 := by simp [ν]
  have hdiff_ae : ∀ᵐ ω ∂P,
      |samples (boost μ (X ω) : Measure S) 2 f - samples μ 2 f| ≤
        2 * ((Z ω)⁻¹ ^ 2 * W ω) := by
    filter_upwards [mix_integrable μ hg hD (Real.sqrt h) 0, hboost_eq_ae,
      ae_integrable_of_prod (μ.prod μ) hF₂_prod, ae_integrable_of_prod (μ.prod μ) hH₂_prod,
      ae_integrable_of_prod (μ.prod μ) hW_prod] with ω hω hbeq hF₂ω hH₂ω hWω
    have hZpos : 0 < Z ω := hω.2.2
    have hZ2_eq : Z ω ^ 2 = ∫ p, F₂ ω p ∂(μ.prod μ) := by
      change (∫ s, Real.exp (X ω s) ∂μ) ^ 2 = ∫ p, Real.exp (X ω p.1 + X ω p.2) ∂(μ.prod μ)
      rw [sq, ← integral_prod_mul]
      congr 1; ext p; exact (Real.exp_add _ _).symm
    rw [hbeq, samples_two_eq_prod μ f]
    have hZ2_pos : 0 < Z ω ^ 2 := sq_pos_of_pos hZpos
    have hdiv :
        (∫ p, H₂ ω p ∂(μ.prod μ)) / Z ω ^ 2 - ∫ p, f ![p.1, p.2] ∂(μ.prod μ) =
          (∫ p, f ![p.1, p.2] * (F₂ ω p - Z ω ^ 2) ∂(μ.prod μ)) / Z ω ^ 2 := by
      have hnum :
          (∫ p, H₂ ω p ∂(μ.prod μ)) - Z ω ^ 2 * ∫ p, f ![p.1, p.2] ∂(μ.prod μ) =
            ∫ p, f ![p.1, p.2] * (F₂ ω p - Z ω ^ 2) ∂(μ.prod μ) := by
        rw [← integral_const_mul, ← integral_sub hH₂ω (hf_int.const_mul _)]
        congr 1; ext p; simp only [H₂, F₂]; ring
      rw [← hnum, sub_div, mul_comm (Z ω ^ 2), mul_div_assoc, div_self hZ2_pos.ne', mul_one]
    rw [hdiv, abs_div, abs_of_pos hZ2_pos]
    have h1mZ2 : |1 - Z ω ^ 2| ≤ W ω := by
      have heq : 1 - Z ω ^ 2 = ∫ p, (1 - F₂ ω p) ∂(μ.prod μ) := by
        rw [integral_sub (integrable_const 1) hF₂ω, hZ2_eq]; simp
      rw [heq]
      calc |∫ p, (1 - F₂ ω p) ∂(μ.prod μ)|
          ≤ ∫ p, |1 - F₂ ω p| ∂(μ.prod μ) := abs_integral_le
        _ = W ω := by congr 1; ext p; exact abs_sub_comm 1 (F₂ ω p)
    have hnum_int : Integrable (fun p => f ![p.1, p.2] * (F₂ ω p - Z ω ^ 2)) (μ.prod μ) := by
      have heq : (fun p => f ![p.1, p.2] * (F₂ ω p - Z ω ^ 2)) =
          fun p => H₂ ω p - Z ω ^ 2 * f ![p.1, p.2] := by
        ext p; simp only [H₂, F₂]; ring
      rw [heq]
      exact integrable_fun_sub hH₂ω (hf_int.const_mul _)
    have hnum_le : |∫ p, f ![p.1, p.2] * (F₂ ω p - Z ω ^ 2) ∂(μ.prod μ)| ≤ 2 * W ω := by
      have hpt : ∀ p : S × S,
          |f ![p.1, p.2] * (F₂ ω p - Z ω ^ 2)| ≤ |F₂ ω p - 1| + |1 - Z ω ^ 2| := fun p => by
        rw [abs_mul]
        have h1' : |f ![p.1, p.2]| * |F₂ ω p - Z ω ^ 2| ≤ 1 * |F₂ ω p - Z ω ^ 2| :=
          mul_le_mul_of_nonneg_right (hf ![p.1, p.2]) (abs_nonneg _)
        have h2' : |F₂ ω p - Z ω ^ 2| ≤ |F₂ ω p - 1| + |1 - Z ω ^ 2| := by
          have := abs_add_le (F₂ ω p - 1) (1 - Z ω ^ 2)
          simpa [sub_add_sub_cancel] using this
        linarith
      calc |∫ p, f ![p.1, p.2] * (F₂ ω p - Z ω ^ 2) ∂(μ.prod μ)|
          ≤ ∫ p, |f ![p.1, p.2] * (F₂ ω p - Z ω ^ 2)| ∂(μ.prod μ) := abs_integral_le
        _ ≤ ∫ p, (|F₂ ω p - 1| + |1 - Z ω ^ 2|) ∂(μ.prod μ) :=
            integral_mono (integrable_fun_abs hnum_int)
              (integrable_fun_add hWω (integrable_const _)) hpt
        _ = W ω + |1 - Z ω ^ 2| := by
            rw [integral_add hWω (integrable_const _)]; simp [W]
        _ ≤ 2 * W ω := by linarith
    have hdiv_le :
        |∫ p, f ![p.1, p.2] * (F₂ ω p - Z ω ^ 2) ∂(μ.prod μ)| / Z ω ^ 2 ≤ (2 * W ω) / Z ω ^ 2 :=
      div_le_div_of_nonneg_right hnum_le hZ2_pos.le
    calc |∫ p, f ![p.1, p.2] * (F₂ ω p - Z ω ^ 2) ∂(μ.prod μ)| / Z ω ^ 2
        ≤ (2 * W ω) / Z ω ^ 2 := hdiv_le
      _ = 2 * ((Z ω)⁻¹ ^ 2 * W ω) := by rw [div_eq_mul_inv, ← inv_pow]; ring
  -- Apply Cauchy-Schwarz to E (Z⁻¹^2 * W)
  have hZinv2_asm : AEStronglyMeasurable (fun ω => (Z ω)⁻¹ ^ 2) P :=
    (hZ_aem.inv.pow_const 2).aestronglyMeasurable
  have hZW_int : Integrable (fun ω => (Z ω)⁻¹ ^ 2 * W ω) P :=
    integrable_mul_of_sq P hZinv2_asm hW_int.aestronglyMeasurable
      (hZinv4_int.congr (Filter.Eventually.of_forall fun ω => by ring)) hW2_int
  have hZW_bound : ∫ ω, (Z ω)⁻¹ ^ 2 * W ω ∂P ≤ 3 * (Real.exp (9 * V) * Real.sqrt h) := by
    have hcs := cauchy_schwarz P hZinv2_asm hW_int.aestronglyMeasurable
      (hZinv4_int.congr (Filter.Eventually.of_forall fun ω => by ring)) hW2_int
    have h4eq : (fun ω => ((Z ω)⁻¹ ^ 2) ^ 2) = fun ω => (Z ω)⁻¹ ^ 4 := by ext ω; ring
    have hW_nn : ∀ ω, 0 ≤ (Z ω)⁻¹ ^ 2 * W ω := fun ω =>
      mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => abs_nonneg _)
    rw [h4eq, abs_of_nonneg (integral_nonneg hW_nn)] at hcs
    have hsqrt_Zinv4 : Real.sqrt (∫ ω, (Z ω)⁻¹ ^ 4 ∂P) ≤ Real.exp (5 * V) := by
      have hsq : Real.exp (5 * V) ^ 2 = Real.exp (10 * V) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      exact (Real.sqrt_le_sqrt (hZinv4_bound.trans_eq hsq.symm)).trans_eq
        (Real.sqrt_sq (Real.exp_pos _).le)
    have hsqrt_W2 : Real.sqrt (∫ ω, W ω ^ 2 ∂P) ≤ 3 * Real.sqrt h * Real.exp (4 * V) := by
      have hsq : (3 * Real.sqrt h * Real.exp (4 * V)) ^ 2 = 9 * h * Real.exp (8 * V) := by
        have he : Real.exp (4 * V) ^ 2 = Real.exp (8 * V) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        calc (3 * Real.sqrt h * Real.exp (4 * V)) ^ 2
            = 9 * Real.sqrt h ^ 2 * Real.exp (4 * V) ^ 2 := by ring
          _ = 9 * h * Real.exp (8 * V) := by rw [Real.sq_sqrt h0, he]
      exact (Real.sqrt_le_sqrt (hW2_bound.trans_eq hsq.symm)).trans_eq
        (Real.sqrt_sq (by positivity))
    have hmul := mul_le_mul hsqrt_Zinv4 hsqrt_W2 (Real.sqrt_nonneg _) (Real.exp_pos _).le
    have hprod : Real.exp (5 * V) * (3 * Real.sqrt h * Real.exp (4 * V)) =
        3 * (Real.exp (9 * V) * Real.sqrt h) := by
      have he : Real.exp (5 * V) * Real.exp (4 * V) = Real.exp (9 * V) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (5 * V) * (3 * Real.sqrt h * Real.exp (4 * V))
          = 3 * ((Real.exp (5 * V) * Real.exp (4 * V)) * Real.sqrt h) := by ring
        _ = 3 * (Real.exp (9 * V) * Real.sqrt h) := by rw [he]
    exact hcs.trans (hmul.trans_eq hprod)
  have hsub_eq :
      ∫ ω, samples (boost μ (X ω) : Measure S) 2 f ∂P - samples μ 2 f =
        ∫ ω, (samples (boost μ (X ω) : Measure S) 2 f - samples μ 2 f) ∂P := by
    rw [integral_sub hboost_int (integrable_const _)]
    simp
  have hdiff_sub_int :
      Integrable (fun ω => samples (boost μ (X ω) : Measure S) 2 f - samples μ 2 f) P :=
    integrable_fun_sub hboost_int (integrable_const _)
  change |∫ ω, samples (boost μ (X ω) : Measure S) 2 f ∂P - samples μ 2 f| ≤ _
  rw [hsub_eq]
  have hexp_le : Real.exp (9 * V) ≤ Real.exp (10 * V) := Real.exp_le_exp.mpr (by linarith)
  have h6_le : 6 * (Real.exp (9 * V) * Real.sqrt h) ≤ 6 * (Real.exp (10 * V) * Real.sqrt h) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_le hsqrt_h_nn) (by norm_num)
  have hnn : 0 ≤ Real.exp (10 * V) * Real.sqrt h := mul_nonneg (Real.exp_pos _).le hsqrt_h_nn
  have h100 : 100 * Real.exp (10 * V) * Real.sqrt h = 100 * (Real.exp (10 * V) * Real.sqrt h) := by
    ring
  calc |∫ ω, (samples (boost μ (X ω) : Measure S) 2 f - samples μ 2 f) ∂P|
      ≤ ∫ ω, |samples (boost μ (X ω) : Measure S) 2 f - samples μ 2 f| ∂P :=
        abs_integral_le
    _ ≤ ∫ ω, 2 * ((Z ω)⁻¹ ^ 2 * W ω) ∂P :=
        integral_mono_ae (integrable_fun_abs hdiff_sub_int) (hZW_int.const_mul 2) hdiff_ae
    _ = 2 * ∫ ω, (Z ω)⁻¹ ^ 2 * W ω ∂P := integral_const_mul _ _
    _ ≤ 6 * (Real.exp (9 * V) * Real.sqrt h) := by linarith
    _ ≤ 100 * Real.exp (10 * V) * Real.sqrt h := by linarith

end SpinGlass.Aff
