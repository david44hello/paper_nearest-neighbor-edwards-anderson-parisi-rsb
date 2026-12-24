-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.MomConc

/-! The logarithm of a sum of exponentials of linear Gaussian energies: gradient,
concentration, and the pressure of a union. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass

variable {C C' E : Type} [Fintype E] [DecidableEq E]

theorem wt_pos (s : C → E → ℝ) (b : C → ℝ) (g : E → ℝ) (c : C) : 0 < wt s b g c := Real.exp_pos _

theorem sum_wt_pos {A : Finset C} (hA : A.Nonempty) (s : C → E → ℝ) (b : C → ℝ) (g : E → ℝ) :
    0 < ∑ c ∈ A, wt s b g c := Finset.sum_pos (fun c _ => wt_pos s b g c) hA

theorem logSum_contDiff {A : Finset C} (hA : A.Nonempty) (s : C → E → ℝ) (b : C → ℝ) :
    ContDiff ℝ 1 (logSum A s b) := by
  unfold logSum
  refine ContDiff.log ?_ fun g => (sum_wt_pos hA s b g).ne'
  unfold wt
  fun_prop

theorem logSum_pd {A : Finset C} (hA : A.Nonempty) (s : C → E → ℝ) (b : C → ℝ) (e : E)
    (g : E → ℝ) : pd e (logSum A s b) g = tilt A s b (fun c => s c e) g := by
  -- the energy of one configuration as a linear functional
  let l : C → (E → ℝ) →L[ℝ] ℝ := fun c =>
    ∑ e, s c e • (ContinuousLinearMap.proj e : (E → ℝ) →L[ℝ] ℝ)
  have hl : ∀ c g, l c g = ∑ e, s c e * g e := fun c g => by simp [l]
  have h1 : ∀ c, HasFDerivAt (fun g => wt s b g c) (wt s b g c • l c) g := by
    intro c
    have h2 : HasFDerivAt (fun g => b c + l c g) (l c) g := (l c).hasFDerivAt.const_add (b c)
    have h3 := h2.exp
    simp only [hl] at h3
    exact h3
  have h2 : HasFDerivAt (fun g => ∑ c ∈ A, wt s b g c) (∑ c ∈ A, wt s b g c • l c) g :=
    HasFDerivAt.fun_sum fun c _ => h1 c
  have h3 := h2.log (sum_wt_pos hA s b g).ne'
  have h4 : pd e (logSum A s b) g =
      ((∑ c ∈ A, wt s b g c)⁻¹ • ∑ c ∈ A, wt s b g c • l c) (Pi.single e 1) := by
    unfold pd
    exact congrArg (fun L : (E → ℝ) →L[ℝ] ℝ => L (Pi.single e 1)) h3.fderiv
  rw [h4]
  unfold tilt
  simp only [ContinuousLinearMap.coe_smul', Pi.smul_apply, sum_apply, smul_eq_mul, hl]
  rw [div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [Pi.single_apply]

theorem logSum_grad_sq {A : Finset C} (hA : A.Nonempty) (s : C → E → ℝ) (b : C → ℝ) {V : ℝ}
    (hV : ∀ c ∈ A, ∑ e, s c e ^ 2 ≤ V) (g : E → ℝ) : ∑ e, pd e (logSum A s b) g ^ 2 ≤ V := by
  have hZ := sum_wt_pos hA s b g
  set p : C → ℝ := fun c => wt s b g c / ∑ c ∈ A, wt s b g c with hp
  have hp0 : ∀ c ∈ A, 0 ≤ p c := fun c _ => div_nonneg (wt_pos s b g c).le hZ.le
  have hp1 : ∑ c ∈ A, p c = 1 := by rw [hp, ← Finset.sum_div]; exact div_self hZ.ne'
  have h1 : ∀ e, pd e (logSum A s b) g ^ 2 ≤ ∑ c ∈ A, p c * s c e ^ 2 := by
    intro e
    have h2 : pd e (logSum A s b) g = ∑ c ∈ A, p c * s c e := by
      rw [logSum_pd hA]; unfold tilt; rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun c _ => by simp only [hp]; ring
    have h3 := (Even.convexOn_pow (𝕜 := ℝ) (n := 2) even_two).map_sum_le (t := A) (w := p) (p := fun c => s c e) hp0 hp1
      fun _ _ => Set.mem_univ _
    simp only [smul_eq_mul] at h3
    rw [h2]; exact h3
  calc _ ≤ ∑ e, ∑ c ∈ A, p c * s c e ^ 2 := Finset.sum_le_sum fun e _ => h1 e
    _ = ∑ c ∈ A, p c * ∑ e, s c e ^ 2 := by
        rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ ≤ ∑ c ∈ A, p c * V :=
        Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (hV c hc) (hp0 c hc)
    _ = V := by rw [← Finset.sum_mul, hp1, one_mul]

/-- Concentration of the difference of two log-sums in the same disorder. -/
theorem logSum_diff_conc {A : Finset C} {B : Finset C'} (hA : A.Nonempty) (hB : B.Nonempty)
    (s : C → E → ℝ) (b : C → ℝ) (s' : C' → E → ℝ) (b' : C' → ℝ) {V V' : ℝ} (κ : ℝ)
    (hV : ∀ c ∈ A, ∑ e, s c e ^ 2 ≤ V) (hV' : ∀ c ∈ B, ∑ e, s' c e ^ 2 ≤ V') :
    Integrable (fun g => logSum A s b g - κ * logSum B s' b' g) (stdG E) ∧
    ∀ t : ℝ, Integrable (fun g => Real.exp (t * (logSum A s b g - κ * logSum B s' b' g))) (stdG E) ∧
      ∫ g, Real.exp (t * (logSum A s b g - κ * logSum B s' b' g -
          ∫ g', (logSum A s b g' - κ * logSum B s' b' g') ∂stdG E)) ∂stdG E ≤
        Real.exp (4 * t ^ 2 * (V + κ ^ 2 * V')) := by
  have h1 := logSum_contDiff hA s b
  have h2 := logSum_contDiff hB s' b'
  have hd1 := h1.differentiable one_ne_zero
  have hd2 := h2.differentiable one_ne_zero
  have hF : ContDiff ℝ 1 fun g => logSum A s b g - κ * logSum B s' b' g :=
    h1.sub (contDiff_const.mul h2)
  have hpd : ∀ e g, pd e (fun g => logSum A s b g - κ * logSum B s' b' g) g =
      pd e (logSum A s b) g - κ * pd e (logSum B s' b') g := by
    intro e g
    have h3 : HasFDerivAt (fun g => logSum A s b g - κ * logSum B s' b' g)
        (fderiv ℝ (logSum A s b) g - κ • fderiv ℝ (logSum B s' b') g) g :=
      (hd1 g).hasFDerivAt.sub ((hd2 g).hasFDerivAt.const_mul κ)
    unfold pd
    rw [h3.fderiv]; simp
  have hbound : ∀ g, ∑ e, pd e (fun g => logSum A s b g - κ * logSum B s' b' g) g ^ 2 ≤
      2 * (V + κ ^ 2 * V') := by
    intro g
    have h4 := logSum_grad_sq hA s b hV g
    have h5 := mul_le_mul_of_nonneg_left (logSum_grad_sq hB s' b' hV' g) (sq_nonneg κ)
    calc _ ≤ ∑ e, (2 * pd e (logSum A s b) g ^ 2 + 2 * (κ ^ 2 * pd e (logSum B s' b') g ^ 2)) := by
          refine Finset.sum_le_sum fun e _ => ?_
          rw [hpd]
          nlinarith [sq_nonneg (pd e (logSum A s b) g + κ * pd e (logSum B s' b') g)]
      _ = 2 * ∑ e, pd e (logSum A s b) g ^ 2 + 2 * (κ ^ 2 * ∑ e, pd e (logSum B s' b') g ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ _ := by linarith
  obtain ⟨hi, hc⟩ := gauss_conc hF hbound
  refine ⟨hi, fun t => ⟨(hc t).1, (hc t).2.trans (Real.exp_le_exp.mpr (le_of_eq (by ring)))⟩⟩

theorem logSum_integrable {A : Finset C} (hA : A.Nonempty) (s : C → E → ℝ) (b : C → ℝ) :
    Integrable (logSum A s b) (stdG E) := by
  have h := (logSum_diff_conc hA hA s b s b (V := ∑ c ∈ A, ∑ e, s c e ^ 2)
    (V' := ∑ c ∈ A, ∑ e, s c e ^ 2) 0
    (fun c hc => Finset.single_le_sum (f := fun c => ∑ e, s c e ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hc)
    (fun c hc => Finset.single_le_sum (f := fun c => ∑ e, s c e ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hc)).1
  simpa using h

end SpinGlass
