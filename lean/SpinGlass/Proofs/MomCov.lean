-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.MomDefs

/-! The law of a finite family of linear functions of independent standard Gaussian
variables depends only on the covariances. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass

theorem gauss_cov_law {C E E' : Type} [Fintype C] [Fintype E] [Fintype E']
    (s : C → E → ℝ) (s' : C → E' → ℝ)
    (h : ∀ c d, ∑ e, s c e * s d e = ∑ e, s' c e * s' d e) :
    (stdG E).map (fun g c => ∑ e, s c e * g e) = (stdG E').map (fun g c => ∑ e, s' c e * g e) := by
  classical
  have hmeas : ∀ {F : Type} [Fintype F] (r : C → F → ℝ),
      Measurable fun (g : F → ℝ) c => ∑ e, r c e * g e := fun r =>
    Measurable.of_eval fun c => (continuous_finsetSum _ fun e _ =>
      continuous_const.mul (continuous_apply e)).measurable
  -- the characteristic function of one side
  have key : ∀ {F : Type} [Fintype F] (r : C → F → ℝ) (L : StrongDual ℝ (C → ℝ)),
      charFunDual ((stdG F).map fun g c => ∑ e, r c e * g e) L =
        Complex.exp (-((∑ c, ∑ d, L (Pi.single c 1) * L (Pi.single d 1) * ∑ e, r c e * r d e : ℝ) : ℂ)
          / 2) := by
    intro F _ r L
    set a : F → ℝ := fun e => ∑ c, L (Pi.single c 1) * r c e with ha
    have hL : ∀ g : F → ℝ, L (fun c => ∑ e, r c e * g e) = ∑ e, a e * g e := by
      intro g
      have h1 : (fun c => ∑ e, r c e * g e) =
          ∑ c, (∑ e, r c e * g e) • (Pi.single c (1 : ℝ) : C → ℝ) := by
        funext c
        simp [Finset.sum_apply, Pi.single_apply]
      rw [h1, map_sum]
      simp only [map_smul, smul_eq_mul, ha, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ => by ring
    have hc : Continuous fun v : C → ℝ => Complex.exp (L v * Complex.I) := by fun_prop
    rw [charFunDual_apply, integral_map (hmeas r).aemeasurable hc.aestronglyMeasurable]
    have h2 : ∀ g : F → ℝ, Complex.exp (L (fun c => ∑ e, r c e * g e) * Complex.I) =
        ∏ e, Complex.exp (a e * g e * Complex.I) := by
      intro g
      rw [hL, ← Complex.exp_sum]
      congr 1
      push_cast
      rw [Finset.sum_mul]
    simp only [h2]
    have h3 : ∫ g : F → ℝ, ∏ e, Complex.exp (a e * g e * Complex.I) ∂stdG F =
        ∏ e, ∫ x : ℝ, Complex.exp (a e * x * Complex.I) ∂gaussianReal 0 1 :=
      integral_fintype_prod_eq_prod fun e (x : ℝ) => Complex.exp (a e * x * Complex.I)
    have h4 : ∀ e, ∫ x : ℝ, Complex.exp (a e * x * Complex.I) ∂gaussianReal 0 1 =
        Complex.exp (-((a e ^ 2 : ℝ) : ℂ) / 2) := by
      intro e
      rw [← charFun_apply_real, charFun_gaussianReal]
      congr 1; push_cast; ring
    rw [h3, Finset.prod_congr rfl fun e _ => h4 e, ← Complex.exp_sum]
    congr 1
    have h5 : ∑ e, a e ^ 2 =
        ∑ c, ∑ d, L (Pi.single c 1) * L (Pi.single d 1) * ∑ e, r c e * r d e := by
      have h6 : ∀ e, a e ^ 2 = ∑ c, ∑ d, L (Pi.single c 1) * L (Pi.single d 1) * (r c e * r d e) := by
        intro e
        rw [ha, sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
      simp only [h6, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    rw [← h5]
    push_cast
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
  have h1 : IsProbabilityMeasure ((stdG E).map fun g c => ∑ e, s c e * g e) :=
    (Measure.isProbabilityMeasure_map_iff (hmeas s).aemeasurable).mpr inferInstance
  have h2 : IsProbabilityMeasure ((stdG E').map fun g c => ∑ e, s' c e * g e) :=
    (Measure.isProbabilityMeasure_map_iff (hmeas s').aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [key, key]
  simp only [h]

end SpinGlass
