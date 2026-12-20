-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Proofs.Approximation
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-! Realization of the first two moments by disjoint replicas. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Finset
namespace SpinGlass

def firstProbe (f : ℝ → ℝ) (b : Block 2) := f |b 0 1|
def secondProbe (f : ℝ → ℝ) (b : Block 4) := f |b 0 1| * f |b 2 3|

private theorem first_cond (β : ℝ) (N : Network) (f : ℝ → ℝ) (x : Site N) (g : Noise N) :
    ∑ σ : Replicas N 2, (∏ i, gibbs β N g (σ i)) * firstProbe f (localBlock N x σ) =
      condMean β N f x g := by
  rw [← Equiv.sum_comp (finTwoArrowEquiv (Spin N)).symm, Fintype.sum_prod_type]
  unfold condMean
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [Fin.prod_univ_two]
  rfl

private def quadEquiv (X : Type) : (X × X) × (X × X) ≃ (Fin 4 → X) where
  toFun x := ![x.1.1,x.1.2,x.2.1,x.2.2]
  invFun y := ((y 0,y 1),(y 2,y 3))
  left_inv _ := rfl
  right_inv y := by funext i; fin_cases i <;> rfl

private theorem second_cond (β : ℝ) (N : Network) (f : ℝ → ℝ) (x : Site N) (g : Noise N) :
    ∑ σ : Replicas N 4, (∏ i, gibbs β N g (σ i)) * secondProbe f (localBlock N x σ) =
      condMean β N f x g ^ 2 := by
  let p := fun (a : PairSpin N) =>
    gibbs β N g a.1 * gibbs β N g a.2 * f |overlap N x a.1 a.2|
  have hp : condMean β N f x g = ∑ a, p a := by rw [Fintype.sum_prod_type]; rfl
  rw [hp,pow_two,Finset.sum_mul_sum,← Equiv.sum_comp (quadEquiv (Spin N)),Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_two]
  change gibbs β N g a.1 * (gibbs β N g a.2 * (gibbs β N g b.1 * gibbs β N g b.2)) *
    (f |overlap N x a.1 a.2| * f |overlap N x b.1 b.2|) = p a * p b
  dsimp only [p]
  ring

theorem first_as_test (β : ℝ) (N : Network) (f : ℝ → ℝ) :
    samplingMoment β N f (uniform N) 1 = rootTest β N (firstProbe f) := by
  unfold samplingMoment uniform rootTest avg oneTest
  simp_rw [first_cond, pow_one]
  rw [← mul_sum, one_div, div_eq_inv_mul]

theorem second_as_test (β : ℝ) (N : Network) (f : ℝ → ℝ) :
    samplingMoment β N f (uniform N) 2 = rootTest β N (secondProbe f) := by
  unfold samplingMoment uniform rootTest avg oneTest
  simp_rw [second_cond]
  rw [← mul_sum, one_div, div_eq_inv_mul]

private theorem coord_cont (k : ℕ) (i j : Fin k) :
    Continuous (fun b : Block k => |b i j|) :=
  ((continuous_apply j).comp (continuous_apply i)).abs

private theorem map01 : Measurable (fun r : Arr => |r 0 1|) :=
  by fun_prop

theorem transfer_moments {C : Cascade} (h : Cavity C (signed C)) : MomentTransfer C := by
  intro N f hf hr hμ
  let _ := h.prob
  obtain ⟨⟨hm, M, hM⟩, ha⟩ := hf
  rw [← hμ] at ha
  have h01 : ∀ᵐ r ∂signed C, ContinuousAt f |r 0 1| :=
    ae_of_ae_map (f := fun r : Arr => |r 0 1|) map01.aemeasurable ha
  have h23 : ∀ᵐ r ∂signed C, ContinuousAt f |r 2 3| := by
    let e : Equiv.Perm ℕ := (Equiv.swap 0 2).trans (Equiv.swap 1 3)
    have hm' : Measurable (fun (r : Arr) (i j : ℕ) => r (e i) (e j)) := by fun_prop
    have h' : ∀ᵐ r ∂(signed C).map (fun r i j => r (e i) (e j)), ContinuousAt f |r 0 1| := by
      rw [h.exch e]
      exact h01
    simpa [e,Equiv.swap_apply_def] using ae_of_ae_map hm'.aemeasurable h'
  constructor
  · simp_rw [first_as_test]
    have ha1 : ∀ᵐ r ∂signed C, ContinuousAt (firstProbe f) (crop 2 r) := by
      filter_upwards [h01] with r h0
      exact ContinuousAt.comp (f := fun b : Block 2 => |b 0 1|) (x := crop 2 r)
        h0 (coord_cont 2 0 1).continuousAt
    have he : mean C f = limitTest (signed C) (firstProbe f) := by
      unfold mean
      rw [← hμ,absoluteLaw,integral_map_of_stronglyMeasurable
        map01 hm.stronglyMeasurable]
      rfl
    rw [he]
    exact root_ae_test (f := firstProbe f) (M := M) hr (fun b => hM |b 0 1|) ha1
  · simp_rw [second_as_test]
    have ha2 : ∀ᵐ r ∂signed C, ContinuousAt (secondProbe f) (crop 4 r) := by
      filter_upwards [h01,h23] with r h0 h2
      have hfirst : ContinuousAt (fun b : Block 4 => f |b 0 1|) (crop 4 r) :=
        ContinuousAt.comp (f := fun b : Block 4 => |b 0 1|) (x := crop 4 r) h0 (coord_cont 4 0 1).continuousAt
      have hsecond : ContinuousAt (fun b : Block 4 => f |b 2 3|) (crop 4 r) :=
        ContinuousAt.comp (f := fun b : Block 4 => |b 2 3|) (x := crop 4 r) h2 (coord_cont 4 2 3).continuousAt
      exact hfirst.mul hsecond
    have hb (b : Block 4) : |secondProbe f b| ≤ M*M := by
      rw [secondProbe, abs_mul]
      exact mul_le_mul (hM _) (hM _) (abs_nonneg _) ((abs_nonneg _).trans (hM 0))
    exact root_ae_test hr hb ha2

/-- The variance law without a separate moment-transfer hypothesis. -/
theorem variance_from_extraction {C : Cascade} {N : ℕ → Network}
    (hc : Extraction C N) (hr : Reconstruction C) {f : ℝ → ℝ} (hf : admissible C f) :
    Tendsto (fun m => envVar C.β (N m) f (uniform (N m))) atTop
      (𝓝 ((second C f - mean C f ^ 2) / 3)) := by
  obtain ⟨h⟩ := cascade_cavity hc hr
  exact variance_limit hc hr (transfer_moments h) hf

end SpinGlass
