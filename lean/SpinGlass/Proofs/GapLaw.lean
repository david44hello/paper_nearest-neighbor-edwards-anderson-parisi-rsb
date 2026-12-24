-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimStep
public import SpinGlass.Proofs.GapLawFacts

/-! The law of two spins may be made symmetric. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass.Gap

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem gauss_neg {k : ℕ} (Q : Mat k) : (gauss Q).map (fun z => -z) = gauss Q := by
  unfold gauss multivariateGaussian
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  have h : ((fun z : Vec k => -z) ∘ fun x : Vec k =>
      0 + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Q) x) =
      (fun x : Vec k => 0 + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Q) x) ∘
        (LinearIsometryEquiv.neg ℝ : Vec k ≃ₗᵢ[ℝ] Vec k) := by
    funext x; simp
  rw [h, ← Measure.map_map (by fun_prop) (by fun_prop), stdGaussian_map]

theorem integral_gauss_neg {k : ℕ} (Q : Mat k) (F : Vec k → ℝ) :
    ∫ z, F (-z) ∂gauss Q = ∫ z, F z ∂gauss Q := by
  have h := integral_map_equiv (μ := gauss Q) (MeasurableEquiv.neg (Vec k)) F
  have h1 : (gauss Q).map (MeasurableEquiv.neg (Vec k)) = gauss Q := gauss_neg Q
  rw [h1] at h
  exact h.symm

theorem logStep_neg {k : ℕ} (a : ℝ) (Q : Mat k) (f : Vec k → ℝ) (x : Vec k) :
    logStep a Q (fun y => f (-y)) x = logStep a Q f (-x) := by
  have h1 := integral_gauss_neg Q fun z => f (-x + z)
  have h2 := integral_gauss_neg Q fun z => Real.exp (a * f (-x + z))
  simp only [← neg_add] at h1 h2
  unfold logStep
  rw [h1, h2]

/-- The recursion does not see a reflection of the terminal function. -/
theorem recursion_neg {k : ℕ} (f : Vec k → ℝ) (P : Mat k) (l : Grid k) (x : Vec k) :
    Grid.recursion (fun y => f (-y)) P l x = Grid.recursion f P l (-x) := by
  induction l generalizing P x with
  | nil => rfl
  | cons e l ih =>
    simp only [Grid.recursion]
    rw [show Grid.recursion (fun y => f (-y)) e.2 l = fun y => Grid.recursion f e.2 l (-y) from
      funext fun y => ih e.2 y]
    exact logStep_neg _ _ _ x

private theorem rec_lip {k : ℕ} {R : ℝ} {f : Vec k → ℝ} (hf : LipW R f) (P : Mat k) {l : Grid k}
    (hl : ∀ e ∈ l, 0 ≤ e.1) : LipW R (Grid.recursion f P l) := by
  induction l generalizing P with
  | nil => exact hf
  | cons e l ih => exact logStep_lip (hl e (by simp)) _ (ih _ fun e' he => hl e' (by simp [he]))

theorem recursion_mono {k : ℕ} {R : ℝ} {f g : Vec k → ℝ} (hf : LipW R f) (hg : LipW R g)
    (h : ∀ x, f x ≤ g x) (P : Mat k) {l : Grid k} (hl : ∀ e ∈ l, 0 ≤ e.1) (x : Vec k) :
    Grid.recursion f P l x ≤ Grid.recursion g P l x := by
  induction l generalizing P x with
  | nil => exact h x
  | cons e l ih =>
    have hl' : ∀ e' ∈ l, 0 ≤ e'.1 := fun e' he => hl e' (by simp [he])
    exact logStep_mono (hl e (by simp)) _ (rec_lip hf _ hl') (rec_lip hg _ hl')
      (fun y => ih _ hl' y) x

theorem recursion_midpoint {k : ℕ} {R : ℝ} {f g : Vec k → ℝ} (hf : LipW R f) (hg : LipW R g)
    (P : Mat k) {l : Grid k} (hl : ∀ e ∈ l, 0 ≤ e.1) (x : Vec k) :
    Grid.recursion (fun y => (f y + g y) / 2) P l x ≤
      (Grid.recursion f P l x + Grid.recursion g P l x) / 2 := by
  have hm : ∀ {f g : Vec k → ℝ}, LipW R f → LipW R g → LipW R fun y => (f y + g y) / 2 :=
    fun {f g} hf hg x y => by
      have h1 := abs_le.mp (hf x y); have h2 := abs_le.mp (hg x y)
      rw [abs_le]; constructor <;> linarith
  induction l generalizing P x with
  | nil => exact le_rfl
  | cons e l ih =>
    have hl' : ∀ e' ∈ l, 0 ≤ e'.1 := fun e' he => hl e' (by simp [he])
    have h1 := rec_lip hf e.2 hl'
    have h2 := rec_lip hg e.2 hl'
    exact (logStep_mono (hl e (by simp)) _ (rec_lip (hm hf hg) _ hl') (hm h1 h2)
      (fun y => ih _ hl' y) x).trans (logStep_midpoint (hl e (by simp)) _ h1 h2 x)

theorem terminal_lip {k : ℕ} (ν : FiniteLaw k) (h : Vec k → ℝ) : LipW ν.radius (ν.terminal h) := by
  have hpos : ∀ x, 0 < ∑ s ∈ ν.supp, Real.exp (h s + inner ℝ s x) := fun x =>
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ν.nonempty
  have key : ∀ x y, ν.terminal h x ≤ ν.terminal h y + ν.radius * ‖x - y‖ := fun x y => by
    rw [FiniteLaw.terminal, Real.log_le_iff_le_exp (hpos x), Real.exp_add, FiniteLaw.terminal,
      Real.exp_log (hpos y), Finset.sum_mul]
    refine Finset.sum_le_sum fun s hs => ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    have h1 : inner ℝ s x - inner ℝ s y ≤ ν.radius * ‖x - y‖ := by
      rw [← inner_sub_right]
      exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        (Finset.le_sup' (fun s => ‖s‖) hs) (norm_nonneg _))
    linarith
  intro x y
  have h1 := key x y
  have h2 := key y x
  rw [norm_sub_rev] at h2
  rw [abs_le]; constructor <;> linarith

end SpinGlass.Gap
