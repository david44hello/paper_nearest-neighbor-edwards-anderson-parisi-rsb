-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.GapVal
public import SpinGlass.Proofs.GapPlane

/-! The recursion of two spins on the path of (5.2). -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass.Gap

theorem twoL_lip : LipW (Real.sqrt 2) twoL := by
  intro x y
  have h1 := lcosh_lip (x 0) (y 0)
  have h2 := lcosh_lip (x 1) (y 1)
  have h3 : |twoL x - twoL y| ≤ |x 0 - y 0| + |x 1 - y 1| := by
    have : twoL x - twoL y = (lcosh (x 0) - lcosh (y 0)) + (lcosh (x 1) - lcosh (y 1)) := by
      simp only [twoL]; ring
    rw [this]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  refine h3.trans ?_
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_mul (by norm_num)]
  refine Real.le_sqrt_of_sq_le ?_
  simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs]
  nlinarith [sq_nonneg (|x 0 - y 0| - |x 1 - y 1|)]

/-- The recursion preserves the Lipschitz bound. -/
theorem recursion_lip {k : ℕ} {R : ℝ} {f : Vec k → ℝ} (hf : LipW R f) (P : Mat k) {G : Grid k}
    (hG : ∀ e ∈ G, 0 ≤ e.1) : LipW R (Grid.recursion f P G) := by
  induction G generalizing P with
  | nil => exact hf
  | cons e l ih =>
    exact logStep_lip (hG e (by simp)) _ (ih _ fun e' he => hG e' (by simp [he]))

theorem lipW_cont {k : ℕ} {R : ℝ} {f : Vec k → ℝ} (hf : LipW R f) : Continuous f := by
  refine (LipschitzWith.of_dist_le_mul (K := R.toNNReal) fun x y => ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]
  exact (hf x y).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal R) (norm_nonneg _))

theorem sepGrid_nonneg {σ V : ℝ} {l : Levels} (h0 : ∀ e ∈ l, 0 ≤ e.1) :
    ∀ e ∈ sepGrid σ V l, 0 ≤ e.1 := by
  induction l with
  | nil => simp [sepGrid]
  | cons e l ih =>
    intro e' he
    rcases List.mem_cons.mp he with h | h
    · rw [h]; exact h0 e (by simp)
    · exact ih (fun e' he => h0 e' (by simp [he])) e' h
theorem pairGrid_nonneg {σ V : ℝ} {l : Levels} (h0 : ∀ e ∈ l, 0 ≤ e.1) :
    ∀ e ∈ pairGrid σ V l, 0 ≤ e.1 := by
  induction l with
  | nil => simp [pairGrid]
  | cons e l ih =>
    have h1 : 0 ≤ e.1 := h0 e (by simp)
    have h2 : ∀ e' ∈ l, 0 ≤ e'.1 := fun e' he => h0 e' (by simp [he])
    intro e' he
    simp only [pairGrid] at he
    split_ifs at he
    · rcases List.mem_cons.mp he with h | h
      · rw [h]; exact div_nonneg h1 zero_le_two
      · rcases List.mem_cons.mp h with h | h
        · rw [h]; exact h1
        · exact sepGrid_nonneg h2 e' h
    · rcases List.mem_cons.mp he with h | h
      · rw [h]; exact div_nonneg h1 zero_le_two
      · exact ih h2 e' h

/-- The increment after the split. -/
theorem inc_plane (p q e : ℝ) :
    (2 : ℝ) • (sym2 (q / 2) e - sym2 (p / 2) e) = (q - p) • (1 : Mat 2) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sym2] <;> ring

/-- A shared increment. -/
theorem inc_line {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p q : ℝ) :
    (2 : ℝ) • (sym2 (q / 2) (σ * (q / 2)) - sym2 (p / 2) (σ * (p / 2))) =
      (q - p) • outer (dir σ) (dir σ) := by
  have h : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sym2, outer, dir]
  · ring
  · ring
  · ring
  · rw [h]; ring

theorem dir_apply (σ y : ℝ) : (y • dir σ) 0 = y ∧ (y • dir σ) 1 = y * σ := by simp [dir]

theorem even_sign {f : ℝ → ℝ} (hf : ∀ x, f (-x) = f x) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (y : ℝ) :
    f (y * σ) = f y := by
  rcases hσ with rfl | rfl
  · rw [mul_one]
  · rw [mul_neg_one, hf]

theorem odd_sign {f : ℝ → ℝ} (hf : ∀ x, f (-x) = -f x) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (y : ℝ) :
    f (y * σ) = σ * f y := by
  rcases hσ with rfl | rfl
  · rw [mul_one, one_mul]
  · rw [mul_neg_one, hf]; ring

/-- After the split the two recursions add. -/
theorem sep_recursion {a p : ℝ} {l : Levels} (hl : Ok a p l) (ha : 0 ≤ a) (σ V : ℝ) (x : Vec 2) :
    Grid.recursion twoL (sym2 (p / 2) (σ * (V / 2))) (sepGrid σ V l) x =
      val p l (x 0) + val p l (x 1) := by
  induction l generalizing a p x with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨m, q⟩ := e
    have hm : 0 < m := ha.trans_lt hl.1
    simp only [sepGrid, Grid.recursion]
    rw [inc_plane]
    exact logStep_plane hm (sub_nonneg.mpr hl.2.2.1)
      (val_lip (hl.2.2.2.nonneg hm.le) q) (fun y => ih hl.2.2.2 hm.le y) x

/-- On shared increments the recursion is twice the scalar one. -/
theorem pair_recursion {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {a p : ℝ} {l : Levels} (hl : Ok a p l)
    (ha : 0 ≤ a) {V : ℝ} (hV : p ≤ V) (x : ℝ) :
    Grid.recursion twoL (sym2 (p / 2) (σ * (p / 2))) (pairGrid σ V l) (x • dir σ) =
      2 * val p l x + max (V - top p l) 0 := by
  induction l generalizing a p x with
  | nil =>
    simp only [pairGrid, Grid.recursion, val, top]
    rw [inc_line hσ, logStep_line (dir σ) (by norm_num) two_pos (sub_nonneg.mpr hV) (lipW_cont twoL_lip)
      lcosh_lip (fun y => ?_) x, show (1 : ℝ) / 2 * 2 = 1 by norm_num,
      hopf_one_lcosh (sub_nonneg.mpr hV), max_eq_left (sub_nonneg.mpr hV)]
    · ring
    · rw [twoL, (dir_apply σ y).1, (dir_apply σ y).2, even_sign lcosh_even hσ]; ring
  | cons e l ih =>
    obtain ⟨m, q⟩ := e
    have hm : 0 < m := ha.trans_lt hl.1
    have hnn := hl.2.2.2.nonneg hm.le
    have hΦ := val_lip hnn q
    have hm2 : m / 2 * 2 = m := by ring
    by_cases hVq : V ≤ q
    · have hinner : ∀ y : Vec 2, logStep m ((q - V) • (1 : Mat 2))
          (Grid.recursion twoL (sym2 (q / 2) (σ * (V / 2))) (sepGrid σ V l)) y =
          hopf m (q - V) (val q l) (y 0) + hopf m (q - V) (val q l) (y 1) := fun y =>
        logStep_plane hm (sub_nonneg.mpr hVq) hΦ (fun z => sep_recursion hl.2.2.2 hm.le σ V z) y
      simp only [pairGrid, ite_eq_left hVq, Grid.recursion]
      rw [inc_line hσ, inc_plane, logStep_line (dir σ) (by positivity) two_pos
        (sub_nonneg.mpr hV) (f := hopf m (q - V) (val q l))
        (lipW_cont (logStep_lip hm.le _ (recursion_lip twoL_lip _ (sepGrid_nonneg hnn))))
        (hopf_lip hm.le _ hΦ) (fun y => ?_) x, hm2,
        hopf_hopf hm.le (sub_nonneg.mpr hV) (sub_nonneg.mpr hVq) hΦ,
        show max (V - top p ((m, q) :: l)) 0 = 0 from
          max_eq_right (sub_nonpos.mpr (hVq.trans hl.2.2.2.top_le))]
      · simp only [val]
        rw [show V - p + (q - V) = q - p by ring, add_zero]
      · rw [hinner, (dir_apply σ y).1, (dir_apply σ y).2,
          even_sign (hopf_even m (q - V) (val_even q l)) hσ]
        ring
    · have hq : q ≤ V := (not_le.mp hVq).le
      simp only [pairGrid, ite_eq_right hVq, Grid.recursion]
      set c := max (V - top q l) 0
      have hf : Lip1 fun y => val q l y + c / 2 := fun y z => by
        simpa using hΦ y z
      rw [inc_line hσ, logStep_line (dir σ) (by positivity) two_pos (sub_nonneg.mpr hl.2.2.1)
        (lipW_cont (recursion_lip twoL_lip _ (pairGrid_nonneg hnn))) hf (fun y => ?_) x, hm2,
        hopf_add_const m _ hΦ]
      · simp only [val, top]; ring
      · rw [ih hl.2.2.2 hm.le hq y]; ring

end SpinGlass.Gap
