-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.GapGrid
public import SpinGlass.Proofs.GapVal
public import SpinGlass.Proofs.GapPlane
public import SpinGlass.Proofs.GapPairMin
public import SpinGlass.Proofs.GapPairMom
public import SpinGlass.Proofs.GapLawFacts

/-! The one-spin functional on step paths. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass.Gap

/-- The unit vector of the line. -/
def unitVec : Vec 1 := WithLp.toLp 2 fun _ => 1

theorem unitVec_smul (x : Vec 1) : x 0 • unitVec = x := by
  ext i; rw [Subsingleton.elim i 0]; simp [unitVec]

theorem smul_unitVec (y : ℝ) : (y • unitVec) 0 = y := by simp [unitVec]

theorem one_inc (p q : ℝ) : (2 : ℝ) • ((q / 2) • (1 : Mat 1) - (p / 2) • (1 : Mat 1)) =
    (q - p) • outer unitVec unitVec := by
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp [outer, unitVec]; ring

theorem oneGrid_nonneg {l : Levels} (h0 : ∀ e ∈ l, 0 ≤ e.1) : ∀ e ∈ oneGrid l, 0 ≤ e.1 := by
  intro e he
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
  exact h0 e' he'

theorem coin_lip : LipW 1 (coin.terminal 0) := fun x y => by
  rw [coin_terminal, coin_terminal, one_mul]
  refine (lcosh_lip _ _).trans ?_
  have h := PiLp.norm_apply_le (x - y) 0
  simpa using h

theorem coin_mean_bounded : Continuous (coin.spinMean 0) ∧ ∀ x, ‖coin.spinMean 0 x‖ ≤ 1 := by
  have h : coin.spinMean 0 = fun x => Real.tanh (x 0) • unitVec := by
    funext x
    rw [coin_spinMean]
    ext i
    simp [unitVec]
  have hn : ‖unitVec‖ = 1 := by simp [unitVec, EuclideanSpace.norm_eq]
  rw [h]
  refine ⟨(tanh_continuous.comp (by fun_prop)).smul continuous_const, fun x => ?_⟩
  rw [norm_smul, hn, mul_one]
  exact (Real.abs_tanh_lt_one _).le

theorem one_recursion {a p : ℝ} {l : Levels} (hl : Ok a p l) (h0 : ∀ e ∈ l, 0 ≤ e.1)
    (x : Vec 1) :
    Grid.recursion (coin.terminal 0) ((p / 2) • (1 : Mat 1)) (oneGrid l) x = val p l (x 0) := by
  induction l generalizing a p x with
  | nil => exact coin_terminal x
  | cons e l ih =>
    obtain ⟨m, q⟩ := e
    have hm : 0 ≤ m := h0 (m, q) (by simp)
    have hnn : ∀ e ∈ l, 0 ≤ e.1 := fun e he => h0 e (by simp [he])
    have h1 := logStep_line unitVec hm one_pos (sub_nonneg.mpr hl.2.2.1)
      (lipW_cont (recursion_lip coin_lip ((q / 2) • (1 : Mat 1)) (oneGrid_nonneg hnn)))
      (val_lip hnn q) (fun y => by rw [ih hl.2.2.2 hnn, smul_unitVec, one_mul]) (x 0)
    rw [unitVec_smul, mul_one, one_mul, ← one_inc] at h1
    exact h1

/-- The recursion on the line. -/
theorem one_line {a p : ℝ} {l : Levels} (hl : Ok a p l) (h0 : ∀ e ∈ l, 0 ≤ e.1) (y : ℝ) :
    Grid.recursion (coin.terminal 0) ((p / 2) • (1 : Mat 1)) (oneGrid l) (y • unitVec) =
      1 * val p l y := by rw [one_recursion hl h0, smul_unitVec, one_mul]

theorem one_condMean {a p : ℝ} {l : Levels} (hl : Ok a p l) (h0 : ∀ e ∈ l, 0 ≤ e.1)
    (x : Vec 1) :
    Grid.condMean (coin.terminal 0) (coin.spinMean 0) ((p / 2) • (1 : Mat 1)) (oneGrid l) x =
      WithLp.toLp 2 fun _ => mean p l (x 0) := by
  induction l generalizing a p x with
  | nil => exact coin_spinMean x
  | cons e l ih =>
    obtain ⟨m, q⟩ := e
    have hm : 0 ≤ m := h0 (m, q) (by simp)
    have hnn : ∀ e ∈ l, 0 ≤ e.1 := fun e he => h0 e (by simp [he])
    have hrec := recursion_lip coin_lip ((q / 2) • (1 : Mat 1)) (oneGrid_nonneg hnn)
    have hcm := condMean_bounded coin_lip coin_mean_bounded ((q / 2) • (1 : Mat 1))
      (oneGrid_nonneg hnn)
    have h1 := tiltStep_line unitVec m 1 (sub_nonneg.mpr hl.2.2.1) (lipW_cont hrec)
      (one_line hl.2.2.2 hnn) (G := fun y => (Grid.condMean (coin.terminal 0) (coin.spinMean 0)
        ((q / 2) • (1 : Mat 1)) (oneGrid l) y) 0)
      ((EuclideanSpace.proj 0 : Vec 1 →L[ℝ] ℝ).continuous.comp hcm.1) (x 0)
    rw [unitVec_smul, mul_one, ← one_inc] at h1
    ext i
    rw [Subsingleton.elim i 0]
    have h2 := tilt_coord hrec hcm m ((2 : ℝ) • ((q / 2) • (1 : Mat 1) - (p / 2) • (1 : Mat 1))) x 0
    refine h2.trans (h1.trans ?_)
    simp only [ih hl.2.2.2 hnn, smul_unitVec]
    rfl

theorem one_moment {a p : ℝ} {l : Levels} (hl : Ok a p l) (h0 : ∀ e ∈ l, 0 ≤ e.1)
    (s : ℝ) (x : Vec 1) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (Grid.moment (coin.terminal 0) (coin.spinMean 0)
      (Grid.index (oneGrid l) s) ((p / 2) • (1 : Mat 1)) (oneGrid l) x) =
      gam p l (levelAt p l s) (x 0) • (1 : Mat 1) := by
  change matOf _ = _
  have hfirst : ∀ {a p : ℝ} {l : Levels}, Ok a p l → (∀ e ∈ l, 0 ≤ e.1) → ∀ x : Vec 1,
      Grid.index (oneGrid l) s = 0 → levelAt p l s = p →
      matOf (Grid.moment (coin.terminal 0) (coin.spinMean 0) (Grid.index (oneGrid l) s)
        ((p / 2) • (1 : Mat 1)) (oneGrid l) x) = gam p l (levelAt p l s) (x 0) • (1 : Mat 1) :=
    fun {a p l} hl h0 x h1 h2 => by
      rw [h1, moment_zero, matOf_outer, one_condMean hl h0, h2, gam_start hl]
      ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp [outer]; ring
  induction l generalizing a p x with
  | nil => exact hfirst hl h0 x rfl rfl
  | cons e l ih =>
    obtain ⟨m, q⟩ := e
    by_cases hs : s < m
    · refine hfirst hl h0 x ?_ ?_
      · simp only [oneGrid, List.map_cons, Grid.index, ite_eq_left hs]
      · simp only [levelAt, ite_eq_left hs]
    · have hm : 0 ≤ m := h0 (m, q) (by simp)
      have hnn : ∀ e ∈ l, 0 ≤ e.1 := fun e he => h0 e (by simp [he])
      have hW := (lev_ge hl.2.2.2).1 s
      have hrec := recursion_lip coin_lip ((q / 2) • (1 : Mat 1)) (oneGrid_nonneg hnn)
      obtain ⟨D, hD⟩ := moment_bounded coin_lip coin_mean_bounded (Grid.index (oneGrid l) s)
        ((q / 2) • (1 : Mat 1)) (oneGrid_nonneg hnn)
      have hi : Grid.index (oneGrid ((m, q) :: l)) s = Grid.index (oneGrid l) s + 1 := by
        simp only [oneGrid, List.map_cons, Grid.index, ite_eq_right hs]
      have h1 := tiltStep_line unitVec m 1 (sub_nonneg.mpr hl.2.2.1) (lipW_cont hrec)
        (one_line hl.2.2.2 hnn) (G := fun y => matOf (Grid.moment (coin.terminal 0)
          (coin.spinMean 0) (Grid.index (oneGrid l) s) ((q / 2) • (1 : Mat 1)) (oneGrid l) y) 0 0)
        ((matOf_continuous 0 0).comp hD.1) (x 0)
      rw [unitVec_smul, mul_one, ← one_inc] at h1
      rw [hi]
      ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      have h2 := matOf_tilt hrec hD m
        ((2 : ℝ) • ((q / 2) • (1 : Mat 1) - (p / 2) • (1 : Mat 1))) x 0 0
      refine h2.trans (h1.trans ?_)
      simp only [ih hl.2.2.2 hnn, smul_unitVec, levelAt, ite_eq_right hs]
      rw [gam_cons hl hW]
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]

theorem one_min {l : Levels} (hl : Ok (-1) 0 l) (h0 : ∀ e ∈ l, 0 ≤ e.1)
    (hG : (oneGrid l).Valid) (h' : Vec 1 → ℝ) :
    coin.objective (oneGrid l) 0 ≤ coin.objective (oneGrid l) h' := by
  have hW : ∀ i : ℝ, |i| ≤ 1 → Continuous (fun x : Vec 1 => (1 + i * Real.tanh (x 0)) / 2) ∧
      ∀ x : Vec 1, ‖(1 + i * Real.tanh (x 0)) / 2‖ ≤ 1 := fun i hi => by
    have h1 : Continuous fun x : Vec 1 => Real.tanh (x 0) := tanh_continuous.comp (by fun_prop)
    refine ⟨by fun_prop, fun x => ?_⟩
    have h2 : |i * Real.tanh (x 0)| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ hi (abs_nonneg _) (Real.abs_tanh_lt_one _).le
    have h3 := abs_le.mp h2
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have key : ∀ {a p : ℝ} {l : Levels}, Ok a p l → (∀ e ∈ l, 0 ≤ e.1) → ∀ i : ℝ, |i| ≤ 1 →
      ∀ x : Vec 1, lift (coin.terminal 0) (fun x => (1 + i * Real.tanh (x 0)) / 2)
        ((p / 2) • (1 : Mat 1)) (oneGrid l) x = (1 + i * mean p l (x 0)) / 2 := by
    intro a p l hl h0 i hi x
    induction l generalizing a p x with
    | nil => rfl
    | cons e l ih =>
      obtain ⟨m, q⟩ := e
      have hnn : ∀ e ∈ l, 0 ≤ e.1 := fun e he => h0 e (by simp [he])
      have hmb := mean_bounded hnn q
      have hrec := recursion_lip coin_lip ((q / 2) • (1 : Mat 1)) (oneGrid_nonneg hnn)
      have h1 := tiltStep_line unitVec m 1 (sub_nonneg.mpr hl.2.2.1) (lipW_cont hrec)
        (one_line hl.2.2.2 hnn)
        (lift_bounded coin_lip (hW i hi) ((q / 2) • (1 : Mat 1)) (oneGrid_nonneg hnn)).1 (x 0)
      rw [unitVec_smul, mul_one, ← one_inc] at h1
      refine h1.trans ?_
      simp only [ih hl.2.2.2 hnn, smul_unitVec]
      have h2 := tilt_linear m (q - p) (val_lip hnn q) continuous_const
        (g := fun _ => (1 : ℝ)) (C := 1) (by simp) hmb.1 hmb.2 (1 / 2) (i / 2) (x 0)
      rw [tilt_const _ _ (val_lip hnn q)] at h2
      rw [show (fun y => (1 + i * mean q l y) / 2) = fun y => 1 / 2 * 1 + i / 2 * mean q l y from
        funext fun y => by ring, h2]
      simp only [mean]; ring
  refine isMin_of_lift _ hG 0 (fun s hs => ?_) h'
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hs
  have hb : signVal b = 1 ∨ signVal b = -1 := by cases b <;> simp [signVal]
  have hb1 : |signVal b| ≤ 1 := by rcases hb with h | h <;> rw [h] <;> simp
  have hf : (fun x : Vec 1 => Real.exp ((0 : Vec 1 → ℝ) (WithLp.toLp 2 fun _ => signVal b) +
      inner ℝ (WithLp.toLp 2 fun _ => signVal b) x - coin.terminal 0 x)) =
      fun x => (1 + signVal b * Real.tanh (x 0)) / 2 := by
    funext x
    have hin : inner ℝ (WithLp.toLp 2 fun _ => signVal b : Vec 1) x = signVal b * x 0 := by
      simp [PiLp.inner_apply, mul_comm]
    have hc := (Real.cosh_pos (x 0)).ne'
    rw [coin_terminal, Pi.zero_apply, zero_add, hin, Real.exp_sub, lcosh,
      Real.exp_log (by have := Real.cosh_pos (x 0); positivity), Real.tanh_eq_sinh_div_cosh]
    rcases hb with h | h
    · rw [h, one_mul, ← Real.cosh_add_sinh]; field_simp
    · rw [h, neg_one_mul, ← Real.cosh_sub_sinh]; field_simp; ring
  have hm0 : mean 0 l 0 = 0 := by
    have h2 := mean_odd 0 l 0
    rw [neg_zero] at h2
    linarith
  have h1 := key hl h0 (signVal b) hb1 0
  have hz : ((0 : ℝ) / 2) • (1 : Mat 1) = 0 := by simp
  rw [hz] at h1
  rw [hf, h1]
  change (1 + signVal b * mean 0 l 0) / 2 = 1 / 2
  rw [hm0]; ring

end SpinGlass.Gap
