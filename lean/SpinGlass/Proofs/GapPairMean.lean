-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.GapPairVal

/-! The conditional means of two spins on the path of (5.2). -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass.Gap

theorem tanh_continuous : Continuous Real.tanh := by
  rw [show Real.tanh = fun y => Real.sinh y / Real.cosh y from funext Real.tanh_eq_sinh_div_cosh]
  exact Real.continuous_sinh.div Real.continuous_cosh fun y => (Real.cosh_pos y).ne'

theorem twoT_bounded : Continuous twoT ∧ ∀ x, ‖twoT x‖ ≤ Real.sqrt 2 := by
  constructor
  · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact tanh_continuous.comp (by fun_prop)
    · exact tanh_continuous.comp (by fun_prop)
  · intro x
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    have h : ∀ y, |Real.tanh y| ^ 2 ≤ 1 := fun y =>
      pow_le_one₀ (abs_nonneg _) (Real.abs_tanh_lt_one y).le
    simp only [Fin.sum_univ_two, twoT, Real.norm_eq_abs]
    have h0 := h (x 0)
    have h1 := h (x 1)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith

theorem condMean_bounded {k : ℕ} {R C : ℝ} {f : Vec k → ℝ} (hf : LipW R f) {g : Vec k → Vec k}
    (hg : Continuous g ∧ ∀ x, ‖g x‖ ≤ C) (P : Mat k) {G : Grid k} (hG : ∀ e ∈ G, 0 ≤ e.1) :
    Continuous (Grid.condMean f g P G) ∧ ∀ x, ‖Grid.condMean f g P G x‖ ≤ C := by
  induction G generalizing P with
  | nil => exact hg
  | cons e l ih =>
    have h1 : ∀ e' ∈ l, 0 ≤ e'.1 := fun e' he => hG e' (by simp [he])
    exact tiltStep_bounded _ (recursion_lip hf _ h1) (ih _ h1).1 (ih _ h1).2

/-- Coordinates of a tilted mean. -/
theorem tilt_coord {k : ℕ} {R C : ℝ} {F : Vec k → ℝ} (hF : LipW R F) {G : Vec k → Vec k}
    (hG : Continuous G ∧ ∀ x, ‖G x‖ ≤ C) (m : ℝ) (Q : Mat k) (x : Vec k) (i : Fin k) :
    (tiltStep m Q F G x) i = tiltStep m Q F (fun y => (G y) i) x :=
  tiltStep_clm (EuclideanSpace.proj i : Vec k →L[ℝ] ℝ) hF hG.1 hG.2 m Q x

/-- One separate step, for the two coordinates. -/
theorem sep_step {m v R C : ℝ} (hv : 0 ≤ v) {F : Vec 2 → ℝ} {f g : ℝ → ℝ} (hf : Lip1 f)
    (hF : LipW R F) (hFf : ∀ y, F y = f (y 0) + f (y 1)) {G : Vec 2 → Vec 2}
    (hG : Continuous G ∧ ∀ x, ‖G x‖ ≤ C) (hg : Continuous g)
    (hGg : ∀ y, G y = WithLp.toLp 2 ![g (y 0), g (y 1)]) (x : Vec 2) :
    tiltStep m (v • (1 : Mat 2)) F G x = WithLp.toLp 2 ![tilt m v f g (x 0), tilt m v f g (x 1)] := by
  ext i
  rw [tilt_coord hF hG]
  fin_cases i
  · have h := tiltStep_plane m hv hf hFf (G := fun y => (G y) 0) (g₀ := g) (g₁ := fun _ => 1) hg
      continuous_const (fun y => by rw [hGg y]; simp) x
    rw [tilt_const _ _ hf, mul_one] at h
    exact h
  · have h := tiltStep_plane m hv hf hFf (G := fun y => (G y) 1) (g₀ := fun _ => 1) (g₁ := g)
      continuous_const hg (fun y => by rw [hGg y]; simp) x
    rw [tilt_const _ _ hf, one_mul] at h
    exact h

/-- One shared step. -/
theorem line_step {σ m v R C D : ℝ} (hv : 0 ≤ v) {F : Vec 2 → ℝ} {f g : ℝ → ℝ} (hf : Lip1 f)
    (hF : LipW R F) (hFf : ∀ y : ℝ, F (y • dir σ) = 2 * f y) {G : Vec 2 → Vec 2}
    (hG : Continuous G ∧ ∀ x, ‖G x‖ ≤ C) (hg : Continuous g) (hgb : ∀ y, |g y| ≤ D)
    (hGg : ∀ y : ℝ, G (y • dir σ) = g y • dir σ) (x : ℝ) :
    tiltStep m (v • outer (dir σ) (dir σ)) F G (x • dir σ) = tilt (m * 2) v f g x • dir σ := by
  ext i
  rw [tilt_coord hF hG]
  have h := tiltStep_line (dir σ) m 2 hv (lipW_cont hF) hFf (G := fun y => (G y) i)
    ((EuclideanSpace.proj i : Vec 2 →L[ℝ] ℝ).continuous.comp hG.1) x
  have h1 : (fun y : ℝ => (G (y • dir σ)) i) = fun y => (dir σ) i * g y + 0 * g y :=
    funext fun y => by rw [hGg y]; simp [mul_comm]
  rw [h1, tilt_linear _ _ hf hg hgb hg hgb] at h
  refine h.trans ?_
  simp [mul_comm]

theorem sep_condMean {a p : ℝ} {l : Levels} (hl : Ok a p l) (ha : 0 ≤ a) (σ V : ℝ) (x : Vec 2) :
    Grid.condMean twoL twoT (sym2 (p / 2) (σ * (V / 2))) (sepGrid σ V l) x =
      WithLp.toLp 2 ![mean p l (x 0), mean p l (x 1)] := by
  induction l generalizing a p x with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨m, q⟩ := e
    have hm : 0 < m := ha.trans_lt hl.1
    have hnn := hl.2.2.2.nonneg hm.le
    simp only [sepGrid, Grid.condMean]
    rw [inc_plane]
    exact sep_step (sub_nonneg.mpr hl.2.2.1) (val_lip hnn q)
      (recursion_lip twoL_lip _ (sepGrid_nonneg hnn))
      (fun y => sep_recursion hl.2.2.2 hm.le σ V y)
      (condMean_bounded twoL_lip twoT_bounded _ (sepGrid_nonneg hnn)) (mean_bounded hnn q).1
      (fun y => ih hl.2.2.2 hm.le y) x

/-- A vector with entries `g x₀`, `g x₁` on the line, for an odd function. -/
theorem odd_vec {g : ℝ → ℝ} (hg : ∀ x, g (-x) = -g x) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (y : ℝ) :
    (WithLp.toLp 2 ![g ((y • dir σ) 0), g ((y • dir σ) 1)] : Vec 2) = g y • dir σ := by
  rw [(dir_apply σ y).1, (dir_apply σ y).2, odd_sign hg hσ]
  ext i
  fin_cases i <;> simp [dir, mul_comm]

/-- The recursion and the conditional mean of the first separate step, on the line. -/
theorem first_sep {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {m q : ℝ} {l : Levels} (hl : Ok m q l)
    (hm : 0 < m) {V : ℝ} (hVq : V ≤ q) (y : ℝ) :
    logStep m ((q - V) • (1 : Mat 2))
      (Grid.recursion twoL (sym2 (q / 2) (σ * (V / 2))) (sepGrid σ V l)) (y • dir σ) =
        2 * hopf m (q - V) (val q l) y ∧
    tiltStep m ((q - V) • (1 : Mat 2))
      (Grid.recursion twoL (sym2 (q / 2) (σ * (V / 2))) (sepGrid σ V l))
      (Grid.condMean twoL twoT (sym2 (q / 2) (σ * (V / 2))) (sepGrid σ V l)) (y • dir σ) =
        tilt m (q - V) (val q l) (mean q l) y • dir σ := by
  have hnn := hl.nonneg hm.le
  have hΦ := val_lip hnn q
  constructor
  · rw [logStep_plane hm (sub_nonneg.mpr hVq) hΦ (fun z => sep_recursion hl hm.le σ V z),
      (dir_apply σ y).1, (dir_apply σ y).2, even_sign (hopf_even m (q - V) (val_even q l)) hσ]
    ring
  · rw [sep_step (sub_nonneg.mpr hVq) hΦ (recursion_lip twoL_lip _ (sepGrid_nonneg hnn))
      (fun y => sep_recursion hl hm.le σ V y)
      (condMean_bounded twoL_lip twoT_bounded _ (sepGrid_nonneg hnn)) (mean_bounded hnn q).1
      (fun y => sep_condMean hl hm.le σ V y)]
    exact odd_vec (tilt_odd m (q - V) (val_even q l) (mean_odd q l)) hσ y

theorem pair_condMean {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {a p : ℝ} {l : Levels} (hl : Ok a p l)
    (ha : 0 ≤ a) {V : ℝ} (hV : p ≤ V) (x : ℝ) :
    Grid.condMean twoL twoT (sym2 (p / 2) (σ * (p / 2))) (pairGrid σ V l) (x • dir σ) =
      mean p l x • dir σ := by
  induction l generalizing a p x with
  | nil =>
    simp only [pairGrid, Grid.recursion, Grid.condMean, mean]
    rw [inc_line hσ, line_step (sub_nonneg.mpr hV) lcosh_lip twoL_lip (fun y => ?_) twoT_bounded
      tanh_continuous (fun y => (Real.abs_tanh_lt_one y).le) (fun y => ?_) x,
      show (1 : ℝ) / 2 * 2 = 1 by norm_num, tilt_tanh (sub_nonneg.mpr hV)]
    · rw [twoL, (dir_apply σ y).1, (dir_apply σ y).2, even_sign lcosh_even hσ]; ring
    · exact odd_vec Real.tanh_neg hσ y
  | cons e l ih =>
    obtain ⟨m, q⟩ := e
    have hm : 0 < m := ha.trans_lt hl.1
    have hnn := hl.2.2.2.nonneg hm.le
    have hΦ := val_lip hnn q
    have hmb := mean_bounded hnn q
    have hm2 : m / 2 * 2 = m := by ring
    by_cases hVq : V ≤ q
    · have hs := fun y => first_sep hσ hl.2.2.2 hm hVq y
      have hrec := recursion_lip twoL_lip (sym2 (q / 2) (σ * (V / 2)))
        (sepGrid_nonneg (σ := σ) (V := V) hnn)
      have hcm := condMean_bounded twoL_lip twoT_bounded (sym2 (q / 2) (σ * (V / 2)))
        (sepGrid_nonneg (σ := σ) (V := V) hnn)
      have hu := tilt_bounded m (q - V) hΦ hmb.1 hmb.2
      simp only [pairGrid, ite_eq_left hVq, Grid.recursion, Grid.condMean]
      rw [inc_line hσ, inc_plane, line_step (sub_nonneg.mpr hV) (hopf_lip hm.le (q - V) hΦ)
        (logStep_lip hm.le _ hrec) (fun y => (hs y).1) (tiltStep_bounded _ hrec hcm.1 hcm.2)
        hu.1 hu.2 (fun y => (hs y).2) x, hm2,
        tilt_tilt hm.le (sub_nonneg.mpr hV) (sub_nonneg.mpr hVq) hΦ hmb.1 hmb.2,
        show V - p + (q - V) = q - p by ring]
      rfl
    · have hq : q ≤ V := (not_le.mp hVq).le
      simp only [pairGrid, ite_eq_right hVq, Grid.recursion, Grid.condMean]
      set c := max (V - top q l) 0
      have hf : Lip1 fun y => val q l y + c / 2 := fun y z => by simpa using hΦ y z
      rw [inc_line hσ, line_step (sub_nonneg.mpr hl.2.2.1) hf
        (recursion_lip twoL_lip _ (pairGrid_nonneg hnn)) (fun y => ?_)
        (condMean_bounded twoL_lip twoT_bounded _ (pairGrid_nonneg hnn)) hmb.1 hmb.2
        (fun y => ih hl.2.2.2 hm.le hq y) x, hm2, tilt_add_const]
      · rfl
      · rw [pair_recursion hσ hl.2.2.2 hm.le hq y]; ring

end SpinGlass.Gap
