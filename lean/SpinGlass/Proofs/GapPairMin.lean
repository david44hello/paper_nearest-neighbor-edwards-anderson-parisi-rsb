-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.GapPairMean
public import SpinGlass.Proofs.GapMin
public import SpinGlass.Proofs.GapLawFacts

/-! Field zero is a minimizer for two spins on the path of (5.2). -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass.Gap

theorem lift_bounded {k : ℕ} {R C : ℝ} {f : Vec k → ℝ} (hf : LipW R f) {g : Vec k → ℝ}
    (hg : Continuous g ∧ ∀ x, ‖g x‖ ≤ C) (P : Mat k) {G : Grid k} (hG : ∀ e ∈ G, 0 ≤ e.1) :
    Continuous (lift f g P G) ∧ ∀ x, ‖lift f g P G x‖ ≤ C := by
  induction G generalizing P with
  | nil => exact hg
  | cons e l ih =>
    have h1 : ∀ e' ∈ l, 0 ≤ e'.1 := fun e' he => hG e' (by simp [he])
    exact tiltStep_bounded _ (recursion_lip hf _ h1) (ih _ h1).1 (ih _ h1).2

private theorem prob_bounded (i j : ℝ) : ∃ C : ℝ, Continuous (fun x : Vec 2 =>
    (1 + i * Real.tanh (x 0)) * (1 + j * Real.tanh (x 1)) / 4) ∧
    ∀ x : Vec 2, ‖(1 + i * Real.tanh (x 0)) * (1 + j * Real.tanh (x 1)) / 4‖ ≤ C := by
  have h0 : Continuous fun x : Vec 2 => Real.tanh (x 0) := tanh_continuous.comp (by fun_prop)
  have h1 : Continuous fun x : Vec 2 => Real.tanh (x 1) := tanh_continuous.comp (by fun_prop)
  have hb : ∀ e y : ℝ, |1 + e * Real.tanh y| ≤ 1 + |e| := fun e y => by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one, abs_mul]
    have := mul_le_mul_of_nonneg_left (Real.abs_tanh_lt_one y).le (abs_nonneg e)
    linarith
  refine ⟨(1 + |i|) * (1 + |j|), by fun_prop, fun x => ?_⟩
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have h2 := mul_le_mul (hb i (x 0)) (hb j (x 1)) (abs_nonneg _) (by positivity)
  have h3 : 0 ≤ |1 + i * Real.tanh (x 0)| * |1 + j * Real.tanh (x 1)| := by positivity
  linarith

/-- Tilted means of affine combinations. -/
theorem tilt_comb {m v : ℝ} {f g h : ℝ → ℝ} (hf : Lip1 f) (hg : Continuous g)
    (hgb : ∀ x, |g x| ≤ 1) (hh : Continuous h) (hhb : ∀ x, |h x| ≤ 1) (i j x : ℝ) :
    tilt m v f (fun y => (1 + i * g y + j * h y) / 4) x =
      (1 + i * tilt m v f g x + j * tilt m v f h x) / 4 := by
  have h1 := tilt_linear m v hf (g := fun y => i * g y + j * h y) (h := fun _ => (1 : ℝ))
    (C := |i| + |j|) (D := 1) (by fun_prop) (fun y => by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have h2 := mul_le_mul_of_nonneg_left (hgb y) (abs_nonneg i)
      have h3 := mul_le_mul_of_nonneg_left (hhb y) (abs_nonneg j)
      linarith) continuous_const (by simp) (1 / 4) (1 / 4) x
  rw [tilt_const m v hf, tilt_linear m v hf hg hgb hh hhb] at h1
  rw [show (fun y => (1 + i * g y + j * h y) / 4) =
    fun y => 1 / 4 * (i * g y + j * h y) + 1 / 4 * 1 from funext fun y => by ring, h1]
  ring

/-- One separate step for a product of two affine functions. -/
private theorem sep_prod {m v R : ℝ} (hv : 0 ≤ v) {F : Vec 2 → ℝ} {f g : ℝ → ℝ} (hf : Lip1 f)
    (hFf : ∀ y, F y = f (y 0) + f (y 1)) (hg : Continuous g) (hgb : ∀ y, |g y| ≤ 1)
    {G : Vec 2 → ℝ} {i j : ℝ} (hG : ∀ y, G y = (1 + i * g (y 0)) * (1 + j * g (y 1)) / 4)
    (x : Vec 2) : tiltStep m (v • (1 : Mat 2)) F G x =
      (1 + i * tilt m v f g (x 0)) * (1 + j * tilt m v f g (x 1)) / 4 := by
  have h1 := tiltStep_plane m hv hf hFf (G := G) (g₀ := fun y => (1 + i * g y + 0 * g y) / 4)
    (g₁ := fun y => 4 * ((1 + j * g y + 0 * g y) / 4)) (by fun_prop) (by fun_prop)
    (fun y => by rw [hG y]; ring) x
  have h2 := tilt_comb (m := m) (v := v) hf hg hgb hg hgb i 0 (x 0)
  have h3 := tilt_linear m v hf (g := fun y => (1 + j * g y + 0 * g y) / 4)
    (h := fun _ => (0 : ℝ)) (C := 1 + |j|) (D := 0) (by fun_prop) (fun y => by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), zero_mul, add_zero]
      have h4 := abs_add_le 1 (j * g y)
      rw [abs_one, abs_mul] at h4
      have h5 := mul_le_mul_of_nonneg_left (hgb y) (abs_nonneg j)
      have h6 := abs_nonneg (1 + j * g y)
      linarith) continuous_const (by simp) 4 0 (x 1)
  rw [tilt_comb hf hg hgb hg hgb j 0 (x 1)] at h3
  simp only [zero_mul, add_zero, mul_zero] at h1 h2 h3
  rw [h1, h2, h3]
  ring

/-- The mean of a conditional spin probability after the split. -/
theorem sep_lift {a p : ℝ} {l : Levels} (hl : Ok a p l) (ha : 0 ≤ a) (σ V i j : ℝ) (x : Vec 2) :
    lift twoL (fun x => (1 + i * Real.tanh (x 0)) * (1 + j * Real.tanh (x 1)) / 4)
      (sym2 (p / 2) (σ * (V / 2))) (sepGrid σ V l) x =
      (1 + i * mean p l (x 0)) * (1 + j * mean p l (x 1)) / 4 := by
  induction l generalizing a p x with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨m, q⟩ := e
    have hm : 0 < m := ha.trans_lt hl.1
    have hnn := hl.2.2.2.nonneg hm.le
    have hmb := mean_bounded hnn q
    simp only [sepGrid, lift]
    rw [inc_plane]
    exact sep_prod (R := 1) (sub_nonneg.mpr hl.2.2.1) (val_lip hnn q)
      (fun y => sep_recursion hl.2.2.2 hm.le σ V y) hmb.1 hmb.2
      (fun y => ih hl.2.2.2 hm.le y) x

theorem pair_lift {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {a p : ℝ} {l : Levels} (hl : Ok a p l)
    (ha : 0 ≤ a) {V : ℝ} (hV : p ≤ V) (i j x : ℝ) :
    lift twoL (fun x => (1 + i * Real.tanh (x 0)) * (1 + j * Real.tanh (x 1)) / 4)
      (sym2 (p / 2) (σ * (p / 2))) (pairGrid σ V l) (x • dir σ) =
      (1 + (i + σ * j) * mean p l x + i * j * σ * gam p l V x) / 4 := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨C, hC⟩ := prob_bounded i j
  -- products of affine functions of an odd function, on the line
  have hprod : ∀ (g : ℝ → ℝ), (∀ x, g (-x) = -g x) → ∀ y : ℝ,
      (1 + i * g ((y • dir σ) 0)) * (1 + j * g ((y • dir σ) 1)) / 4 =
        (1 + (i + σ * j) * g y + i * j * σ * g y ^ 2) / 4 := fun g hg y => by
    rw [(dir_apply σ y).1, (dir_apply σ y).2, odd_sign hg hσ]; ring
  have hsq : ∀ {g : ℝ → ℝ}, (∀ y, |g y| ≤ 1) → ∀ y, |g y ^ 2| ≤ 1 := fun {g} hg y => by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hg y)
  induction l generalizing a p x with
  | nil =>
    have ht : ∀ y, |Real.tanh y| ≤ 1 := fun y => (Real.abs_tanh_lt_one y).le
    simp only [pairGrid, Grid.recursion, lift, mean, gam]
    rw [inc_line hσ, tiltStep_line (dir σ) (1 / 2) 2 (sub_nonneg.mpr hV) (lipW_cont twoL_lip)
      (f := lcosh) (fun y => ?_) hC.1 x, show (1 : ℝ) / 2 * 2 = 1 by norm_num]
    · simp only [hprod Real.tanh Real.tanh_neg]
      rw [tilt_comb (h := fun y => Real.tanh y ^ 2) lcosh_lip tanh_continuous ht
          (tanh_continuous.pow 2) (hsq ht),
        tilt_tanh (sub_nonneg.mpr hV)]
    · rw [twoL, (dir_apply σ y).1, (dir_apply σ y).2, even_sign lcosh_even hσ]; ring
  | cons e l ih =>
    obtain ⟨m, q⟩ := e
    have hm : 0 < m := ha.trans_lt hl.1
    have hnn := hl.2.2.2.nonneg hm.le
    have hΦ := val_lip hnn q
    have hmb := mean_bounded hnn q
    have hm2 : m / 2 * 2 = m := by ring
    by_cases hVq : V ≤ q
    · have hrec := recursion_lip twoL_lip (sym2 (q / 2) (σ * (V / 2)))
        (sepGrid_nonneg (σ := σ) (V := V) hnn)
      have hlb := lift_bounded twoL_lip hC (sym2 (q / 2) (σ * (V / 2)))
        (sepGrid_nonneg (σ := σ) (V := V) hnn)
      have hu := tilt_bounded m (q - V) hΦ hmb.1 hmb.2
      have hodd := tilt_odd m (q - V) (val_even q l) (mean_odd q l)
      have hin := fun y : Vec 2 => sep_prod (R := 1) (m := m) (sub_nonneg.mpr hVq) hΦ
        (fun y => sep_recursion hl.2.2.2 hm.le σ V y) hmb.1 hmb.2
        (fun y => sep_lift hl.2.2.2 hm.le σ V i j y) y
      simp only [pairGrid, ite_eq_left hVq, Grid.recursion, lift]
      rw [inc_line hσ, inc_plane, tiltStep_line (dir σ) (m / 2) 2 (sub_nonneg.mpr hV)
        (lipW_cont (logStep_lip hm.le _ hrec)) (f := hopf m (q - V) (val q l))
        (fun y => (first_sep hσ hl.2.2.2 hm hVq y).1)
        (tiltStep_bounded _ hrec hlb.1 hlb.2).1 x, hm2]
      simp only [hin, hprod _ hodd]
      rw [tilt_comb (h := fun y => tilt m (q - V) (val q l) (mean q l) y ^ 2)
        (hopf_lip hm.le (q - V) hΦ) hu.1 hu.2 (hu.1.pow 2) (hsq hu.2),
        tilt_tilt hm.le (sub_nonneg.mpr hV) (sub_nonneg.mpr hVq) hΦ hmb.1 hmb.2,
        show V - p + (q - V) = q - p by ring]
      simp only [mean, gam, ite_eq_left hVq]
    · have hq : q ≤ V := (not_le.mp hVq).le
      have hgb := gam_bounded hnn q V
      simp only [pairGrid, ite_eq_right hVq, Grid.recursion, lift]
      set c := max (V - top q l) 0
      rw [inc_line hσ, tiltStep_line (dir σ) (m / 2) 2 (sub_nonneg.mpr hl.2.2.1)
        (lipW_cont (recursion_lip twoL_lip _ (pairGrid_nonneg hnn)))
        (f := fun y => val q l y + c / 2) (fun y => ?_)
        (lift_bounded twoL_lip hC _ (pairGrid_nonneg hnn)).1 x, hm2, tilt_add_const]
      · simp only [ih hl.2.2.2 hm.le hq]
        rw [tilt_comb hΦ hmb.1 hmb.2 hgb.1 fun y => by
          rw [abs_of_nonneg (hgb.2 y).1]; exact (hgb.2 y).2]
        simp only [mean, gam, ite_eq_right hVq]
      · rw [pair_recursion hσ hl.2.2.2 hm.le hq y]; ring

theorem pair_min {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {l : Levels} (hl : Ok 0 0 l) {V : ℝ}
    (hV : 0 ≤ V) (hG : (pairGrid σ V l).Valid) (hθ : gam 0 l V 0 < 1) (h' : Vec 2 → ℝ) :
    (pairLaw (σ * gam 0 l V 0)).objective (pairGrid σ V l) 0 ≤
      (pairLaw (σ * gam 0 l V 0)).objective (pairGrid σ V l) h' := by
  have h0 := (gam_bounded (hl.nonneg le_rfl) 0 V).2 0
  have hv : |σ * gam 0 l V 0| < 1 := by
    rcases hσ with rfl | rfl <;> simpa [abs_of_nonneg h0.1] using hθ
  refine isMin_of_lift _ hG 0 (fun s hs => ?_) h'
  have hf : (fun x : Vec 2 => Real.exp ((0 : Vec 2 → ℝ) s + inner ℝ s x -
      (pairLaw (σ * gam 0 l V 0)).terminal 0 x)) =
      fun x => (1 + s 0 * Real.tanh (x 0)) * (1 + s 1 * Real.tanh (x 1)) / 4 :=
    funext fun x => pairLaw_prob hv hs x
  rw [hf, pairLaw_terminal hv]
  have h1 := pair_lift hσ hl le_rfl hV (s 0) (s 1) 0
  have hz : sym2 (0 / 2) (σ * (0 / 2)) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sym2]
  have hm0 : mean 0 l 0 = 0 := by
    have h2 := mean_odd 0 l 0
    rw [neg_zero] at h2
    linarith
  rw [zero_smul, hz, hm0] at h1
  rw [h1]
  change _ = pairWeight (σ * gam 0 l V 0) s
  rw [pairWeight, clip_eq hv.le]
  ring

end SpinGlass.Gap
