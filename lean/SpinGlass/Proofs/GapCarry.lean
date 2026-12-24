-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.GapTail

/-! Stability of the conditional means under a change of the terminal function. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass.Gap

theorem valFrom_lip {f : ℝ → ℝ} (hf : Lip1 f) {l : Levels} (h0 : ∀ e ∈ l, 0 ≤ e.1) (p : ℝ) :
    Lip1 (valFrom f p l) := by
  induction l generalizing p with
  | nil => exact hf
  | cons e l ih =>
    exact hopf_lip (h0 e (by simp)) _ (ih (fun e' he => h0 e' (by simp [he])) _)

theorem Lip1.cont {f : ℝ → ℝ} (hf : Lip1 f) : Continuous f :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
    simpa [Real.dist_eq] using hf x y).continuous

theorem exp_int_pos {f : ℝ → ℝ} (hf : Lip1 f) (m v x : ℝ) :
    0 < ∫ z, Real.exp (m * f (x + z)) ∂gaussianReal 0 v.toNNReal :=
  integral_exp_pos (hf.integrable_exp m v x)

/-- A step is monotone up to a factor of the exponentials. -/
theorem hopf_close {f f' : ℝ → ℝ} (hf : Lip1 f) (hf' : Lip1 f') {D m : ℝ} (hm : 0 < m) (v : ℝ)
    (hD : ∀ x, |f x - f' x| ≤ D) (x : ℝ) : |hopf m v f x - hopf m v f' x| ≤ D := by
  have key : ∀ {g g' : ℝ → ℝ}, Lip1 g → Lip1 g' → (∀ x, g x ≤ g' x + D) →
      hopf m v g x ≤ hopf m v g' x + D := fun {g g'} hg hg' h => by
    have h1 : Real.exp (m * hopf m v g x) ≤ Real.exp (m * (hopf m v g' x + D)) := by
      rw [exp_hopf hm.ne' v hg, mul_add, Real.exp_add, exp_hopf hm.ne' v hg',
        ← integral_mul_const]
      refine integral_mono (hg.integrable_exp m v x) ((hg'.integrable_exp m v x).mul_const _)
        fun z => ?_
      simp only
      rw [← Real.exp_add, Real.exp_le_exp, ← mul_add]
      exact mul_le_mul_of_nonneg_left (h _) hm.le
    exact le_of_mul_le_mul_left (Real.exp_le_exp.mp h1) hm
  have h1 := key hf hf' fun x => by linarith [(abs_le.mp (hD x)).2]
  have h2 := key hf' hf fun x => by linarith [(abs_le.mp (hD x)).1]
  rw [abs_le]; constructor <;> linarith

theorem valFrom_close {f f' : ℝ → ℝ} (hf : Lip1 f) (hf' : Lip1 f') {D : ℝ}
    (hD : ∀ x, |f x - f' x| ≤ D) {a p : ℝ} {l : Levels} (hl : Ok a p l) (ha : 0 ≤ a) (x : ℝ) :
    |valFrom f p l x - valFrom f' p l x| ≤ D := by
  induction l generalizing a p x with
  | nil => exact hD x
  | cons e l ih =>
    have hm : 0 < e.1 := ha.trans_lt hl.1
    have h0 := hl.2.2.2.nonneg hm.le
    exact hopf_close (valFrom_lip hf h0 _) (valFrom_lip hf' h0 _) hm _
      (fun y => ih hl.2.2.2 hm.le y) x

theorem carry_nonneg {f : ℝ → ℝ} (hf : Lip1 f) {l : Levels} (h0 : ∀ e ∈ l, 0 ≤ e.1) (p : ℝ)
    {g : ℝ → ℝ} (hg : Continuous g) {C : ℝ} (hg0 : ∀ x, 0 ≤ g x) (hb : ∀ x, g x ≤ C) (x : ℝ) :
    0 ≤ carry f p l g x := by
  have hC : 0 ≤ C := (hg0 0).trans (hb 0)
  have h1 := carry_mono hf h0 p continuous_const hg (C := C) (g := fun _ => 0)
    (fun _ => by simpa using hC) (fun y => by rw [abs_of_nonneg (hg0 y)]; exact hb y) hg0 x
  have h2 := carry_affine hf h0 p (g := fun _ => (0 : ℝ)) continuous_const (C := 0) (by simp) 0 0 x
  simp only [zero_mul, sub_zero] at h2
  rwa [h2] at h1

theorem carry_ratio {f f' : ℝ → ℝ} (hf : Lip1 f) (hf' : Lip1 f') {D : ℝ}
    (hD : ∀ x, |f x - f' x| ≤ D) {a p : ℝ} {l : Levels} (hl : Ok a p l) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    {g : ℝ → ℝ} (hg : Continuous g) {C : ℝ} (h0 : ∀ x, 0 ≤ g x) (hb : ∀ x, g x ≤ C) (x : ℝ) :
    Real.exp (a * valFrom f' p l x) * carry f' p l g x ≤
      Real.exp ((2 - a) * D) * (Real.exp (a * valFrom f p l x) * carry f p l g x) := by
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have hC : 0 ≤ C := (h0 0).trans (hb 0)
  induction l generalizing a p x with
  | nil =>
    simp only [valFrom, carry]
    rw [← mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (h0 x)
    have h1 := (abs_le.mp (hD x)).1
    nlinarith
  | cons e l ih =>
    obtain ⟨m, q⟩ := e
    obtain ⟨h1, h2, h3, h4⟩ := hl
    have hm : 0 < m := ha.trans_lt h1
    have hnn := h4.nonneg hm.le
    have hF := valFrom_lip hf hnn q
    have hF' := valFrom_lip hf' hnn q
    have hbd : ∀ y, |g y| ≤ C := fun y => by rw [abs_of_nonneg (h0 y)]; exact hb y
    have hc := carry_bounded hf hnn q hg hbd
    have hc' := carry_bounded hf' hnn q hg hbd
    -- the numerator of a tilted mean
    have hnum : ∀ {F c : ℝ → ℝ}, Lip1 F → Real.exp (m * hopf m (q - p) F x) *
        tilt m (q - p) F c x = ∫ z, Real.exp (m * F (x + z)) * c (x + z)
          ∂gaussianReal 0 (q - p).toNNReal := fun {F c} hF => by
      rw [tilt, exp_hopf hm.ne' _ hF, ← mul_assoc, mul_inv_cancel₀ (exp_int_pos hF _ _ _).ne',
        one_mul]
    have hint : ∀ {F c : ℝ → ℝ}, Lip1 F → Continuous c → (∀ y, |c y| ≤ C) →
        Integrable (fun z => Real.exp (m * F (x + z)) * c (x + z))
          (gaussianReal 0 (q - p).toNNReal) := fun {F c} hF hc hcb =>
      (hF.integrable_exp m (q - p) x).mul_bdd (c := C)
        (hc.comp (continuous_const.add continuous_id)).aestronglyMeasurable
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hcb _)
    have key : Real.exp (m * hopf m (q - p) (valFrom f' q l) x) *
        tilt m (q - p) (valFrom f' q l) (carry f' q l g) x ≤
        Real.exp ((2 - m) * D) * (Real.exp (m * hopf m (q - p) (valFrom f q l) x) *
          tilt m (q - p) (valFrom f q l) (carry f q l g) x) := by
      rw [hnum hF', hnum hF, ← integral_const_mul]
      exact integral_mono (hint hF' hc'.1 hc'.2) ((hint hF hc.1 hc.2).const_mul _)
        fun z => ih h4 hm.le h2.le (x + z)
    have hU := valFrom_close hf hf' hD (l := (m, q) :: l) ⟨h1, h2, h3, h4⟩ ha x
    simp only [valFrom] at hU
    simp only [valFrom, carry]
    set U := hopf m (q - p) (valFrom f q l) x
    set U' := hopf m (q - p) (valFrom f' q l) x
    set T := tilt m (q - p) (valFrom f q l) (carry f q l g) x
    set T' := tilt m (q - p) (valFrom f' q l) (carry f' q l g) x
    have hT : 0 ≤ T := carry_nonneg hf (l := (m, q) :: l)
      (fun e he => by
        rcases List.mem_cons.mp he with h5 | h5
        · rw [h5]; exact hm.le
        · exact hnn e h5) p hg h0 hb x
    calc Real.exp (a * U') * T' = Real.exp (-((m - a) * U')) * (Real.exp (m * U') * T') := by
          rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ Real.exp (-((m - a) * U')) * (Real.exp ((2 - m) * D) * (Real.exp (m * U) * T)) :=
          mul_le_mul_of_nonneg_left key (Real.exp_pos _).le
      _ = Real.exp (-((m - a) * U') + (2 - m) * D + m * U) * T := by
          rw [Real.exp_add, Real.exp_add]; ring
      _ ≤ Real.exp ((2 - a) * D + a * U) * T := by
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hT
          have h5 := (abs_le.mp hU).2
          have h6 := mul_le_mul_of_nonneg_left h5 (sub_nonneg.mpr h1.le)
          linarith
      _ = Real.exp ((2 - a) * D) * (Real.exp (a * U) * T) := by rw [Real.exp_add]; ring

theorem carry_close {f f' : ℝ → ℝ} (hf : Lip1 f) (hf' : Lip1 f') {D : ℝ}
    (hD : ∀ x, |f x - f' x| ≤ D) {l : Levels} (hl : Ok 0 0 l)
    {g : ℝ → ℝ} (hg : Continuous g) (h0 : ∀ x, 0 ≤ g x) (hb : ∀ x, g x ≤ 1) :
    |carry f' 0 l g 0 - carry f 0 l g 0| ≤ Real.exp (2 * D) - 1 := by
  have hnn := hl.nonneg le_rfl
  have h1 := carry_ratio hf hf' hD hl le_rfl zero_le_one hg h0 hb 0
  have h2 := carry_ratio hf' hf (fun x => by rw [abs_sub_comm]; exact hD x) hl le_rfl zero_le_one
    hg h0 hb 0
  simp only [zero_mul, Real.exp_zero, one_mul, sub_zero] at h1 h2
  have hle : ∀ {F : ℝ → ℝ}, Lip1 F → carry F 0 l g 0 ≤ 1 := fun hF =>
    (abs_le.mp ((carry_bounded hF hnn 0 hg (C := 1) fun y => by
      rw [abs_of_nonneg (h0 y)]; exact hb y).2 0)).2
  have h3 := hle hf
  have h4 := hle hf'
  have h5 : 1 ≤ Real.exp (2 * D) :=
    Real.one_le_exp (mul_nonneg zero_le_two ((abs_nonneg _).trans (hD 0)))
  rw [abs_le]
  constructor <;> nlinarith

end SpinGlass.Gap
