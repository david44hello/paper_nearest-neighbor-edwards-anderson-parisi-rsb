-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.GapTilt

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass.Gap

theorem Ok.nonneg {a p : ℝ} {l : Levels} (hl : Ok a p l) (ha : 0 ≤ a) : ∀ e ∈ l, 0 ≤ e.1 := by
  revert hl ha
  revert a p
  induction l with
  | nil =>
      intro a p hl ha e he
      simp at he
  | cons e l ih =>
      rcases e with ⟨m, q⟩
      intro a p hl ha e he
      change a < m ∧ m < 1 ∧ p ≤ q ∧ Ok m q l at hl
      have hm : 0 ≤ m := le_trans ha hl.1.le
      rcases List.mem_cons.mp he with he | he
      · subst e
        exact hm
      · exact ih (a := m) (p := q) hl.2.2.2 hm e he

theorem Ok.top_le {a p : ℝ} {l : Levels} (hl : Ok a p l) : p ≤ top p l := by
  revert hl
  revert a p
  induction l with
  | nil =>
      intro a p hl
      exact le_rfl
  | cons e l ih =>
      rcases e with ⟨m, q⟩
      intro a p hl
      change a < m ∧ m < 1 ∧ p ≤ q ∧ Ok m q l at hl
      change p ≤ top q l
      exact le_trans hl.2.2.1 (ih (a := m) (p := q) hl.2.2.2)

theorem val_lip {l : Levels} (h0 : ∀ e ∈ l, 0 ≤ e.1) (p : ℝ) : Lip1 (val p l) := by
  revert h0 p
  induction l with
  | nil =>
      intro h0 p
      exact lcosh_lip
  | cons e l ih =>
      rcases e with ⟨m, q⟩
      intro h0 p
      have hm : 0 ≤ m := h0 (m, q) (by simp)
      have ht : ∀ e ∈ l, 0 ≤ e.1 :=
        fun e he => h0 e (List.mem_cons_of_mem (m, q) he)
      exact hopf_lip hm (q - p) (ih ht q)

theorem val_even (p : ℝ) (l : Levels) (x : ℝ) : val p l (-x) = val p l x := by
  revert p x
  induction l with
  | nil =>
      intro p x
      exact lcosh_even x
  | cons e l ih =>
      rcases e with ⟨m, q⟩
      intro p x
      exact hopf_even m (q - p) (ih q) x

private lemma scalar_tanh_abs_le (x : ℝ) : |Real.tanh x| ≤ 1 := by
  exact (Real.abs_tanh_lt_one x).le

private lemma scalar_tanh_continuous : Continuous Real.tanh := by
  first
  | exact Real.continuous_tanh
  | have hdiv : Continuous (fun x : ℝ => Real.sinh x / Real.cosh x) :=
      Real.continuous_sinh.div Real.continuous_cosh
        (fun x => ne_of_gt (Real.cosh_pos x))
    have heq : Real.tanh = (fun x : ℝ => Real.sinh x / Real.cosh x) := by
      funext x
      simp only [Real.tanh_eq_sinh_div_cosh]
    rw [heq]
    exact hdiv

theorem mean_bounded {l : Levels} (h0 : ∀ e ∈ l, 0 ≤ e.1) (p : ℝ) :
    Continuous (mean p l) ∧ ∀ x, |mean p l x| ≤ 1 := by
  revert h0 p
  induction l with
  | nil =>
      intro h0 p
      exact ⟨scalar_tanh_continuous, scalar_tanh_abs_le⟩
  | cons e l ih =>
      rcases e with ⟨m, q⟩
      intro h0 p
      have ht : ∀ e ∈ l, 0 ≤ e.1 :=
        fun e he => h0 e (List.mem_cons_of_mem (m, q) he)
      have hg := ih ht q
      exact tilt_bounded m (q - p) (val_lip ht q) hg.1 hg.2

theorem mean_odd (p : ℝ) (l : Levels) (x : ℝ) : mean p l (-x) = -mean p l x := by
  revert p x
  induction l with
  | nil =>
      intro p x
      exact Real.tanh_neg x
  | cons e l ih =>
      rcases e with ⟨m, q⟩
      intro p x
      exact tilt_odd m (q - p) (val_even q l) (ih q) x

private lemma scalar_unit_abs {g : ℝ → ℝ}
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) : ∀ x, |g x| ≤ 1 := by
  intro x
  rw [abs_of_nonneg (hg x).1]
  exact (hg x).2

private lemma scalar_sq_unit {g : ℝ → ℝ}
    (hg : ∀ x, |g x| ≤ 1) : ∀ x, 0 ≤ g x ^ 2 ∧ g x ^ 2 ≤ 1 := by
  intro x
  have hx := abs_le.mp (hg x)
  have h1 : 0 ≤ 1 - g x := sub_nonneg.mpr hx.2
  have h2 : 0 ≤ g x + 1 := by linarith [hx.1]
  have hm := mul_nonneg h1 h2
  exact ⟨sq_nonneg _, by nlinarith [hm]⟩

private lemma scalar_tilt_unit (m v : ℝ) {f g : ℝ → ℝ}
    (hf : Lip1 f) (hg : Continuous g) (hb : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    Continuous (tilt m v f g) ∧ ∀ x, 0 ≤ tilt m v f g x ∧ tilt m v f g x ≤ 1 := by
  have hab := scalar_unit_abs hb
  have ht := tilt_bounded m v hf hg hab
  refine ⟨ht.1, ?_⟩
  intro x
  constructor
  · have hle :=
      tilt_mono (g := fun _ : ℝ => (0 : ℝ)) (h := g) (C := 0) (D := 1)
        m v hf continuous_const (fun _ => by norm_num)
        hg hab (fun y => (hb y).1) x
    rw [tilt_const m v hf 0 x] at hle
    exact hle
  · exact (le_abs_self _).trans (ht.2 x)

theorem gam_bounded {l : Levels} (h0 : ∀ e ∈ l, 0 ≤ e.1) (p V : ℝ) :
    Continuous (gam p l V) ∧ ∀ x, 0 ≤ gam p l V x ∧ gam p l V x ≤ 1 := by
  revert h0 p V
  induction l with
  | nil =>
      intro h0 p V
      exact scalar_tilt_unit 1 (V - p) lcosh_lip
        (scalar_tanh_continuous.pow 2) (scalar_sq_unit scalar_tanh_abs_le)
  | cons e l ih =>
      rcases e with ⟨m, q⟩
      intro h0 p V
      have hm : 0 ≤ m := h0 (m, q) (by simp)
      have ht : ∀ e ∈ l, 0 ≤ e.1 :=
        fun e he => h0 e (List.mem_cons_of_mem (m, q) he)
      have hf := val_lip ht q
      have hg := mean_bounded ht q
      by_cases hV : V ≤ q
      · simp only [gam, if_pos hV]
        have hu := tilt_bounded m (q - V) hf hg.1 hg.2
        exact scalar_tilt_unit m (V - p) (hopf_lip hm (q - V) hf)
          (hu.1.pow 2) (scalar_sq_unit hu.2)
      · simp only [gam, if_neg hV]
        have hu := ih ht q V
        exact scalar_tilt_unit m (q - p) hf hu.1 hu.2

theorem gam_even (p : ℝ) (l : Levels) (V x : ℝ) : gam p l V (-x) = gam p l V x := by
  revert p V x
  induction l with
  | nil =>
      intro p V x
      refine tilt_even 1 (V - p) lcosh_even ?_ x
      intro y
      rw [Real.tanh_neg]
      ring
  | cons e l ih =>
      rcases e with ⟨m, q⟩
      intro p V x
      by_cases hV : V ≤ q
      · simp only [gam, if_pos hV]
        refine tilt_even m (V - p)
          (fun y => hopf_even m (q - V) (val_even q l) y) ?_ x
        intro y
        rw [tilt_odd m (q - V) (val_even q l) (mean_odd q l) y]
        ring
      · simp only [gam, if_neg hV]
        exact tilt_even m (q - p) (val_even q l) (ih q V) x

theorem gam_start {a p : ℝ} {l : Levels} (hl : Ok a p l) (x : ℝ) :
    gam p l p x = mean p l x ^ 2 := by
  cases l with
  | nil =>
      simp only [gam, mean, sub_self, tilt_zero_var]
  | cons e l =>
      rcases e with ⟨m, q⟩
      have hpq : p ≤ q := hl.2.2.1
      simp only [gam, if_pos hpq, sub_self, tilt_zero_var, mean]

/-- The second branch of the definition also holds at `V = q`. -/
theorem gam_cons {a p m q : ℝ} {l : Levels} (hl : Ok a p ((m, q) :: l)) {V : ℝ} (hV : q ≤ V) :
    gam p ((m, q) :: l) V = tilt m (q - p) (val q l) (gam q l V) := by
  funext x
  rcases eq_or_lt_of_le hV with hEq | hlt
  · subst V
    have hh : hopf m 0 (val q l) = val q l :=
      funext (hopf_zero_var m (val q l))
    have hg :
        (fun y => tilt m 0 (val q l) (mean q l) y ^ 2) = gam q l q := by
      funext y
      rw [tilt_zero_var, gam_start hl.2.2.2 y]
    simp only [gam, if_pos (le_refl q), sub_self]
    rw [hh, hg]
  · simp only [gam, if_neg (not_le.mpr hlt)]

private lemma scalar_tilted_square_mono {m p q V W : ℝ} {f g : ℝ → ℝ}
    (hm : 0 ≤ m) (hV : p ≤ V) (hVW : V ≤ W) (hW : W ≤ q)
    (hf : Lip1 f) (hg : Continuous g) (hb : ∀ x, |g x| ≤ 1) (x : ℝ) :
    tilt m (V - p) (hopf m (q - V) f)
        (fun y => tilt m (q - V) f g y ^ 2) x ≤
      tilt m (W - p) (hopf m (q - W) f)
        (fun y => tilt m (q - W) f g y ^ 2) x := by
  let F : ℝ → ℝ := hopf m (q - W) f
  let u : ℝ → ℝ := tilt m (q - W) f g
  have hF : Lip1 F := hopf_lip hm (q - W) hf
  have hu : Continuous u ∧ ∀ y, |u y| ≤ 1 :=
    tilt_bounded m (q - W) hf hg hb
  have hvw : 0 ≤ W - V := sub_nonneg.mpr hVW
  have hqw : 0 ≤ q - W := sub_nonneg.mpr hW
  have hvp : 0 ≤ V - p := sub_nonneg.mpr hV
  have hsum : (W - V) + (q - W) = q - V := by ring
  have hsplit_u :
      tilt m (W - V) F u = tilt m (q - V) f g := by
    simpa only [F, u, hsum] using
      (tilt_tilt (m := m) (v := W - V) (w := q - W) (f := f) (g := g)
        hm hvw hqw hf hg hb)
  have hsplit_f :
      hopf m (W - V) F = hopf m (q - V) f := by
    simpa only [F, hsum] using
      (hopf_hopf (m := m) (v := W - V) (w := q - W) hm hvw hqw hf)
  have husq : ∀ y, |u y ^ 2| ≤ 1 :=
    scalar_unit_abs (scalar_sq_unit hu.2)
  have hsplit_sq :
      tilt m (V - p) (hopf m (q - V) f)
          (tilt m (W - V) F (fun y => u y ^ 2)) =
        tilt m (W - p) F (fun y => u y ^ 2) := by
    have ht :=
      tilt_tilt (m := m) (v := V - p) (w := W - V) (f := F)
        (g := fun y => u y ^ 2) hm hvp hvw hF (hu.1.pow 2) husq
    rw [hsplit_f] at ht
    simpa only [show (V - p) + (W - V) = W - p by ring] using ht
  have huV := tilt_bounded m (q - V) hf hg hb
  have hinner := tilt_bounded m (W - V) hF (hu.1.pow 2) husq
  have hpoint :
      ∀ y, tilt m (q - V) f g y ^ 2 ≤
        tilt m (W - V) F (fun z => u z ^ 2) y := by
    intro y
    have hs := tilt_sq_le m (W - V) hF hu.1 hu.2 y
    rw [congrFun hsplit_u y] at hs
    exact hs
  calc
    tilt m (V - p) (hopf m (q - V) f)
        (fun y => tilt m (q - V) f g y ^ 2) x ≤
        tilt m (V - p) (hopf m (q - V) f)
          (tilt m (W - V) F (fun y => u y ^ 2)) x :=
      tilt_mono m (V - p) (hopf_lip hm (q - V) hf)
        (huV.1.pow 2) (scalar_unit_abs (scalar_sq_unit huV.2))
        hinner.1 hinner.2 hpoint x
    _ = tilt m (W - p) F (fun y => u y ^ 2) x :=
      congrFun hsplit_sq x

private lemma scalar_gam_nil_mono {p V W : ℝ}
    (hV : p ≤ V) (hVW : V ≤ W) (x : ℝ) :
    gam p [] V x ≤ gam p [] W x := by
  let g : ℝ → ℝ := fun y => Real.tanh y ^ 2
  have hg : Continuous g := scalar_tanh_continuous.pow 2
  have hb : ∀ y, |g y| ≤ 1 :=
    scalar_unit_abs (scalar_sq_unit scalar_tanh_abs_le)
  have hw : 0 ≤ W - V := sub_nonneg.mpr hVW
  have hinner := tilt_bounded 1 (W - V) lcosh_lip hg hb
  have hsplit :
      tilt 1 (V - p) lcosh (tilt 1 (W - V) lcosh g) =
        tilt 1 (W - p) lcosh g := by
    have ht :=
      tilt_tilt (m := 1) (v := V - p) (w := W - V) (f := lcosh) (g := g)
        (by norm_num) (sub_nonneg.mpr hV) hw lcosh_lip hg hb
    have hhop :
        hopf 1 (W - V) lcosh = fun y => lcosh y + (W - V) / 2 :=
      funext (fun y => hopf_one_lcosh hw y)
    rw [hhop] at ht
    have hcancel :
        tilt 1 (V - p) (fun y => lcosh y + (W - V) / 2)
            (tilt 1 (W - V) lcosh g) =
          tilt 1 (V - p) lcosh (tilt 1 (W - V) lcosh g) := by
      funext y
      exact tilt_add_const 1 (V - p) lcosh
        (tilt 1 (W - V) lcosh g) ((W - V) / 2) y
    rw [hcancel] at ht
    simpa only [show (V - p) + (W - V) = W - p by ring] using ht
  have hpoint : ∀ y, g y ≤ tilt 1 (W - V) lcosh g y := by
    intro y
    have hs :=
      tilt_sq_le 1 (W - V) lcosh_lip scalar_tanh_continuous scalar_tanh_abs_le y
    rw [tilt_tanh hw y] at hs
    exact hs
  change tilt 1 (V - p) lcosh g x ≤ tilt 1 (W - p) lcosh g x
  calc
    tilt 1 (V - p) lcosh g x ≤
        tilt 1 (V - p) lcosh (tilt 1 (W - V) lcosh g) x :=
      tilt_mono 1 (V - p) lcosh_lip hg hb hinner.1 hinner.2 hpoint x
    _ = tilt 1 (W - p) lcosh g x := congrFun hsplit x

theorem gam_mono {a p : ℝ} {l : Levels} (hl : Ok a p l) (h0 : ∀ e ∈ l, 0 ≤ e.1) {V W : ℝ}
    (hV : p ≤ V) (hVW : V ≤ W) (x : ℝ) : gam p l V x ≤ gam p l W x := by
  revert hl h0 hV hVW x
  revert a p V W
  induction l with
  | nil =>
      intro a p V W hl h0 hV hVW x
      exact scalar_gam_nil_mono hV hVW x
  | cons e l ih =>
      rcases e with ⟨m, q⟩
      intro a p V W hl h0 hV hVW x
      have hm : 0 ≤ m := h0 (m, q) (by simp)
      have ht : ∀ e ∈ l, 0 ≤ e.1 :=
        fun e he => h0 e (List.mem_cons_of_mem (m, q) he)
      have hOk : Ok m q l := hl.2.2.2
      have hf := val_lip ht q
      have hu := mean_bounded ht q
      have hbelow :
          ∀ S T : ℝ, p ≤ S → S ≤ T → T ≤ q →
            gam p ((m, q) :: l) S x ≤ gam p ((m, q) :: l) T x := by
        intro S T hpS hST hTq
        have hs := scalar_tilted_square_mono hm hpS hST hTq hf hu.1 hu.2 x
        simpa only [gam, if_pos (le_trans hST hTq), if_pos hTq] using hs
      by_cases hWq : W ≤ q
      · exact hbelow V W hV hVW hWq
      · have hqW : q ≤ W := by linarith
        have hafter (S : ℝ) (hqS : q ≤ S) (hSW : S ≤ W) :
            tilt m (q - p) (val q l) (gam q l S) x ≤
              tilt m (q - p) (val q l) (gam q l W) x := by
          have hs := gam_bounded ht q S
          have hw := gam_bounded ht q W
          exact tilt_mono m (q - p) hf
            hs.1 (scalar_unit_abs hs.2) hw.1 (scalar_unit_abs hw.2)
            (fun y =>
              ih (a := m) (p := q) (V := S) (W := W)
                hOk ht hqS hSW y) x
        by_cases hVq : V ≤ q
        · calc
            gam p ((m, q) :: l) V x ≤ gam p ((m, q) :: l) q x :=
              hbelow V q hV hVq le_rfl
            _ = tilt m (q - p) (val q l) (gam q l q) x :=
              congrFun (gam_cons hl (le_refl q)) x
            _ ≤ tilt m (q - p) (val q l) (gam q l W) x :=
              hafter q le_rfl hqW
            _ = gam p ((m, q) :: l) W x :=
              (congrFun (gam_cons hl hqW) x).symm
        · have hqV : q ≤ V := by linarith
          rw [gam_cons hl hqV, gam_cons hl hqW]
          exact hafter V hqV hVW

end SpinGlass.Gap
