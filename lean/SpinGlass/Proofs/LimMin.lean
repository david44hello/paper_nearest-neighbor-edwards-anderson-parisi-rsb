-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimStep

/-! Existence of a minimizing field, and its uniqueness up to a constant. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass.FiniteLaw
variable {k : ℕ} (ν : FiniteLaw k) {a : ℕ → ℝ} {L : ℕ}

private lemma climb_lip_aux {R : ℝ}
    (ha : ∀ m < L, 0 ≤ a m) (Q : ℕ → Mat k) {f : Vec k → ℝ}
    (hf : LipW R f) (n m : ℕ) (hnm : m + n ≤ L) :
    LipW R (climb a Q f n m) := by
  induction n generalizing m with
  | zero =>
      exact hf
  | succ n ih =>
      exact logStep_lip (ha m (by omega)) (Q m)
        (ih (m + 1) (by omega))

private lemma exp_sum_pos_aux (h : Vec k → ℝ) (x : Vec k) :
    0 < ∑ s ∈ ν.supp, Real.exp (h s + inner ℝ s x) := by
  exact Finset.sum_pos (fun s _ => Real.exp_pos _) ν.nonempty

private lemma norm_le_radius_aux (s : Vec k) (hs : s ∈ ν.supp) :
    ‖s‖ ≤ ν.radius := by
  unfold radius
  exact Finset.le_sup' (fun r : Vec k => ‖r‖) hs

private lemma terminal_lip_aux (h : Vec k → ℝ) :
    LipW ν.radius (ν.terminal h) := by
  have hupper : ∀ x y : Vec k,
      ν.terminal h x - ν.terminal h y ≤ ν.radius * ‖x - y‖ := by
    intro x y
    have hterm : ∀ s ∈ ν.supp,
        h s + inner ℝ s x ≤
          ν.radius * ‖x - y‖ + (h s + inner ℝ s y) := by
      intro s hs
      have hin : inner ℝ s x - inner ℝ s y ≤ ν.radius * ‖x - y‖ := by
        rw [← inner_sub_right]
        exact (real_inner_le_norm s (x - y)).trans
          (mul_le_mul_of_nonneg_right (norm_le_radius_aux ν s hs)
            (norm_nonneg _))
      linarith
    have hsum :
        (∑ s ∈ ν.supp, Real.exp (h s + inner ℝ s x)) ≤
          Real.exp (ν.radius * ‖x - y‖) *
            ∑ s ∈ ν.supp, Real.exp (h s + inner ℝ s y) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro s hs
      calc
        Real.exp (h s + inner ℝ s x) ≤
            Real.exp (ν.radius * ‖x - y‖ + (h s + inner ℝ s y)) :=
          Real.exp_le_exp.mpr (hterm s hs)
        _ = Real.exp (ν.radius * ‖x - y‖) *
            Real.exp (h s + inner ℝ s y) := Real.exp_add _ _
    have hx : Real.exp (ν.terminal h x) =
        ∑ s ∈ ν.supp, Real.exp (h s + inner ℝ s x) :=
      Real.exp_log (exp_sum_pos_aux ν h x)
    have hy : Real.exp (ν.terminal h y) =
        ∑ s ∈ ν.supp, Real.exp (h s + inner ℝ s y) :=
      Real.exp_log (exp_sum_pos_aux ν h y)
    have hex : Real.exp (ν.terminal h x) ≤
        Real.exp (ν.terminal h y + ν.radius * ‖x - y‖) := by
      rw [Real.exp_add, hx, hy]
      simpa only [mul_comm] using hsum
    have hlog := Real.exp_le_exp.mp hex
    linarith
  intro x y
  apply abs_le.mpr
  constructor
  · have hrev := hupper y x
    rw [norm_sub_rev] at hrev
    linarith
  · exact hupper x y

theorem climb_lip (ha : ∀ m < L, 0 ≤ a m) (Q : ℕ → Mat k) (h : Vec k → ℝ) (n m : ℕ)
    (hnm : m + n ≤ L) : LipW ν.radius (climb a Q (ν.terminal h) n m) := by
  exact climb_lip_aux ha Q (terminal_lip_aux ν h) n m hnm

private lemma terminal_mono_aux {h h' : Vec k → ℝ}
    (hh : ∀ s ∈ ν.supp, h s ≤ h' s) (x : Vec k) :
    ν.terminal h x ≤ ν.terminal h' x := by
  unfold terminal
  apply Real.log_le_log (exp_sum_pos_aux ν h x)
  apply Finset.sum_le_sum
  intro s hs
  apply Real.exp_le_exp.mpr
  have hss := hh s hs
  linarith

private lemma exp_shift_aux {h h' : Vec k → ℝ} {c : ℝ}
    (hc : ∀ s ∈ ν.supp, h' s = h s + c)
    (s : Vec k) (hs : s ∈ ν.supp) (x : Vec k) :
    Real.exp (h' s + inner ℝ s x) =
      Real.exp c * Real.exp (h s + inner ℝ s x) := by
  rw [hc s hs]
  have he : h s + c + inner ℝ s x = c + (h s + inner ℝ s x) := by
    ring
  rw [he, Real.exp_add]

private lemma exp_sum_shift_aux {h h' : Vec k → ℝ} {c : ℝ}
    (hc : ∀ s ∈ ν.supp, h' s = h s + c) (x : Vec k) :
    (∑ s ∈ ν.supp, Real.exp (h' s + inner ℝ s x)) =
      Real.exp c * ∑ s ∈ ν.supp, Real.exp (h s + inner ℝ s x) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  exact exp_shift_aux ν hc s hs x

private lemma terminal_shift_aux {h h' : Vec k → ℝ} {c : ℝ}
    (hc : ∀ s ∈ ν.supp, h' s = h s + c) (x : Vec k) :
    ν.terminal h' x = ν.terminal h x + c := by
  unfold terminal
  rw [exp_sum_shift_aux ν hc x,
    Real.log_mul (Real.exp_ne_zero c) (ne_of_gt (exp_sum_pos_aux ν h x)),
    Real.log_exp]
  ring

private lemma field_shift_aux {h h' : Vec k → ℝ} {c : ℝ}
    (hc : ∀ s ∈ ν.supp, h' s = h s + c) :
    ν.field h' = ν.field h + c := by
  unfold field
  calc
    (∑ s ∈ ν.supp, ν.weight s * h' s) =
        ∑ s ∈ ν.supp, (ν.weight s * h s + ν.weight s * c) := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [hc s hs]
      ring
    _ = (∑ s ∈ ν.supp, ν.weight s * h s) +
        (∑ s ∈ ν.supp, ν.weight s) * c := by
      rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ = (∑ s ∈ ν.supp, ν.weight s * h s) + c := by
      rw [ν.total, one_mul]

private lemma climb_add_aux {R : ℝ}
    (ha : ∀ m < L, 0 ≤ a m) (Q : ℕ → Mat k) {f : Vec k → ℝ}
    (hf : LipW R f) (c : ℝ) (n m : ℕ) (hnm : m + n ≤ L) :
    climb a Q (fun x => f x + c) n m =
      fun x => climb a Q f n m x + c := by
  induction n generalizing m with
  | zero =>
      rfl
  | succ n ih =>
      change logStep (a m) (Q m)
          (climb a Q (fun x => f x + c) n (m + 1)) =
        fun x => logStep (a m) (Q m) (climb a Q f n (m + 1)) x + c
      rw [ih (m + 1) (by omega)]
      funext x
      exact logStep_add_const (ha m (by omega)) (Q m)
        (climb_lip_aux ha Q hf n (m + 1) (by omega)) c x

private lemma climb_shift_aux
    (ha : ∀ m < L, 0 ≤ a m) (Q : ℕ → Mat k)
    {h h' : Vec k → ℝ} {c : ℝ}
    (hc : ∀ s ∈ ν.supp, h' s = h s + c)
    (n m : ℕ) (hnm : m + n ≤ L) :
    climb a Q (ν.terminal h') n m =
      fun x => climb a Q (ν.terminal h) n m x + c := by
  have ht : ν.terminal h' = fun x => ν.terminal h x + c :=
    funext (terminal_shift_aux ν hc)
  rw [ht]
  exact climb_add_aux ha Q (terminal_lip_aux ν h) c n m hnm

private lemma climb_mono_aux
    (ha : ∀ m < L, 0 ≤ a m) (Q : ℕ → Mat k)
    {h h' : Vec k → ℝ} (hh : ∀ s ∈ ν.supp, h s ≤ h' s)
    (n m : ℕ) (hnm : m + n ≤ L) :
    ∀ x, climb a Q (ν.terminal h) n m x ≤
      climb a Q (ν.terminal h') n m x := by
  induction n generalizing m with
  | zero =>
      exact terminal_mono_aux ν hh
  | succ n ih =>
      intro x
      exact logStep_mono (ha m (by omega)) (Q m)
        (ν.climb_lip ha Q h n (m + 1) (by omega))
        (ν.climb_lip ha Q h' n (m + 1) (by omega))
        (ih (m + 1) (by omega)) x

private lemma terminal_minorant_aux
    (h : Vec k → ℝ) (s : Vec k) (hs : s ∈ ν.supp) (x : Vec k) :
    h s + inner ℝ s x ≤ ν.terminal h x := by
  have hsum : Real.exp (h s + inner ℝ s x) ≤
      ∑ r ∈ ν.supp, Real.exp (h r + inner ℝ r x) := by
    exact Finset.single_le_sum
      (fun r _ => (Real.exp_pos (h r + inner ℝ r x)).le) hs
  apply Real.exp_le_exp.mp
  simpa only [terminal, Real.exp_log (exp_sum_pos_aux ν h x)] using hsum

private lemma climb_minorant_aux
    (ha : ∀ m < L, 0 ≤ a m) (Q : ℕ → Mat k)
    (h : Vec k → ℝ) (s : Vec k) (hs : s ∈ ν.supp)
    (n m : ℕ) (hnm : m + n ≤ L) :
    ∀ x, h s + inner ℝ s x ≤ climb a Q (ν.terminal h) n m x := by
  induction n generalizing m with
  | zero =>
      exact terminal_minorant_aux ν h s hs
  | succ n ih =>
      intro x
      exact logStep_ge (ha m (by omega)) (Q m)
        (ν.climb_lip ha Q h n (m + 1) (by omega))
        (h s) s (ih (m + 1) (by omega)) x

/-- The objective controls the oscillation of the field. -/
theorem obj_coercive (ha : ∀ m < L, 0 ≤ a m) (Q : ℕ → Mat k) (h : Vec k → ℝ) {s t : Vec k}
    (hs : s ∈ ν.supp) (ht : t ∈ ν.supp) : ν.weight t * (h s - h t) ≤ ν.obj a Q L h := by
  let C := climb a Q (ν.terminal h) L 0 0
  have hb : ∀ r ∈ ν.supp, h r ≤ C := by
    intro r hr
    simpa [C] using
      climb_minorant_aux ν ha Q h r hr L 0 (by omega) (0 : Vec k)
  have hgap : ν.weight t * (C - h t) ≤
      ∑ r ∈ ν.supp, ν.weight r * (C - h r) := by
    apply Finset.single_le_sum _ ht
    intro r hr
    exact mul_nonneg (ν.pos r hr).le (sub_nonneg.mpr (hb r hr))
  have heq : (∑ r ∈ ν.supp, ν.weight r * (C - h r)) =
      C - ν.field h := by
    unfold field
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ν.total, one_mul]
  change ν.weight t * (h s - h t) ≤ C - ν.field h
  calc
    ν.weight t * (h s - h t) ≤ ν.weight t * (C - h t) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right (hb s hs) _) (ν.pos t ht).le
    _ ≤ C - ν.field h := by
      rw [← heq]
      exact hgap

private lemma finite_minimum_of_monotone_shift_aux
    {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (w : ι → ℝ) (hw : ∀ i ∈ S, 0 < w i) (htotal : ∑ i ∈ S, w i = 1)
    (T : (ι → ℝ) → ℝ)
    (hmono : ∀ u v, (∀ i ∈ S, u i ≤ v i) → T u ≤ T v)
    (hshift : ∀ u c, T (fun i => u i + c) = T u + c)
    (hge : ∀ u i, i ∈ S → u i ≤ T u) :
    ∃ u, ∀ v,
      T u - (∑ i ∈ S, w i * u i) ≤
        T v - (∑ i ∈ S, w i * v i) := by
  classical
  let E := S → ℝ
  let ext (u : E) : ι → ℝ := fun i => if hi : i ∈ S then u ⟨i, hi⟩ else 0
  let O (u : ι → ℝ) : ℝ := T u - ∑ i ∈ S, w i * u i
  have hOeq (u v : ι → ℝ) (huv : ∀ i ∈ S, u i = v i) : O u = O v := by
    have hT : T u = T v :=
      le_antisymm
        (hmono u v (fun i hi => (huv i hi).le))
        (hmono v u (fun i hi => (huv i hi).symm.le))
    have hsum : (∑ i ∈ S, w i * u i) = ∑ i ∈ S, w i * v i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [huv i hi]
    dsimp only [O]
    rw [hT, hsum]
  have hOshift (u : ι → ℝ) (c : ℝ) : O (fun i => u i + c) = O u := by
    dsimp only [O]
    rw [hshift]
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, htotal, one_mul]
    ring
  have hcoerce (u : ι → ℝ) (i j : ι) (hi : i ∈ S) (hj : j ∈ S) :
      w j * (u i - u j) ≤ O u := by
    have hgap : w j * (T u - u j) ≤ ∑ r ∈ S, w r * (T u - u r) := by
      apply Finset.single_le_sum _ hj
      intro r hr
      exact mul_nonneg (hw r hr).le (sub_nonneg.mpr (hge u r hr))
    have heq : (∑ r ∈ S, w r * (T u - u r)) = O u := by
      dsimp only [O]
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, htotal, one_mul]
    calc
      w j * (u i - u j) ≤ w j * (T u - u j) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right (hge u i hi) _) (hw j hj).le
      _ ≤ O u := by
        rw [← heq]
        exact hgap
  have hupper (u v : E) : T (ext u) ≤ T (ext v) + ‖u - v‖ := by
    rw [← hshift (ext v) ‖u - v‖]
    apply hmono
    intro i hi
    have hb : |u ⟨i, hi⟩ - v ⟨i, hi⟩| ≤ ‖u - v‖ := by
      have hb' : ‖u ⟨i, hi⟩ - v ⟨i, hi⟩‖ ≤ ‖u - v‖ :=
        norm_le_pi_norm (u - v) (⟨i, hi⟩ : S)
      simpa only [Real.norm_eq_abs] using hb'
    change ext u i ≤ ext v i + ‖u - v‖
    simp only [ext, dif_pos hi]
    have hb' := (abs_le.mp hb).2
    linarith
  have hbound (u v : E) : |T (ext u) - T (ext v)| ≤ ‖u - v‖ := by
    apply abs_le.mpr
    constructor
    · have hr := hupper v u
      rw [norm_sub_rev] at hr
      linarith
    · have hr := hupper u v
      linarith
  have hcontT : Continuous (fun u : E => T (ext u)) := by
    have hLip : LipschitzWith 1 (fun u : E => T (ext u)) := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro u v
      have hd : dist u v = ‖u - v‖ := dist_eq_norm u v
      simpa [hd, dist_eq_norm, Real.norm_eq_abs] using hbound u v
    exact hLip.continuous
  have hcontO : Continuous (fun u : E => O (ext u)) := by
    change Continuous (fun u : E => T (ext u) - ∑ i ∈ S, w i * ext u i)
    apply hcontT.sub
    apply continuous_finset_sum
    intro i hi
    have hcoord : Continuous (fun u : E => ext u i) := by
      simpa only [ext, dif_pos hi] using
        (continuous_apply (⟨i, hi⟩ : S))
    exact continuous_const.mul hcoord
  obtain ⟨i₀, hi₀⟩ := hS
  let c : ℝ := O (fun _ => 0)
  have hc : 0 ≤ c := by
    simpa only [sub_self, mul_zero] using
      (hcoerce (fun _ => 0) i₀ i₀ hi₀ hi₀)
  let K : ℝ := ∑ i ∈ S, c / w i
  have hK : 0 ≤ K := by
    exact Finset.sum_nonneg (fun i hi => div_nonneg hc (hw i hi).le)
  have hKsingle (i : ι) (hi : i ∈ S) : c / w i ≤ K := by
    exact Finset.single_le_sum
      (fun j hj => div_nonneg hc (hw j hj).le) hi
  have hextzero : ext (0 : E) = (fun _ => 0) := by
    funext i
    dsimp only [ext]
    split_ifs <;> rfl
  have hc0 : O (ext (0 : E)) = c := by
    change O (ext (0 : E)) = O (fun _ => 0)
    rw [hextzero]
  have hz : (0 : E) ∈ Metric.closedBall (0 : E) K := by
    simpa only [Metric.mem_closedBall, dist_self] using hK
  obtain ⟨u, hu, humin⟩ :=
    (isCompact_closedBall (0 : E) K).exists_isMinOn
      ⟨0, hz⟩ hcontO.continuousOn
  have hbest : O (ext u) ≤ c := by
    rw [← hc0]
    exact humin hz
  refine ⟨ext u, ?_⟩
  intro v
  change O (ext u) ≤ O v
  by_cases hv : O v ≤ c
  · let v₀ : ι → ℝ := fun i => v i - v i₀
    let vS : E := fun i => v i - v i₀
    have hv₀ : O v₀ = O v := by
      simpa only [v₀, sub_eq_add_neg] using hOshift v (-(v i₀))
    have hvc : O v₀ ≤ c := by
      rw [hv₀]
      exact hv
    have hev : O (ext vS) = O v₀ := by
      apply hOeq
      intro i hi
      simp [ext, vS, v₀, hi]
    have hvball : vS ∈ Metric.closedBall (0 : E) K := by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
      apply (pi_norm_le_iff_of_nonneg hK).2
      intro i
      have hiupper := (hcoerce v₀ i i₀ i.property hi₀).trans hvc
      have hilower := (hcoerce v₀ i₀ i hi₀ i.property).trans hvc
      have hui : w i₀ * vS i ≤ c := by
        simpa only [v₀, vS, sub_self, sub_zero] using hiupper
      have hli : w i * (-vS i) ≤ c := by
        simpa only [v₀, vS, sub_self, zero_sub] using hilower
      have hu' : vS i ≤ c / w i₀ := by
        apply (le_div_iff₀ (hw i₀ hi₀)).2
        simpa only [mul_comm] using hui
      have hl' : -vS i ≤ c / w i := by
        apply (le_div_iff₀ (hw i i.property)).2
        simpa only [mul_comm] using hli
      rw [Real.norm_eq_abs]
      apply abs_le.mpr
      constructor
      · have hh := hl'.trans (hKsingle i i.property)
        linarith
      · exact hu'.trans (hKsingle i₀ hi₀)
    have hcmp : O (ext u) ≤ O (ext vS) := humin hvball
    rw [hev, hv₀] at hcmp
    exact hcmp
  · exact hbest.trans (le_of_lt (lt_of_not_ge hv))

theorem exists_isMin (ha : ∀ m < L, 0 ≤ a m) (Q : ℕ → Mat k) : ∃ h, ν.IsMin a Q L h := by
  obtain ⟨h, hh⟩ := finite_minimum_of_monotone_shift_aux
    ν.supp ν.nonempty ν.weight ν.pos ν.total
    (fun u => climb a Q (ν.terminal u) L 0 0)
    (by
      intro u v huv
      exact climb_mono_aux ν ha Q huv L 0 (by omega) 0)
    (by
      intro u c
      exact congrFun
        (climb_shift_aux ν ha Q (h := u) (h' := fun s => u s + c) (c := c)
          (fun s hs => rfl) L 0 (by omega)) 0)
    (by
      intro u s hs
      simpa using
        climb_minorant_aux ν ha Q u s hs L 0 (by omega) (0 : Vec k))
  refine ⟨h, ?_⟩
  intro h'
  exact hh h'

private lemma lip_midpoint_aux {R : ℝ} {f g : Vec k → ℝ}
    (hf : LipW R f) (hg : LipW R g) :
    LipW R (fun x => (f x + g x) / 2) := by
  intro x y
  obtain ⟨hf₁, hf₂⟩ := abs_le.mp (hf x y)
  obtain ⟨hg₁, hg₂⟩ := abs_le.mp (hg x y)
  apply abs_le.mpr
  constructor <;> linarith

private lemma exp_midpoint_aux (p q : ℝ) :
    Real.exp ((p + q) / 2) ≤ (Real.exp p + Real.exp q) / 2 ∧
      (p ≠ q → Real.exp ((p + q) / 2) < (Real.exp p + Real.exp q) / 2) := by
  have hp : Real.exp (p / 2) * Real.exp (p / 2) = Real.exp p := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hq : Real.exp (q / 2) * Real.exp (q / 2) = Real.exp q := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hpq : Real.exp (p / 2) * Real.exp (q / 2) = Real.exp ((p + q) / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  constructor
  · nlinarith [sq_nonneg (Real.exp (p / 2) - Real.exp (q / 2))]
  · intro hn
    have hne : Real.exp (p / 2) - Real.exp (q / 2) ≠ 0 := by
      intro he
      have heq := Real.exp_injective (sub_eq_zero.mp he)
      apply hn
      linarith
    have hs := sq_pos_of_ne_zero hne
    nlinarith

private lemma normalized_exp_sum_aux (h : Vec k → ℝ) (x : Vec k) :
    (∑ s ∈ ν.supp, Real.exp (h s + inner ℝ s x - ν.terminal h x)) = 1 := by
  have ht : Real.exp (ν.terminal h x) =
      ∑ s ∈ ν.supp, Real.exp (h s + inner ℝ s x) :=
    Real.exp_log (exp_sum_pos_aux ν h x)
  simp_rw [Real.exp_sub]
  rw [← Finset.sum_div, ← ht, div_self (Real.exp_ne_zero _)]

private lemma terminal_strict_midpoint_aux {h h' : Vec k → ℝ}
    (hn : ¬ ∃ c : ℝ, ∀ s ∈ ν.supp, h' s = h s + c) (x : Vec k) :
    ν.terminal (fun s => (h s + h' s) / 2) x <
      (ν.terminal h x + ν.terminal h' x) / 2 := by
  classical
  let p : Vec k → ℝ := fun s => h s + inner ℝ s x - ν.terminal h x
  let q : Vec k → ℝ := fun s => h' s + inner ℝ s x - ν.terminal h' x
  have hp : (∑ s ∈ ν.supp, Real.exp (p s)) = 1 :=
    normalized_exp_sum_aux ν h x
  have hq : (∑ s ∈ ν.supp, Real.exp (q s)) = 1 :=
    normalized_exp_sum_aux ν h' x
  have hne : ∃ s ∈ ν.supp, p s ≠ q s := by
    by_contra he
    apply hn
    refine ⟨ν.terminal h' x - ν.terminal h x, ?_⟩
    intro s hs
    have heq : p s = q s := by
      by_contra hneq
      exact he ⟨s, hs, hneq⟩
    dsimp only [p, q] at heq
    linarith
  have hsum :
      (∑ s ∈ ν.supp, Real.exp ((p s + q s) / 2)) <
        ∑ s ∈ ν.supp, (Real.exp (p s) + Real.exp (q s)) / 2 := by
    apply Finset.sum_lt_sum
    · intro s hs
      exact (exp_midpoint_aux (p s) (q s)).1
    · obtain ⟨s, hs, hpq⟩ := hne
      exact ⟨s, hs, (exp_midpoint_aux (p s) (q s)).2 hpq⟩
  have havg :
      (∑ s ∈ ν.supp, (Real.exp (p s) + Real.exp (q s)) / 2) = 1 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, hp, hq]
    norm_num
  rw [havg] at hsum
  have hm : Real.exp (ν.terminal (fun s => (h s + h' s) / 2) x) =
      ∑ s ∈ ν.supp, Real.exp ((h s + h' s) / 2 + inner ℝ s x) :=
    Real.exp_log (exp_sum_pos_aux ν (fun s => (h s + h' s) / 2) x)
  have hfactor :
      Real.exp (ν.terminal (fun s => (h s + h' s) / 2) x -
        (ν.terminal h x + ν.terminal h' x) / 2) =
        ∑ s ∈ ν.supp, Real.exp ((p s + q s) / 2) := by
    rw [Real.exp_sub, hm, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro s hs
    rw [← Real.exp_sub]
    congr 1
    dsimp only [p, q]
    ring
  have hex :
      Real.exp (ν.terminal (fun s => (h s + h' s) / 2) x -
        (ν.terminal h x + ν.terminal h' x) / 2) < Real.exp 0 := by
    rw [hfactor, Real.exp_zero]
    exact hsum
  have hlt := Real.exp_lt_exp.mp hex
  linarith

private lemma climb_strict_midpoint_aux
    (ha : ∀ m < L, 0 ≤ a m) (Q : ℕ → Mat k)
    {h h' : Vec k → ℝ}
    (ht : ∀ x, ν.terminal (fun s => (h s + h' s) / 2) x <
      (ν.terminal h x + ν.terminal h' x) / 2)
    (n m : ℕ) (hnm : m + n ≤ L) :
    ∀ x, climb a Q (ν.terminal (fun s => (h s + h' s) / 2)) n m x <
      (climb a Q (ν.terminal h) n m x +
        climb a Q (ν.terminal h') n m x) / 2 := by
  induction n generalizing m with
  | zero =>
      exact ht
  | succ n ih =>
      intro x
      have hf := ν.climb_lip ha Q (fun s => (h s + h' s) / 2)
        n (m + 1) (by omega)
      have hg := ν.climb_lip ha Q h n (m + 1) (by omega)
      have hg' := ν.climb_lip ha Q h' n (m + 1) (by omega)
      calc
        climb a Q (ν.terminal (fun s => (h s + h' s) / 2)) (n + 1) m x <
            logStep (a m) (Q m)
              (fun y => (climb a Q (ν.terminal h) n (m + 1) y +
                climb a Q (ν.terminal h') n (m + 1) y) / 2) x :=
          logStep_lt (ha m (by omega)) (Q m) hf
            (lip_midpoint_aux hg hg') (ih (m + 1) (by omega)) x
        _ ≤ (climb a Q (ν.terminal h) (n + 1) m x +
            climb a Q (ν.terminal h') (n + 1) m x) / 2 :=
          logStep_midpoint (ha m (by omega)) (Q m) hg hg' x

private lemma field_midpoint_aux (h h' : Vec k → ℝ) :
    ν.field (fun s => (h s + h' s) / 2) =
      (ν.field h + ν.field h') / 2 := by
  unfold field
  calc
    (∑ s ∈ ν.supp, ν.weight s * ((h s + h' s) / 2)) =
        ∑ s ∈ ν.supp,
          (ν.weight s * h s + ν.weight s * h' s) * (1 / 2 : ℝ) := by
      apply Finset.sum_congr rfl
      intro s hs
      ring
    _ = (∑ s ∈ ν.supp, (ν.weight s * h s + ν.weight s * h' s)) *
        (1 / 2 : ℝ) := by
      rw [Finset.sum_mul]
    _ = ((∑ s ∈ ν.supp, ν.weight s * h s) +
        (∑ s ∈ ν.supp, ν.weight s * h' s)) / 2 := by
      rw [Finset.sum_add_distrib]
      ring

theorem isMin_unique (ha : ∀ m < L, 0 ≤ a m) (Q : ℕ → Mat k) {h h' : Vec k → ℝ}
    (hh : ν.IsMin a Q L h) (hh' : ν.IsMin a Q L h') : ∃ c, ∀ s ∈ ν.supp, h' s = h s + c := by
  classical
  by_contra hn
  have ht := terminal_strict_midpoint_aux ν hn
  have hc := climb_strict_midpoint_aux ν ha Q ht L 0 (by omega) (0 : Vec k)
  have hf := field_midpoint_aux ν h h'
  have hstrict :
      ν.obj a Q L (fun s => (h s + h' s) / 2) <
        (ν.obj a Q L h + ν.obj a Q L h') / 2 := by
    unfold obj
    rw [hf]
    linarith
  have heq : ν.obj a Q L h = ν.obj a Q L h' :=
    le_antisymm (hh h') (hh' h)
  have hmin := hh (fun s => (h s + h' s) / 2)
  rw [← heq] at hstrict
  linarith

private lemma tiltStep_add_const_aux
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (b : ℝ) (Q : Mat k) (f : Vec k → ℝ) (G : Vec k → E) (c : ℝ) :
    tiltStep b Q (fun x => f x + c) G = tiltStep b Q f G := by
  funext x
  have he (y : Vec k) :
      Real.exp (b * (f y + c)) = Real.exp (b * c) * Real.exp (b * f y) := by
    rw [mul_add, Real.exp_add]
    ring
  unfold tiltStep
  simp_rw [he, mul_smul]
  rw [integral_const_mul, integral_smul, smul_smul]
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero _), mul_one]

private lemma spinMean_shift_aux {h h' : Vec k → ℝ} {c : ℝ}
    (hc : ∀ s ∈ ν.supp, h' s = h s + c) :
    ν.spinMean h' = ν.spinMean h := by
  funext x
  have hnum :
      (∑ s ∈ ν.supp, Real.exp (h' s + inner ℝ s x) • s) =
        Real.exp c • ∑ s ∈ ν.supp, Real.exp (h s + inner ℝ s x) • s := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    rw [exp_shift_aux ν hc s hs x, mul_smul]
  unfold spinMean
  rw [exp_sum_shift_aux ν hc x, hnum, smul_smul]
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero _), mul_one]

private lemma pull_shift_aux
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a : ℕ → ℝ) (Q : ℕ → Mat k)
    (F F' : ℕ → Vec k → ℝ) (c : ℝ) (N : ℕ)
    (hF : ∀ i ≤ N, F' i = fun x => F i x + c)
    (G : Vec k → E) (n m : ℕ) (hnm : m + n ≤ N) :
    pull a Q F' G n m = pull a Q F G n m := by
  induction n generalizing m with
  | zero =>
      rfl
  | succ n ih =>
      change tiltStep (a m) (Q m) (F' (m + 1))
          (pull a Q F' G n (m + 1)) =
        tiltStep (a m) (Q m) (F (m + 1))
          (pull a Q F G n (m + 1))
      rw [hF (m + 1) (by omega), ih (m + 1) (by omega)]
      exact tiltStep_add_const_aux (a m) (Q m) (F (m + 1))
        (pull a Q F G n (m + 1)) c

/-- Objective and moments do not see a constant, nor the values outside the support. -/
theorem shift_const (ha : ∀ m < L, 0 ≤ a m) (Q : ℕ → Mat k) {h h' : Vec k → ℝ} {c : ℝ}
    (hc : ∀ s ∈ ν.supp, h' s = h s + c) :
    ν.obj a Q L h' = ν.obj a Q L h ∧ ∀ j ≤ L, ν.mom a Q L h' j = ν.mom a Q L h j := by
  have hstage : ∀ i ≤ L,
      stage a Q (ν.terminal h') L i =
        fun x => stage a Q (ν.terminal h) L i x + c := by
    intro i hi
    change climb a Q (ν.terminal h') (L - i) i =
      fun x => climb a Q (ν.terminal h) (L - i) i x + c
    exact climb_shift_aux ν ha Q hc (L - i) i (by omega)
  have hspin : ν.spinMean h' = ν.spinMean h :=
    spinMean_shift_aux ν hc
  have hmean : ∀ j ≤ L, ν.mean a Q L h' j = ν.mean a Q L h j := by
    intro j hj
    unfold mean
    rw [hspin]
    exact pull_shift_aux a Q _ _ c L hstage _ (L - j) j (by omega)
  constructor
  · have hcl := congrFun (climb_shift_aux ν ha Q hc L 0 (by omega)) (0 : Vec k)
    have hfield := field_shift_aux ν hc
    unfold obj
    rw [hcl, hfield]
    ring
  · intro j hj
    ext p q
    change pull a Q (stage a Q (ν.terminal h') L)
        (fun x => ν.mean a Q L h' j x p * ν.mean a Q L h' j x q) j 0 0 =
      pull a Q (stage a Q (ν.terminal h) L)
        (fun x => ν.mean a Q L h j x p * ν.mean a Q L h j x q) j 0 0
    rw [hmean j hj]
    exact congrFun (pull_shift_aux a Q _ _ c L hstage _ j 0 (by omega)) 0

end SpinGlass.FiniteLaw
