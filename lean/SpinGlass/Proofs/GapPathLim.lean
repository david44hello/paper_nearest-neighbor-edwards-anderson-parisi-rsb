-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.GapGrid
public import SpinGlass.Proofs.GapNorm
public import SpinGlass.Proofs.GapL2

/-! Convergence of the paths of two spins. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass.Gap

variable {a : ℝ → ℝ} {κ Q u v t : ℝ}

private theorem ae_double {p : ℝ → Prop} (h : ∀ᵐ s ∂volume.restrict unitTime, p s) :
    ∀ᵐ s ∂volume.restrict unitTime, 2 * s ∈ unitTime → p (2 * s) := by
  rw [ae_restrict_iff' unitTime_meas] at h
  refine ae_restrict_of_ae ?_
  rw [ae_iff] at h ⊢
  have h1 : {s : ℝ | ¬(2 * s ∈ unitTime → p (2 * s))} =
      (fun s => 2 * s) ⁻¹' {s | ¬(s ∈ unitTime → p s)} := rfl
  rw [h1, Real.volume_preimage_mul_left two_ne_zero, h, mul_zero]

theorem grid_tendsto (ha : IsQuant a) (hQ : ∀ s ∈ unitTime, a s ≤ Q) {b : ℕ → Levels}
    (hb : Approx κ Q u a b) (hκ : 0 < κ) {τ : ℕ → ℝ} (h0 : ∀ n, 0 ≤ τ n)
    (hτ : Tendsto τ atTop (𝓝 t)) (ht : t = |v| ∨ Q ≤ |v| ∧ |v| ≤ t) :
    Tendsto (fun n => normTwo ((pairGrid (sg v) (2 * κ * τ n) (b n)).path - κ • pairPath a v t))
      atTop (𝓝 0) := by
  have hσ : sg v = 1 ∨ sg v = -1 := by unfold sg; split_ifs <;> simp
  have ht0 : 0 ≤ t := ge_of_tendsto hτ (Eventually.of_forall h0)
  have ht' : t = |v| ∨ |v| ≤ t ∧ ∀ s ∈ unitTime, a s ≤ |v| :=
    ht.imp id fun h1 => ⟨h1.2, fun s hs => (hQ s hs).trans h1.1⟩
  have hV : ∀ n, 0 ≤ 2 * κ * τ n := fun n => by have := h0 n; positivity
  have hval := fun n => pairGrid_valid hσ (hb.ok n) (hV n)
  have hyQ : ∀ n, Q2 (pairGrid (sg v) (2 * κ * τ n) (b n)).path := fun n => Grid.path_Q2 (hval n)
  obtain ⟨M, hM⟩ := hτ.bddAbove_range
  have hMn : ∀ n, τ n ≤ M := fun n => hM ⟨n, rfl⟩
  -- the limit is bounded
  have hlim2 : L2P (κ • pairPath a v t) := by
    have ho := pairPath_ordered ha ht'
    refine L2P.smul _ (ho.l2_bdd (B := 2 * max t 1) fun s hs => ?_)
    refine (frob_le_trace (ho.psd s)).trans ?_
    have hb1 : diagAt a |v| t s ≤ max t 1 := by
      unfold diagAt; split_ifs with h
      · exact (min_le_left _ _).trans ((ha.mem _ ⟨by linarith [hs.1], by linarith⟩).2.trans
          (le_max_right _ _))
      · exact max_le_max le_rfl (ha.mem s hs).2
    rw [pairPath_apply hs, Matrix.trace_fin_two]
    simp only [sym2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val', Matrix.cons_val_fin_one]
    linarith
  refine normTwo_tendsto (B := max (2 * κ * M) (2 * κ * Q)) (fun n => (hyQ n).l2) hlim2
    (fun n s hs => ?_) ?_
  · refine (frob_le_trace ((hyQ n).ordered.psd s)).trans ?_
    rw [pairGrid_path (hb.ok n) (hV n) hs, Matrix.trace_fin_two]
    have h1 : 2 * κ * τ n ≤ 2 * κ * M := mul_le_mul_of_nonneg_left (hMn n) (by positivity)
    have hb1 : diagAt (levelAt 0 (b n)) (2 * κ * τ n) (2 * κ * τ n) s ≤
        max (2 * κ * M) (2 * κ * Q) := by
      unfold diagAt; split_ifs with h
      · exact (min_le_right _ _).trans (max_le_max h1 (hb.mem n s hs).2)
      · exact max_le_max h1 (hb.mem n s hs).2
    simp only [sym2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val', Matrix.cons_val_fin_one]
    linarith
  · filter_upwards [hb.lim, ae_double hb.lim, ae_restrict_mem unitTime_meas] with s h1 h2 hs
    have hVl : Tendsto (fun n => 2 * κ * τ n) atTop (𝓝 (2 * κ * t)) := hτ.const_mul _
    have key : ∀ (x y : ℝ), Tendsto (fun n =>
        diagAt (levelAt 0 (b n)) (2 * κ * τ n) (2 * κ * τ n) s / 2) atTop (𝓝 x) →
        Tendsto (fun n => sg v * (offAt (levelAt 0 (b n)) (2 * κ * τ n) (2 * κ * τ n) s / 2))
          atTop (𝓝 y) → (κ • pairPath a v t) s = sym2 x y →
        Tendsto (fun n => (pairGrid (sg v) (2 * κ * τ n) (b n)).path s) atTop
          (𝓝 ((κ • pairPath a v t) s)) := fun x y hx hy he => by
      rw [he]
      have h3 : Tendsto (fun n => sym2 (diagAt (levelAt 0 (b n)) (2 * κ * τ n) (2 * κ * τ n) s / 2)
          (sg v * (offAt (levelAt 0 (b n)) (2 * κ * τ n) (2 * κ * τ n) s / 2))) atTop
          (𝓝 (sym2 x y)) :=
        (sym2_continuous.tendsto (x, y)).comp (hx.prodMk_nhds hy)
      exact h3.congr fun n => (pairGrid_path (hb.ok n) (hV n) hs).symm
    have hsm : ∀ d e : ℝ, κ • sym2 d e = sym2 (κ * d) (κ * e) := fun d e => by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sym2]
    have hmax : ∀ x y : ℝ, max (2 * κ * x) (2 * κ * y) / 2 = κ * max x y := fun x y => by
      rw [← mul_max_of_nonneg _ _ (by positivity)]; ring
    have hmin : ∀ x y : ℝ, min (2 * κ * x) (2 * κ * y) / 2 = κ * min x y := fun x y => by
      rw [← mul_min_of_nonneg _ _ (by positivity)]; ring
    have hP : (κ • pairPath a v t) s = sym2 (κ * diagAt a |v| t s) (κ * (sg v * offAt a |v| t s)) := by
      rw [Pi.smul_apply, pairPath_apply hs, hsm]
    by_cases hs2 : s < 1 / 2
    · have h2s : 2 * s ∈ unitTime := ⟨by linarith [hs.1], by linarith⟩
      have h3 := h2 h2s
      refine key (κ * min (a (2 * s)) (max t (a s))) (sg v * (κ * min t (a (2 * s)))) ?_ ?_ ?_
      · simp only [diagAt, ite_eq_left hs2]
        have h4 := (h3.min (hVl.max h1)).div_const 2
        rw [← mul_max_of_nonneg _ _ (by positivity : 0 ≤ 2 * κ), hmin] at h4
        exact h4
      · simp only [offAt, ite_eq_left hs2]
        have h4 := ((hVl.min h3).div_const 2).const_mul (sg v)
        rw [hmin] at h4
        exact h4
      · rw [hP]
        simp only [diagAt, offAt, ite_eq_left hs2]
        rcases ht with h5 | ⟨h5, h6⟩
        · rw [h5]; congr 1; ring
        · have h7 := hQ s hs
          have h8 := hQ _ h2s
          rw [max_eq_left (h7.trans (h5.trans h6)), max_eq_left (h7.trans h5),
            min_eq_left (h8.trans (h5.trans h6)), min_eq_left (h8.trans h5),
            min_eq_right (h8.trans (h5.trans h6)), min_eq_right (h8.trans h5)]
          congr 1; ring
    · refine key (κ * max t (a s)) (sg v * (κ * t)) ?_ ?_ ?_
      · simp only [diagAt, ite_eq_right hs2]
        have h4 := (hVl.max h1).div_const 2
        rw [hmax] at h4
        exact h4
      · simp only [offAt, ite_eq_right hs2]
        have h4 := (hVl.div_const 2).const_mul (sg v)
        rwa [show 2 * κ * t / 2 = κ * t by ring] at h4
      · rw [hP]
        simp only [diagAt, offAt, ite_eq_right hs2]
        congr 1; ring

theorem pairPath_tendsto (ha : IsQuant a) {A : ℕ → ℝ → ℝ} (hA : ∀ n, MonotoneOn (A n) unitTime)
    (hm : ∀ n, ∀ s ∈ unitTime, A n s ∈ Icc (0 : ℝ) 1)
    (h : Tendsto (fun n => ∫ s in unitTime, (A n s - a s) ^ 2) atTop (𝓝 0)) (v w : ℝ) :
    Tendsto (fun n => normTwo (pairPath (A n) v w - pairPath a v w)) atTop (𝓝 0) := by
  have hmin : ∀ c x y : ℝ, |min c x - min c y| ≤ |x - y| := fun c x y => by
    simpa using abs_min_sub_min_le_max c x c y
  have hmax : ∀ c x y : ℝ, |max c x - max c y| ≤ |x - y| := fun c x y => by
    simpa using abs_max_sub_max_le_max c x c y
  have hint : ∀ n, IntegrableOn (fun s => (A n s - a s) ^ 2) unitTime := fun n => by
    refine Integrable.of_bound (((aemeasurable_restrict_of_monotoneOn unitTime_meas (hA n)).sub
      (aemeasurable_restrict_of_monotoneOn unitTime_meas ha.mono)).pow_const
        2).aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem unitTime_meas] with s hs
    have h3 := hm n s hs
    have h4 := ha.mem s hs
    rw [Real.norm_eq_abs, abs_pow, sq_le_one_iff₀ (abs_nonneg _), abs_le]
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  have hbound : ∀ n, pair (pairPath (A n) v w - pairPath a v w)
      (pairPath (A n) v w - pairPath a v w) ≤ 7 * ∫ s in unitTime, (A n s - a s) ^ 2 := fun n => by
    obtain ⟨h1, h2⟩ := half_integral (hint n) 0
    have h3 : ∀ s ∈ unitTime, dotM ((pairPath (A n) v w - pairPath a v w) s)
        ((pairPath (A n) v w - pairPath a v w) s) ≤
        6 * (if s < 1 / 2 then (A n (2 * s) - a (2 * s)) ^ 2 else 0) +
          4 * (A n s - a s) ^ 2 := fun s hs => by
      rw [Pi.sub_apply, pairPath_apply hs, pairPath_apply hs, sym2_sub, dotM_sym2, ← mul_sub,
        mul_pow, sq (sg v), sg_mul_sg, one_mul]
      unfold diagAt offAt
      split_ifs with h4
      · set X := A n (2 * s)
        set X' := a (2 * s)
        have h5 : |min X (max |v| (A n s)) - min X' (max |v| (a s))| ≤
            |X - X'| + |A n s - a s| := by
          have h6 := hmin X (max |v| (A n s)) (max |v| (a s))
          have h7 := hmin (max |v| (a s)) X X'
          rw [min_comm _ X, min_comm _ X'] at h7
          have h8 := hmax |v| (A n s) (a s)
          calc _ = |(min X (max |v| (A n s)) - min X (max |v| (a s))) +
                (min X (max |v| (a s)) - min X' (max |v| (a s)))| := by ring_nf
            _ ≤ _ := abs_add_le _ _
            _ ≤ _ := by linarith
        have h9 := hmin |v| X X'
        have h10 := pow_le_pow_left₀ (abs_nonneg _) h5 2
        have h11 := pow_le_pow_left₀ (abs_nonneg _) h9 2
        rw [sq_abs] at h10 h11
        rw [sq_abs] at h11
        have h12 := sq_abs (X - X')
        have h13 := sq_abs (A n s - a s)
        nlinarith [sq_nonneg (|X - X'| - |A n s - a s|)]
      · have h5 := pow_le_pow_left₀ (abs_nonneg _) (hmax w (A n s) (a s)) 2
        rw [sq_abs, sq_abs] at h5
        nlinarith [sq_nonneg (A n s - a s)]
    have h4 : pair (pairPath (A n) v w - pairPath a v w) (pairPath (A n) v w - pairPath a v w) ≤
        ∫ s in unitTime, (6 * (if s < 1 / 2 then (A n (2 * s) - a (2 * s)) ^ 2 else 0) +
          4 * (A n s - a s) ^ 2) :=
      integral_mono_of_nonneg (Eventually.of_forall fun s => dotM_self_nonneg _)
        ((h1.const_mul 6).add ((hint n).const_mul 4))
        ((ae_restrict_mem unitTime_meas).mono h3)
    have h5 := integral_add (h1.const_mul 6) ((hint n).const_mul 4)
    rw [h5, integral_const_mul, integral_const_mul, h2] at h4
    linarith
  have h1 : Tendsto (fun n => Real.sqrt (7 * ∫ s in unitTime, (A n s - a s) ^ 2)) atTop (𝓝 0) := by
    have h2 := (h.const_mul 7).sqrt
    rwa [mul_zero, Real.sqrt_zero] at h2
  exact squeeze_zero (fun n => normTwo_nonneg _) (fun n => Real.sqrt_le_sqrt (hbound n)) h1

end SpinGlass.Gap
