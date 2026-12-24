-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.SphStein

/-! Gaussian integration by parts with the normalization of finitely many points. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Sph

/-! ### Exponential growth -/

section Growth
variable {I : Type} [Fintype I]

theorem grow_nonneg {G : (I → ℝ) → ℝ} {C : ℝ}
    (h : ∀ y, |G y| ≤ C * Real.exp (C * ∑ l, |y l|)) : 0 ≤ C := by
  have h := h 0
  simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero, mul_zero, Real.exp_zero, mul_one] at h
  exact (abs_nonneg _).trans h

theorem sum_abs_nonneg (y : I → ℝ) : 0 ≤ ∑ l, |y l| :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem grow_mul {F G : (I → ℝ) → ℝ} (hF : Grow Finset.univ F) (hG : Grow Finset.univ G) :
    Grow Finset.univ fun y => F y * G y := by
  obtain ⟨A, hA⟩ := hF
  obtain ⟨B, hB⟩ := hG
  have hA0 := grow_nonneg hA
  have hB0 := grow_nonneg hB
  refine ⟨A * B + (A + B), fun y => ?_⟩
  have h0 := sum_abs_nonneg y
  rw [abs_mul]
  calc |F y| * |G y| ≤ (A * Real.exp (A * ∑ l, |y l|)) * (B * Real.exp (B * ∑ l, |y l|)) :=
        mul_le_mul (hA y) (hB y) (abs_nonneg _) (by positivity)
    _ = A * B * Real.exp ((A + B) * ∑ l, |y l|) := by rw [add_mul, Real.exp_add]; ring
    _ ≤ _ := by
        have h1 : 0 ≤ A * B := mul_nonneg hA0 hB0
        refine mul_le_mul (by linarith) (Real.exp_le_exp.2 ?_) (Real.exp_nonneg _) (by linarith)
        exact mul_le_mul_of_nonneg_right (by linarith) h0

theorem grow_add {F G : (I → ℝ) → ℝ} (hF : Grow Finset.univ F) (hG : Grow Finset.univ G) :
    Grow Finset.univ fun y => F y + G y := by
  obtain ⟨A, hA⟩ := hF
  obtain ⟨B, hB⟩ := hG
  have hA0 := grow_nonneg hA
  have hB0 := grow_nonneg hB
  refine ⟨A + B, fun y => (abs_add_le _ _).trans ?_⟩
  have h0 := sum_abs_nonneg y
  have h1 := hA y
  have h2 := hB y
  have h3 : Real.exp (A * ∑ l, |y l|) ≤ Real.exp ((A + B) * ∑ l, |y l|) := by gcongr; linarith
  have h4 : Real.exp (B * ∑ l, |y l|) ≤ Real.exp ((A + B) * ∑ l, |y l|) := by gcongr; linarith
  nlinarith

theorem grow_const (c : ℝ) : Grow Finset.univ fun _ : I → ℝ => c :=
  ⟨|c|, fun y => le_mul_of_one_le_right (abs_nonneg _)
    (Real.one_le_exp (mul_nonneg (abs_nonneg _) (sum_abs_nonneg y)))⟩

theorem grow_of_le {F G : (I → ℝ) → ℝ} (hG : Grow Finset.univ G) (h : ∀ y, |F y| ≤ |G y|) :
    Grow Finset.univ F := by
  obtain ⟨B, hB⟩ := hG
  exact ⟨B, fun y => (h y).trans (hB y)⟩

theorem grow_sum {J : Type} (s : Finset J) {F : J → (I → ℝ) → ℝ}
    (h : ∀ i, Grow Finset.univ (F i)) : Grow Finset.univ fun y => ∑ i ∈ s, F i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using grow_const (I := I) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact grow_add (h a) ih

theorem grow_coord {f : ℝ → ℝ} {C : ℝ} (hf : ∀ x, |f x| ≤ C * Real.exp (C * |x|)) (j : I) :
    Grow Finset.univ fun y => f (y j) := by
  have hC : 0 ≤ C := by
    have h := hf 0
    simp only [abs_zero, mul_zero, Real.exp_zero, mul_one] at h
    exact (abs_nonneg _).trans h
  refine ⟨C, fun y => (hf _).trans ?_⟩
  have h1 : |y j| ≤ ∑ l, |y l| :=
    Finset.single_le_sum (f := fun l => |y l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  gcongr

theorem sinh_grow (x : ℝ) : |Real.sinh x| ≤ 1 * Real.exp (1 * |x|) := by
  rw [one_mul, one_mul, Real.abs_sinh, Real.sinh_eq]
  linarith [Real.exp_pos |x|, Real.exp_pos (-|x|)]

theorem cosh_le_exp (x : ℝ) : Real.cosh x ≤ Real.exp |x| := by
  rw [← Real.cosh_abs, Real.cosh_eq]
  have : Real.exp (-|x|) ≤ Real.exp |x| := Real.exp_le_exp.2 (by linarith [abs_nonneg x])
  linarith

theorem tanh_grow (x : ℝ) : |Real.tanh x| ≤ 1 * Real.exp (1 * |x|) := by
  rw [one_mul, one_mul]
  exact (Real.abs_tanh_lt_one x).le.trans (Real.one_le_exp (abs_nonneg _))

end Growth

/-! ### The function of the values at the points -/

section Point
variable {n N : ℕ}

private def top (y : Fin (n + N) → ℝ) : ℝ := ∏ k : Fin n, Real.cosh (y (Fin.castAdd N k))
private def bot (y : Fin (n + N) → ℝ) : ℝ := (∑ l : Fin N, Real.cosh (y (Fin.natAdd n l))) / N

private theorem one_le_bot (hN : 0 < N) (y : Fin (n + N) → ℝ) : 1 ≤ bot y := by
  have h0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [bot, le_div_iff₀ h0, one_mul]
  calc (N : ℝ) = ∑ _l : Fin N, (1 : ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun l _ => Real.one_le_cosh _

private theorem top_pos (y : Fin (n + N) → ℝ) : 0 < top y :=
  Finset.prod_pos fun _ _ => Real.cosh_pos _

private theorem top_contDiff : ContDiff ℝ 1 (top : (Fin (n + N) → ℝ) → ℝ) := by
  unfold top
  exact contDiff_prod fun k _ => Real.contDiff_cosh.comp (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin (n + N) => ℝ) _)

private theorem bot_contDiff : ContDiff ℝ 1 (bot : (Fin (n + N) → ℝ) → ℝ) := by
  unfold bot
  exact (ContDiff.sum fun l _ => Real.contDiff_cosh.comp (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin (n + N) => ℝ) _)).div_const _

private theorem ratio_grow (hN : 0 < N) (r : ℕ) :
    Grow Finset.univ fun y : Fin (n + N) → ℝ => top y / bot y ^ r := by
  refine ⟨1, fun y => ?_⟩
  have h1 := one_le_bot hN y
  rw [abs_of_pos (div_pos (top_pos y) (pow_pos (by linarith) r)), one_mul, one_mul]
  refine (div_le_self (top_pos y).le (one_le_pow₀ h1)).trans ?_
  calc top y ≤ ∏ k : Fin n, Real.exp |y (Fin.castAdd N k)| :=
        Finset.prod_le_prod₀ (fun _ _ => (Real.cosh_pos _).le) fun k _ => cosh_le_exp _
    _ = Real.exp (∑ k : Fin n, |y (Fin.castAdd N k)|) := (Real.exp_sum _ _).symm
    _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        rw [Fin.sum_univ_add]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)

private theorem ratio_cont (hN : 0 < N) (r : ℕ) :
    Continuous fun y : Fin (n + N) → ℝ => top y / bot y ^ r :=
  top_contDiff.continuous.div (bot_contDiff.continuous.pow r) fun y =>
    (pow_pos (by linarith [one_le_bot hN y]) r).ne'

/-- The derivative in the direction `d`. -/
private theorem fderiv_point (hN : 0 < N) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (j : Fin n)
    (y d : Fin (n + N) → ℝ) :
    fderiv ℝ (fun y => f (y (Fin.castAdd N j)) * (top y / bot y ^ n)) y d =
      (d (Fin.castAdd N j) * deriv f (y (Fin.castAdd N j)) + f (y (Fin.castAdd N j)) *
          ∑ k : Fin n, d (Fin.castAdd N k) * Real.tanh (y (Fin.castAdd N k))) *
          (top y / bot y ^ n) -
        n * (f (y (Fin.castAdd N j)) * (top y / bot y ^ (n + 1)) *
          ((∑ l : Fin N, d (Fin.natAdd n l) * Real.sinh (y (Fin.natAdd n l))) / N)) := by
  have hS : ∀ y : Fin (n + N) → ℝ, bot y ≠ 0 := fun y => by linarith [one_le_bot hN y]
  have hΦ : ContDiff ℝ 1 fun y : Fin (n + N) → ℝ =>
      f (y (Fin.castAdd N j)) * (top y / bot y ^ n) :=
    (hf.comp (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin (n + N) => ℝ) _)).mul
      (top_contDiff.div (bot_contDiff.pow n) fun y => pow_ne_zero n (hS y))
  have hline : HasDerivAt (fun t : ℝ => y + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add y
  have hy0 : y + (0 : ℝ) • d = y := by simp
  have h0 : HasDerivAt (fun t : ℝ => (fun y : Fin (n + N) → ℝ =>
      f (y (Fin.castAdd N j)) * (top y / bot y ^ n)) (y + t • d))
      (fderiv ℝ (fun y => f (y (Fin.castAdd N j)) * (top y / bot y ^ n)) y d) 0 := by
    have h : HasFDerivAt (fun y : Fin (n + N) → ℝ => f (y (Fin.castAdd N j)) * (top y / bot y ^ n))
        (fderiv ℝ (fun y => f (y (Fin.castAdd N j)) * (top y / bot y ^ n)) y) (y + (0 : ℝ) • d) := by
      rw [hy0]
      exact (hΦ.differentiable one_ne_zero y).hasFDerivAt
    exact h.comp_hasDerivAt (0 : ℝ) hline
  have hc : ∀ i, HasDerivAt (fun t : ℝ => (y + t • d) i) (d i) 0 := fun i => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (d i)).const_add (y i)
  have h1 : HasDerivAt (fun t : ℝ => f ((y + t • d) (Fin.castAdd N j)))
      (deriv f (y (Fin.castAdd N j)) * d (Fin.castAdd N j)) 0 := by
    have h : HasDerivAt f (deriv f (y (Fin.castAdd N j))) ((y + (0 : ℝ) • d) (Fin.castAdd N j)) := by
      rw [hy0]
      exact (hf.differentiable one_ne_zero _).hasDerivAt
    exact h.comp (0 : ℝ) (hc _)
  have hch : ∀ i, HasDerivAt (fun t : ℝ => Real.cosh ((y + t • d) i))
      (Real.sinh (y i) * d i) 0 := fun i => by
    have h : HasDerivAt Real.cosh (Real.sinh (y i)) ((y + (0 : ℝ) • d) i) := by
      rw [hy0]
      exact Real.hasDerivAt_cosh _
    exact h.comp (0 : ℝ) (hc _)
  have h2 : HasDerivAt (fun t : ℝ => top (y + t • d))
      (top y * ∑ k : Fin n, d (Fin.castAdd N k) * Real.tanh (y (Fin.castAdd N k))) 0 := by
    have h := HasDerivAt.fun_finset_prod (u := Finset.univ)
      fun (k : Fin n) _ => hch (Fin.castAdd N k)
    refine h.congr_deriv ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hy0, top, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Real.tanh_eq_sinh_div_cosh,
      smul_eq_mul]
    field_simp [(Real.cosh_pos (y (Fin.castAdd N k))).ne']
  have h3 : HasDerivAt (fun t : ℝ => bot (y + t • d))
      ((∑ l : Fin N, d (Fin.natAdd n l) * Real.sinh (y (Fin.natAdd n l))) / N) 0 := by
    have h := (HasDerivAt.fun_sum (u := Finset.univ)
      fun (l : Fin N) _ => hch (Fin.natAdd n l)).div_const (N : ℝ)
    refine h.congr_deriv ?_
    congr 1
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have h4 := h1.mul (h2.div (h3.pow n) (by
    change bot (y + (0 : ℝ) • d) ^ n ≠ 0
    exact pow_ne_zero n (hS _)))
  rw [h0.unique h4]
  simp only [hy0, Pi.pow_apply, Pi.div_apply]
  have hpow : (n : ℝ) * bot y ^ (n - 1) = n * bot y ^ n / bot y := by
    rcases n with _ | n
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]
      field_simp [hS y]
  rw [hpow]
  have hb := hS y
  field_simp
  ring

end Point

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : Ω → Hil → ℝ}

/-- The normalization is the mean of `cosh Y` over the points `w`. -/
theorem field_ibp_points (hY : IsField β P Y) {n N : ℕ} (hN : 0 < N) (v : Fin n → Hil)
    (w : Fin N → Hil) (i j : Fin n) {f : ℝ → ℝ} (hf : Test f) {Z : Ω → ℝ}
    (hZ : ∀ ω, Z ω = (∑ l, Real.cosh (Y ω (w l))) / N) :
    ∫ ω, Y ω (v i) * f (Y ω (v j)) * ((∏ k, Real.cosh (Y ω (v k))) / Z ω ^ n) ∂P =
      β ^ 2 * (∫ ω, (inner ℝ (v i) (v j) * deriv f (Y ω (v j)) +
          f (Y ω (v j)) * ∑ l, inner ℝ (v i) (v l) * Real.tanh (Y ω (v l))) *
            ((∏ k, Real.cosh (Y ω (v k))) / Z ω ^ n) ∂P -
        n * ∫ ω, f (Y ω (v j)) * ((∏ k, Real.cosh (Y ω (v k))) / Z ω ^ (n + 1)) *
          ((∑ l, inner ℝ (v i) (w l) * Real.sinh (Y ω (w l))) / N) ∂P) := by
  classical
  obtain ⟨hf1, -, C, hC⟩ := hf
  let u : Fin (n + N) → Hil := Fin.append v w
  have hu1 : ∀ k, u (Fin.castAdd N k) = v k := fun k => Fin.append_left v w k
  have hu2 : ∀ l, u (Fin.natAdd n l) = w l := fun l => Fin.append_right v w l
  let Φ : (Fin (n + N) → ℝ) → ℝ := fun y => f (y (Fin.castAdd N j)) * (top y / bot y ^ n)
  let G₁ : (Fin (n + N) → ℝ) → (Fin (n + N) → ℝ) → ℝ := fun d y =>
    (d (Fin.castAdd N j) * deriv f (y (Fin.castAdd N j)) + f (y (Fin.castAdd N j)) *
      ∑ k : Fin n, d (Fin.castAdd N k) * Real.tanh (y (Fin.castAdd N k))) * (top y / bot y ^ n)
  let G₂ : (Fin (n + N) → ℝ) → (Fin (n + N) → ℝ) → ℝ := fun d y =>
    f (y (Fin.castAdd N j)) * (top y / bot y ^ (n + 1)) *
      ((∑ l : Fin N, d (Fin.natAdd n l) * Real.sinh (y (Fin.natAdd n l))) / N)
  have hfd : ∀ y d, fderiv ℝ Φ y d = G₁ d y - n * G₂ d y := fun y d => fderiv_point hN hf1 j y d
  have hdc : Continuous (deriv f) := hf1.continuous_deriv le_rfl
  have htc : Continuous Real.tanh := by
    have h : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
    rw [h]
    exact Real.continuous_sinh.div Real.continuous_cosh fun x => (Real.cosh_pos x).ne'
  have hfg : Grow Finset.univ fun y : Fin (n + N) → ℝ => f (y (Fin.castAdd N j)) :=
    grow_coord (fun x => (hC x).1) _
  have hdg : Grow Finset.univ fun y : Fin (n + N) → ℝ => deriv f (y (Fin.castAdd N j)) :=
    grow_coord (fun x => (hC x).2) _
  have hG₁c : ∀ d, Continuous (G₁ d) := fun d => by
    refine Continuous.mul ?_ (ratio_cont hN n)
    exact (continuous_const.mul (hdc.comp (continuous_apply _))).add
      ((hf1.continuous.comp (continuous_apply _)).mul
        (continuous_finsetSum _ fun k _ => continuous_const.mul (htc.comp (continuous_apply _))))
  have hG₂c : ∀ d, Continuous (G₂ d) := fun d => by
    refine Continuous.mul ((hf1.continuous.comp (continuous_apply _)).mul (ratio_cont hN (n + 1))) ?_
    exact (continuous_finsetSum _ fun l _ =>
      continuous_const.mul (Real.continuous_sinh.comp (continuous_apply _))).div_const _
  have hG₁g : ∀ d, Grow Finset.univ (G₁ d) := fun d =>
    grow_mul (grow_add (grow_mul (grow_const _) hdg) (grow_mul hfg
      (grow_sum _ fun k => grow_mul (grow_const _) (grow_coord tanh_grow _)))) (ratio_grow hN n)
  have hG₂g : ∀ d, Grow Finset.univ (G₂ d) := fun d => by
    refine grow_mul (grow_mul hfg (ratio_grow hN (n + 1))) ?_
    simp only [div_eq_mul_inv]
    exact grow_mul (grow_sum _ fun l => grow_mul (grow_const _) (grow_coord sinh_grow _))
      (grow_const _)
  have hΦc : ContDiff ℝ 1 Φ :=
    (hf1.comp (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin (n + N) => ℝ) _)).mul (top_contDiff.div (bot_contDiff.pow n) fun y =>
      pow_ne_zero n (by linarith [one_le_bot hN y]))
  have hpdg : ∀ k, Grow Finset.univ (pd k Φ) := fun k => by
    have h : pd k Φ = fun y => G₁ (Pi.single k 1) y + -(n : ℝ) * G₂ (Pi.single k 1) y := by
      funext y; rw [pd, hfd]; ring
    rw [h]
    exact grow_add (hG₁g _) (grow_mul (grow_const _) (hG₂g _))
  -- one constant for the function and all partial derivatives
  have hbound : ∃ C : ℝ, ∀ y, |Φ y| ≤ C * Real.exp (C * ∑ l, |y l|) ∧
      ∀ k, |pd k Φ y| ≤ C * Real.exp (C * ∑ l, |y l|) := by
    obtain ⟨A, hA⟩ := grow_mul hfg (ratio_grow hN n)
    choose B hB using hpdg
    have hA0 := grow_nonneg hA
    have hB0 : ∀ k, 0 ≤ B k := fun k => grow_nonneg (hB k)
    have hmono : ∀ {c c' : ℝ} (y : Fin (n + N) → ℝ), 0 ≤ c → c ≤ c' →
        c * Real.exp (c * ∑ l, |y l|) ≤ c' * Real.exp (c' * ∑ l, |y l|) := fun y h0 h => by
      have h1 := sum_abs_nonneg y
      have h2 := h0.trans h
      gcongr
    refine ⟨A + ∑ k, B k, fun y => ⟨(hA y).trans (hmono y hA0 ?_), fun k =>
      (hB k y).trans (hmono y (hB0 k) ?_)⟩⟩
    · exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => hB0 k)
    · exact (Finset.single_le_sum (fun k _ => hB0 k) (Finset.mem_univ k)).trans
        (le_add_of_nonneg_left hA0)
  have hibp := gaussian_ibp hY (v i) u hΦc hbound
  have htop : ∀ ω, top (fun k => Y ω (u k)) = ∏ k, Real.cosh (Y ω (v k)) := fun ω =>
    Finset.prod_congr rfl fun k _ => by simp only [hu1]
  have hbot : ∀ ω, bot (fun k => Y ω (u k)) = Z ω := fun ω => by
    rw [hZ, bot]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by simp only [hu2]
  let c : Fin (n + N) → ℝ := fun k => inner ℝ (v i) (u k)
  have hpdi : ∀ k, Integrable (fun ω => pd k Φ fun l => Y ω (u l)) P := fun k =>
    field_growth hY u ((hΦc.continuous_fderiv one_ne_zero).clm_apply continuous_const) (hpdg k)
  have hsum : ∑ k, β ^ 2 * inner ℝ (v i) (u k) * ∫ ω, pd k Φ (fun l => Y ω (u l)) ∂P =
      β ^ 2 * ∫ ω, fderiv ℝ Φ (fun l => Y ω (u l)) c ∂P := by
    have h1 : ∀ y, fderiv ℝ Φ y c = ∑ k, c k * pd k Φ y := fun y => by
      have h2 : c = ∑ k, c k • (Pi.single k (1 : ℝ) : Fin (n + N) → ℝ) := by
        funext l; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [h2]
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]; rfl
    simp only [h1]
    rw [integral_finsetSum _ fun k _ => (hpdi k).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul]
    ring
  have hleft : ∫ ω, Y ω (v i) * f (Y ω (v j)) * ((∏ k, Real.cosh (Y ω (v k))) / Z ω ^ n) ∂P =
      ∫ ω, Y ω (v i) * Φ (fun k => Y ω (u k)) ∂P := by
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp only [Φ, htop, hbot, hu1]
    ring
  rw [hleft, hibp, hsum]
  congr 1
  simp only [hfd]
  rw [integral_sub (field_growth hY u (hG₁c c) (hG₁g c))
    ((field_growth hY u (hG₂c c) (hG₂g c)).const_mul _), integral_const_mul]
  simp only [G₁, G₂, htop, hbot, hu1, hu2, c]

end SpinGlass.Sph
