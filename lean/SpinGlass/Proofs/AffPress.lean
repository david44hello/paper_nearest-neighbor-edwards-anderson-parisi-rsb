-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.AffKernels

/-! The pressure on a set of configurations and the free energy of the enriched system at
time one, and the self overlap of a configuration with prescribed bin laws. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass.Aff

/-- The states of a finite set of pairs of configurations. -/
def states (N : Network) (A : Finset (Fin 2 → Spin N)) (i : Fin A.card) (x : Site N) : Vec 2 :=
  spinVec N (A.equivFin.symm i : Fin 2 → Spin N) x

theorem states_mem (N : Network) (A : Finset (Fin 2 → Spin N)) (i : Fin A.card) (x : Site N) :
    states N A i x ∈ spinPairs := by
  intro a
  simp only [states, spinVec, signVal]
  split <;> simp

theorem states_injective (N : Network) (A : Finset (Fin 2 → Spin N)) :
    Function.Injective (states N A) := by
  intro i j h
  refine A.equivFin.symm.injective (Subtype.ext ?_)
  funext a x
  have h1 : states N A i x a = states N A j x a := by rw [h]
  simp only [states, spinVec, signVal] at h1
  cases h2 : (A.equivFin.symm i : Fin 2 → Spin N) a x <;>
    cases h3 : (A.equivFin.symm j : Fin 2 → Spin N) a x <;>
    simp only [h2, h3, if_true, if_false, Bool.false_eq_true] at h1 ⊢ <;> norm_num at h1

/-! ### The first level -/

private lemma moderate_integrable {k : ℕ} {F : Vec k → ℝ} (hF : Moderate F) (Q : Mat k) :
    Integrable F (gauss Q) := by
  obtain ⟨hc, K, hK⟩ := hF
  have h1 := Moderate.integrable_exp ⟨hc, K, hK⟩ Q 0
  have h2 : Moderate fun x => -F x := ⟨hc.neg, K, fun x => by rw [abs_neg]; exact hK x⟩
  have h3 := h2.integrable_exp Q 0
  simp only [zero_add] at h1 h3
  refine (h1.add h3).mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  have e1 := Real.add_one_le_exp (F x)
  have e2 := Real.add_one_le_exp (-F x)
  have e3 := Real.exp_pos (F x)
  have e4 := Real.exp_pos (-F x)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  rcases abs_cases (F x) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

private instance gauss_prob {k : ℕ} (Q : Mat k) : IsProbabilityMeasure (gauss Q) := by
  unfold gauss; infer_instance

/-- Jensen's inequality for one step. -/
private lemma jensen_step {k : ℕ} {F : Vec k → ℝ} (hF : Moderate F) (Q : Mat k) {a : ℝ}
    (ha : 0 < a) : ∫ z, F z ∂gauss Q ≤ logStep a Q F 0 := by
  have hi := moderate_integrable hF Q
  have hG : Moderate fun x => a * F x := by
    obtain ⟨hc, K, hK⟩ := hF
    refine ⟨hc.const_mul a |>.congr fun _ => rfl, a * K, fun x => ?_⟩
    rw [abs_mul, abs_of_pos ha, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hK x) ha.le
  have he := hG.integrable_exp Q 0
  simp only [zero_add] at he
  set I := ∫ z, F z ∂gauss Q
  have h1 : 1 ≤ ∫ z, Real.exp (a * F z) * Real.exp (-(a * I)) ∂gauss Q := by
    have h2 : ∫ z, (1 + (a * F z - a * I)) ∂gauss Q = 1 := by
      have e : Integrable (fun z => a * F z - a * I) (gauss Q) :=
        (hi.const_mul a).sub (integrable_const _)
      rw [integral_add (integrable_const _) e,
        integral_sub (hi.const_mul a) (integrable_const _), integral_const_mul]
      simp [I]
    rw [← h2]
    refine integral_mono ((integrable_const _).add ((hi.const_mul a).sub (integrable_const _)))
      (he.mul_const _) fun z => ?_
    simp only
    rw [← Real.exp_add]
    have := Real.add_one_le_exp (a * F z + -(a * I))
    linarith
  rw [integral_mul_const, Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos _)] at h1
  have h3 := Real.log_le_log (Real.exp_pos _) h1
  rw [Real.log_exp] at h3
  rw [logStep, if_neg ha.ne']
  simp only [zero_add]
  rw [le_inv_mul_iff₀ ha]
  exact h3

private lemma climb_zero {k : ℕ} {a : ℕ → ℝ} {Q : ℕ → Mat k} (f : Vec k → ℝ) (n m : ℕ)
    (h : ∀ i, m ≤ i → Q i = 0) : climb a Q f n m = f := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [climb, ih (m + 1) fun i hi => h i (by omega), h m le_rfl]
    funext x
    exact logStep_zero f x

private lemma times_pos (c : FiniteLevels) (m : ℕ) : 0 < times c m := by
  unfold times
  split_ifs with h
  · rw [← c.first]
    exact c.mono (by simp [Fin.lt_def])
  · exact one_pos

private lemma netQ_eq (N : Network) {k : ℕ} (β : ℝ) (v : Fin k → Site N → Vec 2) (m : ℕ) :
    netQ N β v 1 (fun _ _ => 0) m = if m = 0 then timeKer N β v else 0 := by
  have h : siteKer N v (fun x => actS N (fun _ _ => 0) x (m + 1) - actS N (fun _ _ => 0) x m) =
      0 := by
    ext i j
    simp [siteKer, actS, actM, dotM]
  rw [netQ, h, add_zero, one_smul]

private lemma tot_netQ (N : Network) {k : ℕ} (β : ℝ) (v : Fin k → Site N → Vec 2) {r : ℕ}
    (hr : 1 ≤ r) : tot (netQ N β v 1 fun _ _ => 0) r = timeKer N β v := by
  rw [tot, Finset.sum_congr rfl fun m _ => netQ_eq N β v m, Finset.sum_ite_eq']
  simp; omega

private lemma lse_moderate (k : ℕ) [NeZero k] (c : FiniteLevels) : Moderate (lse : Vec k → ℝ) := by
  have h := start_moderate (k := k) (c := c) fun _ => 0
  have e : start c (fun _ => (0 : Mat k)) = lse := by
    funext x
    simp [start, lse, tot]
  rwa [e] at h

/-- The free energy is at least the mean of the first step without cascade. -/
private lemma phi_ge (C : CascadeRecursion) (β : ℝ) (N : Network) (c : FiniteLevels)
    (hc : 1 ≤ c.r) {k : ℕ} [NeZero k] (v : Fin k → Site N → Vec 2) {M : ℝ}
    (hM : ∀ i, timeKer N β v i i / 2 ≤ M) :
    ∫ z, lse z ∂gauss (timeKer N β v) ≤ Phi c (netQ N β v 1 fun _ _ => 0) + M := by
  set Q := netQ N β v 1 fun _ _ => 0
  have h0 : Q 0 = timeKer N β v := by simp [Q, netQ_eq]
  have hn : ∀ i, 1 ≤ i → Q i = 0 := fun i hi => by
    simp only [Q, netQ_eq]; rw [if_neg (by omega)]
  have hs := start_moderate (k := k) (c := c) Q
  obtain ⟨r, hr⟩ : ∃ r, c.r = r + 1 := ⟨c.r - 1, by omega⟩
  have h1 : Phi c Q = logStep (times c 0) (timeKer N β v) (start c Q) 0 := by
    rw [Phi_eq c C hc, hr, climb, climb_zero _ _ _ hn, h0]
  have h2 := jensen_step hs (timeKer N β v) (times_pos c 0)
  have h3 : ∀ z, lse z ≤ start c Q z + M := fun z => by
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := Finset.univ_nonempty
    rw [lse, start, ← sub_le_iff_le_add, ← Real.log_exp M,
      ← Real.log_div (Finset.sum_pos (fun _ _ => Real.exp_pos _) hne).ne' (Real.exp_pos _).ne']
    refine Real.log_le_log (div_pos (Finset.sum_pos (fun _ _ => Real.exp_pos _) hne)
      (Real.exp_pos _)) ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Real.exp_sub, tot_netQ N β v hc]
    exact Real.exp_le_exp.mpr (by linarith [hM i])
  rw [h1]
  refine le_trans ?_ (add_le_add_left h2 M)
  have h4 := moderate_integrable hs (timeKer N β v)
  calc _ ≤ ∫ z, (start c Q z + M) ∂gauss (timeKer N β v) :=
        integral_mono (moderate_integrable (lse_moderate k c) _) (h4.add (integrable_const _)) h3
    _ = _ := by rw [integral_add h4 (integrable_const _)]; simp

/-! ### The disorder without the diagonal -/

private lemma timeKer_eq (N : Network) {k : ℕ} (β : ℝ) (v : Fin k → Site N → Vec 2)
    (i j : Fin k) : timeKer N β v i j = β ^ 2 / 2 * ∑ x, ∑ y, N.S x y *
      ((v i x 0 * v i y 0 + v i x 1 * v i y 1) * (v j x 0 * v j y 0 + v j x 1 * v j y 1)) := by
  simp only [timeKer, Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [dotM, actM, ovl, outer, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply,
    Fin.sum_univ_two, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

private lemma sum_split {n : ℕ} (F : Fin n → Fin n → ℝ) (h : ∀ x y, F x y = F y x) :
    ∑ x, ∑ y, F x y = 2 * (∑ x, ∑ y, if x < y then F x y else 0) + ∑ x, F x x := by
  have h1 : ∀ x y, F x y = (if x < y then F x y else 0) + (if y < x then F y x else 0) +
      if x = y then F x x else 0 := fun x y => by
    rcases lt_trichotomy x y with hx | hx | hx
    · simp [hx, hx.not_gt, hx.ne]
    · subst hx; simp
    · simp [hx, hx.not_gt, hx.ne', h x y]
  calc _ = ∑ x, ∑ y, ((if x < y then F x y else 0) + (if y < x then F y x else 0) +
        if x = y then F x x else 0) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => h1 x y
    _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        rw [Finset.sum_comm (f := fun x y => if y < x then F y x else 0)]
        ring

/-- The coefficients of the energies. -/
private def coef (N : Network) {k : ℕ} (β : ℝ) (v : Fin k → Site N → Vec 2)
    (p : Site N × Site N) (i : Fin k) : ℝ :=
  if p.1 < p.2 then β * Real.sqrt (N.S p.1 p.2) *
    (v i p.1 0 * v i p.2 0 + v i p.1 1 * v i p.2 1) else 0

private lemma coef_cov (N : Network) {k : ℕ} (β : ℝ) {v : Fin k → Site N → Vec 2}
    (hv : ∀ i x, v i x ∈ spinPairs) (i j : Fin k) :
    (∑ p, coef N β v p i * coef N β v p j) + 2 * β ^ 2 * ∑ x, N.S x x = timeKer N β v i j := by
  rw [timeKer_eq, sum_split _ fun x y => by rw [N.symm x y]; ring]
  have h1 : ∀ x : Site N, N.S x x * ((v i x 0 * v i x 0 + v i x 1 * v i x 1) *
      (v j x 0 * v j x 0 + v j x 1 * v j x 1)) = 4 * N.S x x := fun x => by
    rcases hv i x 0 with a | a <;> rcases hv i x 1 with b | b <;> rcases hv j x 0 with d | d <;>
      rcases hv j x 1 with e | e <;> rw [a, b, d, e] <;> ring
  simp only [h1, ← Finset.mul_sum]
  rw [Fintype.sum_prod_type]
  have h2 : ∀ x y : Site N, coef N β v (x, y) i * coef N β v (x, y) j = β ^ 2 *
      if x < y then N.S x y * ((v i x 0 * v i y 0 + v i x 1 * v i y 1) *
        (v j x 0 * v j y 0 + v j x 1 * v j y 1)) else 0 := fun x y => by
    unfold coef
    split_ifs
    · have := Real.mul_self_sqrt (N.nonneg x y)
      linear_combination β ^ 2 * ((v i x 0 * v i y 0 + v i x 1 * v i y 1) *
        (v j x 0 * v j y 0 + v j x 1 * v j y 1)) * this
    · simp
  simp only [h2, ← Finset.mul_sum]
  ring

private lemma lse_shift {k : ℕ} [NeZero k] (x : Fin k → ℝ) (t : ℝ) :
    lse (WithLp.toLp 2 fun i => x i + t) = lse (WithLp.toLp 2 x) + t := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := Finset.univ_nonempty
  simp only [lse, Real.exp_add, ← Finset.sum_mul]
  rw [Real.log_mul (Finset.sum_pos (fun _ _ => Real.exp_pos _) hne).ne' (Real.exp_pos _).ne',
    Real.log_exp]

/-- The diagonal of `S` adds one common Gaussian variable, which has mean zero. -/
private lemma lse_noise (N : Network) (c : FiniteLevels) {k : ℕ} [NeZero k] (β : ℝ)
    {v : Fin k → Site N → Vec 2} (hv : ∀ i x, v i x ∈ spinPairs) :
    ∫ z, lse z ∂gauss (timeKer N β v) =
      ∫ g, lse (WithLp.toLp 2 fun i => ∑ p, coef N β v p i * g p) ∂noiseLaw N := by
  set κ₀ : ℝ := 2 * β ^ 2 * ∑ x, N.S x x
  have hκ : 0 ≤ κ₀ := mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => N.nonneg x x)
  have hl := lse_moderate k c
  let A : (Site N × Site N) ⊕ Unit → Fin k → ℝ :=
    Sum.elim (coef N β v) fun _ _ => Real.sqrt κ₀
  let B : (Site N × Site N) ⊕ Unit → Fin k → ℝ := Sum.elim (coef N β v) fun _ _ => 0
  have hA : ∀ i j, ∑ b, A b i * A b j = timeKer N β v i j := fun i j => by
    rw [Fintype.sum_sum_type]
    simp only [A, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton,
      Real.mul_self_sqrt hκ]
    exact coef_cov N β hv i j
  have hB : ∀ i j, ∑ b, B b i * B b j = ∑ p, coef N β v p i * coef N β v p j := fun i j => by
    rw [Fintype.sum_sum_type]
    simp [B]
  have hcont : Continuous fun x : Fin k → ℝ => lse (WithLp.toLp 2 x) :=
    hl.1.comp (by fun_prop)
  have h1 := integral_gauss A hA hl.1
  have h2 := integral_affine_eq B (coef N β v) hB hcont
  have h3 : ∀ y, lse (WithLp.toLp 2 (affine A 0 y)) =
      lse (WithLp.toLp 2 (affine B 0 y)) + Real.sqrt κ₀ * y (Sum.inr ()) := fun y => by
    rw [← lse_shift]
    congr 2
    funext i
    simp [affine, A, B, Fintype.sum_sum_type]
  have hmp : MeasurePreserving (fun y : (Site N × Site N) ⊕ Unit → ℝ => y (Sum.inr ()))
      (stdG _) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ => gaussianReal 0 1) (Sum.inr ())
  have hi0 : Integrable (fun y : (Site N × Site N) ⊕ Unit → ℝ => y (Sum.inr ())) (stdG _) :=
    hmp.integrable_comp_of_integrable (g := fun x : ℝ => x) IsGaussian.integrable_id
  have h0 : ∫ y : (Site N × Site N) ⊕ Unit → ℝ, y (Sum.inr ()) ∂stdG _ = 0 := by
    have := hmp.hasLaw.integral_eq
    rw [this]
    exact integral_id_gaussianReal
  have hiB : Integrable (fun y => lse (WithLp.toLp 2 (affine B 0 y))) (stdG _) := by
    have h := map_affine_stdG B (Matrix.of fun i j => ∑ b, B b i * B b j) fun _ _ => rfl
    have hg := moderate_integrable hl (Matrix.of fun i j => ∑ b, B b i * B b j)
    rw [gauss, ← h] at hg
    refine hg.comp_measurable (Continuous.measurable ?_)
    unfold affine
    fun_prop
  rw [h1]
  simp only [h3]
  rw [integral_add hiB (hi0.const_mul _), integral_const_mul, h0, mul_zero, add_zero, h2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  change lse (WithLp.toLp 2 (affine (coef N β v) 0 g)) = _
  congr 2
  funext i
  simp [affine]

private lemma energy_eq (N : Network) (β : ℝ) (A : Finset (Fin 2 → Spin N)) (g : Noise N)
    (i : Fin A.card) : ∑ a, energy β N g ((A.equivFin.symm i : Fin 2 → Spin N) a) =
      ∑ p, coef N β (states N A) p i * g p := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, energy, energy, ← mul_add,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [coef, states, spinVec]
  split_ifs
  · ring
  · ring

/-- Restricting to the first level and Jensen's inequality. -/
theorem pressure_le (C : CascadeRecursion) (β : ℝ) (N : Network) (c : FiniteLevels) (hc : 1 ≤ c.r)
    (A : Finset (Fin 2 → Spin N)) [NeZero A.card] {M : ℝ}
    (hM : ∀ i, timeKer N β (states N A) i i / 2 ≤ M) :
    N.n * pressureOn β N A ≤ Phi c (netQ N β (states N A) 1 fun _ _ => 0) + M := by
  refine le_trans (le_of_eq ?_) (phi_ge C β N c hc (states N A) hM)
  have hn : (N.n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.positive.ne'
  rw [lse_noise N c β (states_mem N A), pressureOn, mul_div_cancel₀ _ hn]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  simp only [lse, ← energy_eq]
  rw [← Finset.sum_coe_sort A,
    ← Equiv.sum_comp A.equivFin.symm (fun σ : A => Real.exp (∑ a, energy β N g (σ.1 a)))]

/-! ### The self overlap -/

/-- The four spin pairs. -/
private def cornerSet : Finset (Vec 2) :=
  Finset.univ.image fun b : Bool × Bool => WithLp.toLp 2 ![signVal b.1, signVal b.2]

private lemma cornerSet_card : cornerSet.card ≤ 4 :=
  Finset.card_image_le.trans (by simp)

private lemma mem_cornerSet {s : Vec 2} : s ∈ cornerSet ↔ s ∈ spinPairs := by
  simp only [cornerSet, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨a, b, rfl⟩ i
    fin_cases i
    · cases a <;> simp [signVal]
    · cases b <;> simp [signVal]
  · intro h
    refine ⟨decide (s 0 = 1), decide (s 1 = 1), ?_⟩
    ext i
    fin_cases i
    · rcases h 0 with h | h <;> simp [signVal, h] <;> norm_num
    · rcases h 1 with h | h <;> simp [signVal, h] <;> norm_num

private lemma dotM_corner {s t : Vec 2} (hs : s ∈ spinPairs) (ht : t ∈ spinPairs) :
    0 ≤ dotM (outer s s) (outer t t) ∧ dotM (outer s s) (outer t t) ≤ 4 := by
  simp only [dotM, outer, Matrix.of_apply, Fin.sum_univ_two]
  rcases hs 0 with a | a <;> rcases hs 1 with b | b <;> rcases ht 0 with d | d <;>
    rcases ht 1 with e | e <;> rw [a, b, d, e] <;> norm_num

private lemma dotM_sum_left {ι : Type*} (s : Finset ι) (f : ι → Mat 2) (B : Mat 2) :
    dotM (∑ i ∈ s, f i) B = ∑ i ∈ s, dotM (f i) B := by
  classical
  induction s using Finset.induction with
  | empty => simp [dotM]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dotM_add_left_h4, ih]

private lemma dotM_sum_right {ι : Type*} (s : Finset ι) (f : ι → Mat 2) (B : Mat 2) :
    dotM B (∑ i ∈ s, f i) = ∑ i ∈ s, dotM B (f i) := by
  rw [dotM_comm_h4, dotM_sum_left]
  exact Finset.sum_congr rfl fun i _ => dotM_comm_h4 _ _

private lemma second_bound {ν : FiniteLaw 2} (hν : ∀ s ∈ ν.supp, s ∈ spinPairs) {t : Vec 2}
    (ht : t ∈ spinPairs) : 0 ≤ dotM ν.second (outer t t) ∧ dotM ν.second (outer t t) ≤ 4 := by
  rw [FiniteLaw.second, dotM_sum_left]
  simp only [dotM_smul_left_h4]
  constructor
  · exact Finset.sum_nonneg fun s hs => mul_nonneg (ν.pos s hs).le (dotM_corner (hν s hs) ht).1
  · calc _ ≤ ∑ s ∈ ν.supp, ν.weight s * 4 := Finset.sum_le_sum fun s hs =>
          mul_le_mul_of_nonneg_left (dotM_corner (hν s hs) ht).2 (ν.pos s hs).le
      _ = 4 := by rw [← Finset.sum_mul, ν.total, one_mul]

open Classical in
private lemma second_eq {ν : FiniteLaw 2} (hν : ∀ s ∈ ν.supp, s ∈ spinPairs) :
    ν.second = ∑ s ∈ cornerSet, ν.mass s • outer s s := by
  rw [FiniteLaw.second]
  have hsub : ν.supp ⊆ cornerSet := fun s hs => mem_cornerSet.mpr (hν s hs)
  rw [← Finset.sum_subset hsub fun s _ hs => by rw [FiniteLaw.mass, if_neg hs, zero_smul]]
  exact Finset.sum_congr rfl fun s hs => by rw [FiniteLaw.mass, if_pos hs]

open Classical in
private lemma outer_eq {t : Vec 2} (ht : t ∈ spinPairs) :
    outer t t = ∑ s ∈ cornerSet, (if t = s then (1 : ℝ) else 0) • outer s s := by
  simp only [ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq, if_pos (mem_cornerSet.mpr ht)]

private lemma abs_avg_le (N : Network) (f : Site N → ℝ) :
    avg N (fun x => |f x|) ≤ Real.sqrt (sqNorm N f) := by
  have hn : (0 : ℝ) < N.n := Nat.cast_pos.mpr N.positive
  refine Real.le_sqrt_of_sq_le ?_
  rw [avg, sqNorm, avg, div_pow, div_le_div_iff₀ (by positivity) hn]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Site N => (1 : ℝ)) fun x => |f x|
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, sq_abs] at h
  nlinarith

private lemma matForm_diff (N : Network) (D d : Site N → Mat 2) :
    matForm N D - matForm N d = avg N fun x => ∑ y, N.S x y * dotM (D x + d x) (D y - d y) := by
  simp only [matForm, avg]
  rw [← sub_div]
  congr 1
  have h : ∑ x, ∑ y, N.S x y * dotM (D x) (d y) = ∑ x, ∑ y, N.S x y * dotM (d x) (D y) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
      rw [N.symm, dotM_comm_h4]
  have h1 : ∀ x y, N.S x y * dotM (D x + d x) (D y - d y) =
      N.S x y * dotM (D x) (D y) - N.S x y * dotM (d x) (d y) -
        (N.S x y * dotM (D x) (d y) - N.S x y * dotM (d x) (D y)) := fun x y => by
    rw [dotM_comm_h4, dotM_sub_left_h4, dotM_comm_h4 _ (D x + d x), dotM_comm_h4 _ (D x + d x),
      dotM_add_left_h4, dotM_add_left_h4]
    ring
  simp only [h1, Finset.sum_sub_distrib]
  rw [h]
  ring

open Classical in
private lemma matForm_near (N : Network) {ν : Site N → FiniteLaw 2} {w : Site N → Vec 2}
    (hν : ∀ x, ∀ s ∈ (ν x).supp, s ∈ spinPairs) (hw : ∀ x, w x ∈ spinPairs) {η : ℝ}
    (h : ∀ s ∈ spinPairs,
      sqNorm N (act N.S fun x => (if w x = s then 1 else 0) - (ν x).mass s) ≤ η) :
    matForm N (fun x => outer (w x) (w x)) ≤
      matForm N (fun x => (ν x).second) + 32 * Real.sqrt η := by
  set z : Vec 2 → Site N → ℝ := fun s x => (if w x = s then 1 else 0) - (ν x).mass s
  have hn : (0 : ℝ) < N.n := Nat.cast_pos.mpr N.positive
  have hz : ∀ x, outer (w x) (w x) - (ν x).second = ∑ s ∈ cornerSet, z s x • outer s s :=
    fun x => by
      rw [outer_eq (hw x), second_eq (hν x), ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by rw [← sub_smul]
  have h1 : ∀ x, ∑ y, N.S x y * dotM (outer (w x) (w x) + (ν x).second)
      (outer (w y) (w y) - (ν y).second) ≤ ∑ s ∈ cornerSet, 8 * |act N.S (z s) x| := fun x => by
    have e : ∑ y, N.S x y * dotM (outer (w x) (w x) + (ν x).second)
        (outer (w y) (w y) - (ν y).second) = ∑ s ∈ cornerSet,
          act N.S (z s) x * dotM (outer (w x) (w x) + (ν x).second) (outer s s) := by
      simp only [hz, dotM_sum_right, dotM_smul_right_h4, act, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun y _ => by ring
    rw [e]
    refine Finset.sum_le_sum fun s hs => ?_
    have hs' := mem_cornerSet.mp hs
    have a1 := dotM_corner (hw x) hs'
    have a2 := second_bound (hν x) hs'
    rw [dotM_add_left_h4]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_of_nonneg (by linarith [a1.1, a2.1])]
    linarith [a1.2, a2.2]
  have h2 : matForm N (fun x => outer (w x) (w x)) - matForm N (fun x => (ν x).second) ≤
      ∑ s ∈ cornerSet, 8 * Real.sqrt η := by
    rw [matForm_diff]
    calc _ ≤ avg N fun x => ∑ s ∈ cornerSet, 8 * |act N.S (z s) x| :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h1 x) hn.le
      _ = ∑ s ∈ cornerSet, 8 * avg N fun x => |act N.S (z s) x| := by
          simp only [avg]
          rw [Finset.sum_comm, Finset.sum_div]
          exact Finset.sum_congr rfl fun s _ => by rw [← Finset.mul_sum, mul_div_assoc]
      _ ≤ _ := Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left
          ((abs_avg_le N _).trans (Real.sqrt_le_sqrt (h s (mem_cornerSet.mp hs)))) (by norm_num)
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  have h3 : (cornerSet.card : ℝ) ≤ 4 := by exact_mod_cast cornerSet_card
  have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 8 * Real.sqrt η)
  linarith

open Classical in
theorem self_form (β : ℝ) (N : Network) (A : Finset (Fin 2 → Spin N)) {ν : Site N → FiniteLaw 2}
    (hν : ∀ x, ∀ s ∈ (ν x).supp, s ∈ spinPairs) {η : ℝ}
    (h : ∀ σ ∈ A, ∀ s ∈ spinPairs,
      sqNorm N (act N.S fun x => (if spinVec N σ x = s then 1 else 0) - (ν x).mass s) ≤ η)
    (i : Fin A.card) :
    timeKer N β (states N A) i i / 2 ≤
      N.n * (β ^ 2 / 4 * (matForm N (fun x => (ν x).second) + 32 * Real.sqrt η)) := by
  have hn : (N.n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.positive.ne'
  have h1 := matForm_near N (w := states N A i) hν (states_mem N A i) (η := η)
    fun s hs => h _ (A.equivFin.symm i).2 s hs
  have h2 : timeKer N β (states N A) i i / 2 =
      N.n * (β ^ 2 / 4 * matForm N fun x => outer (states N A i x) (states N A i x)) := by
    simp only [timeKer, Matrix.of_apply, matForm, avg, ovl, actM, dotM_sum_right,
      dotM_smul_right_h4]
    field_simp
    ring
  rw [h2]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (Nat.cast_nonneg _)

end SpinGlass.Aff
