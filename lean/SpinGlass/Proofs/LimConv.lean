module

public import SpinGlass.Proofs.LimStep

set_option backward.isDefEq.respectTransparency false

/-! Convergence of the steps for converging exponents, covariances and functions. The
exponent may tend to zero, and the covariance may become singular. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open Filter Topology
namespace SpinGlass
variable {k : ℕ} {R : ℝ}

/-- Continuous convergence: `u n (x n) → v x₀` whenever `x n → x₀`. -/
def ConvC {E : Type*} [TopologicalSpace E] (u : ℕ → Vec k → E) (v : Vec k → E) : Prop :=
  ∀ (x : ℕ → Vec k) (x₀ : Vec k), Tendsto x atTop (𝓝 x₀) → Tendsto (fun n => u n (x n)) atTop (𝓝 (v x₀))

/-- Covariances with converging factors. -/
def FactorLim (Q : ℕ → Mat k) (Q₀ : Mat k) : Prop :=
  ∃ (N : ℕ) (M : ℕ → Fin N → Fin k → ℝ) (M₀ : Fin N → Fin k → ℝ),
    (∀ n i j, ∑ β, M n β i * M n β j = Q n i j) ∧ (∀ i j, ∑ β, M₀ β i * M₀ β j = Q₀ i j) ∧
    ∀ β i, Tendsto (fun n => M n β i) atTop (𝓝 (M₀ β i))

private lemma lipW_continuous {f : Vec k → ℝ} (hf : LipW R f) :
    Continuous f := by
  have hLip : LipschitzWith ⟨|R|, abs_nonneg R⟩ f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [dist_eq_norm, Real.norm_eq_abs]
    change |f x - f y| ≤ |R| * ‖x - y‖
    exact (hf x y).trans
      (mul_le_mul_of_nonneg_right (le_abs_self R) (norm_nonneg (x - y)))
  exact hLip.continuous

private lemma limit_lipW {f : ℕ → Vec k → ℝ} {f₀ : Vec k → ℝ}
    (hf : ∀ n, LipW R (f n)) (hc : ConvC f f₀) :
    LipW R f₀ := by
  intro x y
  have hx := hc (fun _ => x) x tendsto_const_nhds
  have hy := hc (fun _ => y) y tendsto_const_nhds
  exact le_of_tendsto (hx.sub hy).abs
    (Filter.Eventually.of_forall fun n => hf n x y)

private lemma convC_continuous
    {E : Type*} [PseudoMetricSpace E]
    {G : ℕ → Vec k → E} {G₀ : Vec k → E}
    (hc : ConvC G G₀) :
    Continuous G₀ := by
  classical
  apply continuous_iff_seqContinuous.mpr
  intro y y₀ hy
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hchoose (j : ℕ) :
      ∃ N : ℕ, ∀ n ≥ N, dist (G n (y j)) (G₀ (y j)) < ε / 2 := by
    exact Metric.tendsto_atTop.mp
      (hc (fun _ => y j) (y j) tendsto_const_nhds)
      (ε / 2) (half_pos hε)
  choose N hN using hchoose
  let m : ℕ → ℕ :=
    Nat.rec (N 0) (fun j p => max (p + 1) (N (j + 1)))
  have hmN (j : ℕ) : N j ≤ m j := by
    cases j with
    | zero => exact le_rfl
    | succ j =>
      change N (j + 1) ≤ max (m j + 1) (N (j + 1))
      exact le_max_right _ _
  have hm : StrictMono m := by
    apply strictMono_nat_of_lt_succ
    intro j
    change m j < max (m j + 1) (N (j + 1))
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  let z : ℕ → Vec k := fun n =>
    @dite (Vec k) (∃ j : ℕ, m j = n) (Classical.propDecidable _)
      (fun h => y (Classical.choose h)) (fun _ => y₀)
  have hz_pos (n : ℕ) (h : ∃ j : ℕ, m j = n) :
      z n = y (Classical.choose h) := by
    simp only [z, dif_pos h]
  have hz_neg (n : ℕ) (h : ¬ ∃ j : ℕ, m j = n) :
      z n = y₀ := by
    simp only [z, dif_neg h]
  have hzm (j : ℕ) : z (m j) = y j := by
    let h : ∃ i : ℕ, m i = m j := ⟨j, rfl⟩
    rw [hz_pos (m j) h]
    exact congrArg y (hm.injective (Classical.choose_spec h))
  have hz : Tendsto z atTop (𝓝 y₀) := by
    apply Metric.tendsto_atTop.mpr
    intro δ hδ
    obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hy δ hδ
    refine ⟨m J, ?_⟩
    intro n hn
    rcases Classical.em (∃ j : ℕ, m j = n) with h | h
    · have hge : J ≤ Classical.choose h := by
        by_contra hnot
        have hlt : m (Classical.choose h) < m J :=
          hm (Nat.lt_of_not_ge hnot)
        rw [Classical.choose_spec h] at hlt
        exact (not_lt_of_ge hn) hlt
      rw [hz_pos n h]
      exact hJ (Classical.choose h) hge
    · rw [hz_neg n h, dist_self]
      exact hδ
  have ht :
      Tendsto (fun j => G (m j) (y j)) atTop (𝓝 (G₀ y₀)) := by
    have ht := (hc z y₀ hz).comp hm.tendsto_atTop
    simpa only [Function.comp_def, hzm] using ht
  obtain ⟨J, hJ⟩ :=
    Metric.tendsto_atTop.mp ht (ε / 2) (half_pos hε)
  refine ⟨J, ?_⟩
  intro j hj
  calc
    dist (G₀ (y j)) (G₀ y₀) ≤
        dist (G₀ (y j)) (G (m j) (y j)) +
          dist (G (m j) (y j)) (G₀ y₀) := dist_triangle _ _ _
    _ = dist (G (m j) (y j)) (G₀ (y j)) +
          dist (G (m j) (y j)) (G₀ y₀) := by
        rw [dist_comm (G₀ (y j)) (G (m j) (y j))]
    _ < ε / 2 + ε / 2 :=
      add_lt_add (hN j (m j) (hmN j)) (hJ j hj)
    _ = ε := add_halves ε

private lemma exp_integral_pos {f : Vec k → ℝ} (hf : LipW R f)
    (a : ℝ) (Q : Mat k) (x : Vec k) :
    0 < ∫ z, Real.exp (a * f (x + z)) ∂gauss Q := by
  have hs :
      Function.support (fun z : Vec k => Real.exp (a * f (x + z))) = Set.univ := by
    ext z
    simp [Function.support]
  apply (integral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun z : Vec k =>
      (Real.exp_pos (a * f (x + z))).le)
    (hf.integrable_exp a Q x)).2
  simp [hs, gauss]

private lemma exp_weight_le {f : Vec k → ℝ} (hf : LipW R f)
    (a : ℝ) (x x₀ z : Vec k) (hx : ‖x - x₀‖ ≤ 1) :
    Real.exp (a * f (x + z)) ≤
      Real.exp (|a| * |R|) * Real.exp (a * f (x₀ + z)) := by
  have hd :
      |f (x + z) - f (x₀ + z)| ≤ |R| * ‖x - x₀‖ := by
    have h := (hf (x + z) (x₀ + z)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self R)
        (norm_nonneg ((x + z) - (x₀ + z))))
    have hs : (x + z) - (x₀ + z) = x - x₀ := by abel
    rw [hs] at h
    exact h
  have hd' : |f (x + z) - f (x₀ + z)| ≤ |R| := by
    calc
      _ ≤ |R| * ‖x - x₀‖ := hd
      _ ≤ |R| * 1 := mul_le_mul_of_nonneg_left hx (abs_nonneg R)
      _ = |R| := mul_one _
  have hm :
      a * (f (x + z) - f (x₀ + z)) ≤ |a| * |R| := by
    calc
      _ ≤ |a * (f (x + z) - f (x₀ + z))| := le_abs_self _
      _ = |a| * |f (x + z) - f (x₀ + z)| := abs_mul _ _
      _ ≤ |a| * |R| := mul_le_mul_of_nonneg_left hd' (abs_nonneg a)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith

private lemma weighted_integral_continuous {a : ℝ} (Q : Mat k)
    {f : Vec k → ℝ} (hf : LipW R f)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {G : Vec k → E} {C : ℝ}
    (hG : Continuous G) (hb : ∀ x, ‖G x‖ ≤ C) :
    Continuous (fun x : Vec k =>
      ∫ z, Real.exp (a * f (x + z)) • G (x + z) ∂gauss Q) := by
  have hfc : Continuous f := lipW_continuous hf
  have hC : 0 ≤ C := (norm_nonneg (G 0)).trans (hb 0)
  have hcont (x : Vec k) :
      Continuous (fun z : Vec k =>
        Real.exp (a * f (x + z)) • G (x + z)) :=
    (Real.continuous_exp.comp
      (continuous_const.mul
        (hfc.comp (continuous_const.add continuous_id)))).smul
      (hG.comp (continuous_const.add continuous_id))
  rw [continuous_iff_continuousAt]
  intro x₀
  let b : Vec k → ℝ := fun z =>
    C * (Real.exp (|a| * |R|) * Real.exp (a * f (x₀ + z)))
  have hi : Integrable b (gauss Q) :=
    ((hf.integrable_exp a Q x₀).const_mul
      (Real.exp (|a| * |R|))).const_mul C
  have hnear : ∀ᶠ x : Vec k in 𝓝 x₀, ‖x - x₀‖ ≤ 1 := by
    filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
    have hx' : ‖x - x₀‖ < (1 : ℝ) := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hx
    exact hx'.le
  refine continuousAt_of_dominated (bound := b) ?_ ?_ hi ?_
  · exact Filter.Eventually.of_forall fun x =>
      (hcont x).aestronglyMeasurable
  · filter_upwards [hnear] with x hx
    apply Filter.Eventually.of_forall
    intro z
    change ‖Real.exp (a * f (x + z)) • G (x + z)‖ ≤
      C * (Real.exp (|a| * |R|) * Real.exp (a * f (x₀ + z)))
    calc
      _ = Real.exp (a * f (x + z)) * ‖G (x + z)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      _ ≤ Real.exp (a * f (x + z)) * C :=
        mul_le_mul_of_nonneg_left (hb (x + z)) (Real.exp_pos _).le
      _ ≤ (Real.exp (|a| * |R|) *
          Real.exp (a * f (x₀ + z))) * C :=
        mul_le_mul_of_nonneg_right (exp_weight_le hf a x x₀ z hx) hC
      _ = C * (Real.exp (|a| * |R|) *
          Real.exp (a * f (x₀ + z))) := mul_comm _ _
  · apply Filter.Eventually.of_forall
    intro z
    have hh : Continuous (fun x : Vec k =>
        Real.exp (a * f (x + z)) • G (x + z)) :=
      (Real.continuous_exp.comp
        (continuous_const.mul
          (hfc.comp (continuous_id.add continuous_const)))).smul
        (hG.comp (continuous_id.add continuous_const))
    exact hh.continuousAt

private lemma tiltStep_norm_le {a : ℝ} (Q : Mat k)
    {f : Vec k → ℝ} (hf : LipW R f)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {G : Vec k → E} {C : ℝ} (hb : ∀ x, ‖G x‖ ≤ C) (x : Vec k) :
    ‖tiltStep a Q f G x‖ ≤ C := by
  have hp := exp_integral_pos hf a Q x
  have hn :
      ‖∫ z, Real.exp (a * f (x + z)) • G (x + z) ∂gauss Q‖ ≤
        C * (∫ z, Real.exp (a * f (x + z)) ∂gauss Q) := by
    calc
      _ ≤ ∫ z, C * Real.exp (a * f (x + z)) ∂gauss Q := by
        apply norm_integral_le_of_norm_le
          ((hf.integrable_exp a Q x).const_mul C)
        apply Filter.Eventually.of_forall
        intro z
        calc
          _ = Real.exp (a * f (x + z)) * ‖G (x + z)‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          _ ≤ Real.exp (a * f (x + z)) * C :=
            mul_le_mul_of_nonneg_left (hb (x + z)) (Real.exp_pos _).le
          _ = C * Real.exp (a * f (x + z)) := mul_comm _ _
      _ = C * (∫ z, Real.exp (a * f (x + z)) ∂gauss Q) := by
        rw [integral_const_mul]
  unfold tiltStep
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
  calc
    _ ≤ (∫ z, Real.exp (a * f (x + z)) ∂gauss Q)⁻¹ *
        (C * (∫ z, Real.exp (a * f (x + z)) ∂gauss Q)) :=
      mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hp.le)
    _ = C := by
      rw [mul_left_comm, inv_mul_cancel₀ (ne_of_gt hp), mul_one]

private lemma continuous_toLp_local :
    Continuous (WithLp.toLp 2 : (Fin k → ℝ) → Vec k) := by
  let L : (Fin k → ℝ) →ₗ[ℝ] Vec k :=
    { toFun := WithLp.toLp 2
      map_add' := fun u v => by
        ext i
        rfl
      map_smul' := fun c u => by
        ext i
        rfl }
  exact (LinearMap.toContinuousLinearMap L).continuous

private def factorLinearMap {N : ℕ} (M : Fin N → Fin k → ℝ) :
    (Fin N → ℝ) →ₗ[ℝ] Vec k where
  toFun y := WithLp.toLp 2 (affine M 0 y)
  map_add' u v := by
    ext i
    change (0 : ℝ) + ∑ β, M β i * (u β + v β) =
      ((0 : ℝ) + ∑ β, M β i * u β) +
        ((0 : ℝ) + ∑ β, M β i * v β)
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    ext i
    change (0 : ℝ) + ∑ β, M β i * (c * u β) =
      c * ((0 : ℝ) + ∑ β, M β i * u β)
    simp only [zero_add, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ => by ring

private lemma continuous_factor {N : ℕ} (M : Fin N → Fin k → ℝ) :
    Continuous (fun y : Fin N → ℝ =>
      WithLp.toLp 2 (affine M 0 y)) := by
  exact (LinearMap.toContinuousLinearMap (factorLinearMap M)).continuous

private lemma factor_tendsto {N : ℕ}
    {M : ℕ → Fin N → Fin k → ℝ} {M₀ : Fin N → Fin k → ℝ}
    (hM : ∀ β i, Tendsto (fun n => M n β i) atTop (𝓝 (M₀ β i)))
    (y : Fin N → ℝ) :
    Tendsto (fun n => WithLp.toLp 2 (affine (M n) 0 y))
      atTop (𝓝 (WithLp.toLp 2 (affine M₀ 0 y))) := by
  have ht :
      Tendsto (fun n => affine (M n) 0 y) atTop (𝓝 (affine M₀ 0 y)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    change Tendsto (fun n => (0 : ℝ) + ∑ β, M n β i * y β)
      atTop (𝓝 ((0 : ℝ) + ∑ β, M₀ β i * y β))
    exact tendsto_const_nhds.add
      (tendsto_finset_sum _ fun β _ => (hM β i).mul_const (y β))
  exact continuous_toLp_local.continuousAt.tendsto.comp ht

private lemma exp_mul_abs_le (c t : ℝ) :
    Real.exp (c * |t|) ≤ Real.exp (c * t) + Real.exp ((-c) * t) := by
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_neg (lt_of_not_ge ht)]
    rw [show c * -t = (-c) * t by ring]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

private lemma integrable_exp_abs_sum (N : ℕ) (c : ℝ) :
    Integrable (fun y : Fin N → ℝ =>
      Real.exp (c * ∑ β, |y β|)) (stdG (Fin N)) := by
  classical
  have hprod (s : Finset (Fin N)) :
      Tame (fun y : Fin N → ℝ =>
        ∏ i ∈ s, (Real.exp (c * y i) + Real.exp ((-c) * y i))) := by
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.prod_empty] using
        (reg_const (W := (Finset.univ : Finset (Fin N))) (1 : ℝ))
    | @insert i s hi hs =>
      have hi' : Tame (fun y : Fin N → ℝ =>
          Real.exp (c * y i) + Real.exp ((-c) * y i)) :=
        (((mild_coord (W := (∅ : Finset (Fin N))) i).const_mul c).exp_tame).add
          (((mild_coord (W := (∅ : Finset (Fin N))) i).const_mul (-c)).exp_tame)
      simpa only [Finset.prod_insert hi] using hi'.mul hs
  have hbound (y : Fin N → ℝ) :
      Real.exp (c * ∑ i, |y i|) ≤
        ∏ i, (Real.exp (c * y i) + Real.exp ((-c) * y i)) := by
    have hprodle (s : Finset (Fin N)) :
        (∏ i ∈ s, Real.exp (c * |y i|)) ≤
          ∏ i ∈ s, (Real.exp (c * y i) + Real.exp ((-c) * y i)) := by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.prod_empty, le_refl]
      | @insert i s hi hs =>
        simp only [Finset.prod_insert hi]
        exact mul_le_mul (exp_mul_abs_le c (y i)) hs
          (Finset.prod_nonneg fun j _ => (Real.exp_pos (c * |y j|)).le)
          (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    calc
      Real.exp (c * ∑ i, |y i|) =
          ∏ i : Fin N, Real.exp (c * |y i|) := by
        rw [Finset.mul_sum, Real.exp_sum]
      _ ≤ ∏ i : Fin N,
          (Real.exp (c * y i) + Real.exp ((-c) * y i)) :=
        hprodle Finset.univ
  have hcont : Continuous (fun y : Fin N → ℝ =>
      Real.exp (c * ∑ i, |y i|)) := by
    fun_prop
  apply ((hprod Finset.univ).integrable).mono' hcont.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro y
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact hbound y

private lemma norm_bound_of_tendsto
    {E : Type*} [NormedAddCommGroup E]
    {u : ℕ → E} {u₀ : E} (hu : Tendsto u atTop (𝓝 u₀)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ‖u n‖ ≤ B := by
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hu 1 zero_lt_one
  let S : ℝ := ∑ j ∈ Finset.range J, ‖u j‖
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => norm_nonneg (u j)
  refine ⟨‖u₀‖ + 1 + S, by positivity, ?_⟩
  intro n
  by_cases hn : n < J
  · have hnS : ‖u n‖ ≤ S :=
      Finset.single_le_sum (fun j _ => norm_nonneg (u j))
        (Finset.mem_range.mpr hn)
    linarith [norm_nonneg u₀]
  · have hd := hJ n (Nat.le_of_not_gt hn)
    have hnorm : ‖u n‖ ≤ ‖u n - u₀‖ + ‖u₀‖ := by
      calc
        ‖u n‖ = ‖(u n - u₀) + u₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖u n - u₀‖ + ‖u₀‖ := norm_add_le _ _
    rw [dist_eq_norm] at hd
    linarith

private lemma factor_uniform_growth {N : ℕ}
    {M : ℕ → Fin N → Fin k → ℝ} {M₀ : Fin N → Fin k → ℝ}
    (hM : ∀ β i, Tendsto (fun n => M n β i) atTop (𝓝 (M₀ β i)))
    {f : ℕ → Vec k → ℝ} {f₀ : Vec k → ℝ}
    (hf : ∀ n, LipW R (f n)) (hc : ConvC f f₀)
    (x : ℕ → Vec k) (x₀ : Vec k) (hx : Tendsto x atTop (𝓝 x₀)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n (y : Fin N → ℝ),
      |f n (x n + WithLp.toLp 2 (affine (M n) 0 y))| ≤
        B * (1 + ∑ β, |y β|) := by
  classical
  obtain ⟨X, hX, hXb⟩ := norm_bound_of_tendsto hx
  obtain ⟨F, hF, hFb⟩ := norm_bound_of_tendsto
    (hc (fun _ : ℕ => (0 : Vec k)) 0 tendsto_const_nhds)
  have hcols (β : Fin N) :
      ∃ D : ℝ, 0 ≤ D ∧ ∀ n,
        ‖WithLp.toLp 2 (affine (M n) 0 (Pi.single β (1 : ℝ)))‖ ≤ D :=
    norm_bound_of_tendsto (factor_tendsto hM (Pi.single β (1 : ℝ)))
  choose D hD hDb using hcols
  let A : ℝ := ∑ β, D β
  have hA : 0 ≤ A := Finset.sum_nonneg fun β _ => hD β
  have hDA (β : Fin N) : D β ≤ A :=
    Finset.single_le_sum (fun γ _ => hD γ) (Finset.mem_univ β)
  have hy (y : Fin N → ℝ) :
      y = ∑ β : Fin N, y β • Pi.single β (1 : ℝ) := by
    ext β
    simp [Pi.single_apply, eq_comm]
  have hz (n : ℕ) (y : Fin N → ℝ) :
      ‖WithLp.toLp 2 (affine (M n) 0 y)‖ ≤ A * ∑ β, |y β| := by
    have hsplit := congrArg (factorLinearMap (M n)) (hy y)
    simp only [map_sum, map_smul] at hsplit
    calc
      ‖WithLp.toLp 2 (affine (M n) 0 y)‖ =
          ‖∑ β : Fin N,
            y β • factorLinearMap (M n) (Pi.single β (1 : ℝ))‖ :=
        congrArg norm hsplit
      _ ≤ ∑ β : Fin N,
          ‖y β • factorLinearMap (M n) (Pi.single β (1 : ℝ))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ β : Fin N, |y β| * A := by
        apply Finset.sum_le_sum
        intro β hβ
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          ((hDb β n).trans (hDA β)) (abs_nonneg (y β))
      _ = A * ∑ β, |y β| := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun β _ => mul_comm _ _
  refine ⟨F + |R| * (X + A),
    add_nonneg hF (mul_nonneg (abs_nonneg R) (add_nonneg hX hA)), ?_⟩
  intro n y
  let z : Vec k := WithLp.toLp 2 (affine (M n) 0 y)
  change |f n (x n + z)| ≤
    (F + |R| * (X + A)) * (1 + ∑ β, |y β|)
  have hz' : ‖z‖ ≤ A * ∑ β, |y β| := hz n y
  have hs : 0 ≤ ∑ β, |y β| :=
    Finset.sum_nonneg fun β _ => abs_nonneg (y β)
  have hF0 : |f n 0| ≤ F := by
    simpa only [Real.norm_eq_abs] using hFb n
  have hfn :
      |f n (x n + z) - f n 0| ≤
        |R| * (X + A * ∑ β, |y β|) := by
    calc
      |f n (x n + z) - f n 0| ≤ R * ‖(x n + z) - 0‖ :=
        hf n (x n + z) 0
      _ ≤ |R| * ‖(x n + z) - 0‖ :=
        mul_le_mul_of_nonneg_right (le_abs_self R) (norm_nonneg _)
      _ = |R| * ‖x n + z‖ := by rw [sub_zero]
      _ ≤ |R| * (‖x n‖ + ‖z‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg R)
      _ ≤ |R| * (X + A * ∑ β, |y β|) :=
        mul_le_mul_of_nonneg_left (add_le_add (hXb n) hz') (abs_nonneg R)
  calc
    |f n (x n + z)| ≤ |f n (x n + z) - f n 0| + |f n 0| := by
      simpa only [sub_add_cancel] using
        (abs_add_le (f n (x n + z) - f n 0) (f n 0))
    _ ≤ |R| * (X + A * ∑ β, |y β|) + F := add_le_add hfn hF0
    _ ≤ (F + |R| * (X + A)) * (1 + ∑ β, |y β|) := by
      nlinarith [mul_nonneg hF hs,
        mul_nonneg (mul_nonneg (abs_nonneg R) hX) hs,
        mul_nonneg (abs_nonneg R) hA]

private lemma factor_exp_bound {N : ℕ}
    {M : ℕ → Fin N → Fin k → ℝ} {M₀ : Fin N → Fin k → ℝ}
    (hM : ∀ β i, Tendsto (fun n => M n β i) atTop (𝓝 (M₀ β i)))
    {f : ℕ → Vec k → ℝ} {f₀ : Vec k → ℝ}
    (hf : ∀ n, LipW R (f n)) (hc : ConvC f f₀)
    (x : ℕ → Vec k) (x₀ : Vec k) (hx : Tendsto x atTop (𝓝 x₀))
    (c : ℝ) :
    ∃ b : (Fin N → ℝ) → ℝ, Integrable b (stdG (Fin N)) ∧
      ∀ n y,
        Real.exp (c * |f n (x n + WithLp.toLp 2 (affine (M n) 0 y))|) ≤ b y := by
  obtain ⟨B, hB, hbound⟩ := factor_uniform_growth hM hf hc x x₀ hx
  let D : ℝ := |c| * B
  refine ⟨fun y => Real.exp D * Real.exp (D * ∑ β, |y β|),
    (integrable_exp_abs_sum N D).const_mul (Real.exp D), ?_⟩
  intro n y
  change Real.exp (c * |f n (x n + WithLp.toLp 2 (affine (M n) 0 y))|) ≤
    Real.exp D * Real.exp (D * ∑ β, |y β|)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  calc
    c * |f n (x n + WithLp.toLp 2 (affine (M n) 0 y))| ≤
        |c| * |f n (x n + WithLp.toLp 2 (affine (M n) 0 y))| :=
      mul_le_mul_of_nonneg_right (le_abs_self c) (abs_nonneg _)
    _ ≤ |c| * (B * (1 + ∑ β, |y β|)) :=
      mul_le_mul_of_nonneg_left (hbound n y) (abs_nonneg c)
    _ = D + D * ∑ β, |y β| := by
      dsimp only [D]
      ring

private lemma weighted_integrals_tendsto
    {a : ℕ → ℝ} {a₀ : ℝ} (ha : ∀ n, 0 ≤ a n ∧ a n ≤ 1)
    (hlim : Tendsto a atTop (𝓝 a₀))
    {Q : ℕ → Mat k} {Q₀ : Mat k} (hQ : FactorLim Q Q₀)
    {f : ℕ → Vec k → ℝ} {f₀ : Vec k → ℝ}
    (hf : ∀ n, LipW R (f n)) (hc : ConvC f f₀)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {G : ℕ → Vec k → E} {G₀ : Vec k → E} {C : ℝ}
    (hG : ∀ n, Continuous (G n) ∧ ∀ x, ‖G n x‖ ≤ C)
    (hcG : ConvC G G₀)
    (x : ℕ → Vec k) (x₀ : Vec k) (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto
      (fun n => ∫ z, Real.exp (a n * f n (x n + z)) ∂gauss (Q n))
      atTop
      (𝓝 (∫ z, Real.exp (a₀ * f₀ (x₀ + z)) ∂gauss Q₀)) ∧
    Tendsto
      (fun n => ∫ z,
        Real.exp (a n * f n (x n + z)) • G n (x n + z) ∂gauss (Q n))
      atTop
      (𝓝 (∫ z, Real.exp (a₀ * f₀ (x₀ + z)) • G₀ (x₀ + z) ∂gauss Q₀)) := by
  rcases hQ with ⟨N, M, M₀, hgram, hgram₀, hM⟩
  let Z (n : ℕ) (y : Fin N → ℝ) : Vec k :=
    WithLp.toLp 2 (affine (M n) 0 y)
  let Z₀ (y : Fin N → ℝ) : Vec k :=
    WithLp.toLp 2 (affine M₀ 0 y)
  have hZ (n : ℕ) : Continuous (Z n) := continuous_factor (M n)
  have htraj (y : Fin N → ℝ) :
      Tendsto (fun n => x n + Z n y) atTop (𝓝 (x₀ + Z₀ y)) :=
    hx.add (factor_tendsto hM y)
  have hG₀ : Continuous G₀ := convC_continuous hcG
  have hC : 0 ≤ C := (norm_nonneg (G 0 0)).trans ((hG 0).2 0)
  obtain ⟨b, hb, hbound⟩ := factor_exp_bound hM hf hc x x₀ hx 1
  have hbexp (n : ℕ) (y : Fin N → ℝ) :
      Real.exp (a n * f n (x n + Z n y)) ≤ b y := by
    calc
      Real.exp (a n * f n (x n + Z n y)) ≤
          Real.exp |f n (x n + Z n y)| := by
        apply Real.exp_le_exp.mpr
        calc
          a n * f n (x n + Z n y) ≤
              a n * |f n (x n + Z n y)| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (ha n).1
          _ ≤ 1 * |f n (x n + Z n y)| :=
            mul_le_mul_of_nonneg_right (ha n).2 (abs_nonneg _)
          _ = |f n (x n + Z n y)| := one_mul _
      _ ≤ b y := by
        simpa only [one_mul] using hbound n y
  have hw (n : ℕ) :
      Continuous (fun z : Vec k => Real.exp (a n * f n (x n + z))) :=
    Real.continuous_exp.comp
      (continuous_const.mul
        ((lipW_continuous (hf n)).comp (continuous_const.add continuous_id)))
  have hw₀ :
      Continuous (fun z : Vec k => Real.exp (a₀ * f₀ (x₀ + z))) :=
    Real.continuous_exp.comp
      (continuous_const.mul
        ((lipW_continuous (limit_lipW hf hc)).comp
          (continuous_const.add continuous_id)))
  have hv (n : ℕ) :
      Continuous (fun z : Vec k =>
        Real.exp (a n * f n (x n + z)) • G n (x n + z)) :=
    (hw n).smul ((hG n).1.comp (continuous_const.add continuous_id))
  have hv₀ :
      Continuous (fun z : Vec k =>
        Real.exp (a₀ * f₀ (x₀ + z)) • G₀ (x₀ + z)) :=
    hw₀.smul (hG₀.comp (continuous_const.add continuous_id))
  have hwe (y : Fin N → ℝ) :
      Tendsto (fun n => Real.exp (a n * f n (x n + Z n y)))
        atTop (𝓝 (Real.exp (a₀ * f₀ (x₀ + Z₀ y)))) :=
    Real.continuous_exp.continuousAt.tendsto.comp
      (hlim.mul (hc _ _ (htraj y)))
  have hIs :
      Tendsto
        (fun n => ∫ y,
          Real.exp (a n * f n (x n + Z n y)) ∂stdG (Fin N))
        atTop
        (𝓝 (∫ y,
          Real.exp (a₀ * f₀ (x₀ + Z₀ y)) ∂stdG (Fin N))) := by
    apply tendsto_integral_of_dominated_convergence b
    · intro n
      exact ((hw n).comp (hZ n)).aestronglyMeasurable
    · exact hb
    · intro n
      apply Filter.Eventually.of_forall
      intro y
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hbexp n y
    · exact Filter.Eventually.of_forall hwe
  have hJs :
      Tendsto
        (fun n => ∫ y,
          Real.exp (a n * f n (x n + Z n y)) •
            G n (x n + Z n y) ∂stdG (Fin N))
        atTop
        (𝓝 (∫ y,
          Real.exp (a₀ * f₀ (x₀ + Z₀ y)) •
            G₀ (x₀ + Z₀ y) ∂stdG (Fin N))) := by
    apply tendsto_integral_of_dominated_convergence (fun y => C * b y)
    · intro n
      exact ((hv n).comp (hZ n)).aestronglyMeasurable
    · exact hb.const_mul C
    · intro n
      apply Filter.Eventually.of_forall
      intro y
      calc
        ‖Real.exp (a n * f n (x n + Z n y)) •
            G n (x n + Z n y)‖ =
            Real.exp (a n * f n (x n + Z n y)) *
              ‖G n (x n + Z n y)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        _ ≤ Real.exp (a n * f n (x n + Z n y)) * C :=
          mul_le_mul_of_nonneg_left
            ((hG n).2 (x n + Z n y)) (Real.exp_pos _).le
        _ ≤ b y * C := mul_le_mul_of_nonneg_right (hbexp n y) hC
        _ = C * b y := mul_comm _ _
    · apply Filter.Eventually.of_forall
      intro y
      exact (hwe y).smul (hcG _ _ (htraj y))
  have hs (n : ℕ) :
      (∫ z, Real.exp (a n * f n (x n + z)) ∂gauss (Q n)) =
        ∫ y, Real.exp (a n * f n (x n + Z n y)) ∂stdG (Fin N) :=
    integral_gauss (M n) (hgram n) (hw n)
  have hs₀ :
      (∫ z, Real.exp (a₀ * f₀ (x₀ + z)) ∂gauss Q₀) =
        ∫ y, Real.exp (a₀ * f₀ (x₀ + Z₀ y)) ∂stdG (Fin N) :=
    integral_gauss M₀ hgram₀ hw₀
  have ht (n : ℕ) :
      (∫ z, Real.exp (a n * f n (x n + z)) •
        G n (x n + z) ∂gauss (Q n)) =
        ∫ y, Real.exp (a n * f n (x n + Z n y)) •
          G n (x n + Z n y) ∂stdG (Fin N) :=
    integral_gauss (M n) (hgram n) (hv n)
  have ht₀ :
      (∫ z, Real.exp (a₀ * f₀ (x₀ + z)) •
        G₀ (x₀ + z) ∂gauss Q₀) =
        ∫ y, Real.exp (a₀ * f₀ (x₀ + Z₀ y)) •
          G₀ (x₀ + Z₀ y) ∂stdG (Fin N) :=
    integral_gauss M₀ hgram₀ hv₀
  constructor
  · simpa only [hs, hs₀] using hIs
  · simpa only [ht, ht₀] using hJs

private def expIncrement (t u : ℝ) : ℝ :=
  if t = 0 then u else t⁻¹ * (Real.exp (t * u) - 1)

private lemma expIncrement_mul (t u : ℝ) :
    t * expIncrement t u = Real.exp (t * u) - 1 := by
  by_cases ht : t = 0
  · simp [expIncrement, ht]
  · simp only [expIncrement, if_neg ht]
    rw [← mul_assoc, mul_inv_cancel₀ ht, one_mul]

private lemma expIncrement_dslope (t u : ℝ) :
    expIncrement t u = u * dslope Real.exp 0 (t * u) := by
  by_cases ht : t = 0
  · subst t
    simp [expIncrement, dslope_same, (Real.hasDerivAt_exp 0).deriv]
  · have hs := sub_smul_dslope Real.exp (0 : ℝ) (t * u)
    simp only [sub_zero, smul_eq_mul, Real.exp_zero] at hs
    apply mul_left_cancel₀ ht
    rw [expIncrement_mul]
    calc
      Real.exp (t * u) - 1 = (t * u) * dslope Real.exp 0 (t * u) := hs.symm
      _ = t * (u * dslope Real.exp 0 (t * u)) := mul_assoc _ _ _

private lemma expIncrement_limit_bound :
    (∀ (t u : ℕ → ℝ) (u₀ : ℝ),
      Tendsto t atTop (𝓝 0) →
      Tendsto u atTop (𝓝 u₀) →
      Tendsto (fun n => expIncrement (t n) (u n)) atTop (𝓝 u₀)) ∧
    (∀ t u : ℝ, 0 ≤ t → t ≤ 1 →
      |expIncrement t u| ≤ Real.exp (2 * |u|)) := by
  constructor
  · intro t u u₀ ht hu
    have hcont : ContinuousAt (dslope Real.exp 0) 0 :=
      continuousAt_dslope_same.mpr (Real.hasDerivAt_exp 0).differentiableAt
    have htu : Tendsto (fun n => t n * u n) atTop (𝓝 (0 : ℝ)) := by
      simpa only [zero_mul] using ht.mul hu
    have hds :
        Tendsto (fun n => dslope Real.exp 0 (t n * u n))
          atTop (𝓝 (1 : ℝ)) := by
      simpa only [Function.comp_def, dslope_same,
        (Real.hasDerivAt_exp 0).deriv, Real.exp_zero]
        using hcont.tendsto.comp htu
    simpa only [expIncrement_dslope, mul_one] using hu.mul hds
  · intro t u ht ht1
    have hu : |u| ≤ Real.exp (2 * |u|) := by
      nlinarith [Real.add_one_le_exp (2 * |u|), abs_nonneg u]
    by_cases hz : t = 0
    · simpa only [expIncrement, if_pos hz] using hu
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hz)
      have hconv :
          Real.exp (t * u) ≤ (1 - t) + t * Real.exp u := by
        have hc : ConvexOn ℝ Set.univ Real.exp := by
          first
          | exact Real.convexOn_exp
          | exact convexOn_exp
          | exact Real.strictConvexOn_exp.convexOn
        have hh := hc.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ u)
          (sub_nonneg.mpr ht1) ht (by ring : (1 - t) + t = 1)
        simpa only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one]
          using hh
      have heq := expIncrement_mul t u
      have hlower : u ≤ expIncrement t u := by
        by_contra h
        have hlt : t * expIncrement t u < t * u :=
          mul_lt_mul_of_pos_left (lt_of_not_ge h) htpos
        nlinarith only [heq, hlt, Real.add_one_le_exp (t * u)]
      have hupper : expIncrement t u ≤ Real.exp u - 1 := by
        by_contra h
        have hlt : t * (Real.exp u - 1) < t * expIncrement t u :=
          mul_lt_mul_of_pos_left (lt_of_not_ge h) htpos
        nlinarith only [heq, hconv, hlt]
      have he : Real.exp u ≤ Real.exp (2 * |u|) := by
        apply Real.exp_le_exp.mpr
        linarith [le_abs_self u, abs_nonneg u]
      apply abs_le.mpr
      constructor
      · exact (neg_le_neg hu).trans ((neg_abs_le u).trans hlower)
      · exact hupper.trans (by linarith)

private lemma scaled_log_dslope (t v : ℝ) :
    (if t = 0 then v else t⁻¹ * Real.log (1 + t * v)) =
      v * dslope Real.log 1 (1 + t * v) := by
  have hdlog : deriv Real.log 1 = 1 := by
    simpa using (Real.hasDerivAt_log (by norm_num : (1 : ℝ) ≠ 0)).deriv
  by_cases ht : t = 0
  · subst t
    simp [dslope_same, hdlog]
  · have hs := sub_smul_dslope Real.log (1 : ℝ) (1 + t * v)
    have hs' :
        (t * v) * dslope Real.log 1 (1 + t * v) =
          Real.log (1 + t * v) := by
      simpa only [add_sub_cancel_left, smul_eq_mul, Real.log_one, sub_zero]
        using hs
    simp only [if_neg ht]
    apply mul_left_cancel₀ ht
    calc
      t * (t⁻¹ * Real.log (1 + t * v)) =
          Real.log (1 + t * v) := by
        rw [← mul_assoc, mul_inv_cancel₀ ht, one_mul]
      _ = (t * v) * dslope Real.log 1 (1 + t * v) := hs'.symm
      _ = t * (v * dslope Real.log 1 (1 + t * v)) := mul_assoc _ _ _

private lemma scaled_log_tendsto
    {t v : ℕ → ℝ} {v₀ : ℝ}
    (ht : Tendsto t atTop (𝓝 0))
    (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto
      (fun n => if t n = 0 then v n
        else (t n)⁻¹ * Real.log (1 + t n * v n))
      atTop (𝓝 v₀) := by
  have hdlog : deriv Real.log 1 = 1 := by
    simpa using (Real.hasDerivAt_log (by norm_num : (1 : ℝ) ≠ 0)).deriv
  have hcont : ContinuousAt (dslope Real.log 1) 1 :=
    continuousAt_dslope_same.mpr
      (Real.hasDerivAt_log (by norm_num : (1 : ℝ) ≠ 0)).differentiableAt
  have harg :
      Tendsto (fun n => 1 + t n * v n) atTop (𝓝 (1 : ℝ)) := by
    simpa only [zero_mul, add_zero] using
      (tendsto_const_nhds.add (ht.mul hv) :
        Tendsto (fun n => (1 : ℝ) + t n * v n) atTop (𝓝 (1 + 0 * v₀)))
  have hds :
      Tendsto (fun n => dslope Real.log 1 (1 + t n * v n))
        atTop (𝓝 (1 : ℝ)) := by
    simpa only [Function.comp_def, dslope_same, hdlog] using hcont.tendsto.comp harg
  simpa only [scaled_log_dslope, mul_one] using hv.mul hds

private lemma logStep_tendsto_zero
    {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n ∧ a n ≤ 1)
    (hlim : Tendsto a atTop (𝓝 (0 : ℝ)))
    {Q : ℕ → Mat k} {Q₀ : Mat k} (hQ : FactorLim Q Q₀)
    {f : ℕ → Vec k → ℝ} {f₀ : Vec k → ℝ}
    (hf : ∀ n, LipW R (f n)) (hc : ConvC f f₀) :
    ConvC (fun n => logStep (a n) (Q n) (f n)) (logStep 0 Q₀ f₀) := by
  intro x x₀ hx
  rcases hQ with ⟨N, M, M₀, hgram, hgram₀, hM⟩
  let Z (n : ℕ) (y : Fin N → ℝ) : Vec k :=
    WithLp.toLp 2 (affine (M n) 0 y)
  let Z₀ (y : Fin N → ℝ) : Vec k :=
    WithLp.toLp 2 (affine M₀ 0 y)
  let u (n : ℕ) (y : Fin N → ℝ) : ℝ := f n (x n + Z n y)
  let u₀ (y : Fin N → ℝ) : ℝ := f₀ (x₀ + Z₀ y)
  let v (n : ℕ) (y : Fin N → ℝ) : ℝ := expIncrement (a n) (u n y)
  have hfn (n : ℕ) : Continuous (fun z : Vec k => f n (x n + z)) :=
    (lipW_continuous (hf n)).comp (continuous_const.add continuous_id)
  have huc (n : ℕ) : Continuous (u n) :=
    (lipW_continuous (hf n)).comp
      (continuous_const.add (continuous_factor (M n)))
  have hul (y : Fin N → ℝ) :
      Tendsto (fun n => u n y) atTop (𝓝 (u₀ y)) :=
    hc _ _ (hx.add (factor_tendsto hM y))
  have hvc (n : ℕ) : Continuous (v n) := by
    by_cases hn : a n = 0
    · simpa only [v, expIncrement, if_pos hn] using huc n
    · change Continuous (fun y => expIncrement (a n) (u n y))
      simp only [expIncrement, if_neg hn]
      exact continuous_const.mul
        ((Real.continuous_exp.comp
          (continuous_const.mul (huc n))).sub continuous_const)
  obtain ⟨b, hb, hbound⟩ := factor_exp_bound hM hf hc x x₀ hx 2
  have hvbound (n : ℕ) (y : Fin N → ℝ) :
      ‖v n y‖ ≤ b y := by
    rw [Real.norm_eq_abs]
    exact
      (expIncrement_limit_bound.2 (a n) (u n y) (ha n).1 (ha n).2).trans
        (hbound n y)
  have hvi (n : ℕ) : Integrable (v n) (stdG (Fin N)) := by
    apply hb.mono' (hvc n).aestronglyMeasurable
    exact Filter.Eventually.of_forall (hvbound n)
  have hvl (y : Fin N → ℝ) :
      Tendsto (fun n => v n y) atTop (𝓝 (u₀ y)) :=
    expIncrement_limit_bound.1 a (fun n => u n y) (u₀ y) hlim (hul y)
  let K : ℕ → ℝ := fun n => ∫ y, v n y ∂stdG (Fin N)
  have hK :
      Tendsto K atTop (𝓝 (∫ y, u₀ y ∂stdG (Fin N))) := by
    apply tendsto_integral_of_dominated_convergence b
    · intro n
      exact (hvc n).aestronglyMeasurable
    · exact hb
    · intro n
      exact Filter.Eventually.of_forall (hvbound n)
    · exact Filter.Eventually.of_forall hvl
  have hI (n : ℕ) :
      (∫ y, Real.exp (a n * u n y) ∂stdG (Fin N)) =
        1 + a n * K n := by
    have heq (y : Fin N → ℝ) :
        Real.exp (a n * u n y) = 1 + a n * v n y := by
      have he := expIncrement_mul (a n) (u n y)
      change a n * v n y = Real.exp (a n * u n y) - 1 at he
      linarith
    calc
      (∫ y, Real.exp (a n * u n y) ∂stdG (Fin N)) =
          ∫ y, (1 : ℝ) + a n * v n y ∂stdG (Fin N) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall heq
      _ = 1 + a n * K n := by
        rw [integral_add (integrable_const 1) ((hvi n).const_mul (a n)),
          integral_const_mul]
        simp [K]
  have hval (n : ℕ) :
      logStep (a n) (Q n) (f n) (x n) =
        if a n = 0 then K n
        else (a n)⁻¹ * Real.log (1 + a n * K n) := by
    by_cases hn : a n = 0
    · simp only [logStep, if_pos hn]
      rw [integral_gauss (M n) (hgram n) (hfn n)]
      change (∫ y, u n y ∂stdG (Fin N)) =
        ∫ y, v n y ∂stdG (Fin N)
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro y
      simp only [v, expIncrement, if_pos hn]
    · simp only [logStep, if_neg hn]
      have hfe :
          Continuous (fun z : Vec k => Real.exp (a n * f n (x n + z))) :=
        Real.continuous_exp.comp (continuous_const.mul (hfn n))
      rw [integral_gauss (M n) (hgram n) hfe]
      change (a n)⁻¹ *
          Real.log (∫ y, Real.exp (a n * u n y) ∂stdG (Fin N)) =
        (a n)⁻¹ * Real.log (1 + a n * K n)
      rw [hI n]
  have htarget :
      logStep 0 Q₀ f₀ x₀ = ∫ y, u₀ y ∂stdG (Fin N) := by
    simp only [logStep, if_pos rfl]
    exact integral_gauss M₀ hgram₀
      ((lipW_continuous (limit_lipW hf hc)).comp
        (continuous_const.add continuous_id))
  have hmain := scaled_log_tendsto hlim hK
  change Tendsto (fun n => logStep (a n) (Q n) (f n) (x n))
    atTop (𝓝 (logStep 0 Q₀ f₀ x₀))
  simpa only [hval, htarget] using hmain

theorem logStep_tendsto {a : ℕ → ℝ} {a₀ : ℝ} (ha : ∀ n, 0 ≤ a n ∧ a n ≤ 1)
    (hlim : Tendsto a atTop (𝓝 a₀)) {Q : ℕ → Mat k} {Q₀ : Mat k} (hQ : FactorLim Q Q₀)
    {f : ℕ → Vec k → ℝ} {f₀ : Vec k → ℝ} (hf : ∀ n, LipW R (f n)) (hc : ConvC f f₀) :
    ConvC (fun n => logStep (a n) (Q n) (f n)) (logStep a₀ Q₀ f₀) := by
  by_cases hz : a₀ = 0
  · subst a₀
    exact logStep_tendsto_zero ha hlim hQ hf hc
  intro x x₀ hx
  have hmoment := weighted_integrals_tendsto ha hlim hQ hf hc
    (G := fun (_ : ℕ) (_ : Vec k) => (1 : ℝ))
    (G₀ := fun _ : Vec k => (1 : ℝ))
    (C := 1)
    (fun _ => ⟨continuous_const, fun _ => by simp⟩)
    (by
      intro y y₀ hy
      exact tendsto_const_nhds)
    x x₀ hx
  have hI := hmoment.1
  have hp := exp_integral_pos (limit_lipW hf hc) a₀ Q₀ x₀
  have hlog :
      Tendsto
        (fun n => Real.log
          (∫ z, Real.exp (a n * f n (x n + z)) ∂gauss (Q n)))
        atTop
        (𝓝 (Real.log
          (∫ z, Real.exp (a₀ * f₀ (x₀ + z)) ∂gauss Q₀))) :=
    (Real.continuousAt_log (ne_of_gt hp)).tendsto.comp hI
  have hmain := (hlim.inv₀ hz).mul hlog
  have hne : ∀ᶠ n in atTop, a n ≠ 0 :=
    hlim.eventually (eventually_ne_nhds hz)
  change Tendsto (fun n => logStep (a n) (Q n) (f n) (x n))
    atTop (𝓝 (logStep a₀ Q₀ f₀ x₀))
  rw [show logStep a₀ Q₀ f₀ x₀ =
      a₀⁻¹ * Real.log
        (∫ z, Real.exp (a₀ * f₀ (x₀ + z)) ∂gauss Q₀) by
    simp only [logStep, if_neg hz]]
  apply hmain.congr'
  filter_upwards [hne] with n hn
  simp only [logStep, if_neg hn]

theorem tiltStep_tendsto {a : ℕ → ℝ} {a₀ : ℝ} (ha : ∀ n, 0 ≤ a n ∧ a n ≤ 1)
    (hlim : Tendsto a atTop (𝓝 a₀)) {Q : ℕ → Mat k} {Q₀ : Mat k} (hQ : FactorLim Q Q₀)
    {f : ℕ → Vec k → ℝ} {f₀ : Vec k → ℝ} (hf : ∀ n, LipW R (f n)) (hc : ConvC f f₀)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {G : ℕ → Vec k → E} {G₀ : Vec k → E}
    {C : ℝ} (hG : ∀ n, Continuous (G n) ∧ ∀ x, ‖G n x‖ ≤ C) (hcG : ConvC G G₀) :
    ConvC (fun n => tiltStep (a n) (Q n) (f n) (G n)) (tiltStep a₀ Q₀ f₀ G₀) := by
  intro x x₀ hx
  obtain ⟨hI, hJ⟩ :=
    weighted_integrals_tendsto ha hlim hQ hf hc hG hcG x x₀ hx
  have hp := exp_integral_pos (limit_lipW hf hc) a₀ Q₀ x₀
  simpa only [tiltStep] using (hI.inv₀ (ne_of_gt hp)).smul hJ

theorem tiltStep_bounded {a : ℝ} (Q : Mat k) {f : Vec k → ℝ} (hf : LipW R f)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {G : Vec k → E} {C : ℝ}
    (hG : Continuous G) (hb : ∀ x, ‖G x‖ ≤ C) :
    Continuous (tiltStep a Q f G) ∧ ∀ x, ‖tiltStep a Q f G x‖ ≤ C := by
  constructor
  · have hden : Continuous (fun x : Vec k =>
        ∫ z, Real.exp (a * f (x + z)) ∂gauss Q) := by
      simpa only [smul_eq_mul, mul_one] using
        (weighted_integral_continuous (a := a) Q hf
          (G := fun _ : Vec k => (1 : ℝ)) (C := 1)
          continuous_const (fun _ => by simp))
    have hnum := weighted_integral_continuous (a := a) Q hf hG hb
    rw [continuous_iff_continuousAt]
    intro x
    have hh :=
      (hden.continuousAt.inv₀
        (ne_of_gt (exp_integral_pos hf a Q x))).smul hnum.continuousAt
    convert hh using 1 <;> (ext y; rfl)
  · intro x
    exact tiltStep_norm_le Q hf hb x

end SpinGlass
