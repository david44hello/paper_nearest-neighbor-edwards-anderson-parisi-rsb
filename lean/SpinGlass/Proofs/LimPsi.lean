-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimDefs

/-! Gaussian means depend continuously on the covariance. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Cav

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem int_exp_abs (c : ℝ) :
    Integrable (fun g : ι → ℝ => Real.exp (c * ∑ e, |g e|)) (stdG ι) := by
  have h : ∀ e : ι, Integrable (fun x : ℝ => Real.exp (c * |x|)) (gaussianReal 0 1) := fun _ =>
    integrable_exp_mul_abs (integrable_exp_mul_gaussianReal c)
      (integrable_exp_mul_gaussianReal (-c))
  have h2 := Integrable.fintype_prod (μ := fun _ : ι => gaussianReal 0 1) h
  refine h2.congr (Eventually.of_forall fun g => ?_)
  simp only [Finset.mul_sum, Real.exp_sum]

/-- The linear map with the matrix `R`. -/
private def lin (R : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) : ℝ := ∑ j, R i j * x j

omit [DecidableEq ι] in
private theorem lin_cont (R : Matrix ι ι ℝ) : Continuous (lin R) :=
  continuous_pi fun i => continuous_finsetSum _ fun e _ =>
    continuous_const.mul (continuous_apply e)

omit [DecidableEq ι] in
/-- A bound that is uniform over matrices with bounded entries. -/
private theorem lin_bound {Φ : (ι → ℝ) → ℝ} {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ z, |Φ z| ≤ D * Real.exp (D * ∑ i, |z i|)) {K : ℝ} {R : Matrix ι ι ℝ}
    (hR : ∀ i j, |R i j| ≤ K) (x : ι → ℝ) :
    |Φ (lin R x)| ≤ D * Real.exp (D * (Fintype.card ι * K) * ∑ i, |x i|) := by
  refine (hD _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hD0)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hD0
  calc ∑ i, |lin R x i| ≤ ∑ _i : ι, K * ∑ j, |x j| := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hR i j) (abs_nonneg _)
    _ = Fintype.card ι * K * ∑ i, |x i| := by simp [mul_assoc]

open scoped MatrixOrder in
private theorem gaussMean_eq (Q : Matrix ι ι ℝ) {Φ : (ι → ℝ) → ℝ} (hΦ : Continuous Φ) :
    gaussMean Q Φ = ∫ x, Φ (lin (CFC.sqrt Q) x) ∂stdG ι := by
  have hc : Continuous fun z : EuclideanSpace ℝ ι => Φ fun i => z i :=
    hΦ.comp (continuous_pi fun i => by fun_prop)
  have hm : Measurable fun x : EuclideanSpace ℝ ι =>
      (0 : EuclideanSpace ℝ ι) + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Q) x := by fun_prop
  unfold gaussMean multivariateGaussian
  refine (integral_map hm.aemeasurable hc.aestronglyMeasurable).trans ?_
  rw [← map_pi_eq_stdGaussian]
  have ht : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) := by fun_prop
  refine (integral_map ht.aemeasurable (hc.measurable.comp hm).aestronglyMeasurable).trans ?_
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  refine congrArg Φ (funext fun i => ?_)
  have h1 : (0 : EuclideanSpace ℝ ι) + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Q)
      (WithLp.toLp 2 x) = WithLp.toLp 2 ((CFC.sqrt Q).mulVec x) := by
    rw [zero_add, Matrix.toEuclideanCLM_toLp]
  exact congrArg (fun z : EuclideanSpace ℝ ι => z i) h1

section
open scoped MatrixOrder Matrix.Norms.L2Operator

private theorem sqrt_cont :
    ContinuousOn (fun Q : Matrix ι ι ℝ => CFC.sqrt Q) {Q | Q.PosSemidef} := by
  have h : ContinuousOn (CFC.sqrt : Matrix ι ι ℝ → Matrix ι ι ℝ) {Q | 0 ≤ Q} :=
    CFC.continuousOn_sqrt
  refine h.mono fun Q hQ => ?_
  exact Matrix.nonneg_iff_posSemidef.mpr hQ

end

omit [Fintype ι] [DecidableEq ι] in
private theorem tail_nonneg [Fintype ι] {Φ : (ι → ℝ) → ℝ} {D : ℝ}
    (hD : ∀ z, |Φ z| ≤ D * Real.exp (D * ∑ i, |z i|)) : 0 ≤ D := by
  have := (abs_nonneg _).trans (hD 0)
  simpa using this

open scoped MatrixOrder in
theorem gaussMean_continuousOn {Φ : (ι → ℝ) → ℝ} (hΦ : Continuous Φ) (hb : Tail Φ) :
    ContinuousOn (fun Q : Matrix ι ι ℝ => gaussMean Q Φ) {Q | Q.PosSemidef} := by
  obtain ⟨D, hD⟩ := hb
  have hD0 := tail_nonneg hD
  intro Q₀ hQ₀
  have hs : Tendsto (fun Q : Matrix ι ι ℝ => CFC.sqrt Q) (𝓝[{Q | Q.PosSemidef}] Q₀)
      (𝓝 (CFC.sqrt Q₀)) := sqrt_cont Q₀ hQ₀
  have hent : ∀ i j, Tendsto (fun Q : Matrix ι ι ℝ => CFC.sqrt Q i j)
      (𝓝[{Q | Q.PosSemidef}] Q₀) (𝓝 (CFC.sqrt Q₀ i j)) := fun i j => by
    have hij : Continuous fun A : Matrix ι ι ℝ => A i j := continuous_id.matrix_elem i j
    exact (hij.tendsto _).comp hs
  set K : ℝ := (∑ i, ∑ j, |CFC.sqrt Q₀ i j|) + 1 with hK
  have hev : ∀ᶠ Q in 𝓝[{Q : Matrix ι ι ℝ | Q.PosSemidef}] Q₀, ∀ i j,
      |(CFC.sqrt Q : Matrix ι ι ℝ) i j| ≤ K := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have h1 : |CFC.sqrt Q₀ i j| < K := by
      have h2 : |CFC.sqrt Q₀ i j| ≤ ∑ j, |CFC.sqrt Q₀ i j| :=
        Finset.single_le_sum (f := fun j => |CFC.sqrt Q₀ i j|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ j)
      have h3 : ∑ j, |CFC.sqrt Q₀ i j| ≤ ∑ i, ∑ j, |CFC.sqrt Q₀ i j| :=
        Finset.single_le_sum (f := fun i => ∑ j, |CFC.sqrt Q₀ i j|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      rw [hK]; linarith
    filter_upwards [(hent i j).abs.eventually (gt_mem_nhds h1)] with Q hQ using hQ.le
  change Tendsto (fun Q : Matrix ι ι ℝ => gaussMean Q Φ) (𝓝[{Q | Q.PosSemidef}] Q₀)
    (𝓝 (gaussMean Q₀ Φ))
  simp only [gaussMean_eq _ hΦ]
  have hfc : FirstCountableTopology (Matrix ι ι ℝ) :=
    inferInstanceAs (FirstCountableTopology (ι → ι → ℝ))
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => D * Real.exp (D * (Fintype.card ι * K) * ∑ i, |x i|))
    (Eventually.of_forall fun Q => (hΦ.comp (lin_cont _)).aestronglyMeasurable) ?_
    ((int_exp_abs _).const_mul D) (Eventually.of_forall fun x => ?_)
  · filter_upwards [hev] with Q hQ
    exact Eventually.of_forall fun x => lin_bound hD0 hD hQ x
  · refine (hΦ.tendsto _).comp (tendsto_pi_nhds.mpr fun i => ?_)
    exact tendsto_finsetSum _ fun j _ => (hent i j).mul_const _

open scoped MatrixOrder in
theorem gaussMean_bound {Φ : (ι → ℝ) → ℝ} (hΦ : Continuous Φ) (hb : Tail Φ) (B : ℝ) :
    ∃ K : ℝ, ∀ Q : Matrix ι ι ℝ, (∀ i j, |Q i j| ≤ B) → |gaussMean Q Φ| ≤ K := by
  obtain ⟨D, hD⟩ := hb
  have hD0 := tail_nonneg hD
  refine ⟨∫ x, D * Real.exp (D * (Fintype.card ι * Real.sqrt B) * ∑ i, |x i|) ∂stdG ι,
    fun Q hQ => ?_⟩
  have hR : ∀ i j, |CFC.sqrt Q i j| ≤ Real.sqrt B := by
    intro i j
    by_cases hp : Q.PosSemidef
    · have h1 : CFC.sqrt Q * CFC.sqrt Q = Q := CFC.sqrt_mul_sqrt_self Q hp.nonneg
      have h2 : (CFC.sqrt Q).IsHermitian :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian
      have h3 := congrFun (congrFun h1 i) i
      rw [Matrix.mul_apply] at h3
      have h4 : ∀ k, CFC.sqrt Q i k * CFC.sqrt Q k i = CFC.sqrt Q i k ^ 2 := by
        intro k
        have := h2.apply k i
        simp only [star_trivial] at this
        rw [← this, sq]
      rw [Finset.sum_congr rfl fun k _ => h4 k] at h3
      refine Real.abs_le_sqrt ?_
      calc CFC.sqrt Q i j ^ 2 ≤ ∑ k, CFC.sqrt Q i k ^ 2 :=
            Finset.single_le_sum (f := fun k => CFC.sqrt Q i k ^ 2) (fun _ _ => sq_nonneg _)
              (Finset.mem_univ j)
        _ = Q i i := h3
        _ ≤ B := (le_abs_self _).trans (hQ i i)
    · have h1 : CFC.sqrt Q = 0 := by
        rw [CFC.sqrt, cfcₙ_apply_of_not_predicate]
        change ¬ (Q - 0).PosSemidef
        simpa using hp
      rw [h1]
      simpa using Real.sqrt_nonneg B
  rw [gaussMean_eq Q hΦ]
  refine norm_integral_le_of_norm_le (μ := stdG ι) (f := fun x => Φ (lin (CFC.sqrt Q) x))
    ((int_exp_abs (ι := ι) (D * (Fintype.card ι * Real.sqrt B))).const_mul D)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact lin_bound hD0 hD hR x

theorem quot_continuous {n M : ℕ} (hM : 0 < M) {D : ℝ} {φ : Fin n → ℝ → ℝ}
    (hφ : ∀ a, Growth D (φ a)) : Continuous (quot (M := M) φ) ∧ Tail (quot (M := M) φ) := by
  have hden : ∀ z : Rep n M → ℝ, 1 ≤ (∑ j, Real.cosh (z (.inr j))) / M := by
    intro z
    rw [le_div_iff₀ (by exact_mod_cast hM), one_mul]
    calc (M : ℝ) = ∑ _j : Fin M, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun j _ => Real.one_le_cosh _
  constructor
  · unfold quot
    refine Continuous.div (continuous_finsetProd _ fun a _ => (hφ a).1.comp (continuous_apply _))
      ((Continuous.div_const (continuous_finsetSum _ fun j _ =>
        Real.continuous_cosh.comp (continuous_apply _)) _).pow _) fun z => ?_
    exact pow_ne_zero _ (zero_lt_one.trans_le (hden z)).ne'
  · set E : ℝ := |D| with hE
    have hE0 : 0 ≤ E := abs_nonneg D
    have hEn : 0 ≤ E ^ n := pow_nonneg hE0 n
    refine ⟨1 + E + E ^ n, fun z => ?_⟩
    have h1 : ∀ a, |φ a (z (.inl a))| ≤ E * Real.exp (E * |z (.inl a)|) := by
      intro a
      refine ((hφ a).2 _).trans (mul_le_mul (le_abs_self D) (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (le_abs_self D) (abs_nonneg _))) (Real.exp_pos _).le hE0)
    have hS : 0 ≤ ∑ i, |z i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 : ∑ a : Fin n, |z (.inl a)| ≤ ∑ i, |z i| := by
      rw [Fintype.sum_sum_type]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    unfold quot
    rw [abs_div, Finset.abs_prod, abs_of_nonneg (pow_nonneg (zero_le_one.trans (hden z)) n)]
    refine (div_le_self (Finset.prod_nonneg fun _ _ => abs_nonneg _)
      (one_le_pow₀ (hden z))).trans ?_
    calc ∏ a, |φ a (z (.inl a))| ≤ ∏ a, E * Real.exp (E * |z (.inl a)|) :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun a _ => h1 a
      _ = E ^ n * Real.exp (E * ∑ a, |z (.inl a)|) := by
          rw [Finset.prod_mul_distrib, Finset.mul_sum, Real.exp_sum]; simp
      _ ≤ (1 + E + E ^ n) * Real.exp ((1 + E + E ^ n) * ∑ i, |z i|) := by
          refine mul_le_mul (by linarith) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
            (by linarith)
          exact mul_le_mul (by linarith) h2 (Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (by linarith)

end SpinGlass.Cav
