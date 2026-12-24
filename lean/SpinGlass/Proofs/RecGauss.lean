-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.Regular

/-! Gaussian laws in standard coordinates. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass
variable {ι κ κ' : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype κ'] [DecidableEq κ'] {k : ℕ}

private lemma continuous_toLp :
    Continuous (WithLp.toLp 2 : (κ → ℝ) → EuclideanSpace ℝ κ) := by
  fun_prop

private lemma continuous_ofLp :
    Continuous (WithLp.ofLp : EuclideanSpace ℝ ι → (ι → ℝ)) := by
  fun_prop

private lemma continuous_affine (M : κ → ι → ℝ) (b : ι → ℝ) : Continuous (affine M b) := by
  refine continuous_pi fun α => continuous_const.add ?_
  exact continuous_finset_sum _ fun β _ => continuous_const.mul (continuous_apply β)

private lemma continuous_toLp_affine (M : κ → ι → ℝ) :
    Continuous (fun y => WithLp.toLp 2 (affine M 0 y)) :=
  continuous_toLp.comp (continuous_affine M 0)

private lemma real_inner_eq_mul (a b : ℝ) : inner ℝ a b = a * b := by
  have h1 : inner ℝ (1 : ℝ) (1 : ℝ) = 1 := by
    rw [real_inner_self_eq_norm_sq]
    simp
  have hab : inner ℝ a b = inner ℝ (a • (1 : ℝ)) (b • (1 : ℝ)) := by simp
  rw [hab, inner_smul_left, inner_smul_right, h1]
  simp [starRingEnd_apply, star_trivial]

private def affineCLM (M : κ → ι → ℝ) :
    EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun α => ∑ β, M β α * x β
      map_add' := fun x y => by
        ext α
        change ∑ β, M β α * (x β + y β) = (∑ β, M β α * x β) + ∑ β, M β α * y β
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        ext α
        simp only [RingHom.id_apply]
        change ∑ β, M β α * (c * x β) = c * ∑ β, M β α * x β
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun β _ => by ring }

private lemma affineCLM_apply (M : κ → ι → ℝ) (x : EuclideanSpace ℝ κ) (α : ι) :
    (affineCLM M x).ofLp α = ∑ β, M β α * x.ofLp β := by
  simp [affineCLM]

private lemma posSemidef_of_gram (M : κ → ι → ℝ) (S : Matrix ι ι ℝ)
    (h : ∀ α α', ∑ β, M β α * M β α' = S α α') : S.PosSemidef := by
  have hS_eq : S = (Matrix.of M).conjTranspose * Matrix.of M := by
    ext α α'
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, h]
  rw [hS_eq]
  exact Matrix.posSemidef_conjTranspose_mul_self (Matrix.of M)

theorem map_affine_stdG (M : κ → ι → ℝ) (S : Matrix ι ι ℝ)
    (h : ∀ α α', ∑ β, M β α * M β α' = S α α') :
    (stdG κ).map (fun y => WithLp.toLp 2 (affine M 0 y)) = multivariateGaussian 0 S := by
  have hS : S.PosSemidef := posSemidef_of_gram M S h
  have hcomp : (fun y : κ → ℝ => WithLp.toLp 2 (affine M 0 y)) =
      (affineCLM M) ∘ (WithLp.toLp 2) := by
    funext y
    ext α
    change (0 : ι → ℝ) α + ∑ β, M β α * y β = ∑ β, M β α * y β
    simp
  have hstd : (stdG κ).map (WithLp.toLp 2) = stdGaussian (EuclideanSpace ℝ κ) :=
    map_pi_eq_stdGaussian
  have hmap : (stdG κ).map (fun y => WithLp.toLp 2 (affine M 0 y)) =
      (stdGaussian (EuclideanSpace ℝ κ)).map (affineCLM M) := by
    rw [hcomp, ← Measure.map_map (affineCLM M).continuous.measurable continuous_toLp.measurable,
      hstd]
  rw [hmap]
  apply Measure.ext_of_charFun
  funext t
  let u : EuclideanSpace ℝ κ := WithLp.toLp 2 fun β => ∑ α, M β α * t α
  have hinner : ∀ x : EuclideanSpace ℝ κ, inner ℝ t (affineCLM M x) = inner ℝ u x := by
    intro x
    simp only [PiLp.inner_apply, real_inner_eq_mul, affineCLM_apply]
    change ∑ α, t α * (∑ β, M β α * x β) = ∑ β, (∑ α, M β α * t α) * x β
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => by ring
  have hchar_map :
      charFun ((stdGaussian (EuclideanSpace ℝ κ)).map (affineCLM M)) t =
        charFun (stdGaussian (EuclideanSpace ℝ κ)) u := by
    rw [charFun_apply, charFun_apply,
      integral_map (affineCLM M).continuous.measurable.aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop))]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have h1 : inner ℝ t (affineCLM M x) = inner ℝ u x := hinner x
    have h2 : inner ℝ (affineCLM M x) t = inner ℝ x u := by
      rw [real_inner_comm, h1, real_inner_comm]
    simp only [h1, h2]
  rw [hchar_map, charFun_stdGaussian, charFun_multivariateGaussian (hS := hS)]
  simp only [inner_zero_right, inner_zero_left, Complex.ofReal_zero, zero_mul, mul_zero,
    zero_sub, zero_add, add_zero, Complex.ofReal_exp]
  congr 1
  have h_quad : ‖u‖ ^ 2 = ∑ α, ∑ α', t α * S α α' * t α' := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [PiLp.inner_apply, real_inner_eq_mul]
    change ∑ β, (∑ α, M β α * t α) * (∑ α', M β α' * t α') = _
    calc ∑ β, (∑ α, M β α * t α) * (∑ α', M β α' * t α')
        = ∑ β, ∑ α, ∑ α', (M β α * M β α') * (t α * t α') := by
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun α' _ => by ring
      _ = ∑ α, ∑ β, ∑ α', (M β α * M β α') * (t α * t α') := Finset.sum_comm
      _ = ∑ α, ∑ α', ∑ β, (M β α * M β α') * (t α * t α') :=
          Finset.sum_congr rfl fun α _ => Finset.sum_comm
      _ = ∑ α, ∑ α', (∑ β, M β α * M β α') * (t α * t α') := by
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun α' _ => ?_
          rw [Finset.sum_mul]
      _ = ∑ α, ∑ α', t α * S α α' * t α' := by
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun α' _ => ?_
          rw [h α α']
          ring
  have h_inner_u : inner ℝ u u = ∑ α, ∑ α', t α * S α α' * t α' := by
    rw [real_inner_self_eq_norm_sq]
    exact h_quad
  have h_dot : dotProduct t.ofLp (S.mulVec t.ofLp) = ∑ α, ∑ α', t α * S α α' * t α' := by
    change ∑ α, t α * (∑ α', S α α' * t α') = _
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun α' _ => by ring
  have h_toEuc : ∀ α, (Matrix.toEuclideanLin S t).ofLp α = (S.mulVec t.ofLp) α := by
    intro α
    simp [Matrix.toEuclideanLin, Matrix.toLin, LinearMap.toMatrix]
  have h_lin : inner ℝ t (Matrix.toEuclideanLin S t) = ∑ α, ∑ α', t α * S α α' * t α' := by
    rw [PiLp.inner_apply]
    simp only [real_inner_eq_mul, h_toEuc]
    exact h_dot
  have h_lin' : inner ℝ (Matrix.toEuclideanLin S t) t = ∑ α, ∑ α', t α * S α α' * t α' := by
    rw [real_inner_comm]
    exact h_lin
  have h_clm : inner ℝ t (Matrix.toEuclideanCLM (𝕜 := ℝ) S t) =
      ∑ α, ∑ α', t α * S α α' * t α' := h_lin
  have h_clm' : inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) S t) t =
      ∑ α, ∑ α', t α * S α α' * t α' := h_lin'
  simp only [← Complex.ofReal_pow, h_quad, h_inner_u, h_dot, h_lin, h_lin', h_clm, h_clm',
    star_trivial]
  push_cast
  ring

/-- Gaussian vectors of the same covariance have the same law. -/
theorem integral_affine_eq (M : κ → ι → ℝ) (M' : κ' → ι → ℝ)
    (h : ∀ α α', ∑ β, M β α * M β α' = ∑ β, M' β α * M' β α')
    {f : (ι → ℝ) → ℝ} (hf : Continuous f) :
    ∫ y, f (affine M 0 y) ∂stdG κ = ∫ y, f (affine M' 0 y) ∂stdG κ' := by
  let S : Matrix ι ι ℝ := Matrix.of fun α α' => ∑ β, M β α * M β α'
  have h1 := map_affine_stdG M S (fun _ _ => rfl)
  have h2 := map_affine_stdG M' S (fun α α' => (h α α').symm)
  have hg : Continuous (fun z : EuclideanSpace ℝ ι => f z.ofLp) := hf.comp continuous_ofLp
  have hL : ∫ z, f z.ofLp ∂multivariateGaussian 0 S = ∫ y, f (affine M 0 y) ∂stdG κ := by
    rw [← h1, integral_map (continuous_toLp_affine M).measurable.aemeasurable
      hg.aestronglyMeasurable]
  have hR : ∫ z, f z.ofLp ∂multivariateGaussian 0 S = ∫ y, f (affine M' 0 y) ∂stdG κ' := by
    rw [← h2, integral_map (continuous_toLp_affine M').measurable.aemeasurable
      hg.aestronglyMeasurable]
  exact hL.symm.trans hR

theorem integral_gauss {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : κ → Fin k → ℝ) {Q : Mat k} (h : ∀ i j, ∑ β, M β i * M β j = Q i j)
    {f : Vec k → E} (hf : Continuous f) :
    ∫ z, f z ∂gauss Q = ∫ y, f (WithLp.toLp 2 (affine M 0 y)) ∂stdG κ := by
  rw [gauss, ← map_affine_stdG M Q h,
    integral_map (continuous_toLp_affine M).measurable.aemeasurable hf.aestronglyMeasurable]

theorem integral_gauss_factor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : Mat k) {f : Vec k → E} (hf : Continuous f) :
    ∫ z, f z ∂gauss (B * B.transpose) =
      ∫ y, f (WithLp.toLp 2 (B.mulVec y)) ∂stdG (Fin k) := by
  have hM : ∀ i j, ∑ β, B i β * B j β = (B * B.transpose) i j := fun i j => by
    simp [Matrix.mul_apply]
  rw [integral_gauss (fun β i => B i β) hM hf]
  have haff : ∀ y, affine (fun β i => B i β) 0 y = B.mulVec y := fun y => by
    funext i
    simp [affine, Matrix.mulVec, dotProduct]
  simp_rw [haff]

end SpinGlass
