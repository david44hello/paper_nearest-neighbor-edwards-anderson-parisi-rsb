-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimReplica
public import SpinGlass.Proofs.LimLoose
public import SpinGlass.Proofs.LimPsi
public import SpinGlass.Proofs.MomNorm

/-! The approximation of the normalizer, for one network. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Cav

/-- Means over the root and the neighbor are monotone. -/
theorem rootMean_abs_le (N : Network) {f f' : Site N → Site N → Noise N → ℝ} {c : ℝ}
    (hf : ∀ o u, Integrable (f o u) (noiseLaw N)) (hf' : ∀ o u, Integrable (f' o u) (noiseLaw N))
    (h : ∀ o u, ∫ g, |f o u g - f' o u g| ∂noiseLaw N ≤ c) :
    |rootMean N f - rootMean N f'| ≤ c := by
  unfold rootMean
  rw [← avg_sub]
  refine (abs_avg_le N _).trans ((avg_mono N fun o => ?_).trans (avg_const N c).le)
  rw [← Finset.sum_sub_distrib]
  calc _ ≤ ∑ u, N.S o u * c := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
        rw [← mul_sub, abs_mul, abs_of_nonneg (N.nonneg o u), ← integral_sub (hf o u) (hf' o u)]
        exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans (h o u)) (N.nonneg o u)
    _ = c := by rw [← Finset.sum_mul, N.row, one_mul]

section one
variable (β : ℝ) (N : Network) {n : ℕ} (φ : Fin n → ℝ → ℝ) (T : (Fin n → Fin n → ℝ) → ℝ)

/-- The quotient, before the integration over the couplings at `u`. -/
private def f₁ (o u : Site N) (g : Noise N) : ℝ := (∑ σ : Fin n → Spin N,
  gibbsN β N (mask N u g) σ * (T (ov N o σ) * ∏ a, φ a (fieldAt β N u g (σ a)))) /
    partZ β N u g ^ n

/-- The approximation by `M` replicas. -/
private def f₂ (M : ℕ) (o u : Site N) (g : Noise N) : ℝ := ∑ ρ : Rep n M → Spin N,
  gibbsN β N (mask N u g) ρ * (T (ov N o fun a => ρ (.inl a)) *
    quot φ fun i => fieldAt β N u g (ρ i))

private def ex (c : ℝ) (u : Site N) (g : Noise N) : ℝ :=
  ∑ σ, gibbs β N (mask N u g) σ * Real.exp (c * |fieldAt β N u g σ|)

variable {φ T}

private theorem pointwise {M : ℕ} (hM : 0 < M) {D B : ℝ} (hD : 0 ≤ D) (hφ : ∀ a, Growth D (φ a))
    (hB : ∀ m, |T m| ≤ B) (o u : Site N) (g : Noise N) :
    |f₂ β N φ T M o u g - f₁ β N φ T o u g| ≤
      B * D ^ n * n / Real.sqrt M * ex β N (2 * n * D + 4) u g := by
  have h := replica_approx (gibbsLaw β N (mask N u g) : Measure (Spin N))
    (z := fieldAt β N u g) (measurable_of_finite _) (fun _ => Integrable.of_finite) hM hD hφ
    (f := fun σ => T (ov N o σ)) (measurable_of_finite _) (fun σ => hB _)
  have h1 : ∀ F : Spin N → ℝ, ∫ σ, F σ ∂(gibbsLaw β N (mask N u g) : Measure (Spin N)) =
      ∑ σ, gibbs β N (mask N u g) σ * F σ := fun F => by
    rw [integral_fintype Integrable.of_finite]
    exact Finset.sum_congr rfl fun σ _ => by rw [gibbsLaw_real, smul_eq_mul]
  rw [integral_pi_gibbs, integral_pi_gibbs, h1, h1] at h
  refine h.trans (le_of_eq ?_)
  rw [ex]
  ring

private theorem continuous_f₁ {D : ℝ} (hφ : ∀ a, Growth D (φ a)) (o u : Site N) :
    Continuous (f₁ β N φ T o u) := by
  refine (continuous_finsetSum _ fun σ _ => ((continuous_gibbsN β N σ).comp
    (continuous_mask N u)).mul (continuous_const.mul (continuous_finsetProd _ fun a _ =>
      (hφ a).1.comp (continuous_fieldAt β N u (σ a))))).div ((continuous_partZ β N u).pow n) ?_
  exact fun g => (pow_pos (one_pos.trans_le (one_le_partZ β N u g)) n).ne'

private theorem gauss_f₂ {M : ℕ} (hM : 0 < M) {D : ℝ} (hφ : ∀ a, Growth D (φ a)) (o u : Site N) :
    Integrable (f₂ β N φ T M o u) (noiseLaw N) ∧ ∫ g, f₂ β N φ T M o u g ∂noiseLaw N =
      ∫ g, ∑ ρ : Rep n M → Spin N, gibbsN β N (mask N u g) ρ *
        (T (ov N o fun a => ρ (.inl a)) * gaussMean (covAt β N u ρ) (quot φ)) ∂noiseLaw N := by
  have hq := quot_continuous hM hφ
  let w : (Rep n M → Spin N) → ℝ := fun ρ => T (ov N o fun a => ρ (.inl a))
  exact loose_gauss (ι := Rep n M) β N u w (Φ := quot (M := M) φ) hq.1 hq.2

private theorem integrable_f₁ {M : ℕ} (hM : 0 < M) {D B : ℝ} (hD : 0 ≤ D)
    (hφ : ∀ a, Growth D (φ a)) (hB : ∀ m, |T m| ≤ B) (o u : Site N) :
    Integrable (f₂ β N φ T M o u) (noiseLaw N) ∧ Integrable (f₁ β N φ T o u) (noiseLaw N) := by
  have hi₂ := (gauss_f₂ β N (T := T) hM hφ o u).1
  have hie : Integrable (ex β N (2 * n * D + 4) u) (noiseLaw N) := (loose_exp β N u _).1
  refine ⟨hi₂, (hi₂.abs.add (hie.const_mul (B * D ^ n * n / Real.sqrt M))).mono'
    (continuous_f₁ β N hφ o u).aestronglyMeasurable (Eventually.of_forall fun g => ?_)⟩
  have h1 := pointwise β N hM hD hφ hB o u g
  rw [abs_sub_comm] at h1
  have h2 := abs_sub_abs_le_abs_sub (f₁ β N φ T o u g) (f₂ β N φ T M o u g)
  rw [Real.norm_eq_abs, Pi.add_apply]
  linarith

end one

theorem finite_replica (β : ℝ) (N : Network) {n M : ℕ} (hM : 0 < M) {D B : ℝ} (hD : 0 ≤ D)
    {φ : Fin n → ℝ → ℝ} (hφ : ∀ a, Growth D (φ a)) {T : (Fin n → Fin n → ℝ) → ℝ}
    (hB : ∀ m, |T m| ≤ B) :
    |rootMean N (fun o u g => (∑ σ : Fin n → Spin N, gibbsN β N (mask N u g) σ *
        (T (ov N o σ) * ∏ a, φ a (fieldAt β N u g (σ a)))) / partZ β N u g ^ n) -
      rootMean N fun o u g => ∑ ρ : Rep n M → Spin N, gibbsN β N (mask N u g) ρ *
        (T (ov N o fun a => ρ (.inl a)) * gaussMean (covAt β N u ρ) (quot φ))| ≤
      B * D ^ n * n * (2 * Real.exp ((2 * n * D + 4) ^ 2 * β ^ 2 / 2)) / Real.sqrt M := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hK0 : 0 ≤ B * D ^ n * n / Real.sqrt M := by positivity
  have hroot : rootMean N (fun o u g => ∑ ρ : Rep n M → Spin N, gibbsN β N (mask N u g) ρ *
      (T (ov N o fun a => ρ (.inl a)) * gaussMean (covAt β N u ρ) (quot φ))) =
        rootMean N (f₂ β N φ T M) := by
    unfold rootMean
    refine congrArg (avg N) (funext fun o => Finset.sum_congr rfl fun u _ => ?_)
    exact congrArg _ (gauss_f₂ β N hM hφ o u).2.symm
  rw [hroot]
  have h := rootMean_abs_le N (f := f₁ β N φ T) (f' := f₂ β N φ T M)
    (fun o u => (integrable_f₁ β N hM hD hφ hB o u).2)
    (fun o u => (integrable_f₁ β N hM hD hφ hB o u).1)
    (c := B * D ^ n * n / Real.sqrt M * (2 * Real.exp ((2 * n * D + 4) ^ 2 * β ^ 2 / 2)))
    fun o u => by
      obtain ⟨h2, h1⟩ := integrable_f₁ β N hM hD hφ hB o u
      have h3 := loose_exp β N u (2 * n * D + 4)
      calc _ ≤ ∫ g, B * D ^ n * n / Real.sqrt M * ex β N (2 * n * D + 4) u g ∂noiseLaw N := by
            refine integral_mono (h1.sub h2).abs (h3.1.const_mul _) fun g => ?_
            have h4 := pointwise β N hM hD hφ hB o u g
            rw [abs_sub_comm] at h4
            exact h4
        _ ≤ _ := by
            rw [integral_const_mul]
            exact mul_le_mul_of_nonneg_left h3.2 hK0
  refine h.trans (le_of_eq ?_)
  ring

end SpinGlass.Cav
