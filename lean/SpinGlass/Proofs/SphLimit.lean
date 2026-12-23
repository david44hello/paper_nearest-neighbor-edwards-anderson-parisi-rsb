-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.SphExcess

/-! Exponential bounds give a profile. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Sph

variable {μ : ProbabilityMeasure Level} {Q κ c D : ℝ}

private lemma exp_lim {κ a : ℝ} (hκ : 0 < κ) (ha : 0 < a) {θ : ℕ → ℝ} (hθ : Tendsto θ atTop atTop) :
    Tendsto (fun m => Real.exp (-(κ * θ m * a))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp ((hθ.const_mul_atTop hκ).atTop_mul_const ha)

private lemma cdf_mem (μ : ProbabilityMeasure Level) (s : ℝ) : 0 ≤ cdf μ s ∧ cdf μ s ≤ 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

private lemma cdf_mono (μ : ProbabilityMeasure Level) : Monotone (cdf μ) := fun _ _ h =>
  measureReal_mono fun _ hq => le_trans hq h

theorem profile_of_bounds (hQ : 0 < Q) (hκ : 0 < κ) (hc : 0 < c) (hD : 0 < D)
    (hμ : ∀ᵐ q : Level ∂(μ : Measure Level), (q : ℝ) ≤ Q) {θ A : ℕ → ℝ} {E b H K : ℕ → ℝ → ℝ}
    (hθ : Tendsto θ atTop atTop) (h1 : ∀ m, 1 ≤ θ m) (hA : ∀ m, c ≤ A m ∧ A m ≤ D)
    (hE : ∀ m, ∀ r ∈ Set.Icc 0 Q, c * Real.exp (-(κ * θ m * r)) ≤ E m r ∧
      E m r ≤ D * Real.exp (-(κ * θ m * r)))
    (hH : ∀ m, ∀ r ∈ Set.Icc 0 Q, 1 - H m r = (E m r - E m Q) / A m)
    (hm : ∀ m, MonotoneOn (H m) (Set.Icc 0 Q))
    (hd : ∀ m, ∀ r ∈ Set.Icc 0 Q, defect Q (H m) (K m) r = (Q - r) * (H m Q - H m r) -
      (∫ s in r..Q, cdf μ s * (H m s - H m r)) - b m r)
    (hb : ∀ m, ∀ r ∈ Set.Icc 0 Q,
      |b m r| ≤ D * (Real.sqrt (θ m))⁻¹ * Real.exp (-(κ * θ m * r))) :
    Profile Q (excess μ) H K := by
  -- elementary bounds of `δ = 1 - H m r`
  have hQI : Q ∈ Set.Icc 0 Q := ⟨hQ.le, le_rfl⟩
  have hA0 (m : ℕ) : 0 < A m := hc.trans_le (hA m).1
  have hEQ (m : ℕ) : 0 ≤ E m Q := (by positivity : 0 ≤ c * Real.exp (-(κ * θ m * Q))).trans (hE m Q hQI).1
  have hHQ (m : ℕ) : H m Q = 1 := by
    have := hH m Q hQI
    rw [sub_self, zero_div] at this
    linarith
  have d0 (m : ℕ) (r : ℝ) (hr : r ∈ Set.Icc 0 Q) : 0 ≤ 1 - H m r := by
    have := hm m hr hQI hr.2
    rw [hHQ] at this
    linarith
  have dub (m : ℕ) (r : ℝ) (hr : r ∈ Set.Icc 0 Q) :
      1 - H m r ≤ D / c * Real.exp (-(κ * θ m * r)) := by
    rw [hH m r hr, div_le_iff₀ (hA0 m)]
    have h2 := (hE m r hr).2
    have h3 : D / c * Real.exp (-(κ * θ m * r)) * c ≤ D / c * Real.exp (-(κ * θ m * r)) * A m :=
      mul_le_mul_of_nonneg_left (hA m).1 (by positivity)
    have h4 : D / c * Real.exp (-(κ * θ m * r)) * c = D * Real.exp (-(κ * θ m * r)) := by field_simp
    linarith [hEQ m]
  have he1 (m : ℕ) (r : ℝ) (hr : 0 ≤ r) : Real.exp (-(κ * θ m * r)) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos]
    have := h1 m
    positivity
  have low (c₁ : ℝ) (hc₁ : c₁ < Q) : ∀ᶠ m in atTop, ∀ r ∈ Set.Icc 0 c₁,
      c / (2 * D) * Real.exp (-(κ * θ m * r)) ≤ 1 - H m r := by
    have h2 := (exp_lim hκ (sub_pos.mpr hc₁) hθ).const_mul D
    rw [mul_zero] at h2
    filter_upwards [h2.eventually (gt_mem_nhds (half_pos hc))] with m h3 r hr
    have hrI : r ∈ Set.Icc 0 Q := ⟨hr.1, hr.2.trans hc₁.le⟩
    have hθ0 : 0 < θ m := zero_lt_one.trans_le (h1 m)
    have h4 : Real.exp (-(κ * θ m * Q)) ≤
        Real.exp (-(κ * θ m * r)) * Real.exp (-(κ * θ m * (Q - c₁))) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have : κ * θ m * r ≤ κ * θ m * c₁ := mul_le_mul_of_nonneg_left hr.2 (by positivity)
      linarith
    have h5 : D * Real.exp (-(κ * θ m * Q)) ≤ c / 2 * Real.exp (-(κ * θ m * r)) := by
      calc _ ≤ D * (Real.exp (-(κ * θ m * r)) * Real.exp (-(κ * θ m * (Q - c₁)))) :=
            mul_le_mul_of_nonneg_left h4 hD.le
        _ = D * Real.exp (-(κ * θ m * (Q - c₁))) * Real.exp (-(κ * θ m * r)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h3.le (Real.exp_pos _).le
    rw [hH m r hrI, le_div_iff₀ (hA0 m)]
    have h6 := (hE m r hrI).1
    have h7 := (hE m Q hQI).2
    have h8 : c / (2 * D) * Real.exp (-(κ * θ m * r)) * A m ≤
        c / (2 * D) * Real.exp (-(κ * θ m * r)) * D :=
      mul_le_mul_of_nonneg_left (hA m).2 (by positivity)
    have h9 : c / (2 * D) * Real.exp (-(κ * θ m * r)) * D = c / 2 * Real.exp (-(κ * θ m * r)) := by
      field_simp
    linarith
  have dpos (t : ℝ) (h0 : 0 ≤ t) (ht : t < Q) : ∀ᶠ m in atTop, 0 < 1 - H m t :=
    (low t ht).mono fun m h => lt_of_lt_of_le (by positivity) (h t ⟨h0, le_rfl⟩)
  have ratio0 (t s : ℝ) (h0 : 0 ≤ t) (hts : t < s) (hs : s ≤ Q) :
      Tendsto (fun m => (1 - H m s) / (1 - H m t)) atTop (𝓝 0) := by
    have hup : Tendsto (fun m => 2 * D ^ 2 / c ^ 2 * Real.exp (-(κ * θ m * (s - t)))) atTop (𝓝 0) := by
      simpa using (exp_lim hκ (sub_pos.mpr hts) hθ).const_mul (2 * D ^ 2 / c ^ 2)
    have htQ := hts.trans_le hs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [dpos t h0 htQ] with m h2
      exact div_nonneg (d0 m s ⟨h0.trans hts.le, hs⟩) h2.le
    · filter_upwards [dpos t h0 htQ, low t htQ] with m h2 h3
      rw [div_le_iff₀ h2]
      refine (dub m s ⟨h0.trans hts.le, hs⟩).trans ?_
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h3 t ⟨h0, le_rfl⟩)
        (by positivity : 0 ≤ 2 * D ^ 2 / c ^ 2 * Real.exp (-(κ * θ m * (s - t)))))
      have h4 : Real.exp (-(κ * θ m * s)) =
          Real.exp (-(κ * θ m * (s - t))) * Real.exp (-(κ * θ m * t)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h4]
      field_simp
  have one0 (t : ℝ) (h0 : 0 < t) (ht : t ≤ Q) : Tendsto (fun m => H m t) atTop (𝓝 1) := by
    have hup : Tendsto (fun m => D / c * Real.exp (-(κ * θ m * t))) atTop (𝓝 0) := by
      simpa using (exp_lim hκ h0 hθ).const_mul (D / c)
    have h2 := squeeze_zero (fun m => d0 m t ⟨h0.le, ht⟩) (fun m => dub m t ⟨h0.le, ht⟩) hup
    simpa using h2.const_sub 1
  -- the first two terms of the defect
  have hinc (m : ℕ) (r s : ℝ) (hr : r ∈ Set.Icc 0 Q) (hrs : r ≤ s) (hs : s ≤ Q) :
      0 ≤ H m s - H m r ∧ H m s - H m r ≤ 1 - H m r := by
    have hsI : s ∈ Set.Icc 0 Q := ⟨hr.1.trans hrs, hs⟩
    have h2 := hm m hr hsI hrs
    have h3 := d0 m s hsI
    constructor <;> linarith
  have hT (m : ℕ) (r : ℝ) (hr : r ∈ Set.Icc 0 Q) : |(Q - r) * (H m Q - H m r) -
      ∫ s in r..Q, cdf μ s * (H m s - H m r)| ≤ Q * (1 - H m r) := by
    have h0 : 0 ≤ ∫ s in r..Q, cdf μ s * (H m s - H m r) :=
      intervalIntegral.integral_nonneg hr.2 fun s hs =>
        mul_nonneg (cdf_mem μ s).1 (hinc m r s hr hs.1 hs.2).1
    have h2 : ‖∫ s in r..Q, cdf μ s * (H m s - H m r)‖ ≤ (1 - H m r) * |Q - r| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
      rw [Set.uIoc_of_le hr.2] at hs
      obtain ⟨a1, a2⟩ := hinc m r s hr hs.1.le hs.2
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (cdf_mem μ s).1 a1)]
      calc _ ≤ 1 * (1 - H m r) := mul_le_mul (cdf_mem μ s).2 a2 a1 zero_le_one
        _ = _ := one_mul _
    rw [Real.norm_eq_abs, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr hr.2)] at h2
    have h3 : (Q - r) * (1 - H m r) ≤ Q * (1 - H m r) :=
      mul_le_mul_of_nonneg_right (by linarith [hr.1]) (d0 m r hr)
    have h4 := mul_nonneg hQ.le (d0 m r hr)
    rw [hHQ, abs_le]
    constructor <;> linarith
  have hsq (m : ℕ) : (Real.sqrt (θ m))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (h1 m))
  have hb1 (m : ℕ) (r : ℝ) (hr : r ∈ Set.Icc 0 Q) : |b m r| ≤ D * Real.exp (-(κ * θ m * r)) := by
    refine (hb m r hr).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    calc _ ≤ D * 1 := mul_le_mul_of_nonneg_left (hsq m) hD.le
      _ = D := mul_one D
  have hexp (m : ℕ) (r : ℝ) (h : c / (2 * D) * Real.exp (-(κ * θ m * r)) ≤ 1 - H m r) :
      D * Real.exp (-(κ * θ m * r)) ≤ 2 * D ^ 2 / c * (1 - H m r) := by
    refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * D ^ 2 / c))
    field_simp
  refine ⟨hHQ, hm, one0, fun t h0 ht => (dpos t h0 ht).mono fun m h => by linarith,
    fun t s h0 hts hs => ratio0 t s h0.le hts hs, fun r h0 hr => ?_, ⟨Q * (D / c) + D, fun m r hr => ?_⟩,
    fun c₁ hc₁ => ⟨Q + 2 * D ^ 2 / c, ?_⟩⟩
  · -- the limit of the quotient
    have hrI : r ∈ Set.Icc 0 Q := ⟨h0, hr.le⟩
    have hint : Tendsto (fun m => ∫ s in r..Q, cdf μ s * ((H m s - H m r) / (1 - H m r))) atTop
        (𝓝 (∫ s in r..Q, cdf μ s)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
        (Eventually.of_forall fun m => ?_) ?_ (by simp) (Eventually.of_forall fun s hs => ?_)
      · rw [Set.uIoc_of_le hr.le]
        have hmH : AEMeasurable (H m) (volume.restrict (Set.Ioc r Q)) :=
          aemeasurable_restrict_of_monotoneOn measurableSet_Ioc
            ((hm m).mono fun s hs => ⟨h0.trans hs.1.le, hs.2⟩)
        exact ((cdf_mono μ).measurable.aemeasurable.mul
          ((hmH.sub_const _).div_const _)).aestronglyMeasurable
      · filter_upwards [dpos r h0 hr] with m h2
        refine Eventually.of_forall fun s hs => ?_
        rw [Set.uIoc_of_le hr.le] at hs
        obtain ⟨a1, a2⟩ := hinc m r s hrI hs.1.le hs.2
        have a3 : 0 ≤ (H m s - H m r) / (1 - H m r) := div_nonneg a1 h2.le
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (cdf_mem μ s).1 a3)]
        calc _ ≤ (1 : ℝ) * 1 := mul_le_mul (cdf_mem μ s).2 ((div_le_one h2).mpr a2) a3 zero_le_one
          _ = 1 := one_mul 1
      · rw [Set.uIoc_of_le hr.le] at hs
        have h2 : Tendsto (fun m => (H m s - H m r) / (1 - H m r)) atTop (𝓝 1) := by
          have h3 := (ratio0 r s h0 hs.1 hs.2).const_sub 1
          rw [sub_zero] at h3
          refine h3.congr' ?_
          filter_upwards [dpos r h0 hr] with m h4
          have := h4.ne'
          field_simp
          ring
        simpa using h2.const_mul (cdf μ s)
    have hbl : Tendsto (fun m => b m r / (1 - H m r)) atTop (𝓝 0) := by
      have hup : Tendsto (fun m => 2 * D ^ 2 / c * (Real.sqrt (θ m))⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hθ)).const_mul
          (2 * D ^ 2 / c)
      refine squeeze_zero_norm' ?_ hup
      filter_upwards [dpos r h0 hr, low r hr] with m h2 h3
      have h4 := hexp m r (h3 r ⟨h0, le_rfl⟩)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos h2, div_le_iff₀ h2]
      calc _ ≤ D * (Real.sqrt (θ m))⁻¹ * Real.exp (-(κ * θ m * r)) := hb m r hrI
        _ = (Real.sqrt (θ m))⁻¹ * (D * Real.exp (-(κ * θ m * r))) := by ring
        _ ≤ (Real.sqrt (θ m))⁻¹ * (2 * D ^ 2 / c * (1 - H m r)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = _ := by ring
    have h2 := (hint.const_sub (Q - r)).sub hbl
    rw [sub_zero, ← excess_eq hμ hr.le] at h2
    refine h2.congr' ?_
    filter_upwards [dpos r h0 hr] with m h3
    have h4 : ∫ s in r..Q, cdf μ s * ((H m s - H m r) / (1 - H m r)) =
        (∫ s in r..Q, cdf μ s * (H m s - H m r)) / (1 - H m r) := by
      rw [← intervalIntegral.integral_div]
      simp only [mul_div_assoc]
    rw [h4, hd m r hrI, hHQ]
    have := h3.ne'
    field_simp
  · rw [hd m r hr]
    refine (abs_sub _ _).trans (add_le_add ((hT m r hr).trans (mul_le_mul_of_nonneg_left ?_ hQ.le)) ?_)
    · refine (dub m r hr).trans ?_
      calc _ ≤ D / c * 1 := mul_le_mul_of_nonneg_left (he1 m r hr.1) (by positivity)
        _ = _ := mul_one _
    · refine (hb1 m r hr).trans ?_
      calc _ ≤ D * 1 := mul_le_mul_of_nonneg_left (he1 m r hr.1) hD.le
        _ = D := mul_one D
  · filter_upwards [low c₁ hc₁] with m h r hr
    have hrI : r ∈ Set.Icc 0 Q := ⟨hr.1, hr.2.trans hc₁.le⟩
    rw [hd m r hrI, add_mul]
    exact (abs_sub _ _).trans (add_le_add (hT m r hrI) ((hb1 m r hrI).trans (hexp m r (h r hr))))

end SpinGlass.Sph
