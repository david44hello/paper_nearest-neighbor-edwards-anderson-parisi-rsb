-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.GapBump
public import SpinGlass.Proofs.GapTail

/-! The law of the position at the last level, divided by cosh, is symmetric and unimodal. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass.Gap

private theorem cont_of_lip {f : ℝ → ℝ} (hf : Lip1 f) : Continuous f :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
    simpa [Real.dist_eq] using hf x y).continuous

private theorem uni_gauss (v : ℝ) : Uni (gaussianReal 0 v.toNNReal) := by
  have h := uni_dirac.conv v
  rwa [Measure.dirac_zero_conv] at h

private theorem bump_one : Bump fun _ => (1 : ℝ) :=
  ⟨continuous_const, fun _ => rfl, fun _ _ _ _ _ => le_rfl, fun _ => zero_le_one⟩

/-- Gaussian means of an even function that increases on the half line have the same property. -/
theorem gauss_mono {G : ℝ → ℝ} (hG : Continuous G) (he : ∀ x, G (-x) = G x)
    (hm : MonotoneOn G (Ici 0)) (v : ℝ)
    (hi : ∀ z, Integrable (fun x => G (x + z)) (gaussianReal 0 v.toNNReal)) :
    MonotoneOn (fun z => ∫ x, G (x + z) ∂gaussianReal 0 v.toNNReal) (Ici 0) := by
  have habs : ∀ x, G x = G |x| := fun x => by
    rcases abs_choice x with h | h <;> rw [h]
    rw [he]
  have h0 : ∀ x, G 0 ≤ G x := fun x => by
    rw [habs x]; exact hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr (abs_nonneg x)) (abs_nonneg x)
  -- truncated functions
  have hb : ∀ K : ℕ, Bump fun x => max (G K - G x) 0 := fun K =>
    ⟨(continuous_const.sub hG).max continuous_const, fun x => by simp only [he],
      fun x hx y hy hxy => max_le_max (sub_le_sub_left (hm hx hy hxy) _) le_rfl,
      fun x => le_max_right _ _⟩
  have hmin : ∀ (K : ℕ) x, min (G x) (G K) = G K - max (G K - G x) 0 := fun K x => by
    rcases le_total (G x) (G K) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  have hbd : ∀ (K : ℕ) x, |min (G x) (G K)| ≤ |G x| + |G 0| := fun K x => by
    have h1 := le_min (h0 x) (h0 K)
    have h2 := min_le_left (G x) (G K)
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (G 0), abs_nonneg (G x)]
    · linarith [le_abs_self (G x), abs_nonneg (G 0)]
  have hcm : ∀ K : ℕ, Continuous fun x => min (G x) (G K) := fun K => hG.min continuous_const
  have hdom : ∀ z, Integrable (fun x => |G (x + z)| + |G 0|) (gaussianReal 0 v.toNNReal) :=
    fun z => (hi z).abs.add (integrable_const _)
  have hmi : ∀ (K : ℕ) z, Integrable (fun x => min (G (x + z)) (G K))
      (gaussianReal 0 v.toNNReal) := fun K z =>
    (hdom z).mono' ((hcm K).comp (continuous_id.add continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun x => hbd K _)
  have hstep : ∀ (K : ℕ) z z', 0 ≤ z → z ≤ z' →
      ∫ x, min (G (x + z)) (G K) ∂gaussianReal 0 v.toNNReal ≤
        ∫ x, min (G (x + z')) (G K) ∂gaussianReal 0 v.toNNReal := fun K z z' hz hzz => by
    have h1 := ((uni_gauss v).2 _ _ (hb K) bump_one).anti (mem_Ici.mpr hz)
      (mem_Ici.mpr (hz.trans hzz)) hzz
    simp only [mul_one] at h1
    have h2 : ∀ z, ∫ x, max (G K - G (x + z)) 0 ∂gaussianReal 0 v.toNNReal =
        G K - ∫ x, min (G (x + z)) (G K) ∂gaussianReal 0 v.toNNReal := fun z => by
      have h3 : (fun x => max (G K - G (x + z)) 0) = fun x => G K - min (G (x + z)) (G K) :=
        funext fun x => by rw [hmin]; ring
      rw [h3, integral_sub (integrable_const _) (hmi K z)]
      simp
    rw [h2, h2] at h1
    linarith
  have hlim : ∀ z, Tendsto (fun K : ℕ => ∫ x, min (G (x + z)) (G K) ∂gaussianReal 0 v.toNNReal)
      atTop (𝓝 (∫ x, G (x + z) ∂gaussianReal 0 v.toNNReal)) := fun z => by
    refine tendsto_integral_of_dominated_convergence (fun x => |G (x + z)| + |G 0|)
      (fun K => (hmi K z).aestronglyMeasurable) (hdom z)
      (fun K => Eventually.of_forall fun x => hbd K _) (Eventually.of_forall fun x => ?_)
    obtain ⟨K₀, hK₀⟩ := exists_nat_ge |x + z|
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop K₀] with K hK
    refine (min_eq_left ?_).symm
    rw [habs (x + z)]
    exact hm (mem_Ici.mpr (abs_nonneg _)) (mem_Ici.mpr (Nat.cast_nonneg K))
      (hK₀.trans (by exact_mod_cast hK))
  intro z hz z' _ hzz
  exact le_of_tendsto_of_tendsto' (hlim z) (hlim z') fun K => hstep K z z' hz hzz

theorem lcosh_mono : MonotoneOn lcosh (Ici 0) := fun x hx y hy hxy => by
  refine Real.log_le_log (by have := Real.cosh_pos x; positivity) ?_
  have := Real.cosh_le_cosh.mpr (by
    rwa [abs_of_nonneg (mem_Ici.mp hx), abs_of_nonneg (mem_Ici.mp hy)] : |x| ≤ |y|)
  linarith

/-- The recursion has its minimum at zero and increases on the half line. -/
theorem val_mono {l : Levels} (h0 : ∀ e ∈ l, 0 ≤ e.1) (p : ℝ) : MonotoneOn (val p l) (Ici 0) := by
  induction l generalizing p with
  | nil => exact lcosh_mono
  | cons e l ih =>
    obtain ⟨m, q⟩ := e
    have hm : 0 ≤ m := h0 (m, q) (by simp)
    have hnn : ∀ e ∈ l, 0 ≤ e.1 := fun e he => h0 e (by simp [he])
    have hf := val_lip hnn q
    have hmono := ih hnn q
    intro x hx y hy hxy
    simp only [val, hopf]
    have hcomm : ∀ (F : ℝ → ℝ) (x : ℝ), ∫ z, F (x + z) ∂gaussianReal 0 (q - p).toNNReal =
        ∫ z, F (z + x) ∂gaussianReal 0 (q - p).toNNReal := fun F x => by simp only [add_comm x]
    split_ifs with hm0
    · rw [hcomm, hcomm (val q l) y]
      exact gauss_mono (cont_of_lip hf) (val_even q l) hmono (q - p)
        (fun z => by simpa only [add_comm z] using hf.integrable (q - p) z) hx hy hxy
    · refine mul_le_mul_of_nonneg_left (Real.log_le_log
        (integral_exp_pos (hf.integrable_exp m (q - p) x)) ?_) (inv_nonneg.mpr hm)
      rw [hcomm fun y => Real.exp (m * val q l y), hcomm (fun y => Real.exp (m * val q l y)) y]
      exact gauss_mono (G := fun y => Real.exp (m * val q l y))
        (Real.continuous_exp.comp (continuous_const.mul (cont_of_lip hf)))
        (fun x => by simp only [val_even])
        (fun x hx y hy hxy => Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (hmono hx hy hxy) hm)) (q - p)
        (fun z => by simpa only [add_comm z] using hf.integrable_exp m (q - p) z) hx hy hxy

private theorem weight_integral {ρ : Measure ℝ} {w : ℝ → ℝ} (hw : Continuous w)
    (h0 : ∀ x, 0 ≤ w x) (g : ℝ → ℝ) :
    ∫ x, g x ∂(ρ.withDensity fun x => ENNReal.ofReal (w x)) = ∫ x, w x * g x ∂ρ := by
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    simp only [ENNReal.toReal_ofReal (h0 x), smul_eq_mul])

private theorem weight_integrable {ρ : Measure ℝ} {w : ℝ → ℝ} (hw : Continuous w)
    (h0 : ∀ x, 0 ≤ w x) (g : ℝ → ℝ) :
    Integrable g (ρ.withDensity fun x => ENNReal.ofReal (w x)) ↔
      Integrable (fun x => w x * g x) ρ := by
  rw [integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  refine integrable_congr (Eventually.of_forall fun x => ?_)
  simp only [ENNReal.toReal_ofReal (h0 x), smul_eq_mul]

/-- The factor between two exponents is a bump. -/
private theorem bump_exp {F : ℝ → ℝ} (hF : Continuous F) (he : ∀ x, F (-x) = F x)
    (hm : MonotoneOn F (Ici 0)) {k c : ℝ} (hk : 0 ≤ k) (hc : 0 ≤ c) :
    Bump fun x => c * Real.exp (-(k * F x)) :=
  ⟨by fun_prop, fun x => by simp only [he], fun x hx y hy hxy =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_left (hm hx hy hxy) hk))) hc,
    fun x => mul_nonneg hc (Real.exp_pos _).le⟩

private theorem carry_uni_aux : ∀ {l : Levels} {a p : ℝ} {ρ : Measure ℝ}, Ok a p l → 0 ≤ a →
    a < 1 → Uni ρ → Integrable (fun x => Real.exp (a * val p l x)) ρ → ∃ ρ' : Measure ℝ, Uni ρ' ∧
      Integrable Real.cosh ρ' ∧ ∀ (g : ℝ → ℝ) (C : ℝ), Continuous g → (∀ x, |g x| ≤ C) →
        ∫ x, carry lcosh p l g x * Real.exp (a * val p l x) ∂ρ = ∫ x, g x * Real.cosh x ∂ρ'
  | [], a, p, ρ, _, ha, ha1, hρ, hi => by
    have hw := bump_exp (cont_of_lip lcosh_lip) lcosh_even lcosh_mono
      (show 0 ≤ 1 - a by linarith) (zero_le_two (α := ℝ))
    have hexp : ∀ x, 2 * Real.exp (-((1 - a) * lcosh x)) * Real.cosh x =
        Real.exp (a * lcosh x) := fun x => by
      have h1 : Real.exp (lcosh x) = 2 * Real.cosh x :=
        Real.exp_log (by have := Real.cosh_pos x; positivity)
      calc _ = Real.exp (-((1 - a) * lcosh x)) * Real.exp (lcosh x) := by rw [h1]; ring
        _ = _ := by rw [← Real.exp_add]; ring_nf
    refine ⟨_, hρ.weight hw, ?_, fun g C hg hb => ?_⟩
    · rw [weight_integrable hw.cont hw.nonneg]
      simp only [hexp]
      exact hi
    · rw [weight_integral hw.cont hw.nonneg]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [carry, val]
      rw [← hexp x]; ring
  | (m, q) :: l, a, p, ρ, hl, ha, ha1, hρ, hi => by
    have hm : 0 < m := ha.trans_lt hl.1
    have hnn := hl.2.2.2.nonneg hm.le
    have hnn' := hl.nonneg ha
    have hΦ := val_lip hnn q
    have hF := val_lip hnn' p
    have hw := bump_exp (cont_of_lip hF) (val_even p _) (val_mono hnn' p)
      (show 0 ≤ m - a by linarith [hl.1]) (zero_le_one (α := ℝ))
    simp only [one_mul] at hw
    have hρ₁ := hρ.weight hw
    set ρ₁ := ρ.withDensity fun x => ENNReal.ofReal (Real.exp (-((m - a) * val p ((m, q) :: l) x)))
    have hρ₂ := hρ₁.conv (q - p)
    set γ := gaussianReal 0 (q - p).toNNReal
    have : IsFiniteMeasure ρ := hρ.1
    have : IsFiniteMeasure ρ₁ := hρ₁.1
    have hexp : ∀ x, Real.exp (-((m - a) * val p ((m, q) :: l) x)) *
        Real.exp (m * val p ((m, q) :: l) x) = Real.exp (a * val p ((m, q) :: l) x) := fun x => by
      rw [← Real.exp_add]; ring_nf
    have hstep : ∀ x, Real.exp (m * val p ((m, q) :: l) x) =
        ∫ z, Real.exp (m * val q l (x + z)) ∂γ := fun x => exp_hopf hm.ne' (q - p) hΦ x
    have hi₁ : Integrable (fun x => Real.exp (m * val p ((m, q) :: l) x)) ρ₁ := by
      rw [weight_integrable hw.cont hw.nonneg]
      simpa only [hexp] using hi
    have hcΦ : Continuous fun x => Real.exp (m * val q l x) :=
      Real.continuous_exp.comp (continuous_const.mul (cont_of_lip hΦ))
    have hi₂ : Integrable (fun x => Real.exp (m * val q l x)) (ρ₁.conv γ) := by
      rw [integrable_conv_iff hcΦ.aestronglyMeasurable]
      refine ⟨Eventually.of_forall fun x => hΦ.integrable_exp m (q - p) x, ?_⟩
      refine hi₁.congr (Eventually.of_forall fun x => ?_)
      simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hstep x
    obtain ⟨ρ', h1, h2, h3⟩ := carry_uni_aux hl.2.2.2 hm.le hl.2.1 hρ₂ hi₂
    refine ⟨ρ', h1, h2, fun g C hg hb => ?_⟩
    rw [← h3 g C hg hb]
    have hc := carry_bounded lcosh_lip hnn q hg hb
    have hi₃ : Integrable (fun x => carry lcosh q l g x * Real.exp (m * val q l x))
        (ρ₁.conv γ) :=
      hi₂.bdd_mul (c := C) hc.1.aestronglyMeasurable
        (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hc.2 x)
    rw [integral_conv hi₃, weight_integral hw.cont hw.nonneg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hpos : 0 < ∫ z, Real.exp (m * val q l (x + z)) ∂γ :=
      integral_exp_pos (hΦ.integrable_exp m (q - p) x)
    have h4 : tilt m (q - p) (val q l) (carry lcosh q l g) x *
        Real.exp (m * val p ((m, q) :: l) x) =
        ∫ z, carry lcosh q l g (x + z) * Real.exp (m * val q l (x + z)) ∂γ := by
      calc tilt m (q - p) (val q l) (carry lcosh q l g) x * Real.exp (m * val p ((m, q) :: l) x)
          = ((∫ z, Real.exp (m * val q l (x + z)) ∂γ)⁻¹ *
              ∫ z, Real.exp (m * val q l (x + z)) * carry lcosh q l g (x + z) ∂γ) *
              ∫ z, Real.exp (m * val q l (x + z)) ∂γ := by rw [hstep x]; rfl
        _ = ∫ z, Real.exp (m * val q l (x + z)) * carry lcosh q l g (x + z) ∂γ := by
            have := hpos.ne'
            field_simp
        _ = _ := integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
    simp only
    rw [← h4, ← hexp x]
    simp only [carry, ← val_eq]
    ring

theorem carry_uni {l : Levels} (hl : Ok 0 0 l) : ∃ ρ : Measure ℝ, Uni ρ ∧
    Integrable Real.cosh ρ ∧ ∀ (g : ℝ → ℝ) (C : ℝ), Continuous g → (∀ x, |g x| ≤ C) →
      carry lcosh 0 l g 0 = ∫ x, g x * Real.cosh x ∂ρ := by
  obtain ⟨ρ, h1, h2, h3⟩ := carry_uni_aux hl le_rfl zero_lt_one uni_dirac
    (by simp only [zero_mul, Real.exp_zero]; exact integrable_const _)
  refine ⟨ρ, h1, h2, fun g C hg hb => ?_⟩
  rw [← h3 g C hg hb, integral_dirac]
  simp

end SpinGlass.Gap
