-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimContact
public import SpinGlass.Proofs.LimBeyond
public import SpinGlass.Proofs.LimExp

/-! The limit model lives on one sphere. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Cav

variable {β : ℝ} {μ : ProbabilityMeasure Level} {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁]
  [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁]
  [IsProbabilityMeasure P₂] {G : Ω₁ → ProbabilityMeasure Hil} {Y : Ω₂ → Hil → ℝ}
  {G' : Ω₁ × Ω₂ → ProbabilityMeasure Hil}
  {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {W₀ : ℝ≥0 → Ω₀ → ℝ} {X₀ : ℝ → Ω₀ → ℝ}

/-! ### The power series of `m artanh m` -/

private theorem artanh_series {m : ℝ} (hm : |m| < 1) :
    HasSum (fun j : ℕ => m ^ (2 * j + 2) / (2 * j + 1)) (m * Real.artanh m) := by
  have h1 := (Real.hasSum_log_sub_log_of_abs_lt_one hm).mul_left (m / 2)
  obtain ⟨h2, h3⟩ := abs_lt.mp hm
  have h4 : m / 2 * (Real.log (1 + m) - Real.log (1 - m)) = m * Real.artanh m := by
    rw [Real.artanh_eq_half_log ⟨h2.le, h3.le⟩, Real.log_div (by linarith) (by linarith)]
    ring
  rw [h4] at h1
  refine h1.congr_fun fun j => ?_
  ring

private theorem artanh_mul_nonneg (m : ℝ) : 0 ≤ m * Real.artanh m := by
  rcases le_total 0 m with h | h
  · exact mul_nonneg h (Real.artanh_nonneg h)
  · exact mul_nonneg_of_nonpos_of_nonpos h (Real.artanh_nonpos h)

/-- The series in extended numbers. -/
private theorem artanh_tsum {m : ℝ} (hm : |m| < 1) : ENNReal.ofReal (m * Real.artanh m) =
    ∑' j : ℕ, ENNReal.ofReal (m ^ (2 * j + 2) / (2 * j + 1)) := by
  have h := artanh_series hm
  rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun j => ?_) h.summable]
  exact div_nonneg (by rw [show 2 * j + 2 = 2 * (j + 1) by ring, pow_mul]; positivity) (by positivity)

private theorem slope_lt_one (C : Cited) (hβ : 0 < β) (μ : ProbabilityMeasure Level) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : Continuous (slopeU β μ s) ∧ ∀ x, |slopeU β μ s x| < 1 := by
  obtain ⟨-, -, h⟩ := (C.solutionStability β hβ).1 μ s hs
  have hd : ∀ x, 0 < deriv (slopeU β μ s) x := fun x => (h x).2.1
  have hmono := strictMono_of_deriv_pos hd
  refine ⟨continuous_iff_continuousAt.mpr fun x =>
    (differentiableAt_of_deriv_ne_zero (hd x).ne').continuousAt, fun x => abs_lt.mpr ⟨?_, ?_⟩⟩
  · have h1 := (abs_le.mp (h (x - 1)).1).1
    exact h1.trans_lt (hmono (by linarith))
  · have h1 := (abs_le.mp (h (x + 1)).1).2
    exact (hmono (by linarith)).trans_le h1

/-- The mean of the radial function has its maximal value. -/
theorem radial_mean (C : Cited) (hβ : 0 < β) (hμ : IsParisiMeasure β μ)
    (hI : Identities β μ P₁ P₂ G Y G') (M : Sph.Model β μ P₀ W₀ X₀) {J : ℝ → ℝ}
    (hJ : ∀ q, J q = β ^ 2 * q -
      ∫ ω, slopeU β μ q (X₀ q ω) * Real.artanh (slopeU β μ q (X₀ q ω)) ∂P₀) :
    Integrable (fun z => J (‖z.2 0‖ ^ 2)) (sampled (P₁.prod P₂) G') ∧
      ∫ z, J (‖z.2 0‖ ^ 2) ∂sampled (P₁.prod P₂) G' =
        β ^ 2 * ∫ q, (q : ℝ) ^ 2 ∂(μ : Measure Level) := by
  have hc := hI.toCavity
  have hprob := Sph.sampled_prob (P := P₁.prod P₂) hc.measG'
  set S := sampled (P₁.prod P₂) G' with hS
  have hq01 : ∀ᵐ z ∂S, ‖z.2 0‖ ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [cavity_ball hc] with z hz
    exact ⟨sq_nonneg _, by nlinarith [hz 0, norm_nonneg (z.2 0)]⟩
  have hqm : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => ‖z.2 0‖ ^ 2 :=
    ((measurable_pi_apply 0).comp measurable_snd).norm.pow_const 2
  have hqi : Integrable (fun z => ‖z.2 0‖ ^ 2) S := by
    refine Integrable.of_bound hqm.aestronglyMeasurable 1 (hq01.mono fun z hz => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg hz.1]; exact hz.2
  have hmm := measurable_mag (Ω₁ := Ω₁) hc.field.meas 0
  -- the moments as functions of the level, continued by constants
  let g : ℕ → ℝ → ℝ := fun n s => ∫ ω, slopeU β μ s (X₀ s ω) ^ n ∂P₀
  have hgc : ∀ n, ContinuousOn (g n) (Set.Icc 0 1) := fun n => scalar_moment_continuous C hβ hμ M n
  let g' : ℕ → ℝ → ℝ := fun n s => g n (Set.projIcc (0 : ℝ) 1 zero_le_one s)
  have hg'c : ∀ n, Continuous (g' n) := fun n =>
    (continuousOn_iff_continuous_restrict.mp (hgc n)).comp continuous_projIcc
  have hg' : ∀ n, ∀ s ∈ Set.Icc (0 : ℝ) 1, g' n s = g n s := fun n s hs => by
    simp only [g']; rw [Set.projIcc_of_mem zero_le_one hs]
  have heven : ∀ (j : ℕ) (x : ℝ), 0 ≤ x ^ (2 * j + 2) := fun j x => by
    rw [show 2 * j + 2 = 2 * (j + 1) by ring, pow_mul]; positivity
  have hg0 : ∀ (j : ℕ) s, 0 ≤ g' (2 * j + 2) s := fun j s => integral_nonneg fun ω => heven j _
  have hj0 : ∀ j : ℕ, (0 : ℝ) < 2 * j + 1 := fun j => by positivity
  -- the scalar integral as a series
  let ψ : ℝ → ℝ := fun s => ∫ ω, slopeU β μ s (X₀ s ω) * Real.artanh (slopeU β μ s (X₀ s ω)) ∂P₀
  let Ψ : (Ω₁ × Ω₂) × (ℕ → Hil) → ℝ≥0∞ := fun z =>
    ∑' j : ℕ, ENNReal.ofReal (g' (2 * j + 2) (‖z.2 0‖ ^ 2) / (2 * j + 1))
  have hterm : ∀ j : ℕ, Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) =>
      ENNReal.ofReal (g' (2 * j + 2) (‖z.2 0‖ ^ 2) / (2 * j + 1)) := fun j =>
    (((hg'c _).measurable.comp hqm).div_const _).ennreal_ofReal
  have hΨm : Measurable Ψ := Measurable.tsum hterm
  have hψ : ∀ s ∈ Set.Icc (0 : ℝ) 1, ψ s =
      (∑' j : ℕ, ENNReal.ofReal (g' (2 * j + 2) s / (2 * j + 1))).toReal := fun s hs => by
    obtain ⟨hsc, hs1⟩ := slope_lt_one C hβ μ hs
    have hum : Measurable fun ω => slopeU β μ s (X₀ s ω) := hsc.measurable.comp (M.measX s)
    have hu1 : ∀ ω, |slopeU β μ s (X₀ s ω)| < 1 := fun ω => hs1 _
    -- measurability of the product through the series
    have hF : Measurable fun ω => slopeU β μ s (X₀ s ω) * Real.artanh (slopeU β μ s (X₀ s ω)) := by
      have h1 : (fun ω => slopeU β μ s (X₀ s ω) * Real.artanh (slopeU β μ s (X₀ s ω))) =
          fun ω => (∑' j : ℕ, ENNReal.ofReal (slopeU β μ s (X₀ s ω) ^ (2 * j + 2) /
            (2 * j + 1))).toReal := by
        funext ω
        rw [← artanh_tsum (hu1 ω), ENNReal.toReal_ofReal (artanh_mul_nonneg _)]
      rw [h1]
      exact (Measurable.tsum fun j => ((hum.pow_const _).div_const _).ennreal_ofReal).ennreal_toReal
    simp only [ψ]
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => artanh_mul_nonneg _)
      hF.aestronglyMeasurable]
    congr 1
    simp only [artanh_tsum (hu1 _)]
    rw [lintegral_tsum fun j => ((hum.pow_const _).div_const _).ennreal_ofReal.aemeasurable]
    refine tsum_congr fun j => ?_
    have hi : Integrable (fun ω => slopeU β μ s (X₀ s ω) ^ (2 * j + 2) / (2 * j + 1)) P₀ := by
      refine (Integrable.of_bound (hum.pow_const _).aestronglyMeasurable 1
        (Eventually.of_forall fun ω => ?_)).div_const _
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (hu1 ω).le
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun ω =>
      div_nonneg (heven j _) (hj0 j).le), integral_div, hg' _ s hs]
  have hψΨ : ∀ᵐ z ∂S, ψ (‖z.2 0‖ ^ 2) = (Ψ z).toReal := hq01.mono fun z hz => hψ _ hz
  -- the field times the magnetization
  let H : (Ω₁ × Ω₂) × (ℕ → Hil) → ℝ := fun z => Y z.1.2 (z.2 0) * mag Y z 0
  have hHe : ∀ z, H z = mag Y z 0 * Real.artanh (mag Y z 0) := fun z => by
    simp only [H, mag, Real.artanh_tanh]; ring
  have hYm : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => Y z.1.2 (z.2 0) :=
    hc.field.meas.comp ((measurable_snd.comp measurable_fst).prodMk
      ((measurable_pi_apply 0).comp measurable_snd))
  have hHi : Integrable H S := by
    refine (sample_exp hc 1).mono' (hYm.mul hmm).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, one_mul]
    calc _ ≤ |Y z.1.2 (z.2 0)| * 1 := mul_le_mul_of_nonneg_left (abs_mag_le z 0) (abs_nonneg _)
      _ ≤ _ := by linarith [Real.add_one_le_exp |Y z.1.2 (z.2 0)|]
  have hH0 : ∀ z, 0 ≤ H z := fun z => by rw [hHe]; exact artanh_mul_nonneg _
  have hmom : ∀ j : ℕ, ∫⁻ z, ENNReal.ofReal (mag Y z 0 ^ (2 * j + 2) / (2 * j + 1)) ∂S =
      ∫⁻ z, ENNReal.ofReal (g' (2 * j + 2) (‖z.2 0‖ ^ 2) / (2 * j + 1)) ∂S := fun j => by
    have h1 := one_moment C hβ hμ hI M (2 * j + 2) (F := fun _ => 1)
      ⟨measurable_const, 1, fun _ => by simp⟩
    simp only [one_mul] at h1
    have hi1 : Integrable (fun z => mag Y z 0 ^ (2 * j + 2) / (2 * j + 1)) S := by
      refine (Integrable.of_bound (hmm.pow_const _).aestronglyMeasurable 1
        (Eventually.of_forall fun z => ?_)).div_const _
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (abs_mag_le z 0)
    have hi2 : Integrable (fun z => g' (2 * j + 2) (‖z.2 0‖ ^ 2) / (2 * j + 1)) S := by
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hgc (2 * j + 2))
      refine (Integrable.of_bound ((hg'c _).measurable.comp hqm).aestronglyMeasurable B
        (Eventually.of_forall fun z => ?_)).div_const _
      exact hB _ (Set.projIcc (0 : ℝ) 1 zero_le_one _).2
    rw [← ofReal_integral_eq_lintegral_ofReal hi1 (Eventually.of_forall fun z =>
        div_nonneg (heven j _) (hj0 j).le),
      ← ofReal_integral_eq_lintegral_ofReal hi2 (Eventually.of_forall fun z =>
        div_nonneg (hg0 j _) (hj0 j).le), integral_div, integral_div, h1]
    congr 2
    refine integral_congr_ae (hq01.mono fun z hz => ?_)
    exact (hg' _ _ hz).symm
  have hΨH : ∫⁻ z, Ψ z ∂S = ∫⁻ z, ENNReal.ofReal (H z) ∂S := by
    simp only [Ψ]
    rw [lintegral_tsum fun j => (hterm j).aemeasurable]
    simp only [← hmom, hHe]
    rw [← lintegral_tsum fun j => ((hmm.pow_const _).div_const _).ennreal_ofReal.aemeasurable]
    refine lintegral_congr fun z => ?_
    exact (artanh_tsum (Real.abs_tanh_lt_one _)).symm
  have hΨtop : ∫⁻ z, Ψ z ∂S ≠ ⊤ := by
    rw [hΨH, ← ofReal_integral_eq_lintegral_ofReal hHi (Eventually.of_forall hH0)]
    exact ENNReal.ofReal_ne_top
  have hψi : Integrable (fun z => ψ (‖z.2 0‖ ^ 2)) S :=
    (integrable_toReal_of_lintegral_ne_top hΨm.aemeasurable hΨtop).congr
      (hψΨ.mono fun z h => h.symm)
  have hψe : ∫ z, ψ (‖z.2 0‖ ^ 2) ∂S = ∫ z, H z ∂S := by
    rw [integral_congr_ae hψΨ, integral_toReal hΨm.aemeasurable
      (ae_lt_top hΨm hΨtop), hΨH, ← ofReal_integral_eq_lintegral_ofReal hHi
        (Eventually.of_forall hH0), ENNReal.toReal_ofReal (integral_nonneg hH0)]
  have hJe : (fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => J (‖z.2 0‖ ^ 2)) =
      fun z => β ^ 2 * ‖z.2 0‖ ^ 2 - ψ (‖z.2 0‖ ^ 2) := funext fun z => hJ _
  rw [hJe]
  refine ⟨(hqi.const_mul _).sub hψi, ?_⟩
  rw [integral_sub (hqi.const_mul _) hψi, integral_const_mul, hψe]
  have h1 : ∫ z, H z ∂S = _ := hI.mean
  rw [h1]
  ring

theorem radius (C : Cited) (hβ : 0 < β) (hμ : IsParisiMeasure β μ) {Q : Level}
    (hQ : IsGreatest (μ : Measure Level).support Q) (hQ0 : 0 < (Q : ℝ))
    (hI : Identities β μ P₁ P₂ G Y G') :
    (∀ᵐ z ∂sampled (P₁.prod P₂) G', ∀ i, ‖z.2 i‖ ^ 2 = Q) ∧
      ∀ᵐ ω ∂P₁, ∀ᵐ v ∂(G ω : Measure Hil), ‖v‖ ^ 2 = Q := by
  have hc := hI.toCavity
  have hprob := Sph.sampled_prob (P := P₁.prod P₂) hc.measG'
  obtain ⟨Ω₀, _, P₀, W₀, _, hW, hWm, hWc⟩ := Sph.exists_brownian
  obtain ⟨X₀, M⟩ := Sph.exists_flow C hβ μ hW hWm hWc
  let J : ℝ → ℝ := fun q => β ^ 2 * q -
    ∫ ω, slopeU β μ q (X₀ q ω) * Real.artanh (slopeU β μ q (X₀ q ω)) ∂P₀
  obtain ⟨-, -, -, hlt, heq⟩ := C.radialIdentity β hβ μ hμ Q hQ hQ0 Ω₀ P₀ W₀ X₀ M.brown M.solves J
    fun q => rfl
  obtain ⟨hJi, hJm⟩ := radial_mean C hβ hμ hI M (J := J) fun q => rfl
  set m := β ^ 2 * ∫ t, (t : ℝ) ^ 2 ∂(μ : Measure Level)
  have hball := cavity_ball hc
  have h01 : ∀ᵐ z ∂sampled (P₁.prod P₂) G', ‖z.2 0‖ ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hball] with z hz
    exact ⟨sq_nonneg _, by nlinarith [hz 0, norm_nonneg (z.2 0)]⟩
  -- the radial function is maximal almost surely
  have h1 : ∀ᵐ z ∂sampled (P₁.prod P₂) G', 0 ≤ m - J (‖z.2 0‖ ^ 2) := by
    filter_upwards [h01] with z hz
    rcases lt_or_ge (‖z.2 0‖ ^ 2) (Q : ℝ) with h | h
    · linarith [hlt _ hz.1 h]
    · linarith [heq _ h hz.2]
  have h2 : ∫ z, (m - J (‖z.2 0‖ ^ 2)) ∂sampled (P₁.prod P₂) G' = 0 := by
    rw [integral_sub (integrable_const m) hJi, hJm]; simp
  have h3 := (integral_eq_zero_iff_of_nonneg_ae h1 ((integrable_const m).sub hJi)).mp h2
  have h0 : ∀ᵐ z ∂sampled (P₁.prod P₂) G', ‖z.2 0‖ ^ 2 = Q := by
    filter_upwards [h3, h01, contact C hβ hμ hI M] with z h4 h5 h6
    have h7 : m - J (‖z.2 0‖ ^ 2) = 0 := h4
    refine le_antisymm (not_lt.mp fun h8 => ?_) (not_lt.mp fun h8 => ?_)
    · have h9 := beyond_top C hβ hμ hQ hQ0 M h8 h5.2
      rw [h6] at h9
      exact lt_irrefl _ h9
    · linarith [hlt _ h5.1 h8]
  constructor
  · refine ae_all_iff.mpr fun i => ?_
    have hperm := Sph.sampled_perm (P := P₁.prod P₂) hc.measG' (Equiv.swap 0 i)
    have hφ : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) =>
        (z.1, fun k => z.2 (Equiv.swap 0 i k)) := measurable_fst.prodMk
      (Measurable.of_eval fun k => (measurable_pi_apply _).comp measurable_snd)
    rw [← hperm] at h0
    have h4 := ae_of_ae_map hφ.aemeasurable h0
    filter_upwards [h4] with z hz
    simpa using hz
  · -- the first sample has the reweighted law
    let A : Set Hil := {v | ‖v‖ ^ 2 = Q}
    have hA : MeasurableSet A := measurableSet_eq_fun (measurable_norm.pow_const 2) measurable_const
    let Φ : Ω₁ × Ω₂ → (Fin 1 → Hil) → ℝ≥0∞ := fun _ v => Aᶜ.indicator (fun _ => 1) (v 0)
    have hind : Measurable (Aᶜ.indicator fun _ => (1 : ℝ≥0∞)) := measurable_const.indicator hA.compl
    have hΦ : Measurable (Function.uncurry Φ) :=
      hind.comp ((measurable_pi_apply 0).comp measurable_snd)
    have h4 := Sph.lintegral_sampled (P := P₁.prod P₂) hc.measG' 1 hΦ
    have h5 : ∫⁻ z, Φ z.1 (fun k => z.2 k) ∂sampled (P₁.prod P₂) G' = 0 := by
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [h0] with z hz
      exact Set.indicator_of_notMem (fun h : z.2 0 ∈ Aᶜ => h hz) _
    have h6 : ∀ w, ∫⁻ v, Φ w v ∂Measure.pi (fun _ : Fin 1 => (G' w : Measure Hil)) =
        (G' w : Measure Hil) Aᶜ := fun w => by
      have h7 := measurePreserving_eval (fun _ : Fin 1 => (G' w : Measure Hil)) 0
      refine (h7.lintegral_comp hind).trans ?_
      rw [lintegral_indicator_const hA.compl, one_mul]
    simp only [h6] at h4
    rw [h5] at h4
    have hGm : Measurable fun w => (G' w : Measure Hil) Aᶜ :=
      (Measure.measurable_coe hA.compl).comp (measurable_subtype_coe.comp hc.measG')
    have h7 := (lintegral_eq_zero_iff hGm).mp h4.symm
    have h8 : ∀ᵐ w ∂P₁.prod P₂, ∀ᵐ v ∂(G w.1 : Measure Hil), ‖v‖ ^ 2 = Q := by
      filter_upwards [h7, hc.cavity, weight_integrable hc.measG hc.ball hc.field 1] with w h9 hw hwi
      have hwm : Measurable (weight β (Y w.2)) := by
        have h := (measurable_weight (β := β) hc.field.meas).comp (measurable_prodMk_left (x := w.2))
        exact h
      have h10 : (G w.1 : Measure Hil) ≪ (G' w : Measure Hil) := by
        rw [hw]
        refine withDensity_absolutelyContinuous' (hwm.div_const _).ennreal_ofReal.aemeasurable
          (Eventually.of_forall fun v => ?_)
        rw [Ne, ENNReal.ofReal_eq_zero, not_le]
        exact div_pos (weight_pos _ _) (one_pos.trans_le hwi.2.2)
      exact h10 h9
    filter_upwards [Measure.ae_ae_of_ae_prod h8] with ω h9
    exact h9.exists.choose_spec

end SpinGlass.Cav
