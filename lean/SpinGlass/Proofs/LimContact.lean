-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimOne
public import SpinGlass.Proofs.LimPass

/-! The squared norm is a fixed point of the second moment. -/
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

private theorem inner_close {v w x : Hil} {δ : ℝ} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hx : ‖x‖ ≤ 1)
    (h1 : dist v x < δ) (h2 : dist w x < δ) : |inner ℝ v w - ‖x‖ ^ 2| ≤ 2 * δ := by
  have e : inner ℝ v w - ‖x‖ ^ 2 = inner ℝ (v - x) w + inner ℝ x (w - x) := by
    rw [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq]; ring
  rw [dist_eq_norm] at h1 h2
  have h3 := abs_real_inner_le_norm (v - x) w
  have h4 := abs_real_inner_le_norm x (w - x)
  have h5 : ‖v - x‖ * ‖w‖ ≤ δ * 1 :=
    mul_le_mul h1.le hw (norm_nonneg _) ((norm_nonneg _).trans h1.le)
  have h6 : ‖x‖ * ‖w - x‖ ≤ 1 * δ := mul_le_mul hx h2.le (norm_nonneg _) zero_le_one
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith

/-- The claim for functions of the entries with labels below `n`. -/
private theorem square_cylinder (hI : Identities β μ P₁ P₂ G Y G') {n : ℕ} (hn : 1 ≤ n)
    {F₀ : ({p : Pair // p.1.2 < n} → Set.Icc (-1 : ℝ) 1) → ℝ} (hF₀ : boundedBorel F₀) :
    ∫ z, F₀ (past n (arrOf z.2)) * (mag Y z 0 ^ 2 - ‖z.2 0‖ ^ 2) ∂sampled (P₁.prod P₂) G' = 0 := by
  have hc := hI.toCavity
  have hprob := Sph.sampled_prob (P := P₁.prod P₂) hc.measG'
  set S := sampled (P₁.prod P₂) G' with hS
  obtain ⟨B, hB⟩ := hF₀.2
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB fun _ => ⟨0, by norm_num, by norm_num⟩)
  have harr : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => arrOf z.2 :=
    measurable_arrOf.comp measurable_snd
  have hpast : Measurable (past n) := Measurable.of_eval fun p => measurable_pi_apply _
  have hF : Measurable fun r : Arr => F₀ (past n r) := hF₀.1.comp hpast
  have hball := cavity_ball hc
  have hb : ∀ᵐ x ∂P₁.prod P₂, ∀ᵐ v ∂(G' x : Measure Hil), ‖v‖ ≤ 1 := by
    filter_upwards [hc.cavity, Measure.quasiMeasurePreserving_fst.ae hc.ball] with z hz hs
    rw [hz]
    exact (withDensity_absolutelyContinuous _ _).ae_le hs
  have hm := fun a => measurable_mag (Ω₁ := Ω₁) hc.field.meas a
  have hnm : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => ‖z.2 0‖ ^ 2 :=
    ((measurable_pi_apply 0).comp measurable_snd).norm.pow_const 2
  obtain ⟨C, hC⟩ := near_error hc
  have hij : n < n + 1 := Nat.lt_succ_self n
  -- the two new labels
  let ι : Fin 2 ↪ ℕ := ⟨fun a => n + a, fun a b h => Fin.ext (by simpa using h)⟩
  have hι : ∀ a : Fin 2, n ≤ ι a := fun a => Nat.le_add_right n a
  have hc0 : ∀ a b : Fin 2, (fun _ => 0 : Fin 2 → ℕ) a ≠ ι b := fun a b => by
    have := hι b; change 0 ≠ ι b; omega
  let f : (Ω₁ × Ω₂) × (ℕ → Hil) → ℝ := fun z => F₀ (past n (arrOf z.2))
  have hfm : Measurable f := hF.comp harr
  have hfB : ∀ z, |f z| ≤ B := fun z => hB _
  -- functions that do not read the new labels
  have hold : ∀ (x : Ω₁ × Ω₂) (v w : ℕ → Hil), (∀ k, (∀ a : Fin 2, k ≠ ι a) → v k = w k) →
      f (x, v) = f (x, w) ∧ v 0 = w 0 := fun x v w h => by
    have h1 : ∀ k < n, v k = w k := fun k hk => h k fun a => by have := hι a; omega
    refine ⟨congrArg F₀ (funext fun p => ?_), h1 0 hn⟩
    have h2 : p.1.1.2 < n := p.2
    have h3 : p.1.1.1 < n := p.1.2.trans h2
    change arrOf v p.1 = arrOf w p.1
    unfold arrOf
    rw [h1 _ h2, h1 _ h3]
  -- the bound for one radius
  have hbound : ∀ δ : ℝ, 0 < δ → |∫ z, f z * (mag Y z 0 ^ 2 - ‖z.2 0‖ ^ 2) ∂S| ≤
      B * (2 * C + 2) * δ := fun δ hδ => by
    let w : (Ω₁ × Ω₂) × (ℕ → Hil) → ℝ := fun z => near G' δ z 0 n * near G' δ z 0 (n + 1)
    have hwprod : ∀ z, ∏ a : Fin 2, near G' δ z 0 (ι a) = w z := fun z => by
      rw [Fin.prod_univ_two]; rfl
    have hw0 : ∀ z, 0 ≤ w z := fun z => mul_nonneg (near_nonneg _ _ _ _) (near_nonneg _ _ _ _)
    have hwm : Measurable w :=
      (measurable_near hc.measG' δ 0 n).mul (measurable_near hc.measG' δ 0 (n + 1))
    have hint : ∀ {g : (Ω₁ × Ω₂) × (ℕ → Hil) → ℝ}, Measurable g → Integrable g S →
        (∀ x v w, (∀ k, (∀ a : Fin 2, k ≠ ι a) → v k = w k) → g (x, v) = g (x, w)) →
        Integrable (fun z => g z * w z) S ∧ ∫ z, g z * w z ∂S = ∫ z, g z ∂S := fun hg hi hd => by
      have h := near_integral (P := P₁.prod P₂) hc.measG' ι (fun _ => 0) hc0 hδ hg hd hi
      simp only [hwprod] at h
      exact h
    -- the total mass
    obtain ⟨hwi, hw1⟩ := hint (g := fun _ => 1) measurable_const (integrable_const 1)
      fun _ _ _ _ => rfl
    simp only [one_mul, integral_const, probReal_univ, smul_eq_mul, mul_one] at hwi hw1
    -- the main function
    have hgm : Measurable fun z => f z * (mag Y z 0 ^ 2 - ‖z.2 0‖ ^ 2) :=
      hfm.mul (((hm 0).pow_const 2).sub hnm)
    have hgi : Integrable (fun z => f z * (mag Y z 0 ^ 2 - ‖z.2 0‖ ^ 2)) S := by
      refine Integrable.of_bound hgm.aestronglyMeasurable (B * 1) ?_
      filter_upwards [hball] with z hz
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul (hfB z) ?_ (abs_nonneg _) hB0
      have h1 := abs_le.mp (abs_mag_le (Y := Y) z 0)
      have h2 : mag Y z 0 ^ 2 ≤ 1 := by nlinarith [h1.1, h1.2]
      have h3 : ‖z.2 0‖ ^ 2 ≤ 1 := by nlinarith [hz 0, norm_nonneg (z.2 0)]
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (mag Y z 0), sq_nonneg ‖z.2 0‖]
    obtain ⟨hgwi, hgw⟩ := hint hgm hgi fun x v v' h => by
      obtain ⟨h1, h2⟩ := hold x v v' h
      simp only [h1, mag, h2]
    -- one factor of the weight and one difference
    have hdiff : ∀ k : Fin 2, Integrable (fun z => w z * |mag Y z (ι k) - mag Y z 0|) S ∧
        ∫ z, w z * |mag Y z (ι k) - mag Y z 0| ∂S ≤ C * δ := fun k => by
      let l : Fin 2 := 1 - k
      have hkl : ∀ z, w z = near G' δ z 0 (ι k) * near G' δ z 0 (ι l) := fun z => by
        rw [← hwprod z, Fin.prod_univ_two]
        fin_cases k
        · rfl
        · exact mul_comm _ _
      have hne : ι l ≠ ι k := fun h => by
        have h1 := ι.injective h
        fin_cases k <;> simp [l] at h1
      obtain ⟨he1, he2⟩ := hC δ hδ 0 (ι k) (hc0 0 k)
      let ι' : Unit ↪ ℕ := ⟨fun _ => ι l, fun _ _ _ => rfl⟩
      have h := near_integral (P := P₁.prod P₂) hc.measG' ι' (fun _ => 0) (fun _ _ => hc0 0 l) hδ
        (f := fun z => near G' δ z 0 (ι k) * |mag Y z (ι k) - mag Y z 0|)
        ((measurable_near hc.measG' δ 0 (ι k)).mul
          (measurable_abs.comp ((hm (ι k)).sub (hm 0))))
        (fun x v v' h => by
          have h1 : v 0 = v' 0 := h 0 fun _ => hc0 0 l
          have h2 : v (ι k) = v' (ι k) := h (ι k) fun _ => hne.symm
          simp only [near, mag, h1, h2]) he1
      simp only [Finset.univ_unique, Finset.prod_singleton] at h
      have h3 : ∀ z, w z * |mag Y z (ι k) - mag Y z 0| =
          near G' δ z 0 (ι k) * |mag Y z (ι k) - mag Y z 0| * near G' δ z 0 (ι l) := fun z => by
        rw [hkl]; ring
      simp only [h3]
      exact ⟨h.1, h.2.trans_le he2⟩
    -- the site identity for the weighted function
    obtain ⟨w₁, hw₁, hw₁0, hw₁e⟩ := near_of_array (P := P₁.prod P₂) hc.measG' hb hδ
      (show 0 ≠ n by omega)
    obtain ⟨w₂, hw₂, hw₂0, hw₂e⟩ := near_of_array (P := P₁.prod P₂) hc.measG' hb hδ
      (show 0 ≠ n + 1 by omega)
    let H : Arr → ℝ := fun r => F₀ (past n r) * (w₁ r * w₂ r)
    have hHe : ∀ᵐ z ∂S, H (arrOf z.2) = f z * w z := by
      filter_upwards [hw₁e, hw₂e] with z h1 h2
      simp only [H, h1, h2]; rfl
    have hfwi : Integrable (fun z => f z * w z) S := by
      refine (hwi.const_mul B).mono' (hfm.mul hwm).aestronglyMeasurable
        (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 z)]
      exact mul_le_mul_of_nonneg_right (hfB z) (hw0 z)
    have hsite := hI.site n (n + 1) hij H (hF.mul (hw₁.mul hw₂)) (hfwi.congr
      (hHe.mono fun z h => h.symm))
    have hsite' : ∫ z, f z * w z * (mag Y z n * mag Y z (n + 1)) ∂S =
        ∫ z, f z * w z * (arrOf z.2 ⟨(n, n + 1), hij⟩ : ℝ) ∂S := by
      refine ((integral_congr_ae ?_).trans hsite).trans (integral_congr_ae ?_)
      · filter_upwards [hHe] with z h; rw [h]
      · filter_upwards [hHe] with z h; rw [h]
    -- the integrand against the error
    have hAm : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => (arrOf z.2 ⟨(n, n + 1), hij⟩ : ℝ) :=
      measurable_subtype_coe.comp ((measurable_pi_apply _).comp harr)
    have hi1 : Integrable (fun z => f z * w z * (mag Y z n * mag Y z (n + 1))) S := by
      refine hfwi.mul_bdd (c := 1) ((hm n).mul (hm (n + 1))).aestronglyMeasurable
        (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (abs_mag_le z n) (abs_mag_le z (n + 1)) (abs_nonneg _) zero_le_one).trans
        (one_mul 1).le
    have hi2 : Integrable (fun z => f z * w z * (arrOf z.2 ⟨(n, n + 1), hij⟩ : ℝ)) S :=
      hfwi.mul_bdd (c := 1) hAm.aestronglyMeasurable (Eventually.of_forall fun z =>
        abs_le.mpr (arrOf z.2 _).2)
    have h0 : ∫ z, f z * (mag Y z 0 ^ 2 - ‖z.2 0‖ ^ 2) ∂S = ∫ z, (f z * (mag Y z 0 ^ 2 -
        ‖z.2 0‖ ^ 2) * w z - (f z * w z * (mag Y z n * mag Y z (n + 1)) -
          f z * w z * (arrOf z.2 ⟨(n, n + 1), hij⟩ : ℝ))) ∂S := by
      have hd : Integrable (fun z => f z * w z * (mag Y z n * mag Y z (n + 1)) -
          f z * w z * (arrOf z.2 ⟨(n, n + 1), hij⟩ : ℝ)) S := hi1.sub hi2
      rw [integral_sub hgwi hd, integral_sub hi1 hi2, hsite', sub_self, sub_zero, hgw]
    have hEi : Integrable (fun z => B * (w z * |mag Y z (ι 0) - mag Y z 0| +
        w z * |mag Y z (ι 1) - mag Y z 0| + 2 * δ * w z)) S :=
      (((hdiff 0).1.add (hdiff 1).1).add (hwi.const_mul (2 * δ))).const_mul B
    rw [h0]
    calc _ ≤ ∫ z, B * (w z * |mag Y z (ι 0) - mag Y z 0| + w z * |mag Y z (ι 1) - mag Y z 0| +
          2 * δ * w z) ∂S := by
          refine abs_integral_le_integral_abs.trans (integral_mono_ae
            (hgwi.sub (hi1.sub hi2)).abs hEi ?_)
          filter_upwards [hball] with z hz
          have e1 : ι 0 = n := rfl
          have e2 : ι 1 = n + 1 := rfl
          rw [e1, e2]
          set a := mag Y z 0
          set b := mag Y z n
          set c := mag Y z (n + 1)
          have ha : |a| ≤ 1 := abs_mag_le z 0
          have hb' : |b| ≤ 1 := abs_mag_le z n
          have e3 : f z * (a ^ 2 - ‖z.2 0‖ ^ 2) * w z - (f z * w z * (b * c) -
              f z * w z * (arrOf z.2 ⟨(n, n + 1), hij⟩ : ℝ)) =
              f z * (w z * (a * (a - b) + b * (a - c)) +
                w z * ((arrOf z.2 ⟨(n, n + 1), hij⟩ : ℝ) - ‖z.2 0‖ ^ 2)) := by ring
          have h4 : |a * (a - b) + b * (a - c)| ≤ |b - a| + |c - a| := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_sub_comm a b, abs_sub_comm a c]
            have h5 := mul_le_mul_of_nonneg_right ha (abs_nonneg (b - a))
            have h6 := mul_le_mul_of_nonneg_right hb' (abs_nonneg (c - a))
            linarith
          have h7 : w z * |(arrOf z.2 ⟨(n, n + 1), hij⟩ : ℝ) - ‖z.2 0‖ ^ 2| ≤ 2 * δ * w z := by
            by_cases hz0 : w z = 0
            · rw [hz0, zero_mul, mul_zero]
            · have h8 : near G' δ z 0 n ≠ 0 := left_ne_zero_of_mul hz0
              have h9 : near G' δ z 0 (n + 1) ≠ 0 := right_ne_zero_of_mul hz0
              have h10 : dist (z.2 n) (z.2 0) < δ := by
                by_contra hcon; exact h8 (by simp only [near, hcon, ite_false])
              have h11 : dist (z.2 (n + 1)) (z.2 0) < δ := by
                by_contra hcon; exact h9 (by simp only [near, hcon, ite_false])
              have h12 := inner_close (hz n) (hz (n + 1)) (hz 0) h10 h11
              rw [arrOf_apply hz, mul_comm]
              exact mul_le_mul_of_nonneg_right h12 (hw0 z)
          change |f z * (a ^ 2 - ‖z.2 0‖ ^ 2) * w z - (f z * w z * (b * c) -
            f z * w z * (arrOf z.2 ⟨(n, n + 1), hij⟩ : ℝ))| ≤ _
          rw [e3, abs_mul]
          refine mul_le_mul (hfB z) ?_ (abs_nonneg _) hB0
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul (w z), abs_mul (w z), abs_of_nonneg (hw0 z)]
          have h13 := mul_le_mul_of_nonneg_left h4 (hw0 z)
          linarith
      _ ≤ B * (C * δ + C * δ + 2 * δ) := by
          rw [integral_const_mul]
          refine mul_le_mul_of_nonneg_left ?_ hB0
          have h14 := integral_add ((hdiff 0).1.add (hdiff 1).1) (hwi.const_mul (2 * δ))
          have h15 := integral_add (hdiff 0).1 (hdiff 1).1
          simp only [Pi.add_apply] at h14
          rw [h14, h15, integral_const_mul, hw1]
          linarith [(hdiff 0).2, (hdiff 1).2]
      _ = _ := by ring
  -- the radius tends to zero
  have hlim : Tendsto (fun δ : ℝ => B * (2 * C + 2) * δ) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun δ : ℝ => B * (2 * C + 2) * δ) (𝓝 0) (𝓝 (B * (2 * C + 2) * 0)) :=
      tendsto_id.const_mul _
    rw [mul_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have h2 : |∫ z, f z * (mag Y z 0 ^ 2 - ‖z.2 0‖ ^ 2) ∂S| ≤ 0 :=
    ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun δ hδ => hbound δ hδ)
  exact abs_nonpos_iff.mp h2

private theorem moment_bdd (hc : Cavity β P₁ P₂ G Y G') :
    Integrable (fun z => mag Y z 0 ^ 2) (sampled (P₁.prod P₂) G') ∧
      Integrable (fun z => ‖z.2 0‖ ^ 2) (sampled (P₁.prod P₂) G') := by
  have hprob := Sph.sampled_prob (P := P₁.prod P₂) hc.measG'
  constructor
  · refine Integrable.of_bound ((measurable_mag hc.field.meas 0).pow_const 2).aestronglyMeasurable 1
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_mag_le z 0)
  · refine Integrable.of_bound (((measurable_pi_apply 0).comp
      measurable_snd).norm.pow_const 2).aestronglyMeasurable 1 ?_
    filter_upwards [cavity_ball hc] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [hz 0, norm_nonneg (z.2 0)]

theorem square_moment (hI : Identities β μ P₁ P₂ G Y G') {F : Arr → ℝ} (hF : boundedBorel F) :
    ∫ z, F (arrOf z.2) * mag Y z 0 ^ 2 ∂sampled (P₁.prod P₂) G' =
      ∫ z, F (arrOf z.2) * ‖z.2 0‖ ^ 2 ∂sampled (P₁.prod P₂) G' := by
  have hc := hI.toCavity
  have harr : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => arrOf z.2 :=
    measurable_arrOf.comp measurable_snd
  obtain ⟨h1, h2⟩ := moment_bdd hc
  have h := zero_of_cylinder harr (h1.sub h2) (fun n F₀ hF₀ => ?_) hF
  · obtain ⟨B, hB⟩ := hF.2
    have h3 : ∀ {g : (Ω₁ × Ω₂) × (ℕ → Hil) → ℝ}, Integrable g (sampled (P₁.prod P₂) G') →
        Integrable (fun z => F (arrOf z.2) * g z) (sampled (P₁.prod P₂) G') := fun hg =>
      hg.bdd_mul (hF.1.comp harr).aestronglyMeasurable (Eventually.of_forall fun z => hB _)
    have h4 := integral_sub (h3 h1) (h3 h2)
    have h5 : ∫ z, (F (arrOf z.2) * mag Y z 0 ^ 2 - F (arrOf z.2) * ‖z.2 0‖ ^ 2)
        ∂sampled (P₁.prod P₂) G' = 0 := by
      rw [← h]
      exact integral_congr_ae (Eventually.of_forall fun z => by simp only [Pi.sub_apply]; ring)
    rw [h5] at h4
    linarith
  · -- one more label does no harm
    let j : ({p : Pair // p.1.2 < n + 1} → Set.Icc (-1 : ℝ) 1) →
        ({p : Pair // p.1.2 < n} → Set.Icc (-1 : ℝ) 1) :=
      fun x p => x ⟨p.1, p.2.trans (Nat.lt_succ_self n)⟩
    have hj : Measurable j := Measurable.of_eval fun p => measurable_pi_apply _
    exact square_cylinder hI (Nat.succ_le_succ (Nat.zero_le n)) (F₀ := F₀ ∘ j)
      ⟨hF₀.1.comp hj, hF₀.2.choose, fun x => hF₀.2.choose_spec _⟩

theorem contact (C : Cited) (hβ : 0 < β) (hμ : IsParisiMeasure β μ)
    (hI : Identities β μ P₁ P₂ G Y G') (M : Sph.Model β μ P₀ W₀ X₀) :
    ∀ᵐ z ∂sampled (P₁.prod P₂) G',
      ∫ ω, slopeU β μ (‖z.2 0‖ ^ 2) (X₀ (‖z.2 0‖ ^ 2) ω) ^ 2 ∂P₀ = ‖z.2 0‖ ^ 2 := by
  have hc := hI.toCavity
  have hprob := Sph.sampled_prob (P := P₁.prod P₂) hc.measG'
  have harr : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => arrOf z.2 :=
    measurable_arrOf.comp measurable_snd
  have hb : ∀ᵐ x ∂P₁.prod P₂, ∀ᵐ v ∂(G' x : Measure Hil), ‖v‖ ≤ 1 := by
    filter_upwards [hc.cavity, Measure.quasiMeasurePreserving_fst.ae hc.ball] with z hz hs
    rw [hz]
    exact (withDensity_absolutelyContinuous _ _).ae_le hs
  set Γ : ℝ → ℝ := fun s => ∫ ω, slopeU β μ s (X₀ s ω) ^ 2 ∂P₀ with hΓ
  have hΓc : ContinuousOn Γ (Set.Icc 0 1) := scalar_moment_continuous C hβ hμ M 2
  -- the continuation by constants
  let Γ' : ℝ → ℝ := fun s => Γ (Set.projIcc (0 : ℝ) 1 zero_le_one s)
  have hΓ' : Continuous Γ' :=
    (continuousOn_iff_continuous_restrict.mp hΓc).comp continuous_projIcc
  obtain ⟨q, hq, hqe⟩ := norm_of_array (P := P₁.prod P₂) hc.measG' hb
  have hq0 : Measurable fun r => q r 0 := (measurable_pi_apply 0).comp hq
  let D : Arr → ℝ := fun r => Γ' (q r 0) - q r 0
  have hD : Measurable D := (hΓ'.measurable.comp hq0).sub hq0
  have hDe : ∀ᵐ z ∂sampled (P₁.prod P₂) G', D (arrOf z.2) = Γ (‖z.2 0‖ ^ 2) - ‖z.2 0‖ ^ 2 := by
    filter_upwards [hqe, cavity_ball hc] with z h1 h2
    have h3 : ‖z.2 0‖ ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sq_nonneg _, by nlinarith [h2 0, norm_nonneg (z.2 0)]⟩
    simp only [D, Γ', h1 0]
    rw [Set.projIcc_of_mem zero_le_one h3]
  -- the sign of the difference as a test function
  let F : Arr → ℝ := fun r => if 0 ≤ D r then 1 else -1
  have hF : boundedBorel F := ⟨Measurable.ite (measurableSet_le measurable_const hD)
    measurable_const measurable_const, 1, fun r => by simp only [F]; split_ifs <;> simp⟩
  have h1 := one_moment C hβ hμ hI M 2 hF
  rw [square_moment hI hF] at h1
  obtain ⟨-, hi2⟩ := moment_bdd hc
  have hΓb : Integrable (fun z => Γ (‖z.2 0‖ ^ 2)) (sampled (P₁.prod P₂) G') := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hΓc
    have h2 : Integrable (fun z => Γ' (‖z.2 0‖ ^ 2)) (sampled (P₁.prod P₂) G') :=
      Integrable.of_bound (hΓ'.measurable.comp (((measurable_pi_apply 0).comp
        measurable_snd).norm.pow_const 2)).aestronglyMeasurable B
          (Eventually.of_forall fun z => hB _ (Set.projIcc (0 : ℝ) 1 zero_le_one _).2)
    refine h2.congr ?_
    filter_upwards [cavity_ball hc] with z hz
    have h3 : ‖z.2 0‖ ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sq_nonneg _, by nlinarith [hz 0, norm_nonneg (z.2 0)]⟩
    simp only [Γ']
    rw [Set.projIcc_of_mem zero_le_one h3]
  have hFi : ∀ {g : (Ω₁ × Ω₂) × (ℕ → Hil) → ℝ}, Integrable g (sampled (P₁.prod P₂) G') →
      Integrable (fun z => F (arrOf z.2) * g z) (sampled (P₁.prod P₂) G') := fun hg =>
    hg.bdd_mul (hF.1.comp harr).aestronglyMeasurable
      (Eventually.of_forall fun z => hF.2.choose_spec _)
  have h2 : ∫ z, |D (arrOf z.2)| ∂sampled (P₁.prod P₂) G' = 0 := by
    have h3 := integral_sub (hFi hΓb) (hFi hi2)
    rw [← h1, sub_self] at h3
    rw [← h3]
    refine integral_congr_ae ?_
    filter_upwards [hDe] with z hz
    rw [← mul_sub]
    change |D (arrOf z.2)| = F (arrOf z.2) * (Γ (‖z.2 0‖ ^ 2) - ‖z.2 0‖ ^ 2)
    rw [← hz]
    simp only [F]
    split_ifs with h4
    · rw [abs_of_nonneg h4, one_mul]
    · rw [abs_of_neg (not_le.mp h4)]; ring
  have h4 : Integrable (fun z => |D (arrOf z.2)|) (sampled (P₁.prod P₂) G') :=
    ((hΓb.sub hi2).congr (hDe.mono fun z h => h.symm)).abs
  have h5 := (integral_eq_zero_iff_of_nonneg (fun z => abs_nonneg _) h4).mp h2
  filter_upwards [h5, hDe] with z h6 h7
  have h8 : D (arrOf z.2) = 0 := abs_eq_zero.mp h6
  rw [h7] at h8
  exact sub_eq_zero.mp h8

end SpinGlass.Cav
