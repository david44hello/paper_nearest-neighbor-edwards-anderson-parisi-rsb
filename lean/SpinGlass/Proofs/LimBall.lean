-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimDefs
public import SpinGlass.Proofs.SphSample
public import SpinGlass.Proofs.LimNorm
public import SpinGlass.Proofs.LimWeight
public import SpinGlass.Proofs.LimSamp

/-! Weights for samples in a small ball about another sample. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Cav

/-! ### Frequencies -/

/-- The frequency of the samples in a set, one label left out. -/
private theorem frequency {ν : Measure Hil} [IsProbabilityMeasure ν] (i : ℕ) {B : Set Hil}
    (hB : MeasurableSet B) : ∀ᵐ v ∂Measure.infinitePi (fun _ : ℕ => ν),
      Tendsto (fun n : ℕ => (∑ l ∈ Finset.range n, if l ≠ i then B.indicator (fun _ => (1 : ℝ)) (v l)
        else 0) / n) atTop (𝓝 (ν.real B)) := by
  let g : Hil → ℝ := B.indicator fun _ => 1
  have hg : Measurable g := measurable_const.indicator hB
  have hg1 : ∀ y, |g y| ≤ 1 := fun y => by
    simp only [g, Set.indicator]; split_ifs <;> simp
  have hgi : Integrable g ν := Integrable.of_bound hg.aestronglyMeasurable 1 (Eventually.of_forall hg1)
  let X : ℕ → (ℕ → Hil) → ℝ := fun l v => g (v l)
  have hpres : ∀ l, MeasurePreserving (fun v : ℕ → Hil => v l)
      (Measure.infinitePi fun _ : ℕ => ν) ν := fun l => measurePreserving_eval_infinitePi _ l
  have hind : iIndepFun X (Measure.infinitePi fun _ : ℕ => ν) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ : ℕ => g) fun _ => hg
  have hident : ∀ l, IdentDistrib (X l) (X 0) (Measure.infinitePi fun _ : ℕ => ν)
      (Measure.infinitePi fun _ : ℕ => ν) := fun l => by
    refine ⟨(hg.comp (measurable_pi_apply l)).aemeasurable,
      (hg.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
    have h1 : ∀ l, (Measure.infinitePi fun _ : ℕ => ν).map (X l) = ν.map g := fun l => by
      have h2 : X l = g ∘ fun v : ℕ → Hil => v l := rfl
      rw [h2, ← Measure.map_map hg (measurable_pi_apply l), (hpres l).map_eq]
    rw [h1, h1]
  have hlaw := strong_law_ae_real X ((hpres 0).integrable_comp_of_integrable hgi)
    (fun a b hab => hind.indepFun hab) hident
  have hmean : ∫ v, X 0 v ∂Measure.infinitePi (fun _ : ℕ => ν) = ν.real B := by
    have h1 := integral_map (μ := Measure.infinitePi fun _ : ℕ => ν)
      (hpres 0).measurable.aemeasurable (f := g) (by rw [(hpres 0).map_eq]; exact hg.aestronglyMeasurable)
    rw [(hpres 0).map_eq] at h1
    rw [← h1]
    simp [g, integral_indicator_const _ hB]
  filter_upwards [hlaw] with v hv
  rw [hmean] at hv
  -- the label left out does not matter
  have h1 : Tendsto (fun n : ℕ => (∑ l ∈ Finset.range n, if l = i then g (v l) else 0) / (n : ℝ))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    rw [Finset.sum_ite_eq']
    split_ifs
    · exact hg1 _
    · simp
  have h2 := hv.sub h1
  rw [sub_zero] at h2
  refine h2.congr fun n => ?_
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : l = i <;> simp [hl, X, g]

section sampling
variable {X : Type} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
  {p : X → ProbabilityMeasure Hil}

private theorem measurable_mass (hp : Measurable p) (δ : ℝ) :
    Measurable fun y : X × Hil => (p y.1 : Measure Hil).real (Metric.ball y.2 δ) := by
  let κ : Kernel (X × Hil) Hil := ⟨fun y => (p y.1 : Measure Hil),
    (measurable_subtype_coe.comp hp).comp measurable_fst⟩
  have hκ : IsMarkovKernel κ := ⟨fun y => by
    change IsProbabilityMeasure (p y.1 : Measure Hil); infer_instance⟩
  have ht : MeasurableSet {y : (X × Hil) × Hil | dist y.2 y.1.2 < δ} :=
    measurableSet_lt (measurable_snd.dist (measurable_snd.comp measurable_fst)) measurable_const
  exact (Kernel.measurable_kernel_prodMk_left (κ := κ) ht).ennreal_toReal

theorem measurable_near (hp : Measurable p) (δ : ℝ) (i j : ℕ) :
    Measurable fun z : X × (ℕ → Hil) => near p δ z i j := by
  have hi : Measurable fun z : X × (ℕ → Hil) => z.2 i := (measurable_pi_apply i).comp measurable_snd
  have hj : Measurable fun z : X × (ℕ → Hil) => z.2 j := (measurable_pi_apply j).comp measurable_snd
  unfold near
  exact Measurable.ite (measurableSet_lt (hj.dist hi) measurable_const)
    ((measurable_mass hp δ).comp (measurable_fst.prodMk hi)).inv measurable_const

theorem near_nonneg (δ : ℝ) (z : X × (ℕ → Hil)) (i j : ℕ) : 0 ≤ near p δ z i j := by
  unfold near
  split_ifs
  · exact inv_nonneg.mpr measureReal_nonneg
  · exact le_rfl

/-- Norms and weights are functions of the array. -/
theorem norm_of_array (hp : Measurable p)
    (hb : ∀ᵐ x ∂P, ∀ᵐ v ∂(p x : Measure Hil), ‖v‖ ≤ 1) : ∃ q : Arr → ℕ → ℝ, Measurable q ∧
      ∀ᵐ z ∂sampled P p, ∀ i, q (arrOf z.2) i = ‖z.2 i‖ ^ 2 := by
  obtain ⟨q, hq, h⟩ := exists_norm
  refine ⟨q, hq, ae_sampled (A := {z | ∀ i, q (arrOf z.2) i = ‖z.2 i‖ ^ 2}) hp ?_ ?_⟩
  · rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => measurableSet_eq_fun ?_ ?_
    · exact (measurable_pi_apply i).comp (hq.comp (measurable_arrOf.comp measurable_snd))
    · exact ((measurable_pi_apply i).comp measurable_snd).norm.pow_const 2
  · filter_upwards [hb] with x hx
    exact h (p x) hx

private theorem ball_ae (hp : Measurable p)
    (hb : ∀ᵐ x ∂P, ∀ᵐ v ∂(p x : Measure Hil), ‖v‖ ≤ 1) : ∀ᵐ z ∂sampled P p, ∀ i, ‖z.2 i‖ ≤ 1 := by
  refine ae_sampled (A := {z | ∀ i, ‖z.2 i‖ ≤ 1}) hp ?_ ?_
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le
      ((measurable_pi_apply i).comp measurable_snd).norm measurable_const
  · filter_upwards [hb] with x hx
    refine ae_all_iff.mpr fun i => ?_
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => (p x : Measure Hil))
      i).quasiMeasurePreserving.ae hx

theorem near_of_array (hp : Measurable p)
    (hb : ∀ᵐ x ∂P, ∀ᵐ v ∂(p x : Measure Hil), ‖v‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ) {i j : ℕ}
    (hij : i ≠ j) : ∃ w : Arr → ℝ, Measurable w ∧ (∀ r, 0 ≤ w r) ∧
      ∀ᵐ z ∂sampled P p, w (arrOf z.2) = near p δ z i j := by
  classical
  obtain ⟨q, hq, hqe⟩ := norm_of_array (P := P) hp hb
  -- the squared distance as a function of the array
  let d : Arr → ℕ → ℝ := fun r l => q r i + q r l - 2 * entry r i l
  have hent : ∀ a b : ℕ, Measurable fun r : Arr => entry r a b := fun a b => by
    unfold entry
    split_ifs
    · exact measurable_subtype_coe.comp (measurable_pi_apply _)
    · exact measurable_subtype_coe.comp (measurable_pi_apply _)
    · exact measurable_const
  have hdm : ∀ l, Measurable fun r => d r l := fun l =>
    (((measurable_pi_apply i).comp hq).add ((measurable_pi_apply l).comp hq)).sub
      ((hent i l).const_mul 2)
  let c : ℕ → Arr → ℝ := fun n r =>
    (∑ l ∈ Finset.range n, if l ≠ i then (if d r l < δ ^ 2 then (1 : ℝ) else 0) else 0) / n
  have hcm : ∀ n, Measurable (c n) := fun n => by
    refine (Finset.measurable_sum _ fun l _ => ?_).div_const _
    split_ifs
    · exact Measurable.ite (measurableSet_lt (hdm l) measurable_const) measurable_const measurable_const
    · exact measurable_const
  let f : Arr → ℝ := fun r => |limsup (fun n => c n r) atTop|
  have hfm : Measurable f := measurable_abs.comp (Measurable.limsup hcm)
  refine ⟨fun r => if d r j < δ ^ 2 then (f r)⁻¹ else 0,
    Measurable.ite (measurableSet_lt (hdm j) measurable_const) hfm.inv measurable_const,
    fun r => ?_, ?_⟩
  · change (0 : ℝ) ≤ if d r j < δ ^ 2 then (f r)⁻¹ else 0
    split_ifs
    · exact inv_nonneg.mpr (abs_nonneg _)
    · exact le_rfl
  -- the frequencies tend to the mass of the ball
  have hfreq : ∀ᵐ z ∂sampled P p, Tendsto (fun n : ℕ => (∑ l ∈ Finset.range n, if l ≠ i then
      (if dist (z.2 l) (z.2 i) < δ then (1 : ℝ) else 0) else 0) / n) atTop
        (𝓝 ((p z.1 : Measure Hil).real (Metric.ball (z.2 i) δ))) := by
    let s : ℕ → X × (ℕ → Hil) → ℝ := fun n z => (∑ l ∈ Finset.range n, if l ≠ i then
      (if dist (z.2 l) (z.2 i) < δ then (1 : ℝ) else 0) else 0) / n
    have hz : ∀ l, Measurable fun z : X × (ℕ → Hil) => z.2 l := fun l =>
      (measurable_pi_apply l).comp measurable_snd
    have hsm : ∀ n, Measurable (s n) := fun n => by
      refine (Finset.measurable_sum _ fun l _ => ?_).div_const _
      split_ifs
      · exact Measurable.ite (measurableSet_lt ((hz l).dist (hz i)) measurable_const)
          measurable_const measurable_const
      · exact measurable_const
    have hmm : Measurable fun z : X × (ℕ → Hil) => (p z.1 : Measure Hil).real (Metric.ball (z.2 i) δ) :=
      (measurable_mass hp δ).comp (measurable_fst.prodMk (hz i))
    refine ae_sampled (A := {z | Tendsto (fun n => s n z) atTop
      (𝓝 ((p z.1 : Measure Hil).real (Metric.ball (z.2 i) δ)))}) hp
        (measurableSet_tendsto_fun hsm hmm) (Eventually.of_forall fun x => ?_)
    refine ae_update (p x : Measure Hil) i (A := {v | (x, v) ∈ {z | Tendsto (fun n => s n z) atTop
      (𝓝 ((p z.1 : Measure Hil).real (Metric.ball (z.2 i) δ)))}})
        (measurable_prodMk_left (measurableSet_tendsto_fun hsm hmm)) (Eventually.of_forall fun y => ?_)
    filter_upwards [frequency (ν := (p x : Measure Hil)) i (B := Metric.ball y δ)
      Metric.isOpen_ball.measurableSet] with v hv
    change Tendsto (fun n => s n (x, Function.update v i y)) atTop
      (𝓝 ((p x : Measure Hil).real (Metric.ball (Function.update v i y i) δ)))
    rw [Function.update_self]
    refine hv.congr fun n => ?_
    simp only [s]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : l = i
    · simp [hl]
    · have e1 : Function.update v i y l = v l := Function.update_of_ne hl _ _
      have e2 : Function.update v i y i = y := Function.update_self _ _ _
      simp only [ne_eq, hl, not_false_eq_true, ite_true, Set.indicator, Metric.mem_ball, e1, e2]
  filter_upwards [hfreq, hqe, ball_ae (P := P) hp hb] with z h1 h2 h3
  have hdist : ∀ l, l ≠ i → (d (arrOf z.2) l < δ ^ 2 ↔ dist (z.2 l) (z.2 i) < δ) := fun l hl => by
    have h4 : entry (arrOf z.2) i l = inner ℝ (z.2 i) (z.2 l) := by
      unfold entry
      rcases lt_or_gt_of_ne hl with h | h
      · rw [dite_eq_right h.not_gt, dite_eq_left h, arrOf_apply h3, real_inner_comm]
      · rw [dite_eq_left h, arrOf_apply h3]
    have h5 : d (arrOf z.2) l = dist (z.2 l) (z.2 i) ^ 2 := by
      simp only [d]
      rw [h2, h2, h4, dist_eq_norm, norm_sub_sq_real, real_inner_comm]
      ring
    rw [h5]
    exact ⟨fun h => lt_of_pow_lt_pow_left₀ 2 hδ.le h, fun h => pow_lt_pow_left₀ h dist_nonneg two_ne_zero⟩
  have hf : f (arrOf z.2) = (p z.1 : Measure Hil).real (Metric.ball (z.2 i) δ) := by
    have h4 : (fun n => c n (arrOf z.2)) = fun n : ℕ => (∑ l ∈ Finset.range n, if l ≠ i then
        (if dist (z.2 l) (z.2 i) < δ then (1 : ℝ) else 0) else 0) / n := by
      funext n
      simp only [c]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : l = i
      · simp [hl]
      · simp only [ne_eq, hl, not_false_eq_true, ite_true, hdist l hl]
    simp only [f]
    rw [h4, h1.limsup_eq, abs_of_nonneg measureReal_nonneg]
  simp only [hdist j hij.symm, hf, near]

/-- One weight integrates to one over a new label. -/
private theorem near_step (hp : Measurable p) {δ : ℝ} (hδ : 0 < δ) {i k : ℕ} (hik : i ≠ k)
    {F : X × (ℕ → Hil) → ℝ≥0∞} (hF : Measurable F)
    (hd : ∀ x v y, F (x, Function.update v k y) = F (x, v)) :
    ∫⁻ z, F z * ENNReal.ofReal (near p δ z i k) ∂sampled P p = ∫⁻ z, F z ∂sampled P p := by
  have hN := (measurable_near hp δ i k).ennreal_ofReal
  have hs := lintegral_sampled_eq (P := P) hp (hF.mul hN)
  simp only [Pi.mul_apply] at hs
  rw [hs, lintegral_sampled_eq hp hF]
  refine lintegral_congr fun x => ?_
  have hx : Measurable fun v : ℕ → Hil => F (x, v) * ENNReal.ofReal (near p δ (x, v) i k) :=
    (hF.mul hN).comp measurable_prodMk_left
  rw [lintegral_update (p x : Measure Hil) k hx]
  refine lintegral_congr_ae ?_
  have h1 := (measurePreserving_eval_infinitePi (fun _ : ℕ => (p x : Measure Hil))
    i).quasiMeasurePreserving.ae (ball_pos (p x : Measure Hil) hδ)
  filter_upwards [h1] with v hv
  set B := Metric.ball (v i) δ with hB
  have hBm : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hr : 0 < (p x : Measure Hil).real B := ENNReal.toReal_pos hv.ne' (measure_ne_top _ _)
  have h2 : ∀ y, ENNReal.ofReal (near p δ (x, Function.update v k y) i k) =
      B.indicator (fun _ => ENNReal.ofReal ((p x : Measure Hil).real B)⁻¹) y := fun y => by
    unfold near
    simp only [Function.update_self, Function.update_of_ne hik]
    by_cases hy : dist y (v i) < δ
    · rw [ite_eq_left hy, Set.indicator_of_mem (show y ∈ B from hy)]
    · rw [ite_eq_right hy, Set.indicator_of_notMem (show y ∉ B from hy), ENNReal.ofReal_zero]
  simp only [hd, h2]
  rw [lintegral_const_mul _ (measurable_const.indicator hBm), lintegral_indicator_const hBm,
    ENNReal.ofReal_inv_of_pos hr, ofReal_measureReal, ENNReal.inv_mul_cancel hv.ne' (measure_ne_top _ _),
    mul_one]

/-- The weights integrate to one, in extended numbers. -/
private theorem near_prod (hp : Measurable p) {J : Type} (ι : J ↪ ℕ) (c : J → ℕ)
    (hc : ∀ a b, c a ≠ ι b) {δ : ℝ} (hδ : 0 < δ) {F : X × (ℕ → Hil) → ℝ≥0∞} (hF : Measurable F)
    (hd : ∀ x v w, (∀ k, (∀ a, k ≠ ι a) → v k = w k) → F (x, v) = F (x, w)) (K : Finset J) :
    ∫⁻ z, F z * ∏ a ∈ K, ENNReal.ofReal (near p δ z (c a) (ι a)) ∂sampled P p =
      ∫⁻ z, F z ∂sampled P p := by
  classical
  induction K using Finset.induction with
  | empty => simp
  | insert a K ha ih =>
    have hm : Measurable fun z => F z * ∏ b ∈ K, ENNReal.ofReal (near p δ z (c b) (ι b)) :=
      hF.mul (Finset.measurable_prod _ fun b _ => (measurable_near hp δ _ _).ennreal_ofReal)
    rw [← ih, ← near_step (P := P) hp hδ (hc a a) hm fun x v y => ?_]
    · refine lintegral_congr fun z => ?_
      rw [Finset.prod_insert ha]
      ring
    · have h1 : F (x, Function.update v (ι a) y) = F (x, v) := hd x _ _ fun k hk =>
        Function.update_of_ne (hk a) _ _
      rw [h1]
      congr 1
      refine Finset.prod_congr rfl fun b hb => ?_
      have hba : ι b ≠ ι a := fun h => ha (ι.injective h ▸ hb)
      unfold near
      simp only [Function.update_of_ne hba, Function.update_of_ne (hc b a)]

/-- The weights integrate to one over new labels. -/
theorem near_integral (hp : Measurable p) {J : Type} [Fintype J] (ι : J ↪ ℕ) (c : J → ℕ)
    (hc : ∀ a b, c a ≠ ι b) {δ : ℝ} (hδ : 0 < δ) {f : X × (ℕ → Hil) → ℝ} (hf : Measurable f)
    (hd : ∀ x v w, (∀ k, (∀ a, k ≠ ι a) → v k = w k) → f (x, v) = f (x, w))
    (hi : Integrable f (sampled P p)) :
    Integrable (fun z => f z * ∏ a, near p δ z (c a) (ι a)) (sampled P p) ∧
      ∫ z, f z * ∏ a, near p δ z (c a) (ι a) ∂sampled P p = ∫ z, f z ∂sampled P p := by
  have hw0 : ∀ z : X × (ℕ → Hil), 0 ≤ ∏ a, near p δ z (c a) (ι a) := fun z =>
    Finset.prod_nonneg fun a _ => near_nonneg _ _ _ _
  have hwm : Measurable fun z : X × (ℕ → Hil) => ∏ a, near p δ z (c a) (ι a) :=
    Finset.measurable_prod _ fun a _ => measurable_near hp δ _ _
  -- one function of \`f\` at a time
  have key : ∀ g : ℝ → ℝ, Measurable g → ∫⁻ z, ENNReal.ofReal (g (f z)) *
      ENNReal.ofReal (∏ a, near p δ z (c a) (ι a)) ∂sampled P p =
        ∫⁻ z, ENNReal.ofReal (g (f z)) ∂sampled P p := fun g hg => by
    have h := near_prod (P := P) hp ι c hc hδ (F := fun z => ENNReal.ofReal (g (f z)))
      (hg.comp hf).ennreal_ofReal (fun x v w h => by simp only [hd x v w h]) Finset.univ
    rw [← h]
    refine lintegral_congr fun z => ?_
    rw [ENNReal.ofReal_prod_of_nonneg fun a _ => near_nonneg _ _ _ _]
  have h1 : Integrable (fun z => f z * ∏ a, near p δ z (c a) (ι a)) (sampled P p) := by
    refine ⟨(hf.mul hwm).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have h2 : ∀ z, ENNReal.ofReal ‖f z * ∏ a, near p δ z (c a) (ι a)‖ =
        ENNReal.ofReal |f z| * ENNReal.ofReal (∏ a, near p δ z (c a) (ι a)) := fun z => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 z), ENNReal.ofReal_mul (abs_nonneg _)]
    simp only [h2]
    rw [key _ measurable_abs]
    exact (hasFiniteIntegral_iff_norm _).mp hi.2
  refine ⟨h1, ?_⟩
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part h1,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi]
  have h3 : ∀ z, ENNReal.ofReal (f z * ∏ a, near p δ z (c a) (ι a)) =
      ENNReal.ofReal (id (f z)) * ENNReal.ofReal (∏ a, near p δ z (c a) (ι a)) := fun z =>
    ENNReal.ofReal_mul' (hw0 z)
  have h4 : ∀ z, ENNReal.ofReal (-(f z * ∏ a, near p δ z (c a) (ι a))) =
      ENNReal.ofReal (Neg.neg (f z)) * ENNReal.ofReal (∏ a, near p δ z (c a) (ι a)) := fun z => by
    rw [← neg_mul]; exact ENNReal.ofReal_mul' (hw0 z)
  simp only [h3, h4]
  rw [key _ measurable_id, key _ measurable_neg]
  rfl
end sampling

end SpinGlass.Cav
