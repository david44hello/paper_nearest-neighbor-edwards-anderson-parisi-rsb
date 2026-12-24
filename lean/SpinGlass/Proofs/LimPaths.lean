-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.SphModel
public import SpinGlass.Proofs.SphGlue
public import SpinGlass.Proofs.SphBrown
public import SpinGlass.Proofs.SphDrift
public import SpinGlass.Proofs.SphFlow

/-! Scalar paths for groups of replicas. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Cav

variable {β : ℝ} {μ : ProbabilityMeasure Level}

/-! ### Paths put together from independent ones -/

section
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ} {J : Type} [Fintype J] [DecidableEq J]

/-- The increments up to time `r` of the path number `c.1`, between `r` and `s` those of the
path `c.2.1`, after `s` those of the path `c.2.2`. -/
private def glue (W : ℝ≥0 → Ω → ℝ) (r s : ℝ≥0) (c : J × J × J) (t : ℝ≥0) (ω : J → Ω) :
    ℝ :=
  W (min t r) (ω c.1) + (W (min t s) (ω c.2.1) - W (min t r) (ω c.2.1)) +
    (W t (ω c.2.2) - W (min t s) (ω c.2.2))

/-- The path number `z.1` at time `z.2`. -/
private def coordPath (W : ℝ≥0 → Ω → ℝ) (z : J × ℝ≥0) (ω : J → Ω) : ℝ := W z.2 (ω z.1)

omit [IsProbabilityMeasure P] in
private lemma path_aesm (hW : IsBrownianReal W P) (t : ℝ≥0) : AEStronglyMeasurable (W t) P :=
  (hW.toIsPreBrownianReal.aemeasurable t).aestronglyMeasurable

private lemma coord_gaussian (hW : IsBrownianReal W P) :
    IsGaussianProcess (coordPath W) (Measure.pi fun _ : J => P) where
  hasGaussianLaw I := by
    classical
    let K : Finset ℝ≥0 := I.image Prod.snd
    let Y : Ω → (K → ℝ) := fun ω t => W t ω
    have hY : HasGaussianLaw Y P := hW.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw K
    have hYa : ∀ a : J, HasGaussianLaw (fun ω : J → Ω => Y (ω a))
        (Measure.pi fun _ : J => P) := fun a => by
      have hm := measurePreserving_eval (fun _ : J => P) a
      have hY' : AEMeasurable Y ((Measure.pi fun _ : J => P).map (Function.eval a)) := by
        rw [hm.map_eq]; exact hY.aemeasurable
      refine ⟨hY.aemeasurable.comp_quasiMeasurePreserving hm.quasiMeasurePreserving, ?_⟩
      have h1 : (Measure.pi fun _ : J => P).map (fun ω : J → Ω => Y (ω a)) = P.map Y := by
        have := AEMeasurable.map_map_of_aemeasurable hY' hm.measurable.aemeasurable
        rw [hm.map_eq] at this
        exact this.symm
      rw [h1]
      exact hY.isGaussian_map
    have hind : iIndepFun (fun (a : J) (ω : J → Ω) => Y (ω a))
        (Measure.pi fun _ : J => P) := iIndepFun_pi fun _ => hY.aemeasurable
    have hall := iIndepFun.hasGaussianLaw hYa hind
    let L : (J → K → ℝ) →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun i =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K => ℝ)
        ⟨i.1.2, Finset.mem_image_of_mem _ i.2⟩).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => K → ℝ) i.1.1)
    exact hall.map_fun L

private lemma coord_mean (hW : IsBrownianReal W P) (z : J × ℝ≥0) :
    ∫ ω, coordPath W z ω ∂(Measure.pi fun _ : J => P) = 0 := by
  unfold coordPath
  rw [integral_comp_eval (μ := fun _ : J => P) (i := z.1) (f := W z.2) (path_aesm hW _)]
  exact hW.toIsPreBrownianReal.integral_eval _

private def delta (a b : J) : ℝ := if a = b then 1 else 0

private lemma coord_cov (hW : IsBrownianReal W P) (z z' : J × ℝ≥0) :
    ∫ ω, coordPath W z ω * coordPath W z' ω ∂(Measure.pi fun _ : J => P) =
      delta z.1 z'.1 * min (z.2 : ℝ) z'.2 := by
  obtain ⟨a, x⟩ := z
  obtain ⟨b, y⟩ := z'
  have hB := hW.toIsPreBrownianReal
  by_cases hab : a = b
  · subst hab
    simp only [coordPath, delta, if_true, one_mul]
    rw [integral_comp_eval (μ := fun _ : J => P) (i := a) (f := fun ω => W x ω * W y ω)
      ((path_aesm hW _).mul (path_aesm hW _))]
    have h := hB.covariance_eval x y
    rw [covariance_eq_sub (hB.isGaussianProcess.hasGaussianLaw_eval x).memLp_two
      (hB.isGaussianProcess.hasGaussianLaw_eval y).memLp_two, hB.integral_eval, hB.integral_eval,
      mul_zero, sub_zero] at h
    rw [← NNReal.coe_min, ← h]
    rfl
  · have hind : iIndepFun (fun (c : J) (ω : J → Ω) => (fun ω (i : Bool) => W (cond i x y) ω) (ω c))
        (Measure.pi fun _ : J => P) :=
      iIndepFun_pi fun _ => AEMeasurable.of_eval fun i => hB.aemeasurable _
    have h2 := (hind.indepFun hab).comp (measurable_pi_apply true) (measurable_pi_apply false)
    have hq : ∀ (c : J) (t : ℝ≥0), AEStronglyMeasurable (coordPath W (c, t))
        (Measure.pi fun _ : J => P) := fun c t =>
      ((coord_gaussian hW).aemeasurable (c, t)).aestronglyMeasurable
    have h3 := IndepFun.integral_fun_mul_eq_mul_integral (X := coordPath W (a, x))
      (Y := coordPath W (b, y)) h2 (hq _ _) (hq _ _)
    rw [h3, coord_mean hW, zero_mul]
    simp [delta, hab]

private lemma glue_eq (W : ℝ≥0 → Ω → ℝ) (r s : ℝ≥0) (c : J × J × J) (t : ℝ≥0)
    (ω : J → Ω) : glue W r s c t ω = coordPath W (c.1, min t r) ω +
      (coordPath W (c.2.1, min t s) ω - coordPath W (c.2.1, min t r) ω) +
      (coordPath W (c.2.2, t) ω - coordPath W (c.2.2, min t s) ω) := rfl

private lemma glue_gaussian (hW : IsBrownianReal W P) (r s : ℝ≥0) :
    IsGaussianProcess (fun (z : (J × J × J) × ℝ≥0) ω => glue W r s z.1 z.2 ω)
      (Measure.pi fun _ : J => P) := by
  classical
  refine (coord_gaussian hW).of_isGaussianProcess fun z => ?_
  obtain ⟨c, t⟩ := z
  let I : Finset (J × ℝ≥0) :=
    {(c.1, min t r), (c.2.1, min t s), (c.2.1, min t r), (c.2.2, t), (c.2.2, min t s)}
  let q : I → ((I → ℝ) →L[ℝ] ℝ) := fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i
  refine ⟨I, q ⟨(c.1, min t r), by simp [I]⟩ + (q ⟨(c.2.1, min t s), by simp [I]⟩ -
    q ⟨(c.2.1, min t r), by simp [I]⟩) + (q ⟨(c.2.2, t), by simp [I]⟩ -
    q ⟨(c.2.2, min t s), by simp [I]⟩), fun ω => ?_⟩
  rfl

private lemma coord_int (hW : IsBrownianReal W P) (z : J × ℝ≥0) :
    Integrable (coordPath W z) (Measure.pi fun _ : J => P) :=
  ((coord_gaussian hW).hasGaussianLaw_eval z).integrable

private lemma coord_int2 (hW : IsBrownianReal W P) (z z' : J × ℝ≥0) :
    Integrable (fun ω => coordPath W z ω * coordPath W z' ω) (Measure.pi fun _ : J => P) :=
  ((coord_gaussian hW).hasGaussianLaw_eval z).memLp_two.integrable_mul
    ((coord_gaussian hW).hasGaussianLaw_eval z').memLp_two

/-- A signed sum of values of the paths. -/
private lemma sum_cov (hW : IsBrownianReal W P) (e : Fin 5 → ℝ) (z z' : Fin 5 → J × ℝ≥0) :
    ∫ ω, (∑ i, e i * coordPath W (z i) ω) * (∑ j, e j * coordPath W (z' j) ω)
        ∂(Measure.pi fun _ : J => P) =
      ∑ i, ∑ j, e i * e j * (delta (z i).1 (z' j).1 *
        min ((z i).2 : ℝ) (z' j).2) := by
  have h1 : ∀ ω, (∑ i, e i * coordPath W (z i) ω) * (∑ j, e j * coordPath W (z' j) ω) =
      ∑ i, ∑ j, e i * e j * (coordPath W (z i) ω * coordPath W (z' j) ω) := fun ω => by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [h1]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (coord_int2 hW _ _).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (coord_int2 hW _ _).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, coord_cov hW]

private lemma mins {r s t t' : ℝ} (h : r ≤ s) :
    min (min t r) (min t' r) = min (min t t') r ∧
    min (min t s) (min t' s) = min (min t t') s ∧
    min (min t r) (min t' s) = min (min t t') r ∧
    min (min t s) (min t' r) = min (min t t') r ∧
    min (min t r) t' = min (min t t') r ∧ min t (min t' r) = min (min t t') r ∧
    min (min t s) t' = min (min t t') s ∧ min t (min t' s) = min (min t t') s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

private lemma glue_sum (W : ℝ≥0 → Ω → ℝ) (r s : ℝ≥0) (c : J × J × J) (t : ℝ≥0)
    (ω : J → Ω) : glue W r s c t ω = ∑ i : Fin 5, (![1, 1, -1, 1, -1] : Fin 5 → ℝ) i *
      coordPath W ((![(c.1, min t r), (c.2.1, min t s), (c.2.1, min t r), (c.2.2, t),
        (c.2.2, min t s)] : Fin 5 → J × ℝ≥0) i) ω := by
  rw [glue_eq, Fin.sum_univ_five]
  simp
  ring

private lemma glue_mean (hW : IsBrownianReal W P) (r s : ℝ≥0) (c : J × J × J) (t : ℝ≥0) :
    ∫ ω, glue W r s c t ω ∂(Measure.pi fun _ : J => P) = 0 := by
  simp only [glue_sum]
  rw [integral_finsetSum _ fun i _ => (coord_int hW _).const_mul _]
  simp only [integral_const_mul, coord_mean hW, mul_zero, Finset.sum_const_zero]

private lemma glue_cov (hW : IsBrownianReal W P) {r s : ℝ≥0} (hrs : r ≤ s)
    (c c' : J × J × J) (t t' : ℝ≥0) :
    ∫ ω, glue W r s c t ω * glue W r s c' t' ω ∂(Measure.pi fun _ : J => P) =
      (if c.1 = c'.1 then ((min (min t t') r : ℝ≥0) : ℝ) else 0) +
      (if c.2.1 = c'.2.1 then ((min (min t t') s : ℝ≥0) : ℝ) - (min (min t t') r : ℝ≥0) else 0) +
      (if c.2.2 = c'.2.2 then ((min t t' : ℝ≥0) : ℝ) - (min (min t t') s : ℝ≥0) else 0) := by
  obtain ⟨a, b, d⟩ := c
  obtain ⟨a', b', d'⟩ := c'
  simp only [glue_sum]
  rw [sum_cov hW]
  have hif : ∀ (p q : J) (x : ℝ), (if p = q then x else 0) = delta p q * x :=
    fun p q x => by unfold delta; split_ifs <;> simp
  have h : (r : ℝ) ≤ s := hrs
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := mins (t := (t : ℝ)) (t' := (t' : ℝ)) h
  rw [hif a a', hif b b', hif d d']
  simp only [Fin.sum_univ_five, Matrix.cons_val, NNReal.coe_min, h1, h2, h3, h4, h5, h6, h7, h8]
  ring

private lemma glue_brown (hW : IsBrownianReal W P) (hm : ∀ t, Measurable (W t))
    (hc : ∀ ω, Continuous fun t => W t ω) {r s : ℝ≥0} (hrs : r ≤ s) (c : J × J × J) :
    IsBrownianReal (glue W r s c) (Measure.pi fun _ : J => P) ∧
      (∀ t, Measurable (glue W r s c t)) ∧ ∀ ω, Continuous fun t => glue W r s c t ω := by
  have hmeas : ∀ t, Measurable (glue W r s c t) := fun t => by
    have h : ∀ (u : ℝ≥0) (j : J), Measurable fun ω : J → Ω => W u (ω j) := fun u j =>
      (hm u).comp (measurable_pi_apply j)
    unfold glue
    exact ((h _ _).add ((h _ _).sub (h _ _))).add ((h _ _).sub (h _ _))
  have hcont : ∀ ω, Continuous fun t => glue W r s c t ω := fun ω => by
    have h : ∀ (u : ℝ≥0) (j : J), Continuous fun t => W (min t u) (ω j) := fun u j =>
      (hc (ω j)).comp (continuous_id.min continuous_const)
    unfold glue
    exact ((h _ _).add ((h _ _).sub (h _ _))).add ((hc _).sub (h _ _))
  have hG : IsGaussianProcess (glue W r s c) (Measure.pi fun _ : J => P) :=
    (glue_gaussian hW r s).comp_right fun t : ℝ≥0 => (c, t)
  refine ⟨⟨hG.isPreBrownianReal_of_covariance (fun t => glue_mean hW r s c t) fun t t' htt => ?_,
    Eventually.of_forall hcont⟩, hmeas, hcont⟩
  rw [covariance_eq_sub (hG.hasGaussianLaw_eval t).memLp_two (hG.hasGaussianLaw_eval t').memLp_two,
    glue_mean hW, zero_mul, sub_zero]
  have h := glue_cov hW hrs c c t t'
  simp only [if_true] at h
  refine h.trans ?_
  rw [min_eq_left htt]
  ring

end

theorem exists_paths (C : Cited) (hβ : 0 < β) (μ : ProbabilityMeasure Level) {I : Type} [Fintype I]
    [DecidableEq I] (γ : I → Bool) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (W : I → ℝ≥0 → Ω → ℝ) (X : I → ℝ → Ω → ℝ), ScalarPaths P β μ (groupMatrix γ r s) W X := by
  obtain ⟨Ω₀, mΩ, P₀, B, hP, hB, hBm, hBc⟩ := Sph.exists_brownian
  let r' : ℝ≥0 := ⟨r, hr⟩
  let s' : ℝ≥0 := ⟨s, hr.trans hrs⟩
  have hrs' : r' ≤ s' := hrs
  let J := Unit ⊕ Bool ⊕ I
  let c : I → J × J × J := fun a => (.inl (), .inr (.inl (γ a)), .inr (.inr a))
  have hbr := fun a => glue_brown hB hBm hBc hrs' (c a)
  choose X hX using fun a => Sph.exists_flow C hβ μ (hbr a).1 (hbr a).2.1 (hbr a).2.2
  refine ⟨J → Ω₀, inferInstance, Measure.pi fun _ => P₀, inferInstance,
    fun a => glue B r' s' (c a), X, ⟨?_, fun a t => glue_mean hB r' s' (c a) t, fun a t t' => ?_,
      fun a b hab t t' => ?_, Eventually.of_forall fun ω a => (hbr a).2.2 ω⟩,
    fun a => (hX a).solves⟩
  · exact (glue_gaussian hB r' s').comp_right fun z : I × ℝ≥0 => (c z.1, z.2)
  · rw [glue_cov hB hrs']
    simp only [if_true, NNReal.coe_min]
    ring
  · rw [glue_cov hB hrs']
    have h1 : (c a).2.2 ≠ (c b).2.2 := fun h => hab (Sum.inr.inj (Sum.inr.inj h))
    have h2 : ((c a).2.1 = (c b).2.1) ↔ γ a = γ b :=
      ⟨fun h => Sum.inl.inj (Sum.inr.inj h),
        fun h => congrArg (fun x : Bool => (Sum.inr (Sum.inl x) : Unit ⊕ Bool ⊕ I)) h⟩
    have h3 : (c a).1 = (c b).1 := rfl
    rw [if_pos h3, if_neg h1, groupMatrix, if_neg hab]
    by_cases hg : γ a = γ b
    · rw [if_pos (h2.mpr hg), if_pos hg]
      simp only [NNReal.coe_min]
      change min (min (t : ℝ) t') r + (min (min (t : ℝ) t') s - min (min (t : ℝ) t') r) + 0 = _
      ring
    · rw [if_neg fun h => hg (h2.mp h), if_neg hg]
      simp only [NNReal.coe_min, add_zero]
      rfl

/-- Two solutions agree as long as their drivers agree. -/
theorem paths_agree (C : Cited) (hβ : 0 < β) {Ω I : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {D : I → I → ℝ} {W : I → ℝ≥0 → Ω → ℝ} {X : I → ℝ → Ω → ℝ}
    (h : ScalarPaths P β μ D W X) {a b : I} (hab : a ≠ b) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hD : t ≤ D a b) : X a t =ᵐ[P] X b t := by
  have hm : ∀ c u, MemLp (W c u) 2 P := fun c u =>
    (h.driver.gauss.hasGaussianLaw_eval (c, u)).memLp_two
  have hpt : ∀ u : ℝ≥0, (u : ℝ) ≤ D a b → W a u =ᵐ[P] W b u := fun u hu => by
    have h2 : ∫ ω, (W a u ω - W b u ω) ^ 2 ∂P = 0 := by
      have e : ∀ ω, (W a u ω - W b u ω) ^ 2 =
          W a u ω * W a u ω + W b u ω * W b u ω - 2 * (W a u ω * W b u ω) := fun ω => by ring
      have i1 : Integrable (fun ω => W a u ω * W a u ω) P := (hm a u).integrable_mul (hm a u)
      have i2 : Integrable (fun ω => W b u ω * W b u ω) P := (hm b u).integrable_mul (hm b u)
      have i3 : Integrable (fun ω => W a u ω * W b u ω) P := (hm a u).integrable_mul (hm b u)
      have i4 : Integrable (fun ω => W a u ω * W a u ω + W b u ω * W b u ω) P := i1.add i2
      simp only [e]
      rw [integral_sub i4 (i3.const_mul 2), integral_add i1 i2, integral_const_mul,
        h.driver.own, h.driver.own, h.driver.cross a b hab, min_self, min_eq_left hu]
      ring
    have h3 := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (W a u ω - W b u ω))
      ((hm a u).sub (hm b u)).integrable_sq).mp h2
    filter_upwards [h3] with ω hω
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hω)
  have h1' := h1
  let τ : ℝ≥0 := ⟨t, h0⟩
  obtain ⟨S, hS, hd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have hall : ∀ᵐ ω ∂P, ∀ u ∈ S, W a (min u τ) ω = W b (min u τ) ω :=
    (ae_ball_iff hS).mpr fun u _ => hpt _ (le_trans (by exact_mod_cast min_le_right u τ) hD)
  have sa := (Sph.solves_iff.mp (h.solves a)).2
  have sb := (Sph.solves_iff.mp (h.solves b)).2
  filter_upwards [hall, h.driver.cont, sa, sb] with ω h1 h2 h3 h4
  have hmin : Continuous fun u : ℝ≥0 => min u τ := continuous_id.min continuous_const
  have h5 : (fun u => W a (min u τ) ω) = fun u => W b (min u τ) ω :=
    Continuous.ext_on hd ((h2 a).comp hmin) ((h2 b).comp hmin) fun u hu => h1 u hu
  have h6 := Sph.flow_dist (Sph.drift_ok C hβ μ) h3 h4 (t := t) (ε := 0) ⟨h0, h1'⟩
    (fun s hs => by
      have h7 := congrFun h5 s.toNNReal
      have h8 : min s.toNNReal τ = s.toNNReal := min_eq_left (by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs.1]
        exact hs.2)
      simp only [h8] at h7
      rw [h7, sub_self, abs_zero]) t ⟨h0, le_rfl⟩
  rw [zero_mul] at h6
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h6)

end SpinGlass.Cav
