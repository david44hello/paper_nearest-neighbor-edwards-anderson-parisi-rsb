-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.SphDefs

/-! Brownian paths that are put together from three independent ones. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Sph

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ}

/-- The increments up to time `r` of the path number `c.1`, between `r` and `s` those of the
path `c.2.1`, after `s` those of the path `c.2.2`. -/
def glue (W : ℝ≥0 → Ω → ℝ) (r s : ℝ≥0) (c : Fin 3 × Fin 3 × Fin 3) (t : ℝ≥0) (ω : Fin 3 → Ω) :
    ℝ :=
  W (min t r) (ω c.1) + (W (min t s) (ω c.2.1) - W (min t r) (ω c.2.1)) +
    (W t (ω c.2.2) - W (min t s) (ω c.2.2))

/-- The path number `z.1` at time `z.2`. -/
private def coordPath (W : ℝ≥0 → Ω → ℝ) (z : Fin 3 × ℝ≥0) (ω : Fin 3 → Ω) : ℝ := W z.2 (ω z.1)

omit [IsProbabilityMeasure P] in
private lemma path_aesm (hW : IsBrownianReal W P) (t : ℝ≥0) : AEStronglyMeasurable (W t) P :=
  (hW.toIsPreBrownianReal.aemeasurable t).aestronglyMeasurable

private lemma coord_gaussian (hW : IsBrownianReal W P) :
    IsGaussianProcess (coordPath W) (Measure.pi fun _ : Fin 3 => P) where
  hasGaussianLaw I := by
    classical
    let J : Finset ℝ≥0 := I.image Prod.snd
    let Y : Ω → (J → ℝ) := fun ω t => W t ω
    have hY : HasGaussianLaw Y P := hW.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw J
    have hYa : ∀ a : Fin 3, HasGaussianLaw (fun ω : Fin 3 → Ω => Y (ω a))
        (Measure.pi fun _ : Fin 3 => P) := fun a => by
      have hm := measurePreserving_eval (fun _ : Fin 3 => P) a
      have hY' : AEMeasurable Y ((Measure.pi fun _ : Fin 3 => P).map (Function.eval a)) := by
        rw [hm.map_eq]; exact hY.aemeasurable
      refine ⟨hY.aemeasurable.comp_quasiMeasurePreserving hm.quasiMeasurePreserving, ?_⟩
      have h1 : (Measure.pi fun _ : Fin 3 => P).map (fun ω : Fin 3 → Ω => Y (ω a)) = P.map Y := by
        have := AEMeasurable.map_map_of_aemeasurable hY' hm.measurable.aemeasurable
        rw [hm.map_eq] at this
        exact this.symm
      rw [h1]
      exact hY.isGaussian_map
    have hind : iIndepFun (fun (a : Fin 3) (ω : Fin 3 → Ω) => Y (ω a))
        (Measure.pi fun _ : Fin 3 => P) := iIndepFun_pi fun _ => hY.aemeasurable
    have hall := iIndepFun.hasGaussianLaw hYa hind
    let L : (Fin 3 → J → ℝ) →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun i =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ)
        ⟨i.1.2, Finset.mem_image_of_mem _ i.2⟩).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => J → ℝ) i.1.1)
    exact hall.map_fun L

private lemma coord_mean (hW : IsBrownianReal W P) (z : Fin 3 × ℝ≥0) :
    ∫ ω, coordPath W z ω ∂(Measure.pi fun _ : Fin 3 => P) = 0 := by
  unfold coordPath
  rw [integral_comp_eval (μ := fun _ : Fin 3 => P) (i := z.1) (f := W z.2) (path_aesm hW _)]
  exact hW.toIsPreBrownianReal.integral_eval _

private def delta (a b : Fin 3) : ℝ := if a = b then 1 else 0

private lemma coord_cov (hW : IsBrownianReal W P) (z z' : Fin 3 × ℝ≥0) :
    ∫ ω, coordPath W z ω * coordPath W z' ω ∂(Measure.pi fun _ : Fin 3 => P) =
      delta z.1 z'.1 * min (z.2 : ℝ) z'.2 := by
  obtain ⟨a, x⟩ := z
  obtain ⟨b, y⟩ := z'
  have hB := hW.toIsPreBrownianReal
  by_cases hab : a = b
  · subst hab
    simp only [coordPath, delta, if_true, one_mul]
    rw [integral_comp_eval (μ := fun _ : Fin 3 => P) (i := a) (f := fun ω => W x ω * W y ω)
      ((path_aesm hW _).mul (path_aesm hW _))]
    have h := hB.covariance_eval x y
    rw [covariance_eq_sub (hB.isGaussianProcess.hasGaussianLaw_eval x).memLp_two
      (hB.isGaussianProcess.hasGaussianLaw_eval y).memLp_two, hB.integral_eval, hB.integral_eval,
      mul_zero, sub_zero] at h
    rw [← NNReal.coe_min, ← h]
    rfl
  · have hind : iIndepFun (fun (c : Fin 3) (ω : Fin 3 → Ω) => (fun ω (i : Bool) => W (cond i x y) ω) (ω c))
        (Measure.pi fun _ : Fin 3 => P) :=
      iIndepFun_pi fun _ => AEMeasurable.of_eval fun i => hB.aemeasurable _
    have h2 := (hind.indepFun hab).comp (measurable_pi_apply true) (measurable_pi_apply false)
    have hq : ∀ (c : Fin 3) (t : ℝ≥0), AEStronglyMeasurable (coordPath W (c, t))
        (Measure.pi fun _ : Fin 3 => P) := fun c t =>
      ((coord_gaussian hW).aemeasurable (c, t)).aestronglyMeasurable
    have h3 := IndepFun.integral_fun_mul_eq_mul_integral (X := coordPath W (a, x))
      (Y := coordPath W (b, y)) h2 (hq _ _) (hq _ _)
    rw [h3, coord_mean hW, zero_mul]
    simp [delta, hab]

private lemma glue_eq (W : ℝ≥0 → Ω → ℝ) (r s : ℝ≥0) (c : Fin 3 × Fin 3 × Fin 3) (t : ℝ≥0)
    (ω : Fin 3 → Ω) : glue W r s c t ω = coordPath W (c.1, min t r) ω +
      (coordPath W (c.2.1, min t s) ω - coordPath W (c.2.1, min t r) ω) +
      (coordPath W (c.2.2, t) ω - coordPath W (c.2.2, min t s) ω) := rfl

theorem glue_gaussian (hW : IsBrownianReal W P) (r s : ℝ≥0) :
    IsGaussianProcess (fun (z : (Fin 3 × Fin 3 × Fin 3) × ℝ≥0) ω => glue W r s z.1 z.2 ω)
      (Measure.pi fun _ : Fin 3 => P) := by
  classical
  refine (coord_gaussian hW).of_isGaussianProcess fun z => ?_
  obtain ⟨c, t⟩ := z
  let I : Finset (Fin 3 × ℝ≥0) :=
    {(c.1, min t r), (c.2.1, min t s), (c.2.1, min t r), (c.2.2, t), (c.2.2, min t s)}
  let q : I → ((I → ℝ) →L[ℝ] ℝ) := fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i
  refine ⟨I, q ⟨(c.1, min t r), by simp [I]⟩ + (q ⟨(c.2.1, min t s), by simp [I]⟩ -
    q ⟨(c.2.1, min t r), by simp [I]⟩) + (q ⟨(c.2.2, t), by simp [I]⟩ -
    q ⟨(c.2.2, min t s), by simp [I]⟩), fun ω => ?_⟩
  rfl

private lemma coord_int (hW : IsBrownianReal W P) (z : Fin 3 × ℝ≥0) :
    Integrable (coordPath W z) (Measure.pi fun _ : Fin 3 => P) :=
  ((coord_gaussian hW).hasGaussianLaw_eval z).integrable

private lemma coord_int2 (hW : IsBrownianReal W P) (z z' : Fin 3 × ℝ≥0) :
    Integrable (fun ω => coordPath W z ω * coordPath W z' ω) (Measure.pi fun _ : Fin 3 => P) :=
  ((coord_gaussian hW).hasGaussianLaw_eval z).memLp_two.integrable_mul
    ((coord_gaussian hW).hasGaussianLaw_eval z').memLp_two

/-- A signed sum of values of the paths. -/
private lemma sum_cov (hW : IsBrownianReal W P) (e : Fin 5 → ℝ) (z z' : Fin 5 → Fin 3 × ℝ≥0) :
    ∫ ω, (∑ i, e i * coordPath W (z i) ω) * (∑ j, e j * coordPath W (z' j) ω)
        ∂(Measure.pi fun _ : Fin 3 => P) =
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

private lemma glue_sum (W : ℝ≥0 → Ω → ℝ) (r s : ℝ≥0) (c : Fin 3 × Fin 3 × Fin 3) (t : ℝ≥0)
    (ω : Fin 3 → Ω) : glue W r s c t ω = ∑ i : Fin 5, (![1, 1, -1, 1, -1] : Fin 5 → ℝ) i *
      coordPath W ((![(c.1, min t r), (c.2.1, min t s), (c.2.1, min t r), (c.2.2, t),
        (c.2.2, min t s)] : Fin 5 → Fin 3 × ℝ≥0) i) ω := by
  rw [glue_eq, Fin.sum_univ_five]
  simp
  ring

theorem glue_mean (hW : IsBrownianReal W P) (r s : ℝ≥0) (c : Fin 3 × Fin 3 × Fin 3) (t : ℝ≥0) :
    ∫ ω, glue W r s c t ω ∂(Measure.pi fun _ : Fin 3 => P) = 0 := by
  simp only [glue_sum]
  rw [integral_finsetSum _ fun i _ => (coord_int hW _).const_mul _]
  simp only [integral_const_mul, coord_mean hW, mul_zero, Finset.sum_const_zero]

theorem glue_cov (hW : IsBrownianReal W P) {r s : ℝ≥0} (hrs : r ≤ s)
    (c c' : Fin 3 × Fin 3 × Fin 3) (t t' : ℝ≥0) :
    ∫ ω, glue W r s c t ω * glue W r s c' t' ω ∂(Measure.pi fun _ : Fin 3 => P) =
      (if c.1 = c'.1 then ((min (min t t') r : ℝ≥0) : ℝ) else 0) +
      (if c.2.1 = c'.2.1 then ((min (min t t') s : ℝ≥0) : ℝ) - (min (min t t') r : ℝ≥0) else 0) +
      (if c.2.2 = c'.2.2 then ((min t t' : ℝ≥0) : ℝ) - (min (min t t') s : ℝ≥0) else 0) := by
  obtain ⟨a, b, d⟩ := c
  obtain ⟨a', b', d'⟩ := c'
  simp only [glue_sum]
  rw [sum_cov hW]
  have hif : ∀ (p q : Fin 3) (x : ℝ), (if p = q then x else 0) = delta p q * x :=
    fun p q x => by unfold delta; split_ifs <;> simp
  have h : (r : ℝ) ≤ s := hrs
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := mins (t := (t : ℝ)) (t' := (t' : ℝ)) h
  rw [hif a a', hif b b', hif d d']
  simp only [Fin.sum_univ_five, Matrix.cons_val, NNReal.coe_min, h1, h2, h3, h4, h5, h6, h7, h8]
  ring

end SpinGlass.Sph
