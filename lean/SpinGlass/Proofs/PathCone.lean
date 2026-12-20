-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import SpinGlass.Defs.Vector
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Tactic.Module
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set

namespace SpinGlass.Vector.Proofs
variable {k : ℕ}

namespace PathCone
variable {q z p : Path k}

/-- A quadratic projection is increasing on the time interval and
zero outside it. Its superlevel sets are intervals. -/
private theorem scalar_measurable {f : ℝ → ℝ} (off : ∀ s ∉ unitTime, f s = 0)
    (pos : ∀ s ∈ unitTime, 0 ≤ f s) (mono : MonotoneOn f unitTime) :
    Measurable f := by
  apply measurable_of_Ioi
  intro a
  apply OrdConnected.measurableSet
  rw [ordConnected_def]
  intro x hx y hy t ht
  change a < f x at hx
  change a < f y at hy
  change a < f t
  by_cases ha : a < 0
  · by_cases hm : t ∈ unitTime
    · exact ha.trans_le (pos _ hm)
    · rwa [off t hm]
  have hu : ∀ s, a < f s → s ∈ unitTime := by
    intro s hs
    by_contra hn
    rw [off s hn] at hs
    exact ha hs
  have hx' := hu x hx
  have hy' := hu y hy
  have ht' : t ∈ unitTime := ordConnected_Ico.out hx' hy' ht
  exact hx.trans_le (mono hx' ht' ht.1)

theorem psd_all (hq : OrderedPath q) (t : ℝ) : (q t).PosSemidef := by
  by_cases ht : t ∈ unitTime
  · exact (hq.2.1 t ht).2
  rw [hq.1 t ht]
  exact Matrix.PosSemidef.zero

private theorem test_measurable (hq : OrderedPath q) (x : Spin k) :
    Measurable (fun t => dotProduct x ((q t).mulVec x)) := by
  apply scalar_measurable
  · intro t ht
    rw [hq.1 t ht, Matrix.zero_mulVec,dotProduct_zero]
  · intro t _
    simpa only [star_trivial] using (psd_all hq t).dotProduct_mulVec_nonneg x
  · intro s hs t ht hst
    have hm := (hq.2.2 s hs t ht hst).dotProduct_mulVec_nonneg x
    simpa only [star_trivial,Matrix.sub_mulVec,dotProduct_sub,sub_nonneg] using hm

/-- Polarization recovers off-diagonal entries even though these
coordinates need not themselves be increasing. -/
theorem entry_measurable (hq : OrderedPath q) (i j : Fin k) :
    Measurable (fun t => q t i j) := by
  have diag (a : Fin k) : Measurable (fun t => q t a a) := by
    simpa only [single_dotProduct,Matrix.mulVec_apply,dotProduct_single,Matrix.row_apply,
      one_mul,mul_one] using test_measurable hq (Pi.single a 1)
  let x : Spin k := Pi.single i 1 + Pi.single j 1
  have he : (fun t => q t i j) = fun t =>
      (dotProduct x ((q t).mulVec x) - q t i i - q t j j) / 2 := by
    funext t
    have hs : q t j i = q t i j := by
      simpa only [star_trivial] using (psd_all hq t).1.apply i j
    simp only [x,add_dotProduct,single_dotProduct,Matrix.mulVec_apply,dotProduct_add,
      dotProduct_single,Matrix.row_apply,one_mul,mul_one,hs]
    ring
  rw [he]
  exact (((test_measurable hq x).sub (diag i)).sub (diag j)).div_const _

private theorem dot_meas (hq : OrderedPath q) (hp : OrderedPath p) :
    Measurable (fun t => dotM (q t) (p t)) :=
  Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
    (entry_measurable hq i j).mul (entry_measurable hp i j)

theorem dot_add (A B C : Mat k) : dotM (A+B) C = dotM A C + dotM B C := by
  simp only [dotM,Matrix.add_apply,add_mul,Finset.sum_add_distrib]

theorem dot_comm (A B : Mat k) : dotM A B = dotM B A := by
  unfold dotM
  simp only [mul_comm]

theorem dot_scale (a : ℝ) (A B : Mat k) : dotM (a • A) B = a * dotM A B := by
  simp only [dotM,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem dot_pos (A : Mat k) : 0 ≤ dotM A A :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg (A i j)

private theorem dot_bound (A B : Mat k) :
    |dotM A B| ≤ dotM A A + dotM B B := by
  have h (a : ℝ) : 0 ≤ dotM A A + 2*a*dotM A B + a^2*dotM B B := by
    have hn := dot_pos (A+a • B)
    rw [dot_add, dot_scale, dot_comm A, dot_add, dot_scale, dot_comm B (A + _),
      dot_add, dot_scale, dot_comm B A] at hn
    linarith only [hn]
  exact abs_le.mpr ⟨by linarith only [h 1,dot_pos A,dot_pos B],
    by linarith only [h (-1),dot_pos A,dot_pos B]⟩

theorem dot_int (hq : Q2 q) (hp : Q2 p) :
    Integrable (fun t => dotM (q t) (p t)) (volume.restrict unitTime) := by
  apply (hq.2.fun_add hp.2).mono' (dot_meas hq.1.1 hp.1.1).aestronglyMeasurable
  exact Eventually.of_forall fun t => by simpa only [Real.norm_eq_abs] using dot_bound (q t) (p t)

private theorem from_square (ho : OrderedPath q)
    (hi : Integrable (fun t => dotM (q t) (q t)) (volume.restrict unitTime)) : Q2 q := by
  refine ⟨⟨ho,?_⟩,hi⟩
  have hone : IntegrableOn (fun _ => (1:ℝ)) unitTime volume :=
    integrableOn_const (by rw [unitTime,Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
  apply (hi.fun_add hone).mono' (dot_meas ho ho).sqrt.aestronglyMeasurable
  filter_upwards with t
  change ‖Real.sqrt (dotM (q t) (q t))‖ ≤ dotM (q t) (q t) + 1
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_le_iff]
  have hn := dot_pos (q t)
  exact ⟨by linarith,by nlinarith⟩

private theorem ordered_scale (hq : OrderedPath q) {a : ℝ} (ha : 0 ≤ a) :
    OrderedPath (a • q) := by
  refine ⟨fun t ht => by simp [hq.1 t ht],?_,?_⟩
  · intro t ht
    obtain ⟨htc,htp⟩ := hq.2.1 t ht
    exact ⟨htc.const_smul a,htp.smul ha⟩
  · intro s hs t ht hst
    simp only [Pi.smul_apply,← smul_sub]
    exact (hq.2.2 s hs t ht hst).smul ha

private theorem ordered_add (hq : OrderedPath q) (hz : OrderedPath z) :
    OrderedPath (q+z) := by
  refine ⟨fun t ht => by simp [hq.1 t ht,hz.1 t ht],?_,?_⟩
  · intro t ht
    obtain ⟨hqc,hqp⟩ := hq.2.1 t ht
    obtain ⟨hzc,hzp⟩ := hz.2.1 t ht
    exact ⟨hqc.add hzc,hqp.add hzp⟩
  · intro s hs t ht hst
    rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm]
    exact (hq.2.2 s hs t ht hst).add (hz.2.2 s hs t ht hst)

private theorem dot_scaled (a : ℝ) (A : Mat k) : dotM (a • A) (a • A) = a^2 * dotM A A := by
  rw [dot_scale,dot_comm,dot_scale,pow_two,mul_assoc]

private theorem dot_added (A B : Mat k) :
    dotM (A+B) (A+B) = dotM A A + dotM A B + (dotM B B + dotM B A) := by
  rw [dot_add,dot_comm A,dot_add,dot_comm B (A+B),dot_add]
  ring

private theorem q2_scale (hq : Q2 q) {a : ℝ} (ha : 0 ≤ a) : Q2 (a • q) := by
  apply from_square (ordered_scale hq.1.1 ha)
  simp only [Pi.smul_apply,dot_scaled]
  exact hq.2.const_mul _

private theorem q2_add (hq : Q2 q) (hz : Q2 z) : Q2 (q+z) := by
  apply from_square (ordered_add hq.1.1 hz.1.1)
  simp only [Pi.add_apply,dot_added]
  exact (hq.2.fun_add (dot_int hq hz)).fun_add (hz.2.fun_add (dot_int hz hq))

private theorem frob_sq (A : Mat k) : frob A ^ 2 = dotM A A :=
  Real.sq_sqrt (dot_pos _)

private theorem bound_sq (hq : QInf q) :
    ∃ M : ℝ, ∀ t ∈ unitTime, dotM (q t) (q t) ≤ M := by
  obtain ⟨M,hM⟩ := hq.2
  refine ⟨M^2,fun t ht => ?_⟩
  have hle : frob (q t) ≤ M := hM ⟨t,ht,rfl⟩
  rw [← frob_sq]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2

private theorem inf_of_bound (hq : Q2 q) {M : ℝ}
    (hb : ∀ t ∈ unitTime, dotM (q t) (q t) ≤ M) : QInf q := by
  refine ⟨hq, Real.sqrt M, ?_⟩
  rintro _ ⟨t,ht,rfl⟩
  exact Real.sqrt_le_sqrt (hb t ht)

private theorem inf_scale (hq : QInf q) {a : ℝ} (ha : 0 ≤ a) : QInf (a • q) := by
  obtain ⟨M,hM⟩ := bound_sq hq
  apply inf_of_bound (q2_scale hq.1 ha) (M := a^2*M)
  intro t ht
  rw [Pi.smul_apply,dot_scaled]
  exact mul_le_mul_of_nonneg_left (hM t ht) (sq_nonneg _)

private theorem inf_add (hq : QInf q) (hz : QInf z) : QInf (q+z) := by
  obtain ⟨A,hA⟩ := bound_sq hq
  obtain ⟨B,hB⟩ := bound_sq hz
  apply inf_of_bound (q2_add hq.1 hz.1) (M := 3*(A+B))
  intro t ht
  rw [Pi.add_apply,dot_added]
  linarith only [hA t ht,hB t ht,(abs_le.mp (dot_bound (q t) (z t))).2,
    (abs_le.mp (dot_bound (z t) (q t))).2]

private theorem q2_zero : Q2 (0 : Path k) := by
  apply from_square
  · refine ⟨fun _ _ => rfl,fun _ _ => ⟨continuousWithinAt_const, Matrix.PosSemidef.zero⟩,?_⟩
    intro s _ t _ _
    simp only [Pi.zero_apply, sub_self]
    exact Matrix.PosSemidef.zero
  · simp [dotM]

theorem pair_mix (hq : Q2 q) (hz : Q2 z) (hp : Q2 p) (a : ℝ) :
    pair (mix a q z) p = (1-a) * pair q p + a * pair z p := by
  simp only [pair,mix,Pi.add_apply,Pi.smul_apply,dot_add,dot_scale]
  rw [integral_add ((dot_int hq hp).const_mul (1-a)) ((dot_int hz hp).const_mul a),
    integral_const_mul,integral_const_mul]

private theorem pair_symm (q p : Path k) : pair q p = pair p q := by
  unfold pair
  congr 1
  funext s
  exact dot_comm _ _

theorem pair_scale (q p : Path k) (a : ℝ) : pair (a • q) p = a * pair q p := by
  simp only [pair, Pi.smul_apply, dot_scale,integral_const_mul]

theorem norm_sq_scale (q : Path k) (a : ℝ) : normTwo (a • q)^2 = a^2 * normTwo q^2 := by
  have hn : 0 ≤ pair q q := integral_nonneg fun t => dot_pos (q t)
  have hs : pair (a • q) (a • q) = a^2 * pair q q := by
    simp only [pair,Pi.smul_apply,dot_scaled,integral_const_mul]
  rw [normTwo,normTwo,hs,Real.sq_sqrt (mul_nonneg (sq_nonneg _) hn),Real.sq_sqrt hn]

end PathCone

open PathCone in
/-- Each of the eight conditions in ConeFacts follows directly from
the right-continuous matrix-path definitions. -/
theorem concrete_cone (k : ℕ) : ConeFacts k where
  zero := q2_zero
  mix2 _ _ hq hz _ ha := q2_add (q2_scale hq (sub_nonneg.mpr ha.2)) (q2_scale hz ha.1)
  mixInf _ _ hq hz _ ha := inf_add (inf_scale hq (sub_nonneg.mpr ha.2)) (inf_scale hz ha.1)
  left _ _ _ hq hz hp a := pair_mix hq hz hp.1 a
  right q p r hq hp hr a := by
    rw [pair_symm, pair_mix hp.1 hr.1 hq, pair_symm p q, pair_symm r q]
  segment y z _ _ a _ := by
    rw [show mix a y z - y = a • (z-y) by unfold mix; module, norm_sq_scale]
  scale _ hq _ ha := q2_scale hq ha
  scalePair q p _ _ a := pair_scale q p a

namespace PathCone
variable {p : Path k}

/-- Rank-one direction supported on a terminal interval. -/
def tail (t : ℝ) (x : Spin k) : Path k := (Ico t 1).indicator fun _ => Matrix.vecMulVec x x

theorem tail_q2 {t : ℝ} (ht : t ∈ unitTime) (x : Spin k) : Q2 (tail t x) := by
  let A := Matrix.vecMulVec x x
  have hp : A.PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star x
  have hin : ∀ s ∈ Ico t 1, tail t x s = A := fun s hs => indicator_of_mem hs _
  have hout : ∀ s ∉ Ico t 1, tail t x s = 0 := fun s hs => indicator_of_notMem hs _
  apply from_square
  · refine ⟨fun s hs => hout s (fun h => hs ⟨ht.1.trans h.1,h.2⟩), ?_, ?_⟩
    · intro s hs
      by_cases h : t ≤ s
      · have hv := hin s ⟨h,hs.2⟩
        refine ⟨continuousWithinAt_const.congr_of_eventuallyEq ?_ hv, hv.symm ▸ hp⟩
        filter_upwards [Ico_mem_nhdsGE hs.2] with r hr
        exact hin _ ⟨h.trans hr.1,hr.2⟩
      · have hv := hout s (fun hg => h hg.1)
        refine ⟨continuousWithinAt_const.congr_of_eventuallyEq ?_ hv, ?_⟩
        · filter_upwards [Ico_mem_nhdsGE (lt_of_not_ge h)] with r hr
          exact hout r fun h' => hr.2.not_ge h'.1
        · rw [hv]
          exact Matrix.PosSemidef.zero
    · intro s _ r hr hsr
      by_cases hs : t ≤ s
      · rw [hin r ⟨hs.trans hsr,hr.2⟩,hin s ⟨hs,hsr.trans_lt hr.2⟩,sub_self]
        exact Matrix.PosSemidef.zero
      rw [hout s (fun h => hs h.1),sub_zero]
      by_cases h : t ≤ r
      · rw [hin r ⟨h,hr.2⟩]
        exact hp
      · rw [hout r (fun h' => h h'.1)]
        exact Matrix.PosSemidef.zero
  · have hc : IntegrableOn (fun _ => dotM A A) unitTime volume :=
      integrableOn_const (by rw [unitTime,Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
    have he : (fun s => dotM (tail t x s) (tail t x s)) =
        (Ico t 1).indicator (fun _ => dotM A A) := by
      funext s
      by_cases h : s ∈ Ico t 1
      · rw [hin s h,indicator_of_mem h]
      · rw [hout s h,indicator_of_notMem h]
        simp [dotM]
    rw [he]
    exact hc.indicator measurableSet_Ico

theorem quadratic (x : Spin k) (A : Mat k) :
    dotM (Matrix.vecMulVec x x) A = dotProduct x (A.mulVec x) := by
  simp only [dotM,Matrix.vecMulVec_apply,dotProduct,Matrix.mulVec,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem quad_le {A B : Mat k} (h : (B-A).PosSemidef) (x : Spin k) :
    dotProduct x (A.mulVec x) ≤ dotProduct x (B.mulVec x) := by
  simpa only [star_trivial,Matrix.sub_mulVec,dotProduct_sub,sub_nonneg]
    using h.dotProduct_mulVec_nonneg x

theorem tail_test {t : ℝ} (ht : t ∈ unitTime) (x : Spin k) (hp : Q2 p) :
    IntegrableOn (fun s => dotProduct x ((p s).mulVec x)) (Ico t 1) volume ∧
    pair (tail t x) p = ∫ s in Ico t 1, dotProduct x ((p s).mulVec x) := by
  have hi : Ico t 1 ⊆ unitTime := fun _ h => ⟨ht.1.trans h.1,h.2⟩
  have he : (fun s => dotM (tail t x s) (p s)) =
      (Ico t 1).indicator (fun s => dotProduct x ((p s).mulVec x)) := by
    funext s
    by_cases hs : s ∈ Ico t 1
    · simp only [tail,indicator_of_mem hs,quadratic]
    · simp [tail,indicator_of_notMem hs,dotM]
  constructor
  · have hm : IntegrableOn (fun s => dotM (tail t x s) (p s)) unitTime volume :=
      dot_int (tail_q2 ht x) hp
    refine (hm.mono_set hi).congr_fun ?_ measurableSet_Ico
    rw [he]
    exact fun _ hs => indicator_of_mem hs _
  · rw [pair,he,setIntegral_indicator measurableSet_Ico,inter_eq_self_of_subset_right hi]

/-- If one quadratic form exceeds a symmetric ceiling at time t, the
violation persists on [t,1). A single terminal rank-one test therefore
strictly separates the entire box from that path. -/
theorem rank_separation {D : Mat k} (hD : D.IsHermitian) (hp : QInf p) (hn : ¬ Box D p) :
    ∃ z, Q2 z ∧ ∃ b : ℝ, b < pair z p ∧ ∀ r, Box D r → pair z r ≤ b := by
  have hbad : ¬ ∀ t ∈ unitTime, (D-p t).PosSemidef := fun h => hn ⟨hp,h⟩
  push Not at hbad
  obtain ⟨t,ht,hnot⟩ := hbad
  have hq : ¬ ∀ x : Spin k, dotProduct x ((p t).mulVec x) ≤ dotProduct x (D.mulVec x) := by
    intro hall
    apply hnot
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hD.sub (psd_all hp.1.1.1 t).1)
    intro x
    simpa only [star_trivial, Matrix.sub_mulVec, dotProduct_sub,sub_nonneg] using hall x
  push Not at hq
  obtain ⟨x,hx⟩ := hq
  let c := dotProduct x (D.mulVec x)
  have hi (a : ℝ) : IntegrableOn (fun _ => a) (Ico t 1) volume :=
    integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
  have hv (a : ℝ) : (∫ _ in Ico t 1, a) = (1-t)*a := by
    rw [setIntegral_const,Real.volume_real_Ico,max_eq_left (sub_nonneg.mpr ht.2.le),smul_eq_mul]
  refine ⟨tail t x,tail_q2 ht x,(1-t)*c,?_,?_⟩
  · obtain ⟨hint,hval⟩ := tail_test ht x hp.1
    rw [hval]
    apply lt_of_lt_of_le (mul_lt_mul_of_pos_left hx (sub_pos.mpr ht.2))
    rw [← hv]
    refine integral_mono_ae (hi _) hint ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
    exact quad_le (hp.1.1.1.2.2 t ht s ⟨ht.1.trans hs.1,hs.2⟩ hs.1) x
  · intro r hr
    obtain ⟨hint,hval⟩ := tail_test ht x hr.1.1
    rw [hval,← hv]
    refine integral_mono_ae hint (hi _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
    exact quad_le (hr.2 s ⟨ht.1.trans hs.1,hs.2⟩) x

theorem rank_one (ν : Law k) (p : Path k) (hp : QInf p) (hn : ¬ Box (secondLaw ν) p) :
    ∃ z, Q2 z ∧ ∃ b : ℝ, b < pair z p ∧ ∀ r, Box (secondLaw ν) r → pair z r ≤ b := by
  apply rank_separation _ hp hn
  apply Matrix.isHermitian_iff_isSymm.mpr
  apply Matrix.IsSymm.ext
  intro i j
  simp only [secondLaw,Matrix.of_apply]
  congr 1
  funext s
  exact mul_comm _ _

end PathCone

namespace PathCone
variable {q z p r : Path k}

private theorem mixed_int (hq : Q2 q) (hp : SymmetricL2 p) :
    Integrable (fun t => dotM (q t) (p t)) (volume.restrict unitTime) := by
  have entry (i j : Fin k) :
      AEMeasurable (fun t => p t i j) (volume.restrict unitTime) := by
    have hc : Continuous (fun A : Mat k => A i j) :=
      (continuous_apply j).comp (continuous_apply i)
    exact (hc.comp_aestronglyMeasurable hp.1).aemeasurable
  have hm : AEMeasurable (fun t => dotM (q t) (p t)) (volume.restrict unitTime) := by
    apply Finset.aemeasurable_fun_sum
    intro i _
    apply Finset.aemeasurable_fun_sum
    intro j _
    exact (entry_measurable hq.1.1 i j).aemeasurable.mul (entry i j)
  apply (hq.2.fun_add hp.2.2).mono' hm.aestronglyMeasurable
  exact Eventually.of_forall fun t => by simpa only [Real.norm_eq_abs] using dot_bound (q t) (p t)

theorem ambient_left (hq : Q2 q) (hz : Q2 z) (hp : SymmetricL2 p) (a : ℝ) :
    pair (mix a q z) p = (1-a) * pair q p + a * pair z p := by
  simp only [pair,mix,Pi.add_apply,Pi.smul_apply,dot_add,dot_scale]
  rw [integral_add ((mixed_int hq hp).const_mul (1-a)) ((mixed_int hz hp).const_mul a),
    integral_const_mul,integral_const_mul]

/-- Terminal intervals determine the indefinite integral on every
Borel set by the monotone class argument. -/
theorem agree_on_tails {f g : ℝ → ℝ}
    (hf : IntegrableOn f unitTime volume) (hg : IntegrableOn g unitTime volume)
    (he : ∀ t ∈ unitTime, (∫ s in Ico t 1, f s) = ∫ s in Ico t 1, g s) :
    f =ᵐ[volume.restrict unitTime] g := by
  have he0 := he 0 ⟨le_rfl,zero_lt_one⟩
  change (∫ s in unitTime, f s) = ∫ s in unitTime, g s at he0
  let μ := volume.restrict unitTime
  have hf' : Integrable f μ := hf
  have hg' : Integrable g μ := hg
  apply Integrable.ae_eq_of_forall_setIntegral_eq f g hf' hg'
  intro S hS _
  refine MeasurableSpace.induction_on_inter
    (C := fun t _ => (∫ s in t, f s ∂μ) = ∫ s in t, g s ∂μ)
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ici ℝ)) isPiSystem_Ici
    (by simp) ?_ ?_ ?_ S hS
  · rintro _ ⟨t,rfl⟩
    dsimp only [μ]
    rw [Measure.restrict_restrict measurableSet_Ici]
    by_cases ht : t ≤ 0
    · rw [inter_eq_self_of_subset_right (show unitTime ⊆ Ici t from fun _ h => ht.trans h.1)]
      exact he0
    · rw [show Ici t ∩ unitTime = Ico t 1 by
        ext x
        exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,(le_of_not_ge ht).trans h.1,h.2⟩⟩]
      by_cases h : t < 1
      · exact he t ⟨le_of_not_ge ht,h⟩
      · simp [Ico_eq_empty_of_le (le_of_not_gt h)]
  · intro t ht hfg
    rw [setIntegral_compl ht hf',setIntegral_compl ht hg',hfg]
    exact congrArg (fun x => x - ∫ s in t, g s ∂μ) he0
  · intro a hd hm hfg
    rw [integral_iUnion hm hd hf'.integrableOn,integral_iUnion hm hd hg'.integrableOn]
    exact tsum_congr hfg

private def project (p : Path k) (x : Spin k) (s : ℝ) := dotProduct x ((p s).mulVec x)

private theorem tail_eq {t : ℝ} (ht : t ∈ unitTime) (p : Path k) (x : Spin k) :
    pair (tail t x) p = ∫ s in Ico t 1, project p x s := by
  have hi : Ico t 1 ⊆ unitTime := fun _ h => ⟨ht.1.trans h.1,h.2⟩
  have he : (fun s => dotM (tail t x s) (p s)) = (Ico t 1).indicator (project p x) := by
    funext s
    by_cases hs : s ∈ Ico t 1
    · simp only [tail,indicator_of_mem hs,quadratic,project]
    · simp [tail,indicator_of_notMem hs,dotM]
  rw [pair,he,setIntegral_indicator measurableSet_Ico,inter_eq_self_of_subset_right hi]

private theorem tests_agree (hp : SymmetricL2 p) (hr : QInf r)
    (h : ∀ z, Q2 z → pair z p = pair z r) (x : Spin k) :
    project p x =ᵐ[volume.restrict unitTime] project r x := by
  have ht : (0:ℝ) ∈ unitTime := ⟨le_rfl,zero_lt_one⟩
  have heq (u : Path k) :
      EqOn (fun s => dotM (tail 0 x s) (u s)) (project u x) unitTime := by
    intro s hs
    change s ∈ Ico (0:ℝ) 1 at hs
    simp only [tail,indicator_of_mem hs,quadratic,project]
  have hi : IntegrableOn (fun t => dotM (tail 0 x t) (p t)) unitTime volume :=
    mixed_int (tail_q2 ht x) hp
  have hj : IntegrableOn (fun t => dotM (tail 0 x t) (r t)) unitTime volume :=
    dot_int (tail_q2 ht x) hr.1
  apply agree_on_tails (hi.congr_fun (heq p) measurableSet_Ico)
    (hj.congr_fun (heq r) measurableSet_Ico)
  intro t htime
  rw [← tail_eq htime,← tail_eq htime]
  exact h _ (tail_q2 htime x)

theorem recover_entry (A : Mat k) (h : A.IsHermitian) (i j : Fin k) :
    let form := fun x : Spin k => dotProduct x (A.mulVec x)
    A i j = (form (Pi.single i 1 + Pi.single j 1) -
      form (Pi.single i 1) - form (Pi.single j 1)) / 2 := by
  have hs : A j i = A i j := by simpa only [star_trivial] using h.apply i j
  simp only [add_dotProduct,single_dotProduct,Matrix.mulVec_apply,dotProduct_add,
    dotProduct_single,Matrix.row_apply,one_mul,mul_one,hs]
  ring

/-- Rank-one tail tests separate symmetric square-integrable fields,
up to the equality appropriate for Lebesgue integration. -/
theorem separates (hp : SymmetricL2 p) (hr : QInf r)
    (h : ∀ z, Q2 z → pair z p = pair z r) : p =ᵐ[volume.restrict unitTime] r := by
  have hij (i j : Fin k) : ∀ᵐ t ∂volume.restrict unitTime, p t i j = r t i j := by
    filter_upwards [hp.2.1, tests_agree hp hr h (Pi.single i 1 + Pi.single j 1),
      tests_agree hp hr h (Pi.single i 1),tests_agree hp hr h (Pi.single j 1)] with t ht ha hb hc
    unfold project at ha hb hc
    rw [recover_entry (p t) ht i j, recover_entry (r t) (psd_all hr.1.1.1 t).1 i j]
    dsimp only
    rw [ha,hb,hc]
  have hall : ∀ᵐ t ∂volume.restrict unitTime, ∀ i j, p t i j = r t i j :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hij i)
  exact hall.mono fun _ ht => Matrix.ext ht

end PathCone

end SpinGlass.Vector.Proofs
