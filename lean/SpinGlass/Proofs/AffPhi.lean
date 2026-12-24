module

public import SpinGlass.Proofs.AffRec

/-! The free energy of the enriched system: its recursion, its fluctuations, and the law of
the depth at which two replicas meet. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass.Aff
variable (c : FiniteLevels) {k : ℕ} [NeZero k]

private def stateCoord (i : Fin k) : Vec k →L[ℝ] ℝ where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

private lemma sum_vec_apply {ι : Type*} (s : Finset ι) (v : ι → Vec k) (i : Fin k) :
    (∑ a ∈ s, v a) i = ∑ a ∈ s, v a i := by
  exact map_sum (stateCoord i) v s

private lemma moderate_coord_sub (i : Fin k) (d : ℝ) :
    Moderate (fun x : Vec k => x i - d) := by
  refine ⟨(stateCoord i).continuous.sub continuous_const, ?_⟩
  refine ⟨‖stateCoord i‖ + |d|, fun x => ?_⟩
  have hx : |x i| ≤ ‖stateCoord i‖ * ‖x‖ := by
    have hcoord : (stateCoord i) x = x i := rfl
    simpa only [hcoord, Real.norm_eq_abs] using (stateCoord i).le_opNorm x
  calc
    |x i - d| ≤ |x i| + |d| := by
      simpa only [Real.norm_eq_abs] using norm_sub_le (x i) d
    _ ≤ ‖stateCoord i‖ * ‖x‖ + |d| := by
      linarith only [hx]
    _ ≤ (‖stateCoord i‖ + |d|) * (1 + ‖x‖) := by
      nlinarith [norm_nonneg (stateCoord i),
        mul_nonneg (abs_nonneg d) (norm_nonneg x)]

private lemma moderate_log_sum {ι : Type*} (s : Finset ι)
    (F : ι → Vec k → ℝ) :
    s.Nonempty → (∀ i ∈ s, Moderate (F i)) →
      Moderate (fun x => Real.log (∑ i ∈ s, Real.exp (F i x))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro hs
      simp at hs
  | @insert a s ha ih =>
      intro _ hF
      by_cases hs : s.Nonempty
      · have hrest : Moderate (fun x : Vec k =>
            Real.log (∑ i ∈ s, Real.exp (F i x))) :=
          ih hs (fun i hi => hF i (Finset.mem_insert_of_mem hi))
        have hhead : Moderate (F a) :=
          hF a (Finset.mem_insert_self a s)
        have heq :
            (fun x : Vec k => Real.log (∑ i ∈ insert a s, Real.exp (F i x))) =
              (fun x => Real.log (Real.exp (F a x) +
                Real.exp (Real.log (∑ i ∈ s, Real.exp (F i x))))) := by
          funext x
          rw [Finset.sum_insert ha,
            Real.exp_log (Finset.sum_pos (fun i _ => Real.exp_pos (F i x)) hs)]
        rw [heq]
        exact hhead.log_add hrest
      · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        subst s
        simpa using hF a (by simp)

theorem start_moderate (Q : ℕ → Mat k) : Moderate (start c Q) := by
  change Moderate (fun x : Vec k =>
    Real.log (∑ i : Fin k, Real.exp (x i - tot Q c.r i i / 2)))
  exact moderate_log_sum Finset.univ
    (fun i x => x i - tot Q c.r i i / 2)
    Finset.univ_nonempty
    (fun i _ => moderate_coord_sub i (tot Q c.r i i / 2))

private lemma exp_start_eq_sum (Q : ℕ → Mat k) (x : Vec k) :
    Real.exp (start c Q x) =
      ∑ i : Fin k, Real.exp (x i - tot Q c.r i i / 2) := by
  unfold start
  exact Real.exp_log
    (Finset.sum_pos (fun i _ => Real.exp_pos (x i - tot Q c.r i i / 2))
      Finset.univ_nonempty)

lemma exp_ham_integrable (Q : ℕ → Mat k) (z : World c k)
    (hz : Integrable (fun α => Real.exp (start c Q (∑ m : Fin c.r,
      z.2 (m, c.ancestor α (m + 1))))) (c.leafLaw z.1 : Measure c.Leaf)) :
    Integrable (fun s : Joint c k => Real.exp (ham c Q z.2 s))
      (leafBase c z.1) := by
  let f : Joint c k → ℝ := fun s => Real.exp (ham c Q z.2 s)
  have hf : Measurable f := measurable_of_countable f
  have hnonneg (s : Joint c k) : 0 ≤ f s := (Real.exp_pos _).le
  have hnorm (s : Joint c k) : ‖f s‖ = f s := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg s)]
  change Integrable f ((c.leafLaw z.1 : Measure c.Leaf).prod Measure.count)
  refine (integrable_prod_iff hf.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · refine Filter.Eventually.of_forall fun α => ?_
    refine Integrable.of_bound
      (measurable_of_countable (fun i : Fin k => f (α, i))).aestronglyMeasurable
      (∑ i : Fin k, f (α, i)) ?_
    refine Filter.Eventually.of_forall fun i => ?_
    rw [hnorm]
    exact Finset.single_le_sum (fun i _ => hnonneg (α, i)) (Finset.mem_univ i)
  · have hsum (α : c.Leaf) :
        (∫ i : Fin k, ‖f (α, i)‖ ∂Measure.count) =
          Real.exp (start c Q (∑ m : Fin c.r,
            z.2 (m, c.ancestor α (m + 1)))) := by
      calc
        (∫ i : Fin k, ‖f (α, i)‖ ∂Measure.count) =
            ∑ i : Fin k, f (α, i) := by
          simp_rw [hnorm]
          simp [integral_fintype]
        _ = _ := by
          rw [exp_start_eq_sum]
          simp only [f, ham, field, sum_vec_apply]
    exact hz.congr (Filter.Eventually.of_forall fun α => (hsum α).symm)

private lemma partition_eq (Q : ℕ → Mat k) (z : World c k)
    (hz : Integrable (fun α => Real.exp (start c Q (∑ m : Fin c.r,
      z.2 (m, c.ancestor α (m + 1))))) (c.leafLaw z.1 : Measure c.Leaf)) :
    (∫ s : Joint c k, Real.exp (ham c Q z.2 s) ∂leafBase c z.1) =
      ∫ α, Real.exp (start c Q (∑ m : Fin c.r,
        z.2 (m, c.ancestor α (m + 1)))) ∂(c.leafLaw z.1 : Measure c.Leaf) := by
  have hs (α : c.Leaf) :
      (∑ i : Fin k, Real.exp (ham c Q z.2 (α, i))) =
        Real.exp (start c Q (∑ m : Fin c.r,
          z.2 (m, c.ancestor α (m + 1)))) := by
    rw [exp_start_eq_sum]
    simp only [ham, field, sum_vec_apply]
  change
    (∫ s : Joint c k, Real.exp (ham c Q z.2 s)
      ∂((c.leafLaw z.1 : Measure c.Leaf).prod Measure.count)) = _
  rw [integral_prod _ (exp_ham_integrable c Q z hz)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun α => by
    calc
      (∫ i : Fin k, Real.exp (ham c Q z.2 (α, i)) ∂Measure.count) =
          ∑ i : Fin k, Real.exp (ham c Q z.2 (α, i)) := by
        simp [integral_fintype]
      _ = _ := hs α

theorem logPart_eq (Q : ℕ → Mat k) (z : World c k)
    (hz : Integrable (fun α => Real.exp (start c Q (∑ m : Fin c.r, z.2 (m, c.ancestor α (m + 1)))))
      (c.leafLaw z.1 : Measure c.Leaf)) :
    logPart c Q z = leafLog c (start c Q) z := by
  unfold logPart logMean leafLog
  exact congrArg Real.log (partition_eq c Q z hz)

private lemma logPart_ae_leafLog (Q : ℕ → Mat k) :
    logPart c Q =ᵐ[worldLaw c Q] leafLog c (start c Q) := by
  filter_upwards [(leafLog_integrable c (Q := Q) (start_moderate c Q)).2] with z hz
  exact logPart_eq c Q z hz

theorem logPart_integrable (Q : ℕ → Mat k) : Integrable (logPart c Q) (worldLaw c Q) := by
  exact (leafLog_integrable c (Q := Q) (start_moderate c Q)).1.congr
    (logPart_ae_leafLog c Q).symm

theorem Phi_eq (C : CascadeRecursion) (hc : 1 ≤ c.r) (Q : ℕ → Mat k) :
    Phi c Q = climb (times c) Q (start c Q) c.r 0 0 := by
  calc
    Phi c Q = ∫ z, leafLog c (start c Q) z ∂worldLaw c Q :=
      integral_congr_ae (logPart_ae_leafLog c Q)
    _ = climb (times c) Q (start c Q) c.r 0 0 :=
      leafLog_mean c C hc Q (start_moderate c Q)

theorem logPart_fluct (C : CascadeRecursion) (hc : 1 ≤ c.r) (Q : ℕ → Mat k) :
    ∫ z, |logPart c Q z - Phi c Q| ∂worldLaw c Q ≤ 2 * Real.log 2 / times c 0 := by
  have hmean : Phi c Q = ∫ z, leafLog c (start c Q) z ∂worldLaw c Q :=
    integral_congr_ae (logPart_ae_leafLog c Q)
  calc
    (∫ z, |logPart c Q z - Phi c Q| ∂worldLaw c Q) =
        ∫ z, |leafLog c (start c Q) z -
          ∫ z', leafLog c (start c Q) z' ∂worldLaw c Q| ∂worldLaw c Q := by
      apply integral_congr_ae
      filter_upwards [logPart_ae_leafLog c Q] with z hz
      rw [hz, hmean]
    _ ≤ 2 * Real.log 2 / times c 0 :=
      leafLog_fluct c C hc Q (start_moderate c Q)

private lemma gaussian_exp_norm_integrable (R : Mat k) (a : ℝ) :
    Integrable (fun x : Vec k => Real.exp (a * (1 + ‖x‖))) (gauss R) := by
  have hF : Moderate (fun x : Vec k => a * (1 + ‖x‖)) := by
    refine ⟨by fun_prop, |a|, fun x => ?_⟩
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + ‖x‖)]
  simpa only [zero_add] using hF.integrable_exp R (0 : Vec k)

private lemma gaussian_norm_product_integrable (Q : ℕ → Mat k) (a : ℝ) :
    Integrable
      (fun w : Fin c.r → Vec k =>
        ∏ m : Fin c.r, Real.exp (a * (1 + ‖w m‖)))
      (Measure.pi fun m : Fin c.r => gauss (Q m)) := by
  letI : ∀ m : Fin c.r, IsProbabilityMeasure (gauss (Q m)) :=
    fun m => by
      unfold gauss
      infer_instance
  have hf : ∀ m : Fin c.r,
      Integrable (fun x : Vec k => Real.exp (a * (1 + ‖x‖))) (gauss (Q m)) :=
    fun m => gaussian_exp_norm_integrable (Q m) a
  exact Integrable.fintype_prod
    (f := fun (_ : Fin c.r) (x : Vec k) => Real.exp (a * (1 + ‖x‖))) hf

private lemma path_moderate_exp_integrable (hc : 1 ≤ c.r) (Q : ℕ → Mat k)
    {F : Vec k → ℝ} (hF : Moderate F) (b : ℝ) (hb : 0 < b) :
    Integrable
      (fun w : Fin c.r → Vec k => Real.exp (b * |F (∑ m : Fin c.r, w m)|))
      (Measure.pi fun m : Fin c.r => gauss (Q m)) := by
  obtain ⟨K, hK⟩ := hF.2
  have hK0 : 0 ≤ K := by
    have hz := hK (0 : Vec k)
    simp only [norm_zero, add_zero, mul_one] at hz
    exact (abs_nonneg _).trans hz
  have hsumcont :
      Continuous (fun w : Fin c.r → Vec k => ∑ m : Fin c.r, w m) := by
    fun_prop
  have hcont :
      Continuous (fun w : Fin c.r → Vec k =>
        Real.exp (b * |F (∑ m : Fin c.r, w m)|)) :=
    Real.continuous_exp.comp (continuous_const.mul (hF.1.comp hsumcont).abs)
  refine (gaussian_norm_product_integrable c Q (b * K)).mono'
    hcont.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun w => ?_
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  have hnorm :
      ‖∑ m : Fin c.r, w m‖ ≤ ∑ m : Fin c.r, ‖w m‖ :=
    norm_sum_le _ _
  have hcard : (1 : ℝ) ≤ (c.r : ℝ) := by
    exact_mod_cast hc
  have hsum :
      1 + ‖∑ m : Fin c.r, w m‖ ≤ ∑ m : Fin c.r, (1 + ‖w m‖) := by
    calc
      1 + ‖∑ m : Fin c.r, w m‖ ≤
          (c.r : ℝ) + ∑ m : Fin c.r, ‖w m‖ :=
        add_le_add hcard hnorm
      _ = ∑ m : Fin c.r, (1 + ‖w m‖) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
  calc
    b * |F (∑ m : Fin c.r, w m)| ≤
        b * (K * (1 + ‖∑ m : Fin c.r, w m‖)) :=
      mul_le_mul_of_nonneg_left (hK _) hb.le
    _ = (b * K) * (1 + ‖∑ m : Fin c.r, w m‖) := by ring
    _ ≤ (b * K) * (∑ m : Fin c.r, (1 + ‖w m‖)) :=
      mul_le_mul_of_nonneg_left hsum (mul_nonneg hb.le hK0)
    _ = ∑ m : Fin c.r, (b * K) * (1 + ‖w m‖) := by
      rw [Finset.mul_sum]

private lemma mass_fin_eq (j : Fin (c.r + 1)) :
    mass c (j : ℕ) = c.m j.succ - c.m j.castSucc := by
  have hjlt := j.isLt
  have ht : times c (j : ℕ) = c.m j.succ := by
    rw [times, dif_pos (by omega)]
    rfl
  unfold mass
  rw [ht]
  by_cases hj0 : (j : ℕ) = 0
  · rw [if_pos hj0]
    have hzero : j.castSucc = (0 : Fin (c.r + 2)) := by
      apply Fin.ext
      exact hj0
    rw [hzero, c.first]
  · rw [if_neg hj0]
    have htprev : times c ((j : ℕ) - 1) = c.m j.castSucc := by
      rw [times, dif_pos (by omega)]
      congr 1
      apply Fin.ext
      change (j : ℕ) - 1 + 1 = (j : ℕ)
      omega
    rw [htprev]

private def meetRatio (Q : ℕ → Mat k) (j : Fin (c.r + 1)) (z : World c k) : ℝ :=
  (∫ α, ∫ α',
      Real.exp (start c Q (∑ m : Fin c.r, z.2 (m, c.ancestor α (m + 1)))) *
        Real.exp (start c Q (∑ m : Fin c.r, z.2 (m, c.ancestor α' (m + 1)))) *
          (if c.meet α α' = j then 1 else 0)
      ∂(c.leafLaw z.1 : Measure c.Leaf) ∂(c.leafLaw z.1 : Measure c.Leaf)) /
    (∫ α, Real.exp (start c Q (∑ m : Fin c.r,
      z.2 (m, c.ancestor α (m + 1)))) ∂(c.leafLaw z.1 : Measure c.Leaf)) ^ 2

private lemma meetRatio_mean (C : CascadeRecursion) (hc : 1 ≤ c.r)
    (Q : ℕ → Mat k) (j : Fin (c.r + 1)) :
    (∫ z, meetRatio c Q j z ∂worldLaw c Q) =
      c.m j.succ - c.m j.castSucc := by
  letI : ∀ m : Fin c.r, IsProbabilityMeasure (gauss (Q m)) :=
    fun m => by
      unfold gauss
      infer_instance
  have hcont :
      Continuous (fun w : Fin c.r → Vec k => start c Q (∑ m : Fin c.r, w m)) :=
    (start_moderate c Q).1.comp (by fun_prop)
  have h := (C c hc (fun _ : Fin c.r => Vec k)
    (fun m => gauss (Q m))
    (fun w => start c Q (∑ m : Fin c.r, w m))
    hcont.measurable
    (fun b hb => path_moderate_exp_integrable c hc Q (start_moderate c Q) b hb)
    (worldLaw c Q) rfl).2 j
  simpa only [meetRatio, marksAt] using h

open Classical in
private lemma boost_coe {S : Type} [MeasurableSpace S] [Nonempty S]
    (μ : Measure S) (h : S → ℝ) :
    (boost μ h : Measure S) =
      if IsProbabilityMeasure (μ.tilted h) then μ.tilted h
      else Measure.dirac (Classical.arbitrary S) := by
  classical
  change
    (if hp : IsProbabilityMeasure (μ.tilted h) then
      (⟨μ.tilted h, hp⟩ : {ν : Measure S // IsProbabilityMeasure ν})
    else
      ⟨Measure.dirac (Classical.arbitrary S), inferInstance⟩).val = _
  by_cases hp : IsProbabilityMeasure (μ.tilted h)
  · rw [dif_pos hp, if_pos hp]
  · rw [dif_neg hp, if_neg hp]

private lemma leafBase_neZero (e : FiniteLevels.Env) :
    NeZero (leafBase (k := k) c e) := by
  classical
  refine ⟨fun h => ?_⟩
  let i : Fin k := Classical.choice inferInstance
  have hrect := congrArg
    (fun μ : Measure (Joint c k) => μ (Set.univ ×ˢ ({i} : Set (Fin k)))) h
  simpa [leafBase, Measure.prod_prod] using hrect

private lemma gibbsAt_eq_tilted (Q : ℕ → Mat k) (z : World c k)
    (hz : Integrable (fun α => Real.exp (start c Q (∑ m : Fin c.r,
      z.2 (m, c.ancestor α (m + 1))))) (c.leafLaw z.1 : Measure c.Leaf)) :
    (gibbsAt c Q z : Measure (Joint c k)) =
      (leafBase c z.1).tilted (ham c Q z.2) := by
  classical
  letI : NeZero (leafBase (k := k) c z.1) := leafBase_neZero c z.1
  have hp : IsProbabilityMeasure ((leafBase c z.1).tilted (ham c Q z.2)) :=
    isProbabilityMeasure_tilted (exp_ham_integrable c Q z hz)
  change (boost (leafBase c z.1) (ham c Q z.2) : Measure (Joint c k)) = _
  rw [boost_coe, if_pos hp]

private lemma gibbsAt_eq_withDensity (Q : ℕ → Mat k) (z : World c k)
    (hz : Integrable (fun α => Real.exp (start c Q (∑ m : Fin c.r,
      z.2 (m, c.ancestor α (m + 1))))) (c.leafLaw z.1 : Measure c.Leaf)) :
    (gibbsAt c Q z : Measure (Joint c k)) =
      (leafBase c z.1).withDensity (fun s =>
        ENNReal.ofReal (Real.exp (ham c Q z.2 s) /
          (∫ α, Real.exp
            (start c Q (∑ m : Fin c.r, z.2 (m, c.ancestor α (m + 1))))
            ∂(c.leafLaw z.1 : Measure c.Leaf)))) := by
  rw [gibbsAt_eq_tilted c Q z hz, Measure.tilted, partition_eq c Q z hz]

private lemma measurable_tilted_countable
    {X S : Type*} [MeasurableSpace X] [MeasurableSpace S]
    [Countable S] [MeasurableSingletonClass S]
    (μ : X → Measure S) (f : X → S → ℝ)
    (hμ : ∀ s, Measurable (fun x => μ x {s}))
    (hf : ∀ s, Measurable (fun x => f x s)) :
    Measurable (fun x => (μ x).tilted (f x)) := by
  classical
  let Z : X → ℝ := fun x =>
    (∑' a : S, ENNReal.ofReal (Real.exp (f x a)) * μ x {a}).toReal
  have hZ : Measurable Z := by
    exact ENNReal.measurable_toReal.comp
      (Measurable.tsum fun a =>
        (ENNReal.measurable_ofReal.comp ((hf a).exp)).mul (hμ a))
  have hZeq (x : X) :
      (∫ a, Real.exp (f x a) ∂μ x) = Z x := by
    change (∫ a, Real.exp (f x a) ∂μ x) =
      (∑' a : S, ENNReal.ofReal (Real.exp (f x a)) * μ x {a}).toReal
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun a => (Real.exp_pos (f x a)).le)
      (measurable_of_countable _).aestronglyMeasurable]
    congr 1
    first
    | rw [lintegral_countable]
    | rw [lintegral_countable']
    all_goals simp only [mul_comm]
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have heq :
      (fun x => ((μ x).tilted (f x)) s) =
        (fun x => ∑' a : S,
          if a ∈ s then
            ENNReal.ofReal (Real.exp (f x a) / Z x) * μ x {a}
          else 0) := by
    funext x
    calc
      ((μ x).tilted (f x)) s =
          ∫⁻ a in s, ENNReal.ofReal (Real.exp (f x a) / Z x) ∂μ x := by
        rw [Measure.tilted, withDensity_apply _ hs, hZeq]
      _ = ∫⁻ a, s.indicator
          (fun a => ENNReal.ofReal (Real.exp (f x a) / Z x)) a ∂μ x := by
        rw [lintegral_indicator hs]
      _ = ∑' a : S,
          if a ∈ s then
            ENNReal.ofReal (Real.exp (f x a) / Z x) * μ x {a}
          else 0 := by
        first
        | rw [lintegral_countable]
        | rw [lintegral_countable']
        apply tsum_congr
        intro a
        by_cases ha : a ∈ s <;> simp [ha, mul_comm]
  rw [heq]
  refine Measurable.tsum fun a => ?_
  by_cases ha : a ∈ s
  · simp only [ha, if_true]
    exact (ENNReal.measurable_ofReal.comp (((hf a).exp).div hZ)).mul (hμ a)
  · simp only [ha, if_false]
    exact measurable_const

private lemma gibbsAt_measurable (Q : ℕ → Mat k) :
    Measurable (gibbsAt c Q) := by
  classical
  have hbase (s : Joint c k) :
      Measurable (fun z : World c k => leafBase c z.1 {s}) := by
    have hrect : ({s} : Set (Joint c k)) =
        ({s.1} : Set c.Leaf) ×ˢ ({s.2} : Set (Fin k)) := by
      ext t
      simp only [Set.mem_singleton_iff, Set.mem_prod, Prod.ext_iff]
    have heq :
        (fun z : World c k => leafBase c z.1 {s}) =
          (fun z => (c.leafLaw z.1 : Measure c.Leaf) {s.1}) := by
      funext z
      change ((c.leafLaw z.1 : Measure c.Leaf).prod Measure.count) {s} =
        (c.leafLaw z.1 : Measure c.Leaf) {s.1}
      rw [hrect, Measure.prod_prod]
      simp
    rw [heq]
    exact (Measure.measurable_coe (measurableSet_singleton s.1)).comp
      ((measurable_subtype_coe.comp c.measurable_leafLaw).comp measurable_fst)
  have hham (s : Joint c k) :
      Measurable (fun z : World c k => ham c Q z.2 s) := by
    change Measurable (fun z : World c k =>
      (∑ m : Fin c.r, z.2 (m, c.ancestor s.1 (m + 1)) s.2) -
        tot Q c.r s.2 s.2 / 2)
    refine (Finset.measurable_sum _ fun m _ => ?_).sub measurable_const
    exact (stateCoord s.2).continuous.measurable.comp
      ((measurable_pi_apply (m, c.ancestor s.1 (m + 1))).comp measurable_snd)
  let M : World c k → Measure (Joint c k) :=
    fun z => (leafBase c z.1).tilted (ham c Q z.2)
  have hM : Measurable M :=
    measurable_tilted_countable
      (fun z : World c k => leafBase c z.1)
      (fun z => ham c Q z.2) hbase hham
  have hset : MeasurableSet {z | IsProbabilityMeasure (M z)} :=
    hM ProbabilityMeasure.measurableSet_isProbabilityMeasure
  have hval :
      (fun z => (gibbsAt c Q z : Measure (Joint c k))) =
        (fun z => if IsProbabilityMeasure (M z) then M z
          else Measure.dirac (Classical.arbitrary (Joint c k))) := by
    funext z
    dsimp only [M]
    exact boost_coe (leafBase c z.1) (ham c Q z.2)
  have hv : Measurable (fun z => (gibbsAt c Q z : Measure (Joint c k))) := by
    rw [hval]
    exact hM.ite hset measurable_const
  first
  | exact hv.subtype_mk
  | exact hv.subtype_mk _
  | exact measurable_subtype_coe_iff.mp hv

private lemma leafBase_integral_mul (Q : ℕ → Mat k) (z : World c k)
    (hz : Integrable (fun α => Real.exp (start c Q (∑ m : Fin c.r,
      z.2 (m, c.ancestor α (m + 1))))) (c.leafLaw z.1 : Measure c.Leaf))
    (g : c.Leaf → ℝ) (C : ℝ) (hg : ∀ α, ‖g α‖ ≤ C) :
    (∫ s : Joint c k, Real.exp (ham c Q z.2 s) * g s.1 ∂leafBase c z.1) =
      ∫ α, Real.exp (start c Q (∑ m : Fin c.r,
        z.2 (m, c.ancestor α (m + 1)))) * g α
        ∂(c.leafLaw z.1 : Measure c.Leaf) := by
  have hint :
      Integrable (fun s : Joint c k => Real.exp (ham c Q z.2 s) * g s.1)
        (leafBase c z.1) := by
    refine ((exp_ham_integrable c Q z hz).const_mul C).mono'
      (measurable_of_countable _).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun s => ?_
    calc
      ‖Real.exp (ham c Q z.2 s) * g s.1‖ =
          Real.exp (ham c Q z.2 s) * ‖g s.1‖ := by
        rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      _ ≤ Real.exp (ham c Q z.2 s) * C :=
        mul_le_mul_of_nonneg_left (hg s.1) (Real.exp_pos _).le
      _ = C * Real.exp (ham c Q z.2 s) := mul_comm _ _
  change
    (∫ s : Joint c k, Real.exp (ham c Q z.2 s) * g s.1
      ∂((c.leafLaw z.1 : Measure c.Leaf).prod Measure.count)) = _
  rw [integral_prod _ hint]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun α => ?_
  calc
    (∫ i : Fin k, Real.exp (ham c Q z.2 (α, i)) * g α ∂Measure.count) =
        ∑ i : Fin k, Real.exp (ham c Q z.2 (α, i)) * g α := by
      simp [integral_fintype]
    _ = (∑ i : Fin k, Real.exp (ham c Q z.2 (α, i))) * g α := by
      rw [Finset.sum_mul]
    _ = Real.exp (start c Q (∑ m : Fin c.r,
        z.2 (m, c.ancestor α (m + 1)))) * g α := by
      rw [exp_start_eq_sum]
      simp only [ham, field, sum_vec_apply]

private lemma normalized_density_pair
    {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    (μ : Measure S) [SFinite μ]
    (f : S → ℝ) (hf : Integrable f μ) (hf0 : ∀ s, 0 ≤ f s)
    (ν : ProbabilityMeasure S)
    (hν : (ν : Measure S) =
      μ.withDensity (fun s => ENNReal.ofReal (f s / (∫ t, f t ∂μ))))
    (p : S → S → Prop) [DecidableRel p] :
    ((ν : Measure S).prod (ν : Measure S)).real {t | p t.1 t.2} =
      (∫ s, f s * (∫ t, f t * (if p s t then 1 else 0) ∂μ) ∂μ) /
        (∫ s, f s ∂μ) ^ 2 := by
  let Z : ℝ := ∫ s, f s ∂μ
  have hZ0 : 0 ≤ Z := integral_nonneg hf0
  have htransfer (g : S → ℝ) :
      (∫ s, g s ∂(ν : Measure S)) = ∫ s, (f s / Z) * g s ∂μ := by
    rw [hν]
    have hdmeas : Measurable (fun s => ENNReal.ofReal (f s / Z)) :=
      measurable_of_countable _
    have hdlt : ∀ᵐ s ∂μ, ENNReal.ofReal (f s / Z) < ⊤ :=
      Filter.Eventually.of_forall fun s => by simp
    have hdto (s : S) :
        (ENNReal.ofReal (f s / Z)).toReal = f s / Z :=
      ENNReal.toReal_ofReal (div_nonneg (hf0 s) hZ0)
    have hchange :
        (∫ s, g s ∂μ.withDensity (fun s => ENNReal.ofReal (f s / Z))) =
          ∫ s, (ENNReal.ofReal (f s / Z)).toReal • g s ∂μ := by
      apply integral_withDensity_eq_integral_toReal_smul hdmeas
      all_goals
        first
        | exact hdlt
        | exact Filter.Eventually.of_forall (fun s => by simp)
        | intro s; simp
    simpa only [hdto, smul_eq_mul] using hchange
  let χ : S × S → ℝ := fun t => if p t.1 t.2 then 1 else 0
  have hχint :
      Integrable χ ((ν : Measure S).prod (ν : Measure S)) := by
    refine Integrable.of_bound
      (measurable_of_countable χ).aestronglyMeasurable 1 ?_
    refine Filter.Eventually.of_forall fun t => ?_
    dsimp only [χ]
    split_ifs <;> norm_num
  have hA : MeasurableSet {t : S × S | p t.1 t.2} :=
    (Set.to_countable _).measurableSet
  have hinner (s : S) :
      (∫ t, (if p s t then 1 else 0 : ℝ) ∂(ν : Measure S)) =
        (∫ t, f t * (if p s t then 1 else 0) ∂μ) / Z := by
    rw [htransfer]
    calc
      (∫ t, (f t / Z) * (if p s t then 1 else 0) ∂μ) =
          ∫ t, (f t * (if p s t then 1 else 0)) / Z ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun t => by ring
      _ = _ := integral_div _ _
  calc
    ((ν : Measure S).prod (ν : Measure S)).real {t | p t.1 t.2} =
        ∫ t, χ t ∂((ν : Measure S).prod (ν : Measure S)) := by
      symm
      simpa [χ, Set.indicator] using
        (integral_indicator_one
          (μ := (ν : Measure S).prod (ν : Measure S)) hA)
    _ = ∫ s, ∫ t, (if p s t then 1 else 0 : ℝ)
        ∂(ν : Measure S) ∂(ν : Measure S) :=
      integral_prod _ hχint
    _ = ∫ s, (f s / Z) *
        ((∫ t, f t * (if p s t then 1 else 0) ∂μ) / Z) ∂μ := by
      rw [htransfer]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun s =>
        congrArg (fun a : ℝ => (f s / Z) * a) (hinner s)
    _ = ∫ s, (f s * (∫ t, f t * (if p s t then 1 else 0) ∂μ)) / Z ^ 2
        ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun s => by ring
    _ = (∫ s, f s * (∫ t, f t * (if p s t then 1 else 0) ∂μ) ∂μ) /
        (∫ s, f s ∂μ) ^ 2 :=
      integral_div _ _

private lemma normalized_prod_meet (Q : ℕ → Mat k) (j : Fin (c.r + 1))
    (z : World c k) (ν : ProbabilityMeasure (Joint c k))
    (hz : Integrable (fun α => Real.exp (start c Q (∑ m : Fin c.r,
      z.2 (m, c.ancestor α (m + 1))))) (c.leafLaw z.1 : Measure c.Leaf))
    (hν : (ν : Measure (Joint c k)) =
      (leafBase c z.1).withDensity (fun s =>
        ENNReal.ofReal (Real.exp (ham c Q z.2 s) /
          (∫ α, Real.exp
            (start c Q (∑ m : Fin c.r, z.2 (m, c.ancestor α (m + 1))))
            ∂(c.leafLaw z.1 : Measure c.Leaf))))) :
    ((ν : Measure (Joint c k)).prod (ν : Measure (Joint c k))).real
      {t | (c.meet t.1.1 t.2.1 : ℕ) = (j : ℕ)} =
        meetRatio c Q j z := by
  classical
  letI : SFinite (leafBase (k := k) c z.1) := by
    unfold leafBase
    infer_instance
  let μ : Measure c.Leaf := (c.leafLaw z.1 : Measure c.Leaf)
  let W : c.Leaf → ℝ := fun α =>
    Real.exp (start c Q (∑ m : Fin c.r, z.2 (m, c.ancestor α (m + 1))))
  let g : c.Leaf → ℝ := fun α =>
    ∫ β, W β * (if c.meet α β = j then 1 else 0) ∂μ
  have hWpos (α : c.Leaf) : 0 < W α := Real.exp_pos _
  have hmask (α β : c.Leaf) :
      ‖W β * (if c.meet α β = j then 1 else 0)‖ ≤ W β := by
    split_ifs
    · simp only [mul_one, Real.norm_eq_abs, abs_of_pos (hWpos β), le_refl]
    · simpa only [mul_zero, norm_zero] using (hWpos β).le
  have hgint (α : c.Leaf) :
      Integrable (fun β => W β * (if c.meet α β = j then 1 else 0)) μ := by
    exact hz.mono' (measurable_of_countable _).aestronglyMeasurable
      (Filter.Eventually.of_forall (hmask α))
  have hgBound (α : c.Leaf) : ‖g α‖ ≤ ∫ β, W β ∂μ := by
    calc
      ‖g α‖ ≤ ∫ β, ‖W β * (if c.meet α β = j then 1 else 0)‖ ∂μ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ β, W β ∂μ :=
        integral_mono_ae (hgint α).norm hz
          (Filter.Eventually.of_forall (hmask α))
  have hinner (s : Joint c k) :
      (∫ t : Joint c k, Real.exp (ham c Q z.2 t) *
        (if c.meet s.1 t.1 = j then 1 else 0) ∂leafBase c z.1) = g s.1 := by
    simpa only [g, W, μ] using
      (leafBase_integral_mul c Q z hz
        (fun β => if c.meet s.1 β = j then (1 : ℝ) else 0) 1
        (fun β => by split_ifs <;> norm_num))
  have hν' : (ν : Measure (Joint c k)) =
      (leafBase c z.1).withDensity (fun s =>
        ENNReal.ofReal (Real.exp (ham c Q z.2 s) /
          (∫ t : Joint c k, Real.exp (ham c Q z.2 t) ∂leafBase c z.1))) := by
    rw [partition_eq c Q z hz]
    exact hν
  have hset :
      {t : Joint c k × Joint c k |
        (c.meet t.1.1 t.2.1 : ℕ) = (j : ℕ)} =
      {t : Joint c k × Joint c k | c.meet t.1.1 t.2.1 = j} := by
    ext t
    simp only [Set.mem_setOf_eq, Fin.ext_iff]
  have hdensity := normalized_density_pair (leafBase c z.1)
    (fun s : Joint c k => Real.exp (ham c Q z.2 s))
    (exp_ham_integrable c Q z hz)
    (fun s => (Real.exp_pos (ham c Q z.2 s)).le)
    ν hν' (fun s t => c.meet s.1 t.1 = j)
  rw [hset, hdensity, partition_eq c Q z hz]
  unfold meetRatio
  apply congrArg (fun a : ℝ => a / (∫ α, W α ∂μ) ^ 2)
  change
    (∫ s : Joint c k, Real.exp (ham c Q z.2 s) *
      (∫ t : Joint c k, Real.exp (ham c Q z.2 t) *
        (if c.meet s.1 t.1 = j then 1 else 0) ∂leafBase c z.1)
      ∂leafBase c z.1) =
    ∫ α, ∫ β, W α * W β * (if c.meet α β = j then 1 else 0) ∂μ ∂μ
  calc
    (∫ s : Joint c k, Real.exp (ham c Q z.2 s) *
        (∫ t : Joint c k, Real.exp (ham c Q z.2 t) *
          (if c.meet s.1 t.1 = j then 1 else 0) ∂leafBase c z.1)
        ∂leafBase c z.1) =
        ∫ s : Joint c k, Real.exp (ham c Q z.2 s) * g s.1 ∂leafBase c z.1 := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun s =>
        congrArg (fun a : ℝ => Real.exp (ham c Q z.2 s) * a) (hinner s)
    _ = ∫ α, W α * g α ∂μ :=
      leafBase_integral_mul c Q z hz g (∫ β, W β ∂μ) hgBound
    _ = ∫ α, ∫ β, W α * W β * (if c.meet α β = j then 1 else 0) ∂μ ∂μ := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun α => ?_
      change W α * (∫ β, W β * (if c.meet α β = j then 1 else 0) ∂μ) = _
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun β => by ring

private lemma normalized_iid_meet (Q : ℕ → Mat k) (j : Fin (c.r + 1))
    (z : World c k) (ν : ProbabilityMeasure (Joint c k))
    (hz : Integrable (fun α => Real.exp (start c Q (∑ m : Fin c.r,
      z.2 (m, c.ancestor α (m + 1))))) (c.leafLaw z.1 : Measure c.Leaf))
    (hν : (ν : Measure (Joint c k)) =
      (leafBase c z.1).withDensity (fun s =>
        ENNReal.ofReal (Real.exp (ham c Q z.2 s) /
          (∫ α, Real.exp
            (start c Q (∑ m : Fin c.r, z.2 (m, c.ancestor α (m + 1))))
            ∂(c.leafLaw z.1 : Measure c.Leaf))))) :
    (Measure.infinitePi fun _ : ℕ => (ν : Measure (Joint c k))).real
      {s | (c.meet (s 0).1 (s 1).1 : ℕ) = (j : ℕ)} =
        meetRatio c Q j z := by
  let B : Set (Joint c k × Joint c k) :=
    {t | (c.meet t.1.1 t.2.1 : ℕ) = (j : ℕ)}
  have hB : MeasurableSet B := by
    change MeasurableSet
      ((fun t : Joint c k × Joint c k => (c.meet t.1.1 t.2.1 : ℕ)) ⁻¹'
        {(j : ℕ)})
    exact (measurable_of_countable _) (measurableSet_singleton _)
  have hm : Measurable (fun s : ℕ → Joint c k => (s 0, s 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hproj :
      (Measure.infinitePi fun _ : ℕ => (ν : Measure (Joint c k))).map
          (fun s => (s 0, s 1)) =
        (ν : Measure (Joint c k)).prod (ν : Measure (Joint c k)) :=
    Measure.infinitePi_map_eval_prod
      (P := fun _ : ℕ => (ν : Measure (Joint c k)))
      (i := 0) (j := 1) (by decide)
  calc
    (Measure.infinitePi fun _ : ℕ => (ν : Measure (Joint c k))).real
        {s | (c.meet (s 0).1 (s 1).1 : ℕ) = (j : ℕ)} =
        ((Measure.infinitePi fun _ : ℕ => (ν : Measure (Joint c k))).map
          (fun s => (s 0, s 1))).real B := by
      simp only [measureReal_def, Measure.map_apply hm hB] <;> rfl
    _ = ((ν : Measure (Joint c k)).prod (ν : Measure (Joint c k))).real B := by
      rw [hproj]
    _ = meetRatio c Q j z :=
      normalized_prod_meet c Q j z ν hz hν

private lemma replica_meet_eq_meanRatio (Q : ℕ → Mat k) (j : Fin (c.r + 1)) :
    (replicaLaw c Q).real {s | (c.meet (s 0).1 (s 1).1 : ℕ) = (j : ℕ)} =
      ∫ z, meetRatio c Q j z ∂worldLaw c Q := by
  let K : World c k → Measure (ℕ → Joint c k) :=
    fun z => Measure.infinitePi fun _ : ℕ =>
      (gibbsAt c Q z : Measure (Joint c k))
  have hK : Measurable K := measurable_iid (gibbsAt_measurable c Q)
  let A : Set (ℕ → Joint c k) :=
    {s | (c.meet (s 0).1 (s 1).1 : ℕ) = (j : ℕ)}
  have hA : MeasurableSet A := by
    have hpair : Measurable (fun s : ℕ → Joint c k => (s 0, s 1)) :=
      (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
    have hmeet : Measurable
        (fun t : Joint c k × Joint c k => (c.meet t.1.1 t.2.1 : ℕ)) :=
      measurable_of_countable _
    change MeasurableSet
      ((fun s : ℕ → Joint c k => (c.meet (s 0).1 (s 1).1 : ℕ)) ⁻¹'
        {(j : ℕ)})
    exact (hmeet.comp hpair) (measurableSet_singleton (j : ℕ))
  have hval : Measurable (fun z => K z A) :=
    (Measure.measurable_coe hA).comp hK
  change (replicaLaw c Q).real A = _
  calc
    (replicaLaw c Q).real A =
        (∫⁻ z, K z A ∂worldLaw c Q).toReal := by
      rw [measureReal_def, replicaLaw,
        Measure.bind_apply hA hK.aemeasurable]
    _ = ∫ z, (K z A).toReal ∂worldLaw c Q := by
      symm
      apply integral_toReal
      all_goals first
      | exact hval.aemeasurable
      | exact hval
      | exact Filter.Eventually.of_forall fun z => measure_ne_top (K z) A
      | exact Filter.Eventually.of_forall fun z => measure_lt_top (K z) A
    _ = ∫ z, meetRatio c Q j z ∂worldLaw c Q := by
      apply integral_congr_ae
      filter_upwards [(leafLog_integrable c (Q := Q) (start_moderate c Q)).2]
        with z hz
      exact normalized_iid_meet c Q j z (gibbsAt c Q z) hz
        (gibbsAt_eq_withDensity c Q z hz)

private lemma replica_meet_fin (C : CascadeRecursion) (hc : 1 ≤ c.r)
    (Q : ℕ → Mat k) (j : Fin (c.r + 1)) :
    (replicaLaw c Q).real {s | (c.meet (s 0).1 (s 1).1 : ℕ) = (j : ℕ)} =
      c.m j.succ - c.m j.castSucc := by
  calc
    (replicaLaw c Q).real {s | (c.meet (s 0).1 (s 1).1 : ℕ) = (j : ℕ)} =
        ∫ z, meetRatio c Q j z ∂worldLaw c Q :=
      replica_meet_eq_meanRatio c Q j
    _ = c.m j.succ - c.m j.castSucc :=
      meetRatio_mean c C hc Q j

/-- The mass of the level `j` does not depend on the Hamiltonian. -/
theorem meet_prob (C : CascadeRecursion) (hc : 1 ≤ c.r) (Q : ℕ → Mat k) {j : ℕ} (hj : j ≤ c.r) :
    (replicaLaw c Q).real {s | (c.meet (s 0).1 (s 1).1 : ℕ) = j} = mass c j := by
  let j' : Fin (c.r + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  have h := replica_meet_fin c C hc Q j'
  rw [← mass_fin_eq c j'] at h
  exact h

end SpinGlass.Aff
