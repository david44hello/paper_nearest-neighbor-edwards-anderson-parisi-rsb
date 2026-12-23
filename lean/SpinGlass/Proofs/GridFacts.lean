-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimBounds
public import SpinGlass.Proofs.LimList
public import SpinGlass.Proofs.LimRefine
public import SpinGlass.Proofs.ExtPaths

/-! All statements of the theorem for step paths. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open Set Filter Topology
namespace SpinGlass
variable {k : ℕ} (ν : FiniteLaw k)

private lemma times₀_nonneg {L : ℕ} {a : ℕ → ℝ} (ha : Times₀ L a) :
    ∀ m ≤ L, 0 ≤ a m := by
  intro m
  induction m with
  | zero =>
      intro _
      exact ha.nonneg
  | succ m ih =>
      intro hm
      exact (ih (by omega)).trans (ha.inc m (by omega)).le

theorem grid_exists_min {l : Grid k} (hl : l.Valid) :
    ∃ h, ∀ h', ν.objective l h ≤ ν.objective l h' := by
  obtain ⟨h, hh⟩ := ν.exists_isMin
    (a := l.times) (L := l.length)
    (fun m hm => times₀_nonneg (Grid.times_spec hl) m (Nat.le_of_lt hm))
    (Grid.incs 0 l)
  refine ⟨h, fun h' => ?_⟩
  simpa only [ν.objective_eq] using hh h'

private lemma outer_self_trace (s : Vec k) :
    (outer s s).trace = ‖s‖ ^ 2 := by
  change (∑ i, s i * s i) = ‖s‖ ^ 2
  simpa only [pow_two] using (EuclideanSpace.real_norm_sq_eq s).symm

theorem second_trace_le : ν.second.trace ≤ ν.radius ^ 2 := by
  classical
  have hnorm (s : Vec k) (hs : s ∈ ν.supp) : ‖s‖ ≤ ν.radius := by
    change ‖s‖ ≤ ν.supp.sup' ν.nonempty (fun t => ‖t‖)
    exact Finset.le_sup' (fun t : Vec k => ‖t‖) hs
  have hsq (s : Vec k) (hs : s ∈ ν.supp) : ‖s‖ ^ 2 ≤ ν.radius ^ 2 := by
    have hR : 0 ≤ ν.radius := (norm_nonneg s).trans (hnorm s hs)
    have hp := mul_nonneg (sub_nonneg.mpr (hnorm s hs))
      (add_nonneg hR (norm_nonneg s))
    nlinarith
  have htrace :
      ν.second.trace = ∑ s ∈ ν.supp, ν.weight s * (outer s s).trace := by
    change (∑ i, (∑ s ∈ ν.supp, ν.weight s • outer s s) i i) =
      ∑ s ∈ ν.supp, ν.weight s * (∑ i, outer s s i i)
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  calc
    ν.second.trace = ∑ s ∈ ν.supp, ν.weight s * (outer s s).trace := htrace
    _ = ∑ s ∈ ν.supp, ν.weight s * ‖s‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [outer_self_trace]
    _ ≤ ∑ s ∈ ν.supp, ν.weight s * ν.radius ^ 2 := by
      apply Finset.sum_le_sum
      intro s hs
      exact mul_le_mul_of_nonneg_left (hsq s hs) (ν.pos s hs).le
    _ = ν.radius ^ 2 := by
      rw [← Finset.sum_mul, ν.total, one_mul]

private def gridField (l : Grid k) : Vec k → ℝ := by
  classical
  exact if hl : l.Valid then Classical.choose (grid_exists_min ν hl) else 0

private lemma gridField_min {l : Grid k} (hl : l.Valid) :
    ∀ h', ν.objective l (gridField ν l) ≤ ν.objective l h' := by
  classical
  simpa only [gridField, dif_pos hl] using
    (Classical.choose_spec (grid_exists_min ν hl))

private lemma gridField_isMin {l : Grid k} (hl : l.Valid) :
    ν.IsMin l.times (Grid.incs 0 l) l.length (gridField ν l) := by
  intro h'
  simpa only [ν.objective_eq] using gridField_min ν hl h'

private def gridSlope (l : Grid k) : Path k :=
  unitTime.indicator (fun s => ν.spinMoment l (gridField ν l) s)

private lemma gridSlope_eq {l : Grid k} (hl : l.Valid) {s : ℝ}
    (hs : s ∈ unitTime) :
    gridSlope ν l s =
      ν.mom l.times (Grid.incs 0 l) l.length (gridField ν l) (Grid.index l s) := by
  rw [gridSlope, Set.indicator_of_mem hs, ν.spinMoment_eq hl]

private lemma gridSlope_moment {l : Grid k} (hl : l.Valid) (h : Vec k → ℝ)
    (hh : ∀ h', ν.objective l h ≤ ν.objective l h') {s : ℝ}
    (hs : s ∈ unitTime) :
    gridSlope ν l s = ν.spinMoment l h s := by
  have hn : ∀ m < l.length, 0 ≤ l.times m :=
    fun m hm => times₀_nonneg (Grid.times_spec hl) m (Nat.le_of_lt hm)
  have hh' : ν.IsMin l.times (Grid.incs 0 l) l.length h := by
    intro g
    simpa only [ν.objective_eq] using hh g
  obtain ⟨c, hc⟩ := ν.isMin_unique hn (Grid.incs 0 l)
    hh' (gridField_isMin ν hl)
  have hm := (ν.shift_const hn (Grid.incs 0 l) hc).2
    (Grid.index l s) (Grid.index_le l s)
  rw [gridSlope_eq ν hl hs, ν.spinMoment_eq hl h s]
  exact hm

private lemma gridSlope_right (l : Grid k) {s : ℝ} (hs : s ∈ unitTime) :
    ContinuousWithinAt (gridSlope ν l) (Ici s) s := by
  have hlt : ∀ᶠ r in 𝓝[≥] s, r < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs.2)
  have hge : ∀ᶠ r in 𝓝[≥] s, s ≤ r :=
    self_mem_nhdsWithin
  have heq : ∀ᶠ r in 𝓝[≥] s, gridSlope ν l r = gridSlope ν l s := by
    filter_upwards [Grid.index_right l s, hlt, hge] with r hr hrlt hrge
    have hru : r ∈ unitTime := ⟨hs.1.trans hrge, hrlt⟩
    simp only [gridSlope, Set.indicator_of_mem hru, Set.indicator_of_mem hs,
      FiniteLaw.spinMoment, hr]
  change Tendsto (gridSlope ν l) (𝓝[≥] s) (𝓝 (gridSlope ν l s))
  have hconst : Tendsto (fun _ : ℝ => gridSlope ν l s)
      (𝓝[≥] s) (𝓝 (gridSlope ν l s)) := tendsto_const_nhds
  first
  | exact hconst.congr' (heq.mono fun _ h => h.symm)
  | exact hconst.congr' heq

private lemma matrix_zero_psd : (0 : Mat k).PosSemidef := by
  first
  | exact Matrix.PosSemidef.zero
  | exact Matrix.posSemidef_zero
  | constructor <;> simp

private lemma psd_diff_of_steps (M : ℕ → Mat k) {N : ℕ}
    (hM : ∀ j < N, (M (j + 1) - M j).PosSemidef) :
    ∀ i j, i ≤ j → j ≤ N → (M j - M i).PosSemidef := by
  intro i j
  induction j with
  | zero =>
      intro hij _
      have hi : i = 0 := by omega
      subst i
      simpa only [sub_self] using (matrix_zero_psd (k := k))
  | succ j ih =>
      intro hij hjN
      by_cases hi : i = j + 1
      · subst i
        simpa only [sub_self] using (matrix_zero_psd (k := k))
      · have hij' : i ≤ j := by omega
        have hjN' : j < N := by omega
        have hp := (hM j hjN').add (ih hij' (Nat.le_of_lt hjN'))
        convert hp using 1 <;> abel

private lemma gridSlope_ordered {l : Grid k} (hl : l.Valid) :
    OrderedPath (gridSlope ν l) ∧
      ∀ s ∈ unitTime, (ν.second - gridSlope ν l s).PosSemidef := by
  have ho := index_order ν (Grid.times_spec hl) (Grid.incs_psd hl)
    (gridField_isMin ν hl)
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro s hs
      simp only [gridSlope, Set.indicator_of_notMem hs]
    · intro s hs
      refine ⟨gridSlope_right ν l hs, ?_⟩
      rw [gridSlope_eq ν hl hs]
      exact (ho.1 (Grid.index l s) (Grid.index_le l s)).1
    · intro s hs r hr hsr
      rw [gridSlope_eq ν hl hr, gridSlope_eq ν hl hs]
      exact psd_diff_of_steps
        (fun j => ν.mom l.times (Grid.incs 0 l) l.length (gridField ν l) j)
        ho.2 (Grid.index l s) (Grid.index l r)
        (Grid.index_mono hl hsr) (Grid.index_le l r)
  · intro s hs
    rw [gridSlope_eq ν hl hs]
    exact (ho.1 (Grid.index l s) (Grid.index_le l s)).2

private lemma gridSlope_refines {l r : Grid k} (hl : l.Valid)
    (hr : Grid.Refines ν l r) : gridSlope ν r = gridSlope ν l := by
  have hh : ∀ h', ν.objective l (gridField ν r) ≤ ν.objective l h' := by
    intro h'
    simpa only [hr.objective] using gridField_min ν hr.valid h'
  funext s
  by_cases hs : s ∈ unitTime
  · calc
      gridSlope ν r s = ν.spinMoment r (gridField ν r) s :=
        gridSlope_moment ν hr.valid _ (gridField_min ν hr.valid) hs
      _ = ν.spinMoment l (gridField ν r) s := hr.moment _ s hs
      _ = gridSlope ν l s := (gridSlope_moment ν hl _ hh hs).symm
  · simp only [gridSlope, Set.indicator_of_notMem hs]

private lemma grid_stepValue_refines {l r : Grid k} (hr : Grid.Refines ν l r) :
    ν.stepValue r = ν.stepValue l := by
  simp only [FiniteLaw.stepValue, hr.last, hr.objective]

private lemma grid_same_times {l l' : Grid k}
    (ht : l.map Prod.fst = l'.map Prod.fst) :
    l.length = l'.length ∧ l.times = l'.times ∧ Grid.index l = Grid.index l' := by
  induction l generalizing l' with
  | nil =>
      cases l' with
      | nil => exact ⟨rfl, rfl, rfl⟩
      | cons p t => simp at ht
  | cons p t ih =>
      rcases p with ⟨a, q⟩
      cases l' with
      | nil => simp at ht
      | cons p' t' =>
          rcases p' with ⟨a', q'⟩
          have he : a = a' ∧ t.map Prod.fst = t'.map Prod.fst := by
            simpa only [List.map_cons, List.cons.injEq] using ht
          obtain ⟨hL, ha, hi⟩ := ih he.2
          refine ⟨congrArg Nat.succ hL, ?_, ?_⟩
          · funext n
            cases n with
            | zero => exact he.1
            | succ n => exact congrFun ha n
          · funext s
            change (if s < a then 0 else Grid.index t s + 1) =
              (if s < a' then 0 else Grid.index t' s + 1)
            rw [he.1, hi]

private lemma grid_stepValue_eq (l : Grid k) :
    ν.stepValue l = ν.psi l.times (Grid.incs 0 l) l.length := by
  simp only [FiniteLaw.stepValue, FiniteLaw.psi, Grid.last_eq, ν.objective_eq]

private lemma grid_dot_self_nonneg (A : Mat k) : 0 ≤ dotM A A := by
  unfold dotM
  exact Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_self_nonneg (A i j)

private lemma grid_pair_self_nonneg (u : Path k) : 0 ≤ pair u u := by
  unfold pair
  exact integral_nonneg fun s => grid_dot_self_nonneg (u s)

private lemma grid_normTwo_sq (u : Path k) : normTwo u ^ 2 = pair u u := by
  exact Real.sq_sqrt (grid_pair_self_nonneg u)

private lemma grid_normTwo_nonneg (u : Path k) : 0 ≤ normTwo u := by
  exact Real.sqrt_nonneg _

private lemma grid_timeSum_nonneg {L : ℕ} {a : ℕ → ℝ} (ha : Times₀ L a)
    {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) : 0 ≤ timeSum a L u := by
  unfold timeSum
  refine Finset.sum_nonneg fun i hi => ?_
  exact mul_nonneg
    (sub_nonneg.mpr (ha.inc i (Finset.mem_range.mp hi)).le) (hu i)

private lemma grid_integral_zero {l : Grid k} (hl : l.Valid)
    (hz : l.times 0 = 0) (u : ℕ → ℝ) :
    (∫ s in unitTime, u (Grid.index l s)) =
      timeSum l.times l.length (fun i => u (i + 1)) := by
  simpa only [hz, zero_mul, zero_add, timeSum] using (Grid.step_integral hl u).2

private lemma grid_aligned_integral {l l' : Grid k}
    (hl : l.Valid) (hl' : l'.Valid)
    (ht : l.map Prod.fst = l'.map Prod.fst) (hz : l.times 0 = 0)
    (F : Mat k → Mat k → Mat k → ℝ) :
    (∫ s in unitTime,
      F (gridSlope ν l s) (gridSlope ν l' s) ((l'.path - l.path) s)) =
      timeSum l.times l.length (fun i =>
        F (ν.mom l.times (Grid.incs 0 l) l.length (gridField ν l) (i + 1))
          (ν.mom l.times (Grid.incs 0 l') l.length (gridField ν l') (i + 1))
          (dirAt (Grid.incs 0 l) (Grid.incs 0 l') i)) := by
  obtain ⟨hL, ha, hj⟩ := grid_same_times ht
  let u : ℕ → ℝ := fun j =>
    F (ν.mom l.times (Grid.incs 0 l) l.length (gridField ν l) j)
      (ν.mom l.times (Grid.incs 0 l') l.length (gridField ν l') j)
      (cum (Grid.incs 0 l') j - cum (Grid.incs 0 l) j)
  calc
    _ = ∫ s in unitTime, u (Grid.index l s) := by
      apply setIntegral_congr_fun (show MeasurableSet unitTime from measurableSet_Ico)
      intro s hs
      simp only [u, gridSlope_eq ν hl hs, gridSlope_eq ν hl' hs,
        Pi.sub_apply, Grid.path_eq l' hs, Grid.path_eq l hs, ← ha, ← hL, ← hj]
    _ = _ := by
      simpa only [u, dirAt] using (grid_integral_zero hl hz u)

private lemma grid_after_last_attained {t : ℝ} {p : Mat k} {l : Grid k}
    (hl : Grid.After t p l) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∃ s, s ∈ unitTime ∧ t ≤ s ∧ Grid.valueAt p l s = Grid.last p l := by
  induction l generalizing t p with
  | nil =>
      exact ⟨t, ⟨ht0, ht1⟩, le_rfl, rfl⟩
  | cons aq l ih =>
      rcases aq with ⟨a, q⟩
      rcases hl with ⟨hta, ha1, _, hrest⟩
      obtain ⟨s, hs, has, hv⟩ := ih hrest (ht0.trans hta.le) ha1
      refine ⟨s, hs, hta.le.trans has, ?_⟩
      change (if s < a then p else Grid.valueAt q l s) = Grid.last q l
      rw [if_neg (not_lt.mpr has)]
      exact hv

private lemma grid_last_trace_le {l : Grid k} (hl : l.Valid)
    {b : ℝ} (hb : TraceBound l.path b) : (Grid.last 0 l).trace ≤ b := by
  cases l with
  | nil =>
      have hs : (0 : ℝ) ∈ unitTime := ⟨le_rfl, zero_lt_one⟩
      simpa only [Grid.last, Grid.path, Set.indicator_of_mem hs, Grid.valueAt] using
        hb 0 hs
  | cons aq l =>
      rcases aq with ⟨a, q⟩
      rcases hl with ⟨ha0, ha1, _, hrest⟩
      obtain ⟨s, hs, has, hv⟩ := grid_after_last_attained hrest ha0 ha1
      have hp : Grid.path ((a, q) :: l) s =
          Grid.last 0 ((a, q) :: l) := by
        rw [Grid.path, Set.indicator_of_mem hs]
        change (if s < a then (0 : Mat k) else Grid.valueAt q l s) =
          Grid.last q l
        rw [if_neg (not_lt.mpr has)]
        exact hv
      have hbound := hb s hs
      change (Grid.path ((a, q) :: l) s).trace ≤ b at hbound
      rw [hp] at hbound
      exact hbound

private lemma grid_trace_cum (Q : ℕ → Mat k) (N : ℕ) :
    (cum Q N).trace = (1 / 2 : ℝ) * ∑ i ∈ Finset.range N, (Q i).trace := by
  change (∑ j, ((1 / 2 : ℝ) • ∑ i ∈ Finset.range N, Q i) j j) =
    (1 / 2 : ℝ) * ∑ i ∈ Finset.range N, ∑ j, Q i j j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

private lemma grid_incs_trace_le {l : Grid k} (hl : l.Valid)
    {b : ℝ} (hb : TraceBound l.path b) :
    ∑ i ∈ Finset.range l.length, (Grid.incs 0 l i).trace ≤ 2 * b := by
  have h := grid_last_trace_le hl hb
  rw [Grid.last_eq l, grid_trace_cum] at h
  linarith

private lemma grid_damp_two (R b : ℝ) : damp R (2 * b) = modulus R b := by
  unfold damp modulus
  congr 1
  · congr 1
    ring
  · ring

private lemma grid_le_of_sq_le {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) :
    x ≤ y := by
  by_contra hn
  have hlt : y < x := lt_of_not_ge hn
  have hp : 0 < (x - y) * (x + y) :=
    mul_pos (sub_pos.mpr hlt) (by linarith)
  nlinarith only [h, hp]

open scoped MatrixOrder in
private lemma grid_covariance_root :
    ∃ Z : Mat k, Z.PosSemidef ∧ Z * Z = ν.cov := by
  classical
  have houter (s : Vec k) : (outer s s).PosSemidef := by
    refine ⟨?_, ?_⟩
    · change (outer s s).conjTranspose = outer s s
      ext i j
      change star (s j * s i) = s i * s j
      simp only [star_trivial]
      ring
    · intro x
      change 0 ≤ ∑ i ∈ x.support, ∑ j ∈ x.support,
        star (x i) * outer s s i j * x j
      have he :
          (∑ i ∈ x.support, ∑ j ∈ x.support,
            star (x i) * outer s s i j * x j) =
            (∑ i ∈ x.support, x i * s i) ^ 2 := by
        simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        simp only [outer, Matrix.of_apply, star_trivial]
        ring
      rw [he]
      exact sq_nonneg _
  have hc (i : Fin k) :
      (∑ s ∈ ν.supp, ν.weight s * s i) = ν.centroid i := by
    simp [FiniteLaw.centroid]
  have hentry (i j : Fin k) :
      (∑ s ∈ ν.supp,
        ν.weight s * ((s i - ν.centroid i) * (s j - ν.centroid j))) =
        (∑ s ∈ ν.supp, ν.weight s * (s i * s j)) -
          ν.centroid i * ν.centroid j := by
    calc
      _ = (∑ s ∈ ν.supp, ν.weight s * (s i * s j)) -
          (∑ s ∈ ν.supp, ν.weight s * s i) * ν.centroid j -
          ν.centroid i * (∑ s ∈ ν.supp, ν.weight s * s j) +
          (∑ s ∈ ν.supp, ν.weight s) * (ν.centroid i * ν.centroid j) := by
        simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro s hs
        ring
      _ = _ := by
        rw [hc i, hc j, ν.total]
        ring
  have heq : ν.cov =
      ∑ s ∈ ν.supp,
        ν.weight s • outer (s - ν.centroid) (s - ν.centroid) := by
    ext i j
    simpa [FiniteLaw.cov, FiniteLaw.second, outer, Matrix.sum_apply,
      Matrix.smul_apply] using (hentry i j).symm
  have hcov : ν.cov.PosSemidef := by
    rw [heq]
    exact Matrix.posSemidef_sum ν.supp fun s hs =>
      (houter (s - ν.centroid)).smul (ν.pos s hs).le
  have hroot : (root ν.cov).PosSemidef := by
    apply Matrix.nonneg_iff_posSemidef.mp
    change 0 ≤ CFC.sqrt ν.cov
    first
    | exact CFC.sqrt_nonneg _
    | exact CFC.sqrt_nonneg
    | positivity
  have ht : (root ν.cov).transpose = root ν.cov := by
    have hh : (root ν.cov).conjTranspose = root ν.cov := hroot.isHermitian
    ext i j
    have hij := congrArg (fun A : Mat k => A i j) hh
    simpa only [Matrix.conjTranspose_apply, Matrix.transpose_apply, star_trivial] using hij
  refine ⟨root ν.cov, hroot, ?_⟩
  simpa only [ht] using (root_mul_transpose hcov)

private def gridPairFacts (l l' : Grid k) : Prop :=
  (0 ≤ ν.stepValue l' - ν.stepValue l -
      pair (gridSlope ν l) (l'.path - l.path) ∧
    ν.stepValue l' - ν.stepValue l -
        pair (gridSlope ν l) (l'.path - l.path) ≤
      ν.radius ^ 4 * normTwo (l'.path - l.path) ^ 2) ∧
  (normTwo (gridSlope ν l' - gridSlope ν l) ≤
    2 * ν.radius ^ 4 * normTwo (l'.path - l.path)) ∧
  (∀ b, TraceBound l.path b → TraceBound l'.path b →
    ∀ W : Mat k, W.PosSemidef → W * W = ν.cov →
      modulus ν.radius b * compressSq W (l'.path - l.path) ≤
        ν.stepValue l' - ν.stepValue l -
          pair (gridSlope ν l) (l'.path - l.path))

private lemma gridPairFacts_aligned {l l' : Grid k}
    (hl : l.Valid) (hl' : l'.Valid)
    (ht : l.map Prod.fst = l'.map Prod.fst) (hz : l.times 0 = 0) :
    gridPairFacts ν l l' := by
  obtain ⟨hL, ha, _⟩ := grid_same_times ht
  have hh₀ := gridField_isMin ν hl
  have hh₁ : ν.IsMin l.times (Grid.incs 0 l') l.length (gridField ν l') := by
    simpa only [ha, hL] using gridField_isMin ν hl'
  have hv₀ := grid_stepValue_eq ν l
  have hv₁ : ν.stepValue l' = ν.psi l.times (Grid.incs 0 l') l.length := by
    simpa only [ha, hL] using grid_stepValue_eq ν l'
  have hpair :
      pair (gridSlope ν l) (l'.path - l.path) =
        timeSum l.times l.length (fun i =>
          dotM (ν.mom l.times (Grid.incs 0 l) l.length (gridField ν l) (i + 1))
            (dirAt (Grid.incs 0 l) (Grid.incs 0 l') i)) := by
    exact grid_aligned_integral ν hl hl' ht hz (fun p _ d => dotM p d)
  have hnorm :
      normTwo (l'.path - l.path) ^ 2 =
        timeSum l.times l.length (fun i =>
          dotM (dirAt (Grid.incs 0 l) (Grid.incs 0 l') i)
            (dirAt (Grid.incs 0 l) (Grid.incs 0 l') i)) := by
    rw [grid_normTwo_sq]
    exact grid_aligned_integral ν hl hl' ht hz (fun _ _ d => dotM d d)
  have hmom :
      normTwo (gridSlope ν l' - gridSlope ν l) ^ 2 =
        timeSum l.times l.length (fun i =>
          dotM
            (ν.mom l.times (Grid.incs 0 l') l.length (gridField ν l') (i + 1) -
              ν.mom l.times (Grid.incs 0 l) l.length (gridField ν l) (i + 1))
            (ν.mom l.times (Grid.incs 0 l') l.length (gridField ν l') (i + 1) -
              ν.mom l.times (Grid.incs 0 l) l.length (gridField ν l) (i + 1))) := by
    rw [grid_normTwo_sq]
    exact grid_aligned_integral ν hl hl' ht hz (fun p p' _ => dotM (p' - p) (p' - p))
  have hcompress (W : Mat k) :
      compressSq W (l'.path - l.path) =
        timeSum l.times l.length (fun i =>
          dotM (W * dirAt (Grid.incs 0 l) (Grid.incs 0 l') i * W)
            (W * dirAt (Grid.incs 0 l) (Grid.incs 0 l') i * W)) := by
    exact grid_aligned_integral ν hl hl' ht hz
      (fun _ _ d => dotM (W * d * W) (W * d * W))
  unfold gridPairFacts
  refine ⟨?_, ?_, ?_⟩
  · let S₀ : ℝ := ∑ i ∈ Finset.range l.length, (Grid.incs 0 l i).trace
    let S₁ : ℝ := ∑ i ∈ Finset.range l.length, (Grid.incs 0 l' i).trace
    let B : ℝ := max 0 (max S₀ S₁)
    have hB : 0 ≤ B := le_max_left _ _
    have hB₀ : ∑ i ∈ Finset.range l.length, (Grid.incs 0 l i).trace ≤ B :=
      (le_max_left S₀ S₁).trans (le_max_right 0 (max S₀ S₁))
    have hB₁ : ∑ i ∈ Finset.range l.length, (Grid.incs 0 l' i).trace ≤ B :=
      (le_max_right S₀ S₁).trans (le_max_right 0 (max S₀ S₁))
    obtain ⟨Z, hZ, hZZ⟩ := grid_covariance_root ν
    have hbnd := index_bounds ν (Grid.times_spec hl)
      (Grid.incs_psd hl) (Grid.incs_psd hl') hZ hZZ hB₀ hB₁ hh₀
    have hdamp : 0 ≤ damp ν.radius B := by
      unfold damp
      positivity
    have hsum :
        0 ≤ timeSum l.times l.length (fun i =>
          dotM (Z * dirAt (Grid.incs 0 l) (Grid.incs 0 l') i * Z)
            (Z * dirAt (Grid.incs 0 l) (Grid.incs 0 l') i * Z)) :=
      grid_timeSum_nonneg (Grid.times_spec hl) (fun i =>
        grid_dot_self_nonneg (Z * dirAt (Grid.incs 0 l) (Grid.incs 0 l') i * Z))
    constructor
    · rw [hv₁, hv₀, hpair]
      exact (mul_nonneg hdamp hsum).trans hbnd.1
    · rw [hv₁, hv₀, hpair, hnorm]
      exact hbnd.2
  · apply grid_le_of_sq_le
      (mul_nonneg (by positivity) (grid_normTwo_nonneg (l'.path - l.path)))
    calc
      normTwo (gridSlope ν l' - gridSlope ν l) ^ 2 ≤
          (2 * ν.radius ^ 4) ^ 2 * normTwo (l'.path - l.path) ^ 2 := by
        rw [hmom, hnorm]
        exact index_slope ν (Grid.times_spec hl)
          (Grid.incs_psd hl) (Grid.incs_psd hl') hh₀ hh₁
      _ = (2 * ν.radius ^ 4 * normTwo (l'.path - l.path)) ^ 2 := by ring
  · intro b hb hb' W hW hWW
    have hB₀ := grid_incs_trace_le hl hb
    have hB₁ : ∑ i ∈ Finset.range l.length, (Grid.incs 0 l' i).trace ≤ 2 * b := by
      simpa only [hL] using grid_incs_trace_le hl' hb'
    have hbnd := (index_bounds ν (Grid.times_spec hl)
      (Grid.incs_psd hl) (Grid.incs_psd hl') hW hWW hB₀ hB₁ hh₀).1
    rw [hv₁, hv₀, hpair, hcompress W, ← grid_damp_two ν.radius b]
    exact hbnd

private lemma gridPairFacts_all {l l' : Grid k} (hl : l.Valid) (hl' : l'.Valid) :
    gridPairFacts ν l l' := by
  obtain ⟨r, r', hr, hr', ht, q, t, he⟩ := Grid.common_times ν hl hl'
  have hz : r.times 0 = 0 := by
    simp only [he, Grid.times]
  have h := gridPairFacts_aligned ν hr.valid hr'.valid ht hz
  simpa only [gridPairFacts, gridSlope_refines ν hl hr,
    gridSlope_refines ν hl' hr', grid_stepValue_refines ν hr,
    grid_stepValue_refines ν hr', hr.path, hr'.path] using h

private lemma gridSlope_estimates :
    (∀ l l' : Grid k, l.Valid → l'.Valid →
      0 ≤ ν.stepValue l' - ν.stepValue l -
        pair (gridSlope ν l) (l'.path - l.path) ∧
      ν.stepValue l' - ν.stepValue l -
          pair (gridSlope ν l) (l'.path - l.path) ≤
        ν.radius ^ 4 * normTwo (l'.path - l.path) ^ 2) ∧
    (∀ l l' : Grid k, l.Valid → l'.Valid →
      normTwo (gridSlope ν l' - gridSlope ν l) ≤
        2 * ν.radius ^ 4 * normTwo (l'.path - l.path)) ∧
    (∀ l l' : Grid k, l.Valid → l'.Valid →
      ∀ b, TraceBound l.path b → TraceBound l'.path b →
      ∀ W : Mat k, W.PosSemidef → W * W = ν.cov →
        modulus ν.radius b * compressSq W (l'.path - l.path) ≤
          ν.stepValue l' - ν.stepValue l -
            pair (gridSlope ν l) (l'.path - l.path)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro l l' hl hl'
    exact (gridPairFacts_all ν hl hl').1
  · intro l l' hl hl'
    exact (gridPairFacts_all ν hl hl').2.1
  · intro l l' hl hl'
    exact (gridPairFacts_all ν hl hl').2.2

/-- The slope at a step path: the second moment of the conditional mean at a minimizer. -/
theorem grid_facts : ∃ P : Grid k → Path k,
    (∀ l : Grid k, l.Valid → OrderedPath (P l) ∧ ∀ s ∈ unitTime, (ν.second - P l s).PosSemidef) ∧
    (∀ l : Grid k, l.Valid → ∀ h, (∀ h', ν.objective l h ≤ ν.objective l h') →
      ∀ s ∈ unitTime, P l s = ν.spinMoment l h s) ∧
    (∀ l l' : Grid k, l.Valid → l'.Valid →
      0 ≤ ν.stepValue l' - ν.stepValue l - pair (P l) (l'.path - l.path) ∧
      ν.stepValue l' - ν.stepValue l - pair (P l) (l'.path - l.path) ≤
        ν.radius ^ 4 * normTwo (l'.path - l.path) ^ 2) ∧
    (∀ l l' : Grid k, l.Valid → l'.Valid →
      normTwo (P l' - P l) ≤ 2 * ν.radius ^ 4 * normTwo (l'.path - l.path)) ∧
    (∀ l l' : Grid k, l.Valid → l'.Valid → ∀ b, TraceBound l.path b → TraceBound l'.path b →
      ∀ W : Mat k, W.PosSemidef → W * W = ν.cov →
        modulus ν.radius b * compressSq W (l'.path - l.path) ≤
          ν.stepValue l' - ν.stepValue l - pair (P l) (l'.path - l.path)) := by
  refine ⟨gridSlope ν, ?_, ?_, ?_⟩
  · intro l hl
    exact gridSlope_ordered ν hl
  · intro l hl h hh s hs
    exact gridSlope_moment ν hl h hh hs
  · exact gridSlope_estimates ν

end SpinGlass
