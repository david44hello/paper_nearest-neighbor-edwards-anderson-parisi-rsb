module

public import SpinGlass.Proofs.ExtPaths

/-! Step paths are dense. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open Set Filter Topology
namespace SpinGlass
variable {k : ℕ}

private lemma zero_posSemidef_mat : (0 : Mat k).PosSemidef := by
  first
  | exact Matrix.posSemidef_zero
  | exact Matrix.PosSemidef.zero
  | constructor <;> simp

private lemma valid_after_neg_one {l : Grid k} (hl : l.Valid) :
    Grid.After (-1) 0 l := by
  cases l with
  | nil => trivial
  | cons aq l =>
      rcases aq with ⟨a, q⟩
      rcases hl with ⟨ha0, ha1, hq, htail⟩
      refine ⟨?_, ha1, ?_, htail⟩
      · linarith
      · simpa only [sub_zero] using hq

private lemma valueAt_sub_start_pos {l : Grid k} {t : ℝ} {p : Mat k}
    (hl : Grid.After t p l) (s : ℝ) :
    (Grid.valueAt p l s - p).PosSemidef := by
  induction l generalizing t p with
  | nil =>
      simpa only [Grid.valueAt, sub_self] using
        (zero_posSemidef_mat (k := k))
  | cons aq l ih =>
      rcases aq with ⟨a, q⟩
      rcases hl with ⟨hta, ha1, hpq, htail⟩
      by_cases hs : s < a
      · simpa only [Grid.valueAt, if_pos hs, sub_self] using
          (zero_posSemidef_mat (k := k))
      · simpa only [Grid.valueAt, if_neg hs, sub_add_sub_cancel] using
          (ih htail).add hpq

private lemma valueAt_sub_pos_of_le {l : Grid k} {t : ℝ} {p : Mat k}
    (hl : Grid.After t p l) {s r : ℝ} (hsr : s ≤ r) :
    (Grid.valueAt p l r - Grid.valueAt p l s).PosSemidef := by
  induction l generalizing t p with
  | nil =>
      simpa only [Grid.valueAt, sub_self] using
        (zero_posSemidef_mat (k := k))
  | cons aq l ih =>
      rcases aq with ⟨a, q⟩
      rcases hl with ⟨hta, ha1, hpq, htail⟩
      by_cases hs : s < a
      · by_cases hr : r < a
        · simpa only [Grid.valueAt, if_pos hs, if_pos hr, sub_self] using
            (zero_posSemidef_mat (k := k))
        · simpa only [Grid.valueAt, if_pos hs, if_neg hr, sub_add_sub_cancel] using
            (valueAt_sub_start_pos htail r).add hpq
      · have hr : ¬ r < a := by
          intro hra
          exact hs (lt_of_le_of_lt hsr hra)
        simpa only [Grid.valueAt, if_neg hs, if_neg hr] using ih htail

private lemma valueAt_right_continuous (l : Grid k) (p : Mat k) (s : ℝ) :
    ContinuousWithinAt (Grid.valueAt p l) (Ici s) s := by
  induction l generalizing p with
  | nil =>
      simpa only [Grid.valueAt] using
        (continuousWithinAt_const :
          ContinuousWithinAt (fun _ : ℝ => p) (Ici s) s)
  | cons aq l ih =>
      rcases aq with ⟨a, q⟩
      change Tendsto (Grid.valueAt p ((a, q) :: l)) (𝓝[Ici s] s)
        (𝓝 (Grid.valueAt p ((a, q) :: l) s))
      by_cases hs : s < a
      · have hnear : ∀ᶠ x in 𝓝[Ici s] s, x < a :=
          (show ∀ᶠ x in 𝓝 s, x < a from Iio_mem_nhds hs).filter_mono
            nhdsWithin_le_nhds
        have ht : Tendsto (Grid.valueAt p ((a, q) :: l))
            (𝓝[Ici s] s) (𝓝 p) := by
          apply (tendsto_const_nhds :
            Tendsto (fun _ : ℝ => p) (𝓝[Ici s] s) (𝓝 p)).congr'
          filter_upwards [hnear] with x hx
          simp only [Grid.valueAt, if_pos hx]
        simpa only [Grid.valueAt, if_pos hs] using ht
      · have ht : Tendsto (Grid.valueAt p ((a, q) :: l))
            (𝓝[Ici s] s) (𝓝 (Grid.valueAt q l s)) := by
          apply (show Tendsto (Grid.valueAt q l) (𝓝[Ici s] s)
            (𝓝 (Grid.valueAt q l s)) from ih q).congr'
          filter_upwards [self_mem_nhdsWithin] with x hx
          have hxa : ¬ x < a := by
            intro hxa
            exact hs (lt_of_le_of_lt hx hxa)
          simp only [Grid.valueAt, if_neg hxa]
        simpa only [Grid.valueAt, if_neg hs] using ht

private lemma grid_path_ordered {l : Grid k} (hl : l.Valid) :
    OrderedPath l.path := by
  have hafter : Grid.After (-1) 0 l := valid_after_neg_one hl
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    simp [Grid.path, hs]
  · intro s hs
    refine ⟨?_, ?_⟩
    · have hright : ∀ᶠ x in 𝓝[Ici s] s, x < 1 :=
        (show ∀ᶠ x in 𝓝 s, x < 1 from Iio_mem_nhds hs.2).filter_mono
          nhdsWithin_le_nhds
      have hnear : ∀ᶠ x in 𝓝[Ici s] s, x ∈ unitTime := by
        filter_upwards [hright, self_mem_nhdsWithin] with x hx hxs
        exact ⟨hs.1.trans hxs, hx⟩
      have hc : Tendsto (Grid.valueAt (0 : Mat k) l) (𝓝[Ici s] s)
          (𝓝 (Grid.valueAt 0 l s)) :=
        valueAt_right_continuous l 0 s
      have ht : Tendsto l.path (𝓝[Ici s] s)
          (𝓝 (Grid.valueAt 0 l s)) := by
        apply hc.congr'
        filter_upwards [hnear] with x hx
        simp [Grid.path, hx]
      change Tendsto l.path (𝓝[Ici s] s) (𝓝 (l.path s))
      rw [show l.path s = Grid.valueAt 0 l s by simp [Grid.path, hs]]
      exact ht
    · simpa [Grid.path, hs] using valueAt_sub_start_pos hafter s
  · intro s hs r hr hsr
    simpa [Grid.path, hs, hr] using valueAt_sub_pos_of_le hafter hsr

private lemma const_integrableOn_unitTime (c : ℝ) :
    IntegrableOn (fun _ : ℝ => c) unitTime := by
  have hc : IntegrableOn (fun _ : ℝ => c) (Icc (0 : ℝ) 1)
      (volume : Measure ℝ) :=
    continuous_const.integrableOn_Icc
  exact hc.mono_set (by
    intro s hs
    exact ⟨hs.1, hs.2.le⟩)

private lemma valueAt_integrableOn (F : Mat k → ℝ) (l : Grid k) (p : Mat k) :
    IntegrableOn (fun s => F (Grid.valueAt p l s)) unitTime := by
  induction l generalizing p with
  | nil =>
      simpa only [Grid.valueAt] using const_integrableOn_unitTime (F p)
  | cons aq l ih =>
      rcases aq with ⟨a, q⟩
      have hp : Integrable (fun _ : ℝ => F p) (volume.restrict unitTime) :=
        const_integrableOn_unitTime (F p)
      have hq : Integrable (fun s => F (Grid.valueAt q l s))
          (volume.restrict unitTime) :=
        ih q
      have hp' : Integrable ((Iio a).indicator (fun _ : ℝ => F p))
          (volume.restrict unitTime) :=
        hp.indicator measurableSet_Iio
      have hq' : Integrable
          ((Iio a)ᶜ.indicator (fun s => F (Grid.valueAt q l s)))
          (volume.restrict unitTime) :=
        hq.indicator measurableSet_Iio.compl
      change Integrable (fun s => F (Grid.valueAt p ((a, q) :: l) s))
        (volume.restrict unitTime)
      apply (hp'.add hq').congr
      apply Filter.Eventually.of_forall
      intro s
      by_cases hs : s < a <;> simp [Grid.valueAt, hs]

private lemma grid_path_integrableOn (F : Mat k → ℝ) (l : Grid k) :
    IntegrableOn (fun s => F (l.path s)) unitTime := by
  have hv : Integrable (fun s => F (Grid.valueAt 0 l s))
      (volume.restrict unitTime) :=
    valueAt_integrableOn F l 0
  change Integrable (fun s => F (l.path s)) (volume.restrict unitTime)
  apply hv.congr
  filter_upwards
    [ae_restrict_mem (show MeasurableSet unitTime from measurableSet_Ico)] with s hs
  simp [Grid.path, hs]

theorem Grid.path_Q2 {l : Grid k} (hl : l.Valid) : Q2 l.path := by
  refine ⟨⟨grid_path_ordered hl, ?_⟩, ?_⟩
  · exact grid_path_integrableOn frob l
  · exact grid_path_integrableOn (fun A => dotM A A) l

private lemma zero_mem_unitTime : (0 : ℝ) ∈ unitTime :=
  ⟨le_rfl, zero_lt_one⟩

private def meshTime (N j : ℕ) : ℝ := (j : ℝ) / (N : ℝ)

private lemma meshTime_zero (N : ℕ) : meshTime N 0 = 0 := by
  simp [meshTime]

private lemma meshTime_lt {N i j : ℕ} (hN : 0 < N) (hij : i < j) :
    meshTime N i < meshTime N j := by
  unfold meshTime
  exact div_lt_div_of_pos_right (by exact_mod_cast hij) (by exact_mod_cast hN)

private lemma meshTime_mem {N j : ℕ} (hN : 0 < N) (hj : j < N) :
    meshTime N j ∈ unitTime := by
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hjR : (j : ℝ) < (N : ℝ) := by exact_mod_cast hj
  constructor
  · exact div_nonneg (Nat.cast_nonneg j) (Nat.cast_nonneg N)
  · change (j : ℝ) / (N : ℝ) < 1
    apply (div_lt_iff₀ hNR).2
    simpa only [one_mul] using hjR

private def meshList (q : Path k) (N j : ℕ) : ℕ → Grid k
  | 0 => []
  | m + 1 =>
      (meshTime N j, q (meshTime N j)) :: meshList q N (j + 1) m

private def uniformGrid (q : Path k) (n : ℕ) : Grid k :=
  (0, q 0) :: meshList q (n + 1) 1 n

private lemma meshList_after {q : Path k} (hq : OrderedPath q)
    {N j m : ℕ} (hN : 0 < N) (hjm : j + m ≤ N) {t : ℝ} {p : Mat k}
    (ht : ∀ i : ℕ, j ≤ i → i < j + m → t < meshTime N i)
    (hp : ∀ i : ℕ, j ≤ i → i < j + m →
      (q (meshTime N i) - p).PosSemidef) :
    Grid.After t p (meshList q N j m) := by
  induction m generalizing j t p with
  | zero => trivial
  | succ m ih =>
      have hjN : j < N := by omega
      have hjmem : meshTime N j ∈ unitTime := meshTime_mem hN hjN
      change t < meshTime N j ∧ meshTime N j < 1 ∧
        (q (meshTime N j) - p).PosSemidef ∧
        Grid.After (meshTime N j) (q (meshTime N j))
          (meshList q N (j + 1) m)
      refine ⟨ht j le_rfl (by omega), hjmem.2,
        hp j le_rfl (by omega), ?_⟩
      refine ih (j := j + 1) (t := meshTime N j)
        (p := q (meshTime N j)) (by omega) ?_ ?_
      · intro i hi hi'
        exact meshTime_lt hN (by omega)
      · intro i hi hi'
        exact hq.2.2 _ hjmem _ (meshTime_mem hN (by omega))
          (le_of_lt (meshTime_lt hN (by omega)))

private lemma uniformGrid_valid {q : Path k} (hq : OrderedPath q) (n : ℕ) :
    (uniformGrid q n).Valid := by
  change 0 ≤ (0 : ℝ) ∧ (0 : ℝ) < 1 ∧ (q 0).PosSemidef ∧
    Grid.After 0 (q 0) (meshList q (n + 1) 1 n)
  refine ⟨le_rfl, zero_lt_one, (hq.2.1 0 zero_mem_unitTime).2, ?_⟩
  refine meshList_after hq (N := n + 1) (j := 1) (m := n)
    (by omega) (by omega) ?_ ?_
  · intro i hi hi'
    have hlt : meshTime (n + 1) 0 < meshTime (n + 1) i :=
      meshTime_lt (by omega) (by omega)
    simpa only [meshTime_zero] using hlt
  · intro i hi hi'
    have hmem : meshTime (n + 1) i ∈ unitTime :=
      meshTime_mem (by omega) (by omega)
    exact hq.2.2 0 zero_mem_unitTime _ hmem hmem.1

private lemma mesh_value_bracket (q : Path k) {N j m : ℕ} {s : ℝ}
    (hlo : meshTime N j ≤ s) (hhi : s < meshTime N (j + m + 1)) :
    ∃ i : ℕ, j ≤ i ∧ i ≤ j + m ∧ meshTime N i ≤ s ∧
      s < meshTime N (i + 1) ∧
      Grid.valueAt (q (meshTime N j)) (meshList q N (j + 1) m) s =
        q (meshTime N i) := by
  induction m generalizing j with
  | zero =>
      refine ⟨j, le_rfl, by omega, hlo, ?_, ?_⟩
      · simpa only [Nat.add_zero] using hhi
      · rfl
  | succ m ih =>
      by_cases hs : s < meshTime N (j + 1)
      · refine ⟨j, le_rfl, by omega, hlo, hs, ?_⟩
        simp only [meshList, Grid.valueAt, if_pos hs]
      · have hlo' : meshTime N (j + 1) ≤ s := le_of_not_gt hs
        have hhi' : s < meshTime N ((j + 1) + m + 1) := by
          have he : (j + 1) + m + 1 = j + (m + 1) + 1 := by omega
          rw [he]
          exact hhi
        rcases ih (j := j + 1) hlo' hhi' with
          ⟨i, hij, him, his, hsi, hval⟩
        refine ⟨i, by omega, by omega, his, hsi, ?_⟩
        simpa only [meshList, Grid.valueAt, if_neg hs] using hval

private lemma uniformGrid_value (q : Path k) (n : ℕ) {s : ℝ}
    (hs : s ∈ unitTime) :
    ∃ i : ℕ, i < n + 1 ∧ meshTime (n + 1) i ≤ s ∧
      s < meshTime (n + 1) (i + 1) ∧
      (uniformGrid q n).path s = q (meshTime (n + 1) i) := by
  have hn0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have htop : meshTime (n + 1) (0 + n + 1) = 1 := by
    simpa only [Nat.zero_add, meshTime] using (div_self hn0)
  have hlo : meshTime (n + 1) 0 ≤ s := by
    simpa only [meshTime_zero] using hs.1
  have hhi : s < meshTime (n + 1) (0 + n + 1) := by
    rw [htop]
    exact hs.2
  rcases mesh_value_bracket q (N := n + 1) (j := 0) (m := n) hlo hhi with
    ⟨i, h0i, hin, his, hsi, hval⟩
  refine ⟨i, by omega, his, hsi, ?_⟩
  have hpath : (uniformGrid q n).path s =
      Grid.valueAt (q (meshTime (n + 1) 0))
        (meshList q (n + 1) (0 + 1) n) s := by
    have hs0 : ¬ s < 0 := not_lt.mpr hs.1
    simp only [Grid.path, Set.indicator_of_mem hs, uniformGrid,
      Grid.valueAt, if_neg hs0, meshTime_zero]
  exact hpath.trans hval

private lemma uniformGrid_trace {q : Path k} {b : ℝ}
    (hb : TraceBound q b) (n : ℕ) :
    TraceBound (uniformGrid q n).path b := by
  intro s hs
  rcases uniformGrid_value q n hs with ⟨i, hi, his, hsi, hval⟩
  rw [hval]
  exact hb _ (meshTime_mem (by omega) hi)

private lemma uniformGrid_sub_pos {q : Path k} (hq : OrderedPath q)
    (n : ℕ) {s : ℝ} (hs : s ∈ unitTime) :
    (q s - (uniformGrid q n).path s).PosSemidef := by
  rcases uniformGrid_value q n hs with ⟨i, hi, his, hsi, hval⟩
  rw [hval]
  exact hq.2.2 _ (meshTime_mem (by omega) hi) s hs his

private lemma dotM_self_nonneg_mat (A : Mat k) : 0 ≤ dotM A A := by
  unfold dotM
  exact Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_self_nonneg (A i j)

private lemma frob_nonneg_mat (A : Mat k) : 0 ≤ frob A := by
  exact Real.sqrt_nonneg _

private lemma frob_sq_mat (A : Mat k) : frob A ^ 2 = dotM A A := by
  exact Real.sq_sqrt (dotM_self_nonneg_mat A)

private lemma frob_sub_comm_mat (A B : Mat k) :
    frob (A - B) = frob (B - A) := by
  unfold frob dotM
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  change (A i j - B i j) * (A i j - B i j) =
    (B i j - A i j) * (B i j - A i j)
  ring

private lemma entry_sq_le_dotM_self (A : Mat k) (i j : Fin k) :
    A i j ^ 2 ≤ dotM A A := by
  have hinner :
      A i j * A i j ≤ ∑ b : Fin k, A i b * A i b :=
    Finset.single_le_sum
      (fun b _ => mul_self_nonneg (A i b)) (Finset.mem_univ j)
  have houter :
      (∑ b : Fin k, A i b * A i b) ≤ dotM A A := by
    unfold dotM
    exact Finset.single_le_sum
      (fun a _ => Finset.sum_nonneg fun b _ => mul_self_nonneg (A a b))
      (Finset.mem_univ i)
  simpa only [pow_two] using hinner.trans houter

private lemma entry_le_frob_mat (A : Mat k) (i j : Fin k) :
    A i j ≤ frob A := by
  have hsq : |A i j| ^ 2 ≤ frob A ^ 2 := by
    simpa only [sq_abs, frob_sq_mat] using entry_sq_le_dotM_self A i j
  have habs : |A i j| ≤ frob A :=
    (sq_le_sq₀ (abs_nonneg _) (frob_nonneg_mat A)).mp hsq
  exact (le_abs_self _).trans habs

private lemma trace_le_dim_mul_frob (A : Mat k) :
    A.trace ≤ (k : ℝ) * frob A := by
  calc
    A.trace = ∑ i : Fin k, A i i := rfl
    _ ≤ ∑ _i : Fin k, frob A :=
      Finset.sum_le_sum fun i _ => entry_le_frob_mat A i i
    _ = (k : ℝ) * frob A := by simp [nsmul_eq_mul]

private lemma intPath_sub_for_steps {u v : Path k}
    (hu : IntPath u) (hv : IntPath v) : IntPath (u - v) := by
  intro i j
  exact (hu i j).sub (hv i j)

private lemma dotM_self_aestronglyMeasurable {u : Path k} (hu : IntPath u) :
    AEStronglyMeasurable (fun s => dotM (u s) (u s))
      (volume.restrict unitTime) := by
  have hm : ∀ i j, AEStronglyMeasurable (fun s => u s i j)
      (volume.restrict unitTime) :=
    fun i j => (hu i j).aestronglyMeasurable
  unfold dotM
  first
  | exact Finset.aestronglyMeasurable_sum _ fun i _ =>
      Finset.aestronglyMeasurable_sum _ fun j _ =>
        (hm i j).mul (hm i j)
  | fun_prop

private lemma frob_aestronglyMeasurable {u : Path k} (hu : IntPath u) :
    AEStronglyMeasurable (fun s => frob (u s))
      (volume.restrict unitTime) := by
  unfold frob
  exact Real.continuous_sqrt.comp_aestronglyMeasurable
    (dotM_self_aestronglyMeasurable hu)

private lemma uniformGrid_frob_bound {q : Path k} (hq : OrderedPath q)
    (n : ℕ) {s : ℝ} (hs : s ∈ unitTime) :
    frob ((uniformGrid q n).path s - q s) ≤ (k : ℝ) * frob (q s) := by
  have hp : ((uniformGrid q n).path s).PosSemidef :=
    ((grid_path_ordered (uniformGrid_valid hq n)).2.1 s hs).2
  calc
    frob ((uniformGrid q n).path s - q s) =
        frob (q s - (uniformGrid q n).path s) :=
      frob_sub_comm_mat _ _
    _ ≤ (q s - (uniformGrid q n).path s).trace :=
      frob_le_trace_h4 (uniformGrid_sub_pos hq n hs)
    _ ≤ (q s).trace := by
      rw [Matrix.trace_sub]
      linarith [hp.trace_nonneg]
    _ ≤ (k : ℝ) * frob (q s) := trace_le_dim_mul_frob _

private lemma uniformGrid_frob_tendsto_of_continuousTrace
    {q : Path k} (hq : OrderedPath q) {s : ℝ} (hs : s ∈ unitTime)
    (hc : ContinuousWithinAt (fun t => (q t).trace) unitTime s) :
    Tendsto (fun n => frob ((uniformGrid q n).path s - q s))
      atTop (𝓝 0) := by
  classical
  choose i hi hlo hhi hval using
    (fun n : ℕ => uniformGrid_value q n hs)
  let t : ℕ → ℝ := fun n => meshTime (n + 1) (i n)
  have htmem : ∀ n, t n ∈ unitTime := by
    intro n
    exact meshTime_mem (by omega) (hi n)
  have hgap : ∀ n, s - t n ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := by
    intro n
    have hn := hhi n
    have hstep : meshTime (n + 1) (i n + 1) =
        t n + ((n + 1 : ℕ) : ℝ)⁻¹ := by
      simp only [t, meshTime, Nat.cast_add, Nat.cast_one, add_div, one_div]
    rw [hstep] at hn
    linarith
  have hN : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop := by
    have hbase : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop
    refine tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) ?_ hbase
    intro n
    exact_mod_cast (Nat.le_succ n)
  have hgap0 : Tendsto (fun n => s - t n) atTop (𝓝 (0 : ℝ)) :=
    squeeze_zero (fun n => sub_nonneg.mpr (hlo n)) hgap
      (tendsto_inv_atTop_zero.comp hN)
  have ht : Tendsto t atTop (𝓝 s) := by
    simpa only [sub_sub_cancel, sub_zero] using
      ((tendsto_const_nhds :
        Tendsto (fun _ : ℕ => s) atTop (𝓝 s)).sub hgap0)
  have htw : Tendsto t atTop (𝓝[unitTime] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall htmem⟩
  have htr : Tendsto (fun n => (q (t n)).trace) atTop
      (𝓝 ((q s).trace)) :=
    (show Tendsto (fun r => (q r).trace) (𝓝[unitTime] s)
      (𝓝 ((q s).trace)) from hc).comp htw
  have htrdiff :
      Tendsto (fun n => (q s).trace - (q (t n)).trace) atTop (𝓝 (0 : ℝ)) := by
    simpa only [sub_self] using
      ((tendsto_const_nhds :
        Tendsto (fun _ : ℕ => (q s).trace) atTop
          (𝓝 ((q s).trace))).sub htr)
  refine squeeze_zero (fun n => frob_nonneg_mat _) ?_ htrdiff
  intro n
  calc
    frob ((uniformGrid q n).path s - q s) =
        frob (q s - (uniformGrid q n).path s) :=
      frob_sub_comm_mat _ _
    _ ≤ (q s - (uniformGrid q n).path s).trace :=
      frob_le_trace_h4 (uniformGrid_sub_pos hq n hs)
    _ = (q s).trace - (q (t n)).trace := by
      rw [Matrix.trace_sub]
      exact congrArg (fun A : Mat k => (q s).trace - A.trace) (hval n)

private lemma uniformGrid_frob_ae_tendsto {q : Path k} (hq : OrderedPath q) :
    ∀ᵐ s ∂(volume.restrict unitTime),
      Tendsto (fun n => frob ((uniformGrid q n).path s - q s))
        atTop (𝓝 0) := by
  have hmono : MonotoneOn (fun s => (q s).trace) unitTime := by
    intro s hs t ht hst
    have hp := (hq.2.2 s hs t ht hst).trace_nonneg
    rw [Matrix.trace_sub] at hp
    exact sub_nonneg.mp hp
  have hcount := hmono.countable_not_continuousWithinAt
  have hzero :
      volume {s ∈ unitTime |
        ¬ContinuousWithinAt (fun t => (q t).trace) unitTime s} = 0 := by
    first
    | exact hcount.measure_zero volume
    | exact hcount.measure_zero
  have hgood : ∀ᵐ s ∂(volume : Measure ℝ),
      s ∉ {s ∈ unitTime |
        ¬ContinuousWithinAt (fun t => (q t).trace) unitTime s} := by
    rw [ae_iff]
    simpa only [Set.mem_setOf_eq, not_not] using hzero
  filter_upwards
    [ae_restrict_of_ae hgood,
      ae_restrict_mem (show MeasurableSet unitTime from measurableSet_Ico)]
    with s hnot hs
  apply uniformGrid_frob_tendsto_of_continuousTrace hq hs
  by_contra hc
  exact hnot ⟨hs, hc⟩

private lemma uniformGrid_convergence {q : Path k} (hq : Q1 q) :
    Tendsto (fun n => normOne ((uniformGrid q n).path - q)) atTop (𝓝 0) ∧
      (Q2 q →
        Tendsto (fun n => normTwo ((uniformGrid q n).path - q)) atTop (𝓝 0)) := by
  have hint : ∀ n, IntPath ((uniformGrid q n).path - q) := by
    intro n
    have hn : Q1 (uniformGrid q n).path :=
      (Grid.path_Q2 (uniformGrid_valid hq.1 n)).1
    exact intPath_sub_for_steps hn.int hq.int
  have hae := uniformGrid_frob_ae_tendsto hq.1
  have hL1 : Tendsto
      (fun n => ∫ s in unitTime, frob (((uniformGrid q n).path - q) s))
      atTop (𝓝 (0 : ℝ)) := by
    have hb : Integrable (fun s => (k : ℝ) * frob (q s))
        (volume.restrict unitTime) :=
      (show Integrable (fun s => frob (q s))
        (volume.restrict unitTime) from hq.2).const_mul _
    have hdom : ∀ n, ∀ᵐ s ∂(volume.restrict unitTime),
        ‖frob (((uniformGrid q n).path - q) s)‖ ≤
          (k : ℝ) * frob (q s) := by
      intro n
      filter_upwards
        [ae_restrict_mem (show MeasurableSet unitTime from measurableSet_Ico)]
        with s hs
      change ‖frob ((uniformGrid q n).path s - q s)‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (frob_nonneg_mat _)]
      exact uniformGrid_frob_bound hq.1 n hs
    have ht := tendsto_integral_of_dominated_convergence
      (μ := volume.restrict unitTime)
      (F := fun n s => frob (((uniformGrid q n).path - q) s))
      (f := fun _ : ℝ => (0 : ℝ))
      (fun s => (k : ℝ) * frob (q s))
      (fun n => frob_aestronglyMeasurable (hint n))
      hb hdom hae
    simpa only [integral_zero] using ht
  refine ⟨?_, ?_⟩
  · simpa only [normOne] using hL1
  · intro hq2
    have hb : Integrable (fun s => (k : ℝ) ^ 2 * dotM (q s) (q s))
        (volume.restrict unitTime) :=
      (show Integrable (fun s => dotM (q s) (q s))
        (volume.restrict unitTime) from hq2.2).const_mul _
    have hdom : ∀ n, ∀ᵐ s ∂(volume.restrict unitTime),
        ‖dotM (((uniformGrid q n).path - q) s)
          (((uniformGrid q n).path - q) s)‖ ≤
          (k : ℝ) ^ 2 * dotM (q s) (q s) := by
      intro n
      filter_upwards
        [ae_restrict_mem (show MeasurableSet unitTime from measurableSet_Ico)]
        with s hs
      change ‖dotM ((uniformGrid q n).path s - q s)
        ((uniformGrid q n).path s - q s)‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (dotM_self_nonneg_mat _)]
      have hpow :
          frob ((uniformGrid q n).path s - q s) ^ 2 ≤
            ((k : ℝ) * frob (q s)) ^ 2 :=
        (sq_le_sq₀ (frob_nonneg_mat _)
          (mul_nonneg (Nat.cast_nonneg k) (frob_nonneg_mat _))).2
            (uniformGrid_frob_bound hq.1 n hs)
      simpa only [mul_pow, frob_sq_mat] using hpow
    have hae2 : ∀ᵐ s ∂(volume.restrict unitTime),
        Tendsto
          (fun n => dotM (((uniformGrid q n).path - q) s)
            (((uniformGrid q n).path - q) s))
          atTop (𝓝 (0 : ℝ)) := by
      filter_upwards [hae] with s hs
      simpa only [frob_sq_mat, Pi.sub_apply,
        zero_pow (by decide : (2 : ℕ) ≠ 0)] using hs.pow 2
    have ht := tendsto_integral_of_dominated_convergence
      (μ := volume.restrict unitTime)
      (F := fun n s => dotM (((uniformGrid q n).path - q) s)
        (((uniformGrid q n).path - q) s))
      (f := fun _ : ℝ => (0 : ℝ))
      (fun s => (k : ℝ) ^ 2 * dotM (q s) (q s))
      (fun n => dotM_self_aestronglyMeasurable (hint n))
      hb hdom hae2
    have hpair : Tendsto
        (fun n => pair ((uniformGrid q n).path - q)
          ((uniformGrid q n).path - q))
        atTop (𝓝 (0 : ℝ)) := by
      simpa only [pair, integral_zero] using ht
    have hroot := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hpair
    simpa only [Function.comp_def, normTwo, Real.sqrt_zero] using hroot

private lemma steps_dense_aux {q : Path k} (hq : Q1 q) :
    ∃ l : ℕ → Grid k, (∀ n, (l n).Valid) ∧
      Tendsto (fun n => normOne ((l n).path - q)) atTop (𝓝 0) ∧
      (Q2 q → Tendsto (fun n => normTwo ((l n).path - q)) atTop (𝓝 0)) ∧
      ∀ b, TraceBound q b → ∀ n, TraceBound (l n).path b := by
  obtain ⟨hL1, hL2⟩ := uniformGrid_convergence hq
  refine ⟨uniformGrid q, uniformGrid_valid hq.1, hL1, hL2, ?_⟩
  intro b hb n
  exact uniformGrid_trace hb n

/-- Left end values on a uniform partition. -/
theorem steps_dense {q : Path k} (hq : Q1 q) : ∃ l : ℕ → Grid k, (∀ n, (l n).Valid) ∧
    Tendsto (fun n => normOne ((l n).path - q)) atTop (𝓝 0) ∧
    (Q2 q → Tendsto (fun n => normTwo ((l n).path - q)) atTop (𝓝 0)) ∧
    ∀ b, TraceBound q b → ∀ n, TraceBound (l n).path b := by
  exact steps_dense_aux hq

end SpinGlass
