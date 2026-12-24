module

public import SpinGlass.Proofs.ExtPaths
public import SpinGlass.Proofs.HopfHelly

/-! Limits of bounded ordered paths in the mean square. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open Set Filter Topology
namespace SpinGlass
variable {k : ℕ}

private lemma dotM_self_nonneg_local (A : Mat k) : 0 ≤ dotM A A := by
  unfold dotM
  exact Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_self_nonneg (A i j)

private lemma entry_sq_le_dotM_self_local (A : Mat k) (i j : Fin k) :
    (A i j) ^ 2 ≤ dotM A A := by
  classical
  unfold dotM
  calc
    (A i j) ^ 2 = A i j * A i j := pow_two _
    _ ≤ ∑ b, A i b * A i b :=
      Finset.single_le_sum
        (fun b _ => mul_self_nonneg (A i b)) (Finset.mem_univ j)
    _ ≤ ∑ a, ∑ b, A a b * A a b :=
      Finset.single_le_sum
        (fun a _ => Finset.sum_nonneg fun b _ => mul_self_nonneg (A a b))
        (Finset.mem_univ i)

private lemma matrix_eq_zero_of_dotM_self_eq_zero {A : Mat k}
    (hA : dotM A A = 0) : A = 0 := by
  classical
  ext i j
  change A i j = 0
  have hle : A i j * A i j ≤ dotM A A := by
    calc
      A i j * A i j ≤ ∑ b, A i b * A i b :=
        Finset.single_le_sum
          (fun b _ => mul_self_nonneg (A i b)) (Finset.mem_univ j)
      _ ≤ ∑ a, ∑ b, A a b * A a b :=
        Finset.single_le_sum
          (fun a _ => Finset.sum_nonneg fun b _ => mul_self_nonneg (A a b))
          (Finset.mem_univ i)
      _ = dotM A A := rfl
  have hprod : A i j * A i j = 0 :=
    le_antisymm (by simpa only [hA] using hle) (mul_self_nonneg _)
  rcases mul_eq_zero.mp hprod with hz | hz
  · exact hz
  · exact hz

private lemma normTwo_nonneg_local (v : Path k) : 0 ≤ normTwo v := by
  exact Real.sqrt_nonneg _

private lemma frob_le_trace_bound_local {A D : Mat k}
    (hA : A.PosSemidef) (hDA : (D - A).PosSemidef) :
    frob A ≤ D.trace := by
  have ht : 0 ≤ D.trace - A.trace := by
    simpa only [Matrix.trace_sub] using hDA.trace_nonneg
  exact (frob_le_trace_h4 hA).trans (sub_nonneg.mp ht)

private lemma dotM_self_le_trace_sq_local {A D : Mat k}
    (hA : A.PosSemidef) (hDA : (D - A).PosSemidef) :
    dotM A A ≤ D.trace ^ 2 := by
  have hle := frob_le_trace_bound_local hA hDA
  have hf : 0 ≤ frob A := Real.sqrt_nonneg _
  have hD : 0 ≤ D.trace := hf.trans hle
  have hprod : 0 ≤ (D.trace - frob A) * (D.trace + frob A) :=
    mul_nonneg (sub_nonneg.mpr hle) (add_nonneg hD hf)
  have hsq : frob A ^ 2 = dotM A A :=
    Real.sq_sqrt (dotM_self_nonneg_local A)
  nlinarith

private lemma dotM_sub_self_le_trace_bound_local {A B D : Mat k}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hDA : (D - A).PosSemidef) (hDB : (D - B).PosSemidef) :
    ‖dotM (A - B) (A - B)‖ ≤ 4 * D.trace ^ 2 := by
  classical
  rw [Real.norm_eq_abs, abs_of_nonneg (dotM_self_nonneg_local _)]
  have hAA := dotM_self_le_trace_sq_local hA hDA
  have hBB := dotM_self_le_trace_sq_local hB hDB
  have hsub :
      dotM (A - B) (A - B) ≤ 2 * dotM A A + 2 * dotM B B := by
    calc
      dotM (A - B) (A - B) ≤
          ∑ i : Fin k, ∑ j : Fin k,
            (2 * (A i j * A i j) + 2 * (B i j * B i j)) := by
        unfold dotM
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro j hj
        change (A i j - B i j) * (A i j - B i j) ≤
          2 * (A i j * A i j) + 2 * (B i j * B i j)
        nlinarith [sq_nonneg (A i j + B i j)]
      _ = 2 * dotM A A + 2 * dotM B B := by
        simp only [dotM, Finset.sum_add_distrib, Finset.mul_sum]
  linarith

private lemma sqPath_dotM_self_integrable {v : Path k} (hv : SqPath v) :
    Integrable (fun s => dotM (v s) (v s)) (volume.restrict unitTime) := by
  classical
  unfold dotM
  exact integrable_finset_sum _ fun i _ =>
    integrable_finset_sum _ fun j _ =>
      (hv i j).integrable_mul (hv i j)

private lemma sqPath_entry_square_integrable {v : Path k} (hv : SqPath v)
    (i j : Fin k) :
    Integrable (fun s => (v s i j) ^ 2) (volume.restrict unitTime) := by
  refine ((hv i j).integrable_mul (hv i j)).congr ?_
  exact Filter.Eventually.of_forall fun s => by
    change v s i j * v s i j = (v s i j) ^ 2
    exact (pow_two _).symm

private lemma integral_entry_sq_le_normTwo_sq_local {v : Path k} (hv : SqPath v)
    (i j : Fin k) :
    (∫ s in unitTime, (v s i j) ^ 2) ≤ normTwo v ^ 2 := by
  have hnonneg : 0 ≤ pair v v := by
    unfold pair
    exact integral_nonneg fun s => dotM_self_nonneg_local (v s)
  calc
    (∫ s in unitTime, (v s i j) ^ 2)
        ≤ ∫ s in unitTime, dotM (v s) (v s) :=
      integral_mono (sqPath_entry_square_integrable hv i j)
        (sqPath_dotM_self_integrable hv)
        (fun s => entry_sq_le_dotM_self_local (v s) i j)
    _ = normTwo v ^ 2 := (Real.sq_sqrt hnonneg).symm

private lemma entrywise_meanSquare_cauchy
    {u : ℕ → Path k} (hu : ∀ n, SqPath (u n))
    (hc : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      normTwo (u m - u n) < ε) :
    ∀ i j : Fin k, ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      (∫ s in unitTime, (u m s i j - u n s i j) ^ 2) < ε := by
  intro i j ε hε
  have hsqrt : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  obtain ⟨N, hN⟩ := hc (Real.sqrt ε) hsqrt
  refine ⟨N, ?_⟩
  intro m hm n hn
  have hlt := hN m hm n hn
  have hnonneg := normTwo_nonneg_local (u m - u n)
  have hprod :
      0 < (Real.sqrt ε - normTwo (u m - u n)) *
        (Real.sqrt ε + normTwo (u m - u n)) :=
    mul_pos (sub_pos.mpr hlt) (by linarith)
  have hsq : normTwo (u m - u n) ^ 2 < ε := by
    nlinarith [Real.sq_sqrt hε.le]
  exact lt_of_le_of_lt
    (integral_entry_sq_le_normTwo_sq_local ((hu m).sub (hu n)) i j) hsq

private lemma ae_eq_of_normTwo_sub_zero {p q : Path k}
    (hps : SqPath p) (hqs : SqPath q) (h : normTwo (p - q) = 0) :
    p =ᵐ[volume.restrict unitTime] q := by
  have hint := sqPath_dotM_self_integrable (hps.sub hqs)
  have hnonneg : 0 ≤ pair (p - q) (p - q) := by
    unfold pair
    exact integral_nonneg fun s => dotM_self_nonneg_local ((p - q) s)
  have hpair : pair (p - q) (p - q) = 0 := by
    calc
      pair (p - q) (p - q) = normTwo (p - q) ^ 2 :=
        (Real.sq_sqrt hnonneg).symm
      _ = 0 := by rw [h]; norm_num
  have hz : ∀ᵐ s ∂volume.restrict unitTime,
      dotM ((p - q) s) ((p - q) s) = 0 := by
    exact
      (integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun s =>
          dotM_self_nonneg_local ((p - q) s)) hint).mp hpair
  filter_upwards [hz] with s hs
  have hm : p s - q s = 0 :=
    matrix_eq_zero_of_dotM_self_eq_zero hs
  exact sub_eq_zero.mp hm

private lemma interval_point_of_ae_predicate {P : ℝ → Prop}
    (hae : ∀ᵐ t ∂volume.restrict unitTime, P t)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ t ∈ Ioo a b, P t := by
  classical
  have hglobal : ∀ᵐ t ∂volume, t ∈ unitTime → P t :=
    (ae_restrict_iff'
      (show MeasurableSet unitTime from measurableSet_Ico)).mp hae
  by_contra hnone
  have hnull : ∀ᵐ t ∂volume, t ∉ Ioo a b := by
    filter_upwards [hglobal] with t ht htab
    have hmem : t ∈ unitTime :=
      ⟨le_trans ha (le_of_lt htab.1), lt_of_lt_of_le htab.2 hb⟩
    exact hnone ⟨t, htab, ht hmem⟩
  have hmeasure : volume (Ioo a b) = 0 := by
    simpa only [not_not, Set.setOf_mem_eq] using (ae_iff.mp hnull)
  have hpos : 0 < volume (Ioo a b) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  exact (ne_of_gt hpos) hmeasure

private lemma interval_point_of_ae_eq {p q : Path k}
    (hae : p =ᵐ[volume.restrict unitTime] q)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ t ∈ Ioo a b, p t = q t := by
  exact interval_point_of_ae_predicate hae ha hab hb

private lemma ordered_upper_bound_of_ae_local {p : Path k}
    (hp : OrderedPath p) {D : Mat k}
    (hD : ∀ᵐ s ∂volume.restrict unitTime, (D - p s).PosSemidef) :
    ∀ s ∈ unitTime, (D - p s).PosSemidef := by
  intro s hs
  obtain ⟨r, hr, hrD⟩ :=
    interval_point_of_ae_predicate hD hs.1 hs.2 le_rfl
  have hrmem : r ∈ unitTime :=
    ⟨hs.1.trans hr.1.le, hr.2⟩
  have hsum := hrD.add (hp.2.2 s hs r hrmem hr.1.le)
  simpa only [sub_add_sub_cancel] using hsum

private lemma ordered_eq_of_ae_eq {p q : Path k}
    (hp : OrderedPath p) (hq : OrderedPath q)
    (hae : p =ᵐ[volume.restrict unitTime] q) : p = q := by
  classical
  funext s
  by_cases hs : s ∈ unitTime
  · have hgap (n : ℕ) :
        s < min 1 (s + 1 / ((n : ℝ) + 1)) := by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact lt_min hs.2 (by linarith)
    have hex (n : ℕ) :
        ∃ t ∈ Ioo s (min 1 (s + 1 / ((n : ℝ) + 1))), p t = q t :=
      interval_point_of_ae_eq hae hs.1 (hgap n) (min_le_left _ _)
    choose t ht heq using hex
    have hzero :
        Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hbound :
        Tendsto (fun n : ℕ => s + 1 / ((n : ℝ) + 1)) atTop (𝓝 s) := by
      simpa only [add_zero] using
        (tendsto_const_nhds.add hzero :
          Tendsto (fun n : ℕ => s + 1 / ((n : ℝ) + 1))
            atTop (𝓝 (s + 0)))
    have htlim : Tendsto t atTop (𝓝 s) := by
      apply tendsto_order.2
      constructor
      · intro a ha
        exact Filter.Eventually.of_forall fun n => lt_trans ha (ht n).1
      · intro b hb
        filter_upwards [(tendsto_order.1 hbound).2 b hb] with n hn
        exact lt_trans
          (lt_of_lt_of_le (ht n).2 (min_le_right _ _)) hn
    have htwithin : Tendsto t atTop (𝓝[Ici s] s) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨htlim, Filter.Eventually.of_forall fun n => (ht n).1.le⟩
    have hplim :
        Tendsto (fun n => p (t n)) atTop (𝓝 (p s)) := by
      exact Filter.Tendsto.comp
        (show Tendsto p (𝓝[Ici s] s) (𝓝 (p s)) from (hp.2.1 s hs).1)
        htwithin
    have hqlim :
        Tendsto (fun n => q (t n)) atTop (𝓝 (q s)) := by
      exact Filter.Tendsto.comp
        (show Tendsto q (𝓝[Ici s] s) (𝓝 (q s)) from (hq.2.1 s hs).1)
        htwithin
    have heqfun : (fun n => p (t n)) = (fun n => q (t n)) :=
      funext heq
    rw [heqfun] at hplim
    exact tendsto_nhds_unique hplim hqlim
  · rw [hp.1 s hs, hq.1 s hs]

private lemma meanSquare_tendsto_of_ae_of_domination
    {u : ℕ → Path k} {p : Path k}
    (hu : ∀ n, SqPath (u n)) (hp : SqPath p)
    {B : ℝ → ℝ} (hB : Integrable B (volume.restrict unitTime))
    (hdom : ∀ n, ∀ᵐ s ∂volume.restrict unitTime,
      ‖dotM ((u n - p) s) ((u n - p) s)‖ ≤ B s)
    (hae : ∀ᵐ s ∂volume.restrict unitTime,
      Tendsto (fun n => u n s) atTop (𝓝 (p s))) :
    Tendsto (fun n => normTwo (u n - p)) atTop (𝓝 0) := by
  have hdot : Continuous (fun A : Mat k => dotM A A) := by
    unfold dotM
    fun_prop
  have hzero : dotM (0 : Mat k) 0 = 0 := by
    simp [dotM]
  have hconv : ∀ᵐ s ∂volume.restrict unitTime,
      Tendsto (fun n => dotM ((u n - p) s) ((u n - p) s))
        atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hae] with s hs
    have hconst : Tendsto (fun _n : ℕ => p s) atTop (𝓝 (p s)) :=
      tendsto_const_nhds
    have hsub : Tendsto (fun n => u n s - p s) atTop (𝓝 (0 : Mat k)) := by
      have hsub' := hs.sub hconst
      rw [sub_self] at hsub'
      exact hsub'
    simpa only [Function.comp_def, Pi.sub_apply, hzero] using
      (hdot.tendsto (0 : Mat k)).comp hsub
  have hintlim : Tendsto
      (fun n => ∫ s in unitTime, dotM ((u n - p) s) ((u n - p) s))
      atTop (𝓝 (∫ _s in unitTime, (0 : ℝ))) :=
    tendsto_integral_of_dominated_convergence B
      (fun n => (sqPath_dotM_self_integrable ((hu n).sub hp)).aestronglyMeasurable)
      hB hdom hconv
  have hpairlim :
      Tendsto (fun n => pair (u n - p) (u n - p)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [pair, integral_zero] using hintlim
  simpa only [Function.comp_def, normTwo, Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hpairlim

private lemma meanSquare_tendsto_of_cauchy_subsequence
    {u : ℕ → Path k} {p : Path k}
    (hu : ∀ n, SqPath (u n)) (hp : SqPath p)
    (hc : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      normTwo (u m - u n) < ε)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : Tendsto (fun n => normTwo (u (φ n) - p)) atTop (𝓝 0)) :
    Tendsto (fun n => normTwo (u n - p)) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := hc (ε / 2) (half_pos hε)
  obtain ⟨R, hR⟩ :=
    (Metric.tendsto_atTop.mp hlim) (ε / 2) (half_pos hε)
  refine ⟨N, ?_⟩
  intro n hn
  have hidx : N ≤ φ (max R N) :=
    (le_max_right R N).trans (hφ.id_le (max R N))
  have hclose : normTwo (u (φ (max R N)) - p) < ε / 2 := by
    simpa only [Real.dist_eq, sub_zero,
      abs_of_nonneg (normTwo_nonneg_local _)] using
      hR (max R N) (le_max_left R N)
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (normTwo_nonneg_local _)]
  have hcauchy := hN n hn (φ (max R N)) hidx
  have htriangle :=
    normTwo_add_le_h4 (hu n) (hu (φ (max R N))) hp
  linarith

private lemma ordered_box_compact_local
    {D : Mat k} {p : ℕ → Path k}
    (hp : ∀ n, OrderedPath (p n))
    (hD : ∀ n, ∀ s ∈ unitTime, (D - p n s).PosSemidef) :
    ∃ (φ : ℕ → ℕ) (p' : Path k), StrictMono φ ∧ OrderedPath p' ∧
      (∀ s ∈ unitTime, (D - p' s).PosSemidef) ∧
      ∀ᵐ s ∂volume.restrict unitTime,
        Tendsto (fun n => p (φ n) s) atTop (𝓝 (p' s)) := box_compact hp hD

private lemma bounded_ordered_entrywise_cauchy_ae_limit_ae_bound
    {D : Mat k} {u : ℕ → Path k} (hu : ∀ n, OrderedPath (u n))
    (hD : ∀ n, ∀ s ∈ unitTime, (D - u n s).PosSemidef)
    (hc : ∀ i j : Fin k, ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      (∫ s in unitTime, (u m s i j - u n s i j) ^ 2) < ε) :
    ∃ p : Path k, OrderedPath p ∧
      (∀ᵐ s ∂volume.restrict unitTime, (D - p s).PosSemidef) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        (∀ᵐ s ∂volume.restrict unitTime,
          Tendsto (fun n => u (φ n) s) atTop (𝓝 (p s))) := by
  obtain ⟨φ, p, hφ, hp, hpD, hlim⟩ :=
    ordered_box_compact_local hu hD
  refine ⟨p, hp, ?_, φ, hφ, hlim⟩
  filter_upwards
    [ae_restrict_mem (show MeasurableSet unitTime from measurableSet_Ico)] with s hs
  exact hpD s hs

private lemma bounded_ordered_entrywise_cauchy_ae_limit
    {D : Mat k} {u : ℕ → Path k} (hu : ∀ n, OrderedPath (u n))
    (hD : ∀ n, ∀ s ∈ unitTime, (D - u n s).PosSemidef)
    (hc : ∀ i j : Fin k, ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      (∫ s in unitTime, (u m s i j - u n s i j) ^ 2) < ε) :
    ∃ p : Path k, OrderedPath p ∧
      (∀ s ∈ unitTime, (D - p s).PosSemidef) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        (∀ᵐ s ∂volume.restrict unitTime,
          Tendsto (fun n => u (φ n) s) atTop (𝓝 (p s))) := by
  obtain ⟨p, hp, hpD, φ, hφ, hae⟩ :=
    bounded_ordered_entrywise_cauchy_ae_limit_ae_bound hu hD hc
  exact ⟨p, hp, ordered_upper_bound_of_ae_local hp hpD, φ, hφ, hae⟩

private lemma bounded_ordered_entrywise_cauchy_ae_subsequence
    {D : Mat k} {u : ℕ → Path k} (hu : ∀ n, OrderedPath (u n))
    (hD : ∀ n, ∀ s ∈ unitTime, (D - u n s).PosSemidef)
    (hc : ∀ i j : Fin k, ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      (∫ s in unitTime, (u m s i j - u n s i j) ^ 2) < ε) :
    ∃ p : Path k, OrderedPath p ∧
      (∀ s ∈ unitTime, (D - p s).PosSemidef) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ B : ℝ → ℝ, Integrable B (volume.restrict unitTime) ∧
          (∀ n, ∀ᵐ s ∂volume.restrict unitTime,
            ‖dotM ((u (φ n) - p) s) ((u (φ n) - p) s)‖ ≤ B s) ∧
          (∀ᵐ s ∂volume.restrict unitTime,
            Tendsto (fun n => u (φ n) s) atTop (𝓝 (p s))) := by
  obtain ⟨p, hp, hpD, φ, hφ, hae⟩ :=
    bounded_ordered_entrywise_cauchy_ae_limit hu hD hc
  refine ⟨p, hp, hpD, φ, hφ, (fun _ => 4 * D.trace ^ 2), ?_, ?_, hae⟩
  · letI : IsFiniteMeasure (volume.restrict unitTime) :=
      ⟨by simp [unitTime, Real.volume_Ico]⟩
    exact integrable_const _
  · intro n
    have hmem : ∀ᵐ s ∂volume.restrict unitTime, s ∈ unitTime :=
      ae_restrict_mem (show MeasurableSet unitTime from measurableSet_Ico)
    filter_upwards [hmem] with s hs
    exact dotM_sub_self_le_trace_bound_local
      ((hu (φ n)).2.1 s hs).2 (hp.2.1 s hs).2
      (hD (φ n) s hs) (hpD s hs)

private lemma bounded_ordered_entrywise_cauchy_subsequence
    {D : Mat k} {u : ℕ → Path k} (hu : ∀ n, OrderedPath (u n))
    (hD : ∀ n, ∀ s ∈ unitTime, (D - u n s).PosSemidef)
    (hc : ∀ i j : Fin k, ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      (∫ s in unitTime, (u m s i j - u n s i j) ^ 2) < ε) :
    ∃ p : Path k, OrderedPath p ∧
      (∀ s ∈ unitTime, (D - p s).PosSemidef) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n => normTwo (u (φ n) - p)) atTop (𝓝 0) := by
  obtain ⟨p, hp, hpD, φ, hφ, B, hB, hdom, hae⟩ :=
    bounded_ordered_entrywise_cauchy_ae_subsequence hu hD hc
  refine ⟨p, hp, hpD, φ, hφ, ?_⟩
  exact meanSquare_tendsto_of_ae_of_domination
    (fun n => (hu (φ n)).sq_of_le (hD (φ n)))
    (hp.sq_of_le hpD) hB hdom hae

private lemma bounded_ordered_cauchy_subsequence
    {D : Mat k} {u : ℕ → Path k} (hu : ∀ n, OrderedPath (u n))
    (hD : ∀ n, ∀ s ∈ unitTime, (D - u n s).PosSemidef)
    (hc : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      normTwo (u m - u n) < ε) :
    ∃ p : Path k, OrderedPath p ∧
      (∀ s ∈ unitTime, (D - p s).PosSemidef) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n => normTwo (u (φ n) - p)) atTop (𝓝 0) := by
  apply bounded_ordered_entrywise_cauchy_subsequence hu hD
  exact entrywise_meanSquare_cauchy
    (fun n => (hu n).sq_of_le (hD n)) hc

/-- A Cauchy sequence of ordered paths below `D` has an ordered right-continuous limit. -/
theorem ordered_limit {D : Mat k} {u : ℕ → Path k} (hu : ∀ n, OrderedPath (u n))
    (hD : ∀ n, ∀ s ∈ unitTime, (D - u n s).PosSemidef)
    (hc : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, normTwo (u m - u n) < ε) :
    ∃ p : Path k, OrderedPath p ∧ (∀ s ∈ unitTime, (D - p s).PosSemidef) ∧
      Tendsto (fun n => normTwo (u n - p)) atTop (𝓝 0) := by
  obtain ⟨p, hp, hpD, φ, hφ, hconv⟩ :=
    bounded_ordered_cauchy_subsequence hu hD hc
  refine ⟨p, hp, hpD, ?_⟩
  exact meanSquare_tendsto_of_cauchy_subsequence
    (fun n => (hu n).sq_of_le (hD n))
    (hp.sq_of_le hpD) hc hφ hconv

/-- Ordered paths at distance zero agree. -/
theorem ordered_eq {p q : Path k} (hp : OrderedPath p) (hq : OrderedPath q) (hps : SqPath p)
    (hqs : SqPath q) (h : normTwo (p - q) = 0) : p = q := by
  exact ordered_eq_of_ae_eq hp hq (ae_eq_of_normTwo_sub_zero hps hqs h)

end SpinGlass
