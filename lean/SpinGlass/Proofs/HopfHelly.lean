-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.HopfXiTaylor
public import SpinGlass.Proofs.HopfCone

/-! Compactness of the box `0 ≤ p ≤ D` of ordered paths. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass
variable {k : ℕ}

/-- The rational times of the interval. -/
abbrev RatTime := {r : ℚ // (r : ℝ) ∈ unitTime}

/-- Convergence of the norm of the difference is convergence of the entries. -/
theorem tendsto_of_frob {α : Type*} {l : Filter α} {f : α → Mat k} {A : Mat k}
    (h : Tendsto (fun x => frob (f x - A)) l (𝓝 0)) : Tendsto f l (𝓝 A) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun x => ?_) h)
  rw [Real.dist_eq]
  exact abs_entry_le (f x - A) i j

theorem ratTime_between {s u : ℝ} (hs : 0 ≤ s) (h : s < u) (hu : u ≤ 1) :
    ∃ r : RatTime, s < r.1 ∧ (r.1 : ℝ) < u := by
  obtain ⟨r, h1, h2⟩ := exists_rat_btwn h
  exact ⟨⟨r, hs.trans h1.le, h2.trans_le hu⟩, h1, h2⟩

/-- Monotone limits from the right along rational times. -/
theorem right_limit {g : RatTime → Mat k} {D : Mat k} (h0 : ∀ r, (g r).PosSemidef)
    (hD : ∀ r, (D - g r).PosSemidef) (hm : ∀ r r', r.1 ≤ r'.1 → (g r' - g r).PosSemidef) :
    ∃ p' : Path k, OrderedPath p' ∧ (∀ s ∈ unitTime, (D - p' s).PosSemidef) ∧
      (∀ s ∈ unitTime, ∀ r : RatTime, s < r.1 → (g r - p' s).PosSemidef) ∧
      (∀ s ∈ unitTime, ∀ r : RatTime, (r.1 : ℝ) ≤ s → (p' s - g r).PosSemidef) ∧
      ∀ s ∈ unitTime, ∀ ε, 0 < ε → ∃ r : RatTime, s < r.1 ∧ (g r).trace < (p' s).trace + ε := by
  classical
  -- the quadratic forms and their infima from the right
  let F : Vec k → ℝ → ℝ := fun v s => sInf {a | ∃ r : RatTime, s < r.1 ∧ a = dotM (g r) (outer v v)}
  let l : ℝ → Filter RatTime := fun s => comap (fun r : RatTime => (r.1 : ℝ)) (𝓝[>] s)
  have hev : ∀ s ∈ unitTime, ∀ r0 : RatTime, s < r0.1 → ∀ᶠ r in l s, s < r.1 ∧ r.1 < r0.1 := by
    intro s hs r0 h
    have h1 : (fun r : RatTime => (r.1 : ℝ)) ⁻¹' Ioo s r0.1 ∈ l s :=
      preimage_mem_comap (Ioo_mem_nhdsGT h)
    filter_upwards [h1] with r hr
    have h2 : (r.1 : ℝ) < r0.1 := hr.2
    exact ⟨hr.1, by exact_mod_cast h2⟩
  have hne : ∀ s ∈ unitTime, (l s).NeBot := by
    intro s hs
    refine comap_neBot fun t ht => ?_
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ht
    obtain ⟨r, h1, h2⟩ := ratTime_between hs.1 (lt_min hu hs.2) (min_le_right u 1)
    exact ⟨r, hsub ⟨h1, h2.trans_le (min_le_left _ _)⟩⟩
  have hF : ∀ v, ∀ s ∈ unitTime, Tendsto (fun r => dotM (g r) (outer v v)) (l s) (𝓝 (F v s)) := by
    intro v s hs
    have hb : BddBelow {a | ∃ r : RatTime, s < r.1 ∧ a = dotM (g r) (outer v v)} :=
      ⟨0, by rintro a ⟨r, -, rfl⟩; exact (psd_iff.1 (h0 r)).2 v⟩
    have hn : {a | ∃ r : RatTime, s < r.1 ∧ a = dotM (g r) (outer v v)}.Nonempty := by
      obtain ⟨r, h1, -⟩ := ratTime_between hs.1 hs.2 le_rfl
      exact ⟨_, r, h1, rfl⟩
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨r0, h1, -⟩ := ratTime_between hs.1 hs.2 le_rfl
      exact (hev s hs r0 h1).mono fun r hr => ha.trans_le (csInf_le hb ⟨r, hr.1, rfl⟩)
    · obtain ⟨b, ⟨r0, h1, rfl⟩, h2⟩ := exists_lt_of_csInf_lt hn ha
      refine (hev s hs r0 h1).mono fun r hr => lt_of_le_of_lt ?_ h2
      have := (psd_iff.1 (hm r r0 hr.2.le)).2 v
      rw [dotM_sub_left] at this
      linarith
  -- the limit matrices, by polarization
  let L : ℝ → Mat k := fun s => Matrix.of fun i j =>
    (F (EuclideanSpace.single i 1 + EuclideanSpace.single j 1) s
      - F (EuclideanSpace.single i 1) s - F (EuclideanSpace.single j 1) s) / 2
  have hL : ∀ s ∈ unitTime, Tendsto g (l s) (𝓝 (L s)) := by
    intro s hs
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    have h1 := (((hF (EuclideanSpace.single i 1 + EuclideanSpace.single j 1) s hs).sub
      (hF (EuclideanSpace.single i 1) s hs)).sub (hF (EuclideanSpace.single j 1) s hs)).div_const 2
    exact h1.congr fun r => (entry_polar (psd_symm (h0 r)) i j).symm
  have hcl : ∀ s ∈ unitTime, ∀ {f : RatTime → Mat k} {A : Mat k}, Tendsto f (l s) (𝓝 A) →
      (∀ᶠ r in l s, (f r).PosSemidef) → A.PosSemidef := fun s hs f A h1 h2 => by
    haveI := hne s hs
    exact psd_isClosed.mem_of_tendsto h1 h2
  have hup : ∀ s ∈ unitTime, ∀ r : RatTime, s < r.1 → (g r - L s).PosSemidef := fun s hs r hr =>
    hcl s hs (tendsto_const_nhds.sub (hL s hs))
      ((hev s hs r hr).mono fun r' hr' => hm r' r hr'.2.le)
  have hlow : ∀ s ∈ unitTime, ∀ r : RatTime, (r.1 : ℝ) ≤ s → (L s - g r).PosSemidef :=
    fun s hs r hr => by
      obtain ⟨r0, h1, -⟩ := ratTime_between hs.1 hs.2 le_rfl
      refine hcl s hs ((hL s hs).sub tendsto_const_nhds)
        ((hev s hs r0 h1).mono fun r' hr' => hm r r' ?_)
      exact_mod_cast (hr.trans hr'.1.le)
  have hinc : ∀ s ∈ unitTime, ∀ r ∈ unitTime, s ≤ r → (L r - L s).PosSemidef := by
    intro s hs r hr hsr
    rcases hsr.eq_or_lt with rfl | hlt
    · rw [sub_self]; exact .zero
    obtain ⟨r0, h1, h2⟩ := ratTime_between hs.1 hlt hr.2.le
    have := (hlow r hr r0 h2.le).add (hup s hs r0 h1)
    rwa [sub_add_sub_cancel] at this
  have htr : ∀ s ∈ unitTime, ∀ ε, 0 < ε →
      ∃ r : RatTime, s < r.1 ∧ (g r).trace < (L s).trace + ε := by
    intro s hs ε hε
    haveI := hne s hs
    have h1 : Tendsto (fun r => (g r).trace) (l s) (𝓝 (L s).trace) := by
      simp only [trace_eq_dotM]
      exact ((dotM_left_continuous 1).tendsto (L s)).comp (hL s hs)
    obtain ⟨r0, h2, -⟩ := ratTime_between hs.1 hs.2 le_rfl
    obtain ⟨r, h3, h4⟩ := ((h1.eventually (gt_mem_nhds (by linarith :
      (L s).trace < (L s).trace + ε))).and (hev s hs r0 h2)).exists
    exact ⟨r, h4.1, h3⟩
  have hin : ∀ s ∈ unitTime, unitTime.indicator L s = L s := fun s hs => indicator_of_mem hs L
  refine ⟨unitTime.indicator L, ⟨fun s hs => indicator_of_notMem hs L, fun s hs => ⟨?_, ?_⟩,
    fun s hs r hr hsr => ?_⟩, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · refine tendsto_of_frob ?_
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun _ => ha.trans_le (frob_nonneg _),
      fun ε hε => ?_⟩
    obtain ⟨r, h1, h2⟩ := htr s hs ε hε
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h1)]
      with u hu hur
    have huu : u ∈ unitTime := ⟨hs.1.trans hu, lt_trans hur r.2.2⟩
    rw [hin s hs, hin u huu]
    have h3 := frob_le_trace (hinc s hs u huu hu)
    have h4 := trace_mono (hup u huu r hur)
    rw [Matrix.trace_sub] at h3
    linarith
  · rw [hin s hs]; exact hcl s hs (hL s hs) (Eventually.of_forall h0)
  · rw [hin s hs, hin r hr]; exact hinc s hs r hr hsr
  · rw [hin s hs]
    exact hcl s hs (tendsto_const_nhds.sub (hL s hs)) (Eventually.of_forall hD)
  · rw [hin s hs]; exact hup s hs
  · rw [hin s hs]; exact hlow s hs
  · rw [hin s hs]; exact htr s hs

/-- Every sequence of ordered paths below `D` has a subsequence that converges almost
everywhere to an ordered path below `D`. -/
theorem box_compact {D : Mat k} {p : ℕ → Path k} (hp : ∀ n, OrderedPath (p n))
    (hD : ∀ n, ∀ s ∈ unitTime, (D - p n s).PosSemidef) :
    ∃ (φ : ℕ → ℕ) (p' : Path k), StrictMono φ ∧ OrderedPath p' ∧
      (∀ s ∈ unitTime, (D - p' s).PosSemidef) ∧
      ∀ᵐ s ∂volume.restrict unitTime, Tendsto (fun n => p (φ n) s) atTop (𝓝 (p' s)) := by
  -- a subsequence that converges at every rational time
  have hK : IsCompact (univ.pi fun _ : RatTime =>
      {x : Fin k → Fin k → ℝ | frob (Matrix.of x) ≤ D.trace}) :=
    isCompact_univ_pi fun _ => frob_ball_compact D.trace
  obtain ⟨g, -, φ, hφ, hg⟩ := hK.tendsto_subseq
    (x := fun n (r : RatTime) => Matrix.of.symm (p n r.1))
    fun n r _ => frob_le_of_box ((hp n).psd _) (hD n _ r.2)
  have hgr : ∀ r : RatTime, Tendsto (fun n => p (φ n) r.1) atTop (𝓝 (Matrix.of (g r))) :=
    fun r => tendsto_pi_nhds.1 hg r
  obtain ⟨p', hp', hD', hup, hlow, htr⟩ := right_limit (g := fun r => Matrix.of (g r)) (D := D)
    (fun r => psd_isClosed.mem_of_tendsto (hgr r) (Eventually.of_forall fun n => (hp _).psd _))
    (fun r => psd_isClosed.mem_of_tendsto (tendsto_const_nhds.sub (hgr r))
      (Eventually.of_forall fun n => hD _ _ r.2))
    (fun r r' h => psd_isClosed.mem_of_tendsto ((hgr r').sub (hgr r))
      (Eventually.of_forall fun n => (hp _).2.2 _ r.2 _ r'.2 (by exact_mod_cast h)))
  refine ⟨φ, p', hφ, hp', hD', ?_⟩
  -- the times where the trace of the limit is continuous
  have hmono : MonotoneOn (fun s => (p' s).trace) unitTime := fun s hs r hr h =>
    trace_mono (hp'.2.2 s hs r hr h)
  have hcount := hmono.countable_not_continuousWithinAt
  have h0 : ∀ᵐ s ∂volume.restrict unitTime, s ≠ 0 :=
    ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton 0))
  have h1 : ∀ᵐ s ∂volume.restrict unitTime,
      s ∉ {s ∈ unitTime | ¬ContinuousWithinAt (fun s => (p' s).trace) unitTime s} :=
    ae_restrict_of_ae (compl_mem_ae_iff.2 (hcount.measure_zero volume))
  filter_upwards [h0, h1, ae_restrict_mem unitTime_meas] with s hs0 hsc hs
  have hcont : ContinuousWithinAt (fun s => (p' s).trace) unitTime s := by
    by_contra h; exact hsc ⟨hs, h⟩
  have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
  refine tendsto_of_frob (tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun _ =>
    ha.trans_le (frob_nonneg _), fun ε hε => ?_⟩)
  have hε4 : 0 < ε / 4 := by linarith
  -- a time before `s` with almost the same trace
  obtain ⟨s1, hs1, hs1s, hT1⟩ : ∃ s1 ∈ unitTime, s1 < s ∧
      (p' s).trace - ε / 4 < (p' s1).trace := by
    have h2 := hcont.eventually (lt_mem_nhds (by linarith :
      (p' s).trace - ε / 4 < (p' s).trace))
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 h2
    refine ⟨max (s / 2) (s - δ / 2), ⟨?_, ?_⟩, ?_, hsub ⟨?_, ?_, ?_⟩⟩
    · exact (by linarith : (0 : ℝ) ≤ s / 2).trans (le_max_left _ _)
    · exact (max_lt (by linarith) (by linarith)).trans hs.2
    · exact max_lt (by linarith) (by linarith)
    · rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_pos
        (sub_pos.2 (max_lt (by linarith) (by linarith)))]
      linarith [le_max_right (s / 2) (s - δ / 2)]
    · exact (by linarith : (0 : ℝ) ≤ s / 2).trans (le_max_left _ _)
    · exact (max_lt (by linarith) (by linarith)).trans hs.2
  obtain ⟨r, hr1, hr2⟩ := ratTime_between hs1.1 hs1s hs.2.le
  obtain ⟨r', hr', hT'⟩ := htr s hs (ε / 4) hε4
  have e1 := trace_mono (hup s1 hs1 r hr1)
  have e2 := hlow s hs r hr2.le
  have e3 := frob_le_trace e2
  rw [Matrix.trace_sub] at e3
  have ht : Tendsto (fun n => (p (φ n) r'.1).trace - (p (φ n) r.1).trace
      + frob (p (φ n) r.1 - Matrix.of (g r))) atTop
      (𝓝 ((Matrix.of (g r')).trace - (Matrix.of (g r)).trace + 0)) := by
    have hc : Continuous fun A : Mat k => A.trace := by
      simp only [trace_eq_dotM]; exact dotM_left_continuous 1
    have hf : Continuous fun A : Mat k => frob (A - Matrix.of (g r)) :=
      frob_continuous.comp (continuous_id.sub continuous_const)
    have h3 := (hf.tendsto _).comp (hgr r)
    simp only [sub_self, frob_zero] at h3
    exact (((hc.tendsto _).comp (hgr r')).sub ((hc.tendsto _).comp (hgr r))).add h3
  have hlt : (Matrix.of (g r')).trace - (Matrix.of (g r)).trace + 0 < 3 * (ε / 4) := by linarith
  filter_upwards [ht.eventually (gt_mem_nhds hlt)] with n hn
  have a1 := frob_le_trace ((hp (φ n)).2.2 _ r.2 s hs hr2.le)
  have a2 := trace_mono ((hp (φ n)).2.2 s hs _ r'.2 hr'.le)
  rw [Matrix.trace_sub] at a1
  have he : p (φ n) s - p' s = (p (φ n) s - p (φ n) r.1) + ((p (φ n) r.1 - Matrix.of (g r))
      - (p' s - Matrix.of (g r))) := by abel
  rw [he]
  have a3 := frob_add_le (p (φ n) s - p (φ n) r.1) ((p (φ n) r.1 - Matrix.of (g r))
      - (p' s - Matrix.of (g r)))
  have a4 := frob_sub_le (p (φ n) r.1 - Matrix.of (g r)) (p' s - Matrix.of (g r))
  linarith

end SpinGlass
