module

public import SpinGlass.Proofs.HopfHelly

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass
variable {k : ℕ}

private theorem slope_limit_smul_one_psd {a : ℝ} (ha : 0 ≤ a) :
    (a • (1 : Mat k)).PosSemidef := by
  classical
  apply psd_iff.mpr
  constructor
  · change (a • (1 : Mat k)).transpose = a • (1 : Mat k)
    ext i j
    simp [Matrix.transpose_apply, Matrix.one_apply, eq_comm]
  · intro v
    rw [dotM_smul_left]
    apply mul_nonneg ha
    have hv : 0 ≤ ∑ i : Fin k, v i * v i :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
    simpa [dotM, outer, Matrix.one_apply, ite_mul] using hv

theorem slope_limit {ν : Measure (Vec k)} {η : ℕ → Measure (Vec k)} (hη : ∀ i, PhiGood (η i))
    (hφ : ∀ q, Q2 q → Tendsto (fun i => phi (η i) q) atTop (𝓝 (phi ν q)))
    (hD : Tendsto (fun i => secondMoment (η i)) atTop (𝓝 (secondMoment ν)))
    {y : Path k} (hy : Q2 y) :
    ∃ p, OrderedPath p ∧ (∀ s ∈ unitTime, (secondMoment ν - p s).PosSemidef) ∧
      IsSlope ν y p := by
  classical
  choose p hp hDp hslope using fun i => (hη i).slope y hy
  have hDpsd (i : ℕ) : (secondMoment (η i)).PosSemidef := by
    have h := (hDp i 0 (by norm_num [unitTime])).add ((hp i).psd 0)
    simpa only [sub_add_cancel] using h
  have htr : Tendsto (fun i => (secondMoment (η i)).trace) atTop
      (𝓝 (secondMoment ν).trace) := by
    simpa only [trace_eq_dotM, Function.comp_def] using
      (((dotM_left_continuous (1 : Mat k)).tendsto (secondMoment ν)).comp hD)
  obtain ⟨c, hc⟩ := htr.bddAbove_range
  have htrace (i : ℕ) : (secondMoment (η i)).trace ≤ c := by
    apply hc
    exact Set.mem_range_self i
  have hDbig (i : ℕ) :
      (c • (1 : Mat k) - secondMoment (η i)).PosSemidef := by
    have hscalar :
        ((c - (secondMoment (η i)).trace) • (1 : Mat k)).PosSemidef :=
      slope_limit_smul_one_psd (sub_nonneg.mpr (htrace i))
    have hsum := hscalar.add (trace_sub_psd (hDpsd i))
    have heq :
        (c - (secondMoment (η i)).trace) • (1 : Mat k) +
            ((secondMoment (η i)).trace • (1 : Mat k) - secondMoment (η i)) =
          c • (1 : Mat k) - secondMoment (η i) := by
      rw [sub_smul]
      abel
    rw [heq] at hsum
    exact hsum
  have hCp (i : ℕ) (s : ℝ) (hs : s ∈ unitTime) :
      (c • (1 : Mat k) - p i s).PosSemidef := by
    have hsum := (hDbig i).add (hDp i s hs)
    have heq :
        (c • (1 : Mat k) - secondMoment (η i)) +
            (secondMoment (η i) - p i s) =
          c • (1 : Mat k) - p i s := by
      abel
    rw [heq] at hsum
    exact hsum
  obtain ⟨φ, p', hφmono, hp', hCp', hlim⟩ := box_compact hp hCp
  have hlimD : Tendsto (fun n => secondMoment (η (φ n))) atTop
      (𝓝 (secondMoment ν)) :=
    hD.comp hφmono.tendsto_atTop
  have hbound_ae : ∀ᵐ s ∂volume.restrict unitTime,
      (secondMoment ν - p' s).PosSemidef := by
    filter_upwards [hlim, ae_restrict_mem unitTime_meas] with s hls hs
    exact psd_isClosed.mem_of_tendsto (hlimD.sub hls)
      (Filter.Eventually.of_forall fun n => hDp (φ n) s hs)
  have hbound : ∀ s ∈ unitTime, (secondMoment ν - p' s).PosSemidef := by
    exact forall_of_ae (f := fun s => secondMoment ν - p' s)
      psd_isClosed
      (fun s hs => continuousWithinAt_const.sub ((hp'.2.1 s hs).1))
      hbound_ae
  have hpL2 (n : ℕ) : L2P (p (φ n)) :=
    (box_qinf (hp (φ n)) (hCp (φ n))).l2
  have hpB (n : ℕ) : ∀ s ∈ unitTime,
      frob (p (φ n) s) ≤ (c • (1 : Mat k)).trace :=
    box_bound (hp (φ n)) (hCp (φ n))
  refine ⟨p', hp', hbound, ?_⟩
  intro z hz
  have hpair : Tendsto (fun n => pair (p (φ n)) (z - y)) atTop
      (𝓝 (pair p' (z - y))) :=
    tendsto_pair_of_ae hpL2 hpB (hz.l2.sub hy.l2) hlim
  have hrem : Tendsto
      (fun n => remainder (phi (η (φ n))) (p (φ n)) y z) atTop
      (𝓝 (remainder (phi ν) p' y z)) := by
    simpa only [remainder, Function.comp_def] using
      (((hφ z hz).comp hφmono.tendsto_atTop).sub
        ((hφ y hy).comp hφmono.tendsto_atTop)).sub hpair
  exact isClosed_Icc.mem_of_tendsto hrem
    (Filter.Eventually.of_forall fun n => hslope (φ n) z hz)

end SpinGlass
