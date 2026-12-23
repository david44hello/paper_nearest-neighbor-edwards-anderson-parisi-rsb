module

public import SpinGlass.Proofs.HopfPhi
public import SpinGlass.Proofs.HopfGridLimit

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass
variable {k : ℕ}

variable {ξ : Mat k → ℝ} {ν : Measure (Vec k)} {t V : ℝ} {q p : Path k}

private lemma trial_pair_tendsto {u : ℕ → Path k} {u₀ v : Path k}
    (hu : ∀ n, L2P (u n)) (hu₀ : L2P u₀) (hv : L2P v)
    (hlim : Tendsto (fun n => normTwo (u n - u₀)) atTop (𝓝 0)) :
    Tendsto (fun n => pair (u n) v) atTop (𝓝 (pair u₀ v)) := by
  have hbound : ∀ n : ℕ,
      |pair (u n) v - pair u₀ v| ≤ normTwo (u n - u₀) * normTwo v := by
    intro n
    rw [← pair_sub_left (hu n) hu₀ hv]
    exact abs_pair_le ((hu n).sub hu₀) hv
  have habs : Tendsto (fun n => |pair (u n) v - pair u₀ v|)
      atTop (𝓝 (0 : ℝ)) := by
    apply squeeze_zero (fun n => abs_nonneg _) hbound
    simpa only [zero_mul] using hlim.mul_const (normTwo v)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by
    simpa only [Real.norm_eq_abs] using habs)

private lemma trial_affine_coefficient_nonneg {a b c : ℝ}
    (h : ∀ r : ℝ, 0 ≤ r → a ≤ b + r * c) : 0 ≤ c := by
  by_contra hc
  have hneg : 0 < -c := neg_pos.mpr (lt_of_not_ge hc)
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / (-c))
  have hn' : b - a < (n : ℝ) * (-c) := (div_lt_iff₀ hneg).mp hn
  have hb := h (n : ℝ) (Nat.cast_nonneg n)
  nlinarith

private lemma trial_tail_pair_upper {D : Mat k} {p : Path k}
    (hp : Qinf p) {s : ℝ} (hs : s ∈ unitTime) (v : Vec k) :
    pair (tailPath v s) (fun r => D - p r) ≤
      (1 - s) * dotM (D - p s) (outer v v) := by
  have hD : L2P (fun _ : ℝ => D) := by
    intro i j
    exact memLp_const _
  have hf : IntegrableOn
      (fun r => dotM (tailPath v s r) (D - p r)) unitTime :=
    dotM_integrable (tail_qinf v hs.1).l2 (hD.sub hp.l2)
  have hg : IntegrableOn
      ((Ico s 1).indicator (fun _ : ℝ => dotM (D - p s) (outer v v)))
      unitTime := by
    exact (integrable_const _).indicator measurableSet_Ico
  have hle : ∀ r ∈ unitTime,
      dotM (tailPath v s r) (D - p r) ≤
        (Ico s 1).indicator (fun _ : ℝ => dotM (D - p s) (outer v v)) r := by
    intro r hr
    by_cases hsr : r ∈ Ico s 1
    · have hmono := hp.ordered.2.2 s hs r hr hsr.1
      have hdot := dotM_nonneg hmono (outer_posSemidef v)
      rw [dotM_sub_left] at hdot
      simp only [tailPath, Set.indicator_of_mem hsr]
      rw [dotM_comm (outer v v), dotM_sub_left, dotM_sub_left]
      linarith
    · simp only [tailPath, Set.indicator_of_notMem hsr, dotM_zero_left, le_refl]
  have hsub : Ico s 1 ⊆ unitTime := by
    intro r hr
    exact ⟨le_trans hs.1 hr.1, hr.2⟩
  change (∫ r in unitTime, dotM (tailPath v s r) (D - p r)) ≤ _
  calc
    _ ≤ ∫ r in unitTime,
        (Ico s 1).indicator (fun _ : ℝ => dotM (D - p s) (outer v v)) r :=
      integral_mono_ae hf hg
        ((ae_restrict_mem unitTime_meas).mono fun r hr => hle r hr)
    _ = (1 - s) * dotM (D - p s) (outer v v) := by
      rw [integral_indicator measurableSet_Ico,
        Measure.restrict_restrict_of_subset hsub, setIntegral_const,
        Real.volume_real_Ico_of_le (le_of_lt hs.2), smul_eq_mul]

/-- Bounded paths suffice in the inner infimum. -/
theorem innerGE_of_qinf (hφ : PhiGood ν) (hq : Q2 q) (hp : Qinf p)
    (h : ∀ y, Qinf y → V ≤ trialValue ξ ν t q y p) : InnerGE ξ ν t q V p := by
  intro y hy
  let u : ℕ → Path k := fun n => UGrid.lift (UGrid.proj (n + 1) y)
  have hu : ∀ n, Qinf (u n) := by
    intro n
    exact UGrid.lift_qinf (Nat.succ_pos n)
      (UGrid.proj_mem (Nat.succ_pos n) hy)
  have hshift : Tendsto (fun n : ℕ => n + 1) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro b
    exact eventually_atTop.2 ⟨b, by
      intro n hn
      omega⟩
  have hlim : Tendsto (fun n => normTwo (u n - y)) atTop (𝓝 0) :=
    (UGrid.lift_proj_tendsto hy).comp hshift
  have hφlim := hφ.tendsto (fun n => (hu n).q2) hy hlim
  have hpairlim :=
    trial_pair_tendsto (fun n => (hu n).l2) hy.l2 hp.l2 hlim
  have hpairlim' : Tendsto (fun n => pair (q - u n) p) atTop
      (𝓝 (pair (q - y) p)) := by
    have hfun : (fun n => pair (q - u n) p) =
        (fun n => pair q p - pair (u n) p) := by
      funext n
      exact pair_sub_left hq.l2 (hu n).l2 hp.l2
    rw [hfun, pair_sub_left hq.l2 hy.l2 hp.l2]
    exact tendsto_const_nhds.sub hpairlim
  have htrial : Tendsto (fun n => trialValue ξ ν t q (u n) p) atTop
      (𝓝 (trialValue ξ ν t q y p)) := by
    exact (hφlim.add hpairlim').add tendsto_const_nhds
  exact ge_of_tendsto htrial
    (Eventually.of_forall (fun n => h (u n) (hu n)))

/-- A finite inner infimum forces `p ≤ D_ν`. -/
theorem innerGE_box (hφ : PhiGood ν) (hq : Q2 q) (hp : Qinf p) (h : InnerGE ξ ν t q V p) :
    ∀ s ∈ unitTime, (secondMoment ν - p s).PosSemidef := by
  have hD : L2P (fun _ : ℝ => secondMoment ν) := by
    intro i j
    exact memLp_const _
  have htail : ∀ (v : Vec k) (a : ℝ), 0 ≤ a →
      0 ≤ pair (tailPath v a) (fun r => secondMoment ν - p r) := by
    intro v a ha
    let z : Path k := tailPath v a
    have hz : Qinf z := tail_qinf v ha
    have hc : 0 ≤ pair z (fun _ : ℝ => secondMoment ν) - pair z p := by
      apply trial_affine_coefficient_nonneg (a := V)
        (b := pair q p + t * pathEnergy ξ p)
      intro r hr
      have hzr : Q2 (r • z) := hz.q2.smul hr
      have ht := h (r • z) hzr
      have hlin := hφ.le_second hzr
      unfold trialValue at ht
      rw [pair_sub_left hq.l2 hzr.l2 hp.l2, pair_smul_left] at ht
      rw [pair_smul_left] at hlin
      nlinarith
    change 0 ≤ pair z ((fun _ : ℝ => secondMoment ν) - p)
    rw [pair_sub_right hz.l2 hD hp.l2]
    exact hc
  intro s hs
  refine psd_iff.mpr ⟨?_, ?_⟩
  · have hsymD : (secondMoment ν).transpose = secondMoment ν :=
      psd_symm hφ.second_psd
    have hsymp : (p s).transpose = p s := hp.ordered.symm s
    change (secondMoment ν - p s).transpose = secondMoment ν - p s
    rw [Matrix.transpose_sub, hsymD, hsymp]
  · intro v
    have hb := htail v s hs.1
    have hu := trial_tail_pair_upper (D := secondMoment ν) hp hs v
    by_contra hv
    have hv' : dotM (secondMoment ν - p s) (outer v v) < 0 :=
      lt_of_not_ge hv
    have hneg : (1 - s) * dotM (secondMoment ν - p s) (outer v v) < 0 :=
      mul_neg_of_pos_of_neg (sub_pos.mpr hs.2) hv'
    exact (not_lt_of_ge (le_trans hb hu)) hneg

/-- At a slope the inner infimum is attained at its base point. -/
theorem innerGE_slope {y : Path k} (hq : Q2 q) (hy : Q2 y) (hp : Qinf p) (h : IsSlope ν y p) :
    InnerGE ξ ν t q (trialValue ξ ν t q y p) p := by
  intro z hz
  have hs := (h z hz).1
  change 0 ≤ phi ν z - phi ν y - pair p (z - y) at hs
  rw [pair_comm p (z - y), pair_sub_left hz.l2 hy.l2 hp.l2] at hs
  unfold trialValue
  rw [pair_sub_left hq.l2 hy.l2 hp.l2, pair_sub_left hq.l2 hz.l2 hp.l2]
  linarith

theorem innerGE_le_hopf (hp : Qinf p) (h : InnerGE ξ ν t q V p) :
    (V : EReal) ≤ hopfValue ξ ν t q := by
  unfold hopfValue
  refine le_iSup_of_le ⟨p, hp⟩ ?_
  refine le_iInf fun y => ?_
  exact EReal.coe_le_coe_iff.mpr (h y.1 y.2.q2)

end SpinGlass
