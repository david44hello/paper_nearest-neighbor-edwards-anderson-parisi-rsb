module

public import SpinGlass.Proofs.HopfSep

/-! Consequences of the slope: convexity, a linear bound, uniqueness, continuity. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass
variable {k : ℕ}

variable {ν : Measure (Vec k)}

theorem PhiGood.second_psd (hφ : PhiGood ν) : (secondMoment ν).PosSemidef := by
  obtain ⟨p, hp, hD, _⟩ := hφ.slope (0 : Path k) Q2.zero
  have h0 : (0 : ℝ) ∈ unitTime := ⟨le_rfl, zero_lt_one⟩
  simpa only [sub_add_cancel] using (hD 0 h0).add (hp.psd 0)

theorem PhiGood.convex (hφ : PhiGood ν) {x y : Path k} (hx : Q2 x) (hy : Q2 y) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    phi ν (a • x + b • y) ≤ a * phi ν x + b * phi ν y := by
  let m : Path k := a • x + b • y
  have hm : Q2 m := (hx.smul ha).add (hy.smul hb)
  obtain ⟨p, hp, hD, hs⟩ := hφ.slope m hm
  have hp2 : L2P p := (box_qinf hp hD).l2
  have hpm : pair p m = a * pair p x + b * pair p y := by
    dsimp only [m]
    rw [pair_add_right hp2 (L2P.smul a hx.l2) (L2P.smul b hy.l2)]
    simp only [pair_smul_right]
  have hpair : a * pair p (x - m) + b * pair p (y - m) = 0 := by
    rw [pair_sub_right hp2 hx.l2 hm.l2, pair_sub_right hp2 hy.l2 hm.l2]
    calc
      a * (pair p x - pair p m) + b * (pair p y - pair p m) =
          (a * pair p x + b * pair p y) - (a + b) * pair p m := by ring
      _ = 0 := by rw [hab, one_mul, ← hpm, sub_self]
  have hx0 := (hs x hx).1
  have hy0 := (hs y hy).1
  dsimp only [remainder] at hx0 hy0
  change phi ν m ≤ a * phi ν x + b * phi ν y
  calc
    phi ν m = a * phi ν m + b * phi ν m := by
      rw [← add_mul, hab, one_mul]
    _ ≤ a * phi ν x + b * phi ν y := by
      nlinarith only [mul_nonneg ha hx0, mul_nonneg hb hy0, hpair]

/-- `φ_ν(z) ≤ ⟨z, D_ν⟩`. -/
theorem PhiGood.le_second (hφ : PhiGood ν) {z : Path k} (hz : Q2 z) :
    phi ν z ≤ pair z (fun _ => secondMoment ν) := by
  obtain ⟨p, hp, hD, hs⟩ := hφ.slope z hz
  have hp2 : L2P p := (box_qinf hp hD).l2
  have hconst : L2P (fun _ : ℝ => secondMoment ν) := by
    intro i j
    exact memLp_const _
  have hpzero : pair p (0 : Path k) = 0 := by
    rw [pair_comm, pair_zero_left]
  have htest := (hs 0 Q2.zero).1
  dsimp only [remainder] at htest
  rw [hφ.zero, pair_sub_right hp2 L2P.zero hz.l2, hpzero] at htest
  have hbound : pair p z ≤ pair (fun _ => secondMoment ν) z := by
    apply integral_mono_ae (dotM_integrable hp2 hz.l2)
      (dotM_integrable hconst hz.l2)
    filter_upwards [ae_restrict_mem unitTime_meas] with s hs
    have hnonneg := dotM_nonneg (hD s hs) (hz.ordered.psd s)
    rw [dotM_sub_left] at hnonneg
    exact sub_nonneg.mp hnonneg
  calc
    phi ν z ≤ pair p z := by linarith only [htest]
    _ ≤ pair (fun _ => secondMoment ν) z := hbound
    _ = pair z (fun _ => secondMoment ν) := pair_comm _ _

theorem PhiGood.tendsto (hφ : PhiGood ν) {y : ℕ → Path k} {y' : Path k} (hy : ∀ n, Q2 (y n))
    (hy' : Q2 y') (h : Tendsto (fun n => normTwo (y n - y')) atTop (𝓝 0)) :
    Tendsto (fun n => phi ν (y n)) atTop (𝓝 (phi ν y')) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hevent : ∀ᶠ n in atTop, normTwo (y n - y') < ε :=
    (tendsto_order.mp h).2 ε hε
  filter_upwards [hevent] with n hn
  have hlip := hφ.lip (y n) y' (hy n).1 hy'.1
  have hnorm := normOne_le_normTwo ((hy n).l2.sub hy'.l2)
  simpa only [Real.dist_eq] using lt_of_le_of_lt (hlip.trans hnorm) hn

private lemma le_of_scaled_quadratic {A B C : ℝ} (hC : 0 ≤ C)
    (h : ∀ ε : ℝ, 0 < ε → ε * A ≤ ε * B + ε ^ 2 * C) :
    A ≤ B := by
  by_contra hAB
  have hAB : B < A := lt_of_not_ge hAB
  have hden : 0 < C + 1 := by linarith only [hC]
  have hε : 0 < (A - B) / (C + 1) := div_pos (sub_pos.mpr hAB) hden
  have hmul : (A - B) / (C + 1) * (C + 1) = A - B :=
    div_mul_cancel₀ _ (ne_of_gt hden)
  have hlin : A ≤ B + ((A - B) / (C + 1)) * C := by
    by_contra hn
    have hprod :
        0 < ((A - B) / (C + 1)) *
          (A - (B + ((A - B) / (C + 1)) * C)) :=
      mul_pos hε (sub_pos.mpr (lt_of_not_ge hn))
    nlinarith only [h ((A - B) / (C + 1)) hε, hprod]
  nlinarith only [hlin, hmul, hε]

private lemma slope_pair_le {y p p' u : Path k} (hy : Q2 y)
    (h : IsSlope ν y p) (h' : IsSlope ν y p') (hu : Q2 u) :
    pair p u ≤ pair p' u := by
  apply le_of_scaled_quadratic (C := normTwo u ^ 2) (sq_nonneg _)
  intro ε hε
  have hz : Q2 (y + ε • u) := hy.add (hu.smul (le_of_lt hε))
  have heq : y + ε • u - y = ε • u := by abel
  have hlo := (h (y + ε • u) hz).1
  have hhi := (h' (y + ε • u) hz).2
  dsimp only [remainder] at hlo hhi
  simp only [heq, pair_smul_right] at hlo hhi
  have hnorm : normTwo (ε • u) ^ 2 = ε ^ 2 * normTwo u ^ 2 := by
    simp only [normTwo_sq, pair_smul_left, pair_smul_right]
    ring
  rw [hnorm] at hhi
  nlinarith only [hlo, hhi]

theorem slope_unique {y p p' : Path k} (hy : Q2 y) (hp : SymL2 p) (hp' : SymL2 p')
    (h : IsSlope ν y p) (h' : IsSlope ν y p') : p =ᵐ[volume.restrict unitTime] p' := by
  have hd : SymL2 (p - p') := by
    refine ⟨?_, hp.l2.sub hp'.l2⟩
    filter_upwards [hp.1, hp'.1] with s hs hs'
    change (p s).transpose = p s at hs
    change (p' s).transpose = p' s at hs'
    change (p s - p' s).transpose = p s - p' s
    rw [Matrix.transpose_sub, hs, hs']
  have hzero : (p - p') =ᵐ[volume.restrict unitTime] (0 : Path k) := by
    apply tail_separates hd
    intro v a ha _ha1
    have hu : Q2 (tailPath v a) := (tail_qinf v ha).q2
    have heq : pair p (tailPath v a) = pair p' (tailPath v a) :=
      le_antisymm (slope_pair_le hy h h' hu) (slope_pair_le hy h' h hu)
    rw [pair_sub_left hp.l2 hp'.l2 hu.l2, heq, sub_self]
  filter_upwards [hzero] with s hs
  change p s - p' s = 0 at hs
  exact sub_eq_zero.mp hs

end SpinGlass
