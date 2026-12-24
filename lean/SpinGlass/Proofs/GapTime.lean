-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.GapDefs

/-! The time at which the second moment has a given value, in the limit. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass.Gap

/-- A concave function whose lower sums between `Q` and `t` are at most `(t² - Q²)/2` is at
most `t` at `t`, in the limit. -/
theorem value_le {Q t : ℝ} (hQt : Q < t) {G : ℕ → ℝ → ℝ} (hG : ∀ n, ConcaveOn ℝ (Ici Q) (G n))
    (hQ : Tendsto (fun n => G n Q) atTop (𝓝 Q))
    (hs : ∀ J : ℕ, 0 < J → ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop,
      (t - Q) / J * ∑ j ∈ Finset.range J, G n (Q + j * ((t - Q) / J)) ≤ (t ^ 2 - Q ^ 2) / 2 + η)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ n in atTop, G n t ≤ t + η := by
  set d := t - Q with hd
  have hd0 : 0 < d := by linarith
  -- the number of steps
  obtain ⟨J, hJ⟩ := exists_nat_gt (4 * (d + 1) / η + 1)
  have hJ1 : (1 : ℝ) < J := by
    have : 0 ≤ 4 * (d + 1) / η := by positivity
    linarith
  have hJ0 : 0 < J := by
    have : (0 : ℝ) < J := by linarith
    exact_mod_cast this
  have hJη : 4 * (d + 1) < η * (J - 1) := by
    have h1 : 4 * (d + 1) / η < J - 1 := by linarith
    rw [div_lt_iff₀ hη] at h1
    linarith
  set ζ := min 1 (η / 8) with hζ
  have hζ0 : 0 < ζ := lt_min one_pos (by linarith)
  have hsum : ∑ j ∈ Finset.range J, (j : ℝ) = J * (J - 1) / 2 := by
    have h1 := Finset.sum_range_id_mul_two J
    have h2 : ((∑ j ∈ Finset.range J, j : ℕ) : ℝ) * 2 = J * (J - 1) := by
      rw [← Nat.cast_two, ← Nat.cast_mul, h1, Nat.cast_mul, Nat.cast_sub hJ0, Nat.cast_one]
    rw [Nat.cast_sum] at h2
    linarith
  filter_upwards [hs J hJ0 (d * ζ / 4) (by positivity),
    hQ.eventually (Ioo_mem_nhds (show Q - ζ / 4 < Q by linarith) (show Q < Q + ζ / 4 by linarith))]
    with n h1 h2
  set x := G n t - G n Q with hx
  -- concavity
  have h3 : ∀ j ∈ Finset.range J, G n Q + (j : ℝ) / J * x ≤ G n (Q + j * (d / J)) := fun j hj => by
    have hjJ : (j : ℝ) ≤ J := by exact_mod_cast (Finset.mem_range.mp hj).le
    have hJp : (0 : ℝ) < J := by linarith
    have h4 := (hG n).2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hQt.le)
      (show (0 : ℝ) ≤ 1 - (j : ℝ) / J from sub_nonneg.mpr ((div_le_one hJp).mpr hjJ))
      (show (0 : ℝ) ≤ (j : ℝ) / J by positivity) (by ring)
    simp only [smul_eq_mul] at h4
    have h5 : (1 - (j : ℝ) / J) * Q + (j : ℝ) / J * t = Q + j * (d / J) := by
      rw [hd]; field_simp; ring
    rw [h5] at h4
    rw [hx]
    linarith
  have h4 := Finset.sum_le_sum h3
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.sum_mul, ← Finset.sum_div, hsum] at h4
  have hJp : (0 : ℝ) < J := by linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ d / J by positivity)
  have h6 : d / J * (J * G n Q + J * (J - 1) / 2 / J * x) =
      d * (G n Q + (J - 1) / (2 * J) * x) := by field_simp
  rw [h6] at h5
  have h7 : d * (G n Q + (J - 1) / (2 * J) * x) ≤ d * ((t + Q) / 2 + ζ / 4) := by
    have h8 : (t ^ 2 - Q ^ 2) / 2 = d * ((t + Q) / 2) := by rw [hd]; ring
    linarith
  have h8 := le_of_mul_le_mul_left h7 hd0
  have h9 : (J - 1) / (2 * J) * x ≤ d / 2 + ζ / 2 := by
    rw [hd]; linarith [h2.1]
  have h10 : (J - 1) * x ≤ J * (d + ζ) := by
    have h11 : (J - 1) / (2 * J) * x * (2 * J) = (J - 1) * x := by field_simp
    have h12 := mul_le_mul_of_nonneg_right h9 (show 0 ≤ 2 * (J : ℝ) by positivity)
    rw [h11] at h12
    linarith
  have hζ1 : ζ ≤ 1 := min_le_left _ _
  have hζ2 : ζ ≤ η / 8 := min_le_right _ _
  -- `J/(J-1) (d + ζ) ≤ d + ζ + η/4`
  have h13 : x ≤ d + ζ + η / 4 := by
    have h14 : (J - 1) * x ≤ (J - 1) * (d + ζ + η / 4) := by nlinarith
    exact le_of_mul_le_mul_left h14 (by linarith)
  have h15 := h2.2
  have h16 : G n t = G n Q + x := by rw [hx]; ring
  have h17 : t = Q + d := by rw [hd]; ring
  rw [h16, h17]
  linarith

theorem exists_time {κ Q : ℝ} (hκ : 0 < κ) (hQ : 0 < Q) (hQ1 : Q < 1) {G : ℕ → ℝ → ℝ}
    (hmono : ∀ n, MonotoneOn (G n) (Ici 0)) (hconc : ∀ n, ConcaveOn ℝ (Ici Q) (G n))
    (hin : ∀ x ∈ Ioc 0 Q, Tendsto (fun n => G n x) atTop (𝓝 x))
    (hup : ∀ t, Q < t → t ≤ 1 → ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, G n t ≤ t + η)
    (htail : ∀ n, ∀ r, Q ≤ r → 1 - Real.exp (-(κ * (r - Q))) ≤ G n r)
    (hlow : ∀ R : ℝ, 0 ≤ R → ∃ k : ℝ, 0 < k ∧ ∀ n, k * (1 - G n Q) ≤ 1 - G n (Q + R))
    {τ : ℕ → ℝ → ℝ} (hτ : ∀ n, ∀ v ∈ Ico (0 : ℝ) 1, 0 ≤ τ n v ∧ G n (τ n v) = v) :
    ∃ T : ℝ → ℝ, (∀ v ∈ Ico (0 : ℝ) 1, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun j => τ (φ j) v) atTop (𝓝 (T v))) ∧
      (∀ v ∈ Icc 0 Q, T v = v) ∧ MonotoneOn (fun v => T v - v) (Ico 0 1) ∧
      ∀ R : ℝ, ∃ v₀ ∈ Ioo Q 1, ∀ v ∈ Ico v₀ 1, R ≤ T v := by
  set U : Ultrafilter ℕ := Filter.hyperfilter ℕ with hU
  have hUle : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hev : ∀ {p : ℕ → Prop}, (∀ᶠ n in atTop, p n) → ∀ᶠ n in (U : Filter ℕ), p n :=
    fun h => h.filter_mono hUle
  -- comparison with the level
  have hlt : ∀ n, ∀ v ∈ Ico (0 : ℝ) 1, ∀ x, 0 ≤ x → G n x < v → x < τ n v := fun n v hv x hx h => by
    by_contra h1
    have h2 := hmono n (mem_Ici.mpr (hτ n v hv).1) (mem_Ici.mpr hx) (not_lt.mp h1)
    rw [(hτ n v hv).2] at h2
    linarith
  have hgt : ∀ n, ∀ v ∈ Ico (0 : ℝ) 1, ∀ x, 0 ≤ x → v < G n x → τ n v < x := fun n v hv x hx h => by
    by_contra h1
    have h2 := hmono n (mem_Ici.mpr hx) (mem_Ici.mpr (hτ n v hv).1) (not_lt.mp h1)
    rw [(hτ n v hv).2] at h2
    linarith
  -- the limit along the ultrafilter
  have hlim : ∀ v, ∃ x : ℝ, v ∈ Ico (0 : ℝ) 1 → Tendsto (fun n => τ n v) U (𝓝 x) := fun v => by
    by_cases hv : v ∈ Ico (0 : ℝ) 1
    · have h1v : 0 < 1 - v := by linarith [hv.2]
      set R := Q + κ⁻¹ * (-Real.log ((1 - v) / 2)) with hR
      have hlog : 0 ≤ -Real.log ((1 - v) / 2) := by
        have := Real.log_nonpos (by linarith : 0 ≤ (1 - v) / 2) (by linarith [hv.1])
        linarith
      have hQR : Q ≤ R := by
        have : 0 ≤ κ⁻¹ * (-Real.log ((1 - v) / 2)) := mul_nonneg (inv_pos.mpr hκ).le hlog
        linarith
      have hbd : ∀ n, τ n v ∈ Icc 0 R := fun n => by
        refine ⟨(hτ n v hv).1, (hgt n v hv R (hQ.le.trans hQR) ?_).le⟩
        have h2 := htail n R hQR
        have h3 : -(κ * (R - Q)) = Real.log ((1 - v) / 2) := by rw [hR]; field_simp; ring
        rw [h3, Real.exp_log (by linarith)] at h2
        linarith
      obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).ultrafilter_le_nhds
        (U.map fun n => τ n v) (by
          rw [Ultrafilter.coe_map, le_principal_iff]
          exact Filter.mem_map.mpr (Filter.univ_mem' hbd))
      exact ⟨x, fun _ => by rwa [Ultrafilter.coe_map] at hx⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose T hT using hlim
  have hge : ∀ v ∈ Ico (0 : ℝ) 1, ∀ x, 0 ≤ x → (∀ᶠ n in atTop, G n x < v) → x ≤ T v :=
    fun v hv x hx h => ge_of_tendsto (hT v hv) ((hev h).mono fun n hn => (hlt n v hv x hx hn).le)
  have hle : ∀ v ∈ Ico (0 : ℝ) 1, ∀ x, 0 ≤ x → (∀ᶠ n in atTop, v < G n x) → T v ≤ x :=
    fun v hv x hx h => le_of_tendsto (hT v hv) ((hev h).mono fun n hn => (hgt n v hv x hx hn).le)
  have hT0 : ∀ v ∈ Ico (0 : ℝ) 1, 0 ≤ T v := fun v hv =>
    ge_of_tendsto (hT v hv) (Eventually.of_forall fun n => (hτ n v hv).1)
  have hinQ := hin Q ⟨hQ, le_rfl⟩
  -- the identity below `Q`
  have hid : ∀ v ∈ Icc 0 Q, T v = v := fun v hv => by
    have hv1 : v ∈ Ico (0 : ℝ) 1 := ⟨hv.1, hv.2.trans_lt hQ1⟩
    refine le_antisymm ?_ ?_
    · refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
      rcases hv.2.lt_or_eq with hvQ | hvQ
      · set y := min r Q
        have hy : v < y := lt_min hr hvQ
        have hy0 : 0 < y := hv.1.trans_lt hy
        exact (hle v hv1 y hy0.le ((hin y ⟨hy0, min_le_right _ _⟩).eventually_const_lt hy)).trans
          (min_le_left _ _)
      · -- strictly above `Q` the functions are larger by a fixed amount
        have hrQ : Q < r := by rw [← hvQ]; exact hr
        refine hle v hv1 r (hQ.le.trans hrQ.le) ?_
        rw [hvQ]
        set R := max (r + 1) (Q + κ⁻¹ * (-Real.log ((1 - Q) / 2))) with hR
        have hRr : r < R := (by linarith : r < r + 1).trans_le (le_max_left _ _)
        have hRQ : Q < R := hrQ.trans hRr
        have hbig : ∀ n, (1 + Q) / 2 ≤ G n R := fun n => by
          have h2 := htail n R hRQ.le
          have h3 : -(κ * (R - Q)) ≤ Real.log ((1 - Q) / 2) := by
            have h4 : κ⁻¹ * (-Real.log ((1 - Q) / 2)) ≤ R - Q := by
              have := le_max_right (r + 1) (Q + κ⁻¹ * (-Real.log ((1 - Q) / 2)))
              rw [← hR] at this
              linarith
            have h5 := mul_le_mul_of_nonneg_left h4 hκ.le
            rw [← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul] at h5
            linarith
          have h4 := Real.exp_le_exp.mpr h3
          rw [Real.exp_log (by linarith)] at h4
          linarith
        set lam := (r - Q) / (R - Q) with hlam
        have hRQ' : 0 < R - Q := by linarith
        have hl0 : 0 < lam := div_pos (by linarith) hRQ'
        have hl1 : lam ≤ 1 := (div_le_one hRQ').mpr (by linarith)
        have hconv : ∀ n, (1 - lam) * G n Q + lam * ((1 + Q) / 2) ≤ G n r := fun n => by
          have h2 := (hconc n).2 (mem_Ici.mpr (le_refl Q)) (mem_Ici.mpr hRQ.le)
            (sub_nonneg.mpr hl1) hl0.le (by ring)
          simp only [smul_eq_mul] at h2
          have h3 : (1 - lam) * Q + lam * R = r := by rw [hlam]; field_simp; ring
          rw [h3] at h2
          have := mul_le_mul_of_nonneg_left (hbig n) hl0.le
          linarith
        have h2 : Tendsto (fun n => (1 - lam) * G n Q + lam * ((1 + Q) / 2)) atTop
            (𝓝 ((1 - lam) * Q + lam * ((1 + Q) / 2))) := (hinQ.const_mul _).add_const _
        have h3 : Q < (1 - lam) * Q + lam * ((1 + Q) / 2) := by nlinarith
        exact (h2.eventually_const_lt h3).mono fun n hn => hn.trans_le (hconv n)
    · refine le_of_forall_lt_imp_le_of_dense fun x hx => ?_
      rcases le_or_gt x 0 with hx0 | hx0
      · exact hx0.trans (hT0 v hv1)
      · exact hge v hv1 x hx0.le ((hin x ⟨hx0, hx.le.trans hv.2⟩).eventually_lt_const hx)
  -- the increments above `Q`
  have hinc : ∀ v w, Q ≤ v → v < w → w < 1 → w - v ≤ T w - T v := by
    intro v w hv hvw hw
    have hv1 : v ∈ Ico (0 : ℝ) 1 := ⟨hQ.le.trans hv, hvw.trans hw⟩
    have hw1 : w ∈ Ico (0 : ℝ) 1 := ⟨hv1.1.trans hvw.le, hw⟩
    have hmain : ∀ η : ℝ, 0 < η → Q + η ≤ 1 → ∀ ε : ℝ, 0 < ε → η + ε < w - v →
        w - v ≤ (1 + ε / η) * (T w - T v) + η + ε := by
      intro η hη hη1 ε hε hηε
      have hlimd : Tendsto (fun n => (1 + ε / η) * (τ n w - τ n v) + η + ε) U
          (𝓝 ((1 + ε / η) * (T w - T v) + η + ε)) :=
        ((((hT w hw1).sub (hT v hv1)).const_mul _).add_const _).add_const _
      refine ge_of_tendsto hlimd (hev ?_)
      filter_upwards [hup (Q + η) (by linarith) hη1 (ε / 2) (by linarith),
        hinQ.eventually_const_lt (show Q - ε / 2 < Q by linarith)] with n h1 h2
      have h3 : Q + η < τ n w := hlt n w hw1 _ (by linarith) (by linarith)
      have h4 : τ n v ≤ τ n w := by
        by_contra h5
        have h6 := hmono n (mem_Ici.mpr (hτ n w hw1).1) (mem_Ici.mpr (hτ n v hv1).1)
          (not_le.mp h5).le
        rw [(hτ n w hw1).2, (hτ n v hv1).2] at h6
        linarith
      set r := max (τ n v) (Q + η) with hr
      have hrQ : Q + η ≤ r := le_max_right _ _
      -- the slope beyond `Q + η`
      have hslope : ∀ x y : ℝ, Q + η ≤ x → x ≤ y → G n y - G n x ≤ (1 + ε / η) * (y - x) := by
        intro x y hx hxy
        rcases hxy.lt_or_eq with hxy | hxy
        swap
        · rw [hxy]; simp
        have hbase : (G n (Q + η) - G n Q) / (Q + η - Q) ≤ 1 + ε / η := by
          rw [add_sub_cancel_left, div_le_iff₀ hη]
          have : (1 + ε / η) * η = η + ε := by field_simp
          rw [this]; linarith
        have hs1 : (G n y - G n x) / (y - x) ≤ (G n (Q + η) - G n Q) / (Q + η - Q) := by
          rcases hx.lt_or_eq with hx' | hx'
          · exact ((hconc n).slope_anti_adjacent (mem_Ici.mpr (by linarith))
              (mem_Ici.mpr (by linarith)) hx' hxy).trans
              ((hconc n).slope_anti_adjacent (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by linarith))
                (by linarith) hx')
          · rw [← hx']
            rw [← hx'] at hxy
            exact (hconc n).slope_anti_adjacent (mem_Ici.mpr le_rfl)
              (mem_Ici.mpr (by linarith)) (by linarith) hxy
        have h5 := (div_le_iff₀ (by linarith : 0 < y - x)).mp (hs1.trans hbase)
        exact h5
      have hrw : r ≤ τ n w := max_le h4 h3.le
      have h5 := hslope r (τ n w) hrQ hrw
      rw [(hτ n w hw1).2] at h5
      have hc : 0 ≤ 1 + ε / η := by positivity
      have h6 : (1 + ε / η) * (τ n w - r) ≤ (1 + ε / η) * (τ n w - τ n v) :=
        mul_le_mul_of_nonneg_left (by linarith [le_max_left (τ n v) (Q + η)]) hc
      have h7 : G n r ≤ v + η + ε := by
        rcases le_total (Q + η) (τ n v) with h8 | h8
        · rw [hr, max_eq_left h8, (hτ n v hv1).2]; linarith
        · rw [hr, max_eq_right h8]; linarith
      linarith
    -- first `ε → 0`, then `η → 0`
    have hη' : ∀ η : ℝ, 0 < η → Q + η ≤ 1 → η < w - v → w - v ≤ (T w - T v) + η := by
      intro η hη hη1 hηw
      have h1 : Tendsto (fun ε : ℝ => (1 + ε / η) * (T w - T v) + η + ε) (𝓝[>] 0)
          (𝓝 ((1 + 0 / η) * (T w - T v) + η + 0)) := by
        refine (Continuous.tendsto ?_ 0).mono_left nhdsWithin_le_nhds
        fun_prop
      rw [zero_div, add_zero, add_zero, one_mul] at h1
      refine ge_of_tendsto h1 ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < w - v - η by linarith)] with ε hε
      exact hmain η hη hη1 ε hε.1 (by linarith [hε.2])
    refine le_of_forall_pos_le_add fun η hη => ?_
    set η' := min η (min (1 - Q) ((w - v) / 2))
    have h1 : 0 < η' := lt_min hη (lt_min (by linarith) (by linarith))
    have h2 : η' ≤ η := min_le_left _ _
    have h3 : η' ≤ 1 - Q := (min_le_right _ _).trans (min_le_left _ _)
    have h4 : η' ≤ (w - v) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith [hη' η' h1 (by linarith) (by linarith)]
  refine ⟨T, fun v hv => ?_, hid, ?_, fun R => ?_⟩
  · have h1 : MapClusterPt (T v) atTop fun n => τ n v :=
      ((hT v hv).mapClusterPt).mono hUle
    exact MapClusterPt.tendsto_subseq h1
  · have hmonoQ : ∀ v w, Q ≤ v → v ≤ w → w < 1 → T v - v ≤ T w - w := fun v w hv hvw hw => by
      rcases hvw.lt_or_eq with h1 | h1
      · linarith [hinc v w hv h1 hw]
      · rw [h1]
    intro v hv w hw hvw
    simp only
    rcases le_total w Q with h1 | h1
    · rw [hid v ⟨hv.1, hvw.trans h1⟩, hid w ⟨hw.1, h1⟩, sub_self, sub_self]
    · rcases le_total v Q with h2 | h2
      · rw [hid v ⟨hv.1, h2⟩, sub_self]
        have h3 := hmonoQ Q w le_rfl h1 hw.2
        rwa [hid Q ⟨hQ.le, le_rfl⟩, sub_self] at h3
      · exact hmonoQ v w h2 hvw hw.2
  · obtain ⟨k, hk, h1⟩ := hlow (max R 0) (le_max_right _ _)
    set v₁ := 1 - k * ((1 - Q) / 2) with hv₁
    have hv₁1 : v₁ < 1 := by
      have : 0 < k * ((1 - Q) / 2) := mul_pos hk (by linarith)
      linarith
    have h2 : max v₁ Q < 1 := max_lt hv₁1 hQ1
    refine ⟨(max v₁ Q + 1) / 2, ⟨by linarith [le_max_right v₁ Q], by linarith⟩, fun v hv => ?_⟩
    have hv1 : v ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hv.1, le_max_right v₁ Q], hv.2⟩
    have hvv₁ : v₁ < v := by linarith [hv.1, le_max_left v₁ Q]
    have h3 := hge v hv1 (Q + max R 0) (by linarith [le_max_right R 0]) (by
      filter_upwards [hinQ.eventually_lt_const (show Q < (1 + Q) / 2 by linarith)] with n hn
      have h4 := h1 n
      have h5 := mul_le_mul_of_nonneg_left (show (1 - Q) / 2 ≤ 1 - G n Q by linarith) hk.le
      linarith)
    linarith [le_max_left R 0]

end SpinGlass.Gap
