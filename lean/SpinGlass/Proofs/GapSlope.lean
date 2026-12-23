-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.GapInv
public import SpinGlass.Proofs.GapStable

/-! Moving a small mass from the maximum of the support upwards does not lower the functional. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass.Gap

variable {κ Q u : ℝ} {a : ℝ → ℝ} {ψ : Path 1 → ℝ} {p : Path 1 → Path 1} {b : ℕ → Levels}

/-- The quantile function with the value `r` from time `1 - δ` on. -/
def lifted (a : ℝ → ℝ) (δ r s : ℝ) : ℝ := if s < 1 - δ then a s else r

theorem lifted_quant (h : ParisiPath κ Q u a ψ p) {δ r : ℝ} (hr : Q ≤ r) (hr1 : r ≤ 1) :
    IsQuant (lifted a δ r) where
  mono := fun s hs t ht hst => by
    simp only [lifted]; split_ifs with h1 h2 h2
    · exact h.quant.mono hs ht hst
    · exact (h.le s hs).trans hr
    · linarith
    · exact le_rfl
  right := fun s hs => by
    by_cases h1 : s < 1 - δ
    · refine (h.quant.right s hs).congr_of_eventuallyEq ?_ (by simp [lifted, h1])
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h1)] with t ht
      simp [lifted, mem_Iio.mp ht]
    · refine (continuousWithinAt_const (b := r)).congr (fun t ht => ?_) (by simp [lifted, h1])
      have : ¬ t < 1 - δ := fun h2 => h1 (lt_of_le_of_lt (mem_Ici.mp ht) h2)
      simp [lifted, this]
  mem := fun s hs => by
    simp only [lifted]; split_ifs
    · exact h.quant.mem s hs
    · exact ⟨h.Q_pos.le.trans hr, hr1⟩

theorem ok_append : ∀ {l : Levels} {a' p' m q : ℝ}, Ok a' p' l → (∀ e ∈ l, e.1 < m) → a' < m →
    m < 1 → top p' l ≤ q → Ok a' p' (l ++ [(m, q)])
  | [], _, _, _, _, _, _, h1, h2, h3 => ⟨h1, h2, h3, trivial⟩
  | (_, _) :: _, _, _, _, _, hl, h0, _, h2, h3 =>
    ⟨hl.1, hl.2.1, hl.2.2.1, ok_append hl.2.2.2 (fun e he => h0 e (by simp [he]))
      (h0 (_, _) List.mem_cons_self) h2 h3⟩

theorem levelAt_append : ∀ {l : Levels} {p' m q s : ℝ}, (∀ e ∈ l, e.1 < m) →
    levelAt p' (l ++ [(m, q)]) s = if s < m then levelAt p' l s else q
  | [], _, _, _, _, _ => rfl
  | (m', q') :: l, p', m, q, s, h0 => by
    have h1 := h0 (m', q') (by simp)
    have ih := levelAt_append (p' := q') (q := q) (s := s) fun e he => h0 e (List.mem_cons_of_mem _ he)
    simp only [List.cons_append, levelAt, ih]
    simp only at h1
    split_ifs <;> first | rfl | linarith

theorem top_append : ∀ {l : Levels} {p' m q : ℝ}, top p' (l ++ [(m, q)]) = q
  | [], _, _, _ => rfl
  | (_, _) :: l, _, _, _ => top_append (l := l)

theorem lifted_approx (h : ParisiPath κ Q u a ψ p) (hb : Approx κ Q u a b) {δ r : ℝ}
    (hδ : 0 < δ) (hu : u < 1 - δ) (hr : Q ≤ r) :
    Approx κ r (1 - δ) (lifted a δ r) fun n => b n ++ [(1 - δ, 2 * κ * r)] := by
  have hκ := h.κ_pos
  have hlt : ∀ n, ∀ e ∈ b n, e.1 < 1 - δ := fun n e he => (hb.le_u n e he).trans_lt hu
  have hle : 2 * κ * Q ≤ 2 * κ * r := by nlinarith
  refine ⟨fun n => ok_append (hb.ok n) (hlt n) (by linarith [h.u_pos]) (by linarith)
    (by rw [hb.last n]; exact hle), fun n => top_append, fun n e he => ?_, fun n s hs => ?_, ?_⟩
  · rcases List.mem_append.mp he with h1 | h1
    · exact (hlt n e h1).le
    · rw [List.mem_singleton.mp h1]
  · rw [levelAt_append (hlt n)]
    split_ifs
    · exact ⟨(hb.mem n s hs).1, (hb.mem n s hs).2.trans hle⟩
    · exact ⟨by have := h.Q_pos; nlinarith, le_rfl⟩
  · filter_upwards [hb.lim] with s hs
    simp only [levelAt_append (hlt _), lifted]
    split_ifs
    · exact hs
    · exact tendsto_const_nhds

/-- The increase of the functional when the last value goes from `r` to `r'`. -/
theorem lift_step (h : ParisiPath κ Q u a ψ p) (hb : Approx κ Q u a b) {δ r r' : ℝ}
    (hδ : 0 < δ) (hu : u < 1 - δ) (hr : Q ≤ r) (hrr : r ≤ r') (hr1 : r' ≤ 1) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, κ * δ * (r' - r) *
        gam 0 (b n ++ [(1 - δ, 2 * κ * r)]) (2 * κ * r) 0 - η ≤
      ψ (onePath fun s => κ * lifted a δ r' s) - ψ (onePath fun s => κ * lifted a δ r s) := by
  have hκ := h.κ_pos
  have hd1 : δ < 1 := by linarith [h.u_pos]
  have hq := onePath_Q2 (lifted_quant h (δ := δ) hr (hrr.trans hr1)) hκ.le
  have hq' := onePath_Q2 (lifted_quant h (δ := δ) (hr.trans hrr) hr1) hκ.le
  have hap := lifted_approx h hb hδ hu hr
  set q := onePath fun s => κ * lifted a δ r s
  set q' := onePath fun s => κ * lifted a δ r' s
  have hv : ∀ n, (oneGrid (b n ++ [(1 - δ, 2 * κ * r)])).Valid := fun n =>
    oneGrid_valid ((hap.ok n).weaken (by norm_num)) ((hap.ok n).nonneg le_rfl)
  have h2 : ∀ n, Q2 (oneGrid (b n ++ [(1 - δ, 2 * κ * r)])).path := fun n => Grid.path_Q2 (hv n)
  have hlim : Tendsto (fun n => normTwo ((oneGrid (b n ++ [(1 - δ, 2 * κ * r)])).path - q)) atTop
      (𝓝 0) := by
    refine normTwo_tendsto (B := κ * r) (fun n => (h2 n).l2) hq.l2 (fun n s hs => ?_) ?_
    · have hm := hap.mem n s hs
      rw [onePath_path _ hs, frob_one, abs_of_nonneg (by linarith [hm.1])]
      linarith [hm.2]
    · filter_upwards [hap.lim, ae_restrict_mem unitTime_meas] with s hs hsu
      have h1 := (hs.div_const 2).smul_const (1 : Mat 1)
      have h3 : q s = (2 * κ * lifted a δ r s / 2) • (1 : Mat 1) := by
        simp only [q, onePath, indicator_of_mem hsu]; congr 1; ring
      rw [h3]
      exact h1.congr fun n => (onePath_path _ hsu).symm
  have hL : ∀ x, Q2 x → L2P (p x) := fun x hx =>
    (h.convex.slope x hx).1.l2_bdd (box_bound (h.convex.slope x hx).1 (h.convex.slope x hx).2)
  have hpair : ∀ n, pair (p (oneGrid (b n ++ [(1 - δ, 2 * κ * r)])).path) (q' - q) =
      κ * δ * (r' - r) * gam 0 (b n ++ [(1 - δ, 2 * κ * r)]) (2 * κ * r) 0 := fun n => by
    have h3 := one_level ((hap.ok n).weaken (a' := -1) (by norm_num)) ((hap.ok n).nonneg le_rfl)
    have h4 : ∀ s ∈ unitTime, dotM (p (oneGrid (b n ++ [(1 - δ, 2 * κ * r)])).path s) ((q' - q) s) =
        (Ico (1 - δ) 1).indicator (fun _ => κ * (r' - r) *
          gam 0 (b n ++ [(1 - δ, 2 * κ * r)]) (2 * κ * r) 0) s := fun s hs => by
      rw [h.convex.slope_step _ (hv n) _ h3.1 s hs, h3.2.2 s, levelAt_append
        fun e he => (hb.le_u n e he).trans_lt hu]
      simp only [q, q', Pi.sub_apply, onePath, indicator_of_mem hs, lifted]
      by_cases h5 : s < 1 - δ
      · rw [indicator_of_notMem (fun h6 => absurd h6.1 (not_le.mpr h5))]
        simp [h5, dotM]
      · rw [indicator_of_mem (show s ∈ Ico (1 - δ) 1 from ⟨not_lt.mp h5, hs.2⟩)]
        simp [h5, dotM]; ring
    rw [pair, setIntegral_congr_fun unitTime_meas h4, setIntegral_indicator measurableSet_Ico]
    have h6 : unitTime ∩ Ico (1 - δ) 1 = Ico (1 - δ) 1 :=
      inter_eq_right.mpr fun s hs => ⟨by linarith [hs.1], hs.2⟩
    rw [h6, setIntegral_const, Real.volume_real_Ico_of_le (by linarith)]
    simp only [smul_eq_mul]; ring
  have herr : Tendsto (fun n => 2 * normTwo ((oneGrid (b n ++ [(1 - δ, 2 * κ * r)])).path - q) *
      normTwo (q' - q)) atTop (𝓝 0) := by
    simpa using (hlim.const_mul 2).mul_const (normTwo (q' - q))
  filter_upwards [herr.eventually_lt_const hη] with n hn
  have h7 := h.convex.support q q' hq hq'
  have h8 := abs_pair_le ((hL _ (h2 n)).sub (hL _ hq)) (hq'.l2.sub hq.l2)
  have h9 := h.convex.slope_lip q _ hq (h2 n)
  rw [coin_radius, one_pow, mul_one] at h9
  rw [pair_sub_left (hL _ (h2 n)) (hL _ hq) (hq'.l2.sub hq.l2), hpair n] at h8
  have h10 := (le_abs_self _).trans (h8.trans
    (mul_le_mul_of_nonneg_right h9 (normTwo_nonneg (q' - q))))
  linarith

theorem lifted_self (h : ParisiPath κ Q u a ψ p) {δ : ℝ} (hu : u < 1 - δ) {s : ℝ}
    (hs : s ∈ unitTime) : lifted a δ Q s = a s := by
  simp only [lifted]; split_ifs with h1
  · rfl
  · exact (h.eq s ⟨by linarith [not_lt.mp h1], hs.2⟩).symm

theorem lifted_sq (h : ParisiPath κ Q u a ψ p) {δ t : ℝ} (hδ : 0 < δ) (hu : u < 1 - δ) :
    sqInt (lifted a δ t) - sqInt a = δ * (t ^ 2 - Q ^ 2) := by
  have hd1 : δ < 1 := by linarith [h.u_pos]
  have h1 : ∀ s ∈ unitTime, lifted a δ t s ^ 2 =
      a s ^ 2 + (Ico (1 - δ) 1).indicator (fun _ => t ^ 2 - Q ^ 2) s := fun s hs => by
    simp only [lifted]
    by_cases h2 : s < 1 - δ
    · rw [ite_eq_left h2, indicator_of_notMem fun h3 => absurd h3.1 (not_le.mpr h2), add_zero]
    · rw [ite_eq_right h2, indicator_of_mem (show s ∈ Ico (1 - δ) 1 from ⟨not_lt.mp h2, hs.2⟩),
        h.eq s ⟨by linarith [not_lt.mp h2], hs.2⟩]
      ring
  have hi : IntegrableOn (fun s => a s ^ 2) unitTime := by
    refine Integrable.of_bound ((aemeasurable_restrict_of_monotoneOn unitTime_meas
      h.quant.mono).pow_const 2).aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem unitTime_meas] with s hs
    have h4 := h.quant.mem s hs
    rw [Real.norm_eq_abs, abs_pow, sq_le_one_iff₀ (abs_nonneg _), abs_of_nonneg h4.1]
    exact h4.2
  have h6 : unitTime ∩ Ico (1 - δ) 1 = Ico (1 - δ) 1 :=
    inter_eq_right.mpr fun s hs => ⟨by linarith [hs.1], hs.2⟩
  rw [sqInt, setIntegral_congr_fun unitTime_meas h1, integral_add hi
    ((integrable_const _).indicator measurableSet_Ico), setIntegral_indicator measurableSet_Ico, h6,
    setIntegral_const, Real.volume_real_Ico_of_le (by linarith), sqInt]
  simp only [smul_eq_mul]; ring

theorem beyond_sum (h : ParisiPath κ Q u a ψ p) (hb : Approx κ Q u a b) {t : ℝ} (hQt : Q < t)
    (ht : t ≤ 1) {J : ℕ} (hJ : 0 < J) {η : ℝ} (hη : 0 < η) : ∀ᶠ n in atTop,
    (t - Q) / J * ∑ j ∈ Finset.range J, gam 0 (b n) (2 * κ * (Q + j * ((t - Q) / J))) 0 ≤
      (t ^ 2 - Q ^ 2) / 2 + η := by
  have hκ := h.κ_pos
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  set D := (t - Q) / J
  have hD : 0 < D := div_pos (by linarith) hJ'
  have hDJ : J * D = t - Q := by simp only [D]; field_simp
  have hK : ∀ j : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ l : Levels, Ok 0 0 l →
      (∀ e ∈ l, e.1 < 1 - δ) → |gam 0 (l ++ [(1 - δ, top 0 l + 2 * κ * (j * D))])
        (top 0 l + 2 * κ * (j * D)) 0 - gam 0 l (top 0 l + 2 * κ * (j * D)) 0| ≤ K * δ :=
    fun j => gam_stable (by positivity)
  choose K hK0 hK using hK
  set Z := D * ∑ j ∈ Finset.range J, K j
  have hZ : 0 ≤ Z := mul_nonneg hD.le (Finset.sum_nonneg fun j _ => hK0 j)
  obtain ⟨δ, hδ, hδu, hδZ⟩ : ∃ δ : ℝ, 0 < δ ∧ u < 1 - δ ∧ Z * δ ≤ η / 2 := by
    refine ⟨min ((1 - u) / 2) (η / (2 * (Z + 1))), lt_min (by linarith [h.u_lt]) (by positivity),
      by linarith [min_le_left ((1 - u) / 2) (η / (2 * (Z + 1))), h.u_lt], ?_⟩
    calc Z * _ ≤ (Z + 1) * (η / (2 * (Z + 1))) :=
          mul_le_mul (by linarith) (min_le_right _ _) (le_min (by linarith [h.u_lt])
            (by positivity)) (by linarith)
      _ = η / 2 := by field_simp
  have hd1 : δ < 1 := by linarith [h.u_pos]
  have hjle : ∀ j : ℕ, j ≤ J → Q + j * D ≤ 1 := fun j hj => by
    have : (j : ℝ) * D ≤ J * D := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hD.le
    linarith
  have hη' : 0 < κ * δ * (η / 2) / J := by positivity
  have hall : ∀ᶠ n in atTop, ∀ j ∈ Finset.range J, κ * δ * D *
      gam 0 (b n ++ [(1 - δ, 2 * κ * (Q + j * D))]) (2 * κ * (Q + j * D)) 0 - κ * δ * (η / 2) / J ≤
      ψ (onePath fun s => κ * lifted a δ (Q + (j + 1 : ℕ) * D) s) -
        ψ (onePath fun s => κ * lifted a δ (Q + j * D) s) := by
    rw [Filter.eventually_all_finset]
    intro j hj
    have h1 := lift_step h hb hδ hδu (r := Q + j * D) (r' := Q + (j + 1 : ℕ) * D)
      (by have : 0 ≤ (j : ℝ) * D := by positivity
          linarith) (by push_cast; linarith) (hjle _ (Finset.mem_range.mp hj)) hη'
    filter_upwards [h1] with n hn
    have h2 : Q + (j + 1 : ℕ) * D - (Q + j * D) = D := by push_cast; ring
    rwa [h2] at hn
  filter_upwards [hall] with n hn
  have h1 := Finset.sum_le_sum hn
  rw [Finset.sum_range_sub (fun j : ℕ => ψ (onePath fun s => κ * lifted a δ (Q + j * D) s)),
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at h1
  have h2 : (J : ℝ) * (κ * δ * (η / 2) / J) = κ * δ * (η / 2) := by field_simp
  have h3 : (onePath fun s => κ * lifted a δ (Q + (0 : ℕ) * D) s) = onePath fun s => κ * a s :=
    indicator_congr fun s hs => by
      simp only [Nat.cast_zero, zero_mul, add_zero, lifted_self h hδu hs]
  have h4 : Q + J * D = t := by rw [hDJ]; ring
  rw [h2, h3, h4] at h1
  have h5 := h.min _ (lifted_quant h (δ := δ) hQt.le ht)
  have h6 := lifted_sq h (t := t) hδ hδu
  have h7 : ∀ j ∈ Finset.range J, gam 0 (b n) (2 * κ * (Q + j * D)) 0 - K j * δ ≤
      gam 0 (b n ++ [(1 - δ, 2 * κ * (Q + j * D))]) (2 * κ * (Q + j * D)) 0 := fun j _ => by
    have h8 := hK j δ hδ hd1 (b n) (hb.ok n) fun e he => (hb.le_u n e he).trans_lt hδu
    have h9 : top 0 (b n) + 2 * κ * (j * D) = 2 * κ * (Q + j * D) := by rw [hb.last n]; ring
    rw [h9] at h8
    linarith [(abs_le.mp h8).1]
  have h10 := Finset.sum_le_sum h7
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at h10
  set S := ∑ j ∈ Finset.range J, gam 0 (b n) (2 * κ * (Q + j * D)) 0
  set S' := ∑ j ∈ Finset.range J,
    gam 0 (b n ++ [(1 - δ, 2 * κ * (Q + j * D))]) (2 * κ * (Q + j * D)) 0
  have h11 : κ * δ * (D * S') ≤ κ * δ * ((t ^ 2 - Q ^ 2) / 2 + η / 2) := by nlinarith
  have h12 : D * S' ≤ (t ^ 2 - Q ^ 2) / 2 + η / 2 := le_of_mul_le_mul_left h11 (by positivity)
  have h13 := mul_le_mul_of_nonneg_left h10 hD.le
  have h14 : D * (S - (∑ j ∈ Finset.range J, K j) * δ) = D * S - Z * δ := by simp only [Z]; ring
  linarith

end SpinGlass.Gap
