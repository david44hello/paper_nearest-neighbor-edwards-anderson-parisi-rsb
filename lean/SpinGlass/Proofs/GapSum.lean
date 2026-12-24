-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.GapLimit
public import SpinGlass.Proofs.GapDir

/-! The gain from a change of slope, summed over the sites. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass.Gap

variable {N : Network}

theorem avg_add (f g : Site N → ℝ) : avg N (fun x => f x + g x) = avg N f + avg N g := by
  simp only [avg, Finset.sum_add_distrib, add_div]
theorem avg_sub (f g : Site N → ℝ) : avg N (fun x => f x - g x) = avg N f - avg N g := by
  simp only [avg, Finset.sum_sub_distrib, sub_div]
theorem avg_mul (k : ℝ) (f : Site N → ℝ) : avg N (fun x => k * f x) = k * avg N f := by
  simp only [avg, ← Finset.mul_sum, mul_div_assoc]
theorem avg_mono {f g : Site N → ℝ} (h : ∀ x, f x ≤ g x) : avg N f ≤ avg N g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)
theorem avg_const (k : ℝ) : avg N (fun _ => k) = k := by
  have : (N.n : ℝ) ≠ 0 := by exact_mod_cast N.positive.ne'
  simp [avg]; field_simp

theorem L2P.sum {k : ℕ} {ι : Type*} {s : Finset ι} {f : ι → Path k} (h : ∀ i ∈ s, L2P (f i)) :
    L2P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using L2P.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem pair_sum_left {k : ℕ} {ι : Type*} {s : Finset ι} {f : ι → Path k} {g : Path k}
    (h : ∀ i ∈ s, L2P (f i)) (hg : L2P g) : pair (∑ i ∈ s, f i) g = ∑ i ∈ s, pair (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, pair_add_left (h i (by simp))
      (L2P.sum fun j hj => h j (by simp [hj])) hg, ih fun j hj => h j (by simp [hj])]

/-- Pairing of a mean of differences. -/
theorem pair_mean_left {k : ℕ} {X : Site N → Path k} (hX : ∀ x, L2P (X x)) {g : Path k}
    (hg : L2P g) (x : Site N) : pair (∑ y, N.S x y • X y - X x) g =
      ∑ y, N.S x y * pair (X y - X x) g := by
  rw [pair_sub_left (L2P.sum fun y _ => (hX y).smul _) (hX x) hg,
    pair_sum_left (fun y _ => (hX y).smul _) hg]
  have h1 : pair (X x) g = ∑ y, N.S x y * pair (X x) g := by
    rw [← Finset.sum_mul, N.row, one_mul]
  rw [h1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [pair_smul_left, pair_sub_left (hX y) (hX x) hg]
  ring

theorem tailOf_l2 (g v : ℝ) : L2P (tailOf g v) := fun i j => by
  have h : (fun s => tailOf g v s i j) =
      (Ico (1 / 2 : ℝ) 1).indicator fun _ => sym2 g (sg v * g) i j := by
    funext s
    by_cases hs : s ∈ Ico (1 / 2 : ℝ) 1
    · simp only [tailOf, indicator_of_mem hs]
    · simp only [tailOf, indicator_of_notMem hs, Matrix.zero_apply]
  rw [h]
  exact (memLp_const _).indicator measurableSet_Ico.nullMeasurableSet

theorem sg_sq (v : ℝ) : sg v * sg v = 1 := by rcases sg_cases v with h | h <;> rw [h] <;> norm_num

theorem tailOf_sq (g v : ℝ) : pair (tailOf g v) (tailOf g v) = 2 * g ^ 2 := by
  have h1 : ∀ s ∈ unitTime, dotM (tailOf g v s) (tailOf g v s) =
      (Ico (1 / 2 : ℝ) 1).indicator (fun _ => 4 * g ^ 2) s := fun s _ => by
    by_cases hs : s ∈ Ico (1 / 2 : ℝ) 1
    · simp only [tailOf, indicator_of_mem hs, dotM, sym2, Fin.sum_univ_two]
      simp
      linear_combination (2 * g ^ 2) * sg_sq v
    · simp only [tailOf, indicator_of_notMem hs]; simp [dotM]
  have h6 : unitTime ∩ Ico (1 / 2 : ℝ) 1 = Ico (1 / 2) 1 :=
    inter_eq_right.mpr fun s hs => ⟨by linarith [hs.1], hs.2⟩
  rw [pair, setIntegral_congr_fun unitTime_meas h1, setIntegral_indicator measurableSet_Ico, h6,
    setIntegral_const, Real.volume_real_Ico_of_le (by norm_num)]
  simp only [smul_eq_mul]; ring

/-- The off-diagonal entry on the upper half of the interval bounds the norm from below. -/
theorem off_entry {D : Path 2} (hD : L2P D) {e : ℝ}
    (h : ∀ s ∈ Ico (1 / 2 : ℝ) 1, D s 0 1 = e ∧ D s 1 0 = e) : e ^ 2 ≤ pair D D := by
  have hsub : Ico (1 / 2 : ℝ) 1 ⊆ unitTime := fun s hs => ⟨by linarith [hs.1], hs.2⟩
  have h1 := setIntegral_ge_of_const_le_real (μ := volume) (s := Ico (1 / 2 : ℝ) 1)
    (f := fun s => dotM (D s) (D s)) (c := 2 * e ^ 2) measurableSet_Ico (by simp) (fun s hs => ?_)
    ((show IntegrableOn _ unitTime from dotM_integrable hD hD).mono_set hsub)
  · have h2 := setIntegral_mono_set (dotM_integrable hD hD)
      (Eventually.of_forall fun s => dotM_self_nonneg (D s)) hsub.eventuallyLE
    rw [Real.volume_real_Ico_of_le (by norm_num)] at h1
    calc e ^ 2 = 2 * e ^ 2 * (1 - 1 / 2) := by ring
      _ ≤ _ := h1.trans h2
  · obtain ⟨h3, h4⟩ := h s hs
    simp only [dotM, Fin.sum_univ_two, h3, h4]
    nlinarith [mul_self_nonneg (D s 0 0), mul_self_nonneg (D s 1 1)]

variable {a : ℝ → ℝ}

theorem pp_l2 (ha : IsQuant a) (v : ℝ) : L2P (pairPath a v |v|) :=
  (pairPath_Q2 ha (Or.inl rfl)).l2

theorem pp_off (v : ℝ) {s : ℝ} (hs : s ∈ Ico (1 / 2 : ℝ) 1) :
    pairPath a v |v| s 0 1 = v ∧ pairPath a v |v| s 1 0 = v := by
  have hsu : s ∈ unitTime := ⟨by linarith [hs.1], hs.2⟩
  have h8 : ¬ s < 1 / 2 := not_lt.mpr hs.1
  rw [pairPath, indicator_of_mem hsu, offAt, ite_eq_right h8, sg_mul_abs]
  simp [sym2]

/-- `w = S p - p` controls `S r - r`. -/
theorem mean_sq_le (ha : IsQuant a) (r : Site N → ℝ) (x : Site N) :
    (r x - act N.S r x) ^ 2 ≤
      pair (∑ y, N.S x y • pairPath a (r y) |r y| - pairPath a (r x) |r x|)
        (∑ y, N.S x y • pairPath a (r y) |r y| - pairPath a (r x) |r x|) := by
  have h1 : ∀ s ∈ Ico (1 / 2 : ℝ) 1,
      (∑ y, N.S x y • pairPath a (r y) |r y| - pairPath a (r x) |r x|) s 0 1 =
        act N.S r x - r x ∧
      (∑ y, N.S x y • pairPath a (r y) |r y| - pairPath a (r x) |r x|) s 1 0 =
        act N.S r x - r x := fun s hs => by
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, Matrix.sub_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, (pp_off (a := a) _ hs).1, (pp_off (a := a) _ hs).2, act,
      and_self]
  have h2 := off_entry ((L2P.sum fun y _ => (pp_l2 ha (r y)).smul (N.S x y)).sub (pp_l2 ha (r x))) h1
  calc (r x - act N.S r x) ^ 2 = (act N.S r x - r x) ^ 2 := by ring
    _ ≤ _ := h2

theorem act_abs_le {r : Site N → ℝ} (hr : ∀ x, |r x| ≤ 1) (x : Site N) : |act N.S r x| ≤ 1 := by
  rw [act, ← N.row x]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [abs_mul, abs_of_nonneg (N.nonneg x y)]
  exact mul_le_of_le_one_right (N.nonneg x y) (hr y)

/-- The two Dirichlet forms. -/
theorem forms_le (ha : IsQuant a) {r : Site N → ℝ} (hr : ∀ x, |r x| ≤ 1) :
    matForm N (fun x => sym2 1 (r x)) - pathForm N (fun x => pairPath a (r x) |r x|) ≤
      avg N fun x => 2 + 2 * r x ^ 2 - pair (pairPath a (r x) |r x|) (pairPath a (r x) |r x|) := by
  have hL := fun x => pp_l2 ha (r x)
  have h1 := dirichlet N hL hL
  have h2 : pathForm N (fun x => pairPath a (r x) |r x|) = avg N fun x =>
      pair (pairPath a (r x) |r x|) (∑ y, N.S x y • pairPath a (r y) |r y| - pairPath a (r x) |r x|) +
        pair (pairPath a (r x) |r x|) (pairPath a (r x) |r x|) := by
    unfold pathForm
    congr 1; funext x
    rw [pair_comm (pairPath a (r x) |r x|) (_ - _), pair_mean_left hL (hL x)]
    have h3 : pair (pairPath a (r x) |r x|) (pairPath a (r x) |r x|) =
        ∑ y, N.S x y * pair (pairPath a (r x) |r x|) (pairPath a (r x) |r x|) := by
      rw [← Finset.sum_mul, N.row, one_mul]
    change ∑ y, N.S x y * pair (pairPath a (r x) |r x|) (pairPath a (r y) |r y|) = _
    rw [h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [pair_sub_left (hL y) (hL x) (hL x), pair_comm (pairPath a (r y) |r y|)]
    ring
  have h4 : matForm N (fun x => sym2 1 (r x)) = avg N fun x => 2 + 2 * r x ^ 2 -
      ∑ y, N.S x y * (r x - r y) ^ 2 := by
    have h5 : ∀ x, ∑ y, N.S x y * dotM (sym2 1 (r x)) (sym2 1 (r y)) =
        2 + r x ^ 2 + ∑ y, N.S x y * r y ^ 2 - ∑ y, N.S x y * (r x - r y) ^ 2 := fun x => by
      have h6 : (2 : ℝ) + r x ^ 2 = ∑ y, N.S x y * (2 + r x ^ 2) := by
        rw [← Finset.sum_mul, N.row, one_mul]
      rw [h6, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [dotM, sym2, Fin.sum_univ_two]; ring
    have h7 : ∑ x, ∑ y, N.S x y * r y ^ 2 = ∑ x, r x ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_mul]
      simp only [N.symm _ y, N.row, one_mul]
    simp only [matForm, avg, h5]
    congr 1
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, h7, ← Finset.mul_sum]
    ring
  have h8 : avg N (fun x => ∑ y, N.S x y *
      pair (pairPath a (r x) |r x| - pairPath a (r y) |r y|)
        (pairPath a (r x) |r x| - pairPath a (r y) |r y|)) ≤
      avg N fun x => 2 * ∑ y, N.S x y * (r x - r y) ^ 2 := by
    refine avg_mono fun x => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have := mul_le_mul_of_nonneg_left (pairPath_dist ha (hr x) (hr y)) (N.nonneg x y)
    linarith
  rw [avg_mul] at h8
  rw [h4, h2, avg_add, avg_sub, avg_sub, h1]
  linarith

/-- The tail does not lower the gain, except on the sites which are left out. -/
theorem tail_sum (ha : IsQuant a) {r : Site N → ℝ} (hr : ∀ x, |r x| ≤ 1) {v₀ G : ℝ}
    (h0 : 0 ≤ v₀) {g : ℝ → ℝ} (hg : MonotoneOn g (Icc 0 v₀))
    (hG : ∀ v ∈ Icc 0 v₀, 0 ≤ g v ∧ g v ≤ G) :
    avg N (fun x => if |r x| ≤ v₀ then
      pair (∑ y, N.S x y • pairPath a (r y) |r y| - pairPath a (r x) |r x|)
        (tailOf (g |r x|) (r x)) else 0) ≤
      4 * G * avg N fun x => if |r x| ≤ v₀ then 0 else 1 := by
  have hL := fun x => pp_l2 ha (r x)
  set T : Site N → Path 2 := fun x => tailOf (g (min |r x| v₀)) (r x)
  have hT : ∀ x, L2P (T x) := fun x => tailOf_l2 _ _
  have hmem : ∀ x, min |r x| v₀ ∈ Icc 0 v₀ := fun x =>
    ⟨le_min (abs_nonneg _) h0, min_le_right _ _⟩
  have hG0 : 0 ≤ G := (hG 0 ⟨le_rfl, h0⟩).1.trans (hG 0 ⟨le_rfl, h0⟩).2
  have h1 := dirichlet N hT hL
  have h2 : 0 ≤ avg N fun x => ∑ y, N.S x y *
      pair (T x - T y) (pairPath a (r x) |r x| - pairPath a (r y) |r y|) := by
    rw [← avg_const (N := N) 0]
    refine avg_mono fun x => Finset.sum_nonneg fun y _ => mul_nonneg (N.nonneg x y) ?_
    rw [pair_comm]
    exact tail_mono ha (hG _ (hmem x)).1 (hG _ (hmem y)).1
      (fun h => hg (hmem x) (hmem y) (min_le_min_right _ h))
      (fun h => hg (hmem y) (hmem x) (min_le_min_right _ h))
  have h3 : ∀ x, |pair (∑ y, N.S x y • pairPath a (r y) |r y| - pairPath a (r x) |r x|) (T x)| ≤
      4 * G := fun x => by
    rw [pair_mean_left hL (hT x)]
    have h4 : (4 * G : ℝ) = ∑ y, N.S x y * (4 * G) := by rw [← Finset.sum_mul, N.row, one_mul]
    rw [h4]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [abs_mul, abs_of_nonneg (N.nonneg x y)]
    refine mul_le_mul_of_nonneg_left ?_ (N.nonneg x y)
    refine (abs_pair_le ((hL y).sub (hL x)) (hT x)).trans ?_
    have h5 : normTwo (pairPath a (r y) |r y| - pairPath a (r x) |r x|) ≤ Real.sqrt 8 := by
      refine Real.sqrt_le_sqrt ((pairPath_dist ha (hr y) (hr x)).trans ?_)
      have := abs_le.mp (hr x); have := abs_le.mp (hr y)
      nlinarith
    have h6 : normTwo (T x) ≤ Real.sqrt (2 * G ^ 2) := by
      refine Real.sqrt_le_sqrt ?_
      rw [tailOf_sq]
      have := hG _ (hmem x)
      nlinarith [pow_le_pow_left₀ this.1 this.2 2]
    refine (mul_le_mul h5 h6 (normTwo_nonneg _) (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
    rw [← Real.sqrt_mul (by norm_num), show (8 : ℝ) * (2 * G ^ 2) = (4 * G) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have h7 : ∀ x, (if |r x| ≤ v₀ then
      pair (∑ y, N.S x y • pairPath a (r y) |r y| - pairPath a (r x) |r x|)
        (tailOf (g |r x|) (r x)) else 0) ≤
      pair (T x) (∑ y, N.S x y • pairPath a (r y) |r y| - pairPath a (r x) |r x|) +
        4 * G * (if |r x| ≤ v₀ then 0 else 1) := fun x => by
    split_ifs with h8
    · simp only [T, min_eq_left h8, pair_comm (tailOf _ _)]; linarith
    · have := (abs_le.mp (h3 x)).1
      rw [pair_comm] at this
      linarith
  have h9 := avg_mono h7
  rw [avg_add, avg_mul, h1] at h9
  linarith

/-- The gain. All constants depend on `c, η, K, G` only. -/
theorem pressure_sum {c η K G : ℝ} (hc : 0 < c) (hη : 0 < η) (hK : 0 ≤ K) (hG0 : 0 ≤ G) :
    ∃ e A : ℝ, 0 < e ∧ e < 1 ∧ 0 < A ∧ ∀ (N : Network) (r : Site N → ℝ) (a g : ℝ → ℝ) (v₀ P : ℝ),
      IsQuant a → (∀ x, |r x| ≤ 1) → 0 ≤ v₀ → MonotoneOn g (Icc 0 v₀) →
      (∀ v ∈ Icc 0 v₀, 0 ≤ g v ∧ g v ≤ G) → ∀ h : Site N → Path 2,
      (∀ x, h x = if |r x| ≤ v₀ then
        e • (∑ y, N.S x y • pairPath a (r y) |r y| - pairPath a (r x) |r x|) else 0) →
      c * (matForm N (fun x => sym2 1 (r x)) -
          pathForm N (fun x => pairPath a (r x) |r x| + h x)) -
        avg N (fun x => if |r x| ≤ v₀ then intercept c P a (r x) -
            pair (h x) ((2 * c) • (pairPath a (r x) |r x| + tailOf (g |r x|) (r x))) -
            K * pair (h x) (h x) else intercept c P a (r x) + η) ≤
        2 * P - A * sqNorm N (fun x => r x - act N.S r x) := by
  set e := min (1 / 2) (min (c / (c + K)) (η / (16 * c * (G + 1)))) with he
  have he0 : 0 < e := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have he1 : e < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have he2 : (c + K) * e ≤ c := by
    calc (c + K) * e ≤ (c + K) * (c / (c + K)) := mul_le_mul_of_nonneg_left
          ((min_le_right _ _).trans (min_le_left _ _)) (by positivity)
      _ = c := by field_simp
  have he3 : 8 * c * e * G ≤ η / 2 := by
    calc 8 * c * e * G ≤ 8 * c * e * (G + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 8 * c * (G + 1) * e := by ring
      _ ≤ 8 * c * (G + 1) * (η / (16 * c * (G + 1))) := mul_le_mul_of_nonneg_left
          ((min_le_right _ _).trans (min_le_right _ _)) (by positivity)
      _ = η / 2 := by field_simp; ring
  refine ⟨e, min (c * e) (η / 8), he0, he1, lt_min (by positivity) (by positivity), ?_⟩
  intro N r a g v₀ P ha hr h0 hg hG h hh
  have hL := fun x => pp_l2 ha (r x)
  set w : Site N → Path 2 := fun x =>
    ∑ y, N.S x y • pairPath a (r y) |r y| - pairPath a (r x) |r x| with hw
  have hSL : ∀ x, L2P (∑ y, N.S x y • pairPath a (r y) |r y|) := fun x =>
    L2P.sum fun y _ => (hL y).smul _
  have hwL : ∀ x, L2P (w x) := fun x => (hSL x).sub (hL x)
  have hhL : ∀ x, L2P (h x) := fun x => by
    rw [hh x]; split_ifs
    · exact (hwL x).smul _
    · exact L2P.zero
  have h1 := forms_le (N := N) ha hr
  have h2 := pathForm_add N hL hhL
  have h3 := pathForm_ge N hhL
  have h4 := tail_sum (N := N) ha hr h0 hg hG
  have h5 : ∀ x, 0 ≤ pair (w x) (w x) := fun x => pair_self_nonneg _
  -- the sites one by one
  have key : ∀ x, c * (2 + 2 * r x ^ 2 - pair (pairPath a (r x) |r x|) (pairPath a (r x) |r x|)) -
      c * (2 * pair (h x) (∑ y, N.S x y • pairPath a (r y) |r y|)) + c * pair (h x) (h x) -
      (if |r x| ≤ v₀ then intercept c P a (r x) -
            pair (h x) ((2 * c) • (pairPath a (r x) |r x| + tailOf (g |r x|) (r x))) -
            K * pair (h x) (h x) else intercept c P a (r x) + η) ≤
      2 * P + 2 * c * e * (if |r x| ≤ v₀ then pair (w x) (tailOf (g |r x|) (r x)) else 0) -
        η * (if |r x| ≤ v₀ then 0 else 1) - c * e * (if |r x| ≤ v₀ then pair (w x) (w x) else 0) :=
    fun x => by
    have h6 : intercept c P a (r x) = -2 * P +
        c * (2 + 2 * r x ^ 2 - pair (pairPath a (r x) |r x|) (pairPath a (r x) |r x|)) := by
      rw [intercept]; ring
    by_cases h7 : |r x| ≤ v₀
    · have h8 : h x = e • w x := (hh x).trans (ite_eq_left h7)
      simp only [ite_eq_left h7]
      have h9 : ∑ y, N.S x y • pairPath a (r y) |r y| = w x + pairPath a (r x) |r x| := by
        simp only [hw]; abel
      rw [h6, h8, h9]
      simp only [pair_smul_left, pair_smul_right]
      rw [pair_add_right (hwL x) (hwL x) (hL x), pair_add_right (hwL x) (hL x) (tailOf_l2 _ _)]
      have h10 : (c + K) * e * (e * pair (w x) (w x)) ≤ c * (e * pair (w x) (w x)) :=
        mul_le_mul_of_nonneg_right he2 (mul_nonneg he0.le (h5 x))
      nlinarith
    · have h8 : h x = 0 := (hh x).trans (ite_eq_right h7)
      simp only [ite_eq_right h7]
      rw [h6, h8]
      simp only [pair_zero_left]
      linarith
  have h11 := avg_mono key
  simp only [avg_add, avg_sub, avg_mul, avg_const] at h11
  -- the norm of `r - S r`
  have h12 : ∀ x, min (c * e) (η / 8) * (r x - act N.S r x) ^ 2 ≤
      c * e * (if |r x| ≤ v₀ then pair (w x) (w x) else 0) +
        η / 2 * (if |r x| ≤ v₀ then 0 else 1) := fun x => by
    split_ifs with h7
    · rw [mul_zero, add_zero]
      exact mul_le_mul (min_le_left _ _) (mean_sq_le ha r x) (sq_nonneg _) (by positivity)
    · have h13 := abs_le.mp (hr x)
      have h14 := abs_le.mp (act_abs_le hr x)
      have h15 : (r x - act N.S r x) ^ 2 ≤ 4 := by nlinarith
      have h16 := mul_le_mul (min_le_right (c * e) (η / 8)) h15 (sq_nonneg _) (by positivity)
      linarith
  have h17 := avg_mono h12
  simp only [avg_add, avg_mul] at h17
  have h18 : 0 ≤ avg N fun x => if |r x| ≤ v₀ then (0 : ℝ) else 1 := by
    have h30 := avg_mono (N := N) (f := fun _ => 0)
      (g := fun x => if |r x| ≤ v₀ then (0 : ℝ) else 1) fun x => by split_ifs <;> norm_num
    rwa [avg_const] at h30
  set ρ := avg N fun x => if |r x| ≤ v₀ then (0 : ℝ) else 1
  have h19 : 2 * c * e * (4 * G * ρ) ≤ η / 2 * ρ := by nlinarith
  have h20 : 2 * c * e * avg N (fun x => if |r x| ≤ v₀ then
      pair (w x) (tailOf (g |r x|) (r x)) else 0) ≤ 2 * c * e * (4 * G * ρ) :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  simp only [avg_sub, avg_add, avg_mul, avg_const] at h1
  rw [h2]
  unfold sqNorm
  have h21 := mul_le_mul_of_nonneg_left h1 hc.le
  have h22 := mul_le_mul_of_nonneg_left h3 hc.le
  linarith

end SpinGlass.Gap
