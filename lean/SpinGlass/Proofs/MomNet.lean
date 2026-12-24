-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.MomNorm

/-! A net of subexponential size for the image of the cube under a kernel with small entries. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass

/-- The mean over the random subsets of `U` that contain each point with probability `p`. -/
def subsetMean {n : ℕ} (p : ℝ) (U : Finset (Fin n)) (F : Finset (Fin n) → ℝ) : ℝ :=
  ∑ Y ∈ U.powerset, p ^ Y.card * (1 - p) ^ (U.card - Y.card) * F Y

theorem subsetMean_insert {n : ℕ} (p : ℝ) {U : Finset (Fin n)} {i : Fin n} (hi : i ∉ U)
    (F : Finset (Fin n) → ℝ) : subsetMean p (insert i U) F =
      (1 - p) * subsetMean p U F + p * subsetMean p U fun Y => F (insert i Y) := by
  unfold subsetMean
  rw [Finset.sum_powerset_insert hi, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun Y hY => ?_
    have h1 := Finset.card_le_card (Finset.mem_powerset.mp hY)
    rw [Finset.card_insert_of_notMem hi, Nat.succ_sub h1, pow_succ]; ring
  · refine Finset.sum_congr rfl fun Y hY => ?_
    have h1 : i ∉ Y := fun h => hi (Finset.mem_powerset.mp hY h)
    rw [Finset.card_insert_of_notMem hi, Finset.card_insert_of_notMem h1, Nat.succ_sub_succ, pow_succ]
    ring

theorem subsetMean_mono {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (U : Finset (Fin n))
    {F G : Finset (Fin n) → ℝ} (h : ∀ Y, F Y ≤ G Y) : subsetMean p U F ≤ subsetMean p U G :=
  Finset.sum_le_sum fun Y _ => mul_le_mul_of_nonneg_left (h Y)
    (mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp1) _))

theorem subsetMean_const {n : ℕ} (p : ℝ) (U : Finset (Fin n)) (c : ℝ) :
    subsetMean p U (fun _ => c) = c := by
  induction U using Finset.induction_on with
  | empty => simp [subsetMean]
  | insert i U hi ih => rw [subsetMean_insert p hi, ih]; ring

theorem subsetMean_card {n : ℕ} (p : ℝ) (U : Finset (Fin n)) (c : ℝ) :
    subsetMean p U (fun Y => c + Y.card) = c + p * U.card := by
  induction U using Finset.induction_on generalizing c with
  | empty => simp [subsetMean]
  | insert i U hi ih =>
    rw [subsetMean_insert p hi, ih]
    have h : subsetMean p U (fun Y => c + ((insert i Y).card : ℝ)) =
        subsetMean p U fun Y => (c + 1) + Y.card := by
      refine Finset.sum_congr rfl fun Y hY => ?_
      have h1 : i ∉ Y := fun h => hi (Finset.mem_powerset.mp hY h)
      beta_reduce
      rw [Finset.card_insert_of_notMem h1]; push_cast; ring
    rw [h, ih, Finset.card_insert_of_notMem hi]; push_cast; ring

/-- The second moment of a sampled sum about a shifted mean. -/
theorem subsetMean_sq {n : ℕ} {p : ℝ} (hp : p ≠ 0) (U : Finset (Fin n)) (α : Fin n → ℝ) (c : ℝ) :
    subsetMean p U (fun Y => (c + (∑ y ∈ Y, α y / p - ∑ y ∈ U, α y)) ^ 2) =
      c ^ 2 + (1 - p) / p * ∑ y ∈ U, α y ^ 2 := by
  induction U using Finset.induction_on generalizing c with
  | empty => simp [subsetMean]
  | insert i U hi ih =>
    rw [subsetMean_insert p hi]
    have h1 : subsetMean p U (fun Y => (c + (∑ y ∈ Y, α y / p - ∑ y ∈ insert i U, α y)) ^ 2) =
        subsetMean p U fun Y => ((c - α i) + (∑ y ∈ Y, α y / p - ∑ y ∈ U, α y)) ^ 2 := by
      refine Finset.sum_congr rfl fun Y _ => ?_
      rw [Finset.sum_insert hi]; ring
    have h2 : subsetMean p U (fun Y => (c + (∑ y ∈ insert i Y, α y / p - ∑ y ∈ insert i U, α y)) ^ 2) =
        subsetMean p U fun Y => ((c + α i / p - α i) + (∑ y ∈ Y, α y / p - ∑ y ∈ U, α y)) ^ 2 := by
      refine Finset.sum_congr rfl fun Y hY => ?_
      have h3 : i ∉ Y := fun h => hi (Finset.mem_powerset.mp hY h)
      beta_reduce
      rw [Finset.sum_insert hi, Finset.sum_insert h3]; ring
    rw [h1, h2, ih, ih, Finset.sum_insert hi]
    field_simp
    ring

theorem subsetMean_add {n : ℕ} (p : ℝ) (U : Finset (Fin n)) (F G : Finset (Fin n) → ℝ) :
    subsetMean p U (fun Y => F Y + G Y) = subsetMean p U F + subsetMean p U G := by
  unfold subsetMean
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun Y _ => by ring

theorem subsetMean_sum {n : ℕ} (p : ℝ) (U : Finset (Fin n)) {J : Type} (S : Finset J)
    (F : J → Finset (Fin n) → ℝ) :
    subsetMean p U (fun Y => ∑ j ∈ S, F j Y) = ∑ j ∈ S, subsetMean p U (F j) := by
  unfold subsetMean
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun Y _ => by rw [Finset.mul_sum]

theorem subsetMean_mul {n : ℕ} (p : ℝ) (U : Finset (Fin n)) (r : ℝ) (F : Finset (Fin n) → ℝ) :
    subsetMean p U (fun Y => r * F Y) = r * subsetMean p U F := by
  unfold subsetMean
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun Y _ => by ring

/-- A sparse vector whose image is close to the image of `a`. -/
theorem sparse_image (N : Network) {b p : ℝ} (hb : 0 < b) (hS : ∀ x y, N.S x y ≤ b) (hp : 0 < p)
    (hp1 : p ≤ 1) {a : Site N → ℝ} (ha : ∀ x, |a x| ≤ 1) : ∃ Y : Finset (Site N),
      (Y.card : ℝ) ≤ 2 * p * N.n ∧
      sqNorm N (fun x => act N.S (fun y => if y ∈ Y then a y / p else 0) x - act N.S a x) ≤
        2 * b / p := by
  have hn : (0 : ℝ) < N.n := by exact_mod_cast N.positive
  let err : Finset (Site N) → Site N → ℝ := fun Y x =>
    act N.S (fun y => if y ∈ Y then a y / p else 0) x - act N.S a x
  have hone : ∀ x, subsetMean p Finset.univ (fun Y => err Y x ^ 2) ≤ b / p := by
    intro x
    have h1 : ∀ Y, err Y x ^ 2 =
        (0 + (∑ y ∈ Y, N.S x y * a y / p - ∑ y ∈ Finset.univ, N.S x y * a y)) ^ 2 := by
      intro Y
      simp only [err, act]
      rw [zero_add]
      congr 2
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y => y ∈ Y)]
      have h2 : ∑ y ∈ Finset.univ.filter (fun y => ¬ y ∈ Y),
          N.S x y * (if y ∈ Y then a y / p else 0) = 0 :=
        Finset.sum_eq_zero fun y hy => by simp [(Finset.mem_filter.mp hy).2]
      rw [h2, add_zero, Finset.filter_univ_mem]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [ite_eq_left hy]; ring
    simp only [h1]
    rw [subsetMean_sq hp.ne' Finset.univ (fun y => N.S x y * a y) 0]
    have h3 : ∑ y, (N.S x y * a y) ^ 2 ≤ b := by
      calc _ ≤ ∑ y, b * N.S x y := by
            refine Finset.sum_le_sum fun y _ => ?_
            have h4 : a y ^ 2 ≤ 1 := by
              rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (ha y)
            have h5 := N.nonneg x y
            calc _ = N.S x y * N.S x y * a y ^ 2 := by ring
              _ ≤ N.S x y * N.S x y * 1 := by gcongr
              _ ≤ b * N.S x y := by rw [mul_one]; exact mul_le_mul_of_nonneg_right (hS x y) h5
        _ = b := by rw [← Finset.mul_sum, N.row, mul_one]
    have h4 : 0 ≤ (1 - p) / p := div_nonneg (sub_nonneg.mpr hp1) hp.le
    have h5 : (1 - p) / p ≤ 1 / p := div_le_div_of_nonneg_right (by linarith) hp.le
    calc _ = (1 - p) / p * ∑ y, (N.S x y * a y) ^ 2 := by ring
      _ ≤ 1 / p * b := mul_le_mul h5 h3 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = b / p := by ring
  -- both quantities are small in the mean, so they are small together for one subset
  by_contra hcon
  push Not at hcon
  have hbig : ∀ Y : Finset (Site N), 2 ≤ p / b * sqNorm N (err Y) + (0 + Y.card) * (1 / (p * N.n)) := by
    intro Y
    have h0 : 0 ≤ p / b * sqNorm N (err Y) :=
      mul_nonneg (by positivity) (avg_nonneg N fun _ => sq_nonneg _)
    have h0' : 0 ≤ (0 + (Y.card : ℝ)) * (1 / (p * N.n)) := by positivity
    by_cases h : (Y.card : ℝ) ≤ 2 * p * N.n
    · have h1 : 2 * b / p < sqNorm N (err Y) := hcon Y h
      have h2 : 2 ≤ p / b * sqNorm N (err Y) := by
        calc (2 : ℝ) = p / b * (2 * b / p) := by field_simp
          _ ≤ _ := by gcongr
      linarith
    · have h1 : 2 ≤ (0 + (Y.card : ℝ)) * (1 / (p * N.n)) := by
        rw [zero_add, mul_one_div, le_div_iff₀ (by positivity)]
        linarith [not_le.mp h]
      linarith
  have hstrict : ∃ Y : Finset (Site N), p / b * sqNorm N (err Y) + (0 + Y.card) * (1 / (p * N.n)) ≤ 2 := by
    by_contra h
    push Not at h
    have h1 := subsetMean_mono (n := N.n) hp.le hp1 Finset.univ fun Y => (h Y).le
    have h2 : subsetMean p (Finset.univ : Finset (Site N)) (fun Y => p / b * sqNorm N (err Y) +
        (0 + Y.card) * (1 / (p * N.n))) ≤ 2 := by
      rw [subsetMean_add, subsetMean_mul]
      have h3 : subsetMean p (Finset.univ : Finset (Site N)) (fun Y => sqNorm N (err Y)) ≤ b / p := by
        have h4 : ∀ Y, sqNorm N (err Y) = (N.n : ℝ)⁻¹ * ∑ x, err Y x ^ 2 := fun Y => by
          unfold sqNorm avg; rw [div_eq_inv_mul]
        simp only [h4]
        rw [subsetMean_mul, subsetMean_sum]
        calc _ ≤ (N.n : ℝ)⁻¹ * ∑ _x : Site N, b / p := by
              gcongr with x; exact hone x
          _ = b / p := by simp; field_simp
      have h5 : subsetMean p (Finset.univ : Finset (Site N)) (fun Y => (0 + (Y.card : ℝ)) *
          (1 / (p * N.n))) = 1 := by
        have h6 : (fun Y : Finset (Site N) => (0 + (Y.card : ℝ)) * (1 / (p * N.n))) =
            fun Y => 1 / (p * N.n) * (0 + (Y.card : ℝ)) := by funext Y; ring
        rw [h6, subsetMean_mul, subsetMean_card]
        simp; field_simp
      rw [h5]
      have h7 : p / b * subsetMean p (Finset.univ : Finset (Site N)) (fun Y => sqNorm N (err Y)) ≤
          p / b * (b / p) := by gcongr
      have h8 : p / b * (b / p) = 1 := by field_simp
      linarith
    -- strict inequality at every subset contradicts the bound of the mean
    have h9 : subsetMean p (Finset.univ : Finset (Site N)) (fun _ => (2 : ℝ)) <
        subsetMean p (Finset.univ : Finset (Site N)) fun Y => p / b * sqNorm N (err Y) +
          (0 + Y.card) * (1 / (p * N.n)) := by
      refine Finset.sum_lt_sum (fun Y _ => mul_le_mul_of_nonneg_left (h Y).le
        (mul_nonneg (pow_nonneg hp.le _) (pow_nonneg (sub_nonneg.mpr hp1) _)))
        ⟨Finset.univ, Finset.mem_powerset.mpr subset_rfl, ?_⟩
      rw [Nat.sub_self, pow_zero, mul_one]
      exact mul_lt_mul_of_pos_left (h Finset.univ) (pow_pos hp _)
    rw [subsetMean_const] at h9
    linarith
  obtain ⟨Y, hY⟩ := hstrict
  -- equality is excluded because one of the two terms exceeds two strictly
  have h0 : 0 ≤ p / b * sqNorm N (err Y) :=
    mul_nonneg (by positivity) (avg_nonneg N fun _ => sq_nonneg _)
  have h0' : 0 ≤ (0 + (Y.card : ℝ)) * (1 / (p * N.n)) := by positivity
  by_cases h : (Y.card : ℝ) ≤ 2 * p * N.n
  · have h1 : 2 * b / p < sqNorm N (err Y) := hcon Y h
    have h2 : 2 < p / b * sqNorm N (err Y) := by
      calc (2 : ℝ) = p / b * (2 * b / p) := by field_simp
        _ < _ := by gcongr
    linarith
  · have h1 : 2 < (0 + (Y.card : ℝ)) * (1 / (p * N.n)) := by
      rw [zero_add, mul_one_div, lt_div_iff₀ (by positivity)]
      linarith [not_le.mp h]
    linarith

/-- The number of functions with few values different from `none`. -/
theorem sparse_count (n K : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    ((Finset.univ.filter fun c : Fin n → Option (Fin K) =>
      ((Finset.univ.filter fun y => c y ≠ none).card : ℝ) ≤ 2 * p * n).card : ℝ) ≤
      Real.exp ((K * p + 2 * p * Real.log (1 / p)) * n) := by
  classical
  let sz : (Fin n → Option (Fin K)) → ℕ := fun c => (Finset.univ.filter fun y => c y ≠ none).card
  have hgen : ∑ c : Fin n → Option (Fin K), p ^ sz c = (1 + K * p) ^ n := by
    have h1 : ∀ c : Fin n → Option (Fin K), p ^ sz c = ∏ y, if c y ≠ none then p else 1 := by
      intro c
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    simp only [h1]
    have h2 := (Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Option (Fin K))))
      fun _ o => if o ≠ none then p else 1).symm
    rw [Fintype.piFinset_univ] at h2
    rw [h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [Fintype.sum_option]; simp
  have hL : 0 ≤ Real.log (1 / p) := Real.log_nonneg (by rw [le_div_iff₀ hp]; linarith)
  have hone : ∀ c ∈ Finset.univ.filter (fun c : Fin n → Option (Fin K) => (sz c : ℝ) ≤ 2 * p * n),
      (1 : ℝ) ≤ Real.exp (2 * p * Real.log (1 / p) * n) * p ^ sz c := by
    intro c hc
    have h1 := (Finset.mem_filter.mp hc).2
    have h2 : p ^ sz c = Real.exp (-(sz c * Real.log (1 / p))) := by
      rw [one_div, Real.log_inv, mul_neg, neg_neg, Real.exp_nat_mul, Real.exp_log hp]
    rw [h2, ← Real.exp_add]
    refine Real.one_le_exp ?_
    have h3 := mul_le_mul_of_nonneg_right h1 hL
    linarith
  calc _ = ∑ _c ∈ Finset.univ.filter (fun c : Fin n → Option (Fin K) => (sz c : ℝ) ≤ 2 * p * n), (1 : ℝ) := by
        simp [sz]
    _ ≤ ∑ c ∈ Finset.univ.filter (fun c : Fin n → Option (Fin K) => (sz c : ℝ) ≤ 2 * p * n),
          Real.exp (2 * p * Real.log (1 / p) * n) * p ^ sz c := Finset.sum_le_sum hone
    _ ≤ ∑ c : Fin n → Option (Fin K), Real.exp (2 * p * Real.log (1 / p) * n) * p ^ sz c :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
    _ = Real.exp (2 * p * Real.log (1 / p) * n) * (1 + K * p) ^ n := by rw [← Finset.mul_sum, hgen]
    _ ≤ Real.exp (2 * p * Real.log (1 / p) * n) * Real.exp (n * (K * p)) := by
        rw [Real.exp_nat_mul]
        gcongr
        linarith [Real.add_one_le_exp ((K : ℝ) * p)]
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- A small density for which the entropy is small. -/
theorem exists_density (K : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ K * p + 2 * p * Real.log (1 / p) ≤ θ := by
  -- `p log (1/p) ≤ √p`-type bound, with `p = q²`
  set q : ℝ := min 1 (θ / (K + 4)) with hq
  have hK : (0 : ℝ) < K + 4 := by positivity
  have hq0 : 0 < q := lt_min one_pos (by positivity)
  have hq1 : q ≤ 1 := min_le_left _ _
  refine ⟨q ^ 2, by positivity, pow_le_one₀ hq0.le hq1, ?_⟩
  have h1 : Real.log (1 / q ^ 2) = 2 * Real.log (1 / q) := by
    rw [← one_div_pow, Real.log_pow]; norm_num
  have h2 : Real.log (1 / q) ≤ 1 / q := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have h3 : q ^ 2 * Real.log (1 / q) ≤ q := by
    calc q ^ 2 * Real.log (1 / q) ≤ q ^ 2 * (1 / q) := by gcongr
      _ = q := by field_simp
  have h4 : K * q ^ 2 ≤ K * q := by
    have : q ^ 2 ≤ q := by nlinarith
    gcongr
  have h5 : (K + 4) * q ≤ θ := by
    calc (K + 4) * q ≤ (K + 4) * (θ / (K + 4)) := by gcongr; exact min_le_right _ _
      _ = θ := by field_simp
  rw [h1]; linarith

theorem image_net {θ : ℝ} (hθ : 0 < θ) : ∃ b : ℝ, 0 < b ∧ ∀ N : Network, (∀ x y, N.S x y ≤ b) →
    ∃ net : Finset (Site N → ℝ), (net.card : ℝ) ≤ Real.exp (θ * N.n) ∧
      (∀ w ∈ net, ∀ x, |w x| ≤ 1) ∧
      ∀ v : Site N → ℝ, (∀ x, |v x| ≤ 1) → ∃ w ∈ net, sqNorm N (fun x => act N.S v x - w x) ≤ θ := by
  classical
  -- a grid of the interval
  obtain ⟨K, hK⟩ := exists_nat_gt (max 1 (4 / θ))
  have hK1 : (1 : ℝ) < K := (le_max_left _ _).trans_lt hK
  have hK0 : (0 : ℝ) < K := by linarith
  have hKθ : 4 / (K : ℝ) ≤ θ := by
    have := (le_max_right 1 (4 / θ)).trans hK.le
    rw [div_le_iff₀ hθ] at this
    rw [div_le_iff₀ hK0]; linarith
  let gr : Fin (2 * K + 1) → ℝ := fun i => -1 + i / K
  have hgr1 : ∀ i, |gr i| ≤ 1 := by
    intro i
    have h1 : (i : ℝ) ≤ 2 * K := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
    have h2 : (i : ℝ) / K ≤ 2 := by rw [div_le_iff₀ hK0]; linarith
    have h3 : 0 ≤ (i : ℝ) / K := by positivity
    simp only [gr]; rw [abs_le]; constructor <;> linarith
  have hgr : ∀ t : ℝ, |t| ≤ 1 → ∃ i, |gr i - t| ≤ 1 / K := by
    intro t ht
    have h1 := abs_le.mp ht
    have h0 : 0 ≤ (t + 1) * K := mul_nonneg (by linarith) hK0.le
    have h2 := Nat.floor_le h0
    have h3 := Nat.lt_floor_add_one ((t + 1) * K)
    have h4 : ⌊(t + 1) * K⌋₊ < 2 * K + 1 := by
      refine Nat.lt_succ_iff.mpr (Nat.floor_le_of_le ?_)
      push_cast; nlinarith
    refine ⟨⟨_, h4⟩, ?_⟩
    simp only [gr]
    have h5 : -1 + (⌊(t + 1) * K⌋₊ : ℝ) / K - t = ((⌊(t + 1) * K⌋₊ : ℝ) - (t + 1) * K) / K := by
      field_simp; ring
    rw [h5, abs_div, abs_of_pos hK0]
    refine div_le_div_of_nonneg_right ?_ hK0.le
    rw [abs_le]; constructor <;> linarith
  obtain ⟨p, hp, hp1, hent⟩ := exists_density (2 * K + 1) hθ
  refine ⟨θ * p / 8, by positivity, fun N hN => ?_⟩
  have hn : (0 : ℝ) < N.n := by exact_mod_cast N.positive
  let u : (Site N → Option (Fin (2 * K + 1))) → Site N → ℝ := fun c y => (c y).elim 0 fun i => gr i / p
  let cl : ℝ → ℝ := fun t => max (-1) (min 1 t)
  have hcl1 : ∀ t, |cl t| ≤ 1 := fun t => abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hcl : ∀ s t : ℝ, |s| ≤ 1 → |s - cl t| ≤ |s - t| := by
    intro s t hs
    have h1 := abs_le.mp hs
    simp only [cl]
    rcases le_total t (-1) with h | h
    · rw [min_eq_right (by linarith), max_eq_left h, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; linarith
    · rcases le_total 1 t with h' | h'
      · rw [min_eq_left h', max_eq_right (by linarith), abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]; linarith
      · rw [min_eq_right h', max_eq_right h]
  let net : Finset (Site N → ℝ) := (Finset.univ.filter fun c : Site N → Option (Fin (2 * K + 1)) =>
    ((Finset.univ.filter fun y => c y ≠ none).card : ℝ) ≤ 2 * p * N.n).image
      fun c x => cl (act N.S (u c) x)
  refine ⟨net, ?_, ?_, fun v hv => ?_⟩
  · have h1 : (net.card : ℝ) ≤ _ := Nat.cast_le.mpr Finset.card_image_le
    refine h1.trans ((sparse_count N.n (2 * K + 1) hp hp1).trans (Real.exp_le_exp.mpr ?_))
    gcongr
  · intro w hw x
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hw
    exact hcl1 _
  · choose ix hix using fun y => hgr (v y) (hv y)
    set a : Site N → ℝ := fun y => gr (ix y) with ha
    obtain ⟨Y, hYc, hY⟩ := sparse_image N (b := θ * p / 8) (by positivity) hN hp hp1
      (a := a) fun y => hgr1 _
    let c : Site N → Option (Fin (2 * K + 1)) := fun y => if y ∈ Y then some (ix y) else none
    have hc : (Finset.univ.filter fun y => c y ≠ none) = Y := by
      ext y; by_cases hy : y ∈ Y <;> simp [c, hy]
    have huc : u c = fun y => if y ∈ Y then a y / p else 0 := by
      funext y; by_cases hy : y ∈ Y <;> simp [u, c, hy, ha]
    refine ⟨fun x => cl (act N.S (u c) x), Finset.mem_image.mpr
      ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hc]; exact hYc⟩, rfl⟩, ?_⟩
    -- the rounding error and the sampling error
    have h1 : ∀ x, (act N.S v x - cl (act N.S (u c) x)) ^ 2 ≤
        2 * (1 / (K : ℝ)) ^ 2 + 2 * (act N.S (u c) x - act N.S a x) ^ 2 := by
      intro x
      have h2 := hcl (act N.S v x) (act N.S (u c) x) (abs_act_le N.isKernel hv x)
      have h3 : |act N.S a x - act N.S v x| ≤ 1 / K := by
        rw [← act_sub]; exact abs_act_le N.isKernel hix x
      have h4 : (act N.S v x - cl (act N.S (u c) x)) ^ 2 ≤ (act N.S v x - act N.S (u c) x) ^ 2 :=
        sq_le_sq.mpr h2
      have h5 : (act N.S a x - act N.S v x) ^ 2 ≤ (1 / (K : ℝ)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
      nlinarith [sq_nonneg ((act N.S a x - act N.S v x) - (act N.S (u c) x - act N.S a x))]
    have h2 : sqNorm N (fun x => act N.S v x - cl (act N.S (u c) x)) ≤
        2 * (1 / (K : ℝ)) ^ 2 + 2 * sqNorm N (fun x => act N.S (u c) x - act N.S a x) := by
      refine (avg_mono N h1).trans (le_of_eq ?_)
      rw [avg_add, avg_const, avg_mul]; rfl
    rw [huc] at h2 ⊢
    have h3 : 2 * (θ * p / 8) / p = θ / 4 := by field_simp; norm_num
    rw [h3] at hY
    have h4 : (1 / (K : ℝ)) ^ 2 ≤ 1 / K := by
      have h5 : 1 / (K : ℝ) ≤ 1 := by rw [div_le_one hK0]; exact hK1.le
      have h6 : 0 < 1 / (K : ℝ) := by positivity
      nlinarith
    have h5 : 4 / (K : ℝ) = 4 * (1 / K) := by ring
    linarith

end SpinGlass
