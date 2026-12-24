-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.NetDefs
public import SpinGlass.Proofs.MomNet
public import SpinGlass.Proofs.MomEnergy

/-! A net for the image of the cube under a kernel with small entries, in the mean square of
every probability weight on the sites and with values in one finite set. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass.Aff

/-- A sparse vector whose image is close to the image of `a`, for a given weight. -/
private theorem sparse_weight {n : ℕ} (hn : 0 < n) {S : Fin n → Fin n → ℝ} (hK : IsKernel S) {b p : ℝ}
    (hb : 0 < b) (hS : ∀ x y, S x y ≤ b) (hp : 0 < p) (hp1 : p ≤ 1) {a : Fin n → ℝ}
    (ha : ∀ x, |a x| ≤ 1) {ω : Fin n → ℝ} (h0 : ∀ x, 0 ≤ ω x) (h1 : ∑ x, ω x = 1) :
    ∃ Y : Finset (Fin n), (Y.card : ℝ) ≤ 2 * p * n ∧
      ∑ x, ω x * (act S (fun y => if y ∈ Y then a y / p else 0) x - act S a x) ^ 2 ≤ 2 * b / p := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  let err : Finset (Fin n) → Fin n → ℝ := fun Y x =>
    act S (fun y => if y ∈ Y then a y / p else 0) x - act S a x
  have hone : ∀ x, subsetMean p Finset.univ (fun Y => err Y x ^ 2) ≤ b / p := by
    intro x
    have h1 : ∀ Y, err Y x ^ 2 =
        (0 + (∑ y ∈ Y, S x y * a y / p - ∑ y ∈ Finset.univ, S x y * a y)) ^ 2 := by
      intro Y
      simp only [err, act]
      rw [zero_add]
      congr 2
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y => y ∈ Y)]
      have h2 : ∑ y ∈ Finset.univ.filter (fun y => ¬ y ∈ Y),
          S x y * (if y ∈ Y then a y / p else 0) = 0 :=
        Finset.sum_eq_zero fun y hy => by simp [(Finset.mem_filter.mp hy).2]
      rw [h2, add_zero, Finset.filter_univ_mem]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [ite_eq_left hy]; ring
    simp only [h1]
    rw [subsetMean_sq hp.ne' Finset.univ (fun y => S x y * a y) 0]
    have h3 : ∑ y, (S x y * a y) ^ 2 ≤ b := by
      calc _ ≤ ∑ y, b * S x y := by
            refine Finset.sum_le_sum fun y _ => ?_
            have h4 : a y ^ 2 ≤ 1 := by
              rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (ha y)
            have h5 := hK.nonneg x y
            calc _ = S x y * S x y * a y ^ 2 := by ring
              _ ≤ S x y * S x y * 1 := by gcongr
              _ ≤ b * S x y := by rw [mul_one]; exact mul_le_mul_of_nonneg_right (hS x y) h5
        _ = b := by rw [← Finset.mul_sum, hK.row, mul_one]
    have h4 : 0 ≤ (1 - p) / p := div_nonneg (sub_nonneg.mpr hp1) hp.le
    have h5 : (1 - p) / p ≤ 1 / p := div_le_div_of_nonneg_right (by linarith) hp.le
    calc _ = (1 - p) / p * ∑ y, (S x y * a y) ^ 2 := by ring
      _ ≤ 1 / p * b := mul_le_mul h5 h3 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = b / p := by ring
  let W : Finset (Fin n) → ℝ := fun Y => ∑ x, ω x * err Y x ^ 2
  let F : Finset (Fin n) → ℝ := fun Y => p / b * W Y + 1 / (p * n) * (0 + Y.card)
  have hW0 : ∀ Y, 0 ≤ W Y := fun Y => Finset.sum_nonneg fun x _ => mul_nonneg (h0 x) (sq_nonneg _)
  have hmean : subsetMean p Finset.univ F ≤ 2 := by
    have h2 : subsetMean p Finset.univ W ≤ b / p := by
      change subsetMean p Finset.univ (fun Y => ∑ x, ω x * err Y x ^ 2) ≤ _
      rw [subsetMean_sum p Finset.univ Finset.univ fun x Y => ω x * err Y x ^ 2]
      calc _ ≤ ∑ x, ω x * (b / p) := Finset.sum_le_sum fun x _ => by
            rw [subsetMean_mul]; exact mul_le_mul_of_nonneg_left (hone x) (h0 x)
        _ = b / p := by rw [← Finset.sum_mul, h1, one_mul]
    change subsetMean p Finset.univ (fun Y => p / b * W Y + 1 / (p * n) * (0 + Y.card)) ≤ 2
    rw [subsetMean_add, subsetMean_mul, subsetMean_mul, subsetMean_card, Finset.card_univ,
      Fintype.card_fin]
    have h3 : p / b * subsetMean p Finset.univ W ≤ 1 := by
      calc _ ≤ p / b * (b / p) := by gcongr
        _ = 1 := by field_simp
    have h4 : 1 / (p * n) * (0 + p * n) = 1 := by field_simp; ring
    linarith
  obtain ⟨Y, -, hY⟩ := Finset.exists_min_image Finset.univ F Finset.univ_nonempty
  have hFY : F Y ≤ 2 := by
    have h2 := subsetMean_mono hp.le hp1 Finset.univ fun Z => hY Z (Finset.mem_univ Z)
    rw [subsetMean_const] at h2
    exact h2.trans hmean
  have h2 : 0 ≤ p / b * W Y := mul_nonneg (by positivity) (hW0 Y)
  have h3 : 0 ≤ 1 / (p * n) * (0 + (Y.card : ℝ)) := by positivity
  have hF : p / b * W Y + 1 / (p * n) * (0 + (Y.card : ℝ)) ≤ 2 := hFY
  refine ⟨Y, ?_, ?_⟩
  · have h4 : 1 / (p * n) * (0 + (Y.card : ℝ)) ≤ 2 := by linarith
    rw [zero_add, one_div, inv_mul_le_iff₀ (by positivity)] at h4
    linarith
  · have h4 : p / b * W Y ≤ 2 := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hb] at h4
    change W Y ≤ 2 * b / p
    rw [le_div_iff₀ hp]
    linarith

theorem exists_net {ρ : ℝ} (hρ : 0 < ρ) : ∃ (G : Finset ℝ) (b : ℝ), 0 < b ∧
    (∀ t ∈ G, |t| ≤ 1) ∧ ∀ (n : ℕ) (S : Fin n → Fin n → ℝ), 0 < n → IsKernel S →
      (∀ x y, S x y ≤ b) → ∃ net : Finset (Fin n → ℝ), (net.card : ℝ) ≤ Real.exp (ρ * n) ∧
        (∀ w ∈ net, ∀ x, w x ∈ G) ∧
        ∀ ω : Fin n → ℝ, (∀ x, 0 ≤ ω x) → ∑ x, ω x = 1 → ∀ u : Fin n → ℝ, (∀ x, |u x| ≤ 1) →
          ∃ w ∈ net, ∑ x, ω x * (act S u x - w x) ^ 2 ≤ ρ := by
  classical
  -- a grid of the interval
  obtain ⟨K, hK⟩ := exists_nat_gt (max 1 (16 / ρ))
  have hK1 : (1 : ℝ) < K := (le_max_left _ _).trans_lt hK
  have hK0 : (0 : ℝ) < K := by linarith
  have hKρ : 8 / (K : ℝ) ≤ ρ / 2 := by
    have := (le_max_right 1 (16 / ρ)).trans hK.le
    rw [div_le_iff₀ hρ] at this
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
  choose rd hrd using fun t => hgr (cl t) (hcl1 t)
  obtain ⟨p, hp, hp1, hent⟩ := exists_density (2 * K + 1) hρ
  refine ⟨Finset.univ.image gr, ρ * p / 8, by positivity, fun t ht => ?_, fun n S hn hS hb => ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
    exact hgr1 i
  let u : (Fin n → Option (Fin (2 * K + 1))) → Fin n → ℝ := fun c y => (c y).elim 0 fun i => gr i / p
  let net : Finset (Fin n → ℝ) := (Finset.univ.filter fun c : Fin n → Option (Fin (2 * K + 1)) =>
    ((Finset.univ.filter fun y => c y ≠ none).card : ℝ) ≤ 2 * p * n).image
      fun c x => gr (rd (act S (u c) x))
  refine ⟨net, ?_, fun w hw x => ?_, fun ω h0 h1 v hv => ?_⟩
  · have h1 : (net.card : ℝ) ≤ _ := Nat.cast_le.mpr Finset.card_image_le
    refine h1.trans ((sparse_count n (2 * K + 1) hp hp1).trans (Real.exp_le_exp.mpr ?_))
    gcongr
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_image_of_mem gr (Finset.mem_univ _)
  · choose ix hix using fun y => hgr (v y) (hv y)
    set a : Fin n → ℝ := fun y => gr (ix y) with ha
    obtain ⟨Y, hYc, hY⟩ := sparse_weight hn hS (b := ρ * p / 8) (by positivity) hb hp hp1
      (a := a) (fun y => hgr1 _) h0 h1
    let c : Fin n → Option (Fin (2 * K + 1)) := fun y => if y ∈ Y then some (ix y) else none
    have hc : (Finset.univ.filter fun y => c y ≠ none) = Y := by
      ext y; by_cases hy : y ∈ Y <;> simp [c, hy]
    have huc : u c = fun y => if y ∈ Y then a y / p else 0 := by
      funext y; by_cases hy : y ∈ Y <;> simp [u, c, hy, ha]
    refine ⟨fun x => gr (rd (act S (u c) x)), Finset.mem_image.mpr
      ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hc]; exact hYc⟩, rfl⟩, ?_⟩
    rw [← huc] at hY
    have h2 : ∀ x, (act S v x - gr (rd (act S (u c) x))) ^ 2 ≤
        8 * (1 / (K : ℝ)) ^ 2 + 2 * (act S (u c) x - act S a x) ^ 2 := fun x => by
      have h3 := hcl (act S v x) (act S (u c) x) (abs_act_le hS hv x)
      have h4 : |act S a x - act S v x| ≤ 1 / K := by
        rw [← act_sub]; exact abs_act_le hS hix x
      have h5 := hrd (act S (u c) x)
      have h6 : |act S v x - gr (rd (act S (u c) x))| ≤
          2 * (1 / K) + |act S (u c) x - act S a x| := by
        have e1 : act S v x - gr (rd (act S (u c) x)) = (act S v x - cl (act S (u c) x)) -
            (gr (rd (act S (u c) x)) - cl (act S (u c) x)) := by ring
        have e2 : act S v x - act S (u c) x =
            -(act S a x - act S v x) - (act S (u c) x - act S a x) := by ring
        have h7 : |act S v x - act S (u c) x| ≤ 1 / K + |act S (u c) x - act S a x| := by
          rw [e2]
          refine (abs_sub _ _).trans ?_
          rw [abs_neg]
          linarith
        rw [e1]
        refine (abs_sub _ _).trans ?_
        linarith
      have h8 : (act S v x - gr (rd (act S (u c) x))) ^ 2 ≤
          (2 * (1 / K) + |act S (u c) x - act S a x|) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h6 2
      have h9 := sq_abs (act S (u c) x - act S a x)
      nlinarith [sq_nonneg (2 * (1 / (K : ℝ)) - |act S (u c) x - act S a x|)]
    calc ∑ x, ω x * (act S v x - gr (rd (act S (u c) x))) ^ 2
        ≤ ∑ x, (ω x * (8 * (1 / (K : ℝ)) ^ 2) + 2 * (ω x * (act S (u c) x - act S a x) ^ 2)) :=
          Finset.sum_le_sum fun x _ => by
            have := mul_le_mul_of_nonneg_left (h2 x) (h0 x)
            linarith
      _ = 8 * (1 / (K : ℝ)) ^ 2 + 2 * ∑ x, ω x * (act S (u c) x - act S a x) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, h1, one_mul, ← Finset.mul_sum]
      _ ≤ 8 / K + 2 * (2 * (ρ * p / 8) / p) := by
          have h3 : (1 / (K : ℝ)) ^ 2 ≤ 1 / K := by
            have h5 : 1 / (K : ℝ) ≤ 1 := by rw [div_le_one hK0]; exact hK1.le
            have h6 : 0 < 1 / (K : ℝ) := by positivity
            nlinarith
          have h4 : 8 / (K : ℝ) = 8 * (1 / K) := by ring
          rw [h4]
          linarith
      _ ≤ ρ := by
          have h3 : 2 * (2 * (ρ * p / 8) / p) = ρ / 2 := by field_simp; norm_num
          rw [h3]
          linarith

end SpinGlass.Aff
