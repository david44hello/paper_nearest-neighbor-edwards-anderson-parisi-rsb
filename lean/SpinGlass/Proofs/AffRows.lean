-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.AffNet

/-! A few rows of a kernel with small entries which see the mean square of every image. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass.Aff

/-- Sampling with replacement: one sample is good for all functions of a finite family. -/
private theorem exists_sample {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (net : Finset (Fin n → ℝ))
    (hnet : ∀ w ∈ net, ∀ x, |w x| ≤ 1) {A l : ℝ} (hA : (net.card : ℝ) ≤ Real.exp A) (h0 : 0 < l)
    (h1 : l ≤ 1) : ∃ X : Fin m → Fin n, ∀ w ∈ net,
      l * (m * ((∑ x, w x ^ 2) / n) - ∑ i, w (X i) ^ 2) ≤ A + m * l ^ 2 := by
  classical
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  let mu : (Fin n → ℝ) → ℝ := fun w => (∑ x, w x ^ 2) / n
  let f : (Fin n → ℝ) → Fin n → ℝ := fun w x => Real.exp (l * (mu w - w x ^ 2))
  have hone : ∀ w ∈ net, ∑ x, f w x ≤ n * Real.exp (l ^ 2) := fun w hw => by
    have hw2 : ∀ x, 0 ≤ w x ^ 2 ∧ w x ^ 2 ≤ 1 := fun x => ⟨sq_nonneg _, by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hnet w hw x)⟩
    have hmu : 0 ≤ mu w ∧ mu w ≤ 1 := by
      refine ⟨div_nonneg (Finset.sum_nonneg fun x _ => (hw2 x).1) hn0.le, ?_⟩
      rw [div_le_one hn0]
      calc ∑ x, w x ^ 2 ≤ ∑ _x : Fin n, (1 : ℝ) := Finset.sum_le_sum fun x _ => (hw2 x).2
        _ = n := by simp
    have hterm : ∀ x, f w x ≤ 1 + l * (mu w - w x ^ 2) + l ^ 2 := fun x => by
      have h2 : |mu w - w x ^ 2| ≤ 1 := abs_le.2 ⟨by linarith [(hw2 x).2], by linarith [(hw2 x).1]⟩
      have h3 : |l * (mu w - w x ^ 2)| ≤ 1 := by
        rw [abs_mul, abs_of_pos h0]; exact mul_le_one₀ h1 (abs_nonneg _) h2
      have h4 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le h3)).2
      have h5 : (l * (mu w - w x ^ 2)) ^ 2 ≤ l ^ 2 := by
        rw [mul_pow]
        refine mul_le_of_le_one_right (sq_nonneg l) ?_
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h2
      simp only [f]
      linarith
    calc ∑ x, f w x ≤ ∑ x, (1 + l * (mu w - w x ^ 2) + l ^ 2) := Finset.sum_le_sum fun x _ => hterm x
      _ = n * (1 + l ^ 2) + l * (n * mu w - ∑ x, w x ^ 2) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ = n * (1 + l ^ 2) := by
          have : n * mu w = ∑ x, w x ^ 2 := by simp only [mu]; field_simp
          rw [this]; ring
      _ ≤ n * Real.exp (l ^ 2) := by
          gcongr; linarith [Real.add_one_le_exp (l ^ 2)]
  let F : (Fin m → Fin n) → ℝ := fun X => ∑ w ∈ net, ∏ i, f w (X i)
  have hsum : ∑ X, F X ≤ (Fintype.card (Fin m → Fin n)) • (Real.exp A * Real.exp (m * l ^ 2)) := by
    have h2 : ∑ X, F X = ∑ w ∈ net, (∑ x, f w x) ^ m := by
      simp only [F]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun w _ => (Fintype.sum_pow (f w) m).symm
    rw [h2]
    calc ∑ w ∈ net, (∑ x, f w x) ^ m ≤ ∑ _w ∈ net, (n * Real.exp (l ^ 2)) ^ m :=
          Finset.sum_le_sum fun w hw => pow_le_pow_left₀
            (Finset.sum_nonneg fun x _ => (Real.exp_pos _).le) (hone w hw) m
      _ = net.card * ((n : ℝ) ^ m * Real.exp (m * l ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_pow, ← Real.exp_nat_mul]
      _ ≤ Real.exp A * ((n : ℝ) ^ m * Real.exp (m * l ^ 2)) := by gcongr
      _ = _ := by
          rw [nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
          push_cast; ring
  haveI : Nonempty (Fin m → Fin n) := ⟨fun _ => ⟨0, hn⟩⟩
  obtain ⟨X, -, hX⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) (f := F)
    (g := fun _ => Real.exp A * Real.exp (m * l ^ 2)) Finset.univ_nonempty (by
      rw [Finset.sum_const, Finset.card_univ]; exact hsum)
  refine ⟨X, fun w hw => ?_⟩
  have h2 : ∏ i, f w (X i) ≤ Real.exp (A + m * l ^ 2) := by
    rw [Real.exp_add]
    exact (Finset.single_le_sum (f := fun w => ∏ i, f w (X i))
      (fun w _ => Finset.prod_nonneg fun i _ => (Real.exp_pos _).le) hw).trans hX
  have h3 : ∏ i, f w (X i) = Real.exp (l * (m * mu w - ∑ i, w (X i) ^ 2)) := by
    simp only [f]
    rw [← Real.exp_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [h3] at h2
  exact Real.exp_le_exp.1 h2

/-- Two functions which are close in mean square have close mean squares. -/
private theorem square_close {n : ℕ} {ν z w : Fin n → ℝ} (h0 : ∀ x, 0 ≤ ν x) (h1 : ∑ x, ν x = 1)
    (hz : ∀ x, |z x| ≤ 1) (hw : ∀ x, |w x| ≤ 1) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (h : ∑ x, ν x * (z x - w x) ^ 2 ≤ r ^ 3 / 100) :
    |∑ x, ν x * z x ^ 2 - ∑ x, ν x * w x ^ 2| ≤ r / 5 := by
  have h2 : ∀ x, |ν x * z x ^ 2 - ν x * w x ^ 2| ≤
      r / 10 * ν x + 10 / r * (ν x * (z x - w x) ^ 2) := fun x => by
    have h3 : ν x * z x ^ 2 - ν x * w x ^ 2 = ν x * ((z x - w x) * (z x + w x)) := by ring
    have h4 : |z x + w x| ≤ 2 := (abs_add_le _ _).trans (by linarith [hz x, hw x])
    have h5 : |(z x - w x) * (z x + w x)| ≤ r / 10 + 10 / r * (z x - w x) ^ 2 := by
      rw [abs_mul]
      have h6 : |z x - w x| * |z x + w x| ≤ |z x - w x| * 2 :=
        mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
      have h7 : |z x - w x| * 2 ≤ r / 10 + 10 / r * |z x - w x| ^ 2 := by
        have h8 : r / 10 + 10 / r * |z x - w x| ^ 2 - |z x - w x| * 2 =
            10 / r * (|z x - w x| - r / 10) ^ 2 := by field_simp; ring
        have h9 : 0 ≤ 10 / r * (|z x - w x| - r / 10) ^ 2 := by positivity
        linarith
      rw [sq_abs] at h7
      linarith
    rw [h3, abs_mul, abs_of_nonneg (h0 x)]
    have := mul_le_mul_of_nonneg_left h5 (h0 x)
    linarith
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ => h2 x).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1]
  have h3 : 10 / r * ∑ x, ν x * (z x - w x) ^ 2 ≤ 10 / r * (r ^ 3 / 100) := by gcongr
  have h4 : 10 / r * (r ^ 3 / 100) = r ^ 2 / 10 := by field_simp; ring
  nlinarith

theorem exists_rows {ρ : ℝ} (hρ : 0 < ρ) : ∃ b : ℝ, 0 < b ∧
    ∀ (n : ℕ) (S : Fin n → Fin n → ℝ), 0 < n → IsKernel S → (∀ x y, S x y ≤ b) →
      ∃ (T : Finset (Fin n)) (ω : Fin n → ℝ), (T.card : ℝ) ≤ ρ * n ∧ (∀ x, 0 ≤ ω x) ∧
        (∀ x, x ∉ T → ω x = 0) ∧ ∑ x, ω x = 1 ∧
        ∀ u : Fin n → ℝ, (∀ x, |u x| ≤ 1) →
          (∑ x, act S u x ^ 2) / n ≤ ∑ x, ω x * act S u x ^ 2 + ρ := by
  classical
  set r : ℝ := min ρ 1 with hr
  have hr0 : 0 < r := lt_min hρ one_pos
  have hr1 : r ≤ 1 := min_le_right _ _
  have hrρ : r ≤ ρ := min_le_left _ _
  obtain ⟨G, b₀, hb₀, hG, hnet⟩ := exists_net (show 0 < r ^ 3 / 200 by positivity)
  refine ⟨min b₀ (r / 2), lt_min hb₀ (by positivity), fun n S hn hS hb => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlarge : 1 ≤ r * n / 2 := by
    have x : Fin n := ⟨0, hn⟩
    calc (1 : ℝ) = ∑ y, S x y := (hS.row x).symm
      _ ≤ ∑ _y : Fin n, r / 2 := Finset.sum_le_sum fun y _ => (hb x y).trans (min_le_right _ _)
      _ = _ := by simp; ring
  obtain ⟨net, hcard, hval, happ⟩ := hnet n S hn hS fun x y => (hb x y).trans (min_le_left _ _)
  set m : ℕ := ⌈r * n / 2⌉₊ with hm
  have hm1 : r * n / 2 ≤ m := Nat.le_ceil _
  have hm2 : (m : ℝ) ≤ r * n := by
    have := Nat.ceil_lt_add_one (show 0 ≤ r * n / 2 by positivity)
    linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have hw1 : ∀ w ∈ net, ∀ x, |w x| ≤ 1 := fun w hw x => hG _ (hval w hw x)
  obtain ⟨X, hX⟩ := exists_sample hn (by exact_mod_cast hm0 : 0 < m) net hw1 hcard
    (l := r / 4) (by positivity) (by linarith)
  let ω : Fin n → ℝ := fun x => (∑ i, if X i = x then (1 : ℝ) else 0) / m
  have hω0 : ∀ x, 0 ≤ ω x := fun x =>
    div_nonneg (Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num) hm0.le
  have hωf : ∀ f : Fin n → ℝ, ∑ x, ω x * f x = (∑ i, f (X i)) / m := fun f => by
    simp only [ω, div_mul_eq_mul_div, Finset.sum_mul]
    rw [← Finset.sum_div, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have hω1 : ∑ x, ω x = 1 := by
    have := hωf fun _ => 1
    simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    rw [this, div_self hm0.ne']
  refine ⟨Finset.univ.image X, ω, ?_, hω0, fun x hx => ?_, hω1, fun u hu => ?_⟩
  · have h1 : ((Finset.univ.image X).card : ℝ) ≤ m := by
      exact_mod_cast Finset.card_image_le.trans (by simp)
    calc _ ≤ (m : ℝ) := h1
      _ ≤ r * n := hm2
      _ ≤ ρ * n := by gcongr
  · have h1 : ∀ i, X i ≠ x := fun i h => hx (Finset.mem_image.2 ⟨i, Finset.mem_univ _, h⟩)
    simp [ω, h1]
  · set z := act S u with hz
    have hz1 : ∀ x, |z x| ≤ 1 := abs_act_le hS hu
    obtain ⟨w, hw, hclose⟩ := happ (fun x => (1 / n + ω x) / 2)
      (fun x => by have := hω0 x; positivity) (by
        rw [← Finset.sum_div, Finset.sum_add_distrib, hω1]
        simp [hn0.ne']) u hu
    have hsplit : ∑ x, (1 / (n : ℝ) + ω x) / 2 * (z x - w x) ^ 2 =
        (∑ x, 1 / (n : ℝ) * (z x - w x) ^ 2) / 2 + (∑ x, ω x * (z x - w x) ^ 2) / 2 := by
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hsplit] at hclose
    have hp1 : 0 ≤ ∑ x, 1 / (n : ℝ) * (z x - w x) ^ 2 :=
      Finset.sum_nonneg fun x _ => by positivity
    have hp2 : 0 ≤ ∑ x, ω x * (z x - w x) ^ 2 :=
      Finset.sum_nonneg fun x _ => mul_nonneg (hω0 x) (sq_nonneg _)
    have hc1 := square_close (ν := fun _ => 1 / (n : ℝ)) (fun _ => by positivity) (by simp [hn0.ne'])
      hz1 (hw1 w hw) hr0 hr1 (by linarith)
    have hc2 := square_close hω0 hω1 hz1 (hw1 w hw) hr0 hr1 (by linarith)
    have hs := hX w hw
    rw [hωf fun x => w x ^ 2] at hc2
    have hmean : (∑ x, w x ^ 2) / n ≤ (∑ i, w (X i) ^ 2) / m + r / 2 := by
      set μ := (∑ x, w x ^ 2) / n
      set σ := ∑ i, w (X i) ^ 2
      have h2 : r ^ 3 / 200 * n ≤ r ^ 2 / 100 * m := by nlinarith [sq_nonneg r]
      have h3 : r / 4 * (m * μ - σ) ≤ r ^ 2 / 100 * m + m * (r / 4) ^ 2 := hs.trans (by linarith)
      have h4 : m * μ - σ ≤ r / 2 * m := by
        have h5 : r / 4 * (m * μ - σ) ≤ r / 4 * (r / 2 * m) := by
          refine h3.trans ?_
          have : 0 ≤ r ^ 2 * m := by positivity
          nlinarith
        exact le_of_mul_le_mul_left h5 (by positivity)
      rw [div_add' _ _ _ hm0.ne', le_div_iff₀ hm0]
      linarith
    have e1 : ∑ x, 1 / (n : ℝ) * z x ^ 2 = (∑ x, z x ^ 2) / n := by
      rw [← Finset.mul_sum]; ring
    have e2 : ∑ x, 1 / (n : ℝ) * w x ^ 2 = (∑ x, w x ^ 2) / n := by
      rw [← Finset.mul_sum]; ring
    rw [e1, e2] at hc1
    have := (abs_le.1 hc1).2
    have := (abs_le.1 hc2).1
    linarith

end SpinGlass.Aff
