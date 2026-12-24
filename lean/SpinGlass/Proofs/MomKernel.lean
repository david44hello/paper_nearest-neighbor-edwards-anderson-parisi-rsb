-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.MomNorm

/-! The kernel of a partition with small cut: the comparison (6.4) and the bound (6.5) that
absorbs the form of `Π - S`. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass

variable (N : Network) {M : ℕ} (part : Site N → Fin M)

/-- Bin averages are constant on the bins. -/
theorem bin_const (v : Site N → ℝ) {x y : Site N} (h : part x = part y) :
    act (binKernel part) v x = act (binKernel part) v y := by
  unfold act binKernel
  simp only [h, binCard_congr h]

/-- The bin kernel is a projection. -/
theorem bin_proj (v : Site N → ℝ) (x : Site N) :
    act (binKernel part) (act (binKernel part) v) x = act (binKernel part) v x := by
  have h : ∀ y, binKernel part x y * act (binKernel part) v y =
      binKernel part x y * act (binKernel part) v x := by
    intro y
    by_cases hxy : part x = part y
    · rw [bin_const N part v hxy]
    · simp [binKernel, hxy]
  rw [act, Finset.sum_congr rfl fun y _ => h y, ← Finset.sum_mul, (binKernel_isKernel part).row,
    one_mul]

/-- Vectors with the same sum over each part have the same bin averages. -/
theorem bin_act_congr {v w : Site N → ℝ}
    (h : ∀ j, ∑ x ∈ Finset.univ.filter (fun x => part x = j), (v x - w x) = 0) (x : Site N) :
    act (binKernel part) v x = act (binKernel part) w x := by
  rw [← sub_eq_zero, ← act_sub]
  have h1 : act (binKernel part) (fun y => v y - w y) x = 1 / (binCard part x : ℝ) *
      ∑ y ∈ Finset.univ.filter (fun y => part y = part x), (v y - w y) := by
    unfold act binKernel
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hxy : part x = part y
    · simp [hxy]
    · rw [ite_eq_right hxy, ite_eq_right fun h' => hxy h'.symm, zero_mul]
  rw [h1, h, mul_zero]

/-- (6.4), first half. -/
theorem cut_left {v : Site N → ℝ} (hv : ∀ x, |v x| ≤ 1) :
    avg N (fun x => |act (binKernel part) v x - act N.S (act (binKernel part) v) x|) ≤
      2 * cut N part := by
  set p := act (binKernel part) v with hp
  have hp1 : ∀ x, |p x| ≤ 1 := abs_act_le (binKernel_isKernel part) hv
  unfold cut
  rw [← avg_mul]
  refine avg_mono N fun x => ?_
  have h1 : p x - act N.S p x = ∑ y, N.S x y * (p x - p y) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, N.row, one_mul]; rfl
  rw [h1, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  by_cases hxy : part x = part y
  · rw [hp, bin_const N part v hxy]; simp [hxy]
  · rw [ite_eq_right hxy, abs_mul, abs_of_nonneg (N.nonneg x y), mul_comm]
    refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) (N.nonneg x y)
    linarith [hp1 x, hp1 y]

/-- (6.4), second half, by duality. -/
theorem cut_right {v : Site N → ℝ} (hv : ∀ x, |v x| ≤ 1) :
    avg N (fun x => |act (binKernel part) v x - act (binKernel part) (act N.S v) x|) ≤
      2 * cut N part := by
  have hB := binKernel_isKernel part
  set d : Site N → ℝ := fun x => act (binKernel part) v x - act (binKernel part) (act N.S v) x
  set s : Site N → ℝ := fun x => if 0 ≤ d x then 1 else -1 with hs
  have hs1 : ∀ x, |s x| ≤ 1 := by intro x; simp only [hs]; split_ifs <;> simp
  have hsd : ∀ x, |d x| = s x * act (binKernel part) (fun y => v y - act N.S v y) x := by
    intro x
    rw [act_sub]
    change |d x| = s x * d x
    simp only [hs]
    split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (not_le.mp h), neg_one_mul]
  have h1 : avg N (fun x => |d x|) =
      avg N fun x => (act (binKernel part) s x - act N.S (act (binKernel part) s) x) * v x := by
    simp only [hsd]
    rw [act_symm N hB.symm]
    have h2 := act_symm N N.symm (act (binKernel part) s) v
    have e1 : (fun x => act (binKernel part) s x * (v x - act N.S v x)) = fun x =>
        act (binKernel part) s x * v x - act (binKernel part) s x * act N.S v x := by
      funext x; ring
    have e2 : (fun x => (act (binKernel part) s x - act N.S (act (binKernel part) s) x) * v x) =
        fun x => act (binKernel part) s x * v x - act N.S (act (binKernel part) s) x * v x := by
      funext x; ring
    rw [e1, e2, avg_sub, avg_sub, h2]
  rw [h1]
  refine le_trans (avg_mono N fun x => ?_) (cut_left N part hs1)
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hv x)

/-- (6.5). -/
theorem mode_bound {r : Site N → ℝ} (hr : ∀ x, |r x| ≤ 1) (t : ℝ) :
    gapForm N (binKernel part) r ≤
      sqNorm N (fun x => r x - act (mixKernel N.S (binKernel part) t) r x) + 22 * cut N part := by
  have hB := binKernel_isKernel part
  have hs0 := unitClamp_nonneg t
  have hs1 := unitClamp_le_one t
  set c := unitClamp t
  set e := cut N part
  set v := act (binKernel part) r with hv
  have hv1 : ∀ x, |v x| ≤ 1 := abs_act_le hB hr
  set w : Site N → ℝ := fun x => r x - v x with hw
  have hw2 : ∀ x, |w x| ≤ 2 := fun x => (abs_sub _ _).trans (by linarith [hr x, hv1 x])
  set q : Site N → ℝ := fun x => v x - act N.S v x with hq
  have hq1 : avg N (fun x => |q x|) ≤ 2 * e := cut_left N part hr
  -- products with `q` are small
  have hqb : ∀ (z : Site N → ℝ) (C : ℝ), 0 ≤ C → (∀ x, |z x| ≤ C) →
      |avg N fun x => z x * q x| ≤ C * (2 * e) := by
    intro z C hC hz
    calc _ ≤ avg N fun x => |z x * q x| := abs_avg_le N _
      _ ≤ avg N fun x => C * |q x| := avg_mono N fun x => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hz x) (abs_nonneg _)
      _ ≤ _ := by rw [avg_mul]; exact mul_le_mul_of_nonneg_left hq1 hC
  -- the profile splits into the bin averages and an orthogonal part
  have hvv : act (binKernel part) v = v := funext fun x => bin_proj N part r x
  have h1 : quad N (binKernel part) r = avg N fun x => v x * v x := by
    unfold quad
    rw [← hv]
    conv_lhs => rw [← hvv]
    rw [act_symm N hB.symm]
  have hwv : avg N (fun x => w x * v x) = 0 := by
    have h2 : avg N (fun x => r x * v x) = avg N fun x => v x * v x := h1
    have e1 : (fun x => w x * v x) = fun x => r x * v x - v x * v x := by funext x; ring
    rw [e1, avg_sub, h2, sub_self]
  have h2 : quad N N.S r = quad N N.S w + 2 * avg N (fun x => w x * act N.S v x) +
      avg N fun x => v x * act N.S v x := by
    have h3 := act_symm N N.symm v w
    have e1 : avg N (fun x => v x * act N.S w x) = avg N fun x => w x * act N.S v x := by
      rw [h3]; congr 1; funext x; ring
    have e2 : quad N N.S r = quad N N.S w + avg N (fun x => w x * act N.S v x) +
        avg N (fun x => v x * act N.S w x) + avg N fun x => v x * act N.S v x := by
      unfold quad
      rw [← avg_add, ← avg_add, ← avg_add]
      congr 1; funext x
      have e3 : act N.S r x = act N.S w x + act N.S v x := by
        rw [← act_add]; congr 1; funext y; simp [hw]
      rw [e3]; simp only [hw]; ring
    rw [e2, e1]; ring
  have h3 : avg N (fun x => w x * act N.S v x) = -avg N fun x => w x * q x := by
    have e1 : (fun x => w x * q x) = fun x => w x * v x - w x * act N.S v x := by
      funext x; simp only [hq]; ring
    rw [e1, avg_sub, hwv]; ring
  have h4 : avg N (fun x => v x * act N.S v x) =
      avg N (fun x => v x * v x) - avg N fun x => v x * q x := by
    rw [← avg_sub]; congr 1; funext x; simp only [hq]; ring
  have hgap : gapForm N (binKernel part) r ≤ -quad N N.S w + 10 * e := by
    have h5 := (abs_le.mp (hqb w 2 zero_le_two hw2)).2
    have h6 := (abs_le.mp (hqb v 1 zero_le_one hv1)).2
    unfold gapForm
    rw [h1, h2, h3, h4]
    linarith
  -- negative eigenvalues are absorbed
  have habs : -quad N N.S w ≤ sqNorm N fun x => w x - (1 - c) * act N.S w x := by
    have e1 : sqNorm N (fun x => w x - (1 - c) * act N.S w x) =
        sqNorm N w - 2 * (1 - c) * quad N N.S w + (1 - c) ^ 2 * sqNorm N (act N.S w) := by
      unfold sqNorm quad
      rw [← avg_mul, ← avg_mul, ← avg_sub, ← avg_add]
      congr 1; funext x; ring
    have h5 : |quad N N.S w| ≤ sqNorm N w := by
      have h6 := Real.sqrt_le_sqrt (sqNorm_act_le N N.isKernel w)
      have h7 := Real.sqrt_nonneg (sqNorm N w)
      have h8 := Real.mul_self_sqrt (sqNorm_nonneg N w)
      have h9 := avg_mul_le_sqrt N w (act N.S w)
      have h10 := avg_mul_le_sqrt N (fun x => -w x) (act N.S w)
      rw [sqNorm_neg] at h10
      have h11 : avg N (fun x => -w x * act N.S w x) = -quad N N.S w := by
        have := avg_mul N (-1) fun x => w x * act N.S w x
        unfold quad
        rw [neg_eq_neg_one_mul, ← this]
        congr 1; funext x; ring
      have h12 := mul_le_mul_of_nonneg_left h6 h7
      rw [abs_le]
      constructor
      · linarith
      · exact h9.trans (h12.trans h8.le)
    have h6 := sqNorm_nonneg N (act N.S w)
    have h7 : 0 ≤ (1 - c) ^ 2 * sqNorm N (act N.S w) := by positivity
    have h8 := abs_le.mp h5
    rw [e1]
    -- `|1 - 2 (1 - c)| ≤ 1`
    nlinarith [mul_nonneg hs0 (sub_nonneg.mpr h8.2), mul_nonneg hs0 (neg_le_iff_add_nonneg'.mp h8.1),
      mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr h8.2)]
  -- comparison of the two squares
  set y₁ : Site N → ℝ := fun x => r x - act (mixKernel N.S (binKernel part) t) r x with hy₁
  set y₂ : Site N → ℝ := fun x => w x - (1 - c) * act N.S w x with hy₂
  have hdiff : ∀ x, y₁ x - y₂ x = (1 - c) * q x := by
    intro x
    have e1 : act (mixKernel N.S (binKernel part) t) r x = (1 - c) * act N.S r x + c * v x := by
      simp only [hv]
      unfold act mixKernel
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    have e2 : act N.S w x = act N.S r x - act N.S v x := act_sub _ _ _ _
    simp only [hy₁, hy₂, hq]
    rw [e1, e2]
    simp only [hw]; ring
  have hb₁ : ∀ x, |y₁ x| ≤ 2 := fun x => (abs_sub _ _).trans (by
    linarith [hr x, abs_act_le (mixKernel_isKernel N.isKernel hB t) hr x])
  have hb₂ : ∀ x, |y₂ x| ≤ 4 := fun x => (abs_sub _ _).trans (by
    have h5 := abs_act_le N.isKernel hw2 x
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hs1)]
    have h6 : (1 - c) * |act N.S w x| ≤ 1 * 2 :=
      mul_le_mul (by linarith) h5 (abs_nonneg _) zero_le_one
    linarith [hw2 x])
  have hsq : sqNorm N y₂ - sqNorm N y₁ ≤ 12 * e := by
    have e1 : sqNorm N y₂ - sqNorm N y₁ = avg N fun x => (-(1 - c) * (y₂ x + y₁ x)) * q x := by
      unfold sqNorm
      rw [← avg_sub]
      congr 1; funext x
      have := hdiff x
      have e2 : y₂ x = y₁ x - (1 - c) * q x := by linarith
      rw [e2]; ring
    have h5 := (abs_le.mp (hqb (fun x => -(1 - c) * (y₂ x + y₁ x)) 6 (by norm_num) fun x => by
      rw [abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr hs1)]
      have h6 : |y₂ x + y₁ x| ≤ 6 := (abs_add_le _ _).trans (by linarith [hb₁ x, hb₂ x])
      calc (1 - c) * |y₂ x + y₁ x| ≤ 1 * 6 :=
            mul_le_mul (by linarith) h6 (abs_nonneg _) zero_le_one
        _ = 6 := one_mul 6)).2
    rw [e1]; linarith
  linarith

end SpinGlass
