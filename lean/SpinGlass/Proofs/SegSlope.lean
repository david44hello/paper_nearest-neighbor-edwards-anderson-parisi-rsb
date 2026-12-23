-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Mathlib

/-! A slope with a two-sided quadratic remainder is Lipschitz. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open Set
namespace SpinGlass

/-- `b` is a symmetric nonnegative form. The remainder of `ψ` with slope `p` on the set `U`
is between `0` and `C b(d,d)`. Around the segment `[x,y]` there is some room in `U` in the
directions of differences of slopes. -/
theorem slope_lipschitz {V : Type*} [AddCommGroup V] [Module ℝ V] (b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hs : ∀ v w, b v w = b w v) (hn : ∀ v, 0 ≤ b v v) {U : Set V} {ψ : V → ℝ} {p : V → V} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ x ∈ U, ∀ y ∈ U, 0 ≤ ψ y - ψ x - b (p x) (y - x) ∧
      ψ y - ψ x - b (p x) (y - x) ≤ C * b (y - x) (y - x))
    {x y : V} (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ U) {r : ℝ} (hr : 0 < r)
    (room : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x' ∈ U, ∀ y' ∈ U, ∀ c : ℝ,
      b (c • (p y' - p x')) (c • (p y' - p x')) ≤ r ^ 2 →
        x + t • (y - x) - c • (p y' - p x') ∈ U) :
    b (p y - p x) (p y - p x) ≤ (2 * C) ^ 2 * b (y - x) (y - x) := by
  have hquad : ∀ (v w : V) (t : ℝ),
      b (v + t • w) (v + t • w) = b v v + 2 * t * b v w + t ^ 2 * b w w := by
    intro v w t
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hs w v]
    ring
  have hneg : ∀ v : V, b (-v) (-v) = b v v := by
    intro v
    simp only [map_neg, LinearMap.neg_apply, neg_neg]
  have hsmul : ∀ (c : ℝ) (v : V), b (c • v) (c • v) = c ^ 2 * b v v := by
    intro c v
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hsmul_sqrt : ∀ (c : ℝ) (v : V), 0 ≤ c →
      Real.sqrt (b (c • v) (c • v)) = c * Real.sqrt (b v v) := by
    intro c v hc
    rw [hsmul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  have hcs : ∀ v w : V, (b v w) ^ 2 ≤ b v v * b w w := by
    intro v w
    by_cases hww : b w w = 0
    · have hvw : b v w = 0 := by
        by_contra hne
        have h0 := hn (v + (-(b v v + 1) / (2 * b v w)) • w)
        rw [hquad, hww] at h0
        have hmul : 2 * (-(b v v + 1) / (2 * b v w)) * b v w = -(b v v + 1) := by
          calc 2 * (-(b v v + 1) / (2 * b v w)) * b v w
              = -(b v v + 1) / (2 * b v w) * (2 * b v w) := by ring
            _ = -(b v v + 1) := div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hne)
        rw [hmul, mul_zero] at h0
        linarith
      rw [hvw, hww]
      simp
    · have hww_pos : 0 < b w w := lt_of_le_of_ne (hn w) (Ne.symm hww)
      have h0 := hn (b w w • v + (-b v w) • w)
      have hexp : b (b w w • v + (-b v w) • w) (b w w • v + (-b v w) • w) =
          b w w * (b v v * b w w - (b v w) ^ 2) := by
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        rw [hs w v]
        ring
      rw [hexp] at h0
      by_contra hlt
      have hneg_prod : b w w * (b v v * b w w - (b v w) ^ 2) < 0 :=
        mul_neg_of_pos_of_neg hww_pos (by linarith)
      linarith
  have hcs_sqrt : ∀ v w : V, b v w ≤ Real.sqrt (b v v) * Real.sqrt (b w w) := by
    intro v w
    have h1 : b v w ≤ Real.sqrt ((b v w) ^ 2) := by
      rw [Real.sqrt_sq_eq_abs]
      exact le_abs_self (b v w)
    have h2 : Real.sqrt ((b v w) ^ 2) ≤ Real.sqrt (b v v * b w w) :=
      Real.sqrt_le_sqrt (hcs v w)
    rw [Real.sqrt_mul (hn v)] at h2
    exact le_trans h1 h2
  have htri : ∀ v w : V,
      Real.sqrt (b (v + w) (v + w)) ≤ Real.sqrt (b v v) + Real.sqrt (b w w) := by
    intro v w
    have hexp : b (v + w) (v + w) = b v v + 2 * b v w + b w w := by
      simp only [map_add, LinearMap.add_apply]
      rw [hs w v]
      ring
    have hsq : b (v + w) (v + w) ≤ (Real.sqrt (b v v) + Real.sqrt (b w w)) ^ 2 := by
      have h1 : (Real.sqrt (b v v) + Real.sqrt (b w w)) ^ 2 =
          b v v + 2 * (Real.sqrt (b v v) * Real.sqrt (b w w)) + b w w := by
        calc (Real.sqrt (b v v) + Real.sqrt (b w w)) ^ 2
            = Real.sqrt (b v v) ^ 2 + 2 * (Real.sqrt (b v v) * Real.sqrt (b w w)) +
                Real.sqrt (b w w) ^ 2 := by ring
          _ = b v v + 2 * (Real.sqrt (b v v) * Real.sqrt (b w w)) + b w w := by
              rw [Real.sq_sqrt (hn v), Real.sq_sqrt (hn w)]
      have h2 := hcs_sqrt v w
      linarith
    have hnn : 0 ≤ Real.sqrt (b v v) + Real.sqrt (b w w) :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    calc Real.sqrt (b (v + w) (v + w))
        ≤ Real.sqrt ((Real.sqrt (b v v) + Real.sqrt (b w w)) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (b v v) + Real.sqrt (b w w) := Real.sqrt_sq hnn
  let seg : ℝ → V := fun t => x + t • (y - x)
  have hstep_half : ∀ {t₁ t₂ : ℝ}, t₁ ∈ Icc (0 : ℝ) 1 → t₂ ∈ Icc (0 : ℝ) 1 → ∀ c : ℝ,
      b (c • (p (seg t₂) - p (seg t₁))) (c • (p (seg t₂) - p (seg t₁))) ≤ r ^ 2 →
      0 ≤ ψ (seg t₂) - ψ (seg t₁) - b (p (seg t₁)) (seg t₂ - seg t₁) -
        c * b (p (seg t₂) - p (seg t₁)) (p (seg t₂) - p (seg t₁)) +
        C * c ^ 2 * b (p (seg t₂) - p (seg t₁)) (p (seg t₂) - p (seg t₁)) := by
    intro t₁ t₂ ht₁ ht₂ c hcu
    set z₁ := seg t₁
    set z₂ := seg t₂
    set u := p z₂ - p z₁
    have hz₁ : z₁ ∈ U := hseg t₁ ht₁
    have hz₂ : z₂ ∈ U := hseg t₂ ht₂
    set w := z₂ - c • u
    have hw : w ∈ U := room t₂ ht₂ z₁ hz₁ z₂ hz₂ c hcu
    have h1 := (h z₁ hz₁ w hw).1
    have h2 := (h z₂ hz₂ w hw).2
    have hw₁ : w - z₁ = (z₂ - z₁) - c • u := by dsimp only [w]; abel
    have hw₂ : w - z₂ = -(c • u) := by dsimp only [w]; abel
    rw [hw₁] at h1
    rw [hw₂] at h2
    have hb1 : b (p z₁) ((z₂ - z₁) - c • u) = b (p z₁) (z₂ - z₁) - c * b (p z₁) u := by
      simp only [map_sub, map_smul, smul_eq_mul]
    have hb2 : b (p z₂) (-(c • u)) = -(c * b (p z₂) u) := by
      simp only [map_neg, map_smul, smul_eq_mul]
    have hb3 : b (-(c • u)) (-(c • u)) = c ^ 2 * b u u := by
      rw [hneg, hsmul]
    have hbu : b u u = b (p z₂) u - b (p z₁) u := by
      change b (p z₂ - p z₁) u = b (p z₂) u - b (p z₁) u
      simp only [map_sub, LinearMap.sub_apply]
    rw [hb1] at h1
    rw [hb2, hb3] at h2
    have hC_assoc : C * (c ^ 2 * b u u) = C * c ^ 2 * b u u := by ring
    have hc_dist : c * b u u = c * b (p z₂) u - c * b (p z₁) u := by rw [hbu]; ring
    linarith
  have hstep : ∀ {t₁ t₂ : ℝ}, t₁ ∈ Icc (0 : ℝ) 1 → t₂ ∈ Icc (0 : ℝ) 1 → ∀ c : ℝ,
      b (c • (p (seg t₂) - p (seg t₁))) (c • (p (seg t₂) - p (seg t₁))) ≤ r ^ 2 →
      2 * c * (1 - C * c) * b (p (seg t₂) - p (seg t₁)) (p (seg t₂) - p (seg t₁)) ≤
        Real.sqrt (b (p (seg t₂) - p (seg t₁)) (p (seg t₂) - p (seg t₁))) *
        Real.sqrt (b (seg t₂ - seg t₁) (seg t₂ - seg t₁)) := by
    intro t₁ t₂ ht₁ ht₂ c hcu
    set z₁ := seg t₁
    set z₂ := seg t₂
    set d := z₂ - z₁
    set u := p z₂ - p z₁
    have h1 : 0 ≤ ψ z₂ - ψ z₁ - b (p z₁) d - c * b u u + C * c ^ 2 * b u u :=
      hstep_half ht₁ ht₂ c hcu
    have hcu_rev : b (c • (p z₁ - p z₂)) (c • (p z₁ - p z₂)) ≤ r ^ 2 := by
      have heq : c • (p z₁ - p z₂) = -(c • u) := by
        rw [← smul_neg]
        congr 1
        dsimp only [u]
        abel
      rw [heq, hneg]
      exact hcu
    have h2 : 0 ≤ ψ z₁ - ψ z₂ - b (p z₂) (z₁ - z₂) -
        c * b (p z₁ - p z₂) (p z₁ - p z₂) + C * c ^ 2 * b (p z₁ - p z₂) (p z₁ - p z₂) :=
      hstep_half ht₂ ht₁ c hcu_rev
    have hbu_rev : b (p z₁ - p z₂) (p z₁ - p z₂) = b u u := by
      have heq : p z₁ - p z₂ = -u := by dsimp only [u]; abel
      rw [heq, hneg]
    have hbd_rev : b (p z₂) (z₁ - z₂) = -b (p z₂) d := by
      have heq : z₁ - z₂ = -d := by dsimp only [d]; abel
      rw [heq, map_neg]
    have hbud : b u d = b (p z₂) d - b (p z₁) d := by
      change b (p z₂ - p z₁) d = b (p z₂) d - b (p z₁) d
      simp only [map_sub, LinearMap.sub_apply]
    rw [hbu_rev, hbd_rev] at h2
    have hring : 2 * c * (1 - C * c) * b u u = 2 * (c * b u u) - 2 * (C * c ^ 2 * b u u) := by
      ring
    have hle_bud : 2 * c * (1 - C * c) * b u u ≤ b u d := by
      linarith
    exact le_trans hle_bud (hcs_sqrt u d)
  have hlocal : ∀ {t₁ t₂ : ℝ}, t₁ ∈ Icc (0 : ℝ) 1 → t₂ ∈ Icc (0 : ℝ) 1 →
      Real.sqrt (b (seg t₂ - seg t₁) (seg t₂ - seg t₁)) < r →
      Real.sqrt (b (p (seg t₂) - p (seg t₁)) (p (seg t₂) - p (seg t₁))) ≤
        2 * C * Real.sqrt (b (seg t₂ - seg t₁) (seg t₂ - seg t₁)) := by
    intro t₁ t₂ ht₁ ht₂ hd
    set d := seg t₂ - seg t₁
    set u := p (seg t₂) - p (seg t₁)
    set nu := Real.sqrt (b u u)
    set nd := Real.sqrt (b d d)
    have hnu_nn : 0 ≤ nu := Real.sqrt_nonneg _
    have hnd_nn : 0 ≤ nd := Real.sqrt_nonneg _
    have hnu_sq : nu ^ 2 = b u u := Real.sq_sqrt (hn u)
    by_cases hnu0 : nu = 0
    · rw [hnu0]
      exact mul_nonneg (mul_nonneg (by norm_num) hC) hnd_nn
    · have hnu_pos : 0 < nu := lt_of_le_of_ne hnu_nn (Ne.symm hnu0)
      by_cases hcase : nu ≤ 2 * C * r
      · have hC_pos : 0 < C := by
          by_contra hle
          have hC0 : C = 0 := by linarith
          rw [hC0] at hcase
          linarith
        have h2C_pos : 0 < 2 * C := by linarith
        have h2C_ne : 2 * C ≠ 0 := ne_of_gt h2C_pos
        let c : ℝ := 1 / (2 * C)
        have hcu : b (c • u) (c • u) ≤ r ^ 2 := by
          rw [hsmul, ← hnu_sq]
          have hsq_le : nu ^ 2 ≤ (2 * C * r) ^ 2 := by
            have hmul := mul_le_mul hcase hcase hnu_nn (by linarith)
            linarith [show nu * nu = nu ^ 2 by ring,
                      show (2 * C * r) * (2 * C * r) = (2 * C * r) ^ 2 by ring]
          have hmul : c ^ 2 * nu ^ 2 ≤ c ^ 2 * (2 * C * r) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_le (sq_nonneg c)
          have hrhs : c ^ 2 * (2 * C * r) ^ 2 = r ^ 2 := by
            dsimp only [c]
            calc (1 / (2 * C)) ^ 2 * (2 * C * r) ^ 2
                = (1 / (2 * C) * (2 * C)) ^ 2 * r ^ 2 := by ring
              _ = r ^ 2 := by rw [div_mul_cancel₀ _ h2C_ne]; ring
          linarith
        have hs' : 2 * c * (1 - C * c) * b u u ≤ nu * nd := hstep ht₁ ht₂ c hcu
        have hlhs : (2 * C) * (2 * c * (1 - C * c) * b u u) = nu ^ 2 := by
          rw [← hnu_sq]
          dsimp only [c]
          calc (2 * C) * (2 * (1 / (2 * C)) * (1 - C * (1 / (2 * C))) * nu ^ 2)
              = (1 / (2 * C) * (2 * C)) * (2 - 1 / (2 * C) * (2 * C)) * nu ^ 2 := by ring
            _ = nu ^ 2 := by rw [div_mul_cancel₀ _ h2C_ne]; ring
        have hmul_step := mul_le_mul_of_nonneg_left hs' (le_of_lt h2C_pos)
        rw [hlhs] at hmul_step
        have hle' : nu * nu ≤ nu * (2 * C * nd) := by
          have h1 : nu * nu = nu ^ 2 := by ring
          have h2 : nu * (2 * C * nd) = 2 * C * (nu * nd) := by ring
          linarith
        by_contra hlt
        have hlt_mul : nu * (2 * C * nd) < nu * nu :=
          mul_lt_mul_of_pos_left (by linarith) hnu_pos
        linarith
      · have hgt : 2 * C * r < nu := lt_of_not_ge hcase
        let c : ℝ := r / nu
        have hcu : b (c • u) (c • u) ≤ r ^ 2 := by
          rw [hsmul, ← hnu_sq]
          have heq : c ^ 2 * nu ^ 2 = r ^ 2 := by
            dsimp only [c]
            calc (r / nu) ^ 2 * nu ^ 2
                = (r / nu * nu) ^ 2 := by ring
              _ = r ^ 2 := by rw [div_mul_cancel₀ _ hnu0]
          linarith
        have hs' : 2 * c * (1 - C * c) * b u u ≤ nu * nd := hstep ht₁ ht₂ c hcu
        have hlhs : 2 * c * (1 - C * c) * b u u = 2 * r * nu - 2 * C * r ^ 2 := by
          rw [← hnu_sq]
          dsimp only [c]
          calc 2 * (r / nu) * (1 - C * (r / nu)) * nu ^ 2
              = 2 * (r / nu * nu) * nu - 2 * C * (r / nu * nu) ^ 2 := by ring
            _ = 2 * r * nu - 2 * C * r ^ 2 := by rw [div_mul_cancel₀ _ hnu0]
        rw [hlhs] at hs'
        have h2Cr2 : 2 * C * r ^ 2 < r * nu := by
          calc 2 * C * r ^ 2 = r * (2 * C * r) := by ring
            _ < r * nu := mul_lt_mul_of_pos_left hgt hr
        have hnund : nu * nd < r * nu := by
          calc nu * nd < nu * r := mul_lt_mul_of_pos_left hd hnu_pos
            _ = r * nu := by ring
        linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.sqrt (b (y - x) (y - x)) / r)
  let n : ℕ := m + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hdiv_le_one : ∀ k : ℕ, k ≤ n → (k : ℝ) / (n : ℝ) ≤ 1 := by
    intro k hk
    have hk' : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk
    have h1 : (k : ℝ) * (1 / (n : ℝ)) ≤ (n : ℝ) * (1 / (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hk' (le_of_lt (div_pos one_pos hn_pos))
    have hlhs : (k : ℝ) * (1 / (n : ℝ)) = (k : ℝ) / (n : ℝ) := by ring
    have hrhs : (n : ℝ) * (1 / (n : ℝ)) = 1 := by
      calc (n : ℝ) * (1 / (n : ℝ)) = 1 / (n : ℝ) * (n : ℝ) := by ring
        _ = 1 := div_mul_cancel₀ _ hn_ne
    linarith
  have hstep_len : (1 / (n : ℝ)) * Real.sqrt (b (y - x) (y - x)) < r := by
    have hm' : Real.sqrt (b (y - x) (y - x)) / r < (n : ℝ) := by
      have hcast : (n : ℝ) = (m : ℝ) + 1 := by simp [n]
      linarith
    have h1 : Real.sqrt (b (y - x) (y - x)) < r * (n : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left hm' hr
      have hlhs : r * (Real.sqrt (b (y - x) (y - x)) / r) =
          Real.sqrt (b (y - x) (y - x)) := by
        calc r * (Real.sqrt (b (y - x) (y - x)) / r)
            = Real.sqrt (b (y - x) (y - x)) / r * r := by ring
          _ = Real.sqrt (b (y - x) (y - x)) := div_mul_cancel₀ _ (ne_of_gt hr)
      linarith
    have hinv_pos : (0 : ℝ) < 1 / (n : ℝ) := div_pos one_pos hn_pos
    have hmul := mul_lt_mul_of_pos_left h1 hinv_pos
    have hrhs : (1 / (n : ℝ)) * (r * (n : ℝ)) = r := by
      calc (1 / (n : ℝ)) * (r * (n : ℝ))
          = r * (1 / (n : ℝ) * (n : ℝ)) := by ring
        _ = r := by rw [div_mul_cancel₀ _ hn_ne]; ring
    linarith
  have hind : ∀ j : ℕ, j ≤ n →
      Real.sqrt (b (p (seg ((j : ℝ) / (n : ℝ))) - p x) (p (seg ((j : ℝ) / (n : ℝ))) - p x)) ≤
        2 * C * (((j : ℝ) / (n : ℝ)) * Real.sqrt (b (y - x) (y - x))) := by
    intro j
    induction j with
    | zero =>
      intro _
      have hz0 : seg (((0 : ℕ) : ℝ) / (n : ℝ)) = x := by
        dsimp only [seg]
        simp
      rw [hz0, sub_self, map_zero, Real.sqrt_zero]
      simp
    | succ j ih =>
      intro hj1
      have hj : j ≤ n := Nat.le_of_succ_le hj1
      have ht₁ : (j : ℝ) / (n : ℝ) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg j) (le_of_lt hn_pos), hdiv_le_one j hj⟩
      have ht₂ : ((j + 1 : ℕ) : ℝ) / (n : ℝ) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg (j + 1)) (le_of_lt hn_pos), hdiv_le_one (j + 1) hj1⟩
      have hdiff : seg (((j + 1 : ℕ) : ℝ) / (n : ℝ)) - seg ((j : ℝ) / (n : ℝ)) =
          (1 / (n : ℝ)) • (y - x) := by
        have ht_diff : ((j + 1 : ℕ) : ℝ) / (n : ℝ) - (j : ℝ) / (n : ℝ) = 1 / (n : ℝ) := by
          push_cast
          ring
        dsimp only [seg]
        calc (x + (((j + 1 : ℕ) : ℝ) / (n : ℝ)) • (y - x)) -
              (x + ((j : ℝ) / (n : ℝ)) • (y - x))
            = (((j + 1 : ℕ) : ℝ) / (n : ℝ)) • (y - x) -
              ((j : ℝ) / (n : ℝ)) • (y - x) := by abel
          _ = ((((j + 1 : ℕ) : ℝ) / (n : ℝ)) - ((j : ℝ) / (n : ℝ))) • (y - x) :=
              (sub_smul _ _ _).symm
          _ = (1 / (n : ℝ)) • (y - x) := by rw [ht_diff]
      have hd_eq : Real.sqrt (b (seg (((j + 1 : ℕ) : ℝ) / (n : ℝ)) - seg ((j : ℝ) / (n : ℝ)))
          (seg (((j + 1 : ℕ) : ℝ) / (n : ℝ)) - seg ((j : ℝ) / (n : ℝ)))) =
          (1 / (n : ℝ)) * Real.sqrt (b (y - x) (y - x)) := by
        rw [hdiff, hsmul_sqrt (1 / (n : ℝ)) (y - x) (le_of_lt (div_pos one_pos hn_pos))]
      have hd_lt : Real.sqrt (b (seg (((j + 1 : ℕ) : ℝ) / (n : ℝ)) - seg ((j : ℝ) / (n : ℝ)))
          (seg (((j + 1 : ℕ) : ℝ) / (n : ℝ)) - seg ((j : ℝ) / (n : ℝ)))) < r := by
        rw [hd_eq]
        exact hstep_len
      have hloc := hlocal ht₁ ht₂ hd_lt
      rw [hd_eq] at hloc
      have hih := ih hj
      have hsplit : p (seg (((j + 1 : ℕ) : ℝ) / (n : ℝ))) - p x =
          (p (seg (((j + 1 : ℕ) : ℝ) / (n : ℝ))) - p (seg ((j : ℝ) / (n : ℝ)))) +
          (p (seg ((j : ℝ) / (n : ℝ))) - p x) := by abel
      have htr := htri (p (seg (((j + 1 : ℕ) : ℝ) / (n : ℝ))) - p (seg ((j : ℝ) / (n : ℝ))))
        (p (seg ((j : ℝ) / (n : ℝ))) - p x)
      rw [← hsplit] at htr
      have hsum : 2 * C * ((1 / (n : ℝ)) * Real.sqrt (b (y - x) (y - x))) +
          2 * C * (((j : ℝ) / (n : ℝ)) * Real.sqrt (b (y - x) (y - x))) =
          2 * C * ((((j + 1 : ℕ) : ℝ) / (n : ℝ)) * Real.sqrt (b (y - x) (y - x))) := by
        push_cast
        ring
      linarith
  have hfinal := hind n (le_refl n)
  have hzn : seg ((n : ℝ) / (n : ℝ)) = y := by
    dsimp only [seg]
    rw [div_self hn_ne, one_smul]
    abel
  rw [hzn, div_self hn_ne, one_mul] at hfinal
  have hsq : Real.sqrt (b (p y - p x) (p y - p x)) *
      Real.sqrt (b (p y - p x) (p y - p x)) ≤
      (2 * C * Real.sqrt (b (y - x) (y - x))) *
      (2 * C * Real.sqrt (b (y - x) (y - x))) :=
    mul_le_mul hfinal hfinal (Real.sqrt_nonneg _)
      (mul_nonneg (mul_nonneg (by norm_num) hC) (Real.sqrt_nonneg _))
  have hlhs : Real.sqrt (b (p y - p x) (p y - p x)) *
      Real.sqrt (b (p y - p x) (p y - p x)) = b (p y - p x) (p y - p x) :=
    Real.mul_self_sqrt (hn (p y - p x))
  have hrhs : (2 * C * Real.sqrt (b (y - x) (y - x))) *
      (2 * C * Real.sqrt (b (y - x) (y - x))) = (2 * C) ^ 2 * b (y - x) (y - x) := by
    calc (2 * C * Real.sqrt (b (y - x) (y - x))) *
          (2 * C * Real.sqrt (b (y - x) (y - x)))
        = (2 * C) ^ 2 * (Real.sqrt (b (y - x) (y - x)) *
            Real.sqrt (b (y - x) (y - x))) := by ring
      _ = (2 * C) ^ 2 * b (y - x) (y - x) := by rw [Real.mul_self_sqrt (hn (y - x))]
  linarith

end SpinGlass
