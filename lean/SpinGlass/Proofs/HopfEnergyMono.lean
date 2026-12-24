module

public import SpinGlass.Proofs.HopfEnergy

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass
variable {k : ℕ}

private lemma pathEnergy_mono_frob_segment {A C : Mat k} {B θ : ℝ}
    (hA : frob A ≤ B) (hC : frob C ≤ B) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    frob (A + θ • (C - A)) ≤ B := by
  have heq : A + θ • (C - A) = (1 - θ) • A + θ • C := by
    rw [smul_sub, sub_smul, one_smul]
    abel
  rw [heq]
  calc
    frob ((1 - θ) • A + θ • C) ≤
        frob ((1 - θ) • A) + frob (θ • C) := frob_add_le _ _
    _ = (1 - θ) * frob A + θ * frob C := by
      rw [frob_smul, frob_smul, abs_of_nonneg (sub_nonneg.mpr h1),
        abs_of_nonneg h0]
    _ ≤ (1 - θ) * B + θ * B :=
      add_le_add
        (mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr h1))
        (mul_le_mul_of_nonneg_left hC h0)
    _ = B := by ring

private lemma pathEnergy_mono_normTwo_smul_sq (c : ℝ) (q : Path k) :
    normTwo (c • q) ^ 2 = c ^ 2 * normTwo q ^ 2 := by
  rw [normTwo_sq, pair_smul_left, pair_smul_right, ← normTwo_sq]
  ring

private lemma pathEnergy_mono_segment_sub (p g : Path k) (a b : ℝ) :
    (p + a • (g - p)) - (p + b • (g - p)) = (a - b) • (g - p) := by
  rw [sub_smul]
  abel

theorem pathEnergy_mono {ξ : Mat k → ℝ} (h : XiGood ξ) {p g : Path k} (hp : Qinf p)
    (hg : Qinf g) (hd : PathDual (g - p)) : pathEnergy ξ p ≤ pathEnergy ξ g := by
  obtain ⟨Bp, hBp⟩ := hp.2
  obtain ⟨Bg, hBg⟩ := hg.2
  let B : ℝ := max Bp Bg
  have hpB : ∀ s ∈ unitTime, frob (p s) ≤ B := by
    intro s hs
    exact le_trans (hBp s hs) (le_max_left Bp Bg)
  have hgB : ∀ s ∈ unitTime, frob (g s) ≤ B := by
    intro s hs
    exact le_trans (hBg s hs) (le_max_right Bp Bg)
  obtain ⟨M, hM0, hM⟩ := pathEnergy_expand h B
  have hgrid : ∀ n : ℕ, 0 < n →
      pathEnergy ξ p ≤ pathEnergy ξ g + M * normTwo (g - p) ^ 2 / (n : ℝ) := by
    intro n hn
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    let z : ℕ → Path k := fun i => p + ((i : ℝ) / (n : ℝ)) • (g - p)
    have hθ0 (i : ℕ) : 0 ≤ (i : ℝ) / (n : ℝ) :=
      div_nonneg (Nat.cast_nonneg i) hnR.le
    have hθ1 (i : ℕ) (hi : i ≤ n) : (i : ℝ) / (n : ℝ) ≤ 1 := by
      apply (div_le_iff₀ hnR).2
      simpa only [one_mul] using
        (show (i : ℝ) ≤ (n : ℝ) by exact_mod_cast hi)
    have hz (i : ℕ) (hi : i ≤ n) : Qinf (z i) :=
      Qinf.segment hp hg (hθ0 i) (hθ1 i hi)
    have hzB (i : ℕ) (hi : i ≤ n) :
        ∀ s ∈ unitTime, frob (z i s) ≤ B := by
      intro s hs
      change frob (p s + ((i : ℝ) / (n : ℝ)) • (g s - p s)) ≤ B
      exact pathEnergy_mono_frob_segment
        (hpB s hs) (hgB s hs) (hθ0 i) (hθ1 i hi)
    have hdiff (i : ℕ) :
        z (i + 1) - z i = (1 / (n : ℝ)) • (g - p) := by
      change
        (p + (((i + 1 : ℕ) : ℝ) / (n : ℝ)) • (g - p)) -
          (p + ((i : ℝ) / (n : ℝ)) • (g - p)) =
            (1 / (n : ℝ)) • (g - p)
      rw [pathEnergy_mono_segment_sub]
      congr 1
      push_cast
      ring
    have herror :
        M * ((1 / (n : ℝ)) ^ 2 * normTwo (g - p) ^ 2) =
          M * normTwo (g - p) ^ 2 / (n : ℝ) ^ 2 := by
      rw [div_pow, one_pow]
      ring
    have hchain : ∀ i : ℕ, i ≤ n →
        pathEnergy ξ p ≤ pathEnergy ξ (z i) +
          (i : ℝ) * (M * normTwo (g - p) ^ 2 / (n : ℝ) ^ 2) := by
      intro i
      induction i with
      | zero =>
          intro _
          simp [z]
      | succ i ih =>
          intro hi
          have hin : i ≤ n := le_trans (Nat.le_succ i) hi
          have hprev := ih hin
          have hex := hM (z i) (z (i + 1))
            (hz i hin) (hz (i + 1) hi) (hzB i hin) (hzB (i + 1) hi)
          simp only [hdiff i, pair_smul_right,
            pathEnergy_mono_normTwo_smul_sq] at hex
          rw [herror] at hex
          have hdual : 0 ≤ pair (gradPath ξ (z i)) (g - p) := by
            rw [pair_comm]
            exact hd _ (gradPath_qinf h (hz i hin)).q2
          have hlin :
              0 ≤ (1 / (n : ℝ)) * pair (gradPath ξ (z i)) (g - p) :=
            mul_nonneg (div_nonneg zero_le_one hnR.le) hdual
          simp only [Nat.cast_succ]
          nlinarith only [hprev, hex, hlin]
    have hzn : z n = g := by
      dsimp only [z]
      rw [div_self (ne_of_gt hnR), one_smul]
      abel
    have hlast := hchain n le_rfl
    rw [hzn] at hlast
    have hcancel :
        (n : ℝ) * (M * normTwo (g - p) ^ 2 / (n : ℝ) ^ 2) =
          M * normTwo (g - p) ^ 2 / (n : ℝ) := by
      field_simp [ne_of_gt hnR] <;> ring
    rwa [hcancel] at hlast
  by_contra hbad
  have hgap : 0 < pathEnergy ξ p - pathEnergy ξ g :=
    sub_pos.mpr (lt_of_not_ge hbad)
  obtain ⟨n, hn⟩ := exists_nat_gt
    (max (M * normTwo (g - p) ^ 2 /
      (pathEnergy ξ p - pathEnergy ξ g)) 0)
  have hnR : (0 : ℝ) < (n : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hn
  have hnNat : 0 < n := by exact_mod_cast hnR
  have hratio :
      M * normTwo (g - p) ^ 2 /
        (pathEnergy ξ p - pathEnergy ξ g) < (n : ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) hn
  have herr :
      M * normTwo (g - p) ^ 2 / (n : ℝ) <
        pathEnergy ξ p - pathEnergy ξ g := by
    apply (div_lt_iff₀ hnR).2
    have hmul := (div_lt_iff₀ hgap).1 hratio
    nlinarith only [hmul]
  have hb := hgrid n hnNat
  linarith only [hb, herr]

end SpinGlass
