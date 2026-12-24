module

public import SpinGlass.Proofs.HopfXiTaylor

/-! The gradient of `ξ` preserves positivity and order. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass
variable {k : ℕ}

private lemma nonneg_of_quadratic_bound {c K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ r : ℝ, 0 < r → r ≤ 1 → 0 ≤ r * c + K * r ^ 2) :
    0 ≤ c := by
  by_contra hc
  have hc' : c < 0 := lt_of_not_ge hc
  let r : ℝ := min 1 (-c / (2 * (K + 1)))
  have hden : 0 < 2 * (K + 1) := by linarith
  have hr : 0 < r := lt_min zero_lt_one (div_pos (neg_pos.mpr hc') hden)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrc : r * (2 * (K + 1)) ≤ -c :=
    (le_div_iff₀ hden).mp (min_le_right 1 (-c / (2 * (K + 1))))
  have hneg : c + K * r < 0 := by
    nlinarith only [hrc, hr, mul_nonneg hK hr.le]
  have hprod : r * (c + K * r) < 0 := mul_neg_of_pos_of_neg hr hneg
  nlinarith only [hb r hr hr1, hprod]

private lemma psd_smul_nonneg_aux {A : Mat k} (hA : A.PosSemidef)
    {r : ℝ} (hr : 0 ≤ r) : (r • A).PosSemidef := by
  refine psd_iff.mpr ⟨?_, ?_⟩
  · change (r • A).transpose = r • A
    rw [Matrix.transpose_smul, show A.transpose = A from psd_symm hA]
  · intro v
    rw [dotM_smul_left]
    exact mul_nonneg hr (dotM_nonneg hA (outer_posSemidef v))

private lemma frob_add_smul_le_one (A W : Mat k) {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    frob (A + r • W) ≤ frob A + frob W := by
  calc
    frob (A + r • W) ≤ frob A + frob (r • W) := frob_add_le _ _
    _ = frob A + r * frob W := by
      rw [frob_smul, abs_of_nonneg hr]
    _ ≤ frob A + frob W := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hr1) (frob_nonneg W)]

private lemma abs_entry_le_frob_aux (A : Mat k) (i j : Fin k) :
    |A i j| ≤ frob A := by
  have hs : (A i j) ^ 2 ≤ dotM A A := by
    calc
      (A i j) ^ 2 = A i j * A i j := pow_two _
      _ ≤ ∑ b : Fin k, A i b * A i b :=
        Finset.single_le_sum
          (fun b _ => mul_self_nonneg (A i b)) (Finset.mem_univ j)
      _ ≤ dotM A A :=
        Finset.single_le_sum
          (fun a _ =>
            Finset.sum_nonneg (fun b _ => mul_self_nonneg (A a b)))
          (Finset.mem_univ i)
  calc
    |A i j| = Real.sqrt ((A i j) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ frob A := Real.sqrt_le_sqrt hs

private lemma psd_box_isCompact (D : Mat k) :
    IsCompact {A : Mat k | A.PosSemidef ∧ (D - A).PosSemidef} := by
  have hclosed :
      IsClosed {A : Mat k | A.PosSemidef ∧ (D - A).PosSemidef} :=
    (psd_isClosed (k := k)).inter
      ((psd_isClosed (k := k)).preimage
        (continuous_const.sub continuous_id :
          Continuous fun A : Mat k => D - A))
  let T : Set (Mat k) :=
    Set.pi Set.univ fun _ : Fin k =>
      Set.pi Set.univ fun _ : Fin k => Icc (-D.trace) D.trace
  have hcompact : IsCompact T :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  apply hcompact.of_isClosed_subset hclosed
  intro A hA
  have hbound (i j : Fin k) : |A i j| ≤ D.trace :=
    (abs_entry_le_frob_aux A i j).trans (frob_le_of_box hA.1 hA.2)
  intro i hi j hj
  exact abs_le.mp (hbound i j)

theorem gradSym_posSemidef {ξ : Mat k → ℝ} (h : XiGood ξ) {A : Mat k} (hA : A.PosSemidef) :
    (gradSym ξ A).PosSemidef := by
  refine psd_iff.mpr ⟨gradSym_symm ξ A, ?_⟩
  intro v
  let W : Mat k := outer v v
  change 0 ≤ dotM (gradSym ξ A) W
  have hW : W.PosSemidef := outer_posSemidef v
  obtain ⟨M, hM, ht⟩ := xi_taylor h (frob A + frob W)
  have hbound : frob A ≤ frob A + frob W := by
    linarith [frob_nonneg W]
  refine nonneg_of_quadratic_bound
    (K := M * dotM W W) (mul_nonneg hM (dotM_self_nonneg W)) ?_
  intro r hr hr1
  have hD : (r • W).PosSemidef := psd_smul_nonneg_aux hW hr.le
  have hex := ht A (r • W) (psd_symm hD) hbound
    (frob_add_smul_le_one A W hr.le hr1)
  have hupper := (abs_le.mp hex).2
  simp only [dotM_smul_left, dotM_smul_right] at hupper
  have hmono := h.mono A (r • W) hA hD
  nlinarith only [hupper, hmono]

theorem gradSym_mono {ξ : Mat k → ℝ} (h : XiGood ξ) {A B : Mat k} (hA : A.PosSemidef)
    (hAB : (B - A).PosSemidef) : (gradSym ξ B - gradSym ξ A).PosSemidef := by
  refine psd_iff.mpr ⟨?_, ?_⟩
  · change (gradSym ξ B - gradSym ξ A).transpose =
      gradSym ξ B - gradSym ξ A
    rw [Matrix.transpose_sub,
      show (gradSym ξ B).transpose = gradSym ξ B from gradSym_symm ξ B,
      show (gradSym ξ A).transpose = gradSym ξ A from gradSym_symm ξ A]
  · intro v
    rw [dotM_sub_left]
    let W : Mat k := outer v v
    change 0 ≤ dotM (gradSym ξ B) W - dotM (gradSym ξ A) W
    have hW : W.PosSemidef := outer_posSemidef v
    obtain ⟨M, hM, ht⟩ := xi_taylor h (frob A + frob B + frob W)
    have hboundA : frob A ≤ frob A + frob B + frob W := by
      linarith [frob_nonneg B, frob_nonneg W]
    have hboundB : frob B ≤ frob A + frob B + frob W := by
      linarith [frob_nonneg A, frob_nonneg W]
    have hK : 0 ≤ 2 * M * dotM W W :=
      mul_nonneg (mul_nonneg (by norm_num) hM) (dotM_self_nonneg W)
    refine nonneg_of_quadratic_bound (K := 2 * M * dotM W W) hK ?_
    intro r hr hr1
    have hD : (r • W).PosSemidef := psd_smul_nonneg_aux hW hr.le
    have hballA : frob (A + r • W) ≤ frob A + frob B + frob W := by
      calc
        frob (A + r • W) ≤ frob A + frob W :=
          frob_add_smul_le_one A W hr.le hr1
        _ ≤ frob A + frob B + frob W := by
          linarith [frob_nonneg B]
    have hballB : frob (B + r • W) ≤ frob A + frob B + frob W := by
      calc
        frob (B + r • W) ≤ frob B + frob W :=
          frob_add_smul_le_one B W hr.le hr1
        _ ≤ frob A + frob B + frob W := by
          linarith [frob_nonneg A]
    have hTaylorA :=
      (abs_le.mp (ht A (r • W) (psd_symm hD) hboundA hballA)).1
    have hTaylorB :=
      (abs_le.mp (ht B (r • W) (psd_symm hD) hboundB hballB)).2
    simp only [dotM_smul_left, dotM_smul_right] at hTaylorA hTaylorB
    have hsuper := h.super A (B - A) (r • W) hA hAB hD
    have hAC : A + (B - A) = B := by abel
    rw [hAC] at hsuper
    nlinarith only [hTaylorA, hTaylorB, hsuper]

/-- The maximum of `|∇ξ|` over the matrices between `0` and `D`. -/
theorem gradSym_max {ξ : Mat k → ℝ} (h : XiGood ξ) {D : Mat k} (hD : D.PosSemidef) :
    ∃ M, IsGreatest {m | ∃ A : Mat k, A.PosSemidef ∧ (D - A).PosSemidef ∧
      m = frob (gradSym ξ A)} M := by
  let S : Set (Mat k) := {A | A.PosSemidef ∧ (D - A).PosSemidef}
  have hzero : (0 : Mat k).PosSemidef := by
    refine psd_iff.mpr ⟨?_, ?_⟩
    · rfl
    · intro v
      simp
  have hne : S.Nonempty := ⟨0, hzero, by simpa using hD⟩
  have hcompact : IsCompact S := psd_box_isCompact D
  obtain ⟨A, hAS, hmax⟩ := hcompact.exists_isMaxOn hne
    (frob_continuous.comp (gradSym_continuous h)).continuousOn
  refine ⟨frob (gradSym ξ A), ?_, ?_⟩
  · exact ⟨A, hAS.1, hAS.2, rfl⟩
  · rintro m ⟨B, hB, hDB, hm⟩
    rw [hm]
    exact hmax ⟨hB, hDB⟩

end SpinGlass
