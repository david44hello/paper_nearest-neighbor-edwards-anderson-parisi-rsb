module

public import SpinGlass.Proofs.AffSlope
public import SpinGlass.Proofs.AffGG

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass.Aff
variable (c : FiniteLevels) {k : ℕ} [NeZero k]

private lemma gg_sum_fin_range (n : ℕ) (u : ℕ → ℝ) :
    (∑ b : Fin n, u (b : ℕ)) = ∑ b ∈ Finset.range n, u b := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Fin.sum_univ_castSucc, Finset.sum_range_succ]
      exact congrArg (fun x : ℝ => x + u n) ih

private lemma gg_test_bound {S : Type} (D : S → S → ℝ)
    (hD : ∀ s t, |D s t| ≤ 1) (l : ℕ)
    {f : (Fin (l + 1) → S) → ℝ} (hf : ∀ s, |f s| ≤ 1) :
    ∀ s : Fin (l + 2) → S,
      |f (fun b => s b.castSucc) *
          ((l + 1) * D (s 0) (s (Fin.last (l + 1))) -
            ∑ b : Fin l, D (s 0) (s b.succ.castSucc))| ≤
        2 * ((l : ℝ) + 1) := by
  intro s
  have hn : (0 : ℝ) ≤ (l : ℝ) + 1 := by positivity
  have hterm :
      |((l : ℝ) + 1) * D (s 0) (s (Fin.last (l + 1)))| ≤
        (l : ℝ) + 1 := by
    rw [abs_mul, abs_of_nonneg hn]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (hD (s 0) (s (Fin.last (l + 1)))) hn
  have hsum :
      |∑ b : Fin l, D (s 0) (s b.succ.castSucc)| ≤ (l : ℝ) := by
    calc
      |∑ b : Fin l, D (s 0) (s b.succ.castSucc)| ≤
          ∑ b : Fin l, |D (s 0) (s b.succ.castSucc)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b : Fin l, (1 : ℝ) :=
        Finset.sum_le_sum fun b _ => hD (s 0) (s b.succ.castSucc)
      _ = (l : ℝ) := by simp
  have hsub :
      |((l : ℝ) + 1) * D (s 0) (s (Fin.last (l + 1))) -
          ∑ b : Fin l, D (s 0) (s b.succ.castSucc)| ≤
        2 * ((l : ℝ) + 1) := by
    calc
      _ ≤ |((l : ℝ) + 1) * D (s 0) (s (Fin.last (l + 1)))| +
          |∑ b : Fin l, D (s 0) (s b.succ.castSucc)| := by
        simpa only [sub_zero, zero_sub, abs_neg] using
          (abs_sub_le
            (((l : ℝ) + 1) * D (s 0) (s (Fin.last (l + 1)))) 0
            (∑ b : Fin l, D (s 0) (s b.succ.castSucc)))
      _ ≤ ((l : ℝ) + 1) + l := add_le_add hterm hsum
      _ ≤ 2 * ((l : ℝ) + 1) := by linarith
  rw [abs_mul]
  calc
    _ ≤ 1 * |((l : ℝ) + 1) * D (s 0) (s (Fin.last (l + 1))) -
          ∑ b : Fin l, D (s 0) (s b.succ.castSucc)| :=
      mul_le_mul_of_nonneg_right (hf _) (abs_nonneg _)
    _ ≤ 2 * ((l : ℝ) + 1) := by
      simpa only [one_mul] using hsub

theorem replica_gg (C : CascadeRecursion) (hc : 1 ≤ c.r) {R δ : ℕ → Mat k}
    (hR : ∀ m, (R m).PosSemidef) (hδ : ∀ m, (δ m).PosSemidef) (h1 : ∀ i, tot δ c.r i i ≤ 1)
    {y a : ℝ} (hy : 0 < y)
    (hup : Phi c (fun m => R m + (y + 1) ^ 2 • δ m) ≤ Phi c (fun m => R m + y ^ 2 • δ m) + a + 16)
    (hdn : Phi c (fun m => R m + (y - 1) ^ 2 • δ m) ≤ Phi c (fun m => R m + y ^ 2 • δ m) - a + 16)
    (l : ℕ) {f : (Fin (l + 1) → Joint c k) → ℝ} (hf : ∀ s, |f s| ≤ 1) :
    |∫ s, f (fun b => s b) * ((l + 1) * treeCov c δ (s 0) (s (l + 1)) -
          ∑ b ∈ Finset.range l, treeCov c δ (s 0) (s (b + 1)))
          ∂replicaLaw c (fun m => R m + y ^ 2 • δ m) -
        (∫ s, f (fun b => s b) ∂replicaLaw c (fun m => R m + y ^ 2 • δ m)) *
          ∫ s, treeCov c δ (s 0) (s 1) ∂replicaLaw c (fun m => R m + y ^ 2 • δ m)| ≤
      (68 + 16 * Real.log 2 / times c 0) / y := by
  have hD : ∀ s t : Joint c k, |treeCov c δ s t| ≤ 1 :=
    fun s t => treeCov_abs_le c hδ h1 s t
  have hmean (t : ℝ) :
      (∫ z, level (logPart c R) (gibbsAt c R) (treeCov c δ) (field c) t z
        ∂(worldLaw c R).prod (marksLaw c δ)) =
        Phi c (fun m => R m + t ^ 2 • δ m) := by
    exact (Phi_fresh c hR hδ t).symm
  have hfl :
      ∀ t : ℝ, t = y - 1 ∨ t = y ∨ t = y + 1 →
        (∫ z, |level (logPart c R) (gibbsAt c R) (treeCov c δ) (field c) t z -
            ∫ z', level (logPart c R) (gibbsAt c R) (treeCov c δ) (field c) t z'
              ∂(worldLaw c R).prod (marksLaw c δ)|
          ∂(worldLaw c R).prod (marksLaw c δ)) ≤
            2 * Real.log 2 / times c 0 := by
    intro t _
    rw [hmean]
    exact fluct_fresh c hR hδ t C hc
  have hgg := gg_field (field_gauss c hδ) hD
    (logPart_integrable c R) (gibbsAt_measurable c R)
    (y := y) (a := a) (Λ := 2 * Real.log 2 / times c 0)
    hy hfl
    (by simpa only [hmean] using hup)
    (by simpa only [hmean] using hdn)
    l hf
  unfold total at hgg
  rw [← replica_fresh c hR hδ y
    (gg_test_bound (treeCov c δ) hD l hf)] at hgg
  rw [← replica_fresh c hR hδ y hf] at hgg
  rw [← replica_fresh c hR hδ y
    (fun s : Fin 2 → Joint c k => hD (s 0) (s 1))] at hgg
  have hconst :
      68 + 8 * (2 * Real.log 2 / times c 0) =
        68 + 16 * Real.log 2 / times c 0 := by
    ring
  rw [hconst] at hgg
  simp at hgg
  have hsum (s : ℕ → Joint c k) :
      (∑ b : Fin l, treeCov c δ (s 0) (s ((b : ℕ) + 1))) =
        ∑ b ∈ Finset.range l, treeCov c δ (s 0) (s (b + 1)) :=
    gg_sum_fin_range l (fun b => treeCov c δ (s 0) (s (b + 1)))
  simpa [hsum] using hgg

end SpinGlass.Aff
