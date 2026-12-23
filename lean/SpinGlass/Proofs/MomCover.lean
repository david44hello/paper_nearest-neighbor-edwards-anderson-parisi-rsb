-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.MomLogSum

/-! The mean log-sum of a set covered by few classes is at most the largest mean log-sum of
a class, up to a small error. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass

theorem logSum_cover {C E ι : Type} [Fintype E] [DecidableEq E] [Fintype ι] {A : Finset C}
    (hA : A.Nonempty) (cls : ι → Finset C) (hcov : ∀ c ∈ A, ∃ i, c ∈ cls i)
    (s : C → E → ℝ) (b : C → ℝ) {V Q t : ℝ} (hV : ∀ c, ∑ e, s c e ^ 2 ≤ V)
    (ht : 0 < t) (ht' : t ≤ 1)
    (hQ : ∀ i, (cls i).Nonempty → ∫ g, logSum (cls i) s b g ∂stdG E ≤ Q) :
    ∫ g, logSum A s b g ∂stdG E ≤ Q + Real.log (Fintype.card ι) / t + 4 * t * V := by
  classical
  let J : Finset ι := Finset.univ.filter fun i => (cls i).Nonempty
  have hJ : ∀ i ∈ J, (cls i).Nonempty := fun i hi => (Finset.mem_filter.mp hi).2
  -- concentration of one class, without the second log-sum
  have hconc : ∀ B : Finset C, B.Nonempty → Integrable (fun g => Real.exp (t * logSum B s b g)) (stdG E) ∧
      ∫ g, Real.exp (t * (logSum B s b g - ∫ g', logSum B s b g' ∂stdG E)) ∂stdG E ≤
        Real.exp (4 * t ^ 2 * V) := by
    intro B hB
    have h := (logSum_diff_conc hB hB s b s b (V := V) (V' := V) 0 (fun c _ => hV c)
      (fun c _ => hV c)).2 t
    simpa using h
  have hpos : ∀ B : Finset C, B.Nonempty → ∀ g, 0 < ∑ c ∈ B, wt s b g c :=
    fun B hB g => sum_wt_pos hB s b g
  have hexp : ∀ B : Finset C, B.Nonempty → ∀ g,
      Real.exp (t * (logSum B s b g - Q)) = (∑ c ∈ B, wt s b g c * Real.exp (-Q)) ^ t := by
    intro B hB g
    rw [← Finset.sum_mul, Real.rpow_def_of_pos (mul_pos (hpos B hB g) (Real.exp_pos _)),
      Real.log_mul (hpos B hB g).ne' (Real.exp_pos _).ne', Real.log_exp]
    congr 1; unfold logSum; ring
  have hsub : ∀ (S : Finset ι) (f : ι → ℝ), (∀ i, 0 ≤ f i) → (∑ i ∈ S, f i) ^ t ≤ ∑ i ∈ S, f i ^ t := by
    intro S f hf
    induction S using Finset.induction_on with
    | empty => simp [Real.zero_rpow ht.ne']
    | insert i S hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (Real.rpow_add_le_add_rpow (hf i) (Finset.sum_nonneg fun j _ => hf j) ht.le ht').trans
        (by linarith)
  have hun : ∀ (S : Finset ι) (f : C → ℝ), (∀ c, 0 ≤ f c) →
      ∑ c ∈ S.biUnion cls, f c ≤ ∑ i ∈ S, ∑ c ∈ cls i, f c := by
    intro S f hf
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      rw [Finset.sum_insert hi, Finset.biUnion_insert]
      have h1 := Finset.sum_union_inter (s₁ := cls i) (s₂ := S.biUnion cls) (f := f)
      have h2 : 0 ≤ ∑ c ∈ cls i ∩ S.biUnion cls, f c := Finset.sum_nonneg fun c _ => hf c
      linarith
  have hpt : ∀ g, Real.exp (t * (logSum A s b g - Q)) ≤
      ∑ i ∈ J, Real.exp (t * (logSum (cls i) s b g - Q)) := by
    intro g
    rw [hexp A hA, Finset.sum_congr rfl fun i hi => hexp (cls i) (hJ i hi) g]
    have h0 : ∀ c, 0 ≤ wt s b g c * Real.exp (-Q) :=
      fun c => mul_nonneg (wt_pos s b g c).le (Real.exp_pos _).le
    refine le_trans (Real.rpow_le_rpow (Finset.sum_nonneg fun c _ => h0 c) ?_ ht.le)
      (hsub J (fun i => ∑ c ∈ cls i, wt s b g c * Real.exp (-Q))
        fun i => Finset.sum_nonneg fun c _ => h0 c)
    calc _ ≤ ∑ c ∈ J.biUnion cls, wt s b g c * Real.exp (-Q) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun c hc => ?_) fun c _ _ => h0 c
          obtain ⟨i, hi⟩ := hcov c hc
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, c, hi⟩, hi⟩
      _ ≤ _ := hun J _ h0
  -- the exponential moment of one class
  have hone : ∀ i ∈ J, Integrable (fun g => Real.exp (t * (logSum (cls i) s b g - Q))) (stdG E) ∧
      ∫ g, Real.exp (t * (logSum (cls i) s b g - Q)) ∂stdG E ≤ Real.exp (4 * t ^ 2 * V) := by
    intro i hi
    obtain ⟨h1, h2⟩ := hconc (cls i) (hJ i hi)
    set m := ∫ g, logSum (cls i) s b g ∂stdG E
    have e1 : (fun g => Real.exp (t * (logSum (cls i) s b g - Q))) =
        fun g => Real.exp (-(t * Q)) * Real.exp (t * logSum (cls i) s b g) := by
      funext g; rw [← Real.exp_add]; congr 1; ring
    have e2 : (fun g => Real.exp (t * (logSum (cls i) s b g - Q))) =
        fun g => Real.exp (t * (m - Q)) * Real.exp (t * (logSum (cls i) s b g - m)) := by
      funext g; rw [← Real.exp_add]; congr 1; ring
    refine ⟨e1 ▸ h1.const_mul _, ?_⟩
    rw [e2, integral_const_mul]
    have h3 : Real.exp (t * (m - Q)) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.mpr (hQ i (hJ i hi))))
    calc _ ≤ 1 * ∫ g, Real.exp (t * (logSum (cls i) s b g - m)) ∂stdG E :=
          mul_le_mul_of_nonneg_right h3 (integral_nonneg fun g => (Real.exp_pos _).le)
      _ ≤ _ := by rw [one_mul]; exact h2
  have hint : Integrable (fun g => t * (logSum A s b g - Q)) (stdG E) :=
    ((logSum_integrable hA s b).sub (integrable_const Q)).const_mul t
  have hintA : Integrable (fun g => Real.exp (t * (logSum A s b g - Q))) (stdG E) := by
    have e1 : (fun g => Real.exp (t * (logSum A s b g - Q))) =
        fun g => Real.exp (-(t * Q)) * Real.exp (t * logSum A s b g) := by
      funext g; rw [← Real.exp_add]; congr 1; ring
    rw [e1]; exact (hconc A hA).1.const_mul _
  have hJen := convexOn_exp.map_integral_le (μ := stdG E) Real.continuous_exp.continuousOn
    isClosed_univ (Eventually.of_forall fun g => Set.mem_univ _) hint hintA
  have hm : t * (∫ g, logSum A s b g ∂stdG E - Q) = ∫ g, t * (logSum A s b g - Q) ∂stdG E := by
    rw [integral_const_mul, integral_sub (logSum_integrable hA s b) (integrable_const Q)]; simp
  have hcard : (J.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast Finset.card_le_univ J
  have hι : 0 < (Fintype.card ι : ℝ) := by
    obtain ⟨c, hc⟩ := hA
    obtain ⟨i, _⟩ := hcov c hc
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  have hfin : Real.exp (t * (∫ g, logSum A s b g ∂stdG E - Q)) ≤
      Real.exp (Real.log (Fintype.card ι) + 4 * t ^ 2 * V) := by
    rw [hm, Real.exp_add, Real.exp_log hι]
    refine hJen.trans ?_
    calc _ ≤ ∫ g, ∑ i ∈ J, Real.exp (t * (logSum (cls i) s b g - Q)) ∂stdG E :=
          integral_mono hintA (integrable_finsetSum _ fun i hi => (hone i hi).1) hpt
      _ = ∑ i ∈ J, ∫ g, Real.exp (t * (logSum (cls i) s b g - Q)) ∂stdG E :=
          integral_finsetSum _ fun i hi => (hone i hi).1
      _ ≤ ∑ _i ∈ J, Real.exp (4 * t ^ 2 * V) := Finset.sum_le_sum fun i hi => (hone i hi).2
      _ = J.card * Real.exp (4 * t ^ 2 * V) := by simp
      _ ≤ _ := by gcongr
  have h1 := Real.exp_le_exp.mp hfin
  have h2 : ∫ g, logSum A s b g ∂stdG E - Q ≤ (Real.log (Fintype.card ι) + 4 * t ^ 2 * V) / t := by
    rw [le_div_iff₀ ht]; linarith
  have h3 : (Real.log (Fintype.card ι) + 4 * t ^ 2 * V) / t =
      Real.log (Fintype.card ι) / t + 4 * t * V := by field_simp
  linarith

end SpinGlass
