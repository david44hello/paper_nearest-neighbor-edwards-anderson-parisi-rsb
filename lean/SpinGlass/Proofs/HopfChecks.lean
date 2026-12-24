-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Paper.Hopf

/-! Checks of the definitions of Section 3. No other file imports this one. The
three lemmas on viscosity solutions are needed again in the proof of Theorem 3.1. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Asymptotics
namespace SpinGlass
variable {k : ℕ}

/-- The covariance assumptions can hold: `ξ = 0`, `X = 0`. -/
example {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    CovarianceAssumptions (k := k) (fun _ => 0) (fun _ _ _ => 0) P where
  smooth := contDiff_const
  series := ⟨fun _ => 0, fun A => by simpa using hasSum_zero⟩
  zero := rfl
  gaussian := fun N => ⟨fun I => by
    have h : HasGaussianLaw (fun _ : Ω => (0 : I → ℝ)) P := by
      refine ⟨aemeasurable_const, ?_⟩
      rw [Measure.map_const, measure_univ, one_smul]
      infer_instance
    exact h⟩
  centered := by simp
  covariance := by simp
  measurable := fun N => measurable_const

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem smooth_c1 {D : Set E} {φ φt : ℝ × E → ℝ} {φx : ℝ × E → E}
    (h : TestSmooth D φ φt φx) : TestC1 D φ φt φx := by
  refine ⟨h.1, h.2.1, fun p hp => (h.2.2 p hp).trans_isLittleO ?_⟩
  have h1 : (fun r : ℝ × E => |r.1 - p.1| ^ 2 + ‖r.2 - p.2‖ ^ 2) =O[𝓝[Ioi 0 ×ˢ D] p]
      fun r => (|r.1 - p.1| + ‖r.2 - p.2‖) * (|r.1 - p.1| + ‖r.2 - p.2‖) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun r => ?_)
    have ha := abs_nonneg (r.1 - p.1)
    have hb := norm_nonneg (r.2 - p.2)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    nlinarith [mul_nonneg ha hb]
  refine h1.trans_isLittleO ?_
  have h2 : Tendsto (fun r : ℝ × E => |r.1 - p.1| + ‖r.2 - p.2‖) (𝓝[Ioi 0 ×ˢ D] p) (𝓝 0) := by
    have hc : Continuous fun r : ℝ × E => |r.1 - p.1| + ‖r.2 - p.2‖ := by fun_prop
    have := hc.tendsto p
    simp only [sub_self, abs_zero, norm_zero, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h3 := ((isLittleO_one_iff ℝ).2 h2).mul_isBigO
    (isBigO_refl (fun r : ℝ × E => |r.1 - p.1| + ‖r.2 - p.2‖) (𝓝[Ioi 0 ×ˢ D] p))
  simpa using h3

theorem jointLip_class {C : Set E} {u : ℝ → E → ℝ} (h : JointLip C u)
    (hm : ∀ t, 0 ≤ t → DualIncreasing C (u t)) : ClassCX C u := by
  obtain ⟨L, hL⟩ := h
  refine ⟨⟨L, fun t ht x hx y hy => by simpa using hL t t ht ht x hx y hy⟩,
    ⟨L, fun t ht x hx => ?_⟩, hm⟩
  have := hL t 0 ht.le le_rfl x hx x hx
  simpa [abs_of_pos ht] using this

theorem jointLip_continuousOn {C : Set E} {u : ℝ → E → ℝ} (h : JointLip C u) :
    ContinuousOn (fun r : ℝ × E => u r.1 r.2) (Ici 0 ×ˢ C) := by
  obtain ⟨L, hL⟩ := h
  intro p hp
  have h0 : Tendsto (fun r : ℝ × E => L * (|r.1 - p.1| + ‖r.2 - p.2‖)) (𝓝[Ici 0 ×ˢ C] p) (𝓝 0) := by
    have hc : Continuous fun r : ℝ × E => L * (|r.1 - p.1| + ‖r.2 - p.2‖) := by fun_prop
    have := hc.tendsto p
    simp only [sub_self, abs_zero, norm_zero, add_zero, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h0
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [Real.dist_eq]
  exact hL r.1 p.1 hr.1 hp.1 r.2 hr.2 p.2 hp.2
end

/-- A solution of [CHI] on the grid is the Hopf function of [CX]. The named
hypotheses are facts that the paper proves. -/
example (cx22 : CX_Theorem_2_2) (cxB1 : CX_Proposition_B_1) (hk : 0 < k) {K : ℕ} (hK : 0 < K)
    {ξ : Mat k → ℝ} {ν : Measure (Vec k)}
    (h1 : ClosedCone (UGrid.cone k K)) (h2 : Pointed (UGrid.cone k K))
    (h3 : Generating (UGrid.cone k K)) (h4 : Continuous (UGrid.energy ξ K))
    (h5 : LocallyLipschitzOn (UGrid.cone k K) (UGrid.energy ξ K))
    (h6 : DualIncreasing (UGrid.cone k K) (UGrid.energy ξ K))
    (h7 : LipOn (UGrid.cone k K) fun a => phi ν (UGrid.lift a))
    (h8 : DualIncreasing (UGrid.cone k K) fun a => phi ν (UGrid.lift a))
    (h9 : ConvexOn ℝ (UGrid.cone k K) fun a => phi ν (UGrid.lift a))
    {u : ℝ → UGrid k K → ℝ} (hu : IsGridSolution ξ ν K u) :
    ∀ t, 0 ≤ t → ∀ x ∈ UGrid.cone k K, (u t x : EReal)
      = coneHopf (UGrid.cone k K) (UGrid.energy ξ K) (fun a => phi ν (UGrid.lift a)) t x := by
  obtain ⟨f, -, huniq, hhopf⟩ := cx22 (UGrid k K) (UGrid.cone k K) (UGrid.energy ξ K)
    (fun a => phi ν (UGrid.lift a)) h1 h2 h3 h4 h5 h6 h7 h8
  intro t ht x hx
  rw [← hhopf (cxB1 k K hk hK) h9 t ht x hx]
  congr 1
  refine huniq u ⟨?_, ?_⟩ (fun a ha => hu.2.2.2 a (interior_subset ha))
    (jointLip_class hu.1 hu.2.1) t ht x hx
  · exact (jointLip_continuousOn hu.1).mono (prod_mono le_rfl interior_subset)
  · intro φ φt φx hφ
    exact hu.2.2.1.2 φ φt φx (smooth_c1 hφ)

/-- The blocks of `P_K q` are the printed averages, for symmetric `q`. -/
example {K : ℕ} (hK : 0 < K) (q : Path k) (hq : ∀ s, (q s).IsSymm) (j : Fin K) (a b : Fin k) :
    UGrid.block (UGrid.proj K q) j a b = K * ∫ s in UGrid.cell K j, q s a b := by
  have hsq : Real.sqrt K * Real.sqrt K = K := Real.mul_self_sqrt (Nat.cast_nonneg K)
  have h : ∀ s, (q s a b + q s b a) / 2 = q s a b := by
    intro s; rw [(hq s).apply a b]; ring
  simp only [UGrid.block, UGrid.proj, Matrix.of_apply, h]
  rw [← mul_assoc, hsq]

/-- The lift has the value of block `j` on the cell `j`. -/
example {K : ℕ} (hK : 0 < K) (x : UGrid k K) (j : Fin K) (s : ℝ) (hs : s ∈ UGrid.cell K j) :
    UGrid.lift x s = UGrid.block x j := by
  have hpos : (0 : ℝ) < K := by exact_mod_cast hK
  unfold UGrid.lift
  rw [Finset.sum_eq_single j]
  · simp [indicator_of_mem hs]
  · intro i _ hij
    refine indicator_of_notMem (fun hi => hij ?_) _
    simp only [UGrid.cell, mem_Ico, div_le_iff₀ hpos, lt_div_iff₀ hpos] at hs hi
    have h1 : ((i : ℕ) : ℝ) < (j : ℕ) + 1 := lt_of_le_of_lt hi.1 hs.2
    have h2 : ((j : ℕ) : ℝ) < (i : ℕ) + 1 := lt_of_le_of_lt hs.1 hi.2
    have h1' : (i : ℕ) < (j : ℕ) + 1 := by exact_mod_cast h1
    have h2' : (j : ℕ) < (i : ℕ) + 1 := by exact_mod_cast h2
    exact Fin.ext (by omega)
  · simp

/-- With `N = 1` the step on sites agrees in form with `logStep`. -/
example (a : ℝ) (Q : Mat k) (f : (Fin 1 → Vec k) → ℝ) (x : Vec k) :
    siteStep a Q f (fun _ => x) = logStep a Q (fun y => f fun _ => y) x := by
  have hm := (measurePreserving_funUnique (gauss Q) (Fin 1)).symm
  have he : ∀ g : (Fin 1 → Vec k) → ℝ, ∫ z, g z ∂(Measure.pi fun _ : Fin 1 => gauss Q)
      = ∫ z, g (fun _ => z) ∂gauss Q := by
    intro g
    exact (hm.integral_comp (MeasurableEquiv.measurableEmbedding _) g).symm
  unfold siteStep logStep
  rw [he, he]
  rfl

end SpinGlass
