module

public import SpinGlass.Proofs.HopfGridCone
public import SpinGlass.Proofs.HopfEnergyGrid
public import SpinGlass.Proofs.HopfPhi

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Asymptotics
namespace SpinGlass
variable {k : ℕ}

private theorem hopfGrid_quadratic_small {E : Type*} [NormedAddCommGroup E]
    (S : Set (ℝ × E)) (p : ℝ × E) :
    (fun r : ℝ × E => |r.1 - p.1| ^ 2 + ‖r.2 - p.2‖ ^ 2) =o[𝓝[S] p]
      (fun r : ℝ × E => |r.1 - p.1| + ‖r.2 - p.2‖) := by
  have hcont :
      Continuous (fun r : ℝ × E => |r.1 - p.1| + ‖r.2 - p.2‖) :=
    (continuous_fst.sub continuous_const).abs.add
      (continuous_snd.sub continuous_const).norm
  have hlim :
      Tendsto (fun r : ℝ × E => |r.1 - p.1| + ‖r.2 - p.2‖)
        (𝓝[S] p) (𝓝 0) := by
    simpa only [sub_self, abs_zero, norm_zero, add_zero] using
      ((hcont.tendsto p).mono_left
        (nhdsWithin_le_nhds : 𝓝[S] p ≤ 𝓝 p))
  apply Asymptotics.isLittleO_iff.2
  intro ε hε
  change ∀ᶠ r in 𝓝[S] p,
    ‖|r.1 - p.1| ^ 2 + ‖r.2 - p.2‖ ^ 2‖ ≤
      ε * ‖|r.1 - p.1| + ‖r.2 - p.2‖‖
  have hsmall : ∀ᶠ r in 𝓝[S] p,
      |r.1 - p.1| + ‖r.2 - p.2‖ < ε :=
    (tendsto_order.1 hlim).2 ε hε
  filter_upwards [hsmall] with r hr
  have ha : 0 ≤ |r.1 - p.1| := abs_nonneg _
  have hb : 0 ≤ ‖r.2 - p.2‖ := norm_nonneg _
  have hs : 0 ≤ |r.1 - p.1| + ‖r.2 - p.2‖ :=
    add_nonneg ha hb
  have hq : 0 ≤ |r.1 - p.1| ^ 2 + ‖r.2 - p.2‖ ^ 2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  simp only [Real.norm_eq_abs, abs_of_nonneg hq, abs_of_nonneg hs]
  nlinarith only [mul_nonneg ha hb,
    mul_le_mul_of_nonneg_right (le_of_lt hr) hs]

private theorem hopfGrid_smooth_c1 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {D : Set E}
    {φ φt : ℝ × E → ℝ} {φx : ℝ × E → E}
    (h : TestSmooth D φ φt φx) : TestC1 D φ φt φx := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro p hp
  exact (h.2.2 p hp).trans_isLittleO
    (hopfGrid_quadratic_small (Ioi 0 ×ˢ D) p)

private theorem hopfGrid_jointLip_continuousOn {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {u : ℝ → E → ℝ} (hu : JointLip C u) :
    ContinuousOn (fun p : ℝ × E => u p.1 p.2) (Ici 0 ×ˢ C) := by
  rcases hu with ⟨L, hL⟩
  intro p hp
  apply Metric.continuousWithinAt_iff.2
  intro ε hε
  have hLp : 0 < |L| + 1 := by positivity
  have hpos : 0 < 2 * (|L| + 1) := by positivity
  refine ⟨ε / (2 * (|L| + 1)), div_pos hε hpos, ?_⟩
  intro q hq hqp
  have hsum :
      |q.1 - p.1| + ‖q.2 - p.2‖ ≤ 2 * dist q p := by
    rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]
    linarith [le_max_left |q.1 - p.1| ‖q.2 - p.2‖,
      le_max_right |q.1 - p.1| ‖q.2 - p.2‖]
  have hsum0 : 0 ≤ |q.1 - p.1| + ‖q.2 - p.2‖ :=
    add_nonneg (abs_nonneg _) (norm_nonneg _)
  have hLle : L ≤ |L| + 1 := by
    linarith [le_abs_self L]
  have hqp' : dist q p * (2 * (|L| + 1)) < ε :=
    (lt_div_iff₀ hpos).mp hqp
  calc
    dist (u q.1 q.2) (u p.1 p.2) =
        |u q.1 q.2 - u p.1 p.2| := Real.dist_eq _ _
    _ ≤ L * (|q.1 - p.1| + ‖q.2 - p.2‖) :=
      hL q.1 p.1 hq.1 hp.1 q.2 hq.2 p.2 hp.2
    _ ≤ (|L| + 1) * (|q.1 - p.1| + ‖q.2 - p.2‖) :=
      mul_le_mul_of_nonneg_right hLle hsum0
    _ ≤ (|L| + 1) * (2 * dist q p) :=
      mul_le_mul_of_nonneg_left hsum hLp.le
    _ < ε := by nlinarith only [hqp']

private theorem hopfGrid_jointLip_class {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {u : ℝ → E → ℝ} (hlip : JointLip C u)
    (hmono : ∀ t, 0 ≤ t → DualIncreasing C (u t)) :
    ClassCX C u := by
  rcases hlip with ⟨L, hL⟩
  refine ⟨⟨L, ?_⟩, ⟨L, ?_⟩, hmono⟩
  · intro t ht x hx y hy
    simpa only [sub_self, abs_zero, zero_add] using
      hL t t ht ht x hx y hy
  · intro t ht x hx
    simpa only [sub_zero, sub_self, norm_zero, add_zero,
      abs_of_nonneg ht.le] using
      hL t 0 ht.le (le_refl 0) x hx x hx

private theorem hopfGrid_phi_lip {ν : Measure (Vec k)} (hφ : PhiGood ν)
    {K : ℕ} (hK : 0 < K) :
    LipOn (UGrid.cone k K) (fun a => phi ν (UGrid.lift a)) := by
  refine ⟨1, ?_⟩
  intro x hx y hy
  have hx2 := (UGrid.lift_qinf hK hx).q2
  have hy2 := (UGrid.lift_qinf hK hy).q2
  calc
    |phi ν (UGrid.lift x) - phi ν (UGrid.lift y)| ≤
        normOne (UGrid.lift x - UGrid.lift y) :=
      hφ.lip _ _ hx2.1 hy2.1
    _ ≤ normTwo (UGrid.lift x - UGrid.lift y) :=
      normOne_le_normTwo ((UGrid.lift_l2 x).sub (UGrid.lift_l2 y))
    _ = ‖x - y‖ := by
      rw [← UGrid.lift_sub, UGrid.normTwo_lift hK]
    _ = 1 * ‖x - y‖ := by rw [one_mul]

private theorem hopfGrid_phi_increasing {ν : Measure (Vec k)} (hφ : PhiGood ν)
    {K : ℕ} (hK : 0 < K) :
    DualIncreasing (UGrid.cone k K) (fun a => phi ν (UGrid.lift a)) := by
  intro x hx y hy hxy
  exact hφ.mono (UGrid.lift x) (UGrid.lift y)
    (UGrid.lift_qinf hK hx).q2
    (UGrid.lift_qinf hK hy).q2
    (UGrid.dual_lift hK hxy)

private theorem hopfGrid_phi_convex {ν : Measure (Vec k)} (hφ : PhiGood ν)
    {K : ℕ} (hK : 0 < K) :
    ConvexOn ℝ (UGrid.cone k K) (fun a => phi ν (UGrid.lift a)) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    exact (grid_closedCone k K).2.2 x hx y hy a b ha hb
  · intro x hx y hy a b ha hb hab
    simpa only [UGrid.lift_add, UGrid.lift_smul, smul_eq_mul] using
      (hφ.convex (UGrid.lift_qinf hK hx).q2
        (UGrid.lift_qinf hK hy).q2 ha hb hab)

theorem gridSolution_hopf (hk : 0 < k) (cx22 : CX_Theorem_2_2) (cxB1 : CX_Proposition_B_1) {ξ : Mat k → ℝ}
    {ν : Measure (Vec k)} (hξ : XiGood ξ) (hφ : PhiGood ν) {K : ℕ} (hK : 0 < K)
    {u : ℝ → UGrid k K → ℝ} (hu : IsGridSolution ξ ν K u) {t : ℝ} (ht : 0 ≤ t) {x : UGrid k K}
    (hx : x ∈ UGrid.cone k K) :
    (u t x : EReal) = coneHopf (UGrid.cone k K) (UGrid.energy ξ K)
      (fun a => phi ν (UGrid.lift a)) t x := by
  have hucx :
      SolvesCX (interior (UGrid.cone k K)) (UGrid.energy ξ K) u := by
    constructor
    · apply (hopfGrid_jointLip_continuousOn hu.1).mono
      intro p hp
      exact ⟨hp.1, interior_subset hp.2⟩
    · intro φ φt φx htest p hp
      exact hu.2.2.1.2 φ φt φx (hopfGrid_smooth_c1 htest) p hp
  have huclass : ClassCX (UGrid.cone k K) u :=
    hopfGrid_jointLip_class hu.1 hu.2.1
  have huinit :
      ∀ a ∈ interior (UGrid.cone k K),
        u 0 a = phi ν (UGrid.lift a) := by
    intro a ha
    exact hu.2.2.2 a (interior_subset ha)
  rcases cx22 (UGrid k K) (UGrid.cone k K) (UGrid.energy ξ K)
      (fun a => phi ν (UGrid.lift a))
      (grid_closedCone k K) (grid_pointed k K) (grid_generating k K)
      (energy_continuous hξ K) (energy_locallyLipschitz hξ K)
      (energy_increasing hξ hK)
      (hopfGrid_phi_lip hφ hK) (hopfGrid_phi_increasing hφ hK) with
    ⟨f, hf, huniq, hhopf⟩
  rw [huniq u hucx huinit huclass t ht x hx]
  exact hhopf (cxB1 k K hk hK) (hopfGrid_phi_convex hφ hK) t ht x hx

end SpinGlass
