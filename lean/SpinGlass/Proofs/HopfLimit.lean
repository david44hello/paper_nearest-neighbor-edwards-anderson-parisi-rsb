module

public import SpinGlass.Proofs.HopfGridFormula
public import SpinGlass.Proofs.HopfGridLimit
public import SpinGlass.Proofs.HopfEnergy

/-! The Hopf formula on grids passes to paths. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass
variable {k : ℕ}

variable {ξ : Mat k → ℝ} {ν : Measure (Vec k)}

private theorem inner_proj_sub {K : ℕ} (hK : 0 < K) {q r : Path k}
    (hq : Q2 q) (hr : Q2 r) (z : UGrid k K) :
    inner ℝ (UGrid.proj K q - UGrid.proj K r) z =
      pair (q - r) (UGrid.lift z) := by
  rw [inner_sub_left,
    pair_sub_left hq.l2 hr.l2 (UGrid.lift_l2 z),
    UGrid.pair_lift hK hq.l2 hq.ordered.symm z,
    UGrid.pair_lift hK hr.l2 hr.ordered.symm z]

private theorem real_le_of_sub_pos_le {a b : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → a - ε ≤ b) : a ≤ b := by
  by_contra! hab
  have hε : 0 < (a - b) / 2 := by linarith
  have hh := h ((a - b) / 2) hε
  linarith

private theorem ereal_le_of_real_lt {a b : EReal}
    (h : ∀ r : ℝ, (r : EReal) < a → (r : EReal) ≤ b) : a ≤ b := by
  have hn : -b ≤ -a := by
    apply EReal.le_of_forall_lt_iff_le.mp
    intro r hr
    have hr' : ((-r : ℝ) : EReal) < a := by
      first
      | simpa using (neg_lt_neg hr)
      | simpa using (EReal.neg_lt_neg hr)
      | simpa using (EReal.neg_lt_neg_iff.mpr hr)
    have hb := h (-r) hr'
    first
    | simpa using (neg_le_neg hb)
    | simpa using (EReal.neg_le_neg hb)
    | simpa using (EReal.neg_le_neg_iff.mpr hb)
  first
  | exact neg_le_neg_iff.mp hn
  | exact EReal.neg_le_neg_iff.mp hn

/-- The grid value is at most the value over all bounded paths. -/
theorem cone_le_hopf (hφ : PhiGood ν) {K : ℕ} (hK : 0 < K) (t : ℝ) {q : Path k} (hq : Q2 q) :
    coneHopf (UGrid.cone k K) (UGrid.energy ξ K) (fun a => phi ν (UGrid.lift a)) t
      (UGrid.proj K q) ≤ hopfValue ξ ν t q := by
  unfold coneHopf hopfValue
  refine iSup_le fun z => ?_
  refine le_iSup_of_le
    (⟨UGrid.lift z.1, UGrid.lift_qinf hK z.2⟩ :
      {p : Path k // Qinf p}) ?_
  refine le_iInf fun y => ?_
  refine iInf_le_of_le
    (⟨UGrid.proj K y.1, UGrid.proj_mem hK y.2.q2⟩ :
      UGrid.cone k K) ?_
  apply EReal.coe_le_coe_iff.mpr
  change
    phi ν (UGrid.lift (UGrid.proj K y.1)) +
        inner ℝ (UGrid.proj K q - UGrid.proj K y.1) z.1 +
        t * UGrid.energy ξ K z.1 ≤
      phi ν y.1 + pair (q - y.1) (UGrid.lift z.1) +
        t * pathEnergy ξ (UGrid.lift z.1)
  rw [inner_proj_sub hK hq y.2.q2 z.1,
    ← UGrid.pathEnergy_lift hK ξ z.1]
  have hmono :
      phi ν (UGrid.lift (UGrid.proj K y.1)) ≤ phi ν y.1 :=
    hφ.mono y.1 (UGrid.lift (UGrid.proj K y.1)) y.2.q2
      (UGrid.lift_qinf hK (UGrid.proj_mem hK y.2.q2)).q2
      (UGrid.sub_proj_dual hK y.2.q2)
  linarith only [hmono]

/-- For a fixed bounded trial path the grid values are in the limit at least its value. -/
theorem trial_le_cone (hξ : XiGood ξ) (hφ : PhiGood ν) (t : ℝ) {q p : Path k} (hq : Q2 q)
    (hp : Qinf p) {V : ℝ} (hV : ∀ y, Qinf y → V ≤ trialValue ξ ν t q y p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ((V - ε : ℝ) : EReal) ≤ coneHopf (UGrid.cone k K) (UGrid.energy ξ K)
      (fun a => phi ν (UGrid.lift a)) t (UGrid.proj K q) := by
  obtain ⟨B, hB⟩ := hp.2
  obtain ⟨L, _hL0, hL⟩ := pathEnergy_lip hξ B
  let C : ℝ := normTwo q + |t| * L
  have hlim :
      Tendsto
        (fun K : ℕ =>
          C * normTwo (UGrid.lift (UGrid.proj K p) - p))
        atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using
      (UGrid.lift_proj_tendsto hp.q2).const_mul C
  have hsmall :
      ∀ᶠ K : ℕ in atTop,
        C * normTwo (UGrid.lift (UGrid.proj K p) - p) < ε :=
    hlim.eventually (gt_mem_nhds hε)
  filter_upwards [eventually_gt_atTop 0, hsmall] with K hK hsmallK
  let P : Path k := UGrid.lift (UGrid.proj K p)
  have hP : Qinf P :=
    UGrid.lift_qinf hK (UGrid.proj_mem hK hp.q2)
  have hPB : ∀ s ∈ unitTime, frob (P s) ≤ B :=
    UGrid.lift_proj_bound hK hp hB
  have hpair :
      |pair q (P - p)| ≤ normTwo q * normTwo (P - p) :=
    abs_pair_le hq.l2 (hP.l2.sub hp.l2)
  have henergy :
      |pathEnergy ξ P - pathEnergy ξ p| ≤ L * normTwo (P - p) :=
    hL P p hP.l2 hp.l2 hPB hB
  have herrAbs :
      |pair q (P - p) + t * (pathEnergy ξ P - pathEnergy ξ p)| ≤
        C * normTwo (P - p) := by
    calc
      _ ≤ |pair q (P - p)| +
          |t * (pathEnergy ξ P - pathEnergy ξ p)| := by
        apply abs_le.mpr
        constructor
        · linarith only
            [neg_abs_le (pair q (P - p)),
              neg_abs_le (t * (pathEnergy ξ P - pathEnergy ξ p))]
        · linarith only
            [le_abs_self (pair q (P - p)),
              le_abs_self (t * (pathEnergy ξ P - pathEnergy ξ p))]
      _ = |pair q (P - p)| +
          |t| * |pathEnergy ξ P - pathEnergy ξ p| := by
        rw [abs_mul]
      _ ≤ normTwo q * normTwo (P - p) +
          |t| * (L * normTwo (P - p)) :=
        add_le_add hpair
          (mul_le_mul_of_nonneg_left henergy (abs_nonneg t))
      _ = C * normTwo (P - p) := by
        dsimp only [C]
        ring
  change C * normTwo (P - p) < ε at hsmallK
  have herr :
      -ε ≤ pair q (P - p) +
        t * (pathEnergy ξ P - pathEnergy ξ p) :=
    (neg_lt_neg (lt_of_le_of_lt herrAbs hsmallK)).le.trans
      (neg_abs_le _)
  unfold coneHopf
  refine le_iSup_of_le
    (⟨UGrid.proj K p, UGrid.proj_mem hK hp.q2⟩ :
      UGrid.cone k K) ?_
  refine le_iInf fun y => ?_
  apply EReal.coe_le_coe_iff.mpr
  let Y : Path k := UGrid.lift y.1
  have hY : Qinf Y := UGrid.lift_qinf hK y.2
  have hv := hV Y hY
  change V ≤ phi ν Y + pair (q - Y) p + t * pathEnergy ξ p at hv
  have hcov : pair Y P ≤ pair Y p := by
    have hd : 0 ≤ pair (p - P) Y :=
      UGrid.sub_proj_dual hK hp.q2 Y hY.q2
    rw [pair_sub_left hp.l2 hP.l2 hY.l2,
      pair_comm p Y, pair_comm P Y] at hd
    exact sub_nonneg.mp hd
  have hin :
      inner ℝ (UGrid.proj K q - y.1) (UGrid.proj K p) =
        pair (q - Y) P := by
    have hh := inner_proj_sub hK hq hY.q2 (UGrid.proj K p)
    simpa only [Y, P, UGrid.proj_lift hK] using hh
  change V - ε ≤
    phi ν Y + inner ℝ (UGrid.proj K q - y.1) (UGrid.proj K p) +
      t * UGrid.energy ξ K (UGrid.proj K p)
  rw [hin, ← UGrid.pathEnergy_lift hK ξ (UGrid.proj K p)]
  change V - ε ≤ phi ν Y + pair (q - Y) P + t * pathEnergy ξ P
  rw [pair_sub_left hq.l2 hY.l2 hP.l2]
  rw [pair_sub_left hq.l2 hY.l2 hp.l2] at hv
  rw [pair_sub_right hq.l2 hP.l2 hp.l2] at herr
  nlinarith

/-- The solution of the equation is the Hopf value. -/
theorem hopf_of_solution (hk : 0 < k) (cx22 : CX_Theorem_2_2) (cxB1 : CX_Proposition_B_1) (hξ : XiGood ξ)
    (hφ : PhiGood ν) {f : ℝ → Path k → ℝ} (hf : IsHJSolution ξ ν f) {t : ℝ} (ht : 0 ≤ t)
    {q : Path k} (hq : Q2 q) : ((f t q : ℝ) : EReal) = hopfValue ξ ν t q := by
  rcases hf with ⟨u, hu, hlim⟩
  have hlimR := hlim t ht q hq
  have hgrid (K : ℕ) (hK : 0 < K) :
      ((u K t (UGrid.proj K q) : ℝ) : EReal) =
        coneHopf (UGrid.cone k K) (UGrid.energy ξ K)
          (fun a => phi ν (UGrid.lift a)) t (UGrid.proj K q) := by
    exact gridSolution_hopf hk cx22 cxB1 hξ hφ hK (hu K hK) ht
      (UGrid.proj_mem hK hq)
  apply le_antisymm
  · have hcoe : Continuous (fun r : ℝ => (r : EReal)) :=
      continuous_coe_real_ereal
    have hlimE :
        Tendsto
          (fun K : ℕ => ((u K t (UGrid.proj K q) : ℝ) : EReal))
          atTop (𝓝 ((f t q : ℝ) : EReal)) :=
      (hcoe.tendsto (f t q)).comp hlimR
    apply le_of_tendsto hlimE
    filter_upwards [eventually_gt_atTop 0] with K hK
    rw [hgrid K hK]
    exact cone_le_hopf hφ hK t hq
  · unfold hopfValue
    refine iSup_le fun p => ?_
    apply ereal_le_of_real_lt
    intro V hV
    have htrial :
        ∀ y, Qinf y → V ≤ trialValue ξ ν t q y p.1 := by
      intro y hy
      apply EReal.coe_le_coe_iff.mp
      exact hV.le.trans
        (iInf_le _ (⟨y, hy⟩ : {y : Path k // Qinf y}))
    apply EReal.coe_le_coe_iff.mpr
    apply real_le_of_sub_pos_le
    intro ε hε
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlimR
    filter_upwards
      [trial_le_cone hξ hφ t hq p.2 htrial hε,
        eventually_gt_atTop 0] with K hbound hK
    rw [← hgrid K hK] at hbound
    exact EReal.coe_le_coe_iff.mp hbound

end SpinGlass
