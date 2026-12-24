-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.AffineBound
public import SpinGlass.Proofs.GapInput
public import SpinGlass.Proofs.GapSum

/-! Proposition 5.1, the pair estimate. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass

open Gap

/-- A convex combination of paths of a box. -/
theorem Gap.box_mix {k : ℕ} {B e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1) {N : Network}
    {X : Site N → Path k} (hX : ∀ x, PathBox B (X x)) (x : Site N) :
    PathBox B (X x + e • (∑ y, N.S x y • X y - X x)) := by
  have hsum : ∀ s : Finset (Site N), OrderedPath (∑ y ∈ s, N.S x y • X y) := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using OrderedPath.zero
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact ((hX i).1.smul (N.nonneg x i)).add ih
  have he : X x + e • (∑ y, N.S x y • X y - X x) = (1 - e) • X x + e • ∑ y, N.S x y • X y := by
    module
  rw [he]
  refine ⟨((hX x).1.smul (by linarith)).add ((hsum _).smul h0), fun s hs => ?_⟩
  have h2 : B • (1 : Mat k) - ((1 - e) • X x + e • ∑ y, N.S x y • X y) s =
      (1 - e) • (B • (1 : Mat k) - X x s) + e • ∑ y, N.S x y • (B • (1 : Mat k) - X y s) := by
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_smul, N.row, one_smul]
    module
  rw [h2]
  refine (((hX x).2 s hs).smul (by linarith)).add (Matrix.PosSemidef.smul ?_ h0)
  exact Matrix.posSemidef_sum _ fun y _ => ((hX y).2 s hs).smul (N.nonneg x y)

/-- The product mean of a law on the four spin values, as a sum over these values. -/
theorem Gap.mean_corner {ν : FiniteLaw 2} (hν : ∀ s ∈ ν.supp, s ∈ spinPairs) :
    ∑ s ∈ ν.supp, ν.weight s * (s 0 * s 1) =
      ∑ b, ν.mass (corner b) * (corner b 0 * corner b 1) := by
  classical
  have h1 : ν.supp ⊆ Finset.univ.image corner := fun s hs => by
    have h2 := hν s hs
    refine Finset.mem_image.mpr ⟨(decide (s 0 = 1), decide (s 1 = 1)), Finset.mem_univ _, ?_⟩
    ext i
    fin_cases i
    · rcases h2 0 with h3 | h3 <;> simp [corner, signVal, h3] <;> norm_num
    · rcases h2 1 with h3 | h3 <;> simp [corner, signVal, h3] <;> norm_num
  rw [← Finset.sum_image (f := fun s => ν.mass s * (s 0 * s 1)) corner_inj.injOn,
    ← Finset.sum_subset h1 fun s _ hs => by rw [FiniteLaw.mass, ite_eq_right hs, zero_mul]]
  exact Finset.sum_congr rfl fun s hs => by rw [FiniteLaw.mass, ite_eq_left hs]

open Classical in
theorem Gap.prod_corner (N : Network) (σ : Fin 2 → Spin N) (x : Site N) :
    prodSpin N σ x = ∑ b, (if spinVec N σ x = corner b then (1 : ℝ) else 0) *
      (corner b 0 * corner b 1) := by
  have h1 : spinVec N σ x = corner (σ 0 x, σ 1 x) := by
    ext i; fin_cases i <;> simp [spinVec, corner]
  rw [Finset.sum_eq_single (σ 0 x, σ 1 x)]
  · rw [ite_eq_left h1, one_mul]; simp [prodSpin, corner]
  · intro b _ hb
    rw [ite_eq_right fun h => hb (corner_inj (h.symm.trans h1)), zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem Gap.corner_mem (b : Bool × Bool) : corner b ∈ spinPairs := fun a => by
  rcases b with ⟨b, d⟩
  fin_cases a <;> cases b <;> cases d <;> simp [corner, signVal]

theorem Gap.corner_prod_sq (b : Bool × Bool) : (corner b 0 * corner b 1) ^ 2 = 1 := by
  rcases b with ⟨b, d⟩
  cases b <;> cases d <;> simp [corner, signVal]

/-- Four small norms give a small norm of the sum. -/
theorem Gap.four_norms {N : Network} (T : Site N → Site N → ℝ) {f : Bool × Bool → Site N → ℝ}
    {F : Site N → ℝ} (hF : ∀ x, F x = ∑ b, f b x * (corner b 0 * corner b 1)) {ε : ℝ}
    (h : ∀ b, sqNorm N (act T (f b)) ≤ ε) : sqNorm N (act T F) ≤ 16 * ε := by
  have h1 : ∀ x, act T F x = ∑ b, act T (f b) x * (corner b 0 * corner b 1) := fun x => by
    simp only [act, hF, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y _ => by ring
  have h2 : ∀ x, act T F x ^ 2 ≤ ∑ b, 4 * act T (f b) x ^ 2 := fun x => by
    rw [h1 x]
    refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ)).trans (le_of_eq ?_)
    have h5 : ∀ b, (act T (f b) x * (corner b 0 * corner b 1)) ^ 2 = act T (f b) x ^ 2 :=
      fun b => by rw [mul_pow, Gap.corner_prod_sq, mul_one]
    simp only [h5, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Finset.mul_sum]
    norm_num
  have h3 : sqNorm N (act T F) ≤ ∑ b, 4 * sqNorm N (act T (f b)) := by
    refine (avg_mono h2).trans (le_of_eq ?_)
    simp only [avg, sqNorm]
    rw [Finset.sum_comm, Finset.sum_div]
    exact Finset.sum_congr rfl fun b _ => by rw [← Finset.mul_sum, mul_div_assoc]
  refine h3.trans ((Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h b)
    (by norm_num : (0 : ℝ) ≤ 4)).trans (le_of_eq ?_))
  simp [Fintype.sum_prod_type]
  ring

/-- The pair estimate. The constant `a` depends on `β` alone. For every tolerance `ε` there
is a bound `b` on the entries below which, uniformly in the system, in one more kernel `T`
and in a given partition into `m` parts, the pairs are covered by at most `exp (ε n)`
classes with profiles `r`. On a class `z - r` vanishes in the mean on each part and is
small under `S` and `T`, and the pressure on every nonempty subset is at most
`2 P - a ‖(I - S) r‖²_{2,n} + ε`, with the mean over the sites in this norm. -/
theorem pair_gap (C : Cited) {β : ℝ} (hβ : 1 < β) {μ : ProbabilityMeasure Level}
    (hμ : IsParisiMeasure β μ) :
    ∃ a : ℝ, 0 < a ∧ ∀ (m : ℕ) (ε : ℝ), 0 < ε → ∃ b : ℝ, 0 < b ∧
      ∀ N : Network, (∀ x y, N.S x y ≤ b) →
      ∀ T : Site N → Site N → ℝ, IsKernel T → (∀ x y, T x y ≤ b) → ∀ part : Site N → Fin m,
      ∃ (ι : Type) (_ : Fintype ι) (cls : ι → Finset (Fin 2 → Spin N)) (r : ι → Site N → ℝ),
        (Fintype.card ι : ℝ) ≤ Real.exp (ε * N.n) ∧ (∀ σ, ∃ i, σ ∈ cls i) ∧
        ∀ i, (∀ x, |r i x| ≤ 1) ∧
          (∀ σ ∈ cls i,
            (∀ j, ∑ x ∈ Finset.univ.filter (fun x => part x = j), (prodSpin N σ x - r i x) = 0) ∧
            sqNorm N (act N.S fun x => prodSpin N σ x - r i x) ≤ ε ∧
            sqNorm N (act T fun x => prodSpin N σ x - r i x) ≤ ε) ∧
          ∀ A ⊆ cls i, A.Nonempty →
            pressureOn β N A ≤ 2 * parisi β μ - a * sqNorm N (fun x => r i x - act N.S (r i) x) + ε := by
  classical
  obtain ⟨a, g, v₀, η, K, G, ha, h0, h1, hη, hK, hg, hG, hgood, hbad⟩ := pair_input C hβ hμ
  have hβ0 : 0 < β := by linarith
  have hc : 0 < β ^ 2 / 4 := by positivity
  have hG0 : 0 ≤ G := (hG 0 ⟨le_rfl, h0⟩).1.trans (hG 0 ⟨le_rfl, h0⟩).2
  obtain ⟨e, A₀, he0, he1, hA₀, hsum⟩ := pressure_sum hc hη hK hG0
  refine ⟨A₀, hA₀, fun m ε hε => ?_⟩
  obtain ⟨b, hb, hall⟩ := affine_bound C hβ0 (P := 2) (B := β ^ 2) (by norm_num)
    (by nlinarith [sq_nonneg β]) m (ε := ε / 16) (by positivity)
  refine ⟨b, hb, fun N hN T hT hTb part => ?_⟩
  obtain ⟨ι, hι, cls, ν, hcard, hcov, hcls⟩ := hall N hN T hT hTb part
  set r : ι → Site N → ℝ := fun i x => ∑ s ∈ (ν i x).supp, (ν i x).weight s * (s 0 * s 1)
  refine ⟨ι, hι, cls, r, hcard.trans (Real.exp_le_exp.mpr ?_), hcov, fun i => ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  obtain ⟨hsupp, hmatch, hpress⟩ := hcls i
  have hr : ∀ x, |r i x| ≤ 1 := fun x => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← (ν i x).total]
    refine Finset.sum_le_sum fun s hs => ?_
    have h2 := hsupp x s hs
    have h3 : |s 0 * s 1| = 1 := by
      rcases h2 0 with h4 | h4 <;> rcases h2 1 with h5 | h5 <;> rw [h4, h5] <;> norm_num
    rw [abs_mul, h3, mul_one, abs_of_pos ((ν i x).pos s hs)]
  refine ⟨hr, fun σ hσ => ?_, fun A hA hne => ?_⟩
  · have hdiff : ∀ x, prodSpin N σ x - r i x = ∑ d,
        ((if spinVec N σ x = corner d then (1 : ℝ) else 0) - (ν i x).mass (corner d)) *
          (corner d 0 * corner d 1) := fun x => by
      rw [Gap.prod_corner, show r i x = _ from Gap.mean_corner (hsupp x), ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun d _ => by ring
    have h2 := fun d => hmatch σ hσ (corner d) (Gap.corner_mem d)
    refine ⟨fun j => ?_, ?_, ?_⟩
    · simp only [hdiff]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun d _ => ?_
      rw [← Finset.sum_mul, (h2 d).1 j, zero_mul]
    · refine (Gap.four_norms N.S hdiff fun d => (h2 d).2.1).trans (le_of_eq (by ring))
    · refine (Gap.four_norms T hdiff fun d => (h2 d).2.2).trans (le_of_eq (by ring))
  · -- the slopes and the lower bounds of the infima
    set w : Site N → Path 2 := fun x =>
      ∑ y, N.S x y • pairPath a (r i y) |r i y| - pairPath a (r i x) |r i x| with hw
    set h : Site N → Path 2 := fun x => if |r i x| ≤ v₀ then e • w x else 0 with hh
    have hbox : ∀ x, PathBox 2 (pairPath a (r i x) |r i x| + h x) := fun x => by
      by_cases h2 : |r i x| ≤ v₀
      · simp only [hh, ite_eq_left h2, hw]
        exact Gap.box_mix he0.le he1.le (fun y => pairPath_box ha (hr y)) x
      · simp only [hh, ite_eq_right h2, add_zero]
        exact pairPath_box ha (hr x)
    have hhL : ∀ x, L2P (h x) := fun x => by
      simp only [hh]; split_ifs
      · exact ((L2P.sum fun y _ => (pp_l2 ha (r i y)).smul _).sub (pp_l2 ha (r i x))).smul _
      · exact L2P.zero
    have h3 := hpress A hA hne (fun x => pairPath a (r i x) |r i x| + h x) hbox
      (fun x => if |r i x| ≤ v₀ then intercept (β ^ 2 / 4) (parisi β μ) a (r i x) -
            pair (h x) ((2 * (β ^ 2 / 4)) • (pairPath a (r i x) |r i x| +
              tailOf (g |r i x|) (r i x))) -
            K * pair (h x) (h x) else intercept (β ^ 2 / 4) (parisi β μ) a (r i x) + η)
      (fun x l hl => by
        have h4 : (pairLaw (r i x)).stepValue l ≤ (ν i x).stepValue l :=
          pairLaw_le (hsupp x) hl.1
        by_cases h2 : |r i x| ≤ v₀
        · have h5 := hgood (r i x) h2 (h x) (hhL x) l hl
          rw [ite_eq_left h2, show 2 * (β ^ 2 / 4) = β ^ 2 / 2 by ring]
          linarith
        · have h5 := hbad (r i x) (not_le.mp h2).le (hr x) l hl
          have h6 : h x = 0 := by simp only [hh, ite_eq_right h2]
          rw [ite_eq_right h2, h6, add_zero]
          linarith)
    have h7 := hsum N (r i) a g v₀ (parisi β μ) ha hr h0 hg hG h fun x => rfl
    have h8 : (fun x => (ν i x).second) = fun x => sym2 1 (r i x) :=
      funext fun x => second_eq (hsupp x)
    rw [h8] at h3
    linarith

end SpinGlass
