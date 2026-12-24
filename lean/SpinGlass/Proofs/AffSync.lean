-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.AffLimit
public import SpinGlass.Proofs.AffLevels
public import SpinGlass.Proofs.AffSkew

/-! Synchronization with error terms: arrays with approximate Ghirlanda--Guerra identities
have nearly the conditional variances of exact ones, and a small skew part. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open OAI.SphericalPerceptron
namespace SpinGlass.Aff

private lemma entry_cont_sy (a b : ℕ) : Continuous fun Q : PairedOverlapArray => Q a b :=
  (continuous_apply b).comp (continuous_apply a)

private lemma int_tendsto {μ : ℕ → ProbabilityMeasure PairedOverlapArray}
    {μ' : ProbabilityMeasure PairedOverlapArray} (ht : Tendsto μ atTop (𝓝 μ'))
    {G : PairedOverlapArray → ℝ} (hG : Continuous G) {C : ℝ} (hC : ∀ Q, |G Q| ≤ C) :
    Tendsto (fun j => ∫ Q, G Q ∂(μ j : Measure PairedOverlapArray)) atTop
      (𝓝 (∫ Q, G Q ∂(μ' : Measure PairedOverlapArray))) :=
  (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht)
    (BoundedContinuousFunction.ofNormedAddCommGroup G hG C hC)

private lemma box_closed (R : ℝ) :
    IsClosed {Q : PairedOverlapArray | ∀ a b, |(Q a b).1| ≤ R ∧ |(Q a b).2| ≤ R} := by
  simp only [Set.setOf_forall]
  refine isClosed_iInter fun a => isClosed_iInter fun b => ?_
  exact (isClosed_le (continuous_fst.comp (entry_cont_sy a b)).abs continuous_const).inter
    (isClosed_le (continuous_snd.comp (entry_cont_sy a b)).abs continuous_const)

private lemma gram_closed {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    IsClosed {Q : PairedOverlapArray |
      ∀ n, Matrix.PosSemidef (overlapBlock id n (scalarArray f Q))} := by
  simp only [Set.setOf_forall]
  refine isClosed_iInter fun n => ?_
  have hiff := fun Q : PairedOverlapArray =>
    Matrix.posSemidef_iff_dotProduct_mulVec (M := overlapBlock id n (scalarArray f Q))
  simp_rw [hiff]
  simp only [Set.ofPred_and, Set.ofPred_forall]
  have he : ∀ a b : Fin n, Continuous fun Q : PairedOverlapArray =>
      overlapBlock id n (scalarArray f Q) a b := fun a b => hf.comp (entry_cont_sy a b)
  have hM : Continuous fun Q : PairedOverlapArray =>
      (overlapBlock id n (scalarArray f Q) : Matrix (Fin n) (Fin n) ℝ) :=
    continuous_pi fun a => continuous_pi fun b => he a b
  refine IsClosed.inter ?_ ?_
  · exact isClosed_eq (Continuous.matrix_conjTranspose hM) hM
  · refine isClosed_iInter fun x => isClosed_le continuous_const ?_
    exact continuous_const.dotProduct (hM.matrix_mulVec continuous_const)

/-- A function with the value one at `j / r` and zero at the other levels. -/
private def tent (r j : ℕ) (x : ℝ) : ℝ := max 0 (1 - 2 * r * |x - j / r|)

private lemma tent_cont (r j : ℕ) : Continuous (tent r j) := by
  unfold tent
  fun_prop

private lemma tent_le (r j : ℕ) (x : ℝ) : |tent r j x| ≤ 1 := by
  unfold tent
  rw [abs_of_nonneg (le_max_left _ _)]
  refine max_le zero_le_one ?_
  have : 0 ≤ 2 * (r : ℝ) * |x - j / r| := by positivity
  linarith

private lemma tent_level {r : ℕ} (hr : 1 ≤ r) (i j : ℕ) :
    tent r j ((i : ℝ) / r) = if (i : ℝ) / r = (j : ℝ) / r then 1 else 0 := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  unfold tent
  split_ifs with h
  · simp [h]
  · have hij : i ≠ j := fun h' => h (by rw [h'])
    have h1 : (1 : ℝ) ≤ |(i : ℝ) - j| := by
      have : (1 : ℤ) ≤ |(i : ℤ) - j| := Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hij))
      exact_mod_cast this
    have h2 : 2 * (r : ℝ) * |(i : ℝ) / r - j / r| = 2 * |(i : ℝ) - j| := by
      rw [← sub_div, abs_div, abs_of_pos hr0]
      field_simp
    rw [h2]
    exact max_eq_left (by linarith)

private def cut (R x : ℝ) : ℝ := max (-R) (min R x)

private lemma cut_cont (R : ℝ) : Continuous (cut R) := by
  unfold cut
  fun_prop

private lemma cut_le {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : |cut R x| ≤ R :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma cut_eq {R x : ℝ} (h : |x| ≤ R) : cut R x = x := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  rw [cut, min_eq_right h2, max_eq_right h1]

/-- The moment of order `m` on the level `j`, as a continuous function. -/
private def lvl (r j m : ℕ) (Q : PairedOverlapArray) : ℝ :=
  tent r j (Q 0 1).2 * cut 1 (Q 0 1).1 ^ m

private lemma lvl_cont (r j m : ℕ) : Continuous (lvl r j m) :=
  ((tent_cont r j).comp (continuous_snd.comp (entry_cont_sy 0 1))).mul
    (((cut_cont 1).comp (continuous_fst.comp (entry_cont_sy 0 1))).pow m)

private lemma lvl_le (r j m : ℕ) (Q : PairedOverlapArray) : |lvl r j m Q| ≤ 1 := by
  rw [lvl, abs_mul, abs_pow]
  exact mul_le_one₀ (tent_le _ _ _) (by positivity)
    (pow_le_one₀ (abs_nonneg _) (cut_le zero_le_one _))

private lemma lvl_int {r : ℕ} (hr : 1 ≤ r) {μ : Measure PairedOverlapArray} (hb : Boxed 1 μ)
    (hL : ∀ᵐ Q ∂μ, ∃ j ≤ r, (Q 0 1).2 = (j : ℝ) / r) (j m : ℕ) :
    ∫ Q, (if (Q 0 1).2 = (j : ℝ) / r then (Q 0 1).1 ^ m else 0) ∂μ = ∫ Q, lvl r j m Q ∂μ := by
  refine integral_congr_ae ?_
  filter_upwards [hb, hL] with Q hQ hi'
  obtain ⟨i, -, hi⟩ := hi'
  rw [lvl, cut_eq (hQ 0 1).1, hi, tent_level hr]
  split_ifs <;> simp

private lemma lvl_mass {r : ℕ} (hr : 1 ≤ r) {μ : Measure PairedOverlapArray} (hb : Boxed 1 μ)
    (hL : ∀ᵐ Q ∂μ, ∃ j ≤ r, (Q 0 1).2 = (j : ℝ) / r) (j : ℕ) :
    μ.real {Q | (Q 0 1).2 = (j : ℝ) / r} = ∫ Q, lvl r j 0 Q ∂μ := by
  rw [← lvl_int hr hb hL]
  have hm : MeasurableSet {Q : PairedOverlapArray | (Q 0 1).2 = (j : ℝ) / r} :=
    (isClosed_eq (continuous_snd.comp (entry_cont_sy 0 1)) continuous_const).measurableSet
  rw [← integral_indicator_one hm]
  refine integral_congr_ae (Eventually.of_forall fun Q => ?_)
  simp [Set.indicator]

theorem sync_level {r : ℕ} (hr : 1 ≤ r) {δ : ℝ} (hδ : 0 < δ) : ∃ (d : ℕ) (η : ℝ), 0 < η ∧
    ∀ (μ : Measure PairedOverlapArray) [IsProbabilityMeasure μ], PairedSwapInvariant μ →
      ApproxGG id d η μ → Boxed 1 μ →
      (∀ᵐ Q ∂μ, ∀ n, Matrix.PosSemidef (overlapBlock id n (scalarArray Prod.fst Q))) →
      (∀ᵐ Q ∂μ, ∀ n, Matrix.PosSemidef (overlapBlock id n (scalarArray Prod.snd Q))) →
      (∀ᵐ Q ∂μ, ∃ j ≤ r, (Q 0 1).2 = (j : ℝ) / r) →
      (∀ j ≤ r, μ.real {Q | (Q 0 1).2 = (j : ℝ) / r} = 1 / ((r : ℝ) + 1)) →
      ∑ j ∈ Finset.range (r + 1),
        (∫ Q, (if (Q 0 1).2 = (j : ℝ) / r then (Q 0 1).1 ^ 2 else 0) ∂μ -
          (r + 1) * (∫ Q, (if (Q 0 1).2 = (j : ℝ) / r then (Q 0 1).1 else 0) ∂μ) ^ 2) ≤
        4 / ((r : ℝ) + 1) + δ := by
  by_contra hcon
  have hex : ∀ j : ℕ, ∃ μ : ProbabilityMeasure PairedOverlapArray,
      PairedSwapInvariant (μ : Measure PairedOverlapArray) ∧
      ApproxGG id j (1 / ((j : ℝ) + 1)) (μ : Measure PairedOverlapArray) ∧
      Boxed 1 (μ : Measure PairedOverlapArray) ∧
      (∀ᵐ Q ∂(μ : Measure PairedOverlapArray), ∀ n,
        Matrix.PosSemidef (overlapBlock id n (scalarArray Prod.fst Q))) ∧
      (∀ᵐ Q ∂(μ : Measure PairedOverlapArray), ∀ n,
        Matrix.PosSemidef (overlapBlock id n (scalarArray Prod.snd Q))) ∧
      (∀ᵐ Q ∂(μ : Measure PairedOverlapArray), ∃ j ≤ r, (Q 0 1).2 = (j : ℝ) / r) ∧
      (∀ j ≤ r, (μ : Measure PairedOverlapArray).real {Q | (Q 0 1).2 = (j : ℝ) / r} =
        1 / ((r : ℝ) + 1)) ∧
      4 / ((r : ℝ) + 1) + δ < ∑ j ∈ Finset.range (r + 1),
        (∫ Q, (if (Q 0 1).2 = (j : ℝ) / r then (Q 0 1).1 ^ 2 else 0)
            ∂(μ : Measure PairedOverlapArray) -
          (r + 1) * (∫ Q, (if (Q 0 1).2 = (j : ℝ) / r then (Q 0 1).1 else 0)
            ∂(μ : Measure PairedOverlapArray)) ^ 2) := by
    intro j
    by_contra hc
    refine hcon ⟨j, 1 / ((j : ℝ) + 1), by positivity, fun μ hμ h1 h2 h3 h4 h5 h6 h7 => ?_⟩
    by_contra h8
    exact hc ⟨⟨μ, hμ⟩, h1, h2, h3, h4, h5, h6, h7, not_le.mp h8⟩
  choose μ hs hGG hB hX hT hL hM hS using hex
  obtain ⟨φ, hφ, μ', hlim⟩ := array_limit μ hB
  have hGG' : ∀ j : ℕ, ApproxGG id j (1 / ((j : ℝ) + 1)) (μ (φ j) : Measure PairedOverlapArray) :=
    fun j => (hGG (φ j)).weaken (hφ.id_le j) (one_div_le_one_div_of_le (by positivity) (by
      have : (j : ℝ) ≤ φ j := by exact_mod_cast hφ.id_le j
      linarith))
  have hJ : JointGhirlandaGuerra (μ' : Measure PairedOverlapArray) := by
    have := limit_gg hlim (R := 1) (fun j => hB _) (fun j => hs _) continuous_id
      (fun u h1 h2 => ⟨h1, h2⟩) hGG'
    rwa [show (fun (Q : PairedOverlapArray) a b => id (Q a b)) = id from rfl,
      Measure.map_id] at this
  have hs' := swap_limit hlim fun j => hs _
  have hB' : Boxed 1 (μ' : Measure PairedOverlapArray) :=
    closed_limit hlim (box_closed 1) fun j => hB _
  have hX' := closed_limit hlim (gram_closed continuous_fst) fun j => hX _
  have hT' := closed_limit hlim (gram_closed continuous_snd) fun j => hT _
  have hLc : IsClosed {Q : PairedOverlapArray | ∃ j ≤ r, (Q 0 1).2 = (j : ℝ) / r} := by
    have h1 : IsClosed ((fun j : ℕ => (j : ℝ) / r) '' Set.Iic r) :=
      ((Set.finite_Iic r).image _).isClosed
    convert! h1.preimage (continuous_snd.comp (entry_cont_sy 0 1)) using 1
    ext Q
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image, Set.mem_Iic, Function.comp_apply]
    exact ⟨fun ⟨j, h1, h2⟩ => ⟨j, h1, h2.symm⟩, fun ⟨j, h1, h2⟩ => ⟨j, h1, h2.symm⟩⟩
  have hL' : ∀ᵐ Q ∂(μ' : Measure PairedOverlapArray), ∃ j ≤ r, (Q 0 1).2 = (j : ℝ) / r :=
    closed_limit hlim hLc fun j => hL _
  have hconv : ∀ j m, Tendsto (fun i => ∫ Q, lvl r j m Q ∂(μ (φ i) : Measure PairedOverlapArray))
      atTop (𝓝 (∫ Q, lvl r j m Q ∂(μ' : Measure PairedOverlapArray))) := fun j m =>
    int_tendsto hlim (lvl_cont r j m) (lvl_le r j m)
  have hM' : ∀ j ≤ r, (μ' : Measure PairedOverlapArray).real {Q | (Q 0 1).2 = (j : ℝ) / r} =
      1 / ((r : ℝ) + 1) := by
    intro j hj
    rw [lvl_mass hr hB' hL' j]
    refine tendsto_nhds_unique (hconv j 0) ?_
    refine tendsto_const_nhds.congr fun i => ?_
    rw [← lvl_mass hr (hB _) (hL _) j, hM _ j hj]
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hθ : StrictMono fun j : ℕ => (j : ℝ) / r := fun a b hab =>
    div_lt_div_of_pos_right (by exact_mod_cast hab) hr0
  obtain ⟨t, ht1, ht2, ht3, ht4⟩ := level_order (r := r) hs' hJ hX' hT'
    (by filter_upwards [hB'] with Q hQ i
        exact ⟨(abs_le.mp (hQ i i).1).2, (abs_le.mp (hQ i i).2).2⟩) hθ
    (by filter_upwards [hB'] with Q hQ
        exact (hQ 0 1).1)
  have hfin := level_variance ht1 ht2 ht3 hM' ht4
  have key : ∀ ν : ProbabilityMeasure PairedOverlapArray, Boxed 1 (ν : Measure PairedOverlapArray) →
      (∀ᵐ Q ∂(ν : Measure PairedOverlapArray), ∃ j ≤ r, (Q 0 1).2 = (j : ℝ) / r) →
      ∑ j ∈ Finset.range (r + 1),
        (∫ Q, (if (Q 0 1).2 = (j : ℝ) / r then (Q 0 1).1 ^ 2 else 0)
            ∂(ν : Measure PairedOverlapArray) -
          (r + 1) * (∫ Q, (if (Q 0 1).2 = (j : ℝ) / r then (Q 0 1).1 else 0)
            ∂(ν : Measure PairedOverlapArray)) ^ 2) =
      ∑ j ∈ Finset.range (r + 1), (∫ Q, lvl r j 2 Q ∂(ν : Measure PairedOverlapArray) -
        (r + 1) * (∫ Q, lvl r j 1 Q ∂(ν : Measure PairedOverlapArray)) ^ 2) := by
    intro ν h1 h2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← lvl_int hr h1 h2 j 2, ← lvl_int hr h1 h2 j 1]
    simp only [pow_one]
  rw [key μ' hB' hL'] at hfin
  have hsum : Tendsto (fun i => ∑ j ∈ Finset.range (r + 1),
      (∫ Q, lvl r j 2 Q ∂(μ (φ i) : Measure PairedOverlapArray) -
        (r + 1) * (∫ Q, lvl r j 1 Q ∂(μ (φ i) : Measure PairedOverlapArray)) ^ 2)) atTop
      (𝓝 (∑ j ∈ Finset.range (r + 1), (∫ Q, lvl r j 2 Q ∂(μ' : Measure PairedOverlapArray) -
        (r + 1) * (∫ Q, lvl r j 1 Q ∂(μ' : Measure PairedOverlapArray)) ^ 2))) :=
    tendsto_finsetSum _ fun j _ => (hconv j 2).sub (((hconv j 1).pow 2).const_mul _)
  have hge := ge_of_tendsto' hsum (b := 4 / ((r : ℝ) + 1) + δ) fun i => by
    have := (hS (φ i)).le
    rwa [key _ (hB _) (hL _)] at this
  linarith

private lemma approx_congr {ϕ ϕ' : ℝ × ℝ → ℝ × ℝ} {d : ℕ} {η : ℝ} {μ : Measure PairedOverlapArray}
    (h : ApproxGG ϕ d η μ) (he : ∀ᵐ Q ∂μ, ∀ a b, ϕ' (Q a b) = ϕ (Q a b)) : ApproxGG ϕ' d η μ := by
  intro n h2 hn p q hp hq hpq f hf hb
  have h1 := h n h2 hn p q hp hq hpq f hf hb
  have e1 : ∫ Q, f (pairedBlock n Q) * (n * mono p q (ϕ' (Q 0 n)) -
      ∑ b ∈ Finset.Ico 1 n, mono p q (ϕ' (Q 0 b))) ∂μ =
      ∫ Q, f (pairedBlock n Q) * (n * mono p q (ϕ (Q 0 n)) -
      ∑ b ∈ Finset.Ico 1 n, mono p q (ϕ (Q 0 b))) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [he] with Q hQ
    simp only [hQ]
  have e2 : ∫ Q, mono p q (ϕ' (Q 0 1)) ∂μ = ∫ Q, mono p q (ϕ (Q 0 1)) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [he] with Q hQ
    simp only [hQ]
  rw [e1, e2]
  exact h1

/-- The bound from the Hermitian `2 × 2` block. -/
private lemma herm_bound {Q : PairedOverlapArray}
    (hb : ∀ a b, |(Q a b).1| ≤ 2 ∧ |(Q a b).2| ≤ 2)
    (hsym : ∀ a b, (Q b a).1 = (Q a b).1 ∧ (Q b a).2 = -(Q a b).2)
    (hpos : ∀ (n : ℕ) (x y : Fin n → ℝ), 0 ≤ ∑ a : Fin n, ∑ b : Fin n,
        ((Q a b).1 * (x a * x b + y a * y b) + (Q a b).2 * (x a * y b - y a * x b))) (a b : ℕ) :
    (Q a b).1 ^ 2 + (Q a b).2 ^ 2 ≤ 4 := by
  by_cases hab : a = b
  · subst hab
    have h1 : (Q a a).2 = 0 := by linarith [(hsym a a).2]
    rw [h1]
    nlinarith [abs_le.mp (hb a a).1]
  · set c := (Q a b).1 with hc
    set w := (Q a b).2 with hw
    set S := c ^ 2 + w ^ 2 with hS
    let n := max a b + 1
    let A : Fin n := ⟨a, by simp only [n]; omega⟩
    let B : Fin n := ⟨b, by simp only [n]; omega⟩
    have hAB : A ≠ B := fun h => hab (congrArg Fin.val h)
    let x : Fin n → ℝ := fun i => if i = A then S / 2 else if i = B then -c else 0
    let y : Fin n → ℝ := fun i => if i = B then -w else 0
    have hxA : x A = S / 2 := by simp [x]
    have hxB : x B = -c := by simp [x, hAB.symm]
    have hyA : y A = 0 := by simp [y, hAB]
    have hyB : y B = -w := by simp [y]
    have hx0 : ∀ i, i ∉ ({A, B} : Finset (Fin n)) → x i = 0 ∧ y i = 0 := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [x, y, hi.1, hi.2]
    have h1 := hpos n x y
    have h2 : ∀ i : Fin n, ∑ j : Fin n, ((Q i j).1 * (x i * x j + y i * y j) +
        (Q i j).2 * (x i * y j - y i * x j)) =
        ∑ j ∈ ({A, B} : Finset (Fin n)), ((Q i j).1 * (x i * x j + y i * y j) +
        (Q i j).2 * (x i * y j - y i * x j)) := fun i =>
      (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by
        rw [(hx0 j hj).1, (hx0 j hj).2]; ring).symm
    simp only [h2] at h1
    rw [← Finset.sum_subset (Finset.subset_univ ({A, B} : Finset (Fin n))) fun i _ hi =>
      Finset.sum_eq_zero fun j _ => by rw [(hx0 i hi).1, (hx0 i hi).2]; ring] at h1
    simp only [Finset.sum_pair hAB, hxA, hxB, hyA, hyB] at h1
    have e1 : (Q (A : ℕ) (B : ℕ)) = Q a b := rfl
    have e2 : (Q (B : ℕ) (A : ℕ)) = Q b a := rfl
    have e3 : (Q (A : ℕ) (A : ℕ)) = Q a a := rfl
    have e4 : (Q (B : ℕ) (B : ℕ)) = Q b b := rfl
    rw [e1, e2, e3, e4, (hsym a b).1, (hsym a b).2, ← hc, ← hw] at h1
    have h3 : (Q a a).1 ≤ 2 := (abs_le.mp (hb a a).1).2
    have h4 : (Q b b).1 ≤ 2 := (abs_le.mp (hb b b).1).2
    have hS0 : 0 ≤ S := by positivity
    have h5 : 0 ≤ (Q a a).1 * (S / 2 * (S / 2)) - S * S + (Q b b).1 * S := by
      have e5 : (Q b b).1 * S = (Q b b).1 * (c ^ 2 + w ^ 2) := by rw [hS]
      have e6 : S * S = S * (c ^ 2 + w ^ 2) := by rw [hS]
      rw [e5, e6]
      linarith [h1]
    have h6 : (Q a a).1 * (S / 2 * (S / 2)) ≤ 2 * (S / 2 * (S / 2)) :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    have h7 : (Q b b).1 * S ≤ 2 * S := mul_le_mul_of_nonneg_right h4 hS0
    by_contra h8
    nlinarith [not_le.mp h8]

theorem sync_skew {δ : ℝ} (hδ : 0 < δ) : ∃ (d : ℕ) (η : ℝ), 0 < η ∧
    ∀ (μ : Measure PairedOverlapArray) [IsProbabilityMeasure μ], PairedSwapInvariant μ →
      ApproxGG skewPair d η μ → Boxed 2 μ →
      (∀ᵐ Q ∂μ, ∀ a b, (Q b a).1 = (Q a b).1 ∧ (Q b a).2 = -(Q a b).2) →
      (∀ᵐ Q ∂μ, ∀ (n : ℕ) (x y : Fin n → ℝ), 0 ≤ ∑ a : Fin n, ∑ b : Fin n,
        ((Q a b).1 * (x a * x b + y a * y b) + (Q a b).2 * (x a * y b - y a * x b))) →
      ∫ Q, (Q 0 1).2 ^ 2 ∂μ ≤ δ := by
  by_contra hcon
  have hex : ∀ j : ℕ, ∃ μ : ProbabilityMeasure PairedOverlapArray,
      PairedSwapInvariant (μ : Measure PairedOverlapArray) ∧
      ApproxGG skewPair j (1 / ((j : ℝ) + 1)) (μ : Measure PairedOverlapArray) ∧
      Boxed 2 (μ : Measure PairedOverlapArray) ∧
      (∀ᵐ Q ∂(μ : Measure PairedOverlapArray),
        ∀ a b, (Q b a).1 = (Q a b).1 ∧ (Q b a).2 = -(Q a b).2) ∧
      (∀ᵐ Q ∂(μ : Measure PairedOverlapArray), ∀ (n : ℕ) (x y : Fin n → ℝ),
        0 ≤ ∑ a : Fin n, ∑ b : Fin n,
        ((Q a b).1 * (x a * x b + y a * y b) + (Q a b).2 * (x a * y b - y a * x b))) ∧
      δ < ∫ Q, (Q 0 1).2 ^ 2 ∂(μ : Measure PairedOverlapArray) := by
    intro j
    by_contra hc
    refine hcon ⟨j, 1 / ((j : ℝ) + 1), by positivity, fun μ hμ h1 h2 h3 h4 h5 => ?_⟩
    by_contra h8
    exact hc ⟨⟨μ, hμ⟩, h1, h2, h3, h4, h5, not_le.mp h8⟩
  choose μ hs hGG hB hA hH hS using hex
  obtain ⟨φ, hφ, μ', hlim⟩ := array_limit μ hB
  let ϕ : ℝ × ℝ → ℝ × ℝ := fun z => (z.1 / 2, min 1 ((z.1 ^ 2 + z.2 ^ 2) / 4))
  have hϕ : Continuous ϕ := by
    simp only [ϕ]
    fun_prop
  have hϕe : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 ≤ 4 → ϕ z = skewPair z := by
    intro z hz
    simp only [ϕ, skewPair]
    rw [min_eq_right (by linarith)]
  have hB' : Boxed 2 (μ' : Measure PairedOverlapArray) :=
    closed_limit hlim (box_closed 2) fun j => hB _
  have hAc : IsClosed {Q : PairedOverlapArray |
      ∀ a b, (Q b a).1 = (Q a b).1 ∧ (Q b a).2 = -(Q a b).2} := by
    simp only [Set.setOf_forall]
    refine isClosed_iInter fun a => isClosed_iInter fun b => ?_
    exact (isClosed_eq (continuous_fst.comp (entry_cont_sy b a))
      (continuous_fst.comp (entry_cont_sy a b))).inter
      (isClosed_eq (continuous_snd.comp (entry_cont_sy b a))
        (continuous_snd.comp (entry_cont_sy a b)).neg)
  have hHc : IsClosed {Q : PairedOverlapArray | ∀ (n : ℕ) (x y : Fin n → ℝ),
        0 ≤ ∑ a : Fin n, ∑ b : Fin n,
        ((Q a b).1 * (x a * x b + y a * y b) + (Q a b).2 * (x a * y b - y a * x b))} := by
    simp only [Set.setOf_forall]
    refine isClosed_iInter fun n => isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le continuous_const ?_
    refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
    exact ((continuous_fst.comp (entry_cont_sy a b)).mul continuous_const).add
      ((continuous_snd.comp (entry_cont_sy a b)).mul continuous_const)
  have hA' : ∀ᵐ Q ∂(μ' : Measure PairedOverlapArray),
      ∀ a b, (Q b a).1 = (Q a b).1 ∧ (Q b a).2 = -(Q a b).2 :=
    closed_limit hlim hAc fun j => hA _
  have hH' : ∀ᵐ Q ∂(μ' : Measure PairedOverlapArray), ∀ (n : ℕ) (x y : Fin n → ℝ),
        0 ≤ ∑ a : Fin n, ∑ b : Fin n,
        ((Q a b).1 * (x a * x b + y a * y b) + (Q a b).2 * (x a * y b - y a * x b)) :=
    closed_limit hlim hHc fun j => hH _
  have hGG' : ∀ j : ℕ, ApproxGG ϕ j (1 / ((j : ℝ) + 1)) (μ (φ j) : Measure PairedOverlapArray) := by
    intro j
    have h1 := (hGG (φ j)).weaken (hφ.id_le j) (one_div_le_one_div_of_le (by positivity) (by
      have : (j : ℝ) ≤ φ j := by exact_mod_cast hφ.id_le j
      linarith : (j : ℝ) + 1 ≤ (φ j : ℝ) + 1))
    refine approx_congr h1 ?_
    filter_upwards [hB (φ j), hA (φ j), hH (φ j)] with Q h2 h3 h4 a b
    exact hϕe _ (herm_bound h2 h3 h4 a b)
  have hJ0 := limit_gg hlim (R := 2) (fun j => hB _) (fun j => hs _) hϕ
    (fun u h1 h2 => by
      simp only [ϕ]
      refine ⟨?_, ?_⟩
      · rw [abs_div, abs_two]
        linarith
      · rw [abs_of_nonneg (le_min zero_le_one (by positivity))]
        exact min_le_left _ _) hGG'
  have hJ : JointGhirlandaGuerra
      ((μ' : Measure PairedOverlapArray).map fun Q a b => skewPair (Q a b)) := by
    rwa [Measure.map_congr (g := fun Q a b => skewPair (Q a b)) (by
      filter_upwards [hB', hA', hH'] with Q h2 h3 h4
      funext a b
      exact hϕe _ (herm_bound h2 h3 h4 a b))] at hJ0
  have hs' := swap_limit hlim fun j => hs _
  have hzero := skew_zero hJ hA' hB' hH'
  have hcut : ∀ ν : ProbabilityMeasure PairedOverlapArray, Boxed 2 (ν : Measure PairedOverlapArray) →
      ∫ Q, (Q 0 1).2 ^ 2 ∂(ν : Measure PairedOverlapArray) =
        ∫ Q, cut 2 (Q 0 1).2 ^ 2 ∂(ν : Measure PairedOverlapArray) := by
    intro ν hν
    refine integral_congr_ae ?_
    filter_upwards [hν] with Q hQ
    rw [cut_eq (hQ 0 1).2]
  have hconv := int_tendsto hlim (G := fun Q => cut 2 (Q 0 1).2 ^ 2)
    (((cut_cont 2).comp (continuous_snd.comp (entry_cont_sy 0 1))).pow 2) (C := 2 ^ 2) (fun Q => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (cut_le zero_le_two _) 2)
  have hge := ge_of_tendsto' hconv (b := δ) fun i => by
    have := (hS (φ i)).le
    rwa [hcut _ (hB _)] at this
  rw [← hcut μ' hB'] at hge
  have h0 : ∫ Q, (Q 0 1).2 ^ 2 ∂(μ' : Measure PairedOverlapArray) = 0 := by
    rw [← integral_zero PairedOverlapArray ℝ (μ := (μ' : Measure PairedOverlapArray))]
    refine integral_congr_ae ?_
    filter_upwards [hzero] with Q hQ
    simp [hQ]
  linarith

end SpinGlass.Aff
