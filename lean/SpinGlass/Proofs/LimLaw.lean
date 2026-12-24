-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimSquare
public import SpinGlass.Proofs.LimSigns
public import SpinGlass.Proofs.LimWeak
public import SpinGlass.Proofs.LimRead
public import SpinGlass.Proofs.SphereLaw

/-! The law of the array on the sphere is that of the signed cascade. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Cav

/-! ### Squares of a Gram matrix -/

private theorem square_form {n : ℕ} (v : Fin n → Hil) (c : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * (inner ℝ (v i) (v j)) ^ 2 := by
  have h1 : (Matrix.of fun i j => inner ℝ (v i) (v j) : Matrix (Fin n) (Fin n) ℝ).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
      exact real_inner_comm _ _
    · have h : star x ⬝ᵥ (Matrix.of fun i j => inner ℝ (v i) (v j) :
          Matrix (Fin n) (Fin n) ℝ).mulVec x = ‖∑ i, x i • v i‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Matrix.of_apply,
          inner_sum, real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [h]; exact sq_nonneg _
  have h2 := (h1.hadamard h1).dotProduct_mulVec_nonneg c
  refine h2.trans (le_of_eq ?_)
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Matrix.hadamard_apply,
    Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The matrix of the squared scalar products. -/
private def sqGram (v : ℕ → Hil) : Matrices := fun i j => gram v i j ^ 2

private theorem measurable_sqGram : Measurable sqGram :=
  Measurable.of_eval fun i => Measurable.of_eval fun j =>
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp Sph.measurable_gram)).pow_const 2

private theorem measurableSet_gram : MeasurableSet {R : Matrices | (∀ i j, R i j = R j i) ∧
    ∀ (n : ℕ) (c : Fin n → ℝ), 0 ≤ ∑ i, ∑ j, c i * c j * R i j} := by
  refine IsClosed.measurableSet ?_
  have hc : ∀ i j : ℕ, Continuous fun R : Matrices => R i j := fun i j =>
    (continuous_apply j).comp (continuous_apply i)
  have h2 : {R : Matrices | (∀ i j, R i j = R j i) ∧
      ∀ (n : ℕ) (c : Fin n → ℝ), 0 ≤ ∑ i, ∑ j, c i * c j * R i j} =
      (⋂ i : ℕ, ⋂ j : ℕ, {R : Matrices | R i j = R j i}) ∩
      ⋂ n : ℕ, ⋂ c : Fin n → ℝ, {R : Matrices | 0 ≤ ∑ i, ∑ j, c i * c j * R i j} := by
    ext R; simp
  rw [h2]
  refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_eq (hc i j) (hc j i)) (isClosed_iInter fun n => isClosed_iInter fun c =>
      isClosed_le continuous_const ?_)
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_const.mul (hc i j)

section law
variable {β : ℝ} {μ : ProbabilityMeasure Level} {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁]
  [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁]
  [IsProbabilityMeasure P₂] {G : Ω₁ → ProbabilityMeasure Hil} {Y : Ω₂ → Hil → ℝ}
  {G' : Ω₁ × Ω₂ → ProbabilityMeasure Hil}

private theorem square_deFinetti (hG : Measurable G') : GramDeFinetti
    ((sampled (P₁.prod P₂) G').map fun z => sqGram z.2) := by
  have hm : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => sqGram z.2 :=
    measurable_sqGram.comp measurable_snd
  constructor
  · refine (ae_map_iff hm.aemeasurable measurableSet_gram).mpr (Eventually.of_forall fun z => ?_)
    refine ⟨fun i j => ?_, fun n c => square_form (fun i : Fin n => z.2 i) c⟩
    simp only [sqGram, gram]
    rw [real_inner_comm]
  · intro n ρ
    obtain ⟨π, hπ⟩ := exists_extend ρ
    have hr : ∀ τ : Fin n → Fin n, Measurable fun (R : Matrices) (i j : Fin n) => R (τ i) (τ j) :=
      fun τ => Measurable.of_eval fun i => Measurable.of_eval fun j =>
        (measurable_pi_apply _).comp (measurable_pi_apply _)
    have hid : Measurable fun (R : Matrices) (i j : Fin n) => R i j := hr id
    have hφ : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => (z.1, fun k => z.2 (π k)) :=
      measurable_fst.prodMk (Measurable.of_eval fun k => (measurable_pi_apply _).comp measurable_snd)
    rw [Measure.map_map (hr ρ) hm, Measure.map_map hid hm]
    conv_rhs => rw [← Sph.sampled_perm (P := P₁.prod P₂) hG π]
    rw [Measure.map_map (hid.comp hm) hφ]
    refine congrArg (fun φ => (sampled (P₁.prod P₂) G').map φ) (funext fun z => ?_)
    funext i j
    change gram z.2 (ρ i) (ρ j) ^ 2 = gram z.2 (π i) (π j) ^ 2
    rw [hπ, hπ]

/-- The matrix of the squares as a function of the entries above the diagonal. -/
private def rebuild (Q : ℝ) (n : ℕ) (x : {a : Pair // a.1.2 < n} → ℝ) (i j : Fin n) : ℝ :=
  if h : (i : ℕ) < j then x ⟨⟨(i, j), h⟩, j.2⟩ ^ 2 else
    if h : (j : ℕ) < i then x ⟨⟨(j, i), h⟩, i.2⟩ ^ 2 else Q ^ 2

private theorem measurable_rebuild (Q : ℝ) (n : ℕ) : Measurable (rebuild Q n) := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  unfold rebuild
  split_ifs
  · exact (measurable_pi_apply _).pow_const 2
  · exact (measurable_pi_apply _).pow_const 2
  · exact measurable_const

private theorem rebuild_eq {Q : ℝ} {v : ℕ → Hil} (hv : ∀ i, ‖v i‖ ^ 2 = Q) (n : ℕ) :
    rebuild Q n (fun a => gram v a.1.1.1 a.1.1.2) = fun i j : Fin n => sqGram v i j := by
  funext i j
  unfold rebuild
  rcases lt_trichotomy (i : ℕ) j with h | h | h
  · rw [dite_eq_left h]; rfl
  · have : i = j := Fin.ext h
    subst this
    rw [dite_eq_right (lt_irrefl _), dite_eq_right (lt_irrefl _), sqGram, gram,
      real_inner_self_eq_norm_sq, hv]
  · rw [dite_eq_right h.not_gt, dite_eq_left h]
    simp only [sqGram, gram]
    rw [real_inner_comm]

/-- Roots of the entries, as an array. -/
private def rootArr (x : Pair → ℝ) : Arr :=
  fun p => Set.projIcc (-1 : ℝ) 1 (by norm_num) (Real.sqrt (x p))

private theorem measurable_rootArr : Measurable rootArr :=
  Measurable.of_eval fun p => continuous_projIcc.measurable.comp
    (Real.continuous_sqrt.measurable.comp (measurable_pi_apply p))

private theorem root_abs (u : Set.Icc (-1 : ℝ) 1) :
    Set.projIcc (-1 : ℝ) 1 (by norm_num) (Real.sqrt ((u : ℝ) ^ 2)) =
      FiniteLevels.embed (magnitude u) := by
  rw [Real.sqrt_sq_eq_abs]
  have h : |(u : ℝ)| ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [abs_nonneg (u : ℝ)], abs_le.mpr u.2⟩
  rw [Set.projIcc_of_mem _ h]
  rfl

/-- The law of the absolute values. -/
theorem abs_law (C : Cited) (hβ : 0 < β) (hμ : IsParisiMeasure β μ) {Q : Level}
    (hQ : IsGreatest (μ : Measure Level).support Q) (hQ0 : 0 < (Q : ℝ)) {p : ℝ → Measure (ℝ × ℝ)}
    (hp : IsFieldLaw β μ Q p) (M : SphereModel β Q p P₁ P₂ G Y G') :
    (sampled (P₁.prod P₂) G').map (fun z => absArr (arrOf z.2)) = cascadeLaw μ := by
  have hprob := Sph.sampled_prob (P := P₁.prod P₂) M.measG'
  have hball := model_ball M
  obtain ⟨hid, -⟩ := sphere_law C hβ hμ hQ hQ0 hp M
  set S := sampled (P₁.prod P₂) G' with hS
  have hm : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => sqGram z.2 :=
    measurable_sqGram.comp measurable_snd
  have hsq : Continuous sqLevel := Continuous.subtype_mk (continuous_subtype_val.pow 2) _
  let ν : ProbabilityMeasure Level := μ.map sqLevel
  let L : Measure Matrices := S.map fun z => sqGram z.2
  have hL : IsProbabilityMeasure L :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hent : ∀ i j : ℕ, Measurable fun R : Matrices => R i j := fun i j =>
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  have hintL : ∀ φ : Matrices → ℝ, Measurable φ → ∫ R, φ R ∂L = ∫ z, φ (sqGram z.2) ∂S :=
    fun φ hφ => integral_map hm.aemeasurable hφ.aestronglyMeasurable
  -- the marginal law
  have hone : ∀ ψ : ℝ → ℝ, boundedBorel ψ →
      ∫ z, ψ |gram z.2 0 1| ∂S = ∫ q, ψ q ∂(μ : Measure Level) := fun ψ hψ => by
    have h := hid 1 le_rfl (fun _ => 1) ψ ⟨measurable_const, 1, fun _ => by simp⟩ hψ
    simpa using h
  have hsqψ : ∀ {ψ : ℝ → ℝ}, boundedBorel ψ → boundedBorel fun x => ψ (x ^ 2) := fun hψ =>
    ⟨hψ.1.comp (measurable_id.pow_const 2), hψ.2.choose, fun x => hψ.2.choose_spec _⟩
  have hmarg : ∀ ψ : ℝ → ℝ, boundedBorel ψ →
      ∫ R, ψ (R 0 1) ∂L = ∫ q, ψ ((q : ℝ) ^ 2) ∂(μ : Measure Level) := fun ψ hψ => by
    rw [hintL (fun R => ψ (R 0 1)) (hψ.1.comp (hent 0 1)), ← hone _ (hsqψ hψ)]
    exact integral_congr_ae (Eventually.of_forall fun z => by simp only [sqGram, sq_abs])
  have hmarg' : L.map (fun R => R 0 1) = (ν : Measure Level).map (Subtype.val : Level → ℝ) := by
    have h1 : IsProbabilityMeasure (L.map fun R => R 0 1) :=
      (Measure.isProbabilityMeasure_map_iff (hent 0 1).aemeasurable).mpr inferInstance
    have h2 : IsProbabilityMeasure ((ν : Measure Level).map (Subtype.val : Level → ℝ)) :=
      (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr inferInstance
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ => ?_
    have hφ := φ.continuous.measurable
    rw [integral_map (hent 0 1).aemeasurable hφ.aestronglyMeasurable,
      integral_map measurable_subtype_coe.aemeasurable hφ.aestronglyMeasurable,
      hmarg φ ⟨hφ, ‖φ‖, fun x => φ.norm_coe_le_norm x⟩]
    have h3 : Measurable fun q : Level => φ (q : ℝ) := hφ.comp measurable_subtype_coe
    change _ = ∫ q : Level, φ q ∂((μ : Measure Level).map sqLevel)
    rw [integral_map hsq.measurable.aemeasurable h3.aestronglyMeasurable]
    rfl
  -- the identities
  have hGG : GhirlandaGuerra L := fun n hn f ψ hf hψ => by
    let F : ({a : Pair // a.1.2 < n} → ℝ) → ℝ := fun x => f (rebuild Q n x)
    have hF : boundedBorel F := ⟨hf.1.comp (measurable_rebuild Q n), hf.2.choose,
      fun x => hf.2.choose_spec _⟩
    have hold : Measurable fun R : Matrices => f fun i j : Fin n => R i j :=
      hf.1.comp (Measurable.of_eval fun i => Measurable.of_eval fun j => hent i j)
    have hF' : ∀ᵐ z ∂S, F (fun a => gram z.2 a.1.1.1 a.1.1.2) =
        f fun i j : Fin n => sqGram z.2 i j := by
      filter_upwards [hball] with z hz
      simp only [F]
      rw [rebuild_eq fun i => (hz i).1]
    have hrow : ∀ l : ℕ, ∫ R, f (fun i j : Fin n => R i j) * ψ (R 0 l) ∂L =
        ∫ z, F (fun a => gram z.2 a.1.1.1 a.1.1.2) * ψ (|gram z.2 0 l| ^ 2) ∂S := fun l => by
      rw [hintL (fun R => f (fun i j : Fin n => R i j) * ψ (R 0 l)) (hold.mul (hψ.1.comp (hent 0 l)))]
      refine integral_congr_ae (hF'.mono fun z h => ?_)
      simp only [h, sq_abs]
      rfl
    have hf1 : ∫ R, f (fun i j : Fin n => R i j) ∂L =
        ∫ z, F (fun a => gram z.2 a.1.1.1 a.1.1.2) ∂S := by
      rw [hintL (fun R => f fun i j : Fin n => R i j) hold]
      exact integral_congr_ae (hF'.mono fun z h => h.symm)
    have h := hid n (by omega) F (fun x => ψ (x ^ 2)) hF (hsqψ hψ)
    rw [hrow, hf1, hmarg ψ hψ, Finset.sum_congr rfl fun l _ => hrow l]
    exact h
  have hdiag : ∃ a : ℝ, ∀ᵐ R ∂L, ∀ i, R i i = a := by
    refine ⟨(Q : ℝ) ^ 2, (ae_map_iff hm.aemeasurable ?_).mpr ?_⟩
    · rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => measurableSet_eq_fun (hent i i) measurable_const
    · filter_upwards [hball] with z hz i
      rw [sqGram, gram, real_inner_self_eq_norm_sq, (hz i).1]
  have key := (C.cascadeReconstruction ν).2 L (square_deFinetti M.measG') hdiag hmarg' hGG
  -- take roots
  have hpairs : Measurable fun (R : Matrices) (a : Pair) => R a.1.1 a.1.2 :=
    Measurable.of_eval fun a => hent _ _
  have hcoe : Measurable fun (r : Arr) (a : Pair) => (r a : ℝ) :=
    Measurable.of_eval fun a => measurable_subtype_coe.comp (measurable_pi_apply a)
  have key' := congrArg (Measure.map rootArr) key
  have hsqm := continuous_sqArr.measurable
  rw [show cascadeLaw ν = (cascadeLaw μ).map sqArr from cascade_square C μ,
    ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_rootArr hpairs,
    Measure.map_map measurable_rootArr hcoe, Measure.map_map (measurable_rootArr.comp hcoe) hsqm,
    Measure.map_map (measurable_rootArr.comp hpairs) hm] at key'
  have e1 : S.map (fun z => absArr (arrOf z.2)) =
      S.map ((rootArr ∘ fun (R : Matrices) (a : Pair) => R a.1.1 a.1.2) ∘ fun z => sqGram z.2) := by
    refine Measure.map_congr ?_
    filter_upwards [hball] with z hz
    funext a
    change FiniteLevels.embed (magnitude (arrOf z.2 a)) =
      Set.projIcc (-1 : ℝ) 1 (by norm_num) (Real.sqrt (gram z.2 a.1.1 a.1.2 ^ 2))
    rw [← root_abs, arrOf_apply fun i => (hz i).2]
    rfl
  have e2 : (cascadeLaw μ : Measure Arr).map
      ((rootArr ∘ fun (r : Arr) (a : Pair) => (r a : ℝ)) ∘ sqArr) = cascadeLaw μ := by
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [cascade_nonneg C μ] with r hr
    funext a
    change Set.projIcc (-1 : ℝ) 1 (by norm_num) (Real.sqrt ((r a : ℝ) ^ 2)) = r a
    rw [Real.sqrt_sq (hr a)]
    exact Set.projIcc_val _ _
  rw [e1, key', e2]

theorem model_law (C : Cited) (hβ : 0 < β) (hμ : IsParisiMeasure β μ) {Q : Level}
    (hQ : IsGreatest (μ : Measure Level).support Q) (hQ0 : 0 < (Q : ℝ)) {p : ℝ → Measure (ℝ × ℝ)}
    (hp : IsFieldLaw β μ Q p) (M : SphereModel β Q p P₁ P₂ G Y G') :
    (sampled (P₁.prod P₂) G').map (fun z => arrOf z.2) = signedLaw μ := by
  have hprob := Sph.sampled_prob (P := P₁.prod P₂) M.measG'
  have hball := model_ball M
  obtain ⟨-, hsign⟩ := sphere_law C hβ hμ hQ hQ0 hp M
  set S := sampled (P₁.prod P₂) G' with hS
  have harr : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => arrOf z.2 :=
    measurable_arrOf.comp measurable_snd
  let L : ProbabilityMeasure Arr :=
    ⟨S.map fun z => arrOf z.2,
      (Measure.isProbabilityMeasure_map_iff harr.aemeasurable).mpr inferInstance⟩
  have hLe : (L : Measure Arr) = S.map fun z => arrOf z.2 := rfl
  have habs : Measurable absArr := by
    refine Measurable.of_eval fun a => ?_
    exact ((measurable_abs.comp (measurable_subtype_coe.comp (measurable_pi_apply a))).subtype_mk :
      Measurable fun r : Arr => (⟨|(r a : ℝ)|, _⟩ : Set.Icc (-1 : ℝ) 1))
  -- the flip invariance on the space of arrays
  have hflip : ∀ ε : ℕ → Bool, (L : Measure Arr).map (signFlip ε) = L := fun ε => by
    have hs : Measurable (signFlip ε) :=
      measurable_signFlip.comp (measurable_id.prodMk measurable_const)
    let cl : (Pair → ℝ) → Arr := fun x a => Set.projIcc (-1 : ℝ) 1 (by norm_num) (x a)
    have hcl : Measurable cl := Measurable.of_eval fun a =>
      continuous_projIcc.measurable.comp (measurable_pi_apply a)
    have hgr : ∀ a : Pair, Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => gram z.2 a.1.1 a.1.2 :=
      fun a => by
        have h : Measurable fun R : Matrices => R a.1.1 a.1.2 :=
          (measurable_pi_apply _).comp (measurable_pi_apply _)
        exact h.comp (Sph.measurable_gram.comp measurable_snd)
    have h1 := congrArg (Measure.map cl) (M.flip ε)
    rw [Measure.map_map hcl (Measurable.of_eval fun a => (hgr a).const_mul _),
      Measure.map_map hcl (Measurable.of_eval hgr)] at h1
    rw [hLe, Measure.map_map hs harr]
    refine Eq.trans (Measure.map_congr ?_) (h1.trans (Measure.map_congr ?_))
    · filter_upwards [hball] with z hz
      funext a
      refine Subtype.ext ?_
      have h2 := (signFlip ε (arrOf z.2) a).2
      have h3 : (signFlip ε (arrOf z.2) a : ℝ) =
          signVal (ε a.1.1) * signVal (ε a.1.2) * gram z.2 a.1.1 a.1.2 := by
        change signVal (ε a.1.1) * signVal (ε a.1.2) * (arrOf z.2 a : ℝ) = _
        rw [arrOf_apply fun i => (hz i).2]; rfl
      rw [h3] at h2
      change (signFlip ε (arrOf z.2) a : ℝ) = (Set.projIcc (-1 : ℝ) 1 (by norm_num)
        (signVal (ε a.1.1) * signVal (ε a.1.2) * gram z.2 a.1.1 a.1.2) : ℝ)
      rw [Set.projIcc_of_mem _ h2, h3]
    · exact Eventually.of_forall fun z => rfl
  -- the sign rule
  have hrule : ∀ᵐ r ∂(L : Measure Arr), ∀ i j k : ℕ, i ≠ j → i ≠ k → j ≠ k →
      entry r i j ≠ 0 → entry r i k ≠ 0 → entry r j k ≠ 0 ∧ SignType.sign (entry r j k) =
        SignType.sign (entry r i j) * SignType.sign (entry r i k) := by
    have hen : ∀ i j : ℕ, Measurable fun r : Arr => entry r i j := fun i j => by
      unfold entry
      split_ifs
      · exact measurable_subtype_coe.comp (measurable_pi_apply _)
      · exact measurable_subtype_coe.comp (measurable_pi_apply _)
      · exact measurable_const
    let U : Set (ℝ × ℝ × ℝ) := {x | x.1 ≠ 0 → x.2.1 ≠ 0 →
      x.2.2 ≠ 0 ∧ SignType.sign x.2.2 = SignType.sign x.1 * SignType.sign x.2.1}
    have hU : MeasurableSet U := by
      let _ : MeasurableSpace SignType := ⊤
      have hdisc : DiscreteMeasurableSpace SignType := ⟨fun _ => trivial⟩
      have hs : Measurable (SignType.sign : ℝ → SignType) := by
        have h0 : (SignType.sign : ℝ → SignType) =
            fun x => if 0 < x then 1 else if x < 0 then -1 else 0 := by funext x; rfl
        rw [h0]
        exact Measurable.ite measurableSet_Ioi measurable_const
          (Measurable.ite measurableSet_Iio measurable_const measurable_const)
      let g : ℝ × ℝ × ℝ → SignType × SignType × SignType := fun x =>
        (SignType.sign x.1, SignType.sign x.2.1, SignType.sign x.2.2)
      have hg : Measurable g := (hs.comp measurable_fst).prodMk
        ((hs.comp (measurable_fst.comp measurable_snd)).prodMk
          (hs.comp (measurable_snd.comp measurable_snd)))
      let V : Set (SignType × SignType × SignType) :=
        {y | y.1 ≠ 0 → y.2.1 ≠ 0 → y.2.2 ≠ 0 ∧ y.2.2 = y.1 * y.2.1}
      have h1 : U = g ⁻¹' V := by
        ext x
        simp only [U, V, g, Set.mem_preimage, Set.mem_ofPred_eq, sign_ne_zero]
      rw [h1]
      exact hg (Set.toFinite V).measurableSet
    have hset : ∀ᵐ r ∂(L : Measure Arr), ∀ x : ℕ × ℕ × ℕ, x.1 ≠ x.2.1 → x.1 ≠ x.2.2 →
        x.2.1 ≠ x.2.2 → (entry r x.1 x.2.1, entry r x.1 x.2.2, entry r x.2.1 x.2.2) ∈ U := by
      refine ae_all_iff.mpr fun x => ?_
      refine ae_all_iff.mpr fun h1 => ae_all_iff.mpr fun h2 => ae_all_iff.mpr fun h3 => ?_
      have hx : Measurable fun r : Arr =>
          (entry r x.1 x.2.1, entry r x.1 x.2.2, entry r x.2.1 x.2.2) :=
        (hen _ _).prodMk ((hen _ _).prodMk (hen _ _))
      refine (ae_map_iff harr.aemeasurable (hx hU)).mpr ?_
      filter_upwards [hball, hsign] with z hz hzs
      have hz' : ∀ i, ‖z.2 i‖ ≤ 1 := fun i => (hz i).2
      rw [entry_arrOf hz' h1, entry_arrOf hz' h2, entry_arrOf hz' h3]
      exact (hzs x.1 x.2.1 x.2.2 h1 h2 h3).2
    filter_upwards [hset] with r hr i j k hij hik hjk
    exact hr (i, j, k) hij hik hjk
  have h := sign_orbit L hflip hrule
  have h2 : L.map absArr = cascadeLaw μ := by
    refine ProbabilityMeasure.toMeasure_injective ?_
    rw [ProbabilityMeasure.toMeasure_map, hLe, Measure.map_map habs harr]
    exact abs_law C hβ hμ hQ hQ0 hp M
  rw [h2] at h
  exact congrArg (fun K : ProbabilityMeasure Arr => (K : Measure Arr)) h

end law

end SpinGlass.Cav
