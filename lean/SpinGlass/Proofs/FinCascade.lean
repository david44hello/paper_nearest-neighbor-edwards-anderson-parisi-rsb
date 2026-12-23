-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.FinDefs

/-! The same for cascades with finitely many levels, with signs. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass

private theorem continuous_signFlip :
    Continuous fun z : Arr × (ℕ → Bool) => signFlip z.2 z.1 := by
  have hsign : Continuous signVal := continuous_of_discreteTopology
  have hval : Continuous (Subtype.val : Set.Icc (-1 : ℝ) 1 → ℝ) := continuous_subtype_val
  refine continuous_pi fun p => Continuous.subtype_mk ?_ _
  have h1 : Continuous fun z : Arr × (ℕ → Bool) => signVal (z.2 p.1.1) :=
    hsign.comp ((continuous_apply p.1.1).comp continuous_snd)
  have h2 : Continuous fun z : Arr × (ℕ → Bool) => signVal (z.2 p.1.2) :=
    hsign.comp ((continuous_apply p.1.2).comp continuous_snd)
  have h3 : Continuous fun z : Arr × (ℕ → Bool) => (z.1 p : ℝ) :=
    hval.comp ((continuous_apply p).comp continuous_fst)
  exact (h1.mul h2).mul h3

private theorem coe_addSigns (L : ProbabilityMeasure Arr) :
    (addSigns L : Measure Arr) =
      ((L : Measure Arr).prod (fairSigns : Measure (ℕ → Bool))).map
        fun z => signFlip z.2 z.1 := by
  simp [addSigns, measurable_signFlip, measurable_signFlip.aemeasurable]

private theorem coe_quenched (c : FiniteLevels) (e : FiniteLevels.Env) :
    (c.quenched e : Measure Arr) =
      (Measure.infinitePi fun _ : ℕ => (c.leafLaw e : Measure c.Leaf)).map c.leafArray := by
  let μ : ProbabilityMeasure (ℕ → c.Leaf) :=
    ⟨Measure.infinitePi fun _ : ℕ => (c.leafLaw e : Measure c.Leaf), inferInstance⟩
  have h1 : AEMeasurable c.leafArray (μ : Measure (ℕ → c.Leaf)) :=
    c.measurable_leafArray.aemeasurable
  have h2 : AEMeasurable c.leafArray
      (Measure.infinitePi fun _ : ℕ => (c.leafLaw e : Measure c.Leaf)) :=
    c.measurable_leafArray.aemeasurable
  change (μ.map c.leafArray : Measure Arr) = (μ : Measure (ℕ → c.Leaf)).map c.leafArray
  first
  | (simp [h1, h2, c.measurable_leafArray]; done)
  | (simp [ProbabilityMeasure.map, h1, h2, c.measurable_leafArray]; done)

private theorem continuous_signFlip_integral (Ψ : C(Arr, ℝ)) :
    Continuous fun r : Arr => ∫ ε, Ψ (signFlip ε r) ∂(fairSigns : Measure (ℕ → Bool)) := by
  let f := BoundedContinuousFunction.mkOfCompact Ψ
  refine continuous_of_dominated (bound := fun _ => ‖f‖) ?_ ?_ (integrable_const ‖f‖) ?_
  · intro r
    exact (Ψ.continuous.comp
      (continuous_signFlip.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  · intro r
    exact Eventually.of_forall fun ε => by simpa [f] using f.norm_coe_le_norm (signFlip ε r)
  · exact Eventually.of_forall fun ε =>
      Ψ.continuous.comp (continuous_signFlip.comp (continuous_id.prodMk continuous_const))

private theorem integral_addSigns (M : ProbabilityMeasure Arr) (Ψ : C(Arr, ℝ)) :
    ∫ r, Ψ r ∂(addSigns M : Measure Arr) =
      ∫ r, (∫ ε, Ψ (signFlip ε r) ∂(fairSigns : Measure (ℕ → Bool))) ∂(M : Measure Arr) := by
  let f := BoundedContinuousFunction.mkOfCompact Ψ
  have hint : Integrable (fun z : Arr × (ℕ → Bool) => Ψ (signFlip z.2 z.1))
      ((M : Measure Arr).prod (fairSigns : Measure (ℕ → Bool))) :=
    Integrable.of_bound (Ψ.continuous.comp continuous_signFlip).aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun z => by simpa [f] using f.norm_coe_le_norm (signFlip z.2 z.1))
  rw [coe_addSigns, integral_map measurable_signFlip.aemeasurable Ψ.continuous.aestronglyMeasurable,
    integral_prod _ hint]

private theorem integral_addSigns_law (c : FiniteLevels) (Ψ : C(Arr, ℝ)) :
    ∫ e, ∫ r, Ψ r ∂(addSigns (c.quenched e) : Measure Arr) ∂FiniteLevels.envLaw =
      ∫ r, Ψ r ∂(addSigns c.law : Measure Arr) := by
  let g : C(Arr, ℝ) := ⟨fun r => ∫ ε, Ψ (signFlip ε r) ∂(fairSigns : Measure (ℕ → Bool)),
    continuous_signFlip_integral Ψ⟩
  have hq : ∀ e, ∫ r, Ψ r ∂(addSigns (c.quenched e) : Measure Arr) =
      ∫ r, g r ∂(c.quenched e : Measure Arr) := fun e => integral_addSigns (c.quenched e) Ψ
  have hl : ∫ r, Ψ r ∂(addSigns c.law : Measure Arr) = ∫ r, g r ∂(c.law : Measure Arr) :=
    integral_addSigns c.law Ψ
  simp_rw [hq, hl]
  let C : ℝ := ‖BoundedContinuousFunction.mkOfCompact g‖
  have hC : ∀ r : Arr, |g r| ≤ C := fun r => by
    have := (BoundedContinuousFunction.mkOfCompact g).norm_coe_le_norm r
    simpa [C, Real.norm_eq_abs] using this
  let h : Arr → ℝ := fun r => g r + C
  have hh_cont : Continuous h := g.continuous.add continuous_const
  have hh_nonneg : ∀ r, 0 ≤ h r := fun r => by
    have := (abs_le.mp (hC r)).1
    linarith
  have hh_le : ∀ r, h r ≤ 2 * C := fun r => by
    have := (abs_le.mp (hC r)).2
    linarith
  have hlint_le : ∀ (P : Measure Arr) [IsProbabilityMeasure P],
      ∫⁻ r, ENNReal.ofReal (h r) ∂P ≤ ENNReal.ofReal (2 * C) := fun P _ =>
    calc ∫⁻ r, ENNReal.ofReal (h r) ∂P
        ≤ ∫⁻ _, ENNReal.ofReal (2 * C) ∂P :=
          lintegral_mono fun r => ENNReal.ofReal_le_ofReal (hh_le r)
      _ = ENNReal.ofReal (2 * C) := by simp
  have hlint_ne_top : ∀ (P : Measure Arr) [IsProbabilityMeasure P],
      ∫⁻ r, ENNReal.ofReal (h r) ∂P ≠ ⊤ := fun P _ =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hlint_le P)
  have hint_g : ∀ (P : Measure Arr) [IsProbabilityMeasure P], Integrable g P := fun P _ =>
    Integrable.of_bound g.continuous.aestronglyMeasurable C
      (Eventually.of_forall fun r => by simpa [Real.norm_eq_abs] using hC r)
  have hint_shift : ∀ (P : Measure Arr) [IsProbabilityMeasure P],
      ∫ r, h r ∂P = (∫ r, g r ∂P) + C := fun P _ => by
    change ∫ r, (g r + C) ∂P = (∫ r, g r ∂P) + C
    rw [integral_add (hint_g P) (integrable_const C), integral_const]
    simp [Measure.real, measure_univ]
  have hI_meas : Measurable fun e =>
      ∫⁻ r, ENNReal.ofReal (h r) ∂(c.quenched e : Measure Arr) :=
    (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hh_cont.measurable)).comp
      c.measurable_quenched
  have hEq_h : ∫ e, ∫ r, h r ∂(c.quenched e : Measure Arr) ∂FiniteLevels.envLaw =
      ∫ r, h r ∂(c.law : Measure Arr) := by
    have h1 : ∀ e, ∫ r, h r ∂(c.quenched e : Measure Arr) =
        (∫⁻ r, ENNReal.ofReal (h r) ∂(c.quenched e : Measure Arr)).toReal := fun e =>
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hh_nonneg)
        hh_cont.aestronglyMeasurable
    have h2 : ∫ r, h r ∂(c.law : Measure Arr) =
        (∫⁻ r, ENNReal.ofReal (h r) ∂(c.law : Measure Arr)).toReal :=
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hh_nonneg)
        hh_cont.aestronglyMeasurable
    simp_rw [h1]
    rw [h2, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
      (ENNReal.measurable_toReal.comp hI_meas).aestronglyMeasurable]
    congr 1
    have hlaw : (c.law : Measure Arr) =
        FiniteLevels.envLaw.bind fun e => (c.quenched e : Measure Arr) := rfl
    have hofReal : Measurable fun r : Arr => ENNReal.ofReal (h r) :=
      ENNReal.measurable_ofReal.comp hh_cont.measurable
    rw [hlaw, Measure.lintegral_bind c.measurable_quenched.aemeasurable hofReal.aemeasurable]
    refine lintegral_congr fun e => ?_
    exact ENNReal.ofReal_toReal (hlint_ne_top (c.quenched e : Measure Arr))
  have hint_e : Integrable (fun e => ∫ r, g r ∂(c.quenched e : Measure Arr))
      FiniteLevels.envLaw := by
    have hm : Measurable fun e => ∫ r, g r ∂(c.quenched e : Measure Arr) := by
      have : (fun e => ∫ r, g r ∂(c.quenched e : Measure Arr)) =
          fun e => (∫⁻ r, ENNReal.ofReal (h r) ∂(c.quenched e : Measure Arr)).toReal - C := by
        ext e
        have h1 := integral_eq_lintegral_of_nonneg_ae (μ := (c.quenched e : Measure Arr))
          (Eventually.of_forall hh_nonneg) hh_cont.aestronglyMeasurable
        linarith [hint_shift (c.quenched e : Measure Arr)]
      rw [this]
      exact (ENNReal.measurable_toReal.comp hI_meas).sub measurable_const
    refine Integrable.of_bound hm.aestronglyMeasurable C (Eventually.of_forall fun e => ?_)
    calc ‖∫ r, g r ∂(c.quenched e : Measure Arr)‖
        ≤ ∫ r, ‖g r‖ ∂(c.quenched e : Measure Arr) := norm_integral_le_integral_norm _
      _ ≤ ∫ _, C ∂(c.quenched e : Measure Arr) := by
          refine integral_mono (hint_g _).norm (integrable_const C) fun r => ?_
          simpa [Real.norm_eq_abs] using hC r
      _ = C := by simp [Measure.real, measure_univ]
  have hLHS : ∫ e, ∫ r, h r ∂(c.quenched e : Measure Arr) ∂FiniteLevels.envLaw =
      (∫ e, ∫ r, g r ∂(c.quenched e : Measure Arr) ∂FiniteLevels.envLaw) + C := by
    simp_rw [hint_shift]
    rw [integral_add hint_e (integrable_const C), integral_const]
    simp [Measure.real, measure_univ]
  have hRHS : ∫ r, h r ∂(c.law : Measure Arr) = (∫ r, g r ∂(c.law : Measure Arr)) + C :=
    hint_shift (c.law : Measure Arr)
  linarith

private theorem isProb_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private theorem measure_ext_singleton {γ : Type*} [MeasurableSpace γ] [Countable γ]
    [MeasurableSingletonClass γ] {μ ν : Measure γ} (h : ∀ x, μ {x} = ν {x}) : μ = ν := by
  ext S _
  have hU : S = ⋃ x ∈ S, ({x} : Set γ) := by ext y; simp
  have hd : S.PairwiseDisjoint (fun x => ({x} : Set γ)) := fun x _ y _ hxy =>
    Set.disjoint_singleton.mpr hxy
  rw [hU, measure_biUnion (Set.to_countable S) hd (fun x _ => measurableSet_singleton x),
    measure_biUnion (Set.to_countable S) hd (fun x _ => measurableSet_singleton x)]
  simp only [h]

private theorem map_prod_map' {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {μ : Measure α} {ν : Measure β}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α → γ} {g : β → δ} (hf : Measurable f) (hg : Measurable g) :
    (μ.map f).prod (ν.map g) = (μ.prod ν).map (Prod.map f g) := by
  haveI : IsProbabilityMeasure (μ.map f) := isProb_map hf
  haveI : IsProbabilityMeasure (ν.map g) := isProb_map hg
  refine Measure.prod_eq fun s t hs ht => ?_
  have hfg : Measurable (Prod.map f g) := (hf.comp measurable_fst).prodMk (hg.comp measurable_snd)
  have hpre : Prod.map f g ⁻¹' (s ×ˢ t) = (f ⁻¹' s) ×ˢ (g ⁻¹' t) := rfl
  rw [Measure.map_apply hfg (hs.prod ht), hpre, Measure.prod_prod,
    Measure.map_apply hf hs, Measure.map_apply hg ht]

private theorem infinitePi_prod_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Countable α] [Countable β] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (P : Measure α) (C₀ : Measure β) [IsProbabilityMeasure P] [IsProbabilityMeasure C₀] :
    (Measure.infinitePi fun _ : ℕ => P.prod C₀).map
        (fun ω : ℕ → α × β => (fun a => (ω a).1, fun a => (ω a).2)) =
      (Measure.infinitePi fun _ : ℕ => P).prod (Measure.infinitePi fun _ : ℕ => C₀) := by
  let μL : Measure (ℕ → α) := Measure.infinitePi fun _ : ℕ => P
  let μS : Measure (ℕ → β) := Measure.infinitePi fun _ : ℕ => C₀
  let π : Measure (ℕ → α × β) := Measure.infinitePi fun _ : ℕ => P.prod C₀
  let unpack : (ℕ → α × β) → (ℕ → α) × (ℕ → β) := fun ω => (fun a => (ω a).1, fun a => (ω a).2)
  let pack : (ℕ → α) × (ℕ → β) → (ℕ → α × β) := fun z a => (z.1 a, z.2 a)
  have hunpack : Measurable unpack :=
    (measurable_pi_lambda fun a => measurable_fst.comp (measurable_pi_apply a)).prodMk
      (measurable_pi_lambda fun a => measurable_snd.comp (measurable_pi_apply a))
  have hpack : Measurable pack :=
    measurable_pi_lambda fun a =>
      ((measurable_pi_apply a).comp measurable_fst).prodMk
        ((measurable_pi_apply a).comp measurable_snd)
  haveI : IsProbabilityMeasure ((μL.prod μS).map pack) := isProb_map hpack
  have hproj : IsProjectiveLimit ((μL.prod μS).map pack)
      (fun s : Finset ℕ => Measure.pi fun _ : s => P.prod C₀) := by
    intro s
    let pack_s : (s → α) × (s → β) → (s → α × β) := fun z i => (z.1 i, z.2 i)
    have hpack_s : Measurable pack_s :=
      measurable_pi_lambda fun i =>
        ((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd)
    have hres_s : Measurable (s.restrict : (ℕ → α × β) → (s → α × β)) :=
      measurable_pi_lambda fun i => measurable_pi_apply i.1
    have hresL : Measurable (s.restrict : (ℕ → α) → (s → α)) :=
      measurable_pi_lambda fun i => measurable_pi_apply i.1
    have hresS : Measurable (s.restrict : (ℕ → β) → (s → β)) :=
      measurable_pi_lambda fun i => measurable_pi_apply i.1
    have hresLS : Measurable (Prod.map (s.restrict : (ℕ → α) → (s → α))
        (s.restrict : (ℕ → β) → (s → β))) :=
      (hresL.comp measurable_fst).prodMk (hresS.comp measurable_snd)
    have hcomp : s.restrict ∘ pack = pack_s ∘ Prod.map s.restrict s.restrict := rfl
    have hlimL : μL.map s.restrict = Measure.pi fun _ : s => P :=
      Measure.isProjectiveLimit_infinitePi (μ := fun _ : ℕ => P) s
    have hlimS : μS.map s.restrict = Measure.pi fun _ : s => C₀ :=
      Measure.isProjectiveLimit_infinitePi (μ := fun _ : ℕ => C₀) s
    rw [Measure.map_map hres_s hpack, hcomp,
      ← Measure.map_map hpack_s hresLS,
      ← map_prod_map' hresL hresS, hlimL, hlimS]
    refine measure_ext_singleton fun w => ?_
    have hpre : pack_s ⁻¹' {w} = {fun i => (w i).1} ×ˢ {fun i => (w i).2} := by
      ext ⟨x, y⟩
      simp [pack_s, funext_iff, Prod.ext_iff, forall_and]
    have hsing : ({w} : Set (s → α × β)) = Set.univ.pi fun i => {w i} := by
      ext x
      simp [funext_iff]
    have hsing1 : ({fun i => (w i).1} : Set (s → α)) = Set.univ.pi fun i => {(w i).1} := by
      ext x
      simp [funext_iff]
    have hsing2 : ({fun i => (w i).2} : Set (s → β)) = Set.univ.pi fun i => {(w i).2} := by
      ext x
      simp [funext_iff]
    rw [Measure.map_apply hpack_s (measurableSet_singleton w), hpre, Measure.prod_prod,
      hsing1, hsing2, hsing, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hwi : ({w i} : Set (α × β)) = {(w i).1} ×ˢ {(w i).2} := by
      ext ⟨a, b⟩; simp [Prod.ext_iff]
    rw [hwi, Measure.prod_prod]
  have hpi : π = (μL.prod μS).map pack :=
    (Measure.isProjectiveLimit_infinitePi (μ := fun _ : ℕ => P.prod C₀)).unique hproj
  change π.map unpack = μL.prod μS
  rw [hpi, Measure.map_map hunpack hpack]
  have hid : unpack ∘ pack = id := rfl
  rw [hid, Measure.map_id]

private theorem infinitePi_map_split {D : Type*} [MeasurableSpace D]
    (Q : Measure D) [IsProbabilityMeasure Q] (m : ℕ) :
    (Measure.infinitePi fun _ : ℕ => Q).map
      (fun (ω : ℕ → D) (i : Fin m) (a : ℕ) => ω ((m + 1) * a + i.val)) =
    Measure.pi fun _ : Fin m => Measure.infinitePi fun _ : ℕ => Q := by
  let π : Measure (ℕ → D) := Measure.infinitePi fun _ : ℕ => Q
  let πProd : Measure (Fin m × ℕ → D) := Measure.infinitePi fun _ : Fin m × ℕ => Q
  let idx : Fin m × ℕ → ℕ := fun p => (m + 1) * p.2 + p.1.val
  have hidx : Function.Injective idx := by
    intro ⟨i, a⟩ ⟨j, b⟩ h
    simp only [idx] at h
    have ha : ((m + 1) * a + i.val) / (m + 1) = a := by
      rw [Nat.mul_add_div m.succ_pos, Nat.div_eq_of_lt (Nat.lt_succ_of_lt i.2), add_zero]
    have hb : ((m + 1) * b + j.val) / (m + 1) = b := by
      rw [Nat.mul_add_div m.succ_pos, Nat.div_eq_of_lt (Nat.lt_succ_of_lt j.2), add_zero]
    have hi : ((m + 1) * a + i.val) % (m + 1) = i.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_of_lt i.2)]
    have hj : ((m + 1) * b + j.val) % (m + 1) = j.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_of_lt j.2)]
    have hab : a = b := by rw [← ha, ← hb, h]
    have hij : i = j := Fin.ext (by rw [← hi, ← hj, h])
    exact Prod.ext hij hab
  let pullIdx : (ℕ → D) → (Fin m × ℕ → D) := fun ω p => ω (idx p)
  have hpullIdx : Measurable pullIdx :=
    measurable_pi_lambda fun p => measurable_pi_apply (idx p)
  haveI : IsProbabilityMeasure (π.map pullIdx) := isProb_map hpullIdx
  have hStep1 : π.map pullIdx = πProd := by
    symm
    refine (Measure.isProjectiveLimit_infinitePi (μ := fun _ : Fin m × ℕ => Q)).unique fun s => ?_
    classical
    let reindex : (s.image idx → D) → (s → D) :=
      fun x p => x ⟨idx p.1, Finset.mem_image_of_mem idx p.2⟩
    have hre : Measurable reindex :=
      measurable_pi_lambda fun p => measurable_pi_apply _
    have hres_s : Measurable (s.restrict : (Fin m × ℕ → D) → (s → D)) :=
      measurable_pi_lambda fun p => measurable_pi_apply p.1
    have hres_img : Measurable ((s.image idx).restrict : (ℕ → D) → (s.image idx → D)) :=
      measurable_pi_lambda fun k => measurable_pi_apply k.1
    have hcomp : s.restrict ∘ pullIdx = reindex ∘ (s.image idx).restrict := rfl
    rw [Measure.map_map hres_s hpullIdx, hcomp, ← Measure.map_map hre hres_img]
    have hlim : π.map (s.image idx).restrict = Measure.pi fun _ : s.image idx => Q :=
      Measure.isProjectiveLimit_infinitePi (μ := fun _ : ℕ => Q) (s.image idx)
    rw [hlim]
    symm
    refine Measure.pi_eq fun t ht => ?_
    rw [Measure.map_apply hre (MeasurableSet.univ_pi ht)]
    let t' : (s.image idx) → Set D := fun k =>
      if h : ∃ p : s, idx p.1 = k.1 then t h.choose else Set.univ
    have hpre : reindex ⁻¹' Set.univ.pi t = Set.univ.pi t' := by
      ext x
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, reindex]
      constructor
      · intro hx k
        dsimp only [t']
        split_ifs with h
        · have hk : (⟨idx h.choose.1, Finset.mem_image_of_mem idx h.choose.2⟩ : s.image idx) = k :=
            Subtype.ext h.choose_spec
          exact Eq.mp (congrArg (fun u => x u ∈ t h.choose) hk) (hx h.choose)
        · trivial
      · intro hx p
        have h : ∃ q : s, idx q.1 = idx p.1 := ⟨p, rfl⟩
        have hEq : h.choose = p := Subtype.ext (hidx h.choose_spec)
        have := hx ⟨idx p.1, Finset.mem_image_of_mem idx p.2⟩
        dsimp only [t'] at this
        rw [dif_pos h, hEq] at this
        exact this
    rw [hpre, Measure.pi_pi]
    let e : s ≃ s.image idx :=
      Equiv.ofBijective (fun p : s => ⟨idx p.1, Finset.mem_image_of_mem idx p.2⟩)
        ⟨fun p q hpq => Subtype.ext (hidx (congrArg Subtype.val hpq)),
         fun ⟨k, hk⟩ => by
           rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
           exact ⟨⟨p, hp⟩, rfl⟩⟩
    exact (Fintype.prod_equiv e (fun p => Q (t p)) (fun k => Q (t' k)) fun p => by
      have h : ∃ q : s, idx q.1 = idx p.1 := ⟨p, rfl⟩
      have hEq : h.choose = p := Subtype.ext (hidx h.choose_spec)
      change Q (t p) = Q (if h' : ∃ q : s, idx q.1 = idx p.1 then t h'.choose else Set.univ)
      rw [dif_pos h, hEq]).symm
  have hcurry : Measurable (Function.curry : (Fin m × ℕ → D) → (Fin m → ℕ → D)) :=
    measurable_pi_lambda fun i => measurable_pi_lambda fun a => measurable_pi_apply (i, a)
  have huncurry : Measurable (Function.uncurry : (Fin m → ℕ → D) → (Fin m × ℕ → D)) :=
    measurable_pi_lambda fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  haveI : IsProbabilityMeasure ((Measure.pi fun _ : Fin m => π).map Function.uncurry) :=
    isProb_map huncurry
  have hStep2 : (Measure.pi fun _ : Fin m => π).map Function.uncurry = πProd := by
    symm
    refine (Measure.isProjectiveLimit_infinitePi (μ := fun _ : Fin m × ℕ => Q)).unique fun s => ?_
    classical
    have hres_s : Measurable (s.restrict : (Fin m × ℕ → D) → (s → D)) :=
      measurable_pi_lambda fun p => measurable_pi_apply p.1
    rw [Measure.map_map hres_s huncurry]
    symm
    refine Measure.pi_eq fun t ht => ?_
    rw [Measure.map_apply (hres_s.comp huncurry) (MeasurableSet.univ_pi ht)]
    let slice : Fin m → Finset ℕ := fun i => (s.filter fun p => p.1 = i).image Prod.snd
    let U : Fin m → Set (ℕ → D) := fun i =>
      (slice i).restrict ⁻¹' Set.univ.pi fun a : slice i =>
        if h : (i, a.1) ∈ s then t ⟨(i, a.1), h⟩ else Set.univ
    have hpre : (s.restrict ∘ Function.uncurry) ⁻¹' Set.univ.pi t = Set.univ.pi U := by
      ext y
      simp only [Set.mem_preimage, Function.comp_apply, Set.mem_pi, Set.mem_univ,
        forall_true_left, U]
      constructor
      · intro hy i a
        split_ifs with h
        · exact hy ⟨(i, a.1), h⟩
        · trivial
      · intro hy ⟨⟨i, a⟩, h⟩
        have ha : a ∈ slice i := Finset.mem_image.mpr ⟨(i, a), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩
        have h1 := hy i ⟨a, ha⟩
        dsimp only at h1
        rw [dif_pos h] at h1
        exact h1
    rw [hpre, Measure.pi_pi]
    have hslice_meas : ∀ i : Fin m,
        π (U i) = ∏ a : slice i, Q (if h : (i, a.1) ∈ s then t ⟨(i, a.1), h⟩ else Set.univ) := by
      intro i
      have hres_i : Measurable ((slice i).restrict : (ℕ → D) → (slice i → D)) :=
        measurable_pi_lambda fun a => measurable_pi_apply a.1
      have hset : MeasurableSet (Set.univ.pi fun a : slice i =>
          if h : (i, a.1) ∈ s then t ⟨(i, a.1), h⟩ else Set.univ) := by
        refine MeasurableSet.univ_pi fun a => ?_
        split_ifs with h
        · exact ht ⟨(i, a.1), h⟩
        · exact MeasurableSet.univ
      dsimp only [U]
      rw [← Measure.map_apply hres_i hset,
        Measure.isProjectiveLimit_infinitePi (μ := fun _ : ℕ => Q) (slice i), Measure.pi_pi]
    simp_rw [hslice_meas]
    let e : (Σ i : Fin m, slice i) ≃ s :=
      Equiv.ofBijective
        (fun x => ⟨(x.1, x.2.1), by
          rcases Finset.mem_image.mp x.2.2 with ⟨⟨i', a'⟩, hmem, ha⟩
          rcases Finset.mem_filter.mp hmem with ⟨hs, hi⟩
          dsimp at ha hi
          subst hi; subst ha; exact hs⟩)
        ⟨fun ⟨i₁, ⟨a₁, ha₁⟩⟩ ⟨i₂, ⟨a₂, ha₂⟩⟩ h => by
          have hv := congrArg Subtype.val h
          simp only [Prod.mk.injEq] at hv
          rcases hv with ⟨rfl, rfl⟩
          rfl,
         fun ⟨⟨i, a⟩, hs⟩ =>
          ⟨⟨i, ⟨a, Finset.mem_image.mpr ⟨(i, a), Finset.mem_filter.mpr ⟨hs, rfl⟩, rfl⟩⟩⟩, rfl⟩⟩
    have hsig :
        (∏ x : Σ i : Fin m, slice i,
          Q (if h : (x.1, x.2.1) ∈ s then t ⟨(x.1, x.2.1), h⟩ else Set.univ)) =
        ∏ i : Fin m, ∏ a : slice i,
          Q (if h : (i, a.1) ∈ s then t ⟨(i, a.1), h⟩ else Set.univ) := by
      simp only [Fintype.prod_sigma]
    rw [← hsig]
    exact Fintype.prod_equiv e _ (fun p => Q (t p)) fun ⟨i, ⟨a, ha⟩⟩ => by
      have hmem : (i, a) ∈ s := (e ⟨i, ⟨a, ha⟩⟩).2
      change Q (if h : (i, a) ∈ s then t ⟨(i, a), h⟩ else Set.univ) = Q (t (e ⟨i, ⟨a, ha⟩⟩))
      rw [dif_pos hmem]
      rfl
  have hcomp : (fun (ω : ℕ → D) (i : Fin m) (a : ℕ) => ω ((m + 1) * a + i.val)) =
      Function.curry ∘ pullIdx := rfl
  change π.map (fun (ω : ℕ → D) (i : Fin m) (a : ℕ) => ω ((m + 1) * a + i.val)) =
    Measure.pi fun _ : Fin m => π
  rw [hcomp, ← Measure.map_map hcurry hpullIdx, hStep1, ← hStep2,
    Measure.map_map hcurry huncurry]
  have hid : (Function.curry : (Fin m × ℕ → D) → (Fin m → ℕ → D)) ∘ Function.uncurry = id := by
    ext f i a; rfl
  rw [hid, Measure.map_id]

private theorem integral_pi_prod {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] :
    ∀ {m : ℕ} (f : Fin m → E → ℝ),
      ∫ x : Fin m → E, ∏ i, f i (x i) ∂(Measure.pi fun _ : Fin m => μ) =
        ∏ i, ∫ x, f i x ∂μ
  | 0, _ => by simp [Measure.real, measure_univ]
  | m + 1, f => by
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) (0 : Fin (m + 1))
    have h1 : (fun x : Fin (m + 1) → E => ∏ i, f i (x i)) =
        fun x => (fun z : E × (Fin m → E) => f 0 z.1 * ∏ i : Fin m, f i.succ (z.2 i))
          (MeasurableEquiv.piFinSuccAbove (fun _ => E) 0 x) := by
      ext x
      simp [Fin.prod_univ_succ, Fin.tail]
    have hprod :
        ∫ (y : E × (Fin m → E)), f 0 y.1 * ∏ i : Fin m, f i.succ (y.2 i)
          ∂(μ.prod (Measure.pi fun _ : Fin m => μ)) =
        (∫ x, f 0 x ∂μ) * ∫ y : Fin m → E, ∏ i : Fin m, f i.succ (y i)
          ∂(Measure.pi fun _ : Fin m => μ) :=
      integral_prod_mul (f := f 0) (g := fun y : Fin m → E => ∏ i : Fin m, f i.succ (y i))
    rw [h1, hmp.integral_comp' (g := fun z : E × (Fin m → E) =>
      f 0 z.1 * ∏ i : Fin m, f i.succ (z.2 i)), hprod, integral_pi_prod μ, Fin.prod_univ_succ]

private theorem quenched_moments (c : FiniteLevels) (e : FiniteLevels.Env)
    {m : ℕ} (F : Fin m → C(Arr, ℝ)) :
    ∏ i, ∫ r, F i r ∂(addSigns (c.quenched e) : Measure Arr) =
      ∫ r, ∏ i, F i (block m i r) ∂(addSigns (c.quenched e) : Measure Arr) := by
  let P : Measure c.Leaf := (c.leafLaw e : Measure c.Leaf)
  let C₀ : Measure Bool := (fairCoin : Measure Bool)
  let Q : Measure (c.Leaf × Bool) := P.prod C₀
  let π : Measure (ℕ → c.Leaf × Bool) := Measure.infinitePi fun _ : ℕ => Q
  let unpack : (ℕ → c.Leaf × Bool) → (ℕ → c.Leaf) × (ℕ → Bool) :=
    fun ω => (fun a => (ω a).1, fun a => (ω a).2)
  let H : (ℕ → c.Leaf × Bool) → Arr :=
    fun ω => signFlip (fun a => (ω a).2) (c.leafArray (fun a => (ω a).1))
  have hunpack : Measurable unpack :=
    (measurable_pi_lambda fun a => measurable_fst.comp (measurable_pi_apply a)).prodMk
      (measurable_pi_lambda fun a => measurable_snd.comp (measurable_pi_apply a))
  have hH : Measurable H :=
    (measurable_signFlip.comp
      ((c.measurable_leafArray.comp measurable_fst).prodMk measurable_snd)).comp hunpack
  have hlaw : (addSigns (c.quenched e) : Measure Arr) = π.map H := by
    rw [coe_addSigns, coe_quenched]
    have hfair : (fairSigns : Measure (ℕ → Bool)) =
        (Measure.infinitePi fun _ : ℕ => C₀).map id := by
      simp [fairSigns, C₀]
    have hmap1 : Measurable (Prod.map c.leafArray (id : (ℕ → Bool) → (ℕ → Bool))) :=
      (c.measurable_leafArray.comp measurable_fst).prodMk (measurable_id.comp measurable_snd)
    rw [hfair, map_prod_map' c.measurable_leafArray measurable_id,
      Measure.map_map measurable_signFlip hmap1,
      ← infinitePi_prod_eq P C₀, Measure.map_map (measurable_signFlip.comp hmap1) hunpack]
    rfl
  let split : (ℕ → c.Leaf × Bool) → (Fin m → ℕ → c.Leaf × Bool) :=
    fun ω i a => ω ((m + 1) * a + i.val)
  have hsplit : Measurable split :=
    measurable_pi_lambda fun i => measurable_pi_lambda fun a => measurable_pi_apply _
  have hblock : ∀ (i : Fin m) (ω : ℕ → c.Leaf × Bool), block m i (H ω) = H (split ω i) :=
    fun _ _ => rfl
  have hcont_prod : Continuous fun r : Arr => ∏ i : Fin m, F i (block m i r) :=
    continuous_finset_prod _ fun i _ => (F i).continuous.comp (continuous_block m i)
  have hmeas_prod : Measurable fun y : Fin m → ℕ → c.Leaf × Bool => ∏ i : Fin m, F i (H (y i)) :=
    Finset.measurable_prod Finset.univ fun i _ =>
      (F i).continuous.measurable.comp (hH.comp (measurable_pi_apply i))
  rw [hlaw, integral_map hH.aemeasurable hcont_prod.aestronglyMeasurable]
  simp_rw [hblock]
  have hstep : ∫ ω, ∏ i : Fin m, F i (H (split ω i)) ∂π =
      ∫ y, ∏ i : Fin m, F i (H (y i)) ∂(π.map split) :=
    (integral_map hsplit.aemeasurable hmeas_prod.aestronglyMeasurable).symm
  rw [hstep, infinitePi_map_split Q m, integral_pi_prod π (fun i ω => F i (H ω))]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact integral_map hH.aemeasurable (F i).continuous.aestronglyMeasurable

theorem measurable_signedQuenched (c : FiniteLevels) :
    Measurable fun e => addSigns (c.quenched e) := by
  have h : Measurable fun e => (addSigns (c.quenched e) : Measure Arr) := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    let A : Set (Arr × (ℕ → Bool)) := (fun z => signFlip z.2 z.1) ⁻¹' s
    have hA : MeasurableSet A := measurable_signFlip hs
    have hg : Measurable fun r : Arr =>
        ∫⁻ ε, A.indicator (fun _ => (1 : ℝ≥0∞)) (r, ε)
          ∂(fairSigns : Measure (ℕ → Bool)) :=
      (measurable_const.indicator hA).lintegral_prod_right'
    have hEq : ∀ r : Arr, (fairSigns : Measure (ℕ → Bool)) (Prod.mk r ⁻¹' A) =
        ∫⁻ ε, A.indicator (fun _ => (1 : ℝ≥0∞)) (r, ε)
          ∂(fairSigns : Measure (ℕ → Bool)) := by
      intro r
      have hr : MeasurableSet (Prod.mk r ⁻¹' A) :=
        ((measurable_const (a := r)).prodMk measurable_id) hA
      rw [← lintegral_indicator_one hr]
      congr 1
    have hfun : (fun e => (addSigns (c.quenched e) : Measure Arr) s) =
        fun e => ∫⁻ r, (∫⁻ ε, A.indicator (fun _ => (1 : ℝ≥0∞)) (r, ε)
          ∂(fairSigns : Measure (ℕ → Bool))) ∂(c.quenched e : Measure Arr) := by
      ext e
      rw [coe_addSigns, Measure.map_apply measurable_signFlip hs, Measure.prod_apply hA]
      simp_rw [hEq]
    rw [hfun]
    exact (Measure.measurable_lintegral hg).comp c.measurable_quenched
  exact h.subtype_mk

theorem cascade_moments (c : FiniteLevels) {m : ℕ} (F : Fin m → C(Arr, ℝ)) :
    ∫ e, ∏ i, ∫ r, F i r ∂(addSigns (c.quenched e) : Measure Arr) ∂FiniteLevels.envLaw =
      ∫ r, ∏ i, F i (block m i r) ∂(addSigns c.law : Measure Arr) := by
  let Ψ : C(Arr, ℝ) := ⟨fun r => ∏ i, F i (block m i r),
    continuous_finset_prod _ fun i _ => (F i).continuous.comp (continuous_block m i)⟩
  have hfun : (fun e => ∏ i, ∫ r, F i r ∂(addSigns (c.quenched e) : Measure Arr)) =
      fun e => ∫ r, Ψ r ∂(addSigns (c.quenched e) : Measure Arr) := by
    ext e
    exact quenched_moments c e F
  rw [hfun]
  exact integral_addSigns_law c Ψ

theorem continuous_addSigns : Continuous addSigns := by
  rw [continuous_iff_continuousAt]
  intro L
  rw [ContinuousAt, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  let g : C(Arr, ℝ) := ⟨fun r => ∫ ε, f (signFlip ε r) ∂(fairSigns : Measure (ℕ → Bool)),
    continuous_signFlip_integral f.toContinuousMap⟩
  let G : BoundedContinuousFunction Arr ℝ := BoundedContinuousFunction.mkOfCompact g
  have hEq : ∀ M : ProbabilityMeasure Arr,
      ∫ r, f r ∂(addSigns M : Measure Arr) = ∫ r, G r ∂(M : Measure Arr) := fun M => by
    simpa [G, g] using integral_addSigns M f.toContinuousMap
  simp_rw [hEq]
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp tendsto_id G

end SpinGlass
