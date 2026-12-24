-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimDefs

/-! Independent signs from the sign rule and the flip invariance. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Cav

private theorem measurable_absArr : Measurable absArr := by
  refine Measurable.of_eval fun p => ?_
  exact ((measurable_abs.comp (measurable_subtype_coe.comp (measurable_pi_apply p))).subtype_mk :
    Measurable fun r : Arr => (⟨|(r p : ℝ)|, _⟩ : Set.Icc (-1 : ℝ) 1))

private theorem entry_symm (r : Arr) (i j : ℕ) : entry r i j = entry r j i := by
  unfold entry
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.not_gt]
  · subst h; rfl
  · simp [h, h.not_gt]

private theorem sign_mul_abs (x : ℝ) : ((SignType.sign x : SignType) : ℝ) * |x| = x :=
  _root_.sign_mul_abs x

/-- The product of two signs. -/
private def times (a b : Bool) : Bool := a == b

private theorem signVal_times (a b : Bool) : signVal (times a b) = signVal a * signVal b := by
  cases a <;> cases b <;> simp [times, signVal]

/-- Fair signs times fixed signs are fair signs. -/
private theorem fair_times (d : ℕ → Bool) :
    (fairSigns : Measure (ℕ → Bool)).map (fun ε a => times (ε a) (d a)) = fairSigns := by
  have hm : ∀ b : Bool, (fairCoin : Measure Bool).map (fun x => times x b) = fairCoin := fun b => by
    refine Measure.ext fun s _ => ?_
    rw [Measure.map_apply (measurable_of_countable _) (Set.toFinite s).measurableSet]
    change ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)) _ =
      ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)) s
    simp only [Measure.smul_apply, Measure.add_apply, Measure.dirac_apply]
    by_cases h1 : true ∈ s <;> by_cases h2 : false ∈ s <;> cases b <;>
      simp [times, h1, h2]
  change (Measure.infinitePi fun _ : ℕ => (fairCoin : Measure Bool)).map _ =
    Measure.infinitePi fun _ : ℕ => (fairCoin : Measure Bool)
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hmm : Measurable fun (ε : ℕ → Bool) a => times (ε a) (d a) :=
    Measurable.of_eval fun a => (measurable_of_countable fun x => times x (d a)).comp
      (measurable_pi_apply a)
  rw [Measure.map_apply hmm (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  have hset : (fun (ε : ℕ → Bool) a => times (ε a) (d a)) ⁻¹' Set.pi s t =
      Set.pi s fun a => (fun x => times x (d a)) ⁻¹' t a := by
    ext ε; simp [Set.mem_pi]
  rw [hset, Measure.infinitePi_pi _ fun i _ => (Set.toFinite _).measurableSet]
  refine Finset.prod_congr rfl fun i _ => ?_
  conv_rhs => rw [← hm (d i)]
  rw [Measure.map_apply (measurable_of_countable _) (ht i)]

/-- An array with the sign rule is its absolute value times fixed signs. -/
private theorem exists_signs {r : Arr} (hs : ∀ i j k : ℕ, i ≠ j → i ≠ k → j ≠ k →
      entry r i j ≠ 0 → entry r i k ≠ 0 → entry r j k ≠ 0 ∧ SignType.sign (entry r j k) =
        SignType.sign (entry r i j) * SignType.sign (entry r i k)) :
    ∃ d : ℕ → Bool, signFlip d (absArr r) = r := by
  classical
  have hex : ∀ a : ℕ, ∃ b, b = a ∨ entry r b a ≠ 0 := fun a => ⟨a, Or.inl rfl⟩
  let ρ : ℕ → ℕ := fun a => Nat.find (hex a)
  have hρ : ∀ a, ρ a = a ∨ entry r (ρ a) a ≠ 0 := fun a => Nat.find_spec (hex a)
  have hmin : ∀ a b, (b = a ∨ entry r b a ≠ 0) → ρ a ≤ b := fun a b h => Nat.find_min' (hex a) h
  have hle : ∀ a, ρ a ≤ a := fun a => hmin a a (Or.inl rfl)
  -- the least label is the same for all members of a class
  have hstep : ∀ a b, a ≠ b → entry r a b ≠ 0 → ρ b ≤ ρ a := fun a b hab h => by
    rcases hρ a with h1 | h1
    · exact hmin b _ (Or.inr (h1.symm ▸ h))
    · by_cases h2 : ρ a = b
      · rw [h2]; exact hle b
      · by_cases h3 : ρ a = a
        · exact hmin b _ (Or.inr (h3.symm ▸ h))
        · refine hmin b _ (Or.inr ?_)
          refine (hs a (ρ a) b (Ne.symm h3) hab h2 ?_ h).1
          rwa [entry_symm]
  let d : ℕ → Bool := fun a => decide (ρ a = a ∨ 0 < entry r (ρ a) a)
  have hd : ∀ a, ρ a ≠ a → signVal (d a) = ((SignType.sign (entry r (ρ a) a) : SignType) : ℝ) :=
    fun a h => by
      have h1 := (hρ a).resolve_left h
      rcases lt_or_gt_of_ne h1 with h2 | h2
      · simp [d, h, h2.not_gt, signVal, sign_neg h2]
      · simp [d, h2, signVal, sign_pos h2]
  have hd1 : ∀ a, ρ a = a → signVal (d a) = 1 := fun a h => by simp [d, h, signVal]
  refine ⟨d, funext fun p => Subtype.ext ?_⟩
  obtain ⟨⟨a, b⟩, hab⟩ := p
  have hab' : a < b := hab
  have he : (r ⟨(a, b), hab⟩ : ℝ) = entry r a b := by simp [entry, hab']
  change signVal (d a) * signVal (d b) * |(r ⟨(a, b), hab⟩ : ℝ)| = r ⟨(a, b), hab⟩
  rw [he]
  by_cases h0 : entry r a b = 0
  · simp [h0]
  have h1 : ρ a = ρ b := le_antisymm (hstep b a hab'.ne' (by rwa [entry_symm]))
    (hstep a b hab'.ne h0)
  have hb : ρ b ≠ b := fun h => absurd (hle a) (by rw [h1, h]; exact hab'.not_ge)
  by_cases ha : ρ a = a
  · rw [hd1 a ha, hd b hb, ← h1, ha, one_mul]
    exact Cav.sign_mul_abs _
  · have h2 := (hρ a).resolve_left ha
    have h3 := (hρ b).resolve_left hb
    rw [← h1] at h3
    have h4 := (hs (ρ a) a b ha (h1 ▸ hb) hab'.ne h2 h3).2
    rw [hd a ha, hd b hb, ← h1, ← SignType.coe_mul, ← h4]
    exact Cav.sign_mul_abs _

theorem sign_orbit (L : ProbabilityMeasure Arr)
    (hf : ∀ ε : ℕ → Bool, (L : Measure Arr).map (signFlip ε) = L)
    (hs : ∀ᵐ r ∂(L : Measure Arr), ∀ i j k : ℕ, i ≠ j → i ≠ k → j ≠ k →
      entry r i j ≠ 0 → entry r i k ≠ 0 → entry r j k ≠ 0 ∧ SignType.sign (entry r j k) =
        SignType.sign (entry r i j) * SignType.sign (entry r i k)) :
    L = addSigns (L.map absArr) := by
  refine ProbabilityMeasure.toMeasure_injective (Measure.ext fun s hs' => ?_)
  have hflip : ∀ ε, Measurable (signFlip ε) := fun ε =>
    measurable_signFlip.comp (measurable_id.prodMk measurable_const)
  -- the law with random signs, one array at a time
  have key : ∀ K : ProbabilityMeasure Arr, (addSigns K : Measure Arr) s =
      ∫⁻ r, (fairSigns : Measure (ℕ → Bool)) {ε | signFlip ε r ∈ s} ∂(K : Measure Arr) := fun K => by
    change (((K : Measure Arr).prod (fairSigns : Measure (ℕ → Bool))).map
      fun z => signFlip z.2 z.1) s = _
    rw [Measure.map_apply measurable_signFlip hs', Measure.prod_apply (measurable_signFlip hs')]
    rfl
  have hmeas : Measurable fun r : Arr =>
      (fairSigns : Measure (ℕ → Bool)) {ε | signFlip ε r ∈ s} :=
    measurable_measure_prodMk_left (measurable_signFlip hs')
  have h1 : (L : Measure Arr) s = (addSigns L : Measure Arr) s := by
    change _ = (((L : Measure Arr).prod (fairSigns : Measure (ℕ → Bool))).map
      fun z => signFlip z.2 z.1) s
    rw [Measure.map_apply measurable_signFlip hs',
      Measure.prod_apply_symm (measurable_signFlip hs')]
    have h2 : ∀ ε : ℕ → Bool, (L : Measure Arr) ((fun r => (r, ε)) ⁻¹'
        ((fun z : Arr × (ℕ → Bool) => signFlip z.2 z.1) ⁻¹' s)) = (L : Measure Arr) s := fun ε => by
      conv_rhs => rw [← hf ε, Measure.map_apply (hflip ε) hs']
      rfl
    simp only [h2, lintegral_const, measure_univ, mul_one]
  rw [h1, key, key, ProbabilityMeasure.toMeasure_map, lintegral_map hmeas measurable_absArr]
  refine lintegral_congr_ae ?_
  filter_upwards [hs] with r hr
  obtain ⟨d, hd⟩ := exists_signs hr
  have hset : ∀ r : Arr, MeasurableSet {ε | signFlip ε r ∈ s} := fun r =>
    (measurable_signFlip.comp (measurable_const.prodMk measurable_id)) hs'
  have hmm : Measurable fun (ε : ℕ → Bool) a => times (ε a) (d a) :=
    Measurable.of_eval fun a => (measurable_of_countable fun x => times x (d a)).comp
      (measurable_pi_apply a)
  conv_rhs => rw [← fair_times d, Measure.map_apply hmm (hset _)]
  refine congrArg _ (Set.ext fun ε => ?_)
  have h3 : signFlip ε r = signFlip (fun a => times (ε a) (d a)) (absArr r) := by
    conv_lhs => rw [← hd]
    refine funext fun p => Subtype.ext ?_
    change signVal (ε p.1.1) * signVal (ε p.1.2) * (signVal (d p.1.1) * signVal (d p.1.2) *
      (absArr r p : ℝ)) = signVal (times (ε p.1.1) (d p.1.1)) *
        signVal (times (ε p.1.2) (d p.1.2)) * (absArr r p : ℝ)
    rw [signVal_times, signVal_times]; ring
  change signFlip ε r ∈ s ↔ signFlip (fun a => times (ε a) (d a)) (absArr r) ∈ s
  rw [h3]

end SpinGlass.Cav
