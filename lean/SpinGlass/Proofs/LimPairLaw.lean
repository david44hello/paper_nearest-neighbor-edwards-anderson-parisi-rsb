-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimPower
public import SpinGlass.Proofs.LimCoef
public import SpinGlass.Proofs.LimAe

/-! The conditional law of the fields at two replicas. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Cav

variable {β : ℝ} {μ : ProbabilityMeasure Level} {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁]
  [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁]
  [IsProbabilityMeasure P₂] {G : Ω₁ → ProbabilityMeasure Hil} {Y : Ω₂ → Hil → ℝ}
  {G' : Ω₁ × Ω₂ → ProbabilityMeasure Hil}

private theorem abs_tanh_pow_le (x : ℝ) (n : ℕ) : |Real.tanh x ^ n| ≤ 1 := by
  rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_tanh_lt_one x).le

/-- The product of two powers, as a bounded continuous function. -/
private def tt (a b : ℕ) : BoundedContinuousFunction (ℝ × ℝ) ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => Real.tanh x.1 ^ a * Real.tanh x.2 ^ b)
    (((continuous_tanh.comp continuous_fst).pow a).mul ((continuous_tanh.comp continuous_snd).pow b)) 1
    fun x => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (abs_tanh_pow_le _ _) (abs_tanh_pow_le _ _) (abs_nonneg _)
        zero_le_one).trans (one_mul 1).le

private theorem tt_apply (a b : ℕ) (x : ℝ × ℝ) :
    tt a b x = Real.tanh x.1 ^ a * Real.tanh x.2 ^ b := rfl

private theorem tt_mul (a b a' b' : ℕ) : tt a b * tt a' b' = tt (a + a') (b + b') := by
  ext x
  simp only [BoundedContinuousFunction.mul_apply, tt_apply, pow_add]
  ring

theorem tanh_determine {ν₁ ν₂ : Measure (ℝ × ℝ)} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (h : ∀ a b : ℕ, ∫ x, Real.tanh x.1 ^ a * Real.tanh x.2 ^ b ∂ν₁ =
      ∫ x, Real.tanh x.1 ^ a * Real.tanh x.2 ^ b ∂ν₂) : ν₁ = ν₂ := by
  -- the span of the products is an algebra
  let M : Submodule ℝ (BoundedContinuousFunction (ℝ × ℝ) ℝ) :=
    Submodule.span ℝ (Set.range fun p : ℕ × ℕ => tt p.1 p.2)
  have hone : (1 : BoundedContinuousFunction (ℝ × ℝ) ℝ) ∈ M := by
    have h1 : tt 0 0 = 1 := by ext x; simp [tt_apply]
    exact h1 ▸ Submodule.subset_span ⟨(0, 0), rfl⟩
  have hmul : ∀ f g, f ∈ M → g ∈ M → f * g ∈ M := fun f g hf hg => by
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨p, rfl⟩ := hf
      induction hg using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨p', rfl⟩ := hg
        exact Submodule.subset_span ⟨(p.1 + p'.1, p.2 + p'.2), (tt_mul _ _ _ _).symm⟩
      | zero => rw [mul_zero]; exact M.zero_mem
      | add g g' _ _ h1 h2 => rw [mul_add]; exact M.add_mem h1 h2
      | smul c g _ h1 => rw [mul_smul_comm]; exact M.smul_mem c h1
    | zero => rw [zero_mul]; exact M.zero_mem
    | add f f' _ _ h1 h2 => rw [add_mul]; exact M.add_mem h1 h2
    | smul c f _ h1 => rw [smul_mul_assoc]; exact M.smul_mem c h1
  let A : Subalgebra ℝ (BoundedContinuousFunction (ℝ × ℝ) ℝ) := M.toSubalgebra hone hmul
  have hstar : ∀ f : BoundedContinuousFunction (ℝ × ℝ) ℝ, star f = f := fun f => by ext x; simp
  let 𝒜 : StarSubalgebra ℝ (BoundedContinuousFunction (ℝ × ℝ) ℝ) :=
    { A with star_mem' := fun {f} hf => (hstar f).symm ▸ hf }
  refine ext_of_forall_mem_subalgebra_integral_eq_of_polish (𝕜 := ℝ) (A := 𝒜) ?_ fun g hg => ?_
  · intro x y hxy
    have hinj : Function.Injective Real.tanh := fun a b hab => by
      have := congrArg Real.artanh hab
      rwa [Real.artanh_tanh, Real.artanh_tanh] at this
    have hmem : ∀ a b : ℕ, tt a b ∈ 𝒜 := fun a b => Submodule.subset_span ⟨(a, b), rfl⟩
    by_cases h1 : x.1 = y.1
    · have h2 : x.2 ≠ y.2 := fun h2 => hxy (Prod.ext h1 h2)
      refine ⟨_, ⟨_, ⟨tt 0 1, hmem 0 1, rfl⟩, rfl⟩, ?_⟩
      change tt 0 1 x ≠ tt 0 1 y
      simp only [tt_apply, pow_zero, pow_one, one_mul]
      exact fun h3 => h2 (hinj h3)
    · refine ⟨_, ⟨_, ⟨tt 1 0, hmem 1 0, rfl⟩, rfl⟩, ?_⟩
      change tt 1 0 x ≠ tt 1 0 y
      simp only [tt_apply, pow_zero, pow_one, mul_one]
      exact fun h3 => h1 (hinj h3)
  · have hg' : g ∈ M := hg
    clear hg
    induction hg' using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨p, rfl⟩ := hg
      exact h p.1 p.2
    | zero => simp
    | add f f' hf hf' h1 h2 =>
      simp only [BoundedContinuousFunction.coe_add, Pi.add_apply]
      rw [integral_add (f.integrable _) (f'.integrable _),
        integral_add (f.integrable _) (f'.integrable _), h1, h2]
    | smul c f hf h1 =>
      simp only [BoundedContinuousFunction.coe_smul, smul_eq_mul]
      rw [integral_const_mul, integral_const_mul, h1]

theorem pair_moment (C : Cited) (hβ : 0 < β) (hμ : IsParisiMeasure β μ) {Q : Level}
    (hQ : IsGreatest (μ : Measure Level).support Q) (hI : Identities β μ P₁ P₂ G Y G')
    (hr : ∀ᵐ z ∂sampled (P₁.prod P₂) G', ∀ i, ‖z.2 i‖ ^ 2 = Q) {p : ℝ → Measure (ℝ × ℝ)}
    (hp : IsFieldLaw β μ Q p) (a b : ℕ) {F : Arr → ℝ} (hF : boundedBorel F) :
    ∫ z, F (arrOf z.2) * (mag Y z 0 ^ a * mag Y z 1 ^ b) ∂sampled (P₁.prod P₂) G' =
      ∫ z, F (arrOf z.2) * ∫ x, Real.tanh x.1 ^ a * Real.tanh x.2 ^ b
        ∂p (inner ℝ (z.2 0) (z.2 1)) ∂sampled (P₁.prod P₂) G' := by
  rcases Nat.eq_zero_or_pos (max a b) with h0 | hk
  · have ha : a = 0 := Nat.le_zero.mp ((le_max_left a b).trans h0.le)
    have hb : b = 0 := Nat.le_zero.mp ((le_max_right a b).trans h0.le)
    subst ha; subst hb
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have := hp.2.1 (inner ℝ (z.2 0) (z.2 1))
    simp
  set k := max a b with hkdef
  let γ : Bool × Fin k → Bool := Prod.fst
  have hcard : ∀ (b' : Bool) (T : Finset (Bool × Fin k)) (m : ℕ) (hm : m ≤ k),
      (∀ x, x ∈ T ↔ x.1 = b' ∧ (x.2 : ℕ) < m) → T.card = m := fun b' T m hm hT => by
    have h1 : T = (Finset.univ : Finset (Fin m)).image fun i => (b', Fin.castLE hm i) := by
      ext x
      rw [hT]
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h2, h3⟩
        exact ⟨⟨x.2, h3⟩, Prod.ext h2.symm (Fin.ext rfl)⟩
      · rintro ⟨i, rfl⟩
        exact ⟨rfl, i.2⟩
    rw [h1, Finset.card_image_of_injective _ fun i i' h => by
      have h2 := congrArg (fun x : Bool × Fin k => (x.2 : ℕ)) h
      exact Fin.ext h2, Finset.card_univ, Fintype.card_fin]
  have hγ : Groups γ k := by
    refine ⟨hk, hcard false _ k le_rfl fun x => ?_, Or.inl (hcard true _ k le_rfl fun x => ?_)⟩
    · simp [γ]
    · simp [γ]
  let A : Finset (Bool × Fin k) :=
    Finset.univ.filter fun x => (x.2 : ℕ) < if x.1 then b else a
  have hAf : (A.filter fun x => γ x = false).card = a := hcard false _ a (le_max_left _ _) fun x => by
    simp only [A, γ, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; rw [h2] at h1; exact ⟨h2, by simpa using h1⟩
    · rintro ⟨h1, h2⟩; rw [h1]; exact ⟨by simpa using h2, rfl⟩
  have hAt : (A.filter fun x => γ x = true).card = b := hcard true _ b (le_max_right _ _) fun x => by
    simp only [A, γ, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; rw [h2] at h1; exact ⟨h2, by simpa using h1⟩
    · rintro ⟨h1, h2⟩; rw [h1]; exact ⟨by simpa using h2, rfl⟩
  have hA : A.Nonempty := by
    rcases le_total a b with h | h
    · refine ⟨(true, ⟨0, hk⟩), ?_⟩
      have : 0 < b := by rw [hkdef, max_eq_right h] at hk; exact hk
      simpa [A] using this
    · refine ⟨(false, ⟨0, hk⟩), ?_⟩
      have : 0 < a := by rw [hkdef, max_eq_left h] at hk; exact hk
      simpa [A] using this
  obtain ⟨c, hc, hcoef⟩ := C.replicaCoefficient β hβ μ hμ (Bool × Fin k) γ k hγ A hA
  have hE : ∀ᵐ z ∂sampled (P₁.prod P₂) G', ‖z.2 0‖ = ‖z.2 1‖ := by
    filter_upwards [hr] with z hz
    have h1 := (hz 0).trans (hz 1).symm
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1
  have h1 := power_moment hI γ hγ hA hc (fun r s hr' hs => by
    obtain ⟨Ω, m, P, hP, W, X, hX⟩ := exists_paths C hβ μ γ (abs_nonneg r) hr' hs
    exact ⟨Ω, m, P, hP, W, X, hX, (hcoef r s hr' hs Ω P W X hX).1⟩) (Or.inr hE) hF
  -- the product over the two groups
  have h2 : ∀ z : (Ω₁ × Ω₂) × (ℕ → Hil), ∏ x ∈ A, mag Y z (if γ x then 1 else 0) =
      mag Y z 0 ^ a * mag Y z 1 ^ b := fun z => by
    rw [← Finset.prod_filter_mul_prod_filter_not A fun x => γ x = false]
    congr 1
    · rw [Finset.prod_congr rfl fun x hx => by
        rw [show γ x = false from (Finset.mem_filter.mp hx).2], Finset.prod_const, hAf]
      simp
    · have h3 : (A.filter fun x => ¬ γ x = false) = A.filter fun x => γ x = true :=
        Finset.filter_congr fun x _ => by simp
      rw [h3, Finset.prod_congr rfl fun x hx => by
        rw [show γ x = true from (Finset.mem_filter.mp hx).2], Finset.prod_const, hAt]
      simp
  simp only [h2] at h1
  rw [h1]
  refine integral_congr_ae (hr.mono fun z hz => ?_)
  beta_reduce
  congr 1
  set r := (inner ℝ (z.2 0) (z.2 1) : ℝ) with hrdef
  have hrQ : |r| ≤ Q := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    nlinarith [sq_nonneg (‖z.2 0‖ - ‖z.2 1‖), hz 0, hz 1]
  have hpar : par γ z = (r, (Q : ℝ)) := by
    have h3 : ¬ ∀ x, γ x = false := fun h => by
      have := h (true, ⟨0, hk⟩); simp [γ] at this
    simp only [par, h3, ite_false, hz 0]
    rfl
  obtain ⟨Ω, _, P, _, W, X, hX⟩ := exists_paths C hβ μ γ (abs_nonneg r) hrQ Q.2.2
  have h3 := (hcoef r Q hrQ Q.2.2 Ω P W X hX).2
  have h4 := pair_coef C hβ Q.2.2 hp (γ := γ) (a₀ := (false, ⟨0, hk⟩)) (a₁ := (true, ⟨0, hk⟩))
    rfl rfl hrQ hX A
  rw [hAf, hAt] at h4
  have h5 : ∀ x, slopeU β μ Q x = Real.tanh x := fun x =>
    (((C.scalarIdentities β hβ μ hμ Q hQ).1 Q le_rfl Q.2.2).2 x).2
  simp only [h5] at h3
  rw [hpar, ← h3, h4]

theorem pair_field (C : Cited) (hβ : 0 < β) (hμ : IsParisiMeasure β μ) {Q : Level}
    (hQ : IsGreatest (μ : Measure Level).support Q) (hI : Identities β μ P₁ P₂ G Y G')
    (hr : ∀ᵐ z ∂sampled (P₁.prod P₂) G', ∀ i, ‖z.2 i‖ ^ 2 = Q) {p : ℝ → Measure (ℝ × ℝ)}
    (hp : IsFieldLaw β μ Q p) {i j : ℕ} (hij : i ≠ j) {F : (Pair → ℝ) → ℝ} {ψ : ℝ × ℝ → ℝ}
    (hF : boundedBorel F) (hψ : boundedBorel ψ) :
    ∫ z, F (fun a => gram z.2 a.1.1 a.1.2) * ψ (Y z.1.2 (z.2 i), Y z.1.2 (z.2 j))
        ∂sampled (P₁.prod P₂) G' =
      ∫ z, F (fun a => gram z.2 a.1.1 a.1.2) * ∫ w, ψ w ∂p (gram z.2 i j)
        ∂sampled (P₁.prod P₂) G' := by
  have hcv := hI.toCavity
  have hprob := Sph.sampled_prob (P := P₁.prod P₂) hcv.measG'
  set S := sampled (P₁.prod P₂) G' with hS
  have hball := cavity_ball hcv
  have harr : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => arrOf z.2 :=
    measurable_arrOf.comp measurable_snd
  have hcoor : ∀ l, Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => z.2 l := fun l =>
    (measurable_pi_apply l).comp measurable_snd
  have hYl : ∀ l, Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => Y z.1.2 (z.2 l) := fun l =>
    hcv.field.meas.comp ((measurable_snd.comp measurable_fst).prodMk (hcoor l))
  let y : (Ω₁ × Ω₂) × (ℕ → Hil) → ℝ × ℝ := fun z => (Y z.1.2 (z.2 0), Y z.1.2 (z.2 1))
  have hy : Measurable y := (hYl 0).prodMk (hYl 1)
  let ρ : (Ω₁ × Ω₂) × (ℕ → Hil) → ℝ := fun z => inner ℝ (z.2 0) (z.2 1)
  have hρ : Measurable ρ := (hcoor 0).inner (hcoor 1)
  let κ : Kernel ((Ω₁ × Ω₂) × (ℕ → Hil)) (ℝ × ℝ) := ⟨fun z => p (ρ z), hp.1.comp hρ⟩
  have hκ : IsMarkovKernel κ := ⟨fun z => hp.2.1 _⟩
  have hκm : ∀ {φ : ℝ × ℝ → ℝ}, Measurable φ → Measurable fun z => ∫ w, φ w ∂p (ρ z) := fun hφ =>
    (hφ.stronglyMeasurable.integral_kernel (κ := κ)).measurable
  have hκb : ∀ {φ : ℝ × ℝ → ℝ} {b : ℝ}, (∀ x, |φ x| ≤ b) → ∀ z, |∫ w, φ w ∂p (ρ z)| ≤ b :=
    fun {φ b} hb z => by
      have := hp.2.1 (ρ z)
      have h1 := norm_integral_le_of_norm_le_const (μ := p (ρ z)) (f := φ) (C := b)
        (Eventually.of_forall hb)
      rwa [probReal_univ, mul_one] at h1
  -- the labels 0 and 1, nonnegative functions of the array
  have hnonneg : ∀ (H : Arr → ℝ) (B : ℝ), Measurable H → (∀ r, 0 ≤ H r ∧ H r ≤ B) →
      ∀ φ : ℝ × ℝ → ℝ, boundedBorel φ → ∫ z, H (arrOf z.2) * φ (y z) ∂S =
        ∫ z, H (arrOf z.2) * ∫ w, φ w ∂p (ρ z) ∂S := fun H B hHm hHB => by
    have hHz : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => H (arrOf z.2) := hHm.comp harr
    have hHi : Integrable (fun z => H (arrOf z.2)) S :=
      Integrable.of_bound hHz.aestronglyMeasurable B (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hHB _).1]; exact (hHB _).2)
    let D : Measure ((Ω₁ × Ω₂) × (ℕ → Hil)) := S.withDensity fun z => ENNReal.ofReal (H (arrOf z.2))
    have hD : IsFiniteMeasure D := isFiniteMeasure_withDensity_ofReal hHi.2
    have hDi : ∀ g : (Ω₁ × Ω₂) × (ℕ → Hil) → ℝ, ∫ z, g z ∂D = ∫ z, H (arrOf z.2) * g z ∂S := fun g => by
      rw [integral_withDensity_eq_integral_toReal_smul hHz.ennreal_ofReal
        (Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [smul_eq_mul, ENNReal.toReal_ofReal (hHB _).1]
    let ν₁ : Measure (ℝ × ℝ) := D.map y
    let ν₂ : Measure (ℝ × ℝ) := κ ∘ₘ D
    have hν₁ : IsFiniteMeasure ν₁ := Measure.isFiniteMeasure_map _ _
    have hν₂ : IsFiniteMeasure ν₂ := inferInstance
    have h1 : ∀ φ : ℝ × ℝ → ℝ, Measurable φ → ∫ x, φ x ∂ν₁ = ∫ z, H (arrOf z.2) * φ (y z) ∂S :=
      fun φ hφ => (integral_map hy.aemeasurable hφ.aestronglyMeasurable).trans (hDi _)
    have h2 : ∀ φ : ℝ × ℝ → ℝ, boundedBorel φ →
        ∫ x, φ x ∂ν₂ = ∫ z, H (arrOf z.2) * ∫ w, φ w ∂p (ρ z) ∂S := fun φ hφ => by
      obtain ⟨b, hb⟩ := hφ.2
      have h3 : (κ ∘ₖ Kernel.const Unit D) () = κ ∘ₘ D := by
        rw [Kernel.comp_apply, Kernel.const_apply]
      have h4 := Kernel.integral_comp (κ := Kernel.const Unit D) (η := κ) (a := ()) (f := φ) (by
        rw [h3]
        exact Integrable.of_bound hφ.1.aestronglyMeasurable b (Eventually.of_forall hb))
      rw [h3, Kernel.const_apply] at h4
      exact h4.trans (hDi _)
    have h5 : ν₁ = ν₂ := by
      refine tanh_determine fun a b => ?_
      have h6 : boundedBorel fun x : ℝ × ℝ => Real.tanh x.1 ^ a * Real.tanh x.2 ^ b :=
        ⟨(tt a b).continuous.measurable, 1, fun x => by
          rw [abs_mul]
          exact (mul_le_mul (abs_tanh_pow_le _ _) (abs_tanh_pow_le _ _) (abs_nonneg _)
            zero_le_one).trans (one_mul 1).le⟩
      rw [h1 _ h6.1, h2 _ h6]
      exact pair_moment C hβ hμ hQ hI hr hp a b ⟨hHm, B, fun r => by
        rw [abs_of_nonneg (hHB r).1]; exact (hHB r).2⟩
    intro φ hφ
    rw [← h1 φ hφ.1, ← h2 φ hφ, h5]
  -- signed functions of the array
  have hsigned : ∀ H : Arr → ℝ, boundedBorel H → ∀ φ : ℝ × ℝ → ℝ, boundedBorel φ →
      ∫ z, H (arrOf z.2) * φ (y z) ∂S = ∫ z, H (arrOf z.2) * ∫ w, φ w ∂p (ρ z) ∂S :=
    fun H hH φ hφ => by
      obtain ⟨B, hB⟩ := hH.2
      obtain ⟨b, hb⟩ := hφ.2
      have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB fun _ => ⟨0, by norm_num, by norm_num⟩)
      have h1 := hnonneg (fun r => H r + B) (2 * B) (hH.1.add_const B) (fun r => by
        have := abs_le.mp (hB r); constructor <;> linarith [this.1, this.2]) φ hφ
      have h2 := hnonneg (fun _ => B) B measurable_const (fun r => ⟨hB0, le_rfl⟩) φ hφ
      have hHi : Integrable (fun z => H (arrOf z.2)) S :=
        Integrable.of_bound (hH.1.comp harr).aestronglyMeasurable B (Eventually.of_forall fun z => hB _)
      have hg : ∀ {g : (Ω₁ × Ω₂) × (ℕ → Hil) → ℝ}, Measurable g → (∀ z, |g z| ≤ b) →
          ∫ z, (H (arrOf z.2) + B) * g z ∂S = ∫ z, H (arrOf z.2) * g z ∂S + ∫ z, B * g z ∂S :=
        fun {g} hgm hgb => by
          have hgi : Integrable g S := Integrable.of_bound hgm.aestronglyMeasurable b
            (Eventually.of_forall hgb)
          rw [← integral_add (hHi.mul_bdd hgm.aestronglyMeasurable (Eventually.of_forall hgb))
            (hgi.const_mul B)]
          exact integral_congr_ae (Eventually.of_forall fun z => by ring)
      rw [hg (g := fun z => φ (y z)) (hφ.1.comp hy) fun z => hb _,
        hg (g := fun z => ∫ w, φ w ∂p (ρ z)) (hκm hφ.1) (hκb hb), h2] at h1
      exact add_right_cancel h1
  -- a permutation which moves the two labels to the front
  obtain ⟨π, hπi, hπj⟩ : ∃ π : Equiv.Perm ℕ, π i = 0 ∧ π j = 1 := by
    let σ := Equiv.swap i 0
    have h1 : σ i = 0 := Equiv.swap_apply_left _ _
    have h2 : σ j ≠ 0 := fun h => hij (σ.injective (h1.trans h.symm))
    refine ⟨σ.trans (Equiv.swap (σ j) 1), ?_, ?_⟩
    · rw [Equiv.trans_apply, h1, Equiv.swap_apply_of_ne_of_ne h2.symm (by norm_num)]
    · rw [Equiv.trans_apply, Equiv.swap_apply_left]
  have hperm := Sph.sampled_perm (P := P₁.prod P₂) hcv.measG' π
  have hτ : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => (z.1, fun l => z.2 (π l)) :=
    measurable_fst.prodMk (Measurable.of_eval fun l => hcoor _)
  have hmove : ∀ g : (Ω₁ × Ω₂) × (ℕ → Hil) → ℝ, Measurable g →
      ∫ z, g z ∂S = ∫ z, g (z.1, fun l => z.2 (π l)) ∂S := fun g hg => by
    conv_lhs => rw [hS, ← hperm]
    exact integral_map hτ.aemeasurable hg.aestronglyMeasurable
  have hgrm : ∀ a b : ℕ, Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => gram z.2 a b := fun a b =>
    (hcoor a).inner (hcoor b)
  have hFz : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => F fun a => gram z.2 a.1.1 a.1.2 :=
    hF.1.comp (Measurable.of_eval fun a => hgrm _ _)
  -- the entries of the moved samples as a function of the array
  let H : Arr → ℝ := fun r => F fun a => entry r (π a.1.1) (π a.1.2)
  have hH : boundedBorel H := ⟨hF.1.comp (Measurable.of_eval fun a =>
    (continuous_entry _ _).measurable), hF.2.choose, fun r => hF.2.choose_spec _⟩
  have hHe : ∀ᵐ z ∂S, (F fun a => gram (fun l => z.2 (π l)) a.1.1 a.1.2) = H (arrOf z.2) := by
    filter_upwards [hball] with z hz
    refine congrArg F (funext fun a => ?_)
    have hne : π a.1.1 ≠ π a.1.2 := fun h => a.2.ne (π.injective h)
    unfold entry gram
    rcases lt_or_gt_of_ne hne with h | h
    · rw [dite_eq_left h, arrOf_apply hz]
    · rw [dite_eq_right h.not_gt, dite_eq_left h, arrOf_apply hz, real_inner_comm]
  have hψz : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) =>
      ψ (Y z.1.2 (z.2 i), Y z.1.2 (z.2 j)) := hψ.1.comp ((hYl i).prodMk (hYl j))
  have hpz : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => ∫ w, ψ w ∂p (gram z.2 i j) := by
    let κ' : Kernel ((Ω₁ × Ω₂) × (ℕ → Hil)) (ℝ × ℝ) := ⟨fun z => p (gram z.2 i j), hp.1.comp (hgrm i j)⟩
    have hκ' : IsMarkovKernel κ' := ⟨fun z => hp.2.1 _⟩
    exact (hψ.1.stronglyMeasurable.integral_kernel (κ := κ')).measurable
  rw [hmove (fun z => (F fun a => gram z.2 a.1.1 a.1.2) *
      ψ (Y z.1.2 (z.2 i), Y z.1.2 (z.2 j))) (hFz.mul hψz),
    hmove (fun z => (F fun a => gram z.2 a.1.1 a.1.2) * ∫ w, ψ w ∂p (gram z.2 i j)) (hFz.mul hpz)]
  have e1 : ∫ z, (F fun a => gram (fun l => z.2 (π l)) a.1.1 a.1.2) *
      ψ (Y z.1.2 (z.2 (π i)), Y z.1.2 (z.2 (π j))) ∂S = ∫ z, H (arrOf z.2) * ψ (y z) ∂S :=
    integral_congr_ae (hHe.mono fun z h => by simp only [h, hπi, hπj, y])
  have e2 : ∫ z, (F fun a => gram (fun l => z.2 (π l)) a.1.1 a.1.2) *
      ∫ w, ψ w ∂p (gram (fun l => z.2 (π l)) i j) ∂S =
        ∫ z, H (arrOf z.2) * ∫ w, ψ w ∂p (ρ z) ∂S :=
    integral_congr_ae (hHe.mono fun z h => by
      change (F fun a => gram (fun l => z.2 (π l)) a.1.1 a.1.2) * _ = _
      rw [h]
      simp only [gram, hπi, hπj, ρ])
  exact e1.trans ((hsigned H hH ψ hψ).trans e2.symm)

end SpinGlass.Cav
