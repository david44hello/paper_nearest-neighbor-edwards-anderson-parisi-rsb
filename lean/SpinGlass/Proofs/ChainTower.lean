-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.ChainCond

/-! Conditional expectations on coordinate prefixes. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass.Chain
variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] (X : Chain ι σ)
variable {b b' : Fn ι σ} {i j : ℕ}

private def swapFun (i : ℕ) : ι ⊕ ι → ι ⊕ ι
  | Sum.inl α => if X.lev α ≤ i then Sum.inl α else Sum.inr α
  | Sum.inr α => if X.lev α ≤ i then Sum.inr α else Sum.inl α

private lemma swapFun_invol (i : ℕ) (x : ι ⊕ ι) : X.swapFun i (X.swapFun i x) = x := by
  cases x with
  | inl α => by_cases h : X.lev α ≤ i <;> simp [swapFun, h]
  | inr α => by_cases h : X.lev α ≤ i <;> simp [swapFun, h]

private def swapIndex (i : ℕ) : (ι ⊕ ι) ≃ (ι ⊕ ι) where
  toFun := X.swapFun i
  invFun := X.swapFun i
  left_inv := X.swapFun_invol i
  right_inv := X.swapFun_invol i

private lemma swapIndex_invol (i : ℕ) (x : ι ⊕ ι) : X.swapIndex i (X.swapIndex i x) = x :=
  X.swapFun_invol i x

private def swapMeasEquiv (i : ℕ) : ((ι → ℝ) × (ι → ℝ)) ≃ᵐ ((ι → ℝ) × (ι → ℝ)) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι => ℝ)).symm.trans
    ((MeasurableEquiv.piCongrLeft (fun _ : ι ⊕ ι => ℝ) (X.swapIndex i)).trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι => ℝ)))

private lemma swapMeasEquiv_fst (i : ℕ) (p : (ι → ℝ) × (ι → ℝ)) :
    (X.swapMeasEquiv i p).1 = X.splice i p.1 p.2 := by
  rcases p with ⟨y, z⟩
  ext α
  have hpi : ∀ (f : ι ⊕ ι → ℝ) (x : ι ⊕ ι),
      MeasurableEquiv.piCongrLeft (fun _ : ι ⊕ ι => ℝ) (X.swapIndex i) f x =
        f (X.swapIndex i x) := by
    intro f x
    have h : MeasurableEquiv.piCongrLeft (fun _ : ι ⊕ ι => ℝ) (X.swapIndex i) f
        (X.swapIndex i (X.swapIndex i x)) = f (X.swapIndex i x) :=
      congr_fun ((MeasurableEquiv.piCongrLeft (fun _ : ι ⊕ ι => ℝ)
        (X.swapIndex i)).symm_apply_apply f) (X.swapIndex i x)
    rwa [X.swapIndex_invol i x] at h
  change (MeasurableEquiv.piCongrLeft (fun _ : ι ⊕ ι => ℝ) (X.swapIndex i)
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι => ℝ)).symm (y, z))) (Sum.inl α) =
    X.splice i y z α
  rw [hpi]
  by_cases h : X.lev α ≤ i
  · have h1 : X.swapIndex i (Sum.inl α) = Sum.inl α := by simp [swapIndex, swapFun, h]
    rw [h1]
    simp only [splice, if_pos h]
    rfl
  · have h1 : X.swapIndex i (Sum.inl α) = Sum.inr α := by simp [swapIndex, swapFun, h]
    rw [h1]
    simp only [splice, if_neg h]
    rfl

private lemma measurePreserving_swap (i : ℕ) :
    MeasurePreserving (X.swapMeasEquiv i) ((stdG ι).prod (stdG ι)) ((stdG ι).prod (stdG ι)) := by
  have h1 : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι => ℝ))
      (stdG (ι ⊕ ι)) ((stdG ι).prod (stdG ι)) :=
    measurePreserving_sumPiEquivProdPi (fun _ : ι ⊕ ι => gaussianReal 0 1)
  have h2 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : ι ⊕ ι => ℝ) (X.swapIndex i))
      (stdG (ι ⊕ ι)) (stdG (ι ⊕ ι)) :=
    measurePreserving_piCongrLeft (fun _ : ι ⊕ ι => gaussianReal 0 1) (X.swapIndex i)
  exact h1.comp (h2.comp (h1.symm (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι => ℝ))))

private lemma integrable_fst {f : (ι → ℝ) → ℝ} (hf : Integrable f (stdG ι)) :
    Integrable (fun p : (ι → ℝ) × (ι → ℝ) => f p.1) ((stdG ι).prod (stdG ι)) := by
  have hmap : Measure.map Prod.fst ((stdG ι).prod (stdG ι)) = stdG ι := by
    ext s hs
    rw [Measure.map_apply measurable_fst hs]
    have hpre : (Prod.fst : (ι → ℝ) × (ι → ℝ) → ι → ℝ) ⁻¹' s = s ×ˢ (Set.univ : Set (ι → ℝ)) := by
      ext p; simp
    rw [hpre, Measure.prod_prod, measure_univ, mul_one]
  have hF : Integrable f (Measure.map Prod.fst ((stdG ι).prod (stdG ι))) := by
    rw [hmap]
    exact hf
  exact (integrable_map_measure hF.aestronglyMeasurable measurable_fst.aemeasurable).mp hF

private lemma integrable_splice {f : (ι → ℝ) → ℝ} (hf : Integrable f (stdG ι)) (i : ℕ) :
    Integrable (fun p : (ι → ℝ) × (ι → ℝ) => f (X.splice i p.1 p.2))
      ((stdG ι).prod (stdG ι)) := by
  have hf1 : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => f p.1) ((stdG ι).prod (stdG ι)) :=
    integrable_fst hf
  have hswap := X.measurePreserving_swap i
  have hF : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => f p.1)
      (Measure.map (X.swapMeasEquiv i) ((stdG ι).prod (stdG ι))) := by
    rw [hswap.map_eq]
    exact hf1
  have hcomp : Integrable ((fun p : (ι → ℝ) × (ι → ℝ) => f p.1) ∘ X.swapMeasEquiv i)
      ((stdG ι).prod (stdG ι)) :=
    (integrable_map_measure hF.aestronglyMeasurable hswap.measurable.aemeasurable).mp hF
  have heq : ((fun p : (ι → ℝ) × (ι → ℝ) => f p.1) ∘ X.swapMeasEquiv i) =
      fun p : (ι → ℝ) × (ι → ℝ) => f (X.splice i p.1 p.2) :=
    funext fun p => by simp only [Function.comp_apply, X.swapMeasEquiv_fst]
  rwa [heq] at hcomp

private lemma integrable_integral_splice {f : (ι → ℝ) → ℝ} (hf : Integrable f (stdG ι)) (i : ℕ) :
    Integrable (fun y => ∫ z, f (X.splice i y z) ∂stdG ι) (stdG ι) :=
  (X.integrable_splice hf i).integral_prod_left

private lemma integral_splice {f : (ι → ℝ) → ℝ} (hf : Integrable f (stdG ι)) (i : ℕ) :
    (∫ y, ∫ z, f (X.splice i y z) ∂stdG ι ∂stdG ι) = ∫ y, f y ∂stdG ι := by
  have hf1 : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => f p.1) ((stdG ι).prod (stdG ι)) :=
    integrable_fst hf
  have hswap := X.measurePreserving_swap i
  have hF : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => f p.1)
      (Measure.map (X.swapMeasEquiv i) ((stdG ι).prod (stdG ι))) := by
    rw [hswap.map_eq]
    exact hf1
  calc (∫ y, ∫ z, f (X.splice i y z) ∂stdG ι ∂stdG ι)
      = ∫ p : (ι → ℝ) × (ι → ℝ), f (X.splice i p.1 p.2) ∂((stdG ι).prod (stdG ι)) :=
        (integral_prod _ (X.integrable_splice hf i)).symm
    _ = ∫ p : (ι → ℝ) × (ι → ℝ), f (X.swapMeasEquiv i p).1 ∂((stdG ι).prod (stdG ι)) := by
        simp only [X.swapMeasEquiv_fst]
    _ = ∫ p : (ι → ℝ) × (ι → ℝ), f p.1 ∂Measure.map (X.swapMeasEquiv i) ((stdG ι).prod (stdG ι)) :=
        (integral_map hswap.measurable.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ p : (ι → ℝ) × (ι → ℝ), f p.1 ∂((stdG ι).prod (stdG ι)) := by
        rw [hswap.map_eq]
    _ = ∫ y, ∫ _ : ι → ℝ, f y ∂stdG ι ∂stdG ι :=
        integral_prod _ hf1
    _ = ∫ y, f y ∂stdG ι := by
        simp [integral_const, Measure.real]

private lemma tame_comp_splice {f : (ι → ℝ) → ℝ} (hf : Tame f) (i : ℕ) (y : ι → ℝ) :
    Tame (fun z => f (X.splice i y z)) := by
  have heq : (fun z => f (X.splice i y z)) =
      fun z => f (affine (fun β α => if β = α then (if X.lev α ≤ i then (0 : ℝ) else 1) else 0)
        (fun α => if X.lev α ≤ i then y α else 0) z) := by
    ext z
    congr 1
    ext α
    have hsum : (∑ β : ι, (if β = α then (if X.lev α ≤ i then (0 : ℝ) else 1) else 0) * z β) =
        (if X.lev α ≤ i then (0 : ℝ) else 1) * z α := by
      rw [Finset.sum_eq_single α]
      · simp
      · intro β _ hβα; simp [hβα]
      · intro h; exact absurd (Finset.mem_univ α) h
    simp only [splice, affine, hsum]
    by_cases h : X.lev α ≤ i <;> simp [h]
  rw [heq]
  exact hf.comp_affine _ _

private lemma splice_splice (hij : i ≤ j) (y z w : ι → ℝ) :
    X.splice i y (X.splice j z w) = X.splice j (X.splice i y z) w := by
  ext α
  simp only [splice]
  by_cases h1 : X.lev α ≤ i
  · simp [h1, le_trans h1 hij]
  · by_cases h2 : X.lev α ≤ j <;> simp [h1, h2]

private lemma E_prefix_mul (_hi : i < X.L) {h : (ι → ℝ) → ℝ} (ht : Tame h)
    (hpre : ∀ y z, (∀ α, X.lev α ≤ i → y α = z α) → h y = h z)
    (hb' : TameS b') :
    X.E (fun s y => h y * b' s y) = ∫ y, Real.exp (X.g i y) * (h y * X.cond i b' y) ∂stdG ι := by
  have hf : ∀ s : σ, Integrable (fun y => Real.exp (X.J s y) * (h y * b' s y)) (stdG ι) :=
    fun s => X.integrable_E (fun s => ht.mul (hb' s)) s
  have h_eq : ∀ s y,
      (∫ z, Real.exp (X.J s (X.splice i y z)) *
        (h (X.splice i y z) * b' s (X.splice i y z)) ∂stdG ι) =
      h y * ∫ z, Real.exp (X.J s (X.splice i y z)) * b' s (X.splice i y z) ∂stdG ι := by
    intro s y
    have hpt : ∀ z,
        Real.exp (X.J s (X.splice i y z)) *
          (h (X.splice i y z) * b' s (X.splice i y z)) =
        h y * (Real.exp (X.J s (X.splice i y z)) * b' s (X.splice i y z)) := by
      intro z
      have hh : h (X.splice i y z) = h y := hpre _ _ fun α hα => by simp [splice, hα]
      rw [hh]
      ring
    simp_rw [hpt]
    exact integral_const_mul _ _
  have h_int : ∀ s : σ,
      Integrable (fun y => h y *
        ∫ z, Real.exp (X.J s (X.splice i y z)) * b' s (X.splice i y z) ∂stdG ι) (stdG ι) :=
    fun s => (X.integrable_integral_splice (hf s) i).congr (Filter.Eventually.of_forall (h_eq s))
  calc X.E (fun s y => h y * b' s y)
      = ∑ s : σ, ∫ y, ∫ z, Real.exp (X.J s (X.splice i y z)) *
          (h (X.splice i y z) * b' s (X.splice i y z)) ∂stdG ι ∂stdG ι :=
        Finset.sum_congr rfl fun s _ => (X.integral_splice (hf s) i).symm
    _ = ∑ s : σ, ∫ y, h y *
          ∫ z, Real.exp (X.J s (X.splice i y z)) * b' s (X.splice i y z) ∂stdG ι ∂stdG ι :=
        Finset.sum_congr rfl fun s _ =>
          integral_congr_ae (Filter.Eventually.of_forall (h_eq s))
    _ = ∫ y, ∑ s : σ, h y *
          ∫ z, Real.exp (X.J s (X.splice i y z)) * b' s (X.splice i y z) ∂stdG ι ∂stdG ι :=
        (integral_finset_sum Finset.univ fun s _ => h_int s).symm
    _ = ∫ y, Real.exp (X.g i y) * (h y * X.cond i b' y) ∂stdG ι := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        dsimp only
        rw [← Finset.mul_sum]
        unfold cond
        have hexp : Real.exp (X.g i y) * Real.exp (-X.g i y) = 1 := by
          rw [← Real.exp_add]; simp
        calc h y * ∑ s : σ, ∫ z, Real.exp (X.J s (X.splice i y z)) * b' s (X.splice i y z) ∂stdG ι
            = (Real.exp (X.g i y) * Real.exp (-X.g i y)) *
                (h y * ∑ s : σ, ∫ z, Real.exp (X.J s (X.splice i y z)) *
                  b' s (X.splice i y z) ∂stdG ι) := by rw [hexp, one_mul]
          _ = Real.exp (X.g i y) * (h y * (Real.exp (-X.g i y) *
                ∑ s : σ, ∫ z, Real.exp (X.J s (X.splice i y z)) *
                  b' s (X.splice i y z) ∂stdG ι)) := by ring

theorem cond_cond (hij : i ≤ j) (hj : j < X.L) (hb : TameS b) (y : ι → ℝ) :
    X.cond i (fun _ => X.cond j b) y = X.cond i b y := by
  change Real.exp (-X.g i y) *
      ∑ s, ∫ z, Real.exp (X.J s (X.splice i y z)) * X.cond j b (X.splice i y z) ∂stdG ι =
    Real.exp (-X.g i y) *
      ∑ s, ∫ z, Real.exp (X.J s (X.splice i y z)) * b s (X.splice i y z) ∂stdG ι
  congr 1
  have hL : ∀ s : σ,
      Integrable (fun z => Real.exp (X.J s (X.splice i y z)) * X.cond j b (X.splice i y z))
        (stdG ι) := fun s =>
    (X.tame_comp_splice (((X.mild_J s).exp_tame).mul (X.cond_tame hj hb)) i y).integrable
  have hR : ∀ s : σ,
      Integrable (fun z => Real.exp (X.J s (X.splice i y z)) * b s (X.splice i y z))
        (stdG ι) := fun s =>
    (X.tame_comp_splice (((X.mild_J s).exp_tame).mul (hb s)) i y).integrable
  have hL_eq : ∀ s z,
      (∫ w, Real.exp (X.J s (X.splice i y (X.splice j z w))) *
        X.cond j b (X.splice i y (X.splice j z w)) ∂stdG ι) =
      X.cond j b (X.splice i y z) *
        ∫ w, Real.exp (X.J s (X.splice j (X.splice i y z) w)) ∂stdG ι := by
    intro s z
    have hpt : ∀ w,
        Real.exp (X.J s (X.splice i y (X.splice j z w))) *
          X.cond j b (X.splice i y (X.splice j z w)) =
        X.cond j b (X.splice i y z) *
          Real.exp (X.J s (X.splice j (X.splice i y z) w)) := by
      intro w
      rw [X.splice_splice hij, mul_comm]
      congr 1
      exact X.cond_prefix hj b _ _ fun α hα => by simp [splice, hα]
    simp_rw [hpt]
    exact integral_const_mul _ _
  have hL_int : ∀ s : σ,
      Integrable (fun z => X.cond j b (X.splice i y z) *
        ∫ w, Real.exp (X.J s (X.splice j (X.splice i y z) w)) ∂stdG ι) (stdG ι) :=
    fun s => (X.integrable_integral_splice (hL s) j).congr (Filter.Eventually.of_forall (hL_eq s))
  have hR_int : ∀ s : σ,
      Integrable (fun z => ∫ w, Real.exp (X.J s (X.splice j (X.splice i y z) w)) *
        b s (X.splice j (X.splice i y z) w) ∂stdG ι) (stdG ι) := by
    intro s
    refine (X.integrable_integral_splice (hR s) j).congr (Filter.Eventually.of_forall fun z => ?_)
    simp_rw [X.splice_splice hij]
  calc ∑ s : σ, ∫ z, Real.exp (X.J s (X.splice i y z)) * X.cond j b (X.splice i y z) ∂stdG ι
      = ∑ s : σ, ∫ z, ∫ w, Real.exp (X.J s (X.splice i y (X.splice j z w))) *
          X.cond j b (X.splice i y (X.splice j z w)) ∂stdG ι ∂stdG ι :=
        Finset.sum_congr rfl fun s _ => (X.integral_splice (hL s) j).symm
    _ = ∑ s : σ, ∫ z, X.cond j b (X.splice i y z) *
          ∫ w, Real.exp (X.J s (X.splice j (X.splice i y z) w)) ∂stdG ι ∂stdG ι :=
        Finset.sum_congr rfl fun s _ =>
          integral_congr_ae (Filter.Eventually.of_forall (hL_eq s))
    _ = ∫ z, ∑ s : σ, X.cond j b (X.splice i y z) *
          ∫ w, Real.exp (X.J s (X.splice j (X.splice i y z) w)) ∂stdG ι ∂stdG ι :=
        (integral_finset_sum Finset.univ fun s _ => hL_int s).symm
    _ = ∫ z, ∑ s : σ, ∫ w, Real.exp (X.J s (X.splice j (X.splice i y z) w)) *
          b s (X.splice j (X.splice i y z) w) ∂stdG ι ∂stdG ι := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        dsimp only
        rw [← Finset.mul_sum]
        have hmarg : (∑ s : σ, ∫ w, Real.exp (X.J s (X.splice j (X.splice i y z) w)) ∂stdG ι) =
            Real.exp (X.g j (X.splice i y z)) :=
          (X.marginal j hj (X.splice i y z)).symm
        rw [hmarg]
        unfold cond
        have hexp : Real.exp (-X.g j (X.splice i y z)) * Real.exp (X.g j (X.splice i y z)) = 1 := by
          rw [← Real.exp_add]; simp
        rw [mul_right_comm, hexp, one_mul]
    _ = ∑ s : σ, ∫ z, ∫ w, Real.exp (X.J s (X.splice j (X.splice i y z) w)) *
          b s (X.splice j (X.splice i y z) w) ∂stdG ι ∂stdG ι :=
        integral_finset_sum Finset.univ fun s _ => hR_int s
    _ = ∑ s : σ, ∫ z, ∫ w, Real.exp (X.J s (X.splice i y (X.splice j z w))) *
          b s (X.splice i y (X.splice j z w)) ∂stdG ι ∂stdG ι := by
        refine Finset.sum_congr rfl fun s _ =>
          integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        simp_rw [X.splice_splice hij]
    _ = ∑ s : σ, ∫ z, Real.exp (X.J s (X.splice i y z)) * b s (X.splice i y z) ∂stdG ι :=
        Finset.sum_congr rfl fun s _ => X.integral_splice (hR s) j

theorem cond_cond' (hij : i ≤ j) (hj : j < X.L) (hb : TameS b) (y : ι → ℝ) :
    X.cond j (fun _ => X.cond i b) y = X.cond i b y := by
  have hh : ∀ y z, (∀ α, X.lev α ≤ j → y α = z α) → X.cond i b y = X.cond i b z :=
    fun y z h => X.cond_prefix (lt_of_le_of_lt hij hj) b y z fun α hα => h α (le_trans hα hij)
  have h1 := X.cond_pull (i := j) (X.cond i b) hh (fun _ _ => 1) y
  simp only [mul_one, X.cond_one hj] at h1
  exact h1

theorem E_cond (hi : i < X.L) (hb : TameS b) : X.E (fun _ => X.cond i b) = X.E b := by
  have h1 := X.E_prefix_mul hi (X.cond_tame hi hb) (X.cond_prefix hi b) (fun _ => reg_const 1)
  have h2 := X.E_prefix_mul hi (reg_const 1) (fun _ _ _ => rfl) hb
  simp only [mul_one, one_mul, X.cond_one hi] at h1 h2
  exact h1.trans h2.symm

theorem E_cond_mul (hi : i < X.L) (hb : TameS b) (hb' : TameS b') :
    X.E (fun s y => X.cond i b y * b' s y) = X.E (fun _ y => X.cond i b y * X.cond i b' y) := by
  have h1 := X.E_prefix_mul hi (X.cond_tame hi hb) (X.cond_prefix hi b) hb'
  have h2 := X.E_prefix_mul hi ((X.cond_tame hi hb).mul (X.cond_tame hi hb'))
    (fun y z h => by rw [X.cond_prefix hi b y z h, X.cond_prefix hi b' y z h])
    (fun _ => reg_const 1)
  simp only [mul_one, X.cond_one hi] at h2
  exact h1.trans h2.symm

theorem E_cond_sq_le (hi : i < X.L) (hb : TameS b) :
    X.E (fun _ y => X.cond i b y ^ 2) ≤ X.E (fun s y => b s y ^ 2) := by
  have h0 : 0 ≤ X.E (fun s y => (b s y - X.cond i b y) ^ 2) := by
    refine Finset.sum_nonneg fun s _ => integral_nonneg fun y => ?_
    exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hb2 : TameS (fun s y => b s y ^ 2) := fun s => by
    simpa only [sq] using (hb s).mul (hb s)
  have hcb : TameS (fun s y => X.cond i b y * b s y) := fun s =>
    (X.cond_tame hi hb).mul (hb s)
  have hc2 : TameS (fun (_ : σ) y => X.cond i b y ^ 2) := fun _ => by
    simpa only [sq] using (X.cond_tame hi hb).mul (X.cond_tame hi hb)
  have hexp : X.E (fun s y => (b s y - X.cond i b y) ^ 2) =
      X.E (fun s y => b s y ^ 2) - 2 * X.E (fun s y => X.cond i b y * b s y) +
        X.E (fun _ y => X.cond i b y ^ 2) := by
    unfold E
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h1 : Integrable (fun y => Real.exp (X.J s y) * b s y ^ 2) (stdG ι) :=
      X.integrable_E hb2 s
    have h2 : Integrable (fun y => 2 * (Real.exp (X.J s y) * (X.cond i b y * b s y))) (stdG ι) :=
      (X.integrable_E hcb s).const_mul (2 : ℝ)
    have h12 : Integrable (fun y => Real.exp (X.J s y) * b s y ^ 2 -
        2 * (Real.exp (X.J s y) * (X.cond i b y * b s y))) (stdG ι) :=
      h1.sub h2
    have h3 : Integrable (fun y => Real.exp (X.J s y) * X.cond i b y ^ 2) (stdG ι) :=
      X.integrable_E hc2 s
    rw [← integral_const_mul, ← integral_sub h1 h2, ← integral_add h12 h3]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    ring
  have hmul : X.E (fun s y => X.cond i b y * b s y) = X.E (fun _ y => X.cond i b y ^ 2) := by
    simpa only [sq] using X.E_cond_mul hi hb hb
  linarith

end SpinGlass.Chain
