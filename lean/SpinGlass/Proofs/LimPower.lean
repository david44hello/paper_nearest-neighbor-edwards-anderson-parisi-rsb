-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.LimNearby
public import SpinGlass.Proofs.LimCyl
public import SpinGlass.Proofs.LimPass

/-! Conditional moments of one and two magnetizations. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass.Cav

/-! ### Elementary estimates -/

private theorem prod_diff {ι : Type*} [DecidableEq ι] (A : Finset ι) {x y : ι → ℝ}
    (hx : ∀ a, |x a| ≤ 1) (hy : ∀ a, |y a| ≤ 1) :
    |∏ a ∈ A, x a - ∏ a ∈ A, y a| ≤ ∑ a ∈ A, |x a - y a| := by
  induction A using Finset.induction with
  | empty => simp
  | insert a A ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have h1 : x a * ∏ b ∈ A, x b - y a * ∏ b ∈ A, y b =
        (x a - y a) * ∏ b ∈ A, x b + y a * (∏ b ∈ A, x b - ∏ b ∈ A, y b) := by ring
    have h2 : |∏ b ∈ A, x b| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun b _ => hx b
    rw [h1]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h2
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hy a)).trans ih

private theorem inner_near {v w x y : Hil} {δ : ℝ} (hw : ‖w‖ ≤ 1) (hx : ‖x‖ ≤ 1)
    (h1 : dist v x < δ) (h2 : dist w y < δ) : |inner ℝ v w - inner ℝ x y| ≤ 2 * δ := by
  have e : inner ℝ v w - inner ℝ x y = inner ℝ (v - x) w + inner ℝ x (w - y) := by
    rw [inner_sub_left, inner_sub_right]; ring
  rw [dist_eq_norm] at h1 h2
  have h3 := abs_real_inner_le_norm (v - x) w
  have h4 := abs_real_inner_le_norm x (w - y)
  have h5 : ‖v - x‖ * ‖w‖ ≤ δ * 1 :=
    mul_le_mul h1.le hw (norm_nonneg _) ((norm_nonneg _).trans h1.le)
  have h6 : ‖x‖ * ‖w - y‖ ≤ 1 * δ := mul_le_mul hx h2.le (norm_nonneg _) zero_le_one
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith

/-- The parameters of the scalar coefficients. -/
private def dom : Set (ℝ × ℝ) := {x | |x.1| ≤ x.2 ∧ x.2 ≤ 1}

private theorem isCompact_dom : IsCompact dom := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le (continuous_abs.comp continuous_fst) continuous_snd).inter
      (isClosed_le continuous_snd continuous_const)
  · refine (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := 1)).subset fun x hx => ?_
    obtain ⟨h1, h2⟩ := hx
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    refine max_le ?_ ?_
    · rw [Real.norm_eq_abs]; exact h1.trans h2
    · rw [Real.norm_eq_abs, abs_of_nonneg ((abs_nonneg _).trans h1)]; exact h2

/-- The square of side `θ` which contains a point. -/
private def cell (θ : ℝ) (x : ℝ × ℝ) : ℤ × ℤ := (⌊x.1 / θ⌋, ⌊x.2 / θ⌋)

private theorem measurable_cell (θ : ℝ) : Measurable (cell θ) :=
  (Int.measurable_floor.comp (measurable_fst.div_const θ)).prodMk
    (Int.measurable_floor.comp (measurable_snd.div_const θ))

private theorem cell_close {θ : ℝ} (hθ : 0 < θ) {x y : ℝ × ℝ} (h : cell θ x = cell θ y) :
    |x.1 - y.1| < θ ∧ |x.2 - y.2| < θ := by
  have key : ∀ a b : ℝ, ⌊a / θ⌋ = ⌊b / θ⌋ → |a - b| < θ := fun a b hab => by
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor hab
    rw [← sub_div, abs_div, abs_of_pos hθ, div_lt_one hθ] at h1
    exact h1
  obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
  exact ⟨key _ _ h1, key _ _ h2⟩

/-- The squares which meet the domain. -/
private def cells (θ : ℝ) : Finset (ℤ × ℤ) :=
  Finset.Icc ⌊-1 / θ⌋ ⌊1 / θ⌋ ×ˢ Finset.Icc ⌊-1 / θ⌋ ⌊1 / θ⌋

private theorem cell_mem {θ : ℝ} (hθ : 0 < θ) {x : ℝ × ℝ} (hx : x ∈ dom) : cell θ x ∈ cells θ := by
  obtain ⟨h1, h2⟩ := hx
  have h3 := abs_le.mp (h1.trans h2)
  have h4 : 0 ≤ x.2 := (abs_nonneg _).trans h1
  have key : ∀ a : ℝ, -1 ≤ a → a ≤ 1 → ⌊a / θ⌋ ∈ Finset.Icc ⌊-1 / θ⌋ ⌊1 / θ⌋ := fun a ha hb =>
    Finset.mem_Icc.mpr ⟨Int.floor_mono (div_le_div_of_nonneg_right ha hθ.le),
      Int.floor_mono (div_le_div_of_nonneg_right hb hθ.le)⟩
  exact Finset.mem_product.mpr ⟨key _ h3.1 h3.2, key _ (by linarith) h2⟩

variable {β : ℝ} {μ : ProbabilityMeasure Level} {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁]
  [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁]
  [IsProbabilityMeasure P₂] {G : Ω₁ → ProbabilityMeasure Hil} {Y : Ω₂ → Hil → ℝ}
  {G' : Ω₁ × Ω₂ → ProbabilityMeasure Hil}

/-- The parameters: the overlap of the two centers, and the squared norm. -/
def par {I : Type} [Fintype I] (γ : I → Bool) {Z : Type*} (z : Z × (ℕ → Hil)) : ℝ × ℝ :=
  (if ∀ a, γ a = false then 0 else inner ℝ (z.2 0) (z.2 1), ‖z.2 0‖ ^ 2)

/-- The center of a replica. -/
private def ctr {I : Type} (γ : I → Bool) (a : I) : ℕ := if γ a then 1 else 0

private theorem ctr_le {I : Type} (γ : I → Bool) (a : I) : ctr γ a ≤ 1 := by
  unfold ctr; split_ifs <;> simp

private theorem measurable_par {I : Type} [Fintype I] (γ : I → Bool) :
    Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => par γ z := by
  have h0 : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => z.2 0 :=
    (measurable_pi_apply 0).comp measurable_snd
  have h1 : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => z.2 1 :=
    (measurable_pi_apply 1).comp measurable_snd
  unfold par
  refine Measurable.prodMk ?_ (h0.norm.pow_const 2)
  split_ifs
  · exact measurable_const
  · exact h0.inner h1

private theorem par_mem {I : Type} [Fintype I] (γ : I → Bool) (hc : Cavity β P₁ P₂ G Y G')
    (hE : (∀ a, γ a = false) ∨ ∀ᵐ z ∂sampled (P₁.prod P₂) G', ‖z.2 0‖ = ‖z.2 1‖) :
    ∀ᵐ z ∂sampled (P₁.prod P₂) G', par γ z ∈ dom ∧ ∀ a, ‖z.2 (ctr γ a)‖ ^ 2 = ‖z.2 0‖ ^ 2 := by
  have h01 : ∀ z : (Ω₁ × Ω₂) × (ℕ → Hil), (∀ i, ‖z.2 i‖ ≤ 1) → ‖z.2 0‖ ^ 2 ≤ 1 := fun z hz => by
    nlinarith [hz 0, norm_nonneg (z.2 0)]
  rcases hE with hE | hE
  · filter_upwards [cavity_ball hc] with z hz
    refine ⟨⟨?_, h01 z hz⟩, fun a => by simp [ctr, hE a]⟩
    simp only [par, hE, implies_true, ite_true, abs_zero]
    exact sq_nonneg _
  · filter_upwards [cavity_ball hc, hE] with z hz he
    refine ⟨⟨?_, h01 z hz⟩, fun a => ?_⟩
    · simp only [par]
      split_ifs
      · rw [abs_zero]; exact sq_nonneg _
      · refine (abs_real_inner_le_norm _ _).trans (le_of_eq ?_)
        rw [← he, sq]
    · unfold ctr; split_ifs
      · rw [he]
      · rfl

section core
variable {I : Type} [Fintype I] [DecidableEq I]

/-- The estimate for a nonnegative function of the entries with labels below `n`. -/
private theorem power_step (hI : Identities β μ P₁ P₂ G Y G') (γ : I → Bool) {k : ℕ}
    (hγ : Groups γ k) {A : Finset I} (hA : A.Nonempty) {c : ℝ × ℝ → ℝ} (hc : ContinuousOn c dom)
    (hP : ∀ r s : ℝ, |r| ≤ s → s ≤ 1 → ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (W : I → ℝ≥0 → Ω → ℝ) (X : I → ℝ → Ω → ℝ),
      ScalarPaths P β μ (groupMatrix γ |r| s) W X ∧ signMoment P X γ r A = c (r, s))
    (hE : (∀ a, γ a = false) ∨ ∀ᵐ z ∂sampled (P₁.prod P₂) G', ‖z.2 0‖ = ‖z.2 1‖)
    {c' : ℝ × ℝ → ℝ} (hc'm : Measurable c') {Bc : ℝ} (hc'b : ∀ x, |c' x| ≤ Bc)
    (hc' : ∀ x ∈ dom, c' x = c x) {n : ℕ} (hn : 2 ≤ n)
    {F₀ : ({p : Pair // p.1.2 < n} → Set.Icc (-1 : ℝ) 1) → ℝ} (hF₀ : Measurable F₀) {B : ℝ}
    (hB : ∀ x, 0 ≤ F₀ x ∧ F₀ x ≤ B) :
    ∫ z, F₀ (past n (arrOf z.2)) * (∏ a ∈ A, mag Y z (ctr γ a) - c' (par γ z))
      ∂sampled (P₁.prod P₂) G' = 0 := by
  classical
  have hcv := hI.toCavity
  have hprob := Sph.sampled_prob (P := P₁.prod P₂) hcv.measG'
  set S := sampled (P₁.prod P₂) G' with hS
  have hB0 : 0 ≤ B := (hB fun _ => ⟨0, by norm_num, by norm_num⟩).1.trans
    (hB fun _ => ⟨0, by norm_num, by norm_num⟩).2
  have harr : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => arrOf z.2 :=
    measurable_arrOf.comp measurable_snd
  have hpast : Measurable (past n) := Measurable.of_eval fun p => measurable_pi_apply _
  have hFm : Measurable fun r : Arr => F₀ (past n r) := hF₀.comp hpast
  have hball := cavity_ball hcv
  have hb : ∀ᵐ x ∂P₁.prod P₂, ∀ᵐ v ∂(G' x : Measure Hil), ‖v‖ ≤ 1 := by
    filter_upwards [hcv.cavity, Measure.quasiMeasurePreserving_fst.ae hcv.ball] with z hz hs
    rw [hz]
    exact (withDensity_absolutelyContinuous _ _).ae_le hs
  have hm := fun a => measurable_mag (Ω₁ := Ω₁) hcv.field.meas a
  have hpm := measurable_par (Ω₁ := Ω₁) (Ω₂ := Ω₂) γ
  have hpar := par_mem γ hcv hE
  obtain ⟨C, hC⟩ := near_error hcv
  have hBc0 : 0 ≤ Bc := (abs_nonneg _).trans (hc'b 0)
  -- the new labels
  let ι : I ↪ ℕ := ⟨fun a => n + Fintype.equivFin I a, fun a b h =>
    (Fintype.equivFin I).injective (Fin.ext (by simpa using h))⟩
  have hι : ∀ a, n ≤ ι a := fun a => Nat.le_add_right n _
  have hcι : ∀ a b, ctr γ a ≠ ι b := fun a b h => by
    have h1 := ctr_le γ a; have h2 := hι b; omega
  let f : (Ω₁ × Ω₂) × (ℕ → Hil) → ℝ := fun z => F₀ (past n (arrOf z.2))
  have hfm : Measurable f := hFm.comp harr
  have hf0 : ∀ z, 0 ≤ f z := fun z => (hB _).1
  have hfB : ∀ z, f z ≤ B := fun z => (hB _).2
  have hfa : ∀ z, |f z| ≤ B := fun z => by rw [abs_of_nonneg (hf0 z)]; exact hfB z
  have hMb : ∀ (g : I → ℕ) (z : (Ω₁ × Ω₂) × (ℕ → Hil)), |∏ a ∈ A, mag Y z (g a)| ≤ 1 := fun g z => by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun a _ => abs_mag_le z _
  have hMm : ∀ g : I → ℕ, Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => ∏ a ∈ A, mag Y z (g a) :=
    fun g => Finset.measurable_prod _ fun a _ => hm _
  have hold : ∀ (x : Ω₁ × Ω₂) (v w : ℕ → Hil), (∀ j, (∀ a, j ≠ ι a) → v j = w j) →
      ∀ j < n, v j = w j := fun x v w h j hj => h j fun a => by have := hι a; omega
  have hfold : ∀ (x : Ω₁ × Ω₂) (v w : ℕ → Hil), (∀ j < n, v j = w j) → f (x, v) = f (x, w) :=
    fun x v w h => by
      refine congrArg F₀ (funext fun p => ?_)
      have h2 : p.1.1.2 < n := p.2
      have h3 : p.1.1.1 < n := p.1.2.trans h2
      change arrOf v p.1 = arrOf w p.1
      unfold arrOf
      rw [h _ h2, h _ h3]
  let U : (Ω₁ × Ω₂) × (ℕ → Hil) → ℝ := fun z => ∏ a ∈ A, mag Y z (ctr γ a) - c' (par γ z)
  have hUm : Measurable U := (hMm _).sub (hc'm.comp hpm)
  have hUb : ∀ z, |U z| ≤ 1 + Bc := fun z =>
    (abs_sub _ _).trans (add_le_add (hMb _ z) (hc'b _))
  -- the bound for one accuracy and one radius
  have hbound : ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      |∫ z, f z * U z ∂S| ≤ B * (A.card * C) * δ + 2 * ε * B := fun ε hε => by
    obtain ⟨η, hη, hmom⟩ := hI.moments I γ k hγ ε hε
    obtain ⟨θ₀, hθ₀, hunif⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_dom.uniformContinuousOn_of_continuous hc) ε hε
    set θ := min θ₀ (η / 4) with hθ
    have hθ0 : 0 < θ := lt_min hθ₀ (by positivity)
    refine ⟨η / 8, by positivity, fun δ hδ hδη => ?_⟩
    let w : (Ω₁ × Ω₂) × (ℕ → Hil) → ℝ := fun z => ∏ a, near G' δ z (ctr γ a) (ι a)
    have hw0 : ∀ z, 0 ≤ w z := fun z => Finset.prod_nonneg fun a _ => near_nonneg _ _ _ _
    have hwm : Measurable w := Finset.measurable_prod _ fun a _ => measurable_near hcv.measG' δ _ _
    have hint : ∀ {g : (Ω₁ × Ω₂) × (ℕ → Hil) → ℝ}, Measurable g → Integrable g S →
        (∀ x v w, (∀ j, (∀ a, j ≠ ι a) → v j = w j) → g (x, v) = g (x, w)) →
        Integrable (fun z => g z * w z) S ∧ ∫ z, g z * w z ∂S = ∫ z, g z ∂S := fun hg hi hd =>
      near_integral (P := P₁.prod P₂) hcv.measG' ι (ctr γ) hcι hδ hg hd hi
    obtain ⟨hwi, hw1⟩ := hint (g := fun _ => 1) measurable_const (integrable_const 1)
      fun _ _ _ _ => rfl
    simp only [one_mul, integral_const, probReal_univ, smul_eq_mul, mul_one] at hwi hw1
    have hfi : Integrable f S := Integrable.of_bound hfm.aestronglyMeasurable B
      (Eventually.of_forall hfa)
    obtain ⟨hfwi, hfw⟩ := hint hfm hfi fun x v v' h => hfold x v v' (hold x v v' h)
    have hfwB : ∫ z, f z * w z ∂S ≤ B := by
      rw [hfw]
      have h1 := integral_mono hfi (integrable_const B) hfB
      simpa using h1
    have hfw0 : ∀ z, 0 ≤ f z * w z := fun z => mul_nonneg (hf0 z) (hw0 z)
    -- new labels under the integral
    have hstart : ∫ z, f z * U z ∂S = ∫ z, f z * U z * w z ∂S := by
      refine (hint (g := fun z => f z * U z) (hfm.mul hUm) ?_ fun x v v' h => ?_).2.symm
      · refine Integrable.of_bound (hfm.mul hUm).aestronglyMeasurable (B * (1 + Bc))
          (Eventually.of_forall fun z => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hfa z) (hUb z) (abs_nonneg _) hB0
      · have h1 := hold x v v' h
        have h2 : ∀ a, v (ctr γ a) = v' (ctr γ a) := fun a => h1 _ (by have := ctr_le γ a; omega)
        simp only [hfold x v v' h1, U, mag, h2, par, h1 0 (by omega), h1 1 (by omega)]
    -- the change of the magnetizations
    have hdiff : ∀ a : I, Integrable (fun z => w z * |mag Y z (ι a) - mag Y z (ctr γ a)|) S ∧
        ∫ z, w z * |mag Y z (ι a) - mag Y z (ctr γ a)| ∂S ≤ C * δ := fun a => by
      obtain ⟨he1, he2⟩ := hC δ hδ (ctr γ a) (ι a) (hcι a a)
      let ι' : {b : I // b ≠ a} ↪ ℕ := (Function.Embedding.subtype _).trans ι
      have h := near_integral (P := P₁.prod P₂) hcv.measG' ι' (fun b => ctr γ b.1)
        (fun b b' => hcι b.1 b'.1) hδ
        (f := fun z => near G' δ z (ctr γ a) (ι a) * |mag Y z (ι a) - mag Y z (ctr γ a)|)
        ((measurable_near hcv.measG' δ _ _).mul (measurable_abs.comp ((hm _).sub (hm _))))
        (fun x v v' h => by
          have h1 : v (ctr γ a) = v' (ctr γ a) := h _ fun b => hcι a b.1
          have h2 : v (ι a) = v' (ι a) := h _ fun b h' => b.2 (ι.injective h').symm
          simp only [near, mag, h1, h2]) he1
      have h3 : ∀ z, w z * |mag Y z (ι a) - mag Y z (ctr γ a)| =
          near G' δ z (ctr γ a) (ι a) * |mag Y z (ι a) - mag Y z (ctr γ a)| *
            ∏ b : {b : I // b ≠ a}, near G' δ z (ctr γ b.1) (ι' b) := fun z => by
        have h4 : w z = near G' δ z (ctr γ a) (ι a) *
            ∏ b : {b : I // b ≠ a}, near G' δ z (ctr γ b.1) (ι' b) := by
          simp only [w]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
          congr 1
          refine (Finset.prod_subtype (Finset.univ.erase a) (fun b => ?_)
            fun b => near G' δ z (ctr γ b) (ι b))
          simp
        rw [h4]; ring
      simp only [h3]
      exact ⟨h.1, h.2.trans_le he2⟩
    -- the second term
    let V : (Ω₁ × Ω₂) × (ℕ → Hil) → ℝ := fun z => ∏ a ∈ A, mag Y z (ι a) - c' (par γ z)
    have hVm : Measurable V := (hMm _).sub (hc'm.comp hpm)
    have hVb : ∀ z, |V z| ≤ 1 + Bc := fun z =>
      (abs_sub _ _).trans (add_le_add (hMb _ z) (hc'b _))
    have hfVi : Integrable (fun z => f z * w z * V z) S :=
      hfwi.mul_bdd hVm.aestronglyMeasurable (Eventually.of_forall hVb)
    have hfUi : Integrable (fun z => f z * w z * U z) S :=
      hfwi.mul_bdd hUm.aestronglyMeasurable (Eventually.of_forall hUb)
    have hfirst : |∫ z, f z * U z * w z ∂S - ∫ z, f z * w z * V z ∂S| ≤ B * (A.card * C) * δ := by
      have h1 : ∫ z, f z * U z * w z ∂S = ∫ z, f z * w z * U z ∂S :=
        integral_congr_ae (Eventually.of_forall fun z => by ring)
      rw [h1, ← integral_sub hfUi hfVi]
      have hsi : Integrable (fun z => B * ∑ a ∈ A, w z * |mag Y z (ι a) - mag Y z (ctr γ a)|) S :=
        (integrable_finsetSum _ fun a _ => (hdiff a).1).const_mul B
      calc _ ≤ ∫ z, B * ∑ a ∈ A, w z * |mag Y z (ι a) - mag Y z (ctr γ a)| ∂S := by
            refine abs_integral_le_integral_abs.trans (integral_mono (hfUi.sub hfVi).abs hsi
              fun z => ?_)
            have h2 : f z * w z * U z - f z * w z * V z =
                f z * (w z * (∏ a ∈ A, mag Y z (ctr γ a) - ∏ a ∈ A, mag Y z (ι a))) := by
              simp only [U, V]; ring
            change |f z * w z * U z - f z * w z * V z| ≤ _
            rw [h2, abs_mul, abs_mul (w z), abs_of_nonneg (hw0 z), ← Finset.mul_sum]
            refine mul_le_mul (hfa z) (mul_le_mul_of_nonneg_left ?_ (hw0 z))
              (mul_nonneg (hw0 z) (abs_nonneg _)) hB0
            refine (prod_diff A (fun a => abs_mag_le z _) fun a => abs_mag_le z _).trans
              (le_of_eq (Finset.sum_congr rfl fun a _ => abs_sub_comm _ _))
        _ ≤ B * (A.card * (C * δ)) := by
            rw [integral_const_mul, integral_finsetSum _ fun a _ => (hdiff a).1]
            refine mul_le_mul_of_nonneg_left ?_ hB0
            refine (Finset.sum_le_sum fun a _ => (hdiff a).2).trans (le_of_eq ?_)
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = _ := by ring
    -- everything as a function of the array
    obtain ⟨q, hq, hqe⟩ := norm_of_array (P := P₁.prod P₂) hcv.measG' hb
    choose ω hωm hω0 hωe using fun a => near_of_array (P := P₁.prod P₂) hcv.measG' hb hδ (hcι a a)
    let pA : Arr → ℝ × ℝ := fun r => (if ∀ a, γ a = false then 0 else entry r 0 1, q r 0)
    have hpAm : Measurable pA := by
      refine Measurable.prodMk ?_ ((measurable_pi_apply 0).comp hq)
      split_ifs
      · exact measurable_const
      · exact (continuous_entry 0 1).measurable
    have hpAe : ∀ᵐ z ∂S, pA (arrOf z.2) = par γ z := by
      filter_upwards [hqe, hball] with z h1 h2
      have h3 : entry (arrOf z.2) 0 1 = inner ℝ (z.2 0) (z.2 1) := by
        simp only [entry, zero_lt_one, dite_true]; exact arrOf_apply h2 _
      simp only [pA, par, h1 0, h3]
    let con : ℝ × ℝ → Set Arr := fun y =>
      {r | ∀ a b, a ≠ b → |entry r (ι a) (ι b) - groupMatrix γ y.1 y.2 a b| < η}
    have hconm : ∀ y, MeasurableSet (con y) := fun y => by
      have h1 : con y = ⋂ a : I, ⋂ b : I, ⋂ _ : a ≠ b,
          {r | |entry r (ι a) (ι b) - groupMatrix γ y.1 y.2 a b| < η} := by
        ext r; simp [con]
      rw [h1]
      refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ => ?_
      exact measurableSet_lt (measurable_abs.comp
        ((continuous_entry _ _).measurable.sub_const _)) measurable_const
    -- the constraint holds where the weight does not vanish
    have hcon : ∀ᵐ z ∂S, w z ≠ 0 → ∀ y ∈ dom, cell θ y = cell θ (par γ z) → arrOf z.2 ∈ con y := by
      filter_upwards [hball, hpar] with z hz hp hwz y _ hcell a b hab
      have hd : ∀ a, dist (z.2 (ι a)) (z.2 (ctr γ a)) < δ := fun a => by
        by_contra hcon
        refine hwz (Finset.prod_eq_zero (Finset.mem_univ a) ?_)
        simp only [near, hcon, ite_false]
      have hιab : ι a ≠ ι b := fun h => hab (ι.injective h)
      have h1 : entry (arrOf z.2) (ι a) (ι b) = inner ℝ (z.2 (ι a)) (z.2 (ι b)) := by
        unfold entry
        rcases lt_or_gt_of_ne hιab with h | h
        · rw [dite_eq_left h, arrOf_apply hz]
        · rw [dite_eq_right h.not_gt, dite_eq_left h, arrOf_apply hz, real_inner_comm]
      have h2 := inner_near (hz (ι b)) (hz (ctr γ a)) (hd a) (hd b)
      obtain ⟨h3, h4⟩ := cell_close hθ0 hcell
      have hθη : θ ≤ η / 4 := min_le_right _ _
      have h5 : |inner ℝ (z.2 (ctr γ a)) (z.2 (ctr γ b)) - groupMatrix γ y.1 y.2 a b| < θ := by
        rw [groupMatrix, ite_eq_right hab]
        by_cases hg : γ a = γ b
        · rw [ite_eq_left hg]
          have h6 : ctr γ b = ctr γ a := by simp only [ctr, hg]
          rw [h6, real_inner_self_eq_norm_sq, hp.2 a, abs_sub_comm]
          exact h4
        · rw [ite_eq_right hg]
          have h6 : ¬ ∀ a, γ a = false := fun h => hg (by rw [h a, h b])
          have h7 : inner ℝ (z.2 (ctr γ a)) (z.2 (ctr γ b)) = (par γ z).1 := by
            simp only [par, h6, ite_false, ctr]
            cases ha : γ a <;> cases hb' : γ b
            · exact absurd (ha.trans hb'.symm) hg
            · simp
            · simp [real_inner_comm]
            · exact absurd (ha.trans hb'.symm) hg
          rw [h7, abs_sub_comm]
          exact h3
      rw [h1]
      have h8 := abs_sub_le (inner ℝ (z.2 (ι a)) (z.2 (ι b)))
        (inner ℝ (z.2 (ctr γ a)) (z.2 (ctr γ b))) (groupMatrix γ y.1 y.2 a b)
      linarith
    -- one square
    have hcell : ∀ j : ℤ × ℤ, |∫ z, f z * w z * (if cell θ (par γ z) = j then 1 else 0) * V z ∂S| ≤
        2 * ε * ∫ z, f z * w z * (if cell θ (par γ z) = j then 1 else 0) ∂S := fun j => by
      by_cases hj : ∃ y ∈ dom, cell θ y = j
      · obtain ⟨y, hy, hyj⟩ := hj
        obtain ⟨Ω, _, P, _, W, X, hX, hsm⟩ := hP y.1 y.2 hy.1 hy.2
        let H : Arr → ℝ := fun r => if cell θ (pA r) = j ∧ r ∈ con y then
          F₀ (past n r) * ∏ a, ω a r else 0
        have hHm : Measurable H := by
          refine Measurable.ite (MeasurableSet.inter ?_ (hconm y))
            (hFm.mul (Finset.measurable_prod _ fun a _ => hωm a)) measurable_const
          exact ((measurable_cell θ).comp hpAm) (measurableSet_singleton j)
        have hH0 : ∀ r, 0 ≤ H r := fun r => by
          simp only [H]; split_ifs
          · exact mul_nonneg (hB _).1 (Finset.prod_nonneg fun a _ => hω0 a r)
          · exact le_rfl
        have hHe : ∀ᵐ z ∂S, H (arrOf z.2) =
            f z * w z * (if cell θ (par γ z) = j then 1 else 0) := by
          filter_upwards [hpAe, hcon, ae_all_iff.mpr hωe] with z h1 h2 h3
          have h4 : ∏ a, ω a (arrOf z.2) = w z := Finset.prod_congr rfl fun a _ => h3 a
          simp only [H, h1, h4]
          by_cases h5 : cell θ (par γ z) = j
          · by_cases h6 : w z = 0
            · simp [h6]
            · have h7 := h2 h6 y hy (hyj.trans h5.symm)
              rw [ite_eq_left ⟨h5, h7⟩, ite_eq_left h5, mul_one]
          · rw [ite_eq_right fun h => h5 h.1, ite_eq_right h5, mul_zero]
        have hIm : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) =>
            (if cell θ (par γ z) = j then (1 : ℝ) else 0) :=
          Measurable.ite (((measurable_cell θ).comp hpm) (measurableSet_singleton j))
            measurable_const measurable_const
        have hgi : Integrable (fun z => f z * w z * (if cell θ (par γ z) = j then 1 else 0)) S :=
          hfwi.mul_bdd (c := 1) hIm.aestronglyMeasurable (Eventually.of_forall fun z => by
            split_ifs <;> simp)
        have hHi : Integrable (fun z => H (arrOf z.2)) S := hgi.congr (hHe.mono fun z h => h.symm)
        have h1 := hmom A hA y.1 y.2 hy.1 hy.2 Ω P W X hX ι H hHm hH0 hHi fun r hr => by
          by_contra hcon'
          exact hr (ite_eq_right fun h => hcon' h.2)
        rw [hsm] at h1
        -- replace the coefficient
        let T : (Ω₁ × Ω₂) × (ℕ → Hil) → ℝ := fun z => ∏ a ∈ A, mag Y z (ι a) - c (y.1, y.2)
        have hTm : Measurable T := (hMm _).sub_const _
        have hTb : ∀ z, |T z| ≤ 1 + |c (y.1, y.2)| := fun z =>
          (abs_sub _ _).trans (add_le_add_left (hMb _ z) _)
        have hHT : Integrable (fun z => H (arrOf z.2) * T z) S :=
          hHi.mul_bdd hTm.aestronglyMeasurable (Eventually.of_forall hTb)
        have hHV : Integrable (fun z => H (arrOf z.2) * V z) S :=
          hHi.mul_bdd hVm.aestronglyMeasurable (Eventually.of_forall hVb)
        have h2 : |∫ z, H (arrOf z.2) * V z ∂S - ∫ z, H (arrOf z.2) * T z ∂S| ≤
            ε * ∫ z, H (arrOf z.2) ∂S := by
          rw [← integral_sub hHV hHT, ← integral_const_mul]
          refine abs_integral_le_integral_abs.trans (integral_mono_ae (hHV.sub hHT).abs
            (hHi.const_mul ε) ?_)
          filter_upwards [hpAe, hpar] with z h3 h4
          change |H (arrOf z.2) * V z - H (arrOf z.2) * T z| ≤ ε * H (arrOf z.2)
          rw [← mul_sub, abs_mul, abs_of_nonneg (hH0 _), mul_comm ε]
          by_cases h5 : cell θ (par γ z) = j
          · refine mul_le_mul_of_nonneg_left ?_ (hH0 _)
            have h6 : V z - T z = c y - c (par γ z) := by
              simp only [V, T, hc' _ h4.1]; ring
            obtain ⟨h7, h8⟩ := cell_close hθ0 (hyj.trans h5.symm)
            have h9 : dist y (par γ z) < θ₀ := by
              rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
              exact max_lt (h7.trans_le (min_le_left _ _)) (h8.trans_le (min_le_left _ _))
            rw [h6, ← Real.dist_eq]
            exact (hunif y hy _ h4.1 h9).le
          · have h6 : H (arrOf z.2) = 0 := ite_eq_right fun h => h5 (by rw [← h3]; exact h.1)
            rw [h6, zero_mul, zero_mul]
        have h3 : ∫ z, f z * w z * (if cell θ (par γ z) = j then 1 else 0) * V z ∂S =
            ∫ z, H (arrOf z.2) * V z ∂S := integral_congr_ae (hHe.mono fun z h => by
              change f z * w z * (if cell θ (par γ z) = j then 1 else 0) * V z = H (arrOf z.2) * V z
              rw [h])
        have h4 : ∫ z, f z * w z * (if cell θ (par γ z) = j then 1 else 0) ∂S =
            ∫ z, H (arrOf z.2) ∂S := integral_congr_ae (hHe.mono fun z h => h.symm)
        rw [h3, h4]
        have h5 : |∫ z, H (arrOf z.2) * T z ∂S| ≤ ε * ∫ z, H (arrOf z.2) ∂S := h1
        have h6 := abs_le.mp h2
        have h7 := abs_le.mp h5
        rw [abs_le]
        constructor <;> linarith [h6.1, h6.2, h7.1, h7.2]
      · -- the square does not meet the domain
        have h1 : ∀ᵐ z ∂S, (if cell θ (par γ z) = j then (1 : ℝ) else 0) = 0 := by
          filter_upwards [hpar] with z hz
          exact ite_eq_right fun h => hj ⟨_, hz.1, h⟩
        have h2 : ∫ z, f z * w z * (if cell θ (par γ z) = j then 1 else 0) * V z ∂S = 0 := by
          refine (integral_congr_ae (h1.mono fun z h => ?_)).trans (integral_zero _ _)
          simp only [h, mul_zero, zero_mul]
        have h3 : ∫ z, f z * w z * (if cell θ (par γ z) = j then 1 else 0) ∂S = 0 := by
          refine (integral_congr_ae (h1.mono fun z h => ?_)).trans (integral_zero _ _)
          simp only [h, mul_zero]
        rw [h2, h3]; simp
    -- the sum over the squares
    have hone : ∀ᵐ z ∂S, ∑ j ∈ cells θ, (if cell θ (par γ z) = j then (1 : ℝ) else 0) = 1 := by
      filter_upwards [hpar] with z hz
      rw [Finset.sum_ite_eq, ite_eq_left (cell_mem hθ0 hz.1)]
    have hIm : ∀ j, Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) =>
        (if cell θ (par γ z) = j then (1 : ℝ) else 0) := fun j =>
      Measurable.ite (((measurable_cell θ).comp hpm) (measurableSet_singleton j))
        measurable_const measurable_const
    have hgi : ∀ j, Integrable (fun z => f z * w z * (if cell θ (par γ z) = j then 1 else 0)) S :=
      fun j => hfwi.mul_bdd (c := 1) (hIm j).aestronglyMeasurable (Eventually.of_forall fun z => by
        split_ifs <;> simp)
    have hgVi : ∀ j, Integrable
        (fun z => f z * w z * (if cell θ (par γ z) = j then 1 else 0) * V z) S := fun j =>
      (hgi j).mul_bdd hVm.aestronglyMeasurable (Eventually.of_forall hVb)
    have hsecond : |∫ z, f z * w z * V z ∂S| ≤ 2 * ε * B := by
      have h1 : ∫ z, f z * w z * V z ∂S =
          ∑ j ∈ cells θ, ∫ z, f z * w z * (if cell θ (par γ z) = j then 1 else 0) * V z ∂S := by
        rw [← integral_finsetSum _ fun j _ => hgVi j]
        refine integral_congr_ae (hone.mono fun z h => ?_)
        beta_reduce
        rw [← Finset.sum_mul, ← Finset.mul_sum, h, mul_one]
      have h2 : ∫ z, f z * w z ∂S =
          ∑ j ∈ cells θ, ∫ z, f z * w z * (if cell θ (par γ z) = j then 1 else 0) ∂S := by
        rw [← integral_finsetSum _ fun j _ => hgi j]
        refine integral_congr_ae (hone.mono fun z h => ?_)
        beta_reduce
        rw [← Finset.mul_sum, h, mul_one]
      rw [h1]
      calc _ ≤ ∑ j ∈ cells θ, 2 * ε * ∫ z, f z * w z * (if cell θ (par γ z) = j then 1 else 0) ∂S :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hcell j)
        _ = 2 * ε * ∫ z, f z * w z ∂S := by rw [← Finset.mul_sum, ← h2]
        _ ≤ _ := mul_le_mul_of_nonneg_left hfwB (by positivity)
    rw [hstart]
    have h1 := abs_le.mp hfirst
    have h2 := abs_le.mp hsecond
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  -- the radius tends to zero, then the accuracy
  have h1 : ∀ ε : ℝ, 0 < ε → |∫ z, f z * U z ∂S| ≤ 2 * ε * B := fun ε hε => by
    obtain ⟨δ₀, hδ₀, h⟩ := hbound ε hε
    have hlim : Tendsto (fun δ : ℝ => B * (A.card * C) * δ + 2 * ε * B) (𝓝[>] 0)
        (𝓝 (B * (A.card * C) * 0 + 2 * ε * B)) :=
      ((tendsto_id.const_mul _).add_const _).mono_left nhdsWithin_le_nhds
    rw [mul_zero, zero_add] at hlim
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
    exact h δ hδ.1 hδ.2
  have h2 : Tendsto (fun ε : ℝ => 2 * ε * B) (𝓝[>] 0) (𝓝 (2 * 0 * B)) :=
    ((tendsto_id.const_mul 2).mul_const B).mono_left nhdsWithin_le_nhds
  rw [mul_zero, zero_mul] at h2
  have h3 : |∫ z, f z * U z ∂S| ≤ 0 :=
    ge_of_tendsto h2 (eventually_nhdsWithin_of_forall fun ε hε => h1 ε hε)
  exact abs_nonpos_iff.mp h3

end core

theorem power_moment (hI : Identities β μ P₁ P₂ G Y G') {I : Type} [Fintype I] [DecidableEq I]
    (γ : I → Bool) {k : ℕ} (hγ : Groups γ k) {A : Finset I} (hA : A.Nonempty) {c : ℝ × ℝ → ℝ}
    (hc : ContinuousOn c {x | |x.1| ≤ x.2 ∧ x.2 ≤ 1})
    (hP : ∀ r s : ℝ, |r| ≤ s → s ≤ 1 → ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (W : I → ℝ≥0 → Ω → ℝ) (X : I → ℝ → Ω → ℝ),
      ScalarPaths P β μ (groupMatrix γ |r| s) W X ∧ signMoment P X γ r A = c (r, s))
    (hE : (∀ a, γ a = false) ∨ ∀ᵐ z ∂sampled (P₁.prod P₂) G', ‖z.2 0‖ = ‖z.2 1‖)
    {F : Arr → ℝ} (hF : boundedBorel F) :
    ∫ z, F (arrOf z.2) * ∏ a ∈ A, mag Y z (if γ a then 1 else 0) ∂sampled (P₁.prod P₂) G' =
      ∫ z, F (arrOf z.2) * c (par γ z) ∂sampled (P₁.prod P₂) G' := by
  classical
  have hcv := hI.toCavity
  have hprob := Sph.sampled_prob (P := P₁.prod P₂) hcv.measG'
  have harr : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => arrOf z.2 :=
    measurable_arrOf.comp measurable_snd
  have hdm : MeasurableSet dom := isCompact_dom.isClosed.measurableSet
  -- a bounded measurable continuation of the coefficient
  let c' : ℝ × ℝ → ℝ := dom.piecewise c 0
  have hc'm : Measurable c' := ContinuousOn.measurable_piecewise hc continuousOn_const hdm
  have hc' : ∀ x ∈ dom, c' x = c x := fun x hx => Set.piecewise_eq_of_mem _ _ _ hx
  obtain ⟨Bc, hBc⟩ := isCompact_dom.exists_bound_of_continuousOn hc
  have hc'b : ∀ x, |c' x| ≤ max Bc 0 := fun x => by
    by_cases hx : x ∈ dom
    · rw [hc' x hx]; exact (hBc x hx).trans (le_max_left _ _)
    · have h1 : c' x = 0 := Set.piecewise_eq_of_notMem _ _ _ hx
      rw [h1, abs_zero]; exact le_max_right _ _
  have hMm : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => ∏ a ∈ A, mag Y z (ctr γ a) :=
    Finset.measurable_prod _ fun a _ => measurable_mag hcv.field.meas _
  have hMb : ∀ z : (Ω₁ × Ω₂) × (ℕ → Hil), |∏ a ∈ A, mag Y z (ctr γ a)| ≤ 1 := fun z => by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun a _ => abs_mag_le z _
  have hi1 : Integrable (fun z => ∏ a ∈ A, mag Y z (ctr γ a)) (sampled (P₁.prod P₂) G') :=
    Integrable.of_bound hMm.aestronglyMeasurable 1 (Eventually.of_forall hMb)
  have hcm : Measurable fun z : (Ω₁ × Ω₂) × (ℕ → Hil) => c' (par γ z) := hc'm.comp (measurable_par γ)
  have hi2 : Integrable (fun z => c' (par γ z)) (sampled (P₁.prod P₂) G') :=
    Integrable.of_bound hcm.aestronglyMeasurable _ (Eventually.of_forall fun z => hc'b _)
  have key := zero_of_cylinder harr (hi1.sub hi2) (fun n F₀ hF₀ => ?_) hF
  · obtain ⟨B, hB⟩ := hF.2
    have hFi : ∀ {g : (Ω₁ × Ω₂) × (ℕ → Hil) → ℝ}, Integrable g (sampled (P₁.prod P₂) G') →
        Integrable (fun z => F (arrOf z.2) * g z) (sampled (P₁.prod P₂) G') := fun hg =>
      hg.bdd_mul (hF.1.comp harr).aestronglyMeasurable (Eventually.of_forall fun z => hB _)
    have h1 := integral_sub (hFi hi1) (hFi hi2)
    have h2 : ∫ z, (F (arrOf z.2) * ∏ a ∈ A, mag Y z (ctr γ a) - F (arrOf z.2) * c' (par γ z))
        ∂sampled (P₁.prod P₂) G' = 0 := by
      rw [← key]
      exact integral_congr_ae (Eventually.of_forall fun z => by simp only [Pi.sub_apply]; ring)
    rw [h2] at h1
    have h3 : ∫ z, F (arrOf z.2) * c' (par γ z) ∂sampled (P₁.prod P₂) G' =
        ∫ z, F (arrOf z.2) * c (par γ z) ∂sampled (P₁.prod P₂) G' := by
      refine integral_congr_ae ((par_mem γ hcv hE).mono fun z hz => ?_)
      beta_reduce
      rw [hc' _ hz.1]
    rw [← h3]
    exact sub_eq_zero.mp h1.symm
  · -- two more labels, and a constant to make the function nonnegative
    obtain ⟨B, hB⟩ := hF₀.2
    let j : ({p : Pair // p.1.2 < n + 2} → Set.Icc (-1 : ℝ) 1) →
        ({p : Pair // p.1.2 < n} → Set.Icc (-1 : ℝ) 1) :=
      fun x p => x ⟨p.1, p.2.trans (by omega)⟩
    have hj : Measurable j := Measurable.of_eval fun p => measurable_pi_apply _
    have hstep := fun {F₁ : ({p : Pair // p.1.2 < n + 2} → Set.Icc (-1 : ℝ) 1) → ℝ}
      (hm : Measurable F₁) {B₁ : ℝ} (hb : ∀ x, 0 ≤ F₁ x ∧ F₁ x ≤ B₁) =>
        power_step hI γ hγ hA hc hP hE hc'm hc'b hc' (n := n + 2) (by omega) hm hb
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB fun _ => ⟨0, by norm_num, by norm_num⟩)
    have h1 := hstep (F₁ := fun x => F₀ (j x) + B) ((hF₀.1.comp hj).add_const B) (B₁ := 2 * B)
      fun x => by have := abs_le.mp (hB (j x)); constructor <;> linarith [this.1, this.2]
    have h2 := hstep (F₁ := fun _ => B) measurable_const (B₁ := B) fun x => ⟨hB0, le_rfl⟩
    have hpast : Measurable (past (n + 2)) := Measurable.of_eval fun p => measurable_pi_apply _
    have hgi : ∀ {g : (Ω₁ × Ω₂) × (ℕ → Hil) → ℝ} {b : ℝ}, Measurable g → (∀ z, |g z| ≤ b) →
        Integrable (fun z => g z * (∏ a ∈ A, mag Y z (ctr γ a) - c' (par γ z)))
          (sampled (P₁.prod P₂) G') := fun hg hb =>
      (hi1.sub hi2).bdd_mul hg.aestronglyMeasurable (Eventually.of_forall hb)
    have h3 := integral_sub
      (hgi (g := fun z => F₀ (j (past (n + 2) (arrOf z.2))) + B) (b := 2 * B)
        (((hF₀.1.comp hj).comp (hpast.comp harr)).add_const B) fun z => by
          have := abs_le.mp (hB (j (past (n + 2) (arrOf z.2))))
          rw [abs_le]; constructor <;> linarith [this.1, this.2])
      (hgi (g := fun _ => B) (b := B) measurable_const fun z => (abs_of_nonneg hB0).le)
    rw [h1, h2, sub_zero] at h3
    rw [← h3]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [Pi.sub_apply]
    have h4 : j (past (n + 2) (arrOf z.2)) = past n (arrOf z.2) := rfl
    rw [h4]; ring

end SpinGlass.Cav
