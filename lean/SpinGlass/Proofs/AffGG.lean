module

public import SpinGlass.Proofs.AffIbp
public import SpinGlass.Proofs.AffBoost

/-! The approximate Ghirlanda--Guerra identities for one component `y g` of the Hamiltonian,
from the size of the fluctuations of the free energy and a one-sided bound of its increments. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SpinGlass.Aff
variable {S Ω₁ Ω₂ : Type} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
  [Nonempty S] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁}
  [IsProbabilityMeasure P₁] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂] {g : Ω₂ → S → ℝ}
  {D : S → S → ℝ}

/-- The free energy at the amplitude `y`, with a part `F` that does not depend on `y`. -/
def level (F : Ω₁ → ℝ) (μ : Ω₁ → ProbabilityMeasure S) (D : S → S → ℝ) (g : Ω₂ → S → ℝ) (y : ℝ)
    (z : Ω₁ × Ω₂) : ℝ := F z.1 + logMean (μ z.1 : Measure S) (wick D y (g z.2))

/-- The mean over `l` replicas and all randomness. -/
def total (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) (μ : Ω₁ → ProbabilityMeasure S) (D : S → S → ℝ)
    (g : Ω₂ → S → ℝ) (y : ℝ) (l : ℕ) (f : (Fin l → S) → ℝ) : ℝ :=
  ∫ z, samples (boost (μ z.1 : Measure S) (wick D y (g z.2)) : Measure S) l f ∂P₁.prod P₂

private lemma abs_integral_le_one {X : Type*} [MeasurableSpace X]
    (Q : Measure X) [IsProbabilityMeasure Q] (u : X → ℝ)
    (hu : ∀ x, |u x| ≤ 1) :
    |∫ x, u x ∂Q| ≤ 1 := by
  calc
    |∫ x, u x ∂Q| ≤ ∫ x, |u x| ∂Q := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := Q) u)
    _ ≤ ∫ _ : X, (1 : ℝ) ∂Q :=
      integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun x => abs_nonneg (u x))
        (integrable_const (1 : ℝ))
        (Filter.Eventually.of_forall hu)
    _ = 1 := by simp

private lemma total_one (μ : Ω₁ → ProbabilityMeasure S) (y : ℝ) (l : ℕ) :
    total P₁ P₂ μ D g y l (fun _ => 1) = 1 := by
  simp [total, samples]

private lemma abs_total_le_one (μ : Ω₁ → ProbabilityMeasure S) (y : ℝ) (l : ℕ)
    {f : (Fin l → S) → ℝ} (hf : ∀ s, |f s| ≤ 1) :
    |total P₁ P₂ μ D g y l f| ≤ 1 := by
  unfold total
  apply abs_integral_le_one
  intro z
  unfold samples
  exact abs_integral_le_one _ f hf

private lemma measurableSet_integrable_countable
    {X : Type*} [MeasurableSpace X] {ν : X → ProbabilityMeasure S}
    (hν : Measurable ν) {u : X → S → ℝ}
    (hu : ∀ s, Measurable fun x => u x s) :
    MeasurableSet {x : X | Integrable (u x) (ν x : Measure S)} := by
  classical
  have hν' : Measurable (fun x : X => (ν x : Measure S)) :=
    measurable_subtype_coe.comp hν
  have hsum : Measurable (fun x : X =>
      ∑' s : S, ‖u x s‖ₑ * (ν x : Measure S) {s}) := by
    exact Measurable.ennreal_tsum fun s =>
      (hu s).enorm.mul
        ((Measure.measurable_coe (measurableSet_singleton s)).comp hν')
  have heq :
      {x : X | Integrable (u x) (ν x : Measure S)} =
        {x : X | (∑' s : S, ‖u x s‖ₑ * (ν x : Measure S) {s}) < ⊤} := by
    ext x
    change Integrable (u x) (ν x : Measure S) ↔
      (∑' s : S, ‖u x s‖ₑ * (ν x : Measure S) {s}) < ⊤
    constructor
    · intro hx
      have hh : (∫⁻ s, ‖u x s‖ₑ ∂(ν x : Measure S)) < ⊤ := hx.2
      simpa only [lintegral_countable', mul_comm] using hh
    · intro hx
      refine ⟨(measurable_of_countable (u x)).aestronglyMeasurable, ?_⟩
      change (∫⁻ s, ‖u x s‖ₑ ∂(ν x : Measure S)) < ⊤
      simpa only [lintegral_countable', mul_comm] using hx
  rw [heq]
  exact measurableSet_lt hsum measurable_const

/-- The mean of the partition function. -/
private lemma part_mean (hg : GaussField P₂ g D) (μ : Measure S) [IsProbabilityMeasure μ]
    (t : ℝ) : Integrable (fun ω => ∫ s, Real.exp (wick D t (g ω) s) ∂μ) P₂ ∧
      ∫ ω, (∫ s, Real.exp (wick D t (g ω) s) ∂μ) ∂P₂ ≤ 1 := by
  have h1 : ∀ s, Integrable (fun ω => Real.exp (wick D t (g ω) s)) P₂ ∧
      ∫ ω, Real.exp (wick D t (g ω) s) ∂P₂ = 1 := fun s => by
    obtain ⟨hi, hv⟩ := exp_pair hg t 0 s s
    have he : (fun ω => Real.exp (wick D t (g ω) s)) = fun ω =>
        Real.exp (-(t ^ 2 * D s s / 2)) * Real.exp (t * g ω s + 0 * g ω s) := by
      funext ω
      rw [← Real.exp_add]
      congr 1
      unfold wick
      ring
    rw [he]
    refine ⟨hi.const_mul _, ?_⟩
    rw [integral_const_mul, hv, ← Real.exp_add, ← Real.exp_zero]
    congr 1
    ring
  have hm : Measurable (Function.uncurry fun ω s => Real.exp (wick D t (g ω) s)) :=
    measurable_from_prod_countable_left fun s => by
      change Measurable fun ω => Real.exp (t * g ω s - t ^ 2 * D s s / 2)
      exact (((hg.meas s).const_mul t).sub_const (t ^ 2 * D s s / 2)).exp
  have hint : Integrable (Function.uncurry fun ω s => Real.exp (wick D t (g ω) s))
      (P₂.prod μ) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).2
      ⟨Filter.Eventually.of_forall fun s => (h1 s).1, ?_⟩
    refine (integrable_const (1 : ℝ)).congr (Filter.Eventually.of_forall fun s => ?_)
    simp only [Function.uncurry, Real.norm_eq_abs, Real.abs_exp]
    exact (h1 s).2.symm
  refine ⟨hint.integral_prod_left, ?_⟩
  rw [integral_integral_swap hint]
  simp only [(h1 _).2]
  simp

private lemma level_integrable (hg : GaussField P₂ g D)
    (hD : ∀ s t, |D s t| ≤ 1)
    {F : Ω₁ → ℝ} (hF : Integrable F P₁)
    {μ : Ω₁ → ProbabilityMeasure S} (hμ : Measurable μ) (t : ℝ) :
    Integrable (level F μ D g t) (P₁.prod P₂) := by
  have hwm : ∀ s, Measurable fun z : Ω₁ × Ω₂ => Real.exp (wick D t (g z.2) s) := fun s => by
    unfold wick
    exact ((((hg.meas s).comp measurable_snd).const_mul t).sub_const _).exp
  have hZm : Measurable fun z : Ω₁ × Ω₂ =>
      ∫ s, Real.exp (wick D t (g z.2) s) ∂(μ z.1 : Measure S) :=
    integral_measurable (ν := fun z : Ω₁ × Ω₂ => (μ z.1 : Measure S))
      (measurable_subtype_coe.comp (hμ.comp measurable_fst)) hwm
  have hLm : Measurable fun z : Ω₁ × Ω₂ => logMean (μ z.1 : Measure S) (wick D t (g z.2)) :=
    Real.measurable_log.comp hZm
  refine (hF.comp_fst P₂).add ?_
  refine (integrable_prod_iff hLm.aestronglyMeasurable).2
    ⟨Filter.Eventually.of_forall fun x => (mix_log (μ x : Measure S) hg hD t).1, ?_⟩
  refine Integrable.of_bound
    (hLm.stronglyMeasurable.norm.integral_prod_right').aestronglyMeasurable
    (2 + t ^ 2 * 1 / 2) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  obtain ⟨hL, -, hL2⟩ := mix_log (μ x : Measure S) hg hD t
  obtain ⟨hZ, hZ1⟩ := part_mean hg (μ x : Measure S) t
  have hb := integral_mono hL.norm ((hZ.const_mul 2).sub hL) fun ω => by
    have hZ0 : 0 ≤ ∫ s, Real.exp (wick D t (g ω) s) ∂(μ x : Measure S) :=
      integral_nonneg fun s => (Real.exp_pos _).le
    have h1 : logMean (μ x : Measure S) (wick D t (g ω)) ≤
        ∫ s, Real.exp (wick D t (g ω) s) ∂(μ x : Measure S) := Real.log_le_self hZ0
    simp only [Pi.sub_apply, Real.norm_eq_abs]
    rw [abs_le]
    constructor <;> linarith
  refine hb.trans ?_
  have he : ∫ ω, ((fun ω => 2 * ∫ s, Real.exp (wick D t (g ω) s) ∂(μ x : Measure S)) -
      fun ω => logMean (μ x : Measure S) (wick D t (g ω))) ω ∂P₂ =
      2 * ∫ ω, (∫ s, Real.exp (wick D t (g ω) s) ∂(μ x : Measure S)) ∂P₂ -
        ∫ ω, logMean (μ x : Measure S) (wick D t (g ω)) ∂P₂ := by
    simp only [Pi.sub_apply]
    rw [integral_sub (hZ.const_mul 2) hL, integral_const_mul]
  rw [he]
  linarith

private lemma ae_integrable_wick (hg : GaussField P₂ g D)
    (hD : ∀ s t, |D s t| ≤ 1)
    {μ : Ω₁ → ProbabilityMeasure S} (hμ : Measurable μ) (t : ℝ) :
    ∀ᵐ z ∂P₁.prod P₂,
      Integrable (fun s => Real.exp (wick D t (g z.2) s)) (μ z.1 : Measure S) := by
  have hp : MeasurableSet {z : Ω₁ × Ω₂ |
      Integrable (fun s => Real.exp (wick D t (g z.2) s)) (μ z.1 : Measure S)} := by
    apply measurableSet_integrable_countable (hμ.comp measurable_fst)
    intro s
    change Measurable (fun z : Ω₁ × Ω₂ =>
      Real.exp (t * g z.2 s - t ^ 2 * D s s / 2))
    exact ((measurable_const.mul ((hg.meas s).comp measurable_snd)).sub
      measurable_const).exp
  apply (Measure.ae_prod_iff_ae_ae hp).2
  exact Filter.Eventually.of_forall fun x =>
    (mix_integrable (μ x : Measure S) hg hD t 0).mono fun _ h => h.1

private lemma energy_int (ν : ProbabilityMeasure S)
    (v : S → ℝ) (y a : ℝ) (hdiag : ∀ s, D s s ≤ 1)
    (hm : Integrable (fun s => Real.exp (wick D (y - 1) v s)) (ν : Measure S))
    (hy : Integrable (fun s => Real.exp (wick D y v s)) (ν : Measure S))
    (hp : Integrable (fun s => Real.exp (wick D (y + 1) v s)) (ν : Measure S)) :
    Integrable (fun s => |v s - y * D s s - a|) (boost (ν : Measure S) (wick D y v) : Measure S) ∧
    ∫ s, |v s - y * D s s - a| ∂(boost (ν : Measure S) (wick D y v) : Measure S) ≤
      Real.log 2 +
        max ((1 / 2 : ℝ) + logMean (ν : Measure S) (wick D (y + 1) v) -
          logMean (ν : Measure S) (wick D y v) - a) 0 +
        max ((1 / 2 : ℝ) + logMean (ν : Measure S) (wick D (y - 1) v) -
          logMean (ν : Measure S) (wick D y v) + a) 0 := by
  have hG := boost_tilted hy
  set G : Measure S := (boost (ν : Measure S) (wick D y v) : Measure S) with hGd
  set p := (1 / 2 : ℝ) + logMean (ν : Measure S) (wick D (y + 1) v) -
    logMean (ν : Measure S) (wick D y v) - a with hpd
  set q := (1 / 2 : ℝ) + logMean (ν : Measure S) (wick D (y - 1) v) -
    logMean (ν : Measure S) (wick D y v) + a with hqd
  have mc : ∀ u : S → ℝ, AEStronglyMeasurable u G := fun u =>
    (measurable_of_countable u).aestronglyMeasurable
  have hZ := integral_exp_pos hy
  -- a ratio of two partition functions
  have hr : ∀ t : ℝ, Integrable (fun s => Real.exp (wick D t v s)) (ν : Measure S) →
      Integrable (fun s => Real.exp (wick D t v s - wick D y v s)) G ∧
      ∫ s, Real.exp (wick D t v s - wick D y v s) ∂G =
        Real.exp (logMean (ν : Measure S) (wick D t v) - logMean (ν : Measure S) (wick D y v)) := by
    intro t ht
    have e1 : ∀ s, Real.exp (wick D y v s) * Real.exp (wick D t v s - wick D y v s) =
        Real.exp (wick D t v s) := fun s => by rw [← Real.exp_add]; congr 1; ring
    constructor
    · rw [hG, integrable_tilted_iff hy]
      simpa only [smul_eq_mul, e1] using ht
    · rw [hG, integral_exp_tilted]
      have e2 : ∀ s, (wick D y v + fun s => wick D t v s - wick D y v s) s = wick D t v s :=
        fun s => by simp
      simp only [e2]
      unfold logMean
      rw [Real.exp_sub, Real.exp_log (integral_exp_pos ht), Real.exp_log hZ]
  obtain ⟨i1, v1⟩ := hr _ hp
  obtain ⟨i2, v2⟩ := hr _ hm
  have b1 : ∀ s, Real.exp (v s - y * D s s - a) ≤
      Real.exp (1 / 2 - a) * Real.exp (wick D (y + 1) v s - wick D y v s) := fun s => by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := hdiag s
    unfold wick
    nlinarith
  have b2 : ∀ s, Real.exp (-(v s - y * D s s - a)) ≤
      Real.exp (1 / 2 + a) * Real.exp (wick D (y - 1) v s - wick D y v s) := fun s => by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := hdiag s
    unfold wick
    nlinarith
  set M := Real.exp p + Real.exp q with hM
  have hM0 : 0 < M := by positivity
  set R : S → ℝ := fun s => M⁻¹ * (Real.exp (1 / 2 - a) *
    Real.exp (wick D (y + 1) v s - wick D y v s) + Real.exp (1 / 2 + a) *
      Real.exp (wick D (y - 1) v s - wick D y v s)) + (Real.log M - 1) with hR
  have iR0 : Integrable (fun s => Real.exp (1 / 2 - a) *
      Real.exp (wick D (y + 1) v s - wick D y v s) + Real.exp (1 / 2 + a) *
        Real.exp (wick D (y - 1) v s - wick D y v s)) G :=
    (i1.const_mul (Real.exp (1 / 2 - a))).add (i2.const_mul (Real.exp (1 / 2 + a)))
  have iR : Integrable R G := (iR0.const_mul M⁻¹).add (integrable_const _)
  have hXR : ∀ s, |v s - y * D s s - a| ≤ R s := fun s => by
    have h1 := Real.add_one_le_exp (|v s - y * D s s - a| - Real.log M)
    rw [Real.exp_sub, Real.exp_log hM0, div_eq_inv_mul] at h1
    have h2 : Real.exp |v s - y * D s s - a| ≤ Real.exp (v s - y * D s s - a) +
        Real.exp (-(v s - y * D s s - a)) := by
      rcases abs_cases (v s - y * D s s - a) with h | h <;> rw [h.1]
      · linarith [Real.exp_pos (-(v s - y * D s s - a))]
      · linarith [Real.exp_pos (v s - y * D s s - a)]
    have h3 := mul_le_mul_of_nonneg_left (h2.trans (add_le_add (b1 s) (b2 s)))
      (inv_pos.2 hM0).le
    simp only [hR]
    linarith
  have hiX : Integrable (fun s => |v s - y * D s s - a|) G :=
    iR.mono' (mc _) (Filter.Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_abs]; exact hXR s)
  refine ⟨hiX, (integral_mono hiX iR hXR).trans ?_⟩
  have hval : ∫ s, R s ∂G = Real.log M := by
    have e1 : ∫ s, R s ∂G = M⁻¹ * (Real.exp (1 / 2 - a) *
        Real.exp (logMean (ν : Measure S) (wick D (y + 1) v) -
          logMean (ν : Measure S) (wick D y v)) + Real.exp (1 / 2 + a) *
        Real.exp (logMean (ν : Measure S) (wick D (y - 1) v) -
          logMean (ν : Measure S) (wick D y v))) + (Real.log M - 1) := by
      simp only [hR]
      rw [integral_add (iR0.const_mul M⁻¹) (integrable_const _), integral_const_mul]
      rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
        v1, v2]
      simp
    rw [e1, ← Real.exp_add, ← Real.exp_add]
    have e2 : 1 / 2 - a + (logMean (ν : Measure S) (wick D (y + 1) v) -
        logMean (ν : Measure S) (wick D y v)) = p := by rw [hpd]; ring
    have e3 : 1 / 2 + a + (logMean (ν : Measure S) (wick D (y - 1) v) -
        logMean (ν : Measure S) (wick D y v)) = q := by rw [hqd]; ring
    rw [e2, e3, ← hM, inv_mul_cancel₀ hM0.ne']
    ring
  rw [hval]
  have hle : M ≤ 2 * Real.exp (max p 0 + max q 0) := by
    have h1 : Real.exp p ≤ Real.exp (max p 0 + max q 0) :=
      Real.exp_le_exp.2 (by linarith [le_max_left p 0, le_max_right q 0])
    have h2 : Real.exp q ≤ Real.exp (max p 0 + max q 0) :=
      Real.exp_le_exp.2 (by linarith [le_max_left q 0, le_max_right p 0])
    linarith
  refine (Real.log_le_log hM0 hle).trans (le_of_eq ?_)
  rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
  ring

private lemma samples_abs_energy_le_log (ν : ProbabilityMeasure S)
    (v : S → ℝ) (y a : ℝ) (hdiag : ∀ s, D s s ≤ 1)
    (hm : Integrable (fun s => Real.exp (wick D (y - 1) v s)) (ν : Measure S))
    (hy : Integrable (fun s => Real.exp (wick D y v s)) (ν : Measure S))
    (hp : Integrable (fun s => Real.exp (wick D (y + 1) v s)) (ν : Measure S)) :
    samples (boost (ν : Measure S) (wick D y v) : Measure S) 1
        (fun s => |v (s 0) - y * D (s 0) (s 0) - a|) ≤
      Real.log 2 +
        max ((1 / 2 : ℝ) + logMean (ν : Measure S) (wick D (y + 1) v) -
          logMean (ν : Measure S) (wick D y v) - a) 0 +
        max ((1 / 2 : ℝ) + logMean (ν : Measure S) (wick D (y - 1) v) -
          logMean (ν : Measure S) (wick D y v) + a) 0 := by
  refine le_trans (le_of_eq ?_) (energy_int ν v y a hdiag hm hy hp).2
  exact marginal (boost (ν : Measure S) (wick D y v) : Measure S) (0 : Fin 1)
    fun s => |v s - y * D s s - a|

/-- The Gibbs mean of `|g - y D - a|`. -/
theorem energy_deviation (hg : GaussField P₂ g D) (hD : ∀ s t, |D s t| ≤ 1)
    {F : Ω₁ → ℝ} (hF : Integrable F P₁) {μ : Ω₁ → ProbabilityMeasure S} (hμ : Measurable μ)
    {y a Λ : ℝ}
    (hfl : ∀ t : ℝ, t = y - 1 ∨ t = y ∨ t = y + 1 →
      ∫ z, |level F μ D g t z - ∫ z', level F μ D g t z' ∂P₁.prod P₂| ∂P₁.prod P₂ ≤ Λ)
    (hup : ∫ z, level F μ D g (y + 1) z ∂P₁.prod P₂ ≤
      ∫ z, level F μ D g y z ∂P₁.prod P₂ + a + 16)
    (hdn : ∫ z, level F μ D g (y - 1) z ∂P₁.prod P₂ ≤
      ∫ z, level F μ D g y z ∂P₁.prod P₂ - a + 16) :
    ∫ z, samples (boost (μ z.1 : Measure S) (wick D y (g z.2)) : Measure S) 1
      (fun s => |g z.2 (s 0) - y * D (s 0) (s 0) - a|) ∂P₁.prod P₂ ≤ 34 + 4 * Λ := by
  let Q := P₁.prod P₂
  let m : ℝ → ℝ := fun t => ∫ z, level F μ D g t z ∂Q
  let δ : ℝ → Ω₁ × Ω₂ → ℝ := fun t z => |level F μ D g t z - m t|
  have hδ (t : ℝ) : Integrable (δ t) Q := by
    exact ((level_integrable hg hD hF hμ t).sub (integrable_const (m t))).abs
  have hδnonneg (t : ℝ) (z : Ω₁ × Ω₂) : 0 ≤ δ t z := abs_nonneg _
  have hmup : m (y + 1) ≤ m y + a + 16 := hup
  have hmdn : m (y - 1) ≤ m y - a + 16 := hdn
  have hlogtwo : Real.log (2 : ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  let R : Ω₁ × Ω₂ → ℝ :=
    fun z => 34 + δ (y + 1) z + δ (y - 1) z + 2 * δ y z
  have hR : Integrable R Q :=
    (((integrable_const (34 : ℝ)).add (hδ (y + 1))).add
      (hδ (y - 1))).add ((hδ y).const_mul 2)
  have hupper :
      ∀ᵐ z ∂Q,
        samples (boost (μ z.1 : Measure S) (wick D y (g z.2)) : Measure S) 1
          (fun s => |g z.2 (s 0) - y * D (s 0) (s 0) - a|) ≤ R z := by
    filter_upwards
      [ae_integrable_wick (P₁ := P₁) hg hD hμ (y - 1),
       ae_integrable_wick (P₁ := P₁) hg hD hμ y,
       ae_integrable_wick (P₁ := P₁) hg hD hμ (y + 1)] with z hzminus hzy hzplus
    have hlocal := samples_abs_energy_le_log (D := D) (μ z.1) (g z.2) y a
      (fun s => (le_abs_self (D s s)).trans (hD s s)) hzminus hzy hzplus
    have hdplus :
        level F μ D g (y + 1) z - m (y + 1) ≤ δ (y + 1) z :=
      le_abs_self _
    have hdminus :
        level F μ D g (y - 1) z - m (y - 1) ≤ δ (y - 1) z :=
      le_abs_self _
    have hdy : -(level F μ D g y z - m y) ≤ δ y z := neg_le_abs _
    have hp :
        (1 / 2 : ℝ) + logMean (μ z.1 : Measure S) (wick D (y + 1) (g z.2)) -
            logMean (μ z.1 : Measure S) (wick D y (g z.2)) - a ≤
          (33 / 2 : ℝ) + δ (y + 1) z + δ y z := by
      dsimp only [δ, level] at hdplus hdy ⊢
      linarith only [hdplus, hdy, hmup]
    have hm :
        (1 / 2 : ℝ) + logMean (μ z.1 : Measure S) (wick D (y - 1) (g z.2)) -
            logMean (μ z.1 : Measure S) (wick D y (g z.2)) + a ≤
          (33 / 2 : ℝ) + δ (y - 1) z + δ y z := by
      dsimp only [δ, level] at hdminus hdy ⊢
      linarith only [hdminus, hdy, hmdn]
    have hmaxp :
        max ((1 / 2 : ℝ) +
          logMean (μ z.1 : Measure S) (wick D (y + 1) (g z.2)) -
          logMean (μ z.1 : Measure S) (wick D y (g z.2)) - a) 0 ≤
          (33 / 2 : ℝ) + δ (y + 1) z + δ y z :=
      max_le hp (by linarith [hδnonneg (y + 1) z, hδnonneg y z])
    have hmaxm :
        max ((1 / 2 : ℝ) +
          logMean (μ z.1 : Measure S) (wick D (y - 1) (g z.2)) -
          logMean (μ z.1 : Measure S) (wick D y (g z.2)) + a) 0 ≤
          (33 / 2 : ℝ) + δ (y - 1) z + δ y z :=
      max_le hm (by linarith [hδnonneg (y - 1) z, hδnonneg y z])
    dsimp only [R]
    linarith only [hlocal, hmaxp, hmaxm, hlogtwo]
  have hRint :
      ∫ z, R z ∂Q =
        34 + (∫ z, δ (y + 1) z ∂Q) + (∫ z, δ (y - 1) z ∂Q) +
          2 * (∫ z, δ y z ∂Q) := by
    dsimp only [R]
    rw [integral_add
      (f := fun z => (34 : ℝ) + δ (y + 1) z + δ (y - 1) z)
      (g := fun z => 2 * δ y z)
      (((integrable_const (34 : ℝ)).add (hδ (y + 1))).add (hδ (y - 1)))
      ((hδ y).const_mul 2)]
    rw [integral_add
      (f := fun z => (34 : ℝ) + δ (y + 1) z)
      (g := fun z => δ (y - 1) z)
      ((integrable_const (34 : ℝ)).add (hδ (y + 1))) (hδ (y - 1))]
    rw [integral_add
      (f := fun _ : Ω₁ × Ω₂ => (34 : ℝ))
      (g := fun z => δ (y + 1) z)
      (integrable_const (34 : ℝ)) (hδ (y + 1))]
    rw [integral_const_mul]
    simp
  have hflplus : (∫ z, δ (y + 1) z ∂Q) ≤ Λ :=
    hfl (y + 1) (Or.inr (Or.inr rfl))
  have hflminus : (∫ z, δ (y - 1) z ∂Q) ≤ Λ :=
    hfl (y - 1) (Or.inl rfl)
  have hflbase : (∫ z, δ y z ∂Q) ≤ Λ :=
    hfl y (Or.inr (Or.inl rfl))
  calc
    ∫ z, samples (boost (μ z.1 : Measure S) (wick D y (g z.2)) : Measure S) 1
        (fun s => |g z.2 (s 0) - y * D (s 0) (s 0) - a|) ∂P₁.prod P₂ ≤
        ∫ z, R z ∂Q := by
      refine integral_mono_of_nonneg ?_ hR hupper
      exact Filter.Eventually.of_forall fun z =>
        integral_nonneg fun s => abs_nonneg _
    _ = 34 + (∫ z, δ (y + 1) z ∂Q) + (∫ z, δ (y - 1) z ∂Q) +
        2 * (∫ z, δ y z ∂Q) := hRint
    _ ≤ 34 + 4 * Λ := by
      linarith only [hflplus, hflminus, hflbase]

private lemma centered_ibp_estimate (hg : GaussField P₂ g D)
    (hD : ∀ s t, |D s t| ≤ 1)
    {μ : Ω₁ → ProbabilityMeasure S} (hμ : Measurable μ)
    (y a : ℝ) (l : ℕ)
    {f : (Fin (l + 1) → S) → ℝ} (hf : ∀ s, |f s| ≤ 1) :
    |-y * total P₁ P₂ μ D g y (l + 2)
        (fun s => f (fun b => s b.castSucc) *
          ((l + 1) * D (s 0) (s (Fin.last (l + 1))) -
            ∑ b : Fin l, D (s 0) (s b.succ.castSucc))) -
        a * total P₁ P₂ μ D g y (l + 1) f| ≤
      ∫ z, samples (boost (μ z.1 : Measure S) (wick D y (g z.2)) : Measure S) 1
        (fun s => |g z.2 (s 0) - y * D (s 0) (s 0) - a|) ∂P₁.prod P₂ := by
  classical
  set Q := P₁.prod P₂ with hQ
  set G : Ω₁ × Ω₂ → ProbabilityMeasure S := fun z =>
    boost (μ z.1 : Measure S) (wick D y (g z.2)) with hGd
  have hGm : Measurable G := by
    refine boost_measurable (fun s => ?_) fun s => ?_
    · exact (Measure.measurable_coe (measurableSet_singleton s)).comp
        (measurable_subtype_coe.comp (hμ.comp measurable_fst))
    · unfold wick
      exact (((hg.meas s).comp measurable_snd).const_mul y).sub_const _
  -- means over the samples are measurable
  have sm : ∀ (n : ℕ) (u : Ω₁ × Ω₂ → (Fin n → S) → ℝ), (∀ s, Measurable fun z => u z s) →
      Measurable fun z => samples (G z : Measure S) n (u z) := fun n u hu =>
    integral_measurable (pi_measurable hGm n) hu
  have gm : ∀ s : S, Measurable fun z : Ω₁ × Ω₂ => g z.2 s := fun s =>
    (hg.meas s).comp measurable_snd
  set E : Ω₁ × Ω₂ → ℝ := fun z => ∫ s, |g z.2 s - y * D s s - a| ∂(G z : Measure S) with hE
  have hEs : ∀ z, samples (G z : Measure S) 1
      (fun s => |g z.2 (s 0) - y * D (s 0) (s 0) - a|) = E z := fun z =>
    marginal (G z : Measure S) (0 : Fin 1) fun s => |g z.2 s - y * D s s - a|
  have hE0 : ∀ z, 0 ≤ E z := fun z => integral_nonneg fun s => abs_nonneg _
  have hdiag : ∀ s, D s s ≤ 1 := fun s => (le_abs_self _).trans (hD s s)
  have hae : ∀ᵐ z ∂Q, Integrable (fun s => |g z.2 s - y * D s s - a|) (G z : Measure S) ∧
      E z ≤ Real.log 2 +
        max ((1 / 2 : ℝ) + logMean (μ z.1 : Measure S) (wick D (y + 1) (g z.2)) -
          logMean (μ z.1 : Measure S) (wick D y (g z.2)) - a) 0 +
        max ((1 / 2 : ℝ) + logMean (μ z.1 : Measure S) (wick D (y - 1) (g z.2)) -
          logMean (μ z.1 : Measure S) (wick D y (g z.2)) + a) 0 := by
    filter_upwards
      [ae_integrable_wick (P₁ := P₁) hg hD hμ (y - 1),
       ae_integrable_wick (P₁ := P₁) hg hD hμ y,
       ae_integrable_wick (P₁ := P₁) hg hD hμ (y + 1)] with z z1 z2 z3
    exact energy_int (μ z.1) (g z.2) y a hdiag z1 z2 z3
  have hlev : ∀ t : ℝ, Integrable
      (fun z : Ω₁ × Ω₂ => logMean (μ z.1 : Measure S) (wick D t (g z.2))) Q := fun t => by
    have h := level_integrable hg hD (integrable_zero Ω₁ ℝ P₁) hμ t
    refine h.congr (Filter.Eventually.of_forall fun z => ?_)
    simp [level]
  have hEm : Measurable E :=
    integral_measurable (ν := fun z => (G z : Measure S)) (measurable_subtype_coe.comp hGm) fun s =>
      (((gm s).sub_const _).sub_const _).norm
  have hEi : Integrable E Q := by
    have hb := ((integrable_const (μ := Q) (Real.log 2)).add
      ((((integrable_const (μ := Q) (1 / 2 : ℝ)).add (hlev (y + 1))).sub (hlev y)).sub
        (integrable_const a)).pos_part).add
      ((((integrable_const (μ := Q) (1 / 2 : ℝ)).add (hlev (y - 1))).sub (hlev y)).add
        (integrable_const a)).pos_part
    refine hb.mono' hEm.aestronglyMeasurable ?_
    filter_upwards [hae] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (hE0 z)]
    exact hz.2
  -- the mean of `f (g - y D)`
  set w : Ω₁ × Ω₂ → ℝ := fun z => samples (G z : Measure S) (l + 1)
    (fun s => f s * (g z.2 (s 0) - y * D (s 0) (s 0))) with hw
  set u : Ω₁ × Ω₂ → ℝ := fun z => samples (G z : Measure S) (l + 1) f with hu
  have hum : Measurable u := sm (l + 1) (fun _ => f) fun _ => measurable_const
  have hu1 : ∀ z, |u z| ≤ 1 := fun z => abs_integral_le_one _ f hf
  have hui : Integrable u Q := Integrable.of_bound hum.aestronglyMeasurable 1
    (Filter.Eventually.of_forall hu1)
  have hwm : Measurable w := sm (l + 1)
    (fun z s => f s * (g z.2 (s 0) - y * D (s 0) (s 0))) fun s =>
      ((gm (s 0)).sub_const _).const_mul _
  have hwu : ∀ᵐ z ∂Q, |w z - a * u z| ≤ E z := by
    filter_upwards [hae] with z hz
    set π : Measure (Fin (l + 1) → S) := Measure.pi fun _ => (G z : Measure S) with hπ
    have k1 : Integrable (fun s : Fin (l + 1) → S =>
        |g z.2 (s 0) - y * D (s 0) (s 0) - a|) π :=
      marginal_int (G z : Measure S) (0 : Fin (l + 1)) hz.1
    have mc : ∀ φ : (Fin (l + 1) → S) → ℝ, AEStronglyMeasurable φ π := fun φ =>
      (measurable_of_countable φ).aestronglyMeasurable
    have k2 : Integrable (fun s : Fin (l + 1) → S =>
        f s * (g z.2 (s 0) - y * D (s 0) (s 0) - a)) π := by
      refine k1.mono' (mc _) (Filter.Eventually.of_forall fun s => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hf s)
    have k3 : Integrable f π := Integrable.of_bound (mc f) 1 (Filter.Eventually.of_forall hf)
    have e1 : w z - a * u z = ∫ s, f s * (g z.2 (s 0) - y * D (s 0) (s 0) - a) ∂π := by
      have e2 : w z = ∫ s, (f s * (g z.2 (s 0) - y * D (s 0) (s 0) - a) + a * f s) ∂π :=
        integral_congr_ae (Filter.Eventually.of_forall fun s => by ring)
      rw [e2, integral_add k2 (k3.const_mul a), integral_const_mul]
      exact add_sub_cancel_right _ _
    rw [e1]
    have e3 := norm_integral_le_of_norm_le k1 (Filter.Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hf s) :
        ∀ᵐ s ∂π, ‖f s * (g z.2 (s 0) - y * D (s 0) (s 0) - a)‖ ≤
          |g z.2 (s 0) - y * D (s 0) (s 0) - a|)
    rw [Real.norm_eq_abs] at e3
    refine e3.trans (le_of_eq ?_)
    exact marginal (G z : Measure S) (0 : Fin (l + 1)) fun s => |g z.2 s - y * D s s - a|
  have hwi : Integrable w Q := by
    have h1 : Integrable (fun z => w z - a * u z) Q :=
      hEi.mono' (hwm.sub (hum.const_mul a)).aestronglyMeasurable hwu
    refine (h1.add (hui.const_mul a)).congr (Filter.Eventually.of_forall fun z => ?_)
    simp
  -- integration by parts for every value of the first source
  set r : (Fin (l + 2) → S) → ℝ := fun s => f (fun b => s b.castSucc) *
    (∑ b : Fin l, D (s 0) (s b.succ.castSucc) -
      (l + 1) * D (s 0) (s (Fin.last (l + 1)))) with hr
  have hrb : ∀ s, |r s| ≤ l + (l + 1) := fun s => by
    rw [hr, abs_mul]
    have h1 : |∑ b : Fin l, D (s 0) (s b.succ.castSucc) -
        (l + 1) * D (s 0) (s (Fin.last (l + 1)))| ≤ (l : ℝ) + (l + 1) := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum fun b _ => hD _ _).trans (le_of_eq ?_)
        simp
      · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ l + 1)]
        exact mul_le_of_le_one_right (by positivity) (hD _ _)
    calc _ ≤ 1 * ((l : ℝ) + (l + 1)) := mul_le_mul (hf _) h1 (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hrm : Measurable fun z => samples (G z : Measure S) (l + 2) r :=
    sm (l + 2) (fun _ => r) fun _ => measurable_const
  have hri : Integrable (fun z => samples (G z : Measure S) (l + 2) r) Q := by
    refine Integrable.of_bound hrm.aestronglyMeasurable (l + (l + 1))
      (Filter.Eventually.of_forall fun z => ?_)
    refine (norm_integral_le_of_norm_le (integrable_const ((l : ℝ) + (l + 1)))
      (Filter.Eventually.of_forall hrb)).trans (le_of_eq ?_)
    simp
  have hibp : ∫ z, w z ∂Q = y * ∫ z, samples (G z : Measure S) (l + 2) r ∂Q := by
    rw [hQ, integral_prod _ hwi, integral_prod _ hri, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    exact ibp_countable (μ x : Measure S) hg hD y l hf
  have hneg : total P₁ P₂ μ D g y (l + 2)
        (fun s => f (fun b => s b.castSucc) *
          ((l + 1) * D (s 0) (s (Fin.last (l + 1))) -
            ∑ b : Fin l, D (s 0) (s b.succ.castSucc))) =
      -∫ z, samples (G z : Measure S) (l + 2) r ∂Q := by
    unfold total
    rw [← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [samples]
    rw [← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    simp only [hr]
    ring
  have hfin : -y * total P₁ P₂ μ D g y (l + 2)
        (fun s => f (fun b => s b.castSucc) *
          ((l + 1) * D (s 0) (s (Fin.last (l + 1))) -
            ∑ b : Fin l, D (s 0) (s b.succ.castSucc))) -
        a * total P₁ P₂ μ D g y (l + 1) f = ∫ z, (w z - a * u z) ∂Q := by
    rw [hneg, integral_sub hwi (hui.const_mul a), integral_const_mul, hibp]
    simp only [total, hu, hGd, hQ]
    ring
  rw [hfin]
  have h5 := norm_integral_le_of_norm_le (f := fun z => w z - a * u z) hEi hwu
  rw [Real.norm_eq_abs] at h5
  refine h5.trans (le_of_eq ?_)
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => (hEs z).symm)

private lemma gg_algebra {A B C a y K : ℝ}
    (hy : 0 < y) (hC : |C| ≤ 1)
    (hA : |-y * A - a * C| ≤ K) (hB : |-y * B - a| ≤ K) :
    |A - C * B| ≤ (2 * K) / y := by
  have hmul : |C * (-y * B - a)| ≤ K := by
    rw [abs_mul]
    calc
      |C| * |-y * B - a| ≤ 1 * K :=
        mul_le_mul hC hB (abs_nonneg _) (by norm_num)
      _ = K := one_mul _
  have hsum : |(-y * A - a * C) - C * (-y * B - a)| ≤ 2 * K := by
    calc
      |(-y * A - a * C) - C * (-y * B - a)| ≤
          |-y * A - a * C| + |C * (-y * B - a)| := by
        simpa only [sub_eq_add_neg, abs_neg] using
          (abs_add_le (-y * A - a * C) (-(C * (-y * B - a))))
      _ ≤ K + K := add_le_add hA hmul
      _ = 2 * K := by ring
  have hfactor :
      (-y * A - a * C) - C * (-y * B - a) = -y * (A - C * B) := by
    ring
  rw [hfactor, abs_mul, abs_neg, abs_of_pos hy] at hsum
  apply (le_div_iff₀ hy).2
  nlinarith only [hsum]

theorem gg_field (hg : GaussField P₂ g D) (hD : ∀ s t, |D s t| ≤ 1)
    {F : Ω₁ → ℝ} (hF : Integrable F P₁) {μ : Ω₁ → ProbabilityMeasure S} (hμ : Measurable μ)
    {y a Λ : ℝ} (hy : 0 < y)
    (hfl : ∀ t : ℝ, t = y - 1 ∨ t = y ∨ t = y + 1 →
      ∫ z, |level F μ D g t z - ∫ z', level F μ D g t z' ∂P₁.prod P₂| ∂P₁.prod P₂ ≤ Λ)
    (hup : ∫ z, level F μ D g (y + 1) z ∂P₁.prod P₂ ≤
      ∫ z, level F μ D g y z ∂P₁.prod P₂ + a + 16)
    (hdn : ∫ z, level F μ D g (y - 1) z ∂P₁.prod P₂ ≤
      ∫ z, level F μ D g y z ∂P₁.prod P₂ - a + 16)
    (l : ℕ) {f : (Fin (l + 1) → S) → ℝ} (hf : ∀ s, |f s| ≤ 1) :
    |total P₁ P₂ μ D g y (l + 2) (fun s => f (fun b => s b.castSucc) *
          ((l + 1) * D (s 0) (s (Fin.last (l + 1))) -
            ∑ b : Fin l, D (s 0) (s b.succ.castSucc))) -
        total P₁ P₂ μ D g y (l + 1) f * total P₁ P₂ μ D g y 2 (fun s => D (s 0) (s 1))| ≤
      (68 + 8 * Λ) / y := by
  have hE := energy_deviation hg hD hF hμ hfl hup hdn
  have hA := (centered_ibp_estimate hg hD hμ y a l hf).trans hE
  have hB₀ := (centered_ibp_estimate hg hD hμ y a 0
    (f := fun _ => (1 : ℝ)) (fun _ => by norm_num)).trans hE
  have hB :
      |-y * total P₁ P₂ μ D g y 2 (fun s => D (s 0) (s 1)) - a| ≤
        34 + 4 * Λ := by
    simpa [total_one, Fin.last] using hB₀
  have hf_total : |total P₁ P₂ μ D g y (l + 1) f| ≤ 1 :=
    abs_total_le_one μ y (l + 1) hf
  have hfinal := gg_algebra hy hf_total hA hB
  calc
    _ ≤ (2 * (34 + 4 * Λ)) / y := hfinal
    _ = (68 + 8 * Λ) / y := by ring

end SpinGlass.Aff
