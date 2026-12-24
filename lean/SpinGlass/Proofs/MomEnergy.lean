-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.MomDefs

/-! The energy of several replicas as a linear function of the independent Gaussian
variables, and its covariances. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass

variable {I : Type} [Fintype I]

theorem N_pos (N : Network) : (0 : ℝ) < N.n := by exact_mod_cast N.positive

/-- Small entries force many sites. -/
theorem one_le_mul (N : Network) {b : ℝ} (h : ∀ x y, N.S x y ≤ b) : 1 ≤ N.n * b := by
  have x : Site N := ⟨0, N.positive⟩
  calc (1 : ℝ) = ∑ y, N.S x y := (N.row x).symm
    _ ≤ ∑ _y : Site N, b := Finset.sum_le_sum fun y _ => h x y
    _ = N.n * b := by simp

/-- The coefficient of `√S_e g_e` in the energy of the replicas. -/
def pairSum (β : ℝ) (N : Network) (σ : I → Spin N) (e : Site N × Site N) : ℝ :=
  if e.1 < e.2 then β * ∑ a, signVal (σ a e.1) * signVal (σ a e.2) else 0

/-- The coefficient of `g_e` in the energy of the replicas. -/
def coef (β : ℝ) (N : Network) (σ : I → Spin N) (e : Site N × Site N) : ℝ :=
  Real.sqrt (N.S e.1 e.2) * pairSum β N σ e

theorem signVal_sq (b : Bool) : signVal b * signVal b = 1 := by cases b <;> simp [signVal]
theorem abs_signVal (b : Bool) : |signVal b| = 1 := by cases b <;> simp [signVal]

theorem spinProd_sq (N : Network) (σ τ : Spin N) (x : Site N) :
    spinProd N σ τ x * spinProd N σ τ x = 1 := by
  unfold spinProd
  calc _ = (signVal (σ x) * signVal (σ x)) * (signVal (τ x) * signVal (τ x)) := by ring
    _ = 1 := by rw [signVal_sq, signVal_sq, one_mul]

theorem abs_spinProd (N : Network) (σ τ : Spin N) (x : Site N) : |spinProd N σ τ x| = 1 := by
  unfold spinProd; rw [abs_mul, abs_signVal, abs_signVal, one_mul]

theorem energy_sum (β : ℝ) (N : Network) (g : Noise N) (σ : I → Spin N) :
    ∑ a, energy β N g (σ a) = ∑ e, coef β N σ e * g e := by
  simp only [energy, coef, pairSum]
  rw [← Finset.mul_sum, Finset.sum_comm, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : x < y
  · simp only [h, ite_true]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  · simp [h]

/-- A symmetric sum over all pairs from the sum over `x < y`. -/
theorem sum_lt_symm {n : ℕ} (f : Fin n → Fin n → ℝ) (hf : ∀ x y, f x y = f y x) :
    ∑ e : Fin n × Fin n, (if e.1 < e.2 then f e.1 e.2 else 0) =
      1 / 2 * (∑ x, ∑ y, f x y - ∑ x, f x x) := by
  have h : ∑ x, ∑ y, f x y = ∑ x, ∑ y, ((if x < y then f x y else 0) +
      (if y < x then f y x else 0) + if x = y then f x x else 0) := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rcases lt_trichotomy x y with h | h | h
    · simp [h, h.not_gt, h.ne]
    · subst h; simp
    · simp [h, h.not_gt, h.ne', hf x y]
  simp only [Finset.sum_add_distrib] at h
  rw [Finset.sum_comm (f := fun x y => if y < x then f y x else 0)] at h
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
  rw [Fintype.sum_prod_type]
  linarith

/-- The covariance form of the energies. The diagonal only gives a constant. -/
theorem pairSum_form (β : ℝ) (N : Network) {T : Site N → Site N → ℝ} (hT : ∀ x y, T x y = T y x)
    (σ τ : I → Spin N) :
    ∑ e : Site N × Site N, T e.1 e.2 * (pairSum β N σ e * pairSum β N τ e) =
      β ^ 2 / 2 * ∑ a, ∑ b, (N.n * quad N T (spinProd N (σ a) (τ b)) - ∑ x, T x x) := by
  have hn : (N.n : ℝ) ≠ 0 := by exact_mod_cast N.positive.ne'
  let f (x y : Site N) : ℝ := ∑ a, ∑ b, T x y * (spinProd N (σ a) (τ b) x * spinProd N (σ a) (τ b) y)
  have h1 : ∀ e : Site N × Site N, T e.1 e.2 * (pairSum β N σ e * pairSum β N τ e) =
      β ^ 2 * if e.1 < e.2 then f e.1 e.2 else 0 := by
    intro e
    simp only [pairSum, f]
    by_cases h : e.1 < e.2
    · simp only [h, ite_true]
      have : (∑ a, signVal (σ a e.1) * signVal (σ a e.2)) * (∑ b, signVal (τ b e.1) * signVal (τ b e.2)) =
          ∑ a, ∑ b, spinProd N (σ a) (τ b) e.1 * spinProd N (σ a) (τ b) e.2 := by
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        unfold spinProd; ring
      simp only [← Finset.mul_sum]
      rw [← this]; ring
    · simp [h]
  have hf : ∀ x y, f x y = f y x := by
    intro x y
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hT x y]; ring
  rw [Finset.sum_congr rfl fun e _ => h1 e, ← Finset.mul_sum, sum_lt_symm f hf]
  have h2 : ∑ x, ∑ y, f x y = ∑ a, ∑ b, N.n * quad N T (spinProd N (σ a) (τ b)) := by
    have : ∀ a b, (N.n : ℝ) * quad N T (spinProd N (σ a) (τ b)) =
        ∑ x, ∑ y, T x y * (spinProd N (σ a) (τ b) x * spinProd N (σ a) (τ b) y) := by
      intro a b
      unfold quad avg act
      rw [mul_div_cancel₀ _ hn]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    simp only [this, f]
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
  have h3 : ∑ x, f x x = ∑ _a : I, ∑ _b : I, ∑ x, T x x := by
    simp only [f, spinProd_sq, mul_one]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [h2, h3, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib]
  ring

theorem abs_act_le {n : ℕ} {T : Fin n → Fin n → ℝ} (hT : IsKernel T) {v : Fin n → ℝ} {c : ℝ}
    (hv : ∀ x, |v x| ≤ c) (x : Fin n) : |act T v x| ≤ c := by
  unfold act
  calc |∑ y, T x y * v y| ≤ ∑ y, |T x y * v y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, T x y * c := Finset.sum_le_sum fun y _ => by
        rw [abs_mul, abs_of_nonneg (hT.nonneg x y)]
        exact mul_le_mul_of_nonneg_left (hv y) (hT.nonneg x y)
    _ = c := by rw [← Finset.sum_mul, hT.row, one_mul]

theorem avg_le (N : Network) {v : Site N → ℝ} {c : ℝ} (hv : ∀ x, v x ≤ c) : avg N v ≤ c := by
  have hn : (0 : ℝ) < N.n := by exact_mod_cast N.positive
  unfold avg
  rw [div_le_iff₀ hn]
  calc ∑ x, v x ≤ ∑ _x : Site N, c := Finset.sum_le_sum fun x _ => hv x
    _ = c * N.n := by simp [mul_comm]

theorem quad_le_one (N : Network) {T : Site N → Site N → ℝ} (hT : IsKernel T) {v : Site N → ℝ}
    (hv : ∀ x, |v x| ≤ 1) : quad N T v ≤ 1 := by
  refine avg_le N fun x => (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_one₀ (hv x) (abs_nonneg _) (abs_act_le hT hv x)

/-- `β² k² n / 2` bounds the variance of the energy of `k` replicas. -/
theorem coef_sq_le (β : ℝ) (N : Network) (σ : I → Spin N) :
    ∑ e, coef β N σ e ^ 2 ≤ β ^ 2 * (Fintype.card I : ℝ) ^ 2 * N.n / 2 := by
  have hn : (0 : ℝ) < N.n := by exact_mod_cast N.positive
  have h1 : ∑ e, coef β N σ e ^ 2 =
      ∑ e : Site N × Site N, N.S e.1 e.2 * (pairSum β N σ e * pairSum β N σ e) := by
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold coef
    rw [mul_pow, Real.sq_sqrt (N.nonneg _ _)]; ring
  rw [h1, pairSum_form β N N.symm]
  have h2 : ∑ a : I, ∑ b : I, (N.n * quad N N.S (spinProd N (σ a) (σ b)) - ∑ x, N.S x x) ≤
      ∑ _a : I, ∑ _b : I, (N.n : ℝ) := by
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    have h3 := quad_le_one N N.isKernel (v := spinProd N (σ a) (σ b))
      fun x => (abs_spinProd N _ _ x).le
    have h4 : 0 ≤ ∑ x, N.S x x := Finset.sum_nonneg fun x _ => N.nonneg x x
    nlinarith
  have h5 : ∑ _a : I, ∑ _b : I, (N.n : ℝ) = (Fintype.card I : ℝ) ^ 2 * N.n := by
    simp; ring
  rw [h5] at h2
  have : 0 ≤ β ^ 2 / 2 := by positivity
  nlinarith

theorem energy_eq_coef (β : ℝ) (N : Network) (g : Noise N) (τ : Spin N) :
    energy β N g τ = ∑ e, coef (I := Unit) β N (fun _ => τ) e * g e := by
  rw [← energy_sum]; simp

/-- The covariance of the energies of two configurations. -/
theorem coef_cov (β : ℝ) (N : Network) (τ τ' : Spin N) :
    ∑ e, coef (I := Unit) β N (fun _ => τ) e * coef (I := Unit) β N (fun _ => τ') e =
      β ^ 2 / 2 * (N.n * quad N N.S (spinProd N τ τ') - ∑ x, N.S x x) := by
  have h := pairSum_form (I := Unit) β N N.symm (fun _ => τ) fun _ => τ'
  simp only [Finset.univ_unique, Finset.sum_singleton] at h
  rw [← h]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold coef
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (N.nonneg _ _)]

theorem noiseLaw_eq (N : Network) : noiseLaw N = stdG (Site N × Site N) := rfl

theorem press_eq (β : ℝ) (N : Network) (A : Finset (I → Spin N)) (V : (I → Spin N) → ℝ) :
    press β N A V = (∫ g, logSum A (coef β N) V g ∂stdG (Site N × Site N)) / N.n := by
  unfold press logSum wt
  simp only [energy_sum]
  rfl

theorem boltz_eq (β : ℝ) (N : Network) (g : Noise N) (σ : I → Spin N) :
    boltz β N g σ = wt (coef β N) 0 g σ := by
  unfold boltz wt; rw [energy_sum]; simp

theorem resMean_eq (β : ℝ) (N : Network) (A : Finset (I → Spin N))
    (f : (I → Spin N) → (I → Spin N) → ℝ) :
    resMean β N A f = ∫ g, tilt2 A (coef β N) 0 f g ∂stdG (Site N × Site N) := by
  unfold resMean tilt2
  simp only [boltz_eq]
  rfl

theorem coef_mul (u β : ℝ) (N : Network) (σ : I → Spin N) (e : Site N × Site N) :
    coef (u * β) N σ e = u * coef β N σ e := by
  unfold coef pairSum; split_ifs <;> ring

/-- The partition sum of `k` replicas is the power of the partition sum. -/
theorem sum_boltz [DecidableEq I] (β : ℝ) (N : Network) (g : Noise N) :
    ∑ σ : I → Spin N, boltz β N g σ = (∑ τ, Real.exp (energy β N g τ)) ^ Fintype.card I := by
  unfold boltz
  simp only [Real.exp_sum]
  rw [← Finset.card_univ, ← Finset.prod_const, Finset.prod_univ_sum]
  simp

theorem gibbsN_eq (β : ℝ) (N : Network) (g : Noise N) (σ : I → Spin N) :
    gibbsN β N g σ = boltz β N g σ / (∑ τ, Real.exp (energy β N g τ)) ^ Fintype.card I := by
  unfold gibbsN boltz gibbs
  rw [Finset.prod_div_distrib, Real.exp_sum, Finset.prod_const, Finset.card_univ]

theorem gibbs_nonneg (β : ℝ) (N : Network) (g : Noise N) (σ : Spin N) : 0 ≤ gibbs β N g σ :=
  div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

theorem gibbsN_nonneg (β : ℝ) (N : Network) (g : Noise N) (σ : I → Spin N) :
    0 ≤ gibbsN β N g σ := Finset.prod_nonneg fun _ _ => gibbs_nonneg β N g _

theorem gibbsN_sum [DecidableEq I] (β : ℝ) (N : Network) (g : Noise N) :
    ∑ σ : I → Spin N, gibbsN β N g σ = 1 := by
  unfold gibbsN
  have := (Finset.prod_univ_sum (fun _ : I => (Finset.univ : Finset (Spin N)))
    (fun _ τ => gibbs β N g τ)).symm
  simpa [gibbs_sum] using this

instance (N : Network) : IsProbabilityMeasure (noiseLaw N) := by
  rw [noiseLaw_eq]; infer_instance

theorem continuous_energy (β : ℝ) (N : Network) (σ : Spin N) :
    Continuous fun g : Noise N => energy β N g σ := by
  unfold energy
  refine continuous_const.mul (continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ => ?_)
  split_ifs
  · exact ((continuous_const.mul (continuous_apply _)).mul continuous_const).mul continuous_const
  · exact continuous_const

theorem continuous_gibbs (β : ℝ) (N : Network) (σ : Spin N) :
    Continuous fun g : Noise N => gibbs β N g σ := by
  unfold gibbs
  refine (Real.continuous_exp.comp (continuous_energy β N σ)).div
    (continuous_finsetSum _ fun τ _ => Real.continuous_exp.comp (continuous_energy β N τ)) fun g => ?_
  exact (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne'

theorem continuous_gibbsN (β : ℝ) (N : Network) (σ : I → Spin N) :
    Continuous fun g : Noise N => gibbsN β N g σ :=
  continuous_finsetProd _ fun a _ => continuous_gibbs β N (σ a)

/-! ### Rules for the annealed mean -/

section mean
variable [DecidableEq I] (β : ℝ) (N : Network)

theorem integrable_gibbsN (f : (I → Spin N) → ℝ) :
    Integrable (fun g => ∑ σ, gibbsN β N g σ * f σ) (noiseLaw N) := by
  refine integrable_finsetSum _ fun σ _ => Integrable.mul_const ?_ _
  refine (integrable_const (1 : ℝ)).mono' (continuous_gibbsN β N σ).aestronglyMeasurable
    (Eventually.of_forall fun g => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (gibbsN_nonneg β N g σ), ← gibbsN_sum β N g (I := I)]
  exact Finset.single_le_sum (fun τ _ => gibbsN_nonneg β N g τ) (Finset.mem_univ σ)

variable {β N}

theorem annMean_mono {f f' : (I → Spin N) → ℝ} (h : ∀ σ, f σ ≤ f' σ) :
    annMean β N f ≤ annMean β N f' :=
  integral_mono (integrable_gibbsN β N f) (integrable_gibbsN β N f') fun g =>
    Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (h σ) (gibbsN_nonneg β N g σ)

theorem annMean_add (f f' : (I → Spin N) → ℝ) :
    annMean β N (fun σ => f σ + f' σ) = annMean β N f + annMean β N f' := by
  unfold annMean
  rw [← integral_add (integrable_gibbsN β N f) (integrable_gibbsN β N f')]
  simp only [mul_add, Finset.sum_add_distrib]

theorem annMean_mul (c : ℝ) (f : (I → Spin N) → ℝ) :
    annMean β N (fun σ => c * f σ) = c * annMean β N f := by
  unfold annMean
  rw [← integral_const_mul]
  congr 1; funext g
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => by ring

theorem annMean_const (c : ℝ) : annMean (I := I) β N (fun _ => c) = c := by
  unfold annMean
  simp only [← Finset.sum_mul, gibbsN_sum, one_mul]
  simp

theorem annMean_sum {ι : Type*} (s : Finset ι) (f : ι → (I → Spin N) → ℝ) :
    annMean β N (fun σ => ∑ i ∈ s, f i σ) = ∑ i ∈ s, annMean β N (f i) := by
  unfold annMean
  rw [← integral_finsetSum _ fun i _ => integrable_gibbsN β N (f i)]
  congr 1; funext g
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

theorem annMean_nonneg {f : (I → Spin N) → ℝ} (h : ∀ σ, 0 ≤ f σ) : 0 ≤ annMean β N f := by
  have := annMean_mono (β := β) (N := N) (f := fun _ => 0) h
  rwa [annMean_const] at this

theorem annProb_mono {A B : Set (I → Spin N)} (h : A ⊆ B) : annProb β N A ≤ annProb β N B :=
  annMean_mono fun σ => Set.indicator_le_indicator_of_subset h (fun _ => zero_le_one) σ

theorem annProb_union_le (A B : Set (I → Spin N)) :
    annProb β N (A ∪ B) ≤ annProb β N A + annProb β N B := by
  unfold annProb
  rw [← annMean_add]
  refine annMean_mono fun σ => ?_
  by_cases ha : σ ∈ A <;> by_cases hb : σ ∈ B <;> simp [ha, hb]

theorem annProb_nonneg (A : Set (I → Spin N)) : 0 ≤ annProb β N A :=
  annMean_nonneg fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem annProb_iUnion_le {ι : Type*} [Fintype ι] (A : ι → Set (I → Spin N)) {c : ℝ}
    (h : ∀ i, annProb β N (A i) ≤ c) : annProb β N (⋃ i, A i) ≤ Fintype.card ι * c := by
  calc annProb β N (⋃ i, A i) ≤ ∑ i, annProb β N (A i) := by
        unfold annProb
        rw [← annMean_sum]
        refine annMean_mono fun σ => ?_
        by_cases hs : σ ∈ ⋃ i, A i
        · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hs
          rw [Set.indicator_of_mem hs]
          calc (1 : ℝ) = (A i).indicator (fun _ => (1 : ℝ)) σ := by rw [Set.indicator_of_mem hi]
            _ ≤ _ := Finset.single_le_sum (f := fun i => (A i).indicator (fun _ => (1 : ℝ)) σ)
                (fun j _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _) (Finset.mem_univ i)
        · rw [Set.indicator_of_notMem hs]
          exact Finset.sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
    _ ≤ ∑ _i : ι, c := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

/-- Markov's inequality. -/
theorem annProb_markov {f : (I → Spin N) → ℝ} (hf : ∀ σ, 0 ≤ f σ) {c : ℝ} (hc : 0 < c) :
    annProb β N {σ | c ≤ f σ} ≤ annMean β N f / c := by
  rw [le_div_iff₀ hc, mul_comm]
  unfold annProb
  rw [← annMean_mul]
  refine annMean_mono fun σ => ?_
  by_cases h : c ≤ f σ
  · rw [Set.indicator_of_mem (by exact h)]; linarith
  · rw [Set.indicator_of_notMem (by exact h)]; linarith [hf σ]

/-- A function with values in `[0,1]` that is at most `c` off a set. -/
theorem annMean_le_off {f : (I → Spin N) → ℝ} {A : Set (I → Spin N)} {c : ℝ} (hc : 0 ≤ c)
    (h1 : ∀ σ, f σ ≤ 1) (h : ∀ σ, σ ∉ A → f σ ≤ c) : annMean β N f ≤ c + annProb β N A := by
  unfold annProb
  have := annMean_const (β := β) (N := N) (I := I) c
  rw [← this, ← annMean_add]
  refine annMean_mono fun σ => ?_
  by_cases ha : σ ∈ A
  · rw [Set.indicator_of_mem ha]; linarith [h1 σ]
  · rw [Set.indicator_of_notMem ha]; linarith [h σ ha]

end mean

end SpinGlass
