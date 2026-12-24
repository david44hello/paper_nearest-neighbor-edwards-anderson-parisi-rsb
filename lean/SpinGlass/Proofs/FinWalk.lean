module

public import SpinGlass.Proofs.FinCompare
public import SpinGlass.Proofs.FinSymm
public import SpinGlass.Proofs.NetLimit

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass

variable {β : ℝ} {μ : ProbabilityMeasure Level}

private theorem walk_step_nonneg (N : Network) (t : ℕ) (o u : Site N) :
    0 ≤ step N t o u := by
  induction t generalizing o u with
  | zero =>
      simp only [step]
      split_ifs <;> norm_num
  | succ t ih =>
      exact Finset.sum_nonneg fun z _ =>
        mul_nonneg (ih o z) (N.nonneg z u)

private theorem walk_step_row (N : Network) (t : ℕ) (o : Site N) :
    ∑ u, step N t o u = 1 := by
  induction t generalizing o with
  | zero =>
      simp [step]
  | succ t ih =>
      change (∑ u, ∑ z, step N t o z * N.S z u) = 1
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, N.row, mul_one]
      exact ih o

private theorem walk_step_col (N : Network) (t : ℕ) (u : Site N) :
    ∑ o, step N t o u = 1 := by
  induction t generalizing u with
  | zero =>
      simp [step]
  | succ t ih =>
      change (∑ o, ∑ z, step N t o z * N.S z u) = 1
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, ih, one_mul]
      calc
        (∑ z, N.S z u) = ∑ z, N.S u z := by
          apply Finset.sum_congr rfl
          intro z hz
          exact N.symm z u
        _ = 1 := N.row u

private theorem walk_step_one (N : Network) (o u : Site N) :
    step N 1 o u = N.S o u := by
  simp [step, ite_mul]

private theorem walk_avg_step (N : Network) (t : ℕ) (v : Site N → ℝ) :
    avg N (fun o => ∑ u, step N t o u * v u) = avg N v := by
  unfold avg
  congr 1
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, walk_step_col, one_mul]

private def boundedWalkForm (N : Network) (t : ℕ) (v : Site N → ℝ) : ℝ :=
  avg N fun o => ∑ u, step N t o u * (v o - v u) ^ 2

private theorem boundedWalkForm_nonneg (N : Network) (t : ℕ) (v : Site N → ℝ) :
    0 ≤ boundedWalkForm N t v := by
  apply avg_nonneg N
  intro o
  exact Finset.sum_nonneg fun u _ =>
    mul_nonneg (walk_step_nonneg N t o u) (sq_nonneg _)

private theorem boundedWalkForm_zero (N : Network) (v : Site N → ℝ) :
    boundedWalkForm N 0 v = 0 := by
  simp [boundedWalkForm, step, avg, ite_mul]

private theorem boundedWalkForm_succ (N : Network) (t : ℕ) (v : Site N → ℝ) :
    boundedWalkForm N (t + 1) v ≤
      2 * boundedWalkForm N t v + 2 * boundedWalkForm N 1 v := by
  have hpoint (o : Site N) :
      (∑ u, step N (t + 1) o u * (v o - v u) ^ 2) ≤
        2 * (∑ z, step N t o z * (v o - v z) ^ 2) +
          2 * (∑ z, step N t o z *
            (∑ u, N.S z u * (v z - v u) ^ 2)) := by
    calc
      (∑ u, step N (t + 1) o u * (v o - v u) ^ 2) =
          ∑ u, ∑ z, (step N t o z * N.S z u) * (v o - v u) ^ 2 := by
        simp only [step, Finset.sum_mul]
      _ ≤ ∑ u, ∑ z, (step N t o z * N.S z u) *
          (2 * (v o - v z) ^ 2 + 2 * (v z - v u) ^ 2) := by
        apply Finset.sum_le_sum
        intro u hu
        apply Finset.sum_le_sum
        intro z hz
        apply mul_le_mul_of_nonneg_left
        · nlinarith [sq_nonneg (v o - 2 * v z + v u)]
        · exact mul_nonneg (walk_step_nonneg N t o z) (N.nonneg z u)
      _ = ∑ z,
          (2 * (step N t o z * (v o - v z) ^ 2) * (∑ u, N.S z u) +
            2 * (step N t o z * (∑ u, N.S z u * (v z - v u) ^ 2))) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro z hz
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> apply Finset.sum_congr rfl <;> intro u hu <;> ring
      _ = 2 * (∑ z, step N t o z * (v o - v z) ^ 2) +
          2 * (∑ z, step N t o z *
            (∑ u, N.S z u * (v z - v u) ^ 2)) := by
        simp only [N.row, mul_one, Finset.sum_add_distrib, ← Finset.mul_sum]
  calc
    boundedWalkForm N (t + 1) v ≤
        avg N (fun o =>
          2 * (∑ z, step N t o z * (v o - v z) ^ 2) +
            2 * (∑ z, step N t o z *
              (∑ u, N.S z u * (v z - v u) ^ 2))) :=
      avg_mono N hpoint
    _ = 2 * boundedWalkForm N t v + 2 * boundedWalkForm N 1 v := by
      rw [avg_add, avg_mul, avg_mul, walk_avg_step]
      simp only [boundedWalkForm, walk_step_one]

private theorem walk_arrayMean_sq (β : ℝ) (N : Network) (o u : Site N) (p : Pair) :
    arrayMean β N ![o, u] (fun R => ((R 0 p : ℝ) - R 1 p) ^ 2) =
      annMean β N (fun ρ : Fin 2 → Spin N =>
        (siteOverlap N o (ρ 0) (ρ 1) - siteOverlap N u (ρ 0) (ρ 1)) ^ 2) := by
  classical
  let e : Fin 2 ↪ ℕ :=
    { toFun := ![p.1.1, p.1.2]
      inj' := by
        intro i j hij
        fin_cases i <;> fin_cases j
        · rfl
        · exact (p.2.ne (by simpa using hij)).elim
        · exact (p.2.ne (by simpa using hij.symm)).elim
        · rfl }
  have he0 : e 0 = p.1.1 := rfl
  have he1 : e 1 = p.1.2 := rfl
  unfold arrayMean annMean
  apply integral_congr_ae
  filter_upwards [] with g
  simpa [localArray, he0, he1] using
    (replicas_mean (I := Fin 2) β N g e
      (fun ρ : Fin 2 → Spin N =>
        (siteOverlap N o (ρ 0) (ρ 1) - siteOverlap N u (ρ 0) (ρ 1)) ^ 2))

private theorem walk_mean_eq (β : ℝ) (N : Network) (t : ℕ) (p : Pair) :
    (avg N fun o => ∑ u, step N t o u *
      arrayMean β N ![o, u] (fun R => ((R 0 p : ℝ) - R 1 p) ^ 2)) =
      annMean β N (fun ρ : Fin 2 → Spin N =>
        boundedWalkForm N t (fun o => siteOverlap N o (ρ 0) (ρ 1))) := by
  classical
  simp_rw [walk_arrayMean_sq]
  symm
  unfold boundedWalkForm
  rw [← annMean_avg β N]
  apply congrArg (avg N)
  funext o
  rw [annMean_sum]
  apply Finset.sum_congr rfl
  intro u hu
  exact annMean_mul _ _

theorem walk_sync (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ)
    (N : ℕ → Network) (hN : diffuse N) (t : ℕ) (p : Pair) :
    Tendsto (fun m => avg (N m) fun o => ∑ u, step (N m) t o u *
      arrayMean β (N m) ![o, u] fun R => ((R 0 p : ℝ) - R 1 p) ^ 2) atTop (𝓝 0) := by
  let E : ℕ → ℕ → ℝ := fun k m =>
    annMean β (N m) (fun ρ : Fin 2 → Spin (N m) =>
      boundedWalkForm (N m) k (fun o => siteOverlap (N m) o (ρ 0) (ρ 1)))
  have heq (k : ℕ) (q : Pair) :
      (fun m => avg (N m) fun o => ∑ u, step (N m) k o u *
        arrayMean β (N m) ![o, u]
          (fun R => ((R 0 q : ℝ) - R 1 q) ^ 2)) = E k := by
    funext m
    exact walk_mean_eq β (N m) k q
  have hzero : E 0 = fun _ => 0 := by
    funext m
    change annMean β (N m) (fun ρ : Fin 2 → Spin (N m) =>
      boundedWalkForm (N m) 0 (fun o => siteOverlap (N m) o (ρ 0) (ρ 1))) = 0
    simp only [boundedWalkForm_zero, annMean_const]
  have hone : Tendsto (E 1) atTop (𝓝 0) := by
    have h := (overlap_sync C hβ hμ N hN).2
    have hEq :
        (fun m => avg (N m) fun o => ∑ u, (N m).S o u *
          arrayMean β (N m) ![o, u]
            (fun R => ((R 0 (rowPair 0) : ℝ) - R 1 (rowPair 0)) ^ 2)) = E 1 := by
      simpa only [walk_step_one] using heq 1 (rowPair 0)
    rw [hEq] at h
    exact h
  have hnonneg (k m : ℕ) : 0 ≤ E k m := by
    exact annMean_nonneg (fun ρ : Fin 2 → Spin (N m) =>
      boundedWalkForm_nonneg (N m) k
        (fun o => siteOverlap (N m) o (ρ 0) (ρ 1)))
  have hrec (k m : ℕ) : E (k + 1) m ≤ 2 * E k m + 2 * E 1 m := by
    change annMean β (N m) (fun ρ : Fin 2 → Spin (N m) =>
      boundedWalkForm (N m) (k + 1)
        (fun o => siteOverlap (N m) o (ρ 0) (ρ 1))) ≤ _
    calc
      _ ≤ annMean β (N m) (fun ρ : Fin 2 → Spin (N m) =>
          2 * boundedWalkForm (N m) k
            (fun o => siteOverlap (N m) o (ρ 0) (ρ 1)) +
          2 * boundedWalkForm (N m) 1
            (fun o => siteOverlap (N m) o (ρ 0) (ρ 1))) :=
        annMean_mono (fun ρ =>
          boundedWalkForm_succ (N m) k
            (fun o => siteOverlap (N m) o (ρ 0) (ρ 1)))
      _ = _ := by
        rw [annMean_add, annMean_mul, annMean_mul]
  have hlim (k : ℕ) : Tendsto (E k) atTop (𝓝 0) := by
    induction k with
    | zero =>
        rw [hzero]
        exact tendsto_const_nhds
    | succ k ih =>
        apply squeeze_zero (fun m => hnonneg (k + 1) m) (fun m => hrec k m)
        simpa only [mul_zero, add_zero] using
          (ih.const_mul 2).add (hone.const_mul 2)
  rw [heq t p]
  exact hlim t

private def walkSquare (β : ℝ) (N : Network) (o u : Site N) (q : Pair) : ℝ :=
  arrayMean β N ![o, u] (fun R => ((R 0 q : ℝ) - R 1 q) ^ 2)

private theorem walkSquare_nonneg (β : ℝ) (N : Network) (o u : Site N) (q : Pair) :
    0 ≤ walkSquare β N o u q := by
  rw [walkSquare, walk_arrayMean_sq]
  exact annMean_nonneg fun ρ => sq_nonneg _

private theorem walkSquare_self (β : ℝ) (N : Network) (o : Site N) (q : Pair) :
    walkSquare β N o o q = 0 := by
  simp [walkSquare, walk_arrayMean_sq, annMean_const]

private theorem walkSquare_triangle (β : ℝ) (N : Network)
    (o z u : Site N) (q : Pair) :
    walkSquare β N o u q ≤
      2 * walkSquare β N o z q + 2 * walkSquare β N z u q := by
  simp only [walkSquare, walk_arrayMean_sq]
  calc
    _ ≤ annMean β N (fun ρ : Fin 2 → Spin N =>
        2 * (siteOverlap N o (ρ 0) (ρ 1) - siteOverlap N z (ρ 0) (ρ 1)) ^ 2 +
        2 * (siteOverlap N z (ρ 0) (ρ 1) - siteOverlap N u (ρ 0) (ρ 1)) ^ 2) := by
      apply annMean_mono
      intro ρ
      nlinarith [sq_nonneg
        (siteOverlap N o (ρ 0) (ρ 1) -
          2 * siteOverlap N z (ρ 0) (ρ 1) + siteOverlap N u (ρ 0) (ρ 1))]
    _ = _ := by
      rw [annMean_add, annMean_mul, annMean_mul]

private theorem walkSquare_aut (β : ℝ) (N : Network)
    {φ : Equiv.Perm (Site N)} (hφ : IsAut N φ)
    (o u : Site N) (q : Pair) :
    walkSquare β N (φ o) (φ u) q = walkSquare β N o u q := by
  unfold walkSquare
  have hlist : (fun i : Fin 2 => φ (![o, u] i)) = ![φ o, φ u] := by
    funext i
    fin_cases i <;> rfl
  have h := arrayMean_aut β N hφ ![o, u]
    (fun R => ((R 0 q : ℝ) - R 1 q) ^ 2)
  rw [hlist] at h
  exact h

private theorem walk_energy_nonneg (β : ℝ) (N : Network) (t : ℕ) (q : Pair) :
    0 ≤ avg N (fun o => ∑ u, step N t o u * walkSquare β N o u q) := by
  apply avg_nonneg N
  intro o
  exact Finset.sum_nonneg fun u _ =>
    mul_nonneg (walk_step_nonneg N t o u) (walkSquare_nonneg β N o u q)

private theorem walk_avg_finset_sum (N : Network) {ι : Type*} (I : Finset ι)
    (f : Site N → ι → ℝ) :
    avg N (fun o => ∑ i ∈ I, f o i) =
      ∑ i ∈ I, avg N (fun o => f o i) := by
  unfold avg
  rw [Finset.sum_comm, Finset.sum_div]

private theorem walk_probability_measurable (β : ℝ) (N : Network)
    (h : Measurable (fun g : Noise N => (gibbsLaw β N g : Measure (Spin N)))) :
    Measurable (gibbsLaw β N) := by
  exact Measurable.subtype_mk h

private theorem walk_array_disorder_measurable (β : ℝ) (N : Network) {s : ℕ}
    (x : Fin s → Site N) (F : (Fin s → Arr) → ℝ) (hF : Continuous F) :
    AEStronglyMeasurable
      (fun g => ∫ σ, F (fun i => localArray N (x i) σ)
        ∂(replicas β N g : Measure (ℕ → Spin N))) (noiseLaw N) := by
  classical
  have hG : Measurable (fun g : Noise N =>
      (gibbsLaw β N g : Measure (Spin N))) := by
    change Measurable (fun g : Noise N =>
      ∑ σ : Spin N, ENNReal.ofReal (gibbs β N g σ) • Measure.dirac σ)
    exact Finset.measurable_sum _ (fun σ _ =>
      ((continuous_gibbs β N σ).measurable.ennreal_ofReal).smul_measure _)
  have hprob : Measurable (gibbsLaw β N) :=
    walk_probability_measurable β N hG
  let κ : Kernel (Noise N) (ℕ → Spin N) :=
    { toFun := fun g => (replicas β N g : Measure (ℕ → Spin N))
      measurable' := measurable_iid hprob }
  letI : IsMarkovKernel κ :=
    ⟨fun g =>
      (inferInstance : IsProbabilityMeasure
        (replicas β N g : Measure (ℕ → Spin N)))⟩
  have hf : StronglyMeasurable
      (fun σ : ℕ → Spin N => F (fun i => localArray N (x i) σ)) :=
    (hF.measurable.comp
      (measurable_pi_iff.mpr fun i => measurable_localArray N (x i))).stronglyMeasurable
  exact (hf.integral_kernel (κ := κ)).aestronglyMeasurable

private theorem walk_array_integrability (β : ℝ) (N : Network) {s : ℕ}
    (x : Fin s → Site N) (F : (Fin s → Arr) → ℝ) (hF : Continuous F) :
    (∀ g, Integrable
      (fun σ => F (fun i => localArray N (x i) σ))
      (replicas β N g : Measure (ℕ → Spin N))) ∧
    Integrable
      (fun g => ∫ σ, F (fun i => localArray N (x i) σ)
        ∂(replicas β N g : Measure (ℕ → Spin N))) (noiseLaw N) := by
  obtain ⟨M, hM⟩ := (isCompact_range hF.norm).bddAbove
  have hbound (R : Fin s → Arr) : ‖F R‖ ≤ M :=
    hM (Set.mem_range_self R)
  have hm : Measurable
      (fun σ : ℕ → Spin N => F (fun i => localArray N (x i) σ)) :=
    hF.measurable.comp
      (measurable_pi_iff.mpr fun i => measurable_localArray N (x i))
  have hi (g : Noise N) : Integrable
      (fun σ => F (fun i => localArray N (x i) σ))
      (replicas β N g : Measure (ℕ → Spin N)) := by
    refine (integrable_const M :
      Integrable (fun _ : ℕ → Spin N => M)
        (replicas β N g : Measure (ℕ → Spin N))).mono'
          hm.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun σ => hbound _
  refine ⟨hi, ?_⟩
  refine (integrable_const M :
    Integrable (fun _ : Noise N => M) (noiseLaw N)).mono'
      (walk_array_disorder_measurable β N x F hF) ?_
  filter_upwards [] with g
  calc
    ‖∫ σ, F (fun i => localArray N (x i) σ)
        ∂(replicas β N g : Measure (ℕ → Spin N))‖ ≤
        ∫ σ, ‖F (fun i => localArray N (x i) σ)‖
          ∂(replicas β N g : Measure (ℕ → Spin N)) :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ _σ, M ∂(replicas β N g : Measure (ℕ → Spin N)) :=
      integral_mono (hi g).norm (integrable_const M) fun σ => hbound _
    _ = M := by simp

private theorem walk_arrayMean_const (β : ℝ) (N : Network) {s : ℕ}
    (x : Fin s → Site N) (c : ℝ) :
    arrayMean β N x (fun _ => c) = c := by
  simp [arrayMean]

private theorem walk_arrayMean_mul (β : ℝ) (N : Network) {s : ℕ}
    (x : Fin s → Site N) (c : ℝ) (F : (Fin s → Arr) → ℝ) :
    arrayMean β N x (fun R => c * F R) = c * arrayMean β N x F := by
  simp only [arrayMean, integral_const_mul]

private theorem walk_arrayMean_add (β : ℝ) (N : Network) {s : ℕ}
    (x : Fin s → Site N) (F G : (Fin s → Arr) → ℝ)
    (hF : Continuous F) (hG : Continuous G) :
    arrayMean β N x (fun R => F R + G R) =
      arrayMean β N x F + arrayMean β N x G := by
  have hf := walk_array_integrability β N x F hF
  have hg := walk_array_integrability β N x G hG
  have hinner (g : Noise N) := integral_add (hf.1 g) (hg.1 g)
  unfold arrayMean
  simp_rw [hinner]
  exact integral_add hf.2 hg.2

private theorem walk_arrayMean_sub (β : ℝ) (N : Network) {s : ℕ}
    (x : Fin s → Site N) (F G : (Fin s → Arr) → ℝ)
    (hF : Continuous F) (hG : Continuous G) :
    arrayMean β N x (fun R => F R - G R) =
      arrayMean β N x F - arrayMean β N x G := by
  have hf := walk_array_integrability β N x F hF
  have hg := walk_array_integrability β N x G hG
  have hinner (g : Noise N) := integral_sub (hf.1 g) (hg.1 g)
  unfold arrayMean
  simp_rw [hinner]
  exact integral_sub hf.2 hg.2

private theorem walk_arrayMean_sum (β : ℝ) (N : Network) {s : ℕ}
    (x : Fin s → Site N) {ι : Type*} (I : Finset ι)
    (F : ι → (Fin s → Arr) → ℝ) (hF : ∀ i ∈ I, Continuous (F i)) :
    arrayMean β N x (fun R => ∑ i ∈ I, F i R) =
      ∑ i ∈ I, arrayMean β N x (F i) := by
  have hinner (g : Noise N) :=
    integral_finset_sum I
      (fun i hi => (walk_array_integrability β N x (F i) (hF i hi)).1 g)
  unfold arrayMean
  simp_rw [hinner]
  exact integral_finset_sum I
    (fun i hi => (walk_array_integrability β N x (F i) (hF i hi)).2)

private theorem walk_arrayMean_mono (β : ℝ) (N : Network) {s : ℕ}
    (x : Fin s → Site N) (F G : (Fin s → Arr) → ℝ)
    (hF : Continuous F) (hG : Continuous G) (h : ∀ R, F R ≤ G R) :
    arrayMean β N x F ≤ arrayMean β N x G := by
  have hf := walk_array_integrability β N x F hF
  have hg := walk_array_integrability β N x G hG
  unfold arrayMean
  apply integral_mono hf.2 hg.2
  intro g
  exact integral_mono (hf.1 g) (hg.1 g) fun σ => h _

private theorem walk_diagonal_mean_bound (β : ℝ) (N : Network) {s : ℕ}
    (x : Fin s → Site N) (o : Site N)
    (F : (Fin s → Arr) → ℝ) (hF : Continuous F)
    (ε : ℝ) (J : Finset Pair) (K : ℝ) (hK : 0 ≤ K)
    (hdiag : ∀ (R : Fin s → Arr) (r : Arr),
      |F R - F (fun _ => r)| ≤
        ε + K * ∑ i, ∑ q ∈ J, ((R i q : ℝ) - r q) ^ 2) :
    |arrayMean β N x F -
      arrayMean β N ![o] (fun R => F (fun _ => R 0))| ≤
      ε + K * ∑ i : Fin s, ∑ q ∈ J, walkSquare β N o (x i) q := by
  classical
  let z : Fin (s + 1) → Site N := Fin.cases o x
  let A : (Fin (s + 1) → Arr) → ℝ :=
    fun R => F (fun i => R i.succ)
  let B : (Fin (s + 1) → Arr) → ℝ :=
    fun R => F (fun _ : Fin s => R 0)
  let T : (Fin (s + 1) → Arr) → ℝ :=
    fun R => ∑ i : Fin s, ∑ q ∈ J, ((R i.succ q : ℝ) - R 0 q) ^ 2
  have hA : Continuous A :=
    hF.comp (continuous_pi fun i => continuous_apply i.succ)
  have hB : Continuous B :=
    hF.comp (continuous_pi fun _ => continuous_apply 0)
  have hT : Continuous T := by
    dsimp only [T]
    fun_prop
  have hC : Continuous (fun R => ε + K * T R) :=
    continuous_const.add (continuous_const.mul hT)
  have hpoint (R : Fin (s + 1) → Arr) :
      |A R - B R| ≤ ε + K * T R :=
    hdiag (fun i => R i.succ) (R 0)
  have hAeq : arrayMean β N z A = arrayMean β N x F := by
    simp [arrayMean, A, z]
  have hBeq : arrayMean β N z B =
      arrayMean β N ![o] (fun R => F (fun _ => R 0)) := by
    simp [arrayMean, B, z]
  have hmeansq (i : Fin s) (q : Pair) :
      arrayMean β N z
          (fun R => ((R i.succ q : ℝ) - R 0 q) ^ 2) =
        walkSquare β N o (x i) q := by
    simp only [arrayMean, walkSquare]
    apply integral_congr_ae
    filter_upwards [] with g
    apply integral_congr_ae
    filter_upwards [] with σ
    dsimp [z]
    ring
  have hTmean : arrayMean β N z T =
      ∑ i : Fin s, ∑ q ∈ J, walkSquare β N o (x i) q := by
    dsimp only [T]
    rw [walk_arrayMean_sum β N z Finset.univ
      (fun (i : Fin s) (R : Fin (s + 1) → Arr) =>
        ∑ q ∈ J, ((R i.succ q : ℝ) - R 0 q) ^ 2)
      (fun i _ => by fun_prop)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [walk_arrayMean_sum β N z J
      (fun (q : Pair) (R : Fin (s + 1) → Arr) =>
        ((R i.succ q : ℝ) - R 0 q) ^ 2)
      (fun q _ => by fun_prop)]
    apply Finset.sum_congr rfl
    intro q hq
    exact hmeansq i q
  have hCost : arrayMean β N z (fun R => ε + K * T R) =
      ε + K * ∑ i : Fin s, ∑ q ∈ J, walkSquare β N o (x i) q := by
    calc
      _ = arrayMean β N z (fun _ => ε) +
          arrayMean β N z (fun R => K * T R) :=
        walk_arrayMean_add β N z _ _ continuous_const
          (continuous_const.mul hT)
      _ = _ := by
        rw [walk_arrayMean_const, walk_arrayMean_mul, hTmean]
  have hupper :
      arrayMean β N z A - arrayMean β N z B ≤
        arrayMean β N z (fun R => ε + K * T R) := by
    rw [← walk_arrayMean_sub β N z A B hA hB]
    exact walk_arrayMean_mono β N z _ _ (hA.sub hB) hC
      fun R => (le_abs_self _).trans (hpoint R)
  have hlower :
      arrayMean β N z B - arrayMean β N z A ≤
        arrayMean β N z (fun R => ε + K * T R) := by
    rw [← walk_arrayMean_sub β N z B A hB hA]
    apply walk_arrayMean_mono β N z _ _ (hB.sub hA) hC
    intro R
    change B R - A R ≤ ε + K * T R
    have h := (neg_le_abs (A R - B R)).trans (hpoint R)
    linarith only [h]
  rw [hCost, hAeq, hBeq] at hupper hlower
  exact abs_le.mpr ⟨by linarith only [hlower], hupper⟩

private theorem walk_diagonal_bound (β : ℝ) (N : Network) {s : ℕ}
    (D : ℕ) (w : Selection N s) (hw : Walks N D w)
    (F : (Fin s → Arr) → ℝ) (hF : Continuous F)
    (ε : ℝ) (J : Finset Pair) (K : ℝ) (hK : 0 ≤ K)
    (hdiag : ∀ (R : Fin s → Arr) (r : Arr),
      |F R - F (fun _ => r)| ≤
        ε + K * ∑ i, ∑ q ∈ J, ((R i q : ℝ) - r q) ^ 2) :
    |(∑ x, w x * arrayMean β N x F) -
      avg N (fun o => arrayMean β N ![o] (fun R => F (fun _ => R 0)))| ≤
      ε + K * ∑ i : Fin s, ∑ q ∈ J, ∑ t ∈ Finset.range (D + 1),
        avg N (fun o => ∑ u, step N t o u *
          arrayMean β N ![o, u] (fun R => ((R 0 q : ℝ) - R 1 q) ^ 2)) := by
  classical
  rcases hw with ⟨p, hp, hrow, hwgt, hmarg⟩
  let A : (Fin s → Site N) → ℝ := fun y => arrayMean β N y F
  let B : Site N → ℝ :=
    fun o => arrayMean β N ![o] (fun R => F (fun _ => R 0))
  let d : Site N → Site N → Pair → ℝ := walkSquare β N
  let Q : ℝ :=
    ∑ i : Fin s, ∑ q ∈ J, ∑ t ∈ Finset.range (D + 1),
      avg N (fun o => ∑ u, step N t o u * d o u q)
  change |(∑ y, w y * A y) - avg N B| ≤ ε + K * Q
  have hd (o u : Site N) (q : Pair) : 0 ≤ d o u q :=
    walkSquare_nonneg β N o u q
  have hlocal (o : Site N) (y : Fin s → Site N) :
      |A y - B o| ≤ ε + K * ∑ i : Fin s, ∑ q ∈ J, d o (y i) q :=
    walk_diagonal_mean_bound β N y o F hF ε J K hK hdiag
  have hweighted :
      (∑ y, w y * A y) = avg N (fun o => ∑ y, p o y * A y) := by
    rw [walk_avg_finset_sum]
    apply Finset.sum_congr rfl
    intro y hy
    rw [hwgt y]
    simpa only [mul_comm] using
      (avg_mul N (A y) (fun o => p o y)).symm
  have herror :
      (∑ y, w y * A y) - avg N B =
        avg N (fun o => ∑ y, p o y * (A y - B o)) := by
    rw [hweighted, ← avg_sub]
    apply congrArg (avg N)
    funext o
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow, one_mul]
  have hgroup (o : Site N) :
      (∑ y, p o y * (∑ i : Fin s, ∑ q ∈ J, d o (y i) q)) =
        ∑ i : Fin s, ∑ q ∈ J, ∑ y, p o y * d o (y i) q := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_comm]
  have hmargD (o : Site N) (i : Fin s) (q : Pair) :
      (∑ y, p o y * d o (y i) q) ≤
        ∑ t ∈ Finset.range (D + 1), ∑ u, step N t o u * d o u q := by
    calc
      (∑ y, p o y * d o (y i) q) =
          ∑ u, (∑ y, if y i = u then p o y else 0) * d o u q := by
        symm
        simp only [Finset.sum_mul, ite_mul, zero_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro y hy
        simp
      _ ≤ ∑ u, (∑ t ∈ Finset.range (D + 1), step N t o u) * d o u q := by
        apply Finset.sum_le_sum
        intro u hu
        exact mul_le_mul_of_nonneg_right (hmarg i o u) (hd o u q)
      _ = ∑ t ∈ Finset.range (D + 1), ∑ u, step N t o u * d o u q := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
  have hQ :
      avg N (fun o => ∑ y, p o y * (∑ i : Fin s, ∑ q ∈ J, d o (y i) q)) ≤ Q := by
    calc
      _ = avg N (fun o => ∑ i : Fin s, ∑ q ∈ J,
          ∑ y, p o y * d o (y i) q) := by
        apply congrArg (avg N)
        funext o
        exact hgroup o
      _ ≤ avg N (fun o => ∑ i : Fin s, ∑ q ∈ J,
          ∑ t ∈ Finset.range (D + 1), ∑ u, step N t o u * d o u q) := by
        apply avg_mono N
        intro o
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro q hq
        exact hmargD o i q
      _ = Q := by
        dsimp only [Q]
        simp_rw [walk_avg_finset_sum]
  have hsplit (o : Site N) :
      (∑ y, p o y * (ε + K * ∑ i : Fin s, ∑ q ∈ J, d o (y i) q)) =
        ε + K * (∑ y, p o y * (∑ i : Fin s, ∑ q ∈ J, d o (y i) q)) := by
    calc
      _ = ∑ y, (p o y * ε +
          K * (p o y * (∑ i : Fin s, ∑ q ∈ J, d o (y i) q))) := by
        apply Finset.sum_congr rfl
        intro y hy
        ring
      _ = (∑ y, p o y) * ε +
          K * (∑ y, p o y * (∑ i : Fin s, ∑ q ∈ J, d o (y i) q)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      _ = _ := by rw [hrow o, one_mul]
  rw [herror]
  calc
    _ ≤ avg N (fun o => |∑ y, p o y * (A y - B o)|) :=
      abs_avg_le N _
    _ ≤ avg N (fun o => ∑ y, p o y * |A y - B o|) := by
      apply avg_mono N
      intro o
      calc
        _ ≤ ∑ y, |p o y * (A y - B o)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = _ := by
          apply Finset.sum_congr rfl
          intro y hy
          rw [abs_mul, abs_of_nonneg (hp o y)]
    _ ≤ avg N (fun o => ∑ y,
        p o y * (ε + K * ∑ i : Fin s, ∑ q ∈ J, d o (y i) q)) := by
      apply avg_mono N
      intro o
      apply Finset.sum_le_sum
      intro y hy
      exact mul_le_mul_of_nonneg_left (hlocal o y) (hp o y)
    _ = ε + K * avg N (fun o =>
        ∑ y, p o y * (∑ i : Fin s, ∑ q ∈ J, d o (y i) q)) := by
      simp_rw [hsplit]
      rw [avg_add, avg_const, avg_mul]
    _ ≤ ε + K * Q := by
      linarith only [mul_le_mul_of_nonneg_left hQ hK]

private theorem walk_root_eq (β : ℝ) (N : Network) (hH : Homogeneous N)
    (H : Arr → ℝ) (o : Site N) :
    avg N (fun u => arrayMean β N ![u] (fun R => H (R 0))) =
      arrayMean β N ![o] (fun R => H (R 0)) := by
  have hval (u : Site N) :
      arrayMean β N ![u] (fun R => H (R 0)) =
        arrayMean β N ![o] (fun R => H (R 0)) := by
    obtain ⟨φ, hφ, hu⟩ := hH.1 o u
    have h := arrayMean_aut β N hφ ![o] (fun R => H (R 0))
    have hlist : (fun i : Fin 1 => φ (![o] i)) = ![u] := by
      funext i
      fin_cases i
      exact hu
    rw [hlist] at h
    exact h
  calc
    _ = avg N (fun _ => arrayMean β N ![o] (fun R => H (R 0))) := by
      apply congrArg (avg N)
      funext u
      exact hval u
    _ = _ := avg_const N _

private theorem walk_edge_eq (β : ℝ) (N : Network) (hH : Homogeneous N)
    (q : Pair) (o u : Site N) (hou : 0 < N.S o u) :
    walkSquare β N o u q =
      avg N (fun a => ∑ b, step N 1 a b * walkSquare β N a b q) := by
  have heq (a b : Site N) (hab : 0 < N.S a b) :
      walkSquare β N a b q = walkSquare β N o u q := by
    obtain ⟨φ, hφ, hoa, hub⟩ := hH.2 o u a b hou hab
    have h := walkSquare_aut β N hφ o u q
    simpa only [hoa, hub] using h
  symm
  calc
    _ = avg N (fun _ => walkSquare β N o u q) := by
      apply congrArg (avg N)
      funext a
      simp only [walk_step_one]
      calc
        (∑ b, N.S a b * walkSquare β N a b q) =
            ∑ b, N.S a b * walkSquare β N o u q := by
          apply Finset.sum_congr rfl
          intro b hb
          by_cases hab : 0 < N.S a b
          · rw [heq a b hab]
          · have hz : N.S a b = 0 :=
              le_antisymm (le_of_not_gt hab) (N.nonneg a b)
            simp only [hz, zero_mul]
        _ = walkSquare β N o u q := by
          rw [← Finset.sum_mul, N.row, one_mul]
    _ = _ := avg_const N _

private theorem walk_four_pow_one_le (t : ℕ) : (1 : ℝ) ≤ 4 ^ t := by
  induction t with
  | zero => norm_num
  | succ t ih =>
      rw [pow_succ]
      nlinarith

private theorem walk_four_pow_mono {t D : ℕ} (h : t ≤ D) :
    (4 : ℝ) ^ t ≤ 4 ^ D := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  have h0 : 0 ≤ (4 : ℝ) ^ t := pow_nonneg (by norm_num) t
  have hk := walk_four_pow_one_le k
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr hk)]

private theorem walk_path_bound (β : ℝ) (N : Network) (hH : Homogeneous N)
    (q : Pair) (t : ℕ) (o u : Site N) (ht : 0 < step N t o u) :
    walkSquare β N o u q ≤
      (4 : ℝ) ^ t *
        avg N (fun a => ∑ b, step N 1 a b * walkSquare β N a b q) := by
  classical
  let E : ℝ :=
    avg N (fun a => ∑ b, step N 1 a b * walkSquare β N a b q)
  have hE : 0 ≤ E := walk_energy_nonneg β N 1 q
  induction t generalizing o u with
  | zero =>
      have heq : o = u := by
        by_contra h
        simp [step, h] at ht
      subst u
      rw [walkSquare_self]
      change 0 ≤ (4 : ℝ) ^ 0 * E
      positivity
  | succ t ih =>
      change 0 < ∑ z, step N t o z * N.S z u at ht
      have hex : ∃ z, 0 < step N t o z * N.S z u := by
        by_contra h
        have hn : ∀ z, step N t o z * N.S z u ≤ 0 := by
          intro z
          exact le_of_not_gt (fun hz => h ⟨z, hz⟩)
        exact (not_le_of_gt ht) (Finset.sum_nonpos fun z hz => hn z)
      obtain ⟨z, hz⟩ := hex
      have hpos : 0 < step N t o z ∧ 0 < N.S z u := by
        rcases mul_pos_iff.mp hz with h | h
        · exact h
        · exact False.elim ((not_lt_of_ge (walk_step_nonneg N t o z)) h.1)
      have hleft : walkSquare β N o z q ≤ (4 : ℝ) ^ t * E :=
        ih o z hpos.1
      have hright : walkSquare β N z u q = E :=
        walk_edge_eq β N hH q z u hpos.2
      calc
        walkSquare β N o u q ≤
            2 * walkSquare β N o z q + 2 * walkSquare β N z u q :=
          walkSquare_triangle β N o z u q
        _ ≤ 2 * ((4 : ℝ) ^ t * E) + 2 * E := by
          rw [hright]
          linarith only [hleft]
        _ ≤ (4 : ℝ) ^ (t + 1) * E := by
          rw [pow_succ]
          have hprod : E ≤ (4 : ℝ) ^ t * E := by
            nlinarith [mul_nonneg (sub_nonneg.mpr (walk_four_pow_one_le t)) hE]
          nlinarith

private theorem near_diagonal_bound (β : ℝ) (N : Network) (hH : Homogeneous N)
    {s : ℕ} (D : ℕ) (x : Fin s → Site N) (hx : Near N D x)
    (F : (Fin s → Arr) → ℝ) (hF : Continuous F)
    (ε : ℝ) (J : Finset Pair) (K : ℝ) (hK : 0 ≤ K)
    (hdiag : ∀ (R : Fin s → Arr) (r : Arr),
      |F R - F (fun _ => r)| ≤
        ε + K * ∑ i, ∑ q ∈ J, ((R i q : ℝ) - r q) ^ 2) :
    |arrayMean β N x F -
      avg N (fun o => arrayMean β N ![o] (fun R => F (fun _ => R 0)))| ≤
      ε + K * (4 : ℝ) ^ D * ∑ i : Fin s, ∑ q ∈ J,
        avg N (fun o => ∑ u, step N 1 o u *
          arrayMean β N ![o, u] (fun R => ((R 0 q : ℝ) - R 1 q) ^ 2)) := by
  classical
  cases s with
  | zero =>
      let o : Site N := ⟨0, N.positive⟩
      have hb := walk_diagonal_mean_bound β N x o F hF ε J K hK hdiag
      have hr := walk_root_eq β N hH
        (fun r : Arr => F (fun _ : Fin 0 => r)) o
      rw [hr]
      simpa using hb
  | succ s =>
      let o : Site N := x 0
      let E : Pair → ℝ := fun q =>
        avg N (fun a => ∑ b, step N 1 a b * walkSquare β N a b q)
      have hE (q : Pair) : 0 ≤ E q :=
        walk_energy_nonneg β N 1 q
      have hdist (i : Fin (s + 1)) (q : Pair) :
          walkSquare β N o (x i) q ≤ (4 : ℝ) ^ D * E q := by
        obtain ⟨t, htD, ht⟩ := hx 0 i
        have hb : walkSquare β N o (x i) q ≤ (4 : ℝ) ^ t * E q :=
          walk_path_bound β N hH q t o (x i) ht
        exact hb.trans
          (mul_le_mul_of_nonneg_right (walk_four_pow_mono htD) (hE q))
      have hsum :
          (∑ i : Fin (s + 1), ∑ q ∈ J, walkSquare β N o (x i) q) ≤
            (4 : ℝ) ^ D * (∑ i : Fin (s + 1), ∑ q ∈ J, E q) := by
        calc
          _ ≤ ∑ i : Fin (s + 1), ∑ q ∈ J, (4 : ℝ) ^ D * E q := by
            apply Finset.sum_le_sum
            intro i hi
            apply Finset.sum_le_sum
            intro q hq
            exact hdist i q
          _ = _ := by simp_rw [Finset.mul_sum]
      have hb := walk_diagonal_mean_bound β N x o F hF ε J K hK hdiag
      rw [walk_root_eq β N hH
        (fun r : Arr => F (fun _ : Fin (s + 1) => r)) o]
      change
        |arrayMean β N x F -
          arrayMean β N ![o] (fun R => F (fun _ => R 0))| ≤
          ε + K * (4 : ℝ) ^ D * (∑ i : Fin (s + 1), ∑ q ∈ J, E q)
      calc
        _ ≤ ε + K *
            (∑ i : Fin (s + 1), ∑ q ∈ J, walkSquare β N o (x i) q) := hb
        _ ≤ ε + K * ((4 : ℝ) ^ D *
            (∑ i : Fin (s + 1), ∑ q ∈ J, E q)) := by
          linarith only [mul_le_mul_of_nonneg_left hsum hK]
        _ = _ := by ring

private theorem boundedWalk_tendsto_zero (f : ℕ → ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ b : ℕ → ℝ,
      Tendsto b atTop (𝓝 0) ∧ ∀ m, |f m| ≤ ε + b m) :
    Tendsto f atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨b, hb, hbound⟩ := h (ε / 2) (half_pos hε)
  have hb' : ∀ᶠ m in atTop, b m < ε / 2 :=
    (tendsto_order.1 hb).2 (ε / 2) (half_pos hε)
  filter_upwards [hb'] with m hm
  rw [Real.dist_eq, sub_zero]
  exact (hbound m).trans_lt (by linarith)

theorem walk_arrays (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ)
    (N : ℕ → Network) (hN : diffuse N) (s D : ℕ)
    (w : ∀ m, Selection (N m) s) (hw : ∀ m, Walks (N m) D (w m))
    (F : (Fin s → Arr) → ℝ) (hF : Continuous F) :
    Tendsto (fun m => ∑ x, w m x * arrayMean β (N m) x F) atTop
      (𝓝 (∫ r, F (fun _ => r) ∂(signedLaw μ : Measure Arr))) := by
  classical
  have hroot := root_array C hβ hμ N hN
    (fun r : Arr => F (fun _ : Fin s => r))
    (hF.comp (continuous_pi fun _ => continuous_id))
  have herr :
      Tendsto (fun m =>
        (∑ x, w m x * arrayMean β (N m) x F) -
          avg (N m) (fun o =>
            arrayMean β (N m) ![o] (fun R => F (fun _ => R 0))))
        atTop (𝓝 0) := by
    apply boundedWalk_tendsto_zero
    intro ε hε
    obtain ⟨J, K, hK, hdiag⟩ := diag_compare F hF hε
    let B : ℕ → ℝ := fun m =>
      ∑ i : Fin s, ∑ q ∈ J, ∑ t ∈ Finset.range (D + 1),
        avg (N m) (fun o => ∑ u, step (N m) t o u *
          arrayMean β (N m) ![o, u]
            (fun R => ((R 0 q : ℝ) - R 1 q) ^ 2))
    have hB : Tendsto B atTop (𝓝 0) := by
      dsimp only [B]
      simpa only [Finset.sum_const_zero] using
        (tendsto_finset_sum (Finset.univ : Finset (Fin s)) fun i hi =>
          tendsto_finset_sum J fun q hq =>
            tendsto_finset_sum (Finset.range (D + 1)) fun t ht =>
              walk_sync C hβ hμ N hN t q)
    refine ⟨(fun m => K * B m), ?_, ?_⟩
    · simpa only [mul_zero] using hB.const_mul K
    · intro m
      exact walk_diagonal_bound β (N m) D (w m) (hw m) F hF ε J K hK hdiag
  simpa only [sub_add_cancel, zero_add] using herr.add hroot

theorem near_arrays (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ)
    (N : ℕ → Network) (hN : diffuse N) (hH : ∀ m, Homogeneous (N m)) (s D : ℕ)
    (x : ∀ m, Fin s → Site (N m)) (hx : ∀ m, Near (N m) D (x m))
    (F : (Fin s → Arr) → ℝ) (hF : Continuous F) :
    Tendsto (fun m => arrayMean β (N m) (x m) F) atTop
      (𝓝 (∫ r, F (fun _ => r) ∂(signedLaw μ : Measure Arr))) := by
  classical
  have hroot := root_array C hβ hμ N hN
    (fun r : Arr => F (fun _ : Fin s => r))
    (hF.comp (continuous_pi fun _ => continuous_id))
  have herr :
      Tendsto (fun m =>
        arrayMean β (N m) (x m) F -
          avg (N m) (fun o =>
            arrayMean β (N m) ![o] (fun R => F (fun _ => R 0))))
        atTop (𝓝 0) := by
    apply boundedWalk_tendsto_zero
    intro ε hε
    obtain ⟨J, K, hK, hdiag⟩ := diag_compare F hF hε
    let B : ℕ → ℝ := fun m =>
      ∑ i : Fin s, ∑ q ∈ J,
        avg (N m) (fun o => ∑ u, step (N m) 1 o u *
          arrayMean β (N m) ![o, u]
            (fun R => ((R 0 q : ℝ) - R 1 q) ^ 2))
    have hB : Tendsto B atTop (𝓝 0) := by
      dsimp only [B]
      simpa only [Finset.sum_const_zero] using
        (tendsto_finset_sum (Finset.univ : Finset (Fin s)) fun i hi =>
          tendsto_finset_sum J fun q hq =>
            walk_sync C hβ hμ N hN 1 q)
    refine ⟨(fun m => (K * (4 : ℝ) ^ D) * B m), ?_, ?_⟩
    · simpa only [mul_zero] using hB.const_mul (K * (4 : ℝ) ^ D)
    · intro m
      exact near_diagonal_bound β (N m) (hH m) D (x m) (hx m)
        F hF ε J K hK hdiag
  simpa only [sub_add_cancel, zero_add] using herr.add hroot

end SpinGlass
