module

public import SpinGlass.Proofs.LimGrid

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1200000
set_option maxRecDepth 2048

namespace SpinGlass.FiniteLaw
variable {k : ℕ} (ν : FiniteLaw k) {l : Grid k}

private lemma climb_shift (a : ℕ → ℝ) (Q : ℕ → Mat k) (f : Vec k → ℝ)
    (n m : ℕ) :
    climb (fun i => a (i + 1)) (fun i => Q (i + 1)) f n m =
      climb a Q f n (m + 1) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
      simp only [climb, ih]

private lemma pull_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℕ → ℝ) (Q : ℕ → Mat k) (F : ℕ → Vec k → ℝ) (G : Vec k → E)
    (n m : ℕ) :
    pull (fun i => a (i + 1)) (fun i => Q (i + 1))
        (fun i => F (i + 1)) G n m =
      pull a Q F G n (m + 1) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
      simp only [pull, ih]

private lemma stage_shift (a : ℕ → ℝ) (Q : ℕ → Mat k) (f : Vec k → ℝ)
    (L m : ℕ) :
    stage (fun i => a (i + 1)) (fun i => Q (i + 1)) f L m =
      stage a Q f (L + 1) (m + 1) := by
  simpa only [stage, Nat.add_sub_add_right] using
    climb_shift a Q f (L - m) m

private lemma pull_stage_shift {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℕ → ℝ) (Q : ℕ → Mat k) (f : Vec k → ℝ) (G : Vec k → E)
    (L n m : ℕ) :
    pull (fun i => a (i + 1)) (fun i => Q (i + 1))
        (stage (fun i => a (i + 1)) (fun i => Q (i + 1)) f L) G n m =
      pull a Q (stage a Q f (L + 1)) G n (m + 1) := by
  have hs :
      stage (fun i => a (i + 1)) (fun i => Q (i + 1)) f L =
        fun i => stage a Q f (L + 1) (i + 1) := by
    funext i
    exact stage_shift a Q f L i
  rw [hs]
  exact pull_shift a Q (stage a Q f (L + 1)) G n m

private lemma recursion_eq_climb (f : Vec k → ℝ) (p : Mat k) (l : Grid k) :
    Grid.recursion f p l =
      climb l.times (Grid.incs p l) f l.length 0 := by
  induction l generalizing p with
  | nil => rfl
  | cons aq l ih =>
      rcases aq with ⟨a, q⟩
      change logStep a ((2 : ℝ) • (q - p)) (Grid.recursion f q l) =
        logStep a ((2 : ℝ) • (q - p))
          (climb (Grid.times ((a, q) :: l)) (Grid.incs p ((a, q) :: l))
            f l.length 1)
      rw [ih q]
      exact congrArg (logStep a ((2 : ℝ) • (q - p)))
        (climb_shift (Grid.times ((a, q) :: l))
          (Grid.incs p ((a, q) :: l)) f l.length 0)

private lemma condMean_eq_pull (f : Vec k → ℝ) (g : Vec k → Vec k)
    (p : Mat k) (l : Grid k) :
    Grid.condMean f g p l =
      pull l.times (Grid.incs p l)
        (stage l.times (Grid.incs p l) f l.length) g l.length 0 := by
  induction l generalizing p with
  | nil => rfl
  | cons aq l ih =>
      rcases aq with ⟨a, q⟩
      change
        tiltStep a ((2 : ℝ) • (q - p))
            (Grid.recursion f q l) (Grid.condMean f g q l) =
          tiltStep a ((2 : ℝ) • (q - p))
            (stage (Grid.times ((a, q) :: l)) (Grid.incs p ((a, q) :: l))
              f (l.length + 1) 1)
            (pull (Grid.times ((a, q) :: l)) (Grid.incs p ((a, q) :: l))
              (stage (Grid.times ((a, q) :: l)) (Grid.incs p ((a, q) :: l))
                f (l.length + 1))
              g l.length 1)
      rw [recursion_eq_climb, ih q]
      apply congrArg₂ (tiltStep a ((2 : ℝ) • (q - p)))
      · exact stage_shift (Grid.times ((a, q) :: l))
          (Grid.incs p ((a, q) :: l)) f l.length 0
      · exact pull_stage_shift (Grid.times ((a, q) :: l))
          (Grid.incs p ((a, q) :: l)) f g l.length l.length 0

theorem objective_eq (l : Grid k) (h : Vec k → ℝ) :
    ν.objective l h = ν.obj l.times (Grid.incs 0 l) l.length h := by
  unfold objective obj
  rw [recursion_eq_climb]

private lemma moment_zero_eq (l : Grid k) (h : Vec k → ℝ) :
    Grid.moment (ν.terminal h) (ν.spinMean h) 0 0 l 0 =
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (ν.mom l.times (Grid.incs 0 l) l.length h 0) := by
  have hc :
      Grid.condMean (ν.terminal h) (ν.spinMean h) 0 l =
        ν.mean l.times (Grid.incs 0 l) l.length h 0 := by
    simpa only [mean, Nat.sub_zero] using
      condMean_eq_pull (ν.terminal h) (ν.spinMean h) 0 l
  change
    Matrix.toEuclideanCLM (𝕜 := ℝ)
        (outer
          (Grid.condMean (ν.terminal h) (ν.spinMean h) 0 l 0)
          (Grid.condMean (ν.terminal h) (ν.spinMean h) 0 l 0)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (ν.mom l.times (Grid.incs 0 l) l.length h 0)
  simp only [hc, mom, pull, outer]

private lemma mean_tail_eq (h : Vec k → ℝ) (p : Mat k) (a : ℝ)
    (q : Mat k) (l : Grid k) (j : ℕ) :
    ν.mean l.times (Grid.incs q l) l.length h j =
      ν.mean (Grid.times ((a, q) :: l)) (Grid.incs p ((a, q) :: l))
        (l.length + 1) h (j + 1) := by
  have ht :
      (fun i : ℕ => Grid.times ((a, q) :: l) (i + 1)) = l.times := by
    funext i
    rfl
  have hQ :
      (fun i : ℕ => Grid.incs p ((a, q) :: l) (i + 1)) = Grid.incs q l := by
    funext i
    rfl
  have hs :=
    pull_stage_shift (Grid.times ((a, q) :: l))
      (Grid.incs p ((a, q) :: l)) (ν.terminal h) (ν.spinMean h)
      l.length (l.length - j) j
  rw [ht, hQ] at hs
  simpa only [mean, Nat.add_sub_add_right] using hs

private lemma moment_eq_pull (h : Vec k → ℝ) (p : Mat k) (l : Grid k)
    (j : ℕ) (hj : j ≤ l.length) :
    Grid.moment (ν.terminal h) (ν.spinMean h) j p l =
      pull l.times (Grid.incs p l)
        (stage l.times (Grid.incs p l) (ν.terminal h) l.length)
        (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ)
          (outer
            (ν.mean l.times (Grid.incs p l) l.length h j x)
            (ν.mean l.times (Grid.incs p l) l.length h j x)))
        j 0 := by
  induction j generalizing p l with
  | zero =>
      have hc :
          Grid.condMean (ν.terminal h) (ν.spinMean h) p l =
            ν.mean l.times (Grid.incs p l) l.length h 0 := by
        simpa only [mean, Nat.sub_zero] using
          condMean_eq_pull (ν.terminal h) (ν.spinMean h) p l
      funext x
      change
        Matrix.toEuclideanCLM (𝕜 := ℝ)
            (outer
              (Grid.condMean (ν.terminal h) (ν.spinMean h) p l x)
              (Grid.condMean (ν.terminal h) (ν.spinMean h) p l x)) =
          Matrix.toEuclideanCLM (𝕜 := ℝ)
            (outer
              (ν.mean l.times (Grid.incs p l) l.length h 0 x)
              (ν.mean l.times (Grid.incs p l) l.length h 0 x))
      simp only [hc]
  | succ j ih =>
      cases l with
      | nil =>
          simp only [List.length_nil] at hj
          omega
      | cons aq l =>
          rcases aq with ⟨a, q⟩
          have hj' : j ≤ l.length := Nat.le_of_succ_le_succ hj
          change
            tiltStep a ((2 : ℝ) • (q - p))
                (Grid.recursion (ν.terminal h) q l)
                (Grid.moment (ν.terminal h) (ν.spinMean h) j q l) =
              tiltStep a ((2 : ℝ) • (q - p))
                (stage (Grid.times ((a, q) :: l))
                  (Grid.incs p ((a, q) :: l))
                  (ν.terminal h) (l.length + 1) 1)
                (pull (Grid.times ((a, q) :: l))
                  (Grid.incs p ((a, q) :: l))
                  (stage (Grid.times ((a, q) :: l))
                    (Grid.incs p ((a, q) :: l))
                    (ν.terminal h) (l.length + 1))
                  (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ)
                    (outer
                      (ν.mean (Grid.times ((a, q) :: l))
                        (Grid.incs p ((a, q) :: l))
                        (l.length + 1) h (j + 1) x)
                      (ν.mean (Grid.times ((a, q) :: l))
                        (Grid.incs p ((a, q) :: l))
                        (l.length + 1) h (j + 1) x)))
                  j 1)
          rw [ih q l hj', recursion_eq_climb]
          simp only [mean_tail_eq ν h p a q l j]
          apply congrArg₂ (tiltStep a ((2 : ℝ) • (q - p)))
          · exact stage_shift (Grid.times ((a, q) :: l))
              (Grid.incs p ((a, q) :: l)) (ν.terminal h) l.length 0
          · exact pull_stage_shift (E := Vec k →L[ℝ] Vec k)
              (Grid.times ((a, q) :: l))
              (Grid.incs p ((a, q) :: l)) (ν.terminal h) _
              l.length j 0

private lemma pull_map_of_integrable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a : ℕ → ℝ) (Q : ℕ → Mat k) (F : ℕ → Vec k → ℝ)
    (G : Vec k → E) (T : E →L[ℝ] ℝ) (J : ℕ)
    (hG : ∀ n m, m + n < J → ∀ x : Vec k,
      Integrable
        (fun z => Real.exp (a m * F (m + 1) (x + z)) •
          pull a Q F G n (m + 1) (x + z))
        (gauss (Q m)))
    (n m : ℕ) (hnm : m + n ≤ J) :
    ∀ x : Vec k,
      T (pull a Q F G n m x) =
        pull a Q F (fun y => T (G y)) n m x := by
  induction n generalizing m with
  | zero =>
      intro x
      rfl
  | succ n ih =>
      intro x
      have hi :
          Integrable
            (fun z => Real.exp (a m * F (m + 1) (x + z)) •
              pull a Q F G n (m + 1) (x + z))
            (gauss (Q m)) :=
        hG n m (by omega) x
      have hc :
          T (∫ z, Real.exp (a m * F (m + 1) (x + z)) •
              pull a Q F G n (m + 1) (x + z) ∂gauss (Q m)) =
            ∫ z, T (Real.exp (a m * F (m + 1) (x + z)) •
              pull a Q F G n (m + 1) (x + z)) ∂gauss (Q m) := by
        first
        | exact T.integral_comp_comm hi
        | exact (T.integral_comp_comm hi).symm
      simp only [pull, tiltStep]
      rw [map_smul, hc]
      apply congrArg
        (fun t : ℝ =>
          (∫ z, Real.exp (a m * F (m + 1) (x + z)) ∂gauss (Q m))⁻¹ • t)
      apply integral_congr_ae
      filter_upwards [] with z
      rw [map_smul, ih (m + 1) (by omega) (x + z)]

private def momentEntry (p q : Fin k) :
    (Vec k →L[ℝ] Vec k) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm A) p q
      map_add' := fun A B => by
        simp
      map_smul' := fun c A => by
        simp }

private lemma momentEntry_toEuclideanCLM (p q : Fin k) (A : Mat k) :
    momentEntry p q (Matrix.toEuclideanCLM (𝕜 := ℝ) A) = A p q := by
  change
    ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A)) p q = A p q
  rw [(Matrix.toEuclideanCLM (𝕜 := ℝ)).symm_apply_apply]

private lemma integrable_weight_smul {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {w : α → ℝ} {G : α → E}
    (hw : Integrable w μ) (hG : StronglyMeasurable G)
    (C : ℝ) (hC : ∀ z, ‖G z‖ ≤ C) :
    Integrable (fun z => w z • G z) μ := by
  refine (hw.norm.mul_const C).mono'
    (hw.aestronglyMeasurable.smul hG.aestronglyMeasurable) ?_
  filter_upwards [] with z
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hC z) (norm_nonneg (w z))

private lemma integrable_stage_weight
    (a : ℕ → ℝ) (Q : ℕ → Mat k) (L : ℕ) (h : Vec k → ℝ)
    (ha : ∀ m < L, 0 ≤ a m) (m : ℕ) (hm : m < L) (x : Vec k) :
    Integrable
      (fun z =>
        Real.exp (a m * stage a Q (ν.terminal h) L (m + 1) (x + z)))
      (gauss (Q m)) := by
  have hf :
      LipW ν.radius
        (climb a Q (ν.terminal h) (L - (m + 1)) (m + 1)) :=
    ν.climb_lip ha Q h (L - (m + 1)) (m + 1) (by omega)
  exact hf.integrable_exp (a m) (Q m) x

private lemma lipW_continuous {R : ℝ} {f : Vec k → ℝ}
    (hf : LipW R f) : Continuous f := by
  have hLip : LipschitzWith ‖R‖₊ f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Real.dist_eq, dist_eq_norm, coe_nnnorm, Real.norm_eq_abs] using
      (hf x y).trans
        (mul_le_mul_of_nonneg_right (le_abs_self R) (norm_nonneg (x - y)))
  exact hLip.continuous

private lemma tiltStep_stronglyMeasurable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a : ℝ) (Q : Mat k) (f : Vec k → ℝ) (G : Vec k → E)
    (hf : StronglyMeasurable f) (hG : StronglyMeasurable G) :
    StronglyMeasurable (tiltStep a Q f G) := by
  letI : IsProbabilityMeasure (gauss Q) := by
    unfold gauss
    infer_instance
  have hadd : Measurable (fun p : Vec k × Vec k => p.1 + p.2) :=
    (continuous_fst.add continuous_snd).measurable
  have hw :
      StronglyMeasurable
        (fun p : Vec k × Vec k => Real.exp (a * f (p.1 + p.2))) :=
    (Real.measurable_exp.comp
      (measurable_const.mul (hf.measurable.comp hadd))).stronglyMeasurable
  have hnum :
      StronglyMeasurable
        (fun p : Vec k × Vec k =>
          Real.exp (a * f (p.1 + p.2)) • G (p.1 + p.2)) :=
    hw.smul (hG.comp_measurable hadd)
  have hd :
      StronglyMeasurable
        (fun x : Vec k => ∫ z, Real.exp (a * f (x + z)) ∂gauss Q) :=
    hw.integral_prod_right'
  have hn :
      StronglyMeasurable
        (fun x : Vec k =>
          ∫ z, Real.exp (a * f (x + z)) • G (x + z) ∂gauss Q) :=
    hnum.integral_prod_right'
  exact hd.measurable.inv.stronglyMeasurable.smul hn

private lemma tiltStep_norm_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a : ℝ) (Q : Mat k) (f : Vec k → ℝ) (G : Vec k → E)
    (hG : StronglyMeasurable G) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ y, ‖G y‖ ≤ C) (x : Vec k)
    (hw : Integrable (fun z => Real.exp (a * f (x + z))) (gauss Q)) :
    ‖tiltStep a Q f G x‖ ≤ C := by
  let w : Vec k → ℝ := fun z => Real.exp (a * f (x + z))
  let D : ℝ := ∫ z, w z ∂gauss Q
  have hw' : Integrable w (gauss Q) := hw
  have hw0 (z : Vec k) : 0 ≤ w z := (Real.exp_pos _).le
  have hD0 : 0 ≤ D := integral_nonneg hw0
  have hGI :
      Integrable (fun z => w z • G (x + z)) (gauss Q) :=
    integrable_weight_smul hw'
      (hG.comp_measurable (continuous_const.add continuous_id).measurable)
      C (fun z => hC (x + z))
  have hb :
      ‖∫ z, w z • G (x + z) ∂gauss Q‖ ≤ D * C := by
    calc
      ‖∫ z, w z • G (x + z) ∂gauss Q‖ ≤
          ∫ z, ‖w z • G (x + z)‖ ∂gauss Q :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ z, w z * C ∂gauss Q := by
        apply integral_mono hGI.norm (hw'.mul_const C)
        intro z
        change ‖w z • G (x + z)‖ ≤ w z * C
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw0 z)]
        exact mul_le_mul_of_nonneg_left (hC (x + z)) (hw0 z)
      _ = D * C := integral_mul_const C w
  change ‖D⁻¹ • (∫ z, w z • G (x + z) ∂gauss Q)‖ ≤ C
  by_cases hD : D = 0
  · simpa only [hD, inv_zero, zero_smul, norm_zero] using hC0
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hD0)]
    calc
      D⁻¹ * ‖∫ z, w z • G (x + z) ∂gauss Q‖ ≤ D⁻¹ * (D * C) :=
        mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hD0)
      _ = C := by
        rw [← mul_assoc, inv_mul_cancel₀ hD, one_mul]

private lemma pull_stage_regular {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a : ℕ → ℝ) (Q : ℕ → Mat k) (L : ℕ) (h : Vec k → ℝ)
    (ha : ∀ m < L, 0 ≤ a m) (G : Vec k → E)
    (hG : StronglyMeasurable G) (C : ℝ) (hC : ∀ y, ‖G y‖ ≤ C)
    (n m : ℕ) (hnm : m + n ≤ L) :
    StronglyMeasurable
        (pull a Q (stage a Q (ν.terminal h) L) G n m) ∧
      ∀ y, ‖pull a Q (stage a Q (ν.terminal h) L) G n m y‖ ≤ C := by
  induction n generalizing m with
  | zero =>
      exact ⟨hG, hC⟩
  | succ n ih =>
      obtain ⟨hP, hB⟩ := ih (m + 1) (by omega)
      have hf :
          StronglyMeasurable (stage a Q (ν.terminal h) L (m + 1)) := by
        apply Continuous.stronglyMeasurable
        exact lipW_continuous
          (ν.climb_lip ha Q h (L - (m + 1)) (m + 1) (by omega))
      constructor
      · exact tiltStep_stronglyMeasurable
          (a m) (Q m) (stage a Q (ν.terminal h) L (m + 1)) _ hf hP
      · intro x
        exact tiltStep_norm_le
          (a m) (Q m) (stage a Q (ν.terminal h) L (m + 1)) _
          hP C ((norm_nonneg (G 0)).trans (hC 0)) hB x
          (integrable_stage_weight ν a Q L h ha m (by omega) x)

private lemma list_partition_pos (h : Vec k → ℝ) (x : Vec k) :
    0 < ∑ s ∈ ν.supp, Real.exp (h s + inner ℝ s x) := by
  obtain ⟨s, hs⟩ := ν.nonempty
  exact lt_of_lt_of_le (Real.exp_pos (h s + inner ℝ s x))
    (Finset.single_le_sum
      (fun t _ => (Real.exp_pos (h t + inner ℝ t x)).le) hs)

private lemma list_spinMean_continuous (h : Vec k → ℝ) :
    Continuous (ν.spinMean h) := by
  have hexp (s : Vec k) :
      Continuous (fun x : Vec k => Real.exp (h s + inner ℝ s x)) := by
    fun_prop
  have hd :
      Continuous (fun x : Vec k =>
        ∑ s ∈ ν.supp, Real.exp (h s + inner ℝ s x)) :=
    continuous_finset_sum ν.supp (fun s _ => hexp s)
  have hn :
      Continuous (fun x : Vec k =>
        ∑ s ∈ ν.supp, Real.exp (h s + inner ℝ s x) • s) :=
    continuous_finset_sum ν.supp
      (fun s _ => (hexp s).smul continuous_const)
  exact (hd.inv₀ (fun x => ne_of_gt (list_partition_pos ν h x))).smul hn

private lemma list_norm_le_radius (s : Vec k) (hs : s ∈ ν.supp) :
    ‖s‖ ≤ ν.radius := by
  exact Finset.le_sup' (f := fun t : Vec k => ‖t‖) hs

private lemma list_spinMean_norm_le (h : Vec k → ℝ) :
    ∀ x, ‖ν.spinMean h x‖ ≤ ν.radius := by
  intro x
  let D : ℝ := ∑ s ∈ ν.supp, Real.exp (h s + inner ℝ s x)
  have hD : 0 < D := list_partition_pos ν h x
  have hsum :
      ‖∑ s ∈ ν.supp, Real.exp (h s + inner ℝ s x) • s‖ ≤ D * ν.radius := by
    calc
      ‖∑ s ∈ ν.supp, Real.exp (h s + inner ℝ s x) • s‖ ≤
          ∑ s ∈ ν.supp, ‖Real.exp (h s + inner ℝ s x) • s‖ :=
        norm_sum_le _ _
      _ ≤ ∑ s ∈ ν.supp, Real.exp (h s + inner ℝ s x) * ν.radius := by
        apply Finset.sum_le_sum
        intro s hs
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left
          (list_norm_le_radius ν s hs) (Real.exp_pos _).le
      _ = D * ν.radius := by
        dsimp [D]
        rw [Finset.sum_mul]
  change
    ‖D⁻¹ • (∑ s ∈ ν.supp, Real.exp (h s + inner ℝ s x) • s)‖ ≤ ν.radius
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hD)]
  calc
    D⁻¹ * ‖∑ s ∈ ν.supp, Real.exp (h s + inner ℝ s x) • s‖ ≤
        D⁻¹ * (D * ν.radius) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hD.le)
    _ = ν.radius := by
      rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hD), one_mul]

private def vectorEntry (p : Fin k) : Vec k →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => v p
      map_add' := fun v w => rfl
      map_smul' := fun c v => rfl }

private def matrixAction : Mat k →L[ℝ] (Vec k →L[ℝ] Vec k) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => Matrix.toEuclideanCLM (𝕜 := ℝ) A
      map_add' := fun A B => by simp
      map_smul' := fun c A => by simp }

private lemma outer_action_continuous :
    Continuous (fun v : Vec k =>
      Matrix.toEuclideanCLM (𝕜 := ℝ) (outer v v)) := by
  have hc : Continuous (fun v : Vec k => outer v v) := by
    apply continuous_pi
    intro p
    apply continuous_pi
    intro q
    exact (vectorEntry p).continuous.mul (vectorEntry q).continuous
  exact (matrixAction (k := k)).continuous.comp hc

private lemma moment_pull_regular
    (a : ℕ → ℝ) (Q : ℕ → Mat k) (L : ℕ) (h : Vec k → ℝ)
    (j : ℕ) (ha : ∀ m < L, 0 ≤ a m) (hj : j ≤ L)
    (n m : ℕ) (hnm : m + n < j) :
    StronglyMeasurable
        (pull a Q (stage a Q (ν.terminal h) L)
          (fun y => Matrix.toEuclideanCLM (𝕜 := ℝ)
            (outer
              (ν.mean a Q L h j y)
              (ν.mean a Q L h j y)))
          n (m + 1)) ∧
      ∃ C : ℝ, ∀ y : Vec k,
        ‖pull a Q (stage a Q (ν.terminal h) L)
          (fun z => Matrix.toEuclideanCLM (𝕜 := ℝ)
            (outer
              (ν.mean a Q L h j z)
              (ν.mean a Q L h j z)))
          n (m + 1) y‖ ≤ C := by
  obtain ⟨hmean, hmean_bound⟩ :=
    pull_stage_regular ν a Q L h ha (ν.spinMean h)
      (list_spinMean_continuous ν h).stronglyMeasurable
      ν.radius (list_spinMean_norm_le ν h) (L - j) j (by omega)
  have hm : StronglyMeasurable (ν.mean a Q L h j) := hmean
  have hmb : ∀ y, ‖ν.mean a Q L h j y‖ ≤ ν.radius := hmean_bound
  obtain ⟨C, hC⟩ :=
    ((isCompact_closedBall (0 : Vec k) ν.radius).image
      (outer_action_continuous (k := k))).isBounded.exists_norm_le
  have hbase :
      StronglyMeasurable
        (fun y => Matrix.toEuclideanCLM (𝕜 := ℝ)
          (outer (ν.mean a Q L h j y) (ν.mean a Q L h j y))) :=
    (outer_action_continuous (k := k)).stronglyMeasurable.comp_measurable hm.measurable
  have hb :
      ∀ y, ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (outer (ν.mean a Q L h j y) (ν.mean a Q L h j y))‖ ≤ C := by
    intro y
    apply hC
    refine ⟨ν.mean a Q L h j y, ?_, rfl⟩
    simpa only [Metric.mem_closedBall, dist_zero_right] using hmb y
  obtain ⟨hP, hB⟩ :=
    pull_stage_regular ν a Q L h ha
      (fun y => Matrix.toEuclideanCLM (𝕜 := ℝ)
        (outer (ν.mean a Q L h j y) (ν.mean a Q L h j y)))
      hbase C hb n (m + 1) (by omega)
  exact ⟨hP, C, hB⟩

private lemma integrable_moment_pull
    (a : ℕ → ℝ) (Q : ℕ → Mat k) (L : ℕ) (h : Vec k → ℝ)
    (j : ℕ) (ha : ∀ m < L, 0 ≤ a m) (hj : j ≤ L)
    (n m : ℕ) (hnm : m + n < j) (x : Vec k) :
    Integrable
      (fun z =>
        Real.exp (a m * stage a Q (ν.terminal h) L (m + 1) (x + z)) •
          pull a Q (stage a Q (ν.terminal h) L)
            (fun y => Matrix.toEuclideanCLM (𝕜 := ℝ)
              (outer
                (ν.mean a Q L h j y)
                (ν.mean a Q L h j y)))
            n (m + 1) (x + z))
      (gauss (Q m)) := by
  obtain ⟨hG, C, hC⟩ :=
    moment_pull_regular ν a Q L h j ha hj n m hnm
  have hw := integrable_stage_weight ν a Q L h ha m (by omega) x
  have hshift : Measurable (fun z : Vec k => x + z) :=
    (continuous_const.add continuous_id).measurable
  exact integrable_weight_smul hw (hG.comp_measurable hshift) C
    (fun z => hC (x + z))

private lemma pull_outer_eq_mom
    (a : ℕ → ℝ) (Q : ℕ → Mat k) (L : ℕ) (h : Vec k → ℝ)
    (j : ℕ) (ha : ∀ m < L, 0 ≤ a m) (hj : j ≤ L) :
    pull a Q (stage a Q (ν.terminal h) L)
        (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ)
          (outer
            (ν.mean a Q L h j x)
            (ν.mean a Q L h j x)))
        j 0 0 =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (ν.mom a Q L h j) := by
  have hm :
      (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
        (pull a Q (stage a Q (ν.terminal h) L)
          (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ)
            (outer
              (ν.mean a Q L h j x)
              (ν.mean a Q L h j x)))
          j 0 0) =
        ν.mom a Q L h j := by
    ext p q
    change momentEntry p q _ = _
    have hmap :=
      pull_map_of_integrable a Q (stage a Q (ν.terminal h) L)
        (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ)
          (outer
            (ν.mean a Q L h j x)
            (ν.mean a Q L h j x)))
        (momentEntry p q) j
        (fun n m hnm x =>
          integrable_moment_pull ν a Q L h j ha hj n m hnm x)
        j 0 (by omega) (0 : Vec k)
    simpa only [momentEntry_toEuclideanCLM, outer, Matrix.of_apply, mom] using hmap
  exact
    ((Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply _).symm.trans
      (congrArg (fun A : Mat k => Matrix.toEuclideanCLM (𝕜 := ℝ) A) hm)

private lemma moment_succ_eq (hl : l.Valid) (h : Vec k → ℝ)
    (j : ℕ) (hj : j + 1 ≤ l.length) :
    Grid.moment (ν.terminal h) (ν.spinMean h) (j + 1) 0 l 0 =
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (ν.mom l.times (Grid.incs 0 l) l.length h (j + 1)) := by
  have ht := Grid.times_spec hl
  have ha : ∀ m < l.length, 0 ≤ l.times m := by
    intro m
    induction m with
    | zero =>
        intro _
        exact ht.nonneg
    | succ m ih =>
        intro hm
        exact (ih (by omega)).trans (ht.inc m (by omega)).le
  exact
    (congrFun (moment_eq_pull ν h 0 l (j + 1) hj) 0).trans
      (pull_outer_eq_mom ν l.times (Grid.incs 0 l) l.length h (j + 1) ha hj)

private lemma moment_eq_mom (hl : l.Valid) (h : Vec k → ℝ)
    (j : ℕ) (hj : j ≤ l.length) :
    Grid.moment (ν.terminal h) (ν.spinMean h) j 0 l 0 =
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (ν.mom l.times (Grid.incs 0 l) l.length h j) := by
  cases j with
  | zero =>
      exact moment_zero_eq ν l h
  | succ j =>
      exact moment_succ_eq ν hl h j hj

theorem spinMoment_eq (hl : l.Valid) (h : Vec k → ℝ) (s : ℝ) :
    ν.spinMoment l h s = ν.mom l.times (Grid.incs 0 l) l.length h (Grid.index l s) := by
  have hm :=
    moment_eq_mom ν hl h (Grid.index l s) (Grid.index_le l s)
  simpa only [spinMoment, hm] using
    (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm_apply_apply
      (ν.mom l.times (Grid.incs 0 l) l.length h (Grid.index l s))

end SpinGlass.FiniteLaw
