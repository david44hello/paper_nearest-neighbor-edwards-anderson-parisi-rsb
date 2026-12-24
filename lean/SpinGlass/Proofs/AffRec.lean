-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.AffClimb
public import SpinGlass.Proofs.AffField

/-! The cited recursion for sums over a cascade in the notation of Section 4, and a bound of
the fluctuations of the logarithm of such a sum. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass.Aff
variable (c : FiniteLevels) {k : ℕ}

private lemma times_eq (m : ℕ) (h : m + 1 < c.r + 2) : times c m = c.m ⟨m + 1, h⟩ := by
  unfold times
  exact dif_pos h

theorem times_spec : Times c.r (times c) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [times_eq c 0 (by omega)]
    have h : c.m 0 < c.m ⟨0 + 1, by omega⟩ := c.mono (by rw [Fin.lt_def]; simp)
    exact lt_of_eq_of_lt c.first.symm h
  · intro i hi
    rw [times_eq c i (by omega), times_eq c (i + 1) (by omega)]
    exact c.mono (Fin.mk_lt_mk.mpr (by omega))
  · rw [times_eq c c.r (by omega)]
    exact c.last

private lemma times_pos : ∀ i : ℕ, i ≤ c.r → 0 < times c i := by
  intro i
  induction i with
  | zero => exact fun _ => (times_spec c).pos
  | succ n ih => exact fun h => (ih (by omega)).trans ((times_spec c).inc n (by omega))

/-- The logarithm of the weighted sum of `exp F` at the sums of the marks. -/
def leafLog (F : Vec k → ℝ) (z : World c k) : ℝ :=
  Real.log (∫ α, Real.exp (F (∑ m : Fin c.r, z.2 (m, c.ancestor α (m + 1))))
    ∂(c.leafLaw z.1 : Measure c.Leaf))

/-! ### Laws -/

private instance gauss_prob (Q : Mat k) : IsProbabilityMeasure (gauss Q) := by
  unfold gauss
  infer_instance

private instance marks_prob (Q : ℕ → Mat k) : IsProbabilityMeasure (marksLaw c Q) := by
  unfold marksLaw
  infer_instance

private instance world_prob (Q : ℕ → Mat k) : IsProbabilityMeasure (worldLaw c Q) := by
  unfold worldLaw
  infer_instance

/-- The sum of the marks on the way to a leaf. -/
private def psum (ω : Marks c k) (α : c.Leaf) : Vec k :=
  ∑ m : Fin c.r, ω (m, c.ancestor α (m + 1))

private lemma path_meas (α : c.Leaf) :
    Measurable (fun (ω : Marks c k) (m : Fin c.r) => ω (m, c.ancestor α (m + 1))) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

private lemma sum_cont :
    Continuous (fun w : Fin c.r → Vec k => ∑ m, w m) :=
  continuous_finsetSum _ fun m _ => continuous_apply m

private lemma psum_meas (α : c.Leaf) : Measurable fun ω : Marks c k => psum c ω α :=
  (sum_cont c (k := k)).measurable.comp (path_meas c α)

private lemma path_law (Q : ℕ → Mat k) (α : c.Leaf) :
    Measure.map (fun (ω : Marks c k) (m : Fin c.r) => ω (m, c.ancestor α (m + 1)))
      (marksLaw c Q) = Measure.pi (fun m : Fin c.r => gauss (Q m)) := by
  have hinj : Function.Injective
      (fun m : Fin c.r => ((m, c.ancestor α (m + 1)) : Fin c.r × List ℕ)) := by
    intro a b h
    have h' := congrArg Prod.fst h
    exact h'
  have h := Measure.map_infinitePi_infinitePi_of_inj
    (P := fun z : Fin c.r × List ℕ => gauss (Q z.1)) hinj
  rw [← Measure.infinitePi_eq_pi]
  exact h

/-! ### Exponential moments -/

private lemma moderate_neg {F : Vec k → ℝ} (hF : Moderate F) : Moderate fun x => -F x := by
  obtain ⟨h1, K, hK⟩ := hF
  refine ⟨h1.neg, K, fun x => ?_⟩
  show |-F x| ≤ K * (1 + ‖x‖)
  rw [abs_neg]
  exact hK x

private lemma exp_norm_int (Q : Mat k) (t : ℝ) :
    Integrable (fun z : Vec k => Real.exp (t * ‖z‖)) (gauss Q) := by
  have hM : Moderate (fun z : Vec k => t * ‖z‖) := by
    refine ⟨continuous_const.mul continuous_norm, |t|, fun x => ?_⟩
    show |t * ‖x‖| ≤ |t| * (1 + ‖x‖)
    rw [abs_mul, abs_of_nonneg (norm_nonneg x)]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
  have h := hM.integrable_exp Q 0
  refine h.congr (Filter.Eventually.of_forall fun z => ?_)
  show Real.exp (t * ‖(0 : Vec k) + z‖) = Real.exp (t * ‖z‖)
  rw [zero_add]

private lemma path_exp {Q : ℕ → Mat k} {F : Vec k → ℝ} (hF : Moderate F) {b : ℝ} (hb : 0 < b) :
    Integrable (fun w : Fin c.r → Vec k => Real.exp (b * |F (∑ m, w m)|))
      (Measure.pi (fun m : Fin c.r => gauss (Q m))) := by
  obtain ⟨hc, K, hK⟩ := hF
  have hK0 : 0 ≤ K := by
    have h := (abs_nonneg _).trans (hK 0)
    rw [norm_zero, add_zero, mul_one] at h
    exact h
  have hprod : Integrable (fun w : Fin c.r → Vec k => ∏ m, Real.exp (b * K * ‖w m‖))
      (Measure.pi (fun m : Fin c.r => gauss (Q m))) :=
    Integrable.fintype_prod (f := fun (_ : Fin c.r) (z : Vec k) => Real.exp (b * K * ‖z‖))
      (fun m => exp_norm_int (Q m) (b * K))
  refine (hprod.const_mul (Real.exp (b * K))).mono' ?_ (Filter.Eventually.of_forall fun w => ?_)
  · exact (Real.continuous_exp.comp
      (continuous_const.mul (hc.comp (sum_cont c (k := k))).abs)).aestronglyMeasurable
  · have e : Real.exp (b * K) * ∏ m, Real.exp (b * K * ‖w m‖) =
        Real.exp (b * K + b * K * ∑ m, ‖w m‖) := by
      rw [Finset.mul_sum, Real.exp_add, Real.exp_sum]
    show ‖Real.exp (b * |F (∑ m, w m)|)‖ ≤ Real.exp (b * K) * ∏ m, Real.exp (b * K * ‖w m‖)
    rw [e, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have h1 := hK (∑ m, w m)
    have h2 : ‖∑ m, w m‖ ≤ ∑ m, ‖w m‖ := norm_sum_le _ _
    have h3 : K * (1 + ‖∑ m, w m‖) ≤ K * (1 + ∑ m, ‖w m‖) :=
      mul_le_mul_of_nonneg_left (by linarith) hK0
    calc b * |F (∑ m, w m)| ≤ b * (K * (1 + ∑ m, ‖w m‖)) :=
          mul_le_mul_of_nonneg_left (h1.trans h3) hb.le
      _ = b * K + b * K * ∑ m, ‖w m‖ := by ring

private lemma path_fin (Q : ℕ → Mat k) {F : Vec k → ℝ} (hF : Moderate F) :
    (∫⁻ w : Fin c.r → Vec k, ENNReal.ofReal (Real.exp (F (∑ m, w m)))
      ∂Measure.pi (fun m : Fin c.r => gauss (Q m))) ≠ ⊤ := by
  have h := path_exp c (Q := Q) hF one_pos
  have hi : Integrable (fun w : Fin c.r → Vec k => Real.exp (F (∑ m, w m)))
      (Measure.pi (fun m : Fin c.r => gauss (Q m))) := by
    refine h.mono' (Real.continuous_exp.comp
      (hF.1.comp (sum_cont c (k := k)))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => ?_)
    show ‖Real.exp (F (∑ m, w m))‖ ≤ Real.exp (1 * |F (∑ m, w m)|)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul]
    exact Real.exp_le_exp.mpr (le_abs_self _)
  exact hi.lintegral_lt_top.ne

/-! ### Means over the leaves and the world -/

private lemma mass_meas (α : c.Leaf) :
    Measurable fun e : FiniteLevels.Env => (c.leafLaw e : Measure c.Leaf) {α} :=
  (Measure.measurable_coe (measurableSet_singleton α)).comp
    (measurable_subtype_coe.comp c.measurable_leafLaw)

private lemma leaf_tsum (H : Vec k → ENNReal) (z : World c k) :
    ∫⁻ α, H (psum c z.2 α) ∂(c.leafLaw z.1 : Measure c.Leaf) =
      ∑' α : c.Leaf, (c.leafLaw z.1 : Measure c.Leaf) {α} * H (psum c z.2 α) :=
  (lintegral_countable' (μ := (c.leafLaw z.1 : Measure c.Leaf))
    (fun α => H (psum c z.2 α))).trans (tsum_congr fun _ => mul_comm _ _)

private lemma term_meas {H : Vec k → ENNReal} (hH : Measurable H) (α : c.Leaf) :
    Measurable fun z : World c k =>
      (c.leafLaw z.1 : Measure c.Leaf) {α} * H (psum c z.2 α) :=
  ((mass_meas c α).comp measurable_fst).mul ((hH.comp (psum_meas c α)).comp measurable_snd)

private lemma leaf_lint_meas {H : Vec k → ENNReal} (hH : Measurable H) :
    Measurable fun z : World c k =>
      ∫⁻ α, H (psum c z.2 α) ∂(c.leafLaw z.1 : Measure c.Leaf) := by
  have h : (fun z : World c k => ∫⁻ α, H (psum c z.2 α) ∂(c.leafLaw z.1 : Measure c.Leaf)) =
      fun z : World c k => ∑' α : c.Leaf,
        (c.leafLaw z.1 : Measure c.Leaf) {α} * H (psum c z.2 α) := funext (leaf_tsum c H)
  rw [h]
  exact Measurable.ennreal_tsum fun α => term_meas c hH α

private lemma mass_sum (e : FiniteLevels.Env) :
    ∑' α : c.Leaf, (c.leafLaw e : Measure c.Leaf) {α} = 1 := by
  calc ∑' α : c.Leaf, (c.leafLaw e : Measure c.Leaf) {α}
      = ∑' α : c.Leaf, 1 * (c.leafLaw e : Measure c.Leaf) {α} :=
        tsum_congr fun _ => (one_mul _).symm
    _ = ∫⁻ _ : c.Leaf, 1 ∂(c.leafLaw e : Measure c.Leaf) :=
        (lintegral_countable' (μ := (c.leafLaw e : Measure c.Leaf)) (fun _ => 1)).symm
    _ = 1 := by rw [lintegral_one, measure_univ]

private lemma leaf_lint (Q : ℕ → Mat k) {H : Vec k → ENNReal} (hH : Measurable H) :
    ∫⁻ z, ∫⁻ α, H (psum c z.2 α) ∂(c.leafLaw z.1 : Measure c.Leaf) ∂worldLaw c Q =
      ∫⁻ w : Fin c.r → Vec k, H (∑ m, w m) ∂Measure.pi (fun m : Fin c.r => gauss (Q m)) := by
  have hB : ∀ α : c.Leaf, ∫⁻ ω, H (psum c ω α) ∂marksLaw c Q =
      ∫⁻ w : Fin c.r → Vec k, H (∑ m, w m) ∂Measure.pi (fun m : Fin c.r => gauss (Q m)) := by
    intro α
    have h1 := congrArg (fun μ : Measure (Fin c.r → Vec k) => ∫⁻ w, H (∑ m, w m) ∂μ)
      (path_law c Q α)
    have h2 := lintegral_map (μ := marksLaw c Q)
      (hH.comp (sum_cont c (k := k)).measurable) (path_meas c α)
    exact h2.symm.trans h1
  have h2 : ∀ α : c.Leaf,
      ∫⁻ z, (c.leafLaw z.1 : Measure c.Leaf) {α} * H (psum c z.2 α) ∂worldLaw c Q =
      (∫⁻ e, (c.leafLaw e : Measure c.Leaf) {α} ∂FiniteLevels.envLaw) *
        ∫⁻ w : Fin c.r → Vec k, H (∑ m, w m) ∂Measure.pi (fun m : Fin c.r => gauss (Q m)) := by
    intro α
    rw [← hB α]
    exact lintegral_prod_mul (μ := FiniteLevels.envLaw) (ν := marksLaw c Q)
      (f := fun e => (c.leafLaw e : Measure c.Leaf) {α}) (g := fun ω => H (psum c ω α))
      (mass_meas c α).aemeasurable (hH.comp (psum_meas c α)).aemeasurable
  have h3 : ∑' α : c.Leaf, ∫⁻ e, (c.leafLaw e : Measure c.Leaf) {α} ∂FiniteLevels.envLaw = 1 := by
    calc ∑' α : c.Leaf, ∫⁻ e, (c.leafLaw e : Measure c.Leaf) {α} ∂FiniteLevels.envLaw
        = ∫⁻ e, ∑' α : c.Leaf, (c.leafLaw e : Measure c.Leaf) {α} ∂FiniteLevels.envLaw :=
          (lintegral_tsum fun α => (mass_meas c α).aemeasurable).symm
      _ = ∫⁻ _, 1 ∂FiniteLevels.envLaw := lintegral_congr fun e => mass_sum c e
      _ = 1 := by rw [lintegral_one, measure_univ]
  calc ∫⁻ z, ∫⁻ α, H (psum c z.2 α) ∂(c.leafLaw z.1 : Measure c.Leaf) ∂worldLaw c Q
      = ∫⁻ z, ∑' α : c.Leaf, (c.leafLaw z.1 : Measure c.Leaf) {α} * H (psum c z.2 α)
          ∂worldLaw c Q := lintegral_congr fun z => leaf_tsum c H z
    _ = ∑' α : c.Leaf, ∫⁻ z, (c.leafLaw z.1 : Measure c.Leaf) {α} * H (psum c z.2 α)
          ∂worldLaw c Q := lintegral_tsum fun α => (term_meas c hH α).aemeasurable
    _ = ∑' α : c.Leaf, (∫⁻ e, (c.leafLaw e : Measure c.Leaf) {α} ∂FiniteLevels.envLaw) *
          ∫⁻ w : Fin c.r → Vec k, H (∑ m, w m)
            ∂Measure.pi (fun m : Fin c.r => gauss (Q m)) := tsum_congr h2
    _ = ∫⁻ w : Fin c.r → Vec k, H (∑ m, w m)
            ∂Measure.pi (fun m : Fin c.r => gauss (Q m)) := by
        rw [ENNReal.tsum_mul_right, h3, one_mul]

private lemma expF_meas {F : Vec k → ℝ} (hF : Moderate F) :
    Measurable fun x => ENNReal.ofReal (Real.exp (F x)) :=
  (Real.measurable_exp.comp hF.1.measurable).ennreal_ofReal

private lemma world_meas {F : Vec k → ℝ} (hF : Moderate F) :
    Measurable fun z : World c k => ∫⁻ α, ENNReal.ofReal (Real.exp (F (psum c z.2 α)))
      ∂(c.leafLaw z.1 : Measure c.Leaf) :=
  leaf_lint_meas c (expF_meas hF)

private lemma world_fin (Q : ℕ → Mat k) {F : Vec k → ℝ} (hF : Moderate F) :
    ∫⁻ z, ∫⁻ α, ENNReal.ofReal (Real.exp (F (psum c z.2 α)))
      ∂(c.leafLaw z.1 : Measure c.Leaf) ∂worldLaw c Q ≠ ⊤ := by
  have h := leaf_lint c Q (expF_meas hF)
  intro ht
  exact path_fin c Q hF (h.symm.trans ht)

private lemma leaf_int (Q : ℕ → Mat k) {F : Vec k → ℝ} (hF : Moderate F) :
    ∀ᵐ z ∂worldLaw c Q, Integrable (fun α => Real.exp (F (psum c z.2 α)))
      (c.leafLaw z.1 : Measure c.Leaf) := by
  filter_upwards [ae_lt_top (world_meas c hF) (world_fin c Q hF)] with z hz
  have hm : Measurable (fun α : c.Leaf => Real.exp (F (psum c z.2 α))) := Measurable.of_discrete
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  exact (hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun α => (Real.exp_pos (F (psum c z.2 α))).le)).mpr hz

private lemma leaf_toReal (F : Vec k → ℝ) (z : World c k) :
    ∫ α, Real.exp (F (psum c z.2 α)) ∂(c.leafLaw z.1 : Measure c.Leaf) =
      (∫⁻ α, ENNReal.ofReal (Real.exp (F (psum c z.2 α)))
        ∂(c.leafLaw z.1 : Measure c.Leaf)).toReal := by
  have hm : Measurable (fun α : c.Leaf => Real.exp (F (psum c z.2 α))) := Measurable.of_discrete
  exact integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun α => (Real.exp_pos (F (psum c z.2 α))).le)
    hm.aestronglyMeasurable

/-! ### Two inequalities for logarithms of means -/

private lemma abs_log_le {β : Type*} [MeasurableSpace β] {μ : Measure β} [IsProbabilityMeasure μ]
    {u : β → ℝ} (h1 : Integrable (fun x => Real.exp (u x)) μ)
    (h2 : Integrable (fun x => Real.exp (-u x)) μ) :
    |Real.log (∫ x, Real.exp (u x) ∂μ)| ≤
      ∫ x, Real.exp (u x) ∂μ + ∫ x, Real.exp (-u x) ∂μ := by
  have hW : 0 < ∫ x, Real.exp (u x) ∂μ := integral_exp_pos h1
  have hV : 0 < ∫ x, Real.exp (-u x) ∂μ := integral_exp_pos (f := fun x => -u x) h2
  obtain ⟨V, hVd⟩ : ∃ V, ∫ x, Real.exp (-u x) ∂μ = V := ⟨_, rfl⟩
  rw [hVd] at hV ⊢
  have hp : ∀ x, Real.exp (-V) * ((1 + V) - Real.exp (-u x)) ≤ Real.exp (u x) := by
    intro x
    have a1 := Real.add_one_le_exp (-u x)
    have a2 := Real.add_one_le_exp (u x + V)
    have a3 : Real.exp (-V) * Real.exp (u x + V) = Real.exp (u x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    exact (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos (-V)).le).trans a3.le
  have hi0 : Integrable (fun x => (1 + V) - Real.exp (-u x)) μ := (integrable_const (1 + V)).sub h2
  have hi : Integrable (fun x => Real.exp (-V) * ((1 + V) - Real.exp (-u x))) μ :=
    hi0.const_mul _
  have he : ∫ x, Real.exp (-V) * ((1 + V) - Real.exp (-u x)) ∂μ = Real.exp (-V) := by
    rw [integral_const_mul, integral_sub (integrable_const _) h2, integral_const, probReal_univ,
      one_smul, hVd]
    ring
  have hlow : Real.exp (-V) ≤ ∫ x, Real.exp (u x) ∂μ := he.symm.le.trans (integral_mono hi h1 hp)
  rw [abs_le]
  constructor
  · have h := (Real.le_log_iff_exp_le hW).mpr hlow
    linarith
  · have h := Real.log_le_self hW.le
    linarith

private lemma log_two_bound {β : Type*} [MeasurableSpace β] {μ : Measure β}
    [IsProbabilityMeasure μ] {u : β → ℝ} (h1 : Integrable (fun x => Real.exp (u x)) μ) (t : ℝ) :
    |Real.log (∫ x, Real.exp (u x) ∂μ) - t| ≤
      2 * (Real.log (∫ x, Real.exp (Real.log (Real.exp (u x) + Real.exp t)) ∂μ) - t) -
        (Real.log (∫ x, Real.exp (u x) ∂μ) - t) := by
  have hW : 0 < ∫ x, Real.exp (u x) ∂μ := integral_exp_pos h1
  have ht := Real.exp_pos t
  have e : ∫ x, Real.exp (Real.log (Real.exp (u x) + Real.exp t)) ∂μ =
      ∫ x, Real.exp (u x) ∂μ + Real.exp t := by
    calc ∫ x, Real.exp (Real.log (Real.exp (u x) + Real.exp t)) ∂μ
        = ∫ x, (Real.exp (u x) + Real.exp t) ∂μ :=
          integral_congr_ae (Filter.Eventually.of_forall fun x =>
            Real.exp_log (add_pos (Real.exp_pos (u x)) ht))
      _ = ∫ x, Real.exp (u x) ∂μ + Real.exp t := by
          rw [integral_add h1 (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [e]
  have b1 : Real.log (∫ x, Real.exp (u x) ∂μ) ≤
      Real.log (∫ x, Real.exp (u x) ∂μ + Real.exp t) := Real.log_le_log hW (by linarith)
  have b2 : t ≤ Real.log (∫ x, Real.exp (u x) ∂μ + Real.exp t) :=
    (Real.le_log_iff_exp_le (add_pos hW ht)).mpr (by linarith)
  rw [abs_le]
  constructor <;> linarith

/-! ### The theorems -/

theorem leafLog_integrable {Q : ℕ → Mat k} {F : Vec k → ℝ} (hF : Moderate F) :
    Integrable (leafLog c F) (worldLaw c Q) ∧
      ∀ᵐ z ∂worldLaw c Q, Integrable (fun α => Real.exp (F (∑ m : Fin c.r,
        z.2 (m, c.ancestor α (m + 1))))) (c.leafLaw z.1 : Measure c.Leaf) := by
  refine ⟨?_, leaf_int c Q hF⟩
  have hn := moderate_neg hF
  have g1 := integrable_toReal_of_lintegral_ne_top (world_meas c hF).aemeasurable
    (world_fin c Q hF)
  have g2 := integrable_toReal_of_lintegral_ne_top (world_meas c hn).aemeasurable
    (world_fin c Q hn)
  refine (g1.add g2).mono' ?_ ?_
  · have h : leafLog c F = fun z : World c k =>
        Real.log ((∫⁻ α, ENNReal.ofReal (Real.exp (F (psum c z.2 α)))
          ∂(c.leafLaw z.1 : Measure c.Leaf)).toReal) :=
      funext fun z => congrArg Real.log (leaf_toReal c F z)
    rw [h]
    exact (Real.measurable_log.comp (world_meas c hF).ennreal_toReal).aestronglyMeasurable
  · filter_upwards [leaf_int c Q hF, leaf_int c Q hn] with z h1 h2
    have h := abs_log_le (u := fun α => F (psum c z.2 α)) h1 h2
    refine (le_of_eq (Real.norm_eq_abs _)).trans (h.trans (le_of_eq ?_))
    exact congrArg₂ (fun x y : ℝ => x + y) (leaf_toReal c F z)
      (leaf_toReal c (fun x => -F x) z)

private lemma climb_zero' (a : ℕ → ℝ) (Q : ℕ → Mat k) (F : Vec k → ℝ) (m : ℕ) :
    climb a Q F 0 m = F := by
  first
    | rfl
    | rw [climb]
    | simp [climb]

private lemma climb_succ' (a : ℕ → ℝ) (Q : ℕ → Mat k) (F : Vec k → ℝ) (n m : ℕ) :
    climb a Q F (n + 1) m = logStep (a m) (Q m) (climb a Q F n (m + 1)) := by
  first
    | rfl
    | rw [climb]
    | simp [climb]

/-- One more index in the sum of the first marks. -/
private lemma sum_update (w : Fin c.r → Vec k) (i : ℕ) (hir : i < c.r) (y : Vec k) :
    (∑ m : Fin c.r, if (m : ℕ) < i + 1 then Function.update w ⟨i, hir⟩ y m else 0) =
      (∑ m : Fin c.r, if (m : ℕ) < i then w m else 0) + y := by
  have hpt : ∀ m : Fin c.r,
      (if (m : ℕ) < i + 1 then Function.update w ⟨i, hir⟩ y m else 0) =
        (if (m : ℕ) < i then w m else 0) + (if m = ⟨i, hir⟩ then y else 0) := by
    intro m
    by_cases hm : m = ⟨i, hir⟩
    · subst hm
      simp
    · have hv : (m : ℕ) ≠ i := fun h => hm (Fin.ext h)
      rw [Function.update_of_ne hm, if_neg hm, add_zero]
      by_cases h2 : (m : ℕ) < i
      · rw [if_pos h2, if_pos (show (m : ℕ) < i + 1 by omega)]
      · rw [if_neg h2, if_neg (show ¬ (m : ℕ) < i + 1 by omega)]
  refine (Finset.sum_congr rfl fun m _ => hpt m).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]

/-- The steps of the recursion with the depths from `i` on. -/
private def foldTail (Q : ℕ → Mat k) (F : Vec k → ℝ) (i : ℕ) : (Fin c.r → Vec k) → ℝ :=
  List.foldr (markStep (E := fun _ => Vec k) c (fun m => gauss (Q m)))
    (fun w : Fin c.r → Vec k => F (∑ m, w m)) ((List.finRange c.r).drop i)

private lemma foldTail_nil (Q : ℕ → Mat k) (F : Vec k → ℝ) (i : ℕ) (hi : c.r ≤ i) :
    foldTail c Q F i = fun w : Fin c.r → Vec k => F (∑ m, w m) := by
  have h1 : (List.finRange c.r).drop i = [] :=
    List.drop_eq_nil_of_le (by rw [List.length_finRange]; exact hi)
  unfold foldTail
  rw [h1] <;> rfl

private lemma foldTail_cons (Q : ℕ → Mat k) (F : Vec k → ℝ) (i : ℕ) (hir : i < c.r) :
    foldTail c Q F i = markStep (E := fun _ => Vec k) c (fun m => gauss (Q m)) ⟨i, hir⟩
      (foldTail c Q F (i + 1)) := by
  have hl : i < (List.finRange c.r).length := by
    rw [List.length_finRange]
    exact hir
  have hg : (List.finRange c.r)[i] = (⟨i, hir⟩ : Fin c.r) := by
    apply Fin.ext
    simp
  have h1 : (List.finRange c.r).drop i =
      (⟨i, hir⟩ : Fin c.r) :: (List.finRange c.r).drop (i + 1) :=
    (List.drop_eq_getElem_cons hl).trans
      (congrArg (fun a => a :: (List.finRange c.r).drop (i + 1)) hg)
  unfold foldTail
  rw [h1] <;> rfl

/-- The fold over the last `n` depths is `n` steps of the recursion with numbered levels. -/
private lemma climb_fold (Q : ℕ → Mat k) (F : Vec k → ℝ) :
    ∀ n i : ℕ, i + n = c.r → ∀ w : Fin c.r → Vec k, foldTail c Q F i w =
      climb (times c) Q F n i (∑ m : Fin c.r, if (m : ℕ) < i then w m else 0) := by
  intro n
  induction n with
  | zero =>
    intro i hi w
    rw [foldTail_nil c Q F i (by omega), climb_zero']
    refine congrArg F (Finset.sum_congr rfl fun m _ => ?_)
    have hm := m.isLt
    rw [if_pos (show (m : ℕ) < i by omega)]
  | succ n ih =>
    intro i hi w
    have hir : i < c.r := by omega
    have ht : c.m (Fin.castSucc (Fin.succ (⟨i, hir⟩ : Fin c.r))) = times c i :=
      (times_eq c i (by omega)).symm
    have hne : times c i ≠ 0 := (times_pos c i (by omega)).ne'
    have key : ∀ y : Vec k, foldTail c Q F (i + 1) (Function.update w ⟨i, hir⟩ y) =
        climb (times c) Q F n (i + 1)
          ((∑ m : Fin c.r, if (m : ℕ) < i then w m else 0) + y) := by
      intro y
      exact (ih (i + 1) (by omega) (Function.update w ⟨i, hir⟩ y)).trans
        (congrArg (climb (times c) Q F n (i + 1)) (sum_update c w i hir y))
    rw [foldTail_cons c Q F i hir, climb_succ']
    show (c.m (Fin.castSucc (Fin.succ (⟨i, hir⟩ : Fin c.r))))⁻¹ *
        Real.log (∫ y : Vec k, Real.exp (c.m (Fin.castSucc (Fin.succ (⟨i, hir⟩ : Fin c.r))) *
          foldTail c Q F (i + 1) (Function.update w ⟨i, hir⟩ y)) ∂gauss (Q i)) = _
    rw [ht]
    unfold logStep
    rw [if_neg hne]
    exact congrArg (fun I : ℝ => (times c i)⁻¹ * Real.log I)
      (integral_congr_ae (Filter.Eventually.of_forall fun y =>
        congrArg (fun v : ℝ => Real.exp (times c i * v)) (key y)))

theorem leafLog_mean (C : CascadeRecursion) (hc : 1 ≤ c.r) (Q : ℕ → Mat k) {F : Vec k → ℝ}
    (hF : Moderate F) : ∫ z, leafLog c F z ∂worldLaw c Q = climb (times c) Q F c.r 0 0 := by
  have hm : Measurable (fun w : Fin c.r → Vec k => F (∑ m, w m)) :=
    (hF.1.comp (sum_cont c (k := k))).measurable
  unfold CascadeRecursion at C
  have h0 := C c hc (fun _ => Vec k) (fun m => gauss (Q m))
    (fun w : Fin c.r → Vec k => F (∑ m, w m)) hm (fun b hb => path_exp c hF hb)
    (worldLaw c Q) rfl
  have h : ∀ᵐ w ∂(Measure.pi fun m : Fin c.r => gauss (Q m)),
      ∫ z, leafLog c F z ∂worldLaw c Q =
        markRecursion (E := fun _ => Vec k) c (fun m => gauss (Q m))
          (fun w : Fin c.r → Vec k => F (∑ m, w m)) w := h0.1
  obtain ⟨w, hw⟩ := h.exists
  have h2 := climb_fold c Q F c.r 0 (by omega) w
  have h3 : (∑ m : Fin c.r, if (m : ℕ) < 0 then w m else 0) = 0 :=
    Finset.sum_eq_zero fun m _ => if_neg (Nat.not_lt_zero _)
  rw [h3] at h2
  have h4 : markRecursion (E := fun _ => Vec k) c (fun m => gauss (Q m))
      (fun w : Fin c.r → Vec k => F (∑ m, w m)) = foldTail c Q F 0 := by
    unfold markRecursion foldTail
    rw [List.drop_zero]
  exact hw.trans ((congrFun h4 w).trans h2)

private lemma climb_const (a : ℕ → ℝ) (Q : ℕ → Mat k) (t : ℝ) :
    ∀ n m : ℕ, climb a Q (fun _ : Vec k => t) n m = fun _ => t := by
  intro n
  induction n with
  | zero => exact fun m => climb_zero' a Q _ m
  | succ n ih =>
    intro m
    rw [climb_succ', ih]
    funext x
    unfold logStep
    split_ifs with h
    · show ∫ _z : Vec k, t ∂gauss (Q m) = t
      rw [integral_const, probReal_univ, one_smul]
    · show (a m)⁻¹ * Real.log (∫ _z : Vec k, Real.exp (a m * t) ∂gauss (Q m)) = t
      rw [integral_const, probReal_univ, one_smul, Real.log_exp, inv_mul_cancel_left₀ h]

theorem leafLog_fluct (C : CascadeRecursion) (hc : 1 ≤ c.r) (Q : ℕ → Mat k) {F : Vec k → ℝ}
    (hF : Moderate F) :
    ∫ z, |leafLog c F z - ∫ z', leafLog c F z' ∂worldLaw c Q| ∂worldLaw c Q ≤
      2 * Real.log 2 / times c 0 := by
  have ha : 0 < times c 0 := (times_spec c).pos
  obtain ⟨t, ht⟩ : ∃ t, climb (times c) Q F c.r 0 0 = t := ⟨_, rfl⟩
  have hEX : ∫ z, leafLog c F z ∂worldLaw c Q = t := (leafLog_mean c C hc Q hF).trans ht
  have hG : Moderate (fun _ : Vec k => t) := by
    refine ⟨continuous_const, |t|, fun x => ?_⟩
    show |t| ≤ |t| * (1 + ‖x‖)
    exact le_mul_of_one_le_right (abs_nonneg t) (by linarith [norm_nonneg x])
  obtain ⟨L, hLd⟩ : ∃ L : Vec k → ℝ, L = fun x => Real.log (Real.exp (F x) + Real.exp t) :=
    ⟨_, rfl⟩
  have hL : Moderate L := by
    rw [hLd]
    exact hF.log_add hG
  obtain ⟨hXi, hXl⟩ := leafLog_integrable c (Q := Q) hF
  have hLi : Integrable (leafLog c L) (worldLaw c Q) := (leafLog_integrable c (Q := Q) hL).1
  have hEL : ∫ z, leafLog c L z ∂worldLaw c Q ≤ t + Real.log 2 / times c 0 := by
    have hcst : climb (times c) Q (fun _ : Vec k => t) c.r 0 0 = t :=
      congrFun (climb_const (times c) Q t c.r 0) 0
    have h := climb_add Q (times_spec c) hF hG
    rw [ht, hcst] at h
    have h' : climb (times c) Q L c.r 0 0 ≤ (times c 0)⁻¹ *
        Real.log (Real.exp (times c 0 * t) + Real.exp (times c 0 * t)) := by
      rw [hLd]
      exact h
    have e : (times c 0)⁻¹ * Real.log (Real.exp (times c 0 * t) + Real.exp (times c 0 * t)) =
        t + Real.log 2 / times c 0 := by
      rw [← two_mul, Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp, mul_add,
        inv_mul_cancel_left₀ ha.ne', div_eq_inv_mul, add_comm]
    rw [leafLog_mean c C hc Q hL]
    exact h'.trans e.le
  have hpt : ∀ᵐ z ∂worldLaw c Q, |leafLog c F z - t| ≤
      2 * (leafLog c L z - t) - (leafLog c F z - t) := by
    filter_upwards [hXl] with z hz
    rw [hLd]
    exact log_two_bound hz t
  have i1 : Integrable (fun z => leafLog c F z - t) (worldLaw c Q) :=
    hXi.sub (integrable_const t)
  have i2 : Integrable (fun z => leafLog c L z - t) (worldLaw c Q) :=
    hLi.sub (integrable_const t)
  have e1 : ∫ z, (leafLog c F z - t) ∂worldLaw c Q = 0 := by
    rw [integral_sub hXi (integrable_const t), integral_const, probReal_univ, one_smul, hEX,
      sub_self]
  have e2 : ∫ z, (leafLog c L z - t) ∂worldLaw c Q = ∫ z, leafLog c L z ∂worldLaw c Q - t := by
    rw [integral_sub hLi (integrable_const t), integral_const, probReal_univ, one_smul]
  rw [hEX]
  calc ∫ z, |leafLog c F z - t| ∂worldLaw c Q
      ≤ ∫ z, (2 * (leafLog c L z - t) - (leafLog c F z - t)) ∂worldLaw c Q :=
        integral_mono_ae i1.abs ((i2.const_mul 2).sub i1) hpt
    _ = 2 * (∫ z, leafLog c L z ∂worldLaw c Q - t) := by
        rw [integral_sub (i2.const_mul 2) i1, integral_const_mul, e1, e2, sub_zero]
    _ ≤ 2 * (Real.log 2 / times c 0) := by linarith
    _ = 2 * Real.log 2 / times c 0 := by ring

end SpinGlass.Aff
