module

public import SpinGlass.Proofs.LimMin
public import SpinGlass.Proofs.LimConv

/-! Values, minimizing fields and moments converge with the exponents and covariances. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open Filter Topology
namespace SpinGlass.FiniteLaw
variable {k : ℕ} (ν : FiniteLaw k) {L : ℕ}

/-- Converging data of the recursion. -/
structure DataLim (L : ℕ) (a : ℕ → ℕ → ℝ) (Q : ℕ → ℕ → Mat k) (a₀ : ℕ → ℝ) (Q₀ : ℕ → Mat k) :
    Prop where
  mem : ∀ n, ∀ m < L, 0 ≤ a n m ∧ a n m ≤ 1
  exp : ∀ m < L, Tendsto (fun n => a n m) atTop (𝓝 (a₀ m))
  cov : ∀ m < L, FactorLim (fun n => Q n m) (Q₀ m)

variable {a : ℕ → ℕ → ℝ} {Q : ℕ → ℕ → Mat k} {a₀ : ℕ → ℝ} {Q₀ : ℕ → Mat k}

private lemma partition_pos (h : Vec k → ℝ) (x : Vec k) :
    0 < ∑ s ∈ ν.supp, Real.exp (h s + inner ℝ s x) := by
  classical
  exact Finset.sum_pos (fun s _ => Real.exp_pos _) ν.nonempty

private lemma partition_convc {h : ℕ → Vec k → ℝ} {h₀ : Vec k → ℝ}
    (hh : ∀ s ∈ ν.supp, Tendsto (fun n => h n s) atTop (𝓝 (h₀ s))) :
    ConvC
      (fun n x => ∑ s ∈ ν.supp, Real.exp (h n s + inner ℝ s x))
      (fun x => ∑ s ∈ ν.supp, Real.exp (h₀ s + inner ℝ s x)) := by
  classical
  intro x x₀ hx
  refine tendsto_finset_sum _ (fun s hs => ?_)
  have hi : Continuous (fun y : Vec k => inner ℝ s y) := by
    fun_prop
  exact (Real.continuous_exp.tendsto _).comp
    ((hh s hs).add ((hi.tendsto x₀).comp hx))

private lemma terminal_convc {h : ℕ → Vec k → ℝ} {h₀ : Vec k → ℝ}
    (hh : ∀ s ∈ ν.supp, Tendsto (fun n => h n s) atTop (𝓝 (h₀ s))) :
    ConvC (fun n => ν.terminal (h n)) (ν.terminal h₀) := by
  intro x x₀ hx
  exact (Real.continuousAt_log (ne_of_gt (partition_pos ν h₀ x₀))).tendsto.comp
    (partition_convc ν hh x x₀ hx)

private lemma spinMean_convc {h : ℕ → Vec k → ℝ} {h₀ : Vec k → ℝ}
    (hh : ∀ s ∈ ν.supp, Tendsto (fun n => h n s) atTop (𝓝 (h₀ s))) :
    ConvC (fun n => ν.spinMean (h n)) (ν.spinMean h₀) := by
  classical
  intro x x₀ hx
  have hv :
      Tendsto
        (fun n => ∑ s ∈ ν.supp, Real.exp (h n s + inner ℝ s (x n)) • s)
        atTop
        (𝓝 (∑ s ∈ ν.supp, Real.exp (h₀ s + inner ℝ s x₀) • s)) := by
    refine tendsto_finset_sum _ (fun s hs => ?_)
    have hi : Continuous (fun y : Vec k => inner ℝ s y) := by
      fun_prop
    have he := (Real.continuous_exp.tendsto _).comp
      ((hh s hs).add ((hi.tendsto x₀).comp hx))
    exact he.smul tendsto_const_nhds
  exact ((partition_convc ν hh x x₀ hx).inv₀
    (ne_of_gt (partition_pos ν h₀ x₀))).smul hv

private lemma spinMean_continuous (h : Vec k → ℝ) :
    Continuous (ν.spinMean h) := by
  classical
  have hz : Continuous
      (fun x : Vec k => ∑ s ∈ ν.supp, Real.exp (h s + inner ℝ s x)) := by
    fun_prop
  have hv : Continuous
      (fun x : Vec k => ∑ s ∈ ν.supp, Real.exp (h s + inner ℝ s x) • s) := by
    fun_prop
  exact (hz.inv₀ (fun x => ne_of_gt (partition_pos ν h x))).smul hv

private lemma spin_norm_le_radius {s : Vec k} (hs : s ∈ ν.supp) :
    ‖s‖ ≤ ν.radius := by
  classical
  exact Finset.le_sup' (fun t : Vec k => ‖t‖) hs

private lemma spinMean_bound (h : Vec k → ℝ) (x : Vec k) :
    ‖ν.spinMean h x‖ ≤ ν.radius := by
  classical
  let Z : ℝ := ∑ s ∈ ν.supp, Real.exp (h s + inner ℝ s x)
  have hZ : 0 < Z := partition_pos ν h x
  have hv :
      ‖∑ s ∈ ν.supp, Real.exp (h s + inner ℝ s x) • s‖ ≤ Z * ν.radius := by
    calc
      ‖∑ s ∈ ν.supp, Real.exp (h s + inner ℝ s x) • s‖
          ≤ ∑ s ∈ ν.supp, ‖Real.exp (h s + inner ℝ s x) • s‖ :=
        norm_sum_le _ _
      _ ≤ ∑ s ∈ ν.supp, Real.exp (h s + inner ℝ s x) * ν.radius := by
        apply Finset.sum_le_sum
        intro s hs
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (spin_norm_le_radius ν hs)
          (le_of_lt (Real.exp_pos _))
      _ = Z * ν.radius := by
        dsimp [Z]
        rw [Finset.sum_mul]
  change ‖Z⁻¹ • (∑ s ∈ ν.supp, Real.exp (h s + inner ℝ s x) • s)‖ ≤ ν.radius
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hZ)]
  calc
    Z⁻¹ * ‖∑ s ∈ ν.supp, Real.exp (h s + inner ℝ s x) • s‖
        ≤ Z⁻¹ * (Z * ν.radius) :=
      mul_le_mul_of_nonneg_left hv (le_of_lt (inv_pos.mpr hZ))
    _ = ν.radius := by
      rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hZ), one_mul]

private lemma coordinate_control (p : Fin k) :
    Continuous (fun x : Vec k => x p) ∧
      ∀ x : Vec k, |x p| ≤ ‖x‖ := by
  exact ⟨by fun_prop, fun x => by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le x p)⟩

private lemma climb_convc (D : DataLim L a Q a₀ Q₀)
    {h : ℕ → Vec k → ℝ} {h₀ : Vec k → ℝ}
    (hh : ∀ s ∈ ν.supp, Tendsto (fun n => h n s) atTop (𝓝 (h₀ s))) :
    ∀ n m, m + n ≤ L →
      ConvC
        (fun i => climb (a i) (Q i) (ν.terminal (h i)) n m)
        (climb a₀ Q₀ (ν.terminal h₀) n m) := by
  intro n
  induction n with
  | zero =>
      intro m hm
      exact terminal_convc ν hh
  | succ n ih =>
      intro m hm
      have hmL : m < L := by omega
      have hnm : m + 1 + n ≤ L := by omega
      have hf : ∀ i, LipW ν.radius
          (climb (a i) (Q i) (ν.terminal (h i)) n (m + 1)) := by
        intro i
        exact ν.climb_lip (L := L)
          (fun t ht => (D.mem i t ht).1) (Q i) (h i) n (m + 1) hnm
      exact logStep_tendsto (fun i => D.mem i m hmL)
        (D.exp m hmL) (D.cov m hmL) hf (ih (m + 1) hnm)

private lemma stage_convc (D : DataLim L a Q a₀ Q₀)
    {h : ℕ → Vec k → ℝ} {h₀ : Vec k → ℝ}
    (hh : ∀ s ∈ ν.supp, Tendsto (fun n => h n s) atTop (𝓝 (h₀ s))) :
    ∀ m ≤ L,
      ConvC
        (fun i => stage (a i) (Q i) (ν.terminal (h i)) L m)
        (stage a₀ Q₀ (ν.terminal h₀) L m) := by
  intro m hm
  exact climb_convc ν D hh (L - m) m (by omega)

private lemma pull_data {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (D : DataLim L a Q a₀ Q₀)
    {h : ℕ → Vec k → ℝ} {h₀ : Vec k → ℝ}
    (hF : ∀ m ≤ L,
      ConvC
        (fun i => stage (a i) (Q i) (ν.terminal (h i)) L m)
        (stage a₀ Q₀ (ν.terminal h₀) L m))
    {G : ℕ → Vec k → E} {G₀ : Vec k → E} {C : ℝ}
    (hG : ∀ i, Continuous (G i) ∧ ∀ x, ‖G i x‖ ≤ C)
    (hcG : ConvC G G₀) :
    ∀ n m, m + n ≤ L →
      ConvC
        (fun i => pull (a i) (Q i)
          (stage (a i) (Q i) (ν.terminal (h i)) L) (G i) n m)
        (pull a₀ Q₀ (stage a₀ Q₀ (ν.terminal h₀) L) G₀ n m) ∧
      ∀ i,
        Continuous (pull (a i) (Q i)
          (stage (a i) (Q i) (ν.terminal (h i)) L) (G i) n m) ∧
        ∀ x, ‖pull (a i) (Q i)
          (stage (a i) (Q i) (ν.terminal (h i)) L) (G i) n m x‖ ≤ C := by
  intro n
  induction n with
  | zero =>
      intro m hm
      exact ⟨hcG, hG⟩
  | succ n ih =>
      intro m hm
      have hmL : m < L := by omega
      have hnm : m + 1 + n ≤ L := by omega
      obtain ⟨hc, hb⟩ := ih (m + 1) hnm
      have hf (i : ℕ) :
          LipW ν.radius
            (stage (a i) (Q i) (ν.terminal (h i)) L (m + 1)) := by
        exact ν.climb_lip (L := L)
          (fun t ht => (D.mem i t ht).1) (Q i) (h i)
          (L - (m + 1)) (m + 1) (by omega)
      constructor
      · exact tiltStep_tendsto (fun i => D.mem i m hmL)
          (D.exp m hmL) (D.cov m hmL)
          hf (hF (m + 1) (by omega)) hb hc
      · intro i
        exact tiltStep_bounded (a := a i m) (Q i m) (hf i)
          (hb i).1 (hb i).2

private lemma mean_data (D : DataLim L a Q a₀ Q₀)
    {h : ℕ → Vec k → ℝ} {h₀ : Vec k → ℝ}
    (hh : ∀ s ∈ ν.supp, Tendsto (fun n => h n s) atTop (𝓝 (h₀ s))) :
    ∀ j ≤ L,
      ConvC (fun i => ν.mean (a i) (Q i) L (h i) j)
        (ν.mean a₀ Q₀ L h₀ j) ∧
      ∀ i, Continuous (ν.mean (a i) (Q i) L (h i) j) ∧
        ∀ x, ‖ν.mean (a i) (Q i) L (h i) j x‖ ≤ ν.radius := by
  intro j hj
  exact pull_data ν D (stage_convc ν D hh)
    (fun i => ⟨spinMean_continuous ν (h i), spinMean_bound ν (h i)⟩)
    (spinMean_convc ν hh) (L - j) j (by omega)

private lemma mean_product_data (D : DataLim L a Q a₀ Q₀)
    {h : ℕ → Vec k → ℝ} {h₀ : Vec k → ℝ}
    (hh : ∀ s ∈ ν.supp, Tendsto (fun n => h n s) atTop (𝓝 (h₀ s)))
    (j : ℕ) (hj : j ≤ L) (p q : Fin k) :
    ConvC
      (fun i x => ν.mean (a i) (Q i) L (h i) j x p *
        ν.mean (a i) (Q i) L (h i) j x q)
      (fun x => ν.mean a₀ Q₀ L h₀ j x p * ν.mean a₀ Q₀ L h₀ j x q) ∧
    ∀ i,
      Continuous (fun x => ν.mean (a i) (Q i) L (h i) j x p *
        ν.mean (a i) (Q i) L (h i) j x q) ∧
      ∀ x, ‖ν.mean (a i) (Q i) L (h i) j x p *
        ν.mean (a i) (Q i) L (h i) j x q‖ ≤ ν.radius ^ 2 := by
  obtain ⟨hc, hb⟩ := mean_data ν D hh j hj
  obtain ⟨hcp, hbp⟩ := coordinate_control (k := k) p
  obtain ⟨hcq, hbq⟩ := coordinate_control (k := k) q
  constructor
  · intro x x₀ hx
    have hv := hc x x₀ hx
    exact ((hcp.tendsto _).comp hv).mul ((hcq.tendsto _).comp hv)
  · intro i
    constructor
    · exact (hcp.comp (hb i).1).mul (hcq.comp (hb i).1)
    · intro x
      let v : Vec k := ν.mean (a i) (Q i) L (h i) j x
      have hv : ‖v‖ ≤ ν.radius := (hb i).2 x
      have hp : |v p| ≤ ν.radius := (hbp v).trans hv
      have hq : |v q| ≤ ν.radius := (hbq v).trans hv
      have hR : 0 ≤ ν.radius := (norm_nonneg v).trans hv
      change ‖v p * v q‖ ≤ ν.radius ^ 2
      rw [Real.norm_eq_abs, abs_mul]
      calc
        |v p| * |v q| ≤ ν.radius * ν.radius :=
          mul_le_mul hp hq (abs_nonneg _) hR
        _ = ν.radius ^ 2 := by ring

theorem obj_tendsto (D : DataLim L a Q a₀ Q₀) {h : ℕ → Vec k → ℝ} {h₀ : Vec k → ℝ}
    (hh : ∀ s ∈ ν.supp, Tendsto (fun n => h n s) atTop (𝓝 (h₀ s))) :
    Tendsto (fun n => ν.obj (a n) (Q n) L (h n)) atTop (𝓝 (ν.obj a₀ Q₀ L h₀)) ∧
    ∀ j ≤ L, Tendsto (fun n => ν.mom (a n) (Q n) L (h n) j) atTop (𝓝 (ν.mom a₀ Q₀ L h₀ j)) := by
  classical
  constructor
  · have hc := climb_convc ν D hh L 0 (by omega)
    have hv := hc (fun _ => 0) 0 tendsto_const_nhds
    have hf : Tendsto (fun n => ν.field (h n)) atTop (𝓝 (ν.field h₀)) := by
      exact tendsto_finset_sum _ (fun s hs =>
        tendsto_const_nhds.mul (hh s hs))
    exact hv.sub hf
  · intro j hj
    apply tendsto_pi_nhds.mpr
    intro p
    apply tendsto_pi_nhds.mpr
    intro q
    obtain ⟨hc, hb⟩ := mean_product_data ν D hh j hj p q
    have hd := pull_data ν D (stage_convc ν D hh) hb hc j 0 (by omega)
    exact hd.1 (fun _ => 0) 0 tendsto_const_nhds

private lemma dataLim_comp (D : DataLim L a Q a₀ Q₀)
    (ns : ℕ → ℕ) (hns : Tendsto ns atTop atTop) :
    DataLim L (fun n => a (ns n)) (fun n => Q (ns n)) a₀ Q₀ := by
  constructor
  · intro n m hm
    exact D.mem (ns n) m hm
  · intro m hm
    exact (D.exp m hm).comp hns
  · intro m hm
    obtain ⟨N, M, M₀, hM, hM₀, hlim⟩ := D.cov m hm
    refine ⟨N, (fun n => M (ns n)), M₀, ?_, hM₀, ?_⟩
    · intro n i j
      exact hM (ns n) i j
    · intro β i
      exact (hlim β i).comp hns

private lemma real_upper_bound_of_tendsto {u : ℕ → ℝ} {u₀ : ℝ}
    (hu : Tendsto u atTop (𝓝 u₀)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, u n ≤ C := by
  classical
  have he : ∀ᶠ n in atTop, u n < u₀ + 1 :=
    hu.eventually (isOpen_Iio.mem_nhds (lt_add_one u₀))
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  let B : ℝ := ∑ i ∈ Finset.range N, |u i|
  have hB : 0 ≤ B := by
    dsimp [B]
    exact Finset.sum_nonneg (fun i _ => abs_nonneg (u i))
  refine ⟨|u₀ + 1| + B, add_nonneg (abs_nonneg _) hB, ?_⟩
  intro n
  by_cases hn : n < N
  · have hnB : |u n| ≤ B :=
      Finset.single_le_sum (fun i _ => abs_nonneg (u i))
        (Finset.mem_range.mpr hn)
    have habs := le_abs_self (u n)
    have hpos := abs_nonneg (u₀ + 1)
    linarith
  · have htail := hN n (by omega)
    have habs := le_abs_self (u₀ + 1)
    linarith

private lemma isMin_sub_const {b : ℕ → ℝ}
    (hb : ∀ m < L, 0 ≤ b m) (S : ℕ → Mat k)
    {f : Vec k → ℝ} (hf : ν.IsMin b S L f) (c : ℝ) :
    ν.IsMin b S L (fun s => f s - c) := by
  have he : ν.obj b S L (fun s => f s - c) = ν.obj b S L f := by
    apply (ν.shift_const (L := L) hb S
      (h := f) (h' := fun s => f s - c) (c := -c) ?_).1
    intro s hs
    ring
  intro f'
  rw [he]
  exact hf f'

private lemma isMin_of_field_tendsto (D : DataLim L a Q a₀ Q₀)
    {h : ℕ → Vec k → ℝ} {h₀ : Vec k → ℝ}
    (hm : ∀ n, ν.IsMin (a n) (Q n) L (h n))
    (hh : ∀ s ∈ ν.supp, Tendsto (fun n => h n s) atTop (𝓝 (h₀ s))) :
    ν.IsMin a₀ Q₀ L h₀ := by
  intro f
  have hself := (obj_tendsto ν D hh).1
  have hfixed := (obj_tendsto ν D
    (h := fun _ => f) (h₀ := f)
    (fun s hs => tendsto_const_nhds)).1
  exact le_of_tendsto_of_tendsto hself hfixed
    (Filter.Eventually.of_forall (fun n => hm n f))

private lemma normalized_minimizers_bounded (D : DataLim L a Q a₀ Q₀)
    {h : ℕ → Vec k → ℝ}
    (hh : ∀ n, ν.IsMin (a n) (Q n) L (h n))
    (s₀ : Vec k) (hs₀ : s₀ ∈ ν.supp) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ n, ‖(fun s : ν.supp => h n s - h n s₀)‖ ≤ B := by
  classical
  have hz := (obj_tendsto ν D
    (h := fun _ _ => 0) (h₀ := fun _ => 0)
    (fun s hs => tendsto_const_nhds)).1
  obtain ⟨C, hC, hbound⟩ := real_upper_bound_of_tendsto hz
  have hob (n : ℕ) : ν.obj (a n) (Q n) L (h n) ≤ C :=
    (hh n (fun _ => 0)).trans (hbound n)
  let B : ℝ := ∑ s : ν.supp, (C / ν.weight s + C / ν.weight s₀)
  have hterm (s : ν.supp) : 0 ≤ C / ν.weight s + C / ν.weight s₀ :=
    add_nonneg
      (div_nonneg hC (le_of_lt (ν.pos s s.property)))
      (div_nonneg hC (le_of_lt (ν.pos s₀ hs₀)))
  have hB : 0 ≤ B := by
    dsimp [B]
    exact Finset.sum_nonneg (fun s _ => hterm s)
  refine ⟨B, hB, ?_⟩
  intro n
  apply (pi_norm_le_iff_of_nonneg hB).mpr
  intro s
  rw [Real.norm_eq_abs]
  have hplus : ν.weight s₀ * (h n s - h n s₀) ≤ C :=
    (ν.obj_coercive (L := L) (fun m hm => (D.mem n m hm).1)
      (Q n) (h n) s.property hs₀).trans (hob n)
  have hminus : ν.weight s * (h n s₀ - h n s) ≤ C :=
    (ν.obj_coercive (L := L) (fun m hm => (D.mem n m hm).1)
      (Q n) (h n) hs₀ s.property).trans (hob n)
  have hp : h n s - h n s₀ ≤ C / ν.weight s₀ := by
    apply (le_div_iff₀ (ν.pos s₀ hs₀)).mpr
    simpa only [mul_comm] using hplus
  have hm : h n s₀ - h n s ≤ C / ν.weight s := by
    apply (le_div_iff₀ (ν.pos s s.property)).mpr
    simpa only [mul_comm] using hminus
  have hCs : 0 ≤ C / ν.weight s :=
    div_nonneg hC (le_of_lt (ν.pos s s.property))
  have hC₀ : 0 ≤ C / ν.weight s₀ :=
    div_nonneg hC (le_of_lt (ν.pos s₀ hs₀))
  have habs : |h n s - h n s₀| ≤ C / ν.weight s + C / ν.weight s₀ := by
    apply abs_le.mpr
    constructor <;> linarith
  have hsum : C / ν.weight s + C / ν.weight s₀ ≤ B :=
    Finset.single_le_sum (fun t _ => hterm t) (Finset.mem_univ s)
  exact habs.trans hsum

private lemma normalized_minimizers_tendsto (D : DataLim L a Q a₀ Q₀)
    {h : ℕ → Vec k → ℝ} {h₀ : Vec k → ℝ}
    (hh : ∀ n, ν.IsMin (a n) (Q n) L (h n))
    (hh₀ : ν.IsMin a₀ Q₀ L h₀)
    (s₀ : Vec k) (hs₀ : s₀ ∈ ν.supp) :
    ∀ s ∈ ν.supp,
      Tendsto (fun n => h n s - h n s₀) atTop (𝓝 (h₀ s - h₀ s₀)) := by
  classical
  obtain ⟨B, hB, hbound⟩ := normalized_minimizers_bounded ν D hh s₀ hs₀
  have ha₀ : ∀ m < L, 0 ≤ a₀ m := by
    intro m hm
    exact (isClosed_Ici : IsClosed (Set.Ici (0 : ℝ))).mem_of_tendsto
      (D.exp m hm) (Filter.Eventually.of_forall fun n => (D.mem n m hm).1)
  have hnorm :
      Tendsto (fun n (s : ν.supp) => h n s - h n s₀) atTop
        (𝓝 (fun s : ν.supp => h₀ s - h₀ s₀)) := by
    refine Filter.tendsto_of_subseq_tendsto fun ns hns => ?_
    let u : ℕ → ν.supp → ℝ := fun n s => h (ns n) s - h (ns n) s₀
    have hu : ∀ n, u n ∈ Metric.closedBall (0 : ν.supp → ℝ) B := by
      intro n
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hbound (ns n)
    obtain ⟨v, hv, ms, hms, hvlim⟩ :=
      (isCompact_closedBall (0 : ν.supp → ℝ) B).tendsto_subseq hu
    have hmslim : Tendsto ms atTop atTop := hms.tendsto_atTop
    let g : Vec k → ℝ :=
      fun s => if hs : s ∈ ν.supp then v ⟨s, hs⟩ else 0
    let gseq : ℕ → Vec k → ℝ :=
      fun n s => h (ns (ms n)) s - h (ns (ms n)) s₀
    have hgconv : ∀ s ∈ ν.supp,
        Tendsto (fun n => gseq n s) atTop (𝓝 (g s)) := by
      intro s hs
      have hl := (tendsto_pi_nhds.mp hvlim) ⟨s, hs⟩
      simpa [u, gseq, g, hs, Function.comp_def] using hl
    have D' : DataLim L
        (fun n => a (ns (ms n))) (fun n => Q (ns (ms n))) a₀ Q₀ :=
      dataLim_comp D (fun n => ns (ms n)) (hns.comp hmslim)
    have hgmin_seq : ∀ n,
        ν.IsMin (a (ns (ms n))) (Q (ns (ms n))) L (gseq n) := by
      intro n
      exact isMin_sub_const ν
        (fun m hm => (D.mem (ns (ms n)) m hm).1)
        (Q (ns (ms n))) (hh (ns (ms n))) (h (ns (ms n)) s₀)
    have hgmin : ν.IsMin a₀ Q₀ L g :=
      isMin_of_field_tendsto ν D' hgmin_seq hgconv
    have hv0 : v ⟨s₀, hs₀⟩ = 0 := by
      have ht := (tendsto_pi_nhds.mp hvlim) ⟨s₀, hs₀⟩
      have ht' : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop
          (𝓝 (v ⟨s₀, hs₀⟩)) := by
        simpa [u, Function.comp_def] using ht
      exact tendsto_nhds_unique ht' tendsto_const_nhds
    have hg0 : g s₀ = 0 := by
      simpa [g, hs₀] using hv0
    obtain ⟨c, hc⟩ := ν.isMin_unique (L := L) ha₀ Q₀ hh₀ hgmin
    have hveq : v = fun s : ν.supp => h₀ s - h₀ s₀ := by
      funext s
      have hs := hc (s : Vec k) s.property
      have hs0 := hc s₀ hs₀
      have hgs : g (s : Vec k) = v s := by
        simp [g, s.property]
      rw [hgs] at hs
      rw [hg0] at hs0
      linarith
    refine ⟨ms, ?_⟩
    simpa only [Function.comp_def, u, hveq] using hvlim
  intro s hs
  exact (tendsto_pi_nhds.mp hnorm) ⟨s, hs⟩

theorem min_tendsto (D : DataLim L a Q a₀ Q₀) {h : ℕ → Vec k → ℝ} {h₀ : Vec k → ℝ}
    (hh : ∀ n, ν.IsMin (a n) (Q n) L (h n)) (hh₀ : ν.IsMin a₀ Q₀ L h₀) :
    Tendsto (fun n => ν.obj (a n) (Q n) L (h n)) atTop (𝓝 (ν.obj a₀ Q₀ L h₀)) ∧
    ∀ j ≤ L, Tendsto (fun n => ν.mom (a n) (Q n) L (h n) j) atTop (𝓝 (ν.mom a₀ Q₀ L h₀ j)) := by
  obtain ⟨s₀, hs₀⟩ := ν.nonempty
  let g : ℕ → Vec k → ℝ := fun n s => h n s - h n s₀
  let g₀ : Vec k → ℝ := fun s => h₀ s - h₀ s₀
  have hg : ∀ s ∈ ν.supp,
      Tendsto (fun n => g n s) atTop (𝓝 (g₀ s)) :=
    normalized_minimizers_tendsto ν D hh hh₀ s₀ hs₀
  have hc := obj_tendsto ν D hg
  have ha₀ : ∀ m < L, 0 ≤ a₀ m := by
    intro m hm
    exact (isClosed_Ici : IsClosed (Set.Ici (0 : ℝ))).mem_of_tendsto
      (D.exp m hm) (Filter.Eventually.of_forall fun n => (D.mem n m hm).1)
  have hn (n : ℕ) :
      ν.obj (a n) (Q n) L (g n) = ν.obj (a n) (Q n) L (h n) ∧
      ∀ j ≤ L, ν.mom (a n) (Q n) L (g n) j = ν.mom (a n) (Q n) L (h n) j := by
    apply ν.shift_const (L := L) (fun m hm => (D.mem n m hm).1)
      (Q n) (c := -(h n s₀))
    intro s hs
    dsimp [g]
    ring
  have hlim :
      ν.obj a₀ Q₀ L g₀ = ν.obj a₀ Q₀ L h₀ ∧
      ∀ j ≤ L, ν.mom a₀ Q₀ L g₀ j = ν.mom a₀ Q₀ L h₀ j := by
    apply ν.shift_const (L := L) ha₀ Q₀ (c := -(h₀ s₀))
    intro s hs
    dsimp [g₀]
    ring
  constructor
  · have heq : ∀ n,
        ν.obj (a n) (Q n) L (g n) = ν.obj (a n) (Q n) L (h n) :=
      fun n => (hn n).1
    simpa only [heq, hlim.1] using hc.1
  · intro j hj
    have heq : ∀ n,
        ν.mom (a n) (Q n) L (g n) j = ν.mom (a n) (Q n) L (h n) j :=
      fun n => (hn n).2 j hj
    simpa only [heq, hlim.2 j hj] using hc.2 j hj

end SpinGlass.FiniteLaw
