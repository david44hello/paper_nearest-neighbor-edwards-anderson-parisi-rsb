-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.ExtDense
public import SpinGlass.Proofs.ExtLimit

/-! A functional on step paths with a bounded ordered slope extends to all paths. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open Set Filter Topology
namespace SpinGlass
variable {k : ℕ}

private theorem ext_normOne_nonneg (u : Path k) : 0 ≤ normOne u := by
  unfold normOne frob
  exact integral_nonneg fun s => Real.sqrt_nonneg _

private theorem ext_normOne_sub_self (u : Path k) :
    normOne (u - u) = 0 := by
  simp [normOne, frob, dotM]

private theorem ext_normOne_sub_comm (u v : Path k) :
    normOne (u - v) = normOne (v - u) := by
  unfold normOne
  apply integral_congr_ae
  filter_upwards [] with s
  change Real.sqrt (∑ i, ∑ j,
      (u s i j - v s i j) * (u s i j - v s i j)) =
    Real.sqrt (∑ i, ∑ j,
      (v s i j - u s i j) * (v s i j - u s i j))
  apply congrArg Real.sqrt
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

private theorem ext_normTwo_nonneg (u : Path k) : 0 ≤ normTwo u := by
  exact Real.sqrt_nonneg _

private theorem ext_normTwo_sub_self (u : Path k) :
    normTwo (u - u) = 0 := by
  simp [normTwo, pair, dotM]

private theorem ext_normTwo_sub_comm (u v : Path k) :
    normTwo (u - v) = normTwo (v - u) := by
  unfold normTwo pair
  apply congrArg Real.sqrt
  apply integral_congr_ae
  filter_upwards [] with s
  change (∑ i, ∑ j,
      (u s i j - v s i j) * (u s i j - v s i j)) =
    ∑ i, ∑ j,
      (v s i j - u s i j) * (v s i j - u s i j)
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

private theorem ext_int_sub {u v : Path k} (hu : IntPath u) (hv : IntPath v) :
    IntPath (u - v) := by
  intro i j
  exact (hu i j).sub (hv i j)

private theorem ext_normOne_rectangle {u v a b : Path k}
    (hu : IntPath u) (hv : IntPath v) (ha : IntPath a) (hb : IntPath b) :
    normOne (u - v) ≤
      normOne (u - a) + normOne (a - b) + normOne (b - v) := by
  have h := normOne_add_le hu ha hv
  have h' := normOne_add_le ha hb hv
  linarith

private theorem ext_normTwo_rectangle {u v a b : Path k}
    (hu : SqPath u) (hv : SqPath v) (ha : SqPath a) (hb : SqPath b) :
    normTwo (u - v) ≤
      normTwo (u - a) + normTwo (a - b) + normTwo (b - v) := by
  have h := normTwo_add_le_h4 hu ha hv
  have h' := normTwo_add_le_h4 ha hb hv
  linarith

private theorem ext_normTwo_tendsto
    {u : ℕ → Path k} {a : Path k}
    (hu : ∀ n, SqPath (u n)) (ha : SqPath a)
    (hc : Tendsto (fun n => normTwo (u n - a)) atTop (𝓝 0)) :
    Tendsto (fun n => normTwo (u n)) atTop (𝓝 (normTwo a)) := by
  have hz : SqPath (0 : Path k) := by
    simpa only [sub_self] using ha.sub ha
  have hbound (n : ℕ) :
      |normTwo (u n) - normTwo a| ≤ normTwo (u n - a) := by
    have h₁ := normTwo_add_le_h4 (hu n) ha hz
    have h₂ := normTwo_add_le_h4 ha (hu n) hz
    simp only [sub_zero] at h₁ h₂
    rw [ext_normTwo_sub_comm a (u n)] at h₂
    apply abs_le.mpr
    constructor <;> linarith
  have hab :
      Tendsto (fun n => |normTwo (u n) - normTwo a|) atTop (𝓝 0) :=
    squeeze_zero (fun n => abs_nonneg _) hbound hc
  have hd :
      Tendsto (fun n => normTwo (u n) - normTwo a) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero
      (fun n => normTwo (u n) - normTwo a)).2 hab
  have hconst :
      Tendsto (fun _ : ℕ => normTwo a) atTop (𝓝 (normTwo a)) :=
    tendsto_const_nhds
  simpa only [sub_add_cancel, zero_add] using hd.add hconst

private theorem ext_sub_tendsto
    {u v : ℕ → Path k} {a b : Path k}
    (hu : ∀ n, SqPath (u n)) (hv : ∀ n, SqPath (v n))
    (ha : SqPath a) (hb : SqPath b)
    (huc : Tendsto (fun n => normTwo (u n - a)) atTop (𝓝 0))
    (hvc : Tendsto (fun n => normTwo (v n - b)) atTop (𝓝 0)) :
    Tendsto (fun n => normTwo ((u n - v n) - (a - b))) atTop (𝓝 0) := by
  have hbound (n : ℕ) :
      normTwo ((u n - v n) - (a - b)) ≤
        normTwo (u n - a) + normTwo (v n - b) := by
    have ht := normTwo_add_le_h4
      ((hu n).sub (hv n)) (ha.sub (hv n)) (ha.sub hb)
    have he₁ : (u n - v n) - (a - v n) = u n - a := by
      abel
    have he₂ : (a - v n) - (a - b) = b - v n := by
      abel
    rw [he₁, he₂, ext_normTwo_sub_comm b (v n)] at ht
    exact ht
  refine squeeze_zero (fun n => ext_normTwo_nonneg _) hbound ?_
  simpa using huc.add hvc

private theorem ext_pair_tendsto
    {u v : ℕ → Path k} {a b : Path k}
    (hu : ∀ n, SqPath (u n)) (hv : ∀ n, SqPath (v n))
    (ha : SqPath a) (hb : SqPath b)
    (huc : Tendsto (fun n => normTwo (u n - a)) atTop (𝓝 0))
    (hvc : Tendsto (fun n => normTwo (v n - b)) atTop (𝓝 0)) :
    Tendsto (fun n => pair (u n) (v n)) atTop (𝓝 (pair a b)) := by
  have hvnorm := ext_normTwo_tendsto hv hb hvc
  have hbound (n : ℕ) :
      |pair (u n) (v n) - pair a b| ≤
        normTwo (u n - a) * normTwo (v n) +
          normTwo a * normTwo (v n - b) := by
    have hleft :
        pair (u n - a) (v n) = pair (u n) (v n) - pair a (v n) := by
      calc
        pair (u n - a) (v n) = pair (v n) (u n - a) :=
          pair_comm_h4 _ _
        _ = pair (v n) (u n) - pair (v n) a :=
          pair_sub_right_h4 (hv n) (hu n) ha
        _ = pair (u n) (v n) - pair a (v n) := by
          rw [pair_comm_h4 (v n) (u n), pair_comm_h4 (v n) a]
    have he :
        pair (u n) (v n) - pair a b =
          pair (u n - a) (v n) + pair a (v n - b) := by
      rw [hleft, pair_sub_right_h4 ha (hv n) hb]
      ring
    rw [he]
    exact (abs_add_le _ _).trans
      (add_le_add
        (abs_pair_le_h4 ((hu n).sub ha) (hv n))
        (abs_pair_le_h4 ha ((hv n).sub hb)))
  have hac :
      Tendsto (fun _ : ℕ => normTwo a) atTop (𝓝 (normTwo a)) :=
    tendsto_const_nhds
  have hlim :
      Tendsto (fun n =>
        normTwo (u n - a) * normTwo (v n) +
          normTwo a * normTwo (v n - b)) atTop (𝓝 0) := by
    simpa using (huc.mul hvnorm).add (hac.mul hvc)
  have hab :
      Tendsto (fun n => |pair (u n) (v n) - pair a b|) atTop (𝓝 0) :=
    squeeze_zero (fun n => abs_nonneg _) hbound hlim
  have hd :
      Tendsto (fun n => pair (u n) (v n) - pair a b) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero
      (fun n => pair (u n) (v n) - pair a b)).2 hab
  have hconst :
      Tendsto (fun _ : ℕ => pair a b) atTop (𝓝 (pair a b)) :=
    tendsto_const_nhds
  simpa only [sub_add_cancel, zero_add] using hd.add hconst

private theorem ext_trace_nonneg {A : Mat k} (hA : A.PosSemidef) :
    0 ≤ A.trace := by
  classical
  first
  | exact hA.trace_nonneg
  | change 0 ≤ ∑ i, A i i
    exact Finset.sum_nonneg fun i _ => hA.diag_nonneg i

private theorem ext_step_lipschitz
    {V : Grid k → ℝ} {P : Grid k → Path k} {D : Mat k} {R : ℝ}
    (hD : D.trace ≤ R ^ 2)
    (h1 : ∀ l : Grid k, l.Valid →
      OrderedPath (P l) ∧ ∀ s ∈ unitTime, (D - P l s).PosSemidef)
    (h2 : ∀ l l' : Grid k, l.Valid → l'.Valid →
      0 ≤ V l' - V l - pair (P l) (l'.path - l.path)) :
    ∀ l l' : Grid k, l.Valid → l'.Valid →
      |V l' - V l| ≤ R ^ 2 * normOne (l'.path - l.path) := by
  intro l l' hl hl'
  have hbound (a : Grid k) (ha : a.Valid) :
      ∀ s ∈ unitTime, frob (P a s) ≤ R ^ 2 := by
    intro s hs
    obtain ⟨hop, hle⟩ := h1 a ha
    have ht := ext_trace_nonneg (hle s hs)
    rw [Matrix.trace_sub] at ht
    calc
      frob (P a s) ≤ (P a s).trace :=
        frob_le_trace_h4 (hop.2.1 s hs).2
      _ ≤ D.trace := by linarith
      _ ≤ R ^ 2 := hD
  have hp : SqPath (P l) :=
    OrderedPath.sq_of_le (h1 l hl).1 (h1 l hl).2
  have hp' : SqPath (P l') :=
    OrderedPath.sq_of_le (h1 l' hl').1 (h1 l' hl').2
  have ha := abs_pair_le_normOne
    (p := P l) (u := l'.path - l.path) hp
    (ext_int_sub (Grid.path_Q2 hl').1.int (Grid.path_Q2 hl).1.int)
    (hbound l hl)
  have hb := abs_pair_le_normOne
    (p := P l') (u := l.path - l'.path) hp'
    (ext_int_sub (Grid.path_Q2 hl).1.int (Grid.path_Q2 hl').1.int)
    (hbound l' hl')
  rw [ext_normOne_sub_comm l.path l'.path] at hb
  obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
  have hlow := h2 l l' hl hl'
  have hupp := h2 l' l hl' hl
  apply abs_le.mpr
  constructor <;> linarith

private theorem ext_scalar_limit_exists
    {V : Grid k → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ l l' : Grid k, l.Valid → l'.Valid →
      |V l' - V l| ≤ L * normOne (l'.path - l.path))
    {q : Path k} (hq : Q1 q) :
    ∃ a : ℝ, ∀ l : ℕ → Grid k, (∀ n, (l n).Valid) →
      Tendsto (fun n => normOne ((l n).path - q)) atTop (𝓝 0) →
      Tendsto (fun n => V (l n)) atTop (𝓝 a) := by
  obtain ⟨l, hl, hl₁, hl₂, hlb⟩ := steps_dense hq
  have hLc : Tendsto (fun _ : ℕ => L) atTop (𝓝 L) := tendsto_const_nhds
  have hc : CauchySeq (fun n => V (l n)) := by
    apply Metric.cauchySeq_iff.2
    intro ε hε
    have hz : Tendsto (fun n => L * normOne ((l n).path - q))
        atTop (𝓝 0) := by
      simpa using hLc.mul hl₁
    have hs : ∀ᶠ n in atTop, L * normOne ((l n).path - q) < ε / 2 :=
      hz.eventually (gt_mem_nhds (by linarith))
    obtain ⟨N, hN⟩ := eventually_atTop.1 hs
    refine ⟨N, ?_⟩
    intro m hm n hn
    have ht :
        normOne ((l m).path - (l n).path) ≤
          normOne ((l m).path - q) + normOne ((l n).path - q) := by
      simpa only [ext_normOne_sub_comm q (l n).path] using
        (normOne_add_le (Grid.path_Q2 (hl m)).1.int hq.int
          (Grid.path_Q2 (hl n)).1.int)
    calc
      dist (V (l m)) (V (l n)) = |V (l m) - V (l n)| :=
        Real.dist_eq _ _
      _ ≤ L * normOne ((l m).path - (l n).path) :=
        hLip (l n) (l m) (hl n) (hl m)
      _ ≤ L * (normOne ((l m).path - q) + normOne ((l n).path - q)) :=
        mul_le_mul_of_nonneg_left ht hL
      _ < ε := by nlinarith [hN m hm, hN n hn]
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨a, ?_⟩
  intro j hj hj₁
  have hcross :
      Tendsto (fun n => normOne ((j n).path - (l n).path)) atTop (𝓝 0) := by
    refine squeeze_zero
      (g := fun n => normOne ((j n).path - q) + normOne ((l n).path - q))
      (fun n => ext_normOne_nonneg _) (fun n => ?_) ?_
    · simpa only [ext_normOne_sub_comm q (l n).path] using
        (normOne_add_le (Grid.path_Q2 (hj n)).1.int hq.int
          (Grid.path_Q2 (hl n)).1.int)
    · simpa using hj₁.add hl₁
  have hab :
      Tendsto (fun n => |V (j n) - V (l n)|) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => abs_nonneg _)
      (fun n => hLip (l n) (j n) (hl n) (hj n)) ?_
    simpa using hLc.mul hcross
  have hdiff :
      Tendsto (fun n => V (j n) - V (l n)) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero
      (fun n => V (j n) - V (l n))).2 hab
  simpa only [sub_add_cancel, zero_add] using hdiff.add ha

private theorem ext_scalar_extension
    {V : Grid k → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ l l' : Grid k, l.Valid → l'.Valid →
      |V l' - V l| ≤ L * normOne (l'.path - l.path)) :
    ∃ ψ : Path k → ℝ,
      (∀ l : Grid k, l.Valid → ψ l.path = V l) ∧
      (∀ q q', Q1 q → Q1 q' →
        |ψ q' - ψ q| ≤ L * normOne (q' - q)) ∧
      (∀ f : Path k → ℝ, (∀ l : Grid k, l.Valid → f l.path = V l) →
        FiniteLaw.L1Continuous f → ∀ q, Q1 q → f q = ψ q) ∧
      (∀ q, Q1 q → ∀ l : ℕ → Grid k, (∀ n, (l n).Valid) →
        Tendsto (fun n => normOne ((l n).path - q)) atTop (𝓝 0) →
        Tendsto (fun n => V (l n)) atTop (𝓝 (ψ q))) := by
  classical
  choose a ha using
    (fun q : {q : Path k // Q1 q} =>
      ext_scalar_limit_exists hL hLip q.property)
  let ψ : Path k → ℝ := fun q => if hq : Q1 q then a ⟨q, hq⟩ else 0
  have hψlim :
      ∀ q, Q1 q → ∀ l : ℕ → Grid k, (∀ n, (l n).Valid) →
        Tendsto (fun n => normOne ((l n).path - q)) atTop (𝓝 0) →
        Tendsto (fun n => V (l n)) atTop (𝓝 (ψ q)) := by
    intro q hq l hl hconv
    simpa [ψ, hq] using ha ⟨q, hq⟩ l hl hconv
  refine ⟨ψ, ?_, ?_, ?_, hψlim⟩
  · intro l hl
    have hz :
        Tendsto (fun _ : ℕ => normOne (l.path - l.path)) atTop (𝓝 0) := by
      simpa only [ext_normOne_sub_self] using
        (tendsto_const_nhds :
          Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    have hs := hψlim l.path (Grid.path_Q2 hl).1
      (fun _ => l) (fun _ => hl) hz
    exact tendsto_nhds_unique hs tendsto_const_nhds
  · intro q q' hq hq'
    obtain ⟨l, hl, hl₁, hl₂, hlb⟩ := steps_dense hq
    obtain ⟨l', hl', hl₁', hl₂', hlb'⟩ := steps_dense hq'
    have hupper (n : ℕ) :
        |V (l' n) - V (l n)| ≤
          L * (normOne ((l' n).path - q') + normOne (q' - q) +
            normOne ((l n).path - q)) := by
      have ht := ext_normOne_rectangle
        (Grid.path_Q2 (hl' n)).1.int (Grid.path_Q2 (hl n)).1.int
        hq'.int hq.int
      rw [ext_normOne_sub_comm q (l n).path] at ht
      exact (hLip (l n) (l' n) (hl n) (hl' n)).trans
        (mul_le_mul_of_nonneg_left ht hL)
    have hmid :
        Tendsto (fun _ : ℕ => normOne (q' - q))
          atTop (𝓝 (normOne (q' - q))) := tendsto_const_nhds
    have hLc : Tendsto (fun _ : ℕ => L) atTop (𝓝 L) := tendsto_const_nhds
    have hright := hLc.mul ((hl₁'.add hmid).add hl₁)
    have hleft :=
      ((hψlim q' hq' l' hl' hl₁').sub (hψlim q hq l hl hl₁)).abs
    have h := le_of_tendsto_of_tendsto' hleft hright hupper
    simpa only [zero_add, add_zero] using h
  · intro f hf hfcont q hq
    obtain ⟨l, hl, hl₁, hl₂, hlb⟩ := steps_dense hq
    have hfconv := hfcont q hq (fun n => (l n).path)
      (fun n => (Grid.path_Q2 (hl n)).1) hl₁
    have heq : (fun n => f (l n).path) = (fun n => V (l n)) := by
      funext n
      exact hf (l n) (hl n)
    rw [heq] at hfconv
    exact tendsto_nhds_unique hfconv (hψlim q hq l hl hl₁)

private theorem ext_slope_limit_exists
    {P : Grid k → Path k} {D : Mat k} {R : ℝ}
    (h1 : ∀ l : Grid k, l.Valid →
      OrderedPath (P l) ∧ ∀ s ∈ unitTime, (D - P l s).PosSemidef)
    (h3 : ∀ l l' : Grid k, l.Valid → l'.Valid →
      normTwo (P l' - P l) ≤ 2 * R ^ 4 * normTwo (l'.path - l.path))
    {q : Path k} (hq : Q2 q) :
    ∃ p : Path k, OrderedPath p ∧
      (∀ s ∈ unitTime, (D - p s).PosSemidef) ∧
      ∀ l : ℕ → Grid k, (∀ n, (l n).Valid) →
        Tendsto (fun n => normTwo ((l n).path - q)) atTop (𝓝 0) →
        Tendsto (fun n => normTwo (P (l n) - p)) atTop (𝓝 0) := by
  let K : ℝ := 2 * R ^ 4
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  have hKc : Tendsto (fun _ : ℕ => K) atTop (𝓝 K) := tendsto_const_nhds
  obtain ⟨l, hl, hl₁, hl₂, hlb⟩ := steps_dense hq.1
  have hlconv := hl₂ hq
  have hc :
      ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
        normTwo (P (l m) - P (l n)) < ε := by
    intro ε hε
    have hz :
        Tendsto (fun n => K * normTwo ((l n).path - q)) atTop (𝓝 0) := by
      simpa using hKc.mul hlconv
    have hs : ∀ᶠ n in atTop, K * normTwo ((l n).path - q) < ε / 2 :=
      hz.eventually (gt_mem_nhds (by linarith))
    obtain ⟨N, hN⟩ := eventually_atTop.1 hs
    refine ⟨N, ?_⟩
    intro m hm n hn
    have ht :
        normTwo ((l m).path - (l n).path) ≤
          normTwo ((l m).path - q) + normTwo ((l n).path - q) := by
      simpa only [ext_normTwo_sub_comm q (l n).path] using
        (normTwo_add_le_h4 (Grid.path_Q2 (hl m)).sq hq.sq
          (Grid.path_Q2 (hl n)).sq)
    calc
      normTwo (P (l m) - P (l n)) ≤
          K * normTwo ((l m).path - (l n).path) :=
        h3 (l n) (l m) (hl n) (hl m)
      _ ≤ K * (normTwo ((l m).path - q) + normTwo ((l n).path - q)) :=
        mul_le_mul_of_nonneg_left ht hK
      _ < ε := by nlinarith [hN m hm, hN n hn]
  obtain ⟨p, hp, hpD, hconv⟩ := ordered_limit
    (D := D) (u := fun n => P (l n))
    (fun n => (h1 (l n) (hl n)).1)
    (fun n => (h1 (l n) (hl n)).2) hc
  refine ⟨p, hp, hpD, ?_⟩
  intro j hj hjconv
  have hcross :
      Tendsto (fun n => normTwo ((j n).path - (l n).path)) atTop (𝓝 0) := by
    refine squeeze_zero
      (g := fun n => normTwo ((j n).path - q) + normTwo ((l n).path - q))
      (fun n => ext_normTwo_nonneg _) (fun n => ?_) ?_
    · simpa only [ext_normTwo_sub_comm q (l n).path] using
        (normTwo_add_le_h4 (Grid.path_Q2 (hj n)).sq hq.sq
          (Grid.path_Q2 (hl n)).sq)
    · simpa using hjconv.add hlconv
  have hps : SqPath p := OrderedPath.sq_of_le hp hpD
  have hbound (n : ℕ) :
      normTwo (P (j n) - p) ≤
        K * normTwo ((j n).path - (l n).path) + normTwo (P (l n) - p) := by
    have ht := normTwo_add_le_h4
      (OrderedPath.sq_of_le (h1 (j n) (hj n)).1 (h1 (j n) (hj n)).2)
      (OrderedPath.sq_of_le (h1 (l n) (hl n)).1 (h1 (l n) (hl n)).2)
      hps
    exact ht.trans
      (add_le_add (h3 (l n) (j n) (hl n) (hj n)) le_rfl)
  refine squeeze_zero (fun n => ext_normTwo_nonneg _) hbound ?_
  simpa using (hKc.mul hcross).add hconv

private theorem ext_slope_extension
    {P : Grid k → Path k} {D : Mat k} {R : ℝ}
    (h1 : ∀ l : Grid k, l.Valid →
      OrderedPath (P l) ∧ ∀ s ∈ unitTime, (D - P l s).PosSemidef)
    (h3 : ∀ l l' : Grid k, l.Valid → l'.Valid →
      normTwo (P l' - P l) ≤ 2 * R ^ 4 * normTwo (l'.path - l.path)) :
    ∃ p : Path k → Path k,
      (∀ l : Grid k, l.Valid → p l.path = P l) ∧
      (∀ q, Q2 q → OrderedPath (p q) ∧
        ∀ s ∈ unitTime, (D - p q s).PosSemidef) ∧
      (∀ q, Q2 q → ∀ l : ℕ → Grid k, (∀ n, (l n).Valid) →
        Tendsto (fun n => normTwo ((l n).path - q)) atTop (𝓝 0) →
        Tendsto (fun n => normTwo (P (l n) - p q)) atTop (𝓝 0)) := by
  classical
  choose a ha using
    (fun q : {q : Path k // Q2 q} =>
      ext_slope_limit_exists h1 h3 q.property)
  let p : Path k → Path k := fun q =>
    if hq : Q2 q then a ⟨q, hq⟩ else 0
  have hpall (q : Path k) (hq : Q2 q) :
      OrderedPath (p q) ∧
      (∀ s ∈ unitTime, (D - p q s).PosSemidef) ∧
      ∀ l : ℕ → Grid k, (∀ n, (l n).Valid) →
        Tendsto (fun n => normTwo ((l n).path - q)) atTop (𝓝 0) →
        Tendsto (fun n => normTwo (P (l n) - p q)) atTop (𝓝 0) := by
    simpa [p, hq] using ha ⟨q, hq⟩
  refine ⟨p, ?_, ?_, ?_⟩
  · intro l hl
    have hq : Q2 l.path := Grid.path_Q2 hl
    have hpl := hpall l.path hq
    have hzpath :
        Tendsto (fun _ : ℕ => normTwo (l.path - l.path)) atTop (𝓝 0) := by
      simpa only [ext_normTwo_sub_self] using
        (tendsto_const_nhds :
          Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    have hc := hpl.2.2 (fun _ => l) (fun _ => hl) hzpath
    have hz : normTwo (P l - p l.path) = 0 :=
      tendsto_nhds_unique tendsto_const_nhds hc
    have heq := ordered_eq (h1 l hl).1 hpl.1
      (OrderedPath.sq_of_le (h1 l hl).1 (h1 l hl).2)
      (OrderedPath.sq_of_le hpl.1 hpl.2.1) hz
    exact heq.symm
  · intro q hq
    exact ⟨(hpall q hq).1, (hpall q hq).2.1⟩
  · intro q hq
    exact (hpall q hq).2.2

private theorem ext_slope_lipschitz
    {P : Grid k → Path k} {D : Mat k} {R : ℝ} {p : Path k → Path k}
    (h1 : ∀ l : Grid k, l.Valid →
      OrderedPath (P l) ∧ ∀ s ∈ unitTime, (D - P l s).PosSemidef)
    (h3 : ∀ l l' : Grid k, l.Valid → l'.Valid →
      normTwo (P l' - P l) ≤ 2 * R ^ 4 * normTwo (l'.path - l.path))
    (hp : ∀ q, Q2 q → OrderedPath (p q) ∧
      ∀ s ∈ unitTime, (D - p q s).PosSemidef)
    (hplim : ∀ q, Q2 q → ∀ l : ℕ → Grid k, (∀ n, (l n).Valid) →
      Tendsto (fun n => normTwo ((l n).path - q)) atTop (𝓝 0) →
      Tendsto (fun n => normTwo (P (l n) - p q)) atTop (𝓝 0)) :
    ∀ q q', Q2 q → Q2 q' →
      normTwo (p q' - p q) ≤ 2 * R ^ 4 * normTwo (q' - q) := by
  intro q q' hq hq'
  let K : ℝ := 2 * R ^ 4
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  have hKc : Tendsto (fun _ : ℕ => K) atTop (𝓝 K) := tendsto_const_nhds
  obtain ⟨l, hl, hl₁, hl₂, hlb⟩ := steps_dense hq.1
  obtain ⟨l', hl', hl₁', hl₂', hlb'⟩ := steps_dense hq'.1
  have hlconv := hl₂ hq
  have hlconv' := hl₂' hq'
  have hpconv := hplim q hq l hl hlconv
  have hpconv' := hplim q' hq' l' hl' hlconv'
  have hps : SqPath (p q) := OrderedPath.sq_of_le (hp q hq).1 (hp q hq).2
  have hps' : SqPath (p q') := OrderedPath.sq_of_le (hp q' hq').1 (hp q' hq').2
  have hupper (n : ℕ) :
      normTwo (p q' - p q) ≤
        normTwo (P (l' n) - p q') +
          K * (normTwo ((l' n).path - q') + normTwo (q' - q) +
            normTwo ((l n).path - q)) +
          normTwo (P (l n) - p q) := by
    have hs := ext_normTwo_rectangle hps' hps
      (OrderedPath.sq_of_le (h1 (l' n) (hl' n)).1 (h1 (l' n) (hl' n)).2)
      (OrderedPath.sq_of_le (h1 (l n) (hl n)).1 (h1 (l n) (hl n)).2)
    rw [ext_normTwo_sub_comm (p q') (P (l' n))] at hs
    have ht := ext_normTwo_rectangle
      (Grid.path_Q2 (hl' n)).sq (Grid.path_Q2 (hl n)).sq hq'.sq hq.sq
    rw [ext_normTwo_sub_comm q (l n).path] at ht
    have he :
        normTwo (P (l' n) - P (l n)) ≤
          K * (normTwo ((l' n).path - q') + normTwo (q' - q) +
            normTwo ((l n).path - q)) :=
      (h3 (l n) (l' n) (hl n) (hl' n)).trans
        (mul_le_mul_of_nonneg_left ht hK)
    linarith only [hs, he]
  have hmid :
      Tendsto (fun _ : ℕ => normTwo (q' - q))
        atTop (𝓝 (normTwo (q' - q))) := tendsto_const_nhds
  have hright :=
    (hpconv'.add (hKc.mul ((hlconv'.add hmid).add hlconv))).add hpconv
  have hleft :
      Tendsto (fun _ : ℕ => normTwo (p q' - p q))
        atTop (𝓝 (normTwo (p q' - p q))) := tendsto_const_nhds
  have h := le_of_tendsto_of_tendsto' hleft hright hupper
  simpa only [zero_add, add_zero, K] using h

private theorem ext_remainder_limits
    {V : Grid k → ℝ} {P : Grid k → Path k} {D Cv : Mat k} {R : ℝ}
    {ψ : Path k → ℝ} {p : Path k → Path k}
    (h1 : ∀ l : Grid k, l.Valid →
      OrderedPath (P l) ∧ ∀ s ∈ unitTime, (D - P l s).PosSemidef)
    (h2 : ∀ l l' : Grid k, l.Valid → l'.Valid →
      0 ≤ V l' - V l - pair (P l) (l'.path - l.path) ∧
      V l' - V l - pair (P l) (l'.path - l.path) ≤
        R ^ 4 * normTwo (l'.path - l.path) ^ 2)
    (h4 : ∀ l l' : Grid k, l.Valid → l'.Valid →
      ∀ b, TraceBound l.path b → TraceBound l'.path b →
      ∀ W : Mat k, W.PosSemidef → W * W = Cv →
        modulus R b * compressSq W (l'.path - l.path) ≤
          V l' - V l - pair (P l) (l'.path - l.path))
    (hψlim : ∀ q, Q1 q → ∀ l : ℕ → Grid k, (∀ n, (l n).Valid) →
      Tendsto (fun n => normOne ((l n).path - q)) atTop (𝓝 0) →
      Tendsto (fun n => V (l n)) atTop (𝓝 (ψ q)))
    (hp : ∀ q, Q2 q → OrderedPath (p q) ∧
      ∀ s ∈ unitTime, (D - p q s).PosSemidef)
    (hplim : ∀ q, Q2 q → ∀ l : ℕ → Grid k, (∀ n, (l n).Valid) →
      Tendsto (fun n => normTwo ((l n).path - q)) atTop (𝓝 0) →
      Tendsto (fun n => normTwo (P (l n) - p q)) atTop (𝓝 0)) :
    (∀ q q', Q2 q → Q2 q' → 0 ≤ remainder ψ (p q) q q' ∧
      remainder ψ (p q) q q' ≤ R ^ 4 * normTwo (q' - q) ^ 2) ∧
    (∀ q q', Q2 q → Q2 q' →
      ∀ b, TraceBound q b → TraceBound q' b →
      ∀ W : Mat k, W.PosSemidef → W * W = Cv →
        modulus R b * compressSq W (q' - q) ≤ remainder ψ (p q) q q') := by
  have hconv {q q' : Path k} (hq : Q2 q) (hq' : Q2 q')
      (l l' : ℕ → Grid k)
      (hl : ∀ n, (l n).Valid) (hl' : ∀ n, (l' n).Valid)
      (hl₁ : Tendsto (fun n => normOne ((l n).path - q)) atTop (𝓝 0))
      (hl₁' : Tendsto (fun n => normOne ((l' n).path - q')) atTop (𝓝 0))
      (hl₂ : Tendsto (fun n => normTwo ((l n).path - q)) atTop (𝓝 0))
      (hl₂' : Tendsto (fun n => normTwo ((l' n).path - q')) atTop (𝓝 0)) :
      Tendsto (fun n =>
        V (l' n) - V (l n) - pair (P (l n)) ((l' n).path - (l n).path))
        atTop (𝓝 (remainder ψ (p q) q q')) ∧
      Tendsto (fun n => normTwo ((l' n).path - (l n).path))
        atTop (𝓝 (normTwo (q' - q))) ∧
      Tendsto (fun n =>
        normTwo (((l' n).path - (l n).path) - (q' - q)))
        atTop (𝓝 0) := by
    have hds : ∀ n, SqPath ((l' n).path - (l n).path) := by
      intro n
      exact (Grid.path_Q2 (hl' n)).sq.sub (Grid.path_Q2 (hl n)).sq
    have hd : SqPath (q' - q) := hq'.sq.sub hq.sq
    have hdconv := ext_sub_tendsto
      (fun n => (Grid.path_Q2 (hl' n)).sq)
      (fun n => (Grid.path_Q2 (hl n)).sq)
      hq'.sq hq.sq hl₂' hl₂
    have hdnorm := ext_normTwo_tendsto hds hd hdconv
    have hps : SqPath (p q) :=
      OrderedPath.sq_of_le (hp q hq).1 (hp q hq).2
    have hpseq : ∀ n, SqPath (P (l n)) := by
      intro n
      exact OrderedPath.sq_of_le (h1 (l n) (hl n)).1 (h1 (l n) (hl n)).2
    have hpair := ext_pair_tendsto hpseq hds hps hd
      (hplim q hq l hl hl₂) hdconv
    have hV := hψlim q hq.1 l hl hl₁
    have hV' := hψlim q' hq'.1 l' hl' hl₁'
    refine ⟨?_, hdnorm, hdconv⟩
    simpa only [remainder] using (hV'.sub hV).sub hpair
  constructor
  · intro q q' hq hq'
    obtain ⟨l, hl, hl₁, hl₂, hlb⟩ := steps_dense hq.1
    obtain ⟨l', hl', hl₁', hl₂', hlb'⟩ := steps_dense hq'.1
    obtain ⟨hrem, hnorm, hdiff⟩ :=
      hconv hq hq' l l' hl hl' hl₁ hl₁' (hl₂ hq) (hl₂' hq')
    have hzero :
        Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds
    have hR :
        Tendsto (fun _ : ℕ => R ^ 4) atTop (𝓝 (R ^ 4)) :=
      tendsto_const_nhds
    constructor
    · exact le_of_tendsto_of_tendsto' hzero hrem
        (fun n => (h2 (l n) (l' n) (hl n) (hl' n)).1)
    · exact le_of_tendsto_of_tendsto' hrem (hR.mul (hnorm.pow 2))
        (fun n => (h2 (l n) (l' n) (hl n) (hl' n)).2)
  · intro q q' hq hq' b hqb hqb' W hW hWCv
    obtain ⟨l, hl, hl₁, hl₂, hlb⟩ := steps_dense hq.1
    obtain ⟨l', hl', hl₁', hl₂', hlb'⟩ := steps_dense hq'.1
    obtain ⟨hrem, hnorm, hdiff⟩ :=
      hconv hq hq' l l' hl hl' hl₁ hl₁' (hl₂ hq) (hl₂' hq')
    have hcomp := compressSq_tendsto W
      (fun n => (Grid.path_Q2 (hl' n)).sq.sub (Grid.path_Q2 (hl n)).sq)
      (hq'.sq.sub hq.sq) hdiff
    have hmod :
        Tendsto (fun _ : ℕ => modulus R b) atTop (𝓝 (modulus R b)) :=
      tendsto_const_nhds
    exact le_of_tendsto_of_tendsto' (hmod.mul hcomp) hrem
      (fun n => h4 (l n) (l' n) (hl n) (hl' n) b
        (hlb b hqb n) (hlb' b hqb' n) W hW hWCv)

theorem extension {V : Grid k → ℝ} {P : Grid k → Path k} {D Cv : Mat k} {R : ℝ}
    (hD : D.trace ≤ R ^ 2)
    (h1 : ∀ l : Grid k, l.Valid → OrderedPath (P l) ∧ ∀ s ∈ unitTime, (D - P l s).PosSemidef)
    (h2 : ∀ l l' : Grid k, l.Valid → l'.Valid →
      0 ≤ V l' - V l - pair (P l) (l'.path - l.path) ∧
      V l' - V l - pair (P l) (l'.path - l.path) ≤ R ^ 4 * normTwo (l'.path - l.path) ^ 2)
    (h3 : ∀ l l' : Grid k, l.Valid → l'.Valid →
      normTwo (P l' - P l) ≤ 2 * R ^ 4 * normTwo (l'.path - l.path))
    (h4 : ∀ l l' : Grid k, l.Valid → l'.Valid → ∀ b, TraceBound l.path b → TraceBound l'.path b →
      ∀ W : Mat k, W.PosSemidef → W * W = Cv →
        modulus R b * compressSq W (l'.path - l.path) ≤
          V l' - V l - pair (P l) (l'.path - l.path)) :
    ∃ (ψ : Path k → ℝ) (p : Path k → Path k),
      (∀ l : Grid k, l.Valid → ψ l.path = V l ∧ p l.path = P l) ∧
      (∀ q q', Q1 q → Q1 q' → |ψ q' - ψ q| ≤ R ^ 2 * normOne (q' - q)) ∧
      (∀ f : Path k → ℝ, (∀ l : Grid k, l.Valid → f l.path = V l) →
        FiniteLaw.L1Continuous f → ∀ q, Q1 q → f q = ψ q) ∧
      (∀ q, Q2 q → OrderedPath (p q) ∧ ∀ s ∈ unitTime, (D - p q s).PosSemidef) ∧
      (∀ q q', Q2 q → Q2 q' → normTwo (p q' - p q) ≤ 2 * R ^ 4 * normTwo (q' - q)) ∧
      (∀ q q', Q2 q → Q2 q' → 0 ≤ remainder ψ (p q) q q' ∧
        remainder ψ (p q) q q' ≤ R ^ 4 * normTwo (q' - q) ^ 2) ∧
      (∀ q q', Q2 q → Q2 q' → ∀ b, TraceBound q b → TraceBound q' b →
        ∀ W : Mat k, W.PosSemidef → W * W = Cv →
          modulus R b * compressSq W (q' - q) ≤ remainder ψ (p q) q q') := by
  have hVLip := ext_step_lipschitz hD h1
    (fun l l' hl hl' => (h2 l l' hl hl').1)
  obtain ⟨ψ, hψstep, hψlip, hψuniq, hψlim⟩ :=
    ext_scalar_extension (sq_nonneg R) hVLip
  obtain ⟨p, hpstep, hporder, hplim⟩ := ext_slope_extension h1 h3
  have hplip := ext_slope_lipschitz h1 h3 hporder hplim
  obtain ⟨hrem, hstrong⟩ :=
    ext_remainder_limits h1 h2 h4 hψlim hporder hplim
  refine ⟨ψ, p, ?_, hψlip, hψuniq, hporder, hplip, hrem, hstrong⟩
  intro l hl
  exact ⟨hψstep l hl, hpstep l hl⟩

end SpinGlass
