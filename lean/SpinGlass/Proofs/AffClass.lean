-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.AffNet
public import SpinGlass.Proofs.AffBins
public import SpinGlass.Proofs.AffClip
public import SpinGlass.Proofs.AffKernels
public import SpinGlass.Proofs.HopfMatrix

/-! Few classes of pairs of configurations with prescribed bin laws, which are matched under
two kernels and by the fields of all paths `S u`. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass.Aff

/-! ### Laws on the four spin pairs -/

/-- The four spin pairs. -/
private def pt (e : Bool × Bool) : Vec 2 :=
  WithLp.toLp 2 fun a => signVal (if a = 0 then e.1 else e.2)

private def tp (s : Vec 2) : Bool × Bool := (decide (0 < s 0), decide (0 < s 1))

private theorem tp_pt (e : Bool × Bool) : tp (pt e) = e := by
  rcases e with ⟨a, b⟩
  cases a <;> cases b <;> simp [tp, pt, signVal]

private theorem pt_inj {e e' : Bool × Bool} (h : pt e = pt e') : e = e' := by
  rw [← tp_pt e, h, tp_pt]

private theorem pt_mem (e : Bool × Bool) : pt e ∈ spinPairs := fun a => by
  simp only [pt, signVal]
  split_ifs <;> simp

private theorem pt_tp {s : Vec 2} (h : s ∈ spinPairs) : pt (tp s) = s := by
  ext a
  fin_cases a
  · rcases h 0 with h0 | h0 <;> simp [pt, tp, signVal, h0]
  · rcases h 1 with h0 | h0 <;> simp [pt, tp, signVal, h0]

private theorem spinVec_pt (N : Network) (σ : Fin 2 → Spin N) (x : Site N) :
    spinVec N σ x = pt (σ 0 x, σ 1 x) := by
  ext a
  fin_cases a <;> simp [spinVec, pt]

open Classical in
/-- The law with the masses `f`. -/
private def lawOf (f : Bool × Bool → ℝ) (h0 : ∀ e, 0 ≤ f e) (h1 : ∑ e, f e = 1) : FiniteLaw 2 where
  supp := (Finset.univ.filter fun e => 0 < f e).image pt
  weight s := f (tp s)
  pos s hs := by
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hs
    rw [tp_pt]
    exact (Finset.mem_filter.1 he).2
  total := by
    rw [Finset.sum_image fun e _ e' _ h => pt_inj h]
    simp only [tp_pt]
    rw [← h1]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun e _ he => ?_
    have : ¬0 < f e := fun h => he (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    exact le_antisymm (not_lt.1 this) (h0 e)

section Law
variable {f : Bool × Bool → ℝ} (h0 : ∀ e, 0 ≤ f e) (h1 : ∑ e, f e = 1)

private theorem mem_lawOf {e : Bool × Bool} : pt e ∈ (lawOf f h0 h1).supp ↔ 0 < f e := by
  classical
  constructor
  · intro h
    obtain ⟨e', he, h'⟩ := Finset.mem_image.1 h
    rw [← pt_inj h']
    exact (Finset.mem_filter.1 he).2
  · intro h
    exact Finset.mem_image.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩

private theorem lawOf_supp {s : Vec 2} (h : s ∈ (lawOf f h0 h1).supp) : s ∈ spinPairs := by
  classical
  obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 h
  exact pt_mem e

private theorem lawOf_mass (e : Bool × Bool) : (lawOf f h0 h1).mass (pt e) = f e := by
  classical
  rw [FiniteLaw.mass]
  split_ifs with h
  · change f (tp (pt e)) = f e
    rw [tp_pt]
  · rw [mem_lawOf] at h
    exact le_antisymm (h0 e) (not_lt.1 h)

private theorem lawOf_field (h : Vec 2 → ℝ) :
    (lawOf f h0 h1).field h = ∑ e, f e * h (pt e) := by
  classical
  change ∑ s ∈ (Finset.univ.filter fun e => 0 < f e).image pt, f (tp s) * h s = _
  rw [Finset.sum_image fun e _ e' _ h => pt_inj h]
  simp only [tp_pt]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun e _ he => ?_
  have : ¬0 < f e := fun h => he (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  rw [le_antisymm (not_lt.1 this) (h0 e), zero_mul]

end Law

/-! ### The match under a kernel -/

private theorem act_bound {n : ℕ} {K : Fin n → Fin n → ℝ} (hK : IsKernel K) {z : Fin n → ℝ}
    (hz : ∀ x, |z x| ≤ 1) (x : Fin n) : |act K z x| ≤ 1 := by
  rw [act, ← hK.row x]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [abs_mul, abs_of_nonneg (hK.nonneg x y)]
  exact mul_le_of_le_one_right (hK.nonneg x y) (hz y)

private theorem match_kernel {n : ℕ} (hn : 0 < n) {K : Fin n → Fin n → ℝ} (hK : IsKernel K)
    {z w : Fin n → ℝ} (hz : ∀ x, |z x| ≤ 1) {ρ η : ℝ}
    (hw : ∑ x, 1 / (n : ℝ) * (act K (act K z) x - w x) ^ 2 ≤ ρ) (ht : |∑ x, w x * z x| ≤ η * n) :
    (∑ x, act K z x ^ 2) / n ≤ η + Real.sqrt ρ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ∑ x, act K z x ^ 2 = ∑ x, z x * act K (act K z) x := by
    have h2 : ∀ x, act K z x ^ 2 = ∑ y, act K z x * (K x y * z y) := fun x => by
      rw [← Finset.mul_sum, sq]; rfl
    have h3 : ∀ y, z y * act K (act K z) y = ∑ x, act K z x * (K x y * z y) := fun y => by
      rw [act, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [hK.symm y x]; ring
    rw [Finset.sum_congr rfl fun x _ => h2 x, Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => (h3 y).symm
  have h4 : ∑ x, z x * act K (act K z) x =
      ∑ x, w x * z x + ∑ x, z x * (act K (act K z) x - w x) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have h5 : ∑ x, (act K (act K z) x - w x) ^ 2 ≤ ρ * n := by
    rw [← Finset.mul_sum, one_div, inv_mul_le_iff₀ hn'] at hw
    linarith
  have hρ : 0 ≤ ρ := by
    have : 0 ≤ ∑ x, (act K (act K z) x - w x) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact nonneg_of_mul_nonneg_left (this.trans h5) hn'
  have h6 : ∑ x, z x * (act K (act K z) x - w x) ≤ Real.sqrt ρ * n := by
    have h7 : (∑ x, |act K (act K z) x - w x|) ^ 2 ≤ (Real.sqrt ρ * n) ^ 2 := by
      refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ)).trans ?_
      simp only [sq_abs, Finset.card_univ, Fintype.card_fin]
      rw [mul_pow, Real.sq_sqrt hρ]
      calc (n : ℝ) * ∑ x, (act K (act K z) x - w x) ^ 2 ≤ n * (ρ * n) := by gcongr
        _ = ρ * n ^ 2 := by ring
    have h8 := (abs_le_of_sq_le_sq' h7 (by positivity)).2
    refine (Finset.sum_le_sum fun x _ => ?_).trans h8
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hz x)
  rw [div_le_iff₀ hn', h1, h4, add_mul]
  exact add_le_add ((le_abs_self _).trans ht) h6

/-! ### Step paths near a label -/

private theorem Steps.zero_steps (r : ℕ) {B : ℝ} (hB : 0 ≤ B) : Steps r B fun _ => 0 :=
  ⟨rfl, fun _ => by simpa using Matrix.PosSemidef.zero, fun _ _ => rfl, by
    simpa using Matrix.PosSemidef.one.smul hB⟩

private theorem Steps.entry {r : ℕ} {B : ℝ} {u : ℕ → Mat 2} (h : Steps r B u) {j : ℕ} (hj : j ≤ r)
    (a b : Fin 2) : |u j a b| ≤ 2 * B := by
  have h1 : ∀ j, (u j).PosSemidef := fun j => by
    induction j with
    | zero => rw [h.zero]; exact Matrix.PosSemidef.zero
    | succ j ih => have := (h.inc j).add ih; rwa [sub_add_cancel] at this
  have h2 : ∀ i j, i ≤ j → (u j - u i).PosSemidef := fun i j hij => by
    induction j, hij using Nat.le_induction with
    | base => rw [sub_self]; exact Matrix.PosSemidef.zero
    | succ j _ ih => have := (h.inc j).add ih; rwa [sub_add_sub_cancel] at this
  have h3 : (B • (1 : Mat 2) - u j).PosSemidef := by
    have := h.top.add (h2 j r hj); rwa [sub_add_sub_cancel] at this
  have h4 := trace_mono h3
  rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, Nat.cast_ofNat] at h4
  linarith [abs_entry_le (u j) a b, frob_le_trace (h1 j)]

section Near
variable {r : ℕ} (B : ℝ)

/-- The coordinates of a step path. -/
private abbrev Coord (r : ℕ) := Fin (r + 1) × Fin 2 × Fin 2

private def dist2 (q : ℕ → Mat 2) (γ : Coord r → ℝ) : ℝ :=
  ∑ c : Coord r, (q c.1 c.2.1 c.2.2 / (2 * B + 1) - γ c) ^ 2

private theorem dist2_nonneg (q : ℕ → Mat 2) (γ : Coord r → ℝ) : 0 ≤ dist2 B q γ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem exists_near (hB : 0 ≤ B) {ρ : ℝ} (hρ : 0 < ρ) (γ : Coord r → ℝ) :
    ∃ q, Steps r B q ∧ ∀ q', Steps r B q' → dist2 B q γ ≤ dist2 B q' γ + ρ := by
  let D : Set ℝ := {d | ∃ q, Steps r B q ∧ d = dist2 B q γ}
  have hne : D.Nonempty := ⟨_, _, Steps.zero_steps r hB, rfl⟩
  have hbdd : BddBelow D := ⟨0, by rintro _ ⟨q, -, rfl⟩; exact dist2_nonneg B q γ⟩
  obtain ⟨_, ⟨q, hq, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf D) hρ)
  exact ⟨q, hq, fun q' hq' => hlt.le.trans (by linarith [csInf_le hbdd ⟨q', hq', rfl⟩])⟩

private theorem frob_sum_le (hB : 0 ≤ B) (p q : ℕ → Mat 2) (γ : Coord r → ℝ) :
    ∑ j ∈ Finset.range (r + 1), frob (p j - q j) ^ 2 ≤
      2 * (2 * B + 1) ^ 2 * (dist2 B p γ + dist2 B q γ) := by
  have hB' : 0 < 2 * B + 1 := by linarith
  have h1 : ∑ j ∈ Finset.range (r + 1), frob (p j - q j) ^ 2 =
      ∑ c : Coord r, (p c.1 c.2.1 c.2.2 - q c.1 c.2.1 c.2.2) ^ 2 := by
    rw [Finset.sum_range, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [frob_sq, dotM, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      simp only [Matrix.sub_apply]; ring
  rw [h1, dist2, dist2, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  set a := p c.1 c.2.1 c.2.2
  set b := q c.1 c.2.1 c.2.2
  have h2 : a - b = (2 * B + 1) * ((a / (2 * B + 1) - γ c) - (b / (2 * B + 1) - γ c)) := by
    field_simp; ring
  rw [h2, mul_pow]
  have h3 := sq_nonneg ((a / (2 * B + 1) - γ c) + (b / (2 * B + 1) - γ c))
  have h4 : 0 ≤ (2 * B + 1) ^ 2 := sq_nonneg _
  nlinarith

end Near

/-! ### Counting -/

private theorem exp_beats (A : ℝ) (hA : 0 ≤ A) (K : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → A * ((n : ℝ) + 1) ^ K ≤ Real.exp (c * n) := by
  have h := (isLittleO_pow_exp_pos_mul_atTop K hc).bound
    (show 0 < 1 / ((A + 1) * Real.exp c) by positivity)
  obtain ⟨t, ht⟩ := Filter.eventually_atTop.1 h
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge t
  refine ⟨n₀, fun n hn => ?_⟩
  have h1 := ht ((n : ℝ) + 1) (by
    have : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_nonneg _)] at h1
  have h2 : Real.exp (c * ((n : ℝ) + 1)) = Real.exp c * Real.exp (c * n) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h2] at h1
  calc A * ((n : ℝ) + 1) ^ K ≤ A * (1 / ((A + 1) * Real.exp c) * (Real.exp c * Real.exp (c * n))) := by
        gcongr
    _ = A / (A + 1) * Real.exp (c * n) := by field_simp
    _ ≤ 1 * Real.exp (c * n) := by
        gcongr
        rw [div_le_one (by linarith)]
        linarith
    _ = _ := one_mul _

private theorem card_key (A L : Type) [Finite A] [Finite L] (J n : ℕ) :
    Nat.card ((Fin J → Option A) × (L → Bool × Bool → Fin (n + 1))) =
      (Nat.card A + 1) ^ J * (n + 1) ^ (Nat.card L * 4) := by
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fun, Finite.card_option]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool]
  rw [← pow_mul]
  congr 2
  ring

private theorem class_count {a D J K n : ℕ} {ρ ε : ℝ} (hρ : 0 ≤ ρ)
    (h3 : (a : ℝ) ≤ 2 * Real.exp (ρ * n)) (hρ3 : D * J * ρ ≤ ε / 2)
    (hn₀ : 2 ^ ((D + 1) * J) * ((n : ℝ) + 1) ^ K ≤ Real.exp (ε / 2 * n)) :
    ((a : ℝ) ^ D + 1) ^ J * ((n : ℝ) + 1) ^ K ≤ Real.exp (ε * n) := by
  have h4 : ((a : ℝ) ^ D + 1) ≤ 2 ^ (D + 1) * Real.exp (ρ * n) ^ D := by
    have h5 : (a : ℝ) ^ D ≤ 2 ^ D * Real.exp (ρ * n) ^ D := by
      rw [← mul_pow]; gcongr
    have h6 : (1 : ℝ) ≤ 2 ^ D * Real.exp (ρ * n) ^ D :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (one_le_pow₀ (Real.one_le_exp (by positivity)))
    rw [pow_succ]
    linarith
  have h7 : (Real.exp (ρ * n) ^ D) ^ J = Real.exp (D * J * ρ * n) := by
    rw [← pow_mul, ← Real.exp_nat_mul]
    push_cast
    congr 1
    ring
  calc ((a : ℝ) ^ D + 1) ^ J * ((n : ℝ) + 1) ^ K
      ≤ (2 ^ (D + 1) * Real.exp (ρ * n) ^ D) ^ J * ((n : ℝ) + 1) ^ K := by gcongr
    _ = Real.exp (D * J * ρ * n) * (2 ^ ((D + 1) * J) * ((n : ℝ) + 1) ^ K) := by
        rw [mul_pow, h7, ← pow_mul]
        ring
    _ ≤ Real.exp (ε / 2 * n) * Real.exp (ε / 2 * n) := by
        refine mul_le_mul (Real.exp_le_exp.2 ?_) hn₀ (by positivity) (Real.exp_nonneg _)
        exact mul_le_mul_of_nonneg_right hρ3 (Nat.cast_nonneg _)
    _ = Real.exp (ε * n) := by rw [← Real.exp_add]; congr 1; ring

set_option maxHeartbeats 1000000 in
-- a long proof with many local definitions
open Classical in
theorem exists_classes {r : ℕ} (hr : 1 ≤ r) {B : ℝ} (hB : 0 ≤ B) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ N : Network, (∀ x y, N.S x y ≤ b) →
      ∀ T : Site N → Site N → ℝ, IsKernel T → (∀ x y, T x y ≤ b) → ∀ part : Site N → Fin m,
      ∃ (ι : Type) (_ : Fintype ι) (cls : ι → Finset (Fin 2 → Spin N))
        (ν : ι → Site N → FiniteLaw 2),
        (Fintype.card ι : ℝ) ≤ Real.exp (ε * N.n) ∧ (∀ σ, ∃ i, σ ∈ cls i) ∧
        ∀ i, (∀ x, ∀ s ∈ (ν i x).supp, s ∈ spinPairs) ∧
          (∀ σ ∈ cls i, ∀ x, spinVec N σ x ∈ (ν i x).supp) ∧
          (∀ σ ∈ cls i, ∀ s ∈ spinPairs,
            (∀ j, ∑ x ∈ Finset.univ.filter (fun x => part x = j),
              ((if spinVec N σ x = s then 1 else 0) - (ν i x).mass s) = 0) ∧
            sqNorm N (act N.S fun x => (if spinVec N σ x = s then 1 else 0) - (ν i x).mass s) ≤ ε ∧
            sqNorm N (act T fun x => (if spinVec N σ x = s then 1 else 0) - (ν i x).mass s) ≤ ε) ∧
          ∀ u : Site N → ℕ → Mat 2, (∀ x, Steps r B (u x)) →
            ∃ (q : Site N → ℕ → Mat 2) (h : Site N → Vec 2 → ℝ), (∀ x, Steps r B (q x)) ∧
              ∑ x, ∑ j ∈ Finset.range (r + 1), frob (actS N u x j - q x j) ≤ ε * N.n ∧
              (∀ x, siteRec (uniform r) (ν i x) (q x) (h x) - (ν i x).field (h x) ≤
                -(ν i x).stepValue (gridOf (uniform r) (q x)) + ε) ∧
              ∀ σ ∈ cls i, ∑ x, (ν i x).field (h x) - ε * N.n ≤ ∑ x, h x (spinVec N σ x) := by
  obtain ⟨M, hM, hfield⟩ := exists_bounded_field (uniform r) hr (B := B) hε
  obtain ⟨J, hJ⟩ := exists_refinement (E := Bool × Bool) hM (half_pos hε)
  set D : ℕ := Fintype.card (Coord r) with hD
  set B' : ℝ := 2 * B + 1 with hB'
  have hB'0 : 0 < B' := by linarith
  set κ : ℝ := 2 * ((r : ℝ) + 1) * B' ^ 2 * (2 * D + 1) with hκ
  have hκ0 : 0 < κ := by positivity
  set ρ : ℝ := min (ε ^ 2 / 4) (min (ε ^ 2 / κ) (ε / (2 * (D * J + 1)))) with hρdef
  have hρ : 0 < ρ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hρ1 : Real.sqrt ρ ≤ ε / 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    exact (min_le_left _ _).trans (le_of_eq (by ring))
  have hρ2 : κ * ρ ≤ ε ^ 2 := by
    have := (min_le_right (ε ^ 2 / 4) _).trans (min_le_left (ε ^ 2 / κ) (ε / (2 * (D * J + 1))))
    rwa [le_div_iff₀ hκ0, mul_comm] at this
  have hρ3 : D * J * ρ ≤ ε / 2 := by
    have h1 := (min_le_right (ε ^ 2 / 4) _).trans (min_le_right (ε ^ 2 / κ) (ε / (2 * (D * J + 1))))
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  obtain ⟨G, b₀, hb₀, hG, hnet⟩ := exists_net hρ
  -- the labels
  let V : Type := Coord r → {t // t ∈ G}
  let L : Type := Fin m × (Fin J → Option V)
  set K : ℕ := Nat.card L * 4 with hK
  obtain ⟨n₀, hn₀⟩ := exp_beats (2 ^ ((D + 1) * J)) (by positivity) K (half_pos hε)
  refine ⟨min b₀ (1 / ((n₀ : ℝ) + 1)), lt_min hb₀ (by positivity), fun N hN T hT hTb part => ?_⟩
  have hn : (0 : ℝ) < N.n := by exact_mod_cast N.positive
  have hlarge : n₀ ≤ N.n := by
    have x : Site N := ⟨0, N.positive⟩
    have h1 : (1 : ℝ) ≤ N.n * (1 / ((n₀ : ℝ) + 1)) := by
      calc (1 : ℝ) = ∑ y, N.S x y := (N.row x).symm
        _ ≤ ∑ _y : Site N, 1 / ((n₀ : ℝ) + 1) :=
          Finset.sum_le_sum fun y _ => (hN x y).trans (min_le_right _ _)
        _ = _ := by simp
    rw [mul_one_div, le_div_iff₀ (by positivity), one_mul] at h1
    have h2 : (n₀ : ℝ) ≤ N.n := by linarith
    exact_mod_cast h2
  obtain ⟨netS, hcS, hvS, hS⟩ := hnet N.n N.S N.positive N.isKernel
    fun x y => (hN x y).trans (min_le_left _ _)
  obtain ⟨netT, hcT, hvT, hT'⟩ := hnet N.n T N.positive hT
    fun x y => (hTb x y).trans (min_le_left _ _)
  -- the test functions
  let net : Finset (Site N → ℝ) := netS ∪ netT
  have hvnet : ∀ w ∈ net, ∀ x, w x ∈ G := fun w hw x => by
    rcases Finset.mem_union.1 hw with h | h
    · exact hvS w h x
    · exact hvT w h x
  let I : Type := Coord r → {w // w ∈ net}
  let g : I → Site N → V := fun W x c => ⟨(W c).1 x, hvnet _ (W c).2 x⟩
  let τ : (Fin 2 → Spin N) → Site N → Bool × Bool := fun σ x => (σ 0 x, σ 1 x)
  have hτ : ∀ σ x, spinVec N σ x = pt (τ σ x) := fun σ x => spinVec_pt N σ x
  choose w hw using fun σ : Fin 2 → Spin N => hJ part g (τ σ)
  let lab : (Fin J → Option I) → Site N → L := fun w => refine part g w
  have hw' : ∀ σ (i : I) (h : L → V → Bool × Bool → ℝ), (∀ a b e, |h a b e| ≤ M) →
      |∑ x, (h (lab (w σ) x) (g i x) (τ σ x) -
        ∑ a, freq (lab (w σ)) (τ σ) x a * h (lab (w σ) x) (g i x) a)| ≤ ε / 2 * N.n :=
    fun σ i h hh => by convert hw σ i h hh
  let count : (Fin 2 → Spin N) → L → Bool × Bool → Fin (N.n + 1) := fun σ β a =>
    ⟨(Finset.univ.filter fun y => lab (w σ) y = β ∧ τ σ y = a).card,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩
  let Key : Type := (Fin J → Option I) × (L → Bool × Bool → Fin (N.n + 1))
  haveI iKey : Finite Key := inferInstance
  let key : (Fin 2 → Spin N) → Key := fun σ => (w σ, count σ)
  let ι : Type := {k : Key // ∃ σ, key σ = k}
  haveI : Finite ι := Subtype.finite
  letI iι : Fintype ι := Fintype.ofFinite ι
  let σ₀ : ι → Fin 2 → Spin N := fun i => i.2.choose
  have hσ₀ : ∀ i, key (σ₀ i) = i.1 := fun i => i.2.choose_spec
  let lb : ι → Site N → L := fun i => lab i.1.1
  let fr : ι → Site N → Bool × Bool → ℝ := fun i => freq (lb i) (τ (σ₀ i))
  have hfr : ∀ i σ, key σ = i.1 → w σ = i.1.1 ∧ freq (lb i) (τ σ) = fr i := fun i σ h => by
    have h1 : w σ = i.1.1 := congrArg Prod.fst h
    have h2 : w (σ₀ i) = i.1.1 := congrArg Prod.fst (hσ₀ i)
    refine ⟨h1, freq_counts _ fun β a => ?_⟩
    have h3 : count σ = count (σ₀ i) :=
      (congrArg Prod.snd h).trans (congrArg Prod.snd (hσ₀ i)).symm
    have h4 := congrArg Fin.val (congrFun (congrFun h3 β) a)
    simp only [count, h1, h2] at h4
    exact h4
  let ν : ι → Site N → FiniteLaw 2 := fun i x =>
    lawOf (fr i x) (freq_nonneg _ _ x) (freq_sum _ _ x)
  have hνlab : ∀ i x y, lb i x = lb i y → ν i x = ν i y := fun i x y h => by
    have h1 : fr i x = fr i y := freq_label _ _ h
    simp only [ν]
    congr 1
  refine ⟨ι, inferInstance, fun i => Finset.univ.filter fun σ => key σ = i.1, ν, ?_, fun σ =>
    ⟨⟨key σ, σ, rfl⟩, by simp⟩, fun i => ⟨fun x s hs => lawOf_supp _ _ hs, fun σ hσ x => ?_,
      fun σ hσ s hs => ?_, fun u hu => ?_⟩⟩
  · -- the number of classes
    have h1 : Fintype.card ι ≤ Nat.card Key := by
      rw [← Nat.card_eq_fintype_card]
      exact Finite.card_subtype_le _
    have h2 : Nat.card Key = (Nat.card I + 1) ^ J * (N.n + 1) ^ (Nat.card L * 4) := card_key I L J N.n
    have h3 : Nat.card I = net.card ^ D := by
      rw [Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe, hD]
    have h4 : (net.card : ℝ) ≤ 2 * Real.exp (ρ * N.n) := by
      have : (net.card : ℝ) ≤ netS.card + netT.card := by exact_mod_cast Finset.card_union_le _ _
      linarith
    have h5 : (Fintype.card ι : ℝ) ≤ Nat.card Key := by exact_mod_cast h1
    refine h5.trans ?_
    rw [h2, h3]
    push_cast
    exact class_count hρ.le h4 hρ3 (hn₀ _ hlarge)
  · -- the spins lie in the support
    obtain ⟨-, h2⟩ := hfr i σ (Finset.mem_filter.1 hσ).2
    rw [hτ, mem_lawOf, ← h2]
    exact freq_pos _ _ x
  · -- the match
    obtain ⟨h1, h2⟩ := hfr i σ (Finset.mem_filter.1 hσ).2
    obtain ⟨a, rfl⟩ : ∃ a, pt a = s := ⟨tp s, pt_tp hs⟩
    set z : Site N → ℝ := fun x => (if τ σ x = a then 1 else 0) - fr i x a with hz
    have hz' : (fun x => (if spinVec N σ x = pt a then (1 : ℝ) else 0) - (ν i x).mass (pt a)) = z := by
      funext x
      have h3 : (spinVec N σ x = pt a) ↔ (τ σ x = a) := by
        rw [hτ]; exact ⟨fun h => pt_inj h, fun h => by rw [h]⟩
      simp only [z, h3, ν, lawOf_mass]
    have hzx : ∀ x, (if spinVec N σ x = pt a then (1 : ℝ) else 0) - (ν i x).mass (pt a) = z x :=
      fun x => congrFun hz' x
    have hbin : ∀ c : L → ℝ, ∑ x, c (lb i x) * z x = 0 := fun c => by
      have := bin_match (lb i) (τ σ) c a
      rw [h2] at this
      exact this
    have hz1 : ∀ x, |z x| ≤ 1 := fun x => by
      have h3 : fr i x a ≤ 1 := by
        rw [← freq_sum (lb i) (τ (σ₀ i)) x]
        exact Finset.single_le_sum (fun e _ => freq_nonneg (lb i) (τ (σ₀ i)) x e) (Finset.mem_univ a)
      have h4 : 0 ≤ fr i x a := freq_nonneg _ _ x a
      simp only [z]
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    -- the test of the refinement
    have htest : ∀ w₁ ∈ net, |∑ x, w₁ x * z x| ≤ ε / 2 * N.n := fun w₁ hw₁ => by
      have h3 := hw' σ (fun _ => ⟨w₁, hw₁⟩)
        (fun _ γ e => (γ (0, 0, 0)).1 * if e = a then 1 else 0) (fun _ γ e => by
          rw [abs_mul]
          refine le_trans (mul_le_one₀ (hG _ (γ (0, 0, 0)).2) (abs_nonneg _) ?_) hM
          split_ifs <;> simp)
      refine le_trans (le_of_eq (congrArg abs (Finset.sum_congr rfl fun x _ => ?_))) h3
      have h4 : freq (lab (w σ)) (τ σ) = fr i := by rw [h1]; exact h2
      rw [h4]
      simp only [g, z, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        mul_sub]
      ring
    refine ⟨fun j => ?_, ?_, ?_⟩
    · simp only [hzx]
      rw [Finset.sum_filter]
      refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) (hbin fun β => if β.1 = j then 1 else 0)
      have : (lb i x).1 = part x := rfl
      rw [this]
      split_ifs <;> simp
    · rw [hz']
      obtain ⟨w', hw', h3⟩ := hS (fun _ => 1 / (N.n : ℝ)) (fun _ => by positivity)
        (by simp [hn.ne']) (act N.S z) (act_bound N.isKernel hz1)
      have := match_kernel N.positive N.isKernel hz1 h3 (htest w' (Finset.mem_union_left _ hw'))
      rw [sqNorm, avg]
      linarith
    · rw [hz']
      obtain ⟨w', hw', h3⟩ := hT' (fun _ => 1 / (N.n : ℝ)) (fun _ => by positivity)
        (by simp [hn.ne']) (act T z) (act_bound hT hz1)
      have := match_kernel N.positive hT hz1 h3 (htest w' (Finset.mem_union_right _ hw'))
      rw [sqNorm, avg]
      linarith
  · -- the fields
    have huS : ∀ x, Steps r B (actS N u x) := actS_steps N hu
    have hcoord : ∀ c : Coord r, ∃ w' ∈ netS,
        ∑ x, 1 / (N.n : ℝ) * (actS N u x c.1 c.2.1 c.2.2 / B' - w' x) ^ 2 ≤ ρ := fun c => by
      obtain ⟨w', hw', h3⟩ := hS (fun _ => 1 / (N.n : ℝ)) (fun _ => by positivity)
        (by simp [hn.ne']) (fun y => u y c.1 c.2.1 c.2.2 / B') fun y => by
          rw [abs_div, abs_of_pos hB'0, div_le_one hB'0]
          have := (hu y).entry (Nat.lt_succ_iff.1 c.1.2) c.2.1 c.2.2
          linarith
      refine ⟨w', hw', le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) h3⟩
      congr 3
      simp only [actS, actM, act, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_div]
      exact Finset.sum_congr rfl fun y _ => by ring
    choose W hWm hW using hcoord
    let W' : I := fun c => ⟨W c, Finset.mem_union_left _ (hWm c)⟩
    choose Qn hQn hQn' using fun γ : V => exists_near B hB hρ fun c => (γ c).1
    have hH : ∀ (ν : FiniteLaw 2) (γ : V), ∃ h : Vec 2 → ℝ, (∀ s, |h s| ≤ M) ∧
        ((∀ s ∈ ν.supp, s ∈ spinPairs) → siteRec (uniform r) ν (Qn γ) h - ν.field h ≤
          -ν.stepValue (gridOf (uniform r) (Qn γ)) + ε) := fun ν γ => by
      by_cases hν : ∀ s ∈ ν.supp, s ∈ spinPairs
      · obtain ⟨h, h3, h4⟩ := hfield ν hν (Qn γ) (hQn γ)
        exact ⟨h, h3, fun _ => h4⟩
      · exact ⟨fun _ => 0, fun s => by simpa using le_trans zero_le_one hM, fun h => absurd h hν⟩
    choose H hHM hH' using hH
    refine ⟨fun x => Qn (g W' x), fun x => H (ν i x) (g W' x), fun x => hQn _, ?_,
      fun x => hH' _ _ fun s hs => lawOf_supp _ _ hs, fun σ hσ => ?_⟩
    · -- the distance of the paths
      let d : Site N → ℝ := fun x => dist2 B (actS N u x) fun c : Coord r => W c x
      have hd : ∑ x, d x ≤ D * ρ * N.n := by
        have h3 : ∑ x, d x = ∑ c : Coord r, ∑ x, (actS N u x c.1 c.2.1 c.2.2 / B' - W c x) ^ 2 :=
          Finset.sum_comm
        have h4 : ∀ c : Coord r,
            ∑ x, (actS N u x c.1 c.2.1 c.2.2 / B' - W c x) ^ 2 ≤ ρ * N.n := fun c => by
          have h5 := hW c
          rw [← Finset.mul_sum, one_div, inv_mul_le_iff₀ hn] at h5
          linarith
        rw [h3]
        refine (Finset.sum_le_sum fun c _ => h4 c).trans (le_of_eq ?_)
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hD]
        ring
      have h6 : ∀ x, ∑ j ∈ Finset.range (r + 1), frob (actS N u x j - Qn (g W' x) j) ^ 2 ≤
          2 * B' ^ 2 * (2 * d x + ρ) := fun x => by
        have h7 := frob_sum_le B hB (actS N u x) (Qn (g W' x)) fun c : Coord r => W c x
        have h8 := hQn' (g W' x) _ (huS x)
        have h9 : dist2 B (Qn (g W' x)) (fun c : Coord r => W c x) ≤ d x + ρ := h8
        refine h7.trans ?_
        have h10 : 0 ≤ 2 * B' ^ 2 := by positivity
        refine mul_le_mul_of_nonneg_left ?_ h10
        change d x + dist2 B (Qn (g W' x)) (fun c : Coord r => W c x) ≤ _
        linarith
      have h11 : (∑ x, ∑ j ∈ Finset.range (r + 1), frob (actS N u x j - Qn (g W' x) j)) ^ 2 ≤
          (ε * N.n) ^ 2 := by
        rw [← Finset.sum_product']
        refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ ×ˢ Finset.range (r + 1))).trans ?_
        rw [Finset.sum_product, Finset.card_product, Finset.card_univ, Fintype.card_fin,
          Finset.card_range]
        have h12 : ∑ x, ∑ j ∈ Finset.range (r + 1), frob (actS N u x j - Qn (g W' x) j) ^ 2 ≤
            2 * B' ^ 2 * ((2 * D + 1) * ρ * N.n) := by
          refine (Finset.sum_le_sum fun x _ => h6 x).trans ?_
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith
        calc (((N.n * (r + 1) : ℕ)) : ℝ) * _ ≤ ((N.n * (r + 1) : ℕ) : ℝ) *
              (2 * B' ^ 2 * ((2 * D + 1) * ρ * N.n)) := by gcongr
          _ = κ * ρ * (N.n : ℝ) ^ 2 := by rw [hκ]; push_cast; ring
          _ ≤ ε ^ 2 * (N.n : ℝ) ^ 2 := by gcongr
          _ = _ := by ring
      exact (abs_le_of_sq_le_sq' h11 (by positivity)).2
    · -- the test of the fields
      obtain ⟨h1, h2⟩ := hfr i σ (Finset.mem_filter.1 hσ).2
      let hh : L → V → Bool × Bool → ℝ := fun β γ e =>
        if h : ∃ x, lb i x = β then H (ν i h.choose) γ (pt e) else 0
      have hhx : ∀ x γ e, hh (lb i x) γ e = H (ν i x) γ (pt e) := fun x γ e => by
        have h3 : ∃ y, lb i y = lb i x := ⟨x, rfl⟩
        simp only [hh, h3, dif_pos]
        rw [hνlab i _ x h3.choose_spec]
      have h3 := hw' σ W' hh fun β γ e => by
        simp only [hh]
        split_ifs
        · exact hHM _ _ _
        · simpa using le_trans zero_le_one hM
      have h4 : lab (w σ) = lb i := by rw [h1]
      rw [h4, h2] at h3
      simp only [hhx] at h3
      have h5 : ∀ x, (ν i x).field (H (ν i x) (g W' x)) =
          ∑ e, fr i x e * H (ν i x) (g W' x) (pt e) := fun x => lawOf_field _ _ _
      have h6 := (abs_le.1 h3).1
      rw [Finset.sum_sub_distrib] at h6
      simp only [h5, hτ]
      have h7 : ε / 2 * (N.n : ℝ) ≤ ε * N.n := by nlinarith
      linarith

end SpinGlass.Aff
