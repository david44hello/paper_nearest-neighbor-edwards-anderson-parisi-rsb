-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.AffGrid
public import SpinGlass.Proofs.AffStart
public import SpinGlass.Proofs.AffPress
public import SpinGlass.Proofs.AffPath

/-! Proposition 4.1 for two Ising spins with counting measure, in the form with paths on
the unit interval and for the ordinary pressure. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass

/-- The grid of the uniform cascade. -/
abbrev gridOf' (r : ℕ) (q : ℕ → Mat 2) : Grid 2 := Aff.gridOf (Aff.uniform r) q

open Classical in
/-- The affine pressure bound, Proposition 4.1 of the paper for two Ising spins at each site, the
counting measure and the ordinary pressure. This is the case which Section 5 uses. For every
tolerance `ε` there is a bound `b` on the entries below which the following holds, uniformly in the
system, in one more kernel `T` and in a given partition into `m` parts. The pairs are covered by at
most `exp (ε n)` classes. A class specifies a spin law `ν x` at each site, which is matched on the
parts of the given partition exactly and under `S` and `T` up to `ε`. The pressure on every nonempty
subset of the class has the affine upper bound, for all increasing slopes `p` with values between
`0` and `P I`. Here `P > 0` and `B ≥ β²/4 (2 + P)` are fixed before `b`. In the bound `u x` is any
lower bound of the infimum of `ψ_{ν x}(q) - [p x, q]` over the step paths below `B I`. -/
theorem affine_bound (C : Cited) {β : ℝ} (hβ : 0 < β) {P B : ℝ} (hP : 0 < P)
    (hB : β ^ 2 / 4 * (2 + P) ≤ B) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ N : Network, (∀ x y, N.S x y ≤ b) →
      ∀ T : Site N → Site N → ℝ, IsKernel T → (∀ x y, T x y ≤ b) → ∀ part : Site N → Fin m,
      ∃ (ι : Type) (_ : Fintype ι) (cls : ι → Finset (Fin 2 → Spin N))
        (ν : ι → Site N → FiniteLaw 2),
        (Fintype.card ι : ℝ) ≤ Real.exp (ε * N.n) ∧ (∀ σ, ∃ i, σ ∈ cls i) ∧
        ∀ i, (∀ x, ∀ s ∈ (ν i x).supp, s ∈ spinPairs) ∧
          (∀ σ ∈ cls i, ∀ s ∈ spinPairs,
            (∀ j, ∑ x ∈ Finset.univ.filter (fun x => part x = j),
              ((if spinVec N σ x = s then 1 else 0) - (ν i x).mass s) = 0) ∧
            sqNorm N (act N.S fun x => (if spinVec N σ x = s then 1 else 0) - (ν i x).mass s) ≤ ε ∧
            sqNorm N (act T fun x => (if spinVec N σ x = s then 1 else 0) - (ν i x).mass s) ≤ ε) ∧
          ∀ A ⊆ cls i, A.Nonempty → ∀ p : Site N → Path 2, (∀ x, PathBox P (p x)) →
            ∀ u : Site N → ℝ,
              (∀ x (l : Grid 2), GridBox B l → u x ≤ (ν i x).stepValue l - pair (p x) l.path) →
              pressureOn β N A ≤ β ^ 2 / 4 * (matForm N (fun x => (ν i x).second) - pathForm N p) -
                avg N u + ε := by
  classical
  have hP0 := hP.le
  have hB0 : 0 ≤ B := le_trans (by positivity) hB
  -- the constants
  obtain ⟨r, hr, hr2⟩ : ∃ r : ℕ, 1 ≤ r ∧
      (8 * β ^ 2 + β ^ 2 / 4 * (10 * P ^ 2)) / Real.sqrt ((r : ℝ) + 1) ≤ ε / 4 := by
    set K := 8 * β ^ 2 + β ^ 2 / 4 * (10 * P ^ 2) with hK
    have hK0 : 0 ≤ K := by positivity
    obtain ⟨r, hr⟩ := exists_nat_ge ((4 * K / ε) ^ 2 + 1)
    have h1 : (1 : ℝ) ≤ r := le_trans (by nlinarith [sq_nonneg (4 * K / ε)]) hr
    refine ⟨r, by exact_mod_cast h1, ?_⟩
    have h2 : 4 * K / ε ≤ Real.sqrt ((r : ℝ) + 1) :=
      Real.le_sqrt_of_sq_le (by linarith)
    have h3 : 0 < Real.sqrt ((r : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    rw [div_le_iff₀ h3]
    rw [div_le_iff₀ hε] at h2
    linarith
  set η := min ε (min (ε / 160) ((ε / (64 * β ^ 2)) ^ 2)) with hη
  have hη0 : 0 < η := lt_min hε (lt_min (by positivity) (by positivity))
  have hη1 : η ≤ ε := min_le_left _ _
  have hη2 : 20 * η ≤ ε / 8 := by
    have := (min_le_right ε (min (ε / 160) ((ε / (64 * β ^ 2)) ^ 2))).trans (min_le_left _ _)
    linarith
  have hη3 : β ^ 2 / 4 * (32 * Real.sqrt η) ≤ ε / 8 := by
    have h1 : Real.sqrt η ≤ ε / (64 * β ^ 2) := by
      rw [Real.sqrt_le_left (by positivity)]
      exact (min_le_right _ _).trans (min_le_right _ _)
    calc β ^ 2 / 4 * (32 * Real.sqrt η) ≤ β ^ 2 / 4 * (32 * (ε / (64 * β ^ 2))) := by gcongr
      _ = ε / 8 := by field_simp; norm_num
  obtain ⟨b₁, hb₁, hgrid⟩ := Aff.grid_comparison C.cascadeRecursion hβ hP0 hB hr
    (show 0 < ε / 8 by positivity)
  obtain ⟨b₂, hb₂, hclass⟩ := Aff.exists_classes hr hB0 m hη0
  refine ⟨min b₁ b₂, lt_min hb₁ hb₂, fun N hS T hT hTb part => ?_⟩
  have hn : (0 : ℝ) < N.n := by exact_mod_cast N.positive
  obtain ⟨ι, hι, cls, ν, hcard, hcov, hcls⟩ := hclass N (fun x y => (hS x y).trans (min_le_right _ _))
    T hT (fun x y => (hTb x y).trans (min_le_right _ _)) part
  refine ⟨ι, hι, cls, ν, hcard.trans (Real.exp_le_exp.mpr (by nlinarith)), hcov, fun i => ?_⟩
  obtain ⟨hsupp, hmem, hmatch, hfield⟩ := hcls i
  refine ⟨hsupp, fun σ hσ s hs => ?_, fun A hA hne p hp lo hlo => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hmatch σ hσ s hs
    refine ⟨fun j => ?_, ?_, ?_⟩
    · convert h1 j
    · refine le_trans (le_of_eq ?_) (h2.trans hη1)
      congr 1
    · refine le_trans (le_of_eq ?_) (h3.trans hη1)
      congr 1
  -- the pressure of a subset
  have : NeZero A.card := ⟨(Finset.card_pos.mpr hne).ne'⟩
  have hv : ∀ i x, Aff.states N A i x ∈ spinPairs := Aff.states_mem N A
  have hvm : ∀ j, (A.equivFin.symm j : Fin 2 → Spin N) ∈ cls i := fun j =>
    hA (A.equivFin.symm j).2
  obtain ⟨a, ha, hpair, hform⟩ := Aff.path_average N hr hP0 hp
  obtain ⟨u, hu, hcomp⟩ := hgrid N (fun x y => (hS x y).trans (min_le_left _ _)) A.card (Aff.states N A) hv a ha
  obtain ⟨q, h, hq, hclose, hrec, hlow⟩ := hfield u hu
  have hSu := Aff.actS_steps N hu
  -- the free energy at time zero
  have hzero : Aff.netQ N β (Aff.states N A) 0 u =
      fun m => Aff.siteKer N (Aff.states N A) fun x => Aff.actS N u x (m + 1) - Aff.actS N u x m := by
    funext m
    simp [Aff.netQ]
  have h1 : (Aff.Phi (Aff.uniform r) fun m => Aff.siteKer N (Aff.states N A) fun x =>
        Aff.actS N u x (m + 1) - Aff.actS N u x m) -
      (Aff.Phi (Aff.uniform r) fun m => Aff.siteKer N (Aff.states N A) fun x =>
        q x (m + 1) - q x m) ≤
      16 * ∑ x, ∑ j ∈ Finset.range (r + 1), frob (Aff.actS N u x j - q x j) :=
    (abs_le.mp (Aff.site_lipschitz N (Aff.uniform r) hv hSu hq)).2
  have h2 := Aff.init_bound C.cascadeRecursion N (Aff.uniform r) hr (Aff.states_injective N A) hq
    (ν i) (fun j x => hmem _ (hvm j) x) h (a := ∑ x, (ν i x).field (h x) - η * N.n)
    fun j => hlow _ (hvm j)
  have h3 : ∑ x, Aff.siteRec (Aff.uniform r) (ν i x) (q x) (h x) ≤
      ∑ x, (ν i x).field (h x) - ∑ x, (ν i x).stepValue (gridOf' r (q x)) + η * N.n := by
    have := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hrec x
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  have h4 : ∑ x, (ν i x).stepValue (gridOf' r (Aff.actS N u x)) ≤
      ∑ x, (ν i x).stepValue (gridOf' r (q x)) + 2 * (η * N.n) := by
    have h5 : ∀ x, (ν i x).stepValue (gridOf' r (Aff.actS N u x)) ≤
        (ν i x).stepValue (gridOf' r (q x)) +
          2 * ∑ j ∈ Finset.range (r + 1), frob (Aff.actS N u x j - q x j) := fun x => by
      have h7 : (ν i x).stepValue (gridOf' r (Aff.actS N u x)) -
          (ν i x).stepValue (gridOf' r (q x)) ≤
            2 * ∑ j ∈ Finset.range (r + 1), frob (Aff.actS N u x j - q x j) :=
        (abs_le.mp (Aff.stepValue_lipschitz (Aff.uniform r) (hsupp x) (hSu x) (hq x))).2
      linarith
    refine (Finset.sum_le_sum fun x _ => h5 x).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  have h6 : ∑ x, lo x + N.n * Aff.stepForm N (Aff.uniform r) a u ≤
      ∑ x, (ν i x).stepValue (gridOf' r (Aff.actS N u x)) := by
    have h7 : N.n * Aff.stepForm N (Aff.uniform r) a u =
        ∑ x, Aff.stepPair (Aff.uniform r) (a x) (Aff.actS N u x) := by
      rw [Aff.stepForm, avg, mul_div_cancel₀ _ hn.ne']
    rw [h7, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have h8 := hlo x _ (Aff.gridOf_box (Aff.uniform r) (hSu x))
    rw [hpair B _ (hSu x) x] at h8
    exact le_sub_iff_add_le.mp h8
  have h9 : N.n * avg N lo = ∑ x, lo x := by rw [avg, mul_div_cancel₀ _ hn.ne']
  -- the pressure
  have h10 := Aff.pressure_le C.cascadeRecursion β N (Aff.uniform r) hr A
    (Aff.self_form β N A hsupp (η := η) fun σ hσ s hs => by
      refine le_trans (le_of_eq ?_) (hmatch σ (hA hσ) s hs).2.1
      congr 1)
  rw [hzero] at hcomp
  have h11 : N.n * pressureOn β N A ≤ N.n * (β ^ 2 / 4 * (matForm N (fun x => (ν i x).second) -
      pathForm N p) - avg N lo + ε) := by
    have hw : 0 < Real.sqrt ((r : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have e1 : (8 * β ^ 2 + β ^ 2 / 4 * (10 * P ^ 2)) / Real.sqrt ((r : ℝ) + 1) =
        8 * β ^ 2 / Real.sqrt ((r : ℝ) + 1) +
          β ^ 2 / 4 * (10 * P ^ 2 / Real.sqrt ((r : ℝ) + 1)) := by ring
    have e2 := mul_le_mul_of_nonneg_left hform (by positivity : 0 ≤ β ^ 2 / 4)
    have e3 : N.n * (β ^ 2 / 4 * pathForm N p) ≤ N.n * (β ^ 2 / 4 *
        (Aff.stepForm N (Aff.uniform r) a a + 10 * P ^ 2 / Real.sqrt ((r : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left e2 hn.le
    have e4 : N.n * ((8 * β ^ 2 + β ^ 2 / 4 * (10 * P ^ 2)) / Real.sqrt ((r : ℝ) + 1)) ≤
        N.n * (ε / 4) := mul_le_mul_of_nonneg_left hr2 hn.le
    have e5 : N.n * (20 * η) ≤ N.n * (ε / 8) := mul_le_mul_of_nonneg_left hη2 hn.le
    have e6 : N.n * (β ^ 2 / 4 * (32 * Real.sqrt η)) ≤ N.n * (ε / 8) :=
      mul_le_mul_of_nonneg_left hη3 hn.le
    have e7 : 0 ≤ N.n * ε := by positivity
    rw [e1] at e4
    have e8 : N.n * (β ^ 2 / 4 * (matForm N (fun x => (ν i x).second) - pathForm N p) -
        avg N lo + ε) = N.n * (β ^ 2 / 4 * matForm N (fun x => (ν i x).second)) -
          N.n * (β ^ 2 / 4 * pathForm N p) - N.n * avg N lo + N.n * ε := by ring
    rw [e8, h9]
    simp only [mul_add] at e3 e4 h10 hcomp ⊢
    linarith
  exact le_of_mul_le_mul_left h11 hn

end SpinGlass
