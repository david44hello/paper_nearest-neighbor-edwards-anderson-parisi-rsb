-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.RecDefs

/-! The log densities of the increments: smoothness, prefixes and the Hessian. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass.Tower
variable {k : ℕ} {ν : FiniteLaw k} {L : ℕ} (W : Tower ν L)

private lemma mild_sub {ι : Type} [Fintype ι] [DecidableEq ι] {U : Finset ι}
    {f g : (ι → ℝ) → ℝ} (hf : Mild U f) (hg : Mild U g) :
    Mild U (fun y => f y - g y) := by
  have h : (fun y => f y - g y) = fun y => f y + (-1 : ℝ) * g y := by
    ext y; ring
  rw [h]
  exact hf.add (hg.const_mul (-1))

private lemma pd_const {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (α : ι) (y : ι → ℝ) : pd α (fun _ : ι → ℝ => c) y = 0 := by
  simp [pd, (hasFDerivAt_const c y).fderiv]

private lemma pd_const_mul {ι : Type} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (c : ℝ) (α : ι) (y : ι → ℝ) :
    pd α (fun x => c * f x) y = c * pd α f y := by
  rw [pd_mul contDiff_const hf, pd_const, zero_mul, zero_add]

private lemma pd_sub {ι : Type} [Fintype ι] [DecidableEq ι]
    {f g : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (α : ι) (y : ι → ℝ) :
    pd α (fun x => f x - g x) y = pd α f y - pd α g y := by
  have h : (fun x => f x - g x) = fun x => f x + (-1 : ℝ) * g x := by
    ext x; ring
  rw [h, pd_add hf (contDiff_const.mul hg), pd_const_mul hg]
  ring

private lemma contDiff_finset_sum {ι σ : Type} [Fintype ι]
    (s : Finset σ) {F : σ → (ι → ℝ) → ℝ} (hF : ∀ i ∈ s, ContDiff ℝ 1 (F i)) :
    ContDiff ℝ 1 (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact contDiff_const
  | @insert a s ha ih =>
    have h_eq : (fun x => ∑ i ∈ insert a s, F i x) = fun x => F a x + ∑ i ∈ s, F i x := by
      ext x; exact Finset.sum_insert ha
    rw [h_eq]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private lemma pd_finset_sum {ι σ : Type} [Fintype ι] [DecidableEq ι]
    (s : Finset σ) {F : σ → (ι → ℝ) → ℝ} (hF : ∀ i ∈ s, ContDiff ℝ 1 (F i))
    (α : ι) (y : ι → ℝ) :
    pd α (fun x => ∑ i ∈ s, F i x) y = ∑ i ∈ s, pd α (F i) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact pd_const 0 α y
  | @insert a s ha ih =>
    have h_eq : (fun x => ∑ i ∈ insert a s, F i x) = fun x => F a x + ∑ i ∈ s, F i x := by
      ext x; exact Finset.sum_insert ha
    have hsub : ∀ i ∈ s, ContDiff ℝ 1 (F i) := fun i hi => hF i (Finset.mem_insert_of_mem hi)
    rw [h_eq, pd_add (hF a (Finset.mem_insert_self a s)) (contDiff_finset_sum s hsub),
      ih hsub, Finset.sum_insert ha]

private lemma sum_by_parts (a φ : ℕ → ℝ) (c₀ : ℝ) :
    ∀ j : ℕ, (∀ m ≤ j, a m ≠ 0) →
      ∑ i ∈ Finset.range j, ((a i)⁻¹ - (a (i + 1))⁻¹) *
        (a i * φ i - ∑ l ∈ Finset.range i, (a (l + 1) - a l) * φ l - a 0 * c₀) =
      (a j)⁻¹ * ∑ l ∈ Finset.range j, (a (l + 1) - a l) * φ l -
        a 0 * ((a 0)⁻¹ - (a j)⁻¹) * c₀
  | 0, _ => by simp
  | j + 1, ha => by
    have hj : a j ≠ 0 := ha j (Nat.le_succ j)
    have hj1 : a (j + 1) ≠ 0 := ha (j + 1) le_rfl
    have ih := sum_by_parts a φ c₀ j (fun m hm => ha m (hm.trans (Nat.le_succ j)))
    have h1 : ((a j)⁻¹ - (a (j + 1))⁻¹) * a j = (a (j + 1))⁻¹ * (a (j + 1) - a j) := by
      rw [sub_mul, inv_mul_cancel₀ hj, mul_sub, inv_mul_cancel₀ hj1]
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    calc
      (a j)⁻¹ * ∑ l ∈ Finset.range j, (a (l + 1) - a l) * φ l -
            a 0 * ((a 0)⁻¹ - (a j)⁻¹) * c₀ +
          ((a j)⁻¹ - (a (j + 1))⁻¹) *
            (a j * φ j - ∑ l ∈ Finset.range j, (a (l + 1) - a l) * φ l - a 0 * c₀)
        = (a (j + 1))⁻¹ * ∑ l ∈ Finset.range j, (a (l + 1) - a l) * φ l +
            (((a j)⁻¹ - (a (j + 1))⁻¹) * a j) * φ j -
            a 0 * ((a 0)⁻¹ - (a (j + 1))⁻¹) * c₀ := by ring
      _ = (a (j + 1))⁻¹ * (∑ l ∈ Finset.range j, (a (l + 1) - a l) * φ l +
            (a (j + 1) - a j) * φ j) -
            a 0 * ((a 0)⁻¹ - (a (j + 1))⁻¹) * c₀ := by rw [h1]; ring

private lemma a_pos {m : ℕ} (hm : m ≤ L) : 0 < W.a m := by
  induction m with
  | zero => exact W.times.pos
  | succ m ih => exact (ih (Nat.le_of_succ_le hm)).trans (W.times.inc m hm)

private def smat (m : ℕ) (α : Fin L × Fin k) (i : Fin k) : ℝ :=
  if (α.1 : ℕ) < m then W.B α.1 i α.2 else 0

private lemma S_eq_affine (m : ℕ) (y : Fin L × Fin k → ℝ) :
    W.S m y = affine (W.smat m) 0 y := by
  ext i
  simp only [Tower.S, affine, smat, Pi.zero_apply, zero_add]
  refine Finset.sum_congr rfl fun α _ => ?_
  split_ifs <;> ring

private lemma S_apply_eq_sum_smat (m : ℕ) (x : Fin L × Fin k → ℝ) (p : Fin k) :
    W.S m x p = ∑ α, W.smat m α p * x α := by
  rw [W.S_eq_affine]
  simp [affine]

private lemma S_coord_mild (m : ℕ) (i : Fin k) :
    Mild (∅ : Finset (Fin L × Fin k)) (fun y => W.S m y i) := by
  unfold Tower.S
  refine Mild.sum Finset.univ fun α _ => ?_
  by_cases h : (α.1 : ℕ) < m
  · simp only [if_pos h]
    exact (mild_coord α).const_mul (W.B α.1 i α.2)
  · simp only [if_neg h]
    exact mild_const 0

private lemma phi_mild {l : ℕ} (hl : l < L) :
    Mild (∅ : Finset (Fin L × Fin k)) (fun y => W.F (l + 1) (W.S (l + 1) y)) :=
  (W.bound (l + 1) hl).mild.comp (W.S_coord_mild (l + 1))

private lemma S_prefix {m i : ℕ} (hm : m ≤ i + 1) (y z : Fin L × Fin k → ℝ)
    (h : ∀ α, (α.1 : ℕ) ≤ i → y α = z α) : W.S m y = W.S m z := by
  ext j
  simp only [Tower.S]
  refine Finset.sum_congr rfl fun α _ => ?_
  split_ifs with hα
  · rw [h α (by omega)]
  · rfl

private lemma sum_S_L (s : ν.supp) (y : Fin L × Fin k → ℝ) :
    ∑ i, (s : Vec k) i * W.S L y i = ∑ α, (∑ i, (s : Vec k) i * W.B α.1 i α.2) * y α := by
  have hS : ∀ i, W.S L y i = ∑ α : Fin L × Fin k, W.B α.1 i α.2 * y α := fun i => by
    simp only [Tower.S]
    refine Finset.sum_congr rfl fun α _ => if_pos α.1.isLt
  simp_rw [hS, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma pd_phi {l : ℕ} (hl : l < L) (β : Fin L × Fin k) (y : Fin L × Fin k → ℝ) :
    pd β (fun y => W.F (l + 1) (W.S (l + 1) y)) y =
      ∑ q : Fin k, W.smat (l + 1) β q * pd q (W.F (l + 1)) (W.S (l + 1) y) := by
  have hS : (fun y => W.F (l + 1) (W.S (l + 1) y)) =
      fun y => W.F (l + 1) (affine (W.smat (l + 1)) 0 y) := by
    ext y; rw [W.S_eq_affine]
  rw [hS, pd_comp_affine ((W.bound (l + 1) hl).mild.contDiff 1)]
  simp only [← W.S_eq_affine]

private lemma pd_pd_phi {l : ℕ} (hl : l < L) (α β : Fin L × Fin k) (y : Fin L × Fin k → ℝ) :
    pd α (pd β (fun y => W.F (l + 1) (W.S (l + 1) y))) y =
      ∑ q : Fin k, ∑ p : Fin k,
        W.smat (l + 1) β q * (W.smat (l + 1) α p * pd p (pd q (W.F (l + 1))) (W.S (l + 1) y)) := by
  have h1 : pd β (fun y => W.F (l + 1) (W.S (l + 1) y)) =
      fun y => ∑ q : Fin k, W.smat (l + 1) β q * pd q (W.F (l + 1)) (W.S (l + 1) y) :=
    funext (W.pd_phi hl β)
  have hcd : ∀ q : Fin k,
      ContDiff ℝ 1 (fun y => pd q (W.F (l + 1)) (W.S (l + 1) y)) := fun q =>
    (((W.bound (l + 1) hl).mild.2 q).mild.comp (W.S_coord_mild (l + 1))).contDiff 1
  have hterm : ∀ q ∈ (Finset.univ : Finset (Fin k)),
      ContDiff ℝ 1 (fun y => W.smat (l + 1) β q * pd q (W.F (l + 1)) (W.S (l + 1) y)) :=
    fun q _ => contDiff_const.mul (hcd q)
  rw [h1, pd_finset_sum Finset.univ hterm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [pd_const_mul (hcd q)]
  have hS : (fun y => pd q (W.F (l + 1)) (W.S (l + 1) y)) =
      fun y => pd q (W.F (l + 1)) (affine (W.smat (l + 1)) 0 y) := by
    ext y; rw [W.S_eq_affine]
  rw [hS, pd_comp_affine (((W.bound (l + 1) hl).mild.2 q).contDiff 1)]
  simp only [← W.S_eq_affine, Finset.mul_sum]

private lemma hess_phi {l : ℕ} (hl : l < L) (y x : Fin L × Fin k → ℝ) :
    ∑ α, ∑ β, x α * x β * pd α (pd β (fun y => W.F (l + 1) (W.S (l + 1) y))) y =
      hessForm (W.F (l + 1)) (W.S (l + 1) x) (W.S (l + 1) y) := by
  let H : Fin k → Fin k → ℝ := fun p q => pd p (pd q (W.F (l + 1))) (W.S (l + 1) y)
  have h1 : ∀ α β, x α * x β * pd α (pd β (fun y => W.F (l + 1) (W.S (l + 1) y))) y =
      ∑ p : Fin k, ∑ q : Fin k,
        (W.smat (l + 1) α p * x α) * (W.smat (l + 1) β q * x β) * H p q := fun α β => by
    rw [W.pd_pd_phi hl α β y, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  calc
    ∑ α, ∑ β, x α * x β * pd α (pd β (fun y => W.F (l + 1) (W.S (l + 1) y))) y
      = ∑ α, ∑ β, ∑ p : Fin k, ∑ q : Fin k,
          (W.smat (l + 1) α p * x α) * (W.smat (l + 1) β q * x β) * H p q := by
        simp_rw [h1]
    _ = ∑ α, ∑ p : Fin k, ∑ β, ∑ q : Fin k,
          (W.smat (l + 1) α p * x α) * (W.smat (l + 1) β q * x β) * H p q := by
        refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
    _ = ∑ p : Fin k, ∑ α, ∑ β, ∑ q : Fin k,
          (W.smat (l + 1) α p * x α) * (W.smat (l + 1) β q * x β) * H p q := Finset.sum_comm
    _ = ∑ p : Fin k, ∑ α, ∑ q : Fin k, ∑ β,
          (W.smat (l + 1) α p * x α) * (W.smat (l + 1) β q * x β) * H p q := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun α _ => Finset.sum_comm
    _ = ∑ p : Fin k, ∑ q : Fin k, ∑ α, ∑ β,
          (W.smat (l + 1) α p * x α) * (W.smat (l + 1) β q * x β) * H p q := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = hessForm (W.F (l + 1)) (W.S (l + 1) x) (W.S (l + 1) y) := by
        unfold hessForm
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        rw [W.S_apply_eq_sum_smat (l + 1) x p, W.S_apply_eq_sum_smat (l + 1) x q,
          Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]

private lemma pd_g {i : ℕ} (hi : i < L) (β : Fin L × Fin k) (y : Fin L × Fin k → ℝ) :
    pd β (W.g i) y = W.a i * pd β (fun y => W.F (i + 1) (W.S (i + 1) y)) y -
      ∑ l ∈ Finset.range i, (W.a (l + 1) - W.a l) *
        pd β (fun y => W.F (l + 1) (W.S (l + 1) y)) y := by
  have hphi : ∀ l ≤ i, ContDiff ℝ 1 (fun y => W.F (l + 1) (W.S (l + 1) y)) := fun l hl =>
    (W.phi_mild (lt_of_le_of_lt hl hi)).contDiff 1
  have hterm : ∀ l ∈ Finset.range i,
      ContDiff ℝ 1 (fun y => (W.a (l + 1) - W.a l) * W.F (l + 1) (W.S (l + 1) y)) :=
    fun l hl => contDiff_const.mul (hphi l (Nat.le_of_lt (Finset.mem_range.mp hl)))
  have hsum_cd : ContDiff ℝ 1 (fun y => ∑ l ∈ Finset.range i,
      (W.a (l + 1) - W.a l) * W.F (l + 1) (W.S (l + 1) y)) :=
    contDiff_finset_sum (Finset.range i) hterm
  have hlead_cd : ContDiff ℝ 1 (fun y => W.a i * W.F (i + 1) (W.S (i + 1) y)) :=
    contDiff_const.mul (hphi i le_rfl)
  have hconst : ContDiff ℝ 1 (fun _ : Fin L × Fin k → ℝ => W.a 0 * W.F 0 0) := contDiff_const
  unfold Tower.g
  rw [pd_sub (hlead_cd.sub hsum_cd) hconst, pd_const, sub_zero,
    pd_sub hlead_cd hsum_cd, pd_const_mul (hphi i le_rfl),
    pd_finset_sum (Finset.range i) hterm]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  exact pd_const_mul (hphi l (Nat.le_of_lt (Finset.mem_range.mp hl))) _ β y

private lemma pd_pd_g {i : ℕ} (hi : i < L) (α β : Fin L × Fin k) (y : Fin L × Fin k → ℝ) :
    pd α (pd β (W.g i)) y = W.a i * pd α (pd β (fun y => W.F (i + 1) (W.S (i + 1) y))) y -
      ∑ l ∈ Finset.range i, (W.a (l + 1) - W.a l) *
        pd α (pd β (fun y => W.F (l + 1) (W.S (l + 1) y))) y := by
  have h1 : pd β (W.g i) = fun y => W.a i * pd β (fun y => W.F (i + 1) (W.S (i + 1) y)) y -
      ∑ l ∈ Finset.range i, (W.a (l + 1) - W.a l) *
        pd β (fun y => W.F (l + 1) (W.S (l + 1) y)) y :=
    funext (W.pd_g hi β)
  have hphi : ∀ l ≤ i, ContDiff ℝ 1 (pd β (fun y => W.F (l + 1) (W.S (l + 1) y))) := fun l hl =>
    ((W.phi_mild (lt_of_le_of_lt hl hi)).2 β).contDiff 1
  have hterm : ∀ l ∈ Finset.range i,
      ContDiff ℝ 1 (fun y => (W.a (l + 1) - W.a l) *
        pd β (fun y => W.F (l + 1) (W.S (l + 1) y)) y) :=
    fun l hl => contDiff_const.mul (hphi l (Nat.le_of_lt (Finset.mem_range.mp hl)))
  have hsum_cd : ContDiff ℝ 1 (fun y => ∑ l ∈ Finset.range i,
      (W.a (l + 1) - W.a l) * pd β (fun y => W.F (l + 1) (W.S (l + 1) y)) y) :=
    contDiff_finset_sum (Finset.range i) hterm
  have hlead_cd : ContDiff ℝ 1 (fun y => W.a i *
      pd β (fun y => W.F (i + 1) (W.S (i + 1) y)) y) :=
    contDiff_const.mul (hphi i le_rfl)
  rw [h1, pd_sub hlead_cd hsum_cd, pd_const_mul (hphi i le_rfl),
    pd_finset_sum (Finset.range i) hterm]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  exact pd_const_mul (hphi l (Nat.le_of_lt (Finset.mem_range.mp hl))) _ α y

private lemma hess_g {i : ℕ} (hi : i < L) (y x : Fin L × Fin k → ℝ) :
    ∑ α, ∑ β, x α * x β * pd α (pd β (W.g i)) y =
      W.a i * hessForm (W.F (i + 1)) (W.S (i + 1) x) (W.S (i + 1) y) -
        ∑ l ∈ Finset.range i, (W.a (l + 1) - W.a l) *
          hessForm (W.F (l + 1)) (W.S (l + 1) x) (W.S (l + 1) y) := by
  simp_rw [W.pd_pd_g hi, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · calc
      ∑ α, ∑ β, x α * x β * (W.a i * pd α (pd β (fun y => W.F (i + 1) (W.S (i + 1) y))) y)
        = W.a i * ∑ α, ∑ β, x α * x β * pd α (pd β (fun y => W.F (i + 1) (W.S (i + 1) y))) y := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ => ?_
          ring
      _ = W.a i * hessForm (W.F (i + 1)) (W.S (i + 1) x) (W.S (i + 1) y) := by
          rw [W.hess_phi hi y x]
  · calc
      ∑ α, ∑ β, x α * x β * ∑ l ∈ Finset.range i, (W.a (l + 1) - W.a l) *
          pd α (pd β (fun y => W.F (l + 1) (W.S (l + 1) y))) y
        = ∑ α, ∑ β, ∑ l ∈ Finset.range i, (W.a (l + 1) - W.a l) *
            (x α * x β * pd α (pd β (fun y => W.F (l + 1) (W.S (l + 1) y))) y) := by
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          ring
      _ = ∑ α, ∑ l ∈ Finset.range i, ∑ β, (W.a (l + 1) - W.a l) *
            (x α * x β * pd α (pd β (fun y => W.F (l + 1) (W.S (l + 1) y))) y) := by
          refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
      _ = ∑ l ∈ Finset.range i, ∑ α, ∑ β, (W.a (l + 1) - W.a l) *
            (x α * x β * pd α (pd β (fun y => W.F (l + 1) (W.S (l + 1) y))) y) := Finset.sum_comm
      _ = ∑ l ∈ Finset.range i, (W.a (l + 1) - W.a l) *
            hessForm (W.F (l + 1)) (W.S (l + 1) x) (W.S (l + 1) y) := by
          refine Finset.sum_congr rfl fun l hl => ?_
          rw [← W.hess_phi ((Finset.mem_range.mp hl).trans hi) y x, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum]

theorem g_mild {i : ℕ} (hi : i < L) : Mild ∅ (W.g i) := by
  unfold Tower.g
  refine mild_sub (mild_sub ?_ ?_) (mild_const _)
  · exact (W.phi_mild hi).const_mul (W.a i)
  · refine Mild.sum (Finset.range i) fun l hl => ?_
    exact (W.phi_mild ((Finset.mem_range.mp hl).trans hi)).const_mul (W.a (l + 1) - W.a l)

theorem g_prefix {i : ℕ} (hi : i < L) (y z : Fin L × Fin k → ℝ)
    (h : ∀ α, (α.1 : ℕ) ≤ i → y α = z α) : W.g i y = W.g i z := by
  have hsum : ∑ l ∈ Finset.range i, (W.a (l + 1) - W.a l) * W.F (l + 1) (W.S (l + 1) y) =
      ∑ l ∈ Finset.range i, (W.a (l + 1) - W.a l) * W.F (l + 1) (W.S (l + 1) z) := by
    refine Finset.sum_congr rfl fun l hl => ?_
    have hli : l < i := Finset.mem_range.mp hl
    rw [W.S_prefix (by omega) y z h]
  simp only [Tower.g, W.S_prefix le_rfl y z h, hsum]

theorem J_split (s : ν.supp) (y : Fin L × Fin k → ℝ) :
    W.J s y = (W.h s - W.F 0 0) + ∑ α, (∑ i, (s : Vec k) i * W.B α.1 i α.2) * y α -
      ∑ i ∈ Finset.range L, ((W.a i)⁻¹ - (W.a (i + 1))⁻¹) * W.g i y := by
  have hsum := sum_by_parts W.a (fun l => W.F (l + 1) (W.S (l + 1) y)) (W.F 0 0) L
    (fun m hm => (W.a_pos hm).ne')
  have h0 : W.a 0 * (W.a 0)⁻¹ = 1 := mul_inv_cancel₀ (W.a_pos (Nat.zero_le L)).ne'
  simp only [Tower.J, Tower.g]
  rw [W.sum_S_L s y, hsum, W.times.top, inv_one, one_mul]
  calc
    W.h s + ∑ α, (∑ i, (s : Vec k) i * W.B α.1 i α.2) * y α -
        ∑ l ∈ Finset.range L, (W.a (l + 1) - W.a l) * W.F (l + 1) (W.S (l + 1) y) -
        W.a 0 * W.F 0 0
      = (W.h s - W.a 0 * (W.a 0)⁻¹ * W.F 0 0) +
          ∑ α, (∑ i, (s : Vec k) i * W.B α.1 i α.2) * y α -
          (∑ l ∈ Finset.range L, (W.a (l + 1) - W.a l) * W.F (l + 1) (W.S (l + 1) y) -
            W.a 0 * ((W.a 0)⁻¹ - 1) * W.F 0 0) := by ring
    _ = (W.h s - W.F 0 0) + ∑ α, (∑ i, (s : Vec k) i * W.B α.1 i α.2) * y α -
          (∑ l ∈ Finset.range L, (W.a (l + 1) - W.a l) * W.F (l + 1) (W.S (l + 1) y) -
            W.a 0 * ((W.a 0)⁻¹ - 1) * W.F 0 0) := by rw [h0, one_mul]

theorem hess_split {j : ℕ} (hj : j ≤ L) (y x : Fin L × Fin k → ℝ) :
    ∑ i ∈ Finset.range j, ((W.a i)⁻¹ - (W.a (i + 1))⁻¹) *
      ∑ α, ∑ β, x α * x β * pd α (pd β (W.g i)) y =
    (W.a j)⁻¹ * ∑ i ∈ Finset.range j, (W.a (i + 1) - W.a i) *
      hessForm (W.F (i + 1)) (W.S (i + 1) x) (W.S (i + 1) y) := by
  let φ : ℕ → ℝ := fun l => hessForm (W.F (l + 1)) (W.S (l + 1) x) (W.S (l + 1) y)
  have hsum := sum_by_parts W.a φ 0 j (fun m hm => (W.a_pos (hm.trans hj)).ne')
  simp only [mul_zero, sub_zero] at hsum
  rw [← hsum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [W.hess_g (lt_of_lt_of_le (Finset.mem_range.mp hi) hj) y x]

theorem S_sq_le (m : ℕ) (x : Fin L × Fin k → ℝ) :
    ∑ i, W.S m x i ^ 2 ≤ W.total * ∑ α, x α ^ 2 := by
  have h1 : ∀ i : Fin k,
      W.S m x i ^ 2 ≤ (∑ α, W.smat m α i ^ 2) * ∑ α, x α ^ 2 := fun i => by
    rw [W.S_apply_eq_sum_smat m x i]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun α => W.smat m α i) x
  have h2 : ∑ i, ∑ α, W.smat m α i ^ 2 ≤ W.total := by
    calc
      ∑ i, ∑ α, W.smat m α i ^ 2
        ≤ ∑ i, ∑ α : Fin L × Fin k, W.B α.1 i α.2 ^ 2 := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun α _ => ?_
          simp only [smat]
          split_ifs
          · exact le_rfl
          · rw [sq, mul_zero]; exact sq_nonneg _
      _ = ∑ i, ∑ l : Fin L, ∑ j : Fin k, W.B l i j ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => Fintype.sum_prod_type _
      _ = ∑ l : Fin L, ∑ i, ∑ j : Fin k, W.B l i j ^ 2 := Finset.sum_comm
      _ = W.total := Fin.sum_univ_eq_sum_range (fun l => ∑ i, ∑ j, W.B l i j ^ 2) L
  calc
    ∑ i, W.S m x i ^ 2
      ≤ ∑ i, (∑ α, W.smat m α i ^ 2) * ∑ α, x α ^ 2 := Finset.sum_le_sum fun i _ => h1 i
    _ = (∑ i, ∑ α, W.smat m α i ^ 2) * ∑ α, x α ^ 2 := by rw [Finset.sum_mul]
    _ ≤ W.total * ∑ α, x α ^ 2 :=
        mul_le_mul_of_nonneg_right h2 (Finset.sum_nonneg fun α _ => sq_nonneg (x α))

end SpinGlass.Tower
