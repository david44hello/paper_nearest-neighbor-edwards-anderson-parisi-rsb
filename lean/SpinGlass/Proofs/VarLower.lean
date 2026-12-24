-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.VarTrace
public import SpinGlass.Proofs.VarMass

/-! Upper and lower bound of the trace `T`. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass
variable {k : ℕ}

private lemma isHermitian_apply {n : ℕ} {A : Mat n} (hA : A.IsHermitian) (i j : Fin n) :
    A j i = A i j := by
  simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hA i) j

private lemma isHermitian_transpose {n : ℕ} {A : Mat n} (hA : A.IsHermitian) :
    A.transpose = A := by
  ext i j
  exact isHermitian_apply hA i j

private lemma posSemidef_of_quad {n : ℕ} {M : Mat n} (hM : M.IsHermitian)
    (h : ∀ e : Fin n → ℝ, 0 ≤ e ⬝ᵥ M.mulVec e) : M.PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM fun e => by simpa using h e

private lemma posSemidef_quad {n : ℕ} {P : Mat n} (hP : P.PosSemidef) (x : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, x i * P i j * x j := by
  let f : Fin n →₀ ℝ := Finsupp.equivFunOnFinite.symm x
  have h := hP.2 f
  have h1 : (f.sum fun i xi => f.sum fun j xj => star xi * P i j * xj) =
      ∑ i : Fin n, ∑ j : Fin n, x i * P i j * x j := by
    rw [Finsupp.sum_fintype f _ fun i => by simp [Finsupp.sum]]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.sum_fintype f _ fun j => by simp]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [f]
  linarith

private lemma exists_transpose_mul_self :
    ∀ {n : ℕ} {P : Mat n}, P.PosSemidef → ∃ U : Mat n, U.transpose * U = P
  | 0, _, _ => ⟨0, by ext i; exact Fin.elim0 i⟩
  | n + 1, P, hP => by
      have hsymm : ∀ i j, P j i = P i j := isHermitian_apply hP.isHermitian
      have hquad : ∀ x : Fin (n + 1) → ℝ, 0 ≤ ∑ i, ∑ j, x i * P i j * x j :=
        posSemidef_quad hP
      have ha0 : 0 ≤ P 0 0 := by
        have h := hquad (Pi.single 0 1)
        simpa [Pi.single_apply] using h
      by_cases ha : P 0 0 = 0
      · have hrow0 : ∀ j : Fin (n + 1), P 0 j = 0 := fun j => by
          by_cases hj : j = 0
          · subst hj; exact ha
          · let c := P 0 j
            let d := P j j
            let x : Fin (n + 1) → ℝ := fun i =>
              if i = 0 then -(d + 1) else if i = j then 2 * c else 0
            have hx0 : x 0 = -(d + 1) := by simp [x]
            have hxj : x j = 2 * c := by simp [x, hj]
            have hx := hquad x
            have hval : (∑ i, ∑ l, x i * P i l * x l) = -4 * c ^ 2 := by
              have hinner : ∀ i, (∑ l, x i * P i l * x l) =
                  x i * P i 0 * (-(d + 1)) + x i * P i j * (2 * c) := fun i => by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1)))]
                have hjmem : j ∈ Finset.univ.erase (0 : Fin (n + 1)) :=
                  Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
                rw [← Finset.add_sum_erase _ _ hjmem]
                have hrest : ∑ l ∈ (Finset.univ.erase 0).erase j, x i * P i l * x l = 0 :=
                  Finset.sum_eq_zero fun l hl => by
                    have hl1 : l ≠ j := (Finset.mem_erase.mp hl).1
                    have hl2 : l ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
                    simp [x, hl1, hl2]
                rw [hrest, add_zero, hx0, hxj]
              simp_rw [hinner]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1)))]
              have hjmem : j ∈ Finset.univ.erase (0 : Fin (n + 1)) :=
                Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
              rw [← Finset.add_sum_erase _ _ hjmem]
              have hrest : ∑ i ∈ (Finset.univ.erase 0).erase j,
                  (x i * P i 0 * (-(d + 1)) + x i * P i j * (2 * c)) = 0 :=
                Finset.sum_eq_zero fun i hi => by
                  have hi1 : i ≠ j := (Finset.mem_erase.mp hi).1
                  have hi2 : i ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
                  simp [x, hi1, hi2]
              rw [hrest, add_zero, hx0, hxj, ha, hsymm 0 j]
              change (-(d + 1) * 0 * -(d + 1) + -(d + 1) * c * (2 * c)) +
                (2 * c * c * -(d + 1) + 2 * c * d * (2 * c)) = -4 * c ^ 2
              ring
            rw [hval] at hx
            have hc0 : c = 0 := by nlinarith
            exact hc0
        let P' : Mat n := Matrix.of fun i j => P i.succ j.succ
        have hP'_herm : P'.IsHermitian := by
          ext i j
          simpa [P', Matrix.conjTranspose_apply] using hsymm i.succ j.succ
        have hP'_psd : P'.PosSemidef := posSemidef_of_quad hP'_herm fun y => by
          have h := hquad (Fin.cons 0 y)
          simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, zero_mul, mul_zero,
            Finset.sum_const_zero, zero_add] at h
          have heq : y ⬝ᵥ P'.mulVec y =
              ∑ i : Fin n, ∑ j : Fin n, y i * P i.succ j.succ * y j := by
            simp only [dotProduct, Matrix.mulVec, P', Matrix.of_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          linarith
        obtain ⟨U', hU'⟩ := exists_transpose_mul_self hP'_psd
        refine ⟨Matrix.of fun i j =>
          Fin.cases (motive := fun _ => ℝ) 0
            (fun i' => Fin.cases (motive := fun _ => ℝ) 0 (fun j' => U' i' j') j) i, ?_⟩
        ext p q
        refine Fin.cases ?_ (fun p' => ?_) p <;> refine Fin.cases ?_ (fun q' => ?_) q
        · simp [Matrix.mul_apply, Fin.sum_univ_succ, ha]
        · simp [Matrix.mul_apply, Fin.sum_univ_succ, hrow0 q'.succ]
        · simp [Matrix.mul_apply, Fin.sum_univ_succ, hsymm 0 p'.succ, hrow0 p'.succ]
        · have hEntry : ∑ l' : Fin n, U' l' p' * U' l' q' = P p'.succ q'.succ := by
            simpa [P', Matrix.mul_apply, Matrix.transpose_apply] using congr_fun (congr_fun hU' p') q'
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
            Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
          exact hEntry
      · let a : ℝ := P 0 0
        have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha)
        have ha_ne : a ≠ 0 := ha
        let r : ℝ := Real.sqrt a
        have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
        have hr_sq : r * r = a := Real.mul_self_sqrt ha0
        let S : Mat n := Matrix.of fun i j => P i.succ j.succ - P 0 i.succ * P 0 j.succ / a
        have hS_herm : S.IsHermitian := by
          ext i j
          simp only [S, Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
          rw [hsymm i.succ j.succ, mul_comm (P 0 j.succ) (P 0 i.succ)]
        have hS_psd : S.PosSemidef := posSemidef_of_quad hS_herm fun y => by
          let t : ℝ := ∑ i : Fin n, P 0 i.succ * y i
          let c : ℝ := -t / a
          let z : Fin (n + 1) → ℝ := Fin.cons c y
          have h := hquad z
          have hcalc : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
              z i * P i j * z j) = y ⬝ᵥ S.mulVec y := by
            dsimp only [z]
            simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
            have h1 : (∑ j : Fin n, c * P 0 j.succ * y j) = c * t := by
              dsimp [t]; rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by ring
            have h2 : (∑ i : Fin n, y i * P i.succ 0 * c) = c * t := by
              dsimp [t]; rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => by rw [hsymm 0 i.succ]; ring
            have h3 : (∑ i : Fin n, (y i * P i.succ 0 * c +
                ∑ j : Fin n, y i * P i.succ j.succ * y j)) =
                (∑ i : Fin n, y i * P i.succ 0 * c) +
                  ∑ i : Fin n, ∑ j : Fin n, y i * P i.succ j.succ * y j :=
              Finset.sum_add_distrib
            rw [h1, h3, h2]
            have hS_quad : y ⬝ᵥ S.mulVec y =
                (∑ i : Fin n, ∑ j : Fin n, y i * P i.succ j.succ * y j) - t ^ 2 / a := by
              simp only [dotProduct, Matrix.mulVec, S, Matrix.of_apply, Finset.mul_sum]
              have ht2 : t ^ 2 / a =
                  ∑ i : Fin n, ∑ j : Fin n, y i * (P 0 i.succ * P 0 j.succ / a) * y j := by
                have ht_sq : t ^ 2 =
                    ∑ i : Fin n, ∑ j : Fin n, (P 0 i.succ * y i) * (P 0 j.succ * y j) := by
                  calc t ^ 2 = t * t := sq t
                    _ = ∑ i : Fin n, (P 0 i.succ * y i) * t := Finset.sum_mul _ _ _
                    _ = ∑ i : Fin n, ∑ j : Fin n, (P 0 i.succ * y i) * (P 0 j.succ * y j) :=
                        Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
                rw [ht_sq, Finset.sum_div]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_div]
                exact Finset.sum_congr rfl fun j _ => by ring
              rw [ht2, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun j _ => by ring
            rw [hS_quad]
            have hca : c * P 0 0 * c + c * t + c * t = -(t ^ 2 / a) := by
              have hca1 : c * a = -t := div_mul_cancel₀ (-t) ha_ne
              have hca2 : c * P 0 0 * c = (-t) * (-t / a) := by
                change (c * a) * c = (-t) * (-t / a)
                rw [hca1]
              rw [hca2]
              dsimp only [c]
              ring
            linarith
          linarith
        obtain ⟨U', hU'⟩ := exists_transpose_mul_self hS_psd
        refine ⟨Matrix.of fun i j =>
          Fin.cases (motive := fun _ => ℝ)
            (Fin.cases (motive := fun _ => ℝ) r (fun j' => P 0 j'.succ / r) j)
            (fun i' => Fin.cases (motive := fun _ => ℝ) 0 (fun j' => U' i' j') j) i, ?_⟩
        ext p q
        refine Fin.cases ?_ (fun p' => ?_) p <;> refine Fin.cases ?_ (fun q' => ?_) q
        · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
            Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, zero_mul,
            Finset.sum_const_zero, add_zero]
          exact hr_sq
        · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
            Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, zero_mul,
            Finset.sum_const_zero, add_zero]
          exact mul_div_cancel₀ _ hr_ne
        · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
            Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, mul_zero,
            Finset.sum_const_zero, add_zero]
          rw [div_mul_cancel₀ _ hr_ne, hsymm 0 p'.succ]
        · have hEntry : ∑ l' : Fin n, U' l' p' * U' l' q' =
              P p'.succ q'.succ - P 0 p'.succ * P 0 q'.succ / a := by
            simpa [S, Matrix.mul_apply, Matrix.transpose_apply] using congr_fun (congr_fun hU' p') q'
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
            Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ]
          rw [hEntry, div_mul_div_comm, hr_sq]
          ring

private lemma trace_mul_self_eq_dotM {A : Mat k} (hA : A.IsHermitian) :
    (A * A).trace = dotM A A := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dotM]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [isHermitian_apply hA i j]

private lemma trace_mul_nonneg_of_posSemidef {P Q : Mat k}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) : 0 ≤ (P * Q).trace := by
  obtain ⟨U, hU⟩ := exists_transpose_mul_self hP
  have h1 : (P * Q).trace = (U * Q * U.transpose).trace := by
    rw [← hU, Matrix.mul_assoc, Matrix.trace_mul_comm U.transpose (U * Q)]
  rw [h1, Matrix.trace]
  refine Finset.sum_nonneg fun i _ => ?_
  have hdiag : Matrix.diag (U * Q * U.transpose) i =
      ∑ j : Fin k, ∑ l : Fin k, U i j * Q j l * U i l := by
    simp only [Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hdiag]
  exact posSemidef_quad hQ (fun j => U i j)

private lemma conj_posSemidef {C P : Mat k} (hC : C.IsHermitian) (hP : P.PosSemidef) :
    (C * P * C).PosSemidef := by
  simpa [isHermitian_transpose hC] using hP.mul_mul_conjTranspose_same C

private lemma trace_CMCM_mono {C M' M : Mat k} (hC : C.IsHermitian)
    (hM' : M'.PosSemidef) (hD : (M - M').PosSemidef) :
    (C * M' * C * M').trace ≤ (C * M * C * M).trace := by
  have hM : M.PosSemidef := by simpa [add_sub_cancel] using hM'.add hD
  have hdiff : C * M * C * M - C * M' * C * M' =
      C * (M - M') * C * M + C * M' * C * (M - M') := by
    simp only [mul_sub, sub_mul]
    abel
  have htr : (C * M * C * M).trace - (C * M' * C * M').trace =
      (C * (M - M') * C * M).trace + (C * M' * C * (M - M')).trace := by
    rw [← Matrix.trace_sub, hdiff, Matrix.trace_add]
  have h1 : 0 ≤ (C * (M - M') * C * M).trace :=
    trace_mul_nonneg_of_posSemidef (conj_posSemidef hC hD) hM
  have h2 : 0 ≤ (C * M' * C * (M - M')).trace :=
    trace_mul_nonneg_of_posSemidef (conj_posSemidef hC hM') hD
  linarith

/-- `tr (C M C M)` is increasing in `M`. -/
theorem trace_sandwich {C W M : Mat k} {m R : ℝ} (hC : C.IsHermitian) (hW : W.PosSemidef)
    (hm : 0 ≤ m) (lo : (M - m • (W * W)).PosSemidef) (hi : (R ^ 2 • (1 : Mat k) - M).PosSemidef) :
    m ^ 2 * dotM (W * C * W) (W * C * W) ≤ (C * M * C * M).trace ∧
      (C * M * C * M).trace ≤ R ^ 4 * dotM C C := by
  have hWW : (W * W).PosSemidef := by
    simpa [isHermitian_transpose hW.isHermitian] using
      Matrix.PosSemidef.one.mul_mul_conjTranspose_same W
  have hmWW : (m • (W * W)).PosSemidef := hWW.smul hm
  have hM : M.PosSemidef := by simpa [add_sub_cancel] using hmWW.add lo
  constructor
  · have hle := trace_CMCM_mono hC hmWW lo
    have hWCW : (W * C * W).IsHermitian := by
      change (W * C * W).conjTranspose = W * C * W
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hW.isHermitian.eq, hC.eq,
        ← Matrix.mul_assoc]
    have htr : (C * (m • (W * W)) * C * (m • (W * W))).trace =
        m ^ 2 * dotM (W * C * W) (W * C * W) := by
      have h1 : C * (m • (W * W)) * C * (m • (W * W)) =
          m ^ 2 • (C * (W * W) * C * (W * W)) := by
        simp only [mul_smul_comm, smul_mul_assoc, smul_smul, sq]
      rw [h1, Matrix.trace_smul, smul_eq_mul]
      congr 1
      calc (C * (W * W) * C * (W * W)).trace
          = (((C * W) * (W * C * W)) * W).trace := by simp only [Matrix.mul_assoc]
        _ = (W * ((C * W) * (W * C * W))).trace := Matrix.trace_mul_comm _ _
        _ = ((W * C * W) * (W * C * W)).trace := by simp only [Matrix.mul_assoc]
        _ = dotM (W * C * W) (W * C * W) := trace_mul_self_eq_dotM hWCW
    rwa [htr] at hle
  · have hle := trace_CMCM_mono hC hM hi
    have htr : (C * (R ^ 2 • (1 : Mat k)) * C * (R ^ 2 • (1 : Mat k))).trace =
        R ^ 4 * dotM C C := by
      have h1 : C * (R ^ 2 • (1 : Mat k)) * C * (R ^ 2 • (1 : Mat k)) =
          R ^ 4 • (C * C) := by
        simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_one]
        congr 1
        ring
      rw [h1, Matrix.trace_smul, smul_eq_mul, trace_mul_self_eq_dotM hC]
    rwa [htr] at hle

private lemma sub_smul_isHermitian {A B : Mat k} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (c : ℝ) : (A - c • B).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]
  rw [isHermitian_apply hA p q, isHermitian_apply hB p q]

private lemma dotProduct_mulVec_sub_smul (A B : Mat k) (c : ℝ) (e : Fin k → ℝ) :
    e ⬝ᵥ (A - c • B).mulVec e = e ⬝ᵥ A.mulVec e - c * (e ⬝ᵥ B.mulVec e) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

private lemma dotProduct_mulVec_smul_one_sub (c : ℝ) (M : Mat k) (e : Fin k → ℝ) :
    e ⬝ᵥ (c • (1 : Mat k) - M).mulVec e = c * (∑ p, e p ^ 2) - e ⬝ᵥ M.mulVec e := by
  have h1 : e ⬝ᵥ (c • (1 : Mat k) - M).mulVec e =
      e ⬝ᵥ (c • (1 : Mat k)).mulVec e - e ⬝ᵥ M.mulVec e := by
    simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib,
      mul_sub]
  rw [h1]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [sq] <;> ring

private lemma radius_nonneg (ν : FiniteLaw k) : 0 ≤ ν.radius := by
  rcases ν.nonempty with ⟨s, hs⟩
  exact (norm_nonneg s).trans (Finset.le_sup' (fun s => ‖s‖) hs)

private lemma vec_sum_apply {σ : Type*} (S : Finset σ) (f : σ → Vec k) (q : Fin k) :
    (∑ s ∈ S, f s) q = ∑ s ∈ S, f s q := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma inner_toLp (s : Vec k) (x : Fin k → ℝ) :
    inner ℝ s (WithLp.toLp 2 x) = ∑ p, s p * x p := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [RCLike.inner_apply] <;> ring

private lemma spinMean_apply (ν : FiniteLaw k) (h : Vec k → ℝ) (x : Vec k) (q : Fin k) :
    ν.spinMean h x q =
      (∑ s ∈ ν.supp, Real.exp (h s + inner ℝ s x))⁻¹ *
        ∑ s ∈ ν.supp, Real.exp (h s + inner ℝ s x) * s q := by
  unfold FiniteLaw.spinMean
  set w : Vec k → ℝ := fun s => Real.exp (h s + inner ℝ s x)
  change ((∑ s ∈ ν.supp, w s)⁻¹ • ∑ s ∈ ν.supp, w s • s) q =
    (∑ s ∈ ν.supp, w s)⁻¹ * ∑ s ∈ ν.supp, w s * s q
  simp [vec_sum_apply]

private lemma cov_isHermitian (ν : FiniteLaw k) : ν.cov.IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, star_trivial, FiniteLaw.cov, FiniteLaw.second,
    outer, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  congr 1
  · exact Finset.sum_congr rfl fun s _ => by ring
  · ring

private lemma cov_quad_eq (ν : FiniteLaw k) (e : Fin k → ℝ) :
    e ⬝ᵥ ν.cov.mulVec e =
      (∑ s ∈ ν.supp, ν.weight s * (∑ p, e p * s p) ^ 2) -
        (∑ p, e p * ν.centroid p) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, FiniteLaw.cov, FiniteLaw.second, outer,
    Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  have h1 : (∑ p, e p * ∑ q, ((∑ s ∈ ν.supp, ν.weight s * (s p * s q)) -
      ν.centroid p * ν.centroid q) * e q) =
      (∑ p, ∑ q, ∑ s ∈ ν.supp, ν.weight s * (e p * s p) * (e q * s q)) -
        (∑ p, ∑ q, (e p * ν.centroid p) * (e q * ν.centroid q)) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
  rw [h1]
  congr 1
  · calc ∑ p, ∑ q, ∑ s ∈ ν.supp, ν.weight s * (e p * s p) * (e q * s q)
        = ∑ p, ∑ s ∈ ν.supp, ∑ q, ν.weight s * (e p * s p) * (e q * s q) :=
            Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = ∑ s ∈ ν.supp, ∑ p, ∑ q, ν.weight s * (e p * s p) * (e q * s q) := Finset.sum_comm
      _ = ∑ s ∈ ν.supp, ν.weight s * (∑ p, e p * s p) ^ 2 := by
            refine Finset.sum_congr rfl fun s _ => ?_
            calc ∑ p, ∑ q, ν.weight s * (e p * s p) * (e q * s q)
                = ∑ p, (ν.weight s * (e p * s p)) * ∑ q, e q * s q :=
                    Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
              _ = (∑ p, ν.weight s * (e p * s p)) * ∑ q, e q * s q :=
                    (Finset.sum_mul _ _ _).symm
              _ = (ν.weight s * ∑ p, e p * s p) * ∑ q, e q * s q := by
                    rw [← Finset.mul_sum]
              _ = ν.weight s * (∑ p, e p * s p) ^ 2 := by ring
  · calc ∑ p, ∑ q, (e p * ν.centroid p) * (e q * ν.centroid q)
        = ∑ p, (e p * ν.centroid p) * ∑ q, e q * ν.centroid q :=
            Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
      _ = (∑ p, e p * ν.centroid p) * ∑ q, e q * ν.centroid q :=
            (Finset.sum_mul _ _ _).symm
      _ = (∑ p, e p * ν.centroid p) ^ 2 := (sq _).symm

private lemma cov_quad_le (ν : FiniteLaw k) (e : Fin k → ℝ) (m : ℝ) :
    e ⬝ᵥ ν.cov.mulVec e ≤ ∑ s ∈ ν.supp, ν.weight s * ((∑ p, e p * s p) - m) ^ 2 := by
  rw [cov_quad_eq]
  set μ := ∑ p, e p * ν.centroid p
  have hμ : ∑ s ∈ ν.supp, ν.weight s * ∑ p, e p * s p = μ := by
    calc ∑ s ∈ ν.supp, ν.weight s * ∑ p, e p * s p
        = ∑ s ∈ ν.supp, ∑ p, e p * (ν.weight s * s p) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun p _ => by ring
      _ = ∑ p, ∑ s ∈ ν.supp, e p * (ν.weight s * s p) := Finset.sum_comm
      _ = ∑ p, e p * ∑ s ∈ ν.supp, ν.weight s * s p :=
            Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
      _ = μ := by
            refine Finset.sum_congr rfl fun p _ => ?_
            congr 1
            rw [FiniteLaw.centroid, vec_sum_apply]
            exact Finset.sum_congr rfl fun s _ => by simp
  have hexp : (∑ s ∈ ν.supp, ν.weight s * ((∑ p, e p * s p) - m) ^ 2) =
      (∑ s ∈ ν.supp, ν.weight s * (∑ p, e p * s p) ^ 2) -
        2 * m * (∑ s ∈ ν.supp, ν.weight s * ∑ p, e p * s p) +
        m ^ 2 * ∑ s ∈ ν.supp, ν.weight s := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [hexp, hμ, ν.total, mul_one]
  nlinarith [sq_nonneg (m - μ)]

private lemma pd_const_aux {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (α : ι) (y : ι → ℝ) : pd α (fun _ : ι → ℝ => c) y = 0 := by
  simp [pd, (hasFDerivAt_const c y).fderiv]

private lemma pd_const_mul_aux {ι : Type} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (c : ℝ) (α : ι) (y : ι → ℝ) :
    pd α (fun x => c * f x) y = c * pd α f y := by
  rw [pd_mul contDiff_const hf α y, pd_const_aux, zero_mul, zero_add]

private lemma pd_sub_aux {ι : Type} [Fintype ι] [DecidableEq ι]
    {f g : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (α : ι) (y : ι → ℝ) :
    pd α (fun x => f x - g x) y = pd α f y - pd α g y := by
  have h : (fun x => f x - g x) = fun x => f x + (-1 : ℝ) * g x := by ext x; ring
  rw [h, pd_add hf (contDiff_const.mul hg) α y, pd_const_mul_aux hg]
  ring

private lemma contDiff_finset_sum_aux {ι : Type} {σ : Type*} [Fintype ι]
    (s : Finset σ) {F : σ → (ι → ℝ) → ℝ} (hF : ∀ i ∈ s, ContDiff ℝ 1 (F i)) :
    ContDiff ℝ 1 (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const : ContDiff ℝ 1 (fun _ : ι → ℝ => (0 : ℝ)))
  | insert a s ha ih =>
      have h1 : (fun x => ∑ i ∈ insert a s, F i x) = fun x => F a x + ∑ i ∈ s, F i x := by
        ext x; exact Finset.sum_insert ha
      rw [h1]
      exact (hF a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private lemma pd_finset_sum_aux {ι : Type} {σ : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset σ) {F : σ → (ι → ℝ) → ℝ} (hF : ∀ i ∈ s, ContDiff ℝ 1 (F i))
    (α : ι) (y : ι → ℝ) :
    pd α (fun x => ∑ i ∈ s, F i x) y = ∑ i ∈ s, pd α (F i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pd_const_aux (0 : ℝ) α y
  | insert a s ha ih =>
      have h1 : (fun x => ∑ i ∈ insert a s, F i x) = fun x => F a x + ∑ i ∈ s, F i x := by
        ext x; exact Finset.sum_insert ha
      rw [h1, Finset.sum_insert ha,
        pd_add (hF a (Finset.mem_insert_self a s))
          (contDiff_finset_sum_aux s fun i hi => hF i (Finset.mem_insert_of_mem hi)) α y,
        ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]

private lemma grow_empty_of_bound {ι : Type} [Fintype ι] {f : (ι → ℝ) → ℝ}
    {M : ℝ} (hM : ∀ y, |f y| ≤ M) : Grow (∅ : Finset ι) f :=
  ⟨M, fun y => by simpa using hM y⟩

private lemma grow_empty_const {ι : Type} [Fintype ι] (c : ℝ) :
    Grow (∅ : Finset ι) (fun _ : ι → ℝ => c) :=
  grow_empty_of_bound (M := |c|) fun _ => le_rfl

private lemma grow_empty_add {ι : Type} [Fintype ι] {f g : (ι → ℝ) → ℝ}
    (hf : Grow (∅ : Finset ι) f) (hg : Grow (∅ : Finset ι) g) :
    Grow (∅ : Finset ι) (fun y => f y + g y) := by
  rcases hf with ⟨Cf, hCf⟩
  rcases hg with ⟨Cg, hCg⟩
  refine grow_empty_of_bound (M := Cf + Cg) fun y => ?_
  have h1 : |f y| ≤ Cf := by simpa using hCf y
  have h2 : |g y| ≤ Cg := by simpa using hCg y
  exact (abs_add_le (f y) (g y)).trans (add_le_add h1 h2)

private lemma grow_empty_mul {ι : Type} [Fintype ι] {f g : (ι → ℝ) → ℝ}
    (hf : Grow (∅ : Finset ι) f) (hg : Grow (∅ : Finset ι) g) :
    Grow (∅ : Finset ι) (fun y => f y * g y) := by
  rcases hf with ⟨Cf, hCf⟩
  rcases hg with ⟨Cg, hCg⟩
  have hCf0 : 0 ≤ Cf := (abs_nonneg (f 0)).trans (by simpa using hCf 0)
  refine grow_empty_of_bound (M := Cf * Cg) fun y => ?_
  have h1 : |f y| ≤ Cf := by simpa using hCf y
  have h2 : |g y| ≤ Cg := by simpa using hCg y
  rw [abs_mul]
  exact mul_le_mul h1 h2 (abs_nonneg _) hCf0

private lemma regN_empty_of_succ {ι : Type} [Fintype ι] [DecidableEq ι] :
    ∀ {n : ℕ} {f : (ι → ℝ) → ℝ}, RegN (∅ : Finset ι) (n + 1) f → RegN (∅ : Finset ι) n f
  | 0, _, ⟨hcd, hg, _⟩ => ⟨hcd.continuous, hg⟩
  | _ + 1, _, ⟨hcd, hg, hpd⟩ => ⟨hcd, hg, fun α => regN_empty_of_succ (hpd α)⟩

private lemma regN_empty_const {ι : Type} [Fintype ι] [DecidableEq ι] :
    ∀ (n : ℕ) (c : ℝ), RegN (∅ : Finset ι) n (fun _ : ι → ℝ => c)
  | 0, c => ⟨continuous_const, grow_empty_const c⟩
  | n + 1, c => ⟨contDiff_const, grow_empty_const c, fun α => by
      have hpd : pd α (fun _ : ι → ℝ => c) = fun _ => 0 :=
        funext fun y => pd_const_aux c α y
      rw [hpd]
      exact regN_empty_const n 0⟩

private lemma regN_empty_add {ι : Type} [Fintype ι] [DecidableEq ι] :
    ∀ {n : ℕ} {f g : (ι → ℝ) → ℝ},
      RegN (∅ : Finset ι) n f → RegN (∅ : Finset ι) n g →
      RegN (∅ : Finset ι) n (fun y => f y + g y)
  | 0, _, _, ⟨hcf, hgf⟩, ⟨hcg, hgg⟩ => ⟨hcf.add hcg, grow_empty_add hgf hgg⟩
  | _ + 1, f, g, ⟨hcf, hgf, hpf⟩, ⟨hcg, hgg, hpg⟩ =>
      ⟨hcf.add hcg, grow_empty_add hgf hgg, fun α => by
        have hpd : pd α (fun y => f y + g y) = fun y => pd α f y + pd α g y :=
          funext fun y => pd_add hcf hcg α y
        rw [hpd]
        exact regN_empty_add (hpf α) (hpg α)⟩

private lemma regN_empty_mul {ι : Type} [Fintype ι] [DecidableEq ι] :
    ∀ {n : ℕ} {f g : (ι → ℝ) → ℝ},
      RegN (∅ : Finset ι) n f → RegN (∅ : Finset ι) n g →
      RegN (∅ : Finset ι) n (fun y => f y * g y)
  | 0, _, _, ⟨hcf, hgf⟩, ⟨hcg, hgg⟩ => ⟨hcf.mul hcg, grow_empty_mul hgf hgg⟩
  | _ + 1, f, g, ⟨hcf, hgf, hpf⟩, ⟨hcg, hgg, hpg⟩ =>
      ⟨hcf.mul hcg, grow_empty_mul hgf hgg, fun α => by
        have hpd : pd α (fun y => f y * g y) = fun y => pd α f y * g y + f y * pd α g y :=
          funext fun y => pd_mul hcf hcg α y
        rw [hpd]
        exact regN_empty_add
          (regN_empty_mul (hpf α) (regN_empty_of_succ ⟨hcg, hgg, hpg⟩))
          (regN_empty_mul (regN_empty_of_succ ⟨hcf, hgf, hpf⟩) (hpg α))⟩

private lemma mild_sqrt_add_normSq {ε : ℝ} (hε : 0 < ε) :
    Mild (∅ : Finset (Fin k)) (fun x : Fin k → ℝ => Real.sqrt (ε + ∑ p, x p ^ 2)) := by
  let normSq : (Fin k → ℝ) → ℝ := fun x => ε + ∑ p, x p ^ 2
  let r : (Fin k → ℝ) → ℝ := fun x => Real.sqrt (normSq x)
  let s : (Fin k → ℝ) → ℝ := fun x => (r x)⁻¹
  let q : Fin k → (Fin k → ℝ) → ℝ := fun p x => x p * s x
  have hnormSq_pos : ∀ x, 0 < normSq x := fun x => by
    have h0 : 0 ≤ ∑ p : Fin k, x p ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    dsimp [normSq]; linarith
  have hr_pos : ∀ x, 0 < r x := fun x => Real.sqrt_pos.mpr (hnormSq_pos x)
  have hsq_cd : ∀ p : Fin k, ContDiff ℝ 1 (fun x : Fin k → ℝ => x p ^ 2) := fun p => by
    have hsq : (fun x : Fin k → ℝ => x p ^ 2) = fun x => x p * x p := by ext x; ring
    rw [hsq]
    exact (mild_coord (W := ∅) p).1.mul (mild_coord (W := ∅) p).1
  have hsum_cd : ContDiff ℝ 1 (fun x : Fin k → ℝ => ∑ p : Fin k, x p ^ 2) :=
    contDiff_finset_sum_aux Finset.univ fun p _ => hsq_cd p
  have hnormSq_cd : ContDiff ℝ 1 normSq := contDiff_const.add hsum_cd
  have hr_cd : ContDiff ℝ 1 r := hnormSq_cd.sqrt fun x => (hnormSq_pos x).ne'
  have hs_cd : ContDiff ℝ 1 s := hr_cd.inv fun x => (hr_pos x).ne'
  have hq_cd : ∀ p, ContDiff ℝ 1 (q p) := fun p => (mild_coord (W := ∅) p).1.mul hs_cd
  have hpd_normSq : ∀ α x, pd α normSq x = 2 * x α := fun α x => by
    change pd α (fun x => ε + ∑ p : Fin k, x p ^ 2) x = 2 * x α
    rw [pd_add contDiff_const hsum_cd α x, pd_const_aux, zero_add,
      pd_finset_sum_aux Finset.univ (fun p _ => hsq_cd p) α x]
    have hterm : ∀ p : Fin k, pd α (fun x : Fin k → ℝ => x p ^ 2) x =
        if α = p then 2 * x p else 0 := fun p => by
      have hsq : (fun x : Fin k → ℝ => x p ^ 2) = fun x => x p * x p := by ext x; ring
      rw [hsq, pd_mul (mild_coord (W := ∅) p).1 (mild_coord (W := ∅) p).1 α x, pd_coord]
      split_ifs <;> ring
    simp_rw [hterm]
    simp
  have hpd_r : ∀ α x, pd α r x = q α x := fun α x => by
    have hrr : (fun u => r u * r u) = normSq :=
      funext fun u => Real.mul_self_sqrt (hnormSq_pos u).le
    have h1 : pd α (fun u => r u * r u) x = pd α normSq x :=
      congr_fun (congr_arg (pd α) hrr) x
    rw [pd_mul hr_cd hr_cd α x, hpd_normSq α x] at h1
    have hr0 : r x ≠ 0 := (hr_pos x).ne'
    refine mul_right_cancel₀ hr0 ?_
    dsimp [q, s]
    rw [mul_assoc, inv_mul_cancel₀ hr0, mul_one]
    have h1' : 2 * (pd α r x * r x) = 2 * x α := by
      linarith [mul_comm (r x) (pd α r x)]
    linarith
  have hpd_s : ∀ α x, pd α s x = (-1 : ℝ) * (q α x * (s x * s x)) := fun α x => by
    have hsr : (fun u => s u * r u) = fun _ => 1 :=
      funext fun u => inv_mul_cancel₀ (hr_pos u).ne'
    have h1 : pd α (fun u => s u * r u) x = pd α (fun _ => 1) x :=
      congr_fun (congr_arg (pd α) hsr) x
    rw [pd_mul hs_cd hr_cd α x, pd_const_aux, hpd_r α x] at h1
    have hmul : s x * r x = 1 := inv_mul_cancel₀ (hr_pos x).ne'
    have h2 : pd α s x * (r x * s x) + q α x * (s x * s x) = 0 := by
      calc pd α s x * (r x * s x) + q α x * (s x * s x)
          = (pd α s x * r x + s x * q α x) * s x := by ring
        _ = 0 * s x := congr_arg (· * s x) h1
        _ = 0 := zero_mul _
    rw [mul_comm (r x) (s x), hmul, mul_one] at h2
    linarith
  have hpd_q : ∀ p α x, pd α (q p) x =
      (if α = p then (1 : ℝ) else 0) * s x + (-1 : ℝ) * (q p x * (q α x * s x)) := fun p α x => by
    change pd α (fun u => u p * s u) x = _
    rw [pd_mul (mild_coord (W := ∅) p).1 hs_cd α x, pd_coord, hpd_s α x]
    dsimp [q]
    ring
  have hs_grow : Grow (∅ : Finset (Fin k)) s := by
    refine grow_empty_of_bound (M := (Real.sqrt ε)⁻¹) fun x => ?_
    have hs0 : 0 < s x := inv_pos.mpr (hr_pos x)
    rw [abs_of_pos hs0]
    have hle : ε ≤ normSq x := by
      have h0 : 0 ≤ ∑ p : Fin k, x p ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      dsimp [normSq]; linarith
    exact inv_anti₀ (Real.sqrt_pos.mpr hε) (Real.sqrt_le_sqrt hle)
  have hq_grow : ∀ p, Grow (∅ : Finset (Fin k)) (q p) := fun p => by
    refine grow_empty_of_bound (M := 1) fun x => ?_
    have hs0 : 0 < s x := inv_pos.mpr (hr_pos x)
    have hxp : |x p| ≤ r x := by
      rw [← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      have h1 : x p ^ 2 ≤ ∑ j : Fin k, x j ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ p)
      dsimp [normSq]; linarith
    dsimp [q]
    rw [abs_mul, abs_of_pos hs0]
    calc |x p| * (r x)⁻¹ ≤ r x * (r x)⁻¹ := mul_le_mul_of_nonneg_right hxp hs0.le
      _ = 1 := mul_inv_cancel₀ (hr_pos x).ne'
  have hreg : ∀ n : ℕ,
      RegN (∅ : Finset (Fin k)) n s ∧ ∀ p, RegN (∅ : Finset (Fin k)) n (q p) := by
    intro n
    induction n with
    | zero => exact ⟨⟨hs_cd.continuous, hs_grow⟩, fun p => ⟨(hq_cd p).continuous, hq_grow p⟩⟩
    | succ n ih =>
        refine ⟨⟨hs_cd, hs_grow, fun α => ?_⟩, fun p => ⟨hq_cd p, hq_grow p, fun α => ?_⟩⟩
        · have h : pd α s = fun x => (-1 : ℝ) * (q α x * (s x * s x)) := funext (hpd_s α)
          rw [h]
          exact regN_empty_mul (regN_empty_const n (-1))
            (regN_empty_mul (ih.2 α) (regN_empty_mul ih.1 ih.1))
        · have h : pd α (q p) = fun x =>
              (if α = p then (1 : ℝ) else 0) * s x + (-1 : ℝ) * (q p x * (q α x * s x)) :=
            funext (hpd_q p α)
          rw [h]
          exact regN_empty_add
            (regN_empty_mul (regN_empty_const n (if α = p then 1 else 0)) ih.1)
            (regN_empty_mul (regN_empty_const n (-1))
              (regN_empty_mul (ih.2 p) (regN_empty_mul (ih.2 α) ih.1)))
  refine ⟨hr_cd, fun α n => ?_⟩
  have h : pd α r = q α := funext (hpd_r α)
  rw [h]
  exact (hreg n).2 α

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have h1 : a + b ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    have hsq : (Real.sqrt a + Real.sqrt b) ^ 2 =
        Real.sqrt a ^ 2 + 2 * Real.sqrt a * Real.sqrt b + Real.sqrt b ^ 2 := by ring
    rw [hsq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]
  calc Real.sqrt (a + b)
      ≤ Real.sqrt ((Real.sqrt a + Real.sqrt b) ^ 2) := Real.sqrt_le_sqrt h1
    _ = Real.sqrt a + Real.sqrt b :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))

private lemma exp_le_of_forall_pos {a c S T : ℝ} (hc : 0 ≤ c) (hS : 0 ≤ S)
    (h : ∀ ε : ℝ, 0 < ε → Real.exp (a - c * Real.sqrt ε) * S ≤ T) :
    Real.exp a * S ≤ T := by
  by_contra hlt
  push_neg at hlt
  set D := Real.exp a * S - T
  have hD : 0 < D := sub_pos.mpr hlt
  set M := c * Real.exp a * S
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg hc (Real.exp_pos a).le) hS
  set r := D / (2 * (M + 1))
  have hr : 0 < r := div_pos hD (by linarith)
  have hε := h (r ^ 2) (sq_pos_of_pos hr)
  rw [Real.sqrt_sq hr.le] at hε
  have hexp : Real.exp a * (1 - c * r) ≤ Real.exp (a - c * r) := by
    have h1 : 1 - c * r ≤ Real.exp (-(c * r)) := by linarith [Real.add_one_le_exp (-(c * r))]
    calc Real.exp a * (1 - c * r)
        ≤ Real.exp a * Real.exp (-(c * r)) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos a).le
      _ = Real.exp (a - c * r) := by rw [← Real.exp_add]; ring_nf
  have hle : Real.exp a * (1 - c * r) * S ≤ T :=
    (mul_le_mul_of_nonneg_right hexp hS).trans hε
  have hring : Real.exp a * (1 - c * r) * S = Real.exp a * S - M * r := by
    dsimp [M]; ring
  have hMr : D ≤ M * r := by linarith
  have hDr : r * (2 * (M + 1)) = D := div_mul_cancel₀ D (by linarith)
  nlinarith

private def spliceMat {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
    (X : Chain ι σ) (i : ℕ) (β α : ι) : ℝ :=
  if ¬ X.lev α ≤ i ∧ β = α then 1 else 0

private def spliceBase {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
    (X : Chain ι σ) (i : ℕ) (y : ι → ℝ) (α : ι) : ℝ :=
  if X.lev α ≤ i then y α else 0

private lemma splice_eq_affine {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
    (X : Chain ι σ) (i : ℕ) (y z : ι → ℝ) :
    X.splice i y z = affine (spliceMat X i) (spliceBase X i y) z := by
  ext α
  simp only [Chain.splice, affine, spliceMat, spliceBase]
  by_cases h : X.lev α ≤ i <;> simp [h]

private lemma tame_comp_splice {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
    (X : Chain ι σ) {f : (ι → ℝ) → ℝ} (hf : Tame f) (i : ℕ) (y : ι → ℝ) :
    Tame (fun z => f (X.splice i y z)) := by
  have h : (fun z => f (X.splice i y z)) =
      fun z => f (affine (spliceMat X i) (spliceBase X i y) z) :=
    funext fun z => congr_arg f (splice_eq_affine X i y z)
  rw [h]
  exact hf.comp_affine _ _

private lemma integrable_splice_of_bounded {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
    (X : Chain ι σ) (i : ℕ) (y : ι → ℝ) (s : σ) {f : (ι → ℝ) → ℝ}
    (hf_cont : Continuous f) {C : ℝ} (hf_bound : ∀ u, |f u| ≤ C) :
    Integrable (fun z => Real.exp (X.J s (X.splice i y z)) * f (X.splice i y z)) (stdG ι) := by
  have hdom : Integrable (fun z => C * Real.exp (X.J s (X.splice i y z))) (stdG ι) :=
    (tame_comp_splice X (X.mild_J s).exp_tame i y).integrable.const_mul C
  have hsp_cont : Continuous (fun z => X.splice i y z) :=
    continuous_pi fun α => by
      by_cases h : X.lev α ≤ i
      · simp only [Chain.splice, if_pos h]; exact continuous_const
      · simp only [Chain.splice, if_neg h]; exact continuous_apply α
  have hcont : Continuous (fun z => Real.exp (X.J s (X.splice i y z)) * f (X.splice i y z)) :=
    (Real.continuous_exp.comp ((X.mild_J s).1.continuous.comp hsp_cont)).mul
      (hf_cont.comp hsp_cont)
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm C]
  exact mul_le_mul_of_nonneg_left (hf_bound _) (Real.exp_pos _).le

private lemma E_const {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
    (X : Chain ι σ) (c : ℝ) : X.E (fun _ _ => c) = c := by
  simp only [Chain.E]
  have h : ∀ s : σ, (∫ y, Real.exp (X.J s y) * c ∂stdG ι) =
      (∫ y, Real.exp (X.J s y) ∂stdG ι) * c := fun s => integral_mul_const c _
  simp_rw [h, ← Finset.sum_mul, X.total, one_mul]

private lemma E_mono {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
    (X : Chain ι σ) {b b' : Chain.Fn ι σ}
    (hb : ∀ s, Integrable (fun y => Real.exp (X.J s y) * b s y) (stdG ι))
    (hb' : ∀ s, Integrable (fun y => Real.exp (X.J s y) * b' s y) (stdG ι))
    (hle : ∀ s y, b s y ≤ b' s y) : X.E b ≤ X.E b' := by
  refine Finset.sum_le_sum fun s _ => integral_mono (hb s) (hb' s) fun y => ?_
  exact mul_le_mul_of_nonneg_left (hle s y) (Real.exp_pos _).le

private lemma E_nonneg {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
    (X : Chain ι σ) {b : Chain.Fn ι σ} (hb : ∀ s y, 0 ≤ b s y) : 0 ≤ X.E b :=
  Finset.sum_nonneg fun s _ => integral_nonneg fun y =>
    mul_nonneg (Real.exp_pos _).le (hb s y)

private lemma E_add {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
    (X : Chain ι σ) {b b' : Chain.Fn ι σ}
    (hb : ∀ s, Integrable (fun y => Real.exp (X.J s y) * b s y) (stdG ι))
    (hb' : ∀ s, Integrable (fun y => Real.exp (X.J s y) * b' s y) (stdG ι)) :
    X.E (fun s y => b s y + b' s y) = X.E b + X.E b' := by
  simp only [Chain.E]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp_rw [mul_add]
  exact integral_add (hb s) (hb' s)

private lemma E_sub {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
    (X : Chain ι σ) {b b' : Chain.Fn ι σ}
    (hb : ∀ s, Integrable (fun y => Real.exp (X.J s y) * b s y) (stdG ι))
    (hb' : ∀ s, Integrable (fun y => Real.exp (X.J s y) * b' s y) (stdG ι)) :
    X.E (fun s y => b s y - b' s y) = X.E b - X.E b' := by
  simp only [Chain.E]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp_rw [mul_sub]
  exact integral_sub (hb s) (hb' s)

private lemma E_const_mul {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
    (X : Chain ι σ) (c : ℝ) (b : Chain.Fn ι σ) :
    X.E (fun s y => c * b s y) = c * X.E b := by
  simp only [Chain.E, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : (fun y => Real.exp (X.J s y) * (c * b s y)) =
      fun y => c * (Real.exp (X.J s y) * b s y) := by ext y; ring
  rw [h, integral_const_mul]

private lemma E_sq_ge_sq_E {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
    (X : Chain ι σ) {b : Chain.Fn ι σ} (hb : Chain.TameS b) :
    X.E b ^ 2 ≤ X.E (fun s y => b s y ^ 2) := by
  set c := X.E b
  have h0 : 0 ≤ X.E (fun s y => (b s y - c) ^ 2) := E_nonneg X fun s y => sq_nonneg _
  have h1 : (fun s y => (b s y - c) ^ 2) =
      fun s y => (b s y ^ 2 + (-2 * c) * b s y) + c ^ 2 := by
    ext s y; ring
  have hsq : Chain.TameS (fun s y => b s y ^ 2) := fun s => by
    simpa [sq] using (hb s).mul (hb s)
  have hlin : Chain.TameS (fun s y => (-2 * c) * b s y) := fun s => (hb s).const_mul (-2 * c)
  have hsum : Chain.TameS (fun s y => b s y ^ 2 + (-2 * c) * b s y) :=
    fun s => (hsq s).add (hlin s)
  rw [h1, E_add X (X.integrable_E hsum) (X.integrable_E fun _ => reg_const _),
    E_add X (X.integrable_E hsq) (X.integrable_E hlin),
    E_const_mul, E_const] at h0
  linarith

private lemma E_exp_ge {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
    (X : Chain ι σ) {b : Chain.Fn ι σ} (hb : Chain.TameS b)
    (hexp : Chain.TameS (fun s y => Real.exp (b s y))) :
    Real.exp (X.E b) ≤ X.E (fun s y => Real.exp (b s y)) := by
  set c := X.E b
  have hle : ∀ s y, Real.exp c * (1 + (b s y - c)) ≤ Real.exp (b s y) := fun s y => by
    have h1 : 1 + (b s y - c) ≤ Real.exp (b s y - c) := by
      linarith [Real.add_one_le_exp (b s y - c)]
    calc Real.exp c * (1 + (b s y - c))
        ≤ Real.exp c * Real.exp (b s y - c) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos c).le
      _ = Real.exp (b s y) := by rw [← Real.exp_add]; ring_nf
  have hT : Chain.TameS (fun s y => Real.exp c * (1 + (b s y - c))) :=
    fun s => ((reg_const 1).add ((hb s).sub (reg_const c))).const_mul (Real.exp c)
  have hE := E_mono X (X.integrable_E hT) (X.integrable_E hexp) hle
  have hcalc : X.E (fun s y => Real.exp c * (1 + (b s y - c))) = Real.exp c := by
    rw [E_const_mul,
      E_add X (X.integrable_E fun _ => reg_const 1)
        (X.integrable_E fun s => (hb s).sub (reg_const c)),
      E_sub X (X.integrable_E hb) (X.integrable_E fun _ => reg_const c),
      E_const, E_const]
    ring
  rwa [hcalc] at hE

private lemma cond_mono {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
    (X : Chain ι σ) (i : ℕ) {b b' : Chain.Fn ι σ} (y : ι → ℝ)
    (hb : ∀ s, Integrable (fun z => Real.exp (X.J s (X.splice i y z)) *
      b s (X.splice i y z)) (stdG ι))
    (hb' : ∀ s, Integrable (fun z => Real.exp (X.J s (X.splice i y z)) *
      b' s (X.splice i y z)) (stdG ι))
    (hle : ∀ s u, b s u ≤ b' s u) :
    X.cond i b y ≤ X.cond i b' y := by
  simp only [Chain.cond]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => ?_) (Real.exp_pos _).le
  refine integral_mono (hb s) (hb' s) fun z => ?_
  exact mul_le_mul_of_nonneg_left (hle s (X.splice i y z)) (Real.exp_pos _).le

private lemma cond_nonneg {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
    (X : Chain ι σ) (i : ℕ) {b : Chain.Fn ι σ} (y : ι → ℝ)
    (hb : ∀ s u, 0 ≤ b s u) :
    0 ≤ X.cond i b y := by
  simp only [Chain.cond]
  refine mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun s _ => ?_)
  exact integral_nonneg fun z => mul_nonneg (Real.exp_pos _).le (hb s (X.splice i y z))

private lemma cond_mul_const {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
    (X : Chain ι σ) (i : ℕ) (b : Chain.Fn ι σ) (c : ℝ) (y : ι → ℝ) :
    X.cond i (fun s u => b s u * c) y = X.cond i b y * c := by
  simp only [Chain.cond]
  have h : ∀ s : σ,
      (∫ z, Real.exp (X.J s (X.splice i y z)) * (b s (X.splice i y z) * c) ∂stdG ι) =
      (∫ z, Real.exp (X.J s (X.splice i y z)) * b s (X.splice i y z) ∂stdG ι) * c := fun s => by
    simp_rw [← mul_assoc]
    exact integral_mul_const c _
  simp_rw [h, ← Finset.sum_mul, ← mul_assoc]

private lemma trace_CMCM_eq (C M : Mat k) :
    (C * M * C * M).trace =
      ∑ p, ∑ t, ∑ r, ∑ q, C p q * M q r * C r t * M t p := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]

namespace Tower
variable {ν : FiniteLaw k} {L : ℕ} (W : Tower ν L)

private def smat (m : ℕ) (α : Fin L × Fin k) (p : Fin k) : ℝ :=
  if (α.1 : ℕ) < m then W.B α.1 p α.2 else 0

private lemma S_eq_affine (m : ℕ) (y : Fin L × Fin k → ℝ) :
    W.S m y = affine (W.smat m) 0 y := by
  ext p
  simp only [S, affine, smat, Pi.zero_apply, zero_add]
  refine Finset.sum_congr rfl fun α _ => ?_
  split_ifs <;> ring

private lemma continuous_S (m : ℕ) : Continuous (W.S m) :=
  continuous_pi fun p => continuous_finset_sum _ fun α _ => by
    by_cases h : (α.1 : ℕ) < m
    · simp only [if_pos h]; exact continuous_const.mul (continuous_apply α)
    · simp only [if_neg h]; exact continuous_const

private lemma tame_comp_S {φ : (Fin k → ℝ) → ℝ} (hφ : Tame φ) (m : ℕ) :
    Tame (fun y => φ (W.S m y)) := by
  have h : (fun y => φ (W.S m y)) = fun y => φ (affine (W.smat m) 0 y) :=
    funext fun y => congr_arg φ (W.S_eq_affine m y)
  rw [h]
  exact hφ.comp_affine _ _

private lemma aplus_isHermitian (A : W.chain.Direction) (i : ℕ) :
    (W.aplus A i).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, star_trivial, aplus, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  by_cases h : (α.1 : ℕ) ≤ i ∧ (β.1 : ℕ) ≤ i
  · have h' : (β.1 : ℕ) ≤ i ∧ (α.1 : ℕ) ≤ i := ⟨h.2, h.1⟩
    rw [if_pos h', if_pos h, A.symm β α]
    ring
  · have h' : ¬ ((β.1 : ℕ) ≤ i ∧ (α.1 : ℕ) ≤ i) := fun ⟨hb, ha⟩ => h ⟨ha, hb⟩
    rw [if_neg h', if_neg h]

private lemma hess_isHermitian {m : ℕ} (hm : m ≤ L) (x : Fin k → ℝ) :
    (W.hess m x).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, star_trivial, hess, Matrix.of_apply]
  exact congr_fun (pd_comm ((W.bound m hm).mild.contDiff 2) q p) x

private lemma dotProduct_mulVec_hess (m : ℕ) (x e : Fin k → ℝ) :
    e ⬝ᵥ (W.hess m x).mulVec e = hessForm (W.F m) e x := by
  simp only [dotProduct, Matrix.mulVec, hess, Matrix.of_apply, hessForm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

private lemma hess_posSemidef {m : ℕ} (hm : m ≤ L) (x : Fin k → ℝ) :
    (W.hess m x).PosSemidef :=
  posSemidef_of_quad (W.hess_isHermitian hm x) fun e => by
    rw [W.dotProduct_mulVec_hess]
    exact (W.bound m hm).lower e x

private lemma radius_sub_hess_posSemidef {m : ℕ} (hm : m ≤ L) (x : Fin k → ℝ) :
    (ν.radius ^ 2 • (1 : Mat k) - W.hess m x).PosSemidef := by
  have hHerm : (ν.radius ^ 2 • (1 : Mat k) - W.hess m x).IsHermitian := by
    have h1 : (ν.radius ^ 2 • (1 : Mat k)).IsHermitian :=
      (Matrix.PosSemidef.one.smul (sq_nonneg ν.radius)).isHermitian
    simpa [one_smul] using sub_smul_isHermitian h1 (W.hess_isHermitian hm x) 1
  refine posSemidef_of_quad hHerm fun e => ?_
  rw [dotProduct_mulVec_smul_one_sub, W.dotProduct_mulVec_hess]
  linarith [(W.bound m hm).upper e x, sq_nonneg (gradForm (W.F m) e x)]

private lemma tame_hess_entry {m : ℕ} (hm : m ≤ L) (p q : Fin k) :
    Tame (fun y => W.hess m (W.S m y) p q) := by
  have h : (fun y => W.hess m (W.S m y) p q) =
      fun y => pd p (pd q (W.F m)) (W.S m y) := by
    ext y; simp [hess]
  rw [h]
  exact W.tame_comp_S ((((W.bound m hm).mild.2 q).pd p).mono (Finset.empty_subset _)) m

private lemma tame_trace_CMCM (C : Mat k) {m : ℕ} (hm : m ≤ L) :
    Tame (fun y => (C * W.hess m (W.S m y) * C * W.hess m (W.S m y)).trace) := by
  have h : (fun y => (C * W.hess m (W.S m y) * C * W.hess m (W.S m y)).trace) =
      fun y => ∑ p, ∑ t, ∑ r, ∑ q,
        C p q * W.hess m (W.S m y) q r * C r t * W.hess m (W.S m y) t p :=
    funext fun y => trace_CMCM_eq C (W.hess m (W.S m y))
  rw [h]
  refine Reg.sum Finset.univ fun p _ => Reg.sum Finset.univ fun t _ =>
    Reg.sum Finset.univ fun r _ => Reg.sum Finset.univ fun q _ => ?_
  exact (((W.tame_hess_entry hm q r).const_mul (C p q)).mul (reg_const (C r t))).mul
    (W.tame_hess_entry hm t p)

theorem T_le (A : W.chain.Direction) :
    A.T ≤ ν.radius ^ 4 * ∑ i ∈ Finset.range L, (W.a (i + 1) - W.a i) *
      dotM (W.aplus A i) (W.aplus A i) := by
  rw [W.T_eq A, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i < L := Finset.mem_range.mp hi
  have hdel : 0 ≤ W.a (i + 1) - W.a i := sub_nonneg.mpr (W.times.inc i hi').le
  have hpt : ∀ (s : ν.supp) (y : Fin L × Fin k → ℝ),
      (W.aplus A i * W.hess (i + 1) (W.S (i + 1) y) *
        W.aplus A i * W.hess (i + 1) (W.S (i + 1) y)).trace ≤
      ν.radius ^ 4 * dotM (W.aplus A i) (W.aplus A i) := fun _ y => by
    have hlo : (W.hess (i + 1) (W.S (i + 1) y) - (0 : ℝ) • ((0 : Mat k) * 0)).PosSemidef := by
      simpa using W.hess_posSemidef (by omega) (W.S (i + 1) y)
    exact (trace_sandwich (W.aplus_isHermitian A i) Matrix.PosSemidef.zero le_rfl
      hlo (W.radius_sub_hess_posSemidef (by omega) (W.S (i + 1) y))).2
  have hE : W.chain.E (fun _ y => (W.aplus A i * W.hess (i + 1) (W.S (i + 1) y) *
      W.aplus A i * W.hess (i + 1) (W.S (i + 1) y)).trace) ≤
      ν.radius ^ 4 * dotM (W.aplus A i) (W.aplus A i) := by
    have hmono := E_mono W.chain
      (W.chain.integrable_E fun _ => W.tame_trace_CMCM (W.aplus A i) (by omega))
      (W.chain.integrable_E fun _ => reg_const _) hpt
    rwa [E_const] at hmono
  calc (W.a (i + 1) - W.a i) * W.chain.E (fun _ y =>
        (W.aplus A i * W.hess (i + 1) (W.S (i + 1) y) *
          W.aplus A i * W.hess (i + 1) (W.S (i + 1) y)).trace)
      ≤ (W.a (i + 1) - W.a i) * (ν.radius ^ 4 * dotM (W.aplus A i) (W.aplus A i)) :=
        mul_le_mul_of_nonneg_left hE hdel
    _ = ν.radius ^ 4 * ((W.a (i + 1) - W.a i) * dotM (W.aplus A i) (W.aplus A i)) := by ring

private def alpha (x : Fin k → ℝ) : ℝ :=
  Real.exp (-(4 * ν.radius ^ 2 * W.total) - 2 * ν.radius * Real.sqrt (∑ p, x p ^ 2))

private lemma alpha_pos (x : Fin k → ℝ) : 0 < W.alpha x := Real.exp_pos _

private lemma alpha_le_one (x : Fin k → ℝ) : W.alpha x ≤ 1 := by
  have hR : 0 ≤ ν.radius := radius_nonneg ν
  have hB : 0 ≤ W.total := W.total_nonneg
  have hsq : 0 ≤ Real.sqrt (∑ p, x p ^ 2) := Real.sqrt_nonneg _
  refine Real.exp_le_one_iff.mpr ?_
  nlinarith [sq_nonneg ν.radius]

private lemma continuous_alpha : Continuous W.alpha :=
  Real.continuous_exp.comp (continuous_const.sub (continuous_const.mul
    (Real.continuous_sqrt.comp (continuous_finset_sum _ fun p _ => (continuous_apply p).pow 2))))

private lemma hessForm_tame {m : ℕ} (hm : m ≤ L) (e : Fin k → ℝ) :
    Tame (hessForm (W.F m) e) :=
  Reg.sum Finset.univ fun p _ => Reg.sum Finset.univ fun q _ =>
    ((((W.bound m hm).mild.2 q).pd p).mono (Finset.empty_subset _)).const_mul (e p * e q)

private lemma tilt_mono {m : ℕ} (hm : m < L) {φ ψ : (Fin k → ℝ) → ℝ}
    (hφ : Tame φ) (hψ : Tame ψ) (hle : ∀ x, φ x ≤ ψ x) (x : Fin k → ℝ) :
    W.tilt m φ x ≤ W.tilt m ψ x := by
  have hstep_tame : ∀ {θ : (Fin k → ℝ) → ℝ}, Tame θ →
      Tame (fun y => Real.exp (W.a m * W.F (m + 1) (x + (W.B m).mulVec y)) *
        θ (x + (W.B m).mulVec y)) := fun {θ} hθ => by
    have haff : ∀ y, x + (W.B m).mulVec y = affine (W.B m).transpose x y := fun y => by
      ext p
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, affine, Matrix.transpose_apply]
    have hcomp : (fun y => Real.exp (W.a m * W.F (m + 1) (x + (W.B m).mulVec y)) *
        θ (x + (W.B m).mulVec y)) =
        fun y => (fun z => Real.exp (W.a m * W.F (m + 1) z) * θ z)
          (affine (W.B m).transpose x y) :=
      funext fun y => by rw [haff y]
    rw [hcomp]
    exact Tame.comp_affine
      (((W.bound (m + 1) (by omega)).mild.const_mul (W.a m)).exp_tame.mul hθ) _ _
  simp only [tilt]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine integral_mono (hstep_tame hφ).integrable (hstep_tame hψ).integrable fun y => ?_
  exact mul_le_mul_of_nonneg_left (hle _) (Real.exp_pos _).le

private lemma pull_tame {φ : (Fin k → ℝ) → ℝ} :
    ∀ {n m : ℕ}, m + n ≤ L → Tame φ → Tame (W.pull φ n m)
  | 0, _, _, hφ => hφ
  | n + 1, m, hmn, hφ =>
      W.tilt_tame (by omega) (pull_tame (n := n) (m := m + 1) (by omega) hφ)

private lemma pull_hessForm_le (e : Fin k → ℝ) :
    ∀ n m, m + n ≤ L → ∀ x,
      W.pull (hessForm (W.F (m + n)) e) n m x ≤ hessForm (W.F m) e x
  | 0, _, _, _ => le_rfl
  | n + 1, m, hmn, x => by
      have ih : ∀ z, W.pull (hessForm (W.F (m + 1 + n)) e) n (m + 1) z ≤
          hessForm (W.F (m + 1)) e z :=
        pull_hessForm_le e n (m + 1) (by omega)
      have h1 : W.tilt m (W.pull (hessForm (W.F (m + 1 + n)) e) n (m + 1)) x ≤
          W.tilt m (hessForm (W.F (m + 1)) e) x :=
        W.tilt_mono (by omega) (W.pull_tame (by omega) (W.hessForm_tame (by omega) e))
          (W.hessForm_tame (by omega) e) ih x
      have h2 : W.tilt m (hessForm (W.F (m + 1)) e) x ≤ hessForm (W.F m) e x :=
        (step_bound (W.times.pos_all m (by omega)) (W.times.le_one m (by omega)) (W.B m)
          (W.bound (m + 1) (by omega)) (W.step m (by omega))).2.2 e x
      have hidx : m + (n + 1) = m + 1 + n := by omega
      rw [hidx]
      exact h1.trans h2

private lemma hessForm_last_eq (e x : Fin k → ℝ) :
    hessForm (W.F L) e x =
      ∑ s ∈ ν.supp, Real.exp (W.h s + ∑ p, s p * x p - W.F L x) *
        ((∑ p, e p * s p) - ∑ p, e p * pd p (W.F L) x) ^ 2 := by
  let Z : (Fin k → ℝ) → ℝ := fun u => ∑ s ∈ ν.supp, Real.exp (W.h s + ∑ p, s p * u p)
  let π : Vec k → (Fin k → ℝ) → ℝ := fun s u => Real.exp (W.h s + ∑ p, s p * u p - W.F L u)
  have hZ_pos : ∀ u, 0 < Z u := fun u =>
    Finset.sum_pos (fun s _ => Real.exp_pos _) ν.nonempty
  have hFL_eq : ∀ u, W.F L u = Real.log (Z u) := fun u => by
    rw [W.last u, FiniteLaw.terminal]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by rw [inner_toLp]
  have hExpFL : ∀ u, Real.exp (W.F L u) = Z u := fun u => by
    rw [hFL_eq u, Real.exp_log (hZ_pos u)]
  have hπ_eq : ∀ s u, π s u = (Z u)⁻¹ * Real.exp (W.h s + ∑ p, s p * u p) := fun s u => by
    dsimp [π]
    rw [Real.exp_sub, hExpFL u, div_eq_inv_mul]
  have hπ_sum : ∀ u, ∑ s ∈ ν.supp, π s u = 1 := fun u => by
    simp_rw [hπ_eq, ← Finset.mul_sum]
    exact inv_mul_cancel₀ (hZ_pos u).ne'
  have hpd1 : ∀ q u, pd q (W.F L) u = ∑ s ∈ ν.supp, π s u * s q := fun q u => by
    have hFL_fun : W.F L = fun v => ν.terminal W.h (WithLp.toLp 2 v) := funext W.last
    rw [hFL_fun, terminal_grad ν W.h q u, spinMean_apply]
    simp_rw [inner_toLp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hπ_eq, mul_assoc]
  have hpd2 : ∀ p q u, pd p (pd q (W.F L)) u =
      ∑ s ∈ ν.supp, π s u * (s p - pd p (W.F L) u) * s q := fun p q u => by
    have hpd1_fun : pd q (W.F L) = fun v => ∑ s ∈ ν.supp, π s v * s q := funext (hpd1 q)
    rw [hpd1_fun]
    have hlin_cd : ∀ s : Vec k, ContDiff ℝ 1 (fun v : Fin k → ℝ => ∑ r : Fin k, s r * v r) :=
      fun s => contDiff_finset_sum_aux Finset.univ fun r _ =>
        contDiff_const.mul (mild_coord (W := ∅) r).1
    have hfs_cd : ∀ s : Vec k, ContDiff ℝ 1 (fun v : Fin k → ℝ =>
        W.h s + (∑ r : Fin k, s r * v r) - W.F L v) := fun s =>
      (contDiff_const.add (hlin_cd s)).sub (W.bound L le_rfl).mild.1
    have hterm_cd : ∀ s ∈ ν.supp, ContDiff ℝ 1 (fun v : Fin k → ℝ => π s v * s q) := fun s _ =>
      (hfs_cd s).exp.mul contDiff_const
    rw [pd_finset_sum_aux ν.supp hterm_cd p u]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hmul : (fun v : Fin k → ℝ => π s v * s q) =
        fun v => s q * Real.exp (W.h s + (∑ r : Fin k, s r * v r) - W.F L v) := by
      ext v; dsimp [π]; ring
    have hpd_fs : pd p (fun v : Fin k → ℝ =>
        W.h s + (∑ r : Fin k, s r * v r) - W.F L v) u = s p - pd p (W.F L) u := by
      rw [pd_sub_aux (contDiff_const.add (hlin_cd s)) (W.bound L le_rfl).mild.1 p u,
        pd_add contDiff_const (hlin_cd s) p u, pd_const_aux, zero_add,
        pd_finset_sum_aux Finset.univ (fun r _ =>
          contDiff_const.mul (mild_coord (W := ∅) r).1) p u]
      have hlin : (∑ r : Fin k, pd p (fun v : Fin k → ℝ => s r * v r) u) = s p := by
        simp_rw [pd_const_mul_aux (mild_coord (W := ∅) _).1, pd_coord]
        simp
      rw [hlin]
    rw [hmul, pd_const_mul_aux (hfs_cd s).exp, pd_exp (hfs_cd s), hpd_fs]
    dsimp [π]
    ring
  set a : Vec k → ℝ := fun s => ∑ p, e p * s p
  set m : ℝ := ∑ p, e p * pd p (W.F L) x
  have hm_eq : m = ∑ s ∈ ν.supp, π s x * a s := by
    calc m = ∑ p, e p * ∑ s ∈ ν.supp, π s x * s p := by dsimp only [m]; simp_rw [hpd1]
      _ = ∑ p, ∑ s ∈ ν.supp, π s x * (e p * s p) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun s _ => by ring
      _ = ∑ s ∈ ν.supp, ∑ p, π s x * (e p * s p) := Finset.sum_comm
      _ = ∑ s ∈ ν.supp, π s x * a s :=
            Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
  have hhess : hessForm (W.F L) e x = ∑ s ∈ ν.supp, π s x * (a s - m) * a s := by
    simp only [hessForm]
    simp_rw [hpd2]
    calc ∑ p, ∑ q, e p * e q * ∑ s ∈ ν.supp, π s x * (s p - pd p (W.F L) x) * s q
        = ∑ p, ∑ q, ∑ s ∈ ν.supp, π s x * (e p * (s p - pd p (W.F L) x)) * (e q * s q) := by
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun s _ => by ring
      _ = ∑ p, ∑ s ∈ ν.supp, ∑ q, π s x * (e p * (s p - pd p (W.F L) x)) * (e q * s q) :=
            Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = ∑ s ∈ ν.supp, ∑ p, ∑ q, π s x * (e p * (s p - pd p (W.F L) x)) * (e q * s q) :=
            Finset.sum_comm
      _ = ∑ s ∈ ν.supp, π s x * (a s - m) * a s := by
            refine Finset.sum_congr rfl fun s _ => ?_
            have h1 : ∀ p, ∑ q, π s x * (e p * (s p - pd p (W.F L) x)) * (e q * s q) =
                π s x * (e p * (s p - pd p (W.F L) x)) * a s := fun p =>
              (Finset.mul_sum _ _ _).symm
            simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum]
            have h2 : ∑ p, e p * (s p - pd p (W.F L) x) = a s - m := by
              simp_rw [mul_sub, Finset.sum_sub_distrib]; rfl
            rw [h2]
  have hzero : ∑ s ∈ ν.supp, π s x * (a s - m) = 0 := by
    have h1 : (∑ s ∈ ν.supp, π s x * (a s - m)) =
        (∑ s ∈ ν.supp, π s x * a s) - m * ∑ s ∈ ν.supp, π s x := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [h1, ← hm_eq, hπ_sum x, mul_one, sub_self]
  rw [hhess]
  have hdiff : (∑ s ∈ ν.supp, π s x * (a s - m) * a s) -
      (∑ s ∈ ν.supp, π s x * (a s - m) ^ 2) = m * ∑ s ∈ ν.supp, π s x * (a s - m) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [hzero, mul_zero] at hdiff
  linarith

private lemma alpha_mul_cov_le_hessForm_last (hν : W.SpinLaw) (e x : Fin k → ℝ) :
    W.alpha x * (e ⬝ᵥ ν.cov.mulVec e) ≤ hessForm (W.F L) e x := by
  rw [W.hessForm_last_eq e x]
  set m : ℝ := ∑ p, e p * pd p (W.F L) x
  calc W.alpha x * (e ⬝ᵥ ν.cov.mulVec e)
      ≤ W.alpha x * ∑ s ∈ ν.supp, ν.weight s * ((∑ p, e p * s p) - m) ^ 2 :=
        mul_le_mul_of_nonneg_left (cov_quad_le ν e m) (W.alpha_pos x).le
    _ = ∑ s ∈ ν.supp, (W.alpha x * ν.weight s) * ((∑ p, e p * s p) - m) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring
    _ ≤ ∑ s ∈ ν.supp, Real.exp (W.h s + ∑ p, s p * x p - W.F L x) *
          ((∑ p, e p * s p) - m) ^ 2 := by
        refine Finset.sum_le_sum fun s hs => ?_
        exact mul_le_mul_of_nonneg_right (W.prob_ge hν ⟨s, hs⟩ x) (sq_nonneg _)

/-- The Hessian of a level dominates the covariance `V` of the spin. -/
theorem hess_ge (hν : W.SpinLaw) {i : ℕ} (hi : i < L) (y : Fin L × Fin k → ℝ) :
    (W.hess (i + 1) (W.S (i + 1) y) - W.chain.cond i (fun _ y =>
      Real.exp (-(4 * ν.radius ^ 2 * W.total) - 2 * ν.radius * Real.sqrt (∑ p, W.S L y p ^ 2))) y •
        ν.cov).PosSemidef := by
  refine posSemidef_of_quad
    (sub_smul_isHermitian (W.hess_isHermitian (by omega) _) (cov_isHermitian ν) _) fun e => ?_
  rw [dotProduct_mulVec_sub_smul, W.dotProduct_mulVec_hess]
  have h1 : W.chain.cond i (fun _ u => W.alpha (W.S L u)) y * (e ⬝ᵥ ν.cov.mulVec e) ≤
      W.chain.cond i (fun _ u => hessForm (W.F L) e (W.S L u)) y := by
    rw [← cond_mul_const W.chain i (fun _ u => W.alpha (W.S L u)) (e ⬝ᵥ ν.cov.mulVec e) y]
    refine cond_mono W.chain i y
      (fun s => integrable_splice_of_bounded W.chain i y s
        (f := fun u => W.alpha (W.S L u) * (e ⬝ᵥ ν.cov.mulVec e))
        ((W.continuous_alpha.comp (W.continuous_S L)).mul continuous_const)
        (C := |e ⬝ᵥ ν.cov.mulVec e|) fun u => by
          rw [abs_mul, abs_of_pos (W.alpha_pos _)]
          calc W.alpha (W.S L u) * |e ⬝ᵥ ν.cov.mulVec e|
              ≤ 1 * |e ⬝ᵥ ν.cov.mulVec e| :=
                mul_le_mul_of_nonneg_right (W.alpha_le_one _) (abs_nonneg _)
            _ = |e ⬝ᵥ ν.cov.mulVec e| := one_mul _)
      (fun s => (tame_comp_splice W.chain
        ((W.chain.mild_J s).exp_tame.mul (W.tame_comp_S (W.hessForm_tame le_rfl e) L)) i y).integrable)
      (fun _ u => W.alpha_mul_cov_le_hessForm_last hν e (W.S L u))
  have h2 : W.chain.cond i (fun _ u => hessForm (W.F L) e (W.S L u)) y ≤
      hessForm (W.F (i + 1)) e (W.S (i + 1) y) := by
    have hS := W.cond_S (W.hessForm_tame le_rfl e) (i := i) (j := L - 1) (by omega) (by omega) y
    have hL : L - 1 + 1 = L := by omega
    rw [hL] at hS
    rw [hS]
    have hpull := W.pull_hessForm_le e (L - 1 - i) (i + 1) (by omega) (W.S (i + 1) y)
    have hidx : i + 1 + (L - 1 - i) = L := by omega
    rwa [hidx] at hpull
  dsimp only [alpha] at h1
  linarith

private def alphaExp (ε : ℝ) (x : Fin k → ℝ) : ℝ :=
  -(4 * ν.radius ^ 2 * W.total) - 2 * ν.radius * Real.sqrt (ε + ∑ p, x p ^ 2)

private def alphaEps (ε : ℝ) (x : Fin k → ℝ) : ℝ := Real.exp (W.alphaExp ε x)

private lemma mild_alphaExp {ε : ℝ} (hε : 0 < ε) : Mild ∅ (W.alphaExp ε) := by
  have h : W.alphaExp ε = fun x =>
      -(4 * ν.radius ^ 2 * W.total) + (-2 * ν.radius) * Real.sqrt (ε + ∑ p, x p ^ 2) := by
    ext x; unfold alphaExp; ring
  rw [h]
  exact (mild_const _).add ((mild_sqrt_add_normSq hε).const_mul _)

private lemma alphaEps_le_alpha {ε : ℝ} (hε : 0 < ε) (x : Fin k → ℝ) :
    W.alphaEps ε x ≤ W.alpha x := by
  have hR : 0 ≤ ν.radius := radius_nonneg ν
  have hsq : Real.sqrt (∑ p, x p ^ 2) ≤ Real.sqrt (ε + ∑ p, x p ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  refine Real.exp_le_exp.mpr ?_
  dsimp [alphaExp]
  nlinarith

private lemma E_alphaExp_ge {ε : ℝ} (hε : 0 < ε) :
    -(8 * ν.radius ^ 2 * W.total) - 2 * ν.radius * Real.sqrt W.total -
      2 * ν.radius * Real.sqrt ε ≤ W.chain.E (fun _ y => W.alphaExp ε (W.S L y)) := by
  have hR : 0 ≤ ν.radius := radius_nonneg ν
  have hsqrt_tame : Chain.TameS (fun (_ : ν.supp) y => Real.sqrt (ε + ∑ p, W.S L y p ^ 2)) :=
    fun _ => W.tame_comp_S (mild_sqrt_add_normSq hε).tame L
  have hnorm_int : ∀ s, Integrable (fun y => Real.exp (W.chain.J s y) *
      Real.sqrt (∑ p, W.S L y p ^ 2)) (stdG (Fin L × Fin k)) := fun s => by
    have hdom := W.chain.integrable_E
      (fun _ => W.tame_comp_S (mild_sqrt_add_normSq (by norm_num : (0 : ℝ) < 1)).tame L) s
    have hcont : Continuous (fun y => Real.exp (W.chain.J s y) *
        Real.sqrt (∑ p, W.S L y p ^ 2)) :=
      (Real.continuous_exp.comp (W.chain.mild_J s).1.continuous).mul
        (Real.continuous_sqrt.comp (continuous_finset_sum _ fun p _ =>
          ((continuous_apply p).comp (W.continuous_S L)).pow 2))
    refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (Real.exp_pos _).le
  have hE_sqrt : W.chain.E (fun _ y => Real.sqrt (ε + ∑ p, W.S L y p ^ 2)) ≤
      Real.sqrt ε + W.chain.E (fun _ y => Real.sqrt (∑ p, W.S L y p ^ 2)) := by
    have hle : ∀ (s : ν.supp) (y : Fin L × Fin k → ℝ),
        Real.sqrt (ε + ∑ p, W.S L y p ^ 2) ≤
          Real.sqrt ε + Real.sqrt (∑ p, W.S L y p ^ 2) := fun _ y =>
      sqrt_add_le_sqrt_add_sqrt hε.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hmono := E_mono W.chain (W.chain.integrable_E hsqrt_tame)
      (fun s => by
        have h1 := W.chain.integrable_E (fun _ => reg_const (Real.sqrt ε)) s
        have h2 := hnorm_int s
        exact (h1.add h2).congr (Filter.Eventually.of_forall fun y => by
          rw [Pi.add_apply]; ring)) hle
    rwa [E_add W.chain (W.chain.integrable_E fun _ => reg_const (Real.sqrt ε)) hnorm_int,
      E_const] at hmono
  have hE_eq : W.chain.E (fun _ y => W.alphaExp ε (W.S L y)) =
      -(4 * ν.radius ^ 2 * W.total) -
        2 * ν.radius * W.chain.E (fun _ y => Real.sqrt (ε + ∑ p, W.S L y p ^ 2)) := by
    have hfun : (fun (_ : ν.supp) y => W.alphaExp ε (W.S L y)) =
        fun _ y => -(4 * ν.radius ^ 2 * W.total) -
          2 * ν.radius * Real.sqrt (ε + ∑ p, W.S L y p ^ 2) := rfl
    rw [hfun,
      E_sub W.chain (W.chain.integrable_E fun _ => reg_const _)
        (W.chain.integrable_E fun s => (hsqrt_tame s).const_mul _),
      E_const, E_const_mul]
  rw [hE_eq]
  have hbound : 2 * ν.radius * W.chain.E (fun _ y => Real.sqrt (ε + ∑ p, W.S L y p ^ 2)) ≤
      2 * ν.radius * (Real.sqrt ε + (Real.sqrt W.total + 2 * ν.radius * W.total)) :=
    mul_le_mul_of_nonneg_left (by linarith [W.mean_norm_S, hE_sqrt]) (by linarith)
  have hring : 2 * ν.radius * (Real.sqrt ε + (Real.sqrt W.total + 2 * ν.radius * W.total)) =
      4 * ν.radius ^ 2 * W.total + 2 * ν.radius * Real.sqrt W.total +
        2 * ν.radius * Real.sqrt ε := by ring
  linarith

theorem T_ge (hν : W.SpinLaw) (A : W.chain.Direction) {Z : Mat k} (hZ : Z.PosSemidef)
    (hZZ : Z * Z = ν.cov) :
    Real.exp (-(16 * ν.radius ^ 2 * W.total) - 4 * ν.radius * Real.sqrt W.total) *
      ∑ i ∈ Finset.range L, (W.a (i + 1) - W.a i) *
        dotM (Z * W.aplus A i * Z) (Z * W.aplus A i * Z) ≤ A.T := by
  have hS_nonneg : 0 ≤ ∑ i ∈ Finset.range L, (W.a (i + 1) - W.a i) *
      dotM (Z * W.aplus A i * Z) (Z * W.aplus A i * Z) := by
    refine Finset.sum_nonneg fun i hi => mul_nonneg
      (sub_nonneg.mpr (W.times.inc i (Finset.mem_range.mp hi)).le) ?_
    exact Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => mul_self_nonneg _
  have hcov_psd : ν.cov.PosSemidef := by
    rw [← hZZ]
    simpa [isHermitian_transpose hZ.isHermitian] using
      Matrix.PosSemidef.one.mul_mul_conjTranspose_same Z
  refine exp_le_of_forall_pos (c := 4 * ν.radius)
    (mul_nonneg (by norm_num) (radius_nonneg ν)) hS_nonneg fun ε hε => ?_
  rw [W.T_eq A, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i < L := Finset.mem_range.mp hi
  have hdel : 0 ≤ W.a (i + 1) - W.a i := sub_nonneg.mpr (W.times.inc i hi').le
  have hdot : 0 ≤ dotM (Z * W.aplus A i * Z) (Z * W.aplus A i * Z) :=
    Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => mul_self_nonneg _
  let mε : (Fin L × Fin k → ℝ) → ℝ :=
    W.chain.cond i (fun _ u => W.alphaEps ε (W.S L u))
  have hαε_tame : Chain.TameS (fun (_ : ν.supp) u => W.alphaEps ε (W.S L u)) :=
    fun _ => W.tame_comp_S (W.mild_alphaExp hε).exp_tame L
  have hmε_tame : Tame mε := W.chain.cond_tame hi' hαε_tame
  have hpt : ∀ (s : ν.supp) (y : Fin L × Fin k → ℝ),
      mε y ^ 2 * dotM (Z * W.aplus A i * Z) (Z * W.aplus A i * Z) ≤
        (W.aplus A i * W.hess (i + 1) (W.S (i + 1) y) *
          W.aplus A i * W.hess (i + 1) (W.S (i + 1) y)).trace := fun _ y => by
    have hmε0 : 0 ≤ mε y := cond_nonneg W.chain i y fun _ u => (Real.exp_pos _).le
    have hmle : mε y ≤ W.chain.cond i (fun _ u => W.alpha (W.S L u)) y := by
      refine cond_mono W.chain i y
        (fun s => (tame_comp_splice W.chain
          ((W.chain.mild_J s).exp_tame.mul (hαε_tame s)) i y).integrable)
        (fun s => integrable_splice_of_bounded W.chain i y s
          (f := fun u => W.alpha (W.S L u))
          (W.continuous_alpha.comp (W.continuous_S L))
          (C := 1) fun u => by
            rw [abs_of_pos (W.alpha_pos _)]
            exact W.alpha_le_one _)
        (fun _ u => W.alphaEps_le_alpha hε (W.S L u))
    have hlo : (W.hess (i + 1) (W.S (i + 1) y) - mε y • (Z * Z)).PosSemidef := by
      have h1 := W.hess_ge hν hi' y
      have h2 : ((W.chain.cond i (fun _ u => W.alpha (W.S L u)) y - mε y) • ν.cov).PosSemidef :=
        hcov_psd.smul (sub_nonneg.mpr hmle)
      have heq : (W.hess (i + 1) (W.S (i + 1) y) -
          W.chain.cond i (fun _ u => W.alpha (W.S L u)) y • ν.cov) +
          (W.chain.cond i (fun _ u => W.alpha (W.S L u)) y - mε y) • ν.cov =
          W.hess (i + 1) (W.S (i + 1) y) - mε y • (Z * Z) := by
        rw [hZZ, sub_smul]
        abel
      rw [← heq]
      exact h1.add h2
    exact (trace_sandwich (W.aplus_isHermitian A i) hZ hmε0 hlo
      (W.radius_sub_hess_posSemidef (by omega) (W.S (i + 1) y))).1
  have hEmε_sq_tame : Chain.TameS (fun (_ : ν.supp) y => mε y ^ 2) :=
    fun _ => by simpa [sq] using hmε_tame.mul hmε_tame
  have hE_le : W.chain.E (fun _ y => mε y ^ 2) *
      dotM (Z * W.aplus A i * Z) (Z * W.aplus A i * Z) ≤
      W.chain.E (fun _ y => (W.aplus A i * W.hess (i + 1) (W.S (i + 1) y) *
        W.aplus A i * W.hess (i + 1) (W.S (i + 1) y)).trace) := by
    have hmono := E_mono W.chain
      (W.chain.integrable_E fun s => by
        have : (fun y => mε y ^ 2 * dotM (Z * W.aplus A i * Z) (Z * W.aplus A i * Z)) =
            fun y => dotM (Z * W.aplus A i * Z) (Z * W.aplus A i * Z) * mε y ^ 2 := by
          ext y; ring
        rw [this]
        exact (hEmε_sq_tame s).const_mul _)
      (W.chain.integrable_E fun _ => W.tame_trace_CMCM (W.aplus A i) (by omega)) hpt
    have hpull : W.chain.E (fun _ y => mε y ^ 2 *
        dotM (Z * W.aplus A i * Z) (Z * W.aplus A i * Z)) =
        W.chain.E (fun _ y => mε y ^ 2) *
          dotM (Z * W.aplus A i * Z) (Z * W.aplus A i * Z) := by
      have : (fun (_ : ν.supp) y => mε y ^ 2 *
          dotM (Z * W.aplus A i * Z) (Z * W.aplus A i * Z)) =
          fun _ y => dotM (Z * W.aplus A i * Z) (Z * W.aplus A i * Z) * mε y ^ 2 := by
        ext _ y; ring
      rw [this, E_const_mul, mul_comm]
    rwa [hpull] at hmono
  have hEmε_ge : Real.exp (-(8 * ν.radius ^ 2 * W.total) - 2 * ν.radius * Real.sqrt W.total -
      2 * ν.radius * Real.sqrt ε) ≤ W.chain.E (fun _ y => mε y) := by
    have hcond : W.chain.E (fun _ y => mε y) =
        W.chain.E (fun _ y => W.alphaEps ε (W.S L y)) :=
      W.chain.E_cond hi' hαε_tame
    rw [hcond]
    have hjen := E_exp_ge W.chain
      (fun _ => W.tame_comp_S (W.mild_alphaExp hε).tame L) hαε_tame
    exact (Real.exp_le_exp.mpr (W.E_alphaExp_ge hε)).trans hjen
  have hEmε_sq_ge : Real.exp (-(16 * ν.radius ^ 2 * W.total) - 4 * ν.radius * Real.sqrt W.total -
      4 * ν.radius * Real.sqrt ε) ≤ W.chain.E (fun _ y => mε y ^ 2) := by
    set Lexp := Real.exp (-(8 * ν.radius ^ 2 * W.total) - 2 * ν.radius * Real.sqrt W.total -
      2 * ν.radius * Real.sqrt ε)
    have hpos : 0 ≤ Lexp := (Real.exp_pos _).le
    have hsq : Lexp ^ 2 ≤ (W.chain.E (fun _ y => mε y)) ^ 2 := by
      rw [sq Lexp, sq (W.chain.E (fun _ y => mε y))]
      exact mul_le_mul hEmε_ge hEmε_ge hpos (hpos.trans hEmε_ge)
    have hexp2 : Lexp ^ 2 =
        Real.exp (-(16 * ν.radius ^ 2 * W.total) - 4 * ν.radius * Real.sqrt W.total -
          4 * ν.radius * Real.sqrt ε) := by
      rw [sq Lexp]
      dsimp only [Lexp]
      rw [← Real.exp_add]
      congr 1; ring
    rw [hexp2] at hsq
    exact hsq.trans (E_sq_ge_sq_E W.chain fun _ => hmε_tame)
  calc Real.exp (-(16 * ν.radius ^ 2 * W.total) - 4 * ν.radius * Real.sqrt W.total -
          4 * ν.radius * Real.sqrt ε) *
        ((W.a (i + 1) - W.a i) * dotM (Z * W.aplus A i * Z) (Z * W.aplus A i * Z))
      = (W.a (i + 1) - W.a i) *
          (Real.exp (-(16 * ν.radius ^ 2 * W.total) - 4 * ν.radius * Real.sqrt W.total -
            4 * ν.radius * Real.sqrt ε) *
            dotM (Z * W.aplus A i * Z) (Z * W.aplus A i * Z)) := by ring
    _ ≤ (W.a (i + 1) - W.a i) *
          (W.chain.E (fun _ y => mε y ^ 2) *
            dotM (Z * W.aplus A i * Z) (Z * W.aplus A i * Z)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hEmε_sq_ge hdot) hdel
    _ ≤ (W.a (i + 1) - W.a i) * W.chain.E (fun _ y =>
          (W.aplus A i * W.hess (i + 1) (W.S (i + 1) y) *
            W.aplus A i * W.hess (i + 1) (W.S (i + 1) y)).trace) :=
        mul_le_mul_of_nonneg_left hE_le hdel

end Tower
end SpinGlass
