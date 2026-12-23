-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.RecDefs
public import SpinGlass.Proofs.RecGauss

/-! Conditional means under the law with density `exp J` are iterated tilted means. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SpinGlass.Tower
variable {k : ℕ} {ν : FiniteLaw k} {L : ℕ} (W : Tower ν L)

/-- Keep the increments up to number `i` and replace the later ones. -/
def splice (i : ℕ) (y z : Fin L × Fin k → ℝ) : Fin L × Fin k → ℝ :=
  fun α => if (α.1 : ℕ) ≤ i then y α else z α

theorem tilt_tame {m : ℕ} (hm : m < L) {φ : (Fin k → ℝ) → ℝ} (hφ : Tame φ) :
    Tame (W.tilt m φ) := by
  have hpre : Tame (fun x => Real.exp (-(W.a m * W.F m x))) := by
    simpa [neg_mul] using ((W.bound m hm.le).mild.const_mul (-W.a m)).exp_tame
  have hψ : Tame (fun z => Real.exp (W.a m * W.F (m + 1) z) * φ z) :=
    (((W.bound (m + 1) hm).mild.const_mul (W.a m)).exp_tame).mul hφ
  let A : Fin k ⊕ Fin k → Fin k → ℝ :=
    Sum.elim (fun j i => if j = i then 1 else 0) (fun j i => W.B m i j)
  have haff : ∀ x y : Fin k → ℝ, affine A 0 (Sum.elim x y) = x + (W.B m).mulVec y := by
    intro x y
    ext i
    simp [A, affine, Fintype.sum_sum_type, Matrix.mulVec, dotProduct]
  have hG : Tame (fun p : Fin k ⊕ Fin k → ℝ =>
      Real.exp (W.a m * W.F (m + 1) (affine A 0 p)) * φ (affine A 0 p)) :=
    hψ.comp_affine A 0
  have hdisj : (Finset.univ : Finset (Fin k)).disjSum (Finset.univ : Finset (Fin k)) =
      Finset.univ := by
    ext x; cases x <;> simp
  have hG' : Reg ((Finset.univ : Finset (Fin k)).disjSum (Finset.univ : Finset (Fin k)))
      (fun p : Fin k ⊕ Fin k → ℝ =>
        Real.exp (W.a m * W.F (m + 1) (affine A 0 p)) * φ (affine A 0 p)) := by
    rwa [hdisj]
  have hint : Tame (fun x => ∫ y, Real.exp (W.a m * W.F (m + 1) (x + (W.B m).mulVec y)) *
      φ (x + (W.B m).mulVec y) ∂stdG (Fin k)) := by
    simpa only [haff] using (reg_integral hG').1
  exact hpre.mul hint

private lemma tilt_one {m : ℕ} (hm : m < L) (x : Fin k → ℝ) :
    W.tilt m (fun _ => 1) x = 1 := by
  simp [tilt, ← W.step m hm x, ← Real.exp_add]

theorem pull_one (n m : ℕ) (h : m + n ≤ L) (x : Fin k → ℝ) :
    W.pull (fun _ => 1) n m x = 1 := by
  induction n generalizing m x with
  | zero => rfl
  | succ n ih =>
    have hfun : W.pull (fun _ => 1) n (m + 1) = fun _ => 1 :=
      funext fun z => ih (m + 1) (by omega) z
    simp only [pull, hfun]
    exact W.tilt_one (by omega) x

private lemma pull_tame {φ : (Fin k → ℝ) → ℝ} (hφ : Tame φ) (n m : ℕ) (h : m + n ≤ L) :
    Tame (W.pull φ n m) := by
  induction n generalizing m with
  | zero => exact hφ
  | succ n ih => exact W.tilt_tame (by omega) (ih (m + 1) (by omega))

private lemma pull_succ_right (φ : (Fin k → ℝ) → ℝ) (r m : ℕ) :
    W.pull φ (r + 1) m = W.pull (W.tilt (m + r) φ) r m := by
  induction r generalizing m with
  | zero => simp [pull]
  | succ r ih =>
    change W.tilt m (W.pull φ (r + 1) (m + 1)) =
      W.tilt m (W.pull (W.tilt (m + (r + 1)) φ) r (m + 1))
    rw [ih (m + 1)]
    have heq : m + 1 + r = m + (r + 1) := by omega
    rw [heq]

private lemma mild_sub {ι : Type} [Fintype ι] [DecidableEq ι] {U : Finset ι}
    {f g : (ι → ℝ) → ℝ} (hf : Mild U f) (hg : Mild U g) : Mild U (fun y => f y - g y) := by
  simpa [sub_eq_add_neg] using hf.add (hg.const_mul (-1))

private def Smat (m : ℕ) : (Fin L × Fin k) → Fin k → ℝ :=
  fun α i => if (α.1 : ℕ) < m then W.B α.1 i α.2 else 0

private lemma S_eq_affine (m : ℕ) (y : Fin L × Fin k → ℝ) :
    W.S m y = affine (W.Smat m) 0 y := by
  ext i
  simp only [S, affine, Smat, Pi.zero_apply, zero_add]
  refine Finset.sum_congr rfl fun α _ => ?_
  split_ifs <;> simp

private lemma comp_S_tame (m : ℕ) {ψ : (Fin k → ℝ) → ℝ} (hψ : Tame ψ) :
    Tame (fun y => ψ (W.S m y)) := by
  simpa only [W.S_eq_affine m] using hψ.comp_affine (W.Smat m) 0

private lemma S_mild (m : ℕ) (i : Fin k) : Mild ∅ (fun y => W.S m y i) := by
  have hfun : (fun y => W.S m y i) = fun y => ∑ α : Fin L × Fin k, W.Smat m α i * y α := by
    ext y
    rw [W.S_eq_affine m]
    simp [affine]
  rw [hfun]
  exact Mild.sum Finset.univ fun α _ => (mild_coord α).const_mul (W.Smat m α i)

private lemma F_S_mild (m : ℕ) (hm : m ≤ L) : Mild ∅ (fun y => W.F m (W.S m y)) :=
  (W.bound m hm).mild.comp (W.S_mild m)

private lemma g_mild (n : ℕ) (hn : n < L) : Mild ∅ (W.g n) := by
  have h1 : Mild ∅ (fun y => W.a n * W.F (n + 1) (W.S (n + 1) y)) :=
    (W.F_S_mild (n + 1) hn).const_mul (W.a n)
  have h2 : Mild ∅ (fun y => ∑ l ∈ Finset.range n,
      (W.a (l + 1) - W.a l) * W.F (l + 1) (W.S (l + 1) y)) :=
    Mild.sum (Finset.range n) fun l hl =>
      (W.F_S_mild (l + 1) (by rw [Finset.mem_range] at hl; omega)).const_mul _
  exact mild_sub (mild_sub h1 h2) (mild_const _)

private lemma J_mild (s : ν.supp) : Mild ∅ (W.J s) := by
  have h1 : Mild ∅ (fun y => ∑ i : Fin k, (s : Vec k) i * W.S L y i) :=
    Mild.sum Finset.univ fun i _ => (W.S_mild L i).const_mul _
  have h2 : Mild ∅ (fun y => ∑ l ∈ Finset.range L,
      (W.a (l + 1) - W.a l) * W.F (l + 1) (W.S (l + 1) y)) :=
    Mild.sum (Finset.range L) fun l hl =>
      (W.F_S_mild (l + 1) (by rw [Finset.mem_range] at hl; omega)).const_mul _
  exact mild_sub (mild_sub ((mild_const _).add h1) h2) (mild_const _)

private def spliceMat (i : ℕ) : (Fin L × Fin k) → (Fin L × Fin k) → ℝ :=
  fun β α => if ¬((α.1 : ℕ) ≤ i) ∧ β = α then 1 else 0

private def spliceOff (i : ℕ) (y : Fin L × Fin k → ℝ) : Fin L × Fin k → ℝ :=
  fun α => if (α.1 : ℕ) ≤ i then y α else 0

private lemma splice_eq_affine (i : ℕ) (y z : Fin L × Fin k → ℝ) :
    splice i y z = affine (spliceMat i) (spliceOff i y) z := by
  ext α
  simp only [splice, affine, spliceMat, spliceOff]
  by_cases h : (α.1 : ℕ) ≤ i <;> simp [h]

private lemma tame_comp_splice (i : ℕ) (y : Fin L × Fin k → ℝ)
    {H : (Fin L × Fin k → ℝ) → ℝ} (hH : Tame H) :
    Tame (fun z => H (splice i y z)) := by
  simpa only [splice_eq_affine i y] using hH.comp_affine (spliceMat i) (spliceOff i y)

private lemma S_zero (y : Fin L × Fin k → ℝ) : W.S 0 y = 0 := by
  ext i; simp [S]

private lemma S_congr {m : ℕ} {y y' : Fin L × Fin k → ℝ}
    (h : ∀ α : Fin L × Fin k, (α.1 : ℕ) < m → y α = y' α) :
    W.S m y = W.S m y' := by
  ext i
  simp only [S]
  refine Finset.sum_congr rfl fun α _ => ?_
  split_ifs with hlt
  · rw [h α hlt]
  · rfl

private lemma S_succ {m : ℕ} (hm : m < L) (y : Fin L × Fin k → ℝ) :
    W.S (m + 1) y = W.S m y + (W.B m).mulVec (fun j => y (⟨m, hm⟩, j)) := by
  ext i
  simp only [S, Pi.add_apply, Matrix.mulVec, dotProduct]
  have hsplit : ∀ α : Fin L × Fin k,
      (if (α.1 : ℕ) < m + 1 then W.B α.1 i α.2 * y α else 0) =
      (if (α.1 : ℕ) < m then W.B α.1 i α.2 * y α else 0) +
      (if α.1 = ⟨m, hm⟩ then W.B α.1 i α.2 * y α else 0) := by
    intro α
    by_cases h1 : (α.1 : ℕ) < m
    · have h2 : (α.1 : ℕ) < m + 1 := by omega
      have h3 : α.1 ≠ ⟨m, hm⟩ := fun h => by rw [h] at h1; exact Nat.lt_irrefl m h1
      simp [h1, h2, h3]
    · by_cases h3 : α.1 = ⟨m, hm⟩
      · have h2 : (α.1 : ℕ) < m + 1 := by rw [h3]; simp
        simp [h1, h2, h3]
      · have h2 : ¬((α.1 : ℕ) < m + 1) := by
          intro hlt
          apply h3
          exact Fin.ext (by change (α.1 : ℕ) = m; omega)
        simp [h1, h2, h3]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  rw [Fintype.sum_prod_type]
  have hterm : ∀ l : Fin L,
      (∑ j : Fin k, if l = ⟨m, hm⟩ then W.B l i j * y (l, j) else 0) =
      if l = ⟨m, hm⟩ then ∑ j : Fin k, W.B l i j * y (l, j) else 0 := by
    intro l
    split_ifs <;> simp
  simp_rw [hterm]
  simp

private lemma S_splice_le {i l : ℕ} (hl : l ≤ i + 1) (y z : Fin L × Fin k → ℝ) :
    W.S l (splice i y z) = W.S l y :=
  W.S_congr fun α hlt => by simp [splice, show (α.1 : ℕ) ≤ i by omega]

private lemma g_congr {i : ℕ} {y y' : Fin L × Fin k → ℝ}
    (h : ∀ α : Fin L × Fin k, (α.1 : ℕ) ≤ i → y α = y' α) :
    W.g i y = W.g i y' := by
  have hsum : ∑ l ∈ Finset.range i, (W.a (l + 1) - W.a l) * W.F (l + 1) (W.S (l + 1) y) =
      ∑ l ∈ Finset.range i, (W.a (l + 1) - W.a l) * W.F (l + 1) (W.S (l + 1) y') := by
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_range] at hl
    rw [W.S_congr (m := l + 1) fun α hlt => h α (by omega)]
  simp only [g, hsum, W.S_congr (m := i + 1) fun α hlt => h α (by omega)]

private lemma g_splice (i : ℕ) (y z : Fin L × Fin k → ℝ) :
    W.g i (splice i y z) = W.g i y :=
  W.g_congr fun α hle => by simp [splice, hle]

private lemma g_zero (y : Fin L × Fin k → ℝ) :
    W.g 0 y = -(W.a 0 * W.F 0 0) + W.a 0 * W.F 1 (W.S 1 y) := by
  simp only [g, Finset.range_zero, Finset.sum_empty]
  ring

private lemma g_succ (r : ℕ) (y : Fin L × Fin k → ℝ) :
    W.g (r + 1) y = W.g r y - W.a (r + 1) * W.F (r + 1) (W.S (r + 1) y) +
      W.a (r + 1) * W.F (r + 2) (W.S (r + 2) y) := by
  simp only [g, Finset.sum_range_succ]
  ring

private def replaceBlock (m : ℕ) (y : Fin L × Fin k → ℝ) (w : Fin k → ℝ) :
    Fin L × Fin k → ℝ :=
  fun α => if (α.1 : ℕ) = m then w α.2 else y α

private lemma S_replaceBlock_le {l m : ℕ} (hlm : l ≤ m) (y : Fin L × Fin k → ℝ)
    (w : Fin k → ℝ) :
    W.S l (replaceBlock m y w) = W.S l y :=
  W.S_congr fun α hlt => by simp [replaceBlock, show (α.1 : ℕ) ≠ m by omega]

private lemma S_replaceBlock_succ {m : ℕ} (hm : m < L) (y : Fin L × Fin k → ℝ)
    (w : Fin k → ℝ) :
    W.S (m + 1) (replaceBlock m y w) = W.S m y + (W.B m).mulVec w := by
  rw [W.S_succ hm, W.S_replaceBlock_le le_rfl]
  have hw : (fun j : Fin k => replaceBlock m y w (⟨m, hm⟩, j)) = w := by
    ext j; simp [replaceBlock]
  rw [hw]

private lemma g_replaceBlock_lt {r m : ℕ} (hrm : r < m) (y : Fin L × Fin k → ℝ)
    (w : Fin k → ℝ) :
    W.g r (replaceBlock m y w) = W.g r y :=
  W.g_congr fun α hle => by simp [replaceBlock, show (α.1 : ℕ) ≠ m by omega]

private lemma splice_replaceBlock {i n : ℕ} (hin : i < n) (y z : Fin L × Fin k → ℝ)
    (w : Fin k → ℝ) :
    splice i y (replaceBlock n z w) = replaceBlock n (splice i y z) w := by
  ext α
  simp only [splice, replaceBlock]
  split_ifs <;> first | rfl | omega

private lemma splice_splice {i j : ℕ} (hij : i ≤ j) (y z z' : Fin L × Fin k → ℝ) :
    splice i y (splice j z z') = splice j (splice i y z) z' := by
  ext α
  simp only [splice]
  split_ifs <;> first | rfl | omega

private lemma inner_toLp (s : Vec k) (x : Fin k → ℝ) :
    inner ℝ s (WithLp.toLp 2 x) = ∑ i : Fin k, s i * x i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.inner_apply]
  simp [mul_comm]

private lemma sum_exp_terminal (x : Fin k → ℝ) :
    ∑ s : ν.supp, Real.exp (W.h s + ∑ i, (s : Vec k) i * x i - W.F L x) = 1 := by
  have hpos : 0 < ∑ s ∈ ν.supp, Real.exp (W.h s + inner ℝ s (WithLp.toLp 2 x)) :=
    Finset.sum_pos (fun s _ => Real.exp_pos _) ν.nonempty
  have hFL : Real.exp (W.F L x) =
      ∑ s ∈ ν.supp, Real.exp (W.h s + inner ℝ s (WithLp.toLp 2 x)) := by
    rw [W.last x, FiniteLaw.terminal, Real.exp_log hpos]
  calc ∑ s : ν.supp, Real.exp (W.h s + ∑ i, (s : Vec k) i * x i - W.F L x)
      = ∑ s : ν.supp, Real.exp (W.h s + inner ℝ (s : Vec k) (WithLp.toLp 2 x)) *
          Real.exp (-W.F L x) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [inner_toLp, sub_eq_add_neg, Real.exp_add]
    _ = (∑ s : ν.supp, Real.exp (W.h s + inner ℝ (s : Vec k) (WithLp.toLp 2 x))) *
          Real.exp (-W.F L x) := by
          rw [← Finset.sum_mul]
    _ = (∑ s ∈ ν.supp, Real.exp (W.h s + inner ℝ s (WithLp.toLp 2 x))) *
          Real.exp (-W.F L x) := by
          congr 1
          exact Finset.sum_coe_sort ν.supp
            (fun u => Real.exp (W.h u + inner ℝ u (WithLp.toLp 2 x)))
    _ = Real.exp (W.F L x) * Real.exp (-W.F L x) := by rw [← hFL]
    _ = 1 := by simp [← Real.exp_add]

private lemma sum_exp_J (hL : 0 < L) (y : Fin L × Fin k → ℝ) :
    ∑ s : ν.supp, Real.exp (W.J s y) = Real.exp (W.g (L - 1) y) := by
  have hL1 : L - 1 + 1 = L := Nat.sub_add_cancel hL
  have htop : W.a L = 1 := W.times.top
  have hsum : ∑ l ∈ Finset.range L, (W.a (l + 1) - W.a l) * W.F (l + 1) (W.S (l + 1) y) =
      (∑ l ∈ Finset.range (L - 1), (W.a (l + 1) - W.a l) * W.F (l + 1) (W.S (l + 1) y)) +
      (W.a L - W.a (L - 1)) * W.F L (W.S L y) := by
    have h1 := Finset.sum_range_succ
      (fun l => (W.a (l + 1) - W.a l) * W.F (l + 1) (W.S (l + 1) y)) (L - 1)
    simpa [hL1] using h1
  have hJ : ∀ s : ν.supp, W.J s y =
      W.g (L - 1) y + (W.h s + ∑ i, (s : Vec k) i * W.S L y i - W.F L (W.S L y)) := by
    intro s
    simp only [J, g, hsum, hL1, htop]
    ring
  calc ∑ s : ν.supp, Real.exp (W.J s y)
      = ∑ s : ν.supp, Real.exp (W.g (L - 1) y) *
          Real.exp (W.h s + ∑ i, (s : Vec k) i * W.S L y i - W.F L (W.S L y)) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [hJ s, Real.exp_add]
    _ = Real.exp (W.g (L - 1) y) *
          ∑ s : ν.supp, Real.exp (W.h s + ∑ i, (s : Vec k) i * W.S L y i - W.F L (W.S L y)) := by
          rw [← Finset.mul_sum]
    _ = Real.exp (W.g (L - 1) y) := by rw [W.sum_exp_terminal (W.S L y), mul_one]

private lemma integral_stdG_sum {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {G : (ι ⊕ κ → ℝ) → ℝ} (hG : Tame G) :
    ∫ p, G p ∂stdG (ι ⊕ κ) = ∫ y, ∫ z, G (Sum.elim y z) ∂stdG κ ∂stdG ι := by
  let e : (ι ⊕ κ → ℝ) ≃ᵐ (ι → ℝ) × (κ → ℝ) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ κ => ℝ)
  have hmp : MeasurePreserving e (stdG (ι ⊕ κ)) ((stdG ι).prod (stdG κ)) :=
    MeasureTheory.measurePreserving_sumPiEquivProdPi (fun _ : ι ⊕ κ => gaussianReal 0 1)
  have he_symm : ∀ q : (ι → ℝ) × (κ → ℝ), e.symm q = Sum.elim q.1 q.2 := by
    intro q
    apply e.injective
    rw [e.apply_symm_apply]
    exact Prod.ext (funext fun _ => rfl) (funext fun _ => rfl)
  have hcont_elim : Continuous (fun q : (ι → ℝ) × (κ → ℝ) => Sum.elim q.1 q.2) :=
    continuous_pi fun x => by
      cases x with
      | inl i => exact (continuous_apply i).comp continuous_fst
      | inr j => exact (continuous_apply j).comp continuous_snd
  have hg_cont : Continuous (fun q : (ι → ℝ) × (κ → ℝ) => G (Sum.elim q.1 q.2)) :=
    (hG 0).1.comp hcont_elim
  have hcomp : (fun q : (ι → ℝ) × (κ → ℝ) => G (Sum.elim q.1 q.2)) ∘ e = G := by
    ext p
    change G (Sum.elim (e p).1 (e p).2) = G p
    rw [← he_symm (e p), e.symm_apply_apply]
  have hg_int : Integrable (fun q : (ι → ℝ) × (κ → ℝ) => G (Sum.elim q.1 q.2))
      ((stdG ι).prod (stdG κ)) := by
    rw [← hmp.map_eq, integrable_map_measure hg_cont.aestronglyMeasurable e.measurable.aemeasurable,
      hcomp]
    exact hG.integrable
  have hmap : ∫ q, G (Sum.elim q.1 q.2) ∂((stdG ι).prod (stdG κ)) = ∫ p, G p ∂stdG (ι ⊕ κ) := by
    rw [← hmp.map_eq, integral_map e.measurable.aemeasurable hg_cont.aestronglyMeasurable]
    change ∫ p, ((fun q : (ι → ℝ) × (κ → ℝ) => G (Sum.elim q.1 q.2)) ∘ e) p ∂stdG (ι ⊕ κ) = _
    rw [hcomp]
  rw [← hmap, integral_prod _ hg_int]

private lemma integral_stdG_replaceBlock (n : ℕ) {f : (Fin L × Fin k → ℝ) → ℝ} (hf : Tame f) :
    ∫ z, f z ∂stdG (Fin L × Fin k) =
      ∫ z, ∫ w, f (replaceBlock n z w) ∂stdG (Fin k) ∂stdG (Fin L × Fin k) := by
  let M : (Fin L × Fin k) → (Fin L × Fin k) → ℝ := fun β α => if β = α then 1 else 0
  let M' : ((Fin L × Fin k) ⊕ Fin k) → (Fin L × Fin k) → ℝ :=
    Sum.elim (fun β α => if (α.1 : ℕ) ≠ n ∧ β = α then 1 else 0)
      (fun j α => if (α.1 : ℕ) = n ∧ j = α.2 then 1 else 0)
  have hM_aff : ∀ z, affine M 0 z = z := by
    intro z; ext α; simp [M, affine]
  have hM'_aff : ∀ z w, affine M' 0 (Sum.elim z w) = replaceBlock n z w := by
    intro z w; ext α
    simp only [affine, M', replaceBlock, Pi.zero_apply, zero_add, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr]
    by_cases h : (α.1 : ℕ) = n <;> simp [h]
  have hcov : ∀ α α' : Fin L × Fin k,
      ∑ β, M β α * M β α' = ∑ β, M' β α * M' β α' := by
    intro α α'
    rw [Fintype.sum_sum_type]
    by_cases h : α = α'
    · subst h
      by_cases hα : (α.1 : ℕ) = n
      · simp [M, M', hα]
      · simp [M, M', hα]
    · have h1 : ∑ β, M β α * M β α' = 0 := by
        refine Finset.sum_eq_zero fun β _ => ?_
        by_cases hβ : β = α
        · subst hβ; simp [M, h]
        · simp [M, hβ]
      have h2 : ∑ β, M' (Sum.inl β) α * M' (Sum.inl β) α' = 0 := by
        refine Finset.sum_eq_zero fun β _ => ?_
        by_cases hβ : β = α
        · subst hβ; simp [M', h]
        · simp [M', hβ]
      have h3 : ∑ j, M' (Sum.inr j) α * M' (Sum.inr j) α' = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hα : (α.1 : ℕ) = n
        · by_cases hα' : (α'.1 : ℕ) = n
          · have h1eq : α.1 = α'.1 := Fin.ext (hα.trans hα'.symm)
            have h2ne : α.2 ≠ α'.2 := fun h2 => h (Prod.ext h1eq h2)
            by_cases hj : j = α.2
            · subst hj; simp [M', hα, hα', h2ne]
            · simp [M', hα, hj]
          · simp [M', hα']
        · simp [M', hα]
      rw [h1, h2, h3, add_zero]
  have heq := integral_affine_eq M M' hcov (hf 0).1
  simp_rw [hM_aff] at heq
  rw [heq, integral_stdG_sum (hf.comp_affine M' 0)]
  simp_rw [hM'_aff]

private lemma integral_stdG_splice (i : ℕ) {f : (Fin L × Fin k → ℝ) → ℝ} (hf : Tame f) :
    ∫ y, f y ∂stdG (Fin L × Fin k) =
      ∫ y, ∫ z, f (splice i y z) ∂stdG (Fin L × Fin k) ∂stdG (Fin L × Fin k) := by
  let M : (Fin L × Fin k) → (Fin L × Fin k) → ℝ := fun β α => if β = α then 1 else 0
  let M' : ((Fin L × Fin k) ⊕ (Fin L × Fin k)) → (Fin L × Fin k) → ℝ :=
    Sum.elim (fun β α => if (α.1 : ℕ) ≤ i ∧ β = α then 1 else 0)
      (fun β α => if ¬((α.1 : ℕ) ≤ i) ∧ β = α then 1 else 0)
  have hM_aff : ∀ y, affine M 0 y = y := by
    intro y; ext α; simp [M, affine]
  have hM'_aff : ∀ y z, affine M' 0 (Sum.elim y z) = splice i y z := by
    intro y z; ext α
    simp only [affine, M', splice, Pi.zero_apply, zero_add, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr]
    by_cases h : (α.1 : ℕ) ≤ i <;> simp [h]
  have hcov : ∀ α α' : Fin L × Fin k,
      ∑ β, M β α * M β α' = ∑ β, M' β α * M' β α' := by
    intro α α'
    rw [Fintype.sum_sum_type]
    by_cases h : α = α'
    · subst h
      by_cases hα : (α.1 : ℕ) ≤ i
      · have hα' : ¬(i < (α.1 : ℕ)) := by omega
        simp [M, M', hα, hα']
      · have hα' : i < (α.1 : ℕ) := by omega
        simp [M, M', hα, hα']
    · have h1 : ∑ β, M β α * M β α' = 0 := by
        refine Finset.sum_eq_zero fun β _ => ?_
        by_cases hβ : β = α
        · subst hβ; simp [M, h]
        · simp [M, hβ]
      have h2 : ∑ β, M' (Sum.inl β) α * M' (Sum.inl β) α' = 0 := by
        refine Finset.sum_eq_zero fun β _ => ?_
        by_cases hβ : β = α
        · subst hβ; simp [M', h]
        · simp [M', hβ]
      have h3 : ∑ β, M' (Sum.inr β) α * M' (Sum.inr β) α' = 0 := by
        refine Finset.sum_eq_zero fun β _ => ?_
        by_cases hβ : β = α
        · subst hβ; simp [M', h]
        · simp [M', hβ]
      rw [h1, h2, h3, add_zero]
  have heq := integral_affine_eq M M' hcov (hf 0).1
  simp_rw [hM_aff] at heq
  rw [heq, integral_stdG_sum (hf.comp_affine M' 0)]
  simp_rw [hM'_aff]

private lemma integral_one_step_zero (hL : 0 < L) (ψ : (Fin k → ℝ) → ℝ)
    (u : Fin L × Fin k → ℝ) :
    ∫ w, Real.exp (W.g 0 (replaceBlock 0 u w)) *
        ψ (W.S 1 (replaceBlock 0 u w)) ∂stdG (Fin k) =
      W.tilt 0 ψ 0 := by
  have hfun : (fun w => Real.exp (W.g 0 (replaceBlock 0 u w)) *
        ψ (W.S 1 (replaceBlock 0 u w))) =
      (fun w => Real.exp (-(W.a 0 * W.F 0 0)) *
        (Real.exp (W.a 0 * W.F 1 (0 + (W.B 0).mulVec w)) *
          ψ (0 + (W.B 0).mulVec w))) := by
    ext w
    rw [W.g_zero, W.S_replaceBlock_succ hL, W.S_zero, Real.exp_add, mul_assoc]
  rw [hfun, integral_const_mul]
  rfl

private lemma integral_g_zero (hL : 0 < L) {ψ : (Fin k → ℝ) → ℝ} (hψ : Tame ψ) :
    ∫ y, Real.exp (W.g 0 y) * ψ (W.S 1 y) ∂stdG (Fin L × Fin k) = W.tilt 0 ψ 0 := by
  have hf : Tame (fun y => Real.exp (W.g 0 y) * ψ (W.S 1 y)) :=
    ((W.g_mild 0 hL).exp_tame).mul (W.comp_S_tame 1 hψ)
  rw [integral_stdG_replaceBlock 0 hf]
  simp_rw [W.integral_one_step_zero hL ψ]
  simp

private lemma integral_one_step_succ {m : ℕ} (hm : m + 1 < L) (ψ : (Fin k → ℝ) → ℝ)
    (u : Fin L × Fin k → ℝ) :
    ∫ w, Real.exp (W.g (m + 1) (replaceBlock (m + 1) u w)) *
        ψ (W.S (m + 2) (replaceBlock (m + 1) u w)) ∂stdG (Fin k) =
      Real.exp (W.g m u) * W.tilt (m + 1) ψ (W.S (m + 1) u) := by
  have hfun : (fun w => Real.exp (W.g (m + 1) (replaceBlock (m + 1) u w)) *
        ψ (W.S (m + 2) (replaceBlock (m + 1) u w))) =
      (fun w => (Real.exp (W.g m u) *
        Real.exp (-(W.a (m + 1) * W.F (m + 1) (W.S (m + 1) u)))) *
        (Real.exp (W.a (m + 1) * W.F (m + 2) (W.S (m + 1) u + (W.B (m + 1)).mulVec w)) *
          ψ (W.S (m + 1) u + (W.B (m + 1)).mulVec w))) := by
    ext w
    rw [W.g_succ m, W.g_replaceBlock_lt (Nat.lt_succ_self m),
      W.S_replaceBlock_le le_rfl, W.S_replaceBlock_succ hm]
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_add]
    ring
  rw [hfun, integral_const_mul, mul_assoc]
  rfl

private lemma cond_pull_g (i r : ℕ) (hir : i + r < L)
    {ψ : (Fin k → ℝ) → ℝ} (hψ : Tame ψ) (y : Fin L × Fin k → ℝ) :
    ∫ z, Real.exp (W.g (i + r) (splice i y z)) * ψ (W.S (i + r + 1) (splice i y z))
      ∂stdG (Fin L × Fin k) =
    Real.exp (W.g i y) * W.pull ψ r (i + 1) (W.S (i + 1) y) := by
  induction r generalizing ψ with
  | zero =>
    have hfun : (fun z => Real.exp (W.g (i + 0) (splice i y z)) *
          ψ (W.S (i + 0 + 1) (splice i y z))) =
        fun _ => Real.exp (W.g i y) * ψ (W.S (i + 1) y) := by
      ext z
      simp only [Nat.add_zero]
      rw [W.g_splice, W.S_splice_le le_rfl]
    rw [hfun]
    simp [pull]
  | succ r ih =>
    have h1 : i + r + 1 < L := by omega
    have hH : Tame (fun u => Real.exp (W.g (i + r + 1) u) * ψ (W.S (i + r + 2) u)) :=
      ((W.g_mild (i + r + 1) h1).exp_tame).mul (W.comp_S_tame (i + r + 2) hψ)
    have hf : Tame (fun z => Real.exp (W.g (i + r + 1) (splice i y z)) *
        ψ (W.S (i + r + 2) (splice i y z))) :=
      tame_comp_splice i y hH
    have heq1 : i + (r + 1) = i + r + 1 := by omega
    have heq2 : i + r + 1 + 1 = i + r + 2 := by omega
    rw [heq1, heq2, integral_stdG_replaceBlock (i + r + 1) hf]
    have hinner : ∀ z : Fin L × Fin k → ℝ,
        ∫ w, Real.exp (W.g (i + r + 1) (splice i y (replaceBlock (i + r + 1) z w))) *
            ψ (W.S (i + r + 2) (splice i y (replaceBlock (i + r + 1) z w))) ∂stdG (Fin k) =
          Real.exp (W.g (i + r) (splice i y z)) *
            W.tilt (i + r + 1) ψ (W.S (i + r + 1) (splice i y z)) := by
      intro z
      simp_rw [splice_replaceBlock (show i < i + r + 1 by omega)]
      exact W.integral_one_step_succ h1 ψ (splice i y z)
    simp_rw [hinner]
    rw [ih (by omega) (W.tilt_tame h1 hψ), W.pull_succ_right ψ r (i + 1)]
    have heq3 : i + 1 + r = i + r + 1 := by omega
    rw [heq3]

private lemma cond_pull_top {φ : (Fin k → ℝ) → ℝ} (hφ : Tame φ) {i j : ℕ} (hij : i ≤ j)
    (hj : j < L) (y : Fin L × Fin k → ℝ) :
    ∫ z, Real.exp (W.g (L - 1) (splice i y z)) * φ (W.S (j + 1) (splice i y z))
      ∂stdG (Fin L × Fin k) =
    Real.exp (W.g i y) * W.pull φ (j - i) (i + 1) (W.S (i + 1) y) := by
  have hL1 : L - 1 < L := by omega
  have hH : Tame (fun u => Real.exp (W.g (L - 1) u) * φ (W.S (j + 1) u)) :=
    ((W.g_mild (L - 1) hL1).exp_tame).mul (W.comp_S_tame (j + 1) hφ)
  have hf : Tame (fun z => Real.exp (W.g (L - 1) (splice i y z)) *
      φ (W.S (j + 1) (splice i y z))) :=
    tame_comp_splice i y hH
  rw [integral_stdG_splice j hf]
  have hinner : ∀ z : Fin L × Fin k → ℝ,
      ∫ z', Real.exp (W.g (L - 1) (splice i y (splice j z z'))) *
          φ (W.S (j + 1) (splice i y (splice j z z'))) ∂stdG (Fin L × Fin k) =
        Real.exp (W.g j (splice i y z)) * φ (W.S (j + 1) (splice i y z)) := by
    intro z
    have hS : ∀ z', W.S (j + 1) (splice j (splice i y z) z') = W.S (j + 1) (splice i y z) :=
      fun z' => W.S_splice_le le_rfl (splice i y z) z'
    simp_rw [splice_splice hij, hS]
    rw [integral_mul_const]
    have hstep := W.cond_pull_g j (L - 1 - j) (by omega) (reg_const (1 : ℝ)) (splice i y z)
    have hL1' : j + (L - 1 - j) = L - 1 := by omega
    rw [hL1', W.pull_one (L - 1 - j) (j + 1) (by omega)] at hstep
    simp only [mul_one] at hstep
    rw [hstep]
  simp_rw [hinner]
  have hfinal := W.cond_pull_g i (j - i) (by omega) hφ y
  have hji : i + (j - i) = j := by omega
  rwa [hji] at hfinal

theorem cond_pull {φ : (Fin k → ℝ) → ℝ} (hφ : Tame φ) {i j : ℕ} (hij : i ≤ j) (hj : j < L)
    (y : Fin L × Fin k → ℝ) :
    ∑ s, ∫ z, Real.exp (W.J s (splice i y z)) * φ (W.S (j + 1) (splice i y z))
      ∂stdG (Fin L × Fin k) = Real.exp (W.g i y) * W.pull φ (j - i) (i + 1) (W.S (i + 1) y) := by
  have hint : ∀ s ∈ (Finset.univ : Finset ν.supp),
      Integrable (fun z => Real.exp (W.J s (splice i y z)) * φ (W.S (j + 1) (splice i y z)))
        (stdG (Fin L × Fin k)) := fun s _ =>
    (tame_comp_splice i y (((W.J_mild s).exp_tame).mul (W.comp_S_tame (j + 1) hφ))).integrable
  rw [← integral_finset_sum Finset.univ hint]
  have hfun : (fun z => ∑ s : ν.supp,
        Real.exp (W.J s (splice i y z)) * φ (W.S (j + 1) (splice i y z))) =
      (fun z => Real.exp (W.g (L - 1) (splice i y z)) * φ (W.S (j + 1) (splice i y z))) := by
    ext z
    rw [← Finset.sum_mul, W.sum_exp_J (by omega)]
  rw [hfun]
  exact W.cond_pull_top hφ hij hj y

theorem E_pull {φ : (Fin k → ℝ) → ℝ} (hφ : Tame φ) {j : ℕ} (hj : j ≤ L) :
    ∑ s, ∫ y, Real.exp (W.J s y) * φ (W.S j y) ∂stdG (Fin L × Fin k) = W.pull φ j 0 0 := by
  have hint : ∀ s ∈ (Finset.univ : Finset ν.supp),
      Integrable (fun y => Real.exp (W.J s y) * φ (W.S j y)) (stdG (Fin L × Fin k)) := fun s _ =>
    Tame.integrable (((W.J_mild s).exp_tame).mul (W.comp_S_tame j hφ))
  rw [← integral_finset_sum Finset.univ hint]
  cases j with
  | zero =>
    simp only [pull, W.S_zero]
    have hmul : (fun y => ∑ s : ν.supp, Real.exp (W.J s y) * φ 0) =
        (fun y => (∑ s : ν.supp, Real.exp (W.J s y)) * φ 0) := by
      ext y; rw [← Finset.sum_mul]
    rw [hmul, integral_mul_const]
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · have hsum : ∀ y : Fin 0 × Fin k → ℝ, ∑ s : ν.supp, Real.exp (W.J s y) = 1 := by
        intro y
        have hJ : ∀ s : ν.supp,
            W.J s y = W.h s + ∑ i, (s : Vec k) i * (0 : Fin k → ℝ) i - W.F 0 0 := by
          intro s
          simp only [J, W.S_zero, Finset.range_zero, Finset.sum_empty, W.times.top]
          ring
        simp_rw [hJ]
        exact W.sum_exp_terminal 0
      simp_rw [hsum]
      simp
    · simp_rw [W.sum_exp_J hL]
      have hg_tame : Tame (fun y => Real.exp (W.g (L - 1) y)) :=
        (W.g_mild (L - 1) (by omega)).exp_tame
      rw [integral_stdG_splice 0 hg_tame]
      have hinner : ∀ y : Fin L × Fin k → ℝ,
          ∫ z, Real.exp (W.g (L - 1) (splice 0 y z)) ∂stdG (Fin L × Fin k) =
            Real.exp (W.g 0 y) := by
        intro y
        have h := W.cond_pull_top (reg_const (1 : ℝ)) (le_refl 0) hL y
        simpa [pull] using h
      simp_rw [hinner]
      have h0 := W.integral_g_zero hL (reg_const (1 : ℝ))
      rw [W.tilt_one hL] at h0
      simp only [mul_one] at h0
      rw [h0, one_mul]
  | succ j' =>
    have hL : 0 < L := by omega
    have hfun : (fun y => ∑ s : ν.supp, Real.exp (W.J s y) * φ (W.S (j' + 1) y)) =
        (fun y => Real.exp (W.g (L - 1) y) * φ (W.S (j' + 1) y)) := by
      ext y; rw [← Finset.sum_mul, W.sum_exp_J hL]
    rw [hfun]
    have hf : Tame (fun y => Real.exp (W.g (L - 1) y) * φ (W.S (j' + 1) y)) :=
      ((W.g_mild (L - 1) (by omega)).exp_tame).mul (W.comp_S_tame (j' + 1) hφ)
    rw [integral_stdG_splice 0 hf]
    have hinner : ∀ y : Fin L × Fin k → ℝ,
        ∫ z, Real.exp (W.g (L - 1) (splice 0 y z)) * φ (W.S (j' + 1) (splice 0 y z))
          ∂stdG (Fin L × Fin k) =
          Real.exp (W.g 0 y) * W.pull φ j' 1 (W.S 1 y) := by
      intro y
      have h := W.cond_pull_top hφ (Nat.zero_le j') (by omega) y
      simpa using h
    simp_rw [hinner]
    exact W.integral_g_zero hL (W.pull_tame hφ j' 1 (by omega))

end SpinGlass.Tower
