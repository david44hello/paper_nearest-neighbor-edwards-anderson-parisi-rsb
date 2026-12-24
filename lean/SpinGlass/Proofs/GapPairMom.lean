-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.GapPairMean

/-! The second moment of the conditional means of two spins on the path of (5.2). -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass.Gap

/-- The second moment at time `s`, as a matrix. -/
def momentAt (P : Mat 2) (G : Grid 2) (s : ℝ) (x : Vec 2) : Mat 2 :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (Grid.moment twoL twoT (Grid.index G s) P G x)

set_option synthInstance.maxHeartbeats 200000 in
instance clm_complete (k : ℕ) : CompleteSpace (Vec k →L[ℝ] Vec k) :=
  FiniteDimensional.complete ℝ (Vec k →L[ℝ] Vec k)

/-- The matrix of an operator. -/
def matOf {k : ℕ} (T : Vec k →L[ℝ] Vec k) : Mat k := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm T

theorem matOf_entry {k : ℕ} (T : Vec k →L[ℝ] Vec k) (i j : Fin k) :
    matOf T i j = (T (EuclideanSpace.single j 1)) i := by
  have h : T = Matrix.toEuclideanCLM (𝕜 := ℝ) (matOf T) := by
    rw [matOf]; exact ((Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply T).symm
  conv_rhs => rw [h]
  simp

theorem matOf_outer {k : ℕ} (A : Mat k) : matOf (Matrix.toEuclideanCLM (𝕜 := ℝ) A) = A :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm_apply_apply A

/-- Entries pass through a tilted mean. -/
theorem matOf_tilt {k : ℕ} {R C : ℝ} {F : Vec k → ℝ} (hF : LipW R F)
    {G : Vec k → Vec k →L[ℝ] Vec k} (hG : Continuous G ∧ ∀ x, ‖G x‖ ≤ C) (m : ℝ) (Q : Mat k)
    (x : Vec k) (i j : Fin k) :
    matOf (tiltStep m Q F G x) i j = tiltStep m Q F (fun y => matOf (G y) i j) x := by
  have h := tiltStep_clm ((EuclideanSpace.proj i : Vec k →L[ℝ] ℝ).comp
    (ContinuousLinearMap.apply ℝ (Vec k) (EuclideanSpace.single j (1 : ℝ)))) hF hG.1 hG.2 m Q x
  simp only [matOf_entry]
  exact h

theorem matOf_continuous {k : ℕ} (i j : Fin k) :
    Continuous fun T : Vec k →L[ℝ] Vec k => matOf T i j := by
  simp only [matOf_entry]
  exact ((EuclideanSpace.proj i : Vec k →L[ℝ] ℝ).comp
    (ContinuousLinearMap.apply ℝ (Vec k) (EuclideanSpace.single j (1 : ℝ)))).continuous

theorem outer_clm {k : ℕ} (c y : Vec k) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (outer c c) y = (inner ℝ c y : ℝ) • c := by
  ext i
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, outer, Matrix.of_apply,
    PiLp.inner_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by simp; ring

theorem moment_zero {k : ℕ} (f : Vec k → ℝ) (g : Vec k → Vec k) (P : Mat k) (G : Grid k) :
    Grid.moment f g 0 P G = fun x => Matrix.toEuclideanCLM (𝕜 := ℝ)
      (outer (Grid.condMean f g P G x) (Grid.condMean f g P G x)) := by
  cases G <;> rfl

theorem moment_bounded {k : ℕ} {R C : ℝ} {f : Vec k → ℝ} (hf : LipW R f) {g : Vec k → Vec k}
    (hg : Continuous g ∧ ∀ x, ‖g x‖ ≤ C) (i : ℕ) (P : Mat k) {G : Grid k}
    (hG : ∀ e ∈ G, 0 ≤ e.1) : ∃ D : ℝ,
    Continuous (Grid.moment f g i P G) ∧ ∀ x, ‖Grid.moment f g i P G x‖ ≤ D := by
  have hzero : ∀ (P : Mat k) (G : Grid k), (∀ e ∈ G, 0 ≤ e.1) → ∃ D : ℝ,
      Continuous (Grid.moment f g 0 P G) ∧ ∀ x, ‖Grid.moment f g 0 P G x‖ ≤ D := fun P G hG => by
    have hc := condMean_bounded hf hg P hG
    refine ⟨C * C, ?_, fun x => ?_⟩
    · rw [moment_zero]
      have h1 : Continuous fun A : Mat k => Matrix.toEuclideanCLM (𝕜 := ℝ) A :=
        LinearMap.continuous_of_finiteDimensional
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin k)).toAlgEquiv.toLinearMap
      refine h1.comp (continuous_matrix fun i j => ?_)
      have h2 : ∀ i, Continuous fun x => (Grid.condMean f g P G x) i := fun i =>
        (EuclideanSpace.proj i : Vec k →L[ℝ] ℝ).continuous.comp hc.1
      exact (h2 i).mul (h2 j)
    · rw [moment_zero]
      have hC : 0 ≤ C := (norm_nonneg _).trans (hc.2 x)
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
      rw [outer_clm, norm_smul]
      have h3 := norm_inner_le_norm (𝕜 := ℝ) (Grid.condMean f g P G x) y
      calc _ ≤ ‖Grid.condMean f g P G x‖ * ‖y‖ * ‖Grid.condMean f g P G x‖ :=
            mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
        _ ≤ C * ‖y‖ * C := mul_le_mul (mul_le_mul_of_nonneg_right (hc.2 x) (norm_nonneg _))
            (hc.2 x) (norm_nonneg _) (by positivity)
        _ = _ := by ring
  induction i generalizing P G with
  | zero => exact hzero P G hG
  | succ i ih =>
    cases G with
    | nil => exact hzero P [] hG
    | cons e l =>
      have h1 : ∀ e' ∈ l, 0 ≤ e'.1 := fun e' he => hG e' (by simp [he])
      obtain ⟨D, h2, h3⟩ := ih e.2 h1
      exact ⟨D, tiltStep_bounded _ (recursion_lip hf _ h1) h2 h3⟩

theorem momentAt_zero {P : Mat 2} {G : Grid 2} {s : ℝ} (h : Grid.index G s = 0) (x : Vec 2) :
    momentAt P G s x = outer (Grid.condMean twoL twoT P G x) (Grid.condMean twoL twoT P G x) := by
  rw [momentAt, h, moment_zero]
  exact matOf_outer _

theorem momentAt_cons {P q : Mat 2} {m s : ℝ} {G : Grid 2} (h : m ≤ s) (x : Vec 2) :
    momentAt P ((m, q) :: G) s x = matOf (tiltStep m ((2 : ℝ) • (q - P))
      (Grid.recursion twoL q G) (Grid.moment twoL twoT (Grid.index G s) q G) x) := by
  rw [momentAt, Grid.index, ite_eq_right (not_lt.mpr h)]
  rfl

theorem lev_ge : ∀ {l : Levels} {a p : ℝ}, Ok a p l →
    (∀ s, p ≤ levelAt p l s) ∧ Monotone (levelAt p l)
  | [], _, p, _ => ⟨fun _ => le_rfl, fun _ _ _ => le_rfl⟩
  | (m, q) :: l, _, p, hl => by
    obtain ⟨h1, h2⟩ := lev_ge hl.2.2.2
    refine ⟨fun s => ?_, fun s r hsr => ?_⟩
    · simp only [levelAt]; split_ifs
      · exact le_rfl
      · exact hl.2.2.1.trans (h1 s)
    · simp only [levelAt]; split_ifs with h3 h4 h4
      · exact le_rfl
      · exact hl.2.2.1.trans (h1 r)
      · linarith
      · exact h2 hsr

private theorem lev_first {l : Levels} {a p s : ℝ} (hl : Ok a p l) (hs : s ≤ a) :
    levelAt p l s = p := by
  cases l with
  | nil => rfl
  | cons e l => rw [levelAt, ite_eq_left (hs.trans_lt hl.1)]

/-- A separate step on matrices. -/
theorem plane_mat {m v R C D : ℝ} (hv : 0 ≤ v) {F : Vec 2 → ℝ} {f g h : ℝ → ℝ} (hf : Lip1 f)
    (hF : LipW R F) (hFf : ∀ y, F y = f (y 0) + f (y 1)) {G : Vec 2 → Vec 2 →L[ℝ] Vec 2}
    (hG : Continuous G ∧ ∀ x, ‖G x‖ ≤ C) (hg : Continuous g) (hgb : ∀ y, |g y| ≤ D)
    (hh : Continuous h) (hGg : ∀ y, matOf (G y) =
      !![g (y 0), h (y 0) * h (y 1); h (y 0) * h (y 1), g (y 1)]) (x : Vec 2) :
    matOf (tiltStep m (v • (1 : Mat 2)) F G x) =
      !![tilt m v f g (x 0), tilt m v f h (x 0) * tilt m v f h (x 1);
         tilt m v f h (x 0) * tilt m v f h (x 1), tilt m v f g (x 1)] := by
  have h00 := tiltStep_plane m hv hf hFf (G := fun y => g (y 0)) (g₀ := g) (g₁ := fun _ => 1) hg
    continuous_const (fun y => by simp) x
  have h11 := tiltStep_plane m hv hf hFf (G := fun y => g (y 1)) (g₀ := fun _ => 1) (g₁ := g)
    continuous_const hg (fun y => by simp) x
  have h01 := tiltStep_plane m hv hf hFf (G := fun y => h (y 0) * h (y 1)) hh hh
    (fun _ => rfl) x
  rw [tilt_const _ _ hf, mul_one] at h00
  rw [tilt_const _ _ hf, one_mul] at h11
  ext i j
  rw [matOf_tilt hF hG]
  simp only [hGg]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one]
  · exact h00
  · exact h01
  · exact h01
  · exact h11

/-- A shared step on matrices. -/
theorem line_mat {σ m v R C D : ℝ} (hv : 0 ≤ v) {F : Vec 2 → ℝ} {f g h : ℝ → ℝ} (hf : Lip1 f)
    (hF : LipW R F) (hFf : ∀ y : ℝ, F (y • dir σ) = 2 * f y) {G : Vec 2 → Vec 2 →L[ℝ] Vec 2}
    (hG : Continuous G ∧ ∀ x, ‖G x‖ ≤ C) (hh : Continuous h) (hhb : ∀ y, |h y| ≤ D)
    (hGg : ∀ y : ℝ, matOf (G (y • dir σ)) = sym2 (g y) (σ * h y)) (x : ℝ) :
    matOf (tiltStep m (v • outer (dir σ) (dir σ)) F G (x • dir σ)) =
      sym2 (tilt (m * 2) v f g x) (σ * tilt (m * 2) v f h x) := by
  have hl := fun i j : Fin 2 => tiltStep_line (dir σ) m 2 hv (lipW_cont hF) hFf
    (G := fun y => matOf (G y) i j) ((matOf_continuous i j).comp hG.1) x
  have ho := tilt_linear (m * 2) v hf hh hhb hh hhb σ 0 x
  simp only [zero_mul, add_zero] at ho
  ext i j
  rw [matOf_tilt hF hG, hl i j]
  simp only [hGg]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, sym2, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one]
  · exact ho
  · exact ho

theorem gam_abs {l : Levels} (h0 : ∀ e ∈ l, 0 ≤ e.1) (p V y : ℝ) : |gam p l V y| ≤ 1 := by
  have h := (gam_bounded h0 p V).2 y
  rw [abs_of_nonneg h.1]; exact h.2

theorem sep_moment {a p : ℝ} {l : Levels} (hl : Ok a p l) (ha : 0 ≤ a) (σ V s : ℝ) (x : Vec 2) :
    momentAt (sym2 (p / 2) (σ * (V / 2))) (sepGrid σ V l) s x =
      !![gam p l (levelAt p l s) (x 0), mean p l (x 0) * mean p l (x 1);
         mean p l (x 0) * mean p l (x 1), gam p l (levelAt p l s) (x 1)] := by
  have hfirst : Grid.index (sepGrid σ V l) s = 0 → levelAt p l s = p →
      momentAt (sym2 (p / 2) (σ * (V / 2))) (sepGrid σ V l) s x =
      !![gam p l (levelAt p l s) (x 0), mean p l (x 0) * mean p l (x 1);
         mean p l (x 0) * mean p l (x 1), gam p l (levelAt p l s) (x 1)] := fun h1 h2 => by
    rw [momentAt_zero h1, sep_condMean hl ha, h2, gam_start hl, gam_start hl]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [outer] <;> ring
  induction l generalizing a p x with
  | nil => exact hfirst rfl rfl
  | cons e l ih =>
    obtain ⟨m, q⟩ := e
    by_cases hs : s < m
    · refine hfirst ?_ ?_
      · simp only [sepGrid, Grid.index, ite_eq_left hs]
      · simp only [levelAt, ite_eq_left hs]
    · have hm : 0 < m := ha.trans_lt hl.1
      have hnn := hl.2.2.2.nonneg hm.le
      have hW := (lev_ge hl.2.2.2).1 s
      have hgb := gam_bounded hnn q (levelAt q l s)
      obtain ⟨D, hD⟩ := moment_bounded twoL_lip twoT_bounded (Grid.index (sepGrid σ V l) s)
        (sym2 (q / 2) (σ * (V / 2))) (sepGrid_nonneg (σ := σ) (V := V) hnn)
      have hih : ∀ y : Vec 2, matOf (Grid.moment twoL twoT (Grid.index (sepGrid σ V l) s)
          (sym2 (q / 2) (σ * (V / 2))) (sepGrid σ V l) y) =
          !![gam q l (levelAt q l s) (y 0), mean q l (y 0) * mean q l (y 1);
             mean q l (y 0) * mean q l (y 1), gam q l (levelAt q l s) (y 1)] := fun y =>
        ih hl.2.2.2 hm.le y fun h1 h2 => by
          rw [momentAt_zero h1, sep_condMean hl.2.2.2 hm.le, h2, gam_start hl.2.2.2,
            gam_start hl.2.2.2]
          ext i j
          fin_cases i <;> fin_cases j <;> simp [outer] <;> ring
      simp only [sepGrid]
      rw [momentAt_cons (not_lt.mp hs), inc_plane, plane_mat (sub_nonneg.mpr hl.2.2.1)
        (val_lip hnn q) (recursion_lip twoL_lip _ (sepGrid_nonneg hnn))
        (fun y => sep_recursion hl.2.2.2 hm.le σ V y) hD hgb.1 (gam_abs hnn q _)
        (mean_bounded hnn q).1 hih x]
      simp only [levelAt, ite_eq_right hs]
      rw [gam_cons hl hW]
      rfl

theorem pair_moment {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {a p : ℝ} {l : Levels} (hl : Ok a p l)
    (ha : 0 ≤ a) {V : ℝ} (hV : p ≤ V) {s : ℝ} (hs : s ∈ unitTime) (x : ℝ) :
    momentAt (sym2 (p / 2) (σ * (p / 2))) (pairGrid σ V l) s (x • dir σ) =
      sym2 (gam p l (diagAt (levelAt p l) V V s) x)
        (σ * gam p l (offAt (levelAt p l) V V s) x) := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  -- outer products of a multiple of the direction
  have hout : ∀ u : ℝ, outer (u • dir σ) (u • dir σ) = sym2 (u ^ 2) (σ * u ^ 2) := fun u => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [outer, sym2, dir]
    · ring
    · ring
    · ring
    · linear_combination u ^ 2 * hσ2
  -- the first stage, before any increment
  have hfirst : ∀ {a p : ℝ} {l : Levels}, Ok a p l → 0 ≤ a → p ≤ V → ∀ x : ℝ,
      Grid.index (pairGrid σ V l) s = 0 → diagAt (levelAt p l) V V s = p →
      offAt (levelAt p l) V V s = p →
      momentAt (sym2 (p / 2) (σ * (p / 2))) (pairGrid σ V l) s (x • dir σ) =
      sym2 (gam p l (diagAt (levelAt p l) V V s) x)
        (σ * gam p l (offAt (levelAt p l) V V s) x) := fun {a p l} hl ha hV x h1 h2 h3 => by
    rw [momentAt_zero h1, pair_condMean hσ hl ha hV, h2, h3, gam_start hl, hout]
  induction l generalizing a p x with
  | nil =>
    by_cases hs2 : s < 1 / 2
    · refine hfirst hl ha hV x ?_ ?_ ?_
      · simp only [pairGrid, Grid.index, ite_eq_left hs2]
      · simp only [diagAt, ite_eq_left hs2, levelAt, max_eq_left hV, min_eq_left hV]
      · simp only [offAt, ite_eq_left hs2, levelAt, min_eq_right hV]
    · obtain ⟨D, hD⟩ := moment_bounded twoL_lip twoT_bounded 0
        (sym2 (V / 2) (σ * (V / 2))) (G := []) (by simp)
      have hent : ∀ y : ℝ, matOf (Grid.moment twoL twoT 0 (sym2 (V / 2) (σ * (V / 2))) []
          (y • dir σ)) = sym2 (Real.tanh y ^ 2) (σ * Real.tanh y ^ 2) := fun y => by
        rw [moment_zero, matOf_outer]
        simp only [Grid.condMean]
        rw [twoT, odd_vec Real.tanh_neg hσ y, hout]
      have hts : ∀ y, |Real.tanh y ^ 2| ≤ 1 := fun y => by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_tanh_lt_one y).le
      simp only [pairGrid]
      rw [momentAt_cons (not_lt.mp hs2), inc_line hσ]
      change matOf (tiltStep (1 / 2) ((V - p) • outer (dir σ) (dir σ)) twoL
        (Grid.moment twoL twoT 0 (sym2 (V / 2) (σ * (V / 2))) []) (x • dir σ)) = _
      rw [line_mat (sub_nonneg.mpr hV) lcosh_lip
        twoL_lip (fun y => ?_) hD (tanh_continuous.pow 2) hts hent x,
        show (1 : ℝ) / 2 * 2 = 1 by norm_num]
      · simp only [diagAt, offAt, ite_eq_right hs2, levelAt, max_eq_left hV, gam]
        rfl
      · rw [twoL, (dir_apply σ y).1, (dir_apply σ y).2, even_sign lcosh_even hσ]; ring
  | cons e l ih =>
    obtain ⟨m, q⟩ := e
    have hm : 0 < m := ha.trans_lt hl.1
    have hnn := hl.2.2.2.nonneg hm.le
    have hΦ := val_lip hnn q
    have hmb := mean_bounded hnn q
    have hm2 : m / 2 * 2 = m := by ring
    have hlev := lev_ge hl.2.2.2
    by_cases hs1 : s < m / 2
    · -- all levels are still `p`
      have hs2 : s < 1 / 2 := by linarith [hl.2.1]
      have h1 : levelAt p ((m, q) :: l) s = p := by
        rw [levelAt, ite_eq_left (by linarith)]
      have h2 : levelAt p ((m, q) :: l) (2 * s) = p := by
        rw [levelAt, ite_eq_left (by linarith)]
      refine hfirst hl ha hV x ?_ ?_ ?_
      · simp only [pairGrid]; split_ifs <;> simp only [Grid.index, ite_eq_left hs1]
      · simp only [diagAt, ite_eq_left hs2, h1, h2, max_eq_left hV, min_eq_left hV]
      · simp only [offAt, ite_eq_left hs2, h2, min_eq_right hV]
    have hs1' : m / 2 ≤ s := not_lt.mp hs1
    have h2s : ∀ h : s < 1 / 2, levelAt p ((m, q) :: l) (2 * s) = levelAt q l (2 * s) := fun _ => by
      rw [levelAt, ite_eq_right (by linarith)]
    by_cases hVq : V ≤ q
    · have hrec := recursion_lip twoL_lip (sym2 (q / 2) (σ * (V / 2)))
        (sepGrid_nonneg (σ := σ) (V := V) hnn)
      have hu := tilt_bounded m (q - V) hΦ hmb.1 hmb.2
      have husq : ∀ y, |tilt m (q - V) (val q l) (mean q l) y ^ 2| ≤ 1 := fun y => by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hu.2 y)
      have hoff : offAt (levelAt p ((m, q) :: l)) V V s = V := by
        unfold offAt; split_ifs with h
        · rw [h2s h, min_eq_left (hVq.trans (hlev.1 _))]
        · rfl
      have hgV : gam p ((m, q) :: l) V x = tilt m (V - p) (hopf m (q - V) (val q l))
          (fun y => tilt m (q - V) (val q l) (mean q l) y ^ 2) x := by
        simp only [gam, ite_eq_left hVq]
      set G' : Grid 2 := (m, sym2 (q / 2) (σ * (V / 2))) :: sepGrid σ V l with hG'
      have hG'n : ∀ e ∈ G', 0 ≤ e.1 := fun e he => by
        rcases List.mem_cons.mp he with h | h
        · rw [h]; exact hm.le
        · exact sepGrid_nonneg hnn e h
      obtain ⟨D, hD⟩ := moment_bounded twoL_lip twoT_bounded (Grid.index G' s)
        (sym2 (V / 2) (σ * (V / 2))) hG'n
      have hrec' : ∀ y : ℝ, Grid.recursion twoL (sym2 (V / 2) (σ * (V / 2))) G' (y • dir σ) =
          2 * hopf m (q - V) (val q l) y := fun y => by
        simp only [hG', Grid.recursion]
        rw [inc_plane]
        exact (first_sep hσ hl.2.2.2 hm hVq y).1
      simp only [pairGrid, ite_eq_left hVq]
      rw [← hG', momentAt_cons hs1', inc_line hσ, hoff, hgV]
      by_cases hs3 : s < m
      · -- between the split and the first separate increment
        have hdiag : diagAt (levelAt p ((m, q) :: l)) V V s = V := by
          have h1 : levelAt p ((m, q) :: l) s = p := by rw [levelAt, ite_eq_left hs3]
          unfold diagAt; split_ifs with h
          · rw [h2s h, h1, max_eq_left hV, min_eq_right (hVq.trans (hlev.1 _))]
          · rw [h1, max_eq_left hV]
        have hent : ∀ y : ℝ, matOf (Grid.moment twoL twoT (Grid.index G' s)
            (sym2 (V / 2) (σ * (V / 2))) G' (y • dir σ)) =
            sym2 (tilt m (q - V) (val q l) (mean q l) y ^ 2)
              (σ * tilt m (q - V) (val q l) (mean q l) y ^ 2) := fun y => by
          have h1 : Grid.index G' s = 0 := by simp only [hG', Grid.index, ite_eq_left hs3]
          rw [h1, moment_zero, matOf_outer]
          simp only [hG', Grid.condMean]
          rw [inc_plane, (first_sep hσ hl.2.2.2 hm hVq y).2, hout]
        rw [line_mat (sub_nonneg.mpr hV) (hopf_lip hm.le (q - V) hΦ)
          (recursion_lip twoL_lip _ hG'n) hrec' hD (hu.1.pow 2) husq hent x, hm2, hdiag, hgV]
        rfl
      · -- after the first separate increment
        have hs3' : m ≤ s := not_lt.mp hs3
        have hdiag : diagAt (levelAt p ((m, q) :: l)) V V s = levelAt q l s := by
          have h1 : levelAt p ((m, q) :: l) s = levelAt q l s := by rw [levelAt, ite_eq_right hs3]
          have h3 : V ≤ levelAt q l s := hVq.trans (hlev.1 _)
          unfold diagAt; split_ifs with h
          · rw [h2s h, h1, max_eq_right h3, min_eq_right (hlev.2 (by linarith [hs.1]))]
          · rw [h1, max_eq_right h3]
        have hgb := gam_bounded hnn q (levelAt q l s)
        obtain ⟨D', hD'⟩ := moment_bounded twoL_lip twoT_bounded (Grid.index (sepGrid σ V l) s)
          (sym2 (q / 2) (σ * (V / 2))) (sepGrid_nonneg (σ := σ) (V := V) hnn)
        have hT := tilt_bounded m (q - V) hΦ hgb.1 (gam_abs hnn q _)
        have hent : ∀ y : ℝ, matOf (Grid.moment twoL twoT (Grid.index G' s)
            (sym2 (V / 2) (σ * (V / 2))) G' (y • dir σ)) =
            sym2 (tilt m (q - V) (val q l) (gam q l (levelAt q l s)) y)
              (σ * tilt m (q - V) (val q l) (mean q l) y ^ 2) := fun y => by
          have h1 := momentAt_cons (P := sym2 (V / 2) (σ * (V / 2)))
            (q := sym2 (q / 2) (σ * (V / 2))) (G := sepGrid σ V l) hs3' (y • dir σ)
          rw [inc_plane, plane_mat (sub_nonneg.mpr hVq) hΦ hrec
            (fun y => sep_recursion hl.2.2.2 hm.le σ V y) hD' hgb.1 (gam_abs hnn q _) hmb.1
            (fun z => sep_moment hl.2.2.2 hm.le σ V s z) (y • dir σ), (dir_apply σ y).1,
            (dir_apply σ y).2, even_sign (tilt_even m (q - V) (val_even q l) (gam_even q l _)) hσ,
            odd_sign (tilt_odd m (q - V) (val_even q l) (mean_odd q l)) hσ] at h1
          refine h1.trans ?_
          rw [sym2]
          congr 1
          ext i j
          fin_cases i <;> fin_cases j <;> simp <;> ring
        rw [line_mat (sub_nonneg.mpr hV) (hopf_lip hm.le (q - V) hΦ)
          (recursion_lip twoL_lip _ hG'n) hrec' hD (hu.1.pow 2) husq hent x, hm2, hdiag,
          tilt_tilt hm.le (sub_nonneg.mpr hV) (sub_nonneg.mpr hVq) hΦ hgb.1 (gam_abs hnn q _),
          gam_cons hl (hlev.1 s), show V - p + (q - V) = q - p by ring]
        rfl
    · -- the split comes later
      have hq : q ≤ V := (not_le.mp hVq).le
      set c := max (V - top q l) 0
      have hf : Lip1 fun y => val q l y + c / 2 := fun y z => by simpa using hΦ y z
      have hD0 : diagAt (levelAt p ((m, q) :: l)) V V s = diagAt (levelAt q l) V V s := by
        have h1 : max V (levelAt p ((m, q) :: l) s) = max V (levelAt q l s) := by
          rw [levelAt]; split_ifs with h
          · rw [max_eq_left hV, lev_first hl.2.2.2 h.le, max_eq_left hq]
          · rfl
        unfold diagAt; split_ifs with h
        · rw [h2s h, h1]
        · rw [h1]
      have hO0 : offAt (levelAt p ((m, q) :: l)) V V s = offAt (levelAt q l) V V s := by
        unfold offAt; split_ifs with h
        · rw [h2s h]
        · rfl
      have hDq : q ≤ diagAt (levelAt q l) V V s := by
        unfold diagAt; split_ifs
        · exact le_min (hlev.1 _) (hq.trans (le_max_left _ _))
        · exact hq.trans (le_max_left _ _)
      have hOq : q ≤ offAt (levelAt q l) V V s := by
        unfold offAt; split_ifs
        · exact le_min hq (hlev.1 _)
        · exact hq
      obtain ⟨D, hD⟩ := moment_bounded twoL_lip twoT_bounded (Grid.index (pairGrid σ V l) s)
        (sym2 (q / 2) (σ * (q / 2))) (pairGrid_nonneg (σ := σ) (V := V) hnn)
      simp only [pairGrid, ite_eq_right hVq]
      rw [momentAt_cons hs1', inc_line hσ, line_mat (sub_nonneg.mpr hl.2.2.1) hf
        (recursion_lip twoL_lip _ (pairGrid_nonneg hnn)) (fun y => ?_) hD
        (gam_bounded hnn q _).1 (gam_abs hnn q _) (fun y => ih hl.2.2.2 hm.le hq y) x, hm2,
        tilt_add_const, tilt_add_const, hD0, hO0, gam_cons hl hDq, gam_cons hl hOq]
      rw [pair_recursion hσ hl.2.2.2 hm.le hq y]; ring

end SpinGlass.Gap
