-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.GapLaw

/-! The symmetric law with the same product mean has the smaller value. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass.Gap

private theorem spin_corner {s : Vec 2} (hs : s ∈ spinPairs) : ∃ b, s = corner b := by
  refine ⟨(decide (s 0 = 1), decide (s 1 = 1)), ?_⟩
  ext i
  fin_cases i
  · rcases hs 0 with h3 | h3 <;> simp [corner, signVal, h3] <;> norm_num
  · rcases hs 1 with h3 | h3 <;> simp [corner, signVal, h3] <;> norm_num

/-- Means under a law on the four spin values, as sums over these values. -/
theorem sum_corner {ν : FiniteLaw 2} (hν : ∀ s ∈ ν.supp, s ∈ spinPairs) (F : Vec 2 → ℝ) :
    ∑ s ∈ ν.supp, ν.weight s * F s = ∑ b, ν.mass (corner b) * F (corner b) := by
  classical
  have h1 : ν.supp ⊆ Finset.univ.image corner := fun s hs => by
    obtain ⟨b, rfl⟩ := spin_corner (hν s hs)
    exact Finset.mem_image_of_mem _ (Finset.mem_univ b)
  rw [← Finset.sum_image (f := fun s => ν.mass s * F s) corner_inj.injOn,
    ← Finset.sum_subset h1 fun s _ hs => by rw [FiniteLaw.mass, ite_eq_right hs, zero_mul]]
  exact Finset.sum_congr rfl fun s hs => by rw [FiniteLaw.mass, ite_eq_left hs]

theorem mass_nonneg (ν : FiniteLaw 2) (s : Vec 2) : 0 ≤ ν.mass s := by
  rw [FiniteLaw.mass]; split_ifs with h
  · exact (ν.pos s h).le
  · exact le_rfl

theorem pairLaw_mass_sum (v : ℝ) (F : Vec 2 → ℝ) :
    ∑ s ∈ (pairLaw v).supp, (pairLaw v).weight s * F s =
      ∑ b, pairWeight v (corner b) * F (corner b) := pairLaw_sum v F

theorem corner_mem_supp {v : ℝ} (b : Bool × Bool) :
    corner b ∈ (pairLaw v).supp ↔ 0 < pairWeight v (corner b) := by
  classical
  change corner b ∈ (Finset.univ.image corner).filter (fun s => 0 < pairWeight v s) ↔ _
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_image_of_mem _ (Finset.mem_univ b), h⟩⟩

theorem terminal_sub {ν ν' : FiniteLaw 2} (h : ν.supp ⊆ ν'.supp) (g : Vec 2 → ℝ) (x : Vec 2) :
    ν.terminal g x ≤ ν'.terminal g x :=
  Real.log_le_log (Finset.sum_pos (fun _ _ => Real.exp_pos _) ν.nonempty)
    (Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => (Real.exp_pos _).le)

theorem objective_bdd {k : ℕ} (ν : FiniteLaw k) {l : Grid k} (hl : l.Valid) :
    BddBelow (range fun h => ν.objective l h) := by
  obtain ⟨ψ, p, hc⟩ := exists_convex ν
  obtain ⟨h₀, h0⟩ := hc.exists_min l hl
  exact ⟨_, by rintro _ ⟨h, rfl⟩; exact h0 h⟩

theorem valid_nonneg {k : ℕ} {l : Grid k} (hl : l.Valid) : ∀ e ∈ l, 0 ≤ e.1 := by
  have key : ∀ {l : Grid k} {t : ℝ} {P : Mat k}, 0 ≤ t → Grid.After t P l → ∀ e ∈ l, 0 ≤ e.1 := by
    intro l
    induction l with
    | nil => simp
    | cons e l ih =>
      intro t P ht h e' he
      have h1 : 0 ≤ e.1 := ht.trans h.1.le
      rcases List.mem_cons.mp he with h2 | h2
      · rw [h2]; exact h1
      · exact ih h1 h.2.2.2 e' h2
  cases l with
  | nil => simp
  | cons e l =>
    intro e' he
    rcases List.mem_cons.mp he with h2 | h2
    · rw [h2]; exact hl.1
    · exact key hl.1 hl.2.2.2 e' h2

theorem lipW_mono {k : ℕ} {R R' : ℝ} {f : Vec k → ℝ} (h : R ≤ R') (hf : LipW R f) : LipW R' f :=
  fun x y => (hf x y).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

private theorem corner_neg (b : Bool × Bool) : -corner b = corner (!b.1, !b.2) := by
  rcases b with ⟨b, d⟩
  ext i
  fin_cases i <;> cases b <;> cases d <;> simp [corner, signVal]

private theorem corner_prod (b : Bool × Bool) :
    corner b 0 * corner b 1 = signVal b.1 * signVal b.2 := rfl

/-- The support of the symmetric law is symmetric. -/
private theorem supp_neg {v : ℝ} {s : Vec 2} (hs : s ∈ (pairLaw v).supp) :
    -s ∈ (pairLaw v).supp := by
  obtain ⟨b, rfl⟩ := spin_corner (pairLaw_supp v s hs)
  rw [corner_mem_supp] at hs
  rw [corner_neg, corner_mem_supp]
  rcases b with ⟨b, d⟩
  revert hs
  cases b <;> cases d <;> simp [pairWeight, corner, signVal]

/-- The Cauchy-Schwarz inequality for the terminal function at the mean of `h` and its
reflection. -/
private theorem terminal_mid (v : ℝ) (h : Vec 2 → ℝ) (x : Vec 2) :
    (pairLaw v).terminal (fun s => (h s + h (-s)) / 2) x ≤
      ((pairLaw v).terminal h x + (pairLaw v).terminal h (-x)) / 2 := by
  set S := (pairLaw v).supp
  have hne := (pairLaw v).nonempty
  have hpos : ∀ F : Vec 2 → ℝ, 0 < ∑ s ∈ S, Real.exp (F s) := fun F =>
    Finset.sum_pos (fun _ _ => Real.exp_pos _) hne
  have hrefl : ∑ s ∈ S, Real.exp (h (-s) + inner ℝ s x) =
      ∑ s ∈ S, Real.exp (h s + inner ℝ s (-x)) := by
    refine Finset.sum_nbij' (fun s => -s) (fun s => -s) (fun s hs => supp_neg hs)
      (fun s hs => supp_neg hs) (fun s _ => neg_neg s) (fun s _ => neg_neg s) fun s _ => ?_
    rw [inner_neg_neg]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun s => Real.exp ((h s + inner ℝ s x) / 2)) fun s => Real.exp ((h (-s) + inner ℝ s x) / 2)
  have h1 : ∀ y : ℝ, Real.exp (y / 2) ^ 2 = Real.exp y := fun y => by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  simp only [h1, ← Real.exp_add] at hcs
  have h2 : ∀ s : Vec 2, (h s + inner ℝ s x) / 2 + (h (-s) + inner ℝ s x) / 2 =
      (h s + h (-s)) / 2 + inner ℝ s x := fun s => by ring
  simp only [h2] at hcs
  rw [hrefl] at hcs
  have h3 := Real.log_le_log (pow_pos (hpos _) 2) hcs
  rw [Real.log_pow, Real.log_mul (hpos _).ne' (hpos _).ne'] at h3
  simp only [FiniteLaw.terminal]
  push_cast at h3
  linarith

theorem second_eq {ν : FiniteLaw 2} (hν : ∀ s ∈ ν.supp, s ∈ spinPairs) :
    ν.second = sym2 1 (∑ s ∈ ν.supp, ν.weight s * (s 0 * s 1)) := by
  have h1 : ∀ i : Fin 2, ∑ s ∈ ν.supp, ν.weight s * (s i * s i) = 1 := fun i => by
    rw [← ν.total]
    refine Finset.sum_congr rfl fun s hs => ?_
    rcases hν s hs i with h | h <;> rw [h] <;> ring
  ext i j
  rw [FiniteLaw.second, Matrix.sum_apply]
  simp only [Matrix.smul_apply, outer, Matrix.of_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j
  · simpa [sym2] using h1 0
  · simp [sym2]
  · simp [sym2, mul_comm]
  · simpa [sym2] using h1 1

theorem pairLaw_le {ν : FiniteLaw 2} (hν : ∀ s ∈ ν.supp, s ∈ spinPairs) {l : Grid 2}
    (hl : l.Valid) :
    (pairLaw (∑ s ∈ ν.supp, ν.weight s * (s 0 * s 1))).stepValue l ≤ ν.stepValue l := by
  set v := ∑ s ∈ ν.supp, ν.weight s * (s 0 * s 1) with hv
  have hv1 : |v| ≤ 1 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← ν.total]
    refine Finset.sum_le_sum fun s hs => ?_
    have h3 : |s 0 * s 1| = 1 := by
      rcases hν s hs 0 with h4 | h4 <;> rcases hν s hs 1 with h5 | h5 <;> rw [h4, h5] <;> norm_num
    rw [abs_mul, h3, mul_one, abs_of_pos (ν.pos s hs)]
  have hnn := valid_nonneg hl
  -- the weights of the symmetric law
  have hw : ∀ b : Bool × Bool, pairWeight v (corner b) =
      (ν.mass (corner b) + ν.mass (corner (!b.1, !b.2))) / 2 := by
    have h1 := sum_corner hν fun _ => 1
    have h2 := sum_corner hν fun s => s 0 * s 1
    simp only [mul_one] at h1
    rw [ν.total] at h1
    rw [← hv] at h2
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, corner_prod] at h1 h2
    rintro ⟨b, d⟩
    rw [pairWeight, clip_eq hv1, corner_prod]
    cases b <;> cases d <;> simp [signVal] at h2 ⊢ <;> linarith
  have hsub : ν.supp ⊆ (pairLaw v).supp := fun s hs => by
    obtain ⟨b, rfl⟩ := spin_corner (hν s hs)
    rw [corner_mem_supp, hw b]
    have h1 : 0 < ν.mass (corner b) := by
      rw [FiniteLaw.mass, ite_eq_left hs]; exact ν.pos _ hs
    linarith [mass_nonneg ν (corner (!b.1, !b.2))]
  have hsec : (pairLaw v).second = ν.second := by rw [pairLaw_second hv1, second_eq hν]
  have key : ∀ h : Vec 2 → ℝ, ν.objective l (fun s => (h s + h (-s)) / 2) ≤
      (pairLaw v).objective l h := fun h => by
    set R := max ν.radius (pairLaw v).radius
    have hL1 : ∀ g, LipW R (ν.terminal g) := fun g =>
      lipW_mono (le_max_left _ _) (terminal_lip ν g)
    have hL2 : ∀ g, LipW R ((pairLaw v).terminal g) := fun g =>
      lipW_mono (le_max_right _ _) (terminal_lip _ g)
    have hL3 : LipW R fun x => (pairLaw v).terminal h (-x) := fun x y => by
      have h1 := hL2 h (-x) (-y)
      rwa [← neg_sub', norm_neg] at h1
    have hL4 : LipW R fun x => ((pairLaw v).terminal h x + (pairLaw v).terminal h (-x)) / 2 :=
      fun x y => by
        have h1 := abs_le.mp (hL2 h x y); have h2 := abs_le.mp (hL3 x y)
        rw [abs_le]; constructor <;> linarith
    have h1 := recursion_mono (hL1 fun s => (h s + h (-s)) / 2) (hL2 _)
      (terminal_sub hsub _) 0 hnn 0
    have h2 := recursion_mono (hL2 fun s => (h s + h (-s)) / 2) hL4 (terminal_mid v h) 0 hnn 0
    have h3 := recursion_midpoint (hL2 h) hL3 0 hnn 0
    rw [recursion_neg, neg_zero] at h3
    have h4 : ν.field (fun s => (h s + h (-s)) / 2) = (pairLaw v).field h := by
      rw [FiniteLaw.field, FiniteLaw.field, sum_corner hν, pairLaw_mass_sum]
      simp only [hw, corner_neg, Fintype.sum_prod_type, Fintype.sum_bool, Bool.not_true,
        Bool.not_false]
      ring
    rw [FiniteLaw.objective, FiniteLaw.objective, h4]
    linarith
  have hinf : (⨅ h, ν.objective l h) ≤ ⨅ h, (pairLaw v).objective l h :=
    le_ciInf fun h => (ciInf_le (objective_bdd ν hl) _).trans (key h)
  rw [FiniteLaw.stepValue, FiniteLaw.stepValue, hsec]
  linarith

/-- Convexity between the two laws with `|v| = 1`. -/
theorem pairLaw_convex {v : ℝ} (hv : |v| ≤ 1) {l : Grid 2} (hl : l.Valid) :
    (pairLaw v).stepValue l ≤
      (1 + v) / 2 * (pairLaw 1).stepValue l + (1 - v) / 2 * (pairLaw (-1)).stepValue l := by
  obtain ⟨hv0, hv1⟩ := abs_le.mp hv
  have hnn := valid_nonneg hl
  have hlam : 0 ≤ (1 + v) / 2 := by linarith
  have hmu : 0 ≤ (1 - v) / 2 := by linarith
  have h1 : |(1 : ℝ)| ≤ 1 := by simp
  have h2 : |(-1 : ℝ)| ≤ 1 := by simp
  have hw : ∀ b, pairWeight v (corner b) =
      (1 + v) / 2 * pairWeight 1 (corner b) + (1 - v) / 2 * pairWeight (-1) (corner b) := fun b => by
    simp only [pairWeight, clip_eq hv, clip_eq h1, clip_eq h2]; ring
  have hR : ∀ v' g, LipW (Real.sqrt 2) ((pairLaw v').terminal g) := fun v' g => by
    have := terminal_lip (pairLaw v') g
    rwa [pairLaw_radius] at this
  have hrec : ∀ (v' c : ℝ), 0 ≤ c → (0 < c → (pairLaw v').supp ⊆ (pairLaw v).supp) →
      ∀ h : Vec 2 → ℝ, c * Grid.recursion ((pairLaw v').terminal h) 0 l 0 ≤
        c * Grid.recursion ((pairLaw v).terminal h) 0 l 0 := fun v' c hc hsub h => by
    rcases hc.lt_or_eq with h3 | h3
    · exact mul_le_mul_of_nonneg_left (recursion_mono (hR _ _) (hR _ _)
        (terminal_sub (hsub h3) _) 0 hnn 0) hc
    · rw [← h3, zero_mul, zero_mul]
  have hs1 : 0 < (1 + v) / 2 → (pairLaw 1).supp ⊆ (pairLaw v).supp := fun hp s hs => by
    obtain ⟨b, rfl⟩ := spin_corner (pairLaw_supp 1 s hs)
    rw [corner_mem_supp] at hs ⊢
    rw [hw b]
    have := mul_nonneg hmu (pairWeight_nonneg (-1) b)
    have := mul_pos hp hs
    linarith
  have hs2 : 0 < (1 - v) / 2 → (pairLaw (-1)).supp ⊆ (pairLaw v).supp := fun hp s hs => by
    obtain ⟨b, rfl⟩ := spin_corner (pairLaw_supp (-1) s hs)
    rw [corner_mem_supp] at hs ⊢
    rw [hw b]
    have := mul_nonneg hlam (pairWeight_nonneg 1 b)
    have := mul_pos hp hs
    linarith
  have key : ∀ h : Vec 2 → ℝ, (1 + v) / 2 * (⨅ h, (pairLaw 1).objective l h) +
      (1 - v) / 2 * (⨅ h, (pairLaw (-1)).objective l h) ≤ (pairLaw v).objective l h := fun h => by
    have h3 := mul_le_mul_of_nonneg_left (ciInf_le (objective_bdd (pairLaw 1) hl) h) hlam
    have h4 := mul_le_mul_of_nonneg_left (ciInf_le (objective_bdd (pairLaw (-1)) hl) h) hmu
    have h5 := hrec 1 _ hlam hs1 h
    have h6 := hrec (-1) _ hmu hs2 h
    have h7 : (pairLaw v).field h = (1 + v) / 2 * (pairLaw 1).field h +
        (1 - v) / 2 * (pairLaw (-1)).field h := by
      simp only [FiniteLaw.field, pairLaw_mass_sum, hw, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    simp only [FiniteLaw.objective] at h3 h4 ⊢
    rw [h7]
    nlinarith
  have hinf := le_ciInf key
  have hsec : dotM (Grid.last 0 l) (sym2 1 v) = (1 + v) / 2 * dotM (Grid.last 0 l) (sym2 1 1) +
      (1 - v) / 2 * dotM (Grid.last 0 l) (sym2 1 (-1)) := by
    simp [dotM, sym2, Fin.sum_univ_two]; ring
  simp only [FiniteLaw.stepValue, pairLaw_second hv, pairLaw_second h1, pairLaw_second h2]
  rw [hsec]
  linarith

end SpinGlass.Gap
