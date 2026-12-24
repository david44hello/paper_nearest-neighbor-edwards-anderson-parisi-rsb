-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.MomKernel
public import SpinGlass.Proofs.MomNet
public import SpinGlass.Proofs.MomShift
public import SpinGlass.Proofs.MomMerge

/-! Few partitions with small cut, one of which is adapted to given profiles, see (6.8). -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass

/-- The mean change along an edge from the mean square change. -/
theorem edge_abs_le (N : Network) (R : Site N → ℝ) {ω : ℝ} (hω : 0 < ω)
    (h : avg N (fun x => ∑ y, N.S x y * (R x - R y) ^ 2) ≤ ω ^ 2) :
    avg N (fun x => ∑ y, N.S x y * |R x - R y|) ≤ ω := by
  have h1 : ∀ x, ∑ y, N.S x y * |R x - R y| ≤
      1 / (2 * ω) * ∑ y, N.S x y * (R x - R y) ^ 2 + ω / 2 := by
    intro x
    have h2 : ω / 2 = ∑ y, N.S x y * (ω / 2) := by rw [← Finset.sum_mul, N.row, one_mul]
    rw [h2, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    have h3 : |R x - R y| ≤ 1 / (2 * ω) * (R x - R y) ^ 2 + ω / 2 := by
      rw [← sq_abs (R x - R y)]
      have h4 : 1 / (2 * ω) * |R x - R y| ^ 2 + ω / 2 - |R x - R y| =
          (|R x - R y| - ω) ^ 2 / (2 * ω) := by field_simp; ring
      have h5 : 0 ≤ (|R x - R y| - ω) ^ 2 / (2 * ω) := by positivity
      linarith
    calc _ ≤ N.S x y * (1 / (2 * ω) * (R x - R y) ^ 2 + ω / 2) :=
          mul_le_mul_of_nonneg_left h3 (N.nonneg x y)
      _ = _ := by ring
  refine (avg_mono N h1).trans ?_
  rw [avg_add, avg_mul, avg_const]
  calc _ ≤ 1 / (2 * ω) * ω ^ 2 + ω / 2 := by gcongr
    _ = ω := by field_simp; ring

/-- The change along an edge of a profile near another one. -/
theorem edge_near (N : Network) (R w : Site N → ℝ) {η : ℝ}
    (h : avg N (fun x => |R x - w x|) ≤ η) :
    avg N (fun x => ∑ y, N.S x y * |w x - w y|) ≤
      avg N (fun x => ∑ y, N.S x y * |R x - R y|) + 2 * η := by
  have h1 : ∀ x, ∑ y, N.S x y * |w x - w y| ≤
      ∑ y, N.S x y * |R x - R y| + |R x - w x| + act N.S (fun y => |R y - w y|) x := by
    intro x
    have h2 : |R x - w x| = ∑ y, N.S x y * |R x - w x| := by rw [← Finset.sum_mul, N.row, one_mul]
    rw [h2]; unfold act
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (N.nonneg x y)
    have h3 : w x - w y = (R x - R y) - (R x - w x) + (R y - w y) := by ring
    rw [h3]
    exact (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
  refine (avg_mono N h1).trans ?_
  rw [avg_add, avg_add, avg_act N N.isKernel]
  linarith

/-- The partition of one rounded profile tuple. -/
theorem round_bins {Q : Type} [Fintype Q] {κ : ℝ} (hκ : 0 < κ) : ∃ M : ℕ, ∀ (L : ℕ) (N : Network),
    M * L ≤ N.n → ∀ w : Q → Site N → ℝ, (∀ a x, |w a x| ≤ 1) →
      ∃ (part : Site N → Fin M) (c : Q → Site N → ℝ),
        cut N part ≤ (∑ a, avg N fun x => ∑ y, N.S x y * |w a x - w a y|) / κ +
          2 * (M * L) / N.n ∧ (∀ x, L ≤ binCard part x) ∧
        (∀ a x y, part x = part y → c a x = c a y) ∧
        ∀ a, avg N (fun x => |w a x - c a x|) ≤ κ + 2 * (M * L) / N.n := by
  classical
  -- the integer parts lie in a finite box
  let H : ℤ := ⌈1 / κ⌉ + 2
  let m : ℕ := (Finset.Icc (-H) H).card
  let e₀ : (Finset.Icc (-H) H) ≃ Fin m := (Finset.Icc (-H) H).equivFin
  let e₁ : (Q → Finset.Icc (-H) H) ≃ Fin (Fintype.card (Q → Finset.Icc (-H) H)) := Fintype.equivFin _
  refine ⟨Fintype.card (Q → Finset.Icc (-H) H), fun L N hL w hw => ?_⟩
  have hn := N_pos N
  obtain ⟨u, hu, hshift⟩ := exists_shift (fun a x => w a x / κ) N.S N.nonneg
  have hbox : ∀ a x, ⌊w a x / κ + u⌋ ∈ Finset.Icc (-H) H := by
    intro a x
    have h1 := abs_le.mp (hw a x)
    have h2 : (1 : ℝ) / κ ≤ ⌈1 / κ⌉ := Int.le_ceil _
    have h3 : -(1 / κ) ≤ w a x / κ := by
      rw [← neg_div]; exact div_le_div_of_nonneg_right h1.1 hκ.le
    have h4 : w a x / κ ≤ 1 / κ := div_le_div_of_nonneg_right h1.2 hκ.le
    rw [Finset.mem_Icc]
    constructor
    · rw [Int.le_floor]; push_cast [H]; linarith [hu.1]
    · refine Int.floor_le_iff.mpr ?_
      push_cast [H]; linarith [hu.2]
  let part₀ : Site N → Fin (Fintype.card (Q → Finset.Icc (-H) H)) := fun x =>
    e₁ fun a => ⟨⌊w a x / κ + u⌋, hbox a x⟩
  have hpart₀ : ∀ x y, part₀ x = part₀ y ↔ ∀ a, ⌊w a x / κ + u⌋ = ⌊w a y / κ + u⌋ := by
    intro x y
    simp only [part₀, EmbeddingLike.apply_eq_iff_eq, funext_iff, Subtype.mk.injEq]
  obtain ⟨part, moved, hmc, hpn, hsize, hcut⟩ := merge_bins N part₀ L hL
  -- a representative of each old bin
  let rep : Fin (Fintype.card (Q → Finset.Icc (-H) H)) → Site N := fun j =>
    if h : ∃ x, part₀ x = j then h.choose else ⟨0, N.positive⟩
  have hrep : ∀ x, part₀ (rep (part₀ x)) = part₀ x := by
    intro x
    have h : ∃ x', part₀ x' = part₀ x := ⟨x, rfl⟩
    simp only [rep, h, dite_true]
    exact h.choose_spec
  refine ⟨part, fun a x => w a (rep (part x)), ?_, hsize, fun a x y h => by simp only [h], fun a => ?_⟩
  · refine hcut.trans (add_le_add_left ?_ _)
    have h1 := hshift (fun x y => if part₀ x = part₀ y then 0 else N.S x y)
      (fun x y h => by rw [ite_eq_left ((hpart₀ x y).mpr h)])
      (fun x y => by split_ifs <;> simp [N.nonneg x y])
    refine (div_le_div_of_nonneg_right h1 hn.le).trans (le_of_eq ?_)
    rw [Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold avg
    rw [div_right_comm]
    congr 1
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← sub_div, abs_div, abs_of_pos hκ, mul_div_assoc]
  · have h1 : ∀ x, |w a x - w a (rep (part x))| ≤ κ + if x ∈ moved then 2 else 0 := by
      intro x
      by_cases hx : x ∈ moved
      · rw [ite_eq_left hx]
        have := abs_sub (w a x) (w a (rep (part x)))
        linarith [hw a x, hw a (rep (part x))]
      · rw [ite_eq_right hx, add_zero, hpn x hx]
        have h2 := (hpart₀ _ _).mp (hrep x) a
        have h3 := Int.abs_sub_lt_one_of_floor_eq_floor h2
        have h4 : w a (rep (part₀ x)) / κ + u - (w a x / κ + u) =
            (w a (rep (part₀ x)) - w a x) / κ := by ring
        rw [h4, abs_div, abs_of_pos hκ, div_lt_one hκ] at h3
        rw [abs_sub_comm]; exact h3.le
    refine (avg_mono N h1).trans ?_
    rw [avg_add, avg_const]
    refine add_le_add_right ?_ _
    unfold avg
    refine div_le_div_of_nonneg_right ?_ hn.le
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have h2 : (Finset.univ.filter fun x => x ∈ moved) = moved := by ext x; simp
    rw [h2]
    have h3 : (moved.card : ℝ) ≤ (Fintype.card (Q → Finset.Icc (-H) H) : ℝ) * L := by
      exact_mod_cast hmc
    linarith

/-- For every accuracy `κ` the number `M` of bins is bounded. For every bound `e` on the cut
and every lower bound `L` on the size of the bins there is a list of at most `exp (e n)`
partitions, chosen without looking at the profiles. If each profile `S z` changes little along
an edge, then on some partition of the list the bin averages of all `z` are close to `S z`. -/
theorem partitions (Q : Type) [Fintype Q] {κ : ℝ} (hκ : 0 < κ) : ∃ M : ℕ, ∀ (L : ℕ) {e : ℝ},
    0 < e → ∃ (ω b : ℝ), 0 < ω ∧ 0 < b ∧ ∀ N : Network, (∀ x y, N.S x y ≤ b) →
      ∃ (ι : Type) (_ : Fintype ι) (part : ι → Site N → Fin M),
        (Fintype.card ι : ℝ) ≤ Real.exp (e * N.n) ∧
        (∀ i, cut N (part i) ≤ e ∧ ∀ x, L ≤ binCard (part i) x) ∧
        ∀ z : Q → Site N → ℝ, (∀ a x, |z a x| ≤ 1) → (∀ a, edgeSq N (z a) ≤ ω) →
          ∃ i, ∀ a, avg N (fun x => |act (binKernel (part i)) (z a) x - act N.S (z a) x|) ≤ κ := by
  classical
  obtain ⟨M, hround⟩ := round_bins (Q := Q) (κ := κ / 8) (by positivity)
  refine ⟨M, fun L e he => ?_⟩
  set q : ℝ := (Fintype.card Q : ℝ) + 1 with hq
  have hq1 : 1 ≤ q := by rw [hq]; linarith [(Nat.cast_nonneg (Fintype.card Q) : (0 : ℝ) ≤ _)]
  have hq0 : 0 < q := by linarith
  -- the constants
  set e' : ℝ := min e (κ / 16) with he'
  have he0 : 0 < e' := lt_min he (by positivity)
  set ω₁ : ℝ := e' * (κ / 8) / 2 with hω₁
  have hω₁0 : 0 < ω₁ := by positivity
  set ω : ℝ := ω₁ / (2 * q) with hω
  have hω0 : 0 < ω := by positivity
  set s : ℝ := min (min 1 (κ / 64)) (min (e / q) (ω₁ / (4 * q))) with hs
  have hs0 : 0 < s := by
    refine lt_min (lt_min one_pos (by positivity)) (lt_min (by positivity) (by positivity))
  have hs1 : s ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hs2 : s ≤ κ / 64 := (min_le_left _ _).trans (min_le_right _ _)
  have hs3 : s ≤ e / q := (min_le_right _ _).trans (min_le_left _ _)
  have hs4 : s ≤ ω₁ / (4 * q) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨b₁, hb₁, hnet⟩ := image_net (θ := s ^ 2) (by positivity)
  set v : ℝ := min (e' / 2) (κ / 64) with hv
  have hv0 : 0 < v := lt_min (by positivity) (by positivity)
  set b₂ : ℝ := min 1 v / (2 * (M * L) + 1) with hb₂
  have hb₂0 : 0 < b₂ := div_pos (lt_min one_pos hv0) (by positivity)
  refine ⟨ω ^ 2, min b₁ b₂, by positivity, lt_min hb₁ hb₂0, fun N hN => ?_⟩
  have hn := N_pos N
  obtain ⟨net, hcard, hnet1, happ⟩ := hnet N fun x y => (hN x y).trans (min_le_left _ _)
  -- there are many sites
  have hnb := one_le_mul N fun x y => (hN x y).trans (min_le_right _ _)
  rw [hb₂, mul_div_assoc', le_div_iff₀ (by positivity), one_mul] at hnb
  have hML0 : (0 : ℝ) ≤ M * L := by positivity
  have hML : M * L ≤ N.n := by
    have h1 : (N.n : ℝ) * min 1 v ≤ N.n * 1 := by gcongr; exact min_le_left _ _
    have h2 : (M : ℝ) * L ≤ N.n := by linarith
    exact_mod_cast h2
  have hMn : 2 * ((M : ℝ) * L) / N.n ≤ v := by
    rw [div_le_iff₀ hn]
    have h1 : (N.n : ℝ) * min 1 v ≤ N.n * v := by gcongr; exact min_le_right _ _
    linarith
  -- the list
  let inc : (Q → {w // w ∈ net}) → ℝ := fun w =>
    ∑ a, avg N fun x => ∑ y, N.S x y * |(w a).1 x - (w a).1 y|
  let ι := {w : Q → {w // w ∈ net} // inc w ≤ ω₁}
  choose part c hcut hsize hconst hclose using fun w : ι =>
    hround L N hML (fun a => (w.1 a).1) fun a => hnet1 _ (w.1 a).2
  have hcut' : ∀ w : ι, cut N (part w) ≤ e' := by
    intro w
    refine (hcut w).trans ?_
    have h1 : inc w.1 / (κ / 8) ≤ e' / 2 := by
      rw [div_le_iff₀ (by positivity)]
      exact w.2.trans (le_of_eq (by rw [hω₁]; ring))
    have h2 := hMn.trans (min_le_left _ _)
    have h3 : inc w.1 / (κ / 8) + 2 * ((M : ℝ) * L) / N.n ≤ e' := by linarith
    exact h3
  refine ⟨ι, inferInstance, part, ?_, fun w => ⟨(hcut' w).trans (min_le_left _ _), hsize w⟩, ?_⟩
  · -- the size of the list
    have h1 : Fintype.card ι ≤ net.card ^ Fintype.card Q := by
      refine (Fintype.card_subtype_le _).trans (le_of_eq ?_)
      rw [Fintype.card_fun, Fintype.card_coe]
    calc (Fintype.card ι : ℝ) ≤ (net.card : ℝ) ^ Fintype.card Q := by exact_mod_cast h1
      _ ≤ Real.exp (s ^ 2 * N.n) ^ Fintype.card Q := by gcongr
      _ = Real.exp (Fintype.card Q * (s ^ 2 * N.n)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (e * N.n) := by
          refine Real.exp_le_exp.mpr ?_
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ hn.le
          calc (Fintype.card Q : ℝ) * s ^ 2 ≤ q * (1 * (e / q)) := by
                rw [sq]
                exact mul_le_mul (by rw [hq]; linarith) (mul_le_mul hs1 hs3 hs0.le zero_le_one)
                  (by positivity) hq0.le
            _ = e := by field_simp
  · intro z hz hedge
    choose w hwn hwa using fun a => happ (z a) (hz a)
    have hR : ∀ a, avg N (fun x => |act N.S (z a) x - w a x|) ≤ s := fun a => by
      refine (avg_abs_le_sqrt N _).trans ?_
      rw [← Real.sqrt_sq hs0.le]
      exact Real.sqrt_le_sqrt (hwa a)
    have hinc : inc (fun a => ⟨w a, hwn a⟩) ≤ ω₁ := by
      calc inc (fun a => ⟨w a, hwn a⟩) ≤ ∑ _a : Q, (ω + 2 * s) :=
            Finset.sum_le_sum fun a _ => (edge_near N _ (w a) (hR a)).trans
              (by linarith [edge_abs_le N (act N.S (z a)) hω0 (hedge a)])
        _ = Fintype.card Q * (ω + 2 * s) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ q * (ω₁ / (2 * q) + 2 * (ω₁ / (4 * q))) := by
            refine mul_le_mul (by rw [hq]; linarith) (by linarith) (by positivity) hq0.le
        _ = ω₁ := by field_simp; ring
    refine ⟨⟨fun a => ⟨w a, hwn a⟩, hinc⟩, fun a => ?_⟩
    set i : ι := ⟨fun a => ⟨w a, hwn a⟩, hinc⟩
    have hB := binKernel_isKernel (part i)
    -- the function `c` is constant on the bins
    have hcc : ∀ x, act (binKernel (part i)) (c i a) x = c i a x := by
      intro x
      have h1 : ∀ y, binKernel (part i) x y * c i a y = binKernel (part i) x y * c i a x := by
        intro y
        by_cases hxy : part i x = part i y
        · rw [hconst i a x y hxy]
        · simp [binKernel, hxy]
      rw [act, Finset.sum_congr rfl fun y _ => h1 y, ← Finset.sum_mul, hB.row, one_mul]
    have h1 : avg N (fun x => |act N.S (z a) x - c i a x|) ≤ κ / 8 + κ / 32 := by
      have h2 : avg N (fun x => |w a x - c i a x|) ≤ κ / 8 + 2 * ((M : ℝ) * L) / N.n := hclose i a
      have h3 := hMn.trans (min_le_right _ _)
      calc _ ≤ avg N (fun x => |act N.S (z a) x - w a x| + |w a x - c i a x|) :=
            avg_mono N fun x => abs_sub_le _ _ _
        _ ≤ _ := by rw [avg_add]; linarith [hR a]
    have h4 := cut_right N (part i) (hz a)
    have h5 := abs_act_avg_le N hB fun x => act N.S (z a) x - c i a x
    have h6 := (hcut' i).trans (min_le_right _ _)
    calc _ ≤ avg N (fun x => |act (binKernel (part i)) (z a) x -
            act (binKernel (part i)) (act N.S (z a)) x| +
          |act (binKernel (part i)) (fun x => act N.S (z a) x - c i a x) x| +
          |act N.S (z a) x - c i a x|) := by
          refine avg_mono N fun x => ?_
          have h7 : act (binKernel (part i)) (z a) x - act N.S (z a) x =
              (act (binKernel (part i)) (z a) x - act (binKernel (part i)) (act N.S (z a)) x) +
              act (binKernel (part i)) (fun x => act N.S (z a) x - c i a x) x -
                (act N.S (z a) x - c i a x) := by
            rw [act_sub, hcc]; ring
          rw [h7]
          exact (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ ≤ κ := by rw [avg_add, avg_add]; linarith

end SpinGlass
