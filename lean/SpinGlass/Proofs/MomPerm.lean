-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.MomDefs

/-! Concentration for uniform random permutations inside the bins of a partition. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass

/-- Bounded numbers with mean zero. -/
theorem sum_exp_le_of_mean_zero {J : Type} [Fintype J] (d : J → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hd : ∀ p, |d p| ≤ c) (h0 : ∑ p, d p = 0) (t : ℝ) :
    ∑ p, Real.exp (t * d p) ≤ Fintype.card J * Real.exp (t ^ 2 * c ^ 2 / 2) := by
  rcases hc.eq_or_lt with rfl | hc
  · have h1 : ∀ p, d p = 0 := fun p => abs_nonpos_iff.mp (hd p)
    simp [h1]
  -- the chord of the exponential function
  have hchord : ∀ p, Real.exp (t * d p) ≤ Real.cosh (t * c) + d p / c * Real.sinh (t * c) := by
    intro p
    have h1 := abs_le.mp (hd p)
    have ha : 0 ≤ (1 + d p / c) / 2 := by
      have : -1 ≤ d p / c := by rw [le_div_iff₀ hc]; linarith
      linarith
    have hb : 0 ≤ (1 - d p / c) / 2 := by
      have : d p / c ≤ 1 := by rw [div_le_one hc]; exact h1.2
      linarith
    have h2 := convexOn_exp.2 (Set.mem_univ (t * c)) (Set.mem_univ (-(t * c))) ha hb (by ring)
    simp only [smul_eq_mul] at h2
    have e1 : (1 + d p / c) / 2 * (t * c) + (1 - d p / c) / 2 * -(t * c) = t * d p := by
      field_simp; ring
    rw [e1] at h2
    refine h2.trans (le_of_eq ?_)
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  calc _ ≤ ∑ p, (Real.cosh (t * c) + d p / c * Real.sinh (t * c)) :=
        Finset.sum_le_sum fun p _ => hchord p
    _ = Fintype.card J * Real.cosh (t * c) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, h0]; simp
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ((Real.cosh_le_exp_half_sq _).trans (le_of_eq ?_))
          (Nat.cast_nonneg _)
        congr 1; ring

theorem decompose_mul_swap {m : ℕ} (p : Fin (m + 1)) (e : Equiv.Perm (Fin m)) (i j : Fin m) :
    Equiv.Perm.decomposeFin.symm (p, e * Equiv.swap i j) =
      Equiv.Perm.decomposeFin.symm (p, e) * Equiv.swap i.succ j.succ := by
  ext x
  refine Fin.cases ?_ (fun y => ?_) x
  · have h0 : Equiv.swap i.succ j.succ 0 = 0 :=
      Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm
    simp [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.mul_apply, h0]
  · have hs : Equiv.swap i.succ j.succ y.succ = (Equiv.swap i j y).succ := by
      by_cases hi : y = i
      · subst hi; simp
      · by_cases hj : y = j
        · subst hj; simp
        · simp [Equiv.swap_apply_of_ne_of_ne hi hj,
            Equiv.swap_apply_of_ne_of_ne ((Fin.succ_injective _).ne hi)
              ((Fin.succ_injective _).ne hj)]
    simp [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.Perm.mul_apply, hs]

/-- The sums over two fibers differ by at most `c` for each permutation. -/
theorem fiber_sum_le {m : ℕ} (h : Equiv.Perm (Fin (m + 1)) → ℝ) {c : ℝ}
    (hh : ∀ (π : Equiv.Perm (Fin (m + 1))) (i j : Fin (m + 1)), |h (π * Equiv.swap i j) - h π| ≤ c)
    (p q : Fin (m + 1)) :
    ∑ e : Equiv.Perm (Fin m), h (Equiv.Perm.decomposeFin.symm (q, e)) ≤
      ∑ e : Equiv.Perm (Fin m), h (Equiv.Perm.decomposeFin.symm (p, e)) +
        Fintype.card (Equiv.Perm (Fin m)) * c := by
  -- multiplication by the transposition maps one fiber onto the other
  let f : Equiv.Perm (Fin m) → Equiv.Perm (Fin m) := fun e =>
    (Equiv.Perm.decomposeFin (Equiv.swap p q * Equiv.Perm.decomposeFin.symm (p, e))).2
  have hf : ∀ e, Equiv.Perm.decomposeFin.symm (q, f e) =
      Equiv.swap p q * Equiv.Perm.decomposeFin.symm (p, e) := by
    intro e
    set π := Equiv.swap p q * Equiv.Perm.decomposeFin.symm (p, e) with hπ
    have h1 : (Equiv.Perm.decomposeFin π).1 = q := by
      have h2 : (Equiv.Perm.decomposeFin π).1 = π 0 := by
        rw [← Equiv.Perm.decomposeFin_symm_apply_zero (Equiv.Perm.decomposeFin π).1
          (Equiv.Perm.decomposeFin π).2, Prod.mk.eta, Equiv.symm_apply_apply]
      rw [h2, hπ, Equiv.Perm.mul_apply, Equiv.Perm.decomposeFin_symm_apply_zero,
        Equiv.swap_apply_left]
    have h3 : (q, f e) = Equiv.Perm.decomposeFin π := Prod.ext h1.symm rfl
    rw [h3, Equiv.symm_apply_apply]
  have hinj : Function.Injective f := by
    intro e e' he
    have h1 := hf e
    rw [he, hf e'] at h1
    have h2 := Equiv.Perm.decomposeFin.symm.injective (mul_left_cancel h1)
    exact ((Prod.mk.injEq _ _ _ _).mp h2).2.symm
  have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp hinj
  rw [← Function.Bijective.sum_comp hbij fun e => h (Equiv.Perm.decomposeFin.symm (q, e))]
  calc _ ≤ ∑ e : Equiv.Perm (Fin m), (h (Equiv.Perm.decomposeFin.symm (p, e)) + c) := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [hf, Equiv.swap_mul_eq_mul_swap]
        linarith [(abs_le.mp (hh (Equiv.Perm.decomposeFin.symm (p, e))
          ((Equiv.Perm.decomposeFin.symm (p, e))⁻¹ p)
          ((Equiv.Perm.decomposeFin.symm (p, e))⁻¹ q))).2]
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem perm_mgf_fin : ∀ (m : ℕ) (h : Equiv.Perm (Fin m) → ℝ) {c : ℝ}, 0 ≤ c →
    (∀ (π : Equiv.Perm (Fin m)) (i j : Fin m), |h (π * Equiv.swap i j) - h π| ≤ c) → ∀ t : ℝ,
    ∑ π : Equiv.Perm (Fin m), Real.exp (t * (h π - (∑ π', h π') / Fintype.card (Equiv.Perm (Fin m)))) ≤
      Fintype.card (Equiv.Perm (Fin m)) * Real.exp (t ^ 2 * c ^ 2 * m / 2)
  | 0, h, c, _, _, t => by simp
  | m + 1, h, c, hc, hh, t => by
    set F : ℝ := (Fintype.card (Equiv.Perm (Fin m)) : ℝ) with hF
    have hF0 : 0 < F := by rw [hF]; exact_mod_cast Fintype.card_pos
    have hm0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hcard : (Fintype.card (Equiv.Perm (Fin (m + 1))) : ℝ) = (m + 1) * F := by
      rw [hF, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin,
        Nat.factorial_succ]
      push_cast; ring
    have hsum : ∀ g : Equiv.Perm (Fin (m + 1)) → ℝ, ∑ π, g π =
        ∑ p : Fin (m + 1), ∑ e : Equiv.Perm (Fin m), g (Equiv.Perm.decomposeFin.symm (p, e)) := by
      intro g
      rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm g, Fintype.sum_prod_type]
    -- the means over the fibers
    let μ' : Fin (m + 1) → ℝ := fun p =>
      (∑ e : Equiv.Perm (Fin m), h (Equiv.Perm.decomposeFin.symm (p, e))) / F
    set μ : ℝ := (∑ π, h π) / Fintype.card (Equiv.Perm (Fin (m + 1))) with hμ
    have hμ' : ∑ p, μ' p = (m + 1) * μ := by
      rw [hμ, hsum h, hcard, ← Finset.sum_div]
      field_simp
    have hdiff : ∀ p q, μ' q ≤ μ' p + c := by
      intro p q
      simp only [μ']
      rw [div_add' _ _ _ hF0.ne', div_le_div_iff_of_pos_right hF0, mul_comm c F]
      exact fiber_sum_le h hh p q
    have hd : ∀ p, |μ' p - μ| ≤ c := by
      intro p
      have hcu : ∀ x : ℝ, ∑ _q : Fin (m + 1), x = (m + 1) * x := fun x => by simp
      have h1 : (m + 1) * μ ≤ (m + 1) * (μ' p + c) := by
        rw [← hμ', ← hcu]; exact Finset.sum_le_sum fun q _ => hdiff p q
      have h2 : (m + 1) * (μ' p - c) ≤ (m + 1) * μ := by
        rw [← hμ', ← hcu]; exact Finset.sum_le_sum fun q _ => by linarith [hdiff q p]
      have h3 := le_of_mul_le_mul_left h1 hm0
      have h4 := le_of_mul_le_mul_left h2 hm0
      rw [abs_le]; constructor <;> linarith
    have h0 : ∑ p, (μ' p - μ) = 0 := by
      rw [Finset.sum_sub_distrib, hμ']; simp
    -- one fiber
    have hfib : ∀ p, ∑ e : Equiv.Perm (Fin m),
        Real.exp (t * (h (Equiv.Perm.decomposeFin.symm (p, e)) - μ' p)) ≤
          F * Real.exp (t ^ 2 * c ^ 2 * m / 2) := by
      intro p
      refine perm_mgf_fin m (fun e => h (Equiv.Perm.decomposeFin.symm (p, e))) hc
        (fun e i j => ?_) t
      rw [decompose_mul_swap]; exact hh _ _ _
    calc ∑ π : Equiv.Perm (Fin (m + 1)), Real.exp (t * (h π - μ))
        = ∑ p, Real.exp (t * (μ' p - μ)) * ∑ e : Equiv.Perm (Fin m),
            Real.exp (t * (h (Equiv.Perm.decomposeFin.symm (p, e)) - μ' p)) := by
          rw [hsum fun π => Real.exp (t * (h π - μ))]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ ∑ p, Real.exp (t * (μ' p - μ)) * (F * Real.exp (t ^ 2 * c ^ 2 * m / 2)) :=
          Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hfib p) (Real.exp_pos _).le
      _ ≤ (Fintype.card (Fin (m + 1)) * Real.exp (t ^ 2 * c ^ 2 / 2)) *
            (F * Real.exp (t ^ 2 * c ^ 2 * m / 2)) := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (sum_exp_le_of_mean_zero _ hc hd h0 t) (by positivity)
      _ = _ := by
          have e1 : Real.exp (t ^ 2 * c ^ 2 * ((m + 1 : ℕ) : ℝ) / 2) =
              Real.exp (t ^ 2 * c ^ 2 / 2) * Real.exp (t ^ 2 * c ^ 2 * m / 2) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring
          rw [hcard, e1, Fintype.card_fin]; push_cast; ring

/-- A function of a permutation that changes by at most `c` under a transposition. -/
theorem perm_mgf {α : Type} [Fintype α] [DecidableEq α] (h : Equiv.Perm α → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hh : ∀ (π : Equiv.Perm α) (i j : α), |h (π * Equiv.swap i j) - h π| ≤ c) (t : ℝ) :
    ∑ π : Equiv.Perm α, Real.exp (t * (h π - (∑ π', h π') / Fintype.card (Equiv.Perm α))) ≤
      Fintype.card (Equiv.Perm α) * Real.exp (t ^ 2 * c ^ 2 * Fintype.card α / 2) := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  have hs : ∀ g : Equiv.Perm α → ℝ, ∑ π, g π =
      ∑ τ : Equiv.Perm (Fin (Fintype.card α)), g (e.symm.permCongr τ) :=
    fun g => (Equiv.sum_comp e.symm.permCongr g).symm
  have hcard : Fintype.card (Equiv.Perm α) = Fintype.card (Equiv.Perm (Fin (Fintype.card α))) :=
    Fintype.card_congr e.permCongr
  rw [hs, hs h, hcard]
  refine perm_mgf_fin _ (fun τ => h (e.symm.permCongr τ)) hc (fun τ i j => ?_) t
  have hswap : e.symm.permCongr (Equiv.swap i j) = Equiv.swap (e.symm i) (e.symm j) := by
    ext x
    simp [Equiv.permCongr_apply, Equiv.swap_apply_def, ← e.eq_symm_apply, apply_ite e.symm]
  rw [Equiv.permCongr_mul, hswap]
  exact hh _ _ _

/-- The image of a point under a uniform permutation is uniform. -/
theorem perm_mean {α : Type} [Fintype α] [DecidableEq α] (f : α → ℝ) (x : α) :
    ∑ π : Equiv.Perm α, f (π x) = Fintype.card (Equiv.Perm α) * ((∑ y, f y) / Fintype.card α) := by
  have h1 : ∀ y, ∑ π : Equiv.Perm α, f (π y) = ∑ π : Equiv.Perm α, f (π x) := by
    intro y
    rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap x y)) fun π : Equiv.Perm α => f (π y)]
    refine Finset.sum_congr rfl fun π _ => ?_
    simp [Equiv.Perm.mul_apply]
  have h2 : (Fintype.card α : ℝ) * ∑ π : Equiv.Perm α, f (π x) =
      Fintype.card (Equiv.Perm α) * ∑ y, f y := by
    calc _ = ∑ y, ∑ π : Equiv.Perm α, f (π y) := by simp [h1]
      _ = ∑ π : Equiv.Perm α, ∑ y, f (π y) := Finset.sum_comm
      _ = _ := by simp [Equiv.sum_comp]
  have h3 : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos_iff.mpr ⟨x⟩).ne'
  rw [← mul_div_assoc, ← h2, mul_div_cancel_left₀ _ h3]

/-- One bin. -/
theorem perm_linear_mgf {α : Type} [Fintype α] [DecidableEq α] {f w : α → ℝ}
    (hf : ∀ x, |f x| ≤ 1) (hw : ∀ x, |w x| ≤ 1) (t : ℝ) :
    ∑ π : Equiv.Perm α, Real.exp (t * ∑ x, w x * (f (π x) - (∑ y, f y) / Fintype.card α)) ≤
      Fintype.card (Equiv.Perm α) * Real.exp (8 * t ^ 2 * Fintype.card α) := by
  have hF0 : (Fintype.card (Equiv.Perm α) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h := perm_mgf (fun π : Equiv.Perm α => ∑ x, w x * f (π x)) (c := 4) (by norm_num)
    (fun π i j => ?_) t
  · have hmean : (∑ π : Equiv.Perm α, ∑ x, w x * f (π x)) / Fintype.card (Equiv.Perm α) =
        ∑ x, w x * ((∑ y, f y) / Fintype.card α) := by
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.mul_sum, perm_mean]
      field_simp
    rw [hmean] at h
    have e1 : t ^ 2 * 4 ^ 2 * (Fintype.card α : ℝ) / 2 = 8 * t ^ 2 * Fintype.card α := by ring
    rw [e1] at h
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun π _ => ?_)) h
    rw [← Finset.sum_sub_distrib]
    simp only [mul_sub]
  · -- only the two transposed positions change
    have h1 : ∑ x, w x * f ((π * Equiv.swap i j) x) = ∑ x, w (Equiv.swap i j x) * f (π x) := by
      rw [← Equiv.sum_comp (Equiv.swap i j) fun x => w x * f ((π * Equiv.swap i j) x)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_self]
    rw [h1, ← Finset.sum_sub_distrib]
    have h2 : ∀ x, |w (Equiv.swap i j x) * f (π x) - w x * f (π x)| ≤
        (if x = i then 2 else 0) + if x = j then 2 else 0 := by
      intro x
      rw [← sub_mul, abs_mul]
      have h3 : |w (Equiv.swap i j x) - w x| ≤ 2 :=
        (abs_sub _ _).trans (by linarith [hw (Equiv.swap i j x), hw x])
      have h4 : |w (Equiv.swap i j x) - w x| * |f (π x)| ≤ 2 :=
        (mul_le_of_le_one_right (abs_nonneg _) (hf _)).trans h3
      by_cases hi : x = i
      · rw [ite_eq_left hi]; split_ifs <;> linarith
      · by_cases hj : x = j
        · rw [ite_eq_right hi, ite_eq_left hj]; linarith
        · rw [Equiv.swap_apply_of_ne_of_ne hi hj]; simp [hi, hj]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ => h2 x).trans ?_)
    rw [Finset.sum_add_distrib]
    simp; norm_num

/-- Independent uniform permutations of the bins. -/
theorem bin_perms {n M : ℕ} (part : Fin n → Fin M) : ∃ G : Finset (Equiv.Perm (Fin n)),
    G.Nonempty ∧ (∀ π ∈ G, ∀ x, part (π x) = part x) ∧
    ∀ f w : Fin n → ℝ, (∀ x, |f x| ≤ 1) → (∀ x, |w x| ≤ 1) → ∀ t : ℝ,
      ∑ π ∈ G, Real.exp (t * ∑ x, w x * (f (π x) - act (binKernel part) f x)) ≤
        G.card * Real.exp (8 * t ^ 2 * n) := by
  classical
  let β : Fin M → Type := fun j => {x : Fin n // part x = j}
  let e : (Σ j, β j) ≃ Fin n := Equiv.sigmaFiberEquiv part
  -- independent permutations of the bins as permutations of all sites
  let Ψ : (∀ j, Equiv.Perm (β j)) → Equiv.Perm (Fin n) := fun π =>
    e.permCongr (Equiv.sigmaCongrRight π)
  have hΨ : ∀ π j (x : β j), Ψ π x.1 = (π j x).1 := by
    rintro π j ⟨x, rfl⟩; rfl
  have hinj : Function.Injective Ψ := by
    intro π π' h
    funext j
    ext x
    rw [← hΨ π j x, ← hΨ π' j x, h]
  refine ⟨Finset.univ.map ⟨Ψ, hinj⟩, ?_, ?_, fun f w hf hw t => ?_⟩
  · exact ⟨Ψ fun _ => 1, Finset.mem_map.mpr ⟨fun _ => 1, Finset.mem_univ _, rfl⟩⟩
  · intro π hπ x
    obtain ⟨π', -, rfl⟩ := Finset.mem_map.mp hπ
    change part (Ψ π' x) = part x
    rw [hΨ π' (part x) ⟨x, rfl⟩]
    exact (π' (part x) ⟨x, rfl⟩).2
  · rw [Finset.sum_map, Finset.card_map, Finset.card_univ]
    simp only [Function.Embedding.coeFn_mk]
    -- the bin average
    have hbin : ∀ j (x : β j), act (binKernel part) f x.1 = (∑ y : β j, f y.1) / Fintype.card (β j) := by
      rintro j ⟨x, rfl⟩
      unfold act binKernel
      have h1 : (Fintype.card (β (part x)) : ℝ) = binCard part x := by
        rw [Fintype.card_subtype]; rfl
      have h2 : ∑ y : β (part x), f y.1 = ∑ y ∈ Finset.univ.filter (fun y => part y = part x), f y :=
        (Finset.sum_subtype (Finset.univ.filter fun y => part y = part x) (by simp) f).symm
      rw [h1, h2, Finset.sum_filter, Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hxy : part x = part y
      · simp [hxy, div_eq_inv_mul]
      · rw [ite_eq_right hxy, ite_eq_right fun h' => hxy h'.symm]; simp
    have hsplit : ∀ π : ∀ j, Equiv.Perm (β j),
        Real.exp (t * ∑ x, w x * (f (Ψ π x) - act (binKernel part) f x)) =
          ∏ j, Real.exp (t * ∑ x : β j, w x.1 *
            (f (π j x).1 - (∑ y : β j, f y.1) / Fintype.card (β j))) := by
      intro π
      rw [← Real.exp_sum, ← Finset.mul_sum, ← Equiv.sum_comp e, Fintype.sum_sigma]
      congr 2
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => ?_
      change w x.1 * (f (Ψ π x.1) - act (binKernel part) f x.1) = _
      rw [hΨ, hbin]
    simp only [hsplit]
    have hprod := (Finset.prod_univ_sum
      (fun j : Fin M => (Finset.univ : Finset (Equiv.Perm (β j)))) fun j π =>
        Real.exp (t * ∑ x : β j, w x.1 *
          (f (π x).1 - (∑ y : β j, f y.1) / Fintype.card (β j)))).symm
    rw [Fintype.piFinset_univ] at hprod
    rw [hprod]
    calc _ ≤ ∏ j, (Fintype.card (Equiv.Perm (β j)) * Real.exp (8 * t ^ 2 * Fintype.card (β j))) :=
          Finset.prod_le_prod₀ (fun j _ => Finset.sum_nonneg fun π _ => (Real.exp_pos _).le)
            fun j _ => perm_linear_mgf (f := fun x : β j => f x.1) (w := fun x : β j => w x.1)
              (fun x => hf _) (fun x => hw _) t
      _ = _ := by
          have h1 : ∑ j, Fintype.card (β j) = n := by
            rw [← Fintype.card_sigma, Fintype.card_congr e, Fintype.card_fin]
          have h2 : (n : ℝ) = ∑ j, (Fintype.card (β j) : ℝ) := by rw [← Nat.cast_sum, h1]
          rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum, ← h2, Fintype.card_pi]
          push_cast; rfl

end SpinGlass
