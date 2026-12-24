-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Proofs.MomSync
public import SpinGlass.Proofs.MomTransfer
public import SpinGlass.Proofs.MomPart
public import SpinGlass.Proofs.MomMask
public import SpinGlass.Proofs.MomExc

/-! Section 6.3: the local spin moments. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace SpinGlass

variable {β : ℝ} {μ : ProbabilityMeasure Level} {I : Type} [Fintype I] [DecidableEq I]

theorem abs_monomial (A : Finset I) (s : I → Bool) : |monomial A s| = 1 := by
  unfold monomial
  rw [Finset.abs_prod]
  simp [abs_signVal]

/-- The sites at which the local overlaps are close to `D`, but not the local mean of the
monomial to `d`. -/
def missSites (N : Network) (D : I → I → ℝ) (d η ε : ℝ) (A : Finset I) (σ : I → Spin N) :
    Set (Site N) :=
  {x | (∀ a b, a ≠ b → |act N.S (spinProd N (σ a) (σ b)) x - D a b| < η) ∧
    ε < |act N.S (fun y => monomial A fun a => σ a y) x - d|}

/-- The final count of sites. -/
theorem site_count (N : Network) {M : ℕ} (part : Site N → Fin M) (D : I → I → ℝ) (d : ℝ)
    {η η' ε κ δ e ρ : ℝ} (hη : 0 < η) (hη' : η' ≤ η / 2) (hε : 0 < ε) (A : Finset I)
    (σ : I → Spin N)
    (hκ : ∀ p : I × I, avg N (fun x => |act (binKernel part) (spinProd N (σ p.1) (σ p.2)) x -
      act N.S (spinProd N (σ p.1) (σ p.2)) x|) ≤ κ)
    (hδ : avg N (fun x => |act N.S (fun y => monomial A (fun a => σ a y) -
      act (binKernel part) (fun y => monomial A fun a => σ a y) y) x|) ≤ δ)
    (he : cut N part ≤ e)
    (hρ : avg N ((badSites N part D d η (ε / 2) A σ).indicator fun _ => 1) ≤ ρ) :
    avg N ((missSites N D d η' ε A σ).indicator fun _ => 1) ≤
      ρ + Fintype.card (I × I) * (κ * (2 / η)) + (δ + 2 * e) * (2 / ε) := by
  set f : Site N → ℝ := fun y => monomial A fun a => σ a y with hf
  have hf1 : ∀ x, |f x| ≤ 1 := fun x => (abs_monomial A _).le
  -- the local mean and the bin mean of the monomial
  have hSf : avg N (fun x => |act N.S f x - act (binKernel part) f x|) ≤ δ + 2 * e := by
    calc _ ≤ avg N (fun x => |act N.S (fun y => f y - act (binKernel part) f y) x| +
          |act (binKernel part) f x - act N.S (act (binKernel part) f) x|) := by
          refine avg_mono N fun x => ?_
          have h1 : act N.S f x - act (binKernel part) f x =
              act N.S (fun y => f y - act (binKernel part) f y) x -
                (act (binKernel part) f x - act N.S (act (binKernel part) f) x) := by
            rw [act_sub]; ring
          rw [h1]
          exact abs_sub _ _
      _ ≤ _ := by
          rw [avg_add]
          have := cut_left N part hf1
          linarith
  -- the pointwise bound
  have hpt : ∀ x, (missSites N D d η' ε A σ).indicator (fun _ => (1 : ℝ)) x ≤
      (badSites N part D d η (ε / 2) A σ).indicator (fun _ => 1) x +
        (∑ p : I × I, 2 / η * |act (binKernel part) (spinProd N (σ p.1) (σ p.2)) x -
          act N.S (spinProd N (σ p.1) (σ p.2)) x|) +
        2 / ε * |act N.S f x - act (binKernel part) f x| := by
    intro x
    have h1 : 0 ≤ (badSites N part D d η (ε / 2) A σ).indicator (fun _ => (1 : ℝ)) x :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have h2 : 0 ≤ ∑ p : I × I, 2 / η * |act (binKernel part) (spinProd N (σ p.1) (σ p.2)) x -
          act N.S (spinProd N (σ p.1) (σ p.2)) x| :=
      Finset.sum_nonneg fun p _ => mul_nonneg (by positivity) (abs_nonneg _)
    have h3 : 0 ≤ 2 / ε * |act N.S f x - act (binKernel part) f x| :=
      mul_nonneg (by positivity) (abs_nonneg _)
    by_cases hx : x ∈ missSites N D d η' ε A σ
    · rw [Set.indicator_of_mem hx]
      by_cases hb : x ∈ badSites N part D d η (ε / 2) A σ
      · rw [Set.indicator_of_mem hb]; linarith
      · have h4 : (∃ a b, a ≠ b ∧ η ≤ |act (binKernel part) (spinProd N (σ a) (σ b)) x - D a b|) ∨
            |act (binKernel part) f x - d| ≤ ε / 2 := by
          by_contra hcon
          push Not at hcon
          exact hb ⟨fun a b hab => hcon.1 a b hab, hcon.2⟩
        rcases h4 with ⟨a, b, hab, h5⟩ | h5
        · have h6 := hx.1 a b hab
          have h7 : η / 2 ≤ |act (binKernel part) (spinProd N (σ a) (σ b)) x -
              act N.S (spinProd N (σ a) (σ b)) x| := by
            have h8 := abs_sub_le (act (binKernel part) (spinProd N (σ a) (σ b)) x)
              (act N.S (spinProd N (σ a) (σ b)) x) (D a b)
            linarith
          have h9 : (1 : ℝ) ≤ 2 / η * |act (binKernel part) (spinProd N (σ a) (σ b)) x -
              act N.S (spinProd N (σ a) (σ b)) x| := by
            calc (1 : ℝ) = 2 / η * (η / 2) := by field_simp
              _ ≤ _ := by gcongr
          have h10 := Finset.single_le_sum (f := fun p : I × I => 2 / η *
            |act (binKernel part) (spinProd N (σ p.1) (σ p.2)) x -
              act N.S (spinProd N (σ p.1) (σ p.2)) x|)
            (fun p _ => mul_nonneg (by positivity) (abs_nonneg _)) (Finset.mem_univ (a, b))
          simp only at h10
          linarith
        · have h6 : ε < |act N.S f x - d| := hx.2
          have h7 : ε / 2 ≤ |act N.S f x - act (binKernel part) f x| := by
            have h8 := abs_sub_le (act N.S f x) (act (binKernel part) f x) d
            linarith
          have h9 : (1 : ℝ) ≤ 2 / ε * |act N.S f x - act (binKernel part) f x| := by
            calc (1 : ℝ) = 2 / ε * (ε / 2) := by field_simp
              _ ≤ _ := by gcongr
          linarith
    · rw [Set.indicator_of_notMem hx]; positivity
  have hsum : avg N (fun x => ∑ p : I × I, 2 / η *
      |act (binKernel part) (spinProd N (σ p.1) (σ p.2)) x -
        act N.S (spinProd N (σ p.1) (σ p.2)) x|) ≤ Fintype.card (I × I) * (κ * (2 / η)) := by
    have h1 : avg N (fun x => ∑ p : I × I, 2 / η *
        |act (binKernel part) (spinProd N (σ p.1) (σ p.2)) x -
          act N.S (spinProd N (σ p.1) (σ p.2)) x|) = ∑ p : I × I, 2 / η * avg N (fun x =>
        |act (binKernel part) (spinProd N (σ p.1) (σ p.2)) x -
          act N.S (spinProd N (σ p.1) (σ p.2)) x|) := by
      simp only [← avg_mul]
      unfold avg
      rw [Finset.sum_comm, Finset.sum_div]
    rw [h1]
    calc _ ≤ ∑ _p : I × I, 2 / η * κ :=
          Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hκ p) (by positivity)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  calc _ ≤ _ := avg_mono N hpt
    _ ≤ _ := by
      rw [avg_add, avg_add, avg_mul]
      have := mul_le_mul_of_nonneg_left hSf (show 0 ≤ 2 / ε by positivity)
      linarith

/-- All pairs among finitely many replicas are almost synchronized. -/
theorem sync_all (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ) (I : Type) [Fintype I]
    [DecidableEq I] {ω τ : ℝ} (hω : 0 < ω) (hτ : 0 < τ) :
    ∃ b : ℝ, 0 < b ∧ ∀ N : Network, (∀ x y, N.S x y ≤ b) →
      annProb β N (⋃ p : I × I, {σ : I → Spin N | ω ≤ edgeSq N (spinProd N (σ p.1) (σ p.2))}) ≤ τ := by
  set q : ℝ := (Fintype.card (I × I) : ℝ) + 1 with hq
  have hq0 : 0 < q := by positivity
  obtain ⟨b, hb, h⟩ := sync_mean C hβ hμ (τ := ω * τ / q) (by positivity)
  refine ⟨b, hb, fun N hN => ?_⟩
  have h1 : ∀ p : I × I,
      annProb β N {σ : I → Spin N | ω ≤ edgeSq N (spinProd N (σ p.1) (σ p.2))} ≤ τ / q := by
    intro p
    refine (annProb_markov (fun σ => edgeSq_nonneg N _) hω).trans ?_
    rw [div_le_iff₀ hω]
    have h2 : annMean β N (fun σ : I → Spin N => edgeSq N (spinProd N (σ p.1) (σ p.2))) ≤ ω * τ / q := by
      by_cases hp : p.1 = p.2
      · have h3 : ∀ σ : I → Spin N, edgeSq N (spinProd N (σ p.1) (σ p.2)) = 0 := by
          intro σ
          have h4 : spinProd N (σ p.1) (σ p.2) = fun _ => 1 := by
            funext x; rw [hp]; exact signVal_sq _
          rw [h4]
          simp [edgeSq, act, N.row, avg]
        simp only [h3]
        rw [annMean_const]; positivity
      · rw [annMean_pair β N hp fun ρ ρ' => edgeSq N (spinProd N ρ ρ')]
        exact (h N hN).1
    calc _ ≤ _ := h2
      _ = τ / q * ω := by ring
  refine (annProb_iUnion_le _ h1).trans ?_
  rw [mul_div_assoc', div_le_iff₀ hq0]
  nlinarith

/-- (6.7), uniformly over all networks with small entries. -/
theorem local_uniform (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ) (γ : I → Bool) {k : ℕ}
    (hγ : Groups γ k) {ε : ℝ} (hε : 0 < ε) : ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, η ≤ η₀ →
      ∀ τ : ℝ, 0 < τ → ∃ b : ℝ, 0 < b ∧ ∀ N : Network, (∀ x y, N.S x y ≤ b) →
        ∀ A : Finset I, A.Nonempty → ∀ r s : ℝ, |r| ≤ s → s ≤ 1 →
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (W : I → ℝ≥0 → Ω → ℝ) (X : I → ℝ → Ω → ℝ),
          ScalarPaths P β μ (groupMatrix γ |r| s) W X →
          annMean β N (fun σ : I → Spin N => avg N ((missSites N (groupMatrix γ r s)
            (signMoment P X γ r A) η ε A σ).indicator fun _ => 1)) ≤ τ := by
  have hβ0 : 0 < β := by linarith
  have hne : Nonempty I := by
    have h1 : 0 < (Finset.univ.filter fun a => γ a = false).card := by
      rw [hγ.2.1]; exact hγ.1
    obtain ⟨a, -⟩ := Finset.card_pos.mp h1
    exact ⟨a⟩
  obtain ⟨ηs, hηs, hexc⟩ := exceptional_bound C hβ0 hμ γ hγ (ε := ε / 2) (by positivity)
  refine ⟨ηs / 2, by positivity, fun η hη τ hτ => ?_⟩
  set q : ℝ := (Fintype.card (I × I) : ℝ) + 1 with hq
  have hq0 : 0 < q := by positivity
  -- the constants, in the order of their choice
  set δ₁ : ℝ := ε * τ / 20 with hδ₁
  have hδ₁0 : 0 < δ₁ := by positivity
  obtain ⟨γ₁, b₁, hγ₁, hb₁, hmask⟩ := mask_bound β I hδ₁0
  obtain ⟨γ₂, hγ₂, hexc⟩ := hexc (τ / 5) (by positivity)
  obtain ⟨δ, γ', hδ, hγ', htr⟩ := transfer C hβ hμ I (γ := min γ₁ γ₂) (lt_min hγ₁ hγ₂)
  set κ : ℝ := min δ (τ * ηs / (10 * q)) with hκ
  have hκ0 : 0 < κ := lt_min hδ (by positivity)
  obtain ⟨M, hpart⟩ := partitions (I × I) hκ0
  obtain ⟨L₁, n₀, hexc⟩ := hexc M
  obtain ⟨L₂, b₂, e₂, hb₂, he₂, htr⟩ := htr M
  set e : ℝ := min e₂ (min (ε * τ / 40) (γ' / 2)) with he
  have he0 : 0 < e := lt_min he₂ (lt_min (by positivity) (by positivity))
  obtain ⟨ω, b₃, hω, hb₃, hpart⟩ := hpart (max L₁ L₂) he0
  obtain ⟨b₄, hb₄, hsync⟩ := sync_all C hβ hμ I hω (τ := τ / 5) (by positivity)
  set b₅ : ℝ := min (1 / ((n₀ : ℝ) + 1)) (γ' / 2 * (τ / 10)) with hb₅
  have hb₅0 : 0 < b₅ := lt_min (by positivity) (by positivity)
  refine ⟨min (min b₁ b₂) (min (min b₃ b₄) b₅),
    lt_min (lt_min hb₁ hb₂) (lt_min (lt_min hb₃ hb₄) hb₅0),
    fun N hN A hA r s hrs hs Ω _ P _ W X hX => ?_⟩
  have hN1 : ∀ x y, N.S x y ≤ b₁ :=
    fun x y => (hN x y).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hN2 : ∀ x y, N.S x y ≤ b₂ :=
    fun x y => (hN x y).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hN3 : ∀ x y, N.S x y ≤ b₃ := fun x y => (hN x y).trans
    ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hN4 : ∀ x y, N.S x y ≤ b₄ := fun x y => (hN x y).trans
    ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hN5 : ∀ x y, N.S x y ≤ b₅ := fun x y => (hN x y).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  have hn₀ : n₀ ≤ N.n := by
    have h1 := one_le_mul N fun x y => (hN5 x y).trans (min_le_left _ _)
    rw [mul_one_div, le_div_iff₀ (by positivity), one_mul] at h1
    have h2 : (n₀ : ℝ) ≤ N.n := by linarith
    exact_mod_cast h2
  obtain ⟨ι, _, part, hcard, hcut, hadapt⟩ := hpart N hN3
  set D := groupMatrix γ r s
  set d := signMoment P X γ r A
  -- the events for one partition of the list
  let wi : ι → Set (I → Spin N) := fun i => {σ | ∀ p : I × I, avg N (fun x =>
    |act (binKernel (part i)) (spinProd N (σ p.1) (σ p.2)) x -
      act N.S (spinProd N (σ p.1) (σ p.2)) x|) ≤ κ}
  let ex : ι → Set (I → Spin N) := fun i =>
    {σ | τ / 5 ≤ avg N ((badSites N (part i) D d ηs (ε / 2) A σ).indicator fun _ => 1)}
  let mk : ι → Set (I → Spin N) := fun i => {σ | δ₁ ≤ avg N (fun x => |act N.S (fun y =>
    monomial A (fun a => σ a y) - act (binKernel (part i))
      (fun y => monomial A fun a => σ a y) y) x|)}
  have hsmall : ∀ i (B : Set (I → Spin N)), B ⊆ wi i →
      annProb β (binNet N (part i)) B ≤ Real.exp (-(min γ₁ γ₂) * N.n) →
        annProb β N B ≤ Real.exp (-γ' * N.n) := by
    intro i B hB hp
    exact htr N hN2 (part i) (fun x => (le_max_right _ _).trans ((hcut i).2 x))
      ((hcut i).1.trans (min_le_left _ _)) B
      (fun σ hσ a b => (hB hσ (a, b)).trans (min_le_left _ _)) hp
  have hnpos := N_pos N
  have hE : ∀ i, annProb β N (wi i ∩ ex i) ≤ Real.exp (-γ' * N.n) := by
    intro i
    refine hsmall i _ Set.inter_subset_left ?_
    refine (annProb_mono Set.inter_subset_right).trans ((hexc N hn₀ (part i)
      (fun x => (le_max_left _ _).trans ((hcut i).2 x)) A hA r s hrs hs Ω P W X hX).trans ?_)
    refine Real.exp_le_exp.mpr ?_
    have := min_le_right γ₁ γ₂
    nlinarith
  have hK : ∀ i, annProb β N (wi i ∩ mk i) ≤ Real.exp (-γ' * N.n) := by
    intro i
    refine hsmall i _ Set.inter_subset_left ?_
    refine (annProb_mono Set.inter_subset_right).trans ((hmask N hN1 M (part i) (monomial A)
      (fun s => (abs_monomial A s).le)).trans ?_)
    refine Real.exp_le_exp.mpr ?_
    have := min_le_left γ₁ γ₂
    nlinarith
  have hlist : (Fintype.card ι : ℝ) * Real.exp (-γ' * N.n) ≤ τ / 10 := by
    calc _ ≤ Real.exp (e * N.n) * Real.exp (-γ' * N.n) := by gcongr
      _ ≤ Real.exp (-(γ' / 2) * N.n) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have : e ≤ γ' / 2 := (min_le_right _ _).trans (min_le_right _ _)
          nlinarith
      _ ≤ τ / 10 := exp_small N hN5 (by positivity) (by positivity) (min_le_right _ _)
  let bad : Set (I → Spin N) :=
    (⋃ p : I × I, {σ : I → Spin N | ω ≤ edgeSq N (spinProd N (σ p.1) (σ p.2))}) ∪
      ((⋃ i, wi i ∩ ex i) ∪ ⋃ i, wi i ∩ mk i)
  have hbad : annProb β N bad ≤ τ / 5 + (τ / 10 + τ / 10) := by
    refine (annProb_union_le _ _).trans (add_le_add (hsync N hN4) ((annProb_union_le _ _).trans
      (add_le_add ?_ ?_)))
    · exact (annProb_iUnion_le _ hE).trans hlist
    · exact (annProb_iUnion_le _ hK).trans hlist
  have hgood : ∀ σ : I → Spin N, σ ∉ bad → avg N ((missSites N D d η ε A σ).indicator fun _ => 1) ≤
      3 * τ / 5 := by
    intro σ hσ
    simp only [bad, Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hσ
    obtain ⟨h1, h2, h3⟩ := hσ
    obtain ⟨i, hi⟩ := hadapt (fun p => spinProd N (σ p.1) (σ p.2))
      (fun p x => (abs_spinProd N _ _ x).le) fun p => (not_le.mp (h1 p)).le
    have h4 : ¬ τ / 5 ≤ avg N ((badSites N (part i) D d ηs (ε / 2) A σ).indicator fun _ => 1) :=
      fun h => h2 i ⟨hi, h⟩
    have h5 := fun h => h3 i ⟨hi, h⟩
    have h6 := site_count N (part i) D d hηs hη hε A σ hi (not_le.mp h5).le
      ((hcut i).1.trans ((min_le_right _ _).trans (min_le_left _ _))) (not_le.mp h4).le
    refine h6.trans ?_
    have h7 : (Fintype.card (I × I) : ℝ) * (κ * (2 / ηs)) ≤ τ / 5 := by
      calc (Fintype.card (I × I) : ℝ) * (κ * (2 / ηs)) ≤
            q * (τ * ηs / (10 * q) * (2 / ηs)) := by
            gcongr
            · rw [hq]; linarith
            · exact min_le_right _ _
        _ = τ / 5 := by field_simp; norm_num
    have h8 : (δ₁ + 2 * (ε * τ / 40)) * (2 / ε) = τ / 5 := by rw [hδ₁]; field_simp; norm_num
    linarith
  have h := annMean_le_off (β := β) (N := N) (c := 3 * τ / 5) (by positivity)
    (fun σ => avg_le N fun x => Set.indicator_le_self' (fun _ _ => zero_le_one) x) hgood
  linarith

theorem local_limit (C : Cited) (hβ : 1 < β) (hμ : IsParisiMeasure β μ) (γ : I → Bool) {k : ℕ}
    (hγ : Groups γ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      ∀ A : Finset I, A.Nonempty → ∀ r s : ℝ, |r| ≤ s → s ≤ 1 →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : I → ℝ≥0 → Ω → ℝ) (X : I → ℝ → Ω → ℝ),
        ScalarPaths P β μ (groupMatrix γ |r| s) W X →
      ∀ N : ℕ → Network, diffuse N →
        Tendsto (fun m => avg (N m) fun o => ∫ g,
          (Measure.pi fun _ : I => (gibbsLaw β (N m) g : Measure (Spin (N m)))).real
            {σ | (∀ a b, a ≠ b → |siteOverlap (N m) o (σ a) (σ b) - groupMatrix γ r s a b| < η) ∧
              ε < |act (N m).S (fun x => ∏ a ∈ A, signVal (σ a x)) o - signMoment P X γ r A|}
          ∂noiseLaw (N m)) atTop (𝓝 0) := by
  obtain ⟨η₀, hη₀, h⟩ := local_uniform C hβ hμ γ hγ hε
  refine ⟨η₀, hη₀, fun η _ hη A hA r s hrs hs Ω _ P _ W X hX N hN => ?_⟩
  have e1 : ∀ m, (avg (N m) fun o => ∫ g,
      (Measure.pi fun _ : I => (gibbsLaw β (N m) g : Measure (Spin (N m)))).real
        {σ | (∀ a b, a ≠ b → |siteOverlap (N m) o (σ a) (σ b) - groupMatrix γ r s a b| < η) ∧
          ε < |act (N m).S (fun x => ∏ a ∈ A, signVal (σ a x)) o - signMoment P X γ r A|}
      ∂noiseLaw (N m)) = annMean β (N m) fun σ : I → Spin (N m) => avg (N m)
        ((missSites (N m) (groupMatrix γ r s) (signMoment P X γ r A) η ε A σ).indicator
          fun _ => 1) := by
    intro m
    rw [← annMean_avg]
    simp only [pi_gibbs_real]
    rfl
  simp only [e1]
  refine Metric.tendsto_atTop'.mpr fun τ hτ => ?_
  obtain ⟨b, hb, h1⟩ := h η hη (τ / 2) (by positivity)
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (hN b hb)
  refine ⟨m₀, fun m hm => ?_⟩
  have h2 := h1 (N m) (hm₀ m hm.le) A hA r s hrs hs Ω P W X hX
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (annMean_nonneg fun σ => avg_nonneg _ fun x =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) x)]
  linarith

end SpinGlass
