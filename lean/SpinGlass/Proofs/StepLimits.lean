-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import SpinGlass.Definitions
public import SpinGlass.Proofs.ExtPaths
public import SpinGlass.Proofs.ExtDense

/-! Limits over step paths: a function on step paths that is `1`-Lipschitz in `L¹` converges to its `stepLimit`. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace SpinGlass

theorem normOne_sub_comm {k : ℕ} (a b : Path k) : normOne (a - b) = normOne (b - a) := by
  have h : (fun s => frob ((a - b) s)) = fun s => frob ((b - a) s) := by
    funext s
    have h1 : dotM ((a - b) s) ((a - b) s) = dotM ((b - a) s) ((b - a) s) := by
      unfold dotM
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      change (a s i j - b s i j) * (a s i j - b s i j) =
        (b s i j - a s i j) * (b s i j - a s i j)
      ring
    unfold frob
    rw [h1]
  unfold normOne
  rw [h]

/-- If `|S x - S y| ≤ d x + d y`, then `S` converges along the filter `d → 0`, if this filter is not trivial. -/
theorem tendsto_of_le_add {α : Type*} (d S : α → ℝ) (hF : (Filter.comap d (𝓝 0)).NeBot)
    (h : ∀ x y, |S x - S y| ≤ d x + d y) :
    Tendsto S (Filter.comap d (𝓝 0)) (𝓝 (limUnder (Filter.comap d (𝓝 0)) S)) := by
  have hd : Tendsto d (Filter.comap d (𝓝 0)) (𝓝 0) := tendsto_comap
  have hC : Cauchy (Filter.map S (Filter.comap d (𝓝 0))) := by
    refine Metric.cauchy_iff.mpr ⟨hF.map S, fun ε hε => ?_⟩
    have hev : ∀ᶠ x in Filter.comap d (𝓝 0), d x < ε / 2 :=
      hd.eventually_lt_const (half_pos hε)
    refine ⟨S '' {x | d x < ε / 2}, Filter.image_mem_map hev, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hx' : d x < ε / 2 := hx
    have hy' : d y < ε / 2 := hy
    have hxy := h x y
    rw [Real.dist_eq]
    linarith
  obtain ⟨a, ha⟩ := CompleteSpace.complete hC
  exact tendsto_nhds_limUnder ⟨a, ha⟩

/-- For an integrable path `q` of the cone the filter of the step paths that tend to `q` in `L¹` is not trivial. -/
theorem steps_neBot {k : ℕ} {q : Path k} (hq : Q1 q) :
    (Filter.comap (fun l : {l : Grid k // l.Valid} => normOne (l.1.path - q)) (𝓝 0)).NeBot := by
  obtain ⟨l, hl, hl1, -⟩ := steps_dense hq
  have hu : Tendsto (fun n => (⟨l n, hl n⟩ : {l : Grid k // l.Valid})) atTop
      (Filter.comap (fun l : {l : Grid k // l.Valid} => normOne (l.1.path - q)) (𝓝 0)) :=
    tendsto_comap_iff.mpr hl1
  exact hu.neBot

/-- A function on step paths that is `1`-Lipschitz in `L¹` converges to its `stepLimit` at every integrable path of the cone. -/
theorem stepLimit_tendsto {k : ℕ} (S : Grid k → ℝ)
    (hS : ∀ l l' : Grid k, l.Valid → l'.Valid → |S l - S l'| ≤ normOne (l.path - l'.path))
    {q : Path k} (hq : Q1 q) :
    Tendsto (fun l : {l : Grid k // l.Valid} => S l.1)
      (Filter.comap (fun l : {l : Grid k // l.Valid} => normOne (l.1.path - q)) (𝓝 0))
      (𝓝 (stepLimit S q)) := by
  unfold stepLimit
  refine tendsto_of_le_add (fun l : {l : Grid k // l.Valid} => normOne (l.1.path - q))
    (fun l => S l.1) (steps_neBot hq) fun x y => ?_
  have h1 := hS x.1 y.1 x.2 y.2
  have h2 := normOne_add_le (Grid.path_Q2 x.2).1.int hq.int (Grid.path_Q2 y.2).1.int
  rw [normOne_sub_comm q y.1.path] at h2
  exact h1.trans h2

end SpinGlass
