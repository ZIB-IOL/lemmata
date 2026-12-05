module

public import Lemmata.ThreeSpaceNine.Cubical.FixedPoint
public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Topology.EMetricSpace.Paracompact
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

public section

namespace Lemmata.ThreeSpaceNine

open Set MeasureTheory Module
open scoped BigOperators Classical

/-- A continuous self-map preserving each face of a cube takes every interior value. -/
theorem hit_interior_of_preserves_faces {n : ℕ} (F : C(@Cubical.unit_cube n, @Cubical.unit_cube n))
    (h₀ : ∀ x i, x.val i = 0 → (F x).val i = 0)
    (h₁ : ∀ x i, x.val i = 1 → (F x).val i = 1)
    (y : Fin n → ℝ) (hy : ∀ i, y i ∈ Ioo 0 1) :
    ∃ x, (F x).val = y := by
  let G (x : @Cubical.unit_cube n) (i : Fin n) : ℝ :=
    max 0 (min 1 (x.val i + y i - (F x).val i))
  have hg (x) : G x ∈ @Cubical.unit_cube n :=
    ⟨fun i => le_max_left _ _, fun i => max_le zero_le_one (min_le_left _ _)⟩
  let g : C(@Cubical.unit_cube n, @Cubical.unit_cube n) :=
    ⟨fun x => ⟨G x, hg x⟩, Continuous.subtype_mk (by
      apply continuous_pi
      intro i
      exact continuous_const.max (continuous_const.min ((((continuous_apply i).comp
        continuous_subtype_val).add continuous_const).sub (((continuous_apply i).comp
        continuous_subtype_val).comp F.continuous)))) _⟩
  obtain ⟨x, hx⟩ := Cubical.fixed_point_unit_cube g
  refine ⟨x, funext fun i => ?_⟩
  have he := congrArg (fun z : @Cubical.unit_cube n => z.val i) hx
  change max 0 (min 1 (x.val i + y i - (F x).val i)) = x.val i at he
  have hlo := (hy i).1
  have hhi := (hy i).2
  rcases le_total (x.val i + y i - (F x).val i) 0 with h | h
  · rw [max_eq_left ((min_le_right _ _).trans h)] at he
    have := h₀ x i he.symm
    linarith
  · rw [max_eq_right (le_min zero_le_one h)] at he
    rcases le_total 1 (x.val i + y i - (F x).val i) with h' | h'
    · rw [min_eq_left h'] at he
      have := h₁ x i he.symm
      linarith
    · rw [min_eq_right h'] at he
      linarith

private theorem small_span_null {n : ℕ} {ι : Type*} (p : ι → Fin n → ℝ)
    {s : Finset ι} (hs : s.Nonempty) (hc : s.card ≤ n) :
    volume (affineSpan ℝ (range fun i : s => p i) : Set (Fin n → ℝ)) = 0 := by
  apply Measure.addHaar_affineSubspace
  intro htop
  have he : Fintype.card s = (s.card - 1) + 1 := by
    simpa using (Nat.sub_add_cancel hs.card_pos).symm
  have hdim := finrank_vectorSpan_range_le ℝ (fun i : s => p i) he
  rw [← direction_affineSpan, htop, AffineSubspace.direction_top, finrank_top,
    finrank_pi, Fintype.card_fin] at hdim
  have := hs.card_pos
  omega

/-- A finite open cover of the unit cube in which no member meets opposite faces
has a point in at least one more member than the dimension. -/
theorem cube_cover_multiplicity {n : ℕ} {ι : Type*} [Fintype ι]
    (U : ι → Set (@Cubical.unit_cube n)) (ho : ∀ i, IsOpen (U i))
    (hc : ∀ x, ∃ i, x ∈ U i)
    (hfaces : ∀ i j, ∀ x ∈ U i, ∀ z ∈ U i, x.val j = 0 → z.val j ≠ 1) :
    ∃ x, n < (Finset.univ.filter (fun i => x ∈ U i)).card := by
  classical
  by_contra! hsmall
  obtain ⟨w, hw⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U ho
    (fun x _ => mem_iUnion.mpr (hc x))
  have hs (x) : ∑ i, w i x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using w.sum_eq_one (mem_univ x)
  let p (i : ι) (j : Fin n) : ℝ := if ∃ z ∈ U i, z.val j = 1 then 1 else 0
  let f (x : @Cubical.unit_cube n) : Fin n → ℝ := ∑ i, w i x • p i
  have fe (x) (j) : f x j = ∑ i, w i x * p i j := by simp [f, Finset.sum_apply]
  have fc : Continuous f := by dsimp [f]; fun_prop
  have hf (x) : f x ∈ @Cubical.unit_cube n := by
    constructor
    · intro j
      rw [fe]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (w.nonneg i x) (by dsimp [p]; split <;> norm_num)
    · intro j
      change f x j ≤ (1 : ℝ)
      rw [fe, ← hs x]
      exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (w.nonneg i x)
        (by dsimp [p]; split <;> norm_num)
  let F : C(@Cubical.unit_cube n, @Cubical.unit_cube n) :=
    ⟨fun x => ⟨f x, hf x⟩, fc.subtype_mk _⟩
  have h₀ (x) (j) (hj : x.val j = 0) : (F x).val j = 0 := by
    change f x j = 0
    rw [fe]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hz : w i x = 0
    · simp [hz]
    · have hno : ¬ ∃ z ∈ U i, z.val j = 1 := by
        rintro ⟨z, hzu, hzj⟩
        exact hfaces i j x (hw i (subset_closure hz)) z hzu hj hzj
      simp only [p, ite_eq_right hno, mul_zero]
  have h₁ (x) (j) (hj : x.val j = 1) : (F x).val j = 1 := by
    change f x j = 1
    rw [fe, ← hs x]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hz : w i x = 0
    · simp [hz]
    · have hyes : ∃ z ∈ U i, z.val j = 1 := ⟨x, hw i (subset_closure hz), hj⟩
      simp only [p, ite_eq_left hyes, mul_one]
  let S := {s : Finset ι // s.Nonempty ∧ s.card ≤ n}
  let plane (s : S) : Set (Fin n → ℝ) := affineSpan ℝ (range fun i : s.val => p i)
  have hnull : volume (⋃ s, plane s) = 0 := measure_iUnion_null fun s =>
    small_span_null p s.property.1 s.property.2
  let V : Set (Fin n → ℝ) := ⋂ j, (fun y => y j) ⁻¹' Ioo 0 1
  have hsub : V ⊆ ⋃ s, plane s := by
    intro y hy
    obtain ⟨x, hx⟩ := hit_interior_of_preserves_faces F h₀ h₁ y (mem_iInter.mp hy)
    let s := Finset.univ.filter (fun i => w i x ≠ 0)
    have hsum : ∑ i ∈ s, w i x = ∑ i, w i x := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i _ hi
      simpa [s] using hi
    have hpos : s.Nonempty := by
      by_contra! he
      simp [he, hs] at hsum
    have hc' : s.card ≤ n := by
      apply le_trans (Finset.card_le_card ?_) (hsmall x)
      intro i hi
      have hn : w i x ≠ 0 := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw i (subset_closure hn)⟩
    refine mem_iUnion.mpr ⟨⟨s, hpos, hc'⟩, ?_⟩
    rw [← hx]
    change ∑ i, w i x • p i ∈ affineSpan ℝ (range fun i : s => p i)
    rw [← Finset.sum_subset (s₁ := s) (Finset.filter_subset _ _)
      (fun i _ hi => by
        have h : w i x = 0 := by simpa [s] using hi
        simp [h])]
    apply (affineSpan ℝ (range fun i : s => p i)).convex.sum_mem
      (fun i _ => w.nonneg i x) (hsum.trans (hs x))
    exact fun i hi => mem_affineSpan ℝ ⟨⟨i, hi⟩, rfl⟩
  have hopen : IsOpen V := isOpen_iInter_of_finite fun j =>
    isOpen_Ioo.preimage (continuous_apply j)
  have hne : V.Nonempty := ⟨fun _ => 1/2, mem_iInter.mpr fun _ => by
    change (0 : ℝ) < 1 / 2 ∧ 1 / 2 < 1
    norm_num⟩
  exact (hopen.measure_pos volume hne).ne' (measure_mono_null hsub hnull)

end Lemmata.ThreeSpaceNine
