module

public import Lemmata.ThreeSpaceColorBounds.Spheres.Model
public import Mathlib.Analysis.Convex.Strict.Extreme
public import Mathlib.Analysis.Convex.Topology

/-! Countability of unit contact for convex pieces, following ThreeSpaceColorBounds/Polytopes. -/
@[expose] public section
namespace Lemmata.ThreeSpaceColorBounds.Spheres
open Metric Set
variable {d : ℕ}
/-- A convex set outside the open unit ball can touch its sphere at most once. -/
theorem exterior_contact_subsingleton {P : Set (E d)} (cv : Convex ℝ P) (x : (E d))
    (hout : ∀ z ∈ P, 1 ≤ dist z x) : (P ∩ sphere x 1).Subsingleton := by
  intro a ha b hb
  by_contra hne
  have hm := (strictConvex_closedBall ℝ x (1:ℝ)).openSegment_subset
    (sphere_subset_closedBall ha.2) (sphere_subset_closedBall hb.2) hne (midpoint_mem_openSegment (𝕜 := ℝ) a b)
  rw [interior_closedBall _ one_ne_zero] at hm
  exact (not_lt_of_ge (hout _ (cv.midpoint_mem ha.1 hb.1))) hm

/-- Inside the unit ball all contact points are extreme. Outside its interior
there is at most one contact point. -/
theorem countable_cell_contact [NeZero d] {P : Set (E d)} (cv : Convex ℝ P)
    (ext : (P.extremePoints ℝ).Countable) (x : (E d))
    (h : P ⊆ closedBall x 1 ∨ ∀ z ∈ P, 1 ≤ dist z x) : (P ∩ sphere x 1).Countable := by
  rcases h with hin | hout
  · apply ext.mono
    intro z hz
    apply inter_extremePoints_subset_extremePoints_of_subset (𝕜 := ℝ) hin
    exact ⟨hz.1, (StrictConvexSpace.extremePoints_closedBall_eq_sphere (x := x) (r := (1:ℝ))).symm ▸ hz.2⟩
  · exact (exterior_contact_subsingleton cv x hout).countable

/-- A polytope entirely inside the unit ball can touch its sphere only at a
generating vertex. An exterior convex set can touch it at most once. -/
theorem finite_cell_contact [NeZero d] (v : Finset (E d)) (x : (E d))
    (h : convexHull ℝ (v : Set (E d)) ⊆ closedBall x 1 ∨
      ∀ z ∈ convexHull ℝ (v : Set (E d)), 1 ≤ dist z x) :
    (convexHull ℝ (v : Set (E d)) ∩ sphere x 1).Finite := by
  rcases h with hin | hout
  · apply v.finite_toSet.subset
    intro z hz
    apply extremePoints_convexHull_subset (𝕜 := ℝ)
    apply inter_extremePoints_subset_extremePoints_of_subset (𝕜 := ℝ) hin
    exact ⟨hz.1, (StrictConvexSpace.extremePoints_closedBall_eq_sphere (x := x) (r := (1:ℝ))).symm ▸ hz.2⟩
  · exact (exterior_contact_subsingleton (convex_convexHull ℝ _) x hout).finite

/-- A connected monochromatic piece stays on one side of the unit sphere
about any point of its color closure, including a limit of different pieces. -/
theorem piece_side_of_mem_closure {X : Type*} [MetricSpace X] {A P : Set X} (hP : IsPreconnected P) (hPA : P ⊆ A)
    (hind : ∀ x ∈ A, ∀ y ∈ A, dist x y ≠ 1) {x : X} (hx : x ∈ closure A) :
    P ⊆ closedBall x 1 ∨ ∀ z ∈ P, 1 ≤ dist z x := by
  let inside : Set X := ⋂ z ∈ P, {w | dist z w ≤ 1}
  let outside : Set X := ⋂ z ∈ P, {w | 1 ≤ dist z w}
  have cl₁ : IsClosed inside := isClosed_biInter fun _ _ =>
    isClosed_le (continuous_const.dist continuous_id) continuous_const
  have cl₂ : IsClosed outside := isClosed_biInter fun _ _ =>
    isClosed_le continuous_const (continuous_const.dist continuous_id)
  have sub : A ⊆ inside ∪ outside := by
    intro w hw
    by_cases h : ∀ z ∈ P, dist z w ≤ 1
    · exact Or.inl (mem_iInter₂.mpr h)
    · push Not at h
      obtain ⟨v, hv, hfar⟩ := h
      right
      apply mem_iInter₂.mpr
      intro u hu
      change 1 ≤ dist u w
      by_contra! hnear
      obtain ⟨z, hz, he⟩ := hP.intermediate_value hu hv (f := fun z => dist z w)
        (by fun_prop) ⟨hnear.le, hfar.le⟩
      exact hind z (hPA hz) w hw he
  rcases closure_minimal sub (cl₁.union cl₂) hx with h | h
  · left
    change x ∈ ⋂ z ∈ P, {w | dist z w ≤ 1} at h
    simpa only [mem_iInter, mem_ofPred_eq, subset_def, mem_closedBall] using h
  · right
    change x ∈ ⋂ z ∈ P, {w | 1 ≤ dist z w} at h
    simpa only [mem_iInter, mem_ofPred_eq] using h

/-- The trace of a color on the unit sphere about any of its closure points is countable. -/
theorem countable_contact [NeZero d] {A : Set (E d)} (hi : ∀ x ∈ A, ∀ y ∈ A, dist x y ≠ 1)
    (P : ℕ → Set (E d)) (pieces : A = ⋃ n, P n) (cv : ∀ n, Convex ℝ (P n))
    (ext : ∀ n, ((P n).extremePoints ℝ).Countable) {x : E d} (hx : x ∈ closure A) :
    (A ∩ sphere x 1).Countable := by
  rw [pieces, iUnion_inter]
  apply countable_iUnion
  intro n
  have sub : P n ⊆ A := pieces ▸ subset_iUnion P n
  exact countable_cell_contact (cv n) (ext n) x
    (piece_side_of_mem_closure (cv n).isPreconnected sub hi hx)

end Lemmata.ThreeSpaceColorBounds.Spheres
