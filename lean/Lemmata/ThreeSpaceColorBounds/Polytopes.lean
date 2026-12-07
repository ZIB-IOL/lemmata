module

public import Lemmata.ThreeSpaceColorBounds.Contacts
public import Mathlib.Analysis.Convex.Strict.Extreme
public import Mathlib.Analysis.Convex.Topology

/-! # Ten colors for colorings subordinate to locally finite polytopes -/
@[expose] public section
namespace Lemmata.ThreeSpaceColorBounds.Contacts
open Lemmata.ThreeSpaceColoring Metric Set Filter
open scoped Topology Classical
noncomputable section

/-- Distances between two monochromatic convex interiors stay on one side of
one. The corresponding weak inequality persists on the two closed cells. -/
theorem cell_distance_dichotomy {P Q : Set Space} (hP : Convex ℝ P) (hQ : Convex ℝ Q)
    (pc : IsClosed P) (qc : IsClosed Q) (pne : (interior P).Nonempty) (qne : (interior Q).Nonempty)
    (hind : ∀ a ∈ interior P, ∀ b ∈ interior Q, dist a b ≠ 1) :
    (∀ a ∈ P, ∀ b ∈ Q, dist a b ≤ 1) ∨ (∀ a ∈ P, ∀ b ∈ Q, 1 ≤ dist a b) := by
  let S := interior P ×ˢ interior Q
  let d (u : Space × Space) := dist u.1 u.2
  have hc : Continuous d := continuous_fst.dist continuous_snd
  have hconn : IsPreconnected S := hP.interior.isPreconnected.prod hQ.interior.isPreconnected
  have hcl : closure S = P ×ˢ Q := by
    rw [show S = _ from rfl,closure_prod_eq,hP.closure_interior_eq_closure_of_nonempty_interior pne,
      hQ.closure_interior_eq_closure_of_nonempty_interior qne,pc.closure_eq,qc.closure_eq]
  by_cases h : ∀ z ∈ S, d z ≤ 1
  · left
    have H : closure S ⊆ {z | d z ≤ 1} := closure_minimal h (isClosed_le hc continuous_const)
    rw [hcl] at H
    intro a ha b hb
    exact H (a := (a,b)) ⟨ha,hb⟩
  · push Not at h
    obtain ⟨w,hw,hwgt⟩ := h
    have H : S ⊆ {z | 1 ≤ d z} := by
      intro z hz
      change 1 ≤ d z
      by_contra! hlt
      obtain ⟨v,hv,heq⟩ := hconn.intermediate_value hz hw hc.continuousOn ⟨hlt.le,hwgt.le⟩
      exact hind _ hv.1 _ hv.2 heq
    have hh : closure S ⊆ {z | 1 ≤ d z} := closure_minimal H (isClosed_le continuous_const hc)
    rw [hcl] at hh
    right
    intro a ha b hb
    exact hh (a := (a,b)) ⟨ha,hb⟩

/-- A convex set outside the open unit ball can touch its sphere at most once. -/
theorem exterior_contact_subsingleton {P : Set Space} (cv : Convex ℝ P) (x : Space)
    (hout : ∀ z ∈ P, 1 ≤ dist z x) : (P ∩ sphere x 1).Subsingleton := by
  intro a ha b hb
  by_contra hne
  have hm := (strictConvex_closedBall ℝ x (1:ℝ)).openSegment_subset
    (sphere_subset_closedBall ha.2) (sphere_subset_closedBall hb.2) hne (midpoint_mem_openSegment (𝕜 := ℝ) a b)
  rw [interior_closedBall _ one_ne_zero] at hm
  exact (not_lt_of_ge (hout _ (cv.midpoint_mem ha.1 hb.1))) hm

/-- Inside the unit ball all contact points are extreme. Outside its interior
there is at most one contact point. -/
theorem countable_cell_contact {P : Set Space} (cv : Convex ℝ P)
    (ext : (P.extremePoints ℝ).Countable) (x : Space)
    (h : P ⊆ closedBall x 1 ∨ ∀ z ∈ P, 1 ≤ dist z x) : (P ∩ sphere x 1).Countable := by
  rcases h with hin | hout
  · apply ext.mono
    intro z hz
    apply inter_extremePoints_subset_extremePoints_of_subset (𝕜 := ℝ) hin
    exact ⟨hz.1, (StrictConvexSpace.extremePoints_closedBall_eq_sphere (x := x) (r := (1:ℝ))).symm ▸ hz.2⟩
  · exact (exterior_contact_subsingleton cv x hout).countable

/-- A polytope entirely inside the unit ball can touch its sphere only at a
generating vertex. An exterior convex set can touch it at most once. -/
theorem finite_cell_contact (v : Finset Space) (x : Space)
    (h : convexHull ℝ (v : Set Space) ⊆ closedBall x 1 ∨
      ∀ z ∈ convexHull ℝ (v : Set Space), 1 ≤ dist z x) :
    (convexHull ℝ (v : Set Space) ∩ sphere x 1).Finite := by
  rcases h with hin | hout
  · apply v.finite_toSet.subset
    intro z hz
    apply extremePoints_convexHull_subset (𝕜 := ℝ)
    apply inter_extremePoints_subset_extremePoints_of_subset (𝕜 := ℝ) hin
    exact ⟨hz.1, (StrictConvexSpace.extremePoints_closedBall_eq_sphere (x := x) (r := (1:ℝ))).symm ▸ hz.2⟩
  · exact (exterior_contact_subsingleton (convex_convexHull ℝ _) x hout).finite

/-- A Borel coloring respecting the labels of its incident cells needs ten colors
if every cell has only countably many extreme points. -/
theorem ten_for_cell_coloring {ι : Type*} {k : ℕ} (c : Space → Fin k) (hm : Measurable c)
    (hc : Proper c) (P : ι → Set Space) (label : ι → Fin k) (lf : LocallyFinite P)
    (cv : ∀ j, Convex ℝ (P j)) (closed : ∀ j, IsClosed (P j))
    (ext : ∀ j, ((P j).extremePoints ℝ).Countable) (full : ∀ j, (interior (P j)).Nonempty)
    (inside : ∀ j, ∀ z ∈ interior (P j), c z = label j)
    (incident : ∀ z, ∃ j, z ∈ P j ∧ c z = label j) : 10 ≤ k := by
  by_contra! h
  have hk : k ≤ 9 := by omega
  let cast := Fin.castLEEmb hk
  let d := cast ∘ c
  have hd : Measurable d := (measurable_of_finite cast).comp hm
  obtain ⟨i,x,hx,hbad⟩ := uncountable_contact_of_nine d hd (fun a b hab => cast.injective.ne (hc a b hab))
  let J := {j : ι // cast (label j) = i}
  have hclosed : IsClosed (⋃ j : J, P j.val) :=
    (lf.comp_injective Subtype.val_injective).isClosed_iUnion fun j => closed j.val
  have hcov : {z | d z = i} ⊆ ⋃ j : J, P j.val := by
    intro z hz
    obtain ⟨j,hj,hc'⟩ := incident z
    exact mem_iUnion.mpr ⟨⟨j, by simpa [d,hc'] using hz⟩,hj⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp ((closure_minimal hcov hclosed) hx)
  have countable (l : J) : (P l.val ∩ sphere x 1).Countable := by
    rcases cell_distance_dichotomy (cv j.val) (cv l.val)
      (closed j.val) (closed l.val) (full j.val) (full l.val)
      (fun a ha b hb hab => hc a b hab ((inside _ _ ha).trans ((cast.injective (j.prop.trans l.prop.symm)).trans (inside _ _ hb).symm))) with H | H
    · exact countable_cell_contact (cv l.val) (ext l.val) _ (Or.inl (fun z hz => by rw [mem_closedBall,dist_comm]; exact H x hj _ hz))
    · exact countable_cell_contact (cv l.val) (ext l.val) _ (Or.inr (fun z hz => by rw [dist_comm]; exact H x hj _ hz))
  have lf' := lf.comp_injective (Subtype.val_injective (p := fun j => cast (label j) = i))
  have hits := lf'.finite_nonempty_inter_compact (isCompact_sphere x 1)
  apply hbad
  apply (hits.countable.biUnion (fun j _ => countable j)).mono
  intro z hz
  obtain ⟨l,hl⟩ := mem_iUnion.mp (hcov hz.1)
  exact mem_iUnion₂.mpr ⟨l, ⟨z,hl,hz.2⟩,hl,hz.2⟩

end
end Lemmata.ThreeSpaceColorBounds.Contacts
