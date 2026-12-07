module

public import Lemmata.ThreeSpaceColorBounds.Contacts
public import Mathlib.Analysis.Convex.Strict.Extreme
public import Mathlib.Analysis.Convex.Topology

/-! # Ten colors for countable convex pieces and locally finite tilings -/
@[expose] public section
namespace Lemmata.ThreeSpaceColorBounds.Contacts
open Lemmata.ThreeSpaceColoring Metric Set Filter MeasureTheory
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

/-- A connected monochromatic piece stays on one side of the unit sphere
about any point of its color closure, including a limit of different pieces. -/
private theorem piece_side_of_mem_closure {A P : Set Space} (hP : IsPreconnected P) (hPA : P ⊆ A)
    (hind : ∀ x ∈ A, ∀ y ∈ A, dist x y ≠ 1) {x : Space} (hx : x ∈ closure A) :
    P ⊆ closedBall x 1 ∨ ∀ z ∈ P, 1 ≤ dist z x := by
  let inside : Set Space := ⋂ z ∈ P, {w | dist z w ≤ 1}
  let outside : Set Space := ⋂ z ∈ P, {w | 1 ≤ dist z w}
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

private theorem null_contact_of_convex_pieces {A : Set Space}
    (hi : ∀ x ∈ A, ∀ y ∈ A, dist x y ≠ 1) (P : ℕ → Set Space) (pieces : A = ⋃ n, P n)
    (cv : ∀ n, Convex ℝ (P n)) (ext : ∀ n, ((P n).extremePoints ℝ).Countable)
    (x : Space) (U : FrameGroup)
    (hcl : x ∈ closure A ∨ x + (rotate U northPole : Space) ∈ closure A) :
    volume ((contactCircle x U) ⁻¹' A) = 0 := by
  have countable (z : Space) (hz : z ∈ closure A) : (A ∩ sphere z 1).Countable := by
    rw [pieces, iUnion_inter]
    apply countable_iUnion
    intro n
    have hsub : P n ⊆ A := pieces ▸ subset_iUnion P n
    exact countable_cell_contact (cv n) (ext n) z
      (piece_side_of_mem_closure (cv n).isPreconnected hsub hi hz)
  rcases hcl with hx | hy
  · exact null_trace_of_countable_contacts (fun t => (contactCircle_distances x U t).1) (countable _ hx)
  · exact null_trace_of_countable_contacts (fun t => (contactCircle_distances x U t).2) (countable _ hy)

/-- For nine partial colors made of countably many convex pieces with countably many
extreme points, the uncovered set has positive volume or a positive-length trace
on one circle of common unit neighbors based in the cube. -/
theorem volume_or_circle_gap_of_convex_pieces (a : Space) (A : Fin 9 → Set Space)
    (hm : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A))
    (hi : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist x y ≠ 1)
    (P : Fin 9 → ℕ → Set Space) (pieces : ∀ i, A i = ⋃ n, P i n)
    (cv : ∀ i n, Convex ℝ (P i n)) (ext : ∀ i n, ((P i n).extremePoints ℝ).Countable) :
    let H := cthickening 1 (closedUnitCube a) \ ⋃ i, A i
    0 < volume H ∨ ∃ x ∈ closedUnitCube a, ∃ U, 0 < volume ((contactCircle x U) ⁻¹' H) := by
  apply volume_or_circle_gap_of_nine a A hm hd hi
  exact fun x _ U i => null_contact_of_convex_pieces (hi i) (P i) (pieces i) (cv i) (ext i) x U

/-- Ten colors are necessary on the closed unit neighborhood of a unit cube
when each Borel class is a countable union of convex pieces, each with
countably many extreme points. The pieces may accumulate. -/
theorem ten_for_countable_convex_pieces {k : ℕ} (a : Space) (A : Fin k → Set Space)
    (hm : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A))
    (hi : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist x y ≠ 1)
    (cover : ∀ z ∈ cthickening 1 (closedUnitCube a), ∃ i, z ∈ A i)
    (P : Fin k → ℕ → Set Space) (pieces : ∀ i, A i = ⋃ n, P i n)
    (cv : ∀ i n, Convex ℝ (P i n)) (ext : ∀ i n, ((P i n).extremePoints ℝ).Countable) :
    10 ≤ k := by
  apply ten_le_of_null_contacts_in_unit_cube a A hm hd hi cover
  exact fun x _ U i => null_contact_of_convex_pieces (hi i) (P i) (pieces i) (cv i) (ext i) x U

/-- In particular, countable unions of polytopes need ten labels on this bounded region.
Measurability follows from the polytopal representation. -/
theorem ten_for_countable_polytopes {k : ℕ} (a : Space) (A : Fin k → Set Space)
    (hd : Pairwise (Function.onFun Disjoint A))
    (hi : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist x y ≠ 1)
    (cover : ∀ z ∈ cthickening 1 (closedUnitCube a), ∃ i, z ∈ A i)
    (pieces : ∀ i, ∃ v : ℕ → Finset Space, A i = ⋃ n, convexHull ℝ (v n : Set Space)) :
    10 ≤ k := by
  choose v hv using pieces
  have hm (i) : MeasurableSet (A i) := by
    rw [hv i]
    exact MeasurableSet.iUnion fun n => ((v i n).finite_toSet.isCompact_convexHull ℝ).isClosed.measurableSet
  exact ten_for_countable_convex_pieces a A hm hd hi cover _ hv (fun _ _ => convex_convexHull ℝ _)
    (fun i n => (v i n).finite_toSet.countable.mono (extremePoints_convexHull_subset (𝕜 := ℝ)))

/-- On a closed cube of side three, a proper coloring by countable unions of
polytopes requires at least ten colors. -/
theorem ten_for_polytopes_on_cube {k : ℕ} (a : Space) (A : Fin k → Set Space)
    (hd : Pairwise (Function.onFun Disjoint A))
    (hi : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist x y ≠ 1)
    (cover : ∀ z : Space, (∀ j, z j ∈ Icc (a j - 1) (a j + 2)) → ∃ i, z ∈ A i)
    (pieces : ∀ i, ∃ v : ℕ → Finset Space, A i = ⋃ n, convexHull ℝ (v n : Set Space)) :
    10 ≤ k := by
  apply ten_for_countable_polytopes a A hd hi _ pieces
  intro z hz
  have cl : IsClosed (closedUnitCube a) := by
    change IsClosed {u : Space | ∀ j, u j ∈ Icc (a j) (a j + 1)}
    simp only [ofPred_forall]
    exact isClosed_iInter fun j => isClosed_Icc.preimage (PiLp.continuous_apply 2 _ j)
  rw [cl.cthickening_eq_biUnion_closedBall (by norm_num : (0 : ℝ) ≤ 1)] at hz
  obtain ⟨x, hx, hr⟩ := mem_iUnion₂.mp hz
  apply cover z
  intro j
  have h := (PiLp.dist_apply_le z x j).trans (show dist z x ≤ 1 from hr)
  rw [Real.dist_eq, abs_le] at h
  have hcoord := hx j
  exact ⟨by linarith [h.1, hcoord.1], by linarith [h.2, hcoord.2]⟩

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
