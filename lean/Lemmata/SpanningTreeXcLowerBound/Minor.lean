module

public import Lemmata.SpanningTreeXcLowerBound.MinorTrees
public import Lemmata.SpanningTreeXcLowerBound.MinorModel

@[expose] public section

/-!
# Spanning tree polytopes under contraction

A spanning minor model selects tree edges inside each branch set and one representative per
edge of the minor. Requiring the first set of edges and forbidding all non-selected edges
cuts out a face. Projecting it to the representative coordinates gives the minor's polytope.
-/

namespace Lemmata.SpanningTreeXcLowerBound

open Lemmata.ExtendedFormulations
open scoped BigOperators

noncomputable section

variable {V W : Type*}

private def coordinateFunctional (F D : Finset (Sym2 V)) : (Sym2 V → ℝ) →ᵃ[ℝ] ℝ where
  toFun x := (∑ e ∈ F, (1 - x e)) + ∑ e ∈ D, x e
  linear := (∑ e ∈ D, LinearMap.proj (R := ℝ) (φ := fun _ : Sym2 V => ℝ) e) -
    ∑ e ∈ F, LinearMap.proj (R := ℝ) (φ := fun _ : Sym2 V => ℝ) e
  map_vadd' x v := by
    simp only [vadd_eq_add, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.coe_proj, Function.eval]
    ring

private theorem coordinateFunctional_nonneg (F D : Finset (Sym2 V)) (T : SimpleGraph V) :
    0 ≤ coordinateFunctional F D (graphIncidence T) :=
  add_nonneg (Finset.sum_nonneg fun e _ => sub_nonneg.mpr (graphIncidence_le_one T e))
    (Finset.sum_nonneg fun e _ => graphIncidence_nonneg T e)

private theorem coordinateFunctional_zero (F D : Finset (Sym2 V)) (T : SimpleGraph V) :
    coordinateFunctional F D (graphIncidence T) = 0 ↔
      (∀ e ∈ F, e ∈ T.edgeSet) ∧ (∀ e ∈ D, e ∉ T.edgeSet) := by
  change (∑ e ∈ F, (1 - graphIncidence T e)) + ∑ e ∈ D, graphIncidence T e = 0 ↔ _
  have hf : 0 ≤ ∑ e ∈ F, (1 - graphIncidence T e) :=
    Finset.sum_nonneg fun e _ => sub_nonneg.mpr (graphIncidence_le_one T e)
  have hd : 0 ≤ ∑ e ∈ D, graphIncidence T e := Finset.sum_nonneg fun e _ => graphIncidence_nonneg T e
  constructor
  · intro h
    have hF := (Finset.sum_eq_zero_iff_of_nonneg
      fun e _ => sub_nonneg.mpr (graphIncidence_le_one T e)).mp (by linarith :
        ∑ e ∈ F, (1 - graphIncidence T e) = 0)
    have hD := (Finset.sum_eq_zero_iff_of_nonneg
      fun e _ => graphIncidence_nonneg T e).mp (by linarith : ∑ e ∈ D, graphIncidence T e = 0)
    constructor
    · intro e he
      by_contra hno
      exact (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [graphIncidence_of_notMem hno] using hF e he)
    · intro e he hyes
      exact (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [graphIncidence_of_mem hyes] using hD e he)
  · rintro ⟨hF, hD⟩
    rw [Finset.sum_eq_zero (fun e he => by simp [graphIncidence_of_mem (hF e he)]),
      Finset.sum_eq_zero (fun e he => graphIncidence_of_notMem (hD e he)), add_zero]

private def representativeProjection {H : SimpleGraph W}
    (rep : H.edgeSet → Sym2 V) : (Sym2 V → ℝ) →ᵃ[ℝ] (Sym2 W → ℝ) := by
  classical
  let linear : (Sym2 V → ℝ) →ₗ[ℝ] (Sym2 W → ℝ) :=
    { toFun := fun x e => if he : e ∈ H.edgeSet then x (rep ⟨e, he⟩) else 0
      map_add' := by intro x y; funext e; by_cases he : e ∈ H.edgeSet <;> simp [he]
      map_smul' := by intro c x; funext e; by_cases he : e ∈ H.edgeSet <;> simp [he] }
  exact linear.toAffineMap

private theorem representativeProjection_incidence {H U : SimpleGraph W} (hU : U ≤ H)
    (rep : H.edgeSet → Sym2 V) (T : SimpleGraph V)
    (h : ∀ e : H.edgeSet, rep e ∈ T.edgeSet ↔ e.val ∈ U.edgeSet) :
    representativeProjection rep (graphIncidence T) = graphIncidence U := by
  classical
  funext e
  change (if he : e ∈ H.edgeSet then graphIncidence T (rep ⟨e, he⟩) else 0) = graphIncidence U e
  by_cases he : e ∈ H.edgeSet
  · simp only [he, ↓reduceDIte]
    by_cases hUe : e ∈ U.edgeSet
    · rw [graphIncidence_of_mem ((h ⟨e, he⟩).mpr hUe), graphIncidence_of_mem hUe]
    · rw [graphIncidence_of_notMem ((h ⟨e, he⟩).not.mpr hUe), graphIncidence_of_notMem hUe]
  · simpa only [he, ↓reduceDIte] using
      (graphIncidence_of_notMem (G := U) (fun h' => he (SimpleGraph.edgeSet_mono hU h'))).symm

private theorem face_of_treeCorrespondence [Finite V] {G : SimpleGraph V} {H : SimpleGraph W}
    (F : Set (Sym2 V)) (rep : H.edgeSet → Sym2 V)
    (lift : ∀ U : SimpleGraph W, U ≤ H → U.IsTree → ∃ T : SimpleGraph V,
      T ≤ G ∧ T.IsTree ∧ F ⊆ T.edgeSet ∧ T.edgeSet ⊆ F ∪ Set.range rep ∧
        ∀ e : H.edgeSet, rep e ∈ T.edgeSet ↔ e.val ∈ U.edgeSet)
    (contract : ∀ T : SimpleGraph V, T ≤ G → T.IsTree → F ⊆ T.edgeSet →
      T.edgeSet ⊆ F ∪ Set.range rep → ∃ U : SimpleGraph W,
        U ≤ H ∧ U.IsTree ∧ ∀ e : H.edgeSet, rep e ∈ T.edgeSet ↔ e.val ∈ U.edgeSet) :
    ∃ (g : (Sym2 V → ℝ) →ᵃ[ℝ] ℝ) (π : (Sym2 V → ℝ) →ᵃ[ℝ] (Sym2 W → ℝ)),
      (∀ x ∈ graphTreePolytope G, 0 ≤ g x) ∧
      π '' (graphTreePolytope G ∩ {x | g x = 0}) = graphTreePolytope H ∧
      Set.InjOn π (graphTreePolytope G ∩ {x | g x = 0}) := by
  classical
  let D := (F ∪ Set.range rep)ᶜ
  let fixEdges := coordinateFunctional F.toFinite.toFinset D.toFinite.toFinset
  let treesG := {T : SimpleGraph V // T ≤ G ∧ T.IsTree}
  let vec (T : treesG) := graphIncidence T.val
  let proj := representativeProjection rep
  have hRange : Set.range vec = graphIncidence '' {T : SimpleGraph V | T ≤ G ∧ T.IsTree} := by
    ext x; constructor
    · rintro ⟨T, rfl⟩
      exact ⟨T.val, T.property, rfl⟩
    · rintro ⟨T, hT, rfl⟩
      exact ⟨⟨T, hT⟩, rfl⟩
  have hZero (T : treesG) : fixEdges (vec T) = 0 ↔
      F ⊆ T.val.edgeSet ∧ T.val.edgeSet ⊆ F ∪ Set.range rep := by
    rw [coordinateFunctional_zero]
    simp only [Set.Finite.mem_toFinset, Set.subset_def, D, Set.mem_compl_iff]
    exact and_congr_right (fun _ => forall_congr' (fun e => not_imp_not))
  have hSlice : graphTreePolytope G ∩ {x | fixEdges x = 0} =
      convexHull ℝ (vec '' {T | fixEdges (vec T) = 0}) := by
    simpa only [hRange, graphTreePolytope] using
      convexHull_face vec fixEdges (fun T => coordinateFunctional_nonneg _ _ T.val)
  have hProj : proj '' (vec '' {T | fixEdges (vec T) = 0}) =
      graphIncidence '' {U : SimpleGraph W | U ≤ H ∧ U.IsTree} := by
    ext x; constructor
    · rintro ⟨_, ⟨T, hz, rfl⟩, rfl⟩
      obtain ⟨hF, hD⟩ := (hZero T).mp hz
      obtain ⟨U, hUH, hU, hRep⟩ := contract T.val T.property.1 T.property.2 hF hD
      exact ⟨U, ⟨hUH, hU⟩, (representativeProjection_incidence hUH rep T.val hRep).symm⟩
    · rintro ⟨U, ⟨hUH, hU⟩, rfl⟩
      obtain ⟨T, hTG, hT, hF, hD, hRep⟩ := lift U hUH hU
      let v : treesG := ⟨T, hTG, hT⟩
      exact ⟨vec v, ⟨v, (hZero v).mpr ⟨hF, hD⟩, rfl⟩,
        representativeProjection_incidence hUH rep T hRep⟩
  have hNonneg : ∀ x ∈ graphTreePolytope G, 0 ≤ fixEdges x := by
    change graphTreePolytope G ⊆ fixEdges ⁻¹' Set.Ici 0
    refine convexHull_min ?_ ((convex_Ici _).affine_preimage fixEdges)
    rintro _ ⟨T, _, rfl⟩
    exact coordinateFunctional_nonneg _ _ T
  have hFixed (e : Sym2 V) (b : ℝ) (hb : ∀ T : treesG, fixEdges (vec T) = 0 → vec T e = b) :
      ∀ x ∈ graphTreePolytope G ∩ {x | fixEdges x = 0}, x e = b := by
    rw [hSlice]
    let ev := (LinearMap.proj (R := ℝ) (φ := fun _ : Sym2 V => ℝ) e).toAffineMap
    change convexHull ℝ (vec '' {T | fixEdges (vec T) = 0}) ⊆ ev ⁻¹' {b}
    refine convexHull_min ?_ ((convex_singleton b).affine_preimage ev)
    rintro _ ⟨T, hT, rfl⟩
    exact Set.mem_singleton_iff.mpr (hb T hT)
  refine ⟨fixEdges, proj, hNonneg, ?_, ?_⟩
  · rw [hSlice, proj.image_convexHull, hProj, graphTreePolytope]
  · intro x hx y hy hxy
    funext e
    by_cases hF : e ∈ F
    · have h := hFixed e 1 fun T hT => graphIncidence_of_mem ((hZero T).mp hT |>.1 hF)
      exact (h x hx).trans (h y hy).symm
    · by_cases hr : e ∈ Set.range rep
      · obtain ⟨f, rfl⟩ := hr
        have h := congrFun hxy f.val
        change (if h : f.val ∈ H.edgeSet then x (rep ⟨f.val, h⟩) else 0) =
          (if h : f.val ∈ H.edgeSet then y (rep ⟨f.val, h⟩) else 0) at h
        simpa only [f.property, ↓reduceDIte, Subtype.coe_eta] using h
      · have h := hFixed e 0 fun T hT =>
          graphIncidence_of_notMem fun he => ((hZero T).mp hT |>.2 he).elim hF hr
        exact (h x hx).trans (h y hy).symm

-- DOCS_BEGIN_MINOR
/-- The spanning tree polytope of a connected graph minor is the affine image of a face of
that of the larger graph, and the map is injective on the face. -/
theorem graph_minor_face : GraphMinorFace := by
  intro V W _ G H hG hH hM
  let := hH.nonempty
  obtain ⟨M⟩ := hM.nonempty_spanningModel hG
  obtain ⟨F, rep, lift, contract⟩ := M.tree_face
  exact face_of_treeCorrespondence F rep lift contract

/-- Taking a connected minor of a connected graph cannot increase the extension complexity
of its spanning tree polytope. -/
theorem graph_minor_xc : GraphMinorXc := by
  intro V W _ G H hG hH hM
  obtain ⟨g, π, _, h, _⟩ := graph_minor_face hG hH hM
  rw [← h]
  exact xc_face_projection _ _ _
-- DOCS_END_MINOR

/-- For the complete graph, the graph-specific polytope agrees with the core's definition. -/
@[simp]
theorem graphTreePolytope_top (V : Type*) :
    graphTreePolytope (⊤ : SimpleGraph V) = spanningTreePolytope V := by
  simp [graphTreePolytope, spanningTreePolytope]

end

end Lemmata.SpanningTreeXcLowerBound
