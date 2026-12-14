module

public import Lemmata.SpanningTreeXcLowerBound.MinorStatement
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

/-!
# Spanning trees in a minor model

Choose a forest that spans each branch set and one representative per edge of the minor.
Adding any subset of the representatives to this forest gives a connected graph exactly when
that subset connects the minor. By minimality, this also characterizes spanning trees.
-/

namespace Lemmata.SpanningTreeXcLowerBound

open SimpleGraph

/-- A spanning forest of the fibers, together with one representative of each minor edge. -/
private structure MinorTreeData {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) where
  p : V → W
  surjective : Function.Surjective p
  forest : SimpleGraph V
  forest_le : forest ≤ G
  forest_acyclic : forest.IsAcyclic
  forest_reachable : ∀ u v, forest.Reachable u v ↔ p u = p v
  rep : H.edgeSet → Sym2 V
  rep_mem : ∀ e, rep e ∈ G.edgeSet
  rep_map : ∀ e, (rep e).map p = e.val

private theorem SpanningMinorModel.exists_treeData {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (M : SpanningMinorModel G H) :
    Nonempty (MinorTreeData G H) := by
  classical
  let B : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ M.vertexMap u = M.vertexMap v
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have hB (u v : V) : B.Reachable u v ↔ M.vertexMap u = M.vertexMap v := by
    constructor
    · rintro ⟨q⟩
      induction q with
      | nil => rfl
      | cons h _ ih => exact h.2.trans ih
    · intro huv
      let f : G.induce {v | M.vertexMap v = M.vertexMap u} →g B :=
        { toFun := Subtype.val
          map_rel' := fun {a b} h => ⟨h, a.property.trans b.property.symm⟩ }
      exact ((M.fiber_connected (M.vertexMap u)).preconnected
        ⟨u, rfl⟩ ⟨v, huv.symm⟩).map f
  obtain ⟨K, hKB, hKa, hKr⟩ := B.exists_isAcyclic_reachable_eq_le
  have hex : ∀ e ∈ H.edgeSet,
      ∃ r ∈ G.edgeSet, r.map M.vertexMap = e := by
    rw [Sym2.forall]
    intro w z hwz
    obtain ⟨u, v, hu, hv, huv⟩ := M.edge_exists hwz
    exact ⟨s(u, v), huv, by simp [hu, hv]⟩
  choose rep hrep hmap using fun e : H.edgeSet => hex e.val e.property
  refine ⟨{
    p := M.vertexMap
    surjective := ?_
    forest := K
    forest_le := fun _ _ h => (hKB h).1
    forest_acyclic := hKa
    forest_reachable := ?_
    rep := rep
    rep_mem := hrep
    rep_map := hmap }⟩
  · intro w
    obtain ⟨v⟩ := (M.fiber_connected w).nonempty
    exact ⟨v.val, v.property⟩
  · intro u v
    rw [hKr]
    exact hB u v

private theorem edgeSet_fromEdgeSet_of_subset {V : Type*} {G : SimpleGraph V}
    {A : Set (Sym2 V)} (hA : A ⊆ G.edgeSet) : (fromEdgeSet A).edgeSet = A := by
  rw [edgeSet_fromEdgeSet]
  exact Set.Subset.antisymm Set.sdiff_subset fun _ he =>
    ⟨he, G.edgeSet_subset_compl_diagSet (hA he)⟩

private def minorSmall {W : Type*} {H : SimpleGraph W} (D : Set H.edgeSet) : SimpleGraph W :=
  fromEdgeSet (Subtype.val '' D)

private theorem minorSmall_edges {W : Type*} {H : SimpleGraph W} (D : Set H.edgeSet) :
    (minorSmall D).edgeSet = Subtype.val '' D :=
  edgeSet_fromEdgeSet_of_subset (by rintro _ ⟨e, _, rfl⟩; exact e.property)

private theorem minorSmall_mem {W : Type*} {H : SimpleGraph W}
    (D : Set H.edgeSet) (e : H.edgeSet) : e.val ∈ (minorSmall D).edgeSet ↔ e ∈ D := by
  rw [minorSmall_edges]
  constructor
  · rintro ⟨f, hf, hfe⟩
    exact Subtype.val_injective hfe ▸ hf
  · intro he
    exact ⟨e, he, rfl⟩

private theorem minorSmall_le {W : Type*} {H : SimpleGraph W} (D : Set H.edgeSet) :
    minorSmall D ≤ H := by
  apply edgeSet_subset_edgeSet.mp
  rw [minorSmall_edges]
  rintro _ ⟨e, _, rfl⟩
  exact e.property

private theorem minorSmall_le_iff {W : Type*} {H : SimpleGraph W} {D E : Set H.edgeSet} :
    minorSmall D ≤ minorSmall E ↔ D ⊆ E := by
  constructor
  · intro h e he
    exact (minorSmall_mem E e).mp (edgeSet_mono h ((minorSmall_mem D e).mpr he))
  · intro h
    exact fromEdgeSet_mono (Set.image_mono h)

private theorem minorSmall_encode {W : Type*} {H U : SimpleGraph W} (hU : U ≤ H) :
    minorSmall {e : H.edgeSet | e.val ∈ U.edgeSet} = U := by
  apply edgeSet_injective
  rw [minorSmall_edges]
  ext e
  exact ⟨by rintro ⟨e, he, rfl⟩; exact he,
    fun he => ⟨⟨e, edgeSet_mono hU he⟩, he, rfl⟩⟩

namespace MinorTreeData

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private theorem forest_edge_diag (C : MinorTreeData G H) {e : Sym2 V} (he : e ∈ C.forest.edgeSet) :
    (e.map C.p).IsDiag := by
  induction e using Sym2.ind with
  | _ u v => exact (C.forest_reachable u v).mp (Adj.reachable he)

private theorem rep_injective (C : MinorTreeData G H) : Function.Injective C.rep := by
  intro e f hef
  apply Subtype.ext
  rw [← C.rep_map e, ← C.rep_map f, hef]

private theorem rep_not_forest (C : MinorTreeData G H) (e : H.edgeSet) : C.rep e ∉ C.forest.edgeSet := by
  intro he
  have hd := C.forest_edge_diag he
  rw [C.rep_map] at hd
  exact H.not_isDiag_of_mem_edgeSet e.property hd

private def big (C : MinorTreeData G H) (D : Set H.edgeSet) : SimpleGraph V :=
  fromEdgeSet (C.forest.edgeSet ∪ C.rep '' D)

private theorem big_edges (C : MinorTreeData G H) (D : Set H.edgeSet) :
    (C.big D).edgeSet = C.forest.edgeSet ∪ C.rep '' D := by
  apply edgeSet_fromEdgeSet_of_subset (G := G)
  rintro e (he | ⟨f, _, rfl⟩)
  · exact edgeSet_mono C.forest_le he
  · exact C.rep_mem f

private theorem rep_mem_big (C : MinorTreeData G H) (D : Set H.edgeSet) (e : H.edgeSet) :
    C.rep e ∈ (C.big D).edgeSet ↔ e ∈ D := by
  rw [C.big_edges, Set.mem_union, or_iff_right (C.rep_not_forest e)]
  constructor
  · rintro ⟨f, hf, hfe⟩
    exact C.rep_injective hfe ▸ hf
  · intro he
    exact ⟨e, he, rfl⟩

private theorem forest_le_big (C : MinorTreeData G H) (D : Set H.edgeSet) : C.forest ≤ C.big D := by
  rw [← edgeSet_subset_edgeSet, C.big_edges]
  exact Set.subset_union_left

private theorem big_le (C : MinorTreeData G H) (D : Set H.edgeSet) : C.big D ≤ G := by
  rw [← edgeSet_subset_edgeSet, C.big_edges]
  rintro e (he | ⟨f, _, rfl⟩)
  · exact edgeSet_mono C.forest_le he
  · exact C.rep_mem f

private theorem big_le_iff (C : MinorTreeData G H) {D E : Set H.edgeSet} : C.big D ≤ C.big E ↔ D ⊆ E := by
  constructor
  · intro h e he
    exact (C.rep_mem_big E e).mp (edgeSet_mono h ((C.rep_mem_big D e).mpr he))
  · intro h
    exact fromEdgeSet_mono (Set.union_subset_union_right _ (Set.image_mono h))

/-- Contracting the forest sends every walk to a reachability proof in the minor. -/
private theorem big_reachable_map (C : MinorTreeData G H) {D : Set H.edgeSet} {u v : V}
    (h : (C.big D).Reachable u v) : (minorSmall D).Reachable (C.p u) (C.p v) := by
  obtain ⟨q⟩ := h
  induction q with
  | nil => exact Reachable.rfl
  | @cons u v w ha _ ih =>
    have he : s(u, v) ∈ (C.big D).edgeSet := ha
    rw [C.big_edges] at he
    rcases he with hf | ⟨e, he, heq⟩
    · have huv := (C.forest_reachable u v).mp (Adj.reachable hf)
      rw [huv]
      exact ih
    · have hm : s(C.p u, C.p v) = e.val :=
        (congrArg (Sym2.map C.p) heq).symm.trans (C.rep_map e)
      have hs : (minorSmall D).Adj (C.p u) (C.p v) := by
        change s(C.p u, C.p v) ∈ (minorSmall D).edgeSet
        rw [hm]
        exact (minorSmall_mem D e).mpr he
      exact hs.reachable.trans ih

/-- A chosen minor edge can be lifted between any vertices in its two fibers. -/
private theorem lift_adj (C : MinorTreeData G H) {D : Set H.edgeSet} {u v : V}
    (h : (minorSmall D).Adj (C.p u) (C.p v)) : (C.big D).Reachable u v := by
  have he : s(C.p u, C.p v) ∈ (minorSmall D).edgeSet := h
  rw [minorSmall_edges] at he
  obtain ⟨e, he, heq⟩ := he
  obtain ⟨⟨a, b⟩, hab⟩ := Sym2.mk_surjective (C.rep e)
  change s(a, b) = C.rep e at hab
  have hs : (C.big D).Adj a b := by
    change s(a, b) ∈ (C.big D).edgeSet
    rw [hab]
    exact (C.rep_mem_big D e).mpr he
  have hp : s(C.p a, C.p b) = s(C.p u, C.p v) :=
    (congrArg (Sym2.map C.p) hab).trans ((C.rep_map e).trans heq)
  have hF {x y : V} (hxy : C.p x = C.p y) : (C.big D).Reachable x y :=
    ((C.forest_reachable x y).mpr hxy).mono (C.forest_le_big D)
  rcases Sym2.eq_iff.mp hp with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact (hF ha.symm).trans (hs.reachable.trans (hF hb))
  · exact (hF hb.symm).trans (hs.symm.reachable.trans (hF ha))

private theorem small_reachable_lift (C : MinorTreeData G H) {D : Set H.edgeSet} {w z : W}
    (h : (minorSmall D).Reachable w z) :
    ∀ u v, C.p u = w → C.p v = z → (C.big D).Reachable u v := by
  obtain ⟨q⟩ := h
  induction q with
  | nil =>
    intro u v hu hv
    exact ((C.forest_reachable u v).mpr (hu.trans hv.symm)).mono (C.forest_le_big D)
  | @cons w z t ha _ ih =>
    intro u v hu hv
    obtain ⟨b, hb⟩ := C.surjective z
    have hs : (minorSmall D).Adj (C.p u) (C.p b) := by
      simpa only [hu, hb] using ha
    exact (C.lift_adj hs).trans (ih b v hb hv)

private theorem connected_iff (C : MinorTreeData G H) (D : Set H.edgeSet) :
    (C.big D).Connected ↔ (minorSmall D).Connected := by
  constructor
  · intro h
    refine { preconnected := ?_, nonempty := h.nonempty.map C.p }
    intro w z
    obtain ⟨u, rfl⟩ := C.surjective w
    obtain ⟨v, rfl⟩ := C.surjective z
    exact C.big_reachable_map (h.preconnected u v)
  · intro h
    have hn : Nonempty V := by
      obtain ⟨w⟩ := h.nonempty
      obtain ⟨u, _⟩ := C.surjective w
      exact ⟨u⟩
    exact { preconnected := fun u v => C.small_reachable_lift
              (h.preconnected (C.p u) (C.p v)) u v rfl rfl
            nonempty := hn }

private theorem big_supported (C : MinorTreeData G H) (D : Set H.edgeSet) :
    (C.big D).edgeSet ⊆ C.forest.edgeSet ∪ Set.range C.rep := by
  rw [C.big_edges]
  rintro e (he | ⟨f, _, rfl⟩)
  · exact Or.inl he
  · exact Or.inr ⟨f, rfl⟩

private theorem big_encode (C : MinorTreeData G H) {T : SimpleGraph V}
    (hF : C.forest ≤ T) (hT : T.edgeSet ⊆ C.forest.edgeSet ∪ Set.range C.rep) :
    C.big {e : H.edgeSet | C.rep e ∈ T.edgeSet} = T := by
  apply edgeSet_injective
  rw [C.big_edges]
  apply Set.Subset.antisymm
  · rintro e (he | ⟨f, hf, rfl⟩)
    · exact edgeSet_mono hF he
    · exact hf
  · intro e he
    rcases hT he with hf | ⟨f, rfl⟩
    · exact Or.inl hf
    · exact Or.inr ⟨f, he, rfl⟩

/-- Extend the fiber forest to a tree, then use minimality of the minor tree to show
that no selected representative edge could have been omitted. -/
private theorem isTree_big (C : MinorTreeData G H) {D : Set H.edgeSet}
    (h : (minorSmall D).IsTree) : (C.big D).IsTree := by
  have hc := (C.connected_iff D).mpr h.connected
  obtain ⟨T, hKT, hTD, hT⟩ := hc.exists_isTree_le_of_le_of_isAcyclic
    (C.forest_le_big D) C.forest_acyclic
  let E : Set H.edgeSet := {e | C.rep e ∈ T.edgeSet}
  have hE : C.big E = T :=
    C.big_encode hKT ((edgeSet_mono hTD).trans (C.big_supported D))
  have hED : E ⊆ D := C.big_le_iff.mp (by rw [hE]; exact hTD)
  have hcE : (minorSmall E).Connected :=
    (C.connected_iff E).mp (by rw [hE]; exact hT.connected)
  have hs : minorSmall E = minorSmall D :=
    (isTree_iff_minimal_connected.mp h).eq_of_le hcE (minorSmall_le_iff.mpr hED)
  have hDE : D ⊆ E := minorSmall_le_iff.mp (le_of_eq hs.symm)
  have hDEq : D = E := Set.Subset.antisymm hDE hED
  rw [hDEq, hE]
  exact hT

/-- Minimal connectedness also descends after contracting the fiber forest. -/
private theorem isTree_small (C : MinorTreeData G H) {D : Set H.edgeSet}
    (h : (C.big D).IsTree) : (minorSmall D).IsTree := by
  obtain ⟨U, hUD, hU⟩ := ((C.connected_iff D).mp h.connected).exists_isTree_le
  let E : Set H.edgeSet := {e | e.val ∈ U.edgeSet}
  have hE : minorSmall E = U := minorSmall_encode (hUD.trans (minorSmall_le D))
  have hED : E ⊆ D := minorSmall_le_iff.mp (by rw [hE]; exact hUD)
  have hcE : (C.big E).Connected :=
    (C.connected_iff E).mpr (by rw [hE]; exact hU.connected)
  have hb : C.big E = C.big D :=
    (isTree_iff_minimal_connected.mp h).eq_of_le hcE (C.big_le_iff.mpr hED)
  have hDE : D ⊆ E := C.big_le_iff.mp (le_of_eq hb.symm)
  have hDEq : D = E := Set.Subset.antisymm hDE hED
  rw [hDEq, hE]
  exact hU

end MinorTreeData

/-- A spanning model of a connected graph implies connectivity of the host graph. -/
theorem SpanningMinorModel.connected {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (M : SpanningMinorModel G H) (hH : H.Connected) : G.Connected := by
  obtain ⟨C⟩ := M.exists_treeData
  let D : Set H.edgeSet := {e | e.val ∈ H.edgeSet}
  have hs : minorSmall D = H := minorSmall_encode le_rfl
  exact ((C.connected_iff D).mpr (by rw [hs]; exact hH)).mono (C.big_le D)

/-- Spanning trees of the minor correspond exactly to spanning trees in the face obtained
by fixing a forest inside every branch set and choosing one representative per minor edge. -/
theorem SpanningMinorModel.tree_face {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (M : SpanningMinorModel G H) :
    ∃ (F : Set (Sym2 V)) (rep : H.edgeSet → Sym2 V),
      (∀ U : SimpleGraph W, U ≤ H → U.IsTree → ∃ T : SimpleGraph V,
        T ≤ G ∧ T.IsTree ∧ F ⊆ T.edgeSet ∧ T.edgeSet ⊆ F ∪ Set.range rep ∧
          ∀ e : H.edgeSet, rep e ∈ T.edgeSet ↔ e.val ∈ U.edgeSet) ∧
      (∀ T : SimpleGraph V, T ≤ G → T.IsTree → F ⊆ T.edgeSet →
        T.edgeSet ⊆ F ∪ Set.range rep → ∃ U : SimpleGraph W,
          U ≤ H ∧ U.IsTree ∧ ∀ e : H.edgeSet, rep e ∈ T.edgeSet ↔ e.val ∈ U.edgeSet) := by
  obtain ⟨C⟩ := M.exists_treeData
  refine ⟨C.forest.edgeSet, C.rep, ?_, ?_⟩
  · intro U hUH hU
    let D : Set H.edgeSet := {e | e.val ∈ U.edgeSet}
    have hD : minorSmall D = U := minorSmall_encode hUH
    refine ⟨C.big D, C.big_le D, C.isTree_big (by rw [hD]; exact hU),
      edgeSet_mono (C.forest_le_big D), C.big_supported D, ?_⟩
    intro e
    exact C.rep_mem_big D e
  · intro T _ hT hF hsupp
    let D : Set H.edgeSet := {e | C.rep e ∈ T.edgeSet}
    have hD : C.big D = T := C.big_encode (edgeSet_subset_edgeSet.mp hF) hsupp
    refine ⟨minorSmall D, minorSmall_le D, C.isTree_small (by rw [hD]; exact hT), ?_⟩
    intro e
    exact (minorSmall_mem D e).symm

end Lemmata.SpanningTreeXcLowerBound
