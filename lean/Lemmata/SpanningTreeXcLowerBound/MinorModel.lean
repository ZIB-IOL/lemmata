module

public import Lemmata.SpanningTreeXcLowerBound.MinorStatement
public import Mathlib.Order.Preorder.Finite

@[expose] public section

/-!
# Spanning completion of a minor model

In a finite connected graph, any minor model with at least one branch set can be grown to
cover all the vertices: a maximal model is closed under taking neighbors.
-/

namespace Lemmata.SpanningTreeXcLowerBound

/-- Transport a spanning minor model along an isomorphism of the ambient graph. -/
private def SpanningMinorModel.comapIso {V V' W : Type*}
    {G : SimpleGraph V} {G' : SimpleGraph V'} {H : SimpleGraph W}
    (m : SpanningMinorModel G H) (e : G' ≃g G) : SpanningMinorModel G' H where
  vertexMap v := m.vertexMap (e v)
  fiber_connected w :=
    (e.induce e.toEquiv.bijective.bijOn_preimage).connected_iff.mpr (m.fiber_connected w)
  edge_exists {w z} hwz := by
    obtain ⟨u, v, hu, hv, huv⟩ := m.edge_exists hwz
    refine ⟨e.symm u, e.symm v, ?_, ?_, e.symm.map_adj_iff.mpr huv⟩
    · simpa only [RelIso.apply_symm_apply] using hu
    · simpa only [RelIso.apply_symm_apply] using hv

/-- A spanning minor model is in particular an ordinary minor model. -/
theorem SpanningMinorModel.hasMinor {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (m : SpanningMinorModel G H) :
    HasMinor G H :=
  ⟨Set.univ, ⟨m.comapIso G.induceUnivIso⟩⟩

/-- A model on an induced subgraph can absorb a vertex adjacent to one of its vertices. -/
private theorem SpanningMinorModel.nonempty_induce_insert {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} {s : Set V}
    (m : SpanningMinorModel (G.induce s) H) (u : s) {v : V} (huv : G.Adj u v) :
    Nonempty (SpanningMinorModel (G.induce (insert v s)) H) := by
  classical
  let f : ↥(insert v s) → W := fun x =>
    if hx : x.1 ∈ s then m.vertexMap ⟨x.1, hx⟩ else m.vertexMap u
  refine ⟨{ vertexMap := f, fiber_connected := ?_, edge_exists := ?_ }⟩
  · intro w
    let i : (G.induce s).induce {x | m.vertexMap x = w} →g
        (G.induce (insert v s)).induce {x | f x = w} :=
      { toFun := fun x =>
          ⟨⟨x.1.1, Set.mem_insert_of_mem _ x.1.2⟩, by
            simpa only [Set.mem_ofPred_eq, f, dite_eq_left x.1.2] using x.2⟩
        map_rel' := fun h => h }
    obtain ⟨a⟩ := (m.fiber_connected w).nonempty
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨i a, ?_⟩
    intro b
    by_cases hb : b.1.1 ∈ s
    · let b₀ : {x : s | m.vertexMap x = w} :=
        ⟨⟨b.1.1, hb⟩, by simpa only [Set.mem_ofPred_eq, f, dite_eq_left hb] using b.2⟩
      exact (m.fiber_connected w a b₀).map i
    · have hbv : b.1.1 = v := (Set.mem_insert_iff.mp b.1.2).resolve_right hb
      have huw : m.vertexMap u = w := by
        simpa only [Set.mem_ofPred_eq, f, dite_eq_right hb] using b.2
      let u₀ : {x : s | m.vertexMap x = w} := ⟨u, huw⟩
      have hadj : ((G.induce (insert v s)).induce {x | f x = w}).Adj (i u₀) b := by
        change G.Adj u b.1.1
        rw [hbv]
        exact huv
      exact ((m.fiber_connected w a u₀).map i).trans hadj.reachable
  · intro w z hwz
    obtain ⟨a, b, ha, hb, hab⟩ := m.edge_exists hwz
    refine ⟨⟨a, Set.mem_insert_of_mem _ a.2⟩, ⟨b, Set.mem_insert_of_mem _ b.2⟩,
      ?_, ?_, hab⟩
    · simpa only [f, dite_eq_left a.2] using ha
    · simpa only [f, dite_eq_left b.2] using hb

/-- In a finite connected ambient graph, a minor model with a nonempty target can be
extended to a spanning minor model. No connectivity assumption on the target is needed. -/
theorem HasMinor.nonempty_spanningModel {V W : Type*} [Finite V]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) [Nonempty W]
    (h : HasMinor G H) : Nonempty (SpanningMinorModel G H) := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨t, -, ht, hmax⟩ := Finite.exists_le_maximal
    (p := fun t : Set V => Nonempty (SpanningMinorModel (G.induce t) H)) hs
  obtain ⟨m⟩ := ht
  -- Maximality makes the domain closed under taking neighbors.
  have hclosed : ∀ u ∈ t, ∀ v, G.Adj u v → v ∈ t := by
    intro u hu v huv
    have hinsert : insert v t ⊆ t :=
      hmax (m.nonempty_induce_insert ⟨u, hu⟩ huv) (Set.subset_insert _ _)
    exact hinsert (Set.mem_insert v t)
  have hwalk {u v : V} (p : G.Walk u v) : u ∈ t → v ∈ t := by
    induction p with
    | nil => exact id
    | cons huv _ ih => exact fun hu => ih (hclosed _ hu _ huv)
  -- A nonempty branch set supplies a starting point; connectedness then reaches every vertex.
  obtain ⟨w⟩ := ‹Nonempty W›
  obtain ⟨a⟩ := (m.fiber_connected w).nonempty
  have htuniv : t = Set.univ :=
    Set.eq_univ_of_forall fun v => (hG a.1.1 v).elim fun p => hwalk p a.1.2
  subst t
  exact ⟨m.comapIso G.induceUnivIso.symm⟩

end Lemmata.SpanningTreeXcLowerBound
