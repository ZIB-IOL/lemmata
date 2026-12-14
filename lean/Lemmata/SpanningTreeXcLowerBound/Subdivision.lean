module

public import Lemmata.SpanningTreeXcLowerBound.MinorStatement
public import Mathlib.Data.Sym.Card

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-- Original clique vertices and one midpoint for each pair of distinct vertices,
represented in increasing order. -/
def SubdivisionVertex (k : ℕ) :=
  Fin k ⊕ {p : Fin k × Fin k // p.1 < p.2}

instance (k : ℕ) : Finite (SubdivisionVertex k) := by
  unfold SubdivisionVertex
  infer_instance

/-- The graph obtained by subdividing every edge of the complete graph once.
The generating relation joins an original vertex to an incident midpoint. -/
def subdividedClique (k : ℕ) : SimpleGraph (SubdivisionVertex k) :=
  SimpleGraph.fromRel fun u v =>
    match u, v with
    | .inl i, .inr p => i = p.val.1 ∨ i = p.val.2
    | _, _ => False

@[simp]
theorem subdividedClique_adj_inl_inr {k : ℕ} (i : Fin k)
    (p : {p : Fin k × Fin k // p.1 < p.2}) :
    (subdividedClique k).Adj (.inl i) (.inr p) ↔ i = p.val.1 ∨ i = p.val.2 := by
  simp [subdividedClique, SimpleGraph.fromRel]

@[simp]
theorem subdividedClique_adj_inl_inl {k : ℕ} (i j : Fin k) :
    ¬(subdividedClique k).Adj (.inl i) (.inl j) := by
  simp [subdividedClique, SimpleGraph.fromRel]

@[simp]
theorem subdividedClique_adj_inr_inr {k : ℕ}
    (p q : {p : Fin k × Fin k // p.1 < p.2}) :
    ¬(subdividedClique k).Adj (.inr p) (.inr q) := by
  simp [subdividedClique, SimpleGraph.fromRel]

/-- A spanning clique-minor model: assign each midpoint to its smaller endpoint.
Each fiber is a star centered at the corresponding original vertex. -/
noncomputable def subdividedCliqueModel (k : ℕ) :
    SpanningMinorModel (subdividedClique k) (⊤ : SimpleGraph (Fin k)) where
  vertexMap
    | .inl i => i
    | .inr p => p.val.1
  fiber_connected := by
    intro i
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨.inl i, rfl⟩, ?_⟩
    rintro ⟨v, hv⟩
    cases v with
    | inl j =>
        change j = i at hv
        subst j
        exact SimpleGraph.Reachable.rfl
    | inr p =>
        change p.val.1 = i at hv
        apply SimpleGraph.Adj.reachable
        change (subdividedClique k).Adj (.inl i) (.inr p)
        exact subdividedClique_adj_inl_inr i p |>.mpr (Or.inl hv.symm)
  edge_exists := by
    intro i j hij
    have hne : i ≠ j := hij
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨.inr ⟨(i, j), hlt⟩, .inl j, rfl, rfl, ?_⟩
      simp [subdividedClique, SimpleGraph.fromRel]
    · refine ⟨.inl i, .inr ⟨(j, i), hgt⟩, rfl, rfl, ?_⟩
      simp [subdividedClique, SimpleGraph.fromRel]

/-- Subdividing each edge of the complete graph once gives one original vertex per
clique vertex and one midpoint per unordered pair of distinct vertices. -/
theorem card_subdivisionVertex (k : ℕ) :
    Nat.card (SubdivisionVertex k) = k + k.choose 2 := by
  let f : {p : Fin k × Fin k // p.1 < p.2} →
      {a : Sym2 (Fin k) // ¬a.IsDiag} := fun p =>
    ⟨s(p.val.1, p.val.2), by
      simpa only [Sym2.mk_isDiag_iff] using ne_of_lt p.property⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨i, j⟩, hij⟩ ⟨⟨u, v⟩, huv⟩ h
      have h' : s(i, j) = s(u, v) := congrArg Subtype.val h
      rcases Sym2.eq_iff.mp h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact (lt_asymm hij huv).elim
    · rintro ⟨x, hx⟩
      obtain ⟨⟨i, j⟩, rfl⟩ := Sym2.mk_surjective x
      have hij : i ≠ j := fun hij => hx (Sym2.mk_isDiag_iff.mpr hij)
      rcases lt_or_gt_of_ne hij with hij | hji
      · exact ⟨⟨(i, j), hij⟩, rfl⟩
      · exact ⟨⟨(j, i), hji⟩, Subtype.ext Sym2.eq_swap⟩
  rw [SubdivisionVertex, Nat.card_sum, Nat.card_fin,
    Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card,
    Sym2.card_subtype_not_diag, Fintype.card_fin]

end Lemmata.SpanningTreeXcLowerBound
