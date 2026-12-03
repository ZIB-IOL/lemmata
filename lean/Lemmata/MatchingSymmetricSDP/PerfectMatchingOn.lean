module

public import Lemmata.ExtendedFormulations.Main

@[expose] public section

/-!
# Perfect matchings of a clique

The perfect matchings of the complete graph on a set of vertices, as maps on all vertices, are
used by several entries and are defined in the entry `extended-formulations-core`. This file
keeps the name of this entry for them; it is imported by the statements only, so that the proofs
use the notion of the core directly.
-/

namespace Lemmata.MatchingSymmetricSDP

/-- A **perfect matching of the complete graph on** `S`, as a map on all vertices: an involution
that maps `S` to itself without fixed points and fixes the vertices outside `S`. This is the
notion of the entry `extended-formulations-core`. -/
abbrev IsPerfectMatchingOn {V : Type*} (S : Finset V) (μ : V → V) : Prop :=
  Lemmata.ExtendedFormulations.IsPerfectMatchingOn S μ

end Lemmata.MatchingSymmetricSDP
