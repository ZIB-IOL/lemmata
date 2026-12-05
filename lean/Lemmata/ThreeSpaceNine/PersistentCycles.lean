module

public import Lemmata.ThreeSpaceNine.AngularAvoidance

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric Filter Asymptotics
open scoped ENNReal NNReal Topology

/-- Label permutations preserve the representatives, independence and a.e. coverage. -/
def permuteSpherePalette {k : ℕ} (C : SpherePalette k) (e : Equiv.Perm (Fin k)) : SpherePalette k where
  carrier i := C.carrier (e i)
  measurable i := C.measurable _
  independent i := C.independent _
  disjoint _ _ hij := C.disjoint (e.injective.ne hij)
  cover := C.cover.mono fun _ ⟨i,hi⟩ => ⟨e.symm i,by simpa using hi⟩

private def triangleForbidden : Fin 3 → Finset (Fin 5) := ![{0,1},{1,2},{2,0}]
private def squareForbidden : Fin 5 → Finset (Fin 5) := ![{0,1},{1,2},{2,3},{3,0},{4}]

private def triangleSide (a : Finset (Fin 5)) : Bool := decide (3 ∈ a)
private def squareSide (a : Finset (Fin 5)) : Bool := decide (0 ∈ a ∨ 2 ∈ a)

set_option maxRecDepth 10000 in
private theorem triangle_states : ∀ a b : Finset (Fin 5), a.card ≤ 2 → b.card ≤ 2 →
    (∀ j, ¬ a ⊆ triangleForbidden j) → (∀ j, ¬ b ⊆ triangleForbidden j) →
    Disjoint a b → triangleSide a ≠ triangleSide b := by decide +kernel

set_option maxRecDepth 10000 in
private theorem square_states : ∀ a b : Finset (Fin 5), a.card ≤ 2 → b.card ≤ 2 →
    (∀ j, ¬ a ⊆ squareForbidden j) → (∀ j, ¬ b ⊆ squareForbidden j) →
    Disjoint a b → squareSide a ≠ squareSide b := by decide +kernel

/-- No three distinct labels are pairwise persistent at a common pole. -/
theorem persistent_triangle_impossible (C : SpherePalette 5) (p : UnitSphere) (e : Equiv.Perm (Fin 5))
    (h₀ : PersistentPairAt (C.carrier (e 0)) (C.carrier (e 1)) p)
    (h₁ : PersistentPairAt (C.carrier (e 1)) (C.carrier (e 2)) p)
    (h₂ : PersistentPairAt (C.carrier (e 2)) (C.carrier (e 0)) p) : False := by
  obtain ⟨V,rfl⟩ := exists_rotate northPole p
  let B := permuteSpherePalette C e
  have H : ∀ j, AvoidableAt B V (triangleForbidden j) := by
    intro j
    fin_cases j
    · exact PersistentPairAt.avoidable (C := B) (i := 0) (j := 1) V h₀
    · exact PersistentPairAt.avoidable (C := B) (i := 1) (j := 2) V h₁
    · exact PersistentPairAt.avoidable (C := B) (i := 2) (j := 0) V h₂
  obtain ⟨a,b,ha,hb,haz,hbz,hd,he⟩ := avoiding_states_nonbipartite triangleForbidden H triangleSide
  exact triangle_states a b ha hb haz hbz hd he

/-- At a persistent four-cycle the remaining color is absent in measure
throughout some neighborhood of the pole. -/
theorem persistent_square_missing (C : SpherePalette 5) (p : UnitSphere) (e : Equiv.Perm (Fin 5))
    (h₀ : PersistentPairAt (C.carrier (e 0)) (C.carrier (e 1)) p)
    (h₁ : PersistentPairAt (C.carrier (e 1)) (C.carrier (e 2)) p)
    (h₂ : PersistentPairAt (C.carrier (e 2)) (C.carrier (e 3)) p)
    (h₃ : PersistentPairAt (C.carrier (e 3)) (C.carrier (e 0)) p) :
    p ∉ (surface.restrict (C.carrier (e 4))).support := by
  obtain ⟨V,rfl⟩ := exists_rotate northPole p
  intro hp
  let B := permuteSpherePalette C e
  have H : ∀ j, AvoidableAt B V (squareForbidden j) := by
    intro j
    fin_cases j
    · exact PersistentPairAt.avoidable (C := B) (i := 0) (j := 1) V h₀
    · exact PersistentPairAt.avoidable (C := B) (i := 1) (j := 2) V h₁
    · exact PersistentPairAt.avoidable (C := B) (i := 2) (j := 3) V h₂
    · exact PersistentPairAt.avoidable (C := B) (i := 3) (j := 0) V h₃
    · exact avoidable_singleton_of_support (C := B) V 4 hp
  obtain ⟨a,b,ha,hb,haz,hbz,hd,he⟩ := avoiding_states_nonbipartite squareForbidden H squareSide
  exact square_states a b ha hb haz hbz hd he

end Lemmata.ThreeSpaceNine
