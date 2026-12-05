module

public import Lemmata.ThreeSpaceNine.Finite.StateFamilies

public section

namespace Lemmata.ThreeSpaceNine.Finite

open ThreeSpaceColoring Metric Filter
open scoped Topology

/-- Name the spatial classes using a permutation of their eight labels. -/
private def relabelClasses (C : ColorClasses 8) (e : Equiv.Perm (Fin 8)) : ColorClasses 8 where
  carrier i := C.carrier (e i)
  measurable i := C.measurable _
  independent i := C.independent _
  disjoint := fun _ _ h => C.disjoint (e.injective.ne h)
  cover := C.cover.mono fun _ ⟨i,hi⟩ => ⟨e.symm i, by simpa using hi⟩

private theorem persistent_relabel (C : ColorClasses 8) (e : Equiv.Perm (Fin 8)) (s : State)
    (x : Space) : PersistentAt (relabelClasses C e) s x ↔ PersistentAt C (s.image e) x := by
  have he (r y) : faceWeight (relabelClasses C e) s r y = faceWeight C (s.image e) r y := by
    unfold faceWeight
    rw [Finset.prod_image (fun _ _ _ _ h => e.injective h)]
    rfl
  simp only [PersistentAt, he]

/-- A nonempty persistent triangle core on the eight labels forces either
a five-color sphere partition with no rainbow circle or the explicit pentagon target. -/
theorem triangle_core_reduction (C : ColorClasses 8) (x : Space)
    (A : TriangleFamily) (hc : TriangleCore A)
    (hp : ∀ t ∈ A, PersistentAt C t x) :
    (∃ B : SpherePalette 5, NoRainbowCircle B.carrier) ∨ PentagonTarget := by
  obtain ⟨m, hm, e, he⟩ := eight_core_contains_template hc
  apply template_alternatives (C := relabelClasses C e) (x := x) hm
  intro t ht
  exact (persistent_relabel C e t x).mpr (hp _ (he t ht))

end Lemmata.ThreeSpaceNine.Finite
