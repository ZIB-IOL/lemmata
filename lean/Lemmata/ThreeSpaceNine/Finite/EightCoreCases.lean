module

public import Lemmata.ThreeSpaceNine.Finite.TriangleCore

@[expose] public section

namespace Lemmata.ThreeSpaceNine.Finite

/-- Each row selects an edge and lists all possible third vertices of its second
triangle. Each option embeds one of the five templates or an earlier row directly.
The eight permutation entries give the new labels of vertices zero through seven. -/
private def coreCertificate : List (ℕ × CoreRule) :=
  [(2099331, .edge 2 3 1 [
      (0, ⟨7, ![0,2,3,1,4,5,6,7]⟩),
      (4, ⟨6291654, ![0,2,3,1,4,5,6,7]⟩),
      (5, ⟨76, ![2,3,0,4,1,5,6,7]⟩),
      (6, ⟨76, ![2,3,0,4,1,6,5,7]⟩),
      (7, ⟨76, ![2,3,0,4,1,7,5,6]⟩)]),
   (2097221, .edge 0 3 2 [
      (1, ⟨7, ![0,1,2,3,4,5,6,7]⟩),
      (4, ⟨2099331, ![0,2,1,3,4,5,6,7]⟩),
      (5, ⟨76, ![0,1,3,5,2,4,6,7]⟩),
      (6, ⟨76, ![0,1,3,6,2,4,5,7]⟩),
      (7, ⟨76, ![0,1,3,7,2,4,5,6]⟩)]),
   (67, .edge 1 2 0 [
      (3, ⟨2097219, ![0,1,2,3,4,5,6,7]⟩),
      (4, ⟨2097221, ![1,2,0,3,4,5,6,7]⟩),
      (5, ⟨2097221, ![1,2,0,3,5,4,6,7]⟩),
      (6, ⟨2097221, ![1,2,0,3,6,4,5,7]⟩),
      (7, ⟨2097221, ![1,2,0,3,7,4,5,6]⟩)]),
   (137508192517, .edge 3 4 1 [
      (0, ⟨76, ![0,2,3,4,1,5,6,7]⟩),
      (2, ⟨76, ![2,0,4,3,1,5,6,7]⟩),
      (5, ⟨70506252370181, ![0,1,2,3,4,5,6,7]⟩),
      (6, ⟨76, ![4,3,0,5,1,6,2,7]⟩),
      (7, ⟨76, ![4,3,0,5,1,7,2,6]⟩)]),
   (142608515, .edge 2 4 0 [
      (1, ⟨7, ![1,2,0,4,5,3,6,7]⟩),
      (3, ⟨76, ![2,1,3,4,0,5,6,7]⟩),
      (5, ⟨137508192517, ![2,0,1,3,4,5,6,7]⟩),
      (6, ⟨76, ![2,1,4,6,0,5,3,7]⟩),
      (7, ⟨76, ![2,1,4,7,0,5,3,6]⟩)]),
   (8390787, .edge 1 3 0 [
      (2, ⟨7, ![1,2,0,3,5,4,6,7]⟩),
      (4, ⟨76, ![1,2,4,3,0,5,6,7]⟩),
      (5, ⟨142608515, ![0,1,2,3,4,5,6,7]⟩),
      (6, ⟨76, ![1,2,3,6,0,5,4,7]⟩),
      (7, ⟨76, ![1,2,3,7,0,5,4,6]⟩)]),
   (8388739, .edge 0 3 1 [
      (2, ⟨7, ![0,2,1,3,4,5,6,7]⟩),
      (4, ⟨8390787, ![0,1,2,3,4,5,6,7]⟩),
      (5, ⟨76, ![0,2,5,3,1,4,6,7]⟩),
      (6, ⟨76, ![0,2,3,6,1,4,5,7]⟩),
      (7, ⟨76, ![0,2,3,7,1,4,5,6]⟩)]),
   (131, .edge 1 2 0 [
      (3, ⟨2097221, ![0,2,1,3,4,5,6,7]⟩),
      (4, ⟨2097221, ![0,1,2,4,3,5,6,7]⟩),
      (5, ⟨8388739, ![0,1,2,3,4,5,6,7]⟩),
      (6, ⟨8388739, ![0,1,2,3,4,6,5,7]⟩),
      (7, ⟨8388739, ![0,1,2,3,4,7,5,6]⟩)]),
   (3, .edge 0 2 1 [
      (3, ⟨67, ![0,1,2,3,4,5,6,7]⟩),
      (4, ⟨131, ![0,1,2,3,4,5,6,7]⟩),
      (5, ⟨131, ![0,1,2,3,5,4,6,7]⟩),
      (6, ⟨131, ![0,1,2,3,6,4,5,7]⟩),
      (7, ⟨131, ![0,1,2,3,7,4,5,6]⟩)]),
   (1, .edge 0 1 2 [
      (3, ⟨3, ![0,1,2,3,4,5,6,7]⟩),
      (4, ⟨3, ![0,1,2,4,3,5,6,7]⟩),
      (5, ⟨3, ![0,1,2,5,3,4,6,7]⟩),
      (6, ⟨3, ![0,1,2,6,3,4,5,7]⟩),
      (7, ⟨3, ![0,1,2,7,3,4,5,6]⟩)])]

private theorem certificate_valid : checkCoreRows coreTemplates coreCertificate = true := by
  decide +kernel

/-- Every nonempty triangle family on eight positions with no free edge contains
one of the five listed templates up to permutation. Unused positions are allowed. -/
theorem eight_core_contains_template {A : TriangleFamily} (hc : TriangleCore A) : ContainsCoreTemplate A :=
  checkCoreRows_sound coreCertificate certificate_valid hc

end Lemmata.ThreeSpaceNine.Finite
