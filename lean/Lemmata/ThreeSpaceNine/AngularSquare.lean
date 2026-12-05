module

public import Lemmata.ThreeSpaceNine.SquareStrips
public import Lemmata.ThreeSpaceNine.SplitPatterns
public import Lemmata.ThreeSpaceNine.AntipodalSeparation

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Metric Filter Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal RealInnerProductSpace Topology

/-- A sphere partition with no rainbow circle forces three angular states.
Each occurs with positive measure. The diagonal states lie in the prescribed
sign regions and their essential supports are separated after an antipodal shift. -/
theorem exists_angular_square {C : SpherePalette 5} (no : NoRainbowCircle C.carrier) :
    ∃ (B : SpherePalette 5) (V : FrameGroup) (D : SquareTraces B V) (L : SquareStrips B V),
      NoRainbowCircle B.carrier ∧ (∀ i, B.carrier i ⊆ (surface.restrict (B.carrier i)).support) ∧
      HasLabeledCycle B (rotate V northPole) false ∧ (∀ i, 0 < angleLaw {t | D.state t = i}) ∧
      (∀ᵐ t ∂angleLaw, D.state t ≠ D.state (t+(neighborAngle:AngularCircle))) ∧
      (∀ d, ∀ᵐ t ∂angleLaw, D.state t = diagonalState d → ∃ r, t ∈ splitRegion L.azimuth d r) ∧
      ∃ δ > 0, Disjoint (cthickening δ (D.stateSupport 0))
        (cthickening δ ((fun t : AngularCircle => t+(π:AngularCircle)) ⁻¹' D.stateSupport 1)) := by
  obtain ⟨B,V,hn,hB,hcy,⟨L⟩⟩ := exists_square_strips no
  obtain ⟨D⟩ := exists_squareTraces hcy
  exact ⟨B,V,D,L,hn,hB,hcy,D.state_positive,D.proper,L.diagonal_regions D,D.antipodal_separation hcy⟩

end Lemmata.ThreeSpaceNine
