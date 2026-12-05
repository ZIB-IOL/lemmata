module

public import Lemmata.ThreeSpaceNine.CapFillings
public import Lemmata.ThreeSpaceNine.SphereThreshold
public import Lemmata.ThreeSpaceNine.PersistentPairLocal

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Metric Set

/-- Data on an annulus with an unfillable inner boundary. The outer
boundary avoids all exceptional caps, and away from these caps the
threshold map takes values in the persistent graph of its center. -/
structure ChargedAnnulus (C : SpherePalette 5) (p : UnitSphere) (α : ℝ) (hcut : 5*α < 1) where
  inner : ℝ
  outer : ℝ
  scale : ℕ
  caps : Finset (UnitSphere × ℝ)
  map : C(UnitSphere,Fin 5 → ℝ)
  radii : 0 < inner ∧ inner < outer ∧ outer < 2
  positive : ∀ b ∈ caps, 0 < b.2
  disjoint : (↑caps : Set (UnitSphere × ℝ)).PairwiseDisjoint (fun b => closedBall b.1 b.2)
  clear : ∀ b ∈ caps, Disjoint (sphere p outer) (closedBall b.1 b.2)
  charged : ¬ CapFills p inner map
  graph : ∀ x, inner ≤ dist x p → dist x p ≤ outer → map x ∈ graphRealization ⊤
  threshold : ∀ x, (∀ b ∈ caps, x ∉ ball b.1 b.2) → map x = sphereThreshold C scale hcut x
  localGraph : ∀ x, dist x p ≤ outer → (∀ b ∈ caps, x ∉ ball b.1 b.2) → map x ∈ graphRealization (persistentGraph C p)

end Lemmata.ThreeSpaceNine
