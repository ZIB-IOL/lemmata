module

public import Lemmata.ThreeSpaceColorBounds.Spheres.Frames

/-! Iterating measurable palette reductions on round spheres.
The two analytic palette reductions in the accompanying manuscript are
explicit hypotheses here. Distances are ambient chord distances. -/

@[expose] public section
namespace Lemmata.ThreeSpaceColorBounds.Spheres

open MeasureTheory

/-- Everywhere proper colorability of the sphere of intrinsic dimension `m`
and radius `r`, with color classes measurable for completed surface measure. -/
def RoundColorable (m : ℕ) (r : ℝ) (k : ℕ) : Prop :=
  ∃ c : S (m + 1) → Fin k,
    (∀ u v, r * dist u v = 1 → c u ≠ c v) ∧
    ∀ i, NullMeasurableSet {u | c u = i} (area m)

/-- Everywhere proper colorability of Euclidean space, with arbitrary color classes. -/
def SpaceColorable (d k : ℕ) : Prop :=
  ∃ c : E d → Fin k, ∀ x y, dist x y = 1 → c x ≠ c y

/-- Starting with five colors on the terminal two-sphere, add the intrinsic
dimension at every radial section for which the stated reduction holds. -/
theorem lower_of_sphere_reductions
    (five : ∀ j k, RoundColorable 2 (radius (j + 1)) k → 5 ≤ k)
    (section_step : ∀ n j k, RoundColorable (n + 3) (radius (j + 1)) k →
      RoundColorable (n + 2) (radius (j + 2)) (k - (n + 3)))
    (n j k : ℕ) (colorable : RoundColorable (n + 2) (radius (j + 1)) k) :
    triangular (n + 1) + 2 ≤ k := by
  induction n generalizing j k with
  | zero => exact five j k colorable
  | succ n ih =>
    have bound := ih (j + 1) _ (section_step n j k colorable)
    rw [triangular_succ (n + 1)]
    omega

/-- The spatial palette reduction and the successive spherical reductions
give the unrestricted bound `choose (d+1) 2 + 2` in ambient dimension `d = n+3`. -/
theorem lower_of_spatial_and_sphere_reductions
    (five : ∀ j k, RoundColorable 2 (radius (j + 1)) k → 5 ≤ k)
    (section_step : ∀ n j k, RoundColorable (n + 3) (radius (j + 1)) k →
      RoundColorable (n + 2) (radius (j + 2)) (k - (n + 3)))
    (n k : ℕ) (space_step : SpaceColorable (n + 3) k → RoundColorable (n + 2) 1 (k - (n + 3)))
    (colorable : SpaceColorable (n + 3) k) : triangular (n + 2) + 2 ≤ k := by
  have onSphere : RoundColorable (n + 2) (radius (0 + 1)) (k - (n + 3)) := by
    simpa using space_step colorable
  have bound := lower_of_sphere_reductions five section_step n 0 _ onSphere
  rw [triangular_succ (n + 1)]
  omega

/-- Four-space uses only the radius-√3/2 two-sphere and the two indicated
palette reductions. The sphere conclusion already follows from the first two hypotheses. -/
theorem four_space_of_palette_reductions
    (five : ∀ k, RoundColorable 2 (radius 2) k → 5 ≤ k)
    (sphere_step : ∀ k, RoundColorable 3 1 k → RoundColorable 2 (radius 2) (k - 3))
    (space_step : ∀ k, SpaceColorable 4 k → RoundColorable 3 1 (k - 4)) :
    (∀ k, RoundColorable 3 1 k → 8 ≤ k) ∧ (∀ k, SpaceColorable 4 k → 12 ≤ k) := by
  have eight (k) (c : RoundColorable 3 1 k) : 8 ≤ k := by
    have := five _ (sphere_step k c)
    omega
  refine ⟨eight, fun k c => ?_⟩
  have := eight _ (space_step k c)
  omega

end Lemmata.ThreeSpaceColorBounds.Spheres
