module

public import Lemmata.ThreeSpaceColorBounds.Spheres.Flags

/-! Deleting the colors of an ordinary simplex from its common-neighbor sphere. -/
@[expose] public section
namespace Lemmata.ThreeSpaceColorBounds.Spheres
open Metric Set
open scoped Classical
noncomputable section

private theorem delete_one {X : Type*} {k : ℕ} (a : Fin k) (f : X → Fin k) (h : ∀ x, f x ≠ a) :
    ∃ g : X → Fin (k-1), ∀ x y, f x ≠ f y → g x ≠ g y := by
  let D := Finset.univ.erase a
  have he : D.card = k-1 := by simp [D, Finset.card_erase_of_mem]
  let e : D ≃ Fin (k-1) := Fintype.equivOfCardEq (by simpa using he)
  exact ⟨fun x => e ⟨f x, Finset.mem_erase.mpr ⟨h x,Finset.mem_univ _⟩⟩,
    fun _ _ h' eq => h' (congrArg Subtype.val (e.injective eq))⟩

/-- An arbitrary proper coloring of Euclidean space restricts to the unit sphere with the center's label deleted. -/
theorem ordinary_unit_sphere {d k : ℕ} (c : E d → Fin k) (hc : ∀ x y, dist x y = 1 → c x ≠ c y) :
    ∃ g : S d → Fin (k-1), ∀ u v, dist u v = 1 → g u ≠ g v := by
  obtain ⟨g,hg⟩ := delete_one (c 0) (fun u : S d => c u.val) (fun u => hc _ _ (by simp))
  exact ⟨g, fun u v h => hg u v (hc _ _ h)⟩

/-- Delete one more pole at every latitude, without any measurability assumptions. -/
theorem ordinary_spherical_sections (n j l : ℕ) {k : ℕ} (c : S (n+j) → Fin k)
    (hc : ∀ u v, radius (l+1) * dist u v = 1 → c u ≠ c v) :
    ∃ g : S n → Fin (k-j), ∀ u v, radius (l+j+1) * dist u v = 1 → g u ≠ g v := by
  induction j generalizing l k with
  | zero => exact ⟨c,hc⟩
  | succ j ih =>
    let U : Frames ((n+j)+1) := 1
    obtain ⟨g,hg⟩ := delete_one (c (rotate U (pole (n+j)))) (fun u => c (chart l U u))
      (fun u => hc _ _ (chart_pole_unit l U u))
    obtain ⟨f,hf⟩ := ih (l+1) g (fun u v h => hg u v (hc _ _ ((chart_dist l U u v).trans h)))
    rw [show k-(j+1) = k-1-j by omega, show l+(j+1)+1 = (l+1)+j+1 by omega]
    exact ⟨f,hf⟩

/-- In ambient dimension `n+j`, the colors on `j+1` simplex vertices can be excluded
from an ordinary coloring of the round sphere in `E n` of radius `radius (j+1)`. -/
theorem ordinary_simplex_sphere (n j : ℕ) {k : ℕ} (c : E (n+j) → Fin k)
    (hc : ∀ x y, dist x y = 1 → c x ≠ c y) :
    ∃ g : S n → Fin (k-(j+1)), ∀ u v, radius (j+1) * dist u v = 1 → g u ≠ g v := by
  obtain ⟨g,hg⟩ := ordinary_unit_sphere c hc
  obtain ⟨f,hf⟩ := ordinary_spherical_sections n j 0 g (fun u v h => hg u v (by simpa using h))
  rw [show k-(j+1) = k-1-j by omega]
  exact ⟨f,by simpa using hf⟩

end
end Lemmata.ThreeSpaceColorBounds.Spheres
