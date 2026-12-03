module

public import Lemmata.ThreeSpaceColoring.LatticeSeparation
public import Lemmata.ThreeSpaceColoring.Completion

/-! # Fifteen colors suffice in ordinary Euclidean three-space -/

public section

namespace Lemmata.ThreeSpaceColoring

/-- The body-centered cubic lattice admits a fifteen-color coset labeling.
A common generic translation avoids tile boundaries on each finite set,
and compactness extends finite satisfiability to all of three-space. -/
theorem ordinary_fifteen : ∃ c : Space → Fin 15, Proper c := by
  classical
  let d := Real.sqrt 5
  obtain ⟨c,_,hc⟩ := complete_prescribed_coloring (X := Space) (k := 15) (fun x y => dist x y = 1)
    ∅ (fun _ => 0) (by
      intro s
      obtain ⟨t,ht⟩ := exists_generic_shift s d
      let F (x : Space) := d • x + WithLp.toLp 2 (fun _ => t)
      choose u hu hcell using fun x : {x // x ∈ s} => lattice_cell_exists (ht x x.property)
      let label (x : Space) := if h : x ∈ s then latticeColor (u ⟨x,h⟩) else 0
      refine ⟨label,by simp,?_⟩
      intro x hx y hy he hsame
      have hh : latticeColor (u ⟨x,hx⟩) = latticeColor (u ⟨y,hy⟩) := by simpa [label,hx,hy] using hsame
      apply lattice_same_color (x := F x) (y := F y) (hu ⟨x,hx⟩) (hu ⟨y,hy⟩)
        (hcell ⟨x,hx⟩) (hcell ⟨y,hy⟩) hh
      change ‖(d • x + _) - (d • y + _)‖ = _
      rw [add_sub_add_right_eq_sub,← smul_sub,norm_smul,← dist_eq_norm,he,mul_one,
        Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg 5)])
  exact ⟨c,hc⟩

end Lemmata.ThreeSpaceColoring
