module

public import Lemmata.MatmulRank23.Binary.Beams

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A]

theorem sup_bound {X : Type} [Fintype X] (C D : Code F₂ X) :
    finrank F₂ (C ⊔ D : Code F₂ X) ≤ finrank F₂ C + finrank F₂ D :=
  (Nat.le_add_right _ _).trans_eq (Submodule.finrank_sup_add_finrank_inf_eq C D)

omit [Fintype A] in
theorem beam_zero (w : A → F₂) : beam 0 w = 0 := by ext; simp [beam]

theorem tile_ray (i j : Axis) (t : Fin 2) :
    ray (tile i j) t = 0 ∨ ray (tile i j) t = dir i := by
  rcases bits (dir j t) with h|h
  · left; ext; simp [ray,tile,h]
  · right; ext; simp [ray,tile,h]

theorem beams_bound (g : Grid I) (m : A → I → F₂) (x : Cell) (hx : x ≠ 0) :
    finrank F₂ (beams g m (patch g x)) ≤
      (if x ∈ invertibles then 2 else 1) * width (rows m) (patch g x) := by
  let D := rows (fun j : patch g x => atPos m j.val)
  have he : finrank F₂ D = width (rows m) (patch g x) := span_at _ _
  have hm (j) (hj : j ∈ patch g x) (v : Pair) : beam v (atPos m j) ∈ D.map (beam v) :=
    ⟨_,row_mem _ (⟨j,hj⟩ : patch g x),rfl⟩
  rcases classify_cell hx with hu|⟨i,l,rfl⟩
  · rw [ite_eq_left hu,two_mul,← he]
    apply le_trans _ ((sup_bound (D.map (beam (ray x 0))) (D.map (beam (ray x 1)))).trans
      (Nat.add_le_add (Submodule.finrank_map_le _ _) (Submodule.finrank_map_le _ _)))
    apply Submodule.finrank_mono
    apply beams_le
    intro j hj t
    rw [in_patch.mp hj]
    fin_cases t
    · exact Submodule.mem_sup_left (hm _ hj _)
    · exact Submodule.mem_sup_right (hm _ hj _)
  · rw [ite_eq_right (mt in_invertibles.mp (tile_not_unit i l)),one_mul,← he]
    apply le_trans _ (Submodule.finrank_map_le (beam (dir i)) D)
    apply Submodule.finrank_mono
    apply beams_le
    intro j hj t
    rw [in_patch.mp hj]
    rcases tile_ray i l t with hh|hh
    · rw [hh,beam_zero]; exact Submodule.zero_mem _
    · rw [hh]; exact hm _ hj _

end Lemmata.MatmulRank23.Binary.Code
