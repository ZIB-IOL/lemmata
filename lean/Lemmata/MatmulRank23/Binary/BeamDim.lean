module

public import Lemmata.MatmulRank23.Binary.BeamRead

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂} {u : ShortIndex → A}

theorem physical_dim : finrank F₂ (LinearMap.range physical) = 12 := by
  have hi : Function.Injective physical := by
    intro x y he
    exact funext fun p => congrFun he (p.1,.inl p.2)
  rw [LinearMap.finrank_range_of_inj hi,finrank_pi,Fintype.card_prod,Fintype.card_prod]
  simp [Axis]

theorem Square.physical_mem (h : Square g b n q u) (x : SplitIndex → F₂) :
    physical x ∈ beams (transposeGrid g) (inputs b q) univ := by
  have he : x = ∑ p, x p • Pi.single p 1 := by
    funext j
    simp [Pi.single_apply]
  rw [he,map_sum]
  apply Submodule.sum_mem
  intro p _
  rw [map_smul,← h.component]
  exact Submodule.smul_mem _ _ (component_mem _ _)

theorem Square.split_dim (h : Square g b n q u) :
    finrank F₂ (beams (transposeGrid g) (inputs b q) univ) =
      12 + finrank F₂ (beams (transposeGrid g) q univ) := by
  have he : beams (transposeGrid g) (inputs b q) univ ⊓ LinearMap.ker removePhysical =
      LinearMap.range physical := by
    apply le_antisymm
    · intro w hw
      have hh : removePhysical w = 0 := hw.2
      refine ⟨fun p => w (p.1,.inl p.2),?_⟩
      funext p
      rcases p with ⟨i,p|j⟩
      · rfl
      · exact (congrFun hh (i,j)).symm
    · rintro _ ⟨x,rfl⟩
      exact ⟨h.physical_mem x,rfl⟩
  have hh := map_dim (beams (transposeGrid g) (inputs b q) univ) removePhysical
  rw [he,physical_dim,projected_beams,add_comm] at hh
  exact hh.symm

end Lemmata.MatmulRank23.Binary.Code
