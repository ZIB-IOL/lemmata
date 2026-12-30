module

public import Lemmata.MatmulRank23.Binary.TransposeCounts

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

noncomputable def sizes {I A : Type} [Fintype I] (g : Grid I) (b : PlaneRows F₂ I)
    (n : A → I → F₂) := reduced (transposeGrid g) (baseCode g b n)

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {k : ℕ} (h : ArrayData g b n q u e k)
include h


theorem ArrayData.sizes_valid : ArrayCounts (Code.sizes g b n) k := by
  have he : Code.sizes g b n = reduced g (baseCode g b n) ∘ flipCell := by
    funext x
    simp [Code.sizes,reduced,flip_patch]
  rw [he]
  exact h.counts.flip

theorem ArrayData.upper (s : Finset Cell) (hs : 0 ∉ s) :
    finrank F₂ (beams (transposeGrid g) (inputs b q) (cells (transposeGrid g) s)) ≤
      ∑ x ∈ s, bill (sizes g b n) x := by
  apply (beam_sum _ _ _).trans
  apply sum_le_sum
  intro x hx
  have hn : x ≠ 0 := fun he => hs (he ▸ hx)
  apply (beams_bound _ _ _ hn).trans
  apply Nat.mul_le_mul_left
  unfold sizes reduced
  rw [flip_patch]
  exact h.patch_cost (flip_ne.mpr hn)

theorem ArrayData.split_count :
    12 + finrank F₂ (beams (transposeGrid g) q univ) ≤ 11 + k + unitCount (sizes g b n) := by
  have he := h.upper (univ.erase 0) (notMem_erase _ _)
  rw [beam_erase,bill_sum,h.sizes_valid.size,h.split_dim] at he
  exact he

theorem ArrayData.direct (he : 12 + finrank F₂ (beams (transposeGrid g) q univ) =
      11 + k + unitCount (sizes g b n)) {x : Cell} (hx : x ≠ 0) :
    Disjoint (beams (transposeGrid g) (inputs b q) (patch (transposeGrid g) x))
      (beams (transposeGrid g) (inputs b q) (cells (transposeGrid g) ((univ.erase 0).erase x))) := by
  let s := univ.erase (0 : Cell)
  let r := s.erase x
  have hm : x ∈ s := mem_erase.mpr ⟨hx,mem_univ _⟩
  have hh : finrank F₂ (beams (transposeGrid g) (inputs b q) (cells (transposeGrid g) s)) =
      ∑ x ∈ s, bill (sizes g b n) x := by
    rw [beam_erase,bill_sum,h.sizes_valid.size,h.split_dim,he]
  have hu := h.upper r (fun h0 => notMem_erase _ _ (mem_of_mem_erase h0))
  have hv := h.upper {x} (by simp [Ne.symm hx])
  rw [sum_singleton,show cells (transposeGrid g) {x} = patch (transposeGrid g) x by ext; simp] at hv
  rw [← insert_erase hm,cells_insert,beams_union,sum_insert (notMem_erase _ _)] at hh
  rw [disjoint_iff,← Submodule.finrank_eq_zero]
  have := Submodule.finrank_sup_add_finrank_inf_eq
    (beams (transposeGrid g) (inputs b q) (patch (transposeGrid g) x))
    (beams (transposeGrid g) (inputs b q) (cells (transposeGrid g) r))
  unfold r s at *
  omega

end Lemmata.MatmulRank23.Binary.Code
