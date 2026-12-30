module

public import Lemmata.MatmulRank23.Binary.ShortSection

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {k I : Type} [Field k] [Fintype I]

/-- At the two-row bound either both defects vanish or all three
intermediate dimension estimates must be equalities. -/
theorem Tangent.extreme [Infinite k] {m dm : Fin 2 → I → k} {w v : Axis → I → k}
    {N Q W : Code k I} (h : Tangent m dm w v N Q W)
    (hm : Covers m) (hw : finrank k W = 3 + finrank k Q)
    (hg : finrank k (N ⊓ LinearMap.ker (readout m v) : Code k I) + 6 = finrank k N)
    (he : finrank k N + 5 + finrank k Q = Fintype.card I) :
    let M := rows m
    let J := perp N / M
    let D := N / M
    let E := M * D
    let G := N ⊓ LinearMap.ker (readout m v)
    (finrank k (M * Q) = finrank k Q ∧ W = J) ∨
    (finrank k E = finrank k D ∧ G ≤ E ∧ M * W = perp N) := by
  intro M J D E G
  by_cases hh : finrank k (M * Q) = finrank k Q ∧ finrank k J = finrank k W
  · exact Or.inl ⟨hh.1,Submodule.eq_of_le_of_finrank_eq h.le_J hh.2.symm⟩
  have hm' := hm.everywhere
  have h1 : finrank k Q ≤ finrank k (M * Q) := mul_dim _ hm'
  have h2 : finrank k W ≤ finrank k J := Submodule.finrank_mono h.le_J
  have h3 : finrank k D ≤ finrank k E := mul_dim _ hm'
  have h4 : finrank k E + finrank k (M * Q) ≤ finrank k (E ⊓ LinearMap.ker (readout m v) :
      Code k I) + finrank k (M * W) := h.bound
  have hl : E ⊓ LinearMap.ker (readout m v) ≤ G := inf_le_inf_right _ (mul_div_le _ _)
  have h5 := Submodule.finrank_mono hl
  have hp : M * W ≤ perp N := by
    intro x hx y hy
    exact (dotProduct_comm _ _).trans (h.orth hy _ hx)
  have h6 := Submodule.finrank_mono hp
  have h7 : 2 * finrank k N + finrank k J ≤ Fintype.card I + finrank k D := two_bound hm N
  have := perp_dim N
  change finrank k G + 6 = _ at hg
  right
  refine ⟨by omega,?_,Submodule.eq_of_le_of_finrank_eq hp (by omega)⟩
  exact (Submodule.eq_of_le_of_finrank_eq hl (by omega)).ge.trans inf_le_left

end Lemmata.MatmulRank23.Binary.Code
