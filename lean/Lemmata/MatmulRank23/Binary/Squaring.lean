module

public import Lemmata.MatmulRank23.Binary.ThreeRows
public import Lemmata.MatmulRank23.Binary.Product

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module LinearMap

variable {k I A B : Type} [Field k] [Fintype I]

def squared (m : A → I → k) : A → I → k := fun i => m i * m i

omit [Fintype I] in
theorem div_twice_le (N : Code k I) (m : A → I → k) :
    (N / rows m : Code k I) / rows m ≤ N / rows (squared m) := by
  intro x hx
  apply mem_rows_div.mpr
  intro i
  rw [squared, mul_assoc]
  exact mem_rows_div.mp (mem_rows_div.mp hx i) i

/-- A second system of columns separates the first code. -/
theorem mixed_lower {N M Q J' : Code k I} (hq : Q ≤ J') (ho : M * Q ≤ perp N)
    (hs : N ⊓ perp (M * J') = ⊥) :
    finrank k N + finrank k (M * Q) ≤ finrank k (M * J') :=
  dual_growth hs (prod_mono le_rfl hq) ho

/-- Compare the two product spaces before and after squaring, without
choosing a basis of the intersection with the second set of columns. -/
theorem mixed_upper (m : Fin 3 → I → k) (N : Code k I) :
    let M := rows m
    let J := perp N / M
    let J' := perp N / rows (squared m)
    finrank k (M * J') + 3 * finrank k (J / M : Code k I) ≤
      finrank k J + 3 * finrank k J' := by
  have hh := product_growth m (div_twice_le (perp N) m)
  rw [Fintype.card_fin] at hh
  exact hh.trans (Nat.add_le_add_right
    (Submodule.finrank_mono (mul_div_le _ _)) _)

namespace Tangent

variable {m dm : Fin 3 → I → k} {w v : B → I → k} {N Q W : Code k I}
    (h : Tangent m dm w v N Q W)

include h

theorem square_bound [Infinite k] (hm : Covers m) (hn : finrank k N = 9)
    (hg : N ⊓ LinearMap.ker (readout m v) = ⊥)
    (hw : finrank k W = 3 + finrank k Q)
    (hd : finrank k (perp N / rows (squared m) : Code k I) ≤
      finrank k (perp N / rows m : Code k I))
    (hq : Q ≤ perp N / rows (squared m))
    (hs : N ⊓ perp (rows m * (perp N / rows (squared m))) = ⊥) :
    let J := perp N / rows m
    let r := finrank k J - finrank k W
    15 + finrank k Q ≤ Fintype.card I ∧
    4 * (finrank k (rows m * Q) - finrank k Q) + 5 * r ≤
      3 + 9 * (Fintype.card I - (15 + finrank k Q)) := by
  obtain ⟨_,he,hp⟩ := h.chain hm.everywhere
  rw [hg, finrank_bot] at he
  have ho : rows m * Q ≤ perp N := by
    refine (prod_mono le_rfl h.extra).trans ?_
    intro z hz x hx
    change x ⬝ᵥ z = 0
    rw [dotProduct_comm]
    exact h.orth hx _ hz
  have hu := mixed_upper m N
  have hl := mixed_lower hq ho hs
  have ha := three_bound hm (N := N) (H := perp N / rows m) le_rfl
  have := mul_dim Q hm.everywhere
  have := Submodule.finrank_mono h.le_J
  dsimp only
  omega

end Tangent
end Lemmata.MatmulRank23.Binary.Code
