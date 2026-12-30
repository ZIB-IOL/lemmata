module

public import Lemmata.MatmulRank23.Binary.Alternating

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module LinearMap

variable {k I : Type} [Field k] [Fintype I]

theorem triple_dimension (N : Code k I) :
    finrank k (LinearMap.range (triple N)) = 3 * finrank k N := by
  have hi : Function.Injective (triple N) := by
    intro x y he
    exact funext fun i => Subtype.ext (funext fun j => congrFun he (i,j))
  rw [finrank_range_of_inj hi, finrank_pi_fintype]
  simp

/-- On triples of words the alternating pairing at each coordinate loses
one dimension. Its radical intersects each family in its multiplier space. -/
theorem three_bound {m : Fin 3 → I → k} (hm : Covers m) {N H : Code k I}
    (hh : H ≤ perp N / rows m) :
    3 * (finrank k N + finrank k H) ≤
      2 * Fintype.card I + finrank k (N / rows m : Code k I) +
      finrank k (H / rows m : Code k I) := by
  have hs := Submodule.finrank_mono (sup_le (alternating_radical m H) (alternating_orth hh))
  have ho := perp_dim (LinearMap.range (alternating m H))
  rw [Fintype.card_prod, Fintype.card_fin] at ho
  change finrank k (perp (LinearMap.range (alternating m H))) + finrank k (LinearMap.range (alternating m H)) = 3 * Fintype.card I at ho
  have hd := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range (diagonalRows m)) (LinearMap.range (triple N))
  rw [triple_dimension, finrank_range_of_inj (diagonal_injective hm), finrank_pi] at hd
  have hi := (Submodule.finrank_mono (diagonal_inf m N)).trans (Submodule.finrank_map_le _ _)
  have hk := (Submodule.finrank_mono (alternating_ker hm H)).trans (liftRows m H).finrank_range_le
  have hr := (alternating m H).finrank_range_add_finrank_ker
  rw [finrank_pi_fintype] at hr
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hr
  have hsum := (Nat.add_le_add_right hs _).trans ho.le
  clear ho hs
  omega

end Lemmata.MatmulRank23.Binary.Code
