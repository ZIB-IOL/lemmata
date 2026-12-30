module

public import Lemmata.MatmulRank23.Binary.Average
public import Lemmata.MatmulRank23.Binary.ContractionRank

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Matrix Finset

abbrev Labels := Fin 22 → Mat 3
abbrev Coord := Fin 3 × Fin 3

def Floor (a : Labels) (d : ℕ) : Prop :=
  ∀ x : Mat 3, x ≠ 0 → d ≤ (active a x).card

def rowsOn (a : Labels) (s : Finset (Fin 22)) : Matrix s Coord F₂ :=
  fun i j => a i.val j

/-- The selected labels impose independent constraints up to their row rank.
All tests in the kernel are supported on the remaining positions. -/
theorem cut_bound {a : Labels} {d : ℕ} (h : Floor a d) (s : Finset (Fin 22)) :
    let k := 2 ^ (9 - (rowsOn a s).rank)
    2 * ((k - 1) * d) ≤ (22 - s.card) * k := by
  classical
  let A := rowsOn a s
  let K := LinearMap.ker A.mulVecLin
  have dim : Module.finrank F₂ K = 9 - A.rank := by
    have hh := A.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] at hh
    change A.rank + Module.finrank F₂ K = 3 * 3 at hh
    omega
  have hc : Fintype.card K = 2 ^ (9 - A.rank) := by
    rw [Module.card_eq_pow_finrank (K := F₂), dim, ZMod.card]
  have hs : ∀ x : K, active a x.val ⊆ sᶜ := by
    intro x i hi
    apply mem_compl.mpr
    intro his
    have hz : A.mulVecLin x.val = 0 := x.property
    exact (mem_filter.mp hi).2 (congrFun hz ⟨i, his⟩)
  have he := support_bound a (fun x : K => x.val) (by intros; rfl) sᶜ hs d
    (fun x hx => h _ (fun h0 => hx (Subtype.ext h0)))
  rw [hc, card_compl, Fintype.card_fin] at he
  exact he

theorem Decomposes.selected_rank {a b c : Labels} (h : Decomposes 3 22 a b c)
    (x : Mat 3) :
    (rowsOn b (active a x)).rank + (rowsOn c (active a x)).rank ≤
      (testMatrix x).rank * 3 + (active a x).card := by
  have he := h.active_rank_sum_le x
  have eq : activeContractionLeft a c x =
      (rowsOn c (active a x))ᵀ.submatrix (Equiv.prodComm _ _) (Equiv.refl _) := rfl
  rw [eq, rank_submatrix, rank_transpose, add_comm] at he
  exact he

theorem rowTest_rank (v : Fin 3 → F₂) : (testMatrix (rowTest v)).rank ≤ 1 := by
  let u : Fin 3 → F₂ := fun i => if i = 0 then 1 else 0
  have he : testMatrix (rowTest v) = vecMulVec u v := by
    ext i j
    by_cases h : i = 0 <;> simp [testMatrix, rowTest, vecMulVec, u, h]
  rw [he]
  exact rank_vecMulVec_le _ _

theorem rank_large_of_floor {a : Labels} (h : Floor a 8) (s : Finset (Fin 22))
    (hl : 8 ≤ s.card) (hu : s.card ≤ 12) :
    3 + s.card < 2 * (rowsOn a s).rank := by
  have hb := cut_bound h s
  dsimp only at hb
  by_contra! hle
  have hj : (rowsOn a s).rank ≤ 7 := by omega
  have hk : 9 - (rowsOn a s).rank = 2 ∨ 9 - (rowsOn a s).rank = 3 ∨
      4 ≤ 9 - (rowsOn a s).rank := by omega
  rcases hk with hk | hk | hk
  · rw [hk] at hb
    omega
  · rw [hk] at hb
    omega
  · have hp : 16 ≤ 2 ^ (9 - (rowsOn a s).rank) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hk
    have hh := hb.trans (Nat.mul_le_mul_right _ (show 22 - s.card ≤ 14 by omega))
    omega

/-- The three codes of a length-22 scheme cannot all have minimum distance eight. -/
theorem Decomposes.not_all_eight {a b c : Labels} (h : Decomposes 3 22 a b c)
    (ha : Floor a 8) (hb : Floor b 8) (hc : Floor c 8) : False := by
  obtain ⟨v, hv, hu⟩ := short_row a
  have hl := ha _ (rowTest_ne hv)
  have h₁ := rank_large_of_floor hb _ hl hu
  have h₂ := rank_large_of_floor hc _ hl hu
  have h₃ := h.selected_rank (rowTest v)
  have h₄ := rowTest_rank v
  omega

end Lemmata.MatmulRank23.Binary
