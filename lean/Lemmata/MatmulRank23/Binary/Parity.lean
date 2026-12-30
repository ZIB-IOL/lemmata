module

public import Lemmata.MatmulRank23.Binary.Selected
public import Lemmata.MatmulRank23.Binary.Missing

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Finset

abbrev weight (a : Labels) (x : Test) := (active a x).card

def parity (a : Labels) : Test →ₗ[F₂] F₂ where
  toFun x := ∑ i, encode a x i
  map_add' x y := by simp [sum_add_distrib]
  map_smul' t x := by simp [mul_sum]

theorem parity_weight (a : Labels) (x : Test) :
    parity a x = 0 ↔ 2 ∣ weight a x := by
  have he : parity a x = (weight a x : F₂) := by
    change (∑ i, encode a x i) = ((wt (encode a x) : ℕ) : F₂)
    rw [wt, supp, card_filter, Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    exact (show ∀ z : F₂, z = ((if z ≠ 0 then 1 else 0 : ℕ) : F₂) by decide) _
  rw [he, ZMod.natCast_eq_zero_iff]

theorem even_subspace (a : Labels) (S : Space) :
    ∃ T : Space, T ≤ S ∧ dim S ≤ dim T + 1 ∧ ∀ x ∈ T, 2 ∣ weight a x := by
  classical
  let l := (parity a).domRestrict S
  let T := LinearMap.ker l
  refine ⟨T.map S.subtype, Submodule.map_subtype_le _ _, ?_, ?_⟩
  · rw [dim, dim, Submodule.finrank_map_subtype_eq]
    exact codim_one l
  · rintro _ ⟨x,hx,rfl⟩
    exact (parity_weight _ _).mp hx

def EvenDyads (a : Labels) (m : ℕ) : Prop :=
  ∀ x, rk x = 1 → 2 ∣ weight a x → m ≤ weight a x

def PencilBound (a : Labels) (p : ℕ) : Prop :=
  ∀ R, Ruling R → ∀ T : Space, T ≤ R → 2 ≤ dim T → (silent a T).card + p ≤ 22

variable {a : Labels} {R : Space} {m : ℕ}

theorem Ruling.one (hr : Ruling R) {x : Test} (hx : x ∈ R) (hn : x ≠ 0) : rk x = 1 :=
  Nat.le_antisymm (hr.rank_le hx) (rk_pos hn)

theorem physical_bound (ha : EvenDyads a m) (hr : Ruling R) :
    2 * (silent a R).card + 3 * m ≤ 44 := by
  classical
  obtain ⟨T, ht, hd, he⟩ := even_subspace a R
  rw [hr.dimension] at hd
  have hb := support_bound a (fun x : T => x.val) (by intros; rfl) (silent a R)ᶜ
    (fun x => active_silent (ht x.property)) m
    (fun x hx => ha _ (hr.one (ht x.property) (fun hz => hx (Subtype.ext hz))) (he _ x.property))
  rw [card_compl, Fintype.card_fin] at hb
  have hc : 4 ≤ Fintype.card T := by
    rw [binary_size]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ dim T by omega)
  have hs : (silent a R).card ≤ 22 := by simpa using card_le_univ (silent a R)
  have hl := Nat.mul_le_mul_right m (show 3 * Fintype.card T ≤ 4 * (Fintype.card T - 1) by omega)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < Fintype.card T by omega)
  rw [Nat.add_mul, Nat.mul_assoc 2, Nat.mul_assoc 3, Nat.mul_comm m]
  rw [Nat.mul_assoc, Nat.mul_assoc] at hl
  have hs' := Nat.mul_le_mul_right (Fintype.card T) hs
  rw [Nat.sub_mul 22] at hb
  omega

end Lemmata.MatmulRank23.Binary
