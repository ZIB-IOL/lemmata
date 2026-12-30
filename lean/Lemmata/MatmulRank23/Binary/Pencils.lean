module

public import Lemmata.MatmulRank23.Binary.Parity

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Finset

def Dyads (a : Labels) (m : ℕ) : Prop :=
  ∀ x, rk x = 1 → m ≤ weight a x

theorem nonzero_of_dim {S : Space} (hd : 1 ≤ dim S) : ∃ x ∈ S, x ≠ 0 := by
  apply Submodule.exists_mem_ne_zero_of_ne_bot
  intro hh
  have he : dim S = 0 := Submodule.finrank_eq_zero.mpr hh
  omega

theorem third_point {T : Space} (hd : 2 ≤ dim T) (x : Test) :
    ∃ y ∈ T, y ≠ 0 ∧ x + y ≠ 0 := by
  classical
  have hc : 4 ≤ Fintype.card T := by
    rw [binary_size]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hd
  let s := univ.image (fun z : T => z.val)
  have he : s.card = Fintype.card T := by
    rw [show s = _ from rfl, card_image_of_injective _ Subtype.val_injective, card_univ]
  have hh : ({0,x} : Finset Test).card ≤ 2 := by
    exact (card_insert_le _ _).trans (by simp)
  obtain ⟨y,hy,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({0,x} : Finset Test).card < s.card by omega)
  obtain ⟨z,_,rfl⟩ := mem_image.mp hy
  simp at hn
  exact ⟨z,z.property,(fun h => hn.1 (Subtype.ext h)),fun hz => hn.2 (add_left_cancel (hz.trans (ZModModule.add_self x).symm))⟩

theorem pencil_twelve {a : Labels} (ha : EvenDyads a 10) (hb : Dyads a 7) :
    PencilBound a 12 := by
  intro R hr T ht hd
  obtain ⟨U,hu,hdu,he⟩ := even_subspace a T
  obtain ⟨x,hx,hne⟩ := nonzero_of_dim (S := U) (by omega)
  obtain ⟨y,hy,hny,hnxy⟩ := third_point hd x
  have hxy := T.add_mem (hu hx) hy
  have h1 := ha x (hr.one (ht (hu hx)) hne) (he x hx)
  have h2 := hb y (hr.one (ht hy) hny)
  have h3 := hb (x+y) (hr.one (ht hxy) hnxy)
  have h4 := union_weight (encode a x) (encode a y)
  rw [← map_add] at h4
  change 2 * (active a x ∪ active a y).card =
    weight a x + weight a y + weight a (x+y) at h4
  have hc := card_le_card (union_subset (active_silent (a := a) (hu hx)) (active_silent hy))
  rw [card_compl, Fintype.card_fin] at hc
  omega

theorem same_pencil {a : Labels} {R S T : Space} (hr : Ruling R)
    (hs : S ≤ R) (ht : T ≤ R) (ds : 2 ≤ dim S) (dt : 2 ≤ dim T)
    {i : Fin 22} (hi : i ∉ silent a R) (his : i ∈ silent a S) (hit : i ∈ silent a T) :
    S = T := by
  let U := R ⊓ K a {i}
  have hl : U < R := by
    refine lt_of_le_not_ge inf_le_left ?_
    intro he
    apply hi
    exact mem_silent.mpr fun x hx => mem_K.mp (show x ∈ K a {i} from (he hx).2) i (by simp)
  have hd : dim U < dim R := Submodule.finrank_lt_finrank_of_lt hl
  rw [hr.dimension] at hd
  have hU (P : Space) (hp : P ≤ R) (dp : 2 ≤ dim P) (hip : i ∈ silent a P) : P = U := by
    apply Submodule.eq_of_le_of_finrank_le
    · refine le_inf hp ?_
      intro x hx
      exact mem_K.mpr fun j hj => by
        rw [mem_singleton.mp hj]
        exact mem_silent.mp hip x hx
    · change dim U ≤ dim P
      omega
  exact (hU S hs ds his).trans (hU T ht dt hit).symm

end Lemmata.MatmulRank23.Binary
