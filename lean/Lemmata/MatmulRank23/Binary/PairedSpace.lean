module

public import Lemmata.MatmulRank23.Binary.TopIndependent
public import Lemmata.MatmulRank23.Binary.Gain

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {k I A : Type} [Field k] [Fintype I] [Fintype A]

theorem width_sup (C D : Code k I) (s : Finset I) :
    width (C ⊔ D) s ≤ width C s + width D s := by
  unfold width puncture
  rw [Submodule.map_sup]
  have := Submodule.finrank_sup_add_finrank_inf_eq (C.map (restrict k s)) (D.map (restrict k s))
  omega

theorem dual_extra [DecidableEq A] {x y : A → I → k}
    (hd : ∀ i j, x i ⬝ᵥ y j = if i = j then 1 else 0)
    {Q : Code k I} (hq : ∀ i, ∀ q ∈ Q, x i ⬝ᵥ q = 0) :
    finrank k (rows y ⊔ Q : Code k I) = Fintype.card A + finrank k Q := by
  have he : Disjoint (rows y) Q := by
    rw [Submodule.disjoint_def]
    intro w hw hw'
    exact dual_zero hd hw (fun i => hq i _ hw')
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (rows y) Q
  rwa [he.eq_bot, finrank_bot, Nat.add_zero, dual_dim hd] at hh

theorem double_injective (f : Fin 2 → I → F₂) (C : Code F₂ I)
    (h : ∀ x ∈ C, ∀ y ∈ C, f 0 * x = f 1 * y → x = 0 ∧ y = 0) :
    2 * finrank F₂ C ≤ finrank F₂ (rows f * C) := by
  let L := (assemble f).domRestrict (copies (Fin 2) C)
  have he : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    change (∑ i, f i * x.val i) = 0 at hx
    rw [Fin.sum_univ_two] at hx
    have heq : f 0 * x.val 0 = f 1 * x.val 1 := funext (fun j => CharTwo.add_eq_zero.mp (congrFun hx j))
    have hh := h _ (mem_copies.mp x.property 0) _ (mem_copies.mp x.property 1) heq
    apply Subtype.ext
    funext i
    fin_cases i
    · exact hh.1
    · exact hh.2
  have hh := LinearMap.finrank_range_of_inj he
  unfold L at hh
  rw [LinearMap.range_domRestrict,image_assemble,copies_dim,Fintype.card_fin] at hh
  exact hh.ge

end Lemmata.MatmulRank23.Binary.Code
