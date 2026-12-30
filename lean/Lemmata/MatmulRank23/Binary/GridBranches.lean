module

public import Lemmata.MatmulRank23.Binary.GridSection

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A B : Type} [Fintype I] [DecidableEq I] {g : Grid I} {b : PlaneRows F₂ I}
    {n : A → I → F₂} {q : B → I → F₂} {u : ShortIndex → A}

theorem split_slide [Fintype B] {t : Ext} (ht : Regular t)
    (h : ∀ i, Preserves (rows (extend ∘ q)) (slide g t i)) : SplitBy g (rows q) := by
  classical
  intro x w hw
  let y (i : Fin 2) := inc (x 0 i) + t * inc (x 1 i)
  have he : patch g x = univ.filter (fun j => (fun i => slide g t i j) = y) := by
    ext j
    simp only [patch,mem_filter,mem_univ,true_and]
    constructor
    · intro he
      subst x
      rfl
    · intro he
      funext r i
      have hh : inc (g 0 i j + x 0 i) + t * inc (g 1 i j + x 1 i) = 0 := by
        rw [map_add,map_add,mul_add,add_add_add_comm]
        exact CharTwo.add_eq_zero.mpr (congrFun he i)
      have := ht.separate hh
      fin_cases r
      · exact CharTwo.add_eq_zero.mp this.1
      · exact CharTwo.add_eq_zero.mp this.2
  apply descend
  rw [extend_mask,he]
  exact Preserves.level h y _ (extend_mem hw)

def GridRigid (g : Grid I) (b : PlaneRows F₂ I) (n : A → I → F₂) (q : B → I → F₂) (t : Ext) :=
  Rigid (slide g t) (extend ∘ b 0) (rows (extend ∘ n)) (rows (turn b t) ⊔ rows (extend ∘ q))

variable [Fintype A] [Fintype B] (h : Square g b n q u) (hg : NonzeroGrid g)

include h hg

omit [DecidableEq I] in
theorem Square.cost : finrank F₂ (rows n) + 5 + finrank F₂ (rows q) ≤ Fintype.card I := by
  obtain ⟨t,ht⟩ := regular_exists
  have hh := (h.section_at t).cost (hg.covers ht)
  rwa [extend_dim,extend_dim] at hh

theorem Square.rigid (he : finrank F₂ (rows n) + 5 + finrank F₂ (rows q) = Fintype.card I)
    (hn : ¬SplitBy g (rows q)) {t : Ext} (ht : Regular t) : GridRigid g b n q t := by
  rcases (h.section_at t).branches (h.pair_at ht) (hg.covers ht)
      (by rwa [extend_dim,extend_dim]) with hs|hr
  · exact absurd (split_slide ht hs) hn
  · exact hr

end Lemmata.MatmulRank23.Binary.Code
