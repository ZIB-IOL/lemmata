module

public import Lemmata.MatmulRank23.Binary.ZoneSquare

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [DecidableEq I] {n : A → I → F₂}

def support (w : I → F₂) := univ.filter (fun i => w i ≠ 0)

omit [DecidableEq I] in
@[simp] theorem mem_support {w : I → F₂} {i} : i ∈ support w ↔ w i ≠ 0 := by simp [support]

omit [DecidableEq I] in
theorem support_dot (x w : I → F₂) : x ⬝ᵥ w = ∑ i ∈ support w, x i := by
  rw [dotProduct,← sum_subset (subset_univ (support w)) (by
    intro i _ hi
    simp [show w i = 0 by simpa using hi])]
  exact sum_congr rfl fun i hi => by rw [(bits _).resolve_left (mem_support.mp hi),mul_one]

def DistinctOn (n : A → I → F₂) (s : Finset I) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, (∀ l, n l i = n l j) → i = j

theorem no_tiny {s : Finset I} (hn : Covers n) (hd : DistinctOn n s)
    {w : I → F₂} (hw : w ∈ perp (rows n)) (hs : support w ⊆ s)
    (hc : (support w).card ≤ 2) : w = 0 := by
  have he (l) : ∑ i ∈ support w, n l i = 0 := (support_dot _ _).symm.trans (hw _ (row_mem n l))
  by_contra h
  have hp : 0 < (support w).card := card_pos.mpr (by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact ⟨i,mem_support.mpr hi⟩)
  rcases (show (support w).card = 1 ∨ (support w).card = 2 by omega) with hh|hh
  · obtain ⟨i,hi⟩ := card_eq_one.mp hh
    obtain ⟨l,hl⟩ := hn i
    exact hl (by simpa [hi] using he l)
  · obtain ⟨i,j,hij,heq⟩ := card_eq_two.mp hh
    apply hij
    apply hd i (hs (by simp [heq])) j (hs (by simp [heq]))
    intro l
    exact CharTwo.add_eq_zero.mp (by simpa [heq,hij] using he l)

theorem side_width {g : Grid I} {e : I → F₂} {Q : Code F₂ I}
    (hn : Covers n) (hd : DistinctOn n (gridSet g)ᶜ)
    (hc : (gridSet g)ᶜ.card ≤ 2)
    (he : ∀ i ∉ gridSet g, e i = 1) (ho : ∀ w ∈ Q, e * w ∈ perp (rows n)) :
    width Q (gridSet g) = finrank F₂ Q := by
  apply width_exact
  intro w hw hz
  have hh : e * w = w := by
    funext i
    by_cases hi : i ∈ gridSet g
    · simp [hz i hi]
    · simp [he i hi]
  have hs : support w ⊆ (gridSet g)ᶜ :=
    fun i hi => mem_compl.mpr (fun hj => mem_support.mp hi (hz i hj))
  exact no_tiny hn hd (hh ▸ ho _ hw) hs ((card_le_card hs).trans hc)

end Lemmata.MatmulRank23.Binary.Code
