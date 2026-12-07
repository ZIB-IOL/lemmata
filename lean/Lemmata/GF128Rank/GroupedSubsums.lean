module

public import Lemmata.GF128Rank.RankOneCensus
public import Lemmata.GF128Rank.WordTrieSpec
public import Lemmata.GF128Rank.GroupedSubsumsCompute

@[expose] public section

namespace Lemmata.GF128Rank

open Submodule

theorem mem_spanWords_append {n : ℕ} (u v : List (BitVec n)) (w : BitVec n) :
    w ∈ spanWords (u ++ v) ↔ ∃ a ∈ spanWords u, ∃ b ∈ spanWords v, a ^^^ b = w := by
  induction u generalizing w with
  | nil => simp [spanWords]
  | cons c u ih =>
    simp only [List.cons_append, spanWords, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (⟨a, ha, b, hb, rfl⟩ | ⟨z, ⟨a, ha, b, hb, rfl⟩, rfl⟩)
      · exact ⟨a, Or.inl ha, b, hb, rfl⟩
      · exact ⟨c ^^^ a, Or.inr ⟨a, ha, rfl⟩, b, hb, BitVec.xor_assoc _ _ _⟩
    · rintro ⟨a, ha | ⟨y, hy, rfl⟩, b, hb, rfl⟩
      · exact Or.inl ⟨a, ha, b, hb, rfl⟩
      · exact Or.inr ⟨y ^^^ b, ⟨y, hy, b, hb, rfl⟩, (BitVec.xor_assoc _ _ _).symm⟩

/-- A grouped union of subsums is exact for all combinations of local
splittings. It introduces no combinations within a group. -/
theorem mem_groupedSubsums {n : ℕ} (groups : List (List (List (BitVec n)))) (w : BitVec n) :
    w ∈ xorChoices (groups.map (fun xs => xs.flatMap spanWords)) ↔
      ∃ (parts : List (List (BitVec n))), parts ∈ chooseSplittings groups ∧
        w ∈ spanWords parts.flatten := by
  induction groups generalizing w with
  | nil => simp [xorChoices, chooseSplittings, spanWords]
  | cons g gs ih =>
    simp only [List.map_cons, xorChoices, chooseSplittings, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨a, ⟨part, hp, ha⟩, b, hb, rfl⟩
      obtain ⟨parts, hparts, hspan⟩ := (ih b).mp hb
      refine ⟨part :: parts, ⟨part, hp, parts, hparts, rfl⟩, ?_⟩
      exact (mem_spanWords_append _ _ _).mpr ⟨a, ha, b, hspan, rfl⟩
    · rintro ⟨parts, ⟨part, hp, rest, hr, rfl⟩, hw⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := (mem_spanWords_append part rest.flatten w).mp hw
      exact ⟨a, ⟨part, hp, ha⟩, b, (ih b).mpr ⟨rest, hr, hb⟩, rfl⟩

theorem noGroupedSumHit_iff {n : ℕ} (targets left right : List (BitVec n)) :
    noGroupedSumHit targets left right = true ↔
      ∀ t ∈ targets, ∀ l ∈ left, ∀ r ∈ right, l ^^^ r ≠ t := by
  simp only [noGroupedSumHit, List.all_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
  constructor
  · intro h t ht l hl r hr he
    apply h t ht l hl
    have hh : t ^^^ l = r := by
      rw [← he, BitVec.xor_comm l r, BitVec.xor_assoc, BitVec.xor_self]
      simp
    rw [hh]
    exact (WordTrie.contains_fromList_iff _ _).mpr hr
  · intro h t ht l hl hr
    apply h t ht l hl _ ((WordTrie.contains_fromList_iff _ _).mp hr)
    rw [BitVec.xor_comm t l, ← BitVec.xor_assoc, BitVec.xor_self]
    simp

/-- A complement for the larger span modulo the relaxation also suffices
for a true seed, if the relaxation introduces no new slice directions. -/
theorem same_sum_of_relaxed_complement {U L D : Submodule F₂ Operator}
    (hD : D ≤ sliceSpace) (hspan : L ⊔ D = L ⊔ sliceSpace)
    (hI : L ⊓ sliceSpace ≤ U) : U ⊔ D = U ⊔ sliceSpace := by
  apply le_antisymm (sup_le_sup_left hD U)
  apply sup_le le_sup_left
  intro v hv
  have hh : v ∈ L ⊔ D := hspan.symm ▸ (mem_sup_right hv : v ∈ L ⊔ sliceSpace)
  obtain ⟨l, hl, d, hd, he⟩ := Submodule.mem_sup.mp hh
  have hlV : l ∈ sliceSpace := by
    rw [← add_sub_cancel_right l d, he]
    exact sliceSpace.sub_mem hv (hD hd)
  exact he ▸ (U ⊔ D).add_mem (mem_sup_left (hI ⟨hl, hlV⟩)) (mem_sup_right hd)

end Lemmata.GF128Rank
