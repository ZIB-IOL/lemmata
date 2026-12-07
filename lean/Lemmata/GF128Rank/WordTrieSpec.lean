module

public import Lemmata.GF128Rank.NativeWords
public import Mathlib.Data.List.Basic

@[expose] public section

namespace Lemmata.GF128Rank

theorem WordTrie.contains_insert {n : ℕ} (T : WordTrie n) (x y : ℕ)
    (hx : x < 2 ^ n) (hy : y < 2 ^ n) :
    (T.insert x).contains y = (y == x || T.contains y) := by
  induction n generalizing x y with
  | zero =>
    have h : y = x := by simp at hx hy; omega
    subst y
    cases T <;> simp [WordTrie.insert, WordTrie.contains]
  | succ n ih =>
    have hx' : x / 2 < 2 ^ n := by rw [Nat.pow_succ] at hx; omega
    have hy' : y / 2 < 2 ^ n := by rw [Nat.pow_succ] at hy; omega
    by_cases hxe : x % 2 = 0 <;> by_cases hye : y % 2 = 0
    all_goals
      have hpar (h : x % 2 = y % 2) : (y / 2 == x / 2) = (y == x) := by
        by_cases he : y = x
        · simp [he]
        · have hd : y / 2 ≠ x / 2 := by omega
          simp [he, hd]
      cases T <;>
        simp only [WordTrie.insert, WordTrie.contains, hxe, hye, ite_true, ite_false, ih _ _ _ hx' hy',
          Bool.or_false]
      all_goals first
        | rw [hpar (by omega)]
        | have he : y ≠ x := by omega
          simp [he]

private theorem WordTrie.contains_foldl {n : ℕ} (xs : List (BitVec n))
    (T : WordTrie n) (y : BitVec n) :
    ((xs.foldl (fun t w => t.insert w.toNat) T).contains y.toNat) = true ↔
      y ∈ xs ∨ T.contains y.toNat = true := by
  induction xs generalizing T with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, WordTrie.contains_insert T x.toNat y.toNat x.toFin.isLt y.toFin.isLt]
    simp only [Bool.or_eq_true, beq_iff_eq, List.mem_cons]
    constructor
    · rintro (h | h | h)
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl (BitVec.eq_of_toNat_eq h))
      · exact Or.inr h
    · rintro ((rfl | h) | h)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)

theorem WordTrie.contains_fromList_iff {n : ℕ} (xs : List (BitVec n)) (y : BitVec n) :
    (WordTrie.fromList xs).contains y.toNat = true ↔ y ∈ xs := by
  rw [WordTrie.fromList, WordTrie.contains_foldl]
  simp [WordTrie.contains]

theorem WordTrie.mem_words {n : ℕ} (T : WordTrie n) (x : ℕ) :
    x ∈ T.words ↔ x < 2 ^ n ∧ T.contains x = true := by
  induction T generalizing x with
  | empty => simp [WordTrie.contains, WordTrie.words]
  | leaf => simp [WordTrie.contains, WordTrie.words, Nat.lt_one_iff]
  | @branch n a b iha ihb =>
    simp only [WordTrie.words, List.mem_append, List.mem_map, iha, ihb, WordTrie.contains,
      Nat.pow_succ]
    constructor
    · rintro (⟨y, ⟨hy, h⟩, rfl⟩ | ⟨y, ⟨hy, h⟩, rfl⟩)
      · have hm : 2 * y % 2 = 0 := by omega
        have hd : 2 * y / 2 = y := by omega
        exact ⟨by omega, by rwa [hm, ite_eq_left rfl, hd]⟩
      · have hm : (2 * y + 1) % 2 = 1 := by omega
        have hd : (2 * y + 1) / 2 = y := by omega
        exact ⟨by omega, by rwa [hm, ite_eq_right (by decide : (1 : ℕ) ≠ 0), hd]⟩
    · rintro ⟨hx, h⟩
      by_cases he : x % 2 = 0
      · exact Or.inl ⟨x / 2, ⟨by omega, by rwa [ite_eq_left he] at h⟩, by omega⟩
      · exact Or.inr ⟨x / 2, ⟨by omega, by rwa [ite_eq_right he] at h⟩, by omega⟩

end Lemmata.GF128Rank
