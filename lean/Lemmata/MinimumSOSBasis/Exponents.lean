module

public import Lemmata.MinimumSOSBasis.Basic

@[expose] public section

open Finset Finsupp
open scoped BigOperators Matrix

noncomputable section
namespace Lemmata.MinimumSOSBasis

variable {n : ℕ}

lemma single_inj (k : ℕ) (hk : k ≠ 0) {i j : Fin n} :
    Finsupp.single i k = Finsupp.single j k ↔ i = j := by
  simp [Finsupp.single_eq_single_iff, hk]

lemma pair_inj (k : ℕ) (hk : 0 < k) (p q : Pair n) :
    Finsupp.single p.val.1 k + Finsupp.single p.val.2 k =
      Finsupp.single q.val.1 k + Finsupp.single q.val.2 k ↔ p = q := by
  constructor
  · intro h
    have h₁ := DFunLike.congr_fun h p.val.1
    have h₂ := DFunLike.congr_fun h p.val.2
    have hp := p.property
    have hq := q.property
    simp only [Finsupp.add_apply, Finsupp.single_apply] at h₁ h₂
    split_ifs at h₁ h₂ <;> try omega
    all_goals
      apply Subtype.ext
      apply Prod.ext <;> omega
  · rintro rfl; rfl

lemma square_injective : Function.Injective (@square n) := by
  intro i j h
  exact (single_inj 2 (by decide)).mp (congrArg Subtype.val h)

lemma mixed_injective : Function.Injective (fun p : Pair n => mixed p.val.1 p.val.2) := by
  intro p q h
  exact (pair_inj 1 (by decide) p q).mp (congrArg Subtype.val h)

lemma square_ne_mixed (i : Fin n) (p : Pair n) : square i ≠ mixed p.val.1 p.val.2 := by
  intro h
  have hp := p.property.ne'
  have he := DFunLike.congr_fun (congrArg Subtype.val h) p.val.1
  simp only [square, mixed, Finsupp.add_apply, Finsupp.single_apply] at he
  split_ifs at he; omega

lemma single_decompose {a b : Exponent n} {i : Fin n} {k : ℕ}
    (h : a + b = Finsupp.single i k) :
    a = Finsupp.single i (a i) ∧ b = Finsupp.single i (b i) := by
  constructor <;> ext j <;> by_cases hij : i = j
  · subst j; simp
  · have hj := DFunLike.congr_fun h j
    simp [hij] at hj
    simp [hij, hj.1]
  · subst j; simp
  · have hj := DFunLike.congr_fun h j
    simp [hij] at hj
    simp [hij, hj.2]

lemma pair_decompose {a b : Exponent n} {i j : Fin n} {k : ℕ}
    (h : a + b = Finsupp.single i k + Finsupp.single j k) (hij : i ≠ j) :
    a = Finsupp.single i (a i) + Finsupp.single j (a j) ∧
    b = Finsupp.single i (b i) + Finsupp.single j (b j) := by
  constructor <;> ext l <;> by_cases hi : i = l <;> by_cases hj : j = l
  all_goals try { subst l; simp_all }
  all_goals
    have hl := DFunLike.congr_fun h l
    simp [hi, hj] at hl
    simp [hi, hj, hl.1, hl.2]

/-- The only degree-two collision yielding `xᵢ⁴`. -/
theorem fourth_collision (a b : Basis n) (i : Fin n) :
    a.val + b.val = Finsupp.single i 4 ↔ a = square i ∧ b = square i := by
  constructor
  · intro h
    obtain ⟨ha, hb⟩ := single_decompose h
    have da := a.property
    have db := b.property
    rw [ha] at da
    rw [hb] at db
    simp only [Finsupp.degree_single] at da db
    have hi := DFunLike.congr_fun h i
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hi
    have hai : a.val i = 2 := by omega
    have hbi : b.val i = 2 := by omega
    constructor <;> apply Subtype.ext
    · simpa [square, hai] using ha
    · simpa [square, hbi] using hb
  · rintro ⟨rfl, rfl⟩
    simp [square, ← Finsupp.single_add]

/-- Exhaustive ordered collisions for `xᵢ²xⱼ²`. -/
theorem pair_collision (a b : Basis n) (p : Pair n) :
    a.val + b.val = Finsupp.single p.val.1 2 + Finsupp.single p.val.2 2 ↔
      (a = square p.val.1 ∧ b = square p.val.2) ∨
      (a = square p.val.2 ∧ b = square p.val.1) ∨
      (a = mixed p.val.1 p.val.2 ∧ b = mixed p.val.1 p.val.2) := by
  let i := p.val.1
  let j := p.val.2
  have hij : i ≠ j := p.property.ne
  constructor
  · intro h
    change a.val + b.val = Finsupp.single i 2 + Finsupp.single j 2 at h
    obtain ⟨ha, hb⟩ := pair_decompose h hij
    have da := a.property
    have db := b.property
    rw [ha] at da
    rw [hb] at db
    simp only [map_add, Finsupp.degree_single] at da db
    have hi := DFunLike.congr_fun h i
    have hj := DFunLike.congr_fun h j
    simp [hij, hij.symm] at hi hj
    have hai : a.val i ≤ 2 := by omega
    interval_cases h_ai : a.val i
    · right; left
      have h_aj : a.val j = 2 := by omega
      have h_bi : b.val i = 2 := by omega
      have h_bj : b.val j = 0 := by omega
      constructor <;> apply Subtype.ext
      · simpa [square, h_ai, h_aj] using ha
      · simpa [square, h_bi, h_bj] using hb
    · right; right
      have h_aj : a.val j = 1 := by omega
      have h_bi : b.val i = 1 := by omega
      have h_bj : b.val j = 1 := by omega
      constructor <;> apply Subtype.ext
      · simpa [mixed, h_ai, h_aj] using ha
      · simpa [mixed, h_bi, h_bj] using hb
    · left
      have h_aj : a.val j = 0 := by omega
      have h_bi : b.val i = 0 := by omega
      have h_bj : b.val j = 2 := by omega
      constructor <;> apply Subtype.ext
      · simpa [square, h_ai, h_aj] using ha
      · simpa [square, h_bi, h_bj] using hb
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact add_comm _ _
    · simp [mixed, ← Finsupp.single_add, add_add_add_comm]

end Lemmata.MinimumSOSBasis
