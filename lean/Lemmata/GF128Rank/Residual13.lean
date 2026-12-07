module

public import Lemmata.GF128Rank.NativeResidualCodes
public import Lemmata.GF128Rank.EdgeConstraints
public import Lemmata.GF128Rank.PackedCodes

@[expose] public section

namespace Lemmata.GF128Rank

/-- The mask enumeration includes every word in its declared width. -/
theorem mem_maskWords {d : ℕ} (a : BitVec d) : a ∈ maskWords d := by
  apply List.mem_map.mpr
  exact ⟨a.toNat, List.mem_range.mpr a.isLt, by simp⟩

private theorem widthFive_le (a : BitVec 5) : (a.setWidth 7).toNat = a.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt]
  exact a.isLt.trans_le (by decide : 2 ^ 5 ≤ 2 ^ 7)

private theorem widthFive_and (a b : BitVec 5) :
    a.setWidth 7 &&& b.setWidth 7 = (a &&& b).setWidth 7 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, widthFive_le, widthFive_le, widthFive_le, BitVec.toNat_and]

/-- The surviving last-label bits are exactly the solutions of both lift
weight bounds for the given outside weight. -/
theorem residualThirdMask_spec (w : BitVec 5 × ℕ) (a b c : BitVec 5) :
    (residualThirdMask w a b).getLsbD c.toNat = true ↔
      let v := labelCount (codeDot w.1 a) (codeDot w.1 b) + (if codeDot w.1 c then 1 else 0)
      4 - w.2 ≤ v ∧ v ≤ w.2 := by
  let v := labelCount (codeDot w.1 a) (codeDot w.1 b)
  have he := evaluatingForms_spec (w.1.setWidth 7) (c.setWidth 7)
  rw [widthFive_le, widthFive_and] at he
  change (evaluatingForms (w.1.setWidth 7)).getLsbD c.toNat = codeDot w.1 c at he
  have hl : c.toNat < 128 := c.isLt.trans_le (by decide : 2 ^ 5 ≤ 128)
  have hz : (0 : BitVec 128).getLsbD c.toNat = false := by
    change (0 : Nat).testBit c.toNat = false
    simp
  by_cases h₀ : 4 - w.2 ≤ v ∧ v ≤ w.2 <;> by_cases h₁ : 4 - w.2 ≤ v + 1 ∧ v + 1 ≤ w.2 <;>
    cases hx : codeDot w.1 c <;>
    simp only [residualThirdMask, ← show v = labelCount (codeDot w.1 a) (codeDot w.1 b) from rfl,
      h₀, h₁, hx, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
      BitVec.getLsbD_not, hl, Bool.true_and, he, hz, Bool.not_false, Bool.not_true, Nat.add_zero,
      true_and, and_true, false_and, and_false]

private theorem mem_residualLabelBits (words : List (BitVec 5 × ℕ)) (a b c : BitVec 5) :
    c ∈ (bitsetIndices 5 (words.foldr (fun w mask => residualThirdMask w a b &&& mask) (~~~0)).toNat).map
      (BitVec.ofNat 5) ↔ ∀ w ∈ words, (residualThirdMask w a b).getLsbD c.toNat = true := by
  have hb : c.toNat < 128 := c.isLt.trans_le (by decide : 2 ^ 5 ≤ 128)
  have hz : (0 : BitVec 128).getLsbD c.toNat = false := by
    change (0 : Nat).testBit c.toNat = false
    simp
  let word := words.foldr (fun w mask => residualThirdMask w a b &&& mask) (~~~0)
  have he : c ∈ (bitsetIndices 5 word.toNat).map (BitVec.ofNat 5) ↔ word.getLsbD c.toNat = true := by
    simp only [List.mem_map, mem_bitsetIndices]
    constructor
    · rintro ⟨i, ⟨hi, hbit⟩, rfl⟩
      change word.toNat.testBit (i % 32) = true
      rwa [Nat.mod_eq_of_lt (show i < 32 from hi)]
    · intro h
      exact ⟨c.toNat, ⟨c.isLt, h⟩, by simp⟩
  rw [he]
  change (words.foldr (fun w mask => residualThirdMask w a b &&& mask) (~~~0)).getLsbD c.toNat = true ↔ _
  clear he word
  induction words with
  | nil => simp only [List.foldr_nil, BitVec.getLsbD_not, hb, decide_true, hz, Bool.not_false,
      Bool.true_and, List.not_mem_nil, false_implies, implies_true]
  | cons w ws ih => simp only [List.foldr_cons, BitVec.getLsbD_and, Bool.and_eq_true,
      ih, List.forall_mem_cons]

/-- Exact coverage of the sorted final labels of each pair prefix. -/
theorem remainingResidualLabels_iff (weights : List (BitVec 5 × ℕ)) (a b c : BitVec 5) :
    c ∈ remainingResidualLabels weights a b ↔
      b.toNat ≤ c.toNat ∧ ∀ w ∈ weights, w.1 ≠ 0 → w.2 < 4 →
        let v := labelCount (codeDot w.1 a) (codeDot w.1 b) + (if codeDot w.1 c then 1 else 0)
        4 - w.2 ≤ v ∧ v ≤ w.2 := by
  simp only [remainingResidualLabels, List.mem_filter, decide_eq_true_eq,
    mem_residualLabelBits, List.mem_filter, Bool.and_eq_true, bne_iff_ne, residualThirdMask_spec]
  constructor
  · rintro ⟨h, hle⟩
    exact ⟨hle, fun w hw hn ht => h w ⟨hw, hn, ht⟩⟩
  · rintro ⟨hle, h⟩
    exact ⟨fun w hw => h w hw.1 hw.2.1 hw.2.2, hle⟩

private theorem tightKeys_bit (tight : List (BitVec 6)) (init : BitVec 64) (x : BitVec 6) :
    (tight.foldl (fun w a => w ||| ((1 : BitVec 64) <<< a.toNat)) init).getLsbD x.toNat = true ↔
      init.getLsbD x.toNat = true ∨ x ∈ tight := by
  induction tight generalizing init with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons, ih, BitVec.getLsbD_or, Bool.or_eq_true, List.mem_cons, or_assoc]
    have hb : (((1 : BitVec 64) <<< a.toNat).getLsbD x.toNat = true) ↔ x = a := by
      have hx : x.toNat < 64 := x.isLt
      have hone (i : ℕ) : (1 : BitVec 64).getLsbD i = decide (i = 0) := by
        change (1#64).getLsbD i = _
        rw [BitVec.getLsbD_one]
        rfl
      simp only [BitVec.getLsbD_shiftLeft, hx, decide_true, Bool.true_and, hone,
        Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      constructor
      · rintro ⟨h, h'⟩
        exact BitVec.eq_of_toNat_eq (by omega)
      · rintro rfl
        exact ⟨Nat.lt_irrefl _, Nat.sub_self _⟩
    rw [hb]

theorem containsTightLine_iff (tight : List (BitVec 6)) :
    containsTightLine tight = true ↔ ∃ a ∈ tight, ∃ b ∈ tight, a.toNat < b.toNat ∧ a ^^^ b ∈ tight := by
  have hz (x : BitVec 6) : (0 : BitVec 64).getLsbD x.toNat = false := by
    change (0 : Nat).testBit x.toNat = false
    simp
  simp only [containsTightLine, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    tightKeys_bit, hz, Bool.false_eq_true, false_or]

/-- The retained residuals are exactly the sorted, weight-compatible lifts
with no tight line. -/
theorem mem_retainedResidual13_iff (tail : Fin 5 → BitVec 4) (a b c : BitVec 5) :
    (b, c) ∈ retainedResidual13 tail a ↔
      a.toNat ≤ b.toNat ∧ c ∈ remainingResidualLabels (residualNineWeights tail) a b ∧
      containsTightLine (tightLiftWords (residualNineWeights tail) a b c) = false := by
  constructor
  · intro hm
    obtain ⟨b', _, h⟩ := List.mem_flatMap.mp hm
    split at h
    · rename_i hle
      obtain ⟨c', hc, hh⟩ := List.mem_filterMap.mp h
      split at hh
      · contradiction
      · rename_i hf
        have he := Option.some.inj hh
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨hle, hc, Bool.eq_false_iff.mpr hf⟩
    · contradiction
  · rintro ⟨hle, hc, hf⟩
    apply List.mem_flatMap.mpr
    refine ⟨b, mem_maskWords b, ?_⟩
    rw [ite_eq_left hle]
    apply List.mem_filterMap.mpr
    exact ⟨c, hc, by simp only [hf, Bool.false_eq_true, ↓reduceIte]⟩

/-- A checked shard lists all retained candidates with that first label. -/
theorem checkResidual13Shard_covers (tail : Fin 5 → BitVec 4) (a : BitVec 5)
    (rows : List (BitVec 5 × BitVec 5)) (h : checkResidual13Shard tail a rows = true) :
    ∀ b c, a.toNat ≤ b.toNat → c ∈ remainingResidualLabels (residualNineWeights tail) a b →
      containsTightLine (tightLiftWords (residualNineWeights tail) a b c) = false → (b, c) ∈ rows := by
  have hh : retainedResidual13 tail a = rows := beq_iff_eq.mp h
  intro b c hab hc ht
  rw [← hh]
  exact (mem_retainedResidual13_iff _ _ _ _).mpr ⟨hab, hc, ht⟩

end Lemmata.GF128Rank
