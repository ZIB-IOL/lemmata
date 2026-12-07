module

public import Lemmata.GF128Rank.KernelFormsCompute
public import Lemmata.GF128Rank.RankOneCensus

@[expose] public section

namespace Lemmata.GF128Rank

theorem mem_taggedXors_cons (a p : TaggedWord) (xs : List TaggedWord) :
    p ∈ taggedXors (a :: xs) ↔ p ∈ taggedXors xs ∨ ∃ q ∈ taggedXors xs, xorTagged a q = p := by
  simp only [taggedXors, List.mem_append, List.mem_map, xorTagged]

private theorem xorTagged_zero_left (x : TaggedWord) : xorTagged (0, 0) x = x := by
  ext <;> simp [xorTagged]

private theorem eliminateTagged_zero (a : TaggedWord) (i : Nat) :
    eliminateTagged a i (0, 0) = (0, 0) := by
  simp [eliminateTagged]

private theorem eliminateTagged_xor (a : TaggedWord) (i : Nat) (x y : TaggedWord) :
    eliminateTagged a i (xorTagged x y) =
      xorTagged (eliminateTagged a i x) (eliminateTagged a i y) := by
  have swap {n : ℕ} (a b c : BitVec n) :
      a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
    rw [← BitVec.xor_assoc, BitVec.xor_comm a b, BitVec.xor_assoc]
  have cancel {n : ℕ} (a b c : BitVec n) :
      (a ^^^ b) ^^^ (a ^^^ c) = b ^^^ c := by
    rw [BitVec.xor_assoc, ← swap a b c, ← BitVec.xor_assoc,
      BitVec.xor_self]
    simp
  cases hx : x.1.getLsbD i <;> cases hy : y.1.getLsbD i <;>
    simp only [eliminateTagged, xorTagged, BitVec.getLsbD_xor, hx, hy,
      Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ite_false, ite_true]
  · exact Prod.ext (swap _ _ _) (swap _ _ _)
  · exact Prod.ext (BitVec.xor_assoc _ _ _).symm (BitVec.xor_assoc _ _ _).symm
  · exact Prod.ext (cancel _ _ _).symm (cancel _ _ _).symm

private theorem taggedXors_eliminate (a : TaggedWord) (i : Nat) (xs : List TaggedWord) :
    taggedXors (xs.map (eliminateTagged a i)) = (taggedXors xs).map (eliminateTagged a i) := by
  induction xs with
  | nil =>
    change [(0, 0)] = [eliminateTagged a i (0, 0)]
    rw [eliminateTagged_zero]
  | cons p xs ih =>
    rw [List.map_cons]
    change (taggedXors (xs.map (eliminateTagged a i))) ++
      (taggedXors (xs.map (eliminateTagged a i))).map (xorTagged (eliminateTagged a i p)) =
      ((taggedXors xs) ++ (taggedXors xs).map (xorTagged p)).map (eliminateTagged a i)
    simp [ih, List.map_map, Function.comp_def, eliminateTagged_xor]

private theorem eliminateTagged_pivot (a : TaggedWord) (i : Nat)
    (hi : a.1.getLsbD i = true) : eliminateTagged a i a = (0, 0) := by
  simp [eliminateTagged, hi, xorTagged]

private theorem kernel_eliminateTagged_iff (a : TaggedWord) (i : Nat)
    (hi : a.1.getLsbD i = true) (b : BitVec 7) (xs : List TaggedWord) :
    (0, b) ∈ taggedXors (xs.map (eliminateTagged a i)) ↔ (0, b) ∈ taggedXors (a :: xs) := by
  rw [taggedXors_eliminate, List.mem_map, mem_taggedXors_cons]
  constructor
  · rintro ⟨q, hq, he⟩
    cases hqbit : q.1.getLsbD i
    · have hq' : q = (0, b) := by
        simpa only [eliminateTagged, hqbit, Bool.false_eq_true, ite_false] using he
      exact Or.inl (hq' ▸ hq)
    · exact Or.inr ⟨q, hq, by simpa only [eliminateTagged, hqbit, ite_true] using he⟩
  · have hh : eliminateTagged a i (0, b) = (0, b) := by simp [eliminateTagged]
    rintro (hb | ⟨q, hq, he⟩)
    · exact ⟨(0, b), hb, hh⟩
    · refine ⟨q, hq, ?_⟩
      have hp := congrArg (eliminateTagged a i) he
      rwa [eliminateTagged_xor, eliminateTagged_pivot _ _ hi, xorTagged_zero_left, hh] at hp

/-- The elimination lists exactly the tags whose projected words are zero. -/
theorem mem_kernelFormTags (fuel : Nat) (xs : List TaggedWord) (b : BitVec 7) :
    b ∈ kernelFormTags fuel xs ↔ (0, b) ∈ taggedXors xs := by
  induction fuel generalizing xs b with
  | zero =>
    simp only [kernelFormTags, List.mem_filterMap, beq_iff_eq]
    constructor
    · rintro ⟨⟨p, q⟩, hp, he⟩
      split at he
      · have : q = b := Option.some.inj he
        obtain rfl : p = 0 := by assumption
        subst q
        exact hp
      · contradiction
    · exact fun h => ⟨(0, b), h, by simp⟩
  | succ fuel ih =>
    cases xs with
    | nil => simp [kernelFormTags, taggedXors]
    | cons a xs =>
      unfold kernelFormTags
      split
      · rename_i ha
        have ha : a.1 = 0 := beq_iff_eq.mp ha
        simp only [List.mem_append, List.mem_map, ih, mem_taggedXors_cons]
        refine or_congr_right ?_
        constructor
        · rintro ⟨q, hq, rfl⟩
          exact ⟨(0, q), hq, by simp [xorTagged, ha]⟩
        · rintro ⟨⟨p, q⟩, hq, h⟩
          have hz : p = 0 := by simpa [xorTagged, ha] using congrArg Prod.fst h
          subst p
          exact ⟨q, hq, congrArg Prod.snd h⟩
      · rename_i hi
        have ha : a.1.toNat ≠ 0 := fun h => hi (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq h))
        have hbit : a.1.getLsbD a.1.toNat.log2 = true := Nat.testBit_log2 ha
        exact (ih _ _).trans (kernel_eliminateTagged_iff a a.1.toNat.log2 hbit b xs)

theorem mem_exteriorAtomsFastAt_iff (small large : List (Pivot 49)) (a : BitVec 7) (w : BitVec 49) :
    w ∈ exteriorAtomsFastAt small large a ↔ w ∈ exteriorAtomsAt small large a := by
  simp only [exteriorAtomsFastAt, exteriorAtomsAt, List.mem_filterMap, mem_kernelFormTags,
    beq_iff_eq]
  constructor
  · rintro ⟨b, hb, hw⟩
    exact ⟨(0, b), hb, by simpa using hw⟩
  · rintro ⟨⟨p, q⟩, hp, hw⟩
    split at hw
    · obtain rfl : p = 0 := by assumption
      exact ⟨q, hp, hw⟩
    · contradiction

/-- The faster per-column kernel enumeration gives the same exact census. -/
theorem mem_rankOneCensusFast (small large : List (BitVec 49)) (w : BitVec 49) :
    w ∈ rankOneCensusFast small large ↔
      IsRankOne (packedOperator w) ∧ packedOperator w ∈ packedSpan large ∧
        packedOperator w ∉ packedSpan small := by
  rw [← mem_rankOneCensus]
  simp only [rankOneCensusFast, rankOneCensus, List.mem_flatMap, mem_exteriorAtomsFastAt_iff]

end Lemmata.GF128Rank
