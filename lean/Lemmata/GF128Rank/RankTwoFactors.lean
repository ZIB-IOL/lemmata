module

public import Lemmata.GF128Rank.FibreIncidence
public import Lemmata.GF128Rank.BinaryRank
public import Mathlib.Data.Fin.VecNotation
public import Lemmata.GF128Rank.SpanEnumeration

/-! IncidenceCheck -/

@[expose] public section

namespace Lemmata.GF128Rank

open Module Submodule

/-- The incidence checker tests exactly a uniqueness condition and a batch of
three-row rank tests. All occurrence counts are immaterial. -/
theorem checkIncidences_iff {n m : ℕ} (entries : List (BitVec n × BitVec m)) :
    checkIncidences entries = true ↔
      (∀ a ∈ entries, ∀ b ∈ entries, a.1 = b.1 → a.2 = b.2) ∧
      (∀ a ∈ entries, ∀ b ∈ entries, ∀ c ∈ entries, a.1 ^^^ b.1 = c.1 →
        finrank F₂ (rowSpan [a.2, b.2, c.2]) ≤ 2) := by
  classical
  have check_if (p : Prop) [Decidable p] (x : Bool) :
      (if p then x else true) = true ↔ (p → x = true) := by
    by_cases h : p <;> simp [h]
  simp only [checkIncidences, List.all_eq_true, Bool.and_eq_true, check_if, beq_iff_eq,
    packedRankLETwo_iff]
  constructor
  · intro h
    exact ⟨fun a ha b hb => (h a ha b hb).1, fun a ha b hb => (h a ha b hb).2⟩
  · rintro ⟨hu, hl⟩ a ha b hb
    exact ⟨hu a ha b hb, hl a ha b hb⟩

private theorem list_rank_two_excludes_three {m : ℕ} (d : Fin 3 → BitVec m)
    (h : finrank F₂ (rowSpan [d 0, d 1, d 2]) ≤ 2) :
    ¬ LinearIndependent F₂ (rowVector ∘ d) := by
  intro hi
  have he : rowSpan [d 0, d 1, d 2] = span F₂ (Set.range (rowVector ∘ d)) := by
    unfold rowSpan
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
      Set.mem_range, Function.comp_apply]
    constructor
    · rintro ⟨y, rfl | rfl | rfl, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨d j, by fin_cases j <;> simp, rfl⟩
  rw [he, finrank_span_eq_card hi, Fintype.card_fin] at h
  omega

/-- Transfer a checked packed incidence list through additive quotient
encodings. Coverage is a separate hypothesis about the rank-two search. -/
theorem pairFibreConditions_of_packed_incidence (B : Fin 14 → Operator) {n m : ℕ}
    (dir : (Operator ⧸ SumWithSlices B) →ₗ[F₂] (Fin n → F₂))
    (tag : (Operator ⧸ RestrictedSpan B) →ₗ[F₂] (Fin m → F₂))
    (tag_inj : Function.Injective tag)
    (entries : List (BitVec n × BitVec m))
    (cover : ∀ p ∈ fibreIncidence B, ∃ e ∈ entries,
      rowVector e.1 = dir p.1 ∧ rowVector e.2 = tag p.2)
    (hzero : ∀ A, IsRankOne A → A ∈ SumWithSlices B → A ∈ RestrictedSpan B)
    (hcheck : checkIncidences entries = true) :
    PairFibreConditions B := by
  let L : Set ((Operator ⧸ SumWithSlices B) × (Operator ⧸ RestrictedSpan B)) :=
    {p | ∃ e ∈ entries, rowVector e.1 = dir p.1 ∧ rowVector e.2 = tag p.2}
  obtain ⟨hu, hl⟩ := (checkIncidences_iff entries).mp hcheck
  apply pairFibreConditions_of_incidence B L cover hzero
  · intro q a b ha hb
    rcases ha with ⟨e, he, heq, hea⟩
    rcases hb with ⟨f, hf, hfq, hfb⟩
    have hh := hu e he f hf (rowVector_injective (heq.trans hfq.symm))
    exact tag_inj (hea.symm.trans ((congrArg rowVector hh).trans hfb))
  · intro q r hq hr hqr d hd hind
    choose e he heu using hd
    have hdir (i) : rowVector (e i).1 = dir (linePoints q r i) := (heu i).1
    have htag (i) : rowVector (e i).2 = tag (d i) := (heu i).2
    have hline : (e 0).1 ^^^ (e 1).1 = (e 2).1 := by
      apply rowVector_injective
      rw [rowVector_xor, hdir, hdir, hdir]
      simp [linePoints]
    have hh := hl (e 0) (he 0) (e 1) (he 1) (e 2) (he 2) hline
    have hi : LinearIndependent F₂ (rowVector ∘ (fun j => (e j).2)) := by
      have hh : rowVector ∘ (fun j => (e j).2) = tag ∘ d := funext htag
      rw [hh]
      exact hind.map' tag (LinearMap.ker_eq_bot.mpr tag_inj)
    exact list_rank_two_excludes_three (fun j => (e j).2) hh hi

end Lemmata.GF128Rank

end

/-! PackedIncidenceProof -/

@[expose] public section

namespace Lemmata.GF128Rank

open Module Submodule

theorem packedSpan_restriction (seed : Fin 14 → BitVec 49) :
    packedSpan (List.ofFn seed) = RestrictedSpan (packedOperator ∘ seed) :=
  packedSpan_ofFn seed

theorem packedSpan_addPackedSlices (seed : Fin 14 → BitVec 49) :
    packedSpan (addPackedSlices (List.ofFn seed)) = SumWithSlices (packedOperator ∘ seed) := by
  rw [addPackedSlices, packedSpan_append, packedSpan_restriction, packedSpan_slices]
  rfl

theorem packedSpan_finrank_echelon (xs : List (BitVec 49)) :
    finrank F₂ (packedSpan xs) = (buildEchelon xs).length := by
  rw [packedSpan_finrank, ← (buildEchelon_spec xs).2]
  exact finrank_echelon_span _ (buildEchelon_spec xs).1

theorem packedSeed_intersection (seed : Fin 14 → BitVec 49)
    (hU : (buildEchelon (List.ofFn seed)).length = 14)
    (hS : (buildEchelon (addPackedSlices (List.ofFn seed))).length = 18) :
    finrank F₂ (RestrictedSpan (packedOperator ∘ seed) ⊓ sliceSpace :
      Submodule F₂ Operator) = 3 := by
  let B := packedOperator ∘ seed
  have hh := finrank_sup_add_finrank_inf_eq (RestrictedSpan B) sliceSpace
  change finrank F₂ (SumWithSlices B) + _ = _ at hh
  rw [← packedSpan_addPackedSlices, ← packedSpan_restriction, packedSpan_finrank_echelon,
    packedSpan_finrank_echelon, hU, hS, finrank_sliceSpace] at hh
  rw [packedSpan_restriction] at hh
  exact Nat.add_left_cancel (show 18 +
    finrank F₂ (RestrictedSpan (packedOperator ∘ seed) ⊓ sliceSpace :
      Submodule F₂ Operator) = 18 + 3 from hh)

/-- Transport the packed encoding along an equality of operator subspaces. -/
noncomputable def encodeByPackedSpan (xs : List (BitVec 49)) (S : Submodule F₂ Operator)
    (h : packedSpan xs = S) : (Operator ⧸ S) →ₗ[F₂] (Fin 49 → F₂) := by
  subst S
  exact packedQuotientEncoding xs

theorem encodeByPackedSpan_injective (xs : List (BitVec 49)) (S : Submodule F₂ Operator)
    (h : packedSpan xs = S) :
    Function.Injective (encodeByPackedSpan xs S h) := by
  subst S
  exact packedQuotientEncoding_injective xs

theorem encodeByPackedSpan_mkQ (xs : List (BitVec 49)) (S : Submodule F₂ Operator)
    (h : packedSpan xs = S) (w : BitVec 49) :
    encodeByPackedSpan xs S h (S.mkQ (packedOperator w)) =
      rowVector (reduceEchelon (buildEchelon xs) w) := by
  subst S
  exact packedQuotientEncoding_apply xs w

/-- The remaining finite obligations for one packed seed. The zero-fibre
certificate must exclude rank-one external words, and the incidence list
must cover all factorizations of the external rank-at-most-two words. -/
theorem packedSeed_pairFibreConditions (seed : Fin 14 → BitVec 49)
    (entries : List (BitVec 49 × BitVec 49))
    (hzero : ∀ w ∈ externalLowRank (List.ofFn seed) (addPackedSlices (List.ofFn seed)),
      1 < (matrixOfPacked (m := 7) (n := 7) w).rank)
    (hcover : ∀ a b c d : BitVec 7,
      packedAtom a b ^^^ packedAtom c d ∈
        externalLowRank (List.ofFn seed) (addPackedSlices (List.ofFn seed)) →
      packedPairEntry (List.ofFn seed) (packedAtom a b) (packedAtom c d) ∈ entries)
    (hcheck : checkIncidences entries = true) :
    PairFibreConditions (packedOperator ∘ seed) := by
  let B := packedOperator ∘ seed
  let xs := List.ofFn seed
  let ys := addPackedSlices xs
  let dir := encodeByPackedSpan ys (SumWithSlices B) (packedSpan_addPackedSlices seed)
  let tag := encodeByPackedSpan xs (RestrictedSpan B) (packedSpan_restriction seed)
  apply pairFibreConditions_of_packed_incidence B dir tag
    (encodeByPackedSpan_injective _ _ _) entries _ _ hcheck
  · intro p hp
    obtain ⟨A, C, ha, hc, hS, hU, hq, ht⟩ := hp
    obtain ⟨a, b, rfl⟩ := (rankOne_iff_packedAtom A).mp ha
    obtain ⟨c, d, rfl⟩ := (rankOne_iff_packedAtom C).mp hc
    let x := packedAtom a b
    let y := packedAtom c d
    have hr := rankOne_add_rankOne_le_two ha hc
    have hm : x ^^^ y ∈ externalLowRank xs ys := by
      apply (mem_externalLowRank xs ys _).mpr
      rw [packedOperator_xor, packedSpan_addPackedSlices, packedSpan_restriction]
      exact ⟨hS, hU, hr⟩
    refine ⟨packedPairEntry xs x y, hcover a b c d hm, ?_, ?_⟩
    · rw [hq]
      exact (encodeByPackedSpan_mkQ ys _ _ x).symm
    · rw [ht, ← packedOperator_xor]
      exact (encodeByPackedSpan_mkQ xs _ _ (x ^^^ y)).symm
  · intro A ha hs
    by_contra hn
    obtain ⟨a, b, rfl⟩ := (rankOne_iff_packedAtom A).mp ha
    have hr := rankOne_rank_le_one ha
    let w := packedAtom a b
    have hm : w ∈ externalLowRank xs ys := by
      apply (mem_externalLowRank xs ys w).mpr
      rw [packedSpan_addPackedSlices, packedSpan_restriction]
      exact ⟨hs, hn, hr.trans (by decide)⟩
    have hh := hzero w hm
    rw [finrank_packedOperator] at hr
    exact (not_le_of_gt hh) hr

end Lemmata.GF128Rank

end

/-! RankTwoFactors -/

@[expose] public section

namespace Lemmata.GF128Rank

open Module Submodule

theorem packedColumn_row (w : BitVec 49) (j i : Fin 7) :
    rowVector (packedColumn w j) i = matrixOfPacked (m := 7) (n := 7) w i j := by
  rw [packedColumn, rowVector_packBits]
  rfl

theorem packedColumn_eval (w : BitVec 49) (j : Fin 7) :
    rowVector (packedColumn w j) = powerBasis.equivFun (packedOperator w (powerBasis j)) := by
  funext i
  rw [packedColumn_row]
  rw [← packedOperator_matrix, LinearMap.toMatrix_apply, Module.Basis.equivFun_apply]

theorem packedColumn_atom (a b : BitVec 7) (j : Fin 7) :
    packedColumn (packedAtom a b) j = if b.getLsbD j.val then a else 0 := by
  apply rowVector_injective
  funext i
  rw [packedColumn_row]
  rw [← packedOperator_matrix, packedAtom_matrix]
  have hz : rowVector (0 : BitVec 7) = 0 := rowVector_zero
  have ht : rowVector b j = if b.getLsbD j.val then 1 else 0 := rfl
  rw [ht]
  cases h : b.getLsbD j.val <;> simp only [Bool.false_eq_true, ite_false, ite_true, hz,
    Pi.zero_apply, mul_zero, mul_one]

theorem packedColumn_xor (x y : BitVec 49) (j : Fin 7) :
    packedColumn (x ^^^ y) j = packedColumn x j ^^^ packedColumn y j := by
  apply rowVector_injective
  rw [rowVector_xor, packedColumn_eval, packedColumn_eval, packedColumn_eval,
    packedOperator_xor, LinearMap.add_apply, map_add]

theorem mem_packedImage_iff (w : BitVec 49) (a : BitVec 7) :
    a ∈ packedImage w ↔ powerBasis.equivFun.symm (rowVector a) ∈ LinearMap.range (packedOperator w) := by
  rw [packedImage, mem_spanWords_iff, (buildEchelon_spec _).2]
  have hspan : rowSpan (List.ofFn (packedColumn w)) =
      (LinearMap.range (packedOperator w)).map powerBasis.equivFun.toLinearMap := by
    have hr : span F₂ (Set.range (packedOperator w ∘ powerBasis)) =
        LinearMap.range (packedOperator w) := by
      rw [Set.range_comp, ← map_span, powerBasis.span_eq, Submodule.map_top]
    rw [← hr, map_span, rowSpan]
    congr 1
    ext z
    constructor
    · rintro ⟨col, hcol, rfl⟩
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hcol
      exact ⟨_, ⟨j, rfl⟩, (packedColumn_eval w j).symm⟩
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨packedColumn w j, List.mem_ofFn.mpr ⟨j, rfl⟩, packedColumn_eval w j⟩
  rw [hspan]
  constructor
  · rintro ⟨z, hz, he⟩
    have he' : powerBasis.equivFun z = rowVector a := he
    rw [← he', LinearEquiv.symm_apply_apply]
    exact hz
  · intro h
    exact ⟨_, h, powerBasis.equivFun.apply_symm_apply _⟩

private theorem eq_xor_zero_iff {n : ℕ} (a b : BitVec n) :
    (a ^^^ b = (0 : BitVec n)) ↔ a = b :=
  BitVec.xor_eq_zero_iff

private theorem packedFirstForm_of_split (a b c d : BitVec 7) (ha : a ≠ 0) (_hc : c ≠ 0)
    (hne : a ≠ c) :
    packedFirstForm (packedAtom a b ^^^ packedAtom c d) a c = b := by
  apply rowVector_injective
  funext j
  rw [packedFirstForm, rowVector_packBits]
  simp only [decide_eq_true_eq]
  rw [packedColumn_xor, packedColumn_atom, packedColumn_atom]
  have ht : rowVector b j = if b.getLsbD j.val then 1 else 0 := rfl
  rw [ht]
  have h0 : (0#7) ≠ a ^^^ c := fun h => hne ((eq_xor_zero_iff a c).mp h.symm)
  have he : c ≠ a ^^^ c := by
    intro h
    apply ha
    have hh := congrArg (fun w : BitVec 7 => w ^^^ c) h
    simpa [BitVec.xor_assoc] using hh.symm
  have ha0 : (0#7) ≠ a := ha.symm
  cases b.getLsbD j.val <;> cases d.getLsbD j.val <;>
    simp [ha0, hne.symm, h0, he]

/-- All rank-one splittings of a rank-two packed word occur among the
coordinate splittings recovered from its image. -/
theorem mem_packedRankTwoFactors_of_split (w : BitVec 49)
    (hr : finrank F₂ (LinearMap.range (packedOperator w)) = 2)
    (a b c d : BitVec 7) (hw : packedAtom a b ^^^ packedAtom c d = w) :
    (packedAtom a b, packedAtom c d) ∈ packedRankTwoFactors w := by
  let v : Fin 2 → GF128 := fun i =>
    powerBasis.equivFun.symm (rowVector (if i = 0 then a else c))
  let l : Fin 2 → GF128 →ₗ[F₂] F₂ := fun i =>
    powerBasis.constr F₂ (rowVector (if i = 0 then b else d))
  have hs : packedOperator w = ∑ i, (l i).smulRight (v i) := by
    rw [← hw, packedOperator_xor, packedAtom_operator, packedAtom_operator, Fin.sum_univ_two]
    have h01 : (1 : Fin 2) ≠ 0 := by decide
    simp [v, l, h01]
  obtain ⟨hspan, hind⟩ := minimal_split_image (packedOperator w) l v hs hr
  have hA : a ∈ packedImage w := (mem_packedImage_iff w a).mpr (by
    rw [hspan]
    exact subset_span ⟨0, by simp [v]⟩)
  have hC : c ∈ packedImage w := (mem_packedImage_iff w c).mpr (by
    rw [hspan]
    exact subset_span ⟨1, by simp [v]⟩)
  have ha : a ≠ 0 := by
    intro hz
    apply hind.ne_zero 0
    simp [v, hz]
  have hc : c ≠ 0 := by
    intro hz
    apply hind.ne_zero 1
    simp [v, hz]
  have hac : a ≠ c := by
    intro he
    exact (by decide : (0 : Fin 2) ≠ 1) (hind.injective (by simp [v, he]))
  have h₁ : packedFirstForm w a c = b := by
    rw [← hw]
    exact packedFirstForm_of_split a b c d ha hc hac
  have h₂ : packedFirstForm w c a = d := by
    rw [← hw, BitVec.xor_comm]
    exact packedFirstForm_of_split c d a b hc ha hac.symm
  apply List.mem_flatMap.mpr
  refine ⟨a, hA, List.mem_filterMap.mpr ⟨c, hC, ?_⟩⟩
  have ha0 : a ≠ (0#7) := ha
  have hc0 : c ≠ (0#7) := hc
  simp [ha0, hc0, hac, h₁, h₂, hw]

/-- Every returned pair consists of rank-one words whose sum is the input. -/
theorem mem_packedRankTwoFactors_sound (w x y : BitVec 49)
    (h : (x,y) ∈ packedRankTwoFactors w) :
    IsRankOne (packedOperator x) ∧ IsRankOne (packedOperator y) ∧ x ^^^ y = w := by
  obtain ⟨a, _, hb⟩ := List.mem_flatMap.mp h
  obtain ⟨c, _, hc⟩ := List.mem_filterMap.mp hb
  split at hc
  · contradiction
  · dsimp only at hc
    split at hc
    · rename_i hsum
      injection hc with he
      cases he
      exact ⟨(rankOne_iff_packedAtom _).mpr ⟨_, _, rfl⟩,
        (rankOne_iff_packedAtom _).mpr ⟨_, _, rfl⟩, hsum⟩
    · contradiction

theorem packedExactRank_spec (w : BitVec 49) :
    packedExactRank w = (matrixOfPacked (m := 7) (n := 7) w).rank := by
  let xs := List.ofFn (packedColumn w)
  have he := (buildEchelon_spec xs).2
  rw [packedExactRank, ← finrank_echelon_span _ (buildEchelon_spec xs).1, he,
    Matrix.rank_eq_finrank_span_cols]
  have hs : rowVector '' {row : BitVec 7 | row ∈ xs} =
      Set.range ((matrixOfPacked (m := 7) (n := 7) w).col) := by
    ext z
    constructor
    · rintro ⟨c, hc, rfl⟩
      change c ∈ List.ofFn (packedColumn w) at hc
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
      exact ⟨j, (funext (packedColumn_row w j)).symm⟩
    · rintro ⟨j, rfl⟩
      exact ⟨packedColumn w j, List.mem_ofFn.mpr ⟨j, rfl⟩, funext (packedColumn_row w j)⟩
  rw [rowSpan, hs]

/-- An external rank-two census and a checked incidence list certify the
pair-fibre obstruction for the seed. The census may contain extra rank-two
words as long as their computed incidences also pass the test. -/
theorem pairFibreConditions_of_checked_words (seed : Fin 14 → BitVec 49)
    (words : List (BitVec 49))
    (cover : ∀ w ∈ externalLowRank (List.ofFn seed) (addPackedSlices (List.ofFn seed)), w ∈ words)
    (hRank : words.all (fun w => packedExactRank w == 2) = true)
    (hcheck : checkIncidences (incidenceEntriesFromWords (List.ofFn seed) words) = true) :
    PairFibreConditions (packedOperator ∘ seed) := by
  have hr (w : BitVec 49) (hw : w ∈ words) : (matrixOfPacked (m := 7) (n := 7) w).rank = 2 := by
    rw [← packedExactRank_spec]
    exact beq_iff_eq.mp (List.all_eq_true.mp hRank w hw)
  apply packedSeed_pairFibreConditions seed _ _ _ hcheck
  · intro w hw
    rw [hr w (cover w hw)]
    decide
  · intro a b c d hw
    let x := packedAtom a b
    let y := packedAtom c d
    have hm := cover (x ^^^ y) hw
    apply List.mem_eraseDups.mpr
    apply List.mem_flatMap.mpr
    refine ⟨x ^^^ y, hm, List.mem_map.mpr ⟨(x,y), ?_, rfl⟩⟩
    apply mem_packedRankTwoFactors_of_split
    · rw [finrank_packedOperator]
      exact hr _ hm
    · rfl

end Lemmata.GF128Rank

end
