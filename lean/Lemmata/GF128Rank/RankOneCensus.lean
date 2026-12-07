module

public import Lemmata.GF128Rank.RankOneCensusCompute
public import Lemmata.GF128Rank.OperatorWords
public import Lemmata.GF128Rank.Rank14Intersection

@[expose] public section

namespace Lemmata.GF128Rank

open Module Submodule

theorem packedAtom_xor_right (a b c : BitVec 7) :
    packedAtom a (b ^^^ c) = packedAtom a b ^^^ packedAtom a c := by
  apply packedOperator_injective
  apply (LinearMap.toMatrix powerBasis powerBasis).injective
  ext i j
  rw [packedOperator_xor, map_add, Matrix.add_apply, packedAtom_matrix, packedAtom_matrix,
    packedAtom_matrix, rowVector_xor, Pi.add_apply, mul_add]

@[simp] theorem packedAtom_right_zero (a : BitVec 7) : packedAtom a 0 = 0 := by
  apply packedOperator_injective
  apply (LinearMap.toMatrix powerBasis powerBasis).injective
  ext i j
  rw [packedAtom_matrix]
  change rowVector a i * rowVector (0 : BitVec 7) j =
    LinearMap.toMatrix powerBasis powerBasis (packedOperator 0) i j
  have hz : rowVector (0 : BitVec 7) = 0 := rowVector_zero
  have hz' : rowVector (0 : BitVec 49) = 0 := rowVector_zero
  rw [hz, Pi.zero_apply, mul_zero, packedOperator, hz', map_zero, map_zero, Matrix.zero_apply]

theorem taggedXors_eq (f : BitVec 7 → BitVec 49) (h0 : f 0 = 0)
    (hx : ∀ a b, f (a ^^^ b) = f a ^^^ f b) (xs : List (BitVec 7)) :
    taggedXors (xs.map (fun b => (f b, b))) = (spanWords xs).map (fun b => (f b, b)) := by
  induction xs with
  | nil => rw [List.map_nil, taggedXors, spanWords, List.map_cons, List.map_nil, h0]
  | cons a xs ih =>
    simp [taggedXors, spanWords, ih, Function.comp_def, hx]

private theorem unitForm_spec (j : Fin 7) :
    rowVector ((1 : BitVec 7) <<< j.val) = Pi.single j (1 : F₂) := by
  revert j
  decide +kernel

theorem mem_unitForms_span (a : BitVec 7) : a ∈ spanWords unitForms := by
  rw [mem_spanWords_iff]
  have h : rowSpan unitForms = ⊤ := by
    rw [← (Pi.basisFun F₂ (Fin 7)).span_eq]
    unfold rowSpan
    congr 1
    ext x
    constructor
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
      exact ⟨j, by rw [Pi.basisFun_apply, unitForm_spec]⟩
    · rintro ⟨j, rfl⟩
      refine ⟨(1 : BitVec 7) <<< j.val, List.mem_ofFn.mpr ⟨j, rfl⟩, ?_⟩
      rw [Pi.basisFun_apply, unitForm_spec]
  rw [h]
  exact mem_top

theorem mem_exteriorAtomsAt_iff (small large : List (Pivot 49)) (a : BitVec 7) (w : BitVec 49) :
    w ∈ exteriorAtomsAt small large a ↔
      (∃ b : BitVec 7, w = packedAtom a b) ∧
        reduceEchelon large w = 0 ∧ reduceEchelon small w ≠ 0 := by
  let f (b : BitVec 7) := reduceEchelon large (packedAtom a b)
  have h0 : f 0 = 0 := by
    change reduceEchelon large (packedAtom a (0 : BitVec 7)) = 0
    rw [packedAtom_right_zero]
    clear f small a w
    induction large with
    | nil => rfl
    | cons p ps ih =>
      have hz : (0 : BitVec 49).getLsbD p.column.val = false := by
        change (0 : Nat).testBit p.column.val = false
        simp
      rw [reduceEchelon, eliminate, hz]
      exact ih
  have he := taggedXors_eq f h0 (fun x y => by
    simp only [f, packedAtom_xor_right, reduceEchelon_xor]) unitForms
  unfold exteriorAtomsAt
  change w ∈ (taggedXors (unitForms.map (fun b => (f b, b)))).filterMap _ ↔ _
  rw [he]
  simp only [List.mem_filterMap, List.mem_map, exists_exists_and_eq_and]
  constructor
  · rintro ⟨b, hb, h⟩
    split at h
    · rename_i hL
      split at h
      · rename_i hS
        have hW := Option.some.inj h
        refine ⟨⟨b, hW.symm⟩, ?_, ?_⟩ <;> subst w
        · exact beq_iff_eq.mp hL
        · exact bne_iff_ne.mp hS
      · contradiction
    · contradiction
  · rintro ⟨⟨b, rfl⟩, hL, hS⟩
    have hn : (reduceEchelon small (packedAtom a b) != 0) = true := bne_iff_ne.mpr hS
    exact ⟨b, mem_unitForms_span b, by simp only [f, hL, beq_self_eq_true, ite_true, hn]⟩

theorem packedReduction_zero_iff (ws : List (BitVec 49)) (w : BitVec 49) :
    reduceEchelon (buildEchelon ws) w = 0 ↔ packedOperator w ∈ packedSpan ws := by
  rw [reduceEchelon_eq_zero_iff _ (buildEchelon_spec ws).1, (buildEchelon_spec ws).2,
    ← mem_spanWords_iff, packedOperator_mem_packedSpan_iff]

/-- Every rank-one word in the larger span and outside the smaller span
occurs in the census, with no spurious words. -/
theorem mem_rankOneCensus (small large : List (BitVec 49)) (w : BitVec 49) :
    w ∈ rankOneCensus small large ↔
      IsRankOne (packedOperator w) ∧ packedOperator w ∈ packedSpan large ∧
        packedOperator w ∉ packedSpan small := by
  simp only [rankOneCensus, List.mem_flatMap, mem_exteriorAtomsAt_iff, mem_allFieldWords, true_and,
    packedReduction_zero_iff]
  constructor
  · rintro ⟨a, ⟨b, rfl⟩, hL, hS⟩
    exact ⟨(rankOne_iff_packedAtom _).mpr ⟨a, b, rfl⟩, hL,
      (not_congr (packedReduction_zero_iff _ _)).mp hS⟩
  · rintro ⟨h, hL, hS⟩
    obtain ⟨a, b, hab⟩ := (rankOne_iff_packedAtom _).mp h
    exact ⟨a, ⟨b, packedOperator_injective hab⟩, hL,
      (not_congr (packedReduction_zero_iff _ _)).mpr hS⟩

/-- For a relaxed span with the same slice intersection as the true seed,
a rank-one word outside the seed must also be outside the relaxation. -/
theorem rankOne_outside_relaxed_span {U L : Submodule F₂ Operator}
    (hUL : U ≤ L) (hI : L ⊓ sliceSpace ≤ U) {a : Operator}
    (ha : a ∈ U ⊔ sliceSpace) (hn : a ∉ U) :
    a ∈ L ⊔ sliceSpace ∧ a ∉ L := by
  refine ⟨sup_le_sup_right hUL _ ha, fun h => ?_⟩
  obtain ⟨u, hu, v, hv, he⟩ := Submodule.mem_sup.mp ha
  have hvL : v ∈ L := by
    rw [← add_sub_cancel_left u v, he]
    exact L.sub_mem h (hUL hu)
  exact hn (he ▸ U.add_mem hu (hI ⟨hvL, hv⟩))

end Lemmata.GF128Rank
