module

public import Lemmata.GF128Rank.ProjectedAtomsCompute
public import Lemmata.GF128Rank.KernelForms

@[expose] public section

namespace Lemmata.GF128Rank

private theorem basisMask_expansion (a : Fin 128) :
    (xorOfFn fun i : Fin 7 => if (⟨a⟩ : BitVec 7).getLsbD i.val then basisMask i else 0) = ⟨a⟩ := by
  revert a
  decide +kernel

private theorem packedAtom_xor_left (a b c : BitVec 7) :
    packedAtom (a ^^^ b) c = packedAtom a c ^^^ packedAtom b c := by
  apply packedOperator_injective
  apply (LinearMap.toMatrix powerBasis powerBasis).injective
  ext i j
  rw [packedOperator_xor, map_add, Matrix.add_apply, packedAtom_matrix, packedAtom_matrix,
    packedAtom_matrix, rowVector_xor, Pi.add_apply, add_mul]

private theorem packedAtom_zero_left (b : BitVec 7) : packedAtom 0 b = 0 := by
  apply packedOperator_injective
  apply (LinearMap.toMatrix powerBasis powerBasis).injective
  ext i j
  rw [packedAtom_matrix]
  change rowVector (0 : BitVec 7) i * rowVector b j =
    LinearMap.toMatrix powerBasis powerBasis (packedOperator 0) i j
  have hz : rowVector (0 : BitVec 7) = 0 := rowVector_zero
  have hz' : rowVector (0 : BitVec 49) = 0 := rowVector_zero
  rw [hz, Pi.zero_apply, zero_mul, packedOperator, hz', map_zero, map_zero, Matrix.zero_apply]

private theorem reduceEchelon_zero (p : List (Pivot 49)) : reduceEchelon p 0 = 0 := by
  induction p with
  | nil => rfl
  | cons a ps ih =>
    have hz : (0 : BitVec 49).getLsbD a.column.val = false := by
      change (0 : Nat).testBit a.column.val = false
      simp
    simpa only [reduceEchelon, eliminate, hz, Bool.false_eq_true, ite_false] using ih

private theorem xorOfFn_map {m n : Nat} (f : BitVec m → BitVec n)
    (h0 : f 0 = 0) (hx : ∀ a b, f (a ^^^ b) = f a ^^^ f b)
    {d : Nat} (v : Fin d → BitVec m) : f (xorOfFn v) = xorOfFn (f ∘ v) := by
  induction d with
  | zero => exact h0
  | succ d ih =>
    rw [xorOfFn, hx, ih, xorOfFn]
    rfl

/-- Each checked table entry is exactly the projection of its matrix unit. -/
theorem checkAtomProjectionTable_iff (large : List (Pivot 49)) (table : AtomProjectionTable) :
    checkAtomProjectionTable large table = true ↔ ∀ i j,
      reduceEchelon large (packedAtom (basisMask i) (basisMask j)) = table i j := by
  simp [checkAtomProjectionTable, List.all_eq_true]

theorem atomProjectedForm_spec (large : List (Pivot 49)) (table : AtomProjectionTable)
    (h : checkAtomProjectionTable large table = true) (a : BitVec 7) (j : Fin 7) :
    atomProjectedForm table a j = reduceEchelon large (packedAtom a (basisMask j)) := by
  let f := fun x => reduceEchelon large (packedAtom x (basisMask j))
  have hf0 : f 0 = 0 := by simp only [f, packedAtom_zero_left, reduceEchelon_zero]
  have hfx (x y : BitVec 7) : f (x ^^^ y) = f x ^^^ f y := by
    simp only [f, packedAtom_xor_left, reduceEchelon_xor]
  change atomProjectedForm table a j = f a
  have ha : (xorOfFn fun i : Fin 7 => if a.getLsbD i.val then basisMask i else 0) = a :=
    basisMask_expansion a.toFin
  conv_rhs => rw [← ha, xorOfFn_map f hf0 hfx]
  unfold atomProjectedForm
  congr 1
  funext i
  cases hb : a.getLsbD i.val
  · simpa only [Function.comp_apply, hb, Bool.false_eq_true, ite_false] using hf0.symm
  · simpa only [Function.comp_apply, hb, ite_true, f] using ((checkAtomProjectionTable_iff _ _).mp h i j).symm

theorem exteriorAtomsProjectedAt_eq (small large : List (Pivot 49)) (table : AtomProjectionTable)
    (h : checkAtomProjectionTable large table = true) (a : BitVec 7) :
    exteriorAtomsProjectedAt small table a = exteriorAtomsFastAt small large a := by
  simp only [exteriorAtomsProjectedAt, exteriorAtomsFastAt, unitForms, List.map_ofFn,
    atomProjectedForm_spec _ _ h, Function.comp_def, basisMask]

/-- A checked table gives the exact external rank-one census. -/
theorem mem_rankOneCensusProjected (small large : List (BitVec 49)) (table : AtomProjectionTable)
    (h : checkAtomProjectionTable (buildEchelon large) table = true) (w : BitVec 49) :
    w ∈ rankOneCensusProjected small table ↔
      IsRankOne (packedOperator w) ∧ packedOperator w ∈ packedSpan large ∧
        packedOperator w ∉ packedSpan small := by
  rw [← mem_rankOneCensusFast]
  simp only [rankOneCensusProjected, rankOneCensusFast, List.mem_flatMap,
    exteriorAtomsProjectedAt_eq _ _ _ h]

end Lemmata.GF128Rank
