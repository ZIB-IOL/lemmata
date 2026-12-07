module

public import Lemmata.GF128Rank.DirectEdges
public import Lemmata.GF128Rank.NativeWords
public import Lemmata.GF128Rank.FastAtom
public import Lemmata.GF128Rank.RankDropGeometry
public import Lemmata.GF128Rank.SmallMatrix
public meta import Std.Tactic.BVDecide
public import Lemmata.GF128Rank.NativePlanes
public import Lemmata.GF128Rank.MatrixRankNative
public import Lemmata.GF128Rank.TraceWords

public import Std.Data.HashSet.Lemmas
public import Lemmata.GF128Rank.TypeFiveReindex
public import Lemmata.GF128Rank.FastRankTwo
public import Lemmata.GF128Rank.GroupSplittings
public import Lemmata.GF128Rank.GroupExclusion

/-! DirectEdgesFast -/

@[expose] public section

namespace Lemmata.GF128Rank

open Module Submodule LinearMap

set_option maxHeartbeats 1500000

private theorem fullMaskBit (b : BitVec 7) : (~~~(0 : BitVec 128)).getLsbD b.toNat = true := by
  have hb : b.toNat < 128 := b.toFin.isLt
  rw [BitVec.getLsbD_not]
  simp [hb]

private theorem generatedActionTable_sound (P : BitVec 49) (x y : BitVec 7)
    (hxy : (x,y) ∈ generatedActionTable P) : (x,y) ∈ operatorActionTable P := by
  let wt := matrixTranspose (matrixWord P)
  have hadd (u v : BitVec 7) : applyWord P (u ^^^ v) = applyWord P u ^^^ applyWord P v := by
    apply decodeField_injective
    simp only [decodeField_xor, applyWord_spec, map_add]
  have hzero : applyWord P 0 = 0 := by
    apply decodeField_injective
    rw [applyWord_spec, decodeField_zero, map_zero]
  have hfold (is : List (Fin 7)) (entries : List (BitVec 7 × BitVec 7))
      (h : ∀ p ∈ entries, applyWord P p.1 = p.2) :
      ∀ p ∈ is.foldl (doubleActionTable wt) entries, applyWord P p.1 = p.2 := by
    induction is generalizing entries with
    | nil => exact h
    | cons i is ih =>
      apply ih
      intro p hp
      unfold doubleActionTable at hp
      dsimp only at hp
      rcases List.mem_append.mp hp with he | he
      · exact h p he
      · obtain ⟨⟨a,b⟩,hab,rfl⟩ := List.mem_map.mp he
        have hwt (a : BitVec 7) : applyTransposedFast wt a = applyWord P a := applyWordFast_eq P a
        simp only [hadd, h (a,b) hab, hwt]
  have hbase (p : BitVec 7 × BitVec 7) (hp : p ∈ ([(0,0)] : List (BitVec 7 × BitVec 7))) :
      applyWord P p.1 = p.2 := by
    obtain rfl := List.mem_singleton.mp hp
    exact hzero
  have he := hfold (List.finRange 7) [(0,0)] hbase (x,y) hxy
  change applyWord P x = y at he
  unfold operatorActionTable
  exact List.mem_ofFn.mpr ⟨x.toFin, by change (x,applyWord P x) = (x,y); rw [he]⟩

private theorem kernel_bit (entries : List (BitVec 7 × BitVec 7))
    (tab : PreimageTable) (b : BitVec 7)
    (hstart : tab.kernel.getLsbD b.toNat = true)
    (h : ∀ x, (x,0) ∈ entries → paritySeven (x &&& b) = false) :
    (entries.foldl updatePreimageMasks tab).kernel.getLsbD b.toNat = true := by
  induction entries generalizing tab with
  | nil => exact hstart
  | cons p tail ih =>
    rw [List.foldl_cons]
    apply ih _ _ (fun x hx => h x (List.mem_cons_of_mem _ hx))
    obtain ⟨x,y⟩ := p
    by_cases hz : y = 0
    · subst y
      have hh := h x List.mem_cons_self
      have hb : b.toNat < 128 := b.isLt
      simp only [updatePreimageMasks, beq_self_eq_true, ite_true, BitVec.getLsbD_and,
        BitVec.getLsbD_not, evaluatingForms_spec, hh, hb, hstart, Bool.not_false, decide_true, Bool.and_self]
    · simpa only [updatePreimageMasks, beq_iff_eq, hz, ite_false] using hstart

private theorem representative_bit (entries : List (BitVec 7 × BitVec 7))
    (tab : PreimageTable) (y b : BitVec 7) (positive : Bool)
    (hstart : (if positive then positiveMask tab.representatives[y.toNat]!
      else negativeMask tab.representatives[y.toNat]!).getLsbD b.toNat = true)
    (h : ∀ x, (x,y) ∈ entries → paritySeven (x &&& b) = positive) :
    let a := (entries.foldl updatePreimageMasks tab).representatives[y.toNat]!
    (if positive then positiveMask a else negativeMask a).getLsbD b.toNat = true := by
  induction entries generalizing tab with
  | nil => exact hstart
  | cons p tail ih =>
    rw [List.foldl_cons]
    apply ih _ _ (fun x hx => h x (List.mem_cons_of_mem _ hx))
    obtain ⟨x,z⟩ := p
    by_cases hz : z = 0
    · simpa only [updatePreimageMasks, hz, beq_self_eq_true, ite_true] using hstart
    · simp only [updatePreimageMasks, beq_iff_eq, hz, ite_false]
      by_cases he : z.toNat = y.toNat
      · have he' : z = y := BitVec.eq_of_toNat_eq he
        subst z
        by_cases hy : y.toNat < tab.representatives.size
        · rw [Array.getElem!_set!_self _ _ _ hy]
          have hh := h x List.mem_cons_self
          have hb : b.toNat < 128 := b.isLt
          cases positive <;> simp only [Bool.false_eq_true, ite_false, ite_true, positiveMask, negativeMask,
            Option.map_some, Option.getD_some, BitVec.getLsbD_not, evaluatingForms_spec, hh, hb,
            decide_true, Bool.not_false, Bool.and_self]
        · have hs : ¬ y.toNat < (tab.representatives.set! y.toNat (some x)).size := by simpa using hy
          rw [getElem!_neg (tab.representatives.set! y.toNat (some x)) _ hs]
          rw [getElem!_neg tab.representatives _ hy] at hstart
          exact hstart
      · rwa [Array.getElem!_set!_ne _ _ _ _ he]

private theorem directFormMask_complete (P : BitVec 49) (a b f : BitVec 7)
    (ha : a ≠ 0) (_hb : b ≠ 0) (hab : a ≠ b)
    (h : f ∈ formsSolving (directEdgeEquations (operatorActionTable P) a b)) :
    (directFormMask (operatorPreimageMasks P) a b).getLsbD f.toNat = true := by
  have hsum : a ^^^ b ≠ 0 := fun h => hab (BitVec.xor_eq_zero_iff.mp h)
  have hbs : b ≠ a ^^^ b := by
    intro he
    have hh := congrArg (· ^^^ b) he
    exact ha (by simpa [BitVec.xor_assoc] using hh.symm)
  have hh (x y : BitVec 7) (hm : (x,y) ∈ operatorActionTable P)
      (hy : (y == 0 || y == a || y == b || y == a ^^^ b) = true) :
      paritySeven (x &&& f) = (y == a || y == a ^^^ b) := by
    have hb' : (allowedForms (directEdgeEquations (operatorActionTable P) a b)).getLsbD f.toNat = true := by
      unfold formsSolving at h
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      obtain ⟨hil,hib⟩ := mem_bitsetIndices.mp hi
      change Nat.testBit (allowedForms _).toNat (i % 128) = true
      change i < 128 at hil
      rwa [Nat.mod_eq_of_lt hil]
    apply (allowedForms_spec _ _).mp hb' (x, y == a || y == a ^^^ b)
    unfold directEdgeEquations
    exact List.mem_filterMap.mpr ⟨(x,y),hm,by dsimp only; rw [hy]; rfl⟩
  rw [directFormMask, BitVec.getLsbD_and, BitVec.getLsbD_and]
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_,?_⟩,?_⟩
  · unfold operatorPreimageMasks
    apply kernel_bit _ _ _ (fullMaskBit f)
    intro x hx
    have hh := hh x 0 (generatedActionTable_sound P x 0 hx) (by simp)
    rw [show ((0 : BitVec 7) == a) = false from beq_eq_false_iff_ne.mpr ha.symm,
      show ((0 : BitVec 7) == a ^^^ b) = false from beq_eq_false_iff_ne.mpr hsum.symm] at hh
    exact hh
  · unfold operatorPreimageMasks
    apply representative_bit _ _ _ _ true
    · have hlt : a.toNat < (Array.replicate 128 (none : Option (BitVec 7))).size := by simpa using a.isLt
      rw [getElem!_pos (Array.replicate 128 (none : Option (BitVec 7))) _ hlt, Array.getElem_replicate]
      exact fullMaskBit f
    · intro x hx
      simpa using hh x a (generatedActionTable_sound P x a hx) (by simp)
  · unfold operatorPreimageMasks
    apply representative_bit _ _ _ _ false
    · have hlt : b.toNat < (Array.replicate 128 (none : Option (BitVec 7))).size := by simpa using b.isLt
      rw [getElem!_pos (Array.replicate 128 (none : Option (BitVec 7))) _ hlt, Array.getElem_replicate]
      exact fullMaskBit f
    · intro x hx
      simpa only [show (b == a) = false from beq_eq_false_iff_ne.mpr hab.symm,
      show (b == a ^^^ b) = false from beq_eq_false_iff_ne.mpr hbs,Bool.false_or] using hh x b (generatedActionTable_sound P x b hx) (by simp)

private theorem mem_maskFormsWord_of_bit (word : UInt64) (offset n i : Nat)
    (hi : i < 8 * n) (hb : word.toNat.testBit i = true) :
    BitVec.ofNat 7 (offset + i) ∈ maskFormsWord word offset n := by
  induction n generalizing word offset i with
  | zero => omega
  | succ n ih =>
    have hn : word ≠ 0 := by
      intro hz
      subst word
      simp at hb
    simp only [maskFormsWord, beq_iff_eq, hn, if_false]
    by_cases h : i < 8
    · apply List.mem_append_left
      let k := (word &&& 255).toNat
      have hk : k < 256 := by
        unfold k
        rw [UInt64.toNat_and]
        exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
      have hbit : k.testBit i = true := by
        unfold k
        rw [UInt64.toNat_and, Nat.testBit_and, hb]
        change (255 : Nat).testBit i = true
        rw [show (255 : Nat) = 2 ^ 8 - 1 by decide, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true h
      rw [show byteBitIndices[k]! = bitsetIndices 3 k by
        simp [byteBitIndices, getElem!_pos, hk]]
      exact List.mem_map.mpr ⟨i, mem_bitsetIndices.mpr ⟨h,hbit⟩, rfl⟩
    · apply List.mem_append_right
      have hbit : (word >>> 8).toNat.testBit (i - 8) = true := by
        rw [UInt64.toNat_shiftRight, Nat.testBit_shiftRight]
        simpa [show 8 + (i - 8) = i by omega] using hb
      have hm := ih (word >>> 8) (offset + 8) (i - 8) (by omega) hbit
      rwa [show offset + 8 + (i - 8) = offset + i by omega] at hm

private theorem mem_maskForms_of_bit (mask : BitVec 128) (f : BitVec 7)
    (h : mask.getLsbD f.toNat = true) : f ∈ maskForms mask := by
  let i := f.toNat
  have hi : i < 128 := f.isLt
  have hb : mask.toNat.testBit i = true := h
  unfold maskForms
  by_cases hlo : i < 64
  · apply List.mem_append_left
    have hh : mask.toNat.toUInt64.toNat.testBit i = true := by
      rw [Nat.toUInt64, UInt64.toNat_ofNat', Nat.testBit_mod_two_pow, decide_eq_true hlo, Bool.true_and]
      exact hb
    exact (by simp [i] : BitVec.ofNat 7 (0 + i) = f) ▸
      mem_maskFormsWord_of_bit _ 0 8 i hlo hh
  · apply List.mem_append_right
    have hu : mask.toNat >>> 64 < 2 ^ 64 := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by decide)]
      exact mask.isLt
    have hh : (mask.toNat >>> 64).toUInt64.toNat.testBit (i - 64) = true := by
      rw [UInt64.toNat_ofNat_of_lt' hu, Nat.testBit_shiftRight,
        show 64 + (i - 64) = i by omega]
      exact hb
    exact (by rw [show 64 + (i - 64) = i by omega]; simp [i] :
      BitVec.ofNat 7 (64 + (i - 64)) = f) ▸
      mem_maskFormsWord_of_bit _ 64 8 (i - 64) (by omega) hh

private def canonicalPair (x y : BitVec 7) : BitVec 7 × BitVec 7 :=
  let z := x ^^^ y
  if x < y then
    if z < x then (z,x) else if z < y then (x,z) else (x,y)
  else
    if z < y then (z,y) else if z < x then (y,z) else (y,x)

private theorem canonicalPair_spec (x y : BitVec 7) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x ≠ y) :
    let (a,b) := canonicalPair x y
    a < b ∧ b < a ^^^ b ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ∈ [x,y,x ^^^ y] ∧ b ∈ [x,y,x ^^^ y] := by
  simp only [canonicalPair, List.mem_cons, List.not_mem_nil, or_false]
  split <;> (split <;> (try split) <;> simp only [List.mem_cons, List.not_mem_nil, or_false]) <;> bv_decide

private theorem rankTwoDirectWitness_ordered (E : BitVec 49)
    (hr : finrank F₂ (range (packedOperator E)) = 2) :
    ∃ a b f g : BitVec 7, a < b ∧ b < a ^^^ b ∧ packedAtom a f ^^^ packedAtom b g = E ∧
      decodeField a ∈ range (packedOperator E) ∧ decodeField b ∈ range (packedOperator E) ∧
      ∀ P : BitVec 49, DirectOperatorSummand (packedOperator P) (packedOperator E) →
        a ∈ (packedImage P).filter (· != 0) ∧ b ∈ (packedImage P).filter (· != 0) ∧
        f ∈ formsSolving (directEdgeEquations (operatorActionTable P) a b) ∧
        g ∈ formsSolving (directEdgeEquations (operatorActionTable P) b a) := by
  let β := Module.finBasisOfFinrankEq F₂ (range (packedOperator E)) hr
  let x := encodeField (β 0).val
  let y := encodeField (β 1).val
  have henc (i : Fin 2) : decodeField (encodeField (β i).val) = (β i).val := decodeField_encodeField _
  have hx : x ≠ 0 := by
    intro he
    apply β.ne_zero 0
    apply Subtype.ext
    rw [← henc, show encodeField (β 0).val = x from rfl, he, decodeField_zero]
    rfl
  have hy : y ≠ 0 := by
    intro he
    apply β.ne_zero 1
    apply Subtype.ext
    rw [← henc, show encodeField (β 1).val = y from rfl, he, decodeField_zero]
    rfl
  have hxy : x ≠ y := by
    intro he
    have hh := congrArg decodeField he
    change decodeField (encodeField (β 0).val) = decodeField (encodeField (β 1).val) at hh
    rw [henc, henc] at hh
    exact (by decide : (0 : Fin 2) ≠ 1) (β.injective (Subtype.ext hh))
  obtain ⟨hab,hbc,ha,hb,hA,hB⟩ := canonicalPair_spec x y hx hy hxy
  let a := (canonicalPair x y).1
  let b := (canonicalPair x y).2
  have hmem (w : BitVec 7) (hw : w ∈ [x,y,x ^^^ y]) :
      decodeField w ∈ range (packedOperator E) := by
    have hX : decodeField x ∈ range (packedOperator E) := by
      change decodeField (encodeField (β 0).val) ∈ _
      rw [henc]
      exact (β 0).property
    have hY : decodeField y ∈ range (packedOperator E) := by
      change decodeField (encodeField (β 1).val) ∈ _
      rw [henc]
      exact (β 1).property
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact hX
    · exact hY
    · rw [decodeField_xor]
      exact Submodule.add_mem _ hX hY
  let A : range (packedOperator E) := ⟨decodeField a,hmem a hA⟩
  let B : range (packedOperator E) := ⟨decodeField b,hmem b hB⟩
  let v : Fin 2 → range (packedOperator E) := ![A,B]
  have hAz : A ≠ 0 := fun h => ha (decodeField_injective ((congrArg Subtype.val h).trans decodeField_zero.symm))
  have hBz : B ≠ 0 := fun h => hb (decodeField_injective ((congrArg Subtype.val h).trans decodeField_zero.symm))
  have hv : LinearIndependent F₂ v := by
    apply linearIndependent_fin2.mpr
    refine ⟨hBz,?_⟩
    intro c
    fin_cases c
    · change (0 : F₂) • B ≠ A
      rwa [zero_smul, ne_comm]
    · change (1 : F₂) • B ≠ A
      rw [one_smul]
      intro he
      have he' : a = b := decodeField_injective ((congrArg Subtype.val he).symm)
      change a.toNat < b.toNat at hab
      exact (Nat.ne_of_lt hab) (congrArg BitVec.toNat he')
  let γ := basisOfLinearIndependentOfCardEqFinrank hv (Fintype.card_fin 2 |>.trans hr.symm)
  have he (i : Fin 2) : γ i = v i := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hv _) i
  have he0 : encodeField (γ 0).val = a := by
    rw [he]
    exact encodeField_decodeField a
  have he1 : encodeField (γ 1).val = b := by
    rw [he]
    exact encodeField_decodeField b
  have h := rankTwoDirectWitness_basis E γ
  dsimp only at h
  rw [he0, he1] at h
  obtain ⟨f,g,_,hs,hw⟩ := h
  exact ⟨a,b,f,g,hab,hbc,hs,A.property,B.property,hw⟩

private theorem insertImageWord_has (words : List (BitVec 7)) (mask : BitVec 128) (a : BitVec 7)
    (h : a ∈ words ∨ mask.getLsbD a.toNat = true) :
    (words.foldl insertImageWord mask).getLsbD a.toNat = true := by
  induction words generalizing mask with
  | nil => exact h.resolve_left List.not_mem_nil
  | cons w words ih =>
    rw [List.foldl_cons]
    apply ih
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · right
        rw [insertImageWord, BitVec.getLsbD_or]
        apply Bool.or_eq_true_iff.mpr
        right
        rw [BitVec.getLsbD_shiftLeft]
        simp [a.isLt]
      · exact Or.inl h
    · exact Or.inr (by simp [insertImageWord, h])

private theorem rankDrop_constraints (q e : BitVec 49) (a b f g : BitVec 7)
    (hre : finrank F₂ (range (packedOperator e)) = 2)
    (he : packedAtom a f ^^^ packedAtom b g = e)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hEa : decodeField a ∈ range (packedOperator e))
    (hEb : decodeField b ∈ range (packedOperator e))
    (hd : finrank F₂ (range (packedOperator q + packedOperator e)) <
      finrank F₂ (range (packedOperator q))) :
    rankDropImage (prepareRankDrop (prepareDirectEdges q)) a b = true ∧
      (rankDropFormMask (prepareRankDrop (prepareDirectEdges q)) a b).getLsbD f.toNat = true ∧
      (rankDropFormMask (prepareRankDrop (prepareDirectEdges q)) a b).getLsbD g.toNat = true := by
  have hsplit (t : GF128) : packedOperator e t =
      decodeForm f t • decodeField a + decodeForm g t • decodeField b := by
    rw [← he, packedOperator_xor, packedAtom_operator, packedAtom_operator]
    rfl
  have himg (v : BitVec 7) (h : decodeField v ∈ range (packedOperator q)) :
      (prepareRankDrop (prepareDirectEdges q)).hasColumn v = true :=
    insertImageWord_has _ _ _ (Or.inl ((mem_packedImage_iff q v).mpr h))
  constructor
  · have hm := RankDropGeometry.rankDrop_image_meets _ _ hd
    obtain ⟨w, hw, hwz⟩ := (Submodule.ne_bot_iff _).mp hm
    obtain ⟨t, rfl⟩ := hw.1
    have H := hw.2
    rw [hsplit] at H hwz
    simp only [rankDropImage, Bool.or_eq_true]
    have binary (v : F₂) : v = 0 ∨ v = 1 := by revert v; decide +kernel
    rcases binary (decodeForm f t) with hf | hf <;> rcases binary (decodeForm g t) with hg | hg <;>
      simp only [hf, hg, zero_smul, one_smul, zero_add, add_zero, ne_eq, not_true_eq_false] at H hwz
    · exact Or.inl (Or.inr (himg b H))
    · exact Or.inl (Or.inl (himg a H))
    · exact Or.inr (himg _ (by rwa [decodeField_xor]))
  · unfold rankDropFormMask
    split
    · exact ⟨fullMaskBit f, fullMaskBit g⟩
    · rename_i h
      have hker : ker (packedOperator q) ≤ ker (packedOperator e) := by
        rcases RankDropGeometry.rankDropTwo_image_or_kernel _ _ hre hd with hle | hker
        · exact False.elim (h (Bool.and_eq_true_iff.mpr ⟨himg a (hle hEa), himg b (hle hEb)⟩))
        · exact hker
      have heval (x : BitVec 7) (hx : (x, 0) ∈ generatedActionTable q) :
          paritySeven (x &&& f) = false ∧ paritySeven (x &&& g) = false := by
        have hxy := generatedActionTable_sound q x 0 hx
        obtain ⟨i, hi⟩ := List.mem_ofFn.mp hxy
        have hz : applyWord q x = 0 := by
          have hp : (⟨i⟩ : BitVec 7) = x := congrArg Prod.fst hi
          have hh := congrArg Prod.snd hi
          change applyWord q (⟨i⟩ : BitVec 7) = 0 at hh
          rwa [hp] at hh
        have ht : decodeField x ∈ ker (packedOperator q) := by
          apply LinearMap.mem_ker.mpr
          rw [← applyWord_spec, hz, decodeField_zero]
        have hzero := LinearMap.mem_ker.mp (hker ht)
        rw [hsplit, decodeForm_apply, decodeForm_apply] at hzero
        have hA : decodeField a ≠ 0 := fun h => ha (decodeField_injective (h.trans decodeField_zero.symm))
        have hB : decodeField b ≠ 0 := fun h => hb (decodeField_injective (h.trans decodeField_zero.symm))
        have hAB : decodeField a + decodeField b ≠ 0 := by
          intro h
          apply hab
          apply BitVec.xor_eq_zero_iff.mp
          apply decodeField_injective
          change decodeField (a ^^^ b) = decodeField (0 : BitVec 7)
          rwa [decodeField_xor, decodeField_zero]
        rw [BitVec.and_comm f x, BitVec.and_comm g x] at hzero
        cases hf : paritySeven (x &&& f) <;> cases hg : paritySeven (x &&& g) <;>
          simp [hf, hg, hA, hB, hAB] at hzero ⊢
      exact ⟨kernel_bit _ _ _ (fullMaskBit f) (fun x hx => (heval x hx).1),
        kernel_bit _ _ _ (fullMaskBit g) (fun x hx => (heval x hx).2)⟩

theorem mem_rankTwoEdgesConstrained_complete (P E : BitVec 49) (Q W : Option (BitVec 49))
    (hr : finrank F₂ (range (packedOperator E)) = 2)
    (hp : DirectOperatorSummand (packedOperator P) (packedOperator E))
    (hq : ∀ q ∈ Q, DirectOperatorSummand (packedOperator q) (packedOperator E))
    (hW : ∀ w ∈ W, finrank F₂ (range (packedOperator w + packedOperator E)) <
        finrank F₂ (range (packedOperator w))) :
    E ∈ rankTwoEdgesConstrained (prepareDirectEdges P) (Q.map prepareDirectEdges)
      (W.map prepareDirectEdges) := by
  obtain ⟨a,b,f,g,hab',hbc,he,hEa,hEb,hw⟩ := rankTwoDirectWitness_ordered E hr
  have hab : a ≠ b := fun he => (Nat.ne_of_lt hab') (congrArg BitVec.toNat he)
  obtain ⟨ha,hb,hf,hg⟩ := hw P hp
  have han := bne_iff_ne.mp (List.mem_filter.mp ha).2
  have hbn := bne_iff_ne.mp (List.mem_filter.mp hb).2
  have himage (v : BitVec 7) (hv : v ∈ (packedImage P).filter (· != 0))
      (hs : ∀ q ∈ Q, v ∈ packedImage q) :
      v ∈ ((packedImage P).filter (· != 0)).filter
        (fun a => (Q.map packedImage).all fun img => img.contains a) := by
    refine List.mem_filter.mpr ⟨hv,?_⟩
    cases Q with
    | none => rfl
    | some q => exact List.contains_iff_mem.mpr (hs q (by simp))
  have ha' := himage a ha (fun q hq' => (List.mem_filter.mp (hw q (hq q hq')).1).1)
  have hb' := himage b hb (fun q hq' => (List.mem_filter.mp (hw q (hq q hq')).2.1).1)
  let permit := (((W.map prepareDirectEdges).map prepareRankDrop).map fun w => rankDropFormMask w a b).getD (~~~0)
  have hc : (((W.map prepareDirectEdges).map prepareRankDrop).all fun w => rankDropImage w a b) = true ∧
      permit.getLsbD f.toNat = true ∧ permit.getLsbD g.toNat = true := by
    cases W with
    | none => exact ⟨rfl, fullMaskBit f, fullMaskBit g⟩
    | some w =>
      exact rankDrop_constraints w E a b f g hr he han hbn hab hEa hEb (hW w (by simp))
  have hs (x y v : BitVec 7) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y)
      (hv : ∀ T, DirectOperatorSummand (packedOperator T) (packedOperator E) →
        v ∈ formsSolving (directEdgeEquations (operatorActionTable T) x y))
      (hv' : permit.getLsbD v.toNat = true) :
      v ∈ maskForms (directFormMask (operatorPreimageMasks P) x y &&&
        (((Q.map operatorPreimageMasks).map fun t => directFormMask t x y).getD (~~~0)) &&& permit) := by
    apply mem_maskForms_of_bit
    simp only [BitVec.getLsbD_and, Bool.and_eq_true]
    refine ⟨⟨directFormMask_complete P x y v hx hy hxy (hv P hp), ?_⟩, hv'⟩
    cases Q with
    | none => exact fullMaskBit v
    | some q => exact directFormMask_complete q x y v hx hy hxy (hv q (hq q (by simp)))
  have hf' := hs a b f han hbn hab (fun T hT => (hw T hT).2.2.1) hc.2.1
  have hg' := hs b a g hbn han hab.symm (fun T hT => (hw T hT).2.2.2) hc.2.2
  unfold rankTwoEdgesConstrained
  simp only [permit, Option.map_map, Function.comp_def, prepareDirectEdges] at hf' hg' ⊢
  refine List.mem_flatMap.mpr ⟨a,ha',List.mem_flatMap.mpr ⟨b,hb',?_⟩⟩
  have hfalse : (decide (b ≤ a) || decide (a ^^^ b ≤ b)) = false := by
    change (decide (b.toNat ≤ a.toNat) || decide ((a ^^^ b).toNat ≤ b.toNat)) = false
    have hc : b.toNat < (a ^^^ b).toNat := hbc
    rw [decide_eq_false_iff_not.mpr (Nat.not_le.mpr hab'),
      decide_eq_false_iff_not.mpr (Nat.not_le.mpr hc)]
    rfl
  simp only [Option.map_map, Function.comp_def] at hc
  have hvalid := hc.1
  simp only [prepareDirectEdges] at hvalid
  simp only [hfalse, Bool.false_eq_true, ite_false, List.isEmpty_iff]
  rw [hvalid]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  split
  · rename_i h
    rw [h] at hf'
    simp at hf'
  · exact List.mem_flatMap.mpr ⟨f,hf',List.mem_map.mpr ⟨g,hg',by rwa [packedAtomFast_eq,packedAtomFast_eq]⟩⟩

theorem mem_rankTwoEdgesFast_complete (P E : BitVec 49) (Q : Option (BitVec 49))
    (hr : finrank F₂ (range (packedOperator E)) = 2)
    (hp : DirectOperatorSummand (packedOperator P) (packedOperator E))
    (hq : ∀ q ∈ Q, DirectOperatorSummand (packedOperator q) (packedOperator E)) :
    E ∈ rankTwoEdgesFast P Q :=
  mem_rankTwoEdgesConstrained_complete P E Q none hr hp hq (by simp)

end Lemmata.GF128Rank

end

/-! NearRankTwo -/

@[expose] public section

namespace Lemmata.GF128Rank

open Module Submodule LinearMap

private theorem decodeFormCodeDot (h a : BitVec 7) :
    decodeForm h (decodeField a) = if codeDot h a then 1 else 0 := by
  rw [decodeForm_apply, codeDot, BitVec.setWidth_eq]

private theorem pullbackWord_spec (P : BitVec 49) (h : BitVec 7) :
    decodeForm (pullbackWord P h) = (decodeForm h).comp (packedOperator P) := by
  apply powerBasis.ext
  intro j
  change linearForm (rowVector (pullbackWord P h)) (powerBasis j) = _
  have hc : decodeField (packedColumn P j) = packedOperator P (powerBasis j) := by
    apply powerBasis.equivFun.injective
    rw [decodeField, LinearEquiv.apply_symm_apply, packedColumn_eval]
  rw [linearForm_apply_basis, pullbackWord, rowVector_packBits, LinearMap.comp_apply,
    ← hc, decodeFormCodeDot]

private theorem decodeForm_injective : Function.Injective decodeForm := by
  intro a b he
  apply rowVector_injective
  funext j
  have hh := DFunLike.congr_fun he (powerBasis j)
  simpa only [decodeForm, linearForm_apply_basis] using hh

private theorem decodeForm_xor (a b : BitVec 7) :
    decodeForm (a ^^^ b) = decodeForm a + decodeForm b := by
  apply powerBasis.ext
  intro j
  simp only [decodeForm, LinearMap.add_apply, linearForm_apply_basis, rowVector_xor, Pi.add_apply]

private theorem decodeForm_zero : decodeForm (0 : BitVec 7) = 0 := by
  apply powerBasis.ext
  intro j
  change linearForm (rowVector 0#7) (powerBasis j) = 0
  rw [linearForm_apply_basis, rowVector_zero]
  rfl

theorem checkRankThreeSplit_of_ranks (P E : BitVec 49)
    (hE : finrank F₂ (range (packedOperator E)) = 2)
    (hRest : finrank F₂ (range (packedOperator P + packedOperator E)) = 2) :
    checkRankThreeSplit P E = true := by
  simp only [checkRankThreeSplit, matrixRankTwoExactly_eq, packedRankTwoExactlyFast_eq,
    Bool.and_eq_true, beq_iff_eq, packedExactRank_spec,
    ← finrank_packedOperator]
  exact ⟨hE, (congrArg (fun A : Operator => finrank F₂ (range A)) (packedOperator_xor P E)).trans hRest⟩

private theorem rankThreeImageSplits_complete (P E : BitVec 49)
    (hP : finrank F₂ (range (packedOperator P)) = 3)
    (hE : finrank F₂ (range (packedOperator E)) = 2)
    (hRest : finrank F₂ (range (packedOperator P + packedOperator E)) = 2)
    (hImg : range (packedOperator E) ≤ range (packedOperator P)) :
    E ∈ rankThreeImageSplits P := by
  let T := packedOperator P
  let A := packedOperator E
  let β := Module.finBasisOfFinrankEq F₂ (range A) hE
  let ℓ (i : Fin 2) := (β.coord i).comp A.rangeRestrict
  let a := encodeField (β 0).val
  let b := encodeField (β 1).val
  have ha : decodeField a = (β 0).val := decodeField_encodeField _
  have hb : decodeField b = (β 1).val := decodeField_encodeField _
  have ha₀ : a ≠ 0 := fun h => β.ne_zero 0 (Subtype.ext (ha.symm.trans (h ▸ decodeField_zero)))
  have hb₀ : b ≠ 0 := fun h => β.ne_zero 1 (Subtype.ext (hb.symm.trans (h ▸ decodeField_zero)))
  have hab : a ≠ b := fun h => (by decide : (0 : Fin 2) ≠ 1)
    (β.injective (Subtype.ext (ha.symm.trans ((congrArg decodeField h).trans hb))))
  have ma : a ∈ (packedImage P).filter (· != 0) := by
    refine List.mem_filter.mpr ⟨(mem_packedImage_iff _ _).mpr ?_,bne_iff_ne.mpr ha₀⟩
    change decodeField a ∈ range T
    rw [ha]
    exact hImg (β 0).property
  have mb : b ∈ (packedImage P).filter (· != 0) := by
    refine List.mem_filter.mpr ⟨(mem_packedImage_iff _ _).mpr ?_,bne_iff_ne.mpr hb₀⟩
    change decodeField b ∈ range T
    rw [hb]
    exact hImg (β 1).property
  obtain ⟨f,hf⟩ := decodeForm_surjective (ℓ 0)
  obtain ⟨g,hg⟩ := decodeForm_surjective (ℓ 1)
  have he : packedAtom a f ^^^ packedAtom b g = E := by
    apply packedOperator_injective
    rw [packedOperator_xor, packedAtom_operator, packedAtom_operator]
    change (decodeForm f).smulRight (decodeField a) + (decodeForm g).smulRight (decodeField b) = A
    rw [ha,hb,hf,hg]
    have hh := split_of_image_basis A β
    rw [Fin.sum_univ_two] at hh
    exact hh.symm
  have hnot : ¬ range T ≤ range (T + A) := by
    intro h
    have hh := finrank_mono h
    change finrank F₂ (range T) = 3 at hP
    change finrank F₂ (range (T + A)) = 2 at hRest
    omega
  obtain ⟨v,hv,hv'⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
  obtain ⟨d,hd,hker⟩ := Submodule.exists_le_ker_of_notMem hv'
  obtain ⟨h,hh⟩ := decodeForm_surjective d
  let rhs := pullbackWord P h
  let x := codeDot h a
  let y := codeDot h b
  have heq : decodeForm rhs =
      (if x then decodeForm f else 0) + (if y then decodeForm g else 0) := by
    rw [show rhs = pullbackWord P h from rfl, pullbackWord_spec]
    ext u
    have hz : d (T u + A u) = 0 := hker ⟨u, by simp⟩
    have hu : d (T u) = d (A u) := by
      rw [map_add, ← CharTwo.sub_eq_add, sub_eq_zero] at hz
      exact hz
    change decodeForm h (T u) = _
    rw [hh, hu, show A = packedOperator E from rfl, ← he, packedOperator_xor,
      packedAtom_operator, packedAtom_operator, LinearMap.add_apply, map_add]
    change d (((decodeForm f).smulRight (decodeField a)) u) +
      d (((decodeForm g).smulRight (decodeField b)) u) = _
    have hxa : d (decodeField a) = if x then 1 else 0 := by
      rw [← hh, decodeFormCodeDot]
    have hyb : d (decodeField b) = if y then 1 else 0 := by
      rw [← hh, decodeFormCodeDot]
    rw [smulRight_apply, smulRight_apply, map_smul, map_smul, hxa, hyb]
    cases x <;> cases y <;> simp
  have hrhs : rhs ≠ 0 := by
    rintro hzero
    obtain ⟨z,rfl⟩ := hv
    have hd' : d (T z) = 0 := by
      rw [← hh, show T = packedOperator P from rfl, ← LinearMap.comp_apply, ← pullbackWord_spec]
      change decodeForm rhs z = 0
      rw [hzero, decodeForm_zero, LinearMap.zero_apply]
    exact hd hd'
  have hxy : (x || y) = true := by
    cases hx : x <;> cases hy : y <;> simp [hx, hy] at heq ⊢
    exact hrhs (decodeForm_injective (heq.trans decodeForm_zero.symm))
  have hdat : (x,y,rhs) ∈ nearEdgeEquations P a b := by
    apply List.mem_eraseDups.mpr
    refine List.mem_filterMap.mpr ⟨h,mem_allFieldWords h,?_⟩
    change (if rhs == 0 || !(x || y) then none else some (x,y,rhs)) = some (x,y,rhs)
    rw [show (rhs == 0) = false from beq_eq_false_iff_ne.mpr hrhs,hxy]
    rfl
  apply List.mem_flatMap.mpr
  refine ⟨a,ma,List.mem_flatMap.mpr ⟨b,mb,?_⟩⟩
  simp only [beq_iff_eq, hab, ite_false]
  apply List.mem_flatMap.mpr
  refine ⟨(x,y,rhs), hdat, ?_⟩
  apply List.mem_filterMap.mpr
  have test := checkRankThreeSplit_of_ranks P E hE hRest
  cases hx : x <;> cases hy : y <;> simp only [hx,hy,Bool.or_self] at heq hxy
  · contradiction
  · have eq : rhs = g := decodeForm_injective (by simpa only [Bool.false_eq_true, ite_false, ite_true, zero_add] using heq)
    exact ⟨f,mem_allFieldWords f,by simp [hx,eq,he,test]⟩
  · have eq : rhs = f := decodeForm_injective (by simpa only [Bool.false_eq_true, ite_false, ite_true, add_zero] using heq)
    exact ⟨g,mem_allFieldWords g,by simp [hx,hy,eq,he,test]⟩
  · have eq : rhs = f ^^^ g := decodeForm_injective (by simp only [ite_true, decodeForm_xor] at heq ⊢; exact heq)
    exact ⟨g,mem_allFieldWords g,by simp [hx,hy,eq,BitVec.xor_assoc,he,test]⟩

private theorem traceAdjoint_range (A : Operator) :
    range (traceAdjoint A) = (ker A).dualAnnihilator.map traceDual.symm.toLinearMap := by
  rw [traceAdjoint, range_comp, range_comp_of_range_eq_top _ (LinearEquiv.range traceDual), range_dualMap_eq_dualAnnihilator_ker]

private theorem traceExchangeWord_one (w : BitVec 49) :
    packedOperator (traceExchangeWord 1 w) = traceAdjoint (packedOperator w) := by
  have hd : decodeField (traceCovectorInv 1) = 1 := by
    rw [show traceCovectorInv 1 = 1 from by decide +kernel, decodeField_one]
  have h := traceExchangeWord_spec 1 w (hd ▸ one_ne_zero)
  ext x
  have hx := DFunLike.congr_fun h x
  change packedOperator (traceExchangeWord 1 w) x =
    (decodeField (traceCovectorInv 1))⁻¹ *
      traceAdjoint (packedOperator w) (((decodeField (traceCovectorInv 1))⁻¹)⁻¹ * x) at hx
  simpa only [hd, inv_one, one_mul] using hx

theorem rankThreeTwoSplits_complete (P E : BitVec 49)
    (hP : finrank F₂ (range (packedOperator P)) = 3)
    (hE : finrank F₂ (range (packedOperator E)) = 2)
    (hRest : finrank F₂ (range (packedOperator P + packedOperator E)) = 2) :
    E ∈ rankThreeTwoSplits P := by
  apply List.mem_eraseDups.mpr
  have hdrop : finrank F₂ (range (packedOperator P + packedOperator E)) <
      finrank F₂ (range (packedOperator P)) := by omega
  rcases RankDropGeometry.rankDropTwo_image_or_kernel _ _ hE hdrop with h | h
  · exact List.mem_append_left _ (rankThreeImageSplits_complete P E hP hE hRest h)
  · apply List.mem_append_right
    refine List.mem_map.mpr ⟨traceExchangeWord 1 E, ?_, ?_⟩
    · apply rankThreeImageSplits_complete
      · rw [traceExchangeWord_one, traceAdjoint_rank, hP]
      · rw [traceExchangeWord_one, traceAdjoint_rank, hE]
      · rw [traceExchangeWord_one, traceExchangeWord_one]
        change finrank F₂ (range (traceAdjointEquiv (packedOperator P) + traceAdjointEquiv (packedOperator E))) = 2
        rw [← map_add]
        change finrank F₂ (range (traceAdjoint (packedOperator P + packedOperator E))) = 2
        rw [traceAdjoint_rank, hRest]
      · rw [traceExchangeWord_one, traceExchangeWord_one, traceAdjoint_range, traceAdjoint_range]
        exact map_mono (dualAnnihilator_anti h)
    · apply packedOperator_injective
      rw [traceExchangeWord_one, traceExchangeWord_one, traceAdjoint_involution]

end Lemmata.GF128Rank

end

/-! TypeFiveTriangles -/

@[expose] public section

namespace Lemmata.GF128Rank

open Finset Module Submodule LinearMap

private theorem typeFiveIncident :
    incidentGroups 0 = {0, 1, 2, 6} ∧ incidentGroups 1 = {0, 3, 4, 6} ∧
    incidentGroups 2 = {1, 3, 5, 6} ∧ incidentGroups 3 = {2, 4, 5, 6} := by
  decide +kernel

theorem operator_sub_eq_add (A B : Operator) : A - B = A + B := by
  ext x
  exact CharTwo.sub_eq_add _ _

private theorem add_self_operator (A : Operator) : A + A = 0 := by
  rw [← two_smul F₂, CharTwo.two_eq_zero (R := F₂), zero_smul]

private theorem operator_rank_add_le (A B : Operator) :
    finrank F₂ (range (A + B)) ≤ finrank F₂ (range A) + finrank F₂ (range B) :=
  (finrank_mono (range_add_le A B)).trans (finrank_add_le_finrank_add_finrank _ _)

private theorem operator_rank_three_le (A B C : Operator)
    (ha : finrank F₂ (range A) = 2) (hb : finrank F₂ (range B) = 2)
    (hc : finrank F₂ (range C) = 2) (ht : finrank F₂ (range (A + B + C)) = 6) :
    DirectOperatorSummand (A + B + C) A := by
  have he : A + B + C + A = B + C := by
    calc
      A + B + C + A = A + A + (B + C) := by abel
      _ = _ := by rw [add_self_operator, zero_add]
  rw [DirectOperatorSummand, operator_sub_eq_add, he, ht, ha]
  have h₁ := operator_rank_add_le B C
  have h₂ := operator_rank_add_le A (B + C)
  rw [← add_assoc, ht] at h₂
  omega

private theorem packedExactRank_operator (w : BitVec 49) :
    packedExactRank w = finrank F₂ (range (packedOperator w)) := by
  rw [packedExactRank_spec, finrank_packedOperator]

private theorem remainingEdges_complete (q r d : BitVec 49)
    (hq : 3 ≤ finrank F₂ (range (packedOperator q)) ∧ finrank F₂ (range (packedOperator q)) ≤ 4)
    (hr : 3 ≤ finrank F₂ (range (packedOperator r)) ∧ finrank F₂ (range (packedOperator r)) ≤ 4)
    (hd : finrank F₂ (range (packedOperator d)) = 2)
    (hq' : finrank F₂ (range (packedOperator q + packedOperator d)) = 2)
    (hr' : finrank F₂ (range (packedOperator r + packedOperator d)) = 2) :
    d ∈ typeFiveRemainingEdges q r := by
  unfold typeFiveRemainingEdges typeFiveRemainingEdgesFrom prepareRemainingEdges Thunk.get
  simp only [beq_iff_eq, matrixRankNative_eq, packedRankRows_eq, packedExactRank_operator]
  split
  · rename_i hfour
    apply mem_rankTwoEdgesFast_complete _ _ _ hd _ (by simp)
    rw [DirectOperatorSummand, operator_sub_eq_add, hfour, hd, hq']
  · rename_i hnot
    split
    · rename_i hfour
      apply mem_rankTwoEdgesFast_complete _ _ _ hd _ (by simp)
      rw [DirectOperatorSummand, operator_sub_eq_add, hfour, hd, hr']
    · exact rankThreeTwoSplits_complete q d (by omega) hd hq'

private theorem typeFive_second_direct (q w : BitVec 49)
    (hr : finrank F₂ (range (packedOperator w)) = 2)
    (hq : finrank F₂ (range (packedOperator (q ^^^ w))) ≤ 4)
    (hs : finrank F₂ (range (packedOperator q)) = 6) :
    DirectOperatorSummand (packedOperator q) (packedOperator w) := by
  rw [DirectOperatorSummand,operator_sub_eq_add,hr,← packedOperator_xor,hs]
  have hsum : packedOperator (q ^^^ w) + packedOperator w = packedOperator q := by
    rw [← packedOperator_xor,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]
  have hle := operator_rank_add_le (packedOperator (q ^^^ w)) (packedOperator w)
  rw [hsum,hs,hr] at hle
  omega

private theorem typeFiveNeighbor_complete (p q w : BitVec 49)
    (hr : finrank F₂ (range (packedOperator w)) = 2)
    (hd : DirectOperatorSummand (packedOperator p) (packedOperator w))
    (hq : finrank F₂ (range (packedOperator (q ^^^ w))) ≤ 4) :
    w ∈ rankTwoEdgesAtNeighbor (matrixRankNative q) (prepareDirectEdges p) (prepareDirectEdges q) := by
  unfold rankTwoEdgesAtNeighbor
  simp only [matrixRankNative_eq, packedRankRows_eq, packedExactRank_operator, beq_iff_eq]
  split
  · rename_i h
    change w ∈ rankTwoEdgesFast p (some q)
    apply mem_rankTwoEdgesFast_complete _ _ _ hr hd
    intro q' hq'
    obtain rfl : q = q' := by simpa using hq'
    exact typeFive_second_direct _ _ hr hq h
  · split
    · rename_i h
      change w ∈ rankTwoEdgesConstrained (prepareDirectEdges p)
        ((none : Option (BitVec 49)).map prepareDirectEdges) ((some q).map prepareDirectEdges)
      apply mem_rankTwoEdgesConstrained_complete p w none (some q) hr hd (by simp)
      intro q' hq'
      obtain rfl : q = q' := by simpa using hq'
      rw [← packedOperator_xor]
      omega
    · exact mem_rankTwoEdgesFast_complete p w none hr hd (by simp)

private theorem typeFiveQuickFirstEdges_complete (p q w : BitVec 49)
    (hr : finrank F₂ (range (packedOperator w)) = 2)
    (hd : DirectOperatorSummand (packedOperator p) (packedOperator w))
    (hq : finrank F₂ (range (packedOperator (q ^^^ w))) ≤ 4) :
    w ∈ typeFiveQuickFirstEdges p q := by
  unfold typeFiveQuickFirstEdges typeFiveCachedFirstEdges
  dsimp only
  split
  · exact typeFiveNeighbor_complete _ _ _ hr hd hq
  · exact List.mem_filter.mpr ⟨typeFiveNeighbor_complete _ _ _ hr hd hq,
      decide_eq_true (by rwa [matrixRankNative_eq, packedRankRows_eq, packedExactRank_operator])⟩

private theorem typeFiveFirstEdges_complete (p q w : BitVec 49)
    (hr : finrank F₂ (range (packedOperator w)) = 2)
    (hd : DirectOperatorSummand (packedOperator p) (packedOperator w))
    (hq : finrank F₂ (range (packedOperator (q ^^^ w))) ≤ 4) :
    w ∈ typeFiveFirstEdges p q := by
  apply List.mem_filter.mpr
  exact ⟨typeFiveNeighbor_complete _ _ _ hr hd hq,
    decide_eq_true (by rwa [matrixRankNative_eq, packedRankRows_eq, packedExactRank_operator])⟩

/-- The finite triangle search contains the grouped matrices of every
type-5 family whose first residual attains rank six. -/
theorem TypeFiveStar.packedTriangle (x : Fin 4 → BitVec 7) (common : BitVec 49)
    (allowed : Fin 6 → BitVec 49 → Bool)
    {B : Fin 14 → Operator} {R : Fin 7 → Operator}
    (h : TypeFiveStar B (decodeField ∘ x) R)
    (hC : packedOperator common = R 6)
    (hSix : finrank F₂ (range (slice (decodeField (x 0)) - R 6)) = 6)
    (hAllowed : ∀ i w, packedOperator w = R (Fin.castSucc i) → allowed i w = true) :
    ∃ t, t ∈ typeFiveTrianglesFiltered x common allowed ∧ t ∈ typeFiveTrianglesQuick x common allowed ∧ ∀ g, packedOperator (typeFiveGroupWord x common t g) = R g := by
  choose w hw using fun g : Fin 7 => packedOperator_surjective (R g)
  let t : Rank13Triangle := ⟨w 0, w 1, w 3⟩
  let P := typeFiveResidual x common
  have hP (i : Fin 4) : packedOperator (P i) = slice (decodeField (x i)) - R 6 := by
    change packedOperator (sliceWord (x i) ^^^ common) = slice (decodeField (x i)) - R 6
    rw [packedOperator_xor, sliceWord_spec, hC, operator_sub_eq_add]
  obtain ⟨hi0,hi1,hi2,hi3⟩ := typeFiveIncident
  have hvertex (a b c : Fin 7) (i : Fin 4) (hi : incidentGroups i = {a,b,c,6})
      (hab : a ≠ b) (hac : a ≠ c) (ha : a ≠ 6) (hbc : b ≠ c) (hb : b ≠ 6) (hc : c ≠ 6) :
      packedOperator (P i) = R a + R b + R c := by
    have hh := h.vertexIdentity i
    rw [hi] at hh
    simp [hab,hac,ha,hbc,hb,hc,add_assoc] at hh
    rw [hP]
    change slice (decodeField (x i)) - R 6 = _
    rw [hh]
    abel
  have h0 := hvertex 0 1 2 0 hi0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 := hvertex 0 3 4 1 hi1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 := hvertex 1 3 5 2 hi2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 := hvertex 2 4 5 3 hi3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have forced (p a b c : BitVec 49)
      (hp : packedOperator p = packedOperator a + packedOperator b + packedOperator c) :
      p ^^^ a ^^^ b = c := by
    apply packedOperator_injective
    rw [packedOperator_xor, packedOperator_xor, hp]
    calc
      _ = packedOperator c + (packedOperator a + packedOperator a) +
        (packedOperator b + packedOperator b) := by abel
      _ = _ := by rw [add_self_operator, add_self_operator, add_zero, add_zero]
  have he03 : P 0 ^^^ w 0 ^^^ w 1 = w 2 := forced _ _ _ _ (by rw [h0,hw,hw,hw])
  have he13 : P 1 ^^^ w 0 ^^^ w 3 = w 4 := forced _ _ _ _ (by rw [h1,hw,hw,hw])
  have he23 : P 2 ^^^ w 1 ^^^ w 3 = w 5 := forced _ _ _ _ (by rw [h2,hw,hw,hw])
  have hr (g : Fin 7) : finrank F₂ (range (packedOperator (w g))) = 2 := by
    rw [hw]
    exact h.groupRank g
  have hSix' : finrank F₂ (range (packedOperator (P 0))) = 6 := by rwa [hP]
  have hDirect01 : DirectOperatorSummand (packedOperator (P 0)) (packedOperator (w 0)) := by
    rw [h0, hw]
    exact operator_rank_three_le _ _ _ (h.groupRank 0) (h.groupRank 1) (h.groupRank 2) (h0 ▸ hSix')
  have hDirect02 : DirectOperatorSummand (packedOperator (P 0)) (packedOperator (w 1)) := by
    have he : R 0 + R 1 + R 2 = R 1 + R 0 + R 2 := by abel
    rw [h0, hw, he]
    exact operator_rank_three_le _ _ _ (h.groupRank 1) (h.groupRank 0) (h.groupRank 2)
      (he ▸ h0 ▸ hSix')
  have hrem (a b c : Fin 7) (i : Fin 4)
      (hi : packedOperator (P i) = R a + R b + R c) :
      packedOperator (P i ^^^ w a) = R b + R c := by
    rw [packedOperator_xor, hi, hw]
    calc
      _ = (R a + R a) + (R b + R c) := by abel
      _ = _ := by rw [add_self_operator, zero_add]
  have hrem₁ := hrem 0 3 4 1 h1
  have hrem₂ := hrem 1 3 5 2 h2
  have hrem₃ := hrem 2 4 5 3 h3
  have hremRank (a b c : Fin 7) (i : Fin 4)
      (hi : packedOperator (P i ^^^ w a) = R b + R c) :
      3 ≤ finrank F₂ (range (packedOperator (P i ^^^ w a))) ∧
        finrank F₂ (range (packedOperator (P i ^^^ w a))) ≤ 4 := by
    have hu := operator_rank_add_le (R b) (R c)
    rw [h.groupRank b, h.groupRank c] at hu
    have hAdd : packedOperator (P i ^^^ w a) + packedOperator (w a) = packedOperator (P i) := by
      rw [← packedOperator_xor, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    have hle := operator_rank_add_le (packedOperator (P i ^^^ w a)) (packedOperator (w a))
    rw [hAdd,hP,hr] at hle
    have hmin := (h.residualRank i).1
    change 5 ≤ finrank F₂ (range (slice (decodeField (x i)) - R 6)) at hmin
    rw [hi] at hle ⊢
    exact ⟨by omega,hu⟩
  have hr₁ := hremRank _ _ _ _ hrem₁
  have hr₂ := hremRank _ _ _ _ hrem₂
  have hr₃ := hremRank _ _ _ _ hrem₃
  have hq : finrank F₂ (range (packedOperator (P 1 ^^^ w 0) + packedOperator (w 3))) = 2 := by
    rw [← packedOperator_xor, he13]
    exact hr 4
  have hrr : finrank F₂ (range (packedOperator (P 2 ^^^ w 1) + packedOperator (w 3))) = 2 := by
    rw [← packedOperator_xor, he23]
    exact hr 5
  have hfiltered : t ∈ typeFiveTrianglesFiltered x common allowed := by
    unfold typeFiveTrianglesFiltered
    apply List.mem_flatMap.mpr
    refine ⟨w 0,List.mem_filter.mpr ⟨typeFiveFirstEdges_complete _ _ _ (hr 0) hDirect01 hr₁.2,
      hAllowed 0 _ (hw 0)⟩,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨w 1,List.mem_filter.mpr ⟨typeFiveFirstEdges_complete _ _ _ (hr 1) hDirect02 hr₂.2,
      hAllowed 1 _ (hw 1)⟩,?_⟩
    rw [he03]
    have hc : (packedExactRank (w 2) == 2 && packedExactRank (P 3 ^^^ w 2) ≤ 4 && allowed 2 (w 2)) = true := by
      simp only [packedExactRank_operator, hr, beq_self_eq_true, Bool.true_and]
      rw [hAllowed 2 _ (hw 2),Bool.and_true]
      exact decide_eq_true hr₃.2
    dsimp only
    simp only [matrixRankNative_eq,matrixRankTwoExactly_eq,packedRankRows_eq,packedRankTwoExactlyFast_eq]
    change t ∈ (if _ then _ else _)
    rw [hc, ite_eq_left (show true = true from rfl)]
    apply List.mem_filterMap.mpr
    refine ⟨w 3,remainingEdges_complete _ _ _ hr₁ hr₂ (hr 3) hq hrr,?_⟩
    have hd := checkRankThreeSplit_of_ranks (P 1 ^^^ w 0) (w 3) (hr 3) hq
    have hb : packedExactRank (P 2 ^^^ w 1 ^^^ w 3) = 2 := by rw [he23, packedExactRank_operator, hr]
    change (if checkRankThreeSplit (P 1 ^^^ w 0) (w 3) &&
      packedExactRank ((P 2 ^^^ w 1) ^^^ w 3) == 2 && allowed 3 (w 3) &&
      allowed 4 (P 1 ^^^ w 0 ^^^ w 3) && allowed 5 (P 2 ^^^ w 1 ^^^ w 3) then
        some ⟨w 0, w 1, w 3⟩ else none) = some t
    rw [hb,he13,he23,hAllowed 3 _ (hw 3),hAllowed 4 _ (hw 4),hAllowed 5 _ (hw 5),hd]
    rfl
  refine ⟨t,hfiltered,?_,?_⟩
  · unfold typeFiveTrianglesQuick
    dsimp only
    split
    · rename_i hg
      let e01 := (typeFiveCachedFirstEdges (P 1) (prepareDirectEdges (P 0))
        (prepareDirectEdges (P 1))).filter (allowed 0)
      let e02 := (typeFiveCachedFirstEdges (P 2) (prepareDirectEdges (P 0))
        (prepareDirectEdges (P 2))).filter (allowed 1)
      let e12 := (typeFiveCachedFirstEdges (P 2) (prepareDirectEdges (P 1))
        (prepareDirectEdges (P 2))).filter (allowed 3)
      have ha : w 0 ∈ e01 := List.mem_filter.mpr
        ⟨typeFiveQuickFirstEdges_complete _ _ _ (hr 0) hDirect01 hr₁.2,hAllowed 0 _ (hw 0)⟩
      have hb : w 1 ∈ e02 := List.mem_filter.mpr
        ⟨typeFiveQuickFirstEdges_complete _ _ _ (hr 1) hDirect02 hr₂.2,hAllowed 1 _ (hw 1)⟩
      have hv1 : packedOperator (P 1) = R 3 + R 0 + R 4 := h1.trans (by abel)
      have hv2 : packedOperator (P 2) = R 3 + R 1 + R 5 := h2.trans (by abel)
      have hv3 : packedOperator (P 3) = R 4 + R 2 + R 5 := h3.trans (by abel)
      have hdirect : DirectOperatorSummand (packedOperator (P 1)) (packedOperator (w 3)) := by
        have h6 : finrank F₂ (range (packedOperator (P 1))) = 6 := by
          simpa only [matrixRankNative_eq,matrixRankTwoExactly_eq,packedRankRows_eq,packedExactRank_operator,beq_iff_eq] using hg
        rw [hw,hv1]
        exact operator_rank_three_le _ _ _ (h.groupRank 3) (h.groupRank 0) (h.groupRank 4) (hv1 ▸ h6)
      have hd : w 3 ∈ e12 := List.mem_filter.mpr
        ⟨typeFiveQuickFirstEdges_complete _ _ _ (hr 3) hdirect (hremRank _ _ _ _ (hrem 3 1 5 2 hv2)).2,
          hAllowed 3 _ (hw 3)⟩
      have hn (l : List (BitVec 49)) (w : BitVec 49) (h : w ∈ l) : l.isEmpty = false := by
        cases l <;> simp_all
      rw [show e01.isEmpty = false from hn _ _ ha,ite_eq_right (by decide : false ≠ true),
        show e02.isEmpty = false from hn _ _ hb,ite_eq_right (by decide : false ≠ true),
        show e12.isEmpty = false from hn _ _ hd,ite_eq_right (by decide : false ≠ true)]
      apply List.mem_flatMap.mpr
      refine ⟨w 0,ha,?_⟩
      let ds := e12.filter fun d =>
        let e := P 1 ^^^ w 0 ^^^ d
        matrixRankTwoExactly e && matrixRankNative (P 3 ^^^ e) ≤ 4 && allowed 4 e
      have hds : w 3 ∈ ds := by
        apply List.mem_filter.mpr
        refine ⟨hd,?_⟩
        dsimp only
        rw [he13,matrixRankTwoExactly_eq,packedRankTwoExactlyFast_eq,packedExactRank_operator,hr,
          matrixRankNative_eq,packedRankRows_eq,packedExactRank_operator,hAllowed 4 _ (hw 4)]
        exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
          ⟨rfl,decide_eq_true (hremRank _ _ _ _ (hrem 4 2 5 3 hv3)).2⟩,rfl⟩
      rw [show ds.isEmpty = false from hn _ _ hds, ite_eq_right (by decide : false ≠ true)]
      apply List.mem_flatMap.mpr
      refine ⟨w 1,hb,?_⟩
      have hc : (matrixRankTwoExactly (P 0 ^^^ w 0 ^^^ w 1) &&
          matrixRankNative (P 3 ^^^ (P 0 ^^^ w 0 ^^^ w 1)) ≤ 4 &&
          allowed 2 (P 0 ^^^ w 0 ^^^ w 1)) = true := by
        rw [he03,matrixRankTwoExactly_eq,packedRankTwoExactlyFast_eq,packedExactRank_operator,hr,
          matrixRankNative_eq,packedRankRows_eq,packedExactRank_operator,hAllowed 2 _ (hw 2)]
        exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,decide_eq_true hr₃.2⟩,rfl⟩
      rw [if_pos hc]
      refine List.mem_filterMap.mpr ⟨w 3,hds,?_⟩
      change (if matrixRankTwoExactly (P 2 ^^^ w 1 ^^^ w 3) &&
        allowed 5 (P 2 ^^^ w 1 ^^^ w 3) then some t else none) = some t
      rw [he23,matrixRankTwoExactly_eq,packedRankTwoExactlyFast_eq,packedExactRank_operator,hr,hAllowed 5 _ (hw 5)]
      rfl
    · exact hfiltered
  · intro g
    fin_cases g
    · exact hw 0
    · exact hw 1
    · change packedOperator (P 0 ^^^ w 0 ^^^ w 1) = R 2
      rw [he03,hw]
    · exact hw 3
    · change packedOperator (P 1 ^^^ w 0 ^^^ w 3) = R 4
      rw [he13,hw]
    · change packedOperator (P 2 ^^^ w 1 ^^^ w 3) = R 5
      rw [he23,hw]
    · exact hC

theorem TypeFiveStar.packedSplittings (x : Fin 4 → BitVec 7) (common : BitVec 49)
    (allowed : Fin 6 → BitVec 49 → Bool)
    {B : Fin 14 → Operator} {R : Fin 7 → Operator}
    (h : TypeFiveStar B (decodeField ∘ x) R)
    (hC : packedOperator common = R 6)
    (hSix : finrank F₂ (range (slice (decodeField (x 0)) - R 6)) = 6)
    (hB : ∀ i, IsRankOne (B i))
    (hAllowed : ∀ i w, packedOperator w = R (Fin.castSucc i) → allowed i w = true) :
    ∃ t ∈ typeFiveTrianglesQuick x common allowed, ∃ parts ∈ chooseSplittings (typeFiveGroupBox x common t),
      parts.flatten.length = 14 ∧ packedSpan parts.flatten = span F₂ (Set.range B) := by
  obtain ⟨t,_,ht,he⟩ := h.packedTriangle x common allowed hC hSix hAllowed
  obtain ⟨parts,hparts,hlen,hspan⟩ := packedGroupSplittings R h.positions (fun _ => 2)
    (typeFiveGroupWord x common t) h.cover h.groupSize (fun _ => by decide)
    (by decide +kernel) h.groupSum h.groupRank he hB
  exact ⟨t,ht,parts,hparts,hlen,hspan⟩

end Lemmata.GF128Rank

end
