module

public import Lemmata.GF128Rank.RelationMaskSemantics
public import Lemmata.GF128Rank.Rank13LineGraphCompute
public import Lemmata.GF128Rank.WordTrieSpec
public import Lemmata.GF128Rank.Rank13PlaneTerminal
public import Lemmata.GF128Rank.RankThreeFactors
public import Lemmata.GF128Rank.Rank13CensusCompute
public meta import Lemmata.GF128Rank.Rank13CensusCompute
public import Mathlib.LinearAlgebra.Projection
public import Lemmata.GF128Rank.GroupedLowRank
public import Mathlib.Data.List.Sublists

/-! Rank13ProjectionOrder -/

@[expose] public section

namespace Lemmata.GF128Rank

open Finset Module Submodule

/-- Choose binary coordinates on the projected three-space and sort
the seven projected columns, retaining the reindexing of actual terms. -/
theorem ordered_projection_coordinates {Q : Type*}
    [AddCommGroup Q] [Module F₂ Q] [Module.Finite F₂ Q]
    (p : Fin 7 → Q) (h₀ : ∀ i, p i ≠ 0)
    (h₃ : finrank F₂ (span F₂ (Set.range p)) = 3) :
    ∃ (e : Equiv.Perm (Fin 7)) (w : Fin 7 → BitVec 3),
      (List.ofFn w).Pairwise (fun a b => a.toNat ≤ b.toNat) ∧ (∀ i, w i ≠ 0) ∧
      ((Function.Injective w) ↔ Function.Injective p) ∧
      ∀ s : Finset (Fin 7), (∑ i ∈ s, rowVector (w i)) = 0 ↔ (∑ i ∈ s, p (e i)) = 0 := by
  let W := span F₂ (Set.range p)
  let β := Module.finBasisOfFinrankEq F₂ W h₃
  let v (i : Fin 7) : W := ⟨p i, subset_span ⟨i,rfl⟩⟩
  let enc (i : Fin 7) : BitVec 3 := packCoordinates (β.equivFun (v i))
  let xs := List.ofFn enc
  let ys := sortMasks xs
  have hx : xs.length = 7 := List.length_ofFn
  have hperm : xs.Perm ys := (sortMasks_perm xs).symm
  have hy : ys.length = 7 := hperm.length_eq.symm.trans hx
  obtain ⟨perm, h⟩ := listPerm_reindex hperm
  let e₁ : Fin 7 ≃ Fin xs.length := finCongr hx.symm
  let e₂ : Fin 7 ≃ Fin ys.length := finCongr hy.symm
  let e : Equiv.Perm (Fin 7) := e₂.trans (perm.symm.trans e₁.symm)
  let w (i : Fin 7) := ys.get (e₂ i)
  have hw (i : Fin 7) : enc (e i) = w i := by
    have hh := h (perm.symm (e₂ i))
    rw [Equiv.apply_symm_apply] at hh
    change (List.ofFn enc)[(perm.symm (e₂ i)).val] = w i at hh
    rw [List.getElem_ofFn] at hh
    exact hh
  have hw₁ (i : Fin 7) : rowVector (w i) = β.equivFun (v (e i)) := by
    rw [← hw i]
    exact rowVector_packCoordinates _
  have hs : List.ofFn w = ys := by
    apply List.ext_getElem
    · exact List.length_ofFn.trans hy.symm
    · intro i hi hj
      simp only [List.getElem_ofFn, w, List.get_eq_getElem]
      rfl
  refine ⟨e, w, hs ▸ sortMasks_sorted xs, ?_, ?_, ?_⟩
  · intro i h
    have he := hw₁ i
    rw [h, show rowVector (0 : BitVec 3) = 0 from rowVector_zero] at he
    exact h₀ (e i) (congrArg Subtype.val
      (β.equivFun.injective (he.symm.trans β.equivFun.map_zero.symm)))
  · constructor
    · intro h i j hij
      have h' : v i = v j := Subtype.ext hij
      have he : w (e.symm i) = w (e.symm j) := by
        apply rowVector_injective
        rw [hw₁, hw₁, e.apply_symm_apply, e.apply_symm_apply, h']
      exact e.symm.injective (h he)
    · intro hp i j hij
      have he : v (e i) = v (e j) := β.equivFun.injective (by rw [← hw₁, ← hw₁, hij])
      exact e.injective (hp (congrArg Subtype.val he))
  · intro s
    have h₁ : (∑ i ∈ s, rowVector (w i)) = β.equivFun (∑ i ∈ s, v (e i)) := by
      rw [map_sum]
      exact sum_congr rfl fun i _ => hw₁ i
    have h₂ : (∑ i ∈ s, p (e i)) = W.subtype (∑ i ∈ s, v (e i)) := by
      rw [map_sum]
      rfl
    rw [h₁, h₂, ← β.equivFun.map_zero, ← W.subtype.map_zero, β.equivFun.injective.eq_iff,
      W.subtype_injective.eq_iff]

/-- Bound the rank of the lifted subsum by the number of its terms. -/
theorem rankOne_subsum_rank_le {n : ℕ} (A : Fin n → Operator) (hA : ∀ i, IsRankOne (A i))
    (s : Finset (Fin n)) :
    finrank F₂ (LinearMap.range (∑ i ∈ s, A i)) ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, show LinearMap.range (0 : Operator) = ⊥ from LinearMap.range_zero, finrank_bot]
    exact Nat.zero_le _
  | insert i s hi ih =>
    rw [sum_insert hi, card_insert_of_notMem hi]
    calc
      _ ≤ finrank F₂ (LinearMap.range (A i) ⊔ LinearMap.range (∑ j ∈ s, A j) : Submodule F₂ GF128) :=
        finrank_mono (LinearMap.range_add_le _ _)
      _ ≤ finrank F₂ (LinearMap.range (A i)) + finrank F₂ (LinearMap.range (∑ j ∈ s, A j)) :=
        finrank_add_le_finrank_add_finrank _ _
      _ ≤ s.card + 1 := by have := rankOne_rank_le_one (hA i); omega

end Lemmata.GF128Rank

end

/-! Rank13LineGraph -/

@[expose] public section

namespace Lemmata.GF128Rank

theorem WordTrie.contains_atPrefix {n : Nat} (k : Nat) (t : WordTrie (n + k))
    (x y : Nat) (hx : x < 2 ^ k) :
    (t.atPrefix k x).contains y = t.contains (2 ^ k * y + x) := by
  induction k generalizing x y with
  | zero =>
    have he : x = 0 := by omega
    simp [WordTrie.atPrefix, he]
  | succ k ih =>
    have hx' : x / 2 < 2 ^ k := by rw [Nat.pow_succ] at hx; omega
    rcases t with _ | ⟨a, b⟩
    · simp [WordTrie.atPrefix, WordTrie.contains]
    · rw [WordTrie.atPrefix, WordTrie.contains]
      have he : 2 ^ (k + 1) * y = 2 * (2 ^ k * y) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
      rw [he, show (2 * (2 ^ k * y) + x) % 2 = x % 2 by omega,
        show (2 * (2 ^ k * y) + x) / 2 = 2 ^ k * y + x / 2 by omega]
      split <;> apply ih <;> exact hx'

private theorem linePairKey_toNat {a b : BitVec 49} :
    (linePairKey a b).toNat = 2 ^ 49 * b.toNat + a.toNat := by
  rw [linePairKey, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt a.isLt,
    Nat.shiftLeft_eq, Nat.mul_comm b.toNat]

private theorem linePairKey_low (a b : BitVec 49) :
    BitVec.ofNat 49 (linePairKey a b).toNat = a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, linePairKey_toNat]
  have ha := a.isLt
  omega

private theorem linePairKey_high (a b : BitVec 49) :
    BitVec.ofNat 49 ((linePairKey a b).toNat / 2 ^ 49) = b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, linePairKey_toNat]
  have ha := a.isLt
  have hb := b.isLt
  omega

/-- The finite traversal rejects exactly when a line graph contains
all seven lines of a three-dimensional binary subspace. -/
theorem checkNoFanoPlane_iff (pairs : List (BitVec 98)) :
    checkNoFanoPlane pairs = true ↔ ∀ a b c : BitVec 49, validFanoBasis a b c = true →
      ¬ ∀ p ∈ fanoLinePairs a b c, p ∈ pairs := by
  let t := WordTrie.fromList pairs
  have hm (a b : BitVec 49) :
      b.toNat ∈ (t.atPrefix 49 a.toNat).words ↔ linePairKey a b ∈ pairs := by
    rw [WordTrie.mem_words, WordTrie.contains_atPrefix 49 _ _ _ a.isLt, ← linePairKey_toNat]
    simp only [b.isLt, true_and, t, WordTrie.contains_fromList_iff]
  simp only [checkNoFanoPlane, List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff]
  constructor
  · intro h a b c hb hp
    have h₁ : (linePairKey a b).toNat ∈ t.words :=
      (WordTrie.mem_words _ _).mpr ⟨(linePairKey a b).isLt,
        (WordTrie.contains_fromList_iff _ _).mpr (hp _ (by simp [fanoLinePairs]))⟩
    have h₂ : c.toNat ∈ (t.atPrefix 49 a.toNat).words := (hm a c).mpr (hp _ (by simp [fanoLinePairs]))
    have he := h _ h₁
    rw [linePairKey_low a b, linePairKey_high a b] at he
    have hh := he _ h₂
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hh
    exact hh.elim (fun h => by rw [hb] at h; contradiction) (fun h => by
      have h' : (fanoLinePairs a b c).all (fun p => t.contains p.toNat) = true :=
        List.all_eq_true.mpr (fun p hp' => (WordTrie.contains_fromList_iff _ _).mpr (hp p hp'))
      rw [h'] at h
      contradiction)
  · intro h ab hab c hc
    let a := BitVec.ofNat 49 ab
    let b := BitVec.ofNat 49 (ab / 2 ^ 49)
    let d := BitVec.ofNat 49 c
    change validFanoBasis a b d = false ∨ (fanoLinePairs a b d).all (fun p => t.contains p.toNat) = false
    cases hv : validFanoBasis a b d with
    | false => exact Or.inl rfl
    | true =>
      right
      apply Bool.eq_false_iff.mpr
      exact fun he => h a b d hv (fun p hp =>
        (WordTrie.contains_fromList_iff _ _).mp (List.all_eq_true.mp he _ hp))

end Lemmata.GF128Rank

end

/-! Rank13LineTerminal -/

@[expose] public section

namespace Lemmata.GF128Rank

open Finset LinearMap Module Submodule

theorem checkRank13LinePairs_iff (seed low : List (BitVec 49)) (pairs : List (BitVec 98)) :
    checkRank13LinePairs seed low pairs = true ↔
      ∀ w ∈ low, ∀ p ∈ rank13LinePairs seed w, p ∈ pairs := by
  simp only [checkRank13LinePairs, List.all_eq_true, WordTrie.contains_fromList_iff]

/-- Every rank-three operator outside the seed in its sum with the slices
is present in the supplied census. -/
def Rank13ThirdRankCoverage (seed low : List (BitVec 49)) : Prop :=
  ∀ w : BitVec 49, packedOperator w ∈ packedSpan (addPackedSlices seed) →
    packedOperator w ∉ packedSpan seed →
    finrank F₂ (range (packedOperator w)) = 3 → w ∈ low

/-- Factor the matrices in an external rank-three census. If their
projected lines do not cover a plane, the seed has no distinct-projection
extension. This uses the rank-two exclusion only to ensure that each
nonzero line lift has rank exactly three. -/
theorem rank13_distinct_extension_excluded_of_lineGraph
    (seed low : List (BitVec 49)) (pairs : List (BitVec 98)) (A : Fin 7 → Operator)
    (hQ : Rank13ExtensionQuotient (packedSpan seed) (packedSpan (addPackedSlices seed)) A)
    (hA : ∀ i, IsRankOne (A i))
    (hUnique : ∀ B ∈ packedSpan (addPackedSlices seed),
      finrank F₂ (range B) ≤ 2 → B ∈ packedSpan seed)
    (hCensus : Rank13ThirdRankCoverage seed low)
    (hPairs : checkRank13LinePairs seed low pairs = true)
    (hPlanes : checkNoFanoPlane pairs = true)
    (hDistinct : Function.Injective ((packedSpan (addPackedSlices seed)).mkQ ∘ A)) : False := by
  classical
  let U := packedSpan seed
  let S := packedSpan (addPackedSlices seed)
  let q := S.mkQ ∘ A
  let P := span F₂ (Set.range q)
  let β := Module.finBasisOfFinrankEq F₂ P hQ.projectedRank
  let v (z : BitVec 3) : P := β.equivFun.symm (rowVector z)
  let e := packedQuotientEncoding (addPackedSlices seed)
  let word (z : BitVec 3) := packCoordinates (e (v z).val)
  have hvxor (a b) : v (a ^^^ b) = v a + v b := by
    simp only [v, rowVector_xor, map_add]
  have hwordxor (a b) : word (a ^^^ b) = word a ^^^ word b := by
    apply rowVector_injective
    simp only [word, rowVector_packCoordinates, rowVector_xor, hvxor, Submodule.coe_add, map_add]
  have hvzero : v 0#3 = 0 := by simp only [v, rowVector_zero, map_zero]
  have hwordzero : word 0#3 = 0#49 := by
    apply rowVector_injective
    simp only [word, rowVector_packCoordinates, hvzero, ZeroMemClass.coe_zero, map_zero, rowVector_zero]
  have hvi : Function.Injective v := β.equivFun.symm.injective.comp rowVector_injective
  have hwi : Function.Injective word := by
    intro a b hab
    apply hvi
    apply Subtype.ext
    apply packedQuotientEncoding_injective (addPackedSlices seed)
    simpa only [word, rowVector_packCoordinates] using congrArg rowVector hab
  have hbase : validFanoBasis (word 1) (word 2) (word 4) = true := by
    change validFanoBasis (word 1#3) (word 2#3) (word 4#3) = true
    simp only [validFanoBasis, ← hwordxor, bne_iff_ne, Bool.and_eq_true]
    change ((((((word 1#3 ≠ 0#49 ∧ word 2#3 ≠ 0#49) ∧ word 4#3 ≠ 0#49) ∧
      word 1#3 ≠ word 2#3) ∧ word 1#3 ≠ word 4#3) ∧ word 2#3 ≠ word 4#3) ∧
      word (1#3 ^^^ 2#3) ≠ word 4#3)
    rw [← hwordzero]
    exact ⟨⟨⟨⟨⟨⟨hwi.ne (by decide),hwi.ne (by decide)⟩,hwi.ne (by decide)⟩,
      hwi.ne (by decide)⟩,hwi.ne (by decide)⟩,hwi.ne (by decide)⟩,hwi.ne (by decide)⟩
  have hcover := distinct_projections_cover_plane q hDistinct hQ.projectedNonzero hQ.projectedRank
  have hcoverWord (z : BitVec 3) (hz : z ≠ 0) : ∃ i, q i = (v z).val :=
    hcover _ (v z).property (fun h => hz (hvi (Subtype.ext (h.trans (congrArg Subtype.val hvzero).symm))))
  have hline (a b : BitVec 3) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
      linePairKey (word a) (word b) ∈ pairs := by
    obtain ⟨i,hi⟩ := hcoverWord a ha
    obtain ⟨j,hj⟩ := hcoverWord b hb
    obtain ⟨k,hk⟩ := hcoverWord (a ^^^ b) (fun h => hab (BitVec.xor_eq_zero_iff.mp h))
    have hn (s t : BitVec 3) {m n : Fin 7}
        (hm : q m = (v s).val) (hn : q n = (v t).val) (hne : s ≠ t) : m ≠ n := by
      intro he
      exact hne (hvi (Subtype.ext (hm.symm.trans ((congrArg q he).trans hn))))
    have hij := hn a b hi hj hab
    have hik := hn a (a ^^^ b) hi hk (by
      intro h
      apply hb
      calc
        b = a ^^^ (a ^^^ b) := by rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
        _ = 0#3 := by rw [← h, BitVec.xor_self])
    have hjk := hn b (a ^^^ b) hj hk (by
      intro h
      exact ha (by simpa [BitVec.xor_assoc] using (congrArg (· ^^^ b) h).symm))
    let K : Finset (Fin 7) := {i,j,k}
    have hcard : K.card = 3 := by simp [K, hij, hik, hjk]
    have hsumK (f : Fin 7 → Operator) : (∑ l ∈ K, f l) = f i + f j + f k := by
      simp [K, hij, hik, hjk, add_assoc]
    let W := A i + A j + A k
    have hmemS : W ∈ S := by
      apply (Quotient.mk_eq_zero S).mp
      change S.mkQ (A i + A j + A k) = 0
      rw [map_add, map_add]
      change q i + q j + q k = 0
      rw [hi, hj, hk, hvxor]
      have hz : (v a + v b) + (v a + v b) = 0 := by
        rw [← two_smul F₂, CharTwo.two_eq_zero (R := F₂), zero_smul]
      exact congrArg (fun x : P => x.val) hz
    have hmemU : W ∉ U := by
      intro hm
      have h := (Quotient.mk_eq_zero U).mpr hm
      change U.mkQ (A i + A j + A k) = 0 at h
      rw [← hsumK A, map_sum] at h
      have he : K = ∅ := independent_subsums_injective _ hQ.independent
        (h.trans sum_empty.symm)
      simp [he] at hcard
    have hr₃ : finrank F₂ (range W) = 3 := by
      have hle := rankOne_subsum_rank_le A hA K
      rw [hsumK, hcard] at hle
      change finrank F₂ (range W) ≤ 3 at hle
      have hn : ¬ finrank F₂ (range W) ≤ 2 := fun h => hmemU (hUnique W hmemS h)
      omega
    obtain ⟨ai,fi,hei⟩ := (rankOne_iff_packedAtom (A i)).mp (hA i)
    obtain ⟨aj,fj,hej⟩ := (rankOne_iff_packedAtom (A j)).mp (hA j)
    obtain ⟨ak,fk,hek⟩ := (rankOne_iff_packedAtom (A k)).mp (hA k)
    let w := packedAtom ai fi ^^^ packedAtom aj fj ^^^ packedAtom ak fk
    have hew : packedOperator w = W := by
      change packedOperator (packedAtom ai fi ^^^ packedAtom aj fj ^^^ packedAtom ak fk) = W
      rw [packedOperator_xor, packedOperator_xor, ← hei, ← hej, ← hek]
    have hw := hCensus w (hew ▸ hmemS) (hew ▸ hmemU) (hew ▸ hr₃)
    have hfact := mem_packedRankThreeFactors_complete w (hew ▸ hr₃) ai aj ak fi fj fk rfl
    have hp (s : BitVec 3) (m : Fin 7) (x : BitVec 49)
        (hm : q m = (v s).val) (he : A m = packedOperator x) :
        reduceEchelon (buildEchelon (addPackedSlices seed)) x = word s := by
      apply rowVector_injective
      rw [← packedQuotientEncoding_apply, show rowVector (word s) = e (v s).val from
        rowVector_packCoordinates _, ← hm, show S.mkQ (packedOperator x) = q m from congrArg S.mkQ he.symm]
    apply (checkRank13LinePairs_iff _ _ _).mp hPairs w hw
    exact List.mem_map.mpr ⟨_, hfact, by dsimp only; rw [hp a i _ hi hei, hp b j _ hj hej]⟩
  apply (checkNoFanoPlane_iff pairs).mp hPlanes (word 1) (word 2) (word 4) hbase
  rw [fanoLinePairs, ← hwordxor, ← hwordxor, ← hwordxor]
  change ∀ p ∈ [linePairKey (word 1) (word 2), linePairKey (word 1) (word 4),
    linePairKey (word 1) (word 6), linePairKey (word 2) (word 4), linePairKey (word 2) (word 5),
    linePairKey (word 4) (word 3), linePairKey (word 3) (word 5)], p ∈ pairs
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply hline <;> decide

end Lemmata.GF128Rank

end

/-! Rank13SinglePair -/

@[expose] public section

namespace Lemmata.GF128Rank

set_option maxHeartbeats 0

private theorem onePairShards_checked :
    ((List.range' 1 7).all onePairProjectionShard) = true := by native_decide

/-- All sorted projection patterns with one relation of weight two
satisfy the paired-line identity in their three-term relations. -/
theorem onePairProjectionTest_sorted (xs : List ℕ) (hl : xs.length = 7)
    (hs : xs.Pairwise (· ≤ ·)) (hn : ∀ x ∈ xs, 1 ≤ x ∧ x < 8) :
    onePairProjectionTest (xs.map (BitVec.ofNat 3)) = true := by
  cases xs with
  | nil => simp at hl
  | cons a xs =>
    obtain ⟨h₁,h₈⟩ := hn a (by simp)
    have ha : a ∈ List.range' 1 7 := List.mem_range'_1.mpr ⟨h₁,h₈⟩
    have hh := List.all_eq_true.mp onePairShards_checked a ha
    apply List.all_eq_true.mp hh xs
    apply (mem_sortedProjectionWords (by omega : a ≤ 8)).mpr
    exact ⟨by simpa using hl, (List.pairwise_cons.mp hs).2,
      fun u hu => ⟨(List.pairwise_cons.mp hs).1 u hu, (hn u (List.mem_cons_of_mem _ hu)).2⟩⟩

theorem permitsOnePair_iff {n : Nat} (t : BitVec n) (tags : List (BitVec n)) :
    permitsOnePair t tags = true ↔
      ∃ a b x y : BitVec n, a ∈ tags ∧ a ^^^ t ∈ tags ∧ b ∈ tags ∧ b ^^^ t ∈ tags ∧
        x ∈ tags ∧ (y = a ^^^ b ^^^ x ∨ y = a ^^^ b ^^^ x ^^^ t) ∧ y ∈ tags ∧
        [t,a,a ^^^ t,b,b ^^^ t,x,y].Nodup := by
  simp only [permitsOnePair, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨by rintro ⟨a,ha,ha',b,hb,hb',x,hx,y,hy,hy',hn⟩
            exact ⟨a,b,x,y,ha,ha',hb,hb',hx,hy,hy',hn⟩,
         by rintro ⟨a,b,x,y,ha,ha',hb,hb',hx,hy,hy',hn⟩
            exact ⟨a,ha,ha',b,hb,hb',x,hx,y,hy,hy',hn⟩⟩

theorem permitsOnePair_map {m n : Nat} (t : BitVec m) (src : List (BitVec m)) (dst : List (BitVec n))
    (f : BitVec m → BitVec n) (hi : Function.Injective f)
    (hxor : ∀ x y, f (x ^^^ y) = f x ^^^ f y)
    (hmem : ∀ w ∈ src, f w ∈ dst)
    (h : permitsOnePair t src = true) :
    permitsOnePair (f t) dst = true := by
  obtain ⟨a,b,x,y,ha,ha',hb,hb',hx,hy,hy',hn⟩ := (permitsOnePair_iff _ _).mp h
  apply (permitsOnePair_iff _ _).mpr
  refine ⟨f a,f b,f x,f y,hmem _ ha,?_,hmem _ hb,?_,hmem _ hx,?_,hmem _ hy',?_⟩
  · rw [← hxor]
    exact hmem _ ha'
  · rw [← hxor]
    exact hmem _ hb'
  · rcases hy with rfl | rfl <;> simp only [hxor] <;> tauto
  · simpa only [List.map_cons, List.map_nil, hxor] using hn.map hi

end Lemmata.GF128Rank

end

/-! Rank13TagSieve -/

@[expose] public section

namespace Lemmata.GF128Rank

open Finset LinearMap Module Submodule

/-- Nonzero seed-quotient classes represented by low-rank operators in
the sum of the seed and slice spaces. -/
def smallRankClasses (U S : Submodule F₂ Operator) (r : Nat) : Set (Operator ⧸ U) :=
  {h | h ≠ 0 ∧ ∃ A ∈ S, finrank F₂ (range A) ≤ r ∧ U.mkQ A = h}

theorem lift_relation_mem_smallRankClasses
    (U S : Submodule F₂ Operator) (A : Fin 7 → Operator)
    (hli : LinearIndependent F₂ (U.mkQ ∘ A)) (hA : ∀ i, IsRankOne (A i))
    (s : Finset (Fin 7)) (hs : s.Nonempty) (hπ : ∑ i ∈ s, S.mkQ (A i) = 0)
    (r : Nat) (hr : s.card ≤ r) :
    (∑ i ∈ s, U.mkQ (A i)) ∈ smallRankClasses U S r := by
  refine ⟨?_, ∑ i ∈ s, A i, ?_, (rankOne_subsum_rank_le A hA s).trans hr, map_sum _ _ _⟩
  · intro hn
    have he : s = ∅ := independent_subsums_injective _ hli (hn.trans sum_empty.symm)
    exact hs.ne_empty he
  · apply (Quotient.mk_eq_zero S).mp
    change S.mkQ (∑ i ∈ s, A i) = 0
    rwa [map_sum]

/-- Ordered binary relation masks inject into the actual low-rank classes,
including the combined count for weights two and three. -/
theorem rank13_short_relation_class_counts
    (U S : Submodule F₂ Operator) (A : Fin 7 → Operator)
    (hli : LinearIndependent F₂ (U.mkQ ∘ A)) (hA : ∀ i, IsRankOne (A i))
    (w : Fin 7 → BitVec 3)
    (hp : ∀ s : Finset (Fin 7), (∑ i ∈ s, rowVector (w i)) = 0 ↔
      (∑ i ∈ s, S.mkQ (A i)) = 0) :
    let m₂ := (relationMasks (List.ofFn w) 2).length
    let m₃ := (relationMasks (List.ofFn w) 3).length
    m₂ ≤ Nat.card ↥(smallRankClasses U S 2) ∧ m₂ + m₃ ≤ Nat.card ↥(smallRankClasses U S 3) := by
  classical
  let β := Module.finBasis F₂ (Operator ⧸ U)
  let : Fintype (Operator ⧸ U) := Fintype.ofEquiv _ β.equivFun.toEquiv.symm
  let l (k : ℕ) := relationMasks (List.ofFn w) k
  let tag (s : Finset (Fin 7)) := ∑ i ∈ s, U.mkQ (A i)
  have htag : Function.Injective tag := independent_subsums_injective _ hli
  have hinj (k : ℕ) : Function.Injective (fun i : Fin (l k).length =>
      tag (relationSupport ((l k).get i))) := by
    intro i j h
    exact (relationMasks_nodup _ _).get_inj_iff.mp (relationSupport_injective (htag h))
  have hmem {k r : ℕ} (i : Fin (l k).length) (hk : 0 < k) (hle : k ≤ r) :
      tag (relationSupport ((l k).get i)) ∈ smallRankClasses U S r := by
    obtain ⟨hs, hz⟩ := (mem_relationMasks_iff w k _).mp (List.get_mem (l k) i)
    have hn : (relationSupport ((l k).get i)).Nonempty := card_pos.mp (hs.symm ▸ hk)
    exact lift_relation_mem_smallRankClasses U S A hli hA _ hn ((hp _).mp hz) r (hs.symm ▸ hle)
  let f₂ (i : Fin (l 2).length) : ↥(smallRankClasses U S 2) :=
    ⟨_, hmem i (by decide) le_rfl⟩
  let f₃ : Fin (l 2).length ⊕ Fin (l 3).length → ↥(smallRankClasses U S 3) :=
    Sum.elim (fun i => ⟨_, hmem i (by decide) (by decide : 2 ≤ 3)⟩)
      (fun i => ⟨_, hmem i (by decide) le_rfl⟩)
  have h₂i : Function.Injective f₂ := fun _ _ h => hinj 2 (congrArg Subtype.val h)
  have h₃i : Function.Injective f₃ := by
    have hne (i : Fin (l 2).length) (j : Fin (l 3).length) :
        f₃ (Sum.inl i) ≠ f₃ (Sum.inr j) := by
      intro h
      have hh : tag (relationSupport ((l 2).get i)) = tag (relationSupport ((l 3).get j)) :=
        congrArg Subtype.val h
      have he := htag hh
      have hcards := congrArg Finset.card he
      rw [(mem_relationMasks_iff w 2 _).mp (List.get_mem (l 2) i) |>.1,
        (mem_relationMasks_iff w 3 _).mp (List.get_mem (l 3) j) |>.1] at hcards
      contradiction
    intro i j he
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (hinj 2 (congrArg Subtype.val he))
      | inr j => exact (hne _ _ he).elim
    | inr i =>
      cases j with
      | inl j => exact (hne _ _ he.symm).elim
      | inr j => exact congrArg Sum.inr (hinj 3 (congrArg Subtype.val he))
  exact ⟨by simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f₂ h₂i,
    by simpa only [Nat.card_sum, Nat.card_fin] using Nat.card_le_card_of_injective f₃ h₃i⟩

/-- A hypothetical repeated-projection extension passes one of the
three coarse rank-13 sieve tests. -/
theorem rank13_repeated_class_profile (U S : Submodule F₂ Operator) (A : Fin 7 → Operator)
    (hQ : Rank13ExtensionQuotient U S A) (hA : ∀ i, IsRankOne (A i))
    (hRep : ¬ Function.Injective (S.mkQ ∘ A)) :
    3 ≤ Nat.card ↥(smallRankClasses U S 2) ∨
      2 ≤ Nat.card ↥(smallRankClasses U S 2) ∧ 6 ≤ Nat.card ↥(smallRankClasses U S 3) ∨
      1 ≤ Nat.card ↥(smallRankClasses U S 2) ∧ 7 ≤ Nat.card ↥(smallRankClasses U S 3) := by
  obtain ⟨e, w, ho, hn, hi, hsum⟩ := ordered_projection_coordinates (S.mkQ ∘ A)
    hQ.projectedNonzero hQ.projectedRank
  have hcounts := repeated_short_relation_counts w ho hn (fun h => hRep (hi.mp h))
  have hl := rank13_short_relation_class_counts U S (A ∘ e)
    (hQ.independent.comp e e.injective) (fun i => hA (e i)) w hsum
  dsimp only at hcounts hl
  rcases hcounts with h | h | h <;> omega

def affineSmallRankClasses (U S : Submodule F₂ Operator) (f : (Operator ⧸ U) →ₗ[F₂] F₂) :
    Set (Operator ⧸ U) :=
  {h | h ∈ smallRankClasses U S 3 ∧ f h = 1}

/-- In the distinct case one affine hyperplane contains seven distinct
classes with representatives of rank at most three. -/
theorem rank13_distinct_class_profile (U S : Submodule F₂ Operator) (A : Fin 7 → Operator)
    (hQ : Rank13ExtensionQuotient U S A) (hA : ∀ i, IsRankOne (A i))
    (hDistinct : Function.Injective (S.mkQ ∘ A)) :
    ∃ f : (Operator ⧸ U) →ₗ[F₂] F₂, 7 ≤ Nat.card ↥(affineSmallRankClasses U S f) := by
  let v := U.mkQ ∘ A
  let β := Module.finBasis F₂ (Operator ⧸ U)
  let : Fintype (Operator ⧸ U) := Fintype.ofEquiv _ β.equivFun.toEquiv.symm
  have hp (i) : hQ.project (v i) = S.mkQ (A i) := hQ.project_mkQ _
  have he : hQ.project ∘ v = S.mkQ ∘ A := funext hp
  obtain ⟨tags, odd, hinj, htags⟩ := distinct_projection_odd_relations hQ.project v hQ.independent
    (he.symm ▸ hDistinct) (fun i => (hp i).symm ▸ hQ.projectedNonzero i) (he.symm ▸ hQ.projectedRank)
  let T := span F₂ (Set.range v)
  obtain ⟨D, hD⟩ := T.exists_isCompl
  let f := odd.comp (T.projectionOnto D hD)
  have htag (i : Fin 7) : (tags i).val ∈ affineSmallRankClasses U S f := by
    obtain ⟨ho, hz, s, hs, hval⟩ := htags i
    refine ⟨?_, ?_⟩
    · have hπ : ∑ j ∈ s, S.mkQ (A j) = 0 := by
        rw [hval, map_sum] at hz
        simpa only [hp] using hz
      rw [hval]
      exact lift_relation_mem_smallRankClasses U S A hQ.independent hA s
        (card_pos.mp (hs.symm ▸ (by decide : 0 < 3))) hπ 3 hs.le
    · change odd (T.projectionOnto D hD (tags i).val) = 1
      rwa [Submodule.projectionOnto_apply_left]
  let ft (i : Fin 7) : ↥(affineSmallRankClasses U S f) := ⟨_, htag i⟩
  refine ⟨f, ?_⟩
  have hft : Function.Injective ft := by
    intro i j he
    have h : (tags i).val = (tags j).val :=
      congrArg (fun x : ↥(affineSmallRankClasses U S f) => x.val) he
    exact hinj (Subtype.ext h)
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective ft hft

end Lemmata.GF128Rank

end

/-! Rank13Census -/

@[expose] public section

namespace Lemmata.GF128Rank

open Module Submodule LinearMap

private theorem tagSublistsAux_eq {α β : Type} (n : Nat) (xs : List α)
    (f : List α → β) (rest : List β) :
    tagSublistsAux n xs f rest = List.sublistsLenAux n xs f rest := by
  induction xs generalizing n f rest with
  | nil => cases n <;> rfl
  | cons a xs ih => cases n <;> simp [tagSublistsAux, List.sublistsLenAux, ih]

@[simp] theorem tagSublists_eq {α : Type} (n : Nat) (xs : List α) :
    tagSublists n xs = xs.sublistsLen n := tagSublistsAux_eq _ _ _ _

private noncomputable def packedTag (seed : List (BitVec 49)) (q : Operator ⧸ packedSpan seed) : BitVec 49 :=
  packCoordinates (packedQuotientEncoding seed q)

private theorem packedTag_injective (seed : List (BitVec 49)) : Function.Injective (packedTag seed) :=
  fun _ _ h => packedQuotientEncoding_injective seed (by
    simpa [packedTag] using congrArg rowVector h)

private theorem packedTag_mkQ (seed : List (BitVec 49)) (w : BitVec 49) :
    packedTag seed ((packedSpan seed).mkQ (packedOperator w)) = reduceEchelon (buildEchelon seed) w := by
  unfold packedTag
  rw [packedQuotientEncoding_apply, packCoordinates_rowVector]

private theorem class_tag_mem (seed large low : List (BitVec 49)) (r : Nat)
    (hcover : ∀ w : BitVec 49, packedOperator w ∈ packedSpan large →
      packedOperator w ∉ packedSpan seed → finrank F₂ (range (packedOperator w)) ≤ r → w ∈ low)
    (q : Operator ⧸ packedSpan seed) (hq : q ∈ smallRankClasses (packedSpan seed) (packedSpan large) r) :
    packedTag seed q ∈ rank13CensusTags seed low r := by
  obtain ⟨hn,A,hA,hr,rfl⟩ := hq
  obtain ⟨w,rfl⟩ := packedOperator_surjective A
  have hw := hcover w hA (fun h => hn ((Quotient.mk_eq_zero _).mpr h)) hr
  rw [packedTag_mkQ]
  exact List.mem_eraseDups.mpr (List.mem_map.mpr
    ⟨w,List.mem_filter.mpr ⟨hw,(packedSmallRank_iff _ _).mpr hr⟩,rfl⟩)

private theorem card_le_tag_length {α : Type*} (seed : List (BitVec 49)) (tags : List (BitVec 49))
    (tag : α → Operator ⧸ packedSpan seed) (hi : Function.Injective tag)
    (hm : ∀ x, packedTag seed (tag x) ∈ tags) :
    Nat.card α ≤ tags.length := by
  classical
  let f (x : α) : ↥tags.toFinset := ⟨_,List.mem_toFinset.mpr (hm x)⟩
  have hf : Function.Injective f := by
    intro x y he
    exact hi (packedTag_injective seed (congrArg Subtype.val he))
  calc
    Nat.card α ≤ Nat.card ↥tags.toFinset := Nat.card_le_card_of_injective f hf
    _ = tags.toFinset.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ tags.length := List.toFinset_card_le tags

private def readAffine (f : (Fin 49 → F₂) →ₗ[F₂] F₂) : (Fin 50 → F₂) →ₗ[F₂] F₂ :=
  (f.comp ((LinearMap.funLeft F₂ F₂ Fin.succ))) + LinearMap.proj 0

private theorem readAffine_tag (f : (Fin 49 → F₂) →ₗ[F₂] F₂) (w : BitVec 49) :
    readAffine f (rowVector (w ++ 1#1)) = f (rowVector w) + 1 := by
  have he : rowVector (w ++ 1#1) ∘ Fin.succ = rowVector w := by
    funext j
    change (if (w ++ 1#1).getLsbD (j.val + 1) then _ else _) = (if w.getLsbD j.val then _ else _)
    rw [BitVec.getLsbD_append]
    simp
  change f (rowVector (w ++ 1#1) ∘ Fin.succ) + rowVector (w ++ 1#1) 0 = _
  rw [he]
  have hbit : (w ++ 1#1).getLsbD 0 = true := by rw [BitVec.getLsbD_append]; rfl
  change f (rowVector w) + (if (w ++ 1#1).getLsbD 0 then 1 else 0) = _
  rw [hbit]
  rfl

private theorem readAffine_odd (f : (Fin 49 → F₂) →ₗ[F₂] F₂) :
    readAffine f (rowVector 1#50) = 1 := by
  simpa [rowVector_zero] using readAffine_tag f 0#49

private theorem checkNoAffineSeven_spec (tags : List (BitVec 49))
    (h : checkNoAffineSeven tags = true) (seed : List (BitVec 49))
    (f : (Operator ⧸ packedSpan seed) →ₗ[F₂] F₂)
    (S : Submodule F₂ Operator)
    (hc : ∀ q ∈ affineSmallRankClasses (packedSpan seed) S f, packedTag seed q ∈ tags) :
    Nat.card ↥(affineSmallRankClasses (packedSpan seed) S f) < 7 := by
  classical
  obtain ⟨inv, hinv⟩ := (packedQuotientEncoding seed).exists_leftInverse_of_injective
    (ker_eq_bot.mpr (packedQuotientEncoding_injective seed))
  let g := f.comp inv
  have hg (q : Operator ⧸ packedSpan seed) : g (rowVector (packedTag seed q)) = f q := by
    rw [packedTag, rowVector_packCoordinates]
    exact congrArg f (LinearMap.congr_fun hinv q)
  let eligible := tags.filter (fun t => decide (g (rowVector t) = 1))
  have hle : Nat.card ↥(affineSmallRankClasses (packedSpan seed) S f) ≤ eligible.length :=
    card_le_tag_length seed eligible Subtype.val Subtype.val_injective fun ⟨q,hq⟩ =>
      List.mem_filter.mpr ⟨hc q hq, decide_eq_true (by rw [hg]; exact hq.2)⟩
  by_contra ht
  have hsize : 7 ≤ eligible.length := by omega
  let seven := eligible.take 7
  have hsub : List.Sublist seven tags := (List.take_sublist _ _).trans List.filter_sublist
  have hl : seven.length = 7 := by simp [seven, Nat.min_eq_left hsize]
  have hseven : seven ∈ tagSublists 7 tags := by
    rw [tagSublists_eq]
    exact List.mem_sublistsLen.mpr ⟨hsub,hl⟩
  have hodd : (1#50 : BitVec 50) ∈ spanWords (seven.map (· ++ 1#1)) :=
    List.contains_iff_mem.mp (List.all_eq_true.mp h seven hseven)
  have hspan : rowSpan (seven.map (· ++ 1#1)) ≤ ker (readAffine g) := by
    apply span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
    have hh := List.mem_of_mem_take hw
    have hw' : g (rowVector w) = 1 := of_decide_eq_true (List.mem_filter.mp hh).2
    change rowVector (w ++ 1#1) ∈ ker (readAffine g)
    rw [LinearMap.mem_ker, readAffine_tag, hw']
    decide
  have hh := hspan ((mem_spanWords_iff _ _).mp hodd)
  rw [LinearMap.mem_ker, readAffine_odd] at hh
  exact one_ne_zero hh

private theorem packedTag_add (seed : List (BitVec 49)) (a b : Operator ⧸ packedSpan seed) :
    packedTag seed (a + b) = packedTag seed a ^^^ packedTag seed b := by
  apply rowVector_injective
  simp [packedTag, rowVector_xor]

private noncomputable def relationLift {U : Submodule F₂ Operator} (v : Fin 7 → Operator ⧸ U) :
    (Fin 7 → F₂) →ₗ[F₂] (Operator ⧸ U) :=
  ∑ i : Fin 7, (LinearMap.proj i).smulRight (v i)

private theorem relationLift_apply {U : Submodule F₂ Operator} (v : Fin 7 → Operator ⧸ U)
    (w : BitVec 7) :
    relationLift v (rowVector w) = ∑ i ∈ relationSupport w, v i := by
  unfold relationLift relationSupport
  rw [LinearMap.sum_apply, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  simp [rowVector]

private theorem checkNoRepeatedRank13_sound (seed large : List (BitVec 49)) (A : Fin 7 → Operator)
    (hQ : Rank13ExtensionQuotient (packedSpan seed) (packedSpan large) A)
    (hA : ∀ i, IsRankOne (A i))
    (pairs triples : List (BitVec 49))
    (hp : ∀ q ∈ smallRankClasses (packedSpan seed) (packedSpan large) 2, packedTag seed q ∈ pairs)
    (ht : ∀ q ∈ smallRankClasses (packedSpan seed) (packedSpan large) 3, packedTag seed q ∈ triples)
    (hc : checkNoRepeatedRank13 pairs triples = true) :
    Function.Injective ((packedSpan large).mkQ ∘ A) := by
  by_contra hn
  let U := packedSpan seed
  let S := packedSpan large
  let n₂ := Nat.card ↥(smallRankClasses U S 2)
  let n₃ := Nat.card ↥(smallRankClasses U S 3)
  have hc₂ : n₂ ≤ pairs.length := card_le_tag_length _ _ Subtype.val Subtype.val_injective
    (fun q : ↥(smallRankClasses U S 2) => hp q.val q.property)
  have hc₃ : n₃ ≤ triples.length := card_le_tag_length _ _ Subtype.val Subtype.val_injective
    (fun q : ↥(smallRankClasses U S 3) => ht q.val q.property)
  have hr : 3 ≤ n₂ ∨ 2 ≤ n₂ ∧ 6 ≤ n₃ ∨ 1 ≤ n₂ ∧ 7 ≤ n₃ :=
    rank13_repeated_class_profile U S A hQ hA hn
  cases pairs with
  | nil => simp at hc₂; omega
  | cons t pairs =>
    cases pairs with
    | nil =>
      have hlen : 7 ≤ triples.length := by simp at hc₂; omega
      have ht' : permitsOnePair t triples = false := by
        simpa [checkNoRepeatedRank13, Nat.not_lt_of_ge hlen] using hc
      obtain ⟨e,w,ho,hw,hi,hs⟩ :=
        ordered_projection_coordinates (S.mkQ ∘ A) hQ.projectedNonzero hQ.projectedRank
      have hcounts := repeated_short_relation_counts w ho hw (fun h => hn (hi.mp h))
      have hLI := hQ.independent.comp e e.injective
      have hclasses := rank13_short_relation_class_counts U S (A ∘ e) hLI (fun i => hA (e i)) w hs
      have htwo : (relationMasks (List.ofFn w) 2).length = 1 := by
        dsimp only at hcounts hclasses
        simp at hc₂
        change (relationMasks (List.ofFn w) 2).length ≤ n₂ ∧ _ at hclasses
        omega
      obtain ⟨p,hp'⟩ := List.length_eq_one_iff.mp htwo
      let F (z : BitVec 7) := packedTag seed (relationLift (U.mkQ ∘ A ∘ e) (rowVector z))
      have hF (z : BitVec 7) :
          F z = packedTag seed (∑ i ∈ relationSupport z, U.mkQ (A (e i))) := by
        dsimp only [F]
        rw [relationLift_apply]
        rfl
      have hFinj : Function.Injective F := by
        intro u v huv
        rw [hF, hF] at huv
        exact relationSupport_injective (independent_subsums_injective _ hLI (packedTag_injective _ huv))
      have hFxor (u v : BitVec 7) : F (u ^^^ v) = F u ^^^ F v := by
        dsimp only [F]
        rw [rowVector_xor, map_add, packedTag_add]
      have hclass (k : ℕ) (z : BitVec 7) (hz : z ∈ relationMasks (List.ofFn w) k) (hk : 0 < k) :
          (∑ i ∈ relationSupport z, U.mkQ (A (e i))) ∈ smallRankClasses U S k := by
        obtain ⟨hcard,hrel⟩ := (mem_relationMasks_iff w k z).mp hz
        exact lift_relation_mem_smallRankClasses U S (A ∘ e) hLI (fun i => hA (e i))
          _ (Finset.card_pos.mp (hcard.symm ▸ hk)) ((hs _).mp hrel) k hcard.le
      have hp'' : p ∈ relationMasks (List.ofFn w) 2 := by rw [hp']; simp
      have hFt : F p = t := by
        rw [hF]
        exact List.mem_singleton.mp (hp _ (hclass _ _ hp'' (by decide)))
      have htest : onePairProjectionTest (List.ofFn w) = true := by
        let ws := (List.ofFn w).map BitVec.toNat
        have hws : ws.map (BitVec.ofNat 3) = List.ofFn w := by simp [ws, Function.comp_def]
        rw [← hws]
        apply onePairProjectionTest_sorted ws (by simp [ws]) (List.pairwise_map.mpr ho)
        intro x hx
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
        have hnz : (w i).toNat ≠ 0 := fun h => hw i (BitVec.eq_of_toNat_eq h)
        exact ⟨by omega,(w i).isLt⟩
      unfold onePairProjectionTest at htest
      rw [hp'] at htest
      have hperm := permitsOnePair_map p (relationMasks (List.ofFn w) 3) triples F hFinj hFxor
        (fun z hz => by rw [hF]; exact ht _ (hclass _ _ hz (by decide))) htest
      rw [hFt, ht'] at hperm
      contradiction
    | cons s pairs =>
      cases pairs with
      | nil =>
        simp only [checkNoRepeatedRank13, decide_eq_true_eq] at hc
        simp at hc₂
        omega
      | cons => contradiction

theorem checkRank13Census_sound (seed census : List (BitVec 49))
    (hcover : ∀ w : BitVec 49, packedOperator w ∈ packedSpan (addPackedSlices seed) →
      packedOperator w ∉ packedSpan seed → finrank F₂ (range (packedOperator w)) ≤ 3 → w ∈ census)
    (hcheck : checkRank13Census seed census = true)
    (A : Fin 7 → Operator)
    (hQ : Rank13ExtensionQuotient (packedSpan seed) (packedSpan (addPackedSlices seed)) A)
    (hA : ∀ i, IsRankOne (A i)) : False := by
  let low := filterSplitCensus seed census
  let pairs := rank13CensusTags seed low 2
  let triples := rank13CensusTags seed low 3
  have hc (w : BitVec 49) (hS : packedOperator w ∈ packedSpan (addPackedSlices seed))
      (hU : packedOperator w ∉ packedSpan seed) (hR : finrank F₂ (range (packedOperator w)) ≤ 3) :
      w ∈ low := (mem_filterSplitCensus _ _ _).mpr ⟨hcover w hS hU hR,hU,hS⟩
  have hc₂ := class_tag_mem seed (addPackedSlices seed) low 2
    (fun w hS hU hr => hc w hS hU (hr.trans (by decide)))
  have hc₃ := class_tag_mem seed (addPackedSlices seed) low 3 hc
  change (checkNoRepeatedRank13 pairs triples &&
    (checkNoAffineSeven triples ||
      (pairs.isEmpty && checkNoFanoPlane (low.flatMap (rank13LinePairs seed))))) = true at hcheck
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hcheck
  obtain ⟨hrep,hfinal⟩ := hcheck
  have hd := checkNoRepeatedRank13_sound seed _ A hQ hA pairs triples hc₂ hc₃ hrep
  rcases hfinal with hAffine | ⟨hPairs,hPlanes⟩
  · obtain ⟨f,hf⟩ := rank13_distinct_class_profile _ _ A hQ hA hd
    exact (not_lt_of_ge hf) (checkNoAffineSeven_spec triples hAffine seed f _
      (fun q hq => hc₃ q hq.1))
  · have hUnique (B : Operator) (hB : B ∈ packedSpan (addPackedSlices seed))
        (hR : finrank F₂ (range B) ≤ 2) : B ∈ packedSpan seed := by
      by_contra hn
      let q := (packedSpan seed).mkQ B
      have hq : q ≠ 0 := fun hz => hn ((Quotient.mk_eq_zero _).mp hz)
      have hh := hc₂ q ⟨hq,B,hB,hR,rfl⟩
      have hnil : pairs = [] := List.isEmpty_iff.mp hPairs
      change packedTag seed q ∈ pairs at hh
      simp [hnil] at hh
    apply rank13_distinct_extension_excluded_of_lineGraph seed low
      (low.flatMap (rank13LinePairs seed)) A hQ hA hUnique
    · exact fun w hS hU hR => hc w hS hU hR.le
    · apply (checkRank13LinePairs_iff _ _ _).mpr
      exact fun w hw p hp => List.mem_flatMap.mpr ⟨w,hw,hp⟩
    · exact hPlanes
    · exact hd

end Lemmata.GF128Rank

end
