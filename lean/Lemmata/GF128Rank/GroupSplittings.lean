module

public import Lemmata.GF128Rank.FastGroupFactorsCompute
public import Lemmata.GF128Rank.FastAtom
public import Lemmata.GF128Rank.TypeThreeTriangles
public import Lemmata.GF128Rank.RankThreeFactors
public import Lemmata.GF128Rank.GroupedSubsums
public import Lemmata.GF128Rank.GroupSplittingsCompute

/-! FastGroupFactors -/

@[expose] public section

namespace Lemmata.GF128Rank

private theorem readFactorColumn_ofFn (w : BitVec 49) (j : Fin 7) :
    readFactorColumn (Array.ofFn (packedColumn w)) j = packedColumn w j := by
  unfold readFactorColumn
  rw [getElem!_pos _ _ (by simpa only [Array.size_ofFn] using j.isLt),Array.getElem_ofFn]

theorem cachedFirstFormTwo_eq (w : BitVec 49) (a b : BitVec 7) :
    cachedFirstFormTwo (Array.ofFn (packedColumn w)) a b = packedFirstForm w a b := by
  unfold cachedFirstFormTwo packedFirstForm
  simp only [readFactorColumn_ofFn]

theorem cachedFirstFormThree_eq (w : BitVec 49) (a b c : BitVec 7) :
    cachedFirstFormThree (Array.ofFn (packedColumn w)) a b c = packedFirstFormThree w a b c := by
  unfold cachedFirstFormThree packedFirstFormThree
  simp only [readFactorColumn_ofFn]

theorem fastGroupRankTwoFactors_eq (w : BitVec 49) :
    fastGroupRankTwoFactors w = packedRankTwoFactors w := by
  simp only [fastGroupRankTwoFactors,packedRankTwoFactors,cachedFirstFormTwo_eq,packedAtomFast_eq]

theorem fastGroupRankThreeFactors_eq (w : BitVec 49) :
    fastGroupRankThreeFactors w = packedRankThreeFactors w := by
  simp only [fastGroupRankThreeFactors,packedRankThreeFactors,cachedFirstFormThree_eq,packedAtomFast_eq]

end Lemmata.GF128Rank

end

/-! GroupSplittings -/

@[expose] public section

namespace Lemmata.GF128Rank

open Finset LinearMap Module Submodule

private theorem rankOne_packed_word {x : BitVec 49} (h : IsRankOne (packedOperator x)) :
    ∃ a f : BitVec 7, x = packedAtom a f := by
  obtain ⟨a,f,he⟩ := (rankOne_iff_packedAtom _).mp h
  exact ⟨a,f,packedOperator_injective he⟩

/-- Every list of one, two or three rank-one terms summing to an operator
of that rank is contained in the corresponding finite option list. -/
theorem mem_orderedGroupSplittings_complete (w : BitVec 49) (xs : List (BitVec 49))
    (h₁ : 1 ≤ xs.length) (h₃ : xs.length ≤ 3)
    (hr : finrank F₂ (range (packedOperator w)) = xs.length)
    (hR : ∀ a ∈ xs, IsRankOne (packedOperator a))
    (hs : (xs.map packedOperator).sum = packedOperator w) :
    xs ∈ orderedGroupSplittings xs.length w := by
  rcases xs with _ | ⟨a, xs⟩
  · contradiction
  rcases xs with _ | ⟨b, xs⟩
  · have he : a = w := packedOperator_injective (by simpa using hs)
    simp [he, orderedGroupSplittings]
  rcases xs with _ | ⟨c, xs⟩
  · obtain ⟨u,v,rfl⟩ := rankOne_packed_word (hR a (by simp))
    obtain ⟨p,q,rfl⟩ := rankOne_packed_word (hR b (by simp))
    have he : packedAtom u v ^^^ packedAtom p q = w := packedOperator_injective
      (by rw [packedOperator_xor]; simpa using hs)
    change _ ∈ (fastGroupRankTwoFactors w).map _
    rw [fastGroupRankTwoFactors_eq]
    exact List.mem_map.mpr ⟨_, mem_packedRankTwoFactors_of_split w hr _ _ _ _ he, rfl⟩
  have hl : xs.length = 0 := by simp only [List.length_cons] at h₃; omega
  obtain rfl := List.length_eq_zero_iff.mp hl
  obtain ⟨u,v,rfl⟩ := rankOne_packed_word (hR a (by simp))
  obtain ⟨p,q,rfl⟩ := rankOne_packed_word (hR b (by simp))
  obtain ⟨r,s,rfl⟩ := rankOne_packed_word (hR c (by simp))
  have he : packedAtom u v ^^^ packedAtom p q ^^^ packedAtom r s = w := packedOperator_injective
    (by rw [packedOperator_xor, packedOperator_xor]; simpa [add_assoc] using hs)
  change _ ∈ (fastGroupRankThreeFactors w).map _
  rw [fastGroupRankThreeFactors_eq]
  exact List.mem_map.mpr ⟨_, mem_packedRankThreeFactors_complete w hr _ _ _ _ _ _ he, rfl⟩

private theorem mem_groupImage_iff (w : BitVec 49) (v : BitVec 7) :
    v ∈ (spanWords ((buildEchelon (List.ofFn (packedColumn w))).map Pivot.row)).filter (· != 0) ↔
      v ∈ packedImage w ∧ v ≠ 0 := by
  simp only [List.mem_filter, bne_iff_ne, packedImage, List.mem_eraseDups, mem_spanWords_iff,
    (buildEchelon_spec _).2]

private theorem cachedFirstFormThree_swap (cols : Array (BitVec 7)) (a b c : BitVec 7) :
    cachedFirstFormThree cols a b c = cachedFirstFormThree cols a c b := by
  unfold cachedFirstFormThree
  congr 1
  funext j
  simp only [inSpanTwo]
  ac_rfl

private theorem mem_unorderedGroupSplittings_perm (n : Nat) (w : BitVec 49)
    (xs : List (BitVec 49)) (h : xs ∈ orderedGroupSplittings n w) :
    ∃ ys ∈ unorderedGroupSplittings n w, ys.Perm xs := by
  rcases n with _ | _ | _ | _ | n
  · simp [orderedGroupSplittings] at h
  · have he : xs = [w] := by simpa [orderedGroupSplittings] using h
    exact ⟨[w], by simp [unorderedGroupSplittings], he.symm ▸ List.Perm.refl _⟩
  · obtain ⟨⟨x,y⟩,hp,rfl⟩ := List.mem_map.mp h
    unfold fastGroupRankTwoFactors at hp
    obtain ⟨a,ha,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨b,hb,hp⟩ := List.mem_filterMap.mp hp
    dsimp only at hp
    split at hp
    · contradiction
    · rename_i hne
      push Not at hne
      split at hp
      · rename_i hsum
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hp)
        have emit (a b : BitVec 7)
            (ha : a ∈ packedImage w) (hb : b ∈ packedImage w) (hoa : a ≠ 0) (hob : b ≠ 0)
            (hab : a.toNat < b.toNat)
            (hsum : packedAtomFast a (cachedFirstFormTwo (Array.ofFn (packedColumn w)) a b) ^^^
              packedAtomFast b (cachedFirstFormTwo (Array.ofFn (packedColumn w)) b a) = w) :
            [packedAtomFast a (cachedFirstFormTwo (Array.ofFn (packedColumn w)) a b),
              packedAtomFast b (cachedFirstFormTwo (Array.ofFn (packedColumn w)) b a)] ∈
              unorderedGroupSplittings 2 w := by
          exact List.mem_flatMap.mpr ⟨a,(mem_groupImage_iff w a).mpr ⟨ha,hoa⟩,
            List.mem_filterMap.mpr ⟨b,(mem_groupImage_iff w b).mpr ⟨hb,hob⟩,by simp [hab,hsum]⟩⟩
        rcases lt_or_gt_of_ne (show a.toNat ≠ b.toNat from fun h => hne.2.2 (BitVec.eq_of_toNat_eq h)) with hab | hba
        · exact ⟨_,emit a b ha hb hne.1 hne.2.1 hab hsum,List.Perm.refl _⟩
        · exact ⟨_,emit b a hb ha hne.2.1 hne.1 hba (by rw [BitVec.xor_comm,hsum]),List.Perm.swap ..⟩
      · contradiction
  · obtain ⟨⟨x,y,z⟩,hp,rfl⟩ := List.mem_map.mp h
    unfold fastGroupRankThreeFactors at hp
    obtain ⟨a,ha,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨b,hb,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨c,hc,hp⟩ := List.mem_filterMap.mp hp
    dsimp only at hp
    split at hp
    · contradiction
    · rename_i hind
      simp only [Bool.not_eq_true, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hind
      obtain ⟨⟨⟨ha0,hb0⟩,hab⟩,hind⟩ := hind
      have ⟨⟨⟨hc0,hca⟩,hcb⟩,hxor⟩ : ((c ≠ 0 ∧ c ≠ a) ∧ c ≠ b) ∧ c ≠ a ^^^ b := by
        simpa [inSpanTwo] using hind
      split at hp
      · rename_i hsum
        simp only [Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl,rfl,rfl⟩ := hp
        let factor := fun a b c => packedAtomFast a (cachedFirstFormThree (Array.ofFn (packedColumn w)) a b c)
        have sw (a b c : BitVec 7) : factor a b c = factor a c b := by
          simp only [factor, cachedFirstFormThree_swap]
        have emit (a b c : BitVec 7)
            (ha : a ∈ packedImage w) (hb : b ∈ packedImage w) (hc : c ∈ packedImage w)
            (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
            (hab : a.toNat < b.toNat) (hbc : b.toNat < c.toNat) (hx : a ^^^ b ≠ c)
            (hsum : factor a b c ^^^ factor b c a ^^^ factor c a b = w) :
            [factor a b c,factor b c a,factor c a b] ∈ unorderedGroupSplittings 3 w := by
          exact List.mem_flatMap.mpr ⟨a,(mem_groupImage_iff w a).mpr ⟨ha,ha0⟩,
            List.mem_flatMap.mpr ⟨b,(mem_groupImage_iff w b).mpr ⟨hb,hb0⟩,by
              simp only [hab, ite_true]
              exact List.mem_filterMap.mpr ⟨c,(mem_groupImage_iff w c).mpr ⟨hc,hc0⟩,by
                simp [hbc,hx,factor,hsum]⟩⟩⟩
        change (factor a b c ^^^ factor b c a ^^^ factor c a b == w) = true at hsum
        have hsum := beq_iff_eq.mp hsum
        change ∃ ys ∈ unorderedGroupSplittings 3 w, ys.Perm [factor a b c,factor b c a,factor c a b]
        have hx₁ : a ^^^ c ≠ b := by
          intro h
          apply hxor
          calc
            c = a ^^^ (a ^^^ c) := by simp [← BitVec.xor_assoc]
            _ = a ^^^ b := by rw [h]
        have hx₂ : b ^^^ c ≠ a := by
          rw [BitVec.xor_comm]
          intro h
          apply hxor
          calc
            c = (c ^^^ b) ^^^ b := by simp [BitVec.xor_assoc]
            _ = a ^^^ b := by rw [h]
        have hab' : a.toNat ≠ b.toNat := fun h => hab (BitVec.eq_of_toNat_eq h)
        have hca' : c.toNat ≠ a.toNat := fun h => hca (BitVec.eq_of_toNat_eq h)
        have hcb' : c.toNat ≠ b.toNat := fun h => hcb (BitVec.eq_of_toNat_eq h)
        have rotate (f g h : BitVec 49) : h ^^^ f ^^^ g = f ^^^ g ^^^ h := by
          rw [BitVec.xor_assoc, BitVec.xor_comm h]
        have rotate' (f g h : BitVec 49) : g ^^^ h ^^^ f = f ^^^ g ^^^ h := by
          rw [BitVec.xor_comm (g ^^^ h), ← BitVec.xor_assoc]
        have mk (f g h : BitVec 49) : [f,g,h].Perm [h,f,g] :=
          (List.Perm.cons f (List.Perm.swap h g [])).trans (List.Perm.swap h f [g])
        rcases lt_or_gt_of_ne hab' with hab' | hab'
        · rcases lt_or_gt_of_ne hcb' with hcb' | hcb'
          · rcases lt_or_gt_of_ne hca' with hca' | hca'
            · exact ⟨_,emit c a b hc ha hb hc0 ha0 hb0 hca' hab' (BitVec.xor_comm a c ▸ hx₁) (by
                exact (rotate (factor a b c) (factor b c a) (factor c a b)).trans hsum),(mk (factor a b c) (factor b c a) (factor c a b)).symm⟩
            · refine ⟨_,emit a c b ha hc hb ha0 hc0 hb0 hca' hcb' hx₁ (by
                rw [sw a c b, sw c b a, sw b a c]
                apply Eq.trans _ hsum
                ac_rfl),?_⟩
              rw [sw a c b, sw c b a, sw b a c]
              exact List.Perm.cons _ (List.Perm.swap ..)
          · exact ⟨_,emit a b c ha hb hc ha0 hb0 hc0 hab' hcb' hxor.symm hsum,List.Perm.refl _⟩
        · rcases lt_or_gt_of_ne hca' with hca' | hca'
          · rcases lt_or_gt_of_ne hcb' with hcb' | hcb'
            · refine ⟨_,emit c b a hc hb ha hc0 hb0 ha0 hcb' hab' (BitVec.xor_comm b c ▸ hx₂) (by
                rw [sw c b a, sw b a c, sw a c b]
                apply Eq.trans _ hsum
                ac_rfl),?_⟩
              rw [sw c b a, sw b a c, sw a c b]
              exact (List.Perm.swap ..).trans (mk (factor b c a) (factor c a b) (factor a b c))
            · exact ⟨_,emit b c a hb hc ha hb0 hc0 ha0 hcb' hca' hx₂ (by
                exact (rotate' (factor a b c) (factor b c a) (factor c a b)).trans hsum),mk (factor b c a) (factor c a b) (factor a b c)⟩
          · refine ⟨_,emit b a c hb ha hc hb0 ha0 hc0 hab' hca' (BitVec.xor_comm a b ▸ hxor.symm) (by
              rw [sw b a c, sw a c b, sw c b a]
              apply Eq.trans _ hsum
              ac_rfl),?_⟩
            rw [sw b a c, sw a c b, sw c b a]
            exact List.Perm.swap ..
      · contradiction
  · simp [orderedGroupSplittings] at h

private theorem chooseSplittings_ofFn_aux {d n : Nat}
    (choices : Fin n → List (List (BitVec d))) (parts : Fin n → List (BitVec d))
    (h : ∀ i, parts i ∈ choices i) : List.ofFn parts ∈ chooseSplittings (List.ofFn choices) := by
  induction n with
  | zero => simp [chooseSplittings]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    exact List.mem_flatMap.mpr ⟨parts 0, h 0, List.mem_map.mpr
      ⟨List.ofFn (parts ∘ Fin.succ), ih _ _ (fun i => h i.succ), rfl⟩⟩

theorem packedSpan_perm {xs ys : List (BitVec 49)} (h : xs.Perm ys) : packedSpan xs = packedSpan ys := by
  rw [packedSpan_eq, packedSpan_eq]
  congr 1
  ext A
  constructor <;> rintro ⟨w,hw,rfl⟩
  · exact ⟨w,h.mem_iff.mp hw,rfl⟩
  · exact ⟨w,h.mem_iff.mpr hw,rfl⟩

private theorem flatten_ofFn_perm {n : Nat} (xs ys : Fin n → List (BitVec 49))
    (h : ∀ i, (xs i).Perm (ys i)) : (List.ofFn xs).flatten.Perm (List.ofFn ys).flatten := by
  induction n with
  | zero => simp
  | succ n ih =>
    simpa only [List.ofFn_succ, List.flatten_cons, Function.comp_def] using
      (h 0).append (ih (xs ∘ Fin.succ) (ys ∘ Fin.succ) (fun i => h i.succ))

/-- Factor the supplied group words along the positions of the original
fourteen terms. The finite splitting search preserves their span. -/
theorem packedGroupSplittings {B : Fin 14 → Operator} (R : Fin 7 → Operator)
    (positions : Fin 7 → Finset (Fin 14)) (sizes : Fin 7 → ℕ) (words : Fin 7 → BitVec 49)
    (hcover : ∀ i, ∃ g, i ∈ positions g)
    (hsize : ∀ g, (positions g).card = sizes g)
    (hbound : ∀ g, 1 ≤ sizes g ∧ sizes g ≤ 3) (htotal : (∑ g, sizes g) = 14)
    (hsum : ∀ g, R g = ∑ i ∈ positions g, B i)
    (hrank : ∀ g, finrank F₂ (range (R g)) = sizes g)
    (hword : ∀ g, packedOperator (words g) = R g)
    (hB : ∀ i, IsRankOne (B i)) :
    ∃ parts ∈ chooseSplittings (List.ofFn fun g : Fin 7 => unorderedGroupSplittings (sizes g) (words g)),
      parts.flatten.length = 14 ∧ packedSpan parts.flatten = span F₂ (Set.range B) := by
  choose code hcode using fun i => packedOperator_surjective (B i)
  let order (g : Fin 7) : Fin (positions g).card ≃ (positions g) :=
    (Finset.equivFinOfCardEq rfl).symm
  let factors (g : Fin 7) := List.ofFn (fun j => code (order g j).val)
  have hlen (g : Fin 7) : (factors g).length = sizes g :=
    (List.length_ofFn).trans (hsize g)
  have hmem (g : Fin 7) : factors g ∈ orderedGroupSplittings (sizes g) (words g) := by
    rw [← hlen]
    apply mem_orderedGroupSplittings_complete
    · exact (hlen g).symm ▸ (hbound g).1
    · exact (hlen g).symm ▸ (hbound g).2
    · rw [hword, hlen, hrank]
    · intro w hw
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw
      rw [hcode]
      exact hB _
    · change ((List.ofFn fun j => code (order g j).val).map packedOperator).sum = _
      rw [hword, List.map_ofFn, List.sum_ofFn, hsum]
      simp only [Function.comp_apply, hcode]
      exact (Equiv.sum_comp (order g) (fun j => B j.val)).trans (Finset.sum_coe_sort _ _)
  choose parts hp hperm using fun g => mem_unorderedGroupSplittings_perm _ _ _ (hmem g)
  have hflat := flatten_ofFn_perm _ _ hperm
  refine ⟨List.ofFn parts, chooseSplittings_ofFn_aux _ _ hp, ?_, ?_⟩
  · rw [hflat.length_eq]
    rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
    change (∑ g : Fin 7, (factors g).length) = 14
    simp only [hlen]
    exact htotal
  · rw [packedSpan_perm hflat, packedSpan_eq]
    congr 1
    ext A
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨ws, hws, hwm⟩ := List.mem_flatten.mp hw
      obtain ⟨g,rfl⟩ := List.mem_ofFn.mp hws
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hwm
      exact ⟨(order g j).val, (hcode _).symm⟩
    · rintro ⟨i,rfl⟩
      obtain ⟨g,hg⟩ := hcover i
      obtain ⟨j,hj⟩ := (order g).surjective ⟨i,hg⟩
      have he : (order g j).val = i := congrArg Subtype.val hj
      exact ⟨code i, List.mem_flatten.mpr ⟨factors g, List.mem_ofFn.mpr ⟨g,rfl⟩,
        List.mem_ofFn.mpr ⟨j,congrArg code he⟩⟩, hcode i⟩
theorem TypeThreeStar.packedSplittingsOfTriangle (a : Rank13Anchor) (t : Rank13Triangle)
    {B : Fin 14 → Operator} {R : Fin 7 → Operator}
    (h : TypeThreeStar B (decodeField ∘ a.vertex) R)
    (hword : ∀ g, packedOperator (typeThreeGroupWord a t g) = R g)
    (hB : ∀ i, IsRankOne (B i)) :
    ∃ parts ∈ chooseSplittings (typeThreeGroupBox a t),
      parts.flatten.length = 14 ∧ packedSpan parts.flatten = span F₂ (Set.range B) := by
  have hbounds (g : Fin 7) : 1 ≤ groupedPattern3[g.val]?.getD 0 ∧
      groupedPattern3[g.val]?.getD 0 ≤ 3 := by
    revert g
    decide +kernel
  exact packedGroupSplittings R h.positions (fun g => groupedPattern3[g.val]?.getD 0)
    (typeThreeGroupWord a t) h.cover h.groupSize hbounds (by decide +kernel)
    h.groupSum h.groupRank hword hB

/-- Every original fourteen-term family belongs to the grouping and
factorization search, with equality of the original and packed spans. -/
theorem TypeThreeStar.packedSplittings (a : Rank13Anchor)
    {B : Fin 14 → Operator} {R : Fin 7 → Operator}
    (h : TypeThreeStar B (decodeField ∘ a.vertex) R)
    (hc : R 6 = (decodeForm a.common).smulRight (1 : GF128))
    (hB : ∀ i, IsRankOne (B i)) :
    ∃ t ∈ typeThreeTriangles a, ∃ parts ∈ chooseSplittings (typeThreeGroupBox a t),
      parts.flatten.length = 14 ∧ packedSpan parts.flatten = span F₂ (Set.range B) := by
  obtain ⟨t, ht, he⟩ := h.packedTriangle a hc
  have hword (g : Fin 7) : packedOperator (typeThreeGroupWord a t g) = R g := by
    by_cases hg : g = 6
    · subst g
      simp only [typeThreeGroupWord, ite_true, packedAtom_operator]
      change (decodeForm a.common).smulRight (decodeField 1) = R 6
      rw [decodeField_one, hc]
    · have hlt : g.val < 6 := by have := g.isLt; omega
      rw [typeThreeGroupWord, ite_eq_right hg]
      exact he ⟨g.val,hlt⟩
  exact ⟨t,ht,h.packedSplittingsOfTriangle a t hword hB⟩

end Lemmata.GF128Rank

end
