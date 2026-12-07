module

public import Lemmata.GF128Rank.TypeThreeNormalize
public import Lemmata.GF128Rank.TypeFiveReindex
public import Lemmata.GF128Rank.TypeThreeTraceCompute
public import Lemmata.GF128Rank.TraceConjugation
public import Lemmata.GF128Rank.GroupSplittings
public import Lemmata.GF128Rank.TypeFiveTriangles
public import Lemmata.GF128Rank.GroupExclusion
public import Lemmata.GF128Rank.Rank14EnumerationCompute
public import Lemmata.GF128Rank.AnchorAgenda
public import Lemmata.GF128Rank.ListReindex
public import Lemmata.GF128Rank.TypeFivePlaneFeasible

/-! TypeThreeOrder -/

@[expose] public section

namespace Lemmata.GF128Rank

open Module Finset LinearMap

private def swapInner : Equiv.Perm (Fin 4) := Equiv.swap 1 2
private def swapTight : Equiv.Perm (Fin 3) := Equiv.swap 1 2

private theorem swapInner_tight (i : Fin 3) :
    swapInner i.castSucc = (swapTight i).castSucc := by
  revert i
  decide +kernel

private theorem swapInner_ranks (g : Fin 7) :
    groupedPattern3[(permuteTetrahedronGroup swapInner g).val]?.getD 0 = groupedPattern3[g.val]?.getD 0 := by
  revert g
  decide +kernel

private theorem swapInner_labels (i : Fin 3) (j : Fin 4) (h : i.castSucc ≠ j) :
    permuteTetrahedronGroup swapInner (tetrahedronEdgeLabel i.castSucc j) =
      tetrahedronEdgeLabel (swapInner i.castSucc) (swapInner j) := by
  revert i j
  decide +kernel

private noncomputable def TypeThreeStar.swap {B : Fin 14 → Operator} {x : Fin 4 → GF128} {R : Fin 7 → Operator}
    (h : TypeThreeStar B x R) :
    TypeThreeStar B (x ∘ swapInner) (R ∘ permuteTetrahedronGroup swapInner) where
  positions := h.positions ∘ permuteTetrahedronGroup swapInner
  cover i := by
    obtain ⟨g,hg⟩ := h.cover i
    obtain ⟨j,rfl⟩ := (Finite.injective_iff_surjective.mp (permuteTetrahedronGroup_injective swapInner)) g
    exact ⟨j,hg⟩
  disjoint i j hij := h.disjoint _ _ ((permuteTetrahedronGroup_injective swapInner).ne hij)
  vertexInjective := h.vertexInjective.comp swapInner.injective
  vertexNonzero i := h.vertexNonzero (swapInner i)
  vertexSum := (Equiv.sum_comp swapInner x).trans h.vertexSum
  groupSize i := (h.groupSize _).trans (swapInner_ranks i)
  groupSum i := h.groupSum _
  groupRank i := (h.groupRank _).trans (swapInner_ranks i)
  vertexIdentity i := by
    change slice (x (swapInner i)) = ∑ g ∈ incidentGroups i, R (permuteTetrahedronGroup swapInner g)
    rw [← Finset.sum_image (fun _ _ _ _ h => permuteTetrahedronGroup_injective swapInner h),
      permuteTetrahedronGroup_cover]
    exact h.vertexIdentity _
  commonDirect i := by
    change DirectOperatorSummand (slice (x (swapInner i.castSucc))) (R 6)
    rw [swapInner_tight]
    exact h.commonDirect _
  edgeDirect i j hij := by
    change DirectOperatorSummand (slice (x (swapInner i.castSucc)) - R 6)
      (R (permuteTetrahedronGroup swapInner (tetrahedronEdgeLabel i.castSucc j)))
    rw [swapInner_labels i j hij,swapInner_tight]
    exact h.edgeDirect _ _ (by rw [← swapInner_tight]; exact swapInner.injective.ne hij)

theorem TypeThreeStar.orderInner (a : Rank13Anchor) {B : Fin 14 → Operator} {R : Fin 7 → Operator}
    (h : TypeThreeStar B (decodeField ∘ a.vertex) R) :
    ∃ (a' : Rank13Anchor) (R' : Fin 7 → Operator),
      (List.ofFn a'.vertex).Perm (List.ofFn a.vertex) ∧ a'.common = a.common ∧ R' 6 = R 6 ∧
        a'.x1.toNat ≤ a'.x2.toNat ∧ Nonempty (TypeThreeStar B (decodeField ∘ a'.vertex) R') := by
  by_cases ho : a.x1.toNat ≤ a.x2.toNat
  · exact ⟨a,R,List.Perm.refl _,rfl,rfl,ho,⟨h⟩⟩
  let a' : Rank13Anchor := ⟨a.x0,a.x2,a.x1,a.x3,a.common⟩
  have he : a'.vertex = a.vertex ∘ swapInner := by
    funext i
    fin_cases i <;> rfl
  refine ⟨a',R ∘ permuteTetrahedronGroup swapInner,?_,rfl,rfl,by exact (Nat.le_of_not_ge ho),⟨?_⟩⟩
  · simp only [List.ofFn_succ,List.ofFn_zero]
    exact (List.Perm.swap _ _ _).cons _
  · rw [he]
    exact h.swap

end Lemmata.GF128Rank

end

/-! TypeThreeTrace -/

@[expose] public section

namespace Lemmata.GF128Rank

open Module LinearMap

private theorem traceExchanged_involution (a : Rank13Anchor) (t : Rank13Triangle)
    (hd : decodeField (traceCovectorInv a.common) ≠ 0) :
    (t.traceExchanged a.common).traceExchanged a.common = t := by
  have he (w : BitVec 49) :
      traceExchangeWord a.common (traceExchangeWord a.common w) = w := by
    apply packedOperator_injective
    rw [traceExchangeWord_spec _ _ hd,traceExchangeWord_spec _ _ hd]
    exact conjugateAdjoint_involution (decodeField (traceCovectorInv a.common)) hd (packedOperator w)
  cases t
  simp only [Rank13Triangle.traceExchanged,he]

/-- At least one of the two trace-axis orders of a normalized type-3
family is selected by the comparison on the three independent edges. -/
theorem typeThree_trace_family (a : Rank13Anchor) {B : Fin 14 → Operator} {R : Fin 7 → Operator}
    (h : TypeThreeStar B (decodeField ∘ a.vertex) R)
    (hc : R 6 = (decodeForm a.common).smulRight (1 : GF128))
    (hR : ∀ i, IsRankOne (B i)) :
    ∃ (H : Operator ≃ₗ[F₂] Operator) (t : Rank13Triangle) (parts : List (List (BitVec 49))),
      (∀ A, finrank F₂ (range (H A)) = finrank F₂ (range A)) ∧
      sliceSpace.map H.toLinearMap = sliceSpace ∧
      t ∈ typeThreeTriangles a ∧ typeThreeTraceFirst a t = true ∧
      parts ∈ chooseSplittings (typeThreeGroupBox a t) ∧ parts.flatten.length = 14 ∧
      packedSpan parts.flatten = Submodule.span F₂ (Set.range (H ∘ B)) := by
  have hw (t : Rank13Triangle) (T : Fin 7 → Operator)
      (h0 : T 6 = (decodeForm a.common).smulRight (1 : GF128))
      (hs : ∀ g : Fin 6, packedOperator ((t.edges a)[g.val]?.getD 0) = T g.castSucc)
      (g : Fin 7) : packedOperator (typeThreeGroupWord a t g) = T g := by
    by_cases hg : g = 6
    · subst g
      simp only [typeThreeGroupWord,ite_true,packedAtom_operator]
      change (decodeForm a.common).smulRight (decodeField 1) = T 6
      rw [decodeField_one,h0]
    · have hlt : g.val < 6 := by have := g.isLt; omega
      rw [typeThreeGroupWord,ite_eq_right hg]
      exact hs ⟨g.val,hlt⟩
  obtain ⟨t,ht,he⟩ := h.packedTriangle a hc
  by_cases hfirst : typeThreeTraceFirst a t = true
  · obtain ⟨parts,hp,hl,hs⟩ := h.packedSplittingsOfTriangle a t (hw t R hc he) hR
    exact ⟨LinearEquiv.refl _ _,t,parts,fun _ => rfl,Submodule.map_id _,ht,hfirst,hp,hl,hs⟩
  let d := decodeField (traceCovectorInv a.common)
  have hn : traceCovectorInv a.common ≠ 0 := by
    intro hz
    apply hfirst
    simp [typeThreeTraceFirst,hz]
  have hd : d ≠ 0 := fun h => hn (decodeField_injective (h.trans decodeField_zero.symm))
  let H := conjugateAdjoint d hd
  have hr := conjugateAdjoint_rank d hd
  have hslice := conjugateAdjoint_slice d hd
  have hcomm : (H ∘ R) 6 = (decodeForm a.common).smulRight (1 : GF128) := by
    change H (R 6) = _
    rw [hc, ← traceDual.apply_symm_apply (decodeForm a.common), ← traceCovectorInv_spec]
    exact typeThree_trace_exchange_common d hd
  have norm : TypeThreeStar (H ∘ B) (decodeField ∘ a.vertex) (H ∘ R) :=
    h.transport H (LinearEquiv.refl _ _) hr hslice
  have hR' (i) : IsRankOne ((H ∘ B) i) :=
    (rankOne_iff_finrank_range_le_one _).mpr ((hr (B i)).symm ▸ (rankOne_iff_finrank_range_le_one _).mp (hR i))
  obtain ⟨s,hs,es⟩ := norm.packedTriangle a hcomm
  have hk (i : Fin 6) :
      (s.edges a)[i.val]?.getD 0 = traceExchangeWord a.common ((t.edges a)[i.val]?.getD 0) := by
    apply packedOperator_injective
    rw [es i,traceExchangeWord_spec _ _ hd,he i]
    rfl
  have hst : s = t.traceExchanged a.common := by
    have h1 : s.edge01 = (t.traceExchanged a.common).edge01 := hk 0
    have h2 : s.edge02 = (t.traceExchanged a.common).edge02 := hk 1
    have h3 : s.edge12 = (t.traceExchanged a.common).edge12 := hk 3
    cases t
    cases s
    simp_all [Rank13Triangle.traceExchanged]
  have hfirst' : typeThreeTraceFirst a s = true := by
    rw [hst,typeThreeTraceFirst,traceExchanged_involution _ _ hd]
    simp only [beq_iff_eq,hn,ite_false,decide_eq_true_eq]
    simp only [typeThreeTraceFirst,beq_iff_eq,hn,ite_false,decide_eq_true_eq] at hfirst
    exact Nat.le_of_not_ge hfirst
  obtain ⟨parts,hp,hl,hS⟩ := norm.packedSplittingsOfTriangle a s (hw s _ hcomm es) hR'
  exact ⟨H,s,parts,hr,conjugateAdjoint_slices _ _,hs,hfirst',hp,hl,hS⟩

end Lemmata.GF128Rank

end

/-! Rank14Apply -/

@[expose] public section

namespace Lemmata.GF128Rank

open Module Submodule LinearMap

def Rank14BoxExcludes (groups : SplitBox) : Prop :=
  ∀ parts ∈ chooseSplittings groups, parts.flatten.length = 14 →
    finrank F₂ (packedSpan parts.flatten ⊓ sliceSpace : Submodule F₂ Operator) = 3 →
    ExcludesPackedSeed parts.flatten

private theorem restrictedAlgorithm_intersection (p : List Nat) (B : Fin 14 → Operator)
    (hzero : Rank13ZeroFibreExclusion) (hB : RestrictedAlgorithm p B) (hLI : LinearIndependent F₂ B) :
    finrank F₂ (RestrictedSpan B ⊓ sliceSpace : Submodule F₂ Operator) = 3 := by
  obtain ⟨e,a,b,c,he,hterms,_,hmul,_⟩ := hB
  have hh : range (slice.comp e) ≤ span F₂ (Set.range B) := by
    rintro _ ⟨x,rfl⟩
    apply (mem_span_range_iff_exists_fun F₂).mpr
    refine ⟨fun i => a i x, ?_⟩
    ext y
    simpa [hterms, ← mul_smul] using (hmul x y).symm
  exact rank14_intersection_eq_three_of_rank13_zero hzero B hLI
    (fun i => ⟨b i,c i,hterms i⟩) e he hh

private theorem intersection_after_symmetry (G : Operator ≃ₗ[F₂] Operator) (U : Submodule F₂ Operator)
    (hV : sliceSpace.map G.toLinearMap = sliceSpace) :
    finrank F₂ (U.map G.toLinearMap ⊓ sliceSpace : Submodule F₂ Operator) =
      finrank F₂ (U ⊓ sliceSpace : Submodule F₂ Operator) := by
  have he : (U ⊓ sliceSpace).map G.toLinearMap = U.map G.toLinearMap ⊓ sliceSpace := by
    conv_rhs => rw [← hV]
    apply le_antisymm
    · exact le_inf (map_mono inf_le_left) (map_mono inf_le_right)
    · rintro x ⟨⟨a,ha,ha'⟩,⟨b,hb,hb'⟩⟩
      have hh : a = b := G.injective (ha'.trans hb'.symm)
      exact ⟨a,⟨ha,hh ▸ hb⟩,ha'⟩
  rw [← he]
  exact G.finrank_map_eq _

private theorem packedSpan_intersection_normalized (p : List Nat) (B : Fin 14 → Operator)
    (G : Operator ≃ₗ[F₂] Operator) (rows : List (BitVec 49))
    (hzero : Rank13ZeroFibreExclusion) (hB : RestrictedAlgorithm p B) (hLI : LinearIndependent F₂ B)
    (hSlices : sliceSpace.map G.toLinearMap = sliceSpace)
    (hspan : packedSpan rows = span F₂ (Set.range (G ∘ B))) :
    finrank F₂ (packedSpan rows ⊓ sliceSpace : Submodule F₂ Operator) = 3 := by
  have he : packedSpan rows = (RestrictedSpan B).map G.toLinearMap := by
    rw [hspan, RestrictedSpan, Submodule.map_span, Set.range_comp]
    rfl
  rw [he, intersection_after_symmetry G _ hSlices]
  exact restrictedAlgorithm_intersection p B hzero hB hLI

theorem typeThreeCommonEligible (a : Rank13Anchor) {B : Fin 14 → Operator} {R : Fin 7 → Operator}
    (h : TypeThreeStar B (decodeField ∘ a.vertex) R)
    (hc : R 6 = (decodeForm a.common).smulRight (1 : GF128)) :
    checkAnchorCommon [a.x0,a.x1,a.x2] a.common = true := by
  have hf : decodeForm a.common ≠ 0 := by
    intro hz
    have hh := h.groupRank 6
    rw [hc, hz, show (0 : GF128 →ₗ[F₂] F₂).smulRight (1 : GF128) = 0 by ext y; simp,
      LinearMap.range_zero, finrank_bot] at hh
    contradiction
  have he (i : Fin 3) : decodeForm a.common (decodeField (a.vertex i.castSucc))⁻¹ = 1 := by
    have hh := h.commonDirect i
    rw [hc] at hh
    exact normalized_common_eval_inv _ (h.vertexNonzero _) _ hf hh
  exact (checkAnchorCommon_iff _ _).mpr (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact he 0
    · exact he 1
    · exact he 2)

def TypeThreeCheckedBoxes : Prop :=
  ∀ (a : Rank13Anchor) (b c : BitVec 7), (b,c) ∈ planeRepresentatives →
    (List.ofFn a.vertex).Perm (wordPlane b c) →
    a.x1.toNat ≤ a.x2.toNat →
    checkAnchorCommon [a.x0,a.x1,a.x2] a.common = true →
    ∀ t ∈ typeThreeTriangles a, typeThreeTraceFirst a t = true → Rank14BoxExcludes (typeThreeGroupBox a t)

theorem excludesExtensions_typeThree_checked (hzero : Rank13ZeroFibreExclusion)
    (h : TypeThreeCheckedBoxes) : ExcludesExtensions 14 type3Profile := by
  intro B A hB hA hs hli
  have hR (i : Fin 14) : IsRankOne (B i) := by
    obtain ⟨_,_,b,c,_,he,_,_,_⟩ := hB
    exact ⟨b i,c i,he i⟩
  obtain ⟨x,R,⟨star⟩⟩ := typeThree_star_of_restriction B hB
  obtain ⟨a,b,c,G,hbc,hverts,hRank,hSlices,hcommon,⟨normalized⟩⟩ := typeThree_normalize star
  have hR' (i : Fin 14) : IsRankOne ((G ∘ B) i) :=
    (rankOne_iff_finrank_range_le_one _).mpr (by
      change finrank F₂ (range (G (B i))) ≤ 1
      rw [hRank]
      exact (rankOne_iff_finrank_range_le_one _).mp (hR i))
  obtain ⟨a',rr,hv',hf',hr',ho,⟨norm'⟩⟩ := normalized.orderInner a
  have hc' : rr 6 = (decodeForm a'.common).smulRight (1 : GF128) := by rw [hr',hf']; exact hcommon
  obtain ⟨H,t,parts,hHr,hHV,ht,htrace,hparts,hlen,hspan⟩ := typeThree_trace_family a' norm' hc' hR'
  let K := G.trans H
  have hKr (A) : finrank F₂ (range (K A)) = finrank F₂ (range A) :=
    (hHr _).trans (hRank A)
  have hKV : sliceSpace.map K.toLinearMap = sliceSpace := by
    change sliceSpace.map (H.toLinearMap.comp G.toLinearMap) = sliceSpace
    rw [Submodule.map_comp,hSlices,hHV]
  have hi := packedSpan_intersection_normalized _ B K parts.flatten hzero hB (linearIndependent_sum.mp hli).1 hKV hspan
  exact (h a' b c hbc (hv'.trans hverts) ho (typeThreeCommonEligible a' norm' hc') t ht htrace parts hparts hlen hi).of_symmetry
    hlen B A K hKr hKV hspan.symm hA hs hli

def TypeFiveCheckedBoxes : Prop :=
  ∀ (b c : BitVec 7), (b,c) ∈ planeRepresentatives → typeFivePlaneFeasible b c = true →
    ∀ r ∈ imagePlaneRepresentatives, ∀ f g : BitVec 7,
    g ∈ typeFiveSecondForms (wordPlane b c) r f →
    let common := typeFiveCommonWord r f g
    let x := typeFiveOrderedVertex (wordPlane b c) common
    packedExactRank common = 2 →
    rankSixVertex common (x 0) = true →
    typeFiveTraceFirst r f g = true →
    ∀ t ∈ typeFiveTrianglesQuick x common (typeFiveEdgeFilter b c x), Rank14BoxExcludes (typeFiveGroupBox x common t)

private theorem orderedVertexList_eq (b c : BitVec 7) (common : BitVec 49) :
    List.ofFn (typeFiveOrderedVertex (wordPlane b c) common) =
      typeFiveVertexOrder (wordPlane b c) common := by
  generalize he : typeFiveVertexOrder (wordPlane b c) common = xs
  have hp : (typeFiveVertexOrder (wordPlane b c) common).Perm (wordPlane b c) :=
    List.filter_append_perm _ _
  rw [he] at hp
  have hlen : xs.length = 4 := hp.length_eq
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi hj
    rw [List.getElem_ofFn]
    unfold typeFiveOrderedVertex
    rw [he, List.getElem?_eq_getElem hj]
    rfl

theorem excludesExtensions_typeFive_checked
    (h13 : ExcludesExtensions 13 [1, 2, 2, 2, 2, 2, 2]) (hzero : Rank13ZeroFibreExclusion)
    (h : TypeFiveCheckedBoxes) : ExcludesExtensions 14 groupedPattern5 := by
  intro B A hB hA hs hli
  have hR (i : Fin 14) : IsRankOne (B i) := by
    obtain ⟨_,_,b,c,_,he,_,_,_⟩ := hB
    exact ⟨b i,c i,he i⟩
  obtain ⟨x,R,⟨star⟩⟩ := typeFive_star_of_restriction h13 B A hB hA hli hs
  obtain ⟨state,hmin⟩ := TypeFiveNormalized.exists_minimal (TypeFiveNormalized.exists_of_star star)
  have htrace := state.traceFirst hmin
  let b := state.b
  let c := state.c
  let r := state.r
  let f := state.f
  let g := state.g
  let G := state.symmetry
  let words := state.words
  let R' := state.groups
  have hbc : (b,c) ∈ planeRepresentatives := state.plane
  have hverts : (List.ofFn words).Perm (wordPlane b c) := state.vertices
  have hr : r ∈ imagePlaneRepresentatives := state.image
  have hRank := state.ranks
  have hSlices := state.slices
  have normalized : TypeFiveStar (G ∘ B) (decodeField ∘ words) R' := state.star
  let common := typeFiveCommonWord r f g
  let ordered := typeFiveOrderedVertex (wordPlane b c) common
  have hC : packedOperator common = R' 6 := state.common
  have hp : (List.ofFn ordered).Perm (wordPlane b c) := by
    change (List.ofFn (typeFiveOrderedVertex (wordPlane b c) common)).Perm _
    rw [orderedVertexList_eq]
    exact List.filter_append_perm _ _
  have hpw := hp.trans hverts.symm
  obtain ⟨p,hp'⟩ := listPerm_reindex hpw
  have hw (i : Fin 4) : ordered i = words (p i) := by
    have hh := hp' i
    change (List.ofFn ordered)[i.val] = (List.ofFn words)[(p i).val] at hh
    simp only [List.getElem_ofFn] at hh
    exact hh
  have hrw : ordered = words ∘ p := funext hw
  let rr := R' ∘ permuteTetrahedronGroup p
  have hstar : TypeFiveStar (G ∘ B) (decodeField ∘ ordered) rr := by
    rw [hrw]
    exact normalized.reindex p
  have hpack (w : BitVec 7) : packedExactRank (sliceWord w ^^^ common) =
      finrank F₂ (range (slice (decodeField w) - R' 6)) := by
    rw [packedExactRank_spec, ← finrank_packedOperator, packedOperator_xor,
      sliceWord_spec,hC,← operator_sub_eq_add]
  have hgood : rankSixVertex common (ordered 0) = true := by
    obtain ⟨i,hi⟩ := normalized.someRankSix
    have hm : words i ∈ wordPlane b c := hverts.mem_iff.mp (List.mem_ofFn.mpr ⟨i,rfl⟩)
    have hgi : rankSixVertex common (words i) = true := by
      unfold rankSixVertex
      rw [matrixRankNative_eq, packedRankRows_eq, hpack]
      exact beq_iff_eq.mpr hi
    have hh := List.mem_filter.mpr ⟨hm,hgi⟩
    generalize he : (wordPlane b c).filter (rankSixVertex common) = ys at hh
    cases ys with
    | nil => simp at hh
    | cons w ws =>
      have hw : rankSixVertex common w = true :=
        (List.mem_filter.mp (he ▸ List.mem_cons_self)).2
      have hord : ordered 0 = w := by
        change ((typeFiveVertexOrder (wordPlane b c) common)[0]?).getD 0 = w
        simp [typeFiveVertexOrder, he]
      exact hord ▸ hw
  have hSix : finrank F₂ (range (slice (decodeField (ordered 0)) - rr 6)) = 6 := by
    unfold rankSixVertex at hgood
    rw [matrixRankNative_eq, packedRankRows_eq, hpack] at hgood
    exact beq_iff_eq.mp hgood
  have hcRank : packedExactRank common = 2 := by
    rw [packedExactRank_spec, ← finrank_packedOperator, hC]
    exact normalized.groupRank 6
  have hg : g ∈ typeFiveSecondForms (wordPlane b c) r f := by
    have hh : imagePlaneRepresentatives.all (fun r => r != 0 && r != 1) = true := by decide +kernel
    have hne := List.all_eq_true.mp hh r hr
    simp only [Bool.and_eq_true,bne_iff_ne] at hne
    refine (mem_typeFiveSecondForms_iff _ _ _ _ ?_ hne.1 hne.2).mpr ?_
    · intro u hu hzero
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (hp.mem_iff.mpr hu)
      apply hstar.vertexNonzero j
      change decodeField (ordered j) = 0
      rw [hzero, decodeField_zero]
    · intro u hu
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (hp.mem_iff.mpr hu)
      have hRj := (hstar.residualRank j).2
      change finrank F₂ (range (slice (decodeField (ordered j)) - R' 6)) ≤ 6 at hRj
      have hcommon : R' 6 = (decodeForm f).smulRight (1 : GF128) + (decodeForm g).smulRight (decodeField r) := by
        rw [← hC]
        change packedOperator (packedAtom 1 f ^^^ packedAtom r g) = _
        rw [packedOperator_xor,packedAtom_operator,packedAtom_operator]
        change (decodeForm f).smulRight (decodeField 1) + _ = _
        rw [decodeField_one]
        rfl
      rw [hcommon] at hRj
      exact hRj
  have hR' (j : Fin 14) : IsRankOne ((G ∘ B) j) :=
    (rankOne_iff_finrank_range_le_one _).mpr (by
      change finrank F₂ (range (G (B j))) ≤ 1
      rw [hRank]
      exact (rankOne_iff_finrank_range_le_one _).mp (hR j))
  have hAllowed := state.edgeFilter hmin ordered rr hstar
  obtain ⟨t,ht,parts,hparts,hlen,hspan⟩ := hstar.packedSplittings ordered common (typeFiveEdgeFilter b c ordered)
    (show packedOperator common = rr 6 from hC) hSix hR' hAllowed
  have hinter := packedSpan_intersection_normalized _ B G parts.flatten hzero hB (linearIndependent_sum.mp hli).1 hSlices hspan
  exact (h b c hbc (state.planeFeasible hmin) r hr f g hg hcRank hgood htrace t ht parts hparts hlen hinter).of_symmetry
    hlen B A G hRank hSlices hspan.symm hA hs hli

end Lemmata.GF128Rank

end
