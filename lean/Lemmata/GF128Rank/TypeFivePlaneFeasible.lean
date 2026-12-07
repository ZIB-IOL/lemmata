module

public import Lemmata.GF128Rank.TypeFiveNormalize
public import Lemmata.GF128Rank.TraceConjugation
public import Lemmata.GF128Rank.TypeFiveTraceCompute
public import Lemmata.GF128Rank.TypeFiveLowerCompute
public import Lemmata.GF128Rank.TypeFiveReindex
public import Lemmata.GF128Rank.TypeFiveTriangles
public import Lemmata.GF128Rank.MatrixRankNative
public import Lemmata.GF128Rank.TypeFivePlaneFeasibleCompute
public import Lemmata.GF128Rank.ListReindex

/-! TypeFiveMinimal -/

@[expose] public section

namespace Lemmata.GF128Rank

open Module LinearMap Submodule

/-- A normalized restriction of a fixed family of fourteen rank-one terms.
The operator symmetry is retained so that an exclusion transports back. -/
structure TypeFiveNormalized (B : Fin 14 → Operator) where
  b : BitVec 7
  c : BitVec 7
  r : BitVec 7
  f : BitVec 7
  g : BitVec 7
  symmetry : Operator ≃ₗ[F₂] Operator
  words : Fin 4 → BitVec 7
  groups : Fin 7 → Operator
  plane : (b,c) ∈ planeRepresentatives
  vertices : (List.ofFn words).Perm (wordPlane b c)
  image : r ∈ imagePlaneRepresentatives
  ranks : ∀ A, finrank F₂ (range (symmetry A)) = finrank F₂ (range A)
  slices : sliceSpace.map symmetry.toLinearMap = sliceSpace
  common : packedOperator (typeFiveCommonWord r f g) = groups 6
  star : TypeFiveStar (symmetry ∘ B) (decodeField ∘ words) groups


def TypeFiveNormalized.key {B : Fin 14 → Operator} (s : TypeFiveNormalized B) : Nat :=
  typeFivePlaneKey s.b s.c * 2^49 + (typeFiveCommonWord s.r s.f s.g).toNat

theorem TypeFiveNormalized.exists_of_star {B : Fin 14 → Operator} {x : Fin 4 → GF128} {R : Fin 7 → Operator}
    (h : TypeFiveStar B x R) : Nonempty (TypeFiveNormalized B) := by
  obtain ⟨b,c,r,f,g,G,words,hbc,hverts,hr,hRank,hSlices,hcommon,_,⟨star⟩⟩ :=
    typeFive_normalize h
  have hc : packedOperator (typeFiveCommonWord r f g) = (G ∘ R) 6 := by
    change packedOperator (packedAtom 1 f ^^^ packedAtom r g) = G (R 6)
    rw [packedOperator_xor,packedAtom_operator,packedAtom_operator]
    change (decodeForm f).smulRight (decodeField 1) + (decodeForm g).smulRight (decodeField r) = _
    rw [decodeField_one,hcommon]
  exact ⟨⟨b,c,r,f,g,G,words,G ∘ R,hbc,hverts,hr,hRank,hSlices,hc,star⟩⟩

theorem TypeFiveNormalized.exists_minimal {B : Fin 14 → Operator} (h : Nonempty (TypeFiveNormalized B)) :
    ∃ s : TypeFiveNormalized B, ∀ t : TypeFiveNormalized B, s.key ≤ t.key := by
  classical
  have hn : ∃ n : Nat, ∃ t : TypeFiveNormalized B, t.key = n := by
    obtain ⟨s⟩ := h
    exact ⟨s.key,s,rfl⟩
  obtain ⟨s,hs⟩ := Nat.find_spec hn
  refine ⟨s,?_⟩
  intro t
  rw [hs]
  exact Nat.find_min' hn ⟨t,rfl⟩

theorem TypeFiveNormalized.traceFirst {B : Fin 14 → Operator} (s : TypeFiveNormalized B)
    (hmin : ∀ t : TypeFiveNormalized B, s.key ≤ t.key) :
    typeFiveTraceFirst s.r s.f s.g = true := by
  let common := typeFiveCommonWord s.r s.f s.g
  unfold typeFiveTraceFirst
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  intro hex
  obtain ⟨p,_,hp⟩ := List.any_eq_true.mp hex
  unfold checkTypeFiveCommonPeer at hp
  split at hp
  · contradiction
  · rename_i hguard
    have hg : traceCovectorInv p.traceParameter ≠ 0 ∧ p.image ∈ imagePlaneRepresentatives := by
      have h := hguard
      simp only [Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true',not_or,List.contains_iff_mem,
        ne_eq,Bool.eq_false_iff] at h
      exact ⟨h.1,not_not.mp h.2⟩
    let d := decodeField (traceCovectorInv p.traceParameter)
    have hd : d ≠ 0 := fun h => hg.1 (decodeField_injective (h.trans decodeField_zero.symm))
    let H := conjugateAdjoint d hd
    let G := s.symmetry.trans H
    have hmap : sliceSpace.map G.toLinearMap = sliceSpace := by
      change sliceSpace.map (H.toLinearMap.comp s.symmetry.toLinearMap) = sliceSpace
      rw [Submodule.map_comp,s.slices,conjugateAdjoint_slices]
    obtain ⟨hlt,he⟩ := Bool.and_eq_true_iff.mp hp
    have hc : packedOperator (typeFiveCommonWord p.image p.first p.second) = H (s.groups 6) := by
      rw [← beq_iff_eq.mp he, traceExchangeWord_spec _ _ hd,s.common]
      rfl
    let t : TypeFiveNormalized B := ⟨s.b,s.c,p.image,p.first,p.second,G,s.words,H ∘ s.groups,
      s.plane,s.vertices,hg.2,fun A => (conjugateAdjoint_rank d hd _).trans (s.ranks A),
      hmap,hc,s.star.transport H (LinearEquiv.refl _ _) (conjugateAdjoint_rank d hd) (conjugateAdjoint_slice d hd)⟩
    have hlt' := of_decide_eq_true hlt
    have hle := hmin t
    change typeFivePlaneKey s.b s.c * 2^49 + common.toNat ≤ typeFivePlaneKey s.b s.c * 2^49 +
      (typeFiveCommonWord p.image p.first p.second).toNat at hle
    change (typeFiveCommonWord p.image p.first p.second).toNat < common.toNat at hlt'
    exact (not_lt_of_ge hle) (Nat.add_lt_add_left hlt' _)

end Lemmata.GF128Rank

end

/-! TypeFiveReanchor -/

@[expose] public section

namespace Lemmata.GF128Rank

open Module Finset LinearMap

def alternativeVertices {K : Type*} [Add K] (x : Fin 4 → K) : Fin 4 → K :=
  ![x 0,x 1,x 0 + x 2,x 0 + x 3]

def alternativeGroup : Equiv.Perm (Fin 7) := (Equiv.swap 0 6).trans (Equiv.swap 1 2)

private theorem add_cancel_binary (a b : GF128) (h : a + b = 0) : a = b := by
  calc
    a = a + (b + b) := by rw [← two_smul F₂ b,CharTwo.two_eq_zero (R := F₂),zero_smul,add_zero]
    _ = b := by rw [← add_assoc,h,zero_add]

theorem alternativeVertices_properties (x : Fin 4 → GF128)
    (hi : Function.Injective x) (hn : ∀ i, x i ≠ 0) (hs : ∑ i, x i = 0) :
    Function.Injective (alternativeVertices x) ∧ (∀ i, alternativeVertices x i ≠ 0) ∧
      ∑ i, alternativeVertices x i = 0 := by
  have hz : x 0 + x 1 + x 2 + x 3 = 0 := by rw [Fin.sum_univ_four] at hs; exact hs
  have h₀₁ : x 0 ≠ x 1 := hi.ne (by decide)
  have h₀₂ : x 0 ≠ x 2 := hi.ne (by decide)
  have h₀₃ : x 0 ≠ x 3 := hi.ne (by decide)
  have h₂₃ : x 2 ≠ x 3 := hi.ne (by decide)
  have h₁₂ : x 1 ≠ x 0 + x 2 := by
    intro he
    apply hn 3
    have hh : x 0 + (x 0 + x 2) + x 2 + x 3 = x 3 := by
      calc
        _ = (x 0 + x 0) + (x 2 + x 2) + x 3 := by abel
        _ = _ := by simp [← two_smul F₂,CharTwo.two_eq_zero (R := F₂)]
    rwa [he,hh] at hz
  have h₁₃ : x 1 ≠ x 0 + x 3 := by
    intro he
    apply hn 2
    have hh : x 0 + (x 0 + x 3) + x 2 + x 3 = x 2 := by
      calc
        _ = (x 0 + x 0) + (x 3 + x 3) + x 2 := by abel
        _ = _ := by simp [← two_smul F₂,CharTwo.two_eq_zero (R := F₂)]
    rwa [he,hh] at hz
  have h₀₂' : x 0 ≠ x 0 + x 2 := by
    intro he
    exact hn 2 (add_left_cancel ((he.trans rfl).symm.trans (add_zero _).symm))
  have h₀₃' : x 0 ≠ x 0 + x 3 := by
    intro he
    exact hn 3 (add_left_cancel (he.symm.trans (add_zero _).symm))
  have hd : x 0 + x 2 ≠ x 0 + x 3 := fun e => h₂₃ (add_left_cancel e)
  refine ⟨?_,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp only [alternativeVertices, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] <;> tauto
  · intro i
    fin_cases i
    · exact hn 0
    · exact hn 1
    · exact fun h => h₀₂ (add_cancel_binary _ _ h)
    · exact fun h => h₀₃ (add_cancel_binary _ _ h)
  · rw [Fin.sum_univ_four]
    change x 0 + x 1 + (x 0 + x 2) + (x 0 + x 3) = 0
    calc
      _ = (x 0 + x 0) + (x 0 + x 1 + x 2 + x 3) := by abel
      _ = _ := by rw [hz,← two_smul F₂,CharTwo.two_eq_zero (R := F₂),zero_smul,add_zero]

theorem alternativeVertexIdentity {x : Fin 4 → GF128} {R : Fin 7 → Operator}
    (h : ∀ i, slice (x i) = ∑ g ∈ incidentGroups i, R g) (i : Fin 4) :
    slice (alternativeVertices x i) = ∑ g ∈ incidentGroups i, R (alternativeGroup g) := by
  have hh (i : Fin 4) :
      incidentGroups i = (![({0,1,2,6} : Finset (Fin 7)),{0,3,4,6},{1,3,5,6},{2,4,5,6}] : Fin 4 → Finset (Fin 7)) i := by
    revert i
    decide +kernel
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have hself (g : Fin 7) : R g + R g = 0 := by
    rw [← two_smul F₂,CharTwo.two_eq_zero (R := F₂),zero_smul]
  have hp0 : alternativeGroup 0 = 6 := rfl
  have hp1 : alternativeGroup 1 = 2 := rfl
  have hp2 : alternativeGroup 2 = 1 := rfl
  have hp3 : alternativeGroup 3 = 3 := rfl
  have hp4 : alternativeGroup 4 = 4 := rfl
  have hp5 : alternativeGroup 5 = 5 := rfl
  have hp6 : alternativeGroup 6 = 0 := rfl
  fin_cases i <;>
    simp [alternativeVertices,hh,hp0,hp1,hp2,hp3,hp4,hp5,hp6,Finset.sum_insert,Finset.sum_singleton] at *
  · rw [h0]
    abel
  · rw [h1]
    abel
  · rw [h0,h2]
    calc
      _ = (R 1 + R 1) + (R 6 + R 6) + (R 2 + (R 3 + (R 5 + R 0))) := by abel
      _ = _ := by simp [hself]
  · rw [h0,h3]
    calc
      _ = (R 2 + R 2) + (R 6 + R 6) + (R 1 + (R 4 + (R 5 + R 0))) := by abel
      _ = _ := by simp [hself]

private theorem alternative_incidentGroups_card (i : Fin 4) : (incidentGroups i).card = 4 := by
  revert i
  decide +kernel

set_option maxHeartbeats 0 in
theorem TypeFiveStar.alternativeResidualRank {B : Fin 14 → Operator} {x : Fin 4 → GF128} {R : Fin 7 → Operator}
    (h : TypeFiveStar B x R) (i : Fin 4) :
    5 ≤ finrank F₂ (range (slice (alternativeVertices x i) - R 0)) ∧
      finrank F₂ (range (slice (alternativeVertices x i) - R 0)) ≤ 6 := by
  let q := (Finset.equivFinOfCardEq (alternative_incidentGroups_card i)).symm
  let F (z : Fin 4) := R (alternativeGroup (q z).val)
  have hF (z) : finrank F₂ (range (F z)) = 2 := h.groupRank _
  have hsum : ∑ j, F j = slice (alternativeVertices x i) := by
    calc
      (∑ j, F j) = ∑ g : incidentGroups i, R (alternativeGroup g.val) :=
        Equiv.sum_comp q (fun g : incidentGroups i => R (alternativeGroup g.val))
      _ = slice (alternativeVertices x i) :=
        (Finset.sum_coe_sort (incidentGroups i) (fun g => R (alternativeGroup g))).trans
          (alternativeVertexIdentity h.vertexIdentity i).symm
  obtain ⟨j,hj⟩ := q.surjective ⟨6,common_incident i⟩
  have hv := (alternativeVertices_properties _ h.vertexInjective h.vertexNonzero h.vertexSum).2.1 i
  have hr := typeFive_residual_rank_bounds _ hv F hF hsum j
  have hjv : (q j).val = (6 : Fin 7) := congrArg Subtype.val hj
  have he : F j = R 0 := by
    change R (alternativeGroup (q j).val) = R 0
    rw [hjv,show alternativeGroup 6 = 0 from rfl]
  rw [he] at hr
  exact hr

set_option maxHeartbeats 0 in
/-- Re-anchor at edge 01, whose incident plane contains vertices 0 and 1
and the two opposite nonzero differences. -/
noncomputable def TypeFiveStar.alternative {B : Fin 14 → Operator} {x : Fin 4 → GF128} {R : Fin 7 → Operator}
    (h : TypeFiveStar B x R)
    (hgood : ∃ i, finrank F₂ (range (slice (alternativeVertices x i) - R 0)) = 6) :
    TypeFiveStar B (alternativeVertices x) (R ∘ alternativeGroup) where
  positions := h.positions ∘ alternativeGroup
  cover i := by
    obtain ⟨g,hg⟩ := h.cover i
    obtain ⟨j,rfl⟩ := alternativeGroup.surjective g
    exact ⟨j,hg⟩
  disjoint i j hij := h.disjoint _ _ (alternativeGroup.injective.ne hij)
  vertexInjective := (alternativeVertices_properties _ h.vertexInjective h.vertexNonzero h.vertexSum).1
  vertexNonzero := (alternativeVertices_properties _ h.vertexInjective h.vertexNonzero h.vertexSum).2.1
  vertexSum := (alternativeVertices_properties _ h.vertexInjective h.vertexNonzero h.vertexSum).2.2
  groupSize i := h.groupSize _
  groupSum i := h.groupSum _
  groupRank i := h.groupRank _
  vertexIdentity i := alternativeVertexIdentity h.vertexIdentity i
  residualRank i := h.alternativeResidualRank i
  someRankSix := hgood

end Lemmata.GF128Rank

end

/-! TypeFiveLower -/

@[expose] public section

namespace Lemmata.GF128Rank

open Module LinearMap Submodule

private theorem typeFiveReanchorOrder_injective (g : Fin 6) :
    Function.Injective (typeFiveReanchorOrder g) := by
  revert g
  decide +kernel

private noncomputable def edgeOrder (g : Fin 6) : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective (typeFiveReanchorOrder g)
    ⟨typeFiveReanchorOrder_injective g,Finite.injective_iff_surjective.mp (typeFiveReanchorOrder_injective g)⟩

private theorem edgeOrder_group (g : Fin 6) : permuteTetrahedronGroup (edgeOrder g) 0 = g.castSucc := by
  fin_cases g <;> rfl

private theorem altWords_decode (x : Fin 4 → BitVec 7) (g : Fin 6) :
    (typeFiveAlternativeWords x g).map decodeField =
      List.ofFn (alternativeVertices ((decodeField ∘ x) ∘ edgeOrder g)) := by
  simp only [typeFiveAlternativeWords,alternativeVertices,List.ofFn_succ,List.ofFn_zero,
    List.map_cons,List.map_nil,decodeField_xor]
  rfl

private theorem lower_target (ws : List (BitVec 7)) (w : TypeFiveLowerWitness)
    (h : proposeTypeFiveLower ws = some w) : (w.second,w.third) ∈ planeRepresentatives := by
  unfold proposeTypeFiveLower at h
  dsimp only at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨orbit,_,⟨⟨p,q⟩,hp,he⟩⟩ := h
    change some _ = some w at he
    cases Option.some.inj he
    exact List.mem_of_getElem? hp
  · contradiction

private theorem orbit_retarget {B : Fin 14 → Operator} (s : TypeFiveNormalized B)
    (x : Fin 4 → GF128) (R : Fin 7 → Operator)
    (h : TypeFiveStar (s.symmetry ∘ B) x R)
    (b c d : BitVec 7) (n : Nat) (hbc : (b,c) ∈ planeRepresentatives)
    (hd : d ≠ 0)
    (hcover : ∀ z, (∃ i, x i = z) ↔
      ∃ w ∈ wordPlane b c, decodeField d * (frobenius^[n]) (decodeField w) = z) :
    ∃ t : TypeFiveNormalized B, t.b = b ∧ t.c = c := by
  let d' := decodeField d
  have hd' : d' ≠ 0 := fun h => hd (decodeField_injective (h.trans decodeField_zero.symm))
  let V := (frobeniusPower n).toLinearEquiv.trans (scale d' hd')
  let H := planeOperatorSymmetry d' hd' n
  have hV (u : GF128) : V u = d' * (frobenius^[n]) u := by
    change d' * frobeniusPower n u = _
    rw [frobeniusPower_apply]
  have hH (u : GF128) : H (slice u) = slice (V u) := by
    rw [hV,planeOperatorSymmetry_slice]
  have hRank (A : Operator) : finrank F₂ (range (H.symm A)) = finrank F₂ (range A) := by
    have hh := rank_arrowCongr (frobeniusPower n).toLinearEquiv V (H.symm A)
    change finrank F₂ (range (H (H.symm A))) = _ at hh
    rw [H.apply_symm_apply] at hh
    exact hh.symm
  have hSlice (u : GF128) : H.symm (slice u) = slice (V.symm u) := by
    apply H.injective
    rw [H.apply_symm_apply,hH,V.apply_symm_apply]
  have hS : sliceSpace.map H.symm.toLinearMap = sliceSpace := by
    apply le_antisymm
    · rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
      exact ⟨V.symm u,(hSlice u).symm⟩
    · rintro _ ⟨u,rfl⟩
      exact ⟨slice (V u),⟨V u,rfl⟩,(hSlice _).trans (congrArg slice (V.symm_apply_apply _))⟩
  let h0 := h.transport H.symm V.symm hRank hSlice
  obtain ⟨r,f,g,K,words,hr,hw,hK,hKS,hcommon,_,⟨star⟩⟩ := typeFiveCommon_normalize h0
  let G := H.symm.trans K
  let J := s.symmetry.trans G
  have he : decodeField ∘ words = V.symm ∘ x := funext hw
  have halign (i : Fin 4) : V (decodeField (words i)) = x i := by
    rw [hw]
    exact V.apply_symm_apply _
  have hinj : Function.Injective words := fun i j hij =>
    h.vertexInjective ((halign i).symm.trans ((congrArg (V ∘ decodeField) hij).trans (halign j)))
  have hp : (List.ofFn words).Perm (wordPlane b c) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr hinj)
      (representative_plane_nodup b c hbc)).mpr
    intro w
    constructor
    · intro hm
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm
      obtain ⟨v,hv,hv'⟩ := (hcover (x i)).mp ⟨i,rfl⟩
      have hh : words i = v :=
        decodeField_injective (V.injective ((halign i).trans (hv'.symm.trans (hV (decodeField v)).symm)))
      rwa [hh]
    · intro hm
      obtain ⟨i,hi⟩ := (hcover (V (decodeField w))).mpr ⟨w,hm,(hV _).symm⟩
      exact List.mem_ofFn.mpr ⟨i,decodeField_injective (V.injective ((halign i).trans hi))⟩
  have hJS : sliceSpace.map J.toLinearMap = sliceSpace := by
    change sliceSpace.map (K.toLinearMap.comp (H.symm.toLinearMap.comp s.symmetry.toLinearMap)) = _
    rw [map_comp,map_comp,s.slices,hS,hKS]
  have hc : packedOperator (typeFiveCommonWord r f g) = (G ∘ R) 6 := by
    change packedOperator (packedAtom 1 f ^^^ packedAtom r g) = G (R 6)
    rw [packedOperator_xor,packedAtom_operator,packedAtom_operator]
    change (decodeForm f).smulRight (decodeField 1) + _ = _
    rw [decodeField_one]
    exact hcommon.symm
  exact ⟨⟨b,c,r,f,g,J,words,G ∘ R,hbc,hp,hr,fun A => (hK _).trans ((hRank _).trans (s.ranks A)),
    hJS,hc,he.symm ▸ star⟩,rfl,rfl⟩

set_option maxHeartbeats 0 in
/-- A minimal normalized family cannot use a good common group in a
strictly smaller plane orbit. Each proposed orbit change is checked. -/
theorem TypeFiveNormalized.edgeFilter {B : Fin 14 → Operator}
    (s : TypeFiveNormalized B) (hmin : ∀ t : TypeFiveNormalized B, s.key ≤ t.key)
    (x : Fin 4 → BitVec 7) (R : Fin 7 → Operator)
    (star : TypeFiveStar (s.symmetry ∘ B) (decodeField ∘ x) R)
    (g : Fin 6) (m : BitVec 49) (hm : packedOperator m = R g.castSucc) :
    typeFiveEdgeFilter s.b s.c x g m = true := by
  unfold typeFiveEdgeFilter typeFiveAllowedFrom typeFiveEdgeFilterArray
  rw [getElem!_pos _ _ (by simpa only [Array.size_ofFn] using g.isLt),Array.getElem_ofFn]
  unfold typeFiveLowestEdgeWords
  split
  · rfl
  · rename_i wit hw
    split <;> try rfl
    rename_i htest
    simp only [Bool.and_eq_true,typeFiveLowerWitnessCheck,bne_iff_ne,decide_eq_true_eq,beq_iff_eq] at htest
    obtain ⟨⟨hd,hlt⟩,hperm⟩ := htest
    have hbc := lower_target _ wit hw
    have hxs : (typeFiveAlternativeWords x g).Perm (wordPlaneAction wit.dilation wit.power
       (wordPlane wit.second wit.third)) := by
      exact (sortMasks_perm _).symm.trans (hperm ▸ sortMasks_perm _)
    let reindexed := star.reindex (edgeOrder g)
    let Y := alternativeVertices ((decodeField ∘ x) ∘ edgeOrder g)
    let L := R ∘ permuteTetrahedronGroup (edgeOrder g)
    have hcover (z : GF128) : (∃ i, Y i = z) ↔
        ∃ w ∈ wordPlane wit.second wit.third,
          decodeField wit.dilation * (frobenius^[wit.power]) (decodeField w) = z := by
      have hh := hxs.map decodeField
      rw [altWords_decode] at hh
      change (∃ i, Y i = z) ↔ _
      rw [← List.mem_ofFn,hh.mem_iff,List.mem_map]
      constructor
      · rintro ⟨u,hu,rfl⟩
        obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hu
        exact ⟨k,hk,by rw [mulWord_spec,frobeniusPowerWord_spec]⟩
      · rintro ⟨k,hk,hz⟩
        exact ⟨_,List.mem_map.mpr ⟨k,hk,rfl⟩,by rwa [mulWord_spec,frobeniusPowerWord_spec]⟩
    apply List.all_eq_true.mpr
    intro z hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    obtain ⟨i,hi⟩ := (hcover (decodeField v)).mpr (by
      rcases hxs.mem_iff.mp hv with h
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
      exact ⟨k,hk,by rw [mulWord_spec,frobeniusPowerWord_spec]⟩)
    have hop : L 0 = packedOperator m := by
      change R (permuteTetrahedronGroup (edgeOrder g) 0) = packedOperator m
      rw [edgeOrder_group,hm]
    have hn6 : finrank F₂ (range (slice (Y i) - L 0)) ≠ 6 := by
      intro he
      obtain ⟨t,hb,hc⟩ := orbit_retarget s Y (L ∘ alternativeGroup)
        (reindexed.alternative ⟨i,he⟩) wit.second wit.third wit.dilation wit.power hbc hd hcover
      have hkey := hmin t
      have hw₁ : (typeFiveCommonWord t.r t.f t.g).toNat < 2 ^ 49 := (typeFiveCommonWord t.r t.f t.g).toFin.isLt
      have hw₂ := Nat.mul_le_mul_right (2^49) (Nat.succ_le_of_lt hlt)
      unfold TypeFiveNormalized.key at hkey
      rw [hb,hc] at hkey
      rw [Nat.succ_mul] at hw₂
      omega
    have hRanks : 5 ≤ finrank F₂ (range (slice (Y i) - L 0)) ∧
        finrank F₂ (range (slice (Y i) - L 0)) ≤ 6 := reindexed.alternativeResidualRank i
    have hrank : finrank F₂ (range (slice (Y i) - L 0)) = 5 := by omega
    apply beq_iff_eq.mpr
    rw [matrixRankNative_eq,packedRankRows_eq,packedExactRank_spec,← finrank_packedOperator,packedOperator_xor,
      sliceWord_spec,← operator_sub_eq_add,← hi,← hop]
    exact hrank

theorem edgeFilterFromCache_eq (vertices : List (BitVec 7)) (x : Fin 4 → BitVec 7) :
    edgeFilterFromCache vertices (cacheEdgeFilters vertices) x =
      typeFiveEdgeFilterArray (vertices[1]?.getD 0) (vertices[2]?.getD 0) x := by
  unfold edgeFilterFromCache
  dsimp only
  split
  · rfl
  · rename_i row hrow
    have hp := List.find?_some (p := fun e => e.1 == List.ofFn x) (a := row) hrow
    have hh := beq_iff_eq.mp hp
    have hm := List.mem_of_find?_eq_some hrow
    unfold cacheEdgeFilters at hm
    obtain ⟨m,_,he⟩ := List.mem_map.mp hm
    subst row
    dsimp only at hh ⊢
    rw [hh]
    have h : orderedVertexList (List.ofFn x) = x := by
      funext i
      unfold orderedVertexList
      simp only [List.getElem?_ofFn, i.isLt, dif_pos, Option.getD_some]
    rw [h]


end Lemmata.GF128Rank

end

/-! TypeFivePlaneFeasible -/

@[expose] public section

namespace Lemmata.GF128Rank

open Module Finset LinearMap

private theorem typeFivePlaneVertices_list (b c : BitVec 7) :
    List.ofFn (typeFivePlaneVertex b c) = wordPlane b c := by
  rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_succ,List.ofFn_succ,List.ofFn_zero]
  rfl

private theorem addOperator_self (A : Operator) : A + A = 0 := by
  rw [← two_smul F₂,CharTwo.two_eq_zero (R := F₂),zero_smul]

private theorem typeFiveOutsideIdentity {x : Fin 4 → GF128} {R : Fin 7 → Operator}
    (h : ∀ i, slice (x i) = ∑ g ∈ incidentGroups i, R g) (i : Fin 3) :
    slice (x 0 + x i.succ) = ∑ j : Fin 4, R (typeFiveOutsideGroups i j).castSucc := by
  have hh (i : Fin 4) :
      incidentGroups i = (![({0,1,2,6} : Finset (Fin 7)),{0,3,4,6},{1,3,5,6},{2,4,5,6}] : Fin 4 → Finset (Fin 7)) i := by
    revert i
    decide +kernel
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp [hh] at h0 h1 h2 h3
  rw [map_add,h0,Fin.sum_univ_four]
  fin_cases i
  · change R 0 + (R 1 + (R 2 + R 6)) + slice (x 1) = R 1 + R 2 + R 3 + R 4
    rw [h1]
    calc
      _ = (R 0 + R 0) + (R 6 + R 6) + (R 1 + R 2 + R 3 + R 4) := by abel
      _ = _ := by simp [addOperator_self]
  · change R 0 + (R 1 + (R 2 + R 6)) + slice (x 2) = R 0 + R 2 + R 3 + R 5
    rw [h2]
    calc
      _ = (R 1 + R 1) + (R 6 + R 6) + (R 0 + R 2 + R 3 + R 5) := by abel
      _ = _ := by simp [addOperator_self]
  · change R 0 + (R 1 + (R 2 + R 6)) + slice (x 3) = R 0 + R 1 + R 4 + R 5
    rw [h3]
    calc
      _ = (R 2 + R 2) + (R 6 + R 6) + (R 0 + R 1 + R 4 + R 5) := by abel
      _ = _ := by simp [addOperator_self]

private theorem xor_left_comm (a b c : BitVec 7) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← BitVec.xor_assoc,BitVec.xor_comm a b,BitVec.xor_assoc]

private theorem typeFiveOutside_mem_alternative (b c : BitVec 7) (i : Fin 3) (j : Fin 4) :
    typeFivePlaneVertex b c 0 ^^^ typeFivePlaneVertex b c i.succ ∈
      typeFiveAlternativeWords (typeFivePlaneVertex b c) (typeFiveOutsideGroups i j) := by
  fin_cases i <;> fin_cases j <;>
    simp [typeFiveAlternativeWords,typeFivePlaneVertex,typeFiveLowerPlaneWords,
      typeFiveOutsideGroups,typeFiveReanchorOrder,Function.comp_apply,BitVec.xor_assoc,
      xor_left_comm,BitVec.xor_comm]
  right; right; right
  rw [← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor]

private theorem typeFiveSomeRankSixOutside {B : Fin 14 → Operator} {x : Fin 4 → GF128} {R : Fin 7 → Operator}
    (h : TypeFiveStar B x R) (i : Fin 3) :
    ∃ j : Fin 4, finrank F₂ (range (slice (x 0 + x i.succ) -
      R (typeFiveOutsideGroups i j).castSucc)) = 6 := by
  have hn : x 0 + x i.succ ≠ 0 := by
    intro hz
    have he : x 0 = x i.succ := by
      calc
        x 0 = x 0 + (x i.succ + x i.succ) := by
          rw [← two_smul F₂,CharTwo.two_eq_zero (R := F₂),zero_smul,add_zero]
        _ = x i.succ := by rw [← add_assoc,hz,zero_add]
    exact (Fin.succ_ne_zero i) (h.vertexInjective he).symm
  exact typeFive_exists_rankSix_residual _ hn _ (fun j => h.groupRank _) (typeFiveOutsideIdentity h.vertexIdentity i).symm

/-- At each of the three complementary vertices some incident group has
rank-six residual. Its incident plane can serve as an anchor. -/
theorem TypeFiveNormalized.planeFeasible {B : Fin 14 → Operator} (s : TypeFiveNormalized B)
    (hmin : ∀ t : TypeFiveNormalized B, s.key ≤ t.key) :
    typeFivePlaneFeasible s.b s.c = true := by
  let x := typeFivePlaneVertex s.b s.c
  have hp : (List.ofFn x).Perm (List.ofFn s.words) := by
    exact (typeFivePlaneVertices_list _ _).symm ▸ s.vertices.symm
  obtain ⟨p,hp'⟩ := listPerm_reindex hp
  have hw (i : Fin 4) : x i = s.words (p i) := by
    have hh := hp' i
    change (List.ofFn x)[i.val] = (List.ofFn s.words)[(p i).val] at hh
    simp only [List.getElem_ofFn] at hh
    exact hh
  have hxe : x = s.words ∘ p := funext hw
  let R := s.groups ∘ permuteTetrahedronGroup p
  have hstar : TypeFiveStar (s.symmetry ∘ B) (decodeField ∘ x) R := by
    rw [hxe]
    exact s.star.reindex p
  apply List.all_eq_true.mpr
  intro i _
  obtain ⟨j,hj⟩ := typeFiveSomeRankSixOutside hstar i
  let g := typeFiveOutsideGroups i j
  refine List.any_eq_true.mpr ⟨j,by simp,?_⟩
  let z := x 0 ^^^ x i.succ
  obtain ⟨word,hword⟩ := packedOperator_surjective (R g.castSucc)
  have he := s.edgeFilter hmin x R hstar g word hword
  have hmember : z ∈ typeFiveAlternativeWords x g := typeFiveOutside_mem_alternative s.b s.c i j
  have hpack : packedRankRows (sliceWord z ^^^ word) = 6 := by
    rw [packedRankRows_eq,packedExactRank_spec,← finrank_packedOperator,packedOperator_xor,
      sliceWord_spec,hword,← operator_sub_eq_add]
    change finrank F₂ (range (slice (decodeField (x 0 ^^^ x i.succ)) - R g.castSucc)) = 6
    rw [decodeField_xor]
    exact hj
  change Bool.not ((typeFiveLowestEdgeWords s.b s.c x g).isSome) = true
  unfold typeFiveEdgeFilter typeFiveAllowedFrom typeFiveEdgeFilterArray at he
  rw [getElem!_pos _ _ (by simpa only [Array.size_ofFn] using g.isLt),Array.getElem_ofFn] at he
  cases hdata : typeFiveLowestEdgeWords s.b s.c x g with
  | none => rfl
  | some ws =>
    have hws : (typeFiveAlternativeWords x g).map sliceWord = ws := by
      unfold typeFiveLowestEdgeWords at hdata
      split at hdata
      · contradiction
      · split at hdata
        · exact Option.some.inj hdata
        · contradiction
    exfalso
    rw [hdata] at he
    change ws.all (fun z => matrixRankNative (z ^^^ word) == 5) = true at he
    have bad := List.all_eq_true.mp he (sliceWord z) (hws ▸ List.mem_map.mpr ⟨z,hmember,rfl⟩)
    rw [matrixRankNative_eq, hpack] at bad
    contradiction

end Lemmata.GF128Rank

end
