module

public import Lemmata.GF128Rank.TypeThreeEdgesCompute
public import Lemmata.GF128Rank.EdgeEnumeration
public import Lemmata.GF128Rank.Rank13Structure
public import Lemmata.GF128Rank.Rank13Normalize
public import Lemmata.GF128Rank.AnchorAgenda

/-! TypeThreeEdges -/

@[expose] public section

namespace Lemmata.GF128Rank

open LinearMap Module Submodule

private theorem mem_edgeOneForms_iff (x y a f : BitVec 7) :
    f ∈ formsSolving (edgeOneEquations x y a) ↔
      decodeForm f (decodeField x)⁻¹ = 0 ∧ decodeForm f (decodeField y)⁻¹ = 0 ∧
      decodeForm f ((decodeField x)⁻¹ * decodeField a) = 1 ∧
      decodeForm f ((decodeField y)⁻¹ * decodeField a) = 1 := by
  simp only [mem_formsSolving, edgeOneEquations, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true, invWord_spec, mulWord_spec, Bool.false_eq_true,
    ite_false, ite_true]

/-- Exact enumeration of a rank-one edge at the two normalized endpoints. -/
theorem mem_commonRankOneEdges_iff {x y common : BitVec 7} (hx : x ≠ 0) (hy : y ≠ 0)
    (hu : decodeForm common (decodeField x)⁻¹ = 1) (hv : decodeForm common (decodeField y)⁻¹ = 1)
    (w : BitVec 49) : w ∈ commonRankOneEdges x y common ↔
      finrank F₂ (range (packedOperator w)) = 1 ∧
      DirectOperatorSummand (normalizedResidual x common) (packedOperator w) ∧
      DirectOperatorSummand (normalizedResidual y common) (packedOperator w) := by
  have hnonzero (z : BitVec 7) (h : z ≠ 0) : decodeField z ≠ 0 :=
    fun hz => h (decodeField_injective (hz.trans decodeField_zero.symm))
  constructor
  · intro h
    obtain ⟨a, ha, f, hf, rfl⟩ : ∃ a ∈ edgeColumns x y common,
        ∃ f ∈ formsSolving (edgeOneEquations x y a), packedAtom a f = w := by
      simpa only [commonRankOneEdges, List.mem_flatMap, List.mem_map] using h
    obtain ⟨ha', hax, hay⟩ := (mem_edgeColumns hx hy hu hv).mp ha
    obtain ⟨hfx, hfy, hfa, hfb⟩ := (mem_edgeOneForms_iff _ _ _ _).mp hf
    let E := (decodeForm f).smulRight (decodeField a)
    have he : packedOperator (packedAtom a f) = E := packedAtom_operator _ _
    have happly (z : GF128) : E z = decodeForm f z • decodeField a := rfl
    have hpre : E ((decodeField x)⁻¹ * decodeField a) = decodeField a := by rw [happly, hfa, one_smul]
    have hrange : range E = span F₂ {decodeField a} := by
      apply le_antisymm
      · rintro _ ⟨v, rfl⟩
        exact smul_mem _ _ (subset_span (by simp))
      · apply span_le.mpr
        rintro _ rfl
        exact ⟨_, hpre⟩
    have hdir (z : BitVec 7) (hz : z ≠ 0) (hc : decodeForm common (decodeField z)⁻¹ = 1)
        (hzR : decodeField a ∈ range (normalizedResidual z common))
        (hfz : decodeForm f (decodeField z)⁻¹ = 0)
        (hfza : decodeForm f ((decodeField z)⁻¹ * decodeField a) = 1) :
        DirectOperatorSummand (normalizedResidual z common) E := by
      apply (normalized_residual_summand_iff _ (hnonzero z hz) _ hc _).mpr
      refine ⟨?_, by rw [happly, hfz, zero_smul], ?_⟩
      · intro v hm
        have hs : range E ≤ range (normalizedResidual z common) := by
          rw [hrange]
          exact span_le.mpr (Set.singleton_subset_iff.mpr hzR)
        exact (normalized_residual_image _ (hnonzero z hz) _ hc v).mp (hs hm)
      · intro v hm
        rw [hrange] at hm
        obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hm
        rw [Algebra.mul_smul_comm, map_smul, happly, hfza, one_smul]
    refine ⟨?_, he ▸ hdir x hx hu hax hfx hfa, he ▸ hdir y hy hv hay hfy hfb⟩
    rw [he, hrange, finrank_span_singleton (hnonzero a ha')]
  · rintro ⟨hr, hdx, hdy⟩
    let E := packedOperator w
    let e := Module.finBasisOfFinrankEq F₂ (range E) hr
    let z := (e (0 : Fin 1)).val
    let l := (e.coord (0 : Fin 1)).comp E.rangeRestrict
    obtain ⟨f, hf⟩ := decodeForm_surjective l
    let a := encodeField z
    have ha : decodeField a = z := decodeField_encodeField _
    have he : E = l.smulRight z := by
      have h := split_of_image_basis E e
      simpa [l, z, Fin.sum_univ_one] using h
    have haz : a ≠ 0 := by
      intro h
      rw [h, decodeField_zero] at ha
      exact e.ne_zero 0 (Subtype.ext ha.symm)
    have hend (u : BitVec 7) (hnu : u ≠ 0) (hc : decodeForm common (decodeField u)⁻¹ = 1)
        (hdir : DirectOperatorSummand (normalizedResidual u common) E) :
        z ∈ range (normalizedResidual u common) ∧ l (decodeField u)⁻¹ = 0 ∧
          l ((decodeField u)⁻¹ * z) = 1 := by
      have hh := (normalized_residual_summand_iff _ (hnonzero u hnu) _ hc _).mp hdir
      refine ⟨(normalized_residual_image _ (hnonzero u hnu) _ hc _).mpr (hh.1 z (e 0).property), ?_, ?_⟩
      · change e.coord 0 (E.rangeRestrict (decodeField u)⁻¹) = _
        have hz' : E.rangeRestrict (decodeField u)⁻¹ = 0 := Subtype.ext hh.2.1
        rw [hz', map_zero]
      · change e.coord 0 (E.rangeRestrict ((decodeField u)⁻¹ * z)) = _
        have hz' : E.rangeRestrict ((decodeField u)⁻¹ * z) = e 0 := Subtype.ext (hh.2.2 z (e 0).property)
        rw [hz']
        simp [Basis.coord_apply]
    obtain ⟨hax, hfx, hfa⟩ := hend x hx hu hdx
    obtain ⟨hay, hfy, hfb⟩ := hend y hy hv hdy
    apply List.mem_flatMap.mpr
    refine ⟨a, (mem_edgeColumns hx hy hu hv).mpr ⟨haz, ha ▸ hax, ha ▸ hay⟩, ?_⟩
    apply List.mem_map.mpr
    refine ⟨f, (mem_edgeOneForms_iff _ _ _ _).mpr (by rw [hf, ha]; exact ⟨hfx, hfy, hfa, hfb⟩), ?_⟩
    apply packedOperator_injective
    rw [packedAtom_operator]
    change (decodeForm f).smulRight (decodeField a) = E
    rw [hf, ha, ← he]

end Lemmata.GF128Rank

end

/-! TypeThreeStructure -/

@[expose] public section

namespace Lemmata.GF128Rank

open Finset LinearMap Module

/-- The labeled four vertices of a type-3 restriction and its actual seven
operator groups. The first three vertices are tight. -/
structure TypeThreeStar (B : Fin 14 → Operator) (x : Fin 4 → GF128)
    (G : Fin 7 → Operator) where
  positions : Fin 7 → Finset (Fin 14)
  cover : ∀ i, ∃ g, i ∈ positions g
  disjoint : ∀ i j, i ≠ j → Disjoint (positions i) (positions j)
  vertexInjective : Function.Injective x
  vertexNonzero : ∀ i, x i ≠ 0
  vertexSum : ∑ i, x i = 0
  groupSize : ∀ i, (positions i).card = groupedPattern3[i.val]?.getD 0
  groupSum : ∀ i, G i = ∑ j ∈ positions i, B j
  groupRank : ∀ i, finrank F₂ (range (G i)) = groupedPattern3[i.val]?.getD 0
  vertexIdentity : ∀ i, slice (x i) = ∑ g ∈ incidentGroups i, G g
  commonDirect : ∀ i : Fin 3, DirectOperatorSummand (slice (x i.castSucc)) (G 6)
  edgeDirect : ∀ (i : Fin 3) (j : Fin 4), i.castSucc ≠ j →
    DirectOperatorSummand (slice (x i.castSucc) - G 6) (G (tetrahedronEdgeLabel i.castSucc j))

/-- Every type-3 restriction yields its matrix configuration, including the
atom allocation needed to recover the original seed. -/
theorem typeThree_star_of_restriction (B : Fin 14 → Operator)
    (hB : RestrictedAlgorithm type3Profile B) :
    ∃ (x : Fin 4 → GF128) (G : Fin 7 → Operator), Nonempty (TypeThreeStar B x G) := by
  obtain ⟨e, a, b, c, he, hterms, hnonzero, hmul, hpat⟩ := hB
  have hw := (axisProfileThree_minWeightSeven a).mpr
    (fun z hz => seven_le_active a b c (fun h => hz (he (h.trans e.map_zero.symm))) (hmul z))
  obtain ⟨w, _, hframe⟩ := List.any_eq_true.mp
    (profile3_hasFrame _ (axisProfileThree_length a) hpat hw)
  have hv := ((frameMatches_spec _ _ (by decide : 3 ≤ 4) _).mp hframe).1
  have hvalid := (validFrame_spec w).mp hv
  let x (i : Fin 4) := e (rowVector (frameVertex w i))
  let G := tetrahedronGroup a b c w
  have hcard := frame_group_cardinalities a (by decide : 3 ≤ 4) hframe
  have hN (g : Fin 7) :
      (maskGroup a (frameGroup w g)).card = groupedPattern3[g.val]?.getD 0 := by
    have hh := congrArg (fun l : List ℕ => l[g.val]?.getD 0) hcard
    have hp : g.val < (List.ofFn fun j : Fin 7 => (maskGroup a (frameGroup w j)).card).length :=
      List.length_ofFn.symm ▸ g.isLt
    rw [List.getElem?_eq_getElem hp, Option.getD_some, List.getElem_ofFn] at hh
    exact hh
  have hgroupSum (g : Fin 7) : G g = ∑ k ∈ maskGroup a (frameGroup w g), B k := by
    simp [G, tetrahedronGroup, operatorSum, hterms]
  refine ⟨x, G, ⟨⟨fun g => maskGroup a (frameGroup w g), ?_, ?_, ?_, ?_, ?_, hN,
    hgroupSum, ?_, ?_, ?_, ?_⟩⟩⟩
  · intro i
    have hne : formMaskThree (a i) ≠ 0 := fun h => hnonzero i ((formMaskThree_eq_zero _).mp h)
    obtain ⟨g, hg⟩ := hvalid.2.2.2.2 _ hne
    exact ⟨g, by simp [maskGroup, hg]⟩
  · exact fun _ _ h => frameGroups_disjoint a hv h
  · exact he.comp (rowVector_injective.comp hvalid.1)
  · intro i h
    exact hvalid.2.1 i (rowVector_injective ((he (h.trans e.map_zero.symm)).trans rowVector_zero.symm))
  · change (∑ i, e (rowVector (frameVertex w i))) = 0
    rw [← map_sum, frameVertex_zero_sum, map_zero]
  · intro g
    exact (tetrahedronGroup_rank_eq_card a b c e he hmul
      (by decide : 3 ≤ 4) (by decide : 3 ≤ 3) hframe g).trans (hN g)
  · exact slice_eq_tetrahedronSum a b c e hmul hv
  · intro i
    have ht := tetrahedronGroup_tight a b c e he hmul
      (by decide : 3 ≤ 4) hframe i.isLt (common_incident i.castSucc)
    exact (rankDrop_iff _ _).mpr ht.2.2
  · intro i j h
    exact tetrahedronEdge_tight_residual a b c e he hmul (by decide : 3 ≤ 4) hframe
      i.isLt (tetrahedronEdgeLabel_incident i.castSucc j) (tetrahedronEdgeLabel_ne_common i.castSucc j h)

/-- The remaining three edges are fixed by the common group and the first
three edge operators. -/
theorem TypeThreeStar.forced {B : Fin 14 → Operator} {x : Fin 4 → GF128} {G : Fin 7 → Operator}
    (h : TypeThreeStar B x G) :
    G 2 = slice (x 0) - G 6 - G 0 - G 1 ∧
    G 4 = slice (x 1) - G 6 - G 0 - G 3 ∧
    G 5 = slice (x 2) - G 6 - G 1 - G 3 := by
  have h₀ : incidentGroups 0 = {0, 1, 2, 6} := by decide +kernel
  have h₁ : incidentGroups 1 = {0, 3, 4, 6} := by decide +kernel
  have h₂ : incidentGroups 2 = {1, 3, 5, 6} := by decide +kernel
  refine ⟨?_, ?_, ?_⟩
  · rw [h.vertexIdentity 0, h₀]
    rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
    abel
  · rw [h.vertexIdentity 1, h₁]
    rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
    abel
  · rw [h.vertexIdentity 2, h₂]
    rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
    abel

end Lemmata.GF128Rank

end

/-! TypeThreeNormalize -/

@[expose] public section

namespace Lemmata.GF128Rank

open Finset LinearMap Module Submodule

/-- Applying a field-plane symmetry transports the full type-3 family
and its group allocation, keeping the labels of its tight vertices. -/
noncomputable def TypeThreeStar.transport {B : Fin 14 → Operator} {x : Fin 4 → GF128} {R : Fin 7 → Operator}
    (h : TypeThreeStar B x R) (G : Operator ≃ₗ[F₂] Operator) (f : GF128 ≃ₗ[F₂] GF128)
    (hrank : ∀ A : Operator, finrank F₂ (range (G A)) = finrank F₂ (range A))
    (hs : ∀ u, G (slice u) = slice (f u)) :
    TypeThreeStar (G ∘ B) (f ∘ x) (G ∘ R) where
  positions := h.positions
  cover := h.cover
  disjoint := h.disjoint
  vertexInjective := f.injective.comp h.vertexInjective
  vertexNonzero i := fun hz => h.vertexNonzero i (f.injective (hz.trans f.map_zero.symm))
  vertexSum := by simp [← map_sum, h.vertexSum]
  groupSize := h.groupSize
  groupSum i := by simpa only [Function.comp_apply, map_sum] using congrArg G (h.groupSum i)
  groupRank i := (hrank _).trans (h.groupRank i)
  vertexIdentity i := by
    simpa only [Function.comp_apply, hs, map_sum] using congrArg G (h.vertexIdentity i)
  commonDirect i := by
    change DirectOperatorSummand (slice (f (x i.castSucc))) (G (R 6))
    rw [← hs, DirectOperatorSummand, ← map_sub, hrank, hrank, hrank]
    exact h.commonDirect i
  edgeDirect i j hij := by
    change DirectOperatorSummand (slice (f (x i.castSucc)) - G (R 6))
      (G (R (tetrahedronEdgeLabel i.castSucc j)))
    rw [← hs, ← map_sub, DirectOperatorSummand, ← map_sub, hrank, hrank, hrank]
    exact h.edgeDirect i j hij

/-- A type-3 family has a representative in the affine-plane catalogue
with its common rank-one term normalized to output one. -/
theorem typeThree_normalize {B : Fin 14 → Operator} {x : Fin 4 → GF128} {R : Fin 7 → Operator}
    (h : TypeThreeStar B x R) :
    ∃ (a : Rank13Anchor) (b c : BitVec 7) (G : Operator ≃ₗ[F₂] Operator),
      (b,c) ∈ planeRepresentatives ∧ (List.ofFn a.vertex).Perm (wordPlane b c) ∧
      (∀ A : Operator, finrank F₂ (range (G A)) = finrank F₂ (range A)) ∧
      sliceSpace.map G.toLinearMap = sliceSpace ∧
      G (R 6) = (decodeForm a.common).smulRight (1 : GF128) ∧
      Nonempty (TypeThreeStar (G ∘ B) (decodeField ∘ a.vertex) (G ∘ R)) := by
  obtain ⟨b, c, s, n, hbc, hs, _, hcov⟩ := planeRepresentatives_cover_affine x
    h.vertexInjective h.vertexNonzero h.vertexSum
  let f := (frobeniusPower n).toLinearEquiv.trans (scale s hs)
  let H := planeOperatorSymmetry s hs n
  have hf (u : GF128) : f u = s * (frobenius^[n]) u := by
    change s * frobeniusPower n u = _
    rw [frobeniusPower_apply]
  have hH (u : GF128) : H (slice u) = slice (f u) := by rw [hf, planeOperatorSymmetry_slice]
  have hrH (A : Operator) : finrank F₂ (range (H A)) = finrank F₂ (range A) :=
    rank_arrowCongr _ _ A
  have hrH' (A : Operator) : finrank F₂ (range (H.symm A)) = finrank F₂ (range A) := by
    have hh := hrH (H.symm A)
    rw [LinearEquiv.apply_symm_apply] at hh
    exact hh.symm
  have hsH (u : GF128) : H.symm (slice u) = slice (f.symm u) := by
    apply H.injective
    rw [H.apply_symm_apply, hH, f.apply_symm_apply]
  have h₁ := h.transport H.symm f.symm hrH' hsH
  have h1Rank : finrank F₂ (range (H.symm (R 6))) = 1 := h₁.groupRank 6
  obtain ⟨ℓ, d, hR⟩ := (rankOne_iff_finrank_range_le_one _).mpr (by rw [h1Rank])
  have hd : d ≠ 0 := by
    intro hd
    rw [hR, hd, show ℓ.smulRight (0 : GF128) = 0 by ext y; simp, LinearMap.range_zero,
      finrank_bot] at h1Rank
    contradiction
  let K := scale d⁻¹ (inv_ne_zero hd)
  let Z : Operator ≃ₗ[F₂] Operator := K.arrowCongr K
  let G := H.symm.trans Z
  let y := f.symm ∘ x
  have hg (u : GF128) : G (slice u) = slice (f.symm u) := by
    change Z (H.symm (slice u)) = _
    rw [hsH]
    exact scale_conj_slice _ _ _
  obtain ⟨common, hcommon⟩ := decodeForm_surjective (ℓ.comp K.symm.toLinearMap)
  have hGR : G (R 6) = (decodeForm common).smulRight (1 : GF128) := by
    change Z (H.symm (R 6)) = _
    rw [hR, hcommon]
    exact scale_conj_rankOne_normalize ℓ d hd
  let words i := packCoordinates (powerBasis.equivFun (y i))
  have hwords (i) : decodeField (words i) = y i := by
    rw [decodeField, rowVector_packCoordinates, LinearEquiv.symm_apply_apply]
  let a : Rank13Anchor := ⟨words 0, words 1, words 2, words 3, common⟩
  have hrank (A : Operator) : finrank F₂ (range (G A)) = finrank F₂ (range A) :=
    (rank_arrowCongr K K (H.symm A)).trans (hrH' A)
  have hverts : decodeField ∘ a.vertex = f.symm ∘ x := by
    funext i
    fin_cases i <;> exact hwords _
  refine ⟨a, b, c, G, hbc, ?_, hrank, ?_, hGR, ⟨hverts ▸ ?_⟩⟩
  · have hnodup : (List.ofFn a.vertex).Nodup := by
      apply List.nodup_ofFn.mpr
      intro i j hh
      apply h.vertexInjective
      apply f.symm.injective
      exact congrFun hverts i |>.symm.trans ((congrArg decodeField hh).trans (congrFun hverts j))
    apply (List.perm_ext_iff_of_nodup hnodup (representative_plane_nodup b c hbc)).mpr
    intro w
    constructor
    · intro hw
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
      have hi := (hcov (x i)).mp ⟨i, rfl⟩
      obtain ⟨w, hw, he⟩ := hi
      have hw' : a.vertex i = w := by
        apply decodeField_injective
        apply f.injective
        change f ((decodeField ∘ a.vertex) i) = f (decodeField w)
        rw [hverts, Function.comp_apply, f.apply_symm_apply, hf, he]
      rwa [hw']
    · intro hw
      obtain ⟨i, hi⟩ := (hcov (f (decodeField w))).mpr ⟨w, hw, (hf _).symm⟩
      refine List.mem_ofFn.mpr ⟨i, decodeField_injective (f.injective ?_)⟩
      change f ((decodeField ∘ a.vertex) i) = _
      rw [hverts, Function.comp_apply, f.apply_symm_apply, hi]
  · apply le_antisymm
    · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨_, (hg u).symm⟩
    · rintro _ ⟨u, rfl⟩
      exact ⟨slice (f u), ⟨_, rfl⟩, (hg (f u)).trans (congrArg slice (f.symm_apply_apply u))⟩
  · exact h.transport G f.symm hrank hg

end Lemmata.GF128Rank

end
