module

public import Lemmata.GF128Rank.BasisCompletion
public import Lemmata.GF128Rank.FibreIncidence
public import Lemmata.GF128Rank.CommonSummands
public import Mathlib.LinearAlgebra.Trace

/-! TypeFiveMerge -/

@[expose] public section

namespace Lemmata.GF128Rank

open Finset LinearMap Module Submodule

/-- Add one basis vector to a distinct basis vector. This is an elementary
basis change, with its coefficient action recorded explicitly. -/
theorem merge_basis_independent {n : ℕ} (B : Fin n → Operator) (hB : LinearIndependent F₂ B)
    (p q : Fin n) (hpq : p ≠ q) :
    LinearIndependent F₂ (fun i => B i + if i = p then B q else 0) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro r hr
  let r' (i : Fin n) := r i + if i = q then r p else 0
  have hre : (∑ i, r' i • B i) = 0 := by
    simpa [r', add_smul, smul_add, Finset.sum_add_distrib, ite_smul, smul_ite,
      Finset.sum_ite_eq'] using hr
  have h := Fintype.linearIndependent_iff.mp hB r' hre
  have h0 := h p
  simp only [r', hpq, ite_false, add_zero] at h0
  intro i
  simpa [r', h0] using h i

/-- When two original terms have the same first form, their sum can replace
the pair in that restriction. The other thirteen operators remain independent. -/
theorem merge_equal_forms {n : ℕ} (B : Fin (n + 1) → Operator)
    (a : Fin (n + 1) → MessageThree →ₗ[F₂] F₂)
    (hB : LinearIndependent F₂ B) (hR : ∀ i, IsRankOne (B i))
    (e : MessageThree →ₗ[F₂] GF128) (h : ∀ x, slice (e x) = ∑ i, a i x • B i)
    (p q : Fin (n + 1)) (hpq : p ≠ q) (ha : a p = a q) (hr : IsRankOne (B p + B q)) :
    ∃ B' : Fin n → Operator, LinearIndependent F₂ B' ∧ (∀ i, IsRankOne (B' i)) ∧
      span F₂ (Set.range B') ≤ span F₂ (Set.range B) ∧
      range (slice.comp e) ≤ span F₂ (Set.range B') := by
  classical
  let M (i : Fin (n + 1)) := B i + if i = p then B q else 0
  let B' := M ∘ q.succAbove
  have hM : LinearIndependent F₂ M := merge_basis_independent B hB p q hpq
  refine ⟨B', hM.comp _ Fin.succAbove_right_injective, ?_, ?_, ?_⟩
  · intro i
    change IsRankOne (M (q.succAbove i))
    by_cases h : q.succAbove i = p
    · simpa only [M, h, ite_true] using hr
    · simpa only [M, h, ite_false, add_zero] using hR (q.succAbove i)
  · apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    change M (q.succAbove i) ∈ span F₂ (Set.range B)
    unfold M
    split
    · exact add_mem (subset_span ⟨_, rfl⟩) (subset_span ⟨q, rfl⟩)
    · rw [add_zero]
      exact subset_span ⟨_, rfl⟩
  · rintro _ ⟨x, rfl⟩
    have he : (∑ i, a i x • M i) = (∑ i, a i x • B i) + a p x • B q := by
      simp [M, smul_add, Finset.sum_add_distrib, smul_ite, Finset.sum_ite_eq']
    have hf := Fin.sum_univ_succAbove (fun i => a i x • M i) q
    have hq : M q = B q := by simp [M, hpq.symm]
    rw [hq, ← ha, he] at hf
    have hg : (∑ i : Fin n, a (q.succAbove i) x • B' i) = ∑ i, a i x • B i := by
      apply add_left_cancel
      rw [add_comm (a p x • B q) (∑ i, a i x • B i)]
      exact hf.symm
    change slice (e x) ∈ span F₂ (Set.range B')
    rw [h, ← hg]
    exact sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)

/-- Under the rank-13 exclusion, two terms with equal first forms in a
fourteen-term cut must have sum of rank two. -/
theorem typeFive_equal_group_rank_two (h13 : ExcludesExtensions 13 [1, 2, 2, 2, 2, 2, 2])
    (B : Fin 14 → Operator) (D : Fin 6 → Operator)
    (hli : LinearIndependent F₂ (Sum.elim B D))
    (hR : ∀ i, IsRankOne (Sum.elim B D i))
    (hspan : sliceSpace ≤ span F₂ (Set.range (Sum.elim B D)))
    (e : MessageThree →ₗ[F₂] GF128) (he : Function.Injective e)
    (a : Fin 14 → MessageThree →ₗ[F₂] F₂) (h : ∀ x, slice (e x) = ∑ i, a i x • B i)
    (p q : Fin 14) (hpq : p ≠ q) (ha : a p = a q) :
    finrank F₂ (range (B p + B q)) = 2 := by
  classical
  have hB := (linearIndependent_sum.mp hli).1
  have hRB (i : Fin 14) : IsRankOne (B i) := hR (Sum.inl i)
  have hbound : finrank F₂ (range (B p + B q)) ≤
      finrank F₂ (range (B p)) + finrank F₂ (range (B q)) :=
    (finrank_mono (range_add_le _ _)).trans (finrank_add_le_finrank_add_finrank _ _)
  have hp := (rankOne_iff_finrank_range_le_one _).mp (hRB p)
  have hq := (rankOne_iff_finrank_range_le_one _).mp (hRB q)
  by_contra! hne
  have hr : IsRankOne (B p + B q) := (rankOne_iff_finrank_range_le_one _).mpr (by omega)
  obtain ⟨B', hB', hRB', hsub, hc⟩ := merge_equal_forms B a hB hRB e h p q hpq ha hr
  let embed : Fin 14 ⊕ Fin 6 ≃ Fin 20 := finSumFinEquiv
  let A := Sum.elim B D ∘ embed.symm
  have hA : LinearIndependent F₂ A := hli.comp _ embed.symm.injective
  have hRA (i : Fin 20) : IsRankOne (A i) := hR (embed.symm i)
  have hrange : Set.range A = Set.range (Sum.elim B D) := by
    rw [show A = Sum.elim B D ∘ embed.symm from rfl, Set.range_comp,
      embed.symm.surjective.range_eq, Set.image_univ]
  have hS : sliceSpace ≤ span F₂ (Set.range A) := hrange.symm ▸ hspan
  have hin : span F₂ (Set.range B) ≤ span F₂ (Set.range A) := by
    rw [hrange]
    apply span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨Sum.inl i, rfl⟩
  exact no_rank13_cut_inside h13 A hA hRA hS B' hB' hRB' (hsub.trans hin) e he hc

end Lemmata.GF128Rank

end

/-! TypeFiveTrace -/

@[expose] public section

namespace Lemmata.GF128Rank

open Finset LinearMap Module Submodule

private theorem operator_rank_add_le (A B : Operator) :
    finrank F₂ (LinearMap.range (A + B)) ≤
      finrank F₂ (LinearMap.range A) + finrank F₂ (LinearMap.range B) :=
  (finrank_mono (range_add_le A B)).trans (finrank_add_le_finrank_add_finrank _ _)

theorem operator_rank_sum_le {ι : Type*} (s : Finset ι) (A : ι → Operator) :
    finrank F₂ (LinearMap.range (∑ i ∈ s, A i)) ≤
      ∑ i ∈ s, finrank F₂ (LinearMap.range (A i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, LinearMap.range_zero, finrank_bot, Finset.sum_empty]
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (operator_rank_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- Removing one group from a sum of four rank-two matrices giving an
invertible slice leaves rank five or six. -/
theorem typeFive_residual_rank_bounds (u : GF128) (hu : u ≠ 0)
    (E : Fin 4 → Operator) (hE : ∀ i, finrank F₂ (LinearMap.range (E i)) = 2)
    (hs : ∑ i, E i = slice u) (i : Fin 4) :
    5 ≤ finrank F₂ (LinearMap.range (slice u - E i)) ∧
    finrank F₂ (LinearMap.range (slice u - E i)) ≤ 6 := by
  have ha := operator_rank_add_le (slice u - E i) (E i)
  rw [sub_add_cancel, finrank_slice_of_ne_zero hu, hE] at ha
  have hr : slice u - E i = ∑ j ∈ univ.erase i, E j := by
    rw [eq_comm, eq_sub_iff_add_eq, sum_erase_add _ _ (mem_univ i), hs]
  have hb := operator_rank_sum_le (univ.erase i) E
  rw [← hr] at hb
  simp only [hE, sum_const, Nat.nsmul_eq_mul, card_erase_of_mem (mem_univ _),
    card_univ, Fintype.card_fin] at hb
  exact ⟨by omega, hb⟩

private theorem right_scaled_rank (u : GF128) (hu : u ≠ 0) (E : Operator) :
    LinearMap.range (E.comp (slice u⁻¹)) = LinearMap.range E := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    exact ⟨u⁻¹ * z, rfl⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨u * z, by simp [hu]⟩

/-- At least one of the four removals leaves rank six. If all left rank
five, the four scaled summands would be rank-two projections with total
trace zero, whereas they sum to the identity of dimension seven. -/
theorem typeFive_exists_rankSix_residual (u : GF128) (hu : u ≠ 0)
    (E : Fin 4 → Operator) (hE : ∀ i, finrank F₂ (LinearMap.range (E i)) = 2)
    (hs : ∑ i, E i = slice u) :
    ∃ i, finrank F₂ (LinearMap.range (slice u - E i)) = 6 := by
  by_contra! hno
  let Q : Fin 4 → Operator := fun i => (E i).comp (slice u⁻¹)
  have hi (i : Fin 4) : IsIdempotentElem (Q i) := by
    obtain ⟨hl, hh⟩ := typeFive_residual_rank_bounds u hu E hE hs i
    have h5 : finrank F₂ (LinearMap.range (slice u - E i)) = 5 := by
      have := hno i
      omega
    have hdrop := (rankDrop_iff (slice u) (E i)).mp (by
      rw [finrank_slice_of_ne_zero hu, hE, h5])
    apply LinearMap.ext
    intro z
    let y := Q i z
    have hy : slice u (u⁻¹ * y) = y := by simp [hu]
    have hmem : y ∈ LinearMap.range (E i) := ⟨u⁻¹ * z, rfl⟩
    have he := hdrop.2 (u⁻¹ * y) (hy.symm ▸ hmem)
    exact he.trans hy
  have htrace (i : Fin 4) : LinearMap.trace F₂ GF128 (Q i) = 0 := by
    have hh := (hi i).isProj_range.trace
    rw [show LinearMap.range (Q i) = LinearMap.range (E i) from right_scaled_rank u hu (E i),
      hE] at hh
    exact hh.trans (by decide)
  have hId : ∑ i, Q i = (LinearMap.id : Operator) := by
    ext z
    have hh := DFunLike.congr_fun hs (u⁻¹ * z)
    simpa [Q, LinearMap.sum_apply, hu] using hh
  have h := congrArg (LinearMap.trace F₂ GF128) hId
  rw [map_sum, LinearMap.trace_id, finrank_GF128] at h
  simp only [htrace, sum_const_zero] at h
  exact (by decide : (0 : F₂) ≠ 7) h

end Lemmata.GF128Rank

end

/-! TypeFiveStructure -/

@[expose] public section

namespace Lemmata.GF128Rank

open Finset LinearMap Module

private theorem incidentGroups_card (v : Fin 4) : (incidentGroups v).card = 4 := by
  revert v
  decide +kernel

private def activeMessages (f : BitVec 3) : Finset (Fin 8) :=
  Finset.univ.filter fun x => dot3 f.toNat x.val = true

private theorem activeMessages_card (c : BitVec 3) (hc : c ≠ 0) :
    (activeMessages c).card = 4 := by
  have h : ∀ i : Fin 8, (⟨i⟩ : BitVec 3) ≠ 0 → (activeMessages ⟨i⟩).card = 4 := by
    decide +kernel
  exact h c.toFin hc

private theorem frame_common_vertices (w : BitVec 9) (x : BitVec 3)
    (hw : validFrame w = true) (hx : dot3 (frameGroup w 6).toNat x.toNat = true) :
    ∃ i : Fin 4, frameVertex w i = x := by
  have hf := (validFrame_spec w).mp hw
  let c := frameGroup w 6
  have hAt (i : Fin 4) : dot3 c.toNat (frameVertex w i).toNat = true := by
    have H := congrArg (fun u : BitVec 4 => rowVector u i) (hf.2.2.2.1 6).2
    have h15 (i : Fin 4) : rowVector (tetrahedronIncidence 6) i = 1 := by revert i; decide +kernel
    change rowVector (frameSupport w c) i = rowVector (tetrahedronIncidence 6) i at H
    rw [frameSupport, rowVector_packCoordinates, h15] at H
    cases h : dot3 c.toNat (frameVertex w i).toNat <;> simp [h] at H ⊢
  let vertices := (Finset.univ : Finset (Fin 4)).image (fun i => (frameVertex w i).toFin)
  have hsubset : vertices ⊆ activeMessages c := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    unfold activeMessages
    exact Finset.mem_filter.mpr ⟨mem_univ _, hAt i⟩
  have hinj : Function.Injective (fun i => (frameVertex w i).toFin) := by
    intro i j h
    exact hf.1 (BitVec.eq_of_toNat_eq (congrArg Fin.val h))
  have hcard : vertices.card = 4 := by
    simp [vertices, Finset.card_image_of_injective _ hinj]
  have he : vertices = activeMessages c := Finset.eq_of_subset_of_card_le hsubset
    (by rw [hcard, activeMessages_card c (hf.2.2.2.1 6).1])
  have hm : x.toFin ∈ activeMessages c := by
    unfold activeMessages
    exact Finset.mem_filter.mpr ⟨mem_univ _, hx⟩
  rw [← he] at hm
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
  exact ⟨i, BitVec.eq_of_toNat_eq (congrArg Fin.val hi)⟩

/-- The selected common group has rank two and leaves a rank-six operator at
one vertex. Every group retains its actual pair of restriction positions. -/
structure TypeFiveStar (B : Fin 14 → Operator) (x : Fin 4 → GF128)
    (G : Fin 7 → Operator) where
  positions : Fin 7 → Finset (Fin 14)
  cover : ∀ i, ∃ g, i ∈ positions g
  disjoint : ∀ i j, i ≠ j → Disjoint (positions i) (positions j)
  vertexInjective : Function.Injective x
  vertexNonzero : ∀ i, x i ≠ 0
  vertexSum : ∑ i, x i = 0
  groupSize : ∀ g, (positions g).card = 2
  groupSum : ∀ g, G g = ∑ i ∈ positions g, B i
  groupRank : ∀ g, finrank F₂ (range (G g)) = 2
  vertexIdentity : ∀ i, slice (x i) = ∑ g ∈ incidentGroups i, G g
  residualRank : ∀ i, 5 ≤ finrank F₂ (range (slice (x i) - G 6)) ∧
    finrank F₂ (range (slice (x i) - G 6)) ≤ 6
  someRankSix : ∃ i, finrank F₂ (range (slice (x i) - G 6)) = 6

set_option maxHeartbeats 0 in
/-- A type-5 restriction of a padded twenty-term basis admits the anchor
used in the rank-two common-group search. -/
theorem typeFive_star_of_restriction
    (h13 : ExcludesExtensions 13 [1, 2, 2, 2, 2, 2, 2]) (B : Fin 14 → Operator) (D : Fin 6 → Operator)
    (hB : RestrictedAlgorithm groupedPattern5 B) (hD : ∀ i, IsRankOne (D i))
    (hli : LinearIndependent F₂ (Sum.elim B D))
    (hspan : sliceSpace ≤ Submodule.span F₂ (Set.range (Sum.elim B D))) :
    ∃ (x : Fin 4 → GF128) (G : Fin 7 → Operator), Nonempty (TypeFiveStar B x G) := by
  classical
  obtain ⟨e, a, b, c, he, hterms, hnonzero, hmul, hprof⟩ := hB
  have hR (i : Fin 14 ⊕ Fin 6) : IsRankOne (Sum.elim B D i) := by
    cases i with
    | inl i => exact ⟨b i, c i, hterms i⟩
    | inr i => exact hD i
  have halg (z : MessageThree) : slice (e z) = ∑ i, a i z • B i := by
    ext y
    simpa [hterms, LinearMap.sum_apply, ← mul_smul] using hmul z y
  have hn (z : BitVec 3) (hz : z ≠ 0) : e (rowVector z) ≠ 0 := by
    intro h
    exact hz (rowVector_injective ((he (h.trans e.map_zero.symm)).trans rowVector_zero.symm))
  have hsize (z : BitVec 3) (hz : z ≠ 0) : (maskGroup a z).card = 2 := by
    rw [card_maskGroup a hz]
    have hp : z.toNat - 1 < (axisProfileThree a).length := by
      rw [axisProfileThree_length]
      have := z.toFin.isLt
      omega
    have hh := hprof.mem_iff.mp (List.getElem_mem (l := axisProfileThree a) (n := z.toNat - 1) hp)
    rw [List.getElem?_eq_getElem hp, Option.getD_some]
    simpa [groupedPattern5] using hh
  let Group (z : BitVec 3) := operatorSum b c (maskGroup a z)
  have hRank (z : BitVec 3) (hz : z ≠ 0) : finrank F₂ (range (Group z)) = 2 := by
    obtain ⟨p, q, hpq, hset⟩ := card_eq_two.mp (hsize z hz)
    have hp : p ∈ maskGroup a z := by simp [hset]
    have hq : q ∈ maskGroup a z := by simp [hset]
    have hm : formMaskThree (a p) = formMaskThree (a q) :=
      ((mem_filter.mp hp).2).trans (mem_filter.mp hq).2.symm
    have ha : a p = a q := by
      apply LinearMap.ext
      intro y
      rw [formMaskThree_eval, formMaskThree_eval, hm]
    change finrank F₂ (range (operatorSum b c (maskGroup a z))) = 2
    rw [hset, operatorSum, sum_insert (by simpa using hpq), sum_singleton, ← hterms, ← hterms]
    exact typeFive_equal_group_rank_two h13 B D hli hR hspan e he a halg p q hpq ha
  have hVertex (w : BitVec 9) (hw : validFrame w = true) (i : Fin 4) :
      (∑ g ∈ incidentGroups i, Group (frameGroup w g)) = slice (e (rowVector (frameVertex w i))) :=
    (slice_eq_tetrahedronSum a b c e hmul hw i).symm
  let start : BitVec 9 := 273
  have hstart : validFrame start = true := by decide +kernel
  let u := e (rowVector (frameVertex start 0))
  have hu : u ≠ 0 := hn _ (((validFrame_spec _).mp hstart).2.1 0)
  let p := (Finset.equivFinOfCardEq (incidentGroups_card 0)).symm
  let F (i : Fin 4) := Group (frameGroup start (p i).val)
  have hF (i : Fin 4) : finrank F₂ (range (F i)) = 2 :=
    hRank _ (((validFrame_spec _).mp hstart).2.2.2.1 _).1
  have hsum : ∑ i, F i = slice u := by
    calc
      (∑ i, F i) = ∑ g : incidentGroups 0, Group (frameGroup start g.val) :=
        Equiv.sum_comp p (fun g : incidentGroups 0 => Group (frameGroup start g.val))
      _ = slice u :=
        (Finset.sum_coe_sort (incidentGroups 0) (fun g => Group (frameGroup start g))).trans
          (hVertex start hstart 0)
  obtain ⟨j, hj⟩ := typeFive_exists_rankSix_residual u hu F hF hsum
  let chosen := frameGroup start (p j).val
  have hc : chosen ≠ 0 := (((validFrame_spec _).mp hstart).2.2.2.1 _).1
  obtain ⟨w, _, hw, hwchosen⟩ := frame_exists_with_common chosen hc
  have hv := (validFrame_spec w).mp hw
  have hd : dot3 chosen.toNat (frameVertex start 0).toNat = true := by
    rw [show chosen = frameGroup start (p j).val from rfl, frameGroup_eval hstart]
    exact (mem_filter.mp (p j).property).2
  obtain ⟨i, hi⟩ := frame_common_vertices w (frameVertex start 0) hw (by rwa [hwchosen])
  let x (i : Fin 4) := e (rowVector (frameVertex w i))
  let G (g : Fin 7) := Group (frameGroup w g)
  refine ⟨x, G, ⟨⟨fun g => maskGroup a (frameGroup w g), ?_, fun _ _ h => frameGroups_disjoint a hw h,
    he.comp (rowVector_injective.comp hv.1), fun i => hn _ (hv.2.1 i), ?_,
    fun g => hsize _ (hv.2.2.2.1 g).1, ?_, fun g => hRank _ (hv.2.2.2.1 g).1,
    fun i => (hVertex w hw i).symm, ?_, ?_⟩⟩⟩
  · intro j
    have hne : formMaskThree (a j) ≠ 0 := fun h => hnonzero j ((formMaskThree_eq_zero _).mp h)
    obtain ⟨g, hg⟩ := hv.2.2.2.2 _ hne
    exact ⟨g, by simp [maskGroup, hg]⟩
  · change (∑ i, e (rowVector (frameVertex w i))) = 0
    rw [← map_sum, frameVertex_zero_sum, map_zero]
  · intro g
    simp [G, Group, operatorSum, hterms]
  · intro i
    let q := (Finset.equivFinOfCardEq (incidentGroups_card i)).symm
    let H (j : Fin 4) := G (q j).val
    have hH (j : Fin 4) : finrank F₂ (range (H j)) = 2 := hRank _ (hv.2.2.2.1 _).1
    have hh : ∑ j, H j = slice (x i) := by
      calc
        (∑ j, H j) = ∑ g : incidentGroups i, G g.val :=
          Equiv.sum_comp q (fun g : incidentGroups i => G g.val)
        _ = slice (x i) :=
          (Finset.sum_coe_sort (incidentGroups i) G).trans (hVertex w hw i)
    obtain ⟨j, hj⟩ := q.surjective ⟨6, common_incident i⟩
    have h' := typeFive_residual_rank_bounds (x i) (hn _ (hv.2.1 i)) H hH hh j
    have hval : (q j).val = (6 : Fin 7) := congrArg Subtype.val hj
    have hj' : H j = G 6 := by
      change G (q j).val = G 6
      rw [hval]
    rwa [hj'] at h'
  · refine ⟨i, ?_⟩
    change finrank F₂ (range (slice (e (rowVector (frameVertex w i))) - Group (frameGroup w 6))) = 6
    rw [hi, hwchosen]
    exact hj

end Lemmata.GF128Rank

end
