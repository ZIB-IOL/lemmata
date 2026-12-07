module

public import Lemmata.GF128Rank.Rank13BoxesCompute
public import Lemmata.GF128Rank.RankTwoFactors
public import Lemmata.GF128Rank.OperatorWords
public import Lemmata.GF128Rank.AnchorAgendaData
public import Lemmata.GF128Rank.BasisCompletion
public import Lemmata.GF128Rank.TracePeerCompute
public import Lemmata.GF128Rank.TraceWords
public import Lemmata.GF128Rank.Rank13Census

/-! Rank13Boxes -/

@[expose] public section

namespace Lemmata.GF128Rank

open Module Submodule

/-- Ordered pairs preserve exactly the atom membership of the input pair. -/
theorem mem_orderedPair (x a b : BitVec 49) : x ∈ orderedPair a b ↔ x = a ∨ x = b := by
  unfold orderedPair
  split <;> simp [or_comm]

/-- Both orders of each split lead to the same pair in the grouped search. -/
theorem mem_edgeSplits_complete (w a b : BitVec 49)
    (hr : finrank F₂ (LinearMap.range (packedOperator w)) = 2)
    (ha : IsRankOne (packedOperator a)) (hb : IsRankOne (packedOperator b)) (hs : a ^^^ b = w) :
    orderedPair a b ∈ edgeSplits w := by
  obtain ⟨x, y, he⟩ := (rankOne_iff_packedAtom _).mp ha
  obtain ⟨z, t, he'⟩ := (rankOne_iff_packedAtom _).mp hb
  obtain rfl : a = packedAtom x y := packedOperator_injective he
  obtain rfl : b = packedAtom z t := packedOperator_injective he'
  exact List.mem_eraseDups.mpr (List.mem_map.mpr
    ⟨_, mem_packedRankTwoFactors_of_split w hr x y z t hs, rfl⟩)

/-- The extension obstruction supplied by the rank-13 boxes for one star. -/
def ExcludesStarZero (a : Rank13Anchor) (t : Rank13Triangle) : Prop :=
  ∀ parts ∈ chooseSplittings (rank13SplitBox a t),
    3 ≤ finrank F₂ (packedSpan parts.flatten ⊓ sliceSpace : Submodule F₂ Operator) →
    ∀ A : Operator, IsRankOne A → A ∈ packedSpan parts.flatten ⊔ sliceSpace →
      A ∈ packedSpan parts.flatten

end Lemmata.GF128Rank

end

/-! Rank13ZeroCoverage -/

@[expose] public section

namespace Lemmata.GF128Rank

open Module Submodule

private theorem tetrahedronEdgeEnds_complete (i j : Fin 4) (h : i ≠ j) :
    ∃ g, tetrahedronEdgeEnds g = (i, j) ∨ tetrahedronEdgeEnds g = (j, i) := by
  revert i j
  decide +kernel

/-- Relabeling the vertices permutes the actual six atom pairs. -/
theorem Rank13Groups.factors_reindex {B : Fin 13 → Operator} {R : Operator}
    {E : Fin 4 → Fin 4 → Operator} (h : Rank13Groups B R E)
    (hSym : ∀ i j, E i j = E j i) (p : Equiv.Perm (Fin 4)) :
    ∃ A C : Fin 6 → Operator,
      (∀ g, E (p (tetrahedronEdgeEnds g).1) (p (tetrahedronEdgeEnds g).2) = A g + C g) ∧
      Set.range B = insert R (Set.range A ∪ Set.range C) := by
  obtain ⟨A, C, hsum, hB⟩ := h.factors
  let e (g : Fin 6) := tetrahedronEdgeEnds g
  let l (g : Fin 6) := tetrahedronEdgeLabel (p (e g).1) (p (e g).2)
  have hn (g : Fin 6) : l g ≠ 6 := tetrahedronEdgeLabel_ne_common _ _
    (p.injective.ne (tetrahedronEdgeEnds_ne g))
  let q (g : Fin 6) : Fin 6 := ⟨(l g).val, by
    have hb : (l g).val ≠ 6 := fun h' => hn g (Fin.ext h')
    omega⟩
  have hlabel (g : Fin 6) : (q g).castSucc = l g := rfl
  have hpair (g : Fin 6) :
      e (q g) = (p (e g).1, p (e g).2) ∨ e (q g) = (p (e g).2, p (e g).1) := by
    obtain ⟨j, hj⟩ := tetrahedronEdgeEnds_complete (p (e g).1) (p (e g).2)
      (p.injective.ne (tetrahedronEdgeEnds_ne g))
    have he : j = q g := by
      apply Fin.ext
      change j.castSucc.val = (q g).castSucc.val
      rw [hlabel, ← tetrahedronEdgeEnds_label j]
      rcases hj with hj | hj
      · simp only [e, l, hj]
      · rw [hj, tetrahedronEdgeLabel_symmetric]
    exact he ▸ hj
  have hsurj : Function.Surjective q := by
    intro j
    obtain ⟨g, hg⟩ := tetrahedronEdgeEnds_complete (p.symm (e j).1) (p.symm (e j).2)
      (p.symm.injective.ne (tetrahedronEdgeEnds_ne j))
    refine ⟨g, ?_⟩
    apply Fin.ext
    change (q g).castSucc.val = j.castSucc.val
    rw [hlabel, ← tetrahedronEdgeEnds_label j]
    change (tetrahedronEdgeLabel (p (tetrahedronEdgeEnds g).1) (p (tetrahedronEdgeEnds g).2)).val = _
    rcases hg with he | he <;> rw [he] <;> simp [e, tetrahedronEdgeLabel_symmetric]
  refine ⟨A ∘ q, C ∘ q, ?_, ?_⟩
  · intro j
    have hh := hsum (q j)
    change E (e (q j)).1 (e (q j)).2 = _ at hh
    rcases hpair j with hp | hp
    · rwa [hp] at hh
    · rw [hp, hSym] at hh
      exact hh
  · rwa [Set.range_comp, Set.range_comp, hsurj.range_eq, Set.image_univ, Set.image_univ]

private theorem chooseSplittings_ofFn {n : ℕ} (options : Fin n → List (List (BitVec 49)))
    (parts : Fin n → List (BitVec 49)) (h : ∀ i, parts i ∈ options i) :
    List.ofFn parts ∈ chooseSplittings (List.ofFn options) := by
  induction n with
  | zero => simp [chooseSplittings]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    exact List.mem_flatMap.mpr ⟨parts 0, h 0, List.mem_map.mpr
      ⟨List.ofFn (parts ∘ Fin.succ), ih _ _ (fun i => h i.succ), rfl⟩⟩

private theorem chooseSplittings_append_intro (g h : SplitBox) (xs ys : List (List (BitVec 49)))
    (hx : xs ∈ chooseSplittings g) (hy : ys ∈ chooseSplittings h) :
    xs ++ ys ∈ chooseSplittings (g ++ h) := by
  induction g generalizing xs with
  | nil =>
    obtain rfl : xs = [] := by simpa [chooseSplittings] using hx
    exact hy
  | cons a g ih =>
    obtain ⟨p, hp, rest, hr, rfl⟩ : ∃ p ∈ a, ∃ rest ∈ chooseSplittings g, p :: rest = xs := by
      simpa only [chooseSplittings, List.mem_flatMap, List.mem_map] using hx
    exact List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨rest ++ ys, ih rest hr, rfl⟩⟩

private theorem Rank13Triangle.edges_ofFn (t : Rank13Triangle) (a : Rank13Anchor) :
    (List.ofFn fun g : Fin 6 => (t.edges a)[g.val]?.getD 0) = t.edges a := by
  apply List.ext_getElem
  · simp [Rank13Triangle.edges]
  · intro i h₁ h₂
    simp only [List.getElem_ofFn, List.getElem?_eq_getElem h₂, Option.getD_some]

/-- Any actual rank-one splitting of the normalized star is present in the
corresponding box, with the same operator span. -/
theorem rank13SplitBox_realizes (a : Rank13Anchor) (t : Rank13Triangle)
    (A C : Fin 6 → Operator) (hA : ∀ i, IsRankOne (A i)) (hC : ∀ i, IsRankOne (C i))
    (hr : ∀ i : Fin 6, finrank F₂ (LinearMap.range (packedOperator ((t.edges a)[i.val]?.getD 0))) = 2)
    (hs : ∀ i : Fin 6, packedOperator ((t.edges a)[i.val]?.getD 0) = A i + C i) :
    ∃ parts ∈ chooseSplittings (rank13SplitBox a t),
      packedSpan parts.flatten = span F₂ (insert ((decodeForm a.common).smulRight (1 : GF128))
        (Set.range A ∪ Set.range C)) := by
  choose a₁ ha₁ using (fun i => packedOperator_surjective (A i))
  choose a₂ ha₂ using (fun i => packedOperator_surjective (C i))
  let parts (i : Fin 6) := orderedPair (a₁ i) (a₂ i)
  have hparts : List.ofFn parts ∈ chooseSplittings ((t.edges a).map edgeSplits) := by
    have h := chooseSplittings_ofFn (fun i : Fin 6 => edgeSplits ((t.edges a)[i.val]?.getD 0))
      parts (fun i => mem_edgeSplits_complete _ _ _ (hr i) (ha₁ i ▸ hA i) (ha₂ i ▸ hC i)
        (packedOperator_injective (by rw [packedOperator_xor, ha₁, ha₂, hs])))
    change List.ofFn parts ∈ chooseSplittings
      (List.ofFn (edgeSplits ∘ fun i : Fin 6 => (t.edges a)[i.val]?.getD 0)) at h
    rw [← List.map_ofFn, Rank13Triangle.edges_ofFn] at h
    exact h
  let common := packedAtom 1 a.common
  have hc : packedOperator common = (decodeForm a.common).smulRight (1 : GF128) := by
    change packedOperator (packedAtom 1 a.common) = _
    rw [packedAtom_operator]
    change (decodeForm a.common).smulRight (decodeField 1) = _
    rw [decodeField_one]
  refine ⟨List.ofFn parts ++ [[common]], ?_, ?_⟩
  · exact chooseSplittings_append_intro _ _ _ _ hparts (by simp [chooseSplittings, common])
  · rw [packedSpan_eq]
    congr 1
    ext X
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨l, hl, hw⟩ := List.mem_flatten.mp hw
      rcases List.mem_append.mp hl with hl | hl
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
        rcases (mem_orderedPair _ _ _).mp hw with rfl | rfl
        · exact Set.mem_insert_of_mem _ (Or.inl ⟨i, (ha₁ i).symm⟩)
        · exact Set.mem_insert_of_mem _ (Or.inr ⟨i, (ha₂ i).symm⟩)
      · obtain rfl : l = [common] := by simpa using hl
        obtain rfl : w = common := by simpa using hw
        exact Set.mem_insert_iff.mpr (Or.inl hc)
    · intro hX
      rcases Set.mem_insert_iff.mp hX with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact ⟨common, List.mem_flatten.mpr ⟨[common], by simp, by simp⟩, hc⟩
      · exact ⟨a₁ i, List.mem_flatten.mpr ⟨parts i, List.mem_append.mpr (Or.inl
          (List.mem_ofFn.mpr ⟨i, rfl⟩)), (mem_orderedPair _ _ _).mpr (Or.inl rfl)⟩, ha₁ i⟩
      · exact ⟨a₂ i, List.mem_flatten.mpr ⟨parts i, List.mem_append.mpr (Or.inl
          (List.mem_ofFn.mpr ⟨i, rfl⟩)), (mem_orderedPair _ _ _).mpr (Or.inr rfl)⟩, ha₂ i⟩

/-- A certificate for a normalized star can be transferred by a checked
simultaneous symmetry of the slices, common term, and edge operators. -/
def Rank13StarCertificate (P : Rank13Anchor → Rank13Triangle → Prop)
    (a : Rank13Anchor) (t : Rank13Triangle) : Prop :=
  ∃ (s : Rank13Triangle) (H : Operator ≃ₗ[F₂] Operator),
    P a s ∧
    (∀ A : Operator, finrank F₂ (LinearMap.range (H A)) = finrank F₂ (LinearMap.range A)) ∧
    sliceSpace.map H.toLinearMap = sliceSpace ∧
    H ((decodeForm a.common).smulRight (1 : GF128)) = (decodeForm a.common).smulRight (1 : GF128) ∧
    ∀ g : Fin 6, packedOperator ((s.edges a)[g.val]?.getD 0) =
      H (packedOperator ((t.edges a)[g.val]?.getD 0))

abbrev HasStarZeroCertificate := Rank13StarCertificate ExcludesStarZero

theorem ExcludesStarZero.hasCertificate {a : Rank13Anchor} {t : Rank13Triangle}
    (h : ExcludesStarZero a t) : HasStarZeroCertificate a t := by
  refine ⟨t, LinearEquiv.refl _ _, h, fun _ => rfl, ?_, rfl, fun _ => rfl⟩
  exact map_id _

/-- Transport an arbitrary restricted family to a certified star and a
split of its groups. This transports the span, with no order assumption
on the original terms. -/
theorem rank13_packed_span_of_catalogue (P : Rank13Anchor → Rank13Triangle → Prop)
    (hcat : ∀ a ∈ rank13Agenda, ∀ t ∈ rank13Triangles a, Rank13StarCertificate P a t)
    (B : Fin 13 → Operator) (hR : ∀ i, IsRankOne (B i))
    (hcut : ∃ e : MessageThree →ₗ[F₂] GF128, Function.Injective e ∧
      LinearMap.range (slice.comp e) ≤ span F₂ (Set.range B)) :
    ∃ (a : Rank13Anchor) (t : Rank13Triangle) (G : Operator ≃ₗ[F₂] Operator) (parts : List (List (BitVec 49))),
      P a t ∧ parts ∈ chooseSplittings (rank13SplitBox a t) ∧
      (∀ A : Operator, finrank F₂ (LinearMap.range (G A)) = finrank F₂ (LinearMap.range A)) ∧
      sliceSpace.map G.toLinearMap = sliceSpace ∧
      packedSpan parts.flatten = (span F₂ (Set.range B)).map G.toLinearMap ∧
      3 ≤ finrank F₂ (packedSpan parts.flatten ⊓ sliceSpace : Submodule F₂ Operator) := by
  obtain ⟨e, he, hS⟩ := hcut
  have hDim := finrank_intersection_ge_of_slice_restriction _ e he hS
  obtain ⟨x, R, E, hstar, ⟨hgroups⟩⟩ := rank13_grouped_star_of_restriction B
    (restrictedAlgorithm13_of_span B hR e he hS)
  obtain ⟨a, ha, G₀, p, hrank₀, hG₀, hGR₀, hnormalized⟩ := rank13_star_normalize rank13Agenda
    rank13Agenda_covers x R E hstar
  obtain ⟨t₀, ht₀, hEdges₀⟩ := hnormalized.packedTriangle a
  obtain ⟨t, H, hzero, hRankH, hSliceH, hCommon, hE⟩ := hcat a ha t₀ ht₀
  let G := G₀.trans H
  have hrank (A : Operator) :
      finrank F₂ (LinearMap.range (G A)) = finrank F₂ (LinearMap.range A) :=
    (hRankH (G₀ A)).trans (hrank₀ A)
  have hG : sliceSpace.map G.toLinearMap = sliceSpace := by
    change sliceSpace.map (H.toLinearMap.comp G₀.toLinearMap) = sliceSpace
    rw [Submodule.map_comp, hG₀, hSliceH]
  have hGR : G R = (decodeForm a.common).smulRight (1 : GF128) := by
    change H (G₀ R) = _
    rw [hGR₀, hCommon]
  have hEdges (g : Fin 6) : packedOperator ((t.edges a)[g.val]?.getD 0) =
      G (E (p (tetrahedronEdgeEnds g).1) (p (tetrahedronEdgeEnds g).2)) := by
    rw [hE, hEdges₀]
    rfl
  obtain ⟨A, C, hsum, hAtoms⟩ := hgroups.factors_reindex hstar.edgeSymmetric p
  have hGRankOne (F : Operator) (hF : IsRankOne F) : IsRankOne (G F) := by
    apply (rankOne_iff_finrank_range_le_one _).mpr
    rw [hrank]
    exact (rankOne_iff_finrank_range_le_one _).mp hF
  have hr (i : Fin 6) : finrank F₂ (LinearMap.range
      (packedOperator ((t.edges a)[i.val]?.getD 0))) = 2 := by
    rw [hEdges, hrank]
    exact hstar.edgeRank _ _ (p.injective.ne (tetrahedronEdgeEnds_ne i))
  have hs (i : Fin 6) : packedOperator ((t.edges a)[i.val]?.getD 0) = G (A i) + G (C i) := by
    rw [hEdges, hsum, map_add]
  obtain ⟨parts, hparts, hP⟩ := rank13SplitBox_realizes a t (G ∘ A) (G ∘ C)
    (fun i => hGRankOne _ (by
      have hA : A i ∈ insert R (Set.range A ∪ Set.range C) :=
        Set.mem_insert_of_mem _ (Or.inl ⟨i, rfl⟩)
      rw [← hAtoms] at hA
      obtain ⟨j, hj⟩ := hA
      exact hj ▸ hR j))
    (fun i => hGRankOne _ (by
      have hC : C i ∈ insert R (Set.range A ∪ Set.range C) :=
        Set.mem_insert_of_mem _ (Or.inr ⟨i, rfl⟩)
      rw [← hAtoms] at hC
      obtain ⟨j, hj⟩ := hC
      exact hj ▸ hR j)) hr hs
  let U := span F₂ (Set.range B)
  have hU : packedSpan parts.flatten = U.map G.toLinearMap := by
    change packedSpan parts.flatten = (span F₂ (Set.range B)).map G.toLinearMap
    rw [hP, Submodule.map_span, hAtoms]
    have h' : (G.toLinearMap '' insert R (Set.range A ∪ Set.range C)) =
        insert (G R) (Set.range (G ∘ A) ∪ Set.range (G ∘ C)) := by
      simp only [Set.image_insert_eq, Set.image_union, Set.range_comp]
      rfl
    rw [h', hGR]
  have hD : 3 ≤ finrank F₂ (packedSpan parts.flatten ⊓ sliceSpace : Submodule F₂ Operator) := by
    have hh := finrank_mono (show (U ⊓ sliceSpace).map G.toLinearMap ≤ packedSpan parts.flatten ⊓ sliceSpace by
      rw [hU]
      exact le_inf (map_mono inf_le_left) ((map_mono inf_le_right).trans_eq hG))
    rw [G.finrank_map_eq] at hh
    exact hDim.trans hh
  exact ⟨a,t,G,parts,hzero,hparts,hrank,hG,hU,hD⟩

/-- The normalized star zero-fibre claims suffice for the global
rank-13 zero-fibre exclusion. -/
theorem rank13ZeroFibreExclusion_of_orbit_catalogue
    (hcat : ∀ a ∈ rank13Agenda, ∀ t ∈ rank13Triangles a, HasStarZeroCertificate a t) :
    Rank13ZeroFibreExclusion := by
  intro B _ hR hcut X hX hXS
  obtain ⟨a,t,G,parts,hzero,hparts,hrank,hG,hU,hD⟩ :=
    rank13_packed_span_of_catalogue ExcludesStarZero hcat B hR hcut
  let U := span F₂ (Set.range B)
  have hGRankOne (F : Operator) (hF : IsRankOne F) : IsRankOne (G F) := by
    apply (rankOne_iff_finrank_range_le_one _).mpr
    rw [hrank]
    exact (rankOne_iff_finrank_range_le_one _).mp hF
  have hGX : G X ∈ packedSpan parts.flatten ⊔ sliceSpace := by
    rw [hU, ← hG, ← Submodule.map_sup]
    exact ⟨X, hXS, rfl⟩
  have h := hzero parts hparts hD (G X) (hGRankOne X hX) hGX
  rw [hU] at h
  obtain ⟨F, hF, he⟩ := h
  exact (G.injective he) ▸ hF

theorem rank13ZeroFibreExclusion_of_catalogue
    (hcat : ∀ a ∈ rank13Agenda, ∀ t ∈ rank13Triangles a, ExcludesStarZero a t) :
    Rank13ZeroFibreExclusion :=
  rank13ZeroFibreExclusion_of_orbit_catalogue (fun a ha t ht => (hcat a ha t ht).hasCertificate)

end Lemmata.GF128Rank

end

/-! TracePeer -/

@[expose] public section

namespace Lemmata.GF128Rank

open Module Submodule

/-- An accepted trace peer transports the zero-fibre result back to its
original star without any requirement on the order of the rank-one forms. -/
theorem checkedTracePeer_certificate (P : Rank13Anchor → Rank13Triangle → Prop)
    (a : Rank13Anchor) (t s : Rank13Triangle) (hc : checkTracePeer a t s = true) (h : P a s) :
    Rank13StarCertificate P a t := by
  simp only [checkTracePeer, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hc
  let d := decodeField (traceCovectorInv a.common)
  have hd : d ≠ 0 := fun h => hc.1 (decodeField_injective (h.trans decodeField_zero.symm))
  let K := scale d⁻¹ (inv_ne_zero hd)
  let H : Operator ≃ₗ[F₂] Operator := traceAdjointEquiv.trans (K.arrowCongr K)
  have hH (u : GF128) : H (slice u) = slice u := by
    change K.arrowCongr K (traceAdjoint (slice u)) = _
    rw [traceAdjoint_slice, scale_conj_slice]
  have hTrace : traceDual d = decodeForm a.common := by
    change traceDual (decodeField (traceCovectorInv a.common)) = _
    rw [traceCovectorInv_spec, traceDual.apply_symm_apply]
  refine ⟨s, H, h, ?_, ?_, ?_, ?_⟩
  · intro A
    exact (rank_arrowCongr K K (traceAdjoint A)).trans (traceAdjoint_rank A)
  · apply le_antisymm
    · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨u, (hH u).symm⟩
    · rintro _ ⟨u, rfl⟩
      exact ⟨slice u, ⟨u, rfl⟩, hH u⟩
  · rw [← hTrace]
    exact typeThree_trace_exchange_common d hd
  · intro g
    have hl := congrArg (fun (l : List (BitVec 49)) => l[g.val]?.getD 0) hc.2
    have hg : g.val < (t.edges a).length := by simp [Rank13Triangle.edges]
    rw [List.getElem?_map, List.getElem?_eq_getElem hg, Option.map_some, Option.getD_some] at hl
    rw [← hl, List.getElem?_eq_getElem hg, Option.getD_some]
    exact traceExchangeWord_spec a.common _ hd

theorem checkedTracePeer_hasCertificate (a : Rank13Anchor) (t s : Rank13Triangle)
    (hc : checkTracePeer a t s = true) (h : ExcludesStarZero a s) : HasStarZeroCertificate a t :=
  checkedTracePeer_certificate ExcludesStarZero a t s hc h

end Lemmata.GF128Rank

end

/-! Rank13Full -/

@[expose] public section

namespace Lemmata.GF128Rank

open Module Submodule LinearMap

/-- The two consequences of the rank-13 census for any split of a star. -/
def ExcludesStar13 (anchor : Rank13Anchor) (star : Rank13Triangle) : Prop :=
  ExcludesStarZero anchor star ∧
  ∀ parts ∈ chooseSplittings (rank13SplitBox anchor star), ∀ A : Fin 7 → Operator,
    Rank13ExtensionQuotient (packedSpan parts.flatten) (packedSpan (addPackedSlices parts.flatten)) A →
      (∀ i, IsRankOne (A i)) → False

theorem rank13ZeroFibreExclusion_of_full_catalogue
    (hcat : ∀ a ∈ rank13Agenda, ∀ t ∈ rank13Triangles a, Rank13StarCertificate ExcludesStar13 a t) :
    Rank13ZeroFibreExclusion := by
  apply rank13ZeroFibreExclusion_of_orbit_catalogue
  intro a ha t ht
  obtain ⟨s,G,h,hrank,hS,hR,hE⟩ := hcat a ha t ht
  exact ⟨s,G,h.1,hrank,hS,hR,hE⟩

/-- The complete star census excludes all rank-13 restrictions of an
independent twenty-term span. -/
theorem rank13Exclusion_of_catalogue
    (hcat : ∀ a ∈ rank13Agenda, ∀ t ∈ rank13Triangles a, Rank13StarCertificate ExcludesStar13 a t) :
    ExcludesExtensions 13 [1, 2, 2, 2, 2, 2, 2] := by
  intro B A hB hA hspan hli
  obtain ⟨e,a,b,c,he,hterms,_,hmul,_⟩ := hB
  have hR (i : Fin 13) : IsRankOne (B i) := ⟨b i,c i,hterms i⟩
  have hcut : range (slice.comp e) ≤ span F₂ (Set.range B) := by
    rintro _ ⟨x,rfl⟩
    apply (mem_span_range_iff_exists_fun F₂).mpr
    refine ⟨fun i => a i x, ?_⟩
    ext y
    simpa [hterms, ← mul_smul] using (hmul x y).symm
  obtain ⟨anchor,t,G,parts,h,hm,hrank,hSlices,hPacked,hDim⟩ :=
    rank13_packed_span_of_catalogue ExcludesStar13 hcat B hR ⟨e,he,hcut⟩
  let B' := G ∘ B
  let A' := G ∘ A
  have hRankOne (X : Operator) (hX : IsRankOne X) : IsRankOne (G X) := by
    apply (rankOne_iff_finrank_range_le_one _).mpr
    rw [hrank]
    exact (rankOne_iff_finrank_range_le_one _).mp hX
  have hsum : Sum.elim B' A' = G ∘ Sum.elim B A := by
    funext j
    cases j <;> rfl
  have hli' : LinearIndependent F₂ (Sum.elim B' A') := by
    rw [hsum]
    exact hli.map' G.toLinearMap (ker_eq_bot.mpr G.injective)
  have hspan' : sliceSpace ≤ span F₂ (Set.range (Sum.elim B' A')) := by
    rw [hsum, Set.range_comp, show (span F₂ (G '' Set.range (Sum.elim B A))) =
      (span F₂ (Set.range (Sum.elim B A))).map G.toLinearMap from (Submodule.map_span _ _).symm,
      ← hSlices]
    exact map_mono hspan
  have hU : packedSpan parts.flatten = span F₂ (Set.range B') := by
    rw [hPacked, Submodule.map_span, Set.range_comp]
    rfl
  have hcut' := exists_slice_restriction_of_finrank _ (hU ▸ hDim)
  obtain ⟨hQ⟩ := rank13_extension_quotient B' A'
    (fun i => hRankOne _ (hR i)) (fun i => hRankOne _ (hA i))
    hli' hspan' hcut' (rank13ZeroFibreExclusion_of_full_catalogue hcat)
  have hS : packedSpan (addPackedSlices parts.flatten) = packedSpan parts.flatten ⊔ sliceSpace := by
    rw [addPackedSlices, packedSpan_append, packedSpan_slices]
  rw [← hU, ← hS] at hQ
  exact h.2 parts hm A' hQ (fun i => hRankOne _ (hA i))

end Lemmata.GF128Rank

end
