module

public import Lemmata.GF128Rank.TypeFiveTraceCompute
public import Lemmata.GF128Rank.AnchorAgenda
public import Lemmata.GF128Rank.TypeFiveStructure
public import Lemmata.GF128Rank.Rank13PlaneTerminal
public import Lemmata.GF128Rank.TypeFiveCommonCompute

/-! ImagePlaneNormalize -/

@[expose] public section

namespace Lemmata.GF128Rank

open Module Submodule

def imagePlaneChoices (q : BitVec 7) : List (BitVec 7) := [1, invWord q, invWord (1 ^^^ q)]

def imagePlaneMatches (q r s : BitVec 7) : Bool :=
  s != 0 && r != 0 && r != 1 &&
    sortMasks [s, mulWord s q, mulWord s (1 ^^^ q)] == sortMasks [1,r,1 ^^^ r]

set_option maxHeartbeats 0 in
private theorem imagePlaneCover_checked (q : BitVec 7) (h₀ : q ≠ 0) (h₁ : q ≠ 1) :
    (imagePlaneChoices q).any (fun s => imagePlaneRepresentatives.any (fun r => imagePlaneMatches q r s)) =
      true := by
  revert q
  decide +kernel

private theorem span_binary_triangle (x y : GF128) :
    span F₂ {x,y,x+y} = span F₂ {x,y} := by
  apply le_antisymm
  · apply span_le.mpr
    rintro z (rfl | rfl | hz)
    · exact subset_span (by simp)
    · exact subset_span (by simp)
    · obtain rfl : z = x + y := hz
      exact add_mem (subset_span (by simp)) (subset_span (by simp))
  · exact span_mono (by intro z hz; rcases hz with rfl | rfl <;> simp)

theorem imagePlaneMatches_sound (q r s : BitVec 7) (h : imagePlaneMatches q r s = true) :
    s ≠ 0 ∧ r ≠ 0 ∧ r ≠ 1 ∧
      span F₂ {decodeField s, decodeField s * decodeField q} = span F₂ {1, decodeField r} := by
  simp only [imagePlaneMatches, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
  obtain ⟨⟨⟨h₀,h₁⟩,h₂⟩,he⟩ := h
  refine ⟨h₀,h₁,h₂, ?_⟩
  have hp := (sortMasks_perm [s, mulWord s q, mulWord s (1 ^^^ q)]).symm.trans
    (he.symm ▸ sortMasks_perm [1,r,1 ^^^ r])
  have hm := hp.map decodeField
  simp only [List.map_cons, List.map_nil, mulWord_spec, decodeField_xor, decodeField_one, mul_add,
    mul_one] at hm
  rw [← span_binary_triangle, ← span_binary_triangle]
  congr 1
  ext z
  simpa only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    using hm.mem_iff (a := z)

/-- Every binary two-dimensional subspace of the field can be scaled to
one of the twenty-one checked image plane representatives. -/
theorem normalize_imagePlane (V : Submodule F₂ GF128) (hV : finrank F₂ V = 2) :
    ∃ (r : BitVec 7) (d : GF128) (hd : d ≠ 0), r ∈ imagePlaneRepresentatives ∧
      V.map (scale d hd).toLinearMap = span F₂ {1, decodeField r} := by
  let β := Module.finBasisOfFinrankEq F₂ V hV
  let a := (β 0).val
  let b := (β 1).val
  have ha : a ≠ 0 := fun h => β.ne_zero 0 (Subtype.ext h)
  have hb : b ≠ 0 := fun h => β.ne_zero 1 (Subtype.ext h)
  have hab : a ≠ b := fun h => (by decide : (0 : Fin 2) ≠ 1) (β.injective (Subtype.ext h))
  let q := packCoordinates (powerBasis.equivFun (a⁻¹ * b))
  have hq : decodeField q = a⁻¹ * b := by
    change decodeField (packCoordinates (powerBasis.equivFun (a⁻¹ * b))) = _
    rw [decodeField, rowVector_packCoordinates, LinearEquiv.symm_apply_apply]
  have hq₀ : q ≠ 0 := by
    intro hq₀
    rw [hq₀, decodeField_zero] at hq
    exact (mul_ne_zero (inv_ne_zero ha) hb) hq.symm
  have hq₁ : q ≠ 1 := by
    intro hq₁
    rw [hq₁, decodeField_one] at hq
    exact hab (by simpa [ha] using congrArg (a * ·) hq)
  obtain ⟨s, _, hsome⟩ := List.any_eq_true.mp (imagePlaneCover_checked q hq₀ hq₁)
  obtain ⟨r, hr, hpair⟩ := List.any_eq_true.mp hsome
  obtain ⟨hs, _, _, hspan⟩ := imagePlaneMatches_sound _ _ _ hpair
  have hs₀ : decodeField s ≠ 0 := fun h => hs (decodeField_injective (h.trans decodeField_zero.symm))
  let d := decodeField s * a⁻¹
  have hd : d ≠ 0 := mul_ne_zero hs₀ (inv_ne_zero ha)
  have hRange : Set.range (V.subtype ∘ β) = {a,b} := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp [a,b]
    · rintro (rfl | h)
      · exact ⟨0,rfl⟩
      · obtain rfl : z = b := h
        exact ⟨1,rfl⟩
  have hV' : V = span F₂ {a,b} := by
    rw [← hRange, Set.range_comp, ← map_span, β.span_eq, Submodule.map_top, range_subtype]
  refine ⟨r,d,hd,hr, ?_⟩
  rw [hV', map_span, Set.image_insert_eq, Set.image_singleton]
  have he₁ : scale d hd a = decodeField s := by simp [d, ha]
  have he₂ : scale d hd b = decodeField s * decodeField q := by simp [d, hq, mul_assoc]
  change span F₂ {scale d hd a, scale d hd b} = span F₂ {1, decodeField r}
  rw [he₁, he₂]
  exact hspan

end Lemmata.GF128Rank

end

/-! RankTwoCommon -/

@[expose] public section

namespace Lemmata.GF128Rank

open Module LinearMap Submodule

private theorem binaryTwoByTwo_kernel (a b c d : F₂) :
    a * d + b * c = 0 ↔ ∃ x y : F₂, (x ≠ 0 ∨ y ≠ 0) ∧
      a * x + b * y = 0 ∧ c * x + d * y = 0 := by
  revert a b c d
  decide +kernel

private theorem binary_row_eq (a b x y : F₂) :
    (1 + a) * x + b * y = 0 ↔ x * a + y * b = x := by
  revert a b x y
  decide +kernel

private theorem smul_pair_nonzero (a b : GF128) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    {x y : F₂} (h : x ≠ 0 ∨ y ≠ 0) :
    x • a + y • b ≠ 0 := by
  rcases eq_zero_or_one x with rfl | rfl <;> rcases eq_zero_or_one y with rfl | rfl
  · simp at h
  · simpa only [zero_smul, one_smul, zero_add] using hb
  · simpa only [zero_smul, one_smul, add_zero] using ha
  · rw [one_smul, one_smul, ← CharTwo.sub_eq_add]
    exact sub_ne_zero.mpr hab

private theorem rank_le_six_iff_kernel (P : Operator) :
    finrank F₂ (range P) ≤ 6 ↔ ∃ x : GF128, x ≠ 0 ∧ P x = 0 := by
  have hr := finrank_range_add_finrank_ker P
  rw [finrank_GF128] at hr
  constructor
  · intro h
    by_contra hn
    have hker : ker P = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      exact Classical.byContradiction (fun hnx => hn ⟨x, hnx, LinearMap.mem_ker.mp hx⟩)
    rw [hker, finrank_bot] at hr
    omega
  · rintro ⟨x, hx, hP⟩
    have hker : ker P ≠ ⊥ := by
      intro he
      have hm : x ∈ ker P := LinearMap.mem_ker.mpr hP
      rw [he, Submodule.mem_bot] at hm
      exact hx hm
    have hdim : finrank F₂ (ker P) ≠ 0 := fun h => hker (Submodule.finrank_eq_zero.mp h)
    omega

private theorem mul_smul_inverse (u a : GF128) (hu : u ≠ 0) (x : F₂) :
    u * (x • (u⁻¹ * a)) = x • a := by
  rw [Algebra.mul_smul_comm]
  simp [hu]

/-- The condition that a rank-two common operator leaves a nontrivial
kernel at a slice becomes one linear equation in its second covector. -/
theorem rankTwo_common_residual_iff (u a b : GF128) (hu : u ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (f g : GF128 →ₗ[F₂] F₂) :
    finrank F₂ (range (slice u - (f.smulRight a + g.smulRight b))) ≤ 6 ↔
      g ((1 + f (u⁻¹ * a)) • (u⁻¹ * b) + (f (u⁻¹ * b)) • (u⁻¹ * a)) = 1 + f (u⁻¹ * a) := by
  let a' := u⁻¹ * a
  let b' := u⁻¹ * b
  let l := f a'
  let m := f b'
  let n := g a'
  let p := g b'
  have ha' : a' ≠ 0 := mul_ne_zero (inv_ne_zero hu) ha
  have hb' : b' ≠ 0 := mul_ne_zero (inv_ne_zero hu) hb
  have hab' : a' ≠ b' := fun h => hab (mul_left_cancel₀ (inv_ne_zero hu) h)
  have hdet : (1 + l) * (1 + p) + m * n = 0 ↔ (1 + l) * p + m * n = 1 + l := by
    rw [mul_add, mul_one]
    change (1 + l) + ((1 + l) * p) + m * n = 0 ↔ _
    rw [add_assoc, ← CharTwo.sub_eq_add (x := 1 + l)]
    constructor
    · intro h
      exact (sub_eq_zero.mp h).symm
    · intro h
      rw [h, sub_self]
  rw [rank_le_six_iff_kernel]
  change (∃ x : GF128, x ≠ 0 ∧ u * x - (f x • a + g x • b) = 0) ↔
    g ((1 + l) • b' + m • a') = 1 + l
  rw [map_add, map_smul, map_smul]
  change _ ↔ (1 + l) * p + m * n = 1 + l
  rw [← hdet, binaryTwoByTwo_kernel]
  constructor
  · rintro ⟨z, hz, h⟩
    have hz' : z = f z • a' + g z • b' := by
      have he := congrArg (u⁻¹ * ·) (sub_eq_zero.mp h)
      simpa only [inv_mul_cancel_left₀ hu, mul_add, Algebra.mul_smul_comm, a', b'] using he
    have hv : f z ≠ 0 ∨ g z ≠ 0 := by
      by_contra! h
      exact hz (by simpa [h.1, h.2] using hz')
    have hf := congrArg f hz'
    have hg := congrArg g hz'
    rw [map_add, map_smul, map_smul] at hf hg
    have hg' := (binary_row_eq p n (g z) (f z)).mpr ((add_comm _ _).trans hg.symm)
    exact ⟨f z, g z, hv, (binary_row_eq l m _ _).mpr hf.symm, by simpa only [add_comm] using hg'⟩
  · rintro ⟨x,y,hxy,h₁,h₂⟩
    let z := x • a' + y • b'
    have hf : f z = x := by
      simpa only [z, map_add, map_smul, smul_eq_mul] using (binary_row_eq l m x y).mp h₁
    have hg : g z = y := by
      have h := (binary_row_eq p n y x).mp (by rwa [add_comm])
      calc
        g z = x * n + y * p := by simp [z, p, n, smul_eq_mul]
        _ = y * p + x * n := add_comm _ _
        _ = y := h
    refine ⟨z, smul_pair_nonzero a' b' ha' hb' hab' hxy, ?_⟩
    rw [hf, hg]
    change u * (x • (u⁻¹ * a) + y • (u⁻¹ * b)) - _ = 0
    rw [mul_add, mul_smul_inverse u a hu x, mul_smul_inverse u b hu y, sub_self]

end Lemmata.GF128Rank

end

/-! TypeFiveCommon -/

@[expose] public section

namespace Lemmata.GF128Rank

open Finset LinearMap Module Submodule

private theorem decodeTypeFiveCommonEquation (u r f : BitVec 7) :
    let a := (decodeField u)⁻¹
    let b := a * decodeField r
    let l := decodeForm f a
    let m := decodeForm f b
    decodeField (typeFiveCommonEquation u r f).1 = (1 + l) • b + m • a ∧
      (if (typeFiveCommonEquation u r f).2 then (1 : F₂) else 0) = 1 + l := by
  simp only [← invWord_spec, ← mulWord_spec, decodeForm_apply, typeFiveCommonEquation, decodeField_xor]
  have he (l m : Bool) (a b : BitVec 7) :
      decodeField (if l then 0 else b) + decodeField (if m then a else 0) =
        (1 + (if l then (1 : F₂) else 0)) • decodeField b +
          (if m then (1 : F₂) else 0) • decodeField a ∧
      (if !l then (1 : F₂) else 0) = 1 + (if l then 1 else 0) := by
    cases l <;> cases m <;> simp [CharTwo.add_self_eq_zero] <;> exact decodeField_zero
  exact he _ _ _ _

/-- The form table is exact for every normalized rank-two image plane.
Arbitrary forms on the two matrix axes are allowed. -/
theorem mem_typeFiveSecondForms_iff (vertices : List (BitVec 7)) (r f g : BitVec 7)
    (hV : ∀ u ∈ vertices, u ≠ 0) (hr₀ : r ≠ 0) (hr₁ : r ≠ 1) :
    g ∈ typeFiveSecondForms vertices r f ↔
      ∀ u ∈ vertices,
        finrank F₂ (range (slice (decodeField u) -
          ((decodeForm f).smulRight (1 : GF128) + (decodeForm g).smulRight (decodeField r)))) ≤ 6 := by
  have hr₀' : decodeField r ≠ 0 := fun h => hr₀ (decodeField_injective (h.trans decodeField_zero.symm))
  have hr₁' : (1 : GF128) ≠ decodeField r :=
    fun h => hr₁ (decodeField_injective (h.symm.trans decodeField_one.symm))
  rw [typeFiveSecondForms, mem_formsSolving]
  constructor
  · intro h u hu
    have hu' : decodeField u ≠ 0 := fun h => hV u hu (decodeField_injective (h.trans decodeField_zero.symm))
    have he := h _ (List.mem_map.mpr ⟨u,hu,rfl⟩)
    obtain ⟨h₁,h₂⟩ := decodeTypeFiveCommonEquation u r f
    rw [h₁,h₂] at he
    rw [rankTwo_common_residual_iff _ _ _ hu' one_ne_zero hr₀' hr₁', mul_one]
    exact he
  · intro h eq hmem
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hmem
    have hu' : decodeField u ≠ 0 := fun h => hV u hu (decodeField_injective (h.trans decodeField_zero.symm))
    have he := h u hu
    rw [rankTwo_common_residual_iff _ _ _ hu' one_ne_zero hr₀' hr₁', mul_one] at he
    obtain ⟨h₁,h₂⟩ := decodeTypeFiveCommonEquation u r f
    rwa [h₁,h₂]

/-- The labeled pairs and their rank constraints survive conjugation and
the field-plane symmetries. -/
noncomputable def TypeFiveStar.transport {B : Fin 14 → Operator} {x : Fin 4 → GF128} {R : Fin 7 → Operator}
    (h : TypeFiveStar B x R) (G : Operator ≃ₗ[F₂] Operator) (f : GF128 ≃ₗ[F₂] GF128)
    (hRank : ∀ A : Operator, finrank F₂ (range (G A)) = finrank F₂ (range A))
    (hSlice : ∀ u, G (slice u) = slice (f u)) :
    TypeFiveStar (G ∘ B) (f ∘ x) (G ∘ R) where
  positions := h.positions
  cover := h.cover
  disjoint := h.disjoint
  vertexInjective := f.injective.comp h.vertexInjective
  vertexNonzero i := fun hz => h.vertexNonzero i (f.injective (hz.trans f.map_zero.symm))
  vertexSum := by simp [← map_sum, h.vertexSum]
  groupSize := h.groupSize
  groupSum i := by simpa only [Function.comp_apply, map_sum] using congrArg G (h.groupSum i)
  groupRank i := (hRank _).trans (h.groupRank i)
  vertexIdentity i := by
    simpa only [Function.comp_apply, hSlice, map_sum] using congrArg G (h.vertexIdentity i)
  residualRank i := by
    change 5 ≤ finrank F₂ (range (slice (f (x i)) - G (R 6))) ∧
      finrank F₂ (range (slice (f (x i)) - G (R 6))) ≤ 6
    rw [← hSlice (x i), ← map_sub, hRank]
    exact h.residualRank i
  someRankSix := h.someRankSix.elim (fun i hi => ⟨i, by
    change finrank F₂ (range (slice (f (x i)) - G (R 6))) = 6
    rwa [← hSlice (x i), ← map_sub, hRank]⟩)

private theorem imageRepresentative_nonzero_ne_one (r : BitVec 7) (h : r ∈ imagePlaneRepresentatives) :
    r ≠ 0 ∧ r ≠ 1 := by
  have he : imagePlaneRepresentatives.all (fun r => r != 0 && r != 1) = true := by decide +kernel
  have hh := List.all_eq_true.mp he r h
  simpa only [Bool.and_eq_true, bne_iff_ne] using hh

/-- Normalize the image of the selected common pair and recover its two
covectors. The second covector occurs in the exact bitset enumeration. -/
theorem typeFiveCommon_normalize {B : Fin 14 → Operator} {x : Fin 4 → GF128} {R : Fin 7 → Operator}
    (h : TypeFiveStar B x R) :
    ∃ (r f g : BitVec 7) (G : Operator ≃ₗ[F₂] Operator) (words : Fin 4 → BitVec 7),
      r ∈ imagePlaneRepresentatives ∧ (∀ i, decodeField (words i) = x i) ∧
      (∀ A : Operator, finrank F₂ (range (G A)) = finrank F₂ (range A)) ∧
      sliceSpace.map G.toLinearMap = sliceSpace ∧
      G (R 6) = (decodeForm f).smulRight (1 : GF128) + (decodeForm g).smulRight (decodeField r) ∧
      g ∈ typeFiveSecondForms (List.ofFn words) r f ∧
      Nonempty (TypeFiveStar (G ∘ B) x (G ∘ R)) := by
  obtain ⟨r,d,hd,hr,hspan⟩ := normalize_imagePlane (range (R 6)) (h.groupRank 6)
  obtain ⟨hr₀,hr₁⟩ := imageRepresentative_nonzero_ne_one r hr
  let K := scale d hd
  let G : Operator ≃ₗ[F₂] Operator := K.arrowCongr K
  have hRank := rank_arrowCongr K K
  have hs (u : GF128) : G (slice u) = slice u := scale_conj_slice d hd u
  have hS : sliceSpace.map G.toLinearMap = sliceSpace := by
    apply le_antisymm
    · rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
      exact ⟨u,(hs u).symm⟩
    · rintro _ ⟨u,rfl⟩
      exact ⟨slice u,⟨u,rfl⟩,hs u⟩
  let Y := range (G (R 6))
  have hY : Y = span F₂ {1, decodeField r} := by
    change range (K.arrowCongr K (R 6)) = _
    rw [show range (K.arrowCongr K (R 6)) = (range (R 6)).map K.toLinearMap by
      apply le_antisymm
      · rintro _ ⟨y,rfl⟩
        exact ⟨R 6 (K.symm y),⟨_,rfl⟩,rfl⟩
      · rintro _ ⟨_,⟨y,rfl⟩,rfl⟩
        exact ⟨K y, by change K (R 6 (K.symm (K y))) = _; rw [K.symm_apply_apply]; rfl⟩]
    exact hspan
  have hdim : finrank F₂ Y = 2 := (hRank _).trans (h.groupRank 6)
  have hm₁ : (1 : GF128) ∈ Y := hY.symm ▸ subset_span (by simp)
  have hm₂ : decodeField r ∈ Y := hY.symm ▸ subset_span (by simp)
  let v : Fin 2 → Y := ![⟨1,hm₁⟩,⟨decodeField r,hm₂⟩]
  have hli : LinearIndependent F₂ v := by
    rw [linearIndependent_fin2]
    constructor
    · intro he
      exact hr₀ (decodeField_injective ((congrArg Subtype.val he).trans decodeField_zero.symm))
    · intro q hq
      have he : q • decodeField r = (1 : GF128) := congrArg Subtype.val hq
      rcases eq_zero_or_one q with rfl | rfl
      · simp at he
      · rw [one_smul] at he
        exact hr₁ (decodeField_injective (he.trans decodeField_one.symm))
  let β := basisOfLinearIndependentOfCardEqFinrank' v hli (by simp [hdim])
  have hv (i) : β i = v i := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' v hli _) i
  let F (i : Fin 2) := (β.coord i).comp ((G (R 6)).codRestrict Y (fun x => ⟨x,rfl⟩))
  have hsplit : G (R 6) = (F 0).smulRight (1 : GF128) + (F 1).smulRight (decodeField r) := by
    have he := split_of_image_basis (G (R 6)) β
    rw [Fin.sum_univ_two, hv 0, hv 1] at he
    exact he
  obtain ⟨f,hf⟩ := decodeForm_surjective (F 0)
  obtain ⟨g,hg⟩ := decodeForm_surjective (F 1)
  let words i := packCoordinates (powerBasis.equivFun (x i))
  have hwords (i) : decodeField (words i) = x i := by
    change decodeField (packCoordinates (powerBasis.equivFun (x i))) = _
    rw [decodeField, rowVector_packCoordinates, LinearEquiv.symm_apply_apply]
  have hh := h.transport G (LinearEquiv.refl F₂ GF128) hRank hs
  change TypeFiveStar (G ∘ B) x (G ∘ R) at hh
  refine ⟨r,f,g,G,words,hr,hwords,hRank,hS,?_,?_,⟨hh⟩⟩
  · rwa [hf,hg]
  · apply (mem_typeFiveSecondForms_iff _ _ _ _ ?_ hr₀ hr₁).mpr
    · intro u hu
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
      rw [hwords, hf, hg, ← hsplit]
      exact (hh.residualRank i).2
    · intro u hu hzero
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
      exact h.vertexNonzero i ((hwords i).symm.trans (hzero ▸ decodeField_zero))

end Lemmata.GF128Rank

end
