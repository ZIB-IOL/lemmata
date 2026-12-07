module

public import Lemmata.GF128Rank.AxisResidual
public import Mathlib.Logic.Equiv.Sum
public import Lemmata.GF128Rank.Rank14Intersection
public import Lemmata.GF128Rank.Upper

/-! CutReindex -/

@[expose] public section

namespace Lemmata.GF128Rank

open Finset Submodule

/-- Order the positions whose forms survive a cut before those which vanish.
The argument applies with repeated forms and zero forms. -/
theorem reindex_cut_positions {r n : ℕ} (a : Fin r → MessageThree →ₗ[F₂] F₂)
    (hn : (supportOfForms a).card = n) :
    ∃ p : Fin n ⊕ Fin (r - n) ≃ Fin r,
      (∀ i, a (p (Sum.inl i)) ≠ 0) ∧ (∀ i, a (p (Sum.inr i)) = 0) := by
  classical
  let s := supportOfForms a
  let t := (univ : Finset (Fin r)) \ s
  have ht : t.card = r - n := by
    rw [card_sdiff_of_subset (subset_univ s), card_univ, Fintype.card_fin, hn]
  let pe : Fin n ≃ s := (Finset.equivFinOfCardEq hn).symm
  let qt : Fin (r - n) ≃ t := (Finset.equivFinOfCardEq ht).symm
  let qe : Fin (r - n) ≃ {i : Fin r // i ∉ s} := qt.trans (Equiv.subtypeEquivRight
    (fun i => by simp [t]))
  let p := (Equiv.sumCongr pe qe).trans (Equiv.sumCompl (fun i => i ∈ s))
  refine ⟨p, ?_, ?_⟩
  · intro i
    exact (mem_filter.mp (pe i).property).2
  · intro i
    by_contra! h
    exact (qe i).property (mem_filter.mpr ⟨mem_univ _, h⟩)

theorem cut_reindex_profile {r n : ℕ} (a : Fin r → MessageThree →ₗ[F₂] F₂)
    (p : Fin n ⊕ Fin (r - n) ≃ Fin r) (hz : ∀ i, a (p (Sum.inr i)) = 0) :
    axisProfileThree (fun i => a (p (Sum.inl i))) = axisProfileThree a := by
  classical
  have hcard (m : BitVec 3) (hm : m ≠ 0) :
      (maskGroup (fun i => a (p (Sum.inl i))) m).card = (maskGroup a m).card := by
    apply Finset.card_bij (fun i _ => p (Sum.inl i))
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
    · intro i _ j _ h
      exact Sum.inl.inj (p.injective h)
    · intro j hj
      obtain ⟨k, rfl⟩ := p.surjective j
      cases k with
      | inl i => exact ⟨i, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩, rfl⟩
      | inr i =>
        have hh := (mem_filter.mp hj).2
        rw [hz i] at hh
        exact (hm (hh.symm.trans ((formMaskThree_eq_zero _).mpr rfl))).elim
  apply List.ext_getElem
  · rw [axisProfileThree_length, axisProfileThree_length]
  · intro i h₁ h₂
    have hi : i < 7 := (axisProfileThree_length a) ▸ h₂
    let m := BitVec.ofNat 3 (i + 1)
    have hm : m.toNat = i + 1 := Nat.mod_eq_of_lt (by omega)
    have hn : m ≠ 0 := by
      intro h
      rw [h] at hm
      change 0 = i + 1 at hm
      omega
    have h := hcard m hn
    rw [card_maskGroup _ hn, card_maskGroup _ hn, hm, Nat.add_sub_cancel] at h
    simpa only [List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂, Option.getD_some] using h

set_option maxHeartbeats 500000 in
/-- A padded multiplication algorithm can be indexed by the surviving cut
positions and the complementary positions. -/
theorem reindex_padded_cut {n : ℕ} (A : Fin 20 → Operator)
    (hli : LinearIndependent F₂ A) (hspan : sliceSpace ≤ span F₂ (Set.range A))
    (a b : Fin 20 → GF128 →ₗ[F₂] F₂) (c : Fin 20 → GF128)
    (hA : ∀ i, A i = (b i).smulRight (c i))
    (hmul : ∀ x y, x * y = ∑ i, (a i x * b i y) • c i)
    (e : MessageThree →ₗ[F₂] GF128) (hn : (restrictionSupport a e).card = n) :
    ∃ (B : Fin n → Operator) (C : Fin (20 - n) → Operator)
      (a' : Fin n → MessageThree →ₗ[F₂] F₂) (b' : Fin n → GF128 →ₗ[F₂] F₂)
      (c' : Fin n → GF128),
      LinearIndependent F₂ (Sum.elim B C) ∧
      sliceSpace ≤ span F₂ (Set.range (Sum.elim B C)) ∧ (∀ i, IsRankOne (C i)) ∧
      (∀ i, B i = (b' i).smulRight (c' i)) ∧ (∀ i, a' i ≠ 0) ∧
      (∀ x y, e x * y = ∑ i, (a' i x * b' i y) • c' i) ∧
      axisProfileThree a' = axisProfileThree (fun i => (a i).comp e) := by
  obtain ⟨p, hl, hr⟩ := reindex_cut_positions (fun i => (a i).comp e) hn
  let l (i : Fin n) := p (Sum.inl i)
  let r (i : Fin (20 - n)) := p (Sum.inr i)
  let B := A ∘ l
  let C := A ∘ r
  have hc : Sum.elim B C = A ∘ p := by
    funext i
    cases i <;> rfl
  have hi : LinearIndependent F₂ (Sum.elim B C) := by
    rw [hc]
    exact hli.comp _ p.injective
  have hrange : Set.range (Sum.elim B C) = Set.range A := by
    rw [hc, Set.range_comp, p.surjective.range_eq, Set.image_univ]
  have hRest (x : MessageThree) (y : GF128) :
      e x * y = ∑ i : Fin n, (a (l i) (e x) * b (l i) y) • c (l i) := by
    let term (j : Fin 20) : GF128 := (a j (e x) * b j y) • c j
    have hh := p.sum_comp term
    rw [Fintype.sum_sum_type] at hh
    have hz : (∑ i : Fin (20 - n), term (r i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hh' : a (r i) (e x) = 0 := DFunLike.congr_fun (hr i) x
      show (a (r i) (e x) * b (r i) y) • c (r i) = 0
      rw [hh', zero_mul, zero_smul]
    change (∑ i : Fin n, term (l i)) + (∑ i : Fin (20 - n), term (r i)) = ∑ j : Fin 20, term j at hh
    rw [hz, add_zero] at hh
    exact (hmul (e x) y).trans hh.symm
  have hRank (i : Fin (20 - n)) : IsRankOne (C i) := ⟨b (r i), c (r i), hA _⟩
  have hprofile := cut_reindex_profile (fun i => (a i).comp e) p hr
  have hs : sliceSpace ≤ span F₂ (Set.range (Sum.elim B C)) := by rwa [hrange]
  exact ⟨B, C, (fun i => (a (l i)).comp e), b ∘ l, c ∘ l,
    hi, hs, hRank, (fun i => hA (l i)), hl, hRest, hprofile⟩

end Lemmata.GF128Rank

end

/-! LowerReduction -/

@[expose] public section

namespace Lemmata.GF128Rank

open Finset Submodule

/-- A rank-one family supporting a three-dimensional multiplication
restriction with the specified multiplicity pattern. -/
def RestrictedAlgorithm {n : ℕ} (p : List ℕ) (B : Fin n → Operator) : Prop :=
  ∃ (e : MessageThree →ₗ[F₂] GF128)
    (a : Fin n → MessageThree →ₗ[F₂] F₂) (b : Fin n → GF128 →ₗ[F₂] F₂)
    (c : Fin n → GF128),
    Function.Injective e ∧ (∀ i, B i = (b i).smulRight (c i)) ∧ (∀ i, a i ≠ 0) ∧
    (∀ x y, e x * y = ∑ i, (a i x * b i y) • c i) ∧ (axisProfileThree a).Perm p

/-- No independent twenty-term span of rank-one operators extends an
algorithm of the specified restricted pattern. -/
def ExcludesExtensions (n : ℕ) (p : List ℕ) : Prop :=
  ∀ (B : Fin n → Operator) (C : Fin (20 - n) → Operator),
    RestrictedAlgorithm p B → (∀ i, IsRankOne (C i)) →
    sliceSpace ≤ span F₂ (Set.range (Sum.elim B C)) → ¬ LinearIndependent F₂ (Sum.elim B C)

/-- The finite cut obligation on the first axis of a full algorithm. -/
def TwoTypeCutCoverage : Prop :=
  ∀ (a b : Fin 20 → GF128 →ₗ[F₂] F₂) (c : Fin 20 → GF128),
    (∀ x y, x * y = ∑ i, (a i x * b i y) • c i) → HasTwoTypeCut a

private theorem restricted_slice_range_le {n : ℕ} (B : Fin n → Operator)
    (e : MessageThree →ₗ[F₂] GF128) (a : Fin n → MessageThree →ₗ[F₂] F₂)
    (b : Fin n → GF128 →ₗ[F₂] F₂) (c : Fin n → GF128)
    (hB : ∀ i, B i = (b i).smulRight (c i))
    (hmul : ∀ x y, e x * y = ∑ i, (a i x * b i y) • c i) :
    LinearMap.range (slice.comp e) ≤ span F₂ (Set.range B) := by
  rintro _ ⟨x, rfl⟩
  apply (mem_span_range_iff_exists_fun F₂).mpr
  refine ⟨fun i => a i x, ?_⟩
  ext y
  simpa [hB, ← mul_smul] using (hmul x y).symm

/-- The rank-14 extension reducer with its dimension premise derived from the
rank-13 zero-fibre claim and the actual cut. -/
theorem excludesExtensions14_of_pairFibres (p : List ℕ) (hzero : Rank13ZeroFibreExclusion)
    (hcert : ∀ B, RestrictedAlgorithm p B → LinearIndependent F₂ B → PairFibreConditions B) :
    ExcludesExtensions 14 p := by
  intro B C hB hC hs hind
  have hc := hcert B hB (linearIndependent_sum.mp hind).1
  obtain ⟨e, a, b, c, he, hBC, _, hmul, _⟩ := hB
  have hR (i : Fin 14) : IsRankOne (B i) := ⟨b i, c i, hBC i⟩
  have hcut := restricted_slice_range_le B e a b c hBC hmul
  have hi := rank14_intersection_eq_three_of_rank13_zero hzero B
    (linearIndependent_sum.mp hind).1 hR e he hcut
  exact rank14_extension_excluded B C hC hs hi hc hind

/-- The cut and extension coverage claims suffice to exclude a padded
twenty-term span. -/
theorem not_paddedSpan20_of_restriction_exclusions (hcut : TwoTypeCutCoverage)
    (h13 : ExcludesExtensions 13 [1, 2, 2, 2, 2, 2, 2])
    (h3 : ExcludesExtensions 14 type3Profile) (h5 : ExcludesExtensions 14 groupedPattern5) :
    ¬ HasPaddedSpan20 := by
  rintro ⟨A, hLI, hR, hspan⟩
  obtain ⟨a, b, c, hterms, hmul⟩ :=
    decomposition_of_sliceSpan_with_terms powerBasis slice A hR hspan
  obtain ⟨e, he, h13' | ⟨h14, hpat⟩⟩ := hcut a b c hmul
  · obtain ⟨B, C, a', b', c', hind, hs, hC, hB, hz, hRest, _⟩ :=
      reindex_padded_cut A hLI hspan a b c hterms hmul e h13'
    have hcount : (axisProfileThree a').sum = 13 := by
      rw [axisProfileThree_sum]
      simp [supportOfForms, hz]
    have hweight := (axisProfileThree_minWeightSeven a').mpr
      (fun x hx => seven_le_active a' b' c' (fun h => hx (he (h.trans e.map_zero.symm))) (hRest x))
    have hpattern := profile13 _ (axisProfileThree_length a') hcount hweight
    exact h13 B C ⟨e, a', b', c', he, hB, hz, hRest, hpattern⟩ hC hs hind
  · obtain ⟨B, C, a', b', c', hind, hs, hC, hB, hz, hRest, hProfile⟩ :=
      reindex_padded_cut A hLI hspan a b c hterms hmul e h14
    rw [← hProfile] at hpat
    cases hpat with
    | inl hp => exact h3 B C ⟨e, a', b', c', he, hB, hz, hRest, hp⟩ hC hs hind
    | inr hp => exact h5 B C ⟨e, a', b', c', he, hB, hz, hRest, hp ▸ List.Perm.refl _⟩ hC hs hind

/-- The fixed tensor has rank 21 when the cut and three extension coverage
claims have been proved. -/
theorem tensorRank_eq21_of_restriction_exclusions (hcut : TwoTypeCutCoverage)
    (h13 : ExcludesExtensions 13 [1, 2, 2, 2, 2, 2, 2])
    (h3 : ExcludesExtensions 14 type3Profile) (h5 : ExcludesExtensions 14 groupedPattern5) :
    tensorRank = 21 :=
  le_antisymm tensorRank_le_twentyOne
    (twentyOne_le_tensorRank_iff.mpr (not_paddedSpan20_of_restriction_exclusions hcut h13 h3 h5))

/-- The exclusion covers every smaller term count and allows independent
linear forms on the two inputs. -/
theorem not_bilinearRankLE_of_restriction_exclusions (hcut : TwoTypeCutCoverage)
    (h13 : ExcludesExtensions 13 [1, 2, 2, 2, 2, 2, 2])
    (h3 : ExcludesExtensions 14 type3Profile) (h5 : ExcludesExtensions 14 groupedPattern5)
    {r : ℕ} (hr : r ≤ 20) : ¬ BilinearRankLE r := by
  intro halg
  apply not_paddedSpan20_of_restriction_exclusions hcut h13 h3 h5
  exact paddedSpan20_of_tensorRankLE hr ((tensorRankLE_iff_bilinearRankLE r).mpr halg)

end Lemmata.GF128Rank

end
