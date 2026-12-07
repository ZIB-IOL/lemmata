module

public import Lemmata.GF128Rank.SeedCertificates
public import Lemmata.GF128Rank.LowerReduction

@[expose] public section

namespace Lemmata.GF128Rank

open Module Submodule

theorem span_sum_elim {ι κ : Type*} (B : ι → Operator) (C : κ → Operator) :
    span F₂ (Set.range (Sum.elim B C)) = span F₂ (Set.range B) ⊔ span F₂ (Set.range C) := by
  rw [← Submodule.span_union]
  congr 1
  ext v
  constructor
  · rintro ⟨i,rfl⟩
    cases i with
    | inl i => exact Or.inl ⟨i,rfl⟩
    | inr i => exact Or.inr ⟨i,rfl⟩
  · rintro (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact ⟨Sum.inl i,rfl⟩
    · exact ⟨Sum.inr i,rfl⟩

theorem packedSpan_fourteen (xs : List (BitVec 49)) (hlen : xs.length = 14) :
    packedSpan xs = span F₂ (Set.range (packedOperator ∘ fun i : Fin 14 => xs[i.val]?.getD 0)) := by
  have hl : (List.ofFn fun i : Fin 14 => xs[i.val]?.getD 0) = xs := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi hj
      simp only [List.getElem_ofFn, List.getElem?_eq_getElem hj, Option.getD_some]
  rw [← packedSpan_ofFn, hl]

/-- An excluded packed seed applies to any independent basis of the
same fourteen-dimensional space. -/
theorem ExcludesPackedSeed.of_span {xs : List (BitVec 49)} (hx : ExcludesPackedSeed xs)
    (hlen : xs.length = 14) (B : Fin 14 → Operator) (C : Fin 6 → Operator)
    (hB : span F₂ (Set.range B) = packedSpan xs) (hC : ∀ i, IsRankOne (C i))
    (hspan : sliceSpace ≤ span F₂ (Set.range (Sum.elim B C))) :
    ¬ LinearIndependent F₂ (Sum.elim B C) := by
  intro hli
  let D : Fin 14 → Operator := packedOperator ∘ fun i => xs[i.val]?.getD 0
  have he : span F₂ (Set.range B) = span F₂ (Set.range D) := hB.trans (packedSpan_fourteen xs hlen)
  obtain ⟨hliB,hliC,hdis⟩ := linearIndependent_sum.mp hli
  change LinearIndependent F₂ B at hliB
  change LinearIndependent F₂ C at hliC
  change Disjoint (span F₂ (Set.range B)) (span F₂ (Set.range C)) at hdis
  have hd : finrank F₂ (span F₂ (Set.range D)) = 14 := by
    rw [← he, finrank_span_eq_card hliB, Fintype.card_fin]
  have hliD : LinearIndependent F₂ D := linearIndependent_iff_card_eq_finrank_span.mpr (by
    rw [Fintype.card_fin, Set.finrank, hd])
  have hnew : LinearIndependent F₂ (Sum.elim D C) := linearIndependent_sum.mpr
    ⟨hliD, hliC, he ▸ hdis⟩
  apply hx C hC _ hnew
  rwa [span_sum_elim, ← he, ← span_sum_elim]

/-- Transport a checked exclusion back through any rank-preserving
linear symmetry stabilizing the multiplication slice space. -/
theorem ExcludesPackedSeed.of_symmetry {xs : List (BitVec 49)} (hx : ExcludesPackedSeed xs)
    (hlen : xs.length = 14) (B : Fin 14 → Operator) (C : Fin 6 → Operator)
    (G : Operator ≃ₗ[F₂] Operator)
    (hRank : ∀ O, finrank F₂ (LinearMap.range (G O)) = finrank F₂ (LinearMap.range O))
    (hSlices : sliceSpace.map G.toLinearMap = sliceSpace)
    (hB : span F₂ (Set.range (G ∘ B)) = packedSpan xs)
    (hC : ∀ i, IsRankOne (C i))
    (hspan : sliceSpace ≤ span F₂ (Set.range (Sum.elim B C))) :
    ¬ LinearIndependent F₂ (Sum.elim B C) := by
  intro hi
  have hf : Sum.elim (G ∘ B) (G ∘ C) = G.toLinearMap ∘ Sum.elim B C := by
    funext j
    cases j <;> rfl
  have hs : sliceSpace ≤ span F₂ (Set.range (Sum.elim (G ∘ B) (G ∘ C))) := by
    rw [hf, Set.range_comp, ← Submodule.map_span, ← hSlices]
    exact map_mono hspan
  have hRankOne (i) : IsRankOne ((G ∘ C) i) :=
    (rankOne_iff_finrank_range_le_one _).mpr (by
      change finrank F₂ (LinearMap.range (G (C i))) ≤ 1
      rw [hRank]
      exact (rankOne_iff_finrank_range_le_one _).mp (hC i))
  apply hx.of_span hlen (G ∘ B) (G ∘ C) hB hRankOne hs
  rw [hf]
  exact hi.map' G.toLinearMap (LinearMap.ker_eq_bot.mpr G.injective)

end Lemmata.GF128Rank
