module

public import Lemmata.GF128Rank.Field
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Lemmata.GF128Rank.Slices

/-! ShortRelations -/

@[expose] public section

namespace Lemmata.GF128Rank

open Module Submodule Finset

variable {M Q : Type*} [AddCommGroup M] [Module F₂ M] [Module.Finite F₂ M]
  [AddCommGroup Q] [Module F₂ Q]

/-- Images of single terms and sums of pairs whose projection vanishes. -/
def shortRelations {r : ℕ} (π : M →ₗ[F₂] Q) (v : Fin r → M) : Set M :=
  {z | (∃ i, π (v i) = 0 ∧ z = v i) ∨ (∃ i j, π (v i) = π (v j) ∧ z = v i + v j)}

/-- The distinct nonzero projections of the added terms. -/
noncomputable def occupiedDirections {r : ℕ} (π : M →ₗ[F₂] Q) (v : Fin r → M) : Finset Q := by
  classical
  exact (univ.image (π ∘ v)).erase 0

/-- Single terms in the zero fibre and pair sums within the other fibres account
for at least the number of terms minus the number of occupied nonzero directions
independent relations. -/
theorem shortRelation_rank_bound {r : ℕ} (π : M →ₗ[F₂] Q) (v : Fin r → M)
    (hi : LinearIndependent F₂ v) :
    r ≤ finrank F₂ (span F₂ (shortRelations π v)) + (occupiedDirections π v).card := by
  classical
  let I := occupiedDirections π v
  let S := span F₂ (shortRelations π v)
  have ex (q : I) : ∃ i : Fin r, π (v i) = q.val := by
    have hq : q.val ∈ univ.image (π ∘ v) := (mem_erase.mp q.property).2
    exact (mem_image.mp hq).imp fun i h => h.2
  choose i hiq using ex
  let repr (q : I) : M := v (i q)
  let T := span F₂ (Set.range repr)
  have hT : finrank F₂ T ≤ I.card := by
    simpa [T, Set.finrank, Fintype.card_coe] using finrank_range_le_card (R := F₂) repr
  have hsum : span F₂ (Set.range v) ≤ S ⊔ T := by
    apply span_le.mpr
    rintro z ⟨j, rfl⟩
    by_cases hj : π (v j) = 0
    · exact mem_sup_left (subset_span (Or.inl ⟨j, hj, rfl⟩))
    · have hq : π (v j) ∈ I := mem_erase.mpr ⟨hj, mem_image.mpr ⟨j, mem_univ _, rfl⟩⟩
      let q : I := ⟨π (v j), hq⟩
      have hS : v j + repr q ∈ S := subset_span (Or.inr ⟨j, i q, (hiq q).symm, rfl⟩)
      have hR : repr q ∈ T := subset_span ⟨q, rfl⟩
      exact add_sub_cancel_right (v j) (repr q) ▸
        (S ⊔ T).sub_mem (mem_sup_left hS) (mem_sup_right hR)
  have hr := finrank_mono hsum
  rw [finrank_span_eq_card hi, Fintype.card_fin] at hr
  exact hr.trans ((finrank_add_le_finrank_add_finrank S T).trans (Nat.add_le_add_left hT _))

theorem three_le_rank_of_shortRelations (π : M →ₗ[F₂] Q) (v : Fin 6 → M)
    (hi : LinearIndependent F₂ v) (hq : (occupiedDirections π v).card ≤ 3) :
    3 ≤ finrank F₂ (span F₂ (shortRelations π v)) := by
  have h := shortRelation_rank_bound π v hi
  omega

end Lemmata.GF128Rank

end

/-! RankTwoSieve -/

@[expose] public section

namespace Lemmata.GF128Rank

open Module Submodule

/-- Quotient classes represented by operators of rank at most two in the
larger subspace. This set contains precisely the tags tested by the sieve. -/
def lowRankTags (U S : Submodule F₂ Operator) : Set (Operator ⧸ U) :=
  U.mkQ '' {A | A ∈ S ∧ finrank F₂ (LinearMap.range A) ≤ 2}

theorem rankOne_rank_le_one {A : Operator} (h : IsRankOne A) :
    finrank F₂ (LinearMap.range A) ≤ 1 := by
  obtain ⟨b, c, rfl⟩ := h
  have hr : LinearMap.range (b.smulRight c) ≤ span F₂ {c} := by
    rintro z ⟨x, rfl⟩
    exact smul_mem _ _ (subset_span (by simp))
  have hs : finrank F₂ (span F₂ {c}) ≤ 1 := by
    rw [← show (({c} : Finset GF128) : Set GF128) = {c} by simp]
    exact (finrank_span_finset_le_card (R := F₂) ({c} : Finset GF128)).trans (by simp)
  exact (finrank_mono hr).trans hs

theorem rankOne_add_rankOne_le_two {A B : Operator} (hA : IsRankOne A) (hB : IsRankOne B) :
    finrank F₂ (LinearMap.range (A + B)) ≤ 2 := by
  calc
    _ ≤ finrank F₂ (LinearMap.range A ⊔ LinearMap.range B : Submodule F₂ GF128) :=
      finrank_mono (LinearMap.range_add_le _ _)
    _ ≤ finrank F₂ (LinearMap.range A) + finrank F₂ (LinearMap.range B) :=
      finrank_add_le_finrank_add_finrank _ _
    _ ≤ 2 := Nat.add_le_add (rankOne_rank_le_one hA) (rankOne_rank_le_one hB)

/-- Six independent added terms with at most three occupied nonzero projections
force at least three independent low-rank tags. -/
theorem rankTwo_sieve_necessary (U S : Submodule F₂ Operator) (hUS : U ≤ S)
    (A : Fin 6 → Operator) (hA : ∀ i, IsRankOne (A i))
    (hi : LinearIndependent F₂ (U.mkQ ∘ A))
    (hq : (occupiedDirections (U.mapQ S LinearMap.id (by simpa using hUS)) (U.mkQ ∘ A)).card ≤ 3) :
    3 ≤ finrank F₂ (span F₂ (lowRankTags U S)) := by
  let π := U.mapQ S LinearMap.id (by simpa using hUS)
  let v := U.mkQ ∘ A
  have proj (i) : π (v i) = S.mkQ (A i) := rfl
  have hspan : span F₂ (shortRelations π v) ≤ span F₂ (lowRankTags U S) := by
    apply span_mono
    intro z hz
    rcases hz with ⟨i, hzero, rfl⟩ | ⟨i, j, heq, rfl⟩
    · refine ⟨A i, ⟨?_, (rankOne_rank_le_one (hA i)).trans (by decide)⟩, rfl⟩
      exact (Quotient.mk_eq_zero S).mp ((proj i).symm.trans hzero)
    · refine ⟨A i + A j, ⟨?_, rankOne_add_rankOne_le_two (hA i) (hA j)⟩, ?_⟩
      · apply (Quotient.mk_eq_zero S).mp
        change S.mkQ (A i + A j) = 0
        rw [map_add, ← proj i, ← proj j, heq]
        simp only [← two_smul F₂, (CharTwo.two_eq_zero (R := F₂)), zero_smul]
      · exact U.mkQ.map_add _ _
  exact (three_le_rank_of_shortRelations π v hi hq).trans (finrank_mono hspan)

end Lemmata.GF128Rank

end
