module

public import Lemmata.GF128Rank.Rank13Extension
public import Lemmata.GF128Rank.RankTwoSieve
public import Lemmata.GF128Rank.Cuts

@[expose] public section

namespace Lemmata.GF128Rank

open Finset LinearMap Module Submodule

theorem distinct_projections_cover_plane {Q : Type*} [AddCommGroup Q] [Module F₂ Q] [Module.Finite F₂ Q]
    (p : Fin 7 → Q) (hinj : Function.Injective p) (hzero : ∀ i, p i ≠ 0)
    (hd : finrank F₂ (span F₂ (Set.range p)) = 3) :
    ∀ q ∈ span F₂ (Set.range p), q ≠ 0 → ∃ i, p i = q := by
  classical
  let W := span F₂ (Set.range p)
  let β := Module.finBasisOfFinrankEq F₂ W hd
  let : Fintype W := Fintype.ofEquiv _ β.equivFun.toEquiv.symm
  have hcard : Fintype.card W = 8 := by
    rw [← Nat.card_eq_fintype_card, card_binary_space, hd]
    decide
  let v (i : Fin 7) : W := ⟨p i, subset_span ⟨i,rfl⟩⟩
  have hi : Function.Injective v := fun i j h => hinj (congrArg Subtype.val h)
  have hn (i) : v i ≠ 0 := fun h => hzero i (congrArg Subtype.val h)
  let S := (univ : Finset (Fin 7)).image v
  let T := (univ : Finset W).erase 0
  have hs : S ⊆ T := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact mem_erase.mpr ⟨hn i, mem_univ _⟩
  have hc : S.card = T.card := by
    have ht : T.card = 7 := by
      rw [show T = univ.erase 0 from rfl, card_erase_of_mem (mem_univ _), card_univ, hcard]
    rw [show S = univ.image v from rfl, card_image_of_injective _ hi, card_univ, Fintype.card_fin, ht]
  have he := eq_of_subset_of_card_le hs hc.ge
  intro q hq hq₀
  let q' : W := ⟨q,hq⟩
  have ht : q' ∈ T := mem_erase.mpr ⟨fun hf => hq₀ (congrArg Subtype.val hf), mem_univ _⟩
  rw [← he] at ht
  obtain ⟨i, _, hi⟩ := mem_image.mp ht
  exact ⟨i, congrArg Subtype.val hi⟩

/-- In the absence of an external rank-two class, the lift class of a
projected rank-one direction is unique. -/
theorem unique_rankOne_fibre_class (U S : Submodule F₂ Operator)
    (h : ∀ A ∈ S, finrank F₂ (range A) ≤ 2 → A ∈ U) (A B : Operator)
    (hA : IsRankOne A) (hB : IsRankOne B) (hp : S.mkQ A = S.mkQ B) :
    U.mkQ A = U.mkQ B := by
  have hs : A + B ∈ S := by
    apply (Quotient.mk_eq_zero S).mp
    change S.mkQ (A + B) = 0
    rw [map_add, hp, ← two_smul F₂, CharTwo.two_eq_zero (R := F₂), zero_smul]
  have hq := (Quotient.mk_eq_zero U).mpr (h _ hs (rankOne_add_rankOne_le_two hA hB))
  change U.mkQ (A + B) = 0 at hq
  rw [map_add] at hq
  have hh := congrArg (· + U.mkQ B) hq
  rwa [add_assoc, ← two_smul F₂, CharTwo.two_eq_zero (R := F₂), zero_smul, add_zero, zero_add] at hh

/-- A zero-sum line of distinct nonzero projected directions, witnessed by
three rank-one lifts. -/
structure Rank13ZeroLine (U S : Submodule F₂ Operator) (P : Submodule F₂ (Operator ⧸ S)) where
  lifts : Fin 3 → Operator
  rankOne : ∀ i, IsRankOne (lifts i)
  inPlane : ∀ i, S.mkQ (lifts i) ∈ P
  nonzero : ∀ i, S.mkQ (lifts i) ≠ 0
  distinct : Function.Injective (S.mkQ ∘ lifts)
  sumInSeed : (∑ i, lifts i) ∈ U

/-- A checker may exclude all fully occupied projected planes by supplying
one zero-sum line in each such plane. -/
def Rank13PlaneObstruction (U S : Submodule F₂ Operator) : Prop :=
  ∀ (P : Submodule F₂ (Operator ⧸ S)), finrank F₂ P = 3 →
    (∀ p ∈ P, p ≠ 0 → ∃ A : Operator, IsRankOne A ∧ S.mkQ A = p) →
    Nonempty (Rank13ZeroLine U S P)

/-- The terminal zero-line test excludes a distinct projected extension
when the rank-two census forces a unique class in each fibre. -/
theorem rank13_distinct_extension_excluded (U S : Submodule F₂ Operator) (A : Fin 7 → Operator)
    (hQ : Rank13ExtensionQuotient U S A)
    (hA : ∀ i, IsRankOne (A i))
    (hUnique : ∀ B ∈ S, finrank F₂ (range B) ≤ 2 → B ∈ U)
    (hPlanes : Rank13PlaneObstruction U S)
    (hDistinct : Function.Injective (S.mkQ ∘ A)) : False := by
  let P := span F₂ (Set.range (S.mkQ ∘ A))
  have hcover := distinct_projections_cover_plane (S.mkQ ∘ A) hDistinct
    hQ.projectedNonzero hQ.projectedRank
  obtain ⟨line⟩ := hPlanes P hQ.projectedRank (fun p hp hz => by
    obtain ⟨i, hi⟩ := hcover p hp hz
    exact ⟨A i, hA i, hi⟩)
  choose i hi using fun j => hcover _ (line.inPlane j) (line.nonzero j)
  have hi' : Function.Injective i := fun j k hij =>
    line.distinct ((hi j).symm.trans ((congrArg (S.mkQ ∘ A) hij).trans (hi k)))
  have hsame (j : Fin 3) : U.mkQ (A (i j)) = U.mkQ (line.lifts j) :=
    unique_rankOne_fibre_class U S hUnique _ _ (hA _) (line.rankOne j) (hi j)
  let e : Fin 3 ↪ Fin 7 := ⟨i, hi'⟩
  let t := (univ : Finset (Fin 3)).map e
  have hzero : (∑ j ∈ t, U.mkQ (A j)) = 0 := by
    rw [show t = univ.map e from rfl, sum_map]
    change (∑ j, U.mkQ (A (i j))) = 0
    rw [sum_congr rfl fun j _ => hsame j, ← map_sum]
    exact (Quotient.mk_eq_zero U).mpr line.sumInSeed
  have hempty : t = ∅ := independent_subsums_injective _ hQ.independent
    (hzero.trans sum_empty.symm)
  have ht : t.card = 3 := by simp [t]
  rw [hempty, card_empty] at ht
  contradiction

end Lemmata.GF128Rank
