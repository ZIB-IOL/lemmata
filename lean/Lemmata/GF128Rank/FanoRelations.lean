module

public import Lemmata.GF128Rank.ProfileBridge
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace Lemmata.GF128Rank

open Finset Module Submodule

def fanoPoint (i : Fin 7) : BitVec 3 := BitVec.ofNat 3 (i.val + 1)

def fanoLine : Fin 7 → Finset (Fin 7) :=
  ![{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5}]

theorem fanoLine_injective : Function.Injective fanoLine := by decide +kernel

theorem fanoLine_card (j : Fin 7) : (fanoLine j).card = 3 := by
  revert j
  decide +kernel

theorem fanoLine_sum (j : Fin 7) :
    (∑ i ∈ fanoLine j, rowVector (fanoPoint i)) = 0 := by
  revert j
  decide +kernel

/-- Seven distinct nonzero projections in dimension three have the seven
distinct three-term relations of the binary projective plane. -/
theorem fano_line_relations {Q : Type*} [AddCommGroup Q] [Module F₂ Q] [Module.Finite F₂ Q]
    (v : Fin 7 → Q) (hinj : Function.Injective v) (hn : ∀ i, v i ≠ 0)
    (hdim : finrank F₂ (span F₂ (Set.range v)) = 3) :
    ∃ lines : Fin 7 → Finset (Fin 7), Function.Injective lines ∧
      ∀ j, (lines j).card = 3 ∧ ∑ i ∈ lines j, v i = 0 := by
  classical
  let W := span F₂ (Set.range v)
  let β := Module.finBasisOfFinrankEq F₂ W hdim
  let lifted (i : Fin 7) : W := ⟨v i, subset_span ⟨i, rfl⟩⟩
  let w (i : Fin 7) := packCoordinates (β.equivFun (lifted i))
  have hNZ (i : Fin 7) : w i ≠ 0 := by
    intro hz
    have hh := congrArg rowVector hz
    have hzero : rowVector (0 : BitVec 3) = 0 := rowVector_zero
    have he : β.equivFun (lifted i) = 0 := by
      simpa only [w, rowVector_packCoordinates, hzero] using hh
    exact hn i (congrArg Subtype.val (β.equivFun.injective (he.trans β.equivFun.map_zero.symm)))
  let k (i : Fin 7) : Fin 7 := ⟨(w i).toNat - 1, by have := (w i).toFin.isLt; omega⟩
  have hw (i : Fin 7) : fanoPoint (k i) = w i := by
    have hpos : (w i).toNat ≠ 0 := fun h => hNZ i (BitVec.eq_of_toNat_eq h)
    have hlt : (w i).toNat < 8 := (w i).toFin.isLt
    apply BitVec.eq_of_toNat_eq
    change ((w i).toNat - 1 + 1) % 8 = (w i).toNat
    omega
  have hk : Function.Injective k := by
    intro i j hh
    have he := (hw i).symm.trans ((congrArg fanoPoint hh).trans (hw j))
    have hh' : β.equivFun (lifted i) = β.equivFun (lifted j) := by
      simpa only [w, rowVector_packCoordinates] using congrArg rowVector he
    exact hinj (congrArg (fun z : W => (z : Q)) (β.equivFun.injective hh'))
  let equiv := Equiv.ofBijective k ⟨hk, Finite.injective_iff_surjective.mp hk⟩
  refine ⟨fun j => (fanoLine j).map equiv.symm.toEmbedding, ?_, ?_⟩
  · intro j l he
    exact fanoLine_injective (Finset.map_injective _ he)
  · intro j
    refine ⟨(Finset.card_map _).trans (fanoLine_card j), ?_⟩
    rw [Finset.sum_map]
    change (∑ i ∈ fanoLine j, W.subtype (lifted (equiv.symm i))) = 0
    rw [← map_sum, ← W.subtype.map_zero]
    apply congrArg W.subtype
    apply β.equivFun.injective
    rw [map_sum, map_zero]
    have he (i : Fin 7) : β.equivFun (lifted (equiv.symm i)) = rowVector (fanoPoint i) := by
      rw [← rowVector_packCoordinates (β.equivFun (lifted (equiv.symm i)))]
      change rowVector (w (equiv.symm i)) = _
      rw [← hw, show k (equiv.symm i) = i from equiv.apply_symm_apply i]
    exact (sum_congr rfl fun i _ => he i).trans (fanoLine_sum j)

end Lemmata.GF128Rank
