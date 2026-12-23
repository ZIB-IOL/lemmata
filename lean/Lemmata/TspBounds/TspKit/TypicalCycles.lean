module

public import Lemmata.TspBounds.TspKit.TypicalTrace
public import Lemmata.TspBounds.TspKit.Pieces

@[expose] public section

namespace Lemmata.TspBounds

/-! The same short-cycle budget applies to every clean seed on a
chosen wiring. This avoids a union bound over exponentially many seeds. -/
noncomputable section
set_option synthInstance.maxSize 4096
namespace Typical
open Finset TspCount TspCount.Road TspKit
open Weave (Color Name name_card)
variable {C : Type} [DecidableEq C] {k n K : ℕ} {σ : Route k n} {w : Wiring k n}
    {f : Node k n → C} {y : Clean w}

lemma label_count (h : Holds (links σ) (chosen y.val) f)
    (hc : Holds (checks σ w) (used w y.val) f) (hk : 2*K ≤ 3*n) :
    (K:ℝ) * #(univ.image f) ≤ 3*(4*(k:ℝ)*n) + K*(3*(K:ℝ)*Packet.small 3 (names w) K) := by
  let L := univ.image f
  let U (a : L) := seen y f a.val
  let S (a : L) := (U a).image Prod.fst
  have hn (a : L) : (U a).Nonempty := by
    obtain ⟨i,_,hi⟩ := mem_image.mp a.property
    obtain ⟨j,hj⟩ := to_ordinary h i
    obtain ⟨z,hz,_⟩ := see y (hj.trans hi)
    exact ⟨z,hz⟩
  have hu (a : L) : U a ⊆ Packet.slots Color (S a) :=
    fun z hz => mem_product.mpr ⟨mem_image_of_mem _ hz,mem_univ _⟩
  have hd (a b : L) (z) (ha : z ∈ U a) (hb : z ∈ U b) : a = b :=
    Subtype.ext ((mem_filter.mp ha).2.2.symm.trans (mem_filter.mp hb).2.2)
  have he := Packet.cycles (names w) (by simp [Color] : Fintype.card Color = 3)
    S U hn hu hd (fun a => rows_twice hc a.val) (fun a => lists_twice h a.val)
    (K := K) (by rw [name_card];exact hk)
  rw [Fintype.card_coe,Fintype.card_fin] at he
  push_cast at he
  exact he

theorem cycle_bound (σ : Route k n) (y : Clean w) (hk : 2*K ≤ 3*n) :
    (K:ℝ) * #(pieces (input σ y) (selected y)) ≤
      3*(4*(k:ℝ)*n) + K*(3*(K:ℝ)*Packet.small 3 (names w) K) := by
  let f := TspKit.cell inner (links σ) (checks σ w) (lift (twist y.val))
      (phases y.val) (chosen y.val) (used w y.val)
  have he : Holds (links σ) (chosen y.val) f := cell_link _ _ _ _ _ _ _
  have hc : Holds (checks σ w) (used w y.val) f := cell_check _ _ _ _ _ _ _
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ?_))
    (Nat.cast_nonneg K)) (label_count he hc hk)
  intro c hc
  obtain ⟨x,_,rfl⟩ := mem_image.mp hc
  exact mem_image.mpr ⟨x.1.1,mem_univ _,(part_cell _ _ _ _ _ _ _ x).symm⟩

end Typical
