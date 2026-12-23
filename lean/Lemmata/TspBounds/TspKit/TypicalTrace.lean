module

public import Lemmata.TspBounds.TspKit.TypicalHolds
public import Lemmata.TspBounds.TspKit.PacketCycles

@[expose] public section

namespace Lemmata.TspBounds

/-! A component is traced on its selected check slots. Every visited row
and every visited list contain at least two of these slots. -/
noncomputable section
set_option synthInstance.maxSize 1024
namespace Typical
open Finset TspCount TspCount.Road TspKit
open Weave (Color Name name_card)
variable {C : Type} [DecidableEq C] {k n : ℕ} {σ : Route k n} {w : Wiring k n}
    {f : Node k n → C} {y : Clean w}

def seen (y : Clean w) (f : Node k n → C) (a : C) :=
  univ.filter fun z : Slot k n =>
    lit w y.val z.1 z.2 = true ∧ f (.inl (source w z)) = a

lemma see (y : Clean w) {a} {j : Switch k n} (hj : f (.inl j) = a) :
    ∃ z ∈ seen y f a, source w z = j := by
  obtain ⟨z,hz⟩ := w.surjective (join k n (j,!phase y.val j))
  refine ⟨z,mem_filter.mpr ⟨mem_univ _,?_,?_⟩,?_⟩
  · simp only [lit,source,endOf,Prod.mk.eta,hz,join,Equiv.prodAssoc_apply,Prod.mk.eta]
    cases phase y.val j <;> rfl
  · simpa [source,hz,join] using hj
  simp [source,hz,join]

lemma mate : ∀ x : Color → Bool, parity x = false →
    ∀ c, x c = true → ∃ d, d ≠ c ∧ x d = true ∧ (c+1 = d ∨ d+1 = c) := by
  decide +kernel

lemma rows_twice (h : Holds (checks σ w) (used w y.val) f) (a : C) :
    2*#((seen y f a).image Prod.fst) ≤ #(seen y f a) := by
  apply Packet.repeated
  intro i hi
  obtain ⟨⟨j,c⟩,hc,rfl⟩ := mem_image.mp hi
  obtain ⟨hl,he⟩ := (mem_filter.mp hc).2
  obtain ⟨d,hne,hd,hcd⟩ := mate (lit w y.val j) (all_rows y j) c hl
  have hf : f (.inl (source w (j,d))) = f (.inl (source w (j,c))) := by
    rcases hcd with rfl|rfl
    · exact (around h j c hl hd).symm
    exact around h j d hd hl
  have hh : (j,d) ∈ seen y f a := mem_filter.mpr ⟨mem_univ _,hd,hf.trans he⟩
  exact one_lt_card.mpr ⟨_,mem_filter.mpr ⟨hh,rfl⟩,_,mem_filter.mpr ⟨hc,rfl⟩,
    fun eq => hne (congrArg Prod.snd eq)⟩

lemma lists_twice (h : Holds (links σ) (chosen y.val) f) (a : C) :
    2*#((seen y f a).image (names w)) ≤ #(seen y f a) := by
  apply Packet.repeated
  intro v hv
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
  obtain ⟨j,hj,hv',hf⟩ := companion h (source w u)
  obtain ⟨z,hz,he⟩ := see y (hf.trans (mem_filter.mp hu).2.2)
  have he' : names w z = names w u := (congrArg Prod.fst he).trans hv'
  exact one_lt_card.mpr ⟨_,mem_filter.mpr ⟨hz,he'⟩,_,mem_filter.mpr ⟨hu,rfl⟩,
    fun e => hj (he.symm.trans (congrArg (source w) e))⟩

end Typical
