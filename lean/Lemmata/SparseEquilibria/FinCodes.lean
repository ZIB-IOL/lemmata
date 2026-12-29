module

public import Lemmata.SparseEquilibria.LiftOrder

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Numbering actions and histories on codes

All lists are computed from the full input code. The code at each position
denotes one structural word, and its inverse numbering is a list lookup.
-/

open Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse Lemmata.PolyhedralPPAD.MinMax
open Asm Size
open Superstring.BitCode Superstring.BitCode.Poly Ranked Enum NumE

set_option synthInstance.maxSize 4000

variable (H lam : ℕ)

def enumBasicSlot : UEnum FullInput.encode
    (fun E => BasicSlot (fullA E).n H (fullRows (fullA E)).length) :=
  let h := enumLHist H
  let m := Enum.prod h enumConstraint
  let n := Enum.prod h enumCoord
  Enum.sum (Enum.prod (enumAddr H) (enumFixed (Table H)))
    (Enum.sum m (Enum.sum n (Enum.sum n (Enum.sum h (Enum.sum h m)))))

def enumScoreSlot : UEnum FullInput.encode (fun E => ScoreSlot (fullA E).n H) :=
  let h := enumLHist H
  let z := fun t => Enum.prod h (Enum.prod enumCoord (enumFixed (Fin t)))
  Enum.sum (z (devLines H).plus.N) (Enum.sum (z (devLines H).minus.N)
    (Enum.sum (Enum.prod h (Enum.prod enumCoord (enumFixed Bool)))
      (Enum.sum (z (devLines H).quad.N) (Enum.prod h enumCoord))))

def enumLiveCell : UEnum FullInput.encode (fun E => LiveCell (fullA E).n H) :=
  Enum.prod (enumAddr H) (enumFixed (Active H))

def enumLiftSlot : UEnum FullInput.encode
    (fun E => LiftSlot (fullA E).n H (fullRows (fullA E)).length) :=
  let d := enumLiveCell H
  Enum.sum (enumBasicSlot H) (Enum.sum d (Enum.sum (enumScoreSlot H)
    (Enum.sum (Enum.prod d (enumFixed (Fin (devLines H).rest.N))) d)))

def enumSlackSlot : UEnum FullInput.encode (fun E => SlackSlot (fullA E) H) :=
  Enum.sum (enumLiftSlot H) (enumLiftSlot H)

abbrev SlotLetter (A : FullInstance) (H : ℕ) := FinVis A H ⊕ SlackSlot A H ⊕ Unit

def enumLetter : UEnum FullInput.encode (fun E => SlotLetter (fullA E) H) :=
  Enum.sum (enumVis H) (Enum.sum (enumSlackSlot H) Enum.unit)

def enumAction : UEnum FullInput.encode (fun E => Str (SlotLetter (fullA E) H) lam) :=
  enumWords (enumLetter H) lam

def slotLetterEquiv (A : FullInstance) : SlotLetter A H ≃ FinAlph A H :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (slotIndex A H) (Equiv.refl _))

def slotWordEquiv (A : FullInstance) : Str (SlotLetter A H) lam ≃ FStr A H lam :=
  Equiv.arrowCongr (Equiv.refl _) (slotLetterEquiv H A)

section Numbering

variable {X : Type} [Fintype X] (f : X → List ℕ) (l : List (List ℕ))

/-- The order on codes, with no reserved prefix. -/
def listingIndex (s : Number.Spec f [] l) : X ≃ Fin (Fintype.card X) :=
  (Number.numOf s).trans (finCongr s.card.symm)

lemma listingIndex_val (s : Number.Spec f [] l) (x : X) :
    (listingIndex f l s x).val = Number.posOf l (f x) := by
  change Number.posOf (Number.ordL [] l) (f x) = _
  simp [Number.ordL]

lemma listingIndex_lookup (s : Number.Spec f [] l) (i : Fin (Fintype.card X)) :
    l[i.val]? = some (f ((listingIndex f l s).symm i)) := by
  let x := (listingIndex f l s).symm i
  have he : Number.posOf l (f x) = i.val := by
    rw [← listingIndex_val f l s, show listingIndex f l s x = i from Equiv.apply_symm_apply _ _]
  have hm := (s.mem_all _).mpr ⟨x, rfl⟩
  rw [← he, List.getElem?_eq_getElem (Number.posOf_lt hm), Number.getElem_posOf hm]

end Numbering

variable (E : FullInput)

/-- Canonical codes use the edge and signed constraint orders of the input program. -/
def canonicalLetter : SlotLetter (fullA E) H ≃ FinAlph (fullA E) H :=
  (Equiv.sumCongr (visOrder H E) (Equiv.sumCongr (slackOrder H E) (Equiv.refl Unit))).symm.trans
    (slotLetterEquiv H (fullA E))

def canonicalWord : Str (SlotLetter (fullA E) H) lam ≃ FStr (fullA E) H lam :=
  Equiv.arrowCongr (Equiv.refl _) (canonicalLetter H E)

/-- Encode the original mathematical strings by structural indices of slack rows. -/
def actionCode (t : FStr (fullA E) H lam) : List ℕ :=
  rk ((canonicalWord H lam E).symm t)

theorem actionSpec :
    Number.Spec (actionCode H lam E) [] ((enumAction H lam).f E.encode) := by
  let e := canonicalWord H lam E
  refine ⟨Ranked.inj.comp e.symm.injective, (enumAction H lam).nodup E, ?_, List.nodup_nil,
    fun _ h => absurd h List.not_mem_nil⟩
  intro c
  rw [(enumAction H lam).mem]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨e t, congrArg rk (e.symm_apply_apply t)⟩
  · rintro ⟨t, rfl⟩
    exact ⟨e.symm t, rfl⟩

def actionIndex : StringIndex (fullA E) H lam := listingIndex _ _ (actionSpec H lam E)

def actionCount (l : List Bool) := ((enumAction H lam).f l).length

theorem poly_actionCount : Poly (actionCount H lam) := by
  unfold actionCount
  exact Poly.length.comp (enumAction H lam).poly

lemma actionCount_eq : actionCount H lam E.encode = finN (fullA E) H lam :=
  (actionSpec H lam E).card.symm

def actionPos (p : List Bool × List ℕ) := Number.posOf ((enumAction H lam).f p.1) p.2
def actionAt (p : List Bool × ℕ) := ((enumAction H lam).f p.1)[p.2]?.getD []

theorem poly_actionPos : Poly (actionPos H lam) := by
  unfold actionPos
  exact (Poly.poly_posOf []).comp (((enumAction H lam).poly.comp fst).pair snd)

theorem poly_actionAt : Poly (actionAt H lam) := by
  unfold actionAt
  exact getDFn [] ((enumAction H lam).poly.comp fst) snd

lemma actionPos_eq (t : FStr (fullA E) H lam) :
    actionPos H lam (E.encode, actionCode H lam E t) = (actionIndex H lam E t).val :=
  (listingIndex_val _ _ (actionSpec H lam E) t).symm

lemma actionAt_eq (i : Fin (finN (fullA E) H lam)) :
    actionAt H lam (E.encode, i.val) = actionCode H lam E ((actionIndex H lam E).symm i) := by
  unfold actionAt
  rw [listingIndex_lookup _ _ (actionSpec H lam E) i]
  rfl

theorem historySpec :
    Number.Spec (historyCode H E) [] ((enumHistory H).f E.encode) :=
  order_spec (historyOrder H E) ((enumHistory H).nodup E) ((enumHistory H).mem E)

def historyList : List (History (fullA E) H) :=
  List.ofFn (listingIndex _ _ (historySpec H E)).symm

lemma historyList_mem (h : History (fullA E) H) : h ∈ historyList H E :=
  List.mem_ofFn.mpr ⟨_, Equiv.symm_apply_apply _ h⟩

/-- The order on histories agrees exactly with the polynomial program. -/
theorem historyList_codes : (historyList H E).map (historyCode H E) = (enumHistory H).f E.encode := by
  apply List.ext_getElem?
  intro i
  have hc := (historySpec H E).card
  by_cases hi : i < Fintype.card (History (fullA E) H)
  · rw [listingIndex_lookup _ _ (historySpec H E) ⟨i, hi⟩]
    simp only [historyList, List.getElem?_map, List.getElem?_ofFn, hi, ↓reduceDIte, Option.map_some]
  · rw [List.getElem?_eq_none, List.getElem?_eq_none]
    · rw [← hc]; omega
    · rw [List.length_map, historyList, List.length_ofFn]; omega

end Lemmata.SparseEquilibria.Exchange
