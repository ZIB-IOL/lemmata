module

public import Lemmata.TspBounds.Common.Supply
public import Lemmata.TspBounds.Common.Chain
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-!
Each colour has n lists of length l+1. Two check contacts on each list
are free. Colour 2 is shifted by one half-step to expose constraints
successively from the first layer.
-/
noncomputable section
namespace Weave
open Finset TspCount FixedHost.Rank

abbrev Color := Fin 3
abbrev Level (l : ℕ) := Fin l × Bool
abbrev Row (l n : ℕ) := Level l × Fin n
abbrev Name (n : ℕ) := Color × Fin n
abbrev Switch (l n : ℕ) := Name n × Fin (l+1)
abbrev Slot (l n : ℕ) := Name n × Level l
abbrev Loose (n : ℕ) := Name n × Bool
abbrev Face (l : ℕ) := Fin (l+1) × Bool
abbrev Addr (l : ℕ) := Level l ⊕ Bool
abbrev Root (l n : ℕ) := Name n × Fin (l+2)
abbrev Key (l n : ℕ) := Name n ⊕ Switch l n
abbrev Seed (l n : ℕ) := Cube (Key l n)
abbrev Twists (l n : ℕ) := Cube (Switch l n)
abbrev Shuffles (l n : ℕ) := Level l → Equiv.Perm (Fin n)
abbrev Wiring (l n : ℕ) := Color → Shuffles l n

variable {l n : ℕ}

lemma level_card (l : ℕ) : Fintype.card (Level l) = 2*l := by
  simp [Level,mul_comm]
lemma row_card (l n : ℕ) : Fintype.card (Row l n) = 2*l*n := by
  rw [Fintype.card_prod,level_card,Fintype.card_fin]
lemma name_card (n : ℕ) : Fintype.card (Name n) = 3*n := by simp [Name,Color]
lemma switch_card (l n : ℕ) : Fintype.card (Switch l n) = 3*(l+1)*n := by
  rw [Fintype.card_prod,name_card,Fintype.card_fin]; ring

def place (c : Color) : Addr l → Face l
  | .inl (j,s) => if c = 2 then (if s then j.succ else j.castSucc, !s) else (j.castSucc,s)
  | .inr b => if c = 2 then (if b then Fin.last l else 0,b) else (Fin.last l,b)

lemma place_inj (c : Color) : Function.Injective (place (l := l) c) := by
  rintro (⟨j,a⟩|a) (⟨k,b⟩|b) <;>
    by_cases h : c = 2 <;> cases a <;> cases b <;> simp [place,h] <;> grind

def alloc (c : Color) : Addr l ≃ Face l :=
  Equiv.ofBijective (place c) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨place_inj _,by simp [Addr,Face,Level]; omega⟩)

lemma alloc_apply (c : Color) (a : Addr l) : alloc c a = place c a := rfl

def gate (v : Name n) (a : Addr l) : Switch l n × Bool :=
  ((v,(alloc v.1 a).1),(alloc v.1 a).2)

def control (s : Slot l n) : Key l n := .inr (gate s.1 (.inl s.2)).1
def owner : Key l n → Name n := Sum.elim id Prod.fst

def listBit (y : Seed l n) (j : Switch l n) :=
  decide (j.2.val % 2 = 1) ^^ y (.inl j.1)
def twist (y : Seed l n) (j : Switch l n) := listBit y j ^^ y (.inr j)
def activity (y : Seed l n) (s : Slot l n) :=
  y (control s) ^^ (gate s.1 (.inl s.2)).2

lemma control_owner (s : Slot l n) : owner (control s) = s.1 := rfl

def site (w : Wiring l n) (s : Slot l n) : Row l n := (s.2,w s.1.1 s.2 s.1.2)
def label (w : Wiring l n) (p : Port (Row l n)) : Name n :=
  (p.2,(w p.2 p.1.1).symm p.1.2)

def slots (w : Wiring l n) : Slot l n ≃ Port (Row l n) where
  toFun s := (site w s,s.1.1)
  invFun p := (label w p,p.1.1)
  left_inv s := by simp [site,label]
  right_inv p := by simp [site,label]

lemma separate (w : Wiring l n) : Separate (label w) :=
  fun _ _ _ h => congrArg Prod.fst h

def rowBits (w : Wiring l n) (y : Seed l n) (p : Port (Row l n)) :=
  activity y ((slots w).symm p)

def check (w : Wiring l n) (y : Seed l n) (r : Row l n) :=
  rowBits w y (r,0) ^^ rowBits w y (r,1) ^^ rowBits w y (r,2)

abbrev Clean (w : Wiring l n) := {y : Seed l n // ∀ r, check w y r = false}

lemma at_site (w : Wiring l n) (y : Seed l n) (s : Slot l n) :
    rowBits w y (site w s,s.1.1) = activity y s :=
  congrArg (activity y) ((slots w).symm_apply_apply s)

end Weave
