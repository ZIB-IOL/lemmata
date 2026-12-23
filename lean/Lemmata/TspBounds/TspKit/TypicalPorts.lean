module

public import Lemmata.TspBounds.TspKit.TypicalIncluded
public import Lemmata.TspBounds.TspKit.Ports

@[expose] public section

namespace Lemmata.TspBounds

/-! Port bijection for one-switch arcs. Each matching joins an ordinary
first-arm end to a junction end of the same polarity. The second arms
are exactly the domain of the check assignment. -/
noncomputable section
namespace Typical
open Finset TspCount TspCount.Road TspKit
open Weave (Color Name name_card)
variable {k n : ℕ}

abbrev Link (k n : ℕ) := Switch k n × Bool
abbrev Socket (k n : ℕ) := (Link k n × Bool) ⊕ Contact k n
abbrev City (k n : ℕ) := Weave.Point inner (Node k n)
abbrev Edge (k n : ℕ) := Weave.Street inner (Node k n) (Link k n) (Slot k n)

def upPin (j : Switch k n) (e : Bool) : Pin (Node k n) := ((.inl j,false),e)
def downPin (p : Contact k n) : Pin (Node k n) := ((.inl (p.1,p.2.1),true),p.2.2)
def jointPin (j : Joint k n) (a e : Bool) : Pin (Node k n) := ((.inr j,a),e)

def outgoing (σ : Route k n) (v : Name n) (i : Fin k) (a e : Bool) : Link k n :=
  ((v,σ v e (index k (i,a))),e)
def whereAt (σ : Route k n) (v : Name n) (j : Arc k) (e : Bool) :=
  (index k).symm ((σ v e).symm j)
def attach (σ : Route k n) : Socket k n → Pin (Node k n)
  | .inr p => downPin p
  | .inl ((j,e),false) => upPin j e
  | .inl (((v,j),e),true) => jointPin (v,(whereAt σ v j e).1) (whereAt σ v j e).2 e

lemma attached (σ : Route k n) (v : Name n) (i : Fin k) (a e : Bool) :
    attach σ (.inl (outgoing σ v i a e,true)) = jointPin (v,i) a e := by
  simp [attach,outgoing,whereAt]

lemma node_card (k n : ℕ) : Fintype.card (Node k n) = 9*k*n := by
  rw [Fintype.card_sum,switch_card,Fintype.card_prod,name_card,Fintype.card_fin]; ring

lemma ports_onto (σ : Route k n) : Function.Surjective (attach σ) := by
  rintro ⟨⟨⟨v,j⟩|⟨v,i⟩,a⟩,e⟩
  · cases a
    · exact ⟨.inl (((v,j),e),false),rfl⟩
    exact ⟨.inr (v,j,e),rfl⟩
  exact ⟨.inl (outgoing σ v i a e,true),attached _ _ _ _ _⟩

def ports (σ : Route k n) : Ports (Node k n) (Link k n) (Contact k n) :=
  Equiv.ofBijective (attach σ) ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨ports_onto σ,by
      rw [Fintype.card_sum,contact_card,Fintype.card_prod,Fintype.card_prod,switch_card,
        Fintype.card_prod,Fintype.card_prod,node_card,Fintype.card_bool]; ring⟩)

def triangle (w : Wiring k n) : Road (Contact k n) (Slot k n) where
  src := w
  dst z := w (z.1,z.2+1)

def links (σ : Route k n) := Ports.links (ports σ)
def checks (σ : Route k n) (w : Wiring k n) := Ports.checks (ports σ) (triangle w)
def lift (y : Twists k n) : Node k n → Bool := Sum.elim y (fun _ => false)
def physical (w : Wiring k n) (σ : Route k n) (y : Twists k n) :=
  net inner (links σ) (checks σ w) (lift y)
def device : Node k n → Device := Sum.elim (fun _ => ordinary) (fun _ => junction)

end Typical
