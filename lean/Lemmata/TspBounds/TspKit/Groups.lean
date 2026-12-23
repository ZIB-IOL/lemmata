module

public import Lemmata.TspBounds.TspKit.Paths

@[expose] public section

namespace Lemmata.TspBounds

/-! A group contains both arms when any rail is used, otherwise one arm.
Only the groups with no positive check traversals and even short contacts
receive a mark. -/
noncomputable section
namespace TspKit
open Finset TspCount TspCount.Road
open Weave (End Segment counts Point total part_le boundary)
variable {J E F : Type} {k : ℕ}

def group (r : End J → ℕ) (v : J × Bool) : J × Bool :=
  (v.1,if total r v.1 = 0 then v.2 else false)

def grouped (G : Road (Pin J) E) (r : End J → ℕ) : Road (Pin J) E :=
  G.change fun x => (group r x.1,x.2)

def claim (u v r : ℕ) (b : Bool) : Prop :=
  if b then v = 0 ∧ r = 0 else u = 0 ∧ (r = 0 ∨ v = 0)

instance (u v r : ℕ) (b : Bool) : Decidable (claim u v r b) := by
  unfold claim
  infer_instance

/-- Each short link stays in one part of a nontrivial partition.
The parity rule follows from at most one short link per contact. -/
structure Links (G : Road (Pin J) E) [DecidableEq J] [Fintype E] : Prop where
  parity : ∀ (m : E → ℕ) x, G.deg (fun e => m e % 2) x = G.deg m x % 2
  split : ∀ i : J, ∃ B : J → Prop, B i ∧ (∃ j, ¬B j) ∧
    ∀ e, B (G.src e).1.1 ↔ B (G.dst e).1.1

variable {G : Road (Pin J) E} {H : Road (Pin J) F} {t : J → Bool}
  {a : Segment k J → ℕ} {r : End J → ℕ} {m : E → ℕ} {p : F → ℕ}

lemma projected (h : (net k G H t).Linked (counts a r m p))
    (f : J × Bool → Prop)
    (hm : ∀ e, 0 < m e → (f (group r (G.src e).1) ↔ f (group r (G.dst e).1)))
    (hp : ∀ e, 0 < p e → (f (group r (H.src e).1) ↔ f (group r (H.dst e).1)))
    (i j : J × Bool) : f (group r i) ↔ f (group r j) := by
  let g (x : Point k J) := f (group r x.1)
  have he : (net k G H t).Stable (counts a r m p) g := by
    rintro (e|e|e|e) h₁
    · exact Iff.rfl
    · have h₂ : 0 < total r e.1 := lt_of_lt_of_le h₁ (part_le r e)
      change f (group r (e.1,false)) ↔ f (group r (e.1,true))
      simp [group,h₂.ne']
    · exact hm e h₁
    · exact hp e h₁
  exact h g he (i,0) (j,0)

variable [DecidableEq J] [Fintype E] [Fintype F]

def credit (G : Road (Pin J) E) (H : Road (Pin J) F)
    (m : E → ℕ) (p : F → ℕ) (x : Pin J) :=
  G.deg m x % 2 + 2 * H.deg p x

def marked (G : Road (Pin J) E) (H : Road (Pin J) F)
    (r : End J → ℕ) (m : E → ℕ) (p : F → ℕ) (v : J × Bool) :=
  claim (total (credit G H m p) (v.1,false)) (total (credit G H m p) (v.1,true))
    (total r v.1) v.2

instance (v : J × Bool) : Decidable (marked G H r m p v) := by
  unfold marked
  infer_instance

lemma marked_self {v : J × Bool} (hv : marked G H r m p v) : group r v = v := by
  rcases v with ⟨i,b⟩
  cases b
  · simp [group]
  simp [marked,claim] at hv
  simp [group,hv.2]

lemma silent {x : Pin J} (hx : marked G H r m p (group r x.1)) :
    G.deg m x % 2 = 0 ∧ H.deg p x = 0 := by
  have he : total (credit G H m p) x.1 = 0 := by
    rcases x with ⟨⟨i,b⟩,d⟩
    by_cases h : total r i = 0 <;> cases b <;>
      simp [marked,group,claim,h] at hx ⊢ <;> tauto
  have hs := part_le (credit G H m p) x
  unfold credit at hs he
  omega

end TspKit
