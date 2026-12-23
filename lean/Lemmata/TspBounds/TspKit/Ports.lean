module

public import Lemmata.TspBounds.TspKit.Charge
public import Lemmata.TspBounds.Weave.Links

@[expose] public section

namespace Lemmata.TspBounds

/-! A partition of all contact points into link ends and check contacts.
The check graph is independent of the order used to attach them. -/
noncomputable section
namespace TspKit
open Finset TspCount TspCount.Road
variable {J E F X : Type}

abbrev Ports (J E X : Type) := ((E × Bool) ⊕ X) ≃ Pin J

namespace Ports

def links (P : Ports J E X) : Road (Pin J) E :=
  (Weave.matching E).change (fun z => P (.inl z))

def checks (P : Ports J E X) (C : Road X F) : Road (Pin J) F :=
  C.change (fun x => P (.inr x))

variable [DecidableEq J] [Fintype E] [Fintype F]
  (P : Ports J E X) (C : Road X F) (m : E → ℕ) (p : F → ℕ)

lemma link_degree (e : E) (b : Bool) :
    (links P).deg m (P (.inl (e,b))) = m e := by
  classical
  cases b <;> simp [deg,inc,mark,links,Weave.matching,change,mul_ite,eq_comm]

lemma no_link (x : X) : (links P).deg m (P (.inr x)) = 0 := by
  simp [deg,inc,mark,links,change]

omit [Fintype E] in
lemma no_check (e : E) (b : Bool) : (checks P C).deg p (P (.inl (e,b))) = 0 := by
  simp [deg,inc,mark,checks,change]

omit [Fintype E] in
lemma check_degree [DecidableEq X] (x : X) :
    (checks P C).deg p (P (.inr x)) = C.deg p x := by
  simp [deg,inc,mark,checks,change]

lemma split_links (hs : ∀ i : J, ∃ B : J → Prop, B i ∧ (∃ j, ¬B j) ∧
    ∀ e, B (P (.inl (e,false))).1.1 ↔ B (P (.inl (e,true))).1.1) :
    Links (links P) := by
  refine ⟨?_,hs⟩
  intro m x
  obtain ⟨⟨e,b⟩|u,rfl⟩ := P.surjective x
  · rw [link_degree,link_degree]
  rw [no_link,no_link]

end Ports
end TspKit
