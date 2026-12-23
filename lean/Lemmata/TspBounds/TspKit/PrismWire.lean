module

public import Lemmata.TspBounds.TspKit.PrismPin

@[expose] public section

namespace Lemmata.TspBounds

/-! Wiring from two independent shuffles. The projection to nine
roles forgets which of the two ends of an internal position is live. -/
noncomputable section
namespace Prism
open TspKit Finset TspCount
open Typical (Row Slot Switch Contact Wiring Arc join switch_card source names endOf)
open Weave (Color Name)
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
variable {l n : ℕ}

def fan (l n : ℕ) : (Local l n × Bool) ⊕ Slot l n ≃ Slot (5*l) n :=
  ((Equiv.sumCongr (Equiv.prodAssoc _ _ _) (Equiv.refl _)).trans
    (Equiv.prodSumDistrib _ _ _).symm).trans (pin l n)

def foldPins (l n : ℕ) : (Switch (4*l) n × Bool) ⊕ Contact l n ≃ Contact (5*l) n :=
  (((Equiv.sumCongr (Equiv.refl _) (join l n).symm).trans (Equiv.sumProdDistrib _ _ _).symm).trans
    (Equiv.prodCongr (merge l n) (Equiv.refl _))).trans (join (5*l) n)

def wire (D : Draw l n) : Wiring (5*l) n :=
  ((fan l n).symm.trans (Equiv.sumCongr (Equiv.prodCongr D.1 (Equiv.refl _)) D.2)).trans
    (foldPins l n)

def inside (D : Draw l n) (p : Local l n) : Switch (5*l) n :=
  merge l n (.inl (D.1 p))
def outside (j : Switch l n) : Switch (5*l) n := merge l n (.inr j)

lemma inner_pin (D : Draw l n) (p : Local l n) (b : Bool) :
    wire D (pin l n (p.1,.inl (p.2,b))) = join (5*l) n (inside D p,b) := by
  change wire D (fan l n (.inl (p,b))) = _
  rw [wire,Equiv.trans_apply,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

lemma outer_pin (D : Draw l n) (z : Slot l n) :
    wire D (pin l n (z.1,.inr z.2)) = join (5*l) n (outside (source D.2 z),endOf D.2 z) := by
  change wire D (fan l n (.inr z)) = _
  rw [wire,Equiv.trans_apply,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

lemma inner_slot (D : Draw l n) (p : Local l n) (b : Bool) :
    (wire D).symm (join (5*l) n (inside D p,b)) = pin l n (p.1,.inl (p.2,b)) := by
  rw [← inner_pin,Equiv.symm_apply_apply]

lemma outer_slot (D : Draw l n) (j : Switch l n) (b : Bool) :
    (wire D).symm (join (5*l) n (outside j,b)) =
    pin l n (((D.2).symm (join l n (j,b))).1,.inr (((D.2).symm (join l n (j,b))).2)) := by
  apply (wire D).symm_apply_eq.mpr
  rw [outer_pin]
  simp [source,endOf,join]

def project (l n : ℕ) (z : Slot (5*l) n) : Row l n × Role :=
  let p := (pin l n).symm z
  (p.1,role p.2)

def label (D : Draw l n) (z : Row l n × Role) : Name n :=
  Sum.elim (fun a => (D.1 a).1) (names D.2) (Equiv.prodSumDistrib _ _ _ z)

def owner (D : Draw l n) (z : Row l n × Role) : Switch (5*l) n :=
  Sum.elim (inside D) (fun p => outside (source D.2 p)) (Equiv.prodSumDistrib _ _ _ z)

lemma source_project (D : Draw l n) (z : Slot (5*l) n) :
    source (wire D) z = owner D (project l n z) := by
  obtain ⟨⟨i,⟨a,b⟩|c⟩,rfl⟩ := (pin l n).surjective z
  · rw [source,inner_pin D (i,a),project,Equiv.symm_apply_apply]
    rfl
  rw [source,outer_pin D (i,c),project,Equiv.symm_apply_apply]
  rfl

lemma name_project (D : Draw l n) (z : Slot (5*l) n) :
    names (wire D) z = label D (project l n z) := by
  change (source (wire D) z).1 = _
  rw [source_project]
  obtain ⟨i,a|c⟩ := project l n z <;> rfl

lemma packet_row (z : Slot (5*l) n) :
    (project l n z).1 = ((row l n).symm z.1).1 := by
  obtain ⟨⟨i,p⟩,rfl⟩ := (pin l n).surjective z
  rw [project,Equiv.symm_apply_apply]
  change i = ((row l n).symm (row l n (i,(seat p).1))).1
  rw [Equiv.symm_apply_apply]

lemma inject_inside (D : Draw l n) : Function.Injective (inside D) :=
  fun _ _ h => D.1.injective (Sum.inl.inj ((merge l n).injective h))

lemma inject_outside : Function.Injective (outside (l := l) (n := n)) :=
  fun _ _ h => Sum.inr.inj ((merge l n).injective h)

end Prism
