module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Cube

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
Disjoint blocks implementing the two choices at each bit. There is one
extra slot per missing label. Before changing bits, exchange the extra
slots with the unselected side of the distinguished pair. This preserves
all three overlap sizes of the requested core set.
-/
namespace LinearLayer
open Finset Real BranchingDraw BranchingLayer BranchingSpread
open scoped Classical
noncomputable section

open Equiv
variable {V : Type} [DecidableEq V] {G S U C : Finset V} {d : ℕ}

def perms (G : Finset V) : Subgroup (Perm V) where
  carrier := {p | ∀ v ∉ G, p v = v}
  mul_mem' := by
    intro p q h₁ h₂ x hx
    rw [Perm.mul_apply,h₂ x hx,h₁ x hx]
  one_mem' := by intro _ _; rfl
  inv_mem' := by
    intro p hp v hv
    exact p.symm_apply_eq.mpr (hp v hv).symm

instance (priority := 1800) permFinite [Fintype V] (G : Finset V) :
    Fintype ↥(perms G) := Fintype.ofFinite _

omit [DecidableEq V] in
lemma fixed (p : ↥(perms G)) (v : V) (hv : v ∉ G) : p.val v = v := p.property v hv

omit [DecidableEq V] in
lemma mem_perm (p : ↥(perms G)) (v : V) : p.val v ∈ G ↔ v ∈ G := by
  constructor
  · intro hm
    by_contra hn
    rw [fixed p _ hn] at hm
    contradiction
  · intro hv
    by_contra hn
    have h := p.val.injective (fixed p _ hn)
    exact hn (h.symm ▸ hv)

abbrev Site (d : ℕ) := Option (Fin d × Bool)
abbrev Slot (S C : Finset V) (d : ℕ) := Site d × ↥(C \ S)

structure Board (G S U C : Finset V) (d : ℕ) where
  lab : Slot S C d ↪ V
  row : ∀ i x, lab (some (i,false),x) ∈ S \ C
  spare : ∀ i x, lab (some (i,true),x) ∈ U \ (S ∪ C)
  extra : ∀ x, lab (none,x) = x.val
  su : S ⊆ U
  ug : U ⊆ G
  cg : C ⊆ G

lemma board_exists (hs : d*C.card ≤ (S \ C).card)
    (hu : d*C.card ≤ (U \ (S ∪ C)).card)
    (hsu : S ⊆ U) (hug : U ⊆ G) (hcg : C ⊆ G) : Nonempty (Board G S U C d) := by
  have hc := Nat.mul_le_mul_left d (card_le_card (sdiff_subset (s := C) (t := S)))
  obtain ⟨Y⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin d × ↥(C \ S)) ≤ Fintype.card ↥(S \ C) by
      simpa using hc.trans hs)
  obtain ⟨Z⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin d × ↥(C \ S)) ≤ Fintype.card ↥(U \ (S ∪ C)) by
      simpa using hc.trans hu)
  let f : Slot S C d → V
    | (none,x) => x.val
    | (some (i,false),x) => (Y (i,x)).val
    | (some (i,true),x) => (Z (i,x)).val
  have hy (i) (x) := mem_sdiff.mp (Y (i,x)).property
  have hz (i) (x) := mem_sdiff.mp (Z (i,x)).property
  have hxy (x : ↥(C \ S)) i z : x.val ≠ (Y (i,z)).val :=
    fun h => (mem_sdiff.mp x.property).2 (h.symm ▸ (hy _ _).1)
  have hxz (x : ↥(C \ S)) i z : x.val ≠ (Z (i,z)).val :=
    fun h => (hz _ _).2 (mem_union_right _ (h ▸ (mem_sdiff.mp x.property).1))
  have hyz i x j z : (Y (i,x)).val ≠ (Z (j,z)).val :=
    fun h => (hz _ _).2 (mem_union_left _ (h ▸ (hy _ _).1))
  have hinj : Function.Injective f := by
    rintro ⟨(_|⟨i,(_|_)⟩),x⟩ ⟨(_|⟨j,(_|_)⟩),z⟩ h
    · exact Prod.ext rfl (Subtype.ext h)
    · exact (hxy x j z h).elim
    · exact (hxz x j z h).elim
    · exact (hxy z i x h.symm).elim
    · have he := Y.injective (a₁ := (i,x)) (a₂ := (j,z)) (Subtype.ext h)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      rfl
    · exact (hyz i x j z h).elim
    · exact (hxz z i x h.symm).elim
    · exact (hyz j z i x h.symm).elim
    · have he := Z.injective (a₁ := (i,x)) (a₂ := (j,z)) (Subtype.ext h)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      rfl
  exact ⟨⟨⟨f,hinj⟩,fun i x => (Y (i,x)).property,fun i x => (Z (i,x)).property,
    fun _ => rfl,hsu,hug,hcg⟩⟩

def flip (X : Bits d) : Perm (Site d) :=
  let f : Site d → Site d
    | none => none
    | some (i,b) => some (i,if i ∈ X then !b else b)
  Function.Involutive.toPerm f (by
    rintro (_|⟨i,b⟩)
    · rfl
    · by_cases h : i ∈ X <;> simp [f,h])

def change (X : Bits d) (i : Fin d) : Perm (Site d) :=
  flip X * swap none (some (i,true))

lemma change_row (X : Bits d) (i j : Fin d) :
    change X i (some (j,false)) = some (j,decide (j ∈ X)) := by
  have h : some (j,false) ≠ some (i,true) := by simp
  rw [change,Perm.mul_apply,swap_apply_of_ne_of_ne (by simp) h]
  by_cases hj : j ∈ X <;> simp [flip,Function.Involutive.toPerm,hj]

lemma change_extra (X : Bits d) (i : Fin d) :
    change X i none = some (i,!decide (i ∈ X)) := by
  rw [change,Perm.mul_apply,swap_apply_left]
  by_cases hi : i ∈ X <;> simp [flip,Function.Involutive.toPerm,hi]

def push (p : ↥(perms G)) (D : Finset V) := D.image p.val

lemma push_mem {p : ↥(perms G)} {v : V} {D : Finset V} : p.val v ∈ push p D ↔ v ∈ D :=
  by
    constructor
    · intro h
      obtain ⟨u,hu,he⟩ := mem_image.mp h
      exact p.val.injective he ▸ hu
    exact mem_image_of_mem _

lemma push_mul (p q : ↥(perms G)) (D : Finset V) :
    push (p*q) D = push p (push q D) := by
  rw [push,push,push,image_image]
  rfl

namespace Board
variable (b : Board G S U C d)

def turn (X : Bits d) (i : Fin d) : Perm V :=
  Perm.extendDomain (Equiv.prodCongr (change X i) (Equiv.refl ↥(C \ S)))
    (Equiv.ofInjective b.lab b.lab.injective)

lemma lab_mem (q : Slot S C d) : b.lab q ∈ U ∪ C := by
  rcases q with ⟨(_ | ⟨i,(_|_)⟩),x⟩
  · rw [b.extra]
    exact mem_union_right _ (mem_sdiff.mp x.property).1
  · exact mem_union_left _ (b.su (mem_sdiff.mp (b.row i x)).1)
  · exact mem_union_left _ (mem_sdiff.mp (b.spare i x)).1

lemma out_of_slots (X : Bits d) (i : Fin d) {v : V} (hv : v ∉ Set.range b.lab) :
    b.turn X i v = v :=
  Perm.extendDomain_apply_not_subtype _ _ hv

lemma away (X : Bits d) (i : Fin d) {v : V} (hv : v ∉ U ∪ C) :
    b.turn X i v = v := by
  apply b.out_of_slots
  rintro ⟨q,rfl⟩
  exact hv (b.lab_mem q)

def move (X : Bits d) (i : Fin d) : ↥(perms G) :=
  ⟨b.turn X i,fun _ hv => b.away X i fun hh => hv (union_subset b.ug b.cg hh)⟩

lemma move_slot (X : Bits d) (i : Fin d) (j : Site d) (x : ↥(C \ S)) :
    (b.move X i).val (b.lab (j,x)) = b.lab (change X i j,x) :=
  Perm.extendDomain_apply_image (Equiv.prodCongr (change X i) (Equiv.refl ↥(C \ S))) (Equiv.ofInjective b.lab b.lab.injective) (j,x)

lemma move_row (X : Bits d) (i j : Fin d) :
    push (b.move X i) S = push (b.move X j) S := by
  apply image_congr
  intro v hv
  by_cases hq : v ∈ Set.range b.lab
  · obtain ⟨⟨(_ | ⟨p,(_|_)⟩),x⟩,rfl⟩ := hq
    · rw [b.extra] at hv
      exact ((mem_sdiff.mp x.property).2 hv).elim
    · rw [b.move_slot,b.move_slot,change_row,change_row]
    · exact ((mem_sdiff.mp (b.spare p x)).2 (mem_union_left _ hv)).elim
  · exact (b.out_of_slots X i hq).trans (b.out_of_slots X j hq).symm

lemma stable_union (X : Bits d) (i : Fin d) :
    push (b.move X i) U ∪ push (b.move X i) C = U ∪ C := by
  rw [push,push,← image_union]
  apply eq_of_subset_of_card_le _ (card_image_of_injective _ (b.move X i).val.injective).ge
  intro v hv
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
  by_contra hn
  have he := (b.move X i).val.injective (b.away X i hn)
  exact hn (he.symm ▸ hu)

lemma overlap {v : V} (hS : v ∈ S) (hC : v ∈ C) (X : Bits d) (i : Fin d) :
    (b.move X i).val v = v := by
  apply b.out_of_slots
  rintro ⟨⟨(_ | ⟨p,(_|_)⟩),x⟩,rfl⟩
  · rw [b.extra] at hS
    exact (mem_sdiff.mp x.property).2 hS
  · exact (mem_sdiff.mp (b.row p x)).2 hC
  · exact (mem_sdiff.mp (b.spare p x)).2 (mem_union_left _ hS)

lemma other_bit {X Y : Bits d} {i : Fin d} (h : ¬(i ∈ X ↔ i ∈ Y)) :
    push (b.move X i) C ⊆ push (b.move Y i) S := by
  intro v hv
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
  by_cases hs : u ∈ S
  · exact mem_image.mpr ⟨u,hs,(b.overlap hs hu Y i).trans (b.overlap hs hu X i).symm⟩
  let x : ↥(C \ S) := ⟨u,mem_sdiff.mpr ⟨hu,hs⟩⟩
  refine mem_image.mpr ⟨_,(mem_sdiff.mp (b.row i x)).1,?_⟩
  have he : u = b.lab (none,x) := (b.extra x).symm
  have hh : decide (i ∈ Y) = !decide (i ∈ X) := by
    by_cases hx : i ∈ X <;> by_cases hy : i ∈ Y <;> simp [hx,hy] at *
  rw [b.move_slot,change_row,hh,he,b.move_slot,change_extra]

end Board
end
end LinearLayer

end Lemmata.SpanningTreeXcLowerBound
