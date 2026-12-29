module

public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Explicit ranks of finite variable types

The compiled systems list the terms of
each equation in some order, and that order shapes the compiled instance (auxiliary chain
variables). To make the order explicit, every variable type carries an injective rank
`rk : X → List ℕ` (class `Ranked`), and a finite set is listed in increasing lexicographic
order of the ranks (`ordList`).

* `listEnc` is a prefix-free code of lists of lists (`listEnc_inj`). It gives ranks of
  products, sigma types and functions `Fin n → α`. Sums are tagged by `0`/`1`.
* `ordList s`: the elements of `s` sorted by rank; `length_ordList`, `mem_ordList`,
  `nodup_ordList`, and `sum_ordList` (`∑ k, a (ordList s)[k] = ∑ x ∈ s, a x`).
-/

namespace Lemmata.PolyhedralPPAD

/-- An explicit injective rank. -/
class Ranked (X : Type) where
  rk : X → List ℕ
  inj : Function.Injective rk

namespace Ranked

/-- A prefix-free code of lists of lists: each block is preceded by its length. -/
def listEnc : List (List ℕ) → List ℕ
  | [] => []
  | l :: ls => l.length :: (l ++ listEnc ls)

lemma listEnc_inj : ∀ {ls ms : List (List ℕ)}, ls.length = ms.length → listEnc ls = listEnc ms → ls = ms
  | [], [], _, _ => rfl
  | l :: ls, m :: ms, hlen, h => by
      simp only [listEnc, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := List.append_inj h.2 h.1
      rw [h1, listEnc_inj (by simpa using hlen) h2]

instance : Ranked Unit := ⟨fun _ => [], fun _ _ _ => rfl⟩
instance : Ranked Empty := ⟨fun e => e.elim, fun e => e.elim⟩
instance : Ranked Bool := ⟨fun b => [if b then 1 else 0], by
  intro a b h; cases a <;> cases b <;> simp_all⟩
instance (n : ℕ) : Ranked (Fin n) := ⟨fun i => [i.val], fun i j h => Fin.ext (by simpa using h)⟩

instance {α β : Type} [Ranked α] [Ranked β] : Ranked (α ⊕ β) where
  rk x := match x with
    | Sum.inl a => 0 :: rk a
    | Sum.inr b => 1 :: rk b
  inj x y h := by
    rcases x with a | b <;> rcases y with a' | b' <;> simp at h
    · rw [inj h]
    · rw [inj h]

instance {α β : Type} [Ranked α] [Ranked β] : Ranked (α × β) where
  rk p := listEnc [rk p.1, rk p.2]
  inj p q h := by
    have := listEnc_inj (ls := [rk p.1, rk p.2]) (ms := [rk q.1, rk q.2]) rfl h
    simp only [List.cons.injEq, and_true] at this
    exact Prod.ext (inj this.1) (inj this.2)

instance {ι : Type} {β : ι → Type} [Ranked ι] [∀ i, Ranked (β i)] : Ranked (Σ i, β i) where
  rk p := listEnc [rk p.1, rk p.2]
  inj p q h := by
    have := listEnc_inj (ls := [rk p.1, rk p.2]) (ms := [rk q.1, rk q.2]) rfl h
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨i, b⟩ := p; obtain ⟨j, c⟩ := q
    have hij : i = j := inj this.1
    subst hij
    have : b = c := inj this.2
    rw [this]

instance {n : ℕ} {α : Type} [Ranked α] : Ranked (Fin n → α) where
  rk f := listEnc (List.ofFn fun i => rk (f i))
  inj f g h := by
    have := listEnc_inj (by simp) h
    funext i
    exact inj (by have := congrArg (fun l => l[i.val]?) this; simpa using this)

instance {α : Type} [Ranked α] : Ranked (Option α) where
  rk x := match x with
    | none => [0]
    | some a => 1 :: rk a
  inj x y h := by
    rcases x with _ | a <;> rcases y with _ | b <;> simp at h
    · rfl
    · rw [inj h]

instance {α : Type} [Ranked α] (p : α → Prop) : Ranked (Subtype p) :=
  ⟨fun x => rk x.1, fun _ _ h => Subtype.ext (inj h)⟩

/-- A rank by an explicit numbering. -/
@[instance_reducible] def ofEquiv {X : Type} {n : ℕ} (e : X ≃ Fin n) : Ranked X :=
  ⟨fun x => [(e x).val], fun x y h => e.injective (Fin.ext (by simpa using h))⟩

/-! ### The rank order -/

variable {X : Type} [Ranked X]

/-- `x` precedes `y`: lexicographic order of the ranks. -/
def rkLe (x y : X) : Prop := rk x ≤ rk y

instance : DecidableRel (rkLe (X := X)) := fun x y => inferInstanceAs (Decidable (rk x ≤ rk y))
instance : IsTrans X rkLe := ⟨fun _ _ _ h1 h2 => le_trans (α := List ℕ) h1 h2⟩
instance : Std.Antisymm (rkLe (X := X)) := ⟨fun _ _ h1 h2 => inj (le_antisymm (α := List ℕ) h1 h2)⟩
instance : Std.Total (rkLe (X := X)) := ⟨fun x y => le_total (α := List ℕ) (rk x) (rk y)⟩

/-- **The elements of a finite set in increasing rank.** -/
def ordList (s : Finset X) : List X := s.sort rkLe

lemma length_ordList (s : Finset X) : (ordList s).length = s.card := Finset.length_sort _
lemma mem_ordList {s : Finset X} {x : X} : x ∈ ordList s ↔ x ∈ s := Finset.mem_sort _
lemma nodup_ordList (s : Finset X) : (ordList s).Nodup := Finset.sort_nodup _ _

/-- The `k`-th element of `s` in increasing rank. -/
def ordGet (s : Finset X) (k : Fin s.card) : X :=
  (ordList s).get ⟨k.val, by rw [length_ordList]; exact k.isLt⟩

lemma ordGet_mem (s : Finset X) (k : Fin s.card) : ordGet s k ∈ s :=
  mem_ordList.1 (List.get_mem _ _)

/-- The explicit numbering of a finite set: `k ↦ ordGet s k`, inverse `idxOf`. -/
def ordEquiv [DecidableEq X] (s : Finset X) : Fin s.card ≃ {x // x ∈ s} where
  toFun k := ⟨ordGet s k, ordGet_mem s k⟩
  invFun x := ⟨(ordList s).idxOf x.1, by
    rw [← length_ordList]; exact List.idxOf_lt_length_iff.2 (mem_ordList.2 x.2)⟩
  left_inv k := by
    apply Fin.ext
    simp only [ordGet, List.get_eq_getElem]
    exact (nodup_ordList s).idxOf_getElem _ _
  right_inv x := by
    apply Subtype.ext
    simp only [ordGet, List.get_eq_getElem]
    exact List.getElem_idxOf _

lemma sum_ordGet {M : Type} [AddCommMonoid M] (s : Finset X) (a : X → M) :
    ∑ k : Fin s.card, a (ordGet s k) = ∑ x ∈ s, a x := by
  classical
  have h1 : ∑ k : Fin s.card, a (ordGet s k) = ((ordList s).map a).sum := by
    rw [← List.sum_ofFn]
    congr 1
    refine List.ext_getElem (by simp [length_ordList]) fun i h1 h2 => ?_
    simp [ordGet]
  rw [h1, ← List.sum_toFinset _ (nodup_ordList s)]
  congr 1; ext x; simp [mem_ordList]

end Ranked

end Lemmata.PolyhedralPPAD
