module

public import Lemmata.PolyhedralPPAD.Complexity.Number
public import Lemmata.PolyhedralPPAD.Basic.Ranked

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Uniform enumerations of finite types by rank codes

A family `X i` of finite ranked types, indexed by inputs `i` with
encoding `enc i`, is **uniformly enumerated** (`UEnum enc X`) by a `Poly` program `f` with
two properties: the list `f (enc i)` has no repetition, and it contains exactly the rank codes
`rk x` of the elements `x : X i`. Fibrewise enumerations (`UEnumF`) take the code of the base
point as a second input.

Combinators: `fin` (a `Poly` size), `unit`, `sum`, `option`, `sigma`, `prod`, `filter`
(a `Poly` predicate on codes), `fibre` (a constant fibre). With `Number.numOf`, an enumeration
`all = f (enc i)` gives the full listing of a coordinate type.
-/

namespace Lemmata.PolyhedralPPAD.Enum

open Ranked Superstring.BitCode Superstring.BitCode.Poly

variable {ι : Type} (enc : ι → List Bool)

/-- **A uniform enumeration** of the family `X`. -/
structure UEnum (X : ι → Type) [∀ i, Ranked (X i)] where
  f : List Bool → List (List ℕ)
  poly : Poly f
  nodup : ∀ i, (f (enc i)).Nodup
  mem : ∀ i a, a ∈ f (enc i) ↔ ∃ x : X i, rk x = a

/-- A fibrewise uniform enumeration of `B i a` over `A i`. -/
structure UEnumF (A : ι → Type) [∀ i, Ranked (A i)] (B : (i : ι) → A i → Type)
    [∀ i a, Ranked (B i a)] where
  f : List Bool × List ℕ → List (List ℕ)
  poly : Poly f
  nodup : ∀ i (a : A i), (f (enc i, rk a)).Nodup
  mem : ∀ i (a : A i) c, c ∈ f (enc i, rk a) ↔ ∃ b : B i a, rk b = c

variable {enc}

/-! ### Base cases -/

/-- `Fin (n i)`, with `n` computed by a `Poly` program `g` from the input. -/
def fin (n : ι → ℕ) (g : List Bool → ℕ) (hg : Poly g) (hn : ∀ i, g (enc i) = n i) :
    UEnum enc (fun i => Fin (n i)) where
  f l := (List.range (g l)).map fun k => [k]
  poly := mapFn (cons.comp (snd.pair (const []))) (Poly.range.comp hg)
  nodup i := List.Nodup.map (fun a b h => by simpa using h) List.nodup_range
  mem i a := by
    simp only [List.mem_map, List.mem_range, hn]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, hk⟩, rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨x.val, x.isLt, rfl⟩

/-- `Unit`. -/
def unit : UEnum enc (fun _ => Unit) where
  f _ := [[]]
  poly := const _
  nodup _ := List.nodup_singleton _
  mem _ a := by
    simp only [List.mem_singleton]
    exact ⟨fun h => ⟨(), h.symm⟩, fun ⟨_, h⟩ => h.symm⟩

/-! ### Sums -/

/-- `A ⊕ B`. -/
def sum {A B : ι → Type} [∀ i, Ranked (A i)] [∀ i, Ranked (B i)] (eA : UEnum enc A)
    (eB : UEnum enc B) : UEnum enc (fun i => A i ⊕ B i) where
  f l := (eA.f l).map (List.cons 0) ++ (eB.f l).map (List.cons 1)
  poly := Poly.append.comp ((mapFn (cons.comp ((const 0).pair snd)) eA.poly).pair
    (mapFn (cons.comp ((const 1).pair snd)) eB.poly))
  nodup i := by
    refine List.Nodup.append ((eA.nodup i).map fun a b h => by simpa using h)
      ((eB.nodup i).map fun a b h => by simpa using h) ?_
    intro c h1 h2
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 h1
    obtain ⟨b, -, h⟩ := List.mem_map.1 h2
    simp at h
  mem i c := by
    simp only [List.mem_append, List.mem_map, eA.mem, eB.mem]
    constructor
    · rintro (⟨a, ⟨x, rfl⟩, rfl⟩ | ⟨b, ⟨y, rfl⟩, rfl⟩)
      · exact ⟨Sum.inl x, rfl⟩
      · exact ⟨Sum.inr y, rfl⟩
    · rintro ⟨x | y, rfl⟩
      · exact Or.inl ⟨_, ⟨x, rfl⟩, rfl⟩
      · exact Or.inr ⟨_, ⟨y, rfl⟩, rfl⟩

/-- `Option A`. -/
def option {A : ι → Type} [∀ i, Ranked (A i)] (eA : UEnum enc A) :
    UEnum enc (fun i => Option (A i)) where
  f l := [0] :: (eA.f l).map (List.cons 1)
  poly := cons.comp ((const [0]).pair (mapFn (cons.comp ((const 1).pair snd)) eA.poly))
  nodup i := by
    refine List.nodup_cons.2 ⟨?_, (eA.nodup i).map fun a b h => by simpa using h⟩
    intro h
    obtain ⟨a, -, h⟩ := List.mem_map.1 h
    simp at h
  mem i c := by
    simp only [List.mem_cons, List.mem_map, eA.mem]
    constructor
    · rintro (rfl | ⟨a, ⟨x, rfl⟩, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some x, rfl⟩
    · rintro ⟨_ | x, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨_, ⟨x, rfl⟩, rfl⟩

/-! ### Dependent pairs -/

/-- The code of a pair. -/
def pc (a b : List ℕ) : List ℕ := listEnc [a, b]

lemma pc_eq (a b : List ℕ) : pc a b = a.length :: (a ++ (b.length :: (b ++ []))) := rfl

lemma pc_inj {a b a' b' : List ℕ} (h : pc a b = pc a' b') : a = a' ∧ b = b' := by
  have := listEnc_inj (ls := [a, b]) (ms := [a', b']) rfl h
  simpa using this

theorem poly_pc : Poly (fun p : List ℕ × List ℕ => pc p.1 p.2) := by
  have h1 : Poly (fun p : List ℕ × List ℕ => p.2 ++ []) := Poly.append.comp (snd.pair (const []))
  have h2 : Poly (fun p : List ℕ × List ℕ => p.2.length :: (p.2 ++ [])) :=
    cons.comp ((Poly.length.comp snd).pair h1)
  have h3 : Poly (fun p : List ℕ × List ℕ => p.1 ++ (p.2.length :: (p.2 ++ []))) :=
    Poly.append.comp (fst.pair h2)
  have h : Poly (fun p : List ℕ × List ℕ => p.1.length :: (p.1 ++ (p.2.length :: (p.2 ++ [])))) :=
    cons.comp ((Poly.length.comp fst).pair h3)
  convert h using 1
  funext p; rfl

/-- `Σ a : A i, B i a`. -/
def sigma {A : ι → Type} [∀ i, Ranked (A i)] {B : (i : ι) → A i → Type} [∀ i a, Ranked (B i a)]
    (eA : UEnum enc A) (eB : UEnumF enc A B) : UEnum enc (fun i => Σ a : A i, B i a) where
  f l := ((eA.f l).map fun a => (eB.f (l, a)).map fun b => pc a b).flatten
  poly := by
    have hin : Poly (fun c : List Bool × List ℕ => (eB.f (c.1, c.2)).map fun b => pc c.2 b) :=
      mapFn (poly_pc.comp ((snd.comp fst).pair snd)) (eB.poly.comp (fst.pair snd))
    exact Poly.flatten.comp (mapFn hin eA.poly)
  nodup i := by
    rw [List.nodup_flatten]
    refine ⟨fun L hL => ?_, ?_⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hL
      obtain ⟨x, rfl⟩ := (eA.mem i a).1 ha
      exact (eB.nodup i x).map fun b b' h => (pc_inj h).2
    · rw [List.pairwise_map]
      refine (eA.nodup i).imp fun {a a'} hne => ?_
      rw [List.disjoint_left]
      intro c h1 h2
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 h1
      obtain ⟨b', -, h⟩ := List.mem_map.1 h2
      exact hne (pc_inj h).1.symm
  mem i c := by
    constructor
    · intro h
      obtain ⟨L, hL, hc⟩ := List.mem_flatten.1 h
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hL
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
      obtain ⟨x, rfl⟩ := (eA.mem i a).1 ha
      obtain ⟨y, rfl⟩ := (eB.mem i x b).1 hb
      exact ⟨⟨x, y⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, rfl⟩
      exact List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨rk x, (eA.mem i _).2 ⟨x, rfl⟩, rfl⟩,
        List.mem_map.2 ⟨rk y, (eB.mem i x _).2 ⟨y, rfl⟩, rfl⟩⟩

/-- A constant fibre. -/
def fibre {A B : ι → Type} [∀ i, Ranked (A i)] [∀ i, Ranked (B i)] (eB : UEnum enc B) :
    UEnumF enc A (fun i _ => B i) where
  f p := eB.f p.1
  poly := eB.poly.comp fst
  nodup i _ := eB.nodup i
  mem i _ c := eB.mem i c

/-- The code of a pair `(a, b)` of a product is `pc (rk a) (rk b)`; products are enumerated
as dependent pairs with a constant fibre. -/
def prod {A B : ι → Type} [∀ i, Ranked (A i)] [∀ i, Ranked (B i)] (eA : UEnum enc A)
    (eB : UEnum enc B) : UEnum enc (fun i => A i × B i) where
  f := (Enum.sigma eA (fibre (A := A) eB)).f
  poly := (Enum.sigma eA (fibre (A := A) eB)).poly
  nodup := (Enum.sigma eA (fibre (A := A) eB)).nodup
  mem i c := by
    rw [(Enum.sigma eA (fibre (A := A) eB)).mem]
    constructor
    · rintro ⟨⟨x, y⟩, rfl⟩; exact ⟨(x, y), rfl⟩
    · rintro ⟨⟨x, y⟩, rfl⟩; exact ⟨⟨x, y⟩, rfl⟩

/-! ### Filters -/

/-- A subtype cut out by a `Poly` predicate on codes. -/
def filter {A : ι → Type} [∀ i, Ranked (A i)] (eA : UEnum enc A) (p : (i : ι) → A i → Prop)
    [∀ i x, Decidable (p i x)] (q : List Bool × List ℕ → Bool) (hq : Poly q) (hpq : ∀ i x, q (enc i, rk x) = decide (p i x)) :
    UEnum enc (fun i => {x : A i // p i x}) where
  f l := (eA.f l).filter fun a => q (l, a)
  poly := filterFn hq eA.poly
  nodup i := (eA.nodup i).filter _
  mem i c := by
    simp only [List.mem_filter, eA.mem]
    constructor
    · rintro ⟨⟨x, rfl⟩, h⟩
      rw [hpq, decide_eq_true_eq] at h
      exact ⟨⟨x, h⟩, rfl⟩
    · rintro ⟨⟨x, hx⟩, rfl⟩
      refine ⟨⟨x, rfl⟩, ?_⟩
      have := hpq i x
      simp only [hx, decide_true] at this
      exact this

/-! ### Transport -/

/-- Transport along a type equality-up-to-codes: if every code of `Y i` is a code of `X i`
and conversely (`hc`), an enumeration of `X` enumerates `Y`. -/
def transport {X Y : ι → Type} [∀ i, Ranked (X i)] [∀ i, Ranked (Y i)] (eX : UEnum enc X)
    (hc : ∀ i a, (∃ x : X i, rk x = a) ↔ ∃ y : Y i, rk y = a) : UEnum enc Y where
  f := eX.f
  poly := eX.poly
  nodup := eX.nodup
  mem i a := (eX.mem i a).trans (hc i a)

/-! ### Deduplication and surjective listings -/

/-- Keep the first occurrence of each element. -/
def dedupL {α : Type} [DecidableEq α] (d : α) (l : List α) : List α :=
  ((List.range l.length).filter fun i => !decide (l[i]?.getD d ∈ l.take i)).map fun i => l[i]?.getD d

lemma getD_lt {α : Type} {l : List α} {i : ℕ} (d : α) (h : i < l.length) : l[i]?.getD d = l[i] := by
  rw [List.getElem?_eq_getElem h]; rfl

lemma idxOf_le {α : Type} [DecidableEq α] :
    ∀ (l : List α) (j : ℕ) (hj : j < l.length), l.idxOf l[j] ≤ j
  | [], j, hj => absurd hj (by simp)
  | b :: l, 0, _ => by simp [List.idxOf_cons_self]
  | b :: l, j + 1, hj => by
      have hj' : j < l.length := by simpa using hj
      rw [List.getElem_cons_succ]
      by_cases h : b = l[j]'hj'
      · rw [← h, List.idxOf_cons_self]; omega
      · rw [List.idxOf_cons_ne _ h]
        have := idxOf_le l j hj'
        omega

lemma mem_dedupL {α : Type} [DecidableEq α] (d : α) (l : List α) (x : α) :
    x ∈ dedupL d l ↔ x ∈ l := by
  unfold dedupL
  simp only [List.mem_map, List.mem_filter, List.mem_range, Bool.not_eq_true',
    decide_eq_false_iff_not]
  constructor
  · rintro ⟨i, ⟨hi, -⟩, rfl⟩
    rw [getD_lt d hi]; exact List.getElem_mem hi
  · intro hx
    have hlt := List.idxOf_lt_length_iff.2 hx
    refine ⟨l.idxOf x, ⟨hlt, ?_⟩, ?_⟩
    · intro hm
      rw [getD_lt d hlt, List.getElem_idxOf] at hm
      obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hm
      have hj' : j < l.idxOf x := by rw [List.length_take] at hj; omega
      rw [List.getElem_take] at hjx
      have := idxOf_le l j (by omega)
      rw [hjx] at this
      omega
    · rw [getD_lt d hlt, List.getElem_idxOf]

lemma nodup_dedupL {α : Type} [DecidableEq α] (d : α) (l : List α) : (dedupL d l).Nodup := by
  unfold dedupL
  refine List.Nodup.map_on ?_ (List.nodup_range.filter _)
  intro i hi j hj hij
  simp only [List.mem_filter, List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not] at hi hj
  by_contra hne
  have key : ∀ a b, a < b → b < l.length → l[a]?.getD d = l[b]?.getD d →
      l[b]?.getD d ∈ l.take b := by
    intro a b hab hb he
    rw [← he, getD_lt d (by omega)]
    exact List.mem_iff_getElem.2 ⟨a, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact hj.2 (key i j h hj.1 hij)
  · exact hi.2 (key j i h hi.1 hij.symm)

theorem poly_dedupL {α : Type} [Coded α] [DecidableEq α] (d : α) : Poly (dedupL d) := by
  unfold dedupL
  have hk : Poly (fun c : List α × ℕ => !decide (c.1[c.2]?.getD d ∈ c.1.take c.2)) :=
    not.comp (memFn (getDFn d fst snd) (Poly.take.comp (snd.pair fst)))
  exact mapFn (getDFn d fst snd) (filterFn hk (Poly.range.comp Poly.length))

/-- **A surjective `Poly` listing of the codes gives an enumeration** (after `dedupL`). -/
def ofList {X : ι → Type} [∀ i, Ranked (X i)] (g : List Bool → List (List ℕ)) (hg : Poly g)
    (hmem : ∀ i a, a ∈ g (enc i) ↔ ∃ x : X i, rk x = a) : UEnum enc X where
  f l := dedupL [] (g l)
  poly := (poly_dedupL []).comp hg
  nodup i := nodup_dedupL _ _
  mem i a := (mem_dedupL _ _ _).trans (hmem i a)

/-- A constant finite type, enumerated along an explicit numbering. -/
def constE {X : Type} [Ranked X] (N : ℕ) (e : Fin N ≃ X) : UEnum enc (fun _ => X) :=
  ofList (fun _ => (List.finRange N).map fun k => rk (e k)) (Superstring.BitCode.Poly.const _) (fun _ a => by
    simp only [List.mem_map, List.mem_finRange, true_and]
    exact ⟨fun ⟨k, hk⟩ => ⟨e k, hk⟩, fun ⟨x, hx⟩ => ⟨e.symm x, by simpa using hx⟩⟩)

end Lemmata.PolyhedralPPAD.Enum
