module

public import Lemmata.GF128Rank.PackedPrimitives

@[expose] public section

namespace Lemmata.GF128Rank

/-- A finite set of fixed-width binary words, split by the least significant
remaining bit. -/
inductive WordTrie : Nat → Type where
  | empty {width : Nat} : WordTrie width
  | leaf : WordTrie 0
  | branch {width : Nat} : WordTrie width → WordTrie width → WordTrie (width + 1)

def WordTrie.contains : {width : Nat} → WordTrie width → Nat → Bool
  | _, .empty, _ => false
  | _, .leaf, _ => true
  | _, .branch left right, x =>
    if x % 2 = 0 then left.contains (x / 2) else right.contains (x / 2)

def WordTrie.insert : {width : Nat} → WordTrie width → Nat → WordTrie width
  | 0, _, _ => .leaf
  | _ + 1, .empty, x =>
    if x % 2 = 0 then .branch (WordTrie.empty.insert (x / 2)) .empty
    else .branch .empty (WordTrie.empty.insert (x / 2))
  | _ + 1, .branch left right, x =>
    if x % 2 = 0 then .branch (left.insert (x / 2)) right
    else .branch left (right.insert (x / 2))

def WordTrie.fromList {n : Nat} (xs : List (BitVec n)) : WordTrie n :=
  xs.foldl (fun t w => t.insert w.toNat) .empty

def WordTrie.words : {width : Nat} → WordTrie width → List Nat
  | _, .empty => []
  | _, .leaf => [0]
  | _, .branch a b => (a.words.map (fun x => 2 * x)) ++ (b.words.map (fun x => 2 * x + 1))

end Lemmata.GF128Rank
