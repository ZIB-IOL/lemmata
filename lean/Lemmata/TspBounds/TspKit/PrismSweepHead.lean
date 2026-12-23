module

public import Lemmata.TspBounds.TspKit.PrismRimGroup

@[expose] public section

namespace Lemmata.TspBounds

/-! Lexicographic orientation of the two reflected pairs. The word
continuation records only letters, and all contractions stay packed. -/
namespace Prism.Tensor.Pack

def votes (x : WordT 6) :=
  let r := Nat.add (Nat.mul 8 (x 1).val) (x 3).val
  let s := Nat.add (Nat.mul 8 (x 2).val) (x 4).val
  bif Nat.ble r s then (bif Nat.beq r s then 1 else 2) else 0

def finish (x : WordT 6) (v : ℕ) :=
  bif Nat.beq (votes x) 0 then 0 else Nat.mul (votes x) (Mirror.columns v)

def sweep (Z : WordT 6 → ℕ → ℕ) : (n : ℕ) → ℕ → ℕ → (WordT n → WordT 6) → ℕ
  | 0,m,v,F => bif Nat.beq m 0 then Z (F Fin.elim0) v else 0
  | n+1,m,v,F => eight fun i =>
    bif absent m i then 0 else sweep Z n (Nat.sub m (one i)) (mix n i v)
      (fun x => F (Fin.cons i x))

def result (m : ℕ) := sweep finish 6 m start id

def branch (m : ℕ) (i : A) :=
  bif absent m i then 0 else sweep finish 5 (Nat.sub m (one i)) (mix 5 i start) (fun x => id (Fin.cons i x))

lemma result_eq (m : ℕ) : result m = eight (branch m) := by
  rw [result,sweep]
  rfl

end Prism.Tensor.Pack
