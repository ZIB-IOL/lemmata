module

public import Lemmata.TspBounds.TspKit.PrismColumns
public import Lemmata.TspBounds.TspKit.RadixRows

@[expose] public section

namespace Lemmata.TspBounds

/-! Address order for eliminating a ternary power at a time.
The 32 signs run fastest. -/
namespace Prism.Tensor.Pack
open TspKit Finset Radix
open scoped BigOperators
set_option maxHeartbeats 1300000
abbrev Tri (n : ℕ) := Fin n → Fin 3
abbrev Cell (n : ℕ) := Tri n × Signs
variable {n : ℕ}
def size (n : ℕ) := 3^n*32
def idx : (n : ℕ) → Cell n → ℕ
  | 0,z => address z.2
  | n+1,z => idx n (Fin.tail z.1,z.2) + size n*(z.1 0).val
def putFirst (k : Fin 3) (z : Cell n) : Cell (n+1) := (Fin.cons k z.1,z.2)
def splitCell (n) : Fin 3 × Cell n ≃ Cell (n+1) where
  toFun x := putFirst x.1 x.2
  invFun z := (z.1 0,(Fin.tail z.1,z.2))
  left_inv := by intro x;simp [putFirst]
  right_inv := by intro z;simp [putFirst]

lemma idx_putFirst (k : Fin 3) (z : Cell n) :
    idx (n+1) (putFirst k z) = idx n z + size n*k.val := by simp [idx,putFirst]
lemma size_pos (n) : 0 < size n := by unfold size;positivity
lemma size_succ (n) : size (n+1) = size n*3 := by unfold size;ring
lemma card_cell (n) : Fintype.card (Cell n) = size n := by
  simp [size,Cell,Tri,Signs]

lemma full (n : ℕ) : Full (idx n) (size n) := by
  induction n with
  | zero =>
    refine ⟨?_,?_,card_cell _⟩
    · intro a b h
      exact Prod.ext (Subsingleton.elim _ _) (address_injective h)
    intro a
    change address a.2 < 32
    have hh (i) : (a.2 i).toNat ≤ 1 := by cases a.2 i <;> decide
    unfold address
    have := hh 0; have := hh 1; have := hh 2; have := hh 3; have := hh 4
    omega
  | succ n ih =>
    refine ⟨?_,?_,card_cell _⟩
    · intro a b
      obtain ⟨⟨j,s⟩,rfl⟩ := (splitCell n).surjective a
      obtain ⟨⟨k,t⟩,rfl⟩ := (splitCell n).surjective b
      change idx (n+1) (putFirst j s) = idx (n+1) (putFirst k t) → _
      rw [idx_putFirst,idx_putFirst]
      intro h
      have ht := congrArg (· % size n) h
      simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (ih.lt _)] at ht
      obtain rfl := ih.inj ht
      have : j = k := Fin.ext (Nat.eq_of_mul_eq_mul_left (size_pos n) (Nat.add_left_cancel h))
      rw [this]
    intro a
    obtain ⟨⟨j,s⟩,rfl⟩ := (splitCell n).surjective a
    change idx (n+1) (putFirst j s) < _
    rw [idx_putFirst,size_succ]
    refine (Nat.add_lt_add_right (ih.lt s) _).trans_le ?_
    have hh := Nat.mul_le_mul_left (size n) (show j.val + 1 ≤ 3 from j.isLt)
    rw [Nat.mul_succ,add_comm] at hh
    exact hh

def radix : ℕ := 2^128
def pack (f : Cell n → ℕ) := collect radix (idx n) f
def slice (n : ℕ) (k : Fin 3) (v : ℕ) :=
  Nat.mod (Nat.shiftRight v (128*size n*k.val)) (2^(128*size n))

lemma slice_spec (f : Cell (n+1) → ℕ) (hf : ∑ i, f i < radix) (k : Fin 3) :
    slice n k (pack f) = pack (f ∘ putFirst k) := by
  rw [← Equiv.sum_comp (splitCell n) f,Fintype.sum_prod_type] at hf
  have hh := rows (by decide : 0 < radix) (full n).lt
    (f := fun a z => f (putFirst a z)) hf k
  have he : pack f = ∑ a : Fin 3, ∑ z : Cell n, f (putFirst a z) * radix^(idx n z + size n*a.val) := by
    rw [pack,collect,← Equiv.sum_comp (splitCell n),Fintype.sum_prod_type]
    simp only [splitCell,Equiv.coe_fn_mk,idx_putFirst]
  change (pack f >>> (128*size n*k.val)) % (2^(128*size n)) = _
  rw [he]
  simpa only [pack,digit,radix,← pow_mul,Nat.shiftRight_eq_div_pow,Function.comp_def] using hh

end Prism.Tensor.Pack
