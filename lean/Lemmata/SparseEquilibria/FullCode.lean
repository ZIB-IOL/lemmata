module

public import Lemmata.PolyhedralPPAD.Complexity.PDBinCore

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Prefix decoding for the class (2) input. The first bit of an End-of-Line
instance is true. A false bit followed by the binary class (2) code selects
the standalone interface. Integers in fractions stay binary. -/

open Lemmata.PolyhedralPPAD
namespace Lemmata.SparseEquilibria.Exchange
open Superstring.BitCode Superstring.BitCode.Poly Complexity PDBin

structure PrefixRead (α : Type) [Coded α] where
  read : List Bool → α × List Bool
  poly : Poly read
  correct : ∀ a t, read (bits a ++ t) = (a,t)

namespace PrefixRead
variable {α β : Type} [Coded α] [Coded β]

def bit : PrefixRead Bool :=
  ⟨_,(Poly.headD false).pair Poly.tail,fun b _ => by cases b <;> rfl⟩

def unit : PrefixRead Unit := ⟨_,(const ()).pair Poly.id,fun _ _ => rfl⟩

def prod (p : PrefixRead α) (q : PrefixRead β) : PrefixRead (α × β) where
  read s := let u := p.read s; let v := q.read u.2; ((u.1,v.1),v.2)
  poly := by
    have h := q.poly.comp (snd.comp p.poly)
    exact ((fst.comp p.poly).pair (fst.comp h)).pair (snd.comp h)
  correct := by
    rintro ⟨x,y⟩ t
    simp only [bits_prod,List.append_assoc,p.correct,q.correct]

def step (p : PrefixRead α) (s : List Bool × List α) :=
  if s.1.headD true then s else
  let r := p.read s.1.tail
  if Superstring.BitCode.lessEq (bitSize r.1 + r.2.length) s.1.tail.length then
    (r.2,r.1 :: s.2) else s

theorem poly_step (p : PrefixRead α) : Poly p.step := by
  have h := p.poly.comp (Poly.tail.comp (fst : Poly (fun s : List Bool × List α => s.1)))
  unfold step
  apply Poly.ite ((Poly.headD true).comp fst) Poly.id
  apply Poly.ite _ ((snd.comp h).pair (Poly.cons.comp ((fst.comp h).pair snd))) Poly.id
  exact Poly.lessEq.comp ((Poly.add.comp (((Poly.length.comp Poly.encoding).comp
    (fst.comp h)).pair (Poly.length.comp (snd.comp h)))).pair
    (Poly.length.comp (Poly.tail.comp fst)))

lemma shrink (p : PrefixRead α) (s : List Bool × List α) : bitSize (p.step s) ≤ bitSize s := by
  rcases s with ⟨l,a⟩
  simp only [step,Superstring.BitCode.lessEq,decide_eq_true_eq]
  split
  · exact le_rfl
  split
  · simp only [bitSize_prod,bitSize_cons,bitSize_bools]
    cases l <;> simp_all
    omega
  exact le_rfl

theorem poly_loop (p : PrefixRead α) :
    Poly (fun a : ℕ × (List Bool × List α) => p.step^[a.1] a.2) := by
  apply (poly_step p).iterate Polynomial.X
  intro n a j _
  rw [Polynomial.eval_X,bitSize_prod n a]
  induction j with
  | zero => exact Nat.le_add_left _ _
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (p.shrink _).trans (ih (by omega))

lemma loop (p : PrefixRead α) (a : List α) (t : List Bool) (out : List α)
    (k : ℕ) (hk : a.length ≤ k) :
    p.step^[k] (bits a ++ t,out) = (true :: t,a.reverse ++ out) := by
  induction k generalizing a out with
  | zero =>
    have : a = [] := by simpa using hk
    subst a; rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases a with
    | nil => exact ih [] out (by simp)
    | cons x a =>
      have he : p.step (bits (x::a) ++ t,out) = (bits a ++ t,x::out) := by
        simp [step,List.append_assoc,p.correct,Superstring.BitCode.lessEq,bitSize]
      rw [he,ih a _ (by simpa using hk)]
      simp

def many (p : PrefixRead α) : PrefixRead (List α) where
  read l := let r := p.step^[l.length] (l,[]); (r.2.reverse,r.1.tail)
  poly := by
    have h := p.poly_loop.comp (Poly.length.pair (Poly.id.pair (const [])))
    exact (Poly.reverse.comp (snd.comp h)).pair (Poly.tail.comp (fst.comp h))
  correct := by
    intro a t
    have h : a.length ≤ (bits a ++ t).length := by
      rw [List.length_append]
      have h := length_le_bitSize a
      unfold bitSize at h
      omega
    simp only [loop p a t [] _ h,List.append_nil,List.reverse_reverse,List.tail_cons]

def nat : PrefixRead ℕ where
  read l := let r := unit.many.read l; (r.1.length,r.2)
  poly := (Poly.length.comp (fst.comp unit.many.poly)).pair (snd.comp unit.many.poly)
  correct := by
    intro n t
    have h : bits n = bits (List.replicate n ()) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.replicate_succ,bits_cons]
        exact congrArg (List.cons false) ih
    rw [h,unit.many.correct]
    simp

def full : PrefixRead BCode :=
  nat.prod (nat.many.many.prod ((bit.many.prod bit.many).prod
    (nat.many.prod (bit.many.prod bit.many).many)))

end PrefixRead

def standalone (c : BCode) := false :: bits c

theorem poly_standalone : Poly standalone := Poly.cons.comp ((const false).pair Poly.encoding)

noncomputable def inputCode (l : List Bool) : BCode :=
  if l.headD true then hardB l else (PrefixRead.full.read l.tail).1

theorem poly_inputCode : Poly inputCode := Poly.ite (Poly.headD true) poly_hardB
  (fst.comp (PrefixRead.full.poly.comp Poly.tail))

theorem inputCode_standalone (c : BCode) : inputCode (standalone c) = c := by
  have h := PrefixRead.full.correct c []
  rw [List.append_nil] at h
  change (PrefixRead.full.read (bits c)).1 = c
  rw [h]

theorem inputCode_compiled (E : EndOfLine) : inputCode E.encode = hardB E.encode := by
  have hb : ∀ n : ℕ, 0 < n → 0 < n.bits.length := by
    intro n
    induction n using Nat.binaryRec' with
    | zero => simp
    | bit b n h _ => simp [Nat.bits_append_bit n b h]
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (hb E.n E.n_pos).ne'
  have he : E.encode.headD true = true := by
    simp [EndOfLine.encode,BooleanCircuit.encode,encodeNat,hk,List.replicate_succ]
  simp only [inputCode,he,ite_true]

end Lemmata.SparseEquilibria.Exchange
