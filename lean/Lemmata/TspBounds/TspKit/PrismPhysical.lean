module

public import Lemmata.TspBounds.TspKit.PrismSeed

@[expose] public section

namespace Lemmata.TspBounds

/-! The two free internal physical bits are the first bits of
positions 01 and 23. Solve rows 0,1,3,4 in this order. -/
noncomputable section
namespace Prism.Tensor
open Real Finset TspCount LocalTest
open scoped BigOperators
open Typical (Bits spin)
open Weave (Color)
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

def complete (q X : Word) : Short := fun i => (X i,X i ^^ !(q i))
def takeFirst (s : Short) : Word := fun i => (s i).1
def free (X : Word) : Bits := (X 0,X 3)
def build (q : Word) (p : Mask) (c : Bits) : Word :=
  let r := c.1
  let g := c.2
  let x := p 0 ^^ r
  let y := p 1 ^^ (r ^^ !(q 0))
  let z := (x ^^ !(q 1)) ^^ (g ^^ !(q 3))
  let b := ((y ^^ !(q 2)) ^^ (z ^^ !(q 5))) ^^ !(q 4)
  ![r,x,y,g,b,z]
def insideBits (q : Word) (p : Mask) (c : Bits) := complete q (build q p c)
def passes (q : Word) (p : Mask) (c : Bits) : Bool :=
  (p 2 ^^ c.2 ^^ build q p c 4) == false

lemma agrees (q j : Bool) (x : Bits) :
    TspWeighted.valid (read (bit q j) x) ↔ x.2 = (x.1 ^^ !q) := by
  revert q j x
  decide +kernel

lemma weight_ne (q j : Word) (p : Mask) (s : Short)
    (h : weightAt (center q j) (reading q j) (face clear p) s ≠ 0) :
    complete q (takeFirst s) = s := by
  funext i
  have hh : TspWeighted.valid (read (bit (q i) (j i)) (s i)) := by
    by_contra ht
    apply h
    refine prod_eq_zero (mem_univ i) ?_
    simp only [weight,reading,ht,ite_false]
  exact Prod.ext rfl ((agrees _ _ _).mp hh).symm

lemma row_eq (q X : Word) (p : Mask) :
    accepts (complete q X) (face clear p) ↔
      ((p 0 ^^ X 0 ^^ X 1) = false) ∧
      ((p 1 ^^ (X 0 ^^ !(q 0)) ^^ X 2) = false) ∧
      ((p 2 ^^ X 3 ^^ X 4) = false) ∧
      (((X 1 ^^ !(q 1)) ^^ (X 3 ^^ !(q 3)) ^^ X 5) = false) ∧
      (((X 2 ^^ !(q 2)) ^^ (X 4 ^^ !(q 4)) ^^ (X 5 ^^ !(q 5))) = false) := by
  rw [accepts,Fin.forall_fin_succ,Fin.forall_fin_succ,Fin.forall_fin_succ,
    Fin.forall_fin_succ,Fin.forall_fin_succ]
  simp only [Fin.forall_fin_zero,and_true]
  rfl

lemma last_bit (u v w z : Bool) :
    ((u ^^ (v ^^ w) ^^ z) = false) ↔ v = (u ^^ z ^^ w) := by
  revert u v w z; decide +kernel

lemma recover_bits (q X : Word) (p : Mask) (h : accepts (complete q X) (face clear p)) :
    build q p (free X) = X := by
  rw [row_eq] at h
  obtain ⟨hx,hy,_,hz,hb⟩ := h
  rw [last_bit] at hb
  have he (u v : Bool) : ((u ^^ v) = false) → u = v := by
    revert u v;decide +kernel
  unfold build free
  dsimp only
  rw [he _ _ hx,he _ _ hy,he _ _ hz,← hb]
  funext i;fin_cases i <;> rfl

lemma matching (q : Word) (p : Mask) (c : Bits) :
    accepts (insideBits q p c) (face clear p) ↔ passes q p c = true := by
  rw [insideBits,row_eq,last_bit _ (build q p c 4) _ _]
  simp [passes,build]

end Prism.Tensor
