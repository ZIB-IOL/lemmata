module

public import Lemmata.TspBounds.TspKit.PrismStore
public import Lemmata.TspBounds.TspKit.PrismHomogeneous

@[expose] public section

namespace Lemmata.TspBounds

/-! Unroll the six local products, apply the fixed sign translation,
and skip empty seed words. -/
namespace Prism.Tensor.Cube
open TspKit Finset
open scoped BigOperators
set_option maxHeartbeats 1300000
def enc (q k : Word) (i : Fin 6) := localCode (q i) (k i) (slot i)
def rowCode (q k : Word) :=
  let v := enc q k
  v 0*v 1*v 2*v 3*v 4*v 5
def place (d : Signs) (k : Word) :=
  let k0:=k 0;let k1:=k 1;let k2:=k 2;let k3:=k 3;let k4:=k 4;let k5:=k 5
  16*(k0 ^^ k1 ^^ d 0).toNat+8*(k0 ^^ k2 ^^ d 1).toNat+
    4*(k3 ^^ k4 ^^ d 2).toNat+2*(k1 ^^ k3 ^^ k5 ^^ d 3).toNat+(k2 ^^ k4 ^^ k5 ^^ d 4).toNat
def run (q : Word) (d : Signs) (p : Mask) :=
  let v := Store.sheet q p
  if v == 0 then 0 else
    sum6 fun k =>
      let z := (v >>> (256*place d k)) % radix
      if z == 0 then 0 else z * rowCode q k
def fast (d : Signs) (p : Mask) := sum6 fun q => run q d p

lemma place_eq (d : Signs) (k : Word) :
    place d k = address (shift (action k) d) := by
  simp [address,shift,action,seat,rowPin,Typical.parity,place]

lemma lookup_place (q k : Word) (d : Signs) (p : Mask) :
    (Store.sheet q p >>> (256*place d k)) % radix = integer q (shift (action k) d) p := by
  rw [← Store.lookup_eq,Store.lookup,Radix.digit,Nat.shiftRight_eq_div_pow,place_eq,radix,pow_mul]

lemma rowCode_eq (q k) : rowCode q k = encode q k := (prod6 (enc q k)).symm

lemma run_eq (q : Word) (d : Signs) (p : Mask) :
    run q d p = ∑ k, integer q (shift (action k) d) p * encode q k := by
  have he (v b : ℕ) : (if v = 0 then 0 else v*b) = v*b := by
    by_cases h : v = 0 <;> simp [h]
  simp only [run,sum6_eq,he,rowCode_eq,beq_iff_eq]
  split
  next h => simp [← lookup_place,h]
  simp only [lookup_place]

theorem fast_eq (d : Signs) (p : Mask) : fast d p = column d p := by
  simp only [fast,sum6_eq,run_eq,column]

end Prism.Tensor.Cube
