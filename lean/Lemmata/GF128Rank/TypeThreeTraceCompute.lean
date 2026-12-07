module

public import Lemmata.GF128Rank.TypeThreeTrianglesCompute
public import Lemmata.GF128Rank.TraceWordsCompute

@[expose] public section

namespace Lemmata.GF128Rank

def Rank13Triangle.traceExchanged (t : Rank13Triangle) (common : BitVec 7) : Rank13Triangle :=
  ⟨traceExchangeWord common t.edge01,traceExchangeWord common t.edge02,traceExchangeWord common t.edge12⟩

def Rank13Triangle.orderKey (t : Rank13Triangle) : Nat :=
  (t.edge01.toNat * 2^49 + t.edge02.toNat) * 2^49 + t.edge12.toNat

def typeThreeTraceFirst (a : Rank13Anchor) (t : Rank13Triangle) : Bool :=
  if traceCovectorInv a.common == 0 then true
  else t.orderKey ≤ (t.traceExchanged a.common).orderKey

def typeThreeTraceFirstLex (a : Rank13Anchor) (t : Rank13Triangle) : Bool :=
  if traceCovectorInv a.common == 0 then true else
  let p := traceExchangeWord a.common t.edge01
  if t.edge01 == p then
    let q := traceExchangeWord a.common t.edge02
    if t.edge02 == q then t.edge12.toNat ≤ (traceExchangeWord a.common t.edge12).toNat
    else t.edge02.toNat < q.toNat
  else t.edge01.toNat < p.toNat

private theorem lexThree_lt (a b c d e f : Nat)
    (hb : b < 562949953421312) (hc : c < 562949953421312)
    (he : e < 562949953421312) (hf : f < 562949953421312) :
    (a * 316912650057057350374175801344 + b * 562949953421312 + c ≤
      d * 316912650057057350374175801344 + e * 562949953421312 + f) ↔
      (if a = d then if b = e then c ≤ f else b < e else a < d) := by
  split
  · rename_i h
    subst d
    split
    · rename_i h
      subst e
      exact Nat.add_le_add_iff_left
    · omega
  · omega

set_option maxRecDepth 4096 in
@[csimp] theorem typeThreeTraceFirst_lex :
    @typeThreeTraceFirst = @typeThreeTraceFirstLex := by
  funext a t
  unfold typeThreeTraceFirst typeThreeTraceFirstLex
  split
  · rfl
  · dsimp only [Rank13Triangle.traceExchanged, Rank13Triangle.orderKey]
    rename_i h
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, BitVec.toNat_inj.symm]
    apply Iff.trans decide_eq_true_iff
    simp only [Nat.add_mul, Nat.mul_assoc]
    have hb := t.edge02.isLt
    have hc := t.edge12.isLt
    have he := (traceExchangeWord a.common t.edge02).isLt
    have hf := (traceExchangeWord a.common t.edge12).isLt
    rw [lexThree_lt _ _ _ _ _ _ hb hc he hf]
    split <;> (try split) <;> exact decide_eq_true_iff.symm

end Lemmata.GF128Rank
