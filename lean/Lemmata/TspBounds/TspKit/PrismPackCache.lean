module

public import Lemmata.TspBounds.TspKit.PrismPackedScore

@[expose] public section

namespace Lemmata.TspBounds

/-! Conversion from the sign-indexed table of verified fields
to the lexicographic input of the packed evaluator. -/
namespace Prism.Tensor.Pack
open TspKit Finset Radix
open scoped BigOperators
set_option maxHeartbeats 1300000
def lexPos (s : Powers) := 243*(s 0).val+81*(s 1).val+27*(s 2).val+9*(s 3).val+
  3*(s 4).val+(s 5).val
def rowBits (s : Powers) :=
  both fun i => both fun j => both fun k => both fun l => both fun m =>
    let d : Signs := ![i,j,k,l,m]
    Nat.shiftLeft (extract (initial d) s) (128*address d)
def assembled :=
  sumP fun s => Nat.shiftLeft (rowBits s) (4096*lexPos s)

lemma idx_lex (s d) : idx 6 (s,d) = address d + 32*lexPos s := by
  simp only [idx,Fin.tail,size,lexPos]
  ring!
lemma rowBits_eq (s) :
    rowBits s = ∑ d, extract (initial d) s * radix^address d := by
  have he (d) : extract (initial d) s * radix^address d =
      Nat.shiftLeft (extract (initial d) s) (128*address d) :=
    (show _ = extract (initial d) s * 2^(128*address d) by rw [pow_mul];rfl).trans
      (Nat.shiftLeft_eq _ _).symm
  rw [← Equiv.sum_comp signs]
  simp only [he,rowBits,both,Fintype.sum_prod_type,Fintype.sum_bool]
  rfl
lemma assembled_eq : assembled = pack (seed initial) := by
  rw [assembled,sumP_eq,pack,collect,Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  change rowBits s <<< (4096*lexPos s) = _
  rw [Nat.shiftLeft_eq,rowBits_eq,sum_mul]
  refine sum_congr rfl fun d _ => ?_
  rw [idx_lex,seed,pow_add,radix,← pow_mul 2 128 (32*lexPos s),← mul_assoc,
    ← mul_assoc (128:ℕ)]
  rfl

end Prism.Tensor.Pack
