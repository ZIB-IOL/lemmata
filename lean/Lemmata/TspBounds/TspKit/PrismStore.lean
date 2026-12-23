module

public import Lemmata.TspBounds.TspKit.PrismStoreA
public import Lemmata.TspBounds.TspKit.PrismStoreB
public import Lemmata.TspBounds.TspKit.PrismStoreC
public import Lemmata.TspBounds.TspKit.PrismStoreD
public import Lemmata.TspBounds.TspKit.PrismStoreE
public import Lemmata.TspBounds.TspKit.PrismStoreF
public import Lemmata.TspBounds.TspKit.PrismStoreG
public import Lemmata.TspBounds.TspKit.PrismStoreH

@[expose] public section

namespace Lemmata.TspBounds

/-! Read all seed entries from kernel-verified packed columns. -/
namespace Prism.Tensor.Store
open TspKit
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
def sheet (q : Word) (p : Mask) : ℕ := (if q 0 then (if q 1 then (if q 2 then sheet7 else sheet6) else (if q 2 then sheet5 else sheet4)) else (if q 1 then (if q 2 then sheet3 else sheet2) else (if q 2 then sheet1 else sheet0))) q p

lemma numbered (q : Word) (p : Mask) : packed q p = sheet q p := by
  let i := q 0
  let j := q 1
  let k := q 2
  have he : q = ![i,j,k,q 3,q 4,q 5] := by funext a;fin_cases a <;> rfl
  have hp : p = ![p 0,p 1,p 2] := by funext a;fin_cases a <;> rfl
  conv_lhs => arg 1;rw [he]
  conv_rhs => arg 1;rw [he]
  conv_lhs => arg 2;rw [hp]
  conv_rhs => arg 2;rw [hp]
  generalize i = b₀
  generalize j = b₁
  generalize k = b₂
  cases b₀ <;> cases b₁ <;> cases b₂
  · exact sheet0_eq _ _ _ _ _ _
  · exact sheet1_eq _ _ _ _ _ _
  · exact sheet2_eq _ _ _ _ _ _
  · exact sheet3_eq _ _ _ _ _ _
  · exact sheet4_eq _ _ _ _ _ _
  · exact sheet5_eq _ _ _ _ _ _
  · exact sheet6_eq _ _ _ _ _ _
  · exact sheet7_eq _ _ _ _ _ _

def lookup (q : Word) (d : Signs) (p : Mask) : ℕ :=
  Radix.digit radix (address d) (sheet q p)
theorem lookup_eq (q : Word) (d : Signs) (p : Mask) :
    lookup q d p = integer q d p := by rw [lookup,← numbered,packed_eq]
end Prism.Tensor.Store
