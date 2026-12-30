module

public import Lemmata.MatmulRank23.Ternary.PencilTen3
public import Lemmata.MatmulRank23.Ternary.PencilThroughAtom
public import Lemmata.MatmulRank23.Ternary.RulingCells2
public import Lemmata.MatmulRank23.Ternary.SupportReduction
public import Lemmata.MatmulRank23.Ternary.ThreeOnNine3

/-!
# The unrestricted lower bound of 23
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary

open Lemmata.TensorRank

/-- All estimates used in the weight argument hold for an arbitrary
index set with at most 22 elements. -/
theorem support_estimates {I : Type} [Fintype I] (hn : Fintype.card I ≤ 22) : AtCaps I := by
  have hc := Cp.caps hn
  have hm := Cq.middle hc hn
  have ho := Oc.limits hm hn
  have hr := Rt.limits ho hn
  exact Ap.limits hr hn

/-- A trace formula with arbitrary coefficients needs at least 23 terms. -/
theorem Formula.twenty_three {I : Type} [Fintype I] {a b c : I → M F₃}
    (h : Formula a b c) : 23 ≤ Fintype.card I := by
  by_contra! hsmall
  have hn : Fintype.card I ≤ 22 := by omega
  exact (support_estimates hn).no_formula hn h

/-- Every decomposition of the order-three matrix multiplication tensor over
the field of three elements has at least 23 terms. -/
theorem rank_ge_23 : 23 ≤ Tensor.rank (matmulTensor 3) := by
  obtain ⟨a,b,c,h⟩ := (rank_iff_formula _).mp (le_refl _)
  simpa only [Fintype.card_fin] using h.twenty_three

/-- The same bound in coordinates, allowing arbitrary entries in each slot. -/
theorem Decomposes.twenty_three {r : ℕ} {a b c : Fin r → (Fin 3 × Fin 3) → F₃}
    (h : Decomposes 3 r a b c) : 23 ≤ r := by
  simpa only [Fintype.card_fin] using (coordinates_iff.mp h).twenty_three

end Lemmata.MatmulRank23.Ternary
