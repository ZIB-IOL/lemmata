module

public import Lemmata.MatmulRank23.Ternary.FiveContradiction4
public import Lemmata.MatmulRank23.Ternary.Injective
public import Lemmata.MatmulRank23.Ternary.SevenExterior5

/-!
# From support estimates to a lower bound for all formulas
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary

open Lemmata.TensorRank

variable {I : Type} [Fintype I]

/-- A disjoint pair gives a pinned atom. In the absence of a disjoint pair,
any atom can be oriented so as to give the same obstruction. -/
theorem AtCaps.no_atom (hc : AtCaps I) (hn : Fintype.card I ≤ 22)
    {a b c : I → M F₃} (hf : Formula a b c) : ¬ Attains a 3 := by
  have hp := hc.no_pin hn
  have hd : ¬ Residual.DisjointPair I := fun h => hp (Ds.meeting hc hn h)
  rintro ⟨X,hx,hw⟩
  obtain ⟨d,e,f,Z,he,hz,hw,i,hi,hu⟩ := Residual.select hd hf.cycle hx hw
  exact hp ⟨d,e,f,Z,i,he,hz,hw,hi,fun Y hy hv h =>
    hd ⟨_,_,_,_,_,he.cycle.cycle,hz,hw,hy,hv,h.symm⟩,hu⟩

/-- Exclude a short formula by ruling out weights three, five and seven. -/
theorem AtCaps.no_formula (hc : AtCaps I) (hn : Fintype.card I ≤ 22)
    {a b c : I → M F₃} (hf : Formula a b c) : False := by
  refine hf.impossible_of_weight_bounds hn (fun _ _ _ h _ hx => hc.dyad h hn hx)
    (fun _ _ _ h => hc.no_atom hn h) ?_ ?_
  · rintro hu d e f h ⟨X,hx,hw⟩
    exact hu.no_five hc h.cycle hn hx hw
  · rintro hu d e f h ⟨X,_,hw⟩
    exact hu.exclude_seven h hn X hw

theorem rank_ge_23_of_caps (hc : AtCaps (Fin 22)) :
    23 ≤ Tensor.rank (matmulTensor 3) := by
  rw [← not_lt, Nat.lt_succ_iff, rank_iff_formula]
  rintro ⟨a,b,c,hf⟩
  exact hc.no_formula (by simp) hf

end Lemmata.MatmulRank23.Ternary
