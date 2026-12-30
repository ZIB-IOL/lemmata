module

public import Lemmata.MatmulRank23.Binary.GridBranches

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

/-- The nonzero cells consist of invertibles and three column directions. -/
inductive Kind where
  | unit | first | second | both
  deriving DecidableEq

def kind (x : Cell) : Kind :=
  if x 1 = 0 then .first else if x 0 = 0 then .second
    else if x 0 = x 1 then .both else .unit

def detPair (v w : Pair) : F₂ := v 0 * w 1 + v 1 * w 0

def aligned (x y : Cell) : Prop :=
  detPair (x 0) (y 0) = 0 ∧ detPair (x 0) (y 1) + detPair (x 1) (y 0) = 0 ∧ detPair (x 1) (y 1) = 0

theorem detPair_zero (v w : Pair) (hv : v ≠ 0) (hw : w ≠ 0) (he : detPair v w = 0) :
    v = w := by
  revert he hw hv v w
  decide

theorem aligned_unit {x y : Cell} (ha : aligned x y) (hx : kind x = .unit) (hy : y ≠ 0) :
    x = y := by
  have hn : x 0 ≠ 0 ∧ x 1 ≠ 0 ∧ x 0 ≠ x 1 := by unfold kind at hx; split_ifs at hx ; simp_all
  have h0 := fun h => detPair_zero _ _ hn.1 h ha.1
  have h1 := fun h => detPair_zero _ _ hn.2.1 h ha.2.2
  have hz := ha.2.1
  by_cases ha' : y 0 = 0
  · have hh : y 1 ≠ 0 := fun h => hy (by funext i; fin_cases i <;> assumption)
    rw [ha',show detPair (x 1) 0 = 0 by simp [detPair],add_zero] at hz
    exact absurd ((detPair_zero _ _ hn.1 hh hz).trans (h1 hh).symm) hn.2.2
  by_cases hb' : y 1 = 0
  · rw [hb',show detPair (x 0) 0 = 0 by simp [detPair],zero_add] at hz
    exact absurd ((h0 ha').trans (detPair_zero _ _ hn.2.1 ha' hz).symm) hn.2.2
  funext i
  fin_cases i
  · exact h0 ha'
  · exact h1 hb'

theorem aligned_kind {x y : Cell} (ha : aligned x y) (hx : x ≠ 0) (hy : y ≠ 0)
    (hk : kind x = kind y) : x = y := by
  by_cases hu : kind x = .unit
  · exact aligned_unit ha hu hy
  have hn (z : Cell) (h : z ≠ 0) : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
    by_contra! hh
    exact h (by funext i; fin_cases i; exact hh.1; exact hh.2)
  have := hn x hx
  have := hn y hy
  have h0 := fun h h' => detPair_zero _ _ h h' ha.1
  have h1 := fun h h' => detPair_zero _ _ h h' ha.2.2
  unfold kind at hk hu
  rw [funext_iff,Fin.forall_fin_two]
  grind

end Lemmata.MatmulRank23.Binary.Code
