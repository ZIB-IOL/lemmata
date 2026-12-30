module

public import Lemmata.MatmulRank23.Binary.RulingCut
public import Lemmata.MatmulRank23.Binary.Delete

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Code Finset

def coord (d : Bool) (a : Labels) (i j : Axis) : Word :=
  fun l => view d (a l) i j

def table (d : Bool) (a : Labels) (p : Axis × Axis) : Word := coord d a p.1 p.2

/-- Order the labels as the current slot, the preceding slot and the
following slot. Reversing the cycle also transposes each label. -/
def Oriented (d : Bool) (a b c : Labels) : Prop :=
  ∀ r s i j p, (coord d a r i * coord d b j s) ⬝ᵥ table d c p =
    if r = s ∧ (i,j) = p then 1 else 0

variable {a b c : Labels}

theorem Decomposes.orient (h : Decomposes 3 22 a b c) : Oriented true a c b := by
  intro r s i j p
  change (∑ l, a l (r,i) * c l (j,s) * b l p) = _
  rw [show (∑ l, a l (r,i) * c l (j,s) * b l p) = ∑ l, a l (r,i) * b l p * c l (j,s) by
    exact sum_congr rfl fun _ _ => mul_right_comm _ _ _, h]
  apply if_congr _ rfl rfl
  simp only [Prod.ext_iff,eq_comm]
  tauto

theorem Decomposes.backward (h : Decomposes 3 22 a b c) : Oriented false a b c := by
  intro r s i j p
  change (∑ l, a l (i,r) * b l (s,j) * c l (p.2,p.1)) = _
  rw [h]
  simp [Prod.ext_iff,eq_comm,and_comm]

def lost (d : Bool) (b : Labels) (u : Vec) (j : Axis) : Word :=
  ∑ r, u r • coord d b j r

def projected (d : Bool) (a : Labels) (u : Vec) (p : Axis) : PlaneRows F₂ (Fin 22) :=
  fun r i => coord d a (p.succAbove r) i + u (p.succAbove r) • coord d a p i

def exterior (d : Bool) (a : Labels) (u : Vec) (p : Axis) : Positions :=
  univ.filter (fun j => ∃ r i, projected d a u p r i j ≠ 0)

variable {d : Bool} (h : Oriented d a b c) {u : Vec} {p : Axis} (hp : u p = 1)
include h hp

omit hp in
theorem Oriented.lost_pair (r i j k) :
    (coord d a r i * lost d b u j) ⬝ᵥ table d c k = if (i,j) = k then u r else 0 := by
  simp [lost, Finset.mul_sum, sum_dotProduct, smul_dotProduct, h _ _ _ _ _,ite_and]

theorem Oriented.pivot : Pivot (coord d a p) (lost d b u) (table d c) := by
  intro i j k
  rw [h.lost_pair,hp]

end Lemmata.MatmulRank23.Binary
