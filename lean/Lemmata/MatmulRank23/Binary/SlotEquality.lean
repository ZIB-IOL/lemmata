module

public import Lemmata.MatmulRank23.Binary.ArrayData

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {x : Label} {k : ℕ}
    {l : Vec} {r : Axis} {y : Pair} {i j : Fin 22}

theorem table_eq (d : Bool) (hc : ∀ t, table d c t i = table d c t j) : c i = c j := by
  funext l
  obtain ⟨v,rfl⟩ := (axes d).surjective l
  exact hc v

theorem input_eq (hp : u p = 1) (b c : Labels)
    (he : ∀ t, inputs (shortSide d b p) (lost d b u) t i = inputs (shortSide d c p) (lost d c u) t j) :
    b i = c j := by
  funext l
  obtain ⟨⟨t,s⟩,rfl⟩ := (axes d).surjective l
  have hh (r) : coord d b t (p.succAbove r) i = coord d c t (p.succAbove r) j :=
    he (.inl (r,t))
  by_cases hs : s = p
  · subst s
    have hz : lost d b u t i = lost d c u t j := he (.inr t)
    simp only [lost,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hz
    rw [Fin.sum_univ_succAbove _ p,Fin.sum_univ_succAbove (fun x => u x * coord d c t x j) p,
        hp,one_mul,one_mul] at hz
    simp only [hh,add_left_inj] at hz
    exact hz
  · obtain ⟨r,rfl⟩ := Fin.exists_succAbove_eq hs
    exact hh r

theorem input_ne (hp : u p = 1) (d : Bool) (hb : b i ≠ 0) :
    ∃ t, inputs (shortSide d b p) (lost d b u) t i ≠ 0 := by
  by_contra! h
  apply hb
  have he : b i = (0 : Labels) i := by
    apply input_eq (d := d) hp
    intro t
    rw [h]
    cases t with
    | inl t => rfl
    | inr t =>
      change 0 = lost d 0 u t i
      simp [lost,Finset.sum_apply,coord,view]
  exact he

end Lemmata.MatmulRank23.Binary
