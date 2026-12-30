module

public import Lemmata.MatmulRank23.Binary.Parameter
public import Lemmata.MatmulRank23.Binary.Partition
public import Lemmata.MatmulRank23.Binary.Restriction

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Finset Module

noncomputable def minor (x y : Label) (t : Ext) (p : Axis) (i : Fin 2) :=
  sample x t p * sample y t (p.succAbove i) + sample x t (p.succAbove i) * sample y t p

noncomputable def visible (x : Label) (t : Ext) (p : Axis) : Finset Label := by
  classical
  exact univ.filter (fun y => ∃ i, minor x y t p i ≠ 0)

@[simp] theorem mem_visible {x y : Label} {t : Ext} {p : Axis} :
    y ∈ visible x t p ↔ ∃ i, minor x y t p i ≠ 0 := by classical simp [visible]

theorem invisible (x : Label) (t : Ext) (p : Axis) : x ∉ visible x t p := by
  simp only [mem_visible,not_exists,not_not,minor]
  intro i
  rw [mul_comm, CharTwo.add_self_eq_zero]

variable {I A : Type} [Fintype I]

omit [Fintype I] in
theorem puncture_dim [Fintype A] (q : A → I → F₂) (s : Finset I) :
    finrank Ext (puncture (rows (extend ∘ q)) s) = width (rows q) s := by
  rw [width,puncture_rows,puncture_rows,← extend_dim]
  rfl

theorem Binary.visible_cost [Fintype A] {a b : PlaneRows F₂ I} {n : Axis × Axis → I → F₂}
    {q : A → I → F₂} (h : Binary a b n q) {t : Ext} (ht : Regular t) (x : Label)
    (p : Axis) (hp : sample x t p ≠ 0) :
    let s := Binary.region a (visible x t p)
    width (rows n) s + 5 + width (rows q) s ≤ s.card := by
  intro s
  let l := sample x t
  let dl := fun i => inc (x 1 i)
  let a' := fun r => extend ∘ a r
  let m := testRows p l (moving a' t)
  let dm := diffRows p l dl (moving a' t) (a' 1)
  have he (i j) : m i j = (sample x t p)⁻¹ * minor x (label a j) t p i := rfl
  have hz (j : I) (hj : j ∉ s) (i) : minor x (label a j) t p i = 0 := by
    by_contra hh
    exact hj (mem_region.mpr (mem_visible.mpr ⟨i,hh⟩))
  have hm (i j) (hj : j ∉ s) : m i j = 0 := by rw [he,hz j hj,mul_zero]
  have hd (i j) (hj : j ∉ s) : dm i j = 0 := by
    have hc := ht.cross (x := x) (y := label a j) (p := p) (i := p.succAbove i) (hz j hj i)
    rw [add_add_add_comm] at hc
    exact (congrArg ((sample x t p)⁻¹ * ·) hc).trans (mul_zero _)
  have hs : Covers (restrict Ext s ∘ m) := by
    intro j
    obtain ⟨i,hi⟩ := mem_visible.mp (mem_region.mp j.property)
    refine ⟨i,?_⟩
    change m i j.val ≠ 0
    rw [he]
    exact mul_ne_zero (inv_ne_zero hp) hi
  have hh := ((h.full.projected t p l dl hp).on_set s hm hd).cost hs
  rw [← puncture_dim, ← puncture_dim, ← Fintype.card_coe]
  rw [puncture_rows]
  exact hh

end Lemmata.MatmulRank23.Binary.Code
