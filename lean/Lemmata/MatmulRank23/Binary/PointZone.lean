module

public import Lemmata.MatmulRank23.Binary.ColumnWidth
public import Lemmata.MatmulRank23.Binary.Thirteen

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Code Finset Module

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions} {x : Label}

def zone {I : Type} [Fintype I] (m : PlaneRows F₂ I) (x : Label) : Finset I :=
  univ.filter (fun j => label m j = 0 ∨ label m j = x)

@[simp] theorem mem_zone {I : Type} [Fintype I] {m : PlaneRows F₂ I} {j : I} :
    j ∈ zone m x ↔ label m j = 0 ∨ label m j = x := by simp [zone]

theorem zone_compl (a : Labels) (d : Bool) (u : Vec) (p : Axis) (x : Label) :
    let m := projected d a u p
    let o := exterior d a u p
    (zone m x)ᶜ = ((fiber (fun r => onSet (m r) o) x)ᶜ).image Subtype.val := by
  intro m o
  have hh (j) : j ∈ o ↔ label m j ≠ 0 := by
    simp only [o,exterior,mem_filter,mem_univ,true_and,ne_eq,funext_iff,label,m,Pi.zero_apply,not_forall]
  ext j
  simp only [mem_compl,mem_zone,not_or,mem_image,mem_fiber]
  constructor
  · intro h
    exact ⟨⟨j,(hh j).mpr h.1⟩,h.2,rfl⟩
  · rintro ⟨l,hl,rfl⟩
    exact ⟨(hh l).mp l.property,hl⟩

namespace Oriented

variable (h : Oriented d a b c) (hp : u p = 1)
include h hp

theorem zone_cost (hx : x ≠ 0) :
    let z := zone (projected d a u p) x
    z.card + width (rows (lost d b u)) zᶜ ≤ 8 ∧ z.card ≤ 7 := by
  intro z
  have hh := h.point hp x hx
  dsimp only at hh
  rw [← zone_compl,compl_compl] at hh
  exact hh

theorem two_cost {r : ℕ} (ha : BlockFloor a 4 r)
    (hs : width (plane (projected d a u p)) s ≤ 2) : s.card + r ≤ 22 := by
  have hu : u ≠ 0 := fun he => one_ne_zero (hp.symm.trans (congrFun he p))
  let B := block d (lineMap d u u)
  have he := testing_dim a s B
  unfold B at he
  rw [h.plane_testing hp hu] at he
  have hd := block_dim d (lineMap d u u)
  have hr := line_rank d hu hu
  rw [hr] at hd
  have hh := ha d _ hr (B ⊓ K a s) inf_le_left (by unfold B; unfold width at hs; omega)
  exact (Nat.add_le_add_right (card_le_card ((subset_silent a s).trans
    (silent_anti (show B ⊓ K a s ≤ K a s from inf_le_right)))) _).trans hh

end Oriented
end Lemmata.MatmulRank23.Binary
