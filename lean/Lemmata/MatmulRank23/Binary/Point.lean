module

public import Lemmata.MatmulRank23.Binary.Testing

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Code Finset Module

variable {a b c : Labels} {s : Positions} {d : Bool} {p : Axis} {u v : Vec}

theorem projected_same (hv : v ≠ 0) (hp : u p = 1)
    (hc : finrank F₂ ((block d (lineMap d u v)).map (testing a s)) ≤ 1)
    {j l : Fin 22} (hj : j ∈ s) (hl : l ∈ s) (hj' : j ∈ exterior d a u p)
    (hl' : l ∈ exterior d a u p) :
    label (projected d a u p) j = label (projected d a u p) l := by
  let C := (block d (lineMap d u v)).map (testing a s)
  have hm (r i) : testing a s (planeTest d u p r i) ∈ C :=
    ⟨_,plane_mem hv hp r i,rfl⟩
  have hn (k : Fin 22) (hk : k ∈ s) (hk' : k ∈ exterior d a u p) :
      ∃ w ∈ C, w ⟨k,hk⟩ ≠ 0 := by
    obtain ⟨r,i,hi⟩ := (mem_filter.mp hk').2
    exact ⟨_,hm r i,by rw [← plane_eval] at hi; exact hi⟩
  funext r i
  have hh := constant_entry (C := C) hc (hn j hj hj') (hn l hl hl') (hm r i)
  change eval (a j) (planeTest d u p r i) = eval (a l) (planeTest d u p r i) at hh
  rw [plane_eval,plane_eval] at hh
  exact hh

theorem Oriented.point (h : Oriented d a b c) (hp : u p = 1) (x : Label) (hx : x ≠ 0) :
    let t := (fiber (fun r => onSet (projected d a u p r) (exterior d a u p)) x)ᶜ
    let o := t.image Subtype.val
    oᶜ.card + width (rows (lost d b u)) o ≤ 8 ∧ oᶜ.card ≤ 7 := by
  intro t o
  have hh := (h.quotient hp).hyperplane hx
  simp only [rows_onSet] at hh
  have hu : 14 + width (rows (lost d b u)) o ≤ t.card :=
    (Nat.add_le_add_left (width_image _ _ _) _).trans hh
  have he : o.card = t.card := card_image_of_injective t Subtype.val_injective
  have hc := card_compl_add_card o
  rw [Fintype.card_fin] at hc
  have := (h.pivot hp).varying o
  omega

theorem Oriented.four (h : Oriented d a b c) (hp : u p = 1) (hv : v ≠ 0)
    (hc : finrank F₂ ((block d (lineMap d u v)).map (testing a s)) ≤ 1) :
    s.card ≤ 7 := by
  by_cases he : ∃ l ∈ s, l ∈ exterior d a u p
  · obtain ⟨l,hl,hl'⟩ := he
    let x := label (projected d a u p) l
    have hx : x ≠ 0 := by
      obtain ⟨r,i,hi⟩ := (mem_filter.mp hl').2
      exact fun he => hi (congrFun (congrFun he r) i)
    refine le_trans (card_le_card ?_) (h.point hp x hx).2
    intro j hj
    apply mem_compl.mpr
    intro hj'
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj'
    exact mem_compl.mp hk (mem_fiber.mpr (projected_same hv hp hc hj hl k.property hl'))
  · have hs : s ⊆ (exterior d a u p)ᶜ := fun j hj =>
      mem_compl.mpr fun hj' => he ⟨j,hj,hj'⟩
    exact (card_le_card hs).trans ((h.delete hp).2.trans (by decide))

theorem Decomposes.initial_four (h : Decomposes 3 22 a b c) : Capacity a 4 7 := by
  intro d x hx s hs hr
  have hc := testing_small hx hs hr
  obtain ⟨u,v,p,hp,hv,he⟩ := block_line d hx
  rw [he] at hc
  cases d
  · exact h.backward.four hp hv hc
  · exact h.orient.four hp hv hc

end Lemmata.MatmulRank23.Binary
