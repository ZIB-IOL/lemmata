module

public import Lemmata.MatmulRank23.Binary.Thirteen

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Code Finset Module

variable {a b c : Labels} {d : Bool} {u v : Vec} {p : Axis} {s : Positions} {i : Fin 22}

structure Padded (i : Fin 22) (a b c : Labels) : Prop where
  scheme : Decomposes 3 22 a b c
  first : a i = 0
  second : b i = 0
  third : c i = 0

theorem Padded.rotate (h : Padded i a b c) : Padded i b c a :=
  ⟨h.scheme.rotate,h.second,h.third,h.first⟩

theorem zero_silent (hz : b i = 0) (T : Space) : i ∈ silent b T :=
  mem_silent.mpr fun x _ => by simp [hz,eval]

theorem zero_inactive (hz : b i = 0) (x : Test) : i ∉ active b x := fun h => (mem_filter.mp h).2 (by simp [hz,eval])

theorem zero_insert (hz : b i = 0) (s : Positions) : K b (insert i s) = K b s := by
  ext x
  rw [mem_K,mem_K]
  simp [hz,eval]

theorem zero_rank (hz : b i = 0) (s : Positions) :
    (rowsOn b (insert i s)).rank = (rowsOn b s).rank := by
  have hh := K_dim b (insert i s)
  rw [zero_insert hz] at hh
  have := K_dim b s
  omega

theorem PencilBound.pad {m : ℕ} (h : PencilBound b m) (hu : u ≠ 0) (hz : b i = 0)
    (hi : i ∉ s) (hs : width (rows (lost d b u)) s ≤ 1) :
    s.card + m + 1 ≤ 22 := by
  have hh := line_width d b hu (insert i s)
  rw [zero_insert hz] at hh
  have := line_width d b hu s
  have hc := h.shortening (d := d) (s := insert i s) hu (by omega)
  rw [card_insert_of_notMem hi] at hc
  omega

theorem Oriented.four_pad (h : Oriented d a b c) (hp : u p = 1) (hv : v ≠ 0)
    (hc : finrank F₂ ((block d (lineMap d u v)).map (testing a s)) ≤ 1)
    (hb : PencilBound b 7) (hz : b i = 0) (hi : i ∈ s) :
    s.card ≤ 6 := by
  by_contra! hlt
  obtain ⟨l,hl,hl'⟩ : ∃ l ∈ s, l ∈ exterior d a u p := by
    by_contra! hn
    have hs : s ⊆ (exterior d a u p)ᶜ := fun j hj => mem_compl.mpr (hn j hj)
    have := (card_le_card hs).trans (h.delete hp).2
    omega
  let x := label (projected d a u p) l
  have hx : x ≠ 0 := by
    obtain ⟨r,j,hj⟩ := (mem_filter.mp hl').2
    exact fun he => hj (congrFun (congrFun he r) j)
  let t := (fiber (fun r => onSet (projected d a u p r) (exterior d a u p)) x)ᶜ
  let o := t.image Subtype.val
  have hs : s ⊆ oᶜ := by
    intro j hj
    apply mem_compl.mpr
    intro hj'
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj'
    exact mem_compl.mp hk (mem_fiber.mpr (projected_same hv hp hc hj hl k.property hl'))
  have hh : oᶜ.card + width (rows (lost d b u)) o ≤ 8 := (h.point hp x hx).1
  have he : oᶜ.card ≤ 7 := (h.point hp x hx).2
  have := card_le_card hs
  have hu : u ≠ 0 := fun he => one_ne_zero (hp.symm.trans (congrFun he p))
  have := hb.pad (d := d) hu hz (mem_compl.mp (hs hi)) (by omega)
  have := card_compl_add_card o
  rw [Fintype.card_fin] at this
  omega

end Lemmata.MatmulRank23.Binary
