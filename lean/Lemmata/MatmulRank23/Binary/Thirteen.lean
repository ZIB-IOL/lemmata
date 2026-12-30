module

public import Lemmata.MatmulRank23.Binary.Twelve

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Code Finset Module

variable {a b c : Labels} {d : Bool} {u v : Vec} {p : Axis} {s : Positions} {T : Space}

def BlockFloor (a : Labels) (k m : ℕ) : Prop :=
  ∀ (d : Bool) (x : Test), rk x = 1 → ∀ T : Space, T ≤ block d x → k ≤ dim T →
    (silent a T).card + m ≤ 22

theorem BlockFloor.capacity {k m j n : ℕ} (h : BlockFloor a k m)
    (hj : j + k ≤ 9) (hn : 22 ≤ m + n) : Capacity a j n := by
  intro d x hx s hs hr
  have := K_dim a s
  have := h d x hx _ hs (by omega)
  have := card_le_card (subset_silent a s)
  omega

namespace Oriented

variable (h : Oriented d a b c) (hp : u p = 1) (hv : v ≠ 0) (ht : T ≤ block d (lineMap d u v))

include h hp hv ht

theorem block_support :
    width (plane (projected d a u p)) (silent a T) + dim T ≤ 6 ∧
    Covered (plane (projected d a u p)) (silent a T)ᶜ := by
  constructor
  · have hh := testing_dim a (silent a T) (block d (lineMap d u v))
    rw [h.plane_testing hp hv] at hh
    have hu : u ≠ 0 := fun he => one_ne_zero (hp.symm.trans (congrFun he p))
    have hd := block_dim d (lineMap d u v)
    rw [line_rank d hu hv] at hd
    have hl : dim T ≤ dim (block d (lineMap d u v) ⊓ K a (silent a T)) :=
      Submodule.finrank_mono (le_inf ht (silent_le_K a T))
    unfold width
    omega
  · intro j hj
    have hn := mem_compl.mp hj
    rw [mem_silent] at hn
    push Not at hn
    obtain ⟨x,hx,hne⟩ := hn
    refine ⟨encode a x,?_,hne⟩
    rw [compl_compl,mem_shorten,← h.plane_code hp hv]
    exact ⟨⟨x,ht hx,rfl⟩,fun i hi => mem_silent.mp hi _ hx⟩

theorem thirteen (hb : PhysicalBound b 10) (hc : PhysicalBound c 10) (hd : 4 ≤ dim T) :
    (silent a T).card + 13 ≤ 22 := by
  obtain ⟨hw,hcov⟩ := h.block_support hp hv ht
  let s := (silent a T)ᶜ
  have he : s.card + (silent a T).card = 22 :=
    (card_compl_add_card _).trans (Fintype.card_fin _)
  have hs : width (plane (projected d a u p)) sᶜ ≤ 2 := by
    rw [show sᶜ = silent a T from compl_compl _]
    omega
  by_contra! hlt
  have hu : u ≠ 0 := fun he => one_ne_zero (hp.symm.trans (congrFun he p))
  have hl : 11 ≤ s.card := by
    by_contra! hn
    have := (h.slice hp).small_four hs (by omega)
    omega
  have hq := hb.lost_positive d hu (s := s) (by omega)
  obtain ⟨_,l,hl',hh⟩ := (h.slice hp).twelve hs hcov (by omega) hq
  have := hc.column_bound hl' hh
  omega

end Oriented

theorem Decomposes.block_thirteen (h : Decomposes 3 22 a b c) : BlockFloor a 4 13 := by
  intro d x hx T ht hd
  obtain ⟨u,v,p,hp,hv,he⟩ := block_line d hx
  rw [he] at ht
  cases d
  · exact h.backward.thirteen hp hv ht h.rotate.physical_ten h.rotate.rotate.physical_ten hd
  · exact h.orient.thirteen hp hv ht h.rotate.rotate.physical_ten h.rotate.physical_ten hd

theorem Decomposes.initial_five (h : Decomposes 3 22 a b c) : Capacity a 5 9 :=
  h.block_thirteen.capacity (by decide) (by decide)

end Lemmata.MatmulRank23.Binary
