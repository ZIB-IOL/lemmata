module

public import Lemmata.MatmulRank23.Binary.Passive
public import Lemmata.MatmulRank23.Binary.Twelve
public import Lemmata.MatmulRank23.Binary.SeparationRows

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

def liftPair (u : Vec) (p : Axis) (z : Pair) : Vec :=
  Fin.insertNth (α := fun _ => F₂) p (∑ r, z r * u (p.succAbove r)) z

theorem liftPair_ne (u : Vec) (p : Axis) {z : Pair} (hz : z ≠ 0) : liftPair u p z ≠ 0 := by
  intro he
  apply hz
  funext r
  simpa [liftPair] using congrFun he (p.succAbove r)

theorem lost_project (d : Bool) (a : Labels) (u : Vec) (p : Axis) (z : Pair) (j i) :
    lost (!d) a (liftPair u p z) j i = z ⬝ᵥ (fun r => projected d a u p r j i) := by
  have he (r) : coord (!d) a j r = coord d a r j := by cases d <;> rfl
  rw [lost,Fin.sum_univ_succAbove _ p]
  simp [he,liftPair,projected,dotProduct]
  ring

theorem grid_vanish (l : Vec) (p : Axis) (y : Pair) (w : Label)
    (he : sideMap p y w = 0)
    (hg : ∀ a, normalPair y ⬝ᵥ (fun r => gridMap l p w r a) = 0) :
    ∀ j, normalPair y ⬝ᵥ (fun r => w r j) = 0 := by
  have hp : normalPair y ⬝ᵥ (fun r => w r p) = 0 := by
    simpa [normalPair,dotProduct,sideMap,detPair,add_comm] using he
  intro j
  by_cases hj : j = p
  · subst j; exact hp
  obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hj
  have hh : normalPair y ⬝ᵥ (fun r => w r (p.succAbove i)) +
      l (p.succAbove i) * (normalPair y ⬝ᵥ (fun r => w r p)) = 0 := by
    rw [← hg i]
    simp [gridMap,dotProduct]
    ring
  simpa [hp] using hh

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {x : Label} {k : ℕ}
    {l : Vec} {r : Axis} {y : Pair} (h : Optimal d a b c u p x k l r y) (hs : Stage k)
include h hs

theorem Optimal.extra_zeros :
    let m := projected d a u p
    ∀ s : Finset ↥((zone m x)ᶜ), (∀ i ∈ s, remSide m x r y i = 0 ∧
      ∀ a, normalPair y ⬝ᵥ (fun t => remGrid m x l r t a i) = 0) →
      s.card ≤ 3 := by
  intro m s he
  let z := zone m x
  have hd : Disjoint z (s.image Subtype.val) := by
    apply disjoint_left.mpr
    intro i hi hh
    obtain ⟨j,_,rfl⟩ := mem_image.mp hh
    exact mem_compl.mp j.property hi
  have hh : (z ∪ s.image Subtype.val).card ≤ 11-k := by
    apply (h.cut.scheme.global hs.physical).column_bound (d := d)
      (liftPair_ne u p (normalPair_ne y h.axis.nonzero))
    intro j i hi
    rw [column_lost,lost_project]
    apply grid_vanish l r y (label m i)
    · rcases mem_union.mp hi with hi|hi
      · exact ((h.axis.zone _).mp hi).2
      · obtain ⟨i,hii,rfl⟩ := mem_image.mp hi
        exact (he i hii).1
    · rcases mem_union.mp hi with hi|hi
      · have hv : gridMap l r (label m i) = 0 := ((h.axis.zone _).mp hi).1
        simp [hv,dotProduct]
      · obtain ⟨i,hii,rfl⟩ := mem_image.mp hi
        exact (he i hii).2
  rw [card_union_of_disjoint hd,card_image_of_injective _ Subtype.val_injective] at hh
  have hz : z.card + k = 8 := h.cut.size hs
  omega

theorem Optimal.occupied_card :
    let m := projected d a u p
    let o := (zone m x)ᶜ
    3 + 2*k ≤ (occupied (baseCode (remGrid m x l r) (planeOn (shortSide d b p) o)
      (onSet (table d c) o))).card := by
  intro m o
  have hl : l ≠ 0 := fun hh => one_ne_zero (h.axis.pivot.symm.trans (congrFun hh r))
  have hh := (h.cut.scheme.cycle.global hs.physical).activeOn_card (d := !d) hl o
  rw [← (h.cut.scheme.slice h.cut.pivot).column_base h.axis]
  refine le_trans ?_ (card_le_card (s := activeOn (lost (!d) c l) o) ?_)
  · have hc : o.card + (zone m x).card = 22 :=
      (card_compl_add_card _).trans (Fintype.card_fin _)
    have hz : (zone m x).card + k = 8 := h.cut.size hs
    have := hs.range
    omega
  · intro j hj
    obtain ⟨i,hi⟩ := (mem_filter.mp hj).2
    exact mem_occupied.mpr ⟨_,row_mem _ i,by rwa [onSet,Function.comp_apply,column_lost]⟩

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

theorem Code.Slice.side_top {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} {x : Label}
    {l : Vec} {p : Axis} {y : Pair} (h : Slice a b n q) (ha : DyadAxis x l p y) :
    let o := (zone a x)ᶜ
    ∀ r j v, (remSide a x p y * planeOn b o r j) ⬝ᵥ onSet n o (dropIndex p v) = 0 := by
  intro o r j v
  have hh (i) (hi : i ∉ o) : side a p y i = 0 :=
    ((ha.zone i).mp (not_not.mp (mt mem_compl.mpr hi))).2
  rw [remSide,planeOn,onSet,onSet,Function.comp_apply,Function.comp_apply,restricted_triple hh,
    h.side_pair]
  simp [dropIndex,(Fin.succAbove_ne p v.1).symm]

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {x : Label}
    {l : Vec} {r : Axis} {y : Pair} (h : Optimal d a b c u p x 2 l r y) (hs : Stage 2)
include hs

include h in
theorem Optimal.no_two : False := by
  have ha := h.cut.scheme.slice h.cut.pivot
  have hz := normalPair_ne _ h.axis.nonzero
  obtain ⟨_,_,_,_,_,ht⟩ := (h.array hs).case_two rfl (h.five hs) hz (ha.special h.axis)
  obtain ⟨s,hc,he⟩ := ht.four_zero hz (ha.special h.axis) (ha.side_top h.axis) (h.occupied_card hs)
  have := h.extra_zeros hs s he
  omega

theorem PointCut.no_two (hc : PointCut d a b c u p x 2) : False := by
  obtain ⟨_,_,_,_,_,_,ho⟩ := hc.optimize hs
  exact ho.no_two hs

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u v : Vec} {p : Axis} {s : Positions} {k : ℕ}

theorem Oriented.in_zone (hp : u p = 1) (hv : v ≠ 0)
    (hc : finrank F₂ ((block d (lineMap d u v)).map (testing a s)) ≤ 1) :
    ∃ x ≠ 0, s ⊆ zone (projected d a u p) x := by
  by_cases he : ∃ l ∈ s, l ∈ exterior d a u p
  · obtain ⟨l,hl,hl'⟩ := he
    let x := label (projected d a u p) l
    have hx : x ≠ 0 := by
      obtain ⟨r,i,hi⟩ := (mem_filter.mp hl').2
      exact fun he => hi (congrFun (congrFun he r) i)
    refine ⟨x,hx,fun j hj => ?_⟩
    by_contra hn
    have ht := mem_compl.mpr hn
    rw [zone_compl] at ht
    obtain ⟨m,hm,rfl⟩ := mem_image.mp ht
    exact mem_compl.mp hm (mem_fiber.mpr (projected_same hv hp hc hj hl m.property hl'))
  · refine ⟨1,one_ne_zero,fun j hj => mem_zone.mpr (.inl ?_)⟩
    funext r i
    exact not_not.mp fun ht => he ⟨_,hj,mem_filter.mpr ⟨mem_univ _,r,i,ht⟩⟩

theorem capacity_of_no_cut
    (hn : ∀ {d a b c u p x}, PointCut d a b c u p x k → False) :
    Globally (fun a => Capacity a 4 (7-k)) := by
  intro a b c h d x hx s hs hr
  have hc := testing_small hx hs hr
  obtain ⟨u,v,p,hp,hv,he⟩ := block_line d hx
  rw [he] at hc
  obtain ⟨x,hx,ht⟩ := Oriented.in_zone hp hv hc
  by_contra! hh
  have hm : 8 ≤ (zone (projected d a u p) x).card + k := by
    have := card_le_card ht
    omega
  cases d
  · exact hn ⟨h.backward,hp,hx,hm⟩
  · exact hn ⟨h.orient,hp,hx,hm⟩

theorem Stage.capacity (h : Stage 2) : Globally (fun a => Capacity a 4 5) :=
  capacity_of_no_cut (k := 2) (fun hc => hc.no_two h)

end Lemmata.MatmulRank23.Binary
