module

public import Lemmata.MatmulRank23.Binary.DoubleUnit

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {β : Vec} {t : Axis} {z : Pair} {k : Axis}
    (h : OneData g b n q u e β t z k)
include h

theorem OneData.full_row (hm : unitCount (sizes g b n) = 1) :
    ∃ i, saturatedRow g q i ∧ lit q ⊆ inRow g i := by
  have ht := h.tight rfl
  obtain ⟨_,hc,i,hi⟩ := h.one_beam rfl (by omega)
  obtain ⟨w,hw,he⟩ := h.lit_word rfl
  refine ⟨i,⟨w,hw,he.trans (inter_eq_left.mpr hi).symm,he ▸ hc,?_⟩,hi⟩
  rw [he]
  exact fun _ hl _ hj => (h.bit.lit_point hl).trans (h.bit.lit_point hj).symm

theorem OneData.full_cold (hm : unitCount (sizes g b n) = 1) {R} (hr : R ∈ invertibles) :
    ¬hot g q R := by
  obtain ⟨i,_,hi⟩ := h.full_row hm
  rintro ⟨l,hl,hq⟩
  obtain ⟨j,hj⟩ := dyad_row_iff.mp (in_cells.mp (hi hq))
  exact unit_tile_ne hr i j ((in_patch.mp hl).symm.trans hj)

theorem OneData.adjust (i j) : adjustable g b q i j := by
  by_cases hn : hot g q (tile i j)
  · by_cases hm : unitCount (sizes g b n) = 1
    · obtain ⟨R,hr,hp⟩ := unit_exists h.unit_range.1
      obtain ⟨d,hd,hl⟩ := h.full_row hm
      obtain ⟨l,hl',hl''⟩ := hn
      obtain ⟨s,hs⟩ := dyad_row_iff.mp (in_cells.mp (hl hl''))
      have he := ((tile_distinct _ _ _ _).mp ((in_patch.mp hl').symm.trans hs)).1
      subst i
      exact h.full_adjust hd hr hp _
    have ht := h.at_most_two
    have := h.unit_range.1
    obtain ⟨D,hd,hh⟩ := h.unit_hot (by omega)
    obtain ⟨c,hc,he⟩ := h.hot_iff.mp hh
    apply can_adjust (v := β) _ (c := c) (by rw [h.extra_eq hc,he,one_smul])
    · exact other_block (unit_ne hd) (unit_tile_ne hd i j) (unit_beam hd hc _)
    · exact fun _ _ hl => h.bit.lit_point hl
  intro c hc
  exact ⟨labelMap c,by rw [pad_exact (h.cold hc hn),sub_self,map_zero]; exact Submodule.zero_mem _⟩

theorem OneData.flag_ne {i j} (hh : hot g q (tile i j)) :
    applyLabel (dir i) (flag g n u q t (tile i j)) ≠ 0 := by
  obtain ⟨c,hc,he⟩ := h.hot_iff.mp hh
  obtain ⟨C,hC⟩ := h.adjust i j c hc
  have hz : applyLabel (dir i) (flag g n u q t (tile i j)) ⬝ᵥ applyLabel (dir j) C = 1 :=
    (congrFun (h.adjusted (h.tight rfl) hc hC) (.inr t)).trans he
  intro hn
  rw [hn,zero_dotProduct] at hz
  contradiction

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {β : Vec} {t : Axis} {z : Pair} {k : Axis}
    (h : OneData g b n q u e β t z k)
include h

omit [Fintype A] in
theorem OneData.outside_row {i} (hi : lit q ⊆ inRow g i) {x} (hx : hot g q x) :
    ∃ j, x = tile i j := by
  obtain ⟨l,hl,hq⟩ := hx
  obtain ⟨j,hj⟩ := dyad_row_iff.mp (in_cells.mp (hi hq))
  exact ⟨j,(in_patch.mp hl).symm.trans hj⟩

omit [Fintype A] in
theorem OneData.full_flags {i} (hi : lit q ⊆ inRow g i) (j l : Axis) :
    flag g n u q t (tile i j) = flag g n u q t (tile i l) := by
  by_cases he : j = l
  · rw [he]
  obtain ⟨m,hm,hm'⟩ := other_axis j l
  obtain ⟨a,ha,_⟩ := other_axis i i
  have ha' (r) (hr : r ≠ i) (j) : ¬hot g q (tile r j) := by
    intro hh
    obtain ⟨k,hk⟩ := h.outside_row hi hh
    exact hr ((tile_distinct _ _ _ _).mp hk).1
  funext r s
  have hh := h.flag_sum a (normal m) (Pi.single r 1) (Pi.single s 1)
  dsimp only at hh
  rw [sum_eq_single i,tri_sum _ he hm.symm hm'.symm,sum_eq_zero (s := invertibles)] at hh
  · rw [diagonal_tile,diagonal_tile,diagonal_tile,ite_eq_right ha,ite_eq_right ha,ite_eq_right ha,
      normal_dot,normal_dot,normal_dot,ite_eq_right hm,ite_eq_right hm',ite_eq_left rfl] at hh
    simpa [applyLabel,dotProduct,Pi.single_apply,Fin.sum_univ_two,CharTwo.add_eq_zero] using hh
  · intro x hx
    have hc : ¬hot g q x := fun ht => by
      obtain ⟨j,rfl⟩ := h.outside_row hi ht
      exact unit_tile_ne hx _ _ rfl
    rw [flag_cold hc]
    simp [applyLabel,dotProduct]
  · intro d _ hd
    apply sum_eq_zero
    intro p _
    rw [flag_cold (ha' d hd p)]
    simp [applyLabel,dotProduct]
  · simp

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

theorem dirs_span {i j : Axis} (hi : i ≠ j) (v : Pair) :
    v = 0 ∨ v = dir i ∨ v = dir j ∨ v = dir i + dir j := by
  revert v hi i j; decide

theorem label_by_two {i j : Axis} (hi : i ≠ j) {V W : Label}
    (he : applyLabel (dir i) V = applyLabel (dir i) W)
    (he' : applyLabel (dir j) V = applyLabel (dir j) W) : V = W := by
  have hh (v) : applyLabel v V = applyLabel v W := by
    rcases dirs_span hi v with rfl|rfl|rfl|rfl
    · ext; simp [applyLabel]
    · exact he
    · exact he'
    · rw [apply_add,apply_add,he,he']
  ext r t
  simpa [applyLabel,Pi.single_apply,Fin.sum_univ_two] using congrFun (hh (Pi.single r 1)) t

def onLine (F B : Label) := ∀ v w, applyLabel v F ⬝ᵥ applyLabel w B = 0

variable {F G B U : Label} {R : Cell} {d : Axis}
    (hr : Paired R U B) (hf : onLine F B)
include hr hf

theorem onLine.root : ∃ d, applyLabel (dir d) F = 0 := by
  by_contra! hh
  have he := hr.ker (hh 0) (hh 1) (hf _) (hf _)
  have hz : dir 2 = dir 0 + dir 1 := by decide
  exact hh 2 (by rw [hz,apply_add,he,ZModModule.add_self])

theorem onLine.equal (hg : onLine G B) (hd : applyLabel (dir d) F = 0)
    (hd' : applyLabel (dir d) G = 0) {i j} (hi : applyLabel (dir i) F ≠ 0)
    (hj : applyLabel (dir j) G ≠ 0) : F = G := by
  have hin : i ≠ d := fun h => hi (h.symm ▸ hd)
  have hj' : applyLabel (dir i) G ≠ 0 := by
    intro hz
    have hh : G = 0 := label_by_two hin (by rw [hz]; ext; simp [applyLabel])
      (by rw [hd']; ext; simp [applyLabel])
    exact hj (by rw [hh]; ext; simp [applyLabel])
  exact label_by_two hin (hr.ker hi hj' (hf _) (hg _)) (hd.trans hd'.symm)

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

structure OneFrame {I A : Type} [Fintype I] [DecidableEq I] (g : Grid I)
    (b : PlaneRows F₂ I) (n : A → I → F₂) (q : Axis → I → F₂)
    (u : ShortIndex → A) (e : I → F₂) (β : Vec) (t : Axis) (z : Pair) (k : Axis)
    (R : Cell) (U B F : Label) (d : Axis) : Prop extends OneData g b n q u e β t z k where
  pair : UnitPair g b n q u R U B
  mem : padLabel B ∈ secondSpace g b q R
  positive : 0 < sizes g b n R
  same : ∀ i j, hot g q (tile i j) → flag g n u q t (tile i j) = F
  line : onLine F B
  root : applyLabel (dir d) F = 0

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

structure Framed {I A : Type} [Fintype I] [DecidableEq I] (g : Grid I)
    (b : PlaneRows F₂ I) (n : A → I → F₂) (q : Axis → I → F₂)
    (u : ShortIndex → A) (e : I → F₂) (β : Vec) (t : Axis) (z : Pair) (k : Axis)
    (R : Cell) (U B F : Label) (d : Axis) : Prop extends OneFrame g b n q u e β t z k R U B F d where
  variant : unitCount (sizes g b n) = 1 ∨ ∃ D, Twin g b n q u e β t z k R D d

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {β : Vec} {t : Axis} {z : Pair} {k : Axis}
    (h : OneData g b n q u e β t z k)
include h

theorem OneData.framed : ∃ R U B F d, Framed g b n q u e β t z k R U B F d := by
  obtain ⟨i,j,_,hh⟩ := h.hot_mark
  let F := flag g n u q t (tile i j)
  by_cases hm : unitCount (sizes g b n) = 1
  · obtain ⟨R,hr,hp⟩ := unit_exists h.unit_range.1
    obtain ⟨c,hc,he,hne⟩ := h.cold_unit hr hp (h.full_cold hm hr)
    obtain ⟨l,hl⟩ := Function.ne_iff.mp hne
    have hu := h.unit_of hr hc he ((bits _).resolve_left hl)
    obtain ⟨a,hs,ha⟩ := h.full_row hm
    obtain ⟨m,hm'⟩ := h.outside_row ha hh
    have hi := ((tile_distinct _ _ _ _).mp hm').1
    subst a
    have hf : onLine F (labelMap c) := by
      intro v w
      by_cases hw : w = 0
      · simp [hw,applyLabel,dotProduct]
      obtain ⟨s,rfl⟩ := dirs _ hw
      unfold F
      rw [h.full_flags ha j s]
      exact hu.opposite i s (.inr t) v
    obtain ⟨d,hd⟩ := hf.root hu.toPaired
    refine ⟨R,_,_,F,d,⟨h,hu,by rwa [pad_exact he],hp,?_,hf,hd⟩,.inl hm⟩
    intro a b hab
    obtain ⟨s,hs⟩ := h.outside_row ha hab
    have hea := ((tile_distinct _ _ _ _).mp hs).1
    subst a
    exact h.full_flags ha _ _
  have := h.at_most_two
  have := h.unit_range.1
  obtain ⟨R,D,d,ht⟩ := h.twin (by omega)
  obtain ⟨B,hb,l,hl⟩ := ht.single_unit
  have hr := h.physical_unit (h.tight rfl) ht.unitR hb hl
  have hf : onLine F B := ht.kill_flag hr hb i j
  have hp : 0 < sizes g b n R := by rw [ht.count _ ht.unitR]; simp
  refine ⟨R,_,B,F,d,⟨h,hr,hb,hp,?_,hf,ht.flag_at_d hr hb _ _⟩,.inr ⟨D,ht⟩⟩
  intro a b hab
  exact onLine.equal hr.toPaired (ht.kill_flag hr hb a b) hf (ht.flag_at_d hr hb a b)
    (ht.flag_at_d hr hb i j) (h.flag_ne hab) (h.flag_ne hh)

end Lemmata.MatmulRank23.Binary.Code
