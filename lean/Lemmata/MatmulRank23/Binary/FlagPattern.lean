module

public import Lemmata.MatmulRank23.Binary.FlagFrame

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {β : Vec} {t : Axis} {z : Pair} {k : Axis}
    {R : Cell} {U B F : Label} {d : Axis}
    (h : Framed g b n q u e β t z k R U B F d)
include h
variable {D : Cell} (ht : Twin g b n q u e β t z k R D d)
include ht

theorem Framed.separate {i j : Axis} (hh : hot g q (tile i j)) :
    ∃ C : Label, applyLabel (dir i) F ⬝ᵥ applyLabel (dir j) C = 1 ∧
      ∀ a s, hot g q (tile a s) → tile a s ≠ tile i j →
        applyLabel (dir i) F ⬝ᵥ applyLabel (dir s) C = 0 := by
  obtain ⟨c,hc,he⟩ := h.hot_iff.mp hh
  obtain ⟨f,hf,hf'⟩ := h.hot_iff.mp ht.hotD
  let C := labelMap (c+f)
  have heq : padLabel C = c + f := pad_exact (by
    rw [map_add,h.extra_eq hc,h.extra_eq hf,he,hf',ZModModule.add_self])
  have hu : beam (dir i) c + beam (dir i) f = physical (testBeam (dir i) C) := by
    rw [physical_test,heq,map_add]
  have hv := dyad_beam hc
  have hw := unit_beam ht.unitD hf (dir i)
  refine ⟨C,?_,?_⟩
  · rw [← h.same _ _ hh]
    exact (congrFun (h.adjusted (h.tight rfl) hc (C := C) (by
      rw [heq,add_sub_cancel_left]
      exact other_block (unit_ne ht.unitD) (unit_tile_ne ht.unitD i j) hw)) (.inr t)).trans he
  intro a s hs hne
  have hz := h.unique_part (tile_ne a s) (h.tight rfl) (Submodule.zero_mem _)
    (Submodule.add_mem _ (other_block (tile_ne _ _) hne.symm hv)
      (other_block (unit_ne ht.unitD) (unit_tile_ne ht.unitD _ _) hw)) ((zero_add _).trans hu)
  have ha : evalCell (tile a s) (dir i) (firstAt g n u (tile a s) (inputs b q (.inr t))) C = 0 :=
    funext fun r => (part_at _ _ _ r _).symm.trans (congrFun hz (r,.inr t))
  rw [eval_tile,← zero_smul F₂ (dir a)] at ha
  rw [← h.same _ _ hs]
  exact scalar_dir ha

theorem Framed.same_col {i j a} (hi : hot g q (tile i j)) (ha : hot g q (tile a j)) : i = a := by
  obtain ⟨C,he,hf⟩ := h.separate ht hi
  by_contra hn
  exact one_ne_zero (he.symm.trans (hf _ _ ha fun he => hn ((tile_distinct _ _ _ _).mp he.symm).1))

theorem Framed.two_hot {i j a m r s} (hi : hot g q (tile i j)) (ha : hot g q (tile a m))
    (hr : hot g q (tile r s)) (hne : j ≠ m) : s = j ∨ s = m := by
  obtain ⟨C,he,hf⟩ := h.separate ht hi
  by_contra! hh
  have hm := hf _ _ ha (fun h => hne ((tile_distinct _ _ _ _).mp h.symm).2)
  have hs := hf _ _ hr (fun h => hh.1 ((tile_distinct _ _ _ _).mp h).2)
  rcases dirs_span hh.2 (dir j) with hz|hz|hz|hz
  · exact dir_ne j hz
  · exact hh.1 (dir_inj _ _ hz.symm)
  · exact hne (dir_inj _ _ hz)
  · rw [hz,apply_add,dotProduct_add,hs,hm,zero_add] at he
    contradiction

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {β : Vec} {t : Axis} {z : Pair} {k : Axis}
    {R : Cell} {U B F : Label} {d : Axis}
    (h : Framed g b n q u e β t z k R U B F d)
include h

def mass {I : Type} [Fintype I] [DecidableEq I] (g : Grid I) (q : Axis → I → F₂)
    (x : Cell) := (lit q ∩ slot g x).card

theorem Framed.mass_le {x : Cell} (hx : x ≠ 0) : mass g q x ≤ sizes g b n x := by
  obtain ⟨w,hw,he⟩ := h.lit_word rfl
  have hh : lit q ∩ slot g x = (support w).filter (fun l => cell (transposeGrid g) l = x) := by
    ext; simp [he,slot]
  rw [mass,hh]
  exact h.slot_bound hw hx

theorem Framed.mass_three {x y P : Cell}
    (hall : ∀ w ≠ 0, hot g q w → w = x ∨ w = y ∨ w = P) :
    (lit q).card ≤ mass g q x + mass g q y + mass g q P := by
  have hh : lit q ⊆ ((lit q ∩ slot g x) ∪ (lit q ∩ slot g y)) ∪ (lit q ∩ slot g P) := by
    intro l hl
    have hm : l ∈ slot g (cell (transposeGrid g) l) := in_patch.mpr rfl
    have he := hall _ (flip_ne.mpr (mem_filter.mp (h.lit_grid hl)).2) ⟨_,hm,hl⟩
    simp only [mem_union,mem_inter,slot,in_patch,hl,true_and]
    exact or_assoc.mpr he
  exact (card_le_card hh).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))

variable {D : Cell} (ht : Twin g b n q u e β t z k R D d)
include ht

theorem Framed.only_D {x : Cell} (hx : x ∈ invertibles) (hh : hot g q x) : x = D := by
  by_contra hn
  by_cases he : x = R
  · subst x; exact ht.right_cold hn hh
  exact ht.other_cold hx he hn hh

theorem Framed.second_hot {i j} (hh : hot g q (tile i j)) :
    ∃ a m, j ≠ m ∧ hot g q (tile a m) := by
  by_contra! hn
  have hc : lit q ⊆ (lit q ∩ slot g (tile i j)) ∪ (lit q ∩ slot g D) := by
    intro l hl
    let x := cell (transposeGrid g) l
    have hm : l ∈ slot g x := in_patch.mpr rfl
    have hx : x ≠ 0 := flip_ne.mpr (mem_filter.mp (h.lit_grid hl)).2
    have hu : hot g q x := ⟨l,hm,hl⟩
    rcases classify_cell hx with hr|⟨a,m,he⟩
    · exact mem_union_right _ (mem_inter.mpr ⟨hl,h.only_D ht hr hu ▸ hm⟩)
    rw [he] at hm hu
    have hj : j = m := not_not.mp fun ha => hn a m ha hu
    subst m
    exact mem_union_left _ (mem_inter.mpr ⟨hl,h.same_col ht hu hh ▸ hm⟩)
  have he : (lit q).card ≤ 2 + 2 := (card_le_card hc).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((h.mass_le (tile_ne _ _)).trans (h.sizes_valid.two (tile_ne _ _)))
      ((h.mass_le (unit_ne ht.unitD)).trans (h.sizes_valid.two (unit_ne ht.unitD)))))
  have := h.many
  omega

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {β : Vec} {t : Axis} {z : Pair} {k : Axis}
    {R : Cell} {U B F : Label} {d : Axis}
    (h : Framed g b n q u e β t z k R U B F d)
include h
variable {i j a m : Axis} {P : Cell} (hj : j ≠ m) (hh : hot g q (tile i j))
    (ha : hot g q (tile a m)) (hp : P ≠ tile i j) (hp' : P ≠ tile a m)
    (hall : ∀ x ≠ 0, hot g q x → x = tile i j ∨ x = tile a m ∨ x = P)
include hj hh ha hp hp' hall

theorem Framed.third_cell : P = tile i j + tile a m := by
  have hn : F ≠ 0 := by
    intro he
    have := h.flag_ne hh
    rw [h.same _ _ hh,he] at this
    exact this (by ext; simp [applyLabel])
  obtain ⟨r,hr⟩ := Function.ne_iff.mp hn
  obtain ⟨s,hs⟩ := Function.ne_iff.mp hr
  have hs : F r s = 1 := (bits _).resolve_left hs
  have hne : tile i j ≠ tile a m := fun he => hj ((tile_distinct _ _ _ _).mp he).2
  have he (u' v) : tile i j u' v + tile a m u' v =
      P u' v * flag g n u q t P r s := by
    have he := h.flag_entry u' v r s
    rw [← sum_subset (subset_univ ({P,tile i j,tile a m} : Finset Cell))] at he
    · rw [sum_insert (by simp [hp,hp']),sum_pair hne,h.same _ _ hh,h.same _ _ ha,
        hs,mul_one,mul_one,CharTwo.add_eq_zero] at he
      exact he.symm
    intro x _ hx
    by_cases hz : x = 0
    · simp [hz]
    have hc : ¬hot g q x := fun h' => hx (by
      simp only [mem_insert,mem_singleton]
      rcases hall x hz h' with he|he|he
      · exact .inr (.inl he)
      · exact .inr (.inr he)
      · exact .inl he)
    rw [flag_cold hc]; simp
  rcases bits (flag g n u q t P r s) with hz|hz
  · exact absurd (funext fun r => funext fun s =>
      CharTwo.add_eq_zero.mp ((he r s).trans (by rw [hz,mul_zero]))) hne
  exact funext fun r => funext fun s => ((he r s).trans (by rw [hz,mul_one])).symm

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

structure Trio {I A : Type} [Fintype I] [DecidableEq I] (g : Grid I)
    (b : PlaneRows F₂ I) (n : A → I → F₂) (q : Axis → I → F₂)
    (u : ShortIndex → A) (e : I → F₂) (β : Vec) (t : Axis) (z : Pair) (k : Axis)
    (R : Cell) (U B F : Label) (d i j a m : Axis) (P : Cell) :
    Prop extends Framed g b n q u e β t z k R U B F d where
  mark : marked g (tile i j)
  hotI : hot g q (tile i j)
  hotA : hot g q (tile a m)
  diffCol : j ≠ m
  sumEq : P = tile i j + tile a m
  listing : ∀ x ≠ 0, hot g q x → x = tile i j ∨ x = tile a m ∨ x = P
  form : (a = i ∧ unitCount (sizes g b n) = 1 ∧ sizes g b n P = 1 ∧
    ∃ l, P = tile i l ∧ diagonal R i = dir l) ∨ Twin g b n q u e β t z k R P d

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {β : Vec} {t : Axis} {z : Pair} {k : Axis}
    {R : Cell} {U B F : Label} {d : Axis}
    (h : Framed g b n q u e β t z k R U B F d)
include h

theorem Framed.trio : ∃ i j a m P, Trio g b n q u e β t z k R U B F d i j a m P := by
  obtain ⟨i,j,hmark,hh⟩ := h.hot_mark
  rcases h.variant with h1|⟨D,ht⟩
  · obtain ⟨a,hs,hl⟩ := h.full_row h1
    obtain ⟨_,he⟩ := h.outside_row hl hh
    have := ((tile_distinct _ _ _ _).mp he).1
    subst a
    obtain ⟨l,hll⟩ := dirs _ (mix_unit _ (in_invertibles.mp h.pair.unit) i)
    have hld : diagonal R i = dir l := hll.symm
    have hj : j ≠ l := fun he => h.sizes_valid.off_diag h.pair.unit h.positive
      (h.mark_two (tile_ne _ _) hmark) (he.symm ▸ hld)
    obtain ⟨m,hm,hm'⟩ := other_axis j l
    have hu := h.all_live hs h.pair.unit h.positive m
    have hall (x) (_ : x ≠ 0) (hx : hot g q x) :
        x = tile i j ∨ x = tile i m ∨ x = tile i l := by
      obtain ⟨s,rfl⟩ := h.outside_row hl hx
      rcases (show ∀ j m l s : Axis, m ≠ j → m ≠ l → j ≠ l → s = j ∨ s = m ∨ s = l by decide)
        _ _ _ s hm hm' hj with rfl|rfl|rfl <;> simp
    have hp : sizes g b n (tile i l) = 1 := by
      rw [h.sizes_valid.full_tile h.pair.unit h.positive (h.saturated_size hs).1,
        ite_eq_left hld]
    have hsum := h.third_cell hm.symm hh hu (P := tile i l)
      (fun he => hj ((tile_distinct _ _ _ _).mp he.symm).2)
      (fun he => hm' ((tile_distinct _ _ _ _).mp he.symm).2) hall
    exact ⟨i,j,i,m,_,h,hmark,hh,hu,hm.symm,hsum,hall,.inl ⟨rfl,h1,hp,l,rfl,hld⟩⟩
  obtain ⟨a,m,hj,ha⟩ := h.second_hot ht hh
  have hall (x) (hx : x ≠ 0) (hx' : hot g q x) : x = tile i j ∨ x = tile a m ∨ x = D := by
    rcases classify_cell hx with hd|⟨r,s,rfl⟩
    · exact .inr (.inr (h.only_D ht hd hx'))
    rcases h.two_hot ht hh ha hx' hj with rfl|rfl
    · exact .inl (by rw [h.same_col ht hx' hh])
    · exact .inr (.inl (by rw [h.same_col ht hx' ha]))
  have hsum := h.third_cell hj hh ha (unit_tile_ne ht.unitD i j) (unit_tile_ne ht.unitD a m) hall
  exact ⟨i,j,a,m,D,h,hmark,hh,ha,hj,hsum,hall,.inr ht⟩

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

theorem Paired.other {R : Cell} {U B : Label} (hr : Paired R U B) {w : Vec}
    (hw : w ≠ 0) (hk : ∀ s, w ⬝ᵥ applyLabel s B = 0)
    {c : Vec} (hc : w ⬝ᵥ c = 0) {i : Axis} (hi : applyLabel (dir i) U ⬝ᵥ c = 0) :
    c = 0 ∨ c = applyLabel (diagonal R i) B := by
  have he : rows B = annih w := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨r,rfl⟩
      apply annih_iff.mpr
      simpa [dotProduct,applyLabel,Pi.single_apply,Fin.sum_univ_two] using hk (Pi.single r 1)
    have hh : LinearIndependent F₂ B := by
      apply Fintype.linearIndependent_iff.mpr
      intro c hc
      suffices hh : c = 0 from fun i => congrFun hh i
      by_contra hn
      apply hr.second hn
      exact funext fun j => by simpa [applyLabel] using congrFun hc j
    rw [annih_dim hw,rows,finrank_span_eq_card hh,Fintype.card_fin]
  have hm := annih_iff.mpr hc
  rw [← he] at hm
  obtain ⟨s,hs⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp hm
  have hh : applyLabel s B = c := funext fun j => by simpa [applyLabel] using congrFun hs j
  by_cases hn : s = 0
  · left; rw [← hh,hn]; ext; simp [applyLabel]
  obtain ⟨j,rfl⟩ := dirs _ hn
  rw [← hh,hr.on_diagonal] at hi
  exact Or.inr (by rw [hi,hh])

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {β : Vec} {t : Axis} {z : Pair} {k : Axis}
    {R : Cell} {U B F : Label} {d : Axis}
    {i j a m : Axis} {P : Cell} (h : Trio g b n q u e β t z k R U B F d i j a m P)
include h

theorem Trio.flag_value {r : Axis} (hr : r ≠ d) : applyLabel (dir r) F ≠ 0 := by
  intro hn
  have he : F = 0 := label_by_two hr (by rw [hn]; ext; simp [applyLabel])
    (by rw [h.root]; ext; simp [applyLabel])
  apply h.flag_ne h.hotI
  rw [h.same _ _ h.hotI,he]; ext; simp [applyLabel]

theorem Trio.physical_line {r s : Axis} (hr : r ≠ d)
    {C : Label} (hc : padLabel C ∈ secondSpace g b q (tile r s)) (v : Pair) :
    applyLabel v C = 0 ∨ applyLabel v C = applyLabel (diagonal R r) B := by
  apply h.pair.toPaired.other (h.flag_value hr) (h.line _)
  · have he (l u) (hh : hot g q (tile l u)) :
        applyLabel (dir r) F ⬝ᵥ applyLabel (dir u) C = 0 := by
      have hh' := h.physical_rule (tile_ne l u) (h.tight rfl) (tile_ne r s)
        (dyad_beam hc) (.inr t)
      have hz : (if tile l u = tile r s then padLabel C (.inr t) • dir r else 0) = 0 := by
        split
        · exact zero_smul F₂ _
        · rfl
      rw [eval_tile,hz,← zero_smul F₂ (dir l)] at hh'
      rw [← h.same _ _ hh]
      exact scalar_dir hh'
    rcases dirs_span h.diffCol v with rfl|rfl|rfl|rfl
    · simp [applyLabel,dotProduct]
    · exact he _ _ h.hotI
    · exact he _ _ h.hotA
    · rw [apply_add,dotProduct_add,he _ _ h.hotI,he _ _ h.hotA,zero_add]
  · exact h.away_row (h.tight rfl) h.pair (second_le_row _ _ _ _ _ hc) v

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {β : Vec} {t : Axis} {z : Pair} {k : Axis}
    {R : Cell} {U B F : Label} {d : Axis}
    {i j a m : Axis} {P : Cell} (h : Trio g b n q u e β t z k R U B F d i j a m P)
include h
variable {r s : Axis} (hr : r ≠ d)
include hr

theorem Trio.unflag_value {c} (hc : c ∈ physSpace (secondSpace g b q (tile r s))) (hn : c ≠ 0) :
    applyMap (dir s) c = applyLabel (diagonal R r) B := by
  have he := pad_exact (show extraMap c = 0 from hc.2)
  have hh : padLabel (labelMap c) ∈ secondSpace g b q (tile r s) := by rw [he]; exact hc.1
  apply Or.resolve_left (h.physical_line hr hh (dir s))
  intro hz
  have hu := h.adjusted (h.tight rfl) hc.1 (C := labelMap c)
    (by rw [he,sub_self,map_zero]; exact Submodule.zero_mem _)
  rw [hz,map_zero] at hu
  exact hn hu.symm

theorem Trio.unflag_only {c} (hc : c ∈ physSpace (secondSpace g b q (tile r s))) (hn : c ≠ 0) :
    produce g b n q u (tile r s) (dir r) (applyLabel (diagonal R r) B) = c := by
  rw [← h.unflag_value hr hc hn]
  exact h.adjusted (h.tight rfl) hc.1 (C := labelMap c)
    (by rw [pad_exact hc.2,sub_self,map_zero]; exact Submodule.zero_mem _)

theorem Trio.unflag_off {c} (hc : c ∈ physSpace (secondSpace g b q (tile r s))) (hn : c ≠ 0) :
    diagonal R r ≠ dir s := by
  intro he
  have hh := h.unflag_only hr hc hn
  rw [he] at hh
  exact hn (hh.symm.trans (funext fun l => h.pair.opposite r s l (dir r)))

theorem Trio.unflag_bound (s) :
    finrank F₂ (physSpace (secondSpace g b q (tile r s))) ≤ 1 := by
  let c := produce g b n q u (tile r s) (dir r) (applyLabel (diagonal R r) B)
  have hl : physSpace (secondSpace g b q (tile r s)) ≤ Submodule.span F₂ {c} := by
    intro w hw
    by_cases hn : w = 0
    · rw [hn]; exact Submodule.zero_mem _
    rw [← h.unflag_only hr hw hn]
    exact Submodule.subset_span (by simp [c])
  refine (Submodule.finrank_mono hl).trans ?_
  by_cases hn : c = 0
  · rw [hn,Submodule.span_zero_singleton,finrank_bot]; decide
  · rw [finrank_span_singleton hn]

theorem Trio.unflag_kill {v} (hv : v ≠ s)
    {c f} (hc : c ∈ physSpace (secondSpace g b q (tile r s))) (hn : c ≠ 0)
    (hf : f ∈ physSpace (secondSpace g b q (tile r v))) : applyMap (dir s) f = 0 := by
  have hh : padLabel (labelMap f) ∈ secondSpace g b q (tile r v) := by
    rw [pad_exact hf.2]; exact hf.1
  rcases h.physical_line hr hh (dir s) with hz|hz
  · exact hz
  have hl := h.unflag_only hr hc hn
  apply False.elim
  apply hn
  rw [← hl,← hz]
  funext l
  have he := h.physical_rule (tile_ne r s) (h.tight rfl) (tile_ne r v) (dyad_beam hh) l
  rw [eval_tile,ite_eq_right (fun he => hv ((tile_distinct _ _ _ _).mp he.symm).2),
    ← zero_smul F₂ (dir r)] at he
  exact scalar_dir he

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

theorem diagonal_add (x y : Cell) (d : Axis) :
    diagonal (x+y) d = diagonal x d + diagonal y d := by
  ext; simp [diagonal,mix,add_mul]; ring

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {β : Vec} {t : Axis} {z : Pair} {k : Axis}
    {R : Cell} {U B F : Label} {d : Axis}
    {i j a m : Axis} {P : Cell} (h : Trio g b n q u e β t z k R U B F d i j a m P)
include h

theorem Trio.offI : i ≠ d := by
  have hh := h.flag_ne h.hotI
  rw [h.same _ _ h.hotI] at hh
  exact fun he => hh (he.symm ▸ h.root)

theorem Trio.offA : a ≠ d := by
  have hh := h.flag_ne h.hotA
  rw [h.same _ _ h.hotA] at hh
  exact fun he => hh (he.symm ▸ h.root)

omit [Fintype A] in
theorem Trio.massP (hn : P ≠ R) : sizes g b n P = 1 := by
  rcases h.form with h1|ht
  · exact h1.2.2.1
  simp [ht.count _ ht.unitD,hn]

omit [Fintype A] in
theorem Trio.P_ne : P ≠ 0 := by
  rcases h.form with h1|ht
  · obtain ⟨l,hl,_⟩ := h1.2.2.2
    exact hl.symm ▸ tile_ne i l
  exact unit_ne ht.unitD

theorem Trio.five (hn : P ≠ R) :
    (lit q).card = 5 ∧ sizes g b n (tile a m) = 2 ∧ mass g q (tile a m) = 2 := by
  have := h.mass_three h.listing
  have := h.mass_le (tile_ne a m)
  have := h.sizes_valid.two (tile_ne a m)
  have := h.mass_le (tile_ne i j)
  have := h.sizes_valid.two (tile_ne i j)
  have := h.mass_le h.P_ne
  have := h.massP hn
  have := h.many
  omega

variable (ht : Twin g b n q u e β t z k R P d)
include ht

omit [Fintype A] in
theorem Trio.diagonals : i ≠ a ∧ diagonal P i = dir m ∧ diagonal P a = dir j := by
  have hh : i ≠ a := by
    intro he
    have hu := mix_unit _ (in_invertibles.mp ht.unitD) i
    change diagonal P i ≠ 0 at hu
    rw [h.sumEq,diagonal_add,diagonal_tile,diagonal_tile,ite_eq_left rfl,ite_eq_left he,zero_add] at hu
    contradiction
  exact ⟨hh,by rw [h.sumEq,diagonal_add,diagonal_tile,diagonal_tile,ite_eq_left rfl,
    ite_eq_right hh,zero_add],by rw [h.sumEq,diagonal_add,diagonal_tile,diagonal_tile,
    ite_eq_right (Ne.symm hh),ite_eq_left rfl,add_zero]⟩

omit [Fintype A] in
theorem Trio.twin_hot {r s : Axis} (hh : hot g q (tile r s)) :
    (r = i ∧ s = j) ∨ (r = a ∧ s = m) := by
  rcases h.listing _ (tile_ne _ _) hh with hx|hx|hx
  · exact .inl ((tile_distinct _ _ _ _).mp hx)
  · exact .inr ((tile_distinct _ _ _ _).mp hx)
  · exact absurd hx.symm (unit_tile_ne ht.unitD _ _)

theorem Trio.twin_off {r s : Axis} (hh : hot g q (tile r s)) : diagonal R r ≠ dir s := by
  rcases h.twin_hot ht hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h.sizes_valid.off_diag h.pair.unit h.positive (h.mark_two (tile_ne _ _) h.mark)
  by_cases hn : P = R
  · rw [← hn,(h.diagonals ht).2.2]
    exact fun he => h.diffCol (dir_inj _ _ he)
  exact h.sizes_valid.off_diag h.pair.unit h.positive (h.five hn).2.1

end Lemmata.MatmulRank23.Binary.Code
