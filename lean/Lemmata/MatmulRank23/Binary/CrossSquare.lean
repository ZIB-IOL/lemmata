module

public import Lemmata.MatmulRank23.Binary.ColumnClosing

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {q z : Axis → I → F₂}
    {D : Code F₂ I} {n : Axis × Axis → I → F₂}
variable {a b : PlaneRows F₂ I} {s o : Finset I} {v : Pair} {l : Vec} {p : Axis}

omit [DecidableEq I] in
theorem grid_small (hr : l p = 1) (hs : ∀ i ∈ s, cell (grid a l p) i = 0) :
    width (plane a) s ≤ 2 := by
  let f := fun t => restrict F₂ s (a t p)
  have he : puncture (plane a) s ≤ rows f := by
    rw [plane,← rows_onSet]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨t,i⟩,rfl⟩
    change onSet (flat a) s (t,i) ∈ rows f
    convert Submodule.smul_mem (rows f) (l i) (row_mem f t) using 1
    funext j
    change a t i j.val = l i * a t p j.val
    by_cases hi : i = p
    · simp [hi,hr]
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hi
    exact CharTwo.add_eq_zero.mp (congrFun (congrFun (hs j.val j.property) t) k)
  exact (Submodule.finrank_mono he).trans (rows_card f)

theorem Narrow.grid_subset (h : Narrow a s l p) : gridSet (grid a l p) ⊆ s := by
  intro i hi
  by_contra ht
  exact (mem_filter.mp hi).2 (funext fun r => funext fun j => h.cross r j i ht)


end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {q z : Axis → I → F₂}
    {D : Code F₂ I} {n : Axis × Axis → I → F₂}
variable {a b : PlaneRows F₂ I} {s o : Finset I} {v : Pair} {l : Vec} {p : Axis}
variable {g : Grid I}

def Confined (g : Grid I) (q : Axis → I → F₂) : Prop :=
  ∃ x : Cell, x ≠ 0 ∧ ∀ i, cell g i ≠ x → ∀ j, q j i = 0

theorem SplitBy.confined (hg : NonzeroGrid g) (hs : SplitBy g (rows q))
    (hd : finrank F₂ (rows q) = 1) : Confined g q := by
  obtain ⟨j,i,hi⟩ : ∃ j i, q j i ≠ 0 := by
    by_contra! hz
    have hb : rows q = ⊥ := by
      apply eq_bot_iff.mpr; apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩; exact funext (hz j)
    rw [hb,finrank_bot] at hd; omega
  let x := cell g i
  have he : mask (patch g x) (q j) ≠ 0 :=
    fun h => hi (by simpa [mask,patch,x] using congrFun h i)
  refine ⟨x,hg i,fun k hk t => ?_⟩
  by_contra ht
  have hh := unique_word hd.le (row_mem q t) (hs x _ (row_mem q j))
    (show q t ≠ 0 from fun e => ht (congrFun e k)) he
  exact ht (by simpa [mask,patch,hk] using congrFun hh k)

theorem Slice.square_one (h : Slice a b n q) (hl : Narrow a s l p)
    (hg : NonzeroGrid (gridOn (grid a l p) s))
    (hc : s.card = 13) (hn : width (rows n) s = 7)
    (hq : width (rows q) s = 1) (hw : width (rows (column n l)) s = 1) :
    Confined (gridOn (grid a l p) s) (onSet q s) ∨
    Confined (gridOn (grid a l p) s) (onSet (column n l) s) := by
  have H := h.square hl
  rw [width,← rows_onSet] at hn hq hw
  have he := H.base_dim
  have hb : rows (onSet (column n l) s) =
      baseCode (gridOn (grid a l p) s) (planeOn b s) (onSet n s) := by
    apply Submodule.eq_of_le_of_finrank_le _ (by omega)
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    constructor
    · rw [rows_onSet]
      exact ⟨_,Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (row_mem n (i,j))),rfl⟩
    apply LinearMap.mem_ker.mpr
    funext i k
    change (restrict F₂ s (crossRow a l p 0 i) * restrict F₂ s (b 0 k)) ⬝ᵥ
      restrict F₂ s (column n l j) = 0
    rw [restricted_triple (hl.cross 0 i)]
    by_cases hj : k = j <;> simp [crossRow,add_mul,add_dotProduct,smul_dotProduct,h.column_pair,
      hl.pivot,hj,CharTwo.add_self_eq_zero]
  rcases H.split hg (by rw [Fintype.card_coe];omega) with hh|hh
  · exact Or.inl (hh.confined hg hq)
  rw [← hb] at hh
  exact Or.inr (hh.confined hg hw)


end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {q z : Axis → I → F₂}
    {D : Code F₂ I} {n : Axis × Axis → I → F₂}
variable {a b : PlaneRows F₂ I} {s o : Finset I} {v : Pair} {l : Vec} {p : Axis}

theorem Slice.cell_miss (h : Slice a b n q) (hl : Narrow a s l p) {x : Cell} (hx : x ≠ 0) :
    ∃ t ⊆ s, (∀ i ∈ t, cell (grid a l p) i ≠ x) ∧
       9 + width (rows (column n l)) t + width (rows q) t ≤ t.card := by
  let g := grid a l p
  obtain ⟨i,j,hij⟩ := through_some x hx
  obtain ⟨_,h1,h2⟩ := in_through.mp hij
  let t := univ.filter (fun k => test g (strike i j) k ≠ 0 ∨ test g (tangentAt i j) k ≠ 0)
  have he (k) : k ∈ t ↔ test g (strike i j) k ≠ 0 ∨ test g (tangentAt i j) k ≠ 0 :=
    mem_filter.trans (and_iff_right (mem_univ _))
  refine ⟨t,?_,?_,?_⟩
  · intro k hk
    by_contra ht
    have hw := (he k).mp hk
    have hh : cell g k = 0 := funext fun r => funext fun j => hl.cross r j k ht
    simp [test_apply,hh,pairCell] at hw
  · intro k hk hh
    have hw := (he k).mp hk
    rw [test_apply,test_apply] at hw
    change cell g k = x at hh
    simp [hh,h1,h2] at hw
  have hh := (h.grid_all l p).jet (jet_at i j) (s := t)
    (fun k hk => not_not.mp fun ht => hk ((he _).mpr (.inr ht)))
    (fun k hk => not_not.mp fun ht => hk ((he _).mpr (.inl ht))) (fun k => (he k).mp)
  have hw : width (rows (column n l)) t ≤ width (baseCode g b n) t :=
    Submodule.finrank_mono (Submodule.map_mono (h.base_all hl.pivot))
  exact (Nat.add_le_add_right (Nat.add_le_add_left hw _) _).trans hh


end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {q z : Axis → I → F₂}
    {D : Code F₂ I} {n : Axis × Axis → I → F₂}
variable {a b : PlaneRows F₂ I} {s o : Finset I} {v : Pair} {l : Vec} {p : Axis}
omit [DecidableEq I] in
theorem single_cell (hr : l p = 1) (x : Cell)
    (hs : ∀ i ∈ s, cell (grid a l p) i = 0 ∨ cell (grid a l p) i = x) :
    width (plane a) s ≤ 3 := by
  let f := fun t => restrict F₂ s (a t p)
  let w : Unit → s → F₂ := fun _ j => if cell (grid a l p) j.val = 0 then 0 else 1
  have he : puncture (plane a) s ≤ rows f ⊔ rows w := by
    rw [plane,← rows_onSet]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨t,i⟩,rfl⟩
    refine Submodule.mem_sup.mpr ⟨_,Submodule.smul_mem (rows f) (l i) (row_mem f t),?_⟩
    by_cases hi : i = p
    · refine ⟨0,Submodule.zero_mem _,?_⟩
      rw [add_zero,hi,hr,one_smul];rfl
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hi
    refine ⟨_,Submodule.smul_mem (rows w) (x t k) (row_mem w ()),?_⟩
    funext j
    change l (p.succAbove k) * a t p j.val + x t k * w () j = a t (p.succAbove k) j.val
    by_cases hj : cell (grid a l p) j.val = 0
    · simp [w,hj]
      exact (CharTwo.add_eq_zero.mp (congrFun (congrFun hj t) k)).symm
    have hu := congrFun (congrFun ((hs j.val j.property).resolve_left hj) t) k
    change a t (p.succAbove k) j.val + l (p.succAbove k) * a t p j.val = x t k at hu
    simp [w,hj,← hu,add_left_comm,CharTwo.add_self_eq_zero]
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (rows f) (rows w)
  have h1 : finrank F₂ (rows f) ≤ 2 := rows_card f
  have h2 : finrank F₂ (rows w) ≤ 1 := by simpa using rows_card w
  exact (Submodule.finrank_mono he).trans (by omega)


end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {T : Space} {l : Vec} {r : Axis}
namespace ExactBlock
variable (h : ExactBlock d a b c u p T s 13)
include h

theorem narrow_grid (hn : Narrow (projected d a u p) s l r) :
    gridSet (grid (projected d a u p) l r) = s := by
  let g := grid (projected d a u p) l r
  apply eq_of_subset_of_card_le hn.grid_subset
  have he := grid_small (a := projected d a u p) hn.pivot (s := (gridSet g)ᶜ)
    (by intro i hi; exact not_not.mp fun ht => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,ht⟩))
  by_contra! hh
  have := h.size
  have := h.scheme.width_floor h.pivot (h.scheme.global h.bound) (s := (gridSet g)ᶜ)
    (by rw [card_compl,Fintype.card_fin];unfold g;omega)
  omega

theorem narrow_bit (hn : width (rows (table d c)) s = 7)
    (hl : Narrow (projected d a u p) s l r) (hc : width (rows (lost (!d) c l)) s = 1) :
    ∃ x : Cell, x ≠ 0 ∧ ∃ t ⊆ s, 9 ≤ t.card ∧ t = s.filter (fun i => cell (grid (projected d a u p) l r) i ≠ x) ∧
      width (Code.plane (projected d a u p)) tᶜ ≤ 3 ∧
      (t ⊆ silent b (rulingSpace d u) ∨ t ⊆ silent c (rulingSpace (!d) l)) := by
  let g := grid (projected d a u p) l r
  have hg : NonzeroGrid (gridOn g s) := by
    intro i
    exact (mem_filter.mp (show i.val ∈ gridSet g by rw [show gridSet g = s from h.narrow_grid hl];exact i.property)).2
  have hw := (h.thirteen rfl).1
  have H := h.scheme.slice h.pivot
  rw [← show column (table d c) l = lost (!d) c l from funext (column_lost d c l)] at hc
  have hi {e : Bool} {z : Vec} {f : Labels}
      (hf : Confined (gridOn g s) (onSet (lost e f z) s)) :
      ∃ x : Cell, x ≠ 0 ∧ ∃ t ⊆ s, 9 ≤ t.card ∧ t = s.filter (fun i => cell (grid (projected d a u p) l r) i ≠ x) ∧
        width (Code.plane (projected d a u p)) tᶜ ≤ 3 ∧ t ⊆ silent f (rulingSpace e z) := by
    obtain ⟨x,hx,hh⟩ := hf
    let t := s.filter (fun i => cell g i ≠ x)
    refine ⟨x,hx,t,filter_subset _ _,?_,rfl,single_cell hl.pivot x ?_,?_⟩
    · obtain ⟨v,hv,he,hc⟩ := H.cell_miss hl hx
      have := card_le_card (show v ⊆ t from fun i hi => mem_filter.mpr ⟨hv hi,he i hi⟩)
      omega
    · intro i hi
      by_cases hh : i ∈ s
      · exact Or.inr (not_not.mp fun ht => mem_compl.mp hi (mem_filter.mpr ⟨hh,ht⟩))
      exact Or.inl (funext fun j => funext fun k => hl.cross _ _ i hh)
    intro i hi
    have := hh ⟨i,(mem_filter.mp hi).1⟩ (mem_filter.mp hi).2
    rw [← compl_compl (silent _ _),← moving_eq,movingSet,compl_compl]
    exact mem_group.mpr (funext this)
  rcases H.square_one hl hg h.size hn hw hc with he|he
  · obtain ⟨x,hx,t,ht,h1,h0,h2,h3⟩ := hi he
    exact ⟨x,hx,t,ht,h1,h0,h2,.inl h3⟩
  rw [show column (table d c) l = lost (!d) c l from funext (column_lost d c l)] at he
  obtain ⟨x,hx,t,ht,h1,h0,h2,h3⟩ := hi he
  exact ⟨x,hx,t,ht,h1,h0,h2,.inr h3⟩

end ExactBlock

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {T : Space} {l : Vec} {r : Axis}
namespace ExactBlock
variable (h : ExactBlock d a b c u p T s 13)
include h

theorem cross_floor (hb : PhysicalBound b 9) (hc : PhysicalBound c 9)
    (ht : BlockFloor a 3 10) : width (rows (table d c)) s = 9 := by
  rcases (h.thirteen rfl).2 with he | ⟨hn,l,r,hl,hw⟩
  · exact he
  obtain ⟨x,hx,t,hs,hm,_,hh,he⟩ := h.narrow_bit hn hl hw
  have hu : l ≠ 0 := fun h => one_ne_zero (hl.pivot.symm.trans (congrFun h r))
  have hi : t.card ≤ 9 := he.elim
    (fun h1 => (card_le_card h1).trans (hb _ ⟨d,u,h.unit,rfl⟩))
    (fun h1 => (card_le_card h1).trans (hc _ ⟨!d,l,hu,rfl⟩))
  have := h.scheme.width_floor h.pivot ht (s := tᶜ) (by rw [card_compl,Fintype.card_fin];omega)
  omega

end ExactBlock

end Lemmata.MatmulRank23.Binary
