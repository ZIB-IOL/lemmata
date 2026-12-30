module

public import Lemmata.MatmulRank23.Binary.CrossSquare

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {q z : Axis → I → F₂}
    {D : Code F₂ I} {n : Axis × Axis → I → F₂}
variable {a b : PlaneRows F₂ I} {s o : Finset I} {v : Pair} {l : Vec} {p : Axis}

theorem Pivot.private_of_full (h : Pivot z q n) (hn : Stable q (rows n))
    {x : Vec} (hh : ∀ y y', (∀ i ∈ group q x, rectangle n l y i = rectangle n l y' i) → y = y') :
    ∀ i ∉ group q x, rectangle n l x i = 0 := by
  let f := fun y => mask (group q x) (rectangle n l y)
  let g := fun y (i : Axis) => z i ⬝ᵥ f y
  have he (y) : f y = rectangle n (g y) x := by
    apply h.reconstruct (hn.localize x (rectangle_mem l y))
    intro k hk
    simp [mask,hk]
  have hi : Function.Injective g := by
    intro y y' hy
    have hu : f y = f y' := by rw [he y,hy,← he y']
    apply hh
    intro i hi
    simpa [f,mask,hi] using congrFun hu i
  obtain ⟨y,hy⟩ := Finite.surjective_of_injective hi l
  rw [← hy,← he y]
  intro k hk
  simp [f,mask,hk]

omit [DecidableEq I] in
theorem Slice.read_rect {w} (h : Slice a b n q) (hw : w ∈ plane a)
    (l x : Vec) (r : Fin 2) (j : Axis) :
    (w * b r j) ⬝ᵥ rectangle n l x = x j * (paint b n w r ⬝ᵥ l) := by
  simp only [rectangle,column,dotProduct_sum,dotProduct_smul,h.paint_apply hw]
  simp [dotProduct,mul_ite,mul_comm]

omit [Fintype I] [DecidableEq I] in
theorem rect_restrict (s : Finset I) (l x : Vec) :
    rectangle (onSet n s) l x = restrict F₂ s (rectangle n l x) := by
  simp [rectangle,column,onSet,map_sum]


end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {q z : Axis → I → F₂}
    {D : Code F₂ I} {n : Axis × Axis → I → F₂}
variable {a b : PlaneRows F₂ I} {s o : Finset I} {v : Pair} {l : Vec} {p : Axis}

variable (h : Slice a b n q) (hl : l p = 1) (hc : ∀ j k, k ∉ o → column n l j k = 0)
include h hc

omit [DecidableEq I] in
theorem Slice.outside_column {w} (hw : w ∈ plane a) (x : Vec) (r : Fin 2) (j : Axis) :
    (restrict F₂ o w * onSet (b r) o j) ⬝ᵥ rectangle (onSet n o) l x =
      x j * (paint b n w r ⬝ᵥ l) := by
  rw [rect_restrict,← h.read_rect hw]
  change restrict F₂ o (w * b r j) ⬝ᵥ restrict F₂ o _ = _
  rw [restricted_dot,sum_subset (subset_univ o) (by intro i _ hi; simp [rectangle,Finset.sum_apply,hc _ _ hi])]
  rfl

include hl

theorem Exterior.one_whole (e : Exterior q o) (hp : Pivot z q n)
    (ht : o.card ≤ width (plane a) o + 9) :
    ∃ x : Vec, x ≠ 0 ∧ ∀ i ∉ group (onSet q o) x, rectangle (onSet n o) l x i = 0 := by
  obtain ⟨hd,_,hn⟩ := e.tight h hp ht
  obtain ⟨w,hw,hw'⟩ := h.responds (v := 1) one_ne_zero hl
  obtain ⟨x,u,hu,hu',hz⟩ := hd.lift hw hw'
  change (u * probe b 1 0) ⬝ᵥ column n l 0 ≠ 0 at hu'
  rw [h.probe_column hu,ite_eq_left rfl] at hu'
  obtain ⟨r,hr⟩ : ∃ r, paint b n u r ⬝ᵥ l ≠ 0 := by
    by_contra! hh
    have he : applyLabel 1 (paint b n u) = ∑ r, paint b n u r := by funext i; simp [applyLabel,Finset.sum_apply]
    exact hu' (by rw [he,sum_dotProduct]; simp [hh])
  have he : ∀ y y', (∀ i ∈ group (onSet q o) x, rectangle (onSet n o) l y i =
      rectangle (onSet n o) l y' i) → y = y' := by
    intro y y' hy
    funext j
    have hh := h.outside_column hc hu y r j
    have ht := h.outside_column hc hu y' r j
    rw [(bits _).resolve_left hr,mul_one] at hh ht
    rw [← hh,← ht]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ group (onSet q o) x
    · rw [hy i hi]
    have hu : restrict F₂ o u i = 0 := hz i i.property (fun e => hi (mem_group.mpr e))
    simp only [Pi.mul_apply,hu,zero_mul]
  refine ⟨x,?_,(hp.restrict_to e.off).private_of_full hn he⟩
  intro hx
  apply one_ne_zero (α := Vec)
  apply he
  intro i hi
  obtain ⟨j,hj⟩ := e.cover i
  exact False.elim (hj (congrFun ((mem_group.mp hi).trans hx) j))


end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {q z : Axis → I → F₂}
    {D : Code F₂ I} {n : Axis × Axis → I → F₂}
variable {a b : PlaneRows F₂ I} {s o : Finset I} {v : Pair} {l : Vec} {p : Axis}

theorem Exterior.six_needed (e : Exterior q o) (h : Slice a b n q) (hp : Pivot z q n)
    (ht : o.card ≤ width (plane a) o + 9) (hl : l p = 1)
    (hc : ∀ j k, k ∉ o → column n l j k = 0) :
    ∃ x, 6 ≤ (group (onSet q o) x).card := by
  obtain ⟨x,hx,he⟩ := e.one_whole h hl hc hp ht
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hx
  have hk := (bits _).resolve_left hk
  let g := group (onSet q o) x
  let d := fun r => mask g (restrict F₂ o (a r p))
  have hd (r) : d r ∈ puncture (plane a) o :=
    (e.tight h hp ht).1.localize x ⟨_,row_mem (flat a) (r,p),rfl⟩
  have hs : Supply d (fun t => onSet (b t) o) (onSet n o) l := by
    intro r t i j
    obtain ⟨w,hw,hw'⟩ := hd r
    have hu : paint b n w t ⬝ᵥ l = if r = t then 1 else 0 := by
      have hh := h.outside_column hc hw x t k
      rw [hk,one_mul,hw'] at hh
      have hq := (h.supply hl hc).dual r t k x
      rw [hk] at hq
      rw [← hh,← hq]
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ g
      · simp [d,mask,hi]
      rw [he i hi,mul_zero,mul_zero]
    have hh := h.outside_column hc hw (Pi.single j 1) t i
    rw [hu,hw'] at hh
    by_cases hr : r = t <;> simpa [rectangle,hr,Pi.single_apply,eq_comm] using hh
  exact ⟨x,hs.support (fun r i hi => by simp [d,mask,show i ∉ g from hi])⟩


end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {l : Vec}

theorem Oriented.coincident (h : Oriented d a b c) (hp : u p = 1) (hl : l ≠ 0)
    (hs : 9 ≤ s.card) (hb : s ⊆ silent b (rulingSpace d u))
    (hc : s ⊆ silent c (rulingSpace (!d) l))
    (he : s = silent b (rulingSpace d u)) :
    s.card = 9 ∧ width (plane (projected d a u p)) sᶜ = 3 := by
  have hu : u ≠ 0 := fun h => one_ne_zero (hp.symm.trans (congrFun h p))
  let o := sᶜ
  have e : Exterior (lost d b u) o := by unfold o; rw [he];exact ruling_exterior _ _ _
  have hi := card_le_card hb
  have h9 := h.cycle.cycle.global (fun h => h.physical_ten) _ ⟨d,u,hu,rfl⟩
  have ho : o.card + s.card = 22 := (card_compl_add_card _).trans (Fintype.card_fin _)
  have he' := h.width_floor hp (h.global fun h => h.block_thirteen) (s := o) (by
    unfold rulingSpace at *;omega)
  have ht : ¬ o.card ≤ width (plane (projected d a u p)) o + 9 := by
    intro ht
    obtain ⟨r,hr⟩ := Function.ne_iff.mp hl
    have hr := (bits _).resolve_left hr
    obtain ⟨x,hx⟩ := e.six_needed (h.slice hp) (h.pivot hp) ht hr (by
      intro j k hk
      have hh := hc (not_not.mp (mt mem_compl.mpr hk))
      rw [← compl_compl (silent _ _),← moving_eq,movingSet,compl_compl] at hh
      rw [column_lost]
      exact congrFun (mem_group.mp hh) j)
    have := (h.cycle.cycle.global (fun h => h.pencil_eight)).group_size hu e x
    omega
  change _ ∧ width _ o = _
  omega

end Lemmata.MatmulRank23.Binary
