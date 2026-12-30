module

public import Lemmata.MatmulRank23.Binary.NineStable
public import Lemmata.MatmulRank23.Binary.TripleDefect

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {q z : Axis → I → F₂}
    {D : Code F₂ I} {n : Axis × Axis → I → F₂}
variable {a b : PlaneRows F₂ I} {s o : Finset I} {v : Pair} {l : Vec} {p : Axis}

theorem Slice.nine_tight (h : Slice a b n q) {f : Axis → Vec} (hf : LinearIndependent F₂ f)
    (hs : ∀ i, support (narrowWord a f i) ⊆ s) (hc : s.card = 9)
    {r : Axis} (ht : Tight b q r (narrowWord a f r)) :
    NeedsColumn b n sᶜ := by
  obtain ⟨g,hg⟩ := dual_axis hf
  have hn : g r ≠ 0 := by intro hz; have := hg r r; simp [hz] at this
  obtain ⟨l,hl⟩ := Function.ne_iff.mp hn
  refine ⟨g r,l,normal r,(bits _).resolve_left hl,(by decide : ∀ i, normal i ≠ 0) r,?_⟩
  intro i hi
  by_cases hh : i ∈ support (narrowWord a f r)
  · exact .inl (fun j => ht _ (mem_support.mp hh) (.inl j))
  right
  have he := h.remove_tight hg hs ht
  dsimp only at he
  have := h.narrow_min hg r
  rw [card_sdiff_of_subset (hs _)] at he
  let t := s \ support (narrowWord a f r)
  have hz : width (rows (column n (g r))) t = 0 := by unfold t; omega
  rw [width,← rows_onSet,Submodule.finrank_eq_zero] at hz
  intro j
  have hj := row_mem (onSet (column n (g r)) t) j
  rw [hz,Submodule.mem_bot] at hj
  exact congrFun hj ⟨i,mem_sdiff.mpr ⟨by simpa using hi,hh⟩⟩

theorem Slice.nine_narrow (h : Slice a b n q) (hs : width (plane a) sᶜ ≤ 3)
    (hc : s.card = 9) (hn : width (rows n) s < 9) : NeedsColumn b n sᶜ := by
  obtain ⟨l,p,hp,t,ht,he⟩ := h.triple_jet hs hn
  have hh := card_le_card ht
  have hz : width (rows (column n l)) s = 0 := by rw [← eq_of_subset_of_card_le ht (by omega)]; omega
  rw [width,← rows_onSet,Submodule.finrank_eq_zero] at hz
  refine ⟨l,p,1,hp,one_ne_zero,fun i hi => .inr fun j => ?_⟩
  have hj := row_mem (onSet (column n l) s) j
  rw [hz,Submodule.mem_bot] at hj
  exact congrFun hj ⟨i,by simpa using hi⟩

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}

theorem Oriented.column_needed (h : Oriented d a b c) (hp : u p = 1) (hc' : s.card = 9)
    (hs : width (plane (projected d a u p)) sᶜ ≤ 3) :
    NeedsColumn (shortSide d b p) (table d c) sᶜ := by
  have hc : s.card ≤ 10 := by omega
  have H := h.slice hp
  let m := projected d a u p
  by_cases hn : 9 ≤ width (rows (table d c)) s
  swap
  · exact H.nine_narrow hs hc' (by omega)
  have hd : 3 ≤ finrank F₂ (shorten (plane m) sᶜ) := by
    have hh : width (plane m) sᶜ + finrank F₂ (shorten (plane m) sᶜ) = 6 :=
      (map_dim _ _).trans H.dim
    unfold m at *; omega
  obtain ⟨f,hf⟩ := h.dyad_basis hp hc hn hd
  have hv := H.triple_frame hc hn hd hf
  have hm (i) : narrowWord m f i ∈ shorten (plane m) sᶜ :=
    hf ▸ (row_mem (fun i => narrowWord m f i) i)
  have he (i) : support (narrowWord m f i) ⊆ s := by
    intro j hj
    exact not_not.mp fun ht => mem_support.mp hj ((mem_shorten.mp (hm i)).2 _ (mem_compl.mpr ht))
  have hh (i) : SupportedOn s (narrowWord m f i) :=
    fun j hj => (mem_shorten.mp (hm i)).2 _ (mem_compl.mpr hj)
  have ht := h.one_defect hp hc hn (show (0 : Axis) ≠ 1 by decide)
    (f := f 0) (g := f 1) rfl rfl (hh _) (hh _)
  exact ht.elim (H.nine_tight hv he hc') (H.nine_tight hv he hc')

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}

theorem Oriented.nine_product (h : Oriented d a b c) (hp : u p = 1)
    (hs : s = silent b (rulingSpace d u)) (hc : s.card = 9)
    (hw : width (plane (projected d a u p)) sᶜ ≤ 3) :
    let D := puncture (plane (projected d a u p)) sᶜ
    let q := onSet (lost d b u) sᶜ
    finrank F₂ D = 3 ∧ ¬Stable q D ∧ rows q * D = perp (rows (onSet (table d c) sᶜ)) ∧
    finrank F₂ (rows q * D) = 4 := by
  intro D q
  have he : sᶜ.card = 13 := by rw [card_compl,Fintype.card_fin,hc]
  have e : Exterior (lost d b u) sᶜ := by rw [hs];exact ruling_exterior _ _ _
  have hu : u ≠ 0 := fun h => one_ne_zero (hp.symm.trans (congrFun h p))
  have hf : BlockFloor a 4 13 := h.global fun H => H.block_thirteen
  have hd : finrank F₂ D = 3 := by
    have := h.width_floor hp hf (s := sᶜ) (by omega)
    exact le_antisymm hw (by change 3 ≤ width _ _;omega)
  have H := h.slice hp
  have P := h.pivot hp
  have hn : ¬Stable q D := by
    apply e.no_stable H P he hd _ _ (h.column_needed hp hc hw)
    · intro w hw' hn
      have := h.exterior_min hp hf hw hw' hn
      omega
    intro x
    have := (h.cycle.cycle.global (fun h => h.pencil_eight)).group_size hu e x
    omega
  have hi := perp_dim (rows (onSet (table d c) sᶜ))
  rw [(P.restrict_to e.off).dim,Fintype.card_coe,he] at hi
  have hh : finrank F₂ (rows q * D) ≤ finrank F₂ (perp (rows (onSet (table d c) sᶜ))) :=
    Submodule.finrank_mono (e.orthogonal H)
  have hm : 4 ≤ finrank F₂ (rows q * D) := by
    by_contra! hlt
    exact hn fun i _ hx => e.cover.split (by change finrank F₂ (rows q * D) ≤ _;omega) i hx
  exact ⟨hd,hn,Submodule.eq_of_le_of_finrank_le (e.orthogonal H) (by omega),by omega⟩

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {q z : Axis → I → F₂}
    {D : Code F₂ I} {n : Axis × Axis → I → F₂}
variable {a b : PlaneRows F₂ I} {s o : Finset I} {v : Pair} {l : Vec} {p : Axis}
variable {x : Vec}

omit [DecidableEq I] [Fintype I] in
theorem rectangle_in (x l : Vec) : rectangle n l x ∈ rows (fun i => rectangle n (Pi.single i 1) x) := by
  let f := fun i => rectangle n (Pi.single i 1) x
  have he : rectangle n l x = ∑ i, l i • f i := by
    simp [f,rectangle,column,Finset.smul_sum,Pi.single_apply,ite_smul]
    rw [sum_comm]
    simp only [smul_smul,mul_comm]
  rw [he]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (row_mem f i))

theorem Pivot.kill_other (hp : Pivot z q n) (hn : Stable q (rows n))
    (hw : 3 ≤ width (rows n) (group q x)) (l : Vec) :
    ∀ i ∉ group q x, rectangle n l x i = 0 := by
  let f := fun i => rectangle n (Pi.single i 1) x
  let g := group q x
  let C := shorten (rows n) gᶜ
  have he : C ≤ rows f := by
    intro w hw
    obtain ⟨hm,hz⟩ := mem_shorten.mp hw
    rw [hp.reconstruct (x := x) hm (fun j hj => hz _ (mem_compl.mpr hj))]
    exact rectangle_in _ _
  have hh : puncture (rows n) g ≤ puncture C g := by
    rintro _ ⟨w,hw,rfl⟩
    refine ⟨mask g w,mem_shorten.mpr ⟨hn.localize x hw,fun i hi =>
      by simp [mask,mem_compl.mp hi]⟩,?_⟩
    funext j
    exact ite_eq_left j.property
  have ha : finrank F₂ (rows f) ≤ 3 := rows_card f
  have ht := Submodule.eq_of_le_of_finrank_le he (ha.trans (hw.trans
    ((Submodule.finrank_mono hh).trans (width_le C g))))
  have hv : rectangle n l x ∈ C := by rw [ht]; exact rectangle_in _ _
  exact fun i hi => (mem_shorten.mp hv).2 i (mem_compl.mpr hi)

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {q z : Axis → I → F₂}
    {D : Code F₂ I} {n : Axis × Axis → I → F₂}
variable {a b : PlaneRows F₂ I} {s o : Finset I} {v : Pair} {l : Vec} {p : Axis}
variable {x : Vec}

theorem Stable.group_bound (hn : Stable q (rows n)) (hx : x ≠ 0)
    (ho : rows q * D ≤ perp (rows n)) :
    width D (group q x) + width (rows n) (group q x) ≤ (group q x).card := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  have hj := (bits _).resolve_left hj
  apply width_orthogonal
  intro w hw v hv
  have hh := mem_perp.mp (ho (Submodule.mul_mem_mul (row_mem q j) hw)) _
    (hn.localize x hv)
  rw [dotProduct] at hh
  refine Eq.trans ?_ hh
  have hz (i) (hi : i ∉ group q x) : mask (group q x) v i * (q j * w) i = 0 := by simp [mask,hi]
  rw [← sum_subset (subset_univ (group q x)) (by intro i _ hi;exact hz i hi)]
  apply sum_congr rfl
  intro i hi
  have he : q j i = 1 := (congrFun (mem_group.mp hi) j).trans hj
  simp [mask,hi,he]

theorem Supply.missing_extra {d : Fin 2 → I → F₂} (h : Supply d b n l)
    (hx : x ≠ 0) (hs : ∀ i ∉ s, rectangle n l x i = 0)
    (hd : ∀ r, d r ∈ D) {w : I → F₂} (hw : w ∈ D)
    (he : ∃ i ∈ s, w i ≠ 0) (hz : ∀ r j, (w * b r j) ⬝ᵥ rectangle n l x = 0) :
    3 ≤ width D s := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  have hj := (bits _).resolve_left hj
  let X := fun r => restrict F₂ s (b r j * rectangle n l x)
  let Y := onSet d s
  have hf (r) (z : I → F₂) : X r ⬝ᵥ restrict F₂ s z = (z * b r j) ⬝ᵥ rectangle n l x := by
    unfold X
    rw [restricted_dot,sum_subset (subset_univ s) (by intro i _ hi; simp [hs i hi])]
    simp [dotProduct,mul_left_comm,mul_comm,mul_assoc]
  have hxy (r t) : X r ⬝ᵥ Y t = if r = t then 1 else 0 := by
    unfold Y onSet
    rw [Function.comp_apply,hf,h.dual,hj];simp [eq_comm]
  let Q := Submodule.span F₂ {restrict F₂ s w}
  have hh : rows Y ⊔ Q ≤ puncture D s :=
    sup_le (Submodule.span_le.mpr (by rintro _ ⟨r,rfl⟩;exact ⟨_,hd r,rfl⟩))
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨_,hw,rfl⟩))
  have hc (r) : ∀ z ∈ Q, X r ⬝ᵥ z = 0 := by
    intro z h
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp h
    simp [dotProduct_smul,hf,hz]
  obtain ⟨i,hi,hi'⟩ := he
  have ht := Submodule.finrank_mono hh
  have hq : finrank F₂ Q = 1 := finrank_span_singleton (fun h => hi' (congrFun h ⟨i,hi⟩))
  rw [dual_extra hxy hc,hq,Fintype.card_fin] at ht
  exact ht

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {q z : Axis → I → F₂}
    {D : Code F₂ I} {n : Axis × Axis → I → F₂}
variable {a b : PlaneRows F₂ I} {s o : Finset I} {v : Pair} {l : Vec} {p : Axis}
variable {x : Vec}

theorem Supply.missing_not_split {d : Fin 2 → I → F₂} (h : Supply d b n l)
    (hp : Pivot z q n) (hu : (group q x).card ≤ 5)
    (hn : 3 ≤ width (rows n) (group q x)) (hx : x ≠ 0)
    (ho : rows q * D ≤ perp (rows n)) (hd : ∀ r, d r ∈ D)
    {w : I → F₂} (hw : w ∈ D) (he : ∃ i ∈ group q x, w i ≠ 0)
    (hz : ∀ r j, (w * b r j) ⬝ᵥ rectangle n l x = 0) : ¬Stable q (rows n) := by
  intro hs
  have := h.missing_extra hx (hp.kill_other hs hn l) hd hw he hz
  have := hs.group_bound hx ho
  omega

theorem Slice.missing_word (h : Slice a b n q) (_hl : l p = 1)
    (hc : ∀ j k, k ∉ o → column n l j k = 0) {w} (hw : w ∈ puncture (plane a) o)
    (ht : width (rows (column (onSet n o) l)) (support w) < 3) (x : Vec) :
    ∀ r j, (w * onSet (b r) o j) ⬝ᵥ rectangle (onSet n o) l x = 0 := by
  obtain ⟨u,hu,rfl⟩ := hw
  intro r j
  rw [h.outside_column hc hu]
  suffices hh : paint b n u r ⬝ᵥ l = 0 by rw [hh,mul_zero]
  by_contra hn
  let S := support (restrict F₂ o u)
  let Y := onSet (column (onSet n o) l) S
  let X := fun j => restrict F₂ S (restrict F₂ o u * onSet (b r) o j)
  have he (j k) : X j ⬝ᵥ Y k = if j = k then 1 else 0 := by
    have hh := h.outside_column hc hu (Pi.single k 1) r j
    rw [(bits _).resolve_left hn] at hh
    simp [rectangle,Pi.single_apply,eq_comm] at hh
    unfold X Y onSet
    rw [Function.comp_apply,Function.comp_apply,restricted_dot,sum_subset (subset_univ S)
      (by intro i _ hi;have : restrict F₂ o u i = 0 := by simpa [S] using hi
          simp [this])]
    exact hh.symm
  have h1 : finrank F₂ (rows Y) < 3 := by rw [width,← rows_onSet] at ht;exact ht
  rw [dual_dim he,Fintype.card_fin] at h1
  omega

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {T : Space} {l : Vec} {r : Axis}

structure NinePair (d : Bool) (a b c : Labels) (u : Vec) (p : Axis) (T : Space)
    (s : Positions) (l : Vec) (r : Axis) : Prop where
  scheme : ExactBlock d a b c u p T s 13
  narrow : Narrow (projected d a u p) s l r
  seven : width (rows (table d c)) s = 7
  same : silent b (rulingSpace d u) = silent c (rulingSpace (!d) l)
  size : (silent b (rulingSpace d u)).card = 9
  sub : silent b (rulingSpace d u) ⊆ s
  bound : Globally (fun a => PhysicalBound a 9)

namespace NinePair
variable (h : NinePair d a b c u p T s l r)
include h

theorem unit : l ≠ 0 := fun e => one_ne_zero (h.narrow.pivot.symm.trans (congrFun e r))

theorem column : width (rows (lost (!d) c l)) s ≤ 1 := by
  have hh := (h.scheme.scheme.slice h.scheme.pivot).square_lower h.narrow
  rw [show Code.column (table d c) l = lost (!d) c l from funext (column_lost d c l)] at hh
  have := h.seven; omega

theorem outside : (movingSet d b u).card = 13 := by
  rw [moving_eq,card_compl,Fintype.card_fin,h.size]

theorem width_three : width (plane (projected d a u p)) (movingSet d b u) = 3 := by
  rw [moving_eq]
  exact (h.scheme.scheme.coincident h.scheme.pivot h.unit h.size.ge (Subset.refl _) h.same.le rfl).2

theorem zero : ∀ j k, k ∉ movingSet d b u → Code.column (table d c) l j k = 0 := by
  intro j k hk
  rw [moving_eq,h.same,notMem_compl] at hk
  rw [← compl_compl (silent _ _),← moving_eq,movingSet,compl_compl] at hk
  rw [column_lost]
  exact congrFun (mem_group.mp hk) j

theorem word :
    let o := movingSet d b u
    let D := puncture (plane (projected d a u p)) o
    ∃ w ∈ D, w ≠ 0 ∧ (support w).card = 4 ∧ (support w).image Subtype.val ⊆ s := by
  intro o D
  let v := univ.filter (fun i : o => i.val ∉ s)
  have he : v.image Subtype.val = sᶜ := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact mem_compl.mpr (mem_filter.mp hj).2
    intro hi
    have hh : i ∈ o := by unfold o;rw [moving_eq];exact mem_compl.mpr fun h1 => mem_compl.mp hi (h.sub h1)
    exact mem_image.mpr ⟨⟨i,hh⟩,mem_filter.mpr ⟨mem_univ _,mem_compl.mp hi⟩,rfl⟩
  have hl : width D v ≤ 2 := by
    change width (puncture (rows (flat _)) _) _ ≤ _
    rw [← rows_onSet,width_image_eq,he]
    exact h.scheme.plane.1
  obtain ⟨w,hw,hn,hz⟩ := lost_word (hl.trans_lt (lt_of_lt_of_eq (by decide : 2 < 3) h.width_three.symm))
  have hs : support w ⊆ vᶜ := fun i hi => mem_compl.mpr fun he => mem_support.mp hi (hz i he)
  have hc := card_le_card hs
  have hv := card_image_of_injective v Subtype.val_injective
  rw [he,card_compl,Fintype.card_fin,h.scheme.size] at hv
  rw [card_compl,Fintype.card_coe,show o.card = 13 from h.outside] at hc
  have hh := h.scheme.scheme.exterior_min h.scheme.pivot (h.scheme.scheme.global h.scheme.bound)
    h.width_three.le hw hn
  rw [h.outside] at hh
  refine ⟨_,hw,hn,by omega,?_⟩
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact not_not.mp fun ht => mem_compl.mp (hs hj) (mem_filter.mpr ⟨mem_univ _,ht⟩)
end NinePair

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {T : Space} {l : Vec} {r : Axis}
namespace NinePair
variable (h : NinePair d a b c u p T s l r)
include h

theorem point : ∃ x : Vec, x ≠ 0 ∧ ∀ i ∈ s ∩ movingSet d b u, Code.point (lost d b u) i = x := by
  have hh : (s ∩ movingSet d b u).Nonempty := by
    obtain ⟨w,_,hn,_,hs⟩ := h.word
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    exact ⟨i.val,mem_inter.mpr ⟨hs (mem_image_of_mem _ (mem_support.mpr hi)),i.property⟩⟩
  obtain ⟨i,hi⟩ := hh
  let D := puncture (rows (lost d b u)) s
  have hc (i) (hi : i ∈ s ∩ movingSet d b u) :
      ∃ w ∈ D, w ⟨i,(mem_inter.mp hi).1⟩ ≠ 0 := by
    obtain ⟨k,hk⟩ := Function.ne_iff.mp (mem_movingSet.mp (mem_inter.mp hi).2)
    exact ⟨_,⟨_,row_mem _ k,rfl⟩,hk⟩
  refine ⟨_,mem_movingSet.mp (mem_inter.mp hi).2,fun j hj => funext fun k => ?_⟩
  exact constant_entry (h.scheme.thirteen rfl).1.le (hc _ hj) (hc _ hi) ⟨_,row_mem _ k,rfl⟩

theorem cross :
    let o := movingSet d b u
    ¬Stable (onSet (lost d b u) o) (rows (onSet (table d c) o)) := by
  intro o
  let q := onSet (lost d b u) o
  let n := onSet (table d c) o
  have H := h.scheme.scheme
  have e : Exterior (lost d b u) o := by unfold o;rw [moving_eq];exact ruling_exterior _ _ _
  have P := (H.pivot h.scheme.pivot).restrict_to e.off
  have A := H.slice h.scheme.pivot
  obtain ⟨x,hx,hx'⟩ := h.point
  obtain ⟨w,hw,hn,hc,he⟩ := h.word
  have hs : support w ⊆ group q x :=
    fun i hi => mem_group.mpr (hx' i.val (mem_inter.mpr ⟨he (mem_image_of_mem _ hi),i.property⟩))
  have hu : (group q x).card ≤ 5 := by
    have hh := (H.cycle.cycle.global (fun h => h.pencil_eight)).group_size h.scheme.unit e x
    change (group q x).card + 8 ≤ o.card at hh
    have : o.card = 13 := h.outside
    omega
  have ht : DistinctOn n (group q x) := H.exterior_unique h.scheme.unit
    (by rw [h.outside]; exact h.bound) rfl x
  have hf : 3 ≤ width (rows n) (group q x) := by
    have := card_le_card hs
    have hh := distinct_bound ht (fun i _ => H.table_cover _ i)
    by_contra! hlt
    have : 2 ^ width (rows n) (group q x) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hd : width (rows (Code.column n l)) (support w) < 3 := by
    have hb : Code.column n l = onSet (lost (!d) c l) o := by
      rw [← show Code.column (table d c) l = lost (!d) c l from funext (column_lost d c l)]
      funext j
      simp [n,Code.column,onSet,map_sum]
    rw [hb,width_image_eq]
    exact (width_mono _ he).trans_lt (h.column.trans_lt (by decide))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  exact (A.supply h.narrow.pivot h.zero).missing_not_split P hu hf hx (e.orthogonal A)
    (fun r => ⟨_,row_mem (flat _) (r,_),rfl⟩) hw ⟨i,hs (mem_support.mpr hi),hi⟩
    (A.missing_word h.narrow.pivot h.zero hw hd x)
end NinePair

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {q z : Axis → I → F₂}
    {D : Code F₂ I} {n : Axis × Axis → I → F₂}
variable {a b : PlaneRows F₂ I} {s o : Finset I} {v : Pair} {l : Vec} {p : Axis}

omit [DecidableEq I] in
theorem crossing_part (hc : Covers q) (hd : finrank F₂ D = 3)
    (hu : finrank F₂ (rows q * D) = 4) (hn : ¬Stable q (rows q * D)) :
    ∃ B ≤ D, Stable q B ∧ 2 ≤ finrank F₂ B := by
  obtain ⟨r,h1,h2,hh⟩ := crossing_cut hc (D := D) (by omega) hn
  let L := cutCode D r
  let R := cutCode D (1-r)
  have he : L ⊓ R = ⊥ := by
    refine eq_bot_iff.mpr fun w hw => ?_
    have hl := (mem_cutCode.mp hw.1).2
    have hr := (mem_cutCode.mp hw.2).2
    rw [sub_mul,one_mul,hl,sub_self] at hr
    exact hr.symm
  refine ⟨L ⊔ R,sup_le inf_le_left inf_le_left,?_,?_⟩
  · intro j w hw
    obtain ⟨v,hv,u,hu,rfl⟩ := Submodule.mem_sup.mp hw
    rw [mul_add]
    exact Submodule.mem_sup.mpr ⟨_,h1 j _ hv,_,h2 j _ hu,rfl⟩
  have ht := Submodule.finrank_sup_add_finrank_inf_eq L R
  rw [he,finrank_bot] at ht
  unfold L R at *
  omega

theorem crossing_other (hc : Covers q) (hd : finrank F₂ D = 3)
    (hu : finrank F₂ (rows q * D) = 4) (hn : ¬Stable q (rows q * D))
    (hl : ∀ w ∈ D, w ≠ 0 → 4 ≤ (support w).card)
    (hm : ∀ x, (group q x).card ≤ 5) (x : Vec) :
    ∃ y ≠ x, ∃ w ∈ D, w ≠ 0 ∧ support w ⊆ group q y := by
  obtain ⟨B,hb,hs,h2⟩ := crossing_part hc hd hu hn
  have hw := hs.local_dimension (fun w h => hl _ (hb h)) hm x
  obtain ⟨w,hw,hn,hz⟩ := lost_word (hw.trans_lt h2)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  refine ⟨point q i,fun e => hi (hz i (mem_group.mpr e)),_,hb (hs.localize (point q i) hw),?_,?_⟩
  · exact fun e => hi (by simpa [mask] using congrFun e i)
  rw [mask_support]
  exact inter_subset_right

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {q z : Axis → I → F₂}
    {D : Code F₂ I} {n : Axis × Axis → I → F₂}
variable {a b : PlaneRows F₂ I} {s o : Finset I} {v : Pair} {l : Vec} {p : Axis}

theorem Slice.only_one (h : Slice a b n q) (hl : l p = 1)
    (hc : ∀ j k, k ∉ o → column n l j k = 0)
    (hd : width (plane a) o = 3)
    {w v : o → F₂} (hw : w ∈ puncture (plane a) o) (hv : v ∈ puncture (plane a) o)
    (ht : width (rows (column (onSet n o) l)) (support w) < 3)
    (hu : width (rows (column (onSet n o) l)) (support v) < 3)
    (hn : w ≠ 0) (hn' : v ≠ 0) : w = v := by
  let D := puncture (plane a) o
  let Q := Submodule.span F₂ ({w,v} : Set (o → F₂))
  let x : Vec := 1
  let X := fun r => onSet (b r) o 0 * rectangle (onSet n o) l x
  let Y := fun r => restrict F₂ o (a r p)
  have he (r t) : X r ⬝ᵥ Y t = if r = t then 1 else 0 := by
    have hh := (h.supply hl hc).dual t r 0 x
    simpa [X,Y,dotProduct,mul_left_comm,mul_comm,mul_assoc,x,eq_comm] using hh
  have hh : rows Y ⊔ Q ≤ D :=
    sup_le (Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩;exact ⟨_,row_mem (flat a) (i,p),rfl⟩))
      (Submodule.span_le.mpr (by rintro _ (rfl|h);exact hw;rw [Set.mem_singleton_iff.mp h];exact hv))
  have hq (r) : ∀ z ∈ Q, X r ⬝ᵥ z = 0 := by
    intro z hz
    obtain ⟨f,g,rfl⟩ := Submodule.mem_span_pair.mp hz
    have hh (y : o → F₂) : X r ⬝ᵥ y = (y * onSet (b r) o 0) ⬝ᵥ rectangle (onSet n o) l x := by
      simp [X,dotProduct,mul_assoc,mul_comm]
    rw [dotProduct_add,dotProduct_smul,dotProduct_smul,hh,hh v,
      h.missing_word hl hc hw ht x,h.missing_word hl hc hv hu x]
    simp
  have hs := Submodule.finrank_mono hh
  rw [dual_extra he hq,Fintype.card_fin] at hs
  have : finrank F₂ D = 3 := hd
  exact unique_word (C := Q) (by omega) (Submodule.subset_span (by simp))
    (Submodule.subset_span (by simp)) hn hn'

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {T : Space} {l : Vec} {r : Axis}
namespace NinePair
variable (h : NinePair d a b c u p T s l r)
include h

theorem another :
    let o := movingSet d b u
    let D := puncture (plane (projected d a u p)) o
    let q := onSet (lost d b u) o
    ∃ y w, w ∈ D ∧ support w ⊆ group q y ∧
      4 ≤ (support w).card ∧ (support w).card ≤ 5 ∧
      (support w).image Subtype.val ⊆ sᶜ ∧
      3 ≤ width (rows (lost (!d) c l)) ((support w).image Subtype.val) := by
  intro o D q
  have H := h.scheme.scheme
  have e : Exterior (lost d b u) o := by unfold o;rw [moving_eq];exact ruling_exterior _ _ _
  have P := (H.pivot h.scheme.pivot).restrict_to e.off
  have A := H.slice h.scheme.pivot
  obtain ⟨x,hx,hx'⟩ := h.point
  obtain ⟨w,hw,hn,hc,he⟩ := h.word
  have hu (x) : (group q x).card ≤ 5 := by
    have hh := (H.cycle.cycle.global (fun h => h.pencil_eight)).group_size h.scheme.unit e x
    change (group q x).card + 8 ≤ o.card at hh
    have : o.card = 13 := h.outside
    omega
  have hl (w) (hw : w ∈ D) (hne : w ≠ 0) : 4 ≤ (support w).card := by
    have := H.exterior_min h.scheme.pivot (H.global h.scheme.bound) h.width_three.le hw hne
    rw [h.outside] at this;omega
  have H1 := H.nine_product h.scheme.pivot (s := silent b (rulingSpace d u)) rfl h.size
    (by rw [← moving_eq];exact h.width_three.le)
  dsimp only at H1
  rw [← moving_eq] at H1
  have hs : ¬Stable q (rows q * D) := by
    intro ht
    have hu := ht.perp_stable
    rw [show rows q * D = _ from H1.2.2.1,perp_perp] at hu
    exact h.cross hu
  obtain ⟨y,hy,v,hv,hv',ht⟩ := crossing_other e.cover h.width_three H1.2.2.2 hs hl hu x
  have hz : (support v).image Subtype.val ⊆ sᶜ := by
    intro i hi
    obtain ⟨i,hii,rfl⟩ := mem_image.mp hi
    exact mem_compl.mpr fun h1 => hy ((mem_group.mp (ht hii)).symm.trans (hx' _ (mem_inter.mpr ⟨h1,i.property⟩)))
  refine ⟨y,v,hv,ht,hl _ hv hv',(card_le_card ht).trans (hu y),hz,?_⟩
  have hb : Code.column (onSet (table d c) o) l = onSet (lost (!d) c l) o := by
    rw [← show Code.column (table d c) l = lost (!d) c l from funext (column_lost d c l)]
    funext j
    simp [Code.column,onSet,map_sum]
  by_contra! hlt
  have hh : w = v := A.only_one h.narrow.pivot h.zero h.width_three hw hv (by
    rw [hb,width_image_eq];exact (width_mono _ he).trans_lt (h.column.trans_lt (by decide)))
    (by rw [hb,width_image_eq];exact hlt) hn hv'
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have hm := mem_image_of_mem (Subtype.val : o → Fin 22) (mem_support.mpr hi)
  exact mem_compl.mp (hz (hh ▸ hm)) (he hm)
end NinePair

end Lemmata.MatmulRank23.Binary
