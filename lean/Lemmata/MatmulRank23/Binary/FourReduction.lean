module

public import Lemmata.MatmulRank23.Binary.PrivateColumn
public import Lemmata.MatmulRank23.Binary.TripleDefect
public import Lemmata.MatmulRank23.Binary.FromCaps
public import Lemmata.MatmulRank23.Binary.PencilTen

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {q z : Axis → I → F₂}
    {D : Code F₂ I} {n : Axis × Axis → I → F₂}
variable {a b : PlaneRows F₂ I} {s o : Finset I} {v : Pair} {l : Vec} {p : Axis}

theorem dual_axis {f : Axis → Vec} (hf : LinearIndependent F₂ f) :
    ∃ g : Axis → Vec, ∀ i j, f i ⬝ᵥ g j = if i = j then 1 else 0 := by
  let L : Vec → Vec := fun y i => f i ⬝ᵥ y
  have he : rows f = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [rows,finrank_span_eq_card hf,finrank_pi])
  have hi : Function.Injective L := by
    intro x y heq
    have hh (i) : (x-y) ⬝ᵥ f i = 0 := by
      rw [dotProduct_comm,dotProduct_sub]
      exact sub_eq_zero.mpr (congrFun heq i)
    funext j
    have := dot_zero_rows hh (show Pi.single j 1 ∈ rows f by rw [he];trivial)
    simpa [dotProduct_single,sub_eq_zero] using this
  choose g hg using fun j => Finite.surjective_of_injective hi (Pi.single j 1)
  exact ⟨g,fun i j => (congrFun (hg j) i).trans (by simp [Pi.single_apply])⟩

def narrowWord (a : PlaneRows F₂ I) (f : Axis → Vec) (i : Axis) :=
  shade a (simpleLabel (dir i) (f i))

omit [DecidableEq I] in
theorem Slice.dual_probe (h : Slice a b n q) {f g : Axis → Vec}
    (hd : ∀ i j, f i ⬝ᵥ g j = if i = j then 1 else 0)
    (r i j k l : Axis) :
    (narrowWord a f i * probe b (normal r) j) ⬝ᵥ column n (g k) l =
      if r ≠ i ∧ i = k ∧ j = l then 1 else 0 := by
  have hh : narrowWord a f i ∈ plane a := shade_range ▸ LinearMap.mem_range_self _ _
  rw [h.probe_column hh,narrowWord,h.paint_shade,simple_apply,unit_dir,smul_dotProduct,hd]
  split_ifs <;> simp_all only [one_smul,zero_smul] <;> tauto

omit [DecidableEq I] in
theorem Slice.narrow_min (h : Slice a b n q) {f g : Axis → Vec}
    (hd : ∀ i j, f i ⬝ᵥ g j = if i = j then 1 else 0)
    (i : Axis) : 3 ≤ (support (narrowWord a f i)).card := by
  let r := i.succAbove 0
  let w := narrowWord a f i
  have hw : w ∈ plane a := shade_range ▸ LinearMap.mem_range_self _ _
  have he : response b n (normal r) (g i) w ≠ 0 := by
    change (w * probe b (normal r) 0) ⬝ᵥ column n (g i) 0 ≠ 0
    rw [show w = narrowWord a f i from rfl,h.dual_probe hd,ite_eq_left ⟨Fin.succAbove_ne _ _,rfl,rfl⟩]
    exact one_ne_zero
  exact (h.respond_width hw he (s := support w) (fun j hj _ =>
    mul_eq_zero_of_left (not_not.mp (mt mem_support.mpr hj)) _)).trans (width_le_card _ _)

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {q z : Axis → I → F₂}
    {D : Code F₂ I} {n : Axis × Axis → I → F₂}
variable {a b : PlaneRows F₂ I} {s o : Finset I} {v : Pair} {l : Vec} {p : Axis}

theorem Slice.remove_tight (h : Slice a b n q) {f g : Axis → Vec}
    (hd : ∀ i j, f i ⬝ᵥ g j = if i = j then 1 else 0)
    (hs : ∀ i, support (narrowWord a f i) ⊆ s)
    {r : Axis} (ht : Tight b q r (narrowWord a f r)) :
    let t := s \ support (narrowWord a f r)
    6 + width (rows (column n (g r))) t ≤ t.card := by
  intro t
  let m (j : ShortIndex) := narrowWord a f (r.succAbove j.1) * probe b (normal r) j.2
  let X := onSet m t
  let Y (j : ShortIndex) := restrict F₂ t (column n (g (r.succAbove j.1)) j.2)
  have he (j : ShortIndex) (i) (hi : i ∉ t) : m j i = 0 := by
    by_cases hi' : i ∈ s
    · have hh : i ∈ support (narrowWord a f r) :=
        not_not.mp fun hn => hi (mem_sdiff.mpr ⟨hi',hn⟩)
      exact mul_eq_zero_of_right _ (ht _ (mem_support.mp hh) (.inl j.2))
    exact mul_eq_zero_of_left (not_not.mp fun hn => hi' (hs _ (mem_support.mpr hn))) _
  have hx (j : ShortIndex) (k l : Axis) :
      X j ⬝ᵥ restrict F₂ t (column n (g k) l) =
      if r.succAbove j.1 = k ∧ j.2 = l then 1 else 0 := by
    change restrict F₂ t (m j) ⬝ᵥ _ = _
    rw [restricted_dot,sum_subset (subset_univ t) (by intro i _ hi; simp [he _ _ hi])]
    change m j ⬝ᵥ column n (g k) l = _
    simp only [m,h.dual_probe hd,ne_eq,(Fin.succAbove_ne r j.1).symm,not_false_eq_true,true_and]
  have hxy (j k) : X j ⬝ᵥ Y k = if j = k then 1 else 0 := by
    simp only [Y,hx,Fin.succAbove_right_injective.eq_iff,Prod.ext_iff]
  let Q := puncture (rows (column n (g r))) t
  have hq (j) : ∀ w ∈ Q, X j ⬝ᵥ w = 0 := by
    unfold Q
    rw [← rows_onSet]
    intro w hw
    apply dot_zero_rows _ hw
    intro k
    simp [onSet,hx,Fin.succAbove_ne]
  have hh := (rows Y ⊔ Q : Code F₂ t).finrank_le
  rw [dual_extra hxy hq,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,finrank_pi,
    Fintype.card_coe] at hh
  exact hh

theorem Rich.no_tight (hr : Rich b n s) (h : Slice a b n q) (hc : s.card ≤ 10)
    {f : Axis → Vec} (hf : LinearIndependent F₂ f) (hs : ∀ i, support (narrowWord a f i) ⊆ s)
    (r : Axis) : ¬Tight b q r (narrowWord a f r) := by
  intro ht
  obtain ⟨g,hg⟩ := dual_axis hf
  have hh := h.remove_tight hg hs ht
  dsimp only at hh
  have hw := hr (normal r) ((by decide : ∀ i, normal i ≠ 0) r) (s \ support (narrowWord a f r))
    (fun i hi hn j => ht _ (mem_support.mp (not_not.mp fun hu => hn (mem_sdiff.mpr ⟨hi,hu⟩))) (.inl j))
    (g r) (by intro hz; have := hg r r; simp [hz] at this)
  have := h.narrow_min hg r
  rw [card_sdiff_of_subset (hs _)] at hh
  omega

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}

theorem Oriented.no_rich (h : Oriented d a b c) (hp : u p = 1) (hc : s.card ≤ 10)
    (hs : width (plane (projected d a u p)) sᶜ ≤ 3) :
    ¬Rich (shortSide d b p) (table d c) s := by
  intro hr
  have H := h.slice hp
  let m := projected d a u p
  have hn := hr.full H hc hs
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
  exact ht.elim (hr.no_tight H hc hv he 0) (hr.no_tight H hc hv he 1)

theorem Oriented.exterior_min {k : ℕ} (h : Oriented d a b c) (hp : u p = 1)
    (hf : BlockFloor a 4 k) (hd : width (plane (projected d a u p)) s ≤ 3)
    {w} (hw : w ∈ puncture (plane (projected d a u p)) s) (hne : w ≠ 0) :
    s.card + k ≤ (support w).card + 22 := by
  let D := puncture (plane (projected d a u p)) s
  let t := (support w)ᶜ
  have hh : w ∈ shorten D t :=
    mem_shorten.mpr ⟨hw,fun j hj => by simpa [t] using hj⟩
  have hl := Submodule.finrank_eq_zero.not.mpr (show shorten D t ≠ ⊥ by
    intro hz; exact hne (by simpa [hz] using hh))
  have hu : width D t + finrank F₂ (shorten D t) ≤ 3 := (map_dim _ _).le.trans hd
  by_contra! hlt
  have ht := h.width_floor hp hf (s := t.image Subtype.val) (by
    rw [card_image_of_injective _ Subtype.val_injective]
    have := card_compl_add_card (support w)
    rw [Fintype.card_coe] at this
    unfold t; omega)
  have hv : width (plane (projected d a u p)) (t.image Subtype.val) ≤ width D t := width_image _ _ _
  omega

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}

theorem Oriented.interior_nine (h : Oriented d a b c) (hu : u ≠ 0) (hf : BlockFloor a 4 14) :
    (silent b (rulingSpace d u)).card ≤ 9 := by
  by_contra! hlt
  let o := (silent b (rulingSpace d u))ᶜ
  obtain ⟨p,hp⟩ := Function.ne_iff.mp hu
  have hp := (bits _).resolve_left hp
  have hs : o.card = 12 := by
    have := (h.cycle.cycle.global (fun h => h.physical_ten)) _ ⟨d,u,hu,rfl⟩
    unfold o
    rw [card_compl,Fintype.card_fin];unfold rulingSpace at *;omega
  let m := projected d a u p
  let D := puncture (plane m) o
  have e : Exterior (lost d b u) o := ruling_exterior _ _ _
  have H := h.slice hp
  have P := h.pivot hp
  have hh : width (plane m) o = 3 := by
    have := h.width_floor hp hf (s := o) (by omega)
    have h1 := (e.cost H P).1.trans (e.cost H P).2
    unfold m;omega
  have ht : o.card ≤ width (plane m) o + 9 := by omega
  have hd : Stable (onSet (lost d b u) o) D := (e.tight H P ht).1
  have hr : Round (onSet (lost d b u) o) D 4 := by
    apply hd.round
    · intro w hw hn
      have := h.exterior_min hp hf hh.le hw hn
      omega
    intro x
    have := (h.cycle.cycle.global (fun h => h.pencil_eight)).group_size hu e x
    omega
  have he : finrank F₂ D = 3 := hh
  have heq := hr.eq hd (P.restrict_to e.off) (by rw [Fintype.card_coe,hs,he]) he.le
  exact h.no_rich hp (s := oᶜ) (by rw [card_compl,Fintype.card_fin,hs])
    (by rw [compl_compl]; exact hh.le) (e.rich H P ht heq)

theorem nine_physical (hf : Globally (fun a => BlockFloor a 4 14)) :
    Globally (fun a => PhysicalBound a 9) := by
  rintro a b c h _ ⟨d,u,hu,rfl⟩
  cases d
  · exact h.rotate.rotate.backward.interior_nine hu (hf h.rotate.rotate)
  · exact h.rotate.orient.interior_nine hu (hf h.rotate)

theorem stage_two (hf : Globally (fun a => BlockFloor a 4 14)) : Stage 2 :=
  ⟨Or.inr rfl,hf,nine_physical hf,fun h => h.pencil_eight⟩

theorem middle_of_fourteen (hf : Globally (fun a => BlockFloor a 4 14)) :
    Globally Middle := (stage_two hf).to_middle

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

open TensorRank

theorem BlockFloor.weaken {a : Labels} {k m n : ℕ} (h : BlockFloor a k m)
    (hm : n ≤ m) : BlockFloor a k n :=
  fun d x hx T ht hd => (Nat.add_le_add_left hm _).trans (h d x hx T ht hd)

theorem rank_of_fifteen (hf : Globally (fun a => BlockFloor a 4 15)) :
    23 ≤ Tensor.rank (matmulTensor 3) := by
  have hm : Globally Middle := middle_of_fourteen (fun h => (hf h).weaken (by decide))
  exact rank_of_three_caps fun _ _ _ h =>
    ⟨(hm h).three,(hm h).four,(hf h).capacity (by decide) (by decide)⟩

/-- It suffices to exclude a block with four independent tests
supported on thirteen or fourteen positions. -/
theorem rank_iff_fifteen :
    23 ≤ Tensor.rank (matmulTensor 3) ↔ Globally (fun a => BlockFloor a 4 15) := by
  refine ⟨fun h _ _ _ hd => ?_,rank_of_fifteen⟩
  have := (Tensor.rank_le_iff _ _).mpr ((rankLE_iff_decomposes 3 22).mpr ⟨_,_,_,hd⟩)
  omega

end Lemmata.MatmulRank23.Binary
