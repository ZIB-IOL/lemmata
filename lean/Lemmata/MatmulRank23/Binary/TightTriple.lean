module

public import Lemmata.MatmulRank23.Binary.TripleFloor
public import Lemmata.MatmulRank23.Binary.Split
public import Lemmata.MatmulRank23.Binary.PencilFloor
public import Lemmata.MatmulRank23.Binary.CellDual
public import Lemmata.MatmulRank23.Binary.Tile
public import Lemmata.MatmulRank23.Binary.SixCut

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂}

def shade (a : PlaneRows F₂ I) : Label →ₗ[F₂] (I → F₂) where
  toFun X := ∑ p, X p.1 p.2 • flat a p
  map_add' X Y := by simp [add_smul,sum_add_distrib]
  map_smul' t X := by simp [Finset.smul_sum,mul_smul]

def paint (b : PlaneRows F₂ I) (n : Axis × Axis → I → F₂) : (I → F₂) →ₗ[F₂] Label where
  toFun w r i := (w * b r 0) ⬝ᵥ n (i,0)
  map_add' x y := by ext; simp [add_mul,add_dotProduct]
  map_smul' t w := by ext; simp [smul_dotProduct]

omit [Fintype I] in
theorem shade_range : LinearMap.range (shade a) = plane a := by
  ext w
  rw [plane,rows,Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨X,h⟩ => ⟨Function.uncurry X,h⟩,fun ⟨X,h⟩ => ⟨Function.curry X,h⟩⟩

variable (h : Slice a b n q)
include h

theorem Slice.shade_read (X : Label) (r i j) :
    (shade a X * b r j) ⬝ᵥ n (i,j) = X r i := by
  fin_cases r <;> simp [add_mul,add_dotProduct,shade,flat,Finset.sum_mul,sum_dotProduct,smul_dotProduct,h.pairing,
    Prod.ext_iff,Fintype.sum_prod_type,ite_and]

theorem Slice.paint_shade (X : Label) : paint b n (shade a X) = X :=
  funext fun r => funext fun i => h.shade_read X r i 0

theorem Slice.recover_paint {w} (hw : w ∈ plane a) : shade a (paint b n w) = w := by
  rw [← shade_range] at hw
  obtain ⟨X,rfl⟩ := hw
  rw [h.paint_shade]

theorem Slice.paint_apply {w} (hw : w ∈ plane a) (r i j l) :
    (w * b r j) ⬝ᵥ n (i,l) = if j = l then paint b n w r i else 0 := by
  rw [← shade_range] at hw
  obtain ⟨X,rfl⟩ := hw
  by_cases hj : j = l
  · subst l; rw [h.paint_shade,h.shade_read,ite_eq_left rfl]
  simp [shade,flat,Finset.sum_mul,sum_dotProduct,smul_dotProduct,h.pairing,Prod.ext_iff,hj]

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

def pickedRow {I : Type} (b : PlaneRows F₂ I) (v : Vec) (r : Fin 2) :=
  ∑ j, v j • b r j

def SupportedOn {I : Type} (s : Finset I) (x : I → F₂) := ∀ j ∉ s, x j = 0

theorem spare_point {I : Type} [Fintype I] [DecidableEq I] {n : Axis × Axis → I → F₂}
    {s : Finset I} (b : PlaneRows F₂ I) (hc : s.card ≤ 10) (hd : 9 ≤ width (rows n) s) :
    ∃ (v : Vec) (p : Axis), v p = 1 ∧ ∀ w : I → F₂, SupportedOn s w →
      (∀ j, (∀ r, pickedRow b v r j = 0) → w j = 0) →
      (∀ i l, w ⬝ᵥ n (i,l) = 0) → w = 0 := by
  let C := perp (puncture (rows n) s)
  have he := perp_dim (puncture (rows n) s)
  rw [Fintype.card_coe] at he
  have hh : finrank F₂ C ≤ 1 := by unfold width at hd; unfold C; omega
  obtain ⟨j,hj⟩ : ∃ j : s, ∀ y ∈ C, y j = 0 → y = 0 := by
    by_cases hz : ∃ x ∈ C, x ≠ 0
    · obtain ⟨x,hx,hne⟩ := hz
      obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
      exact ⟨j,fun y hy hy' => not_not.mp fun hn =>
        hj ((congrFun (unique_word hh hx hy hne hn) _).trans hy')⟩
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.card by
      have := width_le_card (rows n) s; omega)
    exact ⟨⟨i,hi⟩,fun y hy _ => not_not.mp fun hn => hz ⟨_,hy,hn⟩⟩
  let m := fun r i => b r i j.val
  have ha : finrank F₂ (rows m) ≤ 2 := rows_card m
  have ht := perp_dim (rows m)
  rw [Fintype.card_fin] at ht
  have hu : perp (rows m) ≠ ⊥ := by intro hu; rw [hu,finrank_bot] at ht; omega
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hu
  obtain ⟨p,hp⟩ := Function.ne_iff.mp hne
  refine ⟨v,p,(bits _).resolve_left hp,?_⟩
  intro w hw hh' hz
  have hx : restrict F₂ s w ∈ C := by
    rintro _ ⟨y,hy,rfl⟩
    change restrict F₂ s y ⬝ᵥ restrict F₂ s w = 0
    rw [restricted_dot,sum_subset (subset_univ _) (by intro i _ hi; simp [hw _ hi])]
    change y ⬝ᵥ w = 0
    rw [dotProduct_comm]
    exact dot_zero_rows (m := n) (fun i => hz i.1 i.2) hy
  have hw' := hj _ hx (hh' j fun r => by
    have := mem_perp.mp hv _ (row_mem _ r)
    simpa [dotProduct,pickedRow,m,mul_comm] using this)
  funext i
  by_cases hi : i ∈ s
  · exact congrFun hw' ⟨i,hi⟩
  · exact hw _ hi

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

def readColumn {I : Type} [Fintype I] (n : Axis × Axis → I → F₂) (p : Axis) :
    (I → F₂) →ₗ[F₂] Vec where
  toFun w i := w ⬝ᵥ n (i,p)
  map_add' _ _ := funext fun _ => add_dotProduct _ _ _
  map_smul' _ _ := funext fun _ => smul_dotProduct _ _ _

def Inspects {I : Type} [Fintype I] (s : Finset I) (m : Fin 2 → I → F₂)
    (n : Axis × Axis → I → F₂) : Prop :=
  ∀ w : I → F₂, SupportedOn s w → (∀ j, (∀ r, m r j = 0) → w j = 0) →
      (∀ i l, w ⬝ᵥ n (i,l) = 0) → w = 0

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} {s : Finset I}
    {l : Vec} {p : Axis} (h : Slice a b n q)
include h
variable {v : Vec}

omit [DecidableEq I] in
theorem Slice.picked_eval {w} (hw : w ∈ plane a) (r i j) :
    (pickedRow b v r * w) ⬝ᵥ n (i,j) = v j * paint b n w r i := by
  rw [mul_comm]
  simp [pickedRow,Finset.mul_sum,sum_dotProduct,smul_dotProduct,h.paint_apply hw]

theorem Slice.spare_read (hp : v p = 1) (hi : Inspects s (pickedRow b v) n) :
    finrank F₂ (rows (pickedRow b v) * shorten (plane a) sᶜ) =
    finrank F₂ ((rows (pickedRow b v) * shorten (plane a) sᶜ).map (readColumn n p)) := by
  let D := rows (pickedRow b v) * shorten (plane a) sᶜ
  let L := readColumn n p
  have he (w) (hw : w ∈ D) :
      SupportedOn s w ∧ (∀ j, (∀ r, pickedRow b v r j = 0) → w j = 0) ∧
        ∀ i j, w ⬝ᵥ n (i,j) = v j * L w i := by
    induction hw using Submodule.mul_induction_on' with
    | mem_mul_mem x hx y hy =>
      have hy' := mem_shorten.mp hy
      refine ⟨fun i hi => mul_eq_zero_of_right _ (hy'.2 _ (mem_compl.mpr hi)),?_,?_⟩
      · intro j hz
        obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp hx
        simp [hz]
      · intro i j
        obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp hx
        simp [L,readColumn,add_mul,add_dotProduct,smul_dotProduct,h.picked_eval hy'.1,
          hp,mul_add,mul_left_comm]
    | add x y _ _ ha hb =>
      refine ⟨fun i hi => by rw [Pi.add_apply,ha.1 _ hi,hb.1 _ hi,zero_add],
        fun i hi => by rw [Pi.add_apply,ha.2.1 _ hi,hb.2.1 _ hi,zero_add],?_⟩
      intro i j
      rw [add_dotProduct,ha.2.2,hb.2.2,map_add,Pi.add_apply,mul_add]
  have hk : D ⊓ LinearMap.ker L = ⊥ := by
    rw [← disjoint_iff,Submodule.disjoint_def]
    intro w hw hh
    obtain ⟨hs,hj,hl⟩ := he _ hw
    exact hi w hs hj (fun i j => by rw [hl,LinearMap.mem_ker.mp hh];simp)
  have hv := map_dim D L
  rw [hk,finrank_bot,Nat.add_zero] at hv
  exact hv.symm

theorem Slice.spare_product (hp : v p = 1) (hi : Inspects s (pickedRow b v) n) :
    finrank F₂ (rows (pickedRow b v) * shorten (plane a) sᶜ) ≤ 3 := by
  rw [h.spare_read hp hi]
  exact Submodule.finrank_le _ |>.trans (by rw [finrank_pi,Fintype.card_fin])

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} {s : Finset I}
    {l : Vec} {p : Axis} (h : Slice a b n q)
include h
variable {v : Vec}

omit [DecidableEq I] in
theorem Slice.picked_inj (hp : v p = 1) {w} (hw : w ∈ plane a)
    (hz : ∀ i, pickedRow b v i * w = 0) : w = 0 := by
  have he : paint b n w = 0 := by
    funext r i
    have := h.picked_eval (v := v) hw r i p
    simpa [hz,hp] using this.symm
  rw [← h.recover_paint hw,he,map_zero]

theorem Slice.spare_split (hp : v p = 1) (hi : Inspects s (pickedRow b v) n)
    (hd : 3 ≤ finrank F₂ (shorten (plane a) sᶜ)) :
    finrank F₂ (shorten (plane a) sᶜ) = 3 ∧
    ∀ w ∈ shorten (plane a) sᶜ, ∀ r, ∃ y ∈ shorten (plane a) sᶜ,
      ∀ i, pickedRow b v i * y = pickedRow b v i * (pickedRow b v r * w) := by
  let m := pickedRow b v
  let o := univ.filter (fun j => ∃ r, m r j ≠ 0)
  let D := shorten (plane a) sᶜ
  have ho : Covers (onSet m o) := fun j => (mem_filter.mp j.property).2
  have hd' : width D o = finrank F₂ D := by
    apply width_exact
    intro x hx hz
    apply h.picked_inj hp hx.1
    intro i
    funext j
    by_cases hj : m i j = 0
    · exact mul_eq_zero_of_left hj _
    exact mul_eq_zero_of_right _ (hz j (mem_filter.mpr ⟨mem_univ _,i,hj⟩))
  have hh := (Submodule.finrank_mono (puncture_product m D o)).trans
    ((width_le _ _).trans (h.spare_product hp hi))
  have he : finrank F₂ D ≤ 3 := hd' ▸ (ho.product (puncture D o)).trans hh
  refine ⟨le_antisymm he hd,?_⟩
  intro w hw r
  have he' : 3 ≤ width D o := hd'.symm ▸ hd
  obtain ⟨y,hy,hy'⟩ := mem_puncture.mp (ho.split (hh.trans he') r
    (show restrict F₂ o w ∈ puncture D o from ⟨w,hw,rfl⟩))
  refine ⟨y,hy,fun i => funext fun j => ?_⟩
  by_cases hj : m i j = 0
  · exact (mul_eq_zero_of_left hj _).trans (mul_eq_zero_of_left hj _).symm
  exact congrArg (m i j * ·) (hy' ⟨j,mem_filter.mpr ⟨mem_univ _,i,hj⟩⟩)

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}

theorem Oriented.exchange (h : Oriented d a b c) : Oriented (!d) b a c := by
  cases d
  · exact h.reverse.rotate.orient
  · exact h.direct.rotate.rotate.backward

theorem rows_table (d : Bool) (a : Labels) : rows (table (!d) a) = rows (table d a) := by
  have he (d : Bool) : rows (table (!d) a) ≤ rows (table d a) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    cases d <;> exact row_mem _ (j,i)
  exact le_antisymm (he d) (by simpa using he (!d))

theorem Oriented.no_repeat (h : Oriented d a b c)
    (hc : s.card ≤ 10) (hn : 9 ≤ width (rows (table d c)) s) (hu : u ≠ 0) :
    dim (LinearMap.range (lineMap (!d) u) ⊓ K a sᶜ) ≤ 1 := by
  by_contra! hd
  let T := LinearMap.range (lineMap (!d) u) ⊓ K a sᶜ
  let t := (silent a T)ᶜ
  have ht : t ⊆ s := by
    intro i hi
    by_contra he
    exact mem_compl.mp hi (mem_silent.mpr fun x hx => mem_K.mp hx.2 _ (mem_compl.mpr he))
  obtain ⟨p,hp⟩ := Function.ne_iff.mp hu
  have hp := (bits _).resolve_left hp
  have hh := h.exchange.pencil_width (T := T) hp inf_le_left
  dsimp only at hh
  rw [rows_table] at hh
  have hs := width_gain (rows (table d c)) ht
  have hw := width_le_card (shorten (rows (table d c)) t) (s \ t)
  rw [card_sdiff_of_subset ht] at hw
  have hl : width (plane (projected (!d) b u p)) t ≤ 1 := by
    change _ + width _ t ≤ t.card at hh
    have := card_le_card ht
    unfold t at *
    omega
  unfold width at hl
  rw [← h.exchange.plane_testing hp hu] at hl
  obtain ⟨x,hx,hx'⟩ := Oriented.in_zone hp hu hl
  have ht' := h.exchange.pencil_eight (T := T) hu inf_le_left hd
  have := card_le_card hx'
  unfold t at this
  rw [card_compl,Fintype.card_fin] at this
  exact PointCut.no_one ⟨h.exchange,hp,hx,by omega⟩

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} {s : Finset I}
    {l : Vec} {p : Axis} (h : Slice a b n q)
include h

omit [DecidableEq I] in
theorem Slice.paint_dyad {v : Vec} (hp : v p = 1) {w} (hw : w ∈ plane a)
    {i : Axis} (he : ∀ j, (∃ r, pickedRow b v r j ≠ 0) → w j ≠ 0 →
      (fun r => pickedRow b v r j) = dir i) :
    ∃ f, w = shade a (simpleLabel (dir i) f) := by
  obtain ⟨r,hr⟩ := Function.ne_iff.mp (dir_ne i)
  have hr := (bits _).resolve_left hr
  refine ⟨paint b n w r,?_⟩
  have hh : paint b n w = simpleLabel (dir i) (paint b n w r) := by
    funext t l
    have hm : pickedRow b v t * w = dir i t • (pickedRow b v r * w) := by
      funext j
      by_cases hj : ∃ r, pickedRow b v r j ≠ 0
      · by_cases hw' : w j = 0
        · simp [hw']
        have he' := he j hj hw'
        simp [show pickedRow b v t j = _ from congrFun he' t,
          show pickedRow b v r j = _ from congrFun he' r,hr]
      push Not at hj
      simp [hj]
    have hx := congrArg (· ⬝ᵥ n (l,p)) hm
    simpa [smul_dotProduct,h.picked_eval hw,hp,simpleLabel] using hx
  exact (h.recover_paint hw).symm.trans (congrArg (shade a) hh)

theorem Slice.three_dyads (hc : s.card ≤ 10) (hn : 9 ≤ width (rows n) s)
    (hd : 3 ≤ finrank F₂ (shorten (plane a) sᶜ)) :
    ∀ w ∈ shorten (plane a) sᶜ, ∃ y : Axis → I → F₂,
      (∀ i, y i ∈ shorten (plane a) sᶜ ∧ ∃ f, y i = shade a (simpleLabel (dir i) f)) ∧
      w = y 0 + y 1 + y 2 := by
  obtain ⟨v,p,hp,hi⟩ := spare_point b hc hn
  obtain ⟨_,hs⟩ := h.spare_split hp hi hd
  intro w hw
  obtain ⟨x,hx,hx'⟩ := hs w hw 0
  obtain ⟨y,hy,hy'⟩ := hs w hw 1
  let D := shorten (plane a) sᶜ
  let Y : Axis → I → F₂ := ![w+y,w+x,w+x+y]
  have hY (i) : Y i ∈ D := by
    fin_cases i
    · exact D.add_mem hw hy
    · exact D.add_mem hw hx
    · exact D.add_mem (D.add_mem hw hx) hy
  refine ⟨Y,fun i => ⟨hY i,h.paint_dyad hp (hY i).1 ?_⟩,?_⟩
  · intro j hj hw'
    obtain ⟨r,hr⟩ := hj
    have h1 := mul_left_cancel₀ hr (congrFun (hx' r) j)
    have h2 := mul_left_cancel₀ hr (congrFun (hy' r) j)
    change x j = pickedRow b v 0 j * w j at h1
    change y j = pickedRow b v 1 j * w j at h2
    have hr' : (fun r => pickedRow b v r j) ≠ 0 := fun he => hr (congrFun he r)
    obtain ⟨k,hk⟩ := dirs _ hr'
    rw [← hk]
    have hf (r) : pickedRow b v r j = dir k r := (congrFun hk _).symm
    fin_cases i <;> fin_cases k <;> first | rfl | simp [Y,h1,h2,hf,dir,CharTwo.add_self_eq_zero] at hw'
  · funext j; simp [Y,add_comm,add_left_comm,CharTwo.add_self_eq_zero]

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}

theorem shade_lift (d : Bool) (a : Labels) (u : Vec) (p : Axis) (z : Pair) (f : Vec) :
    shade (projected d a u p) (simpleLabel z f) =
    encode a (lineMap (!d) (liftPair u p z) f) := by
  rw [line_eval]
  funext j
  simp [shade,flat,simpleLabel,Fintype.sum_prod_type,lost_project,dotProduct,
    mul_add,mul_assoc,mul_comm,sum_add_distrib,Finset.sum_apply]

theorem Oriented.dyad_basis (h : Oriented d a b c) (hp : u p = 1)
    (hc : s.card ≤ 10) (hn : 9 ≤ width (rows (table d c)) s)
    (hd : 3 ≤ finrank F₂ (shorten (plane (projected d a u p)) sᶜ)) :
    ∃ f : Axis → Vec, rows (fun i => shade (projected d a u p) (simpleLabel (dir i) (f i))) =
      shorten (plane (projected d a u p)) sᶜ := by
  let m := projected d a u p
  let D := shorten (plane m) sᶜ
  let y (i : Axis) (v : Vec) := shade m (simpleLabel (dir i) v)
  have he (i : Axis) : ∃ f, y i f ∈ D ∧ ∀ v, y i v ∈ D → y i v ≠ 0 → y i v = y i f := by
    by_cases hz : ∃ f, y i f ∈ D ∧ y i f ≠ 0
    · obtain ⟨f,hf,hf'⟩ := hz
      refine ⟨f,hf,fun v hv hv' => ?_⟩
      let L := lineMap (!d) (liftPair u p (dir i))
      have hy (v) : y i v = encode a (L v) := shade_lift _ _ _ _ _ _
      have hm (v) (hv : y i v ∈ D) : L v ∈ (LinearMap.range L ⊓ K a sᶜ : Space) :=
        ⟨LinearMap.mem_range_self _ _,mem_K.mpr fun j hj => by
          change encode a (L v) j = 0; rw [← hy]; exact (mem_shorten.mp hv).2 j hj⟩
      have hne (v) (hv : y i v ≠ 0) : L v ≠ 0 := fun h => hv (by rw [hy,h,map_zero])
      have hu := h.no_repeat hc hn (liftPair_ne u p (dir_ne i))
      rw [hy,hy,unique_word hu (hm v hv) (hm f hf) (hne v hv') (hne f hf')]
    refine ⟨0,?_,fun v hv hv' => (hz ⟨v,hv,hv'⟩).elim⟩
    have hh : simpleLabel (dir i) 0 = 0 := by ext; simp [simpleLabel]
    simp [y,hh]
  choose f hf hf' using he
  refine ⟨f,le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨i,rfl⟩; exact hf i
  intro w hw
  obtain ⟨v,hv,rfl⟩ := (h.slice hp).three_dyads hc hn hd w hw
  let R := rows (fun i => y i (f i))
  have hr (i) : v i ∈ R := by
    obtain ⟨hi,x,hx⟩ := hv i
    by_cases hz : v i = 0
    · rw [hz]; exact R.zero_mem
    rw [hx] at hi hz ⊢
    rw [show shade _ _ = _ from hf' _ x hi hz]
    exact row_mem _ i
  exact R.add_mem (R.add_mem (hr 0) (hr 1)) (hr 2)

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} {s : Finset I}
    {l : Vec} {p : Axis} (h : Slice a b n q)
include h

theorem Slice.triple_frame (hc : s.card ≤ 10) (hn : 9 ≤ width (rows n) s)
    (hd : 3 ≤ finrank F₂ (shorten (plane a) sᶜ)) {f : Axis → Vec}
    (hf : rows (fun i => shade a (simpleLabel (dir i) (f i))) = shorten (plane a) sᶜ) :
    LinearIndependent F₂ f := by
  obtain ⟨v,p,hp,hi⟩ := spare_point b hc hn
  let m := pickedRow b v
  let o := univ.filter (fun j => ∃ r, m r j ≠ 0)
  let D := shorten (plane a) sᶜ
  have ho : Covers (onSet m o) := fun j => (mem_filter.mp j.property).2
  have hd' : width D o = finrank F₂ D := by
    apply width_exact
    intro x hx hz
    apply h.picked_inj hp hx.1
    intro i
    funext j
    by_cases hj : m i j = 0
    · exact mul_eq_zero_of_left hj _
    exact mul_eq_zero_of_right _ (hz j (mem_filter.mpr ⟨mem_univ _,i,hj⟩))
  have hl := (ho.product (puncture D o)).trans
    ((Submodule.finrank_mono (puncture_product m D o)).trans (width_le _ _))
  have he : (rows m * D).map (readColumn n p) ≤ rows f := by
    unfold D
    rw [← hf,rows_product,Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨r,i⟩,rfl⟩
    let x := simpleLabel (dir i) (f i)
    have hx : shade a x ∈ plane a := shade_range ▸ LinearMap.mem_range_self _ _
    have hh : readColumn n p (m r * shade a x) = dir i r • f i := by
      funext j
      change (pickedRow b v r * shade a x) ⬝ᵥ n (j,p) = _
      rw [h.picked_eval hx,h.paint_shade,hp,one_mul]
      rfl
    exact Submodule.mem_comap.mpr (hh.symm ▸ (rows f).smul_mem _ (row_mem f i))
  have hh := hd.trans (hd'.ge.trans hl)
  unfold m D at hh
  rw [h.spare_read hp hi] at hh
  exact linearIndependent_iff_card_eq_finrank_span.mpr
    (le_antisymm (hh.trans (Submodule.finrank_mono he)) (rows_card f))

end Lemmata.MatmulRank23.Binary.Code
