module

public import Lemmata.MatmulRank23.Binary.PrivateRays
public import Lemmata.MatmulRank23.Binary.ColumnWidth
public import Lemmata.MatmulRank23.Binary.SmallSpaces

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} {t : Ext}

structure Neat (a b : PlaneRows F₂ I) (n : Axis × Axis → I → F₂) (q : Axis → I → F₂) :
    Prop extends Binary a b n q where
  size : Fintype.card I = 18
  two : finrank F₂ (rows q) = 2
  distinct : Function.Injective (label a)
  covered : Covers n
  first : ∀ i j, point q i ≠ 0 → point q i = point q j → (∀ l, n l i = n l j) → i = j
  minimum : ∀ w ∈ rows q, w ≠ 0 → 4 ≤ (support w).card

variable (h : Neat a b n q)
include h

omit [DecidableEq I] in
theorem Neat.label_ne (i : I) : label a i ≠ 0 := by
  obtain ⟨r,j,hj⟩ := h.seen i
  exact fun he => hj (congrFun (congrFun he r) j)

omit [DecidableEq I] in
theorem Neat.outside (ht : Regular t) (hf : 4 ≤ finrank Ext (rows (sampleAt a t) * rows (extend ∘ q))) :
    ¬rows (sampleAt a t) * rows (extend ∘ q) ≤ Wspace (liftPlane b) t (rows (extend ∘ q)) := by
  intro hc
  suffices hh : rows (sampleAt a t) * rows (extend ∘ q) ≤ rows (extend ∘ q) by
    have hu := Submodule.finrank_mono hh
    rw [extend_dim,h.two] at hu
    omega
  rw [rows_product]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨j,p⟩,rfl⟩
  let u := extend (q p)
  have he (i) : sampleAt a t i * u ∈ Wspace (liftPlane b) t (rows (extend ∘ q)) :=
    hc (Submodule.mul_mem_mul (row_mem _ i) (row_mem (extend ∘ q) p))
  apply h.full.detect (he j) (j+1)
  intro l
  have hj : j ≠ j+1 := by revert j; decide
  have hz (r : Fin 2) : (extend (a r j) * extend (n (j+1,l))) ⬝ᵥ (extend (a 1 (j+1)) * u) = 0 := by
    have hh := h.full.off_axis (he (j+1)) r hj l
    have ha (x y : I → F₂) : extend x * extend y = extend (x*y) := by ext; simp [extend]
    change (extend (a r j) * extend (n (j+1,l))) ⬝ᵥ
      ((extend (a 0 (j+1)) + t • extend (a 1 (j+1))) * extend (q p)) = 0 at hh
    rw [add_mul,smul_mul_assoc,dotProduct_add,dotProduct_smul,smul_eq_mul,ha,ha,ha,extended_dot,extended_dot] at hh
    unfold u
    rw [ha,ha,extended_dot,(ht.separate hh).2,map_zero]
  have hw (r : Fin 2) : (extend (a 1 (j+1)) * extend (n (j+1,l))) ⬝ᵥ (extend (a r j) * u) = 0 := by
    simpa [dotProduct,mul_comm,mul_left_comm,mul_assoc] using hz r
  change _ ⬝ᵥ (sampleAt a t j * u) = 0
  simp only [sampleAt,moving,liftPlane,Function.comp_apply,add_mul,smul_mul_assoc,
    dotProduct_add,dotProduct_smul,hw,smul_zero,add_zero]

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} {t : Ext}

omit [DecidableEq I] in
theorem Binary.sample_width (h : Binary a b n q) (ht : Regular t) (s : Finset I) :
    width (plane a) s ≤ 2 * width (rows (sampleAt a t)) s := by
  let M := puncture (rows (sampleAt a t)) s
  let N := puncture (rows (sampleAt a (t*t))) s
  have he : finrank Ext N = finrank Ext M := by
    unfold N M sampleAt
    rw [← h.full.square_rows,puncture_rows,puncture_rows]
    exact squared_rank (fun i j => moving (liftPlane a) t i (j : s).val)
  let W := (M ⊔ N : Code Ext s)
  have hh (i : Axis) (r : Fin 2) : restrict Ext s (extend (a r i)) ∈ W := by
    let x := restrict Ext s (extend (a 0 i))
    let y := restrict Ext s (extend (a 1 i))
    have h1 : x + t • y ∈ W := Submodule.mem_sup_left ⟨_,row_mem (sampleAt a t) i,rfl⟩
    have h2 : x + (t*t) • y ∈ W := Submodule.mem_sup_right ⟨_,row_mem (sampleAt a (t*t)) i,rfl⟩
    have hy := W.smul_mem (t*t-t)⁻¹ (W.sub_mem h2 h1)
    rw [add_sub_add_left_eq_sub,← sub_smul,inv_smul_smul₀ (sub_ne_zero.mpr ht.first)] at hy
    fin_cases r
    · exact show x ∈ W by simpa using W.sub_mem h1 (W.smul_mem t hy)
    exact hy
  have hl : puncture (rows (extend ∘ flat a)) s ≤ W := by
    rw [puncture_rows]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hh i.2 i.1
  have hu := Submodule.finrank_mono hl
  rw [puncture_dim] at hu
  have hd := Submodule.finrank_sup_add_finrank_inf_eq M N
  change _ ≤ 2 * finrank Ext M
  unfold W at hu
  unfold plane
  omega

variable (h : Neat a b n q)
include h

omit [DecidableEq I] in
theorem Neat.density (s : Finset I) : s.card + 1 ≤ 2 ^ width (plane a) s := by
  classical
  let d : s → ShortIndex → F₂ := fun i j => flat a j i.val
  let D := rows d
  let _ := Fintype.ofFinite D
  let f : s → D := fun i => ⟨_,row_mem d i⟩
  have hf : Function.Injective f := by
    intro i j he
    exact Subtype.ext (h.distinct (funext fun r => funext fun l =>
      congrFun (congrArg Subtype.val he) (r,l)))
  have hz : (univ.image f) ⊆ univ.erase 0 := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_erase.mpr ⟨fun he => h.label_ne i.val (funext fun r => funext fun l =>
      congrFun (congrArg Subtype.val he) (r,l)),mem_univ _⟩
  have hu := card_le_card hz
  rw [card_image_of_injective _ hf,card_univ,Fintype.card_coe,card_erase_of_mem (mem_univ _),
    card_univ,binary_size] at hu
  rw [width,plane,puncture_rows,rows_flip]
  change _ ≤ 2 ^ finrank F₂ D
  have : 0 < 2 ^ finrank F₂ D := by positivity
  omega

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} {t : Ext}

structure Duo (Q : Code F₂ I) (x y : I → F₂) : Prop where
  left : x ∈ Q
  right : y ∈ Q
  one : x ≠ 0
  other : y ≠ 0
  diff : x ≠ y

variable {Q : Code F₂ I} {x y : I → F₂}

omit [Fintype I] [DecidableEq I] in
theorem Duo.swap (h : Duo Q x y) : Duo Q y x :=
  ⟨h.right,h.left,h.other,h.one,h.diff.symm⟩

omit [Fintype I] [DecidableEq I] in
theorem Duo.next (h : Duo Q x y) : Duo Q x (x+y) :=
  ⟨h.left,Q.add_mem h.left h.right,h.one,(fun he => h.diff (funext fun j => CharTwo.add_eq_zero.mp (congrFun he j))),
    fun he => h.other (add_left_cancel (he.symm.trans (add_zero _).symm))⟩

omit [DecidableEq I] in
theorem duo_exists (hd : finrank F₂ Q = 2) : ∃ x y, Duo Q x y := by
  classical
  let _ := Fintype.ofFinite Q
  have he : 1 < (univ.erase (0 : Q)).card := by
    rw [card_erase_of_mem (mem_univ _),card_univ,binary_size,hd];decide
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp he
  exact ⟨x.val,y.val,x.property,y.property,
    fun e => (mem_erase.mp hx).1 (Subtype.ext e),
    fun e => (mem_erase.mp hy).1 (Subtype.ext e),fun e => hxy (Subtype.ext e)⟩

omit [DecidableEq I] in
theorem Duo.all (h : Duo Q x y) (hd : finrank F₂ Q = 2) {z} (hz : z ∈ Q) :
    z = 0 ∨ z = x ∨ z = y ∨ z = x+y := by
  classical
  let _ := Fintype.ofFinite Q
  let f : Q → I → F₂ := Subtype.val
  have hh : ({0,x,y,x+y} : Finset (I → F₂)) = univ.image f := by
    apply eq_of_subset_of_card_le
    · intro w hw
      have hw' : w ∈ Q := by
        simp only [mem_insert,mem_singleton] at hw
        rcases hw with rfl|rfl|rfl|rfl
        exact Q.zero_mem
        exact h.left
        exact h.right
        exact h.next.right
      exact mem_image.mpr ⟨⟨w,hw'⟩,mem_univ _,rfl⟩
    rw [card_image_of_injective _ Subtype.val_injective,card_univ,binary_size,hd]
    simp [Ne.symm h.one,Ne.symm h.other,Ne.symm h.next.other,h.diff,h.next.diff,
      show y ≠ x+y from by rw [add_comm]; exact h.swap.next.diff]
  have hz' : z ∈ ({0,x,y,x+y} : Finset (I → F₂)) :=
    hh.symm ▸ (mem_image.mpr ⟨⟨z,hz⟩,mem_univ _,rfl⟩ : z ∈ univ.image f)
  simpa using hz'

theorem align (hd : finrank F₂ Q = 2) (C : Code F₂ I) :
    ∃ x y, Duo Q x y ∧ width C (support x ∩ support y) ≤ width C (support x \ support y) ∧
      width C (support x ∩ support y) ≤ width C (support y \ support x) := by
  classical
  let s := univ.filter (fun v : (I → F₂) × (I → F₂) => Duo Q v.1 v.2)
  obtain ⟨x,y,h⟩ := duo_exists hd
  obtain ⟨⟨x,y⟩,hh,hm⟩ := exists_min_image s (fun v => width C (support v.1 ∩ support v.2))
    ⟨(x,y),mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have hr : Duo Q x y := (mem_filter.mp hh).2
  have he (u v : I → F₂) : support u ∩ support (u+v) = support u \ support v := by
    ext i
    rcases bits (u i) with h1|h1 <;> rcases bits (v i) with h2|h2 <;> simp [h1,h2,CharTwo.add_self_eq_zero]
  refine ⟨x,y,hr,?_⟩
  rw [← he,← he y x]
  exact ⟨hm (x,x+y) (mem_filter.mpr ⟨mem_univ _,hr.next⟩),
    hm (y,y+x) (mem_filter.mpr ⟨mem_univ _,hr.swap.next⟩)⟩

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I k : Type} [Field k] [Fintype I] {C D : Code k I} {x y : I → k} {s u : Finset I}

theorem mult_width (C : Code k I) (hx : ∀ i ∈ s, x i ≠ 0) :
    width C s ≤ width (C.map (LinearMap.mulLeft k x)) s := by
  let L := (restrict k s).comp (LinearMap.mulLeft k x)
  have he : LinearMap.ker L ≤ LinearMap.ker (restrict k s) := by
    intro w hw
    apply LinearMap.mem_ker.mpr
    exact funext fun i => (mul_eq_zero.mp (congrFun (show L w = 0 from hw) i)).resolve_left
      (hx i.val i.property)
  have hh := Submodule.finrank_mono (inf_le_inf_left C he)
  have h1 := map_dim C L
  have h2 := map_dim C (restrict k s)
  rw [width,width,puncture,puncture,← Submodule.map_comp]
  unfold L at h1 hh
  omega

theorem product_width (C : Code k I) (hy : y ∈ D) (hs : ∀ i ∈ s, y i ≠ 0) :
    width C s ≤ width (C*D) s := by
  apply (mult_width C hs).trans
  apply Submodule.finrank_mono (Submodule.map_mono _)
  rintro _ ⟨w,hw,rfl⟩
  rw [mul_comm C D]
  exact Submodule.mul_mem_mul hy hw

theorem double_width (C : Code k I) (hx : x ∈ D) (hy : y ∈ D)
    (hs : ∀ i ∈ s, x i ≠ 0) (hu : ∀ i ∈ u, y i ≠ 0 ∧ x i = 0) :
    width C s + width C u ≤ finrank k (C*D) := by
  rw [← map_dim (C*D) (restrict k u),add_comm]
  apply Nat.add_le_add (product_width C hy (fun i hi => (hu i hi).1))
  apply (mult_width C hs).trans ((width_le _ _).trans (Submodule.finrank_mono _))
  rintro _ ⟨w,hw,rfl⟩
  constructor
  · rw [mul_comm C D]
    exact Submodule.mul_mem_mul hx hw
  apply LinearMap.mem_ker.mpr
  exact funext fun i => mul_eq_zero_of_left (hu i.val i.property).2 _

variable {a b : PlaneRows F₂ I} {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} {t : Ext}
variable (h : Neat a b n q)
include h

theorem Neat.three {v : I → F₂} (hv : v ∈ rows q) (hn : v ≠ 0) :
    3 ≤ width (plane a) (support v) := by
  by_contra! hh
  have he := (h.density (support v)).trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show width (plane a) (support v) ≤ 2 by omega))
  have := h.minimum _ hv hn
  omega

theorem Neat.large [DecidableEq I] (ht : Regular t) (v) (hv : v ∈ rows (extend ∘ q)) (hn : v ≠ 0) :
    2 ≤ finrank Ext ((rows (sampleAt a t)).map (LinearMap.mulLeft Ext v)) := by
  classical
  let s := univ.filter (fun i => v i ≠ 0)
  have he : width (rows q) sᶜ ≠ finrank F₂ (rows q) := by
    intro he
    have hh := map_dim (rows (extend ∘ q)) (restrict Ext sᶜ)
    rw [puncture_dim,he,extend_dim] at hh
    have hz : (rows (extend ∘ q) ⊓ LinearMap.ker (restrict Ext sᶜ) : Code Ext I) = ⊥ :=
      Submodule.finrank_eq_zero.mp (by omega)
    apply hn
    rw [← Submodule.mem_bot (R := Ext),← hz]
    exact ⟨hv,LinearMap.mem_ker.mpr (funext fun i => by
      change v i.val = 0
      simpa [s] using (mem_compl.mp i.property))⟩
  have hh := map_dim (rows q) (restrict F₂ sᶜ)
  obtain ⟨w,hw,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show (shorten (rows q) sᶜ) ≠ ⊥ from Submodule.finrank_eq_zero.not.mp
      (by unfold width puncture at he;unfold shorten;omega))
  have hw := mem_shorten.mp hw
  have ht' := (h.three hw.1 hn).trans (h.sample_width ht _)
  have hu : ∀ i ∈ support w, v i ≠ 0 := by
    intro i hi he
    exact mem_support.mp hi (hw.2 i (mem_compl.mpr (by simp [s,he])))
  have := (mult_width (rows (sampleAt a t)) hu).trans (width_le _ _)
  omega

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} {t : Ext}
variable (h : Neat a b n q)
include h

omit [DecidableEq I] in
theorem Neat.small_word {s : Finset I} (hs : width (plane a) s ≤ 2)
    {w} (hw : w ∈ plane a) (hn : ∀ i ∈ s, w i ≠ 0) : s.card ≤ 2 := by
  classical
  by_contra! hh
  let d : s → ShortIndex → F₂ := fun i j => flat a j i.val
  let D := rows d
  let _ := Fintype.ofFinite D
  let f : s → D := fun i => ⟨_,row_mem d i⟩
  have hf : Function.Injective f := by
    intro i j he
    exact Subtype.ext (h.distinct (funext fun r => funext fun l =>
      congrFun (congrArg Subtype.val he) (r,l)))
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp hw
  have he (i : s) : c ⬝ᵥ (f i).val = 1 := (bits _).resolve_left (by
    simpa [dotProduct,f,d,Finset.sum_apply] using hn i.val i.property)
  obtain ⟨i,_,j,_,hij⟩ := one_lt_card.mp (show 1 < (univ : Finset s).card by simp; omega)
  let u := univ.image f
  have hz : (0 : D) ∉ u := by
    intro hv
    obtain ⟨l,_,hl⟩ := mem_image.mp hv
    simpa [hl] using he l
  have hp : f i + f j ∉ insert 0 u := by
    rw [mem_insert,not_or]
    refine ⟨fun h0 => hij (hf (Subtype.ext (funext fun l => CharTwo.add_eq_zero.mp
      (congrFun (congrArg Subtype.val h0) l)))),?_⟩
    intro hv
    obtain ⟨l,_,hl⟩ := mem_image.mp hv
    simpa [hl,dotProduct_add,he,CharTwo.add_self_eq_zero] using he l
  have hc := card_le_univ (insert (f i + f j) (insert 0 u))
  rw [card_insert_of_notMem hp,card_insert_of_notMem hz,card_image_of_injective _ hf,
    card_univ,Fintype.card_coe,binary_size] at hc
  rw [width,plane,puncture_rows,rows_flip] at hs
  have := hc.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hs)
  omega

variable {x y : I → F₂}

theorem Neat.common (hd : Duo (rows q) x y) :
    DistinctOn n (support x ∩ support y) := by
  intro i hi j hj
  have he (w) (hw : w ∈ rows q) : w i = w j := by
    have hu := mem_inter.mp hi
    have hv := mem_inter.mp hj
    rcases hd.all h.two hw with rfl|rfl|rfl|rfl <;>
      simp [(bits _).resolve_left (mem_support.mp hu.1),(bits _).resolve_left (mem_support.mp hu.2),
        (bits _).resolve_left (mem_support.mp hv.1),(bits _).resolve_left (mem_support.mp hv.2)]
  apply h.first
  · intro hn
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp hd.left
    have hq (l) : q l i = 0 := congrFun hn l
    exact mem_support.mp (mem_inter.mp hi).1 (by rw [← hc];simp [Finset.sum_apply,hq])
  exact funext fun l => he _ (row_mem q l)

omit [DecidableEq I] in
theorem Neat.orth : plane a * rows q ≤ perp (rows n) :=
  Slice.orthogonal (show Slice a b n q from ⟨h.pairing,h.rel⟩)

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} {t : Ext}
variable (h : Neat a b n q)
include h
variable {x y : I → F₂}

theorem Neat.full_size (hd : Duo (rows q) x y) (hs : width (plane a) (support x ∩ support y) ≤ 2) :
    width (plane a) (support x) = width (plane a) (support x \ support y) := by
  let s := support x \ support y
  let u := support x ∩ support y
  have he : support x \ s = u := by ext; simp [s,u]
  have hu : puncture (shorten (plane a) s) u = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨w,hw,rfl⟩
    have hw := mem_shorten.mp hw
    have hl : support (w*x) ⊆ u := by
      intro i hi
      have hh := mul_ne_zero_iff.mp (show w i * x i ≠ 0 from (mem_support (w := w*x)).mp hi)
      exact mem_inter.mpr ⟨mem_support.mpr hh.2,not_not.mp (fun h0 =>
        hh.1 (hw.2 i (mem_sdiff.mpr ⟨mem_support.mpr hh.2,h0⟩)))⟩
    have hc := h.small_word ((width_mono (plane a) hl).trans hs) hw.1
      (fun i hi => (mul_ne_zero_iff.mp (show w i * x i ≠ 0 from (mem_support (w := w*x)).mp hi)).1)
    have hz := no_tiny h.covered (h.common hd)
      (h.orth (Submodule.mul_mem_mul hw.1 hd.left)) hl hc
    exact show restrict F₂ u w = 0 from funext fun i =>
      (mul_eq_zero.mp (congrFun hz i.val)).resolve_right
        (mem_support.mp (mem_inter.mp i.property).1)
  have := width_gain (plane a) (s := s) (t := support x) sdiff_subset
  rw [he,show width (shorten (plane a) s) u = 0 by rw [width,hu,finrank_bot],add_zero] at this
  exact this

theorem Neat.exclusive (hd : Duo (rows q) x y)
    (hs : width (plane a) (support x ∩ support y) ≤ width (plane a) (support x \ support y)) :
    3 ≤ width (plane a) (support x \ support y) := by
  by_contra! hh
  have he := h.three hd.left hd.one
  rw [h.full_size hd (by omega)] at he
  omega

theorem Neat.sharp (ht : Regular t) : Sharp a b n q t := by
  have hf : 4 ≤ finrank Ext (rows (sampleAt a t) * rows (extend ∘ q)) := by
    obtain ⟨x,y,hd,hx,hy⟩ := align h.two (plane a)
    rw [inter_comm] at hy
    have h1 := (h.three hd.left hd.one).trans (h.sample_width ht _)
    have h2 := (h.exclusive hd.swap hy).trans (h.sample_width ht _)
    apply le_trans _ (double_width (rows (sampleAt a t)) (extend_mem hd.left) (extend_mem hd.right)
      (s := support x) (u := support y \ support x) (by simp [extend]) (by simp [extend]))
    omega
  exact ⟨⟨h.full,ht.first,h.seen_ext,h.size,(extend_dim q).trans h.two,
    hf,h.large ht,h.outside ht hf⟩,ht,h.distinct⟩

end Lemmata.MatmulRank23.Binary.Code
