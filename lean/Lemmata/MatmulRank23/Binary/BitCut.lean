module

public import Lemmata.MatmulRank23.Binary.SixCut

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I]

structure OneBit (q : Axis → I → F₂) (β : Vec) (t : Axis) : Prop where
  pivot : β t = 1
  align : ∀ j, q j = β j • q t

theorem one_bit {q : Axis → I → F₂} (he : finrank F₂ (rows q) = 1) :
    ∃ β t, OneBit q β t := by
  obtain ⟨t,ht⟩ : ∃ t, q t ≠ 0 := by
    by_contra! h
    have hh : rows q = ⊥ := eq_bot_iff.mpr (Submodule.span_le.mpr (by simp [h]))
    rw [hh,finrank_bot] at he; contradiction
  have hh : Submodule.span F₂ {q t} = rows q := Submodule.eq_of_le_of_finrank_le
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (row_mem q t)))
    (by rw [he,finrank_span_singleton ht])
  have ha (j) : ∃ c : F₂, q j = c • q t := by
    have hm := row_mem q j
    rw [← hh,Submodule.mem_span_singleton] at hm
    exact hm.imp fun _ he => he.symm
  choose β hβ using ha
  exact ⟨β,t,by
    constructor
    · exact (bits _).resolve_left (fun hn => ht ((hβ t).trans (by rw [hn,zero_smul])))
    · exact hβ⟩

variable {q : Axis → I → F₂} {β : Vec} {t : Axis} (h : OneBit q β t)
include h

omit [Fintype I] in
theorem OneBit.ne : β ≠ 0 := fun he => one_ne_zero (h.pivot.symm.trans (congrFun he _))

theorem OneBit.lit_iff {i : I} : i ∈ lit q ↔ q t i = 1 := by
  rw [lit,mem_filter,and_iff_right (mem_univ _)]
  constructor
  · rintro ⟨j,hj⟩
    exact (bits _).resolve_left fun he => hj (by rw [h.align j,Pi.smul_apply,he,smul_zero])
  · exact fun he => ⟨t,he ▸ one_ne_zero⟩

theorem OneBit.lit_point {i : I} (hi : i ∈ lit q) : atPos q i = β := by
  funext j
  change q j i = β j
  rw [h.align j,Pi.smul_apply,h.lit_iff.mp hi,smul_eq_mul,mul_one]

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

def strand {I : Type} (n : Axis × Axis → I → F₂) (β : Vec) (i : Axis) :=
  ∑ j, β j • n (i,j)

variable {I : Type} [Fintype I] [DecidableEq I] {z q : Axis → I → F₂}
    {n : Axis × Axis → I → F₂} {s : Finset I} {β : Vec} {t : Axis}
    (h : Pivot z q n) (hb : OneBit (onSet q sᶜ) β t)
include h hb

theorem Pivot.vanish_beta (hw : width (rows n) s ≤ 6) (i) :
    restrict F₂ s (strand n β i) = 0 := by
  let m (j : Fin 2) := q (t.succAbove j) + β (t.succAbove j) • q t
  let L (p : ShortIndex) := restrict F₂ s (m p.1 * z p.2)
  let N (p : ShortIndex) := restrict F₂ s (n (p.2,t.succAbove p.1))
  have he (p : ShortIndex) (f : I → F₂) :
      L p ⬝ᵥ restrict F₂ s f = (z p.2 * m p.1) ⬝ᵥ f := by
    rw [mul_comm]
    apply restricted_triple _ (z p.2) f
    intro l hl
    have hh : q (t.succAbove p.1) l = β (t.succAbove p.1) • q t l :=
      congrFun (hb.align _) ⟨l,mem_compl.mpr hl⟩
    exact CharTwo.add_eq_zero.mpr hh
  have hd (p d) : L p ⬝ᵥ N d = if p = d then 1 else 0 := by
    unfold N
    rw [he]
    simp [m,mul_add,add_dotProduct,smul_dotProduct,h _ _ _,(Fin.succAbove_ne t d.1).symm,
      Prod.ext_iff,and_comm]
  have hl : rows N = puncture (rows n) s := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨p,rfl⟩
      exact ⟨_,row_mem n _,rfl⟩
    rw [dual_dim hd,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact hw
  apply dual_zero hd
  · rw [hl]
    exact ⟨_,Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (row_mem n _)),rfl⟩
  intro p
  rw [he]
  by_cases hh : p.2 = i <;>
    simp [strand,m,mul_add,add_dotProduct,smul_dotProduct,dotProduct_sum,dotProduct_smul,
      h _ _ _,Prod.ext_iff,hh,sum_add_distrib,hb.pivot,CharTwo.add_self_eq_zero]

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {x : Label}
    (h : PointCut d a b c u p x 1)
include h

theorem PointCut.six :
    width (rows (table d c)) (zone (projected d a u p) x) ≤ 6 := by
  let m := projected d a u p
  let s := zone m x
  let q := lost d b u
  let n := table d c
  have he : finrank F₂ (rows (onSet q sᶜ)) = 1 := by rw [rows_onSet]; exact (h.data first_stage).dim
  obtain ⟨β,t,hb⟩ := one_bit he
  have hc : s.card = 7 := Nat.add_right_cancel (h.size first_stage)
  by_contra! hh
  have hh : width (rows n) s = s.card := le_antisymm (width_le_card _ _) (by rw [hc]; exact hh)
  have hl (j) (hj : j ∈ exterior d a u p) (i) : q i j = β i * q t j := by
    obtain ⟨r,k,hk⟩ := (mem_filter.mp hj).2
    have hu := h.scheme.slice h.pivot
    have hv : q i + β i • q t ∈ rows q :=
      Submodule.add_mem _ (row_mem _ _) (Submodule.smul_mem _ _ (row_mem _ _))
    have hz := hu.orthogonal (Submodule.mul_mem_mul (row_mem (flat m) (r,k)) hv)
    have hw := Code.full_detect hh hz (by
      intro l hl
      have ha : q i l = β i • q t l := congrFun (hb.align i) ⟨l,mem_compl.mpr hl⟩
      simp [ha,CharTwo.add_self_eq_zero])
    exact CharTwo.add_eq_zero.mp ((mul_eq_zero.mp (congrFun hw j)).resolve_left hk)
  have hw : width (rows q) (exterior d a u p) ≤ 1 := by
    refine le_trans (width_by_columns q _ (D := Submodule.span F₂ {β}) ?_)
      (finrank_span_singleton hb.ne).le
    intro j hj
    exact Submodule.mem_span_singleton.mpr ⟨q t j,funext fun i => (mul_comm _ _).trans (hl j hj i).symm⟩
  have hv := (h.scheme.pivot h.pivot).varying (exterior d a u p)
  have hd := (h.scheme.delete h.pivot).2
  unfold q at hw
  omega

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

def actBit (t : Axis) (k : Pair) (μ : F₂) (v : Vec) : (Wide → F₂) →ₗ[F₂] F₂ where
  toFun c := μ * c (.inr t) + applyMap k c ⬝ᵥ v
  map_add' a b := by simp [mul_add,add_dotProduct,add_add_add_comm]
  map_smul' a b := by simp [smul_dotProduct,mul_add,mul_left_comm]

def sideWord {I : Type} (b : PlaneRows F₂ I) (q : Axis → I → F₂) (t : Axis)
    (k : Pair) (μ : F₂) (v : Vec) : I → F₂ :=
  μ • q t + ∑ j, v j • probe b k j

theorem sideWord_apply {I : Type} (b : PlaneRows F₂ I) (q : Axis → I → F₂) (t : Axis)
    (k : Pair) (μ : F₂) (v : Vec) (l : I) :
    sideWord b q t k μ v l = actBit t k μ v (atPos (inputs b q) l) := by
  change _ = μ * q t l + (fun j => ∑ r, k r * b r j l) ⬝ᵥ v
  simp [sideWord,probe,dotProduct,mul_comm,mul_add]

variable {I : Type} [Fintype I] {z q : Axis → I → F₂}
    {n : Axis × Axis → I → F₂} {a b : PlaneRows F₂ I} {β l : Vec} {p t : Axis}
    (h : Slice a b n q) (hb : β t = 1) (hl : l p = 1)

def baseBit (n : Axis × Axis → I → F₂) (l β : Vec) := ∑ i, l i • strand n β i

include h hl in
theorem Slice.bit_short (t : Axis) (k : Pair) (μ : F₂) (v : Vec) (r) :
    (a r p * sideWord b q t k μ v) ⬝ᵥ baseBit n l β = k r * (β ⬝ᵥ v) := by
  simp [sideWord,probe,baseBit,strand,mul_add,Finset.mul_sum,add_dotProduct,sum_dotProduct,
    dotProduct_sum,smul_dotProduct,dotProduct_smul,h.pairing,h.rel,Prod.ext_iff,ite_and,
    sum_add_distrib,hl]
  fin_cases r <;> simp [dotProduct,Finset.mul_sum,mul_comm,mul_assoc]

include h hb hl in
theorem Slice.bit_lost (hp : Pivot z q n) (k : Pair) (μ : F₂) (v : Vec)
    (hs : ∀ i j r w, (z i * b r j) ⬝ᵥ n w = 0) :
    (z p * sideWord b q t k μ v) ⬝ᵥ baseBit n l β = μ := by
  simp [sideWord,probe,baseBit,strand,mul_add,Finset.mul_sum,add_dotProduct,sum_dotProduct,
    dotProduct_sum,smul_dotProduct,dotProduct_smul,hp _ _ _,hs,Prod.ext_iff,ite_and,
    sum_add_distrib,hl,hb]

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {k : ℕ} (h : ArrayData g b n q u e k)
    {z : Pair} (hs : SpecialAxis b q e (baseCode g b n) z)
include h hs

theorem ArrayData.at_zero {j} (hj : j ∉ gridSet g) :
    ∃ f : Vec, atPos (inputs b q) j = padLabel (simpleLabel z f) := by
  have hw : Pi.single j 1 ∈ baseCode g b n := by
    apply h.bottom_kernel
    apply LinearMap.mem_ker.mpr
    funext l
    exact Pi.single_eq_of_ne (show l.val ≠ j from fun hh => hj (hh ▸ l.property)) _
  obtain ⟨f,_,he⟩ := hs _ hw (by simp)
  refine ⟨f,funext fun l => ?_⟩
  simpa [dotProduct,Pi.single_apply,h.side _ hj,atPos] using he l

def SeesMarks (g : Grid I) (b : PlaneRows F₂ I) (q : Axis → I → F₂) (β : Vec)
    (t : Axis) (k : Pair) : Prop :=
  ∀ (μ : F₂) (v : Vec), (∀ x ≠ 0, marked g x → ∀ c ∈ secondSpace g b q x,
    actBit t k μ v c = 0) → μ = 0 ∧ β ⬝ᵥ v = 0

variable {t : Axis} {v : Vec} {a : Pair} {μ : F₂} (ha : a ⬝ᵥ z = 0)
include ha

theorem ArrayData.at_occupied (hh : ∀ x ≠ 0, marked g x → ∀ c ∈ secondSpace g b q x,
    actBit t a μ v c = 0) {j} (hj : j ∈ occupied (baseCode g b n)) :
    sideWord b q t a μ v j = 0 := by
  rw [sideWord_apply]
  by_cases hn : j ∈ gridSet g
  · let x := cell (transposeGrid g) j
    have hx : x ≠ 0 := flip_ne.mpr (mem_filter.mp hn).2
    have hjx : j ∈ slot g x := in_patch.mpr rfl
    apply hh x hx _ _ (second_mem hjx _ _)
    by_contra hm
    obtain ⟨w,hw,hv⟩ := mem_occupied.mp hj
    exact hv (zero_off_slot h.split (mt (h.local_iff hx).mp hm) hjx hw)
  · obtain ⟨f,hf⟩ := h.at_zero hs hn
    rw [hf]
    change μ * 0 + applyLabel a (simpleLabel z f) ⬝ᵥ v = 0
    simp [simple_apply,ha]

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {x : Label}
    {l : Vec} {r : Axis} {y : Pair} (h : Optimal d a b c u p x 1 l r y)
    {β : Vec} {t : Axis} (hb : OneBit (onSet (lost d b u) (zone (projected d a u p) x)ᶜ) β t)
include h hb

theorem Optimal.strand_zero (i) :
    Code.restrict F₂ (zone (projected d a u p) x) (strand (table d c) β i) = 0 :=
  (h.cut.scheme.pivot h.cut.pivot).vanish_beta hb h.cut.six i

theorem Optimal.sees {k : Pair} (hk : k ≠ 0) (hz : k ⬝ᵥ normalPair y = 0) :
    let m := projected d a u p
    let o := (zone m x)ᶜ
    SeesMarks (remGrid m x l r) (planeOn (shortSide d b p) o) (onSet (lost d b u) o) β t k := by
  intro m o μ v hh
  let n := table d c
  let q := lost d b u
  let b' := shortSide d b p
  let w := baseBit n l β
  have ha := h.cut.scheme.slice h.cut.pivot
  have he (f : Word) : (f * sideWord b' q t k μ v) ⬝ᵥ w = 0 := by
    apply sum_eq_zero
    intro j _
    by_cases hj : w j = 0
    · simp [hj]
    have hj' : j ∈ o := by
      apply mem_compl.mpr
      intro hi
      have hh (i) : strand n β i j = 0 := congrFun (h.strand_zero hb i) ⟨j,hi⟩
      exact hj (by simp [w,baseBit,hh])
    have hm : Code.restrict F₂ o w ∈ baseCode (remGrid m x l r) (planeOn b' o) (onSet n o) := by
      rw [← ha.column_base h.axis]
      have hv : w = ∑ j, β j • column n l j := by
        unfold w baseBit strand column
        simp only [Finset.smul_sum,smul_smul]
        rw [sum_comm]
        simp [mul_comm]
      rw [hv,rows_onSet]
      exact ⟨_,Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (row_mem _ _)),rfl⟩
    have hu := (h.array first_stage).at_occupied (ha.special h.axis) hz hh
      (mem_occupied.mpr ⟨_,hm,show Code.restrict F₂ o w ⟨j,hj'⟩ ≠ 0 from hj⟩)
    have hv : sideWord b' q t k μ v j = 0 := by
      rw [sideWord_apply] at hu ⊢
      exact hu
    simp [hv]
  constructor
  · have hh := ha.bit_lost hb.pivot h.axis.pivot (h.cut.scheme.pivot h.cut.pivot) k μ v
      (by intro i j s w; simp [shortSide,h.cut.scheme _ _ _ _ _,(Fin.succAbove_ne p s).symm])
    exact hh.symm.trans (he _)
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hk
    exact (mul_eq_zero.mp ((ha.bit_short h.axis.pivot t k μ v i).symm.trans (he _))).resolve_left hi

end Lemmata.MatmulRank23.Binary
