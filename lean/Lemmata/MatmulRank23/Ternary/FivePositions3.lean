module

public import Lemmata.MatmulRank23.Ternary.FivePositions2

/-!
# Five remaining positions (3 of 4)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary.Splice

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

open Side

variable {I : Type} [Fintype I] {a b c : I → M F₃} {P Q L : Lines F₃} {X Y Z : M F₃}
    {s t u : Set I} {f x y z v w p q r g h d e : V F₃} {i j k l m n o : I}

section

variable {B C : M F₃} {d₀ : I}

namespace Flute

variable (D : Flute a b c P s f m n o j k d₀ B Y)
include D

theorem different : ∃ i ∈ D.gang, D.shade i ≠ D.shade k := by
  obtain ⟨i,l,hi,hl,hil⟩ := D.duo
  by_contra! h
  by_cases hp : D.plain.Nonempty
  · exact D.shade_ne D.hk ((h _ hi).symm.trans (D.shade_zero (D.member hp hi)))
  have he (r) (hr : r ∈ D.gang) : r ∈ D.extra :=
    ⟨D.current hr,fun hh => hp ⟨_,D.current hr,hh⟩⟩
  have hh (r) (hr : r ∈ D.gang) : D.label r ∈ F₃ ∙ D.label k := by
    refine mem_span_singleton.mpr ⟨D.ratio r / D.ratio k,?_⟩
    rw [← D.ratio_eq D.hk.1,← D.ratio_eq (D.current hr),h _ hr,
      ← mul_smul,div_mul_cancel₀ _ (D.ratio_ne D.hk.1)]
  exact D.no_three_extra (he _ hi) (he _ hl) D.hk hil hi.1.2 hl.1.2 (hh _ hi) (hh _ hl)

theorem low_source (hw : w ∈ P) (ha : a n *ᵥ w = 0) :
    a k *ᵥ w ∈ D.source m ⊔ D.source o := by
  obtain ⟨i,hi,hh⟩ := D.different
  have he : D.adjustment i w ∈ D.source m ⊔ D.source o :=
    mem_sup_right ((D.generated D.ho.1).ge (D.low_vector hi hw ha))
  apply (((D.source m ⊔ D.source o : Lines F₃).smul_mem_iff (sub_ne_zero.mpr hh))).mp
  have hu : D.shift i w ∈ D.source m ⊔ D.source o := mem_sup_left (D.at_m hi hw)
  have ht := (D.source m ⊔ D.source o : Lines F₃).sub_mem he
    (smul_mem _ (D.shade i) hu)
  rw [adjustment,shift,smul_sub,sub_sub_sub_cancel_left] at ht
  rwa [sub_smul]

theorem low_pair : ∃ w ∈ P, a n *ᵥ w = 0 ∧
    ∃ β : F₃, a k *ᵥ w = D.lead o + β • D.lead m := by
  obtain ⟨w,hw,hw',ha⟩ := D.cycle.inactive_vector
  obtain ⟨r,t,he⟩ := D.swap.cycle.two (D.low_source hw ha)
  have ht : t ≠ 0 := by
    intro hz
    exact D.full_input D.hk.1 hw hw'
      (by rw [he,hz,zero_smul,add_zero]; exact smul_mem _ _ (D.point D.hm.1.1).1)
  exact ⟨t⁻¹ • w,P.smul_mem _ hw,by rw [mulVec_smul,ha,smul_zero],t⁻¹ * r,
    by rw [mulVec_smul,he,smul_add,inv_smul_smul₀ ht,add_comm,mul_smul]⟩

theorem upper_pair : ∃ v ∈ P, ∃ α : F₃, a k *ᵥ v = D.lead n + α • D.lead m := by
  have he : D.source k ⊔ F₃ ∙ (D.lead m) = ⊤ := by
    have hlt : D.source k < D.source k ⊔ F₃ ∙ (D.lead m) :=
      lt_of_le_not_ge le_sup_left (fun hn => D.off_input D.hk.1
        (hn (mem_sup_right (mem_span_singleton_self _))))
    have hd := finrank_lt_finrank_of_lt hlt
    rw [D.source_dim D.hk.1.1] at hd
    exact Submodule.eq_of_le_of_finrank_le le_top (by rw [finrank_top,dimV]; exact hd)
  obtain ⟨_,⟨v,hv,rfl⟩,x,hx,hu⟩ := mem_sup.mp (he.ge
    (show D.lead n ∈ (⊤ : Lines F₃) from Submodule.mem_top))
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hx
  exact ⟨v,hv,-r,by rw [← hu,mulVecLin_apply,neg_smul,add_neg_cancel_right]⟩

end Flute

end

structure Flood (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃)
    (m n o j k d₀ : I) (B Y : M F₃) (u₀ : I) (v w : V F₃) (α β : F₃) : Prop
    extends Flute a b c P s f m n o j k d₀ B Y where
  spare_at : u₀ ∈ toFlute.toRibbon.toFiveLeaves.spare
  hv : v ∈ P
  hw : w ∈ P
  low : a n *ᵥ w = 0
  upper : a k *ᵥ v = toFlute.toRibbon.toFiveLeaves.lead n +
    α • toFlute.toRibbon.toFiveLeaves.lead m
  lower : a k *ᵥ w = toFlute.toRibbon.toFiveLeaves.lead o +
    β • toFlute.toRibbon.toFiveLeaves.lead m

section

variable {B C : M F₃} {d₀ u₀ : I} {α β : F₃}

theorem Flute.flood (D : Flute a b c P s f m n o j k d₀ B Y) :
    ∃ u₀ v w α β, Flood a b c P s f m n o j k d₀ B Y u₀ v w α β := by
  obtain ⟨u₀,hu⟩ : D.spare.Nonempty := by
    by_contra hn
    exact Room.impossible ⟨D,Set.not_nonempty_iff_eq_empty.mp hn⟩
  obtain ⟨v,hv,α,ha⟩ := D.upper_pair
  obtain ⟨w,hw,h0,β,hb⟩ := D.low_pair
  exact ⟨u₀,v,w,α,β,D,hu,hv,hw,h0,ha,hb⟩

namespace Flood

variable (D : Flood a b c P s f m n o j k d₀ B Y u₀ v w α β)
include D

theorem w_ne : w ≠ 0 := by
  intro h
  have hh := D.lower
  simp only [h,mulVec_zero] at hh
  exact D.cycle.cycle.independent (mem_sup_left (by
    rw [eq_neg_of_add_eq_zero_left hh.symm]
    exact neg_mem (smul_mem _ _ (D.point D.hm.1.1).1)))

theorem base : Apart F₃ w v := by
  refine ⟨D.w_ne,fun h => ?_⟩
  obtain ⟨r,hr⟩ := mem_span_singleton.mp h
  have hh : D.lead n + α • D.lead m ∈ D.source m ⊔ D.source o := by
    rw [← D.upper]
    simp only [← hr,mulVec_smul,D.lower]
    exact smul_mem _ _ (add_mem (mem_sup_right (D.point D.ho.1.1).1)
      (smul_mem _ _ (mem_sup_left (D.point D.hm.1.1).1)))
  exact D.swap.independent ((Submodule.add_mem_iff_left _
    (smul_mem _ _ (mem_sup_left (D.point D.hm.1.1).1))).mp hh)

theorem one : D.spare = {u₀} :=
  Set.Subset.antisymm (fun _ hi => (Set.ncard_le_one_iff (Set.toFinite _)).mp
    D.one_spare hi D.spare_at) (Set.singleton_subset_iff.mpr D.spare_at)

theorem low_m : D.levels m ≠ ⊤ := (D.cycle.short_others D.high_n D.spare_at).2
theorem low_o : D.levels o ≠ ⊤ := (D.cycle.short_others D.high_n D.spare_at).1

theorem span_o : finrank F₃ (D.levels o) = 2 := by
  have hm := finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr D.low_m)
  have ho := finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr D.low_o)
  rw [finrank_top,dimV] at hm ho
  have hh : 4 ≤ finrank F₃ (D.levels m) + finrank F₃ (D.levels o) := D.swap.cycle.pair_span
  omega

theorem shifted (hi : i ∈ D.gang) (hq : q ∈ P) {r : F₃}
    (hu : a k *ᵥ q = x + r • D.lead m) : ∃ t : F₃, D.input i *ᵥ q = x + t • D.lead m := by
  obtain ⟨t,ht⟩ := mem_span_singleton.mp ((D.generated D.hm.1).le (D.at_m hi hq))
  rw [Flute.shift] at ht
  exact ⟨r+t,by rw [eq_add_of_sub_eq ht.symm,hu,add_smul,add_comm (t • _),add_assoc]⟩

def first (D : Flood a b c P s f m n o j k d₀ B Y u₀ v w α β) (i : I) :=
    if hi : i ∈ D.gang then (D.shifted hi D.hv D.upper).choose else 0
def last (D : Flood a b c P s f m n o j k d₀ B Y u₀ v w α β) (i : I) :=
    if hi : i ∈ D.gang then (D.shifted hi D.hw D.lower).choose else 0

theorem first_eq (hi : i ∈ D.gang) :
    D.input i *ᵥ v = D.lead n + D.first i • D.lead m := by
  rw [first,dite_eq_left hi]
  exact (D.shifted hi D.hv D.upper).choose_spec
theorem last_eq (hi : i ∈ D.gang) :
    D.input i *ᵥ w = D.lead o + D.last i • D.lead m := by
  rw [last,dite_eq_left hi]
  exact (D.shifted hi D.hw D.lower).choose_spec

theorem forced (hi : i ∈ D.gang) (hq : q ∈ P) (hx : x ∈ D.planeQ) {r t : F₃}
    (hu : a k *ᵥ q = x + r • D.lead m) (hh : D.input i *ᵥ q = x + t • D.lead m) :
    D.shade i * t = D.shade k * r := by
  have he := D.at_q hi hq
  rw [Flute.adjustment,hh,hu,smul_add,smul_add,add_sub_add_comm,
    ← mul_smul,← mul_smul,← sub_smul _ _ (D.lead m)] at he
  have ht := (Submodule.add_mem_iff_right _ (D.planeQ.sub_mem (D.planeQ.smul_mem _ hx)
    (D.planeQ.smul_mem _ hx))).mp he
  exact by_contra fun hn => D.independent ((D.planeQ.smul_mem_iff (sub_ne_zero.mpr hn)).mp ht)

theorem first_t (hi : i ∈ D.gang) : D.shade i * D.first i = D.shade k * α :=
  D.forced hi D.hv D.n_in D.upper (D.first_eq hi)
theorem last_t (hi : i ∈ D.gang) : D.shade i * D.last i = D.shade k * β :=
  D.forced hi D.hw D.o_in D.lower (D.last_eq hi)

abbrev diffOut (D : Flood a b c P s f m n o j k d₀ B Y u₀ v w α β) (i : I) :=
    D.output i - D.output k
abbrev firstOut (D : Flood a b c P s f m n o j k d₀ B Y u₀ v w α β) (i : I) :=
    D.first i • D.output i - α • D.output k
abbrev lastOut (D : Flood a b c P s f m n o j k d₀ B Y u₀ v w α β) (i : I) :=
    D.last i • D.output i - β • D.output k

theorem row_v (hi : i ∈ D.gang) (hX : X ∈ D.host) (ht : trace (X*Y) = 0) :
    D.diffOut i *ᵥ X *ᵥ D.lead n + D.firstOut i *ᵥ X *ᵥ D.lead m = D.sigma i X • v := by
  obtain ⟨_,_,hh⟩ := D.toFlute.response hi D.hv
  have he := hh X hX
  rw [D.first_eq hi,D.upper,mulVec_add,mulVec_add,mulVec_smul,mulVec_smul,mulVec_add,
    mulVec_add,mulVec_smul,mulVec_smul,ht,zero_smul,sub_zero,add_sub_add_comm] at he
  rw [diffOut,firstOut,sub_mulVec,sub_mulVec _ _ (X *ᵥ D.lead m),smul_mulVec,smul_mulVec]
  exact he

theorem row_w (hi : i ∈ D.gang) (hX : X ∈ D.host) (ht : trace (X*Y) = 0) :
    D.diffOut i *ᵥ X *ᵥ D.lead o + D.lastOut i *ᵥ X *ᵥ D.lead m = D.sigma i X • w := by
  obtain ⟨_,_,hh⟩ := D.toFlute.response hi D.hw
  have he := hh X hX
  rw [D.last_eq hi,D.lower,mulVec_add,mulVec_add,mulVec_smul,mulVec_smul,mulVec_add,
    mulVec_add,mulVec_smul,mulVec_smul,ht,zero_smul,sub_zero,add_sub_add_comm] at he
  rw [diffOut,lastOut,sub_mulVec,sub_mulVec _ _ (X *ᵥ D.lead m),smul_mulVec,smul_mulVec]
  exact he

theorem image_o (hi : i ∈ D.gang) (hx : x ∈ D.levels o) :
    D.diffOut i *ᵥ x ∈ F₃ ∙ w := by
  obtain ⟨X,hX,hx⟩ := (D.swap.cycle.full_shadow D.low_m D.low_o).ge hx
  obtain ⟨r,hr⟩ := D.low_preimage hi D.hw D.w_ne D.low
  have he := D.chord hi D.hw (P.smul_mem r D.hw) hr hX.1
  rw [D.last_eq hi,D.lower,mulVec_add X,mulVec_add X,mulVec_smul X,mulVec_smul X,
    show X *ᵥ D.lead m = 0 from hX.2,smul_zero,smul_zero,add_zero,
    show X *ᵥ D.lead o = x from hx,← sub_mulVec] at he
  rw [diffOut,he]
  exact sub_mem (smul_mem _ _ (mem_span_singleton_self _))
    (smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self _)))

theorem image_m (hi : i ∈ D.gang) (hx : x ∈ D.levels m) :
    D.lastOut i *ᵥ x ∈ F₃ ∙ w := by
  obtain ⟨X,hX,hx⟩ := (D.cycle.cycle.full_shadow D.low_o D.low_m).ge hx
  have he := D.row_w hi hX.1 (D.o_zero hX)
  rw [show X *ᵥ D.lead o = 0 from hX.2,mulVec_zero,zero_add,show X *ᵥ D.lead m = x from hx] at he
  exact mem_span_singleton.mpr ⟨_,he.symm⟩

abbrev ridgeH (D : Flood a b c P s f m n o j k d₀ B Y u₀ v w α β) := hull b D.ridge

theorem sub_ridge : D.ridgeH ≤ D.host := hull_mono b Set.inter_subset_left

theorem hit_plane {L : Family F₃} (hL : 2 ≤ finrank F₃ L) (x : V F₃) :
    ∃ X ∈ L, X ≠ 0 ∧ X *ᵥ x ∈ D.levels o := by
  let F := BasisCase.pick x
  by_contra! h
  have hh : L ⊓ F.ker = ⊥ := by
    refine eq_bot_iff.mpr (fun X hX => (Submodule.mem_bot _).mpr (by_contra fun hn => ?_))
    exact h X hX.1 hn (by rw [show X *ᵥ x = 0 from hX.2]; exact zero_mem _)
  have he : L.map F ⊓ D.levels o = ⊥ := by
    refine eq_bot_iff.mpr (fun y hy => (Submodule.mem_bot _).mpr ?_)
    obtain ⟨X,hX,rfl⟩ := hy.1
    have hz : X = 0 := by_contra fun hn => h X hX hn hy.2
    rw [hz,map_zero]
  have hu := dim_map F L
  rw [hh,finrank_bot,add_zero] at hu
  have ht := finrank_sup_add_finrank_inf_eq (L.map F) (D.levels o)
  rw [he,finrank_bot,add_zero,hu,D.span_o] at ht
  have hd := (L.map F ⊔ D.levels o : Lines F₃).finrank_le
  rw [dimV,ht] at hd
  exact Nat.not_succ_le_self _ ((Nat.add_le_add_right hL 2).trans hd)

theorem at_o : ∃ X ∈ D.ridgeH, X ≠ 0 ∧ X *ᵥ D.lead o = 0 := by
  let F := BasisCase.pick (D.lead o)
  have hh := dim_map F D.ridgeH
  have ht : finrank F₃ (D.ridgeH.map F) ≤ 2 :=
    (finrank_mono (Submodule.map_mono D.sub_ridge)).trans D.span_o.le
  have hu : 3 ≤ finrank F₃ D.ridgeH := D.wide
  obtain ⟨X,hX,hX'⟩ := nonzero_of_dim (A := D.ridgeH ⊓ F.ker) (by omega)
  exact ⟨X,hX.1,hX',hX.2⟩

theorem at_n : ∃ X ∈ D.ridgeH, X ≠ 0 ∧ trace (X*Y) = 0 ∧ X *ᵥ D.lead n ∈ D.levels o := by
  let L := D.ridgeH ⊓ (pairing Y).ker
  have hh := dim_map (pairing Y) D.ridgeH
  have ht := (D.ridgeH.map (pairing Y)).finrank_le
  rw [finrank_self] at ht
  have hu : 3 ≤ finrank F₃ D.ridgeH := D.wide
  obtain ⟨X,hX,hX',hx⟩ := D.hit_plane (L := L) (by unfold L; omega) (D.lead n)
  exact ⟨X,hX.1,hX',by rw [trace_mul_comm]; exact hX.2,hx⟩

theorem force_ridge (hX : X ∈ D.ridgeH) (hX' : X ≠ 0) (ht : trace (X*Y) = 0) :
    ∃ i ∈ D.gang, D.sigma i X ≠ 0 := by
  by_contra! h
  have he := D.reduce (D.sub_ridge hX) ht h
  rw [D.one,show hull b {u₀} = F₃ ∙ (b u₀) from by simp [hull]] at he
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp he
  have hr : r ≠ 0 := fun h => hX' (by rw [h,zero_smul])
  exact D.without D.spare_at Set.inter_subset_left (fun h => D.spare_at.2 h.2)
    ((D.ridgeH.smul_mem_iff hr).mp hX)

theorem first_escapes : ∃ i ∈ D.gang, ∃ x ∈ D.levels m, D.firstOut i *ᵥ x ∉ F₃ ∙ w := by
  obtain ⟨X,hX,hX',ht,hx⟩ := D.at_n
  obtain ⟨i,hi,hu⟩ := D.force_ridge hX hX' ht
  have he := D.sub_ridge hX
  refine ⟨i,hi,_,D.stamp he m,fun hh => D.base.2 (((F₃ ∙ w).smul_mem_iff hu).mp ?_)⟩
  rw [← D.row_v hi he ht]
  exact add_mem (D.image_o hi hx) hh

theorem last_escapes : ∃ i ∈ D.gang, ∃ x ∈ D.levels m, D.lastOut i *ᵥ x ≠ 0 := by
  obtain ⟨X,hX,hX',hx⟩ := D.at_o
  have he := D.sub_ridge hX
  have ht := D.o_zero (X := X) ⟨he,hx⟩
  obtain ⟨i,hi,hu⟩ := D.force_ridge hX hX' ht
  refine ⟨i,hi,_,D.stamp he m,?_⟩
  have hh := D.row_w hi he ht
  rw [hx,mulVec_zero,zero_add] at hh
  rw [hh]
  exact smul_ne_zero hu D.w_ne

theorem align (hi : i ∈ D.gang) (h : D.shade i ≠ 0) :
    β • D.firstOut i = α • D.lastOut i := by
  have he : β * D.first i = α * D.last i := by
    rw [← mul_right_inj' h,mul_left_comm,mul_left_comm (D.shade i) α,D.first_t hi,D.last_t hi]
    ring
  rw [firstOut,lastOut,smul_sub β,smul_sub α (D.last i • D.output i),← mul_smul,← mul_smul,← mul_smul,← mul_smul,he,
    mul_comm β α]

theorem some_plain : D.plain.Nonempty := by
  by_contra hp
  have ht (i) (hi : i ∈ D.gang) : D.shade i ≠ 0 :=
    D.shade_ne ⟨D.current hi,fun hh => hp ⟨_,D.current hi,hh⟩⟩
  have hb : β ≠ 0 := by
    intro hz
    obtain ⟨i,hi,x,_,hx⟩ := D.last_escapes
    have hh := D.last_t hi
    simp only [hz,mul_zero] at hh
    exact hx (by simp only [lastOut,(mul_eq_zero.mp hh).resolve_left (ht i hi),hz,
      zero_smul,sub_zero,zero_mulVec])
  obtain ⟨i,hi,x,hx,he⟩ := D.first_escapes
  apply he
  apply ((F₃ ∙ w).smul_mem_iff hb).mp
  rw [← smul_mulVec,D.align hi (ht _ hi),smul_mulVec]
  exact smul_mem _ _ (D.image_m hi hx)

end Flood

end

structure Crossed (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃)
    (m n o j k d₀ : I) (B Y : M F₃) (u₀ : I) (v w : V F₃) (i l : I) : Prop
    extends Flood a b c P s f m n o j k d₀ B Y u₀ v w 0 0 where
  hi : i ∈ toFlood.toFlute.gang
  hl : l ∈ toFlood.toFlute.gang
  ia : toFlood.first i ≠ 0
  ib : toFlood.last i = 0
  lb : toFlood.last l ≠ 0

section

variable {B C : M F₃} {d₀ u₀ : I} {α β : F₃}

theorem Flood.crossed (D : Flood a b c P s f m n o j k d₀ B Y u₀ v w α β) :
    ∃ i l, Crossed a b c P s f m n o j k d₀ B Y u₀ v w i l := by
  obtain ⟨i,hi,x,hx,he⟩ := D.first_escapes
  obtain ⟨l,hl,y,_,hy⟩ := D.last_escapes
  have ha := D.first_t hi
  have hb := D.last_t hi
  rw [D.shade_zero (D.member D.some_plain hi),zero_mul] at ha hb
  have ha' := (mul_eq_zero.mp ha.symm).resolve_left (D.shade_ne D.hk)
  have hb' := (mul_eq_zero.mp hb.symm).resolve_left (D.shade_ne D.hk)
  subst α β
  simp only [firstOut,zero_smul,sub_zero,smul_mulVec] at he
  simp only [lastOut,zero_smul,sub_zero,smul_mulVec] at hy
  refine ⟨i,l,D,hi,hl,fun hh => he (by rw [hh,zero_smul];exact zero_mem _),?_,
    fun hh => hy (by rw [hh,zero_smul])⟩
  have ht := D.image_m hi hx
  simp only [lastOut,zero_smul,sub_zero,smul_mulVec] at ht
  exact by_contra fun hn => he (smul_mem _ _ (((F₃ ∙ w).smul_mem_iff hn).mp ht))

namespace Crossed

variable (D : Crossed a b c P s f m n o j k d₀ B Y u₀ v w i l)
include D

theorem duo_only {r} (hr : r ∈ D.gang) : r = i ∨ r = l := by
  by_contra! h
  have hil : i ≠ l := fun he => D.lb (he ▸ D.ib)
  have hh : 2 < D.gang.ncard := (Set.two_lt_ncard_iff (Set.toFinite _)).mpr
    ⟨r,i,l,hr,D.hi,D.hl,h.1,h.2,hil⟩
  have ht := D.counts
  rw [D.one,Set.ncard_singleton] at ht
  omega

theorem zero_i (hX : X ∈ D.atPoint (D.lead o)) : D.sigma i X = 0 := by
  have hh := D.row_w D.hi hX.1 (D.o_zero hX)
  simp only [Flood.lastOut,D.ib,zero_smul,sub_zero,zero_mulVec,
    show X *ᵥ D.lead o = 0 from hX.2,mulVec_zero,zero_add] at hh
  exact (smul_eq_zero_iff_left D.w_ne).mp hh.symm

theorem last_image (hx : x ∈ D.levels m) : D.output l *ᵥ x ∈ F₃ ∙ w := by
  have he := D.image_m D.hl hx
  simpa only [Flood.lastOut,zero_smul,sub_zero,smul_mulVec,
    Submodule.smul_mem_iff _ D.lb] using he

end Crossed

end

section

variable {B C : M F₃} {d₀ u₀ : I}

namespace Crossed

variable (D : Crossed a b c P s f m n o j k d₀ B Y u₀ v w i l)
include D

theorem shadow_i (hX : X ∈ D.host) (hx : X *ᵥ D.lead o = b i *ᵥ D.lead o) :
    trace (X*Y) = 0 ∧ D.sigma i X ≠ 0 := by
  have hh : X - b i ∈ D.atPoint (D.lead o) :=
    ⟨D.host.sub_mem hX (mem_hull b (D.regular_at D.hi)),show (X-b i) *ᵥ D.lead o = 0 from
      by rw [sub_mulVec,hx,sub_self]⟩
  have ht := D.o_zero hh
  have hu := D.zero_i hh
  rw [Matrix.sub_mul,trace_sub,D.wave_off D.hi,sub_zero] at ht
  rw [Flute.sigma,Matrix.sub_mul,trace_sub] at hu
  exact ⟨ht,fun h => D.loud D.hi ((sub_eq_zero.mp hu).symm.trans h)⟩

theorem full_i : ∃ X ∈ D.atPoint (D.lead m), trace (X*Y) = 0 ∧ D.sigma i X ≠ 0 := by
  obtain ⟨X,hX,hx⟩ := (D.swap.cycle.full_shadow D.low_m D.low_o).ge
    (D.stamp (mem_hull b (D.regular_at D.hi)) o)
  exact ⟨X,hX,D.shadow_i hX.1 hx⟩

theorem seen_i (hx : D.diffOut i *ᵥ x ∈ F₃ ∙ w) : x ∈ D.levels o := by
  let L := (F₃ ∙ w).comap (D.diffOut i).mulVecLin
  obtain ⟨X,hX,ht,hu⟩ := D.full_i
  have h : X *ᵥ D.lead n ∉ L := by
    intro hn
    have hh := D.row_v D.hi hX.1 ht
    rw [show X *ᵥ D.lead m = 0 from hX.2,mulVec_zero,add_zero] at hh
    exact D.base.2 (((F₃ ∙ w).smul_mem_iff hu).mp (hh ▸
      (show D.diffOut i *ᵥ X *ᵥ D.lead n ∈ F₃ ∙ w from hn)))
  have he : L < ⊤ := lt_of_le_not_ge le_top (fun hh => h (hh Submodule.mem_top))
  have hh := finrank_lt_finrank_of_lt he
  rw [finrank_top,dimV] at hh
  have hl : D.levels o ≤ L := fun _ h => D.image_o D.hi h
  exact (Submodule.eq_of_le_of_finrank_le hl (by rw [D.span_o]; exact Nat.le_of_lt_succ hh)).ge hx

theorem both (hx : x ∈ D.levels m) (hx' : x ∈ D.levels o) :
    D.output i *ᵥ x ∈ F₃ ∙ w := by
  have hh := D.image_o D.hi hx'
  have hu := D.image_o D.hl hx'
  rw [Flood.diffOut,sub_mulVec] at hh hu
  exact (Submodule.sub_mem_iff_left _
    ((Submodule.sub_mem_iff_right _ (D.last_image hx)).mp hu)).mp hh

theorem spare_detect (hX : X ∈ D.atPoint (D.lead o)) (hp : X *ᵥ D.lead m ∈ D.levels o) :
    X *ᵥ D.lead n ∈ D.levels o ∧ X ∈ hull b D.spare := by
  have ht := D.o_zero hX
  have hh := D.row_v D.hi hX.1 ht
  simp only [D.zero_i hX,zero_smul,Flood.firstOut,sub_zero,smul_mulVec] at hh
  have hn := D.seen_i (x := X *ᵥ D.lead n) (by
    rw [eq_neg_of_add_eq_zero_left hh]
    exact neg_mem (smul_mem _ _ (D.both (D.stamp hX.1 m) hp)))
  refine ⟨hn,D.reduce hX.1 ht (fun r hr => ?_)⟩
  rcases D.duo_only hr with rfl|rfl
  · exact D.zero_i hX
  by_contra he
  apply D.base.2
  apply ((F₃ ∙ w).smul_mem_iff he).mp
  rw [← D.row_v D.hl hX.1 ht]
  simp only [Flood.firstOut,zero_smul,sub_zero,smul_mulVec]
  exact add_mem (D.image_o D.hl hn) (smul_mem _ _ (D.last_image (D.stamp hX.1 m)))

theorem spare_images :
    b u₀ *ᵥ D.lead o = 0 ∧ b u₀ *ᵥ D.lead m ∈ D.levels o ∧ b u₀ *ᵥ D.lead n ∈ D.levels o := by
  have hl := D.level_count o
  rw [D.span_o] at hl
  obtain ⟨X,hX,hX',hp⟩ := D.hit_plane (L := D.atPoint (D.lead o)) (by omega) (D.lead m)
  obtain ⟨hn,hs⟩ := D.spare_detect hX hp
  rw [D.one,show hull b {u₀} = F₃ ∙ (b u₀) from by simp [hull]] at hs
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hs
  have hr : r ≠ 0 := fun h => hX' (by rw [h,zero_smul])
  have ho : (r • b u₀) *ᵥ D.lead o = 0 := hX.2
  rw [smul_mulVec,smul_eq_zero_iff_right hr] at ho
  rw [smul_mulVec,Submodule.smul_mem_iff _ hr] at hp hn
  exact ⟨ho,hp,hn⟩

theorem shifted (x : V F₃) : ∃ t : F₃, x - t • D.lead o ∈ D.source u₀ := by
  have hn : D.lead o ∉ D.source u₀ := by
    intro he
    exact D.chosen D.spare_at _ he D.cycle.cycle.mark_ne (by rw [D.spare_images.1];exact zero_mem _)
  have he : D.source u₀ ⊔ F₃ ∙ (D.lead o) = ⊤ := by
    have hlt : D.source u₀ < D.source u₀ ⊔ F₃ ∙ (D.lead o) :=
      lt_of_le_not_ge le_sup_left (fun h => hn (h (mem_sup_right (mem_span_singleton_self _))))
    have hd := finrank_lt_finrank_of_lt hlt
    rw [D.source_dim D.spare_at.1] at hd
    exact Submodule.eq_of_le_of_finrank_le le_top (by rw [finrank_top,dimV]; exact hd)
  obtain ⟨q,hq,p,hp,hx⟩ := mem_sup.mp (he.ge (show x ∈ (⊤ : Lines F₃) from Submodule.mem_top))
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hp
  exact ⟨r,by rwa [← hx,add_sub_cancel_right]⟩

theorem on_dark (hX : X ∈ D.ridgeH) (hx : X *ᵥ D.lead o = 0)
    (x : V F₃) : X *ᵥ x ∈ D.target u₀ := by
  obtain ⟨t,ht⟩ := D.shifted x
  have hh := D.in_target D.spare_at hX ht
  rwa [mulVec_sub,mulVec_smul,hx,smul_zero,sub_zero] at hh

theorem target_m : D.target u₀ ≤ D.levels m := by
  obtain ⟨X,hX,hX',hx⟩ := D.at_o
  have hm : X *ᵥ D.lead m ≠ 0 := fun hh => hX' (D.swap.cycle.nonzero (D.sub_ridge hX) hh hx)
  intro x hx'
  obtain ⟨r,rfl⟩ := Gauge.align (D.target_small D.spare_at) (D.on_dark hX hx _) hm hx'
  exact smul_mem _ _ (D.stamp (D.sub_ridge hX) m)

theorem proper : ¬ D.levels o ≤ D.levels m := by
  intro hh
  have ht := finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr D.low_m)
  rw [finrank_top,dimV] at ht
  have he := Submodule.eq_of_le_of_finrank_le hh (by rw [D.span_o];exact Nat.le_of_lt_succ ht)
  obtain ⟨r,hr,x,hx,hx'⟩ := D.first_escapes
  apply hx'
  simp only [Flood.firstOut,zero_smul,sub_zero,smul_mulVec]
  apply smul_mem
  rcases D.duo_only hr with rfl|rfl
  · exact D.both hx (he.ge hx)
  exact D.last_image hx

theorem m_in : D.lead m ∈ D.source u₀ := by
  obtain ⟨t,ht⟩ := D.shifted (D.lead m)
  by_cases hh : t = 0
  · rwa [hh,zero_smul,sub_zero] at ht
  apply False.elim
  refine D.proper ?_
  rw [Axes.levels,map_le_iff_le_comap]
  refine hull_le.mpr fun r hr => ?_
  change b r *ᵥ D.lead o ∈ D.levels m
  by_cases he : r ∈ D.ridge
  · have hu := D.target_m (D.in_target D.spare_at (mem_hull b he) ht)
    rw [mulVec_sub,mulVec_smul,Submodule.sub_mem_iff_right _ (D.stamp (mem_hull b hr) m),
      Submodule.smul_mem_iff _ hh] at hu
    exact hu
  have hu : r ∈ D.spare := ⟨hr,fun h => he ⟨hr,h⟩⟩
  rw [show r = u₀ from D.one.le hu,D.spare_images.1]
  exact zero_mem _

theorem calibrated : ∃ A ∈ D.ridgeH, A *ᵥ D.lead m = 0 ∧ trace (A*Y) = 0 ∧ D.sigma i A ≠ 0 := by
  obtain ⟨X,hX,hX',hx⟩ := D.at_o
  have hm : X *ᵥ D.lead m ≠ 0 := fun hh => hX' (D.swap.cycle.nonzero (D.sub_ridge hX) hh hx)
  obtain ⟨r,hr⟩ := Gauge.align (D.target_small D.spare_at)
    (D.in_target D.spare_at hX D.m_in) hm (D.in_target D.spare_at (mem_hull b (D.group D.hi)) D.m_in)
  let A := b i - r • X
  have ha : A ∈ D.ridgeH := D.ridgeH.sub_mem (mem_hull b (D.group D.hi)) (smul_mem _ _ hX)
  exact ⟨A,ha,by rw [show A = _ from rfl,sub_mulVec,smul_mulVec,hr,sub_self],
    D.shadow_i (D.sub_ridge ha) (by rw [show A = _ from rfl,sub_mulVec,smul_mulVec,hx,smul_zero,sub_zero])⟩

theorem signal_target {t : F₃} (ht : D.lead n - t • D.lead o ∈ D.source u₀)
    {r : I} (hr : r ∈ D.gang) (hx : x ∈ D.target u₀) :
    D.diffOut r *ᵥ x ∈ F₃ ∙ (v - t • w) := by
  obtain ⟨A,hA,hp,hT,hA'⟩ := D.calibrated
  have hh (r) (hr : r ∈ D.gang) :
      D.diffOut r *ᵥ A *ᵥ (D.lead n - t • D.lead o) = D.sigma r A • (v - t • w) := by
    have hu := D.row_v hr (D.sub_ridge hA) hT
    have he := D.row_w hr (D.sub_ridge hA) hT
    rw [hp,mulVec_zero,add_zero] at hu he
    rw [mulVec_sub,mulVec_smul,mulVec_sub,mulVec_smul,hu,he,smul_sub,smul_comm t]
  have hv : v - t • w ≠ 0 := fun h => D.base.2 (mem_span_singleton.mpr ⟨t,(sub_eq_zero.mp h).symm⟩)
  have hz : A *ᵥ (D.lead n - t • D.lead o) ≠ 0 := by
    intro he
    have hu := hh i D.hi
    rw [he,mulVec_zero] at hu
    exact smul_ne_zero hA' hv hu.symm
  obtain ⟨s,rfl⟩ := Gauge.align (D.target_small D.spare_at) (D.in_target D.spare_at hA ht) hz hx
  rw [mulVec_smul,hh _ hr]
  exact smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self _))

theorem dark_l (hX : X ∈ D.ridgeH) (hX' : X ≠ 0) (hx : X *ᵥ D.lead o = 0) :
    D.sigma l X ≠ 0 := by
  have he : X ∈ D.atPoint (D.lead o) := ⟨D.sub_ridge hX,hx⟩
  obtain ⟨r,hr,hu⟩ := D.force_ridge hX hX' (D.o_zero he)
  rcases D.duo_only hr with hi|hl
  · exact (hu (hi.symm ▸ D.zero_i he)).elim
  exact hl ▸ hu

end Crossed

theorem Crossed.impossible (D : Crossed a b c P s f m n o j k d₀ B Y u₀ v w i l) : False := by
  obtain ⟨t,ht⟩ := D.shifted (D.lead n)
  obtain ⟨X,hX,hX',hx⟩ := D.at_o
  have he : X ∈ D.atPoint (D.lead o) := ⟨D.sub_ridge hX,hx⟩
  have hn := D.signal_target ht D.hi (D.on_dark hX hx (D.lead n))
  have hm := D.signal_target ht D.hi (D.on_dark hX hx (D.lead m))
  have hl := D.signal_target ht D.hl (D.on_dark hX hx (D.lead m))
  let L := F₃ ∙ (v - t • w)
  have hi : D.output i *ᵥ X *ᵥ D.lead m ∈ L := by
    have hh := D.row_v D.hi he.1 (D.o_zero he)
    simp only [D.zero_i he,Flood.firstOut,zero_smul,sub_zero,smul_mulVec] at hh
    exact (L.smul_mem_iff D.ia).mp (by rw [eq_neg_of_add_eq_zero_right hh];exact neg_mem hn)
  rw [Flood.diffOut,sub_mulVec] at hm hl
  have hk := (Submodule.sub_mem_iff_right _ hi).mp hm
  have hu := (Submodule.sub_mem_iff_left _ hk).mp hl
  have hh := D.row_w D.hl he.1 (D.o_zero he)
  simp only [hx,Flood.lastOut,zero_smul,sub_zero,smul_mulVec,mulVec_zero,zero_add] at hh
  have hw : w ∈ L := (L.smul_mem_iff (D.dark_l hX hX' hx)).mp
    (by rw [← hh]; exact L.smul_mem _ hu)
  obtain ⟨r,hr⟩ := mem_span_singleton.mp hw
  have hr' : r ≠ 0 := fun h => D.w_ne (hr.symm.trans (by rw [h,zero_smul]))
  apply D.base.2
  have hv : v - t • w ∈ F₃ ∙ w :=
    ((F₃ ∙ w).smul_mem_iff hr').mp (by rw [hr];exact mem_span_singleton_self _)
  exact (Submodule.sub_mem_iff_left _ (smul_mem _ _ (mem_span_singleton_self _))).mp hv

theorem Reed.impossible (D : Reed a b c P s f m n o) : False := by
  obtain ⟨_,_,_,_,_,_,_,E⟩ := D.flute
  obtain ⟨_,_,_,_,_,G⟩ := E.flood
  obtain ⟨_,_,H⟩ := G.crossed
  exact H.impossible

theorem Ribbon.monochrome (D : Ribbon a b c P s f) : ¬ D.mixed := by
  intro h
  obtain ⟨_,_,_,E⟩ := D.axes h
  obtain ⟨_,_,_,G⟩ := E.reed
  exact G.impossible

end

/-- The circuit has one label direction. A distinguished regular single and a
painted position off the colour of the single fix the two label directions. -/
structure MonoC (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃)
    (m j r₀ : I) : Prop extends Ribbon a b c P s f where
  hm : m ∈ toRibbon.toFiveLeaves.painted
  hj : j ∈ toRibbon.toFiveLeaves.ridge
  free : j ∈ toRibbon.single
  root : r₀ ∈ toRibbon.circuit
  contrast : toRibbon.label m ∉ F₃ ∙ toRibbon.label j

theorem Ribbon.mono (D : Ribbon a b c P s f) :
    ∃ m j r₀, MonoC a b c P s f m j r₀ := by
  obtain ⟨r₀,hr⟩ := D.present
  obtain ⟨j,hj,h⟩ := D.unbound (Twin.one _ (D.label r₀))
  obtain ⟨m,hm,hh⟩ := D.shapes (Twin.one _ (D.label j))
  exact ⟨_,_,_,D,hm,hj,⟨hj.1,fun hs => D.monochrome ⟨_,hr,_,hs,h⟩⟩,hr,hh⟩

section

variable {r₀ : I}

namespace MonoC

variable (D : MonoC a b c P s f m j r₀)
include D

abbrev pt (D : MonoC a b c P s f m j r₀) := D.lead m
abbrev color (D : MonoC a b c P s f m j r₀) := D.label r₀
abbrev planeQ (D : MonoC a b c P s f m j r₀) := D.source j
abbrev cone (D : MonoC a b c P s f m j r₀) := hull b D.circuit
abbrev cspace (D : MonoC a b c P s f m j r₀) := hull b D.single
abbrev level (D : MonoC a b c P s f m j r₀) (x : V F₃) := D.host.map (BasisCase.pick x)
abbrev marked_off (D : MonoC a b c P s f m j r₀) :=
    {i ∈ D.painted | D.label i ∉ F₃ ∙ D.label j}

theorem pt_ne : D.pt ≠ 0 := (D.point D.hm.1.1).2
theorem plane_dim : finrank F₃ D.planeQ = 2 := D.source_dim D.hj.1
theorem apart : D.color ∉ F₃ ∙ D.label j := D.missed D.hj D.free D.root
theorem one_color (hi : i ∈ D.circuit) : D.label i ∈ F₃ ∙ D.color :=
  by_contra fun h => D.monochrome ⟨_,D.root,_,hi,h⟩
theorem off_ray (hi : i ∈ D.marked_off) : D.source i = D.source m :=
  D.limited D.hj D.free D.hm.1.1 D.contrast hi.1 hi.2 D.hm D.contrast

theorem cut (hy : D.label j ⬝ᵥ y = 0) (hy' : D.label m ⬝ᵥ y ≠ 0) :
    D.network.map (BasisCase.pick y) = D.source m :=
  (Submodule.eq_of_le_of_finrank_le (D.land hy' D.hm)
    ((D.aperture D.hj D.free hy).trans (D.one_source D.hm.1).ge)).symm

theorem common_axis (hh : dy x D.color ∈ D.network) : x ∈ D.source m := by
  obtain ⟨y,hy,hy'⟩ := Ribbon.dual D.apart
  have hn : D.label m ⬝ᵥ y ≠ 0 := by
    intro hz
    obtain ⟨r,t,he⟩ := (show Apart F₃ (D.label j) (D.label m) from
      ⟨D.tag D.hj,D.contrast⟩).expand (D.full_flag D.hf) (D.tag_space D.hj.1.1)
        (D.tag_space D.hm.1.1) (D.tag_space D.root.1.1)
    exact hy' (by rw [he,add_dotProduct,smul_dotProduct,smul_dotProduct,hy,hz,
      smul_zero,smul_zero,zero_add])
  exact ((D.source m).smul_mem_iff hy').mp
    ((D.cut hy hn).le ⟨_,hh,dy_project _ _ _⟩)

end MonoC

end

structure Tint (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃)
    (m j r₀ : I) (x v₀ : V F₃) : Prop extends MonoC a b c P s f m j r₀ where
  hx : x ∈ normal (toMonoC.toRibbon.toFiveLeaves.source m)
  hv : v₀ ∈ P
  heard : ∀ i ∈ toMonoC.toRibbon.circuit, x ⬝ᵥ a i *ᵥ v₀ ≠ 0

section

variable {r₀ : I}

namespace MonoC

variable (D : MonoC a b c P s f m j r₀)
include D

theorem pair_left (hi : i ∈ D.circuit) (h : D.pair k i Y) : trace (b k * Y) ≠ 0 := by
  intro hz
  refine (Ribbon.other D.toRibbon hi.1 h.2.2.2.1 (fun l hl hli => ?_)).2 hi
  by_cases hk : l = k
  · exact hk.symm ▸ hz
  exact h.2.2.2.2 _ hl hli hk

theorem weighted (h : D.pair k i Y)
    {r t : F₃} (hr : r • D.color = D.label i) (ht : t • D.color = D.label k)
    (hv : v ∈ P) : trace (b i*Y) • r • (a i *ᵥ v) +
      trace (b k*Y) • t • (a k *ᵥ v) ∈ D.source m := by
  have hh := D.closed hv Y
  rw [D.stack_eq,D.two_sum _ h] at hh
  change trace (b i*Y) • dy (a i *ᵥ v) (D.label i) +
    trace (b k*Y) • dy (a k *ᵥ v) (D.label k) ∈ _ at hh
  apply D.common_axis
  rw [← hr,← ht] at hh
  simpa only [dy,add_vecMulVec,smul_vecMulVec,vecMulVec_smul] using hh

theorem pick : ∃ x v₀, Tint a b c P s f m j r₀ x v₀ := by
  obtain ⟨q,hq,hq'⟩ := outside (A := D.source r₀) (B := D.source m) (by
    rw [D.source_dim D.root.1,D.one_source D.hm.1]; decide)
  obtain ⟨v,hv,rfl⟩ := hq
  rw [← normal_normal (D.source m),normal_mem] at hq'
  push Not at hq'
  obtain ⟨x,hx,hx'⟩ := hq'
  rw [dotProduct_comm,mulVecLin_apply] at hx'
  refine ⟨x,v,D,hx,hv,fun i hi => ?_⟩
  by_cases h : i = r₀
  · rwa [h]
  obtain ⟨Y,hy,hu⟩ := D.sector D.root hi.1 h
  have hh : D.pair r₀ i Y := ⟨D.root,hi.1,h,hy,hu⟩
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (D.one_color hi)
  have he := normal_mem.mp hx _ (D.weighted hh hr (one_smul _ _) hv)
  intro hz
  rw [one_smul,dotProduct_add,dotProduct_smul,dotProduct_smul,dotProduct_smul,hz,
    smul_zero,smul_zero,zero_add] at he
  exact smul_ne_zero (D.pair_left hi hh) hx' he

end MonoC

end

section

variable {r₀ : I} {v₀ : V F₃}

namespace Tint

variable (D : Tint a b c P s f m j r₀ x v₀)
include D

def ratio (D : Tint a b c P s f m j r₀ x v₀) (i : I) :=
    if hi : i ∈ D.circuit then (mem_span_singleton.mp (D.one_color hi)).choose else 0
abbrev gain (_D : Tint a b c P s f m j r₀ x v₀) (i : I) := x ⬝ᵥ a i *ᵥ v₀
abbrev input (D : Tint a b c P s f m j r₀ x v₀) (i : I) := (D.gain i)⁻¹ • a i
abbrev output (D : Tint a b c P s f m j r₀ x v₀) (i : I) := (D.ratio i)⁻¹ • c i
abbrev coeff (D : Tint a b c P s f m j r₀ x v₀) (i : I) := D.ratio i * D.gain i

theorem ratio_eq (hi : i ∈ D.circuit) : D.ratio i • D.color = D.label i := by
  rw [ratio,dite_eq_left hi]
  exact (mem_span_singleton.mp (D.one_color hi)).choose_spec

theorem ratio_ne (hi : i ∈ D.circuit) : D.ratio i ≠ 0 :=
  fun h => D.tag (D.circuit_ridge hi) (by rw [← D.ratio_eq hi,h,zero_smul])

theorem coeff_ne (hi : i ∈ D.circuit) : D.coeff i ≠ 0 :=
  mul_ne_zero (D.ratio_ne hi) (D.heard i hi)

theorem weight (hi : i ∈ D.circuit) (hk : k ∈ D.circuit) (h : D.pair k i Y) :
    trace (b i*Y) * D.coeff i + trace (b k*Y) * D.coeff k = 0 := by
  have he := normal_mem.mp D.hx _ (D.weighted h (D.ratio_eq hi) (D.ratio_eq hk) D.hv)
  simpa only [dotProduct_add,dotProduct_smul,smul_eq_mul] using he

theorem tune (hi : i ∈ D.circuit) (hk : k ∈ D.circuit) (hik : i ≠ k) :
    ∃ Y, D.pair k i Y ∧ trace (b i * Y) * D.coeff i = 1 ∧ trace (b k * Y) * D.coeff k = -1 := by
  obtain ⟨Y,hy,hu⟩ := D.sector hk hi.1 hik
  let Z := (trace (b i*Y) * D.coeff i)⁻¹ • Y
  have hz (X) : trace (X*Z) = (trace (b i*Y) * D.coeff i)⁻¹ * trace (X*Y) := by
    rw [show Z = _ from rfl,Matrix.mul_smul,trace_smul,smul_eq_mul]
  have h : D.pair k i Z := ⟨hk,hi.1,hik,by rw [hz]; exact mul_ne_zero (inv_ne_zero (mul_ne_zero hy (D.coeff_ne hi))) hy,fun l hl hli hlk => by
      rw [hz,hu _ hl hli hlk,mul_zero]⟩
  have he : trace (b i * Z) * D.coeff i = 1 := by
    rw [hz,mul_assoc,inv_mul_cancel₀ (mul_ne_zero hy (D.coeff_ne hi))]
  exact ⟨Z,h,he,(eq_neg_of_add_eq_zero_right (D.weight hi hk h)).trans (congrArg Neg.neg he)⟩

def test (D : Tint a b c P s f m j r₀ x v₀) (i k : I) :=
    if h : i ∈ D.circuit ∧ k ∈ D.circuit ∧ i ≠ k
      then (D.tune h.1 h.2.1 h.2.2).choose else 0
abbrev delta (D : Tint a b c P s f m j r₀ x v₀) (i k : I) (X : M F₃) :=
    trace (X * D.test i k)

theorem tune_spec (hi : i ∈ D.circuit) (hk : k ∈ D.circuit) (hik : i ≠ k) :
    D.pair k i (D.test i k) ∧ D.delta i k (b i) * D.coeff i = 1 ∧
      D.delta i k (b k) * D.coeff k = -1 := by
  simp only [delta,test,dite_eq_left (show i ∈ D.circuit ∧ k ∈ D.circuit ∧ i ≠ k from ⟨hi,hk,hik⟩)]
  exact (D.tune hi hk hik).choose_spec

theorem loud (hi : i ∈ D.circuit) (hk : k ∈ D.circuit) (hik : i ≠ k) :
    D.delta i k (b i) ≠ 0 := (D.tune_spec hi hk hik).1.2.2.2.1

theorem tune_self (i : I) (X : M F₃) : D.delta i i X = 0 := by
  simp [delta,test]

theorem mute (hi : i ∈ D.circuit) (hk : k ∈ D.circuit) (hl : l ∈ D.regular)
    (hli : l ≠ i) (hlk : l ≠ k) : D.delta i k (b l) = 0 := by
  by_cases hik : i = k
  · rw [hik,D.tune_self]
  exact (D.tune_spec hi hk hik).1.2.2.2.2 _ hl hli hlk

theorem score (hi : i ∈ D.circuit) (hk : k ∈ D.circuit) (v : V F₃) :
    D.stack v (D.test i k) =
        dy (D.input i *ᵥ v - D.input k *ᵥ v) D.color := by
  by_cases hik : i = k
  · simp [hik,D.stack_eq,test,dy]
  obtain ⟨hh,h₁,h₂⟩ := D.tune_spec hi hk hik
  rw [D.stack_eq,D.two_sum _ hh]
  change D.delta i k (b i) • dy (a i *ᵥ v) (D.label i) +
    D.delta i k (b k) • dy (a k *ᵥ v) (D.label k) = _
  rw [← D.ratio_eq hi,← D.ratio_eq hk]
  have h (l : I) (hl : l ∈ D.circuit) : a l *ᵥ v = D.gain l • D.input l *ᵥ v := by
    rw [input,smul_mulVec,smul_inv_smul₀ (D.heard l hl)]
  rw [h i hi,h k hk]
  simp only [dy,vecMulVec_smul,smul_vecMulVec,sub_vecMulVec]
  rw [coeff] at h₁ h₂
  rw [← mul_smul (D.ratio i),← mul_smul (D.ratio k),← mul_smul,← mul_smul,h₁,h₂,one_smul,neg_smul,one_smul,sub_eq_add_neg]

theorem difference (hi : i ∈ D.circuit) (hk : k ∈ D.circuit) (hv : v ∈ P) :
    D.input i *ᵥ v - D.input k *ᵥ v ∈ D.source m := by
  apply D.common_axis
  rw [← D.score hi hk]
  exact D.closed hv _

theorem scale (hi : i ∈ D.circuit) (X : M F₃) (v : V F₃) :
    c i *ᵥ X *ᵥ a i *ᵥ v = D.coeff i • D.output i *ᵥ X *ᵥ D.input i *ᵥ v := by
  rw [coeff,output,input,smul_mulVec,smul_mulVec,mulVec_smul,mulVec_smul,
    mul_comm,mul_smul,smul_inv_smul₀ (D.ratio_ne hi),smul_inv_smul₀ (D.heard i hi)]

theorem solo (hi : i ∈ D.circuit) (hk : k ∈ D.circuit) (hv : v ∈ P)
    {F : M F₃ →ₗ[F₃] V F₃} (hF : D.Aligned f X F) :
    D.output i *ᵥ X *ᵥ D.input i *ᵥ v - D.output k *ᵥ X *ᵥ D.input k *ᵥ v -
      F (dy (D.input i *ᵥ v - D.input k *ᵥ v) D.color) = D.delta i k X • v := by
  by_cases hik : i = k
  · simp [hik,D.tune_self,dy]
  obtain ⟨hh,h₁,h₂⟩ := D.tune_spec hi hk hik
  have ht := D.aligned_sum D.hf hv hF (D.test i k)
  simp only [smul_sub,sum_sub_distrib,← map_smul F,← map_sum F,← D.stack_eq] at ht
  rw [D.two_sum _ hh,D.score hi hk,D.scale hi,D.scale hk,← mul_smul,← mul_smul] at ht
  rw [delta] at h₁ h₂
  rw [h₁,h₂,neg_smul,one_smul,one_smul,← sub_eq_add_neg] at ht
  exact ht

theorem same (hi : i ∈ D.circuit) (hk : k ∈ D.circuit) (hv : v ∈ P)
    (hu : D.input i *ᵥ v = D.input k *ᵥ v) (hX : X ∈ D.host) :
    (D.output i - D.output k) *ᵥ X *ᵥ D.input k *ᵥ v = D.delta i k X • v := by
  obtain ⟨F,hF⟩ := D.interpolate D.hf hX
  rw [← D.solo hi hk hv hF,sub_mulVec,hu,sub_self,dy,zero_vecMulVec,map_zero,sub_zero]

theorem image (hi : i ∈ D.circuit) :
    P.map (D.input i).mulVecLin = D.source i := by
  rw [input]
  ext v
  constructor
  · rintro ⟨w,hw,rfl⟩
    rw [mulVecLin_apply,smul_mulVec]
    exact (D.source i).smul_mem (D.gain i)⁻¹ ⟨w,hw,rfl⟩
  rintro ⟨w,hw,rfl⟩
  exact ⟨D.gain i • w,P.smul_mem _ hw,by
    simp only [mulVecLin_apply,smul_mulVec,mulVec_smul,smul_inv_smul₀ (D.heard i hi)]⟩

theorem injective (hi : i ∈ D.circuit) (hv : v ∈ P) (h : D.input i *ᵥ v = 0) : v = 0 := by
  by_contra hn
  apply D.point_nonzero hi.1 hv hn
  rw [input,smul_mulVec] at h
  exact (smul_eq_zero.mp h).resolve_left (inv_ne_zero (D.heard i hi))

end Tint

end

section

variable {r₀ : I}

namespace MonoC

variable (D : MonoC a b c P s f m j r₀)
include D

theorem cone_le : D.cone ≤ D.host := hull_mono b (fun _ h => h.1)
theorem cspace_le : D.cspace ≤ D.host := hull_mono b (fun _ h => h.1)
theorem cone_cspace : D.cone ⊔ D.cspace = D.host := by
  refine le_antisymm (sup_le D.cone_le D.cspace_le) (hull_le.mpr fun i hi => ?_)
  by_cases h : i ∈ D.circuit
  · exact (le_sup_left : D.cone ≤ D.cone ⊔ D.cspace) (mem_hull b h)
  exact (le_sup_right : D.cspace ≤ D.cone ⊔ D.cspace)
    (mem_hull b (show i ∈ D.single from ⟨hi,h⟩))

theorem sizes : D.single.ncard + D.circuit.ncard = 5 :=
  (Set.ncard_sdiff_add_ncard_of_subset (show D.circuit ⊆ D.regular from fun _ h => h.1)).trans D.five

theorem limits : finrank F₃ D.cone ≤ D.circuit.ncard - 1 := by
  have hh : D.cone ≤ hull b (D.circuit \ {r₀}) := by
    refine hull_le.mpr fun i hi => ?_
    by_cases h : i = r₀
    · exact h.symm ▸ D.regular_circuit D.root
    exact mem_hull b (show i ∈ D.circuit \ {r₀} from ⟨hi,h⟩)
  exact ((finrank_mono hh).trans (width_le _ _)).trans (Set.ncard_sdiff_singleton_of_mem D.root).le

theorem counts : finrank F₃ D.cone + 1 = D.circuit.ncard ∧
    finrank F₃ D.cspace = D.single.ncard ∧ finrank F₃ (D.cone ⊓ D.cspace : Submodule _ _) = 0 := by
  have h := finrank_sup_add_finrank_inf_eq D.cone D.cspace
  rw [D.cone_cspace,show finrank F₃ D.host = 4 from D.regular_width] at h
  have := D.sizes
  have := D.limits
  have : finrank F₃ D.cspace ≤ D.single.ncard := width_le _ _
  have := D.many
  omega

theorem cone_ge : 2 ≤ finrank F₃ D.cone := by have := D.counts.1; have := D.many; omega

theorem cut_zero (hX : X ∈ D.cone) (hY : X ∈ D.cspace) : X = 0 :=
  by
    have he : (D.cone ⊓ D.cspace : Submodule _ _) = ⊥ :=
      (Submodule.eq_of_le_of_finrank_le bot_le (by rw [D.counts.2.2]; exact Nat.zero_le _)).symm
    exact he.le (show X ∈ D.cone ⊓ D.cspace from ⟨hX,hY⟩)

end MonoC

end

section

variable {r₀ : I} {v₀ : V F₃}

namespace Tint

variable (D : Tint a b c P s f m j r₀ x v₀)
include D

theorem quiet (hi : i ∈ D.circuit) (hk : k ∈ D.circuit) (hX : X ∈ D.cspace) :
    D.delta i k X = 0 := by
  apply mem_perp'.mp _ X hX
  exact mem_perp_hull.mpr (fun l hl => D.mute hi hk hl.1
    (fun h => hl.2 (h.symm ▸ hi)) (fun h => hl.2 (h.symm ▸ hk)))

theorem heard_cone (hk : k ∈ D.circuit) (hX : X ∈ D.cone)
    (h : ∀ i ∈ D.circuit, D.delta i k X = 0) : X = 0 := by
  refine D.amplify hk (D.cone_le hX) (fun i Y hh => ?_)
  by_cases hi : i ∈ D.circuit
  · exact D.same_pair (D.tune_spec hi hk hh.2.2.1).1 hh (D.cone_le hX) (h i hi)
  apply mem_perp'.mp _ X hX
  refine mem_perp_hull.mpr (fun l hl => ?_)
  by_cases hlk : l = k
  · rw [hlk];exact D.at_one ⟨hh.2.1,hi⟩ hh
  exact hh.2.2.2.2 _ hl.1 (fun e => hi (e ▸ hl)) hlk

theorem asleep (hk : k ∈ D.circuit) (hX : X ∈ D.host)
    (h : ∀ i ∈ D.circuit, D.delta i k X = 0) : X ∈ D.cspace := by
  obtain ⟨Y,hY,Z,hZ,rfl⟩ := Submodule.mem_sup.mp (D.cone_cspace.ge hX)
  suffices Y = 0 by rwa [this,zero_add]
  refine D.heard_cone hk hY fun i hi => ?_
  have he := h i hi
  rwa [delta,add_mul,trace_add,show trace (Z * D.test i k) = 0 from D.quiet hi hk hZ,add_zero] at he

theorem response (hX : X ∈ D.cone) (hn : X ≠ 0) (hk : k ∈ D.circuit) :
    ∃ i ∈ D.circuit, D.delta i k X ≠ 0 := by
  by_contra! h
  exact hn (D.heard_cone hk hX h)

end Tint

end

structure Hold (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃)
    (m j r₀ : I) (x v₀ v q : V F₃) : Prop extends Tint a b c P s f m j r₀ x v₀ where
  fixed : v ∈ P
  alive : v ≠ 0
  match_q : ∀ i ∈ toTint.toMonoC.toRibbon.circuit, toTint.input i *ᵥ v = q

section

variable {r₀ : I} {v₀ : V F₃}

namespace Hold

variable (D : Hold a b c P s f m j r₀ x v₀ v q)
include D

abbrev area (_D : Hold a b c P s f m j r₀ x v₀ v q) := _D.level q
abbrev gap (D : Hold a b c P s f m j r₀ x v₀ v q) (i k : I) := D.output i - D.output k

theorem q_ne : q ≠ 0 := fun h =>
  D.alive (D.injective D.root D.fixed ((D.match_q _ D.root).trans h))

theorem eval (hi : i ∈ D.circuit) (hk : k ∈ D.circuit) (hX : X ∈ D.host) :
    D.gap i k *ᵥ X *ᵥ q = D.delta i k X • v := by
  have he := D.same hi hk D.fixed ((D.match_q _ hi).trans (D.match_q _ hk).symm) hX
  rw [D.match_q _ hk] at he
  exact he

theorem gap_at (hi : i ∈ D.circuit) (hk : k ∈ D.circuit) (hz : z ∈ D.area) :
    D.gap i k *ᵥ z ∈ F₃ ∙ v := by
  obtain ⟨X,hX,rfl⟩ := hz
  exact mem_span_singleton.mpr ⟨_,(D.eval hi hk hX).symm⟩

theorem visible (hX : X ∈ D.host) (hx : X *ᵥ q = 0) : X ∈ D.cspace := by
  refine D.asleep D.root hX fun i hi => (smul_eq_zero_iff_left D.alive).mp ?_
  rw [← D.eval hi D.root hX,hx,mulVec_zero]

theorem on_cone (hX : X ∈ D.cone) (hx : X *ᵥ q = 0) : X = 0 :=
  D.cut_zero hX (D.visible (D.cone_le hX) hx)

theorem minimum : 2 ≤ finrank F₃ (D.cone.map (BasisCase.pick q)) := by
  have he : (D.cone ⊓ (BasisCase.pick q).ker : Family F₃) = ⊥ :=
    (eq_bot_iff.mpr (fun _ hz => D.on_cone hz.1 hz.2))
  have hh := dim_map (BasisCase.pick q) D.cone
  rw [he,finrank_bot,add_zero] at hh
  exact hh.symm ▸ D.cone_ge

theorem minimum_area : 2 ≤ finrank F₃ D.area :=
  D.minimum.trans (finrank_mono (Submodule.map_mono D.cone_le))

abbrev tone (D : Hold a b c P s f m j r₀ x v₀ v q) (i : I) (X : M F₃)
    (F : M F₃ →ₗ[F₃] V F₃) := D.output i *ᵥ X *ᵥ D.pt - F (dy D.pt D.color)

theorem shift (hi : i ∈ D.circuit) (hk : k ∈ D.circuit) (hw : w ∈ P) :
    ∃ r : F₃, D.input i *ᵥ w - D.input k *ᵥ w = r • D.pt :=
  let ⟨r,hr⟩ := mem_span_singleton.mp ((D.generated D.hm.1).le (D.difference hi hk hw))
  ⟨r,hr.symm⟩

theorem sound (hi : i ∈ D.circuit) (hk : k ∈ D.circuit) (hw : w ∈ P)
    {r : F₃} (hr : D.input i *ᵥ w - D.input k *ᵥ w = r • D.pt)
    {F : M F₃ →ₗ[F₃] V F₃} (hF : D.Aligned f X F) :
    D.gap i k *ᵥ X *ᵥ D.input i *ᵥ w + r • D.tone k X F = D.delta i k X • w := by
  rw [← D.solo hi hk hw hF,hr,dy,smul_vecMulVec,map_smul,gap,sub_mulVec,tone,smul_sub,← dy]
  have he := congrArg (fun z => D.output k *ᵥ X *ᵥ z) hr
  simp only [mulVec_sub,mulVec_smul] at he
  rw [← he]
  abel

theorem distinct_tone (hi : i ∈ D.circuit) (hk : k ∈ D.circuit)
    (hw : w ∈ P) (ha : Apart F₃ v w)
    (_hX : X ∈ D.host) (ht : D.delta i k X ≠ 0)
    (hx : X *ᵥ D.input i *ᵥ w ∈ D.area)
    {F : M F₃ →ₗ[F₃] V F₃} (hF : D.Aligned f X F) : D.tone k X F ∉ F₃ ∙ v := by
  intro hh
  obtain ⟨r,hr⟩ := D.shift hi hk hw
  exact ha.2 (((F₃ ∙ v).smul_mem_iff ht).mp (by
    rw [← D.sound hi hk hw hr hF]
    exact add_mem (D.gap_at hi hk hx) ((F₃ ∙ v).smul_mem _ hh)))

theorem changes (hi : i ∈ D.circuit) (hk : k ∈ D.circuit)
    (hw : w ∈ P) (ha : Apart F₃ v w)
    (_hX : X ∈ D.host) (ht : D.delta i k X ≠ 0)
    (hx : X *ᵥ D.input i *ᵥ w ∈ D.area) :
    D.input i *ᵥ w ≠ D.input k *ᵥ w := by
  intro hu
  rw [hu] at hx
  exact ha.2 (((F₃ ∙ v).smul_mem_iff ht).mp (by
    rw [← D.same hi hk hw hu _hX]; exact D.gap_at hi hk hx))

theorem fixes (hk : k ∈ D.circuit) (hw : w ∈ P) (ha : Apart F₃ v w)
    (hX : X ∈ D.cone) (hn : X ≠ 0) (hx : ∀ i ∈ D.circuit, X *ᵥ D.input i *ᵥ w ∈ D.area)
    (hi : i ∈ D.circuit) (ht : D.delta i k X = 0) :
    D.input i *ᵥ w = D.input k *ᵥ w := by
  obtain ⟨l,hl,hh⟩ := D.response hX hn hk
  obtain ⟨F,hF⟩ := D.interpolate D.hf (D.cone_le hX)
  obtain ⟨r,hr⟩ := D.shift hi hk hw
  have he := D.sound hi hk hw hr hF
  rw [ht,zero_smul] at he
  suffices r = 0 by rw [this,zero_smul] at hr; exact sub_eq_zero.mp hr
  by_contra hr'
  exact D.distinct_tone hl hk hw ha (D.cone_le hX) hh (hx _ hl) hF
    (((F₃ ∙ v).smul_mem_iff hr').mp (by
      rw [eq_neg_of_add_eq_zero_right he];exact neg_mem (D.gap_at hi hk (hx i hi))))

theorem spread : ∃ X ∈ D.cone, ∃ t : V F₃, X *ᵥ t ∉ D.area := by
  by_contra! h
  obtain ⟨w,hw,ha⟩ := pair_inside D.plane.ge D.fixed D.alive
  obtain ⟨X,hX,hn⟩ := nonzero_of_dim (A := D.cone) (Nat.lt_of_lt_of_le (by decide) D.cone_ge)
  obtain ⟨i,hi,ht⟩ := D.response hX hn D.root
  let F := pairing (D.test i r₀)
  have he := dim_map F D.cone
  have hh := (D.cone.map F).finrank_le
  rw [finrank_self] at hh
  have := D.cone_ge
  obtain ⟨Y,hY,hn'⟩ := nonzero_of_dim (A := D.cone ⊓ F.ker) (by omega)
  exact D.changes hi D.root hw ha (D.cone_le hX) ht (h _ hX _)
    (D.fixes D.root hw ha hY.1 hn' (fun _ _ => h _ hY.1 _) hi (by rw [Tint.delta,trace_mul_comm]; exact hY.2))

theorem area_dim : finrank F₃ D.area = 2 := by
  obtain ⟨X,_,t,hx⟩ := D.spread
  have := D.minimum_area
  have he := D.area.finrank_le
  rw [dimV] at he
  by_contra h
  exact hx ((Submodule.eq_top_of_finrank_eq (S := D.area) (by rw [dimV];omega)).ge (mem_top))

theorem cone_onto : D.cone.map (BasisCase.pick q) = D.area :=
  Submodule.eq_of_le_of_finrank_le (Submodule.map_mono D.cone_le) (D.area_dim.le.trans D.minimum)

theorem cone_dim : finrank F₃ D.cone = 2 := by
  have he : (D.cone ⊓ (BasisCase.pick q).ker : Family F₃) = ⊥ :=
    (eq_bot_iff.mpr (fun _ hz => D.on_cone hz.1 hz.2))
  have hh := dim_map (BasisCase.pick q) D.cone
  rw [he,finrank_bot,add_zero,D.cone_onto,D.area_dim] at hh
  exact hh.symm

theorem three_c : D.circuit.ncard = 3 := D.counts.1.symm.trans (by rw [D.cone_dim])
theorem two_s : D.single.ncard = 2 := by have := D.sizes; have := D.three_c; omega
theorem single_dim : finrank F₃ D.cspace = 2 := D.counts.2.1.trans D.two_s

theorem single_eq : D.host ⊓ (BasisCase.pick q).ker = D.cspace := by
  apply Submodule.eq_of_le_of_finrank_le
  · exact fun _ hh => D.visible hh.1 hh.2
  have he := dim_map (BasisCase.pick q) D.host
  have h₀ : finrank F₃ D.host = 4 := D.regular_width
  have h₁ : finrank F₃ (D.host.map (BasisCase.pick q)) = 2 := D.area_dim
  rw [D.single_dim]
  omega

theorem killed (hX : X ∈ D.cspace) : X *ᵥ q = 0 := (D.single_eq.ge hX).2
theorem killed_at (hi : i ∈ D.single) : b i *ᵥ q = 0 := D.killed (mem_hull b hi)

theorem another : ∃ k ∈ D.single, k ≠ j := by
  by_contra! h
  have he := Set.ncard_le_ncard (show D.single ⊆ {j} from fun i hi => h i hi)
  rw [D.two_s,Set.ncard_singleton] at he
  exact Nat.not_succ_le_self _ he

end Hold

end

section

variable {r₀ : I}

namespace MonoC

variable (D : MonoC a b c P s f m j r₀)
include D

theorem beam_exists (hk : k ∈ D.single) :
    ∃ Y, trace (b k * Y) = 1 ∧ ∀ l ∈ D.regular, l ≠ k → trace (b l*Y) = 0 := by
  obtain ⟨Y,hy,hu⟩ := D.take hk
  refine ⟨(trace (b k*Y))⁻¹ • Y,?_,fun l hl hne => ?_⟩
  · rw [Matrix.mul_smul,trace_smul,smul_eq_mul,inv_mul_cancel₀ hy]
  rw [Matrix.mul_smul,trace_smul,hu l hl hne,smul_zero]

def torch (D : MonoC a b c P s f m j r₀) (k : I) :=
    if hk : k ∈ D.single then (D.beam_exists hk).choose else 0
abbrev beam (D : MonoC a b c P s f m j r₀) (k : I) (X : M F₃) := trace (X * D.torch k)

theorem bright (hk : k ∈ D.single) : D.beam k (b k) = 1 := by
  rw [beam,torch,dite_eq_left hk]
  exact (D.beam_exists hk).choose_spec.1
theorem dull (hk : k ∈ D.single) (hl : l ∈ D.regular) (hne : l ≠ k) : D.beam k (b l) = 0 := by
  rw [beam,torch,dite_eq_left hk]
  exact (D.beam_exists hk).choose_spec.2 _ hl hne
theorem dark (hk : k ∈ D.single) (hX : X ∈ D.cone) : D.beam k X = 0 := by
  apply mem_perp'.mp _ X hX
  exact mem_perp_hull.mpr (fun l hl => D.dull hk hl.1 (fun h => hk.2 (h ▸ hl)))

theorem beam_signal (hk : k ∈ D.single) (v : V F₃) :
    D.stack v (D.torch k) = dy (a k *ᵥ v) (D.label k) := by
  rw [D.stack_eq,sum_eq_single_of_mem k (Set.mem_toFinset.mpr hk.1) (fun l hl hne => by
    rw [show trace (b l*D.torch k) = 0 from D.dull hk (Set.mem_toFinset.mp hl) hne,zero_smul]),
    show trace (b k*D.torch k) = 1 from D.bright hk,one_smul]

theorem beam_value (hk : k ∈ D.single) (hv : v ∈ P)
    {F : M F₃ →ₗ[F₃] V F₃} (hF : D.Aligned f X F) :
    c k *ᵥ X *ᵥ a k *ᵥ v - F (dy (a k *ᵥ v) (D.label k)) = D.beam k X • v := by
  have hh := D.aligned_sum D.hf hv hF (D.torch k)
  simp only [smul_sub,sum_sub_distrib,← map_smul F,← map_sum F,← D.stack_eq] at hh
  rw [D.beam_signal hk,sum_eq_single_of_mem k (Set.mem_toFinset.mpr hk.1) (fun l hl hne => by
    rw [show trace (b l*D.torch k) = 0 from D.dull hk (Set.mem_toFinset.mp hl) hne,zero_smul]),
    show trace (b k*D.torch k) = 1 from D.bright hk,one_smul] at hh
  exact hh

theorem shadow_free (hk : k ∈ D.single) (hx : x ∈ D.source k) (hX : X ∈ D.cone)
    {F : M F₃ →ₗ[F₃] V F₃} (hF : D.Aligned f X F) :
    F (dy x (D.label k)) = c k *ᵥ X *ᵥ x := by
  obtain ⟨v,hv,rfl⟩ := hx
  have hh := D.beam_value hk hv hF
  rw [D.dark hk hX,zero_smul] at hh
  exact (sub_eq_zero.mp hh).symm

end MonoC

end

section

variable {r₀ : I} {v₀ : V F₃}

namespace Tint

variable (D : Tint a b c P s f m j r₀ x v₀)
include D

theorem linked (hi : i ∈ D.circuit) (hk : k ∈ D.circuit) (hne : i ≠ k)
    (hu : ∀ v ∈ P, D.input i *ᵥ v = D.input k *ᵥ v) :
    Port a b c P s f i k ((D.gain i)⁻¹ • (D.output i - D.output k)) (D.test i k) := by
  refine ⟨D.toRibbon,hi,(D.tune_spec hi hk hne).1,fun X hX v hv => ?_⟩
  have he := D.same hi hk hv (hu v hv) hX
  rw [← hu v hv,input,smul_mulVec,mulVec_smul,mulVec_smul] at he
  rw [smul_mulVec]
  exact he

theorem channel_contains : dy D.pt D.color ∈ D.network := by
  by_contra hn
  have hu (i) (hi : i ∈ D.circuit) (v) (hv : v ∈ P) : D.input i *ᵥ v = D.input r₀ *ᵥ v := by
    obtain ⟨r,hr⟩ := mem_span_singleton.mp ((D.generated D.hm.1).le (D.difference hi D.root hv))
    by_cases hz : r = 0
    · rw [hz,zero_smul] at hr;exact sub_eq_zero.mp hr.symm
    have hh := D.closed hv (D.test i r₀)
    rw [D.score hi D.root,← hr,dy,smul_vecMulVec] at hh
    exact (hn ((D.network.smul_mem_iff hz).mp hh)).elim
  have hh := Set.ncard_sdiff_singleton_of_mem D.root
  have := D.many
  obtain ⟨i,hi,k,hk,hik⟩ := Set.one_lt_ncard_iff_nontrivial.mp
    (show 1 < (D.circuit \ {r₀}).ncard by omega)
  have he (l) (hl : l ∈ D.circuit) : D.source l = D.source r₀ := by
    rw [← D.image hl,← D.image D.root]
    ext z
    constructor
    · rintro ⟨v,hv,rfl⟩;exact ⟨v,hv,(hu _ hl v hv).symm⟩
    rintro ⟨v,hv,rfl⟩;exact ⟨v,hv,hu _ hl v hv⟩
  exact (D.linked hi.1 D.root hi.2 (hu i hi.1)).no_same
    (D.linked hk.1 D.root hk.2 (hu k hk.1)) hik hi.2 ((he _ hi.1).trans (he _ hk.1).symm)

theorem splitting : ∃ α β : F₃, D.color = α • D.label j + β • D.label m ∧
    (α ≠ 0 → D.pt ∈ D.planeQ) := by
  have ha : Apart F₃ (D.label j) (D.label m) := ⟨D.tag D.hj,D.contrast⟩
  obtain ⟨r,t,he⟩ := ha.expand (D.full_flag D.hf) (D.tag_space D.hj.1.1) (D.tag_space D.hm.1.1)
    (D.tag_space D.root.1.1)
  refine ⟨r,t,he,fun hr => ?_⟩
  have hu := D.channel_contains
  change dy D.pt (D.label r₀) ∈ D.network at hu
  rw [he,dy,vecMulVec_add,vecMulVec_smul,vecMulVec_smul] at hu
  rw [MonoC.planeQ,D.single_channel D.hj D.free,D.via]
  exact (D.network.smul_mem_iff hr).mp ((Submodule.add_mem_iff_left _
    (smul_mem _ t (D.via.mp (D.in_channel D.hm (D.point D.hm.1.1).1)))).mp hu)

theorem same_hue (hp : D.pt ∉ D.planeQ) : D.color ∈ F₃ ∙ D.label m := by
  obtain ⟨α,β,he,h⟩ := D.splitting
  rw [he,show α = 0 from by_contra (fun hn => hp (h hn)),zero_smul,zero_add]
  exact mem_span_singleton.mpr ⟨_,rfl⟩

theorem still (hX : X ∈ D.cone) (hx : X *ᵥ D.pt = 0)
    {F : M F₃ →ₗ[F₃] V F₃} (hF : D.Aligned f X F) : F (dy D.pt D.color) = 0 := by
  obtain ⟨α,β,he,h⟩ := D.splitting
  have hm : F (dy D.pt (D.label m)) = 0 := by
    rw [show F (dy _ _) = c m *ᵥ X *ᵥ D.pt from hF _ D.hm.1,hx,mulVec_zero]
  rw [he,dy,vecMulVec_add,vecMulVec_smul,vecMulVec_smul,map_add,map_smul,map_smul,← dy,← dy,
    hm,smul_zero,add_zero]
  by_cases hn : α = 0
  · rw [hn,zero_smul]
  rw [D.shadow_free D.free (h hn) hX hF,hx,mulVec_zero,smul_zero]

end Tint

end

structure Peak (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃)
    (m j r₀ : I) (x v₀ v q : V F₃) (X : M F₃) : Prop
    extends Hold a b c P s f m j r₀ x v₀ v q where
  placed : X ∈ toHold.toTint.toMonoC.cone
  firm : X ≠ 0
  limited_image : ∀ t : V F₃, X *ᵥ t ∈ F₃ ∙ (X *ᵥ q)

section

variable {r₀ : I} {v₀ : V F₃}

namespace Peak

variable (D : Peak a b c P s f m j r₀ x v₀ v q X)
include D

theorem host_peak : X ∈ D.host := D.cone_le D.placed
theorem center : X *ᵥ q ≠ 0 := fun h => D.firm (D.on_cone D.placed h)
theorem inside (t : V F₃) : X *ᵥ t ∈ D.area :=
  (span_singleton_le_iff_mem _ _).mpr (show X *ᵥ q ∈ D.area from ⟨_,D.host_peak,rfl⟩) (D.limited_image t)

theorem audible (k : I) (hk : k ∈ D.circuit) {F : M F₃ →ₗ[F₃] V F₃} (hF : D.Aligned f X F) :
    D.tone k X F ∉ F₃ ∙ v := by
  obtain ⟨w,hw,ha⟩ := pair_inside D.plane.ge D.fixed D.alive
  obtain ⟨i,hi,ht⟩ := D.response D.placed D.firm hk
  exact D.distinct_tone hi hk hw ha D.host_peak ht (D.inside _) hF

theorem lit : X *ᵥ D.pt ≠ 0 := by
  intro hx
  obtain ⟨F,hF⟩ := D.interpolate D.hf D.host_peak
  exact D.audible _ D.root hF (by
    rw [Hold.tone,hx,mulVec_zero,D.still D.placed hx hF,sub_self];exact zero_mem _)

theorem level_at (hi : i ∈ D.circuit) (hk : k ∈ D.circuit) (ht : D.delta i k X = 0)
    (hw : w ∈ P) (ha : Apart F₃ v w) : D.input i *ᵥ w = D.input k *ᵥ w :=
  D.fixes hk hw ha D.placed D.firm (fun _ _ => D.inside _) hi ht

theorem different (hi : i ∈ D.circuit) (hk : k ∈ D.circuit) (ht : D.delta i k X ≠ 0)
    (hw : w ∈ P) (ha : Apart F₃ v w) : D.input i *ᵥ w ≠ D.input k *ᵥ w :=
  D.changes hi hk hw ha D.host_peak ht (D.inside _)

theorem normalize (hi : i ∈ D.circuit) (hk : k ∈ D.circuit) (ht : D.delta i k X ≠ 0)
    (hw : w ∈ P) {F : M F₃ →ₗ[F₃] V F₃} (hF : D.Aligned f X F) :
    ∃ d r : F₃, d • (X *ᵥ q) = X *ᵥ D.input i *ᵥ w ∧ d • v + r • D.tone k X F = w := by
  obtain ⟨r,hr⟩ := D.shift hi hk hw
  obtain ⟨d,hd⟩ := mem_span_singleton.mp (D.limited_image (D.input i *ᵥ w))
  refine ⟨d,(D.delta i k X)⁻¹ * r,hd,?_⟩
  have he := D.sound hi hk hw hr hF
  rw [← hd,mulVec_smul,D.eval hi hk D.host_peak,smul_comm d] at he
  rw [mul_smul,← inv_smul_smul₀ ht (d • v),← smul_add,he,inv_smul_smul₀ ht]

theorem same_side (hi : i ∈ D.circuit) (hk : k ∈ D.circuit) (hl : l ∈ D.circuit)
    (ht : D.delta i k X ≠ 0) (ht' : D.delta l k X ≠ 0)
    (hw : w ∈ P) : D.input i *ᵥ w = D.input l *ᵥ w := by
  obtain ⟨F,hF⟩ := D.interpolate D.hf D.host_peak
  obtain ⟨d,r,hd,he⟩ := D.normalize hi hk ht hw hF
  obtain ⟨e,t,he',hh⟩ := D.normalize hl hk ht' hw hF
  have ha : Apart F₃ v (D.tone k X F) := ⟨D.alive,D.audible _ hk hF⟩
  have hd' := sub_eq_zero.mp (ha.cancel (d-e) (r-t) (by
    rw [sub_smul,sub_smul,sub_add_sub_comm,he,hh,sub_self])).1
  obtain ⟨a,ha⟩ := D.shift hi hl hw
  have h := congrArg X.mulVecLin ha
  rw [map_sub,map_smul,mulVecLin_apply,mulVecLin_apply,mulVecLin_apply,
    ← hd,← he',hd',sub_self] at h
  rw [(smul_eq_zero_iff_left D.lit).mp h.symm,zero_smul] at ha
  exact sub_eq_zero.mp ha

theorem uniform (hi : i ∈ D.circuit) (hk : k ∈ D.circuit)
    (hw : w ∈ P) (ha : Apart F₃ v w) (he : D.input i *ᵥ w = D.input k *ᵥ w) :
    ∀ y ∈ P, D.input i *ᵥ y = D.input k *ᵥ y := by
  intro y hy
  obtain ⟨r,t,rfl⟩ := ha.expand D.plane D.fixed hw hy
  rw [mulVec_add,mulVec_add,mulVec_smul,mulVec_smul,mulVec_smul,mulVec_smul,he,
    D.match_q _ hi,D.match_q _ hk]

end Peak

end

structure Stripe (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃)
    (m j r₀ : I) (x v₀ v q : V F₃) (X : M F₃) (i k l : I) (w : V F₃) : Prop
    extends Peak a b c P s f m j r₀ x v₀ v q X where
  hi : i ∈ toPeak.toHold.toTint.toMonoC.toRibbon.circuit
  hk : k ∈ toPeak.toHold.toTint.toMonoC.toRibbon.circuit
  hl : l ∈ toPeak.toHold.toTint.toMonoC.toRibbon.circuit
  hik : i ≠ k
  hw : w ∈ P
  basis : Apart F₃ v w
  copy : toPeak.toHold.toTint.input i *ᵥ w = toPeak.toHold.toTint.input k *ᵥ w
  moves : toPeak.toHold.toTint.input l *ᵥ w ≠ toPeak.toHold.toTint.input i *ᵥ w

section

variable {r₀ : I} {v₀ : V F₃}

namespace Peak

variable (D : Peak a b c P s f m j r₀ x v₀ v q X)
include D

theorem stripe : ∃ i k l w, Stripe a b c P s f m j r₀ x v₀ v q X i k l w := by
  obtain ⟨w,hw,ha⟩ := pair_inside D.plane.ge D.fixed D.alive
  obtain ⟨i,hi,ht⟩ := D.response D.placed D.firm D.root
  have he := D.different hi D.root ht hw ha
  have hh : i ≠ r₀ := fun h => he (by rw [h])
  obtain ⟨l,hl⟩ : (D.circuit \ {i,r₀}).Nonempty := by
    by_contra hn
    have hu := Set.ncard_le_ncard (Set.sdiff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp hn))
    rw [Set.ncard_pair hh,D.three_c] at hu
    exact Nat.not_succ_le_self _ hu
  by_cases hu : D.delta l r₀ X = 0
  · exact ⟨r₀,l,i,w,D,D.root,hl.1,hi,fun h => hl.2 (by simp [← h]),hw,ha,
      (D.level_at hl.1 D.root hu hw ha).symm,he⟩
  exact ⟨i,l,r₀,w,D,hi,hl.1,D.root,fun h => hl.2 (by simp [← h]),hw,ha,
    D.same_side hi D.root hl.1 ht hu hw,Ne.symm he⟩

end Peak

namespace Stripe

variable (D : Stripe a b c P s f m j r₀ x v₀ v q X i k l w)
include D

abbrev next (D : Stripe a b c P s f m j r₀ x v₀ v q X i k l w) := D.input i *ᵥ w
abbrev slot (_D : Stripe a b c P s f m j r₀ x v₀ v q X i k l w) := F₃ ∙ (X *ᵥ q)
abbrev bar (D : Stripe a b c P s f m j r₀ x v₀ v q X i k l w) :=
    ((D.gain i)⁻¹ • (D.output i - D.output k) : M F₃)

theorem port : Port a b c P s f i k D.bar (D.test i k) :=
  D.linked D.hi D.hk D.hik (D.uniform D.hi D.hk D.hw D.basis D.copy)

theorem same_action (hY : Y ∈ D.host) :
    D.gap i k *ᵥ Y *ᵥ D.next = D.delta i k Y • w := by
  have he := D.same D.hi D.hk D.hw D.copy hY
  rw [← D.copy] at he
  exact he

theorem steady : D.delta i k X = 0 := by
  by_contra ht
  exact D.different D.hi D.hk ht D.hw D.basis D.copy

theorem varying : D.delta l i X ≠ 0 := by
  intro ht
  exact D.moves (D.level_at D.hl D.hi ht D.hw D.basis)

theorem step : ∃ t : F₃, t ≠ 0 ∧ D.input l *ᵥ w = D.next + t • D.pt := by
  obtain ⟨t,ht⟩ := D.shift D.hl D.hi D.hw
  exact ⟨t,fun h => D.moves (sub_eq_zero.mp (ht.trans (by rw [h,zero_smul]))),
    (sub_eq_iff_eq_add'.mp ht)⟩

theorem gap_slot (hz : z ∈ D.slot) : D.gap l i *ᵥ z ∈ F₃ ∙ v :=
  D.gap_at D.hl D.hi ((span_singleton_le_iff_mem _ _).mpr
    (show X *ᵥ q ∈ D.area from ⟨_,D.host_peak,rfl⟩) hz)

theorem gap_faithful (hz : z ∈ D.slot) (he : D.gap l i *ᵥ z = 0) : z = 0 := by
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp hz
  rw [mulVec_smul,D.eval D.hl D.hi D.host_peak] at he
  rw [(smul_eq_zero_iff_left (smul_ne_zero D.varying D.alive)).mp he,zero_smul]

theorem next_in (hY : Y ∈ D.cspace) : Y *ᵥ D.next ∈ D.slot := by
  apply mem_span_singleton.mpr
  refine Gauge.align D.port.thin ?_ D.center ?_
  · change D.bar *ᵥ X *ᵥ q = 0
    rw [bar,smul_mulVec,show D.output i - D.output k = D.gap i k from rfl,D.eval D.hi D.hk D.host_peak,D.steady,zero_smul,smul_zero]
  change D.bar *ᵥ Y *ᵥ D.next = 0
  rw [bar,smul_mulVec,show D.output i - D.output k = D.gap i k from rfl,D.same_action (D.cspace_le hY),D.quiet D.hi D.hk hY,zero_smul,smul_zero]

theorem quiet_tone (hY : Y ∈ D.cspace) {F : M F₃ →ₗ[F₃] V F₃} (hF : D.Aligned f Y F) :
    D.tone l Y F ∈ F₃ ∙ v ∧ (D.tone l Y F = 0 ↔ Y *ᵥ D.next = 0) := by
  obtain ⟨t,ht,he⟩ := D.step
  have hh := D.sound D.hi D.hl D.hw (r := -t) (by
    rw [he,sub_add_cancel_left,neg_smul]) hF
  rw [D.quiet D.hi D.hl hY,zero_smul,show D.gap i l = -D.gap l i from (neg_sub _ _).symm,
    neg_mulVec,neg_smul,← neg_add,neg_eq_zero] at hh
  have hx : t • D.tone l Y F = -(D.gap l i *ᵥ Y *ᵥ D.next) := eq_neg_of_add_eq_zero_right hh
  refine ⟨((F₃ ∙ v).smul_mem_iff ht).mp (by rw [hx];exact neg_mem (D.gap_slot (D.next_in hY))),?_,?_⟩
  · intro h
    rw [h,smul_zero,eq_comm,neg_eq_zero] at hx
    exact D.gap_faithful (D.next_in hY) hx
  intro h
  rw [h,mulVec_zero,neg_zero] at hx
  exact (smul_eq_zero_iff_right ht).mp hx

theorem plain_zero (_hY : Y ∈ D.host) (hy : Y *ᵥ D.pt = 0)
    (hh : D.color ∈ F₃ ∙ D.label m ∨ D.beam j Y = 0)
    {F : M F₃ →ₗ[F₃] V F₃} (hF : D.Aligned f Y F) : D.tone l Y F = 0 := by
  have hm : F (dy D.pt (D.label m)) = 0 := by
    rw [show F (dy _ _) = c m *ᵥ Y *ᵥ D.pt from hF _ D.hm.1,hy,mulVec_zero]
  rw [Hold.tone,hy,mulVec_zero,zero_sub,neg_eq_zero]
  rcases hh with hh|hh
  · obtain ⟨r,hr⟩ := mem_span_singleton.mp hh
    rw [← hr,dy,vecMulVec_smul,map_smul,show F _ = 0 from hm,smul_zero]
  obtain ⟨α,β,he,h⟩ := D.splitting
  rw [he,dy,vecMulVec_add,vecMulVec_smul,vecMulVec_smul,map_add,map_smul,map_smul,← dy,← dy,
    hm,smul_zero,add_zero]
  by_cases hn : α = 0
  · rw [hn,zero_smul]
  obtain ⟨z,hz,hz'⟩ := h hn
  have hu := D.beam_value D.free hz hF
  rw [mulVecLin_apply] at hz'
  rw [hz',hy,mulVec_zero,hh,zero_smul,zero_sub,neg_eq_zero] at hu
  rw [hu,smul_zero]

theorem quiet_slot (hY : Y ∈ D.cspace) (hy : Y *ᵥ D.pt ∈ D.slot)
    (hh : D.color ∈ F₃ ∙ D.label m ∨ D.beam j Y = 0) :
    Y *ᵥ D.pt = 0 ∧ Y *ᵥ D.next = 0 := by
  obtain ⟨t,ht⟩ := Gauge.align (Twin.one _ (X *ᵥ q)) (D.limited_image D.pt) D.lit hy
  obtain ⟨F,hF⟩ := D.interpolate D.hf (D.cspace_le hY)
  obtain ⟨G,hG⟩ := D.interpolate D.hf D.host_peak
  have h : D.Aligned f (Y - t • X) (F - t • G) := by
    intro n hn
    rw [LinearMap.sub_apply,LinearMap.smul_apply,hF n hn,hG n hn,FiveLeaves.response,FiveLeaves.response,FiveLeaves.response,sub_mulVec,smul_mulVec,
      mulVec_sub,mulVec_smul]
  have he := D.plain_zero (D.host.sub_mem (D.cspace_le hY) (D.host.smul_mem t D.host_peak))
    (by rw [sub_mulVec,smul_mulVec,ht,sub_self]) (hh.imp_right fun hz => by
      rw [MonoC.beam,sub_mul,smul_mul_assoc,trace_sub,trace_smul,
        show trace (X*D.torch j) = 0 from D.dark D.free D.placed,smul_zero,sub_zero]; exact hz) h
  have he' : D.tone l Y F = t • D.tone l X G := by
    simp only [Hold.tone,sub_mulVec,smul_mulVec,mulVec_sub,mulVec_smul,LinearMap.sub_apply,
      LinearMap.smul_apply] at he ⊢
    rw [smul_sub,← sub_eq_zero,sub_sub_sub_comm]
    exact he
  have h₀ := D.quiet_tone hY hF
  have ht' : t = 0 := by
    by_contra ht'
    exact D.audible _ D.hl hG (((F₃ ∙ v).smul_mem_iff ht').mp (he' ▸ h₀.1))
  rw [ht',zero_smul] at ht he'
  exact ⟨ht.symm,h₀.2.mp he'⟩

theorem next_ne : Apart F₃ q D.next := by
  refine ⟨D.q_ne,fun h => ?_⟩
  obtain ⟨t,ht⟩ := mem_span_singleton.mp h
  refine D.basis.2 (mem_span_singleton.mpr ⟨t,sub_eq_zero.mp (D.injective D.hi
    (P.sub_mem (P.smul_mem _ D.fixed) D.hw) ?_)⟩)
  rw [mulVec_sub,mulVec_smul,D.match_q _ D.hi,ht]
  exact sub_self _

omit D in
theorem expand (hq : q ∈ L) (hr : r ∈ L) (ha : Apart F₃ q r) (hL : L ≠ ⊤)
    (hp : p ∈ L) : ∃ t u : F₃, p = t • q + u • r := by
  have he := finrank_mono (show (F₃ ∙ q) ⊔ (F₃ ∙ r) ≤ L by
    rw [sup_le_iff,span_singleton_le_iff_mem,span_singleton_le_iff_mem];exact ⟨hq,hr⟩)
  rw [ha.dim] at he
  have hh := finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hL)
  rw [finrank_top,dimV] at hh
  exact ha.expand (by omega) hq hr hp

theorem open_next (hY : Y ∈ D.cspace) (hy : Y *ᵥ D.next ≠ 0)
    (hh : D.color ∈ F₃ ∙ D.label m ∨ D.beam j Y = 0)
    (hZ : Z ∈ D.cspace) (hz : Z *ᵥ D.next = 0) (hp : Z *ᵥ D.pt = 0) : Z = 0 := by
  by_contra hn
  have he : Z.mulVecLin.ker ≠ ⊤ := by
    intro ht
    apply hn
    apply Matrix.mulVec_injective
    funext y
    rw [zero_mulVec]
    exact ht.ge (mem_top)
  obtain ⟨t,u,hu⟩ := expand (L := Z.mulVecLin.ker) (D.killed hZ) hz D.next_ne he hp
  refine hy (D.quiet_slot hY ?_ hh).2
  rw [hu,mulVec_add,mulVec_smul,mulVec_smul,D.killed hY,smul_zero,zero_add]
  exact smul_mem _ _ (D.next_in hY)

theorem high (hY : Y ∈ D.cspace) (hy : Y *ᵥ D.next ≠ 0)
    (hh : D.color ∈ F₃ ∙ D.label m) : D.level D.pt = ⊤ := by
  by_contra h
  let G := BasisCase.pick D.next
  have hm := dim_map G D.cspace
  have hs : finrank F₃ (D.cspace.map G) ≤ 1 :=
    (finrank_mono (show D.cspace.map G ≤ D.slot from by
      rintro _ ⟨Z,hZ,rfl⟩;exact D.next_in hZ)).trans (Twin.one _ _)
  rw [D.single_dim] at hm
  obtain ⟨Z,hZ,hn⟩ := nonzero_of_dim (A := D.cspace ⊓ G.ker) (by omega)
  have hz : Z *ᵥ D.next = 0 := hZ.2
  have ha : Apart F₃ (X *ᵥ D.pt) (Z *ᵥ D.pt) := by
    refine ⟨D.lit,fun hu => hn (D.open_next hY hy (.inl hh) hZ.1 hz ?_)⟩
    exact (D.quiet_slot hZ.1 ((span_singleton_le_iff_mem _ _).mpr
      (D.limited_image D.pt) hu) (.inl hh)).1
  obtain ⟨r,t,he⟩ := expand (L := D.level D.pt) ⟨_,D.host_peak,rfl⟩ ⟨_,D.cspace_le hZ.1,rfl⟩ ha h
    (show Y *ᵥ D.pt ∈ D.level D.pt from ⟨_,D.cspace_le hY,rfl⟩)
  change Y *ᵥ D.pt = r • X *ᵥ D.pt + t • Z *ᵥ D.pt at he
  have hu : (Y - t • Z) *ᵥ D.pt ∈ D.slot := by
    rw [sub_mulVec,smul_mulVec,he,add_sub_cancel_right]
    exact smul_mem _ _ (D.limited_image D.pt)
  have hv := (D.quiet_slot (D.cspace.sub_mem hY (smul_mem _ _ hZ.1)) hu (.inl hh)).2
  rw [sub_mulVec,smul_mulVec,hz,smul_zero,sub_zero] at hv
  exact hy hv

end Stripe

end

section

variable {r₀ : I}

namespace MonoC

variable (D : MonoC a b c P s f m j r₀)
include D

theorem low_mark (hi : D.mark i) (he : D.source i = D.source m) : D.level D.pt ≠ ⊤ := by
  obtain ⟨z,hz,h⟩ := D.mark_perp hi
  obtain ⟨r,hr⟩ := mem_span_singleton.mp
    ((D.generated hi.1.1).le (he.ge (D.point D.hm.1.1).1))
  intro ht
  apply hz
  rw [← dotProduct_eq_zero_iff]
  intro t
  obtain ⟨X,hX,hx⟩ := ht.ge (show t ∈ (⊤ : Lines F₃) from Submodule.mem_top)
  change X *ᵥ D.lead m = t at hx
  rw [← hx,← hr,mulVec_smul,dotProduct_smul,h X hX,smul_zero]

theorem single_mark (hp : D.pt ∉ D.planeQ) (hh : D.level D.pt = ⊤) (hi : i ∈ D.marked_off) :
    i = m := by
  by_contra hn
  have he := D.off_ray hi
  have hu := D.off_label D.hj D.free D.hm D.contrast hp hi.1 hi.2
  exact D.low_mark ⟨hi.1,D.duplicate D.hf hi.1 D.hm hn (D.proportional D.hm hi.1 he hu)⟩ he hh

theorem single_sight (hp : D.pt ∉ D.planeQ) (hh : D.level D.pt = ⊤)
    (hy : D.label j ⬝ᵥ y = 0) (hi : i ∈ D.planePart) (hne : i ≠ m) :
    D.label i ⬝ᵥ y = 0 := by
  by_cases hu : D.label i ∈ F₃ ∙ D.label j
  · obtain ⟨t,ht⟩ := mem_span_singleton.mp hu
    rw [← ht,smul_dotProduct,hy,smul_zero]
  have hi' : i ∈ D.painted := ⟨hi,(D.flag_live D.hf hi.1).mp
    (fun h => hu (by rw [Ribbon.label,h];exact zero_mem _))⟩
  exact (hne (D.single_mark hp hh ⟨hi',hu⟩)).elim

theorem passive (hp : D.pt ∉ D.planeQ) (hh : D.level D.pt = ⊤)
    (hy : D.label j ⬝ᵥ y = 0) (hy' : D.label m ⬝ᵥ y ≠ 0)
    (h : ∀ v ∈ P, D.stack v Y *ᵥ y = 0) : trace (b m*Y) = 0 := by
  obtain ⟨v,hv,he⟩ := (D.point D.hm.1.1).1
  have hu := D.sum_label D.hf hv Y
  have hs : D.regular.toFinset ⊆ s.toFinset :=
    fun m hm => Set.mem_toFinset.mpr (Set.mem_toFinset.mp hm).1
  rw [← sum_sdiff hs] at hu
  have hz := congrArg (BasisCase.pick y) hu
  rw [map_add,← D.stack_eq,map_zero,show BasisCase.pick y (D.stack v Y) = 0 from h v hv,
    add_zero,map_sum] at hz
  rw [sum_eq_single_of_mem m (mem_sdiff.mpr ⟨Set.mem_toFinset.mpr D.hm.1.1,
      fun h => (Set.mem_toFinset.mp h).2 D.hm.1⟩) (fun l hl hne => by
        obtain ⟨hr,he'⟩ := mem_sdiff.mp hl
        have ht := Set.mem_toFinset.mp hr
        have hn : l ∈ D.planePart := by_contra fun h => he' (Set.mem_toFinset.mpr ⟨ht,h⟩)
        rw [map_smul]
        change _ • dy (a l *ᵥ v) (D.label l) *ᵥ y = 0
        rw [dy_project,D.single_sight hp hh hy hn hne,zero_smul,smul_zero]),map_smul] at hz
  change trace (b m*Y) • dy (a m *ᵥ v) (D.label m) *ᵥ y = 0 at hz
  rw [dy_project,show a m *ᵥ v = D.pt from he] at hz
  exact (smul_eq_zero_iff_left (smul_ne_zero hy' D.pt_ne)).mp hz

theorem beam_blocks (hX : X ∈ D.host) (hd : ∀ o ∈ D.single, D.beam o X = 0)
    (hk : k ∈ D.circuit) (h : ∀ i ∈ D.circuit, ∀ Y, D.pair k i Y → trace (X*Y) = 0) : X = 0 := by
  refine D.amplify hk hX (fun i Y hh => ?_)
  by_cases hi : i ∈ D.circuit
  · exact h i hi _ hh
  have he : i ∈ D.single := ⟨hh.2.1,hi⟩
  have hy : D.pair k i (D.torch i) :=
    ⟨hk,he.1,hh.2.2.1,by rw [show trace _ = _ from D.bright he];exact one_ne_zero,
     fun _ hl hne _ => D.dull he hl hne⟩
  exact D.same_pair hy hh hX (hd i he)

theorem host_m (hp : D.pt ∉ D.planeQ) (hh : D.level D.pt = ⊤) : b m ∈ D.host := by
  obtain ⟨y,hy,hy'⟩ := Ribbon.dual D.contrast
  rw [← perp_perp D.host]
  apply mem_perp'.mpr
  intro Y hY
  rw [trace_mul_comm]
  exact D.passive hp hh hy hy' fun v _ => by
    rw [D.stack_eq,sum_eq_zero (fun i hi => by
      rw [mem_perp_hull.mp hY i (Set.mem_toFinset.mp hi),zero_smul]),zero_mulVec]

theorem beam_m (hp : D.pt ∉ D.planeQ) (hh : D.level D.pt = ⊤) (hk : k ∈ D.single) :
    D.beam k (b m) = 0 := by
  obtain ⟨y,hy,hy'⟩ := Ribbon.dual D.contrast
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (D.same_single D.hj D.free hk)
  exact D.passive hp hh hy hy' fun v _ => by
    rw [D.beam_signal hk,dy_project,← hr,smul_dotProduct,hy,smul_zero,zero_smul]

end MonoC

end

variable {r₀ : I} {v₀ : V F₃}

namespace Stripe

variable (D : Stripe a b c P s f m j r₀ x v₀ v q X i k l w)
include D

theorem left_neq : l ≠ i := fun h => D.moves (congrArg (fun n => D.input n *ᵥ w) h)
theorem right_neq : l ≠ k := fun h => D.moves ((congrArg (fun n => D.input n *ᵥ w) h).trans D.copy.symm)
theorem three_only (hn : n ∈ D.circuit) (hni : n ≠ i) (hnl : n ≠ l) : n = k := by
  by_contra hnk
  have he := Set.ncard_sdiff_singleton_of_mem D.hi
  have hh := Set.ncard_le_ncard (show ({n,l,k} : Set I) ⊆ D.circuit \ {i} from
    Set.insert_subset ⟨hn,hni⟩ (Set.insert_subset ⟨D.hl,D.left_neq⟩
      (Set.singleton_subset_iff.mpr ⟨D.hk,D.hik.symm⟩)))
  rw [Set.ncard_insert_of_notMem (by simp [hnl,hnk]),Set.ncard_pair D.right_neq,
    he,D.three_c] at hh
  exact Nat.not_succ_le_self _ hh

theorem stuck_m (hp : D.pt ∉ D.planeQ) (hh : D.level D.pt = ⊤) :
    D.delta k i (b m) = 0 := by
  obtain ⟨y,hy,hy'⟩ := Ribbon.dual D.contrast
  refine D.passive hp hh hy hy' fun z hz => ?_
  rw [D.score D.hk D.hi, D.uniform D.hi D.hk D.hw D.basis D.copy z hz,sub_self,dy,zero_vecMulVec,
    zero_mulVec]

theorem parallel_m (hp : D.pt ∉ D.planeQ) (hh : D.level D.pt = ⊤) : b m ∈ F₃ ∙ (b l) := by
  let t := D.delta l i (b m) / D.delta l i (b l)
  have he : b m - t • b l = 0 := by
    refine D.beam_blocks (D.host.sub_mem (D.host_m hp hh)
      (smul_mem _ _ (mem_hull b D.hl.1))) (fun o ho => ?_) D.hi (fun n hn Y h => ?_)
    · have hne : l ≠ o := fun he => ho.2 (he ▸ D.hl)
      rw [MonoC.beam,sub_mul,smul_mul_assoc,trace_sub,trace_smul,
        show trace (b m * D.torch o) = 0 from D.beam_m hp hh ho,
        show trace (b l * D.torch o) = 0 from D.dull ho D.hl.1 hne,smul_zero,sub_zero]
    refine D.same_pair (D.tune_spec hn D.hi h.2.2.1).1 h
      (D.host.sub_mem (D.host_m hp hh) (smul_mem _ _ (mem_hull b D.hl.1))) ?_
    rw [sub_mul,smul_mul_assoc,trace_sub,trace_smul,smul_eq_mul]
    by_cases hnl : n = l
    · rw [hnl]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ (D.loud D.hl D.hi D.left_neq)).symm
    rw [D.three_only hn h.2.2.1 hnl,show trace (b m * D.test k i) = 0 from D.stuck_m hp hh,
      show trace (b l * D.test k i) = 0 from D.mute D.hk D.hi D.hl.1 D.right_neq D.left_neq,
      mul_zero,sub_zero]
  exact mem_span_singleton.mpr ⟨t,(sub_eq_zero.mp he).symm⟩

end Stripe

end

end Lemmata.MatmulRank23.Ternary.Splice
