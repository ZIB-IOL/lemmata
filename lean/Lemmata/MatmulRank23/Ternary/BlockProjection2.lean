module

public import Lemmata.MatmulRank23.Ternary.BlockInterior1
public import Lemmata.MatmulRank23.Ternary.BlockProjection1

/-!
# Projections and supported tests (2 of 3)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary.Splice

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {K I : Type} [Field K] [Fintype I] {A Z B C D : Space K I}
    {x y z w u v : I → K} {i j : I}

omit [Fintype I] in
theorem cross_extend {H : Space K I} (x z : I → K) :
    crossed A (action (H ⊔ K ∙ x) z) ≤ crossed A (action H z) ⊔ action A (z*x) := by
  apply cross_le.mpr
  rintro a ha _ ⟨_,hy,rfl⟩
  obtain ⟨b,hb,c,hc,rfl⟩ := mem_sup.mp hy
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hc
  change a * (z * (b + r • x)) ∈ _
  rw [mul_add,mul_add,mul_smul_comm,mul_smul_comm,mul_comm a (z*x),← mul_smul_comm]
  exact add_mem (mem_sup_left (crossing ha (show z*b ∈ action H z from ⟨b,hb,rfl⟩)))
    (mem_sup_right ⟨_,smul_mem _ r ha,rfl⟩)

theorem one_more {H : Space K I} (hl : H ≤ A) (hx : x ∈ A) (z : I → K) :
    finrank K (crossed A (action (H ⊔ K ∙ x) z)) + finrank K H ≤
    finrank K (crossed A (action H z)) + finrank K A := by
  let L := crossed A (action H z)
  let f := scale (z*x)
  have he : H.map f ≤ L ⊓ A.map f := by
    refine le_inf ?_ (Submodule.map_mono hl)
    rintro _ ⟨b,hb,rfl⟩
    change z * x * b ∈ L
    rw [mul_comm z x,mul_assoc]
    exact crossing hx (show z*b ∈ action H z from ⟨b,hb,rfl⟩)
  have hh := finrank_mono he
  have hm := finrank_mono (inf_le_inf hl (le_refl f.ker))
  have hu := finrank_sup_add_finrank_inf_eq L (A.map f)
  have ha := dim_map f H
  have ha' := dim_map f A
  have := finrank_mono (cross_extend (A := A) (H := H) x z)
  change finrank K _ ≤ finrank K (L ⊔ A.map f : Space K I) at this
  unfold L at *
  omega

theorem upto {H : Space K I} (hl : H ≤ A) (z : I → K)
    (ht : finrank K A ≤ finrank K H + 1) :
    finrank K (crossed A (action A z)) ≤ finrank K (crossed A (action H z)) + 1 := by
  by_cases he : A ≤ H
  · rw [le_antisymm he hl];omega
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp he
  have hh : H ⊔ K ∙ x = A := by
    apply Submodule.eq_of_le_of_finrank_le (sup_le hl ((span_singleton_le_iff_mem _ _).mpr hx))
    have := finrank_lt_finrank_of_lt (show H < H ⊔ K ∙ x from
      lt_of_le_not_ge le_sup_left (fun h => hx' (h (mem_sup_right (mem_span_singleton_self _)))))
    omega
  have := one_more hl hx z
  rw [hh] at this
  omega

theorem upto_two {H : Space K I} (hl : H ≤ A) (z : I → K)
    (ht : finrank K A ≤ finrank K H + 2) :
    finrank K (crossed A (action A z)) ≤ finrank K (crossed A (action H z)) + 3 := by
  by_cases he : A ≤ H
  · rw [le_antisymm he hl];omega
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp he
  have := finrank_lt_finrank_of_lt (show H < H ⊔ K ∙ x from
      lt_of_le_not_ge le_sup_left (fun h => hx' (h (mem_sup_right (mem_span_singleton_self _)))))
  have := one_more hl hx z
  have := upto (sup_le hl ((span_singleton_le_iff_mem _ _).mpr hx)) z (by omega)
  omega

structure SpanPair (A B C : Space K I) (z w x y : I → K) : Prop where
  cover : action A z ⊔ action A w = B
  inner : C ≤ action A z
  dimA : finrank K A = 3
  dimC : finrank K C = 2
  minimal : A ⊓ (scale z).ker = ⊥
  hx : x ∈ A
  hy : y ∈ A
  hxy : Apart K x y
  share : z*x = w*y

namespace SpanPair

variable (H : SpanPair A B C z w x y)
include H

omit [Fintype I] in
theorem member : C = action (A ⊓ C.comap (scale z)) z := by
  ext d
  constructor
  · intro hd
    obtain ⟨x,hx,rfl⟩ := H.inner hd
    exact ⟨x,⟨hx,hd⟩,rfl⟩
  rintro ⟨x,hx,rfl⟩
  exact hx.2

theorem first : finrank K (crossed A (action A z)) ≤ finrank K (crossed A C) + 1 := by
  let T := A ⊓ C.comap (scale z)
  have he := dim_map (scale z) T
  have hh : T.map (scale z) = C := H.member.symm
  have hk : T ⊓ (scale z).ker = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf inf_le_left le_rfl).trans H.minimal.le)
  rw [hh,hk,finrank_bot,H.dimC] at he
  rw [H.member]
  exact upto (show T ≤ A from inf_le_left) z (by rw [H.dimA];omega)

theorem second :
    finrank K (crossed A B) ≤ finrank K (crossed A (action A z)) + 3 := by
  let L := crossed A (action A z)
  let R := crossed A (action A w)
  let T := crossed A (action (K ∙ y) w)
  have hl : T ≤ L := by
    refine cross_mono le_rfl ?_
    rintro _ ⟨u,hu,rfl⟩
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp hu
    change w * (r • y) ∈ action A z
    rw [mul_smul_comm,← H.share]
    exact smul_mem _ _ ⟨_,H.hx,rfl⟩
  have h := (span_singleton_le_iff_mem _ _).mpr H.hy
  have hr : T ≤ R := cross_mono le_rfl (Submodule.map_mono h)
  have he := upto_two h w (by rw [H.dimA,finrank_span_singleton H.hxy.symm.1])
  have := finrank_sup_add_finrank_inf_eq L R
  have := finrank_mono (le_inf hl hr)
  have := finrank_mono (show crossed A B ≤ L ⊔ R by rw [← H.cover];exact cross_add _ _ _)
  unfold L R T at *
  omega

theorem ceiling : finrank K (crossed A B) ≤ finrank K (crossed A C) + 4 :=
  H.second.trans (Nat.add_le_add_right H.first _)

end SpanPair

section

variable {a b c : I → M K} {X Y Z : M K}
    {P Q L : Lines K} {S T : Family K} {p q r x y z : V K} {s t u : Set I}

open Side

structure Strip (a b c : I → M K) (P : Lines K) (s : Set I) (p q : V K)
    extends Duo a b c P s p q where
  moving : Moving a b c P s p q
  z : s → K
  w : s → K
  x : s → K
  y : s → K
  hz : z ∈ toView.Z
  hw : w ∈ toView.Z
  hzw : Apart K z w
  pair : SpanPair toView.A toView.B toView.C z w x y

theorem Duo.strip [CharP K 3] (H : Duo a b c P s p q) (M : Moving a b c P s p q) :
    Nonempty (Strip a b c P s p q) := by
  obtain ⟨z,hz,hz0,hc⟩ := H.vertical
  obtain ⟨w,hw,hzw⟩ := pair_inside H.dim_Z.ge hz hz0
  obtain ⟨hl,x,hx,y,hy,hxy,he,_⟩ := H.total_product M hz hw hzw
  have hh : H.A ⊓ (scale z).ker = ⊥ := (Submodule.eq_bot_iff _).mpr fun x hx =>
    by_contra fun hn => H.smooth.symm _ hz hz0 _ hx.1 hn hx.2
  exact ⟨H,M,z,w,x,y,hz,hw,hzw,hl,hc,H.dim_A,H.dim_C,hh,hx,hy,hxy,he⟩

namespace Strip

variable (H : Strip a b c P s p q)
    {r z x y u v : s → K} {i j : s}

theorem stable : Stable H.A H.D := by
  have := H.gap
  have := H.pair.ceiling
  have := H.four
  exact (Submodule.eq_of_le_of_finrank_le H.advance (by omega)).ge

theorem dimension : finrank K H.D = 4 := by
  have := H.gap
  have := H.pair.ceiling
  have := H.four
  have := finrank_mono H.advance
  omega

theorem exact_steps :
    finrank K (crossed H.A (action H.A H.z)) = finrank K (crossed H.A H.C) + 1 ∧
    finrank K (crossed H.A H.B) = finrank K (crossed H.A H.C) + 4 := by
  have := H.step
  have := H.pair.first
  have := H.pair.second
  omega

abbrev axis := H.A ⊓ H.C.comap (scale H.z)

theorem dim_axis : finrank K H.axis = 2 := by
  have he := dim_map (scale H.z) H.axis
  have hh : H.axis.map (scale H.z) = H.C := H.pair.member.symm
  have hk : H.axis ⊓ (scale H.z).ker = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf inf_le_left le_rfl).trans H.pair.minimal.le)
  rw [hh,hk,finrank_bot,H.dim_C] at he
  omega

end Strip

section

open High

namespace Strip

variable (H : Strip a b c P s p q) {u v d z w : s → K} {i j : s}

theorem reads_linear : H.D ≤ (missing b s (linearPart a P s)).map (words b s) := by
  apply H.stable.descend ⟨_,H.unit⟩
  intro i w hw ht
  obtain ⟨Y,rfl⟩ := H.left hw
  refine ⟨Y,?_,rfl⟩
  by_cases hn : Y = 0
  · rw [hn];exact zero_mem _
  obtain ⟨L,hL,himg⟩ := H.on_one i ht hn
  exact leaf_mem.mpr fun k hk => ⟨hk.1,L,hL,himg _ hk⟩

theorem hit_adjust (hx : x ∈ P) (hd : d ∈ H.D) :
    H.adjust x * d ∈ ann (crossed H.A H.C) := by
  obtain ⟨Y,hy,rfl⟩ := H.reads_linear hd
  refine (H.vanishing _).mpr fun g hg => ?_
  rw [H.thin_rescale hx hy,dotProduct_comm,normal_mem.mp hg _ hx,zero_smul]

theorem outside_adjust (hx : x ∈ P) {f : V K} (hf : p ⬝ᵥ f = 0)
    (he : x ⬝ᵥ f ≠ 0) (hd : d ∈ H.D)
    (hh : H.adjust x * d ∈ ann (crossed H.A H.B)) : d = 0 := by
  obtain ⟨Y,hy,rfl⟩ := H.reads_linear hd
  have ht := H.vanishing_B.mp hh _ hf
  rw [H.thin_rescale hx hy] at ht
  rw [(smul_eq_zero.mp ht).resolve_left he,map_zero]

theorem split_ann (hx : x ∈ P) {f : V K} (hf : p ⬝ᵥ f = 0) (he : x ⬝ᵥ f ≠ 0) :
    ann (crossed H.A H.C) = action H.D (H.adjust x) ⊔ ann (crossed H.A H.B) := by
  let L := action H.D (H.adjust x)
  let N := ann (crossed H.A H.B)
  have he' : L ⊓ N = ⊥ := by
    refine eq_bot_iff.mpr ?_
    rintro _ ⟨⟨d,hd,rfl⟩,hh⟩
    rw [H.outside_adjust hx hf he hd hh,map_zero]
    exact zero_mem _
  have ht : H.D ⊓ (scale (H.adjust x)).ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro w hw
    exact H.outside_adjust hx hf he hw.1 (by
      change scale (H.adjust x) w ∈ _
      rw [LinearMap.mem_ker.mp hw.2]
      exact zero_mem _)
  have hm := dim_map (scale (H.adjust x)) H.D
  rw [ht,finrank_bot,H.dimension] at hm
  have hh := finrank_sup_add_finrank_inf_eq L N
  rw [he',finrank_bot] at hh
  symm
  refine Submodule.eq_of_le_of_finrank_le (sup_le ?_ ?_) ?_
  · rintro _ ⟨d,hd,rfl⟩
    exact H.hit_adjust hx hd
  · intro w hw
    exact mem_ann.mpr fun _ hy => mem_ann.mp hw _ (cross_mono le_rfl H.sub hy)
  have := H.exact_steps.2
  have := ann_dim (crossed H.A H.C)
  have := ann_dim (crossed H.A H.B)
  unfold L N action at *
  omega

theorem inside (hw : w ∈ crossed H.A H.B) (hz : ∀ i, Hit H.D i → w i = 0) :
    w ∈ crossed H.A H.C := by
  obtain ⟨x,hx,f,hf,he⟩ := H.dual_line
  rw [← ann_ann (crossed _ _),H.split_ann hx hf he]
  apply mem_ann.mpr
  intro u hu
  obtain ⟨_,⟨d,hd,rfl⟩,v,hv,rfl⟩ := mem_sup.mp hu
  rw [dotProduct_add,dotProduct_comm w v,mem_ann.mp hv _ hw,add_zero]
  apply sum_eq_zero
  intro i _
  by_cases h : d i = 0
  · change w i * (H.adjust x i * d i) = 0
    rw [h,mul_zero,mul_zero]
  rw [hz i ⟨d,hd,h⟩,zero_mul]

end Strip

end

namespace Strip

variable (H : Strip a b c P s p q) {u v d z w : s → K} {i j : s}

theorem confined (hu : u ∈ H.axis) (hi : Hit H.D i) : H.y i * u i = 0 := by
  obtain ⟨k,hk,hk'⟩ := H.reads
  obtain ⟨d,hd,hdi,hd'⟩ := H.stable.project_hit ⟨_,H.unit⟩ hi
  obtain ⟨b,hb,hb'⟩ := hk' _ _ hd hdi (fun h => hd' (h ▸ rfl))
  have hl (x : s → K) (hx : x ∈ H.A) (z : s → K) (hz : z ∈ H.A) :
      d ⬝ᵥ (k * (x * (z * (H.z * u)))) = 0 := by
    have hh := hk _ (H.stable (crossing hx (H.stable (crossing hz hd)))) _ hu.2
    change (x * (z*d)) ⬝ᵥ (k * (H.z * u)) = 0 at hh
    simpa only [dotProduct,Pi.mul_apply,mul_assoc,mul_left_comm,mul_comm] using hh
  have he : d ⬝ᵥ (k * (H.y * u * b)) = 0 := by
    obtain ⟨_,⟨a,ha,rfl⟩,_,⟨c,hc,rfl⟩,rfl⟩ := mem_sup.mp (H.pair.cover.ge hb)
    change d ⬝ᵥ (k * (H.y * u * (H.z*a + H.w*c))) = 0
    rw [mul_add,mul_add,dotProduct_add]
    have h1 : H.y * u * (H.z*a) = a * (H.y * (H.z*u)) := by ring
    have h2 : H.y * u * (H.w*c) = c * (H.x * (H.z*u)) := by
      linear_combination -u * c * H.pair.share
    rw [h1,h2,hl _ ha _ H.pair.hy,hl _ hc _ H.pair.hx,zero_add]
  suffices hh : (H.y i * u i) * (d ⬝ᵥ (k*b)) = 0 from (mul_eq_zero.mp hh).resolve_right hb'
  refine Eq.trans ?_ he
  rw [dotProduct,dotProduct,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases hj : Pair H.A i j
  · rw [hdi _ hj,zero_mul,zero_mul,mul_zero]
  simp only [Pi.mul_apply,hit_eq (A := H.A) ⟨_,H.unit⟩ hj _ H.pair.hy,
    hit_eq (A := H.A) ⟨_,H.unit⟩ hj _ hu.1]
  ring

theorem beyond : H.y ∉ H.axis := by
  intro hy
  have hy0 (i : s) (hi : Hit H.D i) : H.y i = 0 :=
    mul_self_eq_zero.mp (H.confined hy hi)
  by_cases hx : H.x ∈ H.axis
  · have hh : Disjoint (spots H.D) (spots H.C) := by
      apply Set.disjoint_left.mpr
      intro i hi hj
      obtain ⟨u,hu,hu'⟩ := hj
      obtain ⟨t,ht,rfl⟩ := H.pair.member.le hu
      obtain ⟨r,s,rfl⟩ := H.pair.hxy.expand H.dim_axis hx hy ht
      apply hu'
      change H.z i * _ = 0
      have he : H.z i * H.x i = H.w i * H.y i := congrFun H.pair.share i
      rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,hy0 _ hi,
        mul_zero,add_zero,mul_left_comm,he,hy0 _ hi,mul_zero,mul_zero]
    obtain ⟨d,hd,hd'⟩ := H.surround H.four hh H.pair.hy H.pair.hxy.symm.1
    apply hd'
    funext i
    rw [Pi.mul_apply]
    by_cases h : d i = 0
    · rw [h,mul_zero];rfl
    rw [hy0 _ ⟨_,hd,h⟩,zero_mul];rfl
  have he : H.axis ⊔ K ∙ H.x = H.A := by
    apply Submodule.eq_of_le_of_finrank_le
      (sup_le inf_le_left ((span_singleton_le_iff_mem _ _).mpr H.pair.hx))
    have := finrank_lt_finrank_of_lt (show H.axis < H.axis ⊔ K ∙ H.x from
      lt_of_le_not_ge le_sup_left (fun h => hx (h (mem_sup_right (mem_span_singleton_self _)))))
    rw [H.dim_axis] at this
    rw [H.dim_A];exact this
  have hl : crossed H.A (action H.A H.z) ≤ crossed H.A H.C := by
    have hh := cross_extend (A := H.A) (H := H.axis) H.x H.z
    rw [he,← H.pair.member] at hh
    refine hh.trans (sup_le le_rfl ?_)
    rintro _ ⟨u,hu,rfl⟩
    change H.z * H.x * u ∈ crossed H.A H.C
    rw [mul_comm]
    refine H.inside (crossing hu (zw H.toView H.hz H.pair.hx)) ?_
    intro i hi
    rw [H.pair.share,Pi.mul_apply,Pi.mul_apply,hy0 i hi,mul_zero,mul_zero]
  have := finrank_mono hl
  have := H.exact_steps.1
  omega

end Strip

end

section

variable {a b c : I → M K} {X Y Z : M K}
    {P Q L : Lines K} {S T : Family K} {p q x y z : V K} {s t u : Set I}

open Side

structure Chart (a b c : I → M K) (P : Lines K) (s : Set I) (p q : V K)
    extends Strip a b c P s p q where
  l : s → K
  n : s → K
  t : s → K
  hl : l ∈ toStrip.axis
  hn : n ∈ toStrip.axis
  hln : Apart K l n
  ht : t ∈ toView.Z
  hzt : Apart K z t
  common : z*l = t*y

namespace Strip

variable (H : Strip a b c P s p q) {u v : s → K}

theorem plus : H.axis ⊔ K ∙ H.y = H.A := by
  apply Submodule.eq_of_le_of_finrank_le
    (sup_le inf_le_left ((span_singleton_le_iff_mem _ _).mpr H.pair.hy))
  have := finrank_lt_finrank_of_lt (show H.axis < H.axis ⊔ K ∙ H.y from
    lt_of_le_not_ge le_sup_left (fun h => H.beyond (h (mem_sup_right (mem_span_singleton_self _)))))
  rw [H.dim_axis] at this
  rw [H.dim_A];exact this

theorem scalar (hu : u ∈ H.A) : ∃ r : K, u - r • H.y ∈ H.axis := by
  obtain ⟨v,hv,w,hw,he⟩ := mem_sup.mp (H.plus.ge hu)
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hw
  exact ⟨r,by rwa [← he,add_sub_cancel_right]⟩

include H in
theorem chart : Nonempty (Chart a b c P s p q) := by
  obtain ⟨r,hr⟩ := H.scalar H.pair.hx
  have hn : H.x - r • H.y ≠ 0 := sub_ne_zero.mpr fun h =>
    H.pair.hxy.symm.2 (mem_span_singleton.mpr ⟨_,h.symm⟩)
  obtain ⟨n,hₙ,hln⟩ := pair_inside H.dim_axis.ge hr hn
  refine ⟨H,_,n,H.w - r • H.z,hr,hₙ,hln,sub_mem H.hw (smul_mem _ _ H.hz),⟨H.hzw.1,?_⟩,?_⟩
  · intro h
    exact H.hzw.2 (by simpa only [sub_add_cancel] using add_mem h (smul_mem _ r (mem_span_singleton_self _)))
  rw [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,H.pair.share]

end Strip

namespace Chart

variable (H : Chart a b c P s p q) {u v : s → K} {i j : s}

abbrev r := H.y
abbrev M₀ := H.z * H.r
abbrev M₁ := H.t * H.l
abbrev M₂ := H.t * H.n
abbrev C₁ := H.z * H.l
abbrev C₂ := H.z * H.n

theorem hr : H.r ∈ H.A := H.pair.hy
theorem l_in : H.l ∈ H.A := H.hl.1
theorem n_in : H.n ∈ H.A := H.hn.1
theorem l_C : H.C₁ ∈ H.C := H.hl.2
theorem n_C : H.C₂ ∈ H.C := H.hn.2
theorem M₀_in : H.M₀ ∈ H.B := zw _ H.hz H.hr
theorem M₁_in : H.M₁ ∈ H.B := zw _ H.ht H.l_in
theorem M₂_in : H.M₂ ∈ H.B := zw _ H.ht H.n_in

theorem repr (hu : u ∈ H.A) :
    ∃ r x y : K, u = r • H.r + x • H.l + y • H.n := by
  obtain ⟨r,hr⟩ := H.scalar hu
  obtain ⟨x,y,h⟩ := H.hln.expand H.dim_axis H.hl H.hn hr
  exact ⟨r,x,y,by rw [add_assoc,← h,add_sub_cancel]⟩

theorem extra (hu : u ∈ H.C) :
    ∃ x y : K, u = x • H.C₁ + y • H.C₂ := by
  obtain ⟨b,hb,rfl⟩ := H.pair.member.le hu
  obtain ⟨x,y,rfl⟩ := H.hln.expand H.dim_axis H.hl H.hn hb
  exact ⟨x,y,by rw [map_add,map_smul,map_smul];rfl⟩

theorem free_axis : H.M₀ ∉ H.C := fun h => H.beyond ⟨H.hr,h⟩

theorem M_repr (hu : u ∈ H.B) :
    ∃ a b c : K, u - (a • H.M₀ + b • H.M₁ + c • H.M₂) ∈ H.C := by
  have hz : crossed H.A H.Z ≤ action H.A H.z ⊔ action H.A H.t := by
    refine cross_le.mpr ?_
    intro x hx z hz
    obtain ⟨a,b,rfl⟩ := H.hzt.expand H.dim_Z H.hz H.ht hz
    rw [mul_add,mul_smul_comm,mul_smul_comm,mul_comm x H.z,mul_comm x H.t]
    exact add_mem (mem_sup_left (smul_mem _ a ⟨_,hx,rfl⟩))
      (mem_sup_right (smul_mem _ b ⟨_,hx,rfl⟩))
  have hh : H.B ≤ crossed H.A H.Z := H.pair.cover.ge.trans
    (sup_le (action_sub H.hz) (action_sub H.hw))
  obtain ⟨_,⟨m,hm,rfl⟩,_,⟨n,hn,rfl⟩,rfl⟩ := mem_sup.mp (hz (hh hu))
  obtain ⟨a,x,y,rfl⟩ := H.repr hm
  obtain ⟨d,b,c,rfl⟩ := H.repr hn
  refine ⟨a,b,c,?_⟩
  change H.z * _ + H.t * _ - _ ∈ H.C
  simp only [mul_add,mul_smul_comm,show H.t * H.r = H.z * H.l from H.common.symm,M₀,M₁,M₂]
  convert add_mem (add_mem (smul_mem _ x H.l_C) (smul_mem _ y H.n_C)) (smul_mem _ d H.l_C)
    using 1
  unfold C₁ C₂
  abel

end Chart

open High

namespace Chart

variable (H : Chart a b c P s p q) {u v d x y z w : s → K} {i j : s}

section

variable [CharP K 3]

theorem t_match (hu : u ∈ H.axis) (hz : H.t * u ∈ H.C) : u = 0 := by
  obtain ⟨v,hv,he⟩ := H.pair.inner hz
  have hn : H.z * H.l ≠ 0 := H.smooth.symm _ H.hz H.hzw.1 _ H.l_in H.hln.1
  have hh := H.single_relation H.moving H.hz H.ht H.hzt H.l_in H.hr H.common hn hv hu.1 he
  obtain ⟨r,rr⟩ := mem_span_singleton.mp hh
  by_cases h : r = 0
  · rw [← rr,h,zero_smul]
  exact False.elim (H.beyond ((H.axis.smul_mem_iff h).mp (rr.symm ▸ hu)))

omit [CharP K 3] in
theorem missing_M₀ : H.M₀ ∉ H.C ⊔ action H.A H.t := by
  intro hh
  have ht : H.B ≤ H.C ⊔ action H.A H.t := by
    intro w hw
    obtain ⟨a,b,c,he⟩ := H.M_repr hw
    have hu : H.M₁ ∈ H.C ⊔ action H.A H.t := mem_sup_right ⟨_,H.l_in,rfl⟩
    have hv : H.M₂ ∈ H.C ⊔ action H.A H.t := mem_sup_right ⟨_,H.n_in,rfl⟩
    exact (sub_mem_iff_left _ (add_mem (add_mem (smul_mem _ a hh) (smul_mem _ b hu))
      (smul_mem _ c hv))).mp (mem_sup_left he)
  have := finrank_mono ht
  have he := finrank_sup_add_finrank_inf_eq H.C (action H.A H.t)
  rw [H.dim_C,action_size H.smooth H.ht H.hzt.symm.1,H.dim_A] at he
  have := H.dim_B
  have hh' : H.C₁ ∈ H.C ⊓ action H.A H.t :=
    ⟨H.l_C,⟨_,H.hr,H.common.symm⟩⟩
  have := finrank_mono ((span_singleton_le_iff_mem _ _).mpr hh')
  rw [finrank_span_singleton (show H.C₁ ≠ 0 from
    H.smooth.symm _ H.hz H.hzw.1 _ H.l_in H.hln.1)] at this
  omega

theorem alone {a : K} (hu : u ∈ H.axis)
    (he : a • H.M₀ + H.t * u ∈ H.C) : a = 0 ∧ u = 0 := by
  have ha : a = 0 := by
    by_contra hn
    apply H.missing_M₀
    apply ((H.C ⊔ action H.A H.t : Space K s).smul_mem_iff hn).mp
    have ht : H.t * u ∈ H.C ⊔ action H.A H.t := mem_sup_right ⟨_,hu.1,rfl⟩
    simpa only [add_sub_cancel_right] using sub_mem (mem_sup_left he) ht
  exact ⟨ha,H.t_match hu (by simpa only [ha,zero_smul,zero_add] using he)⟩

end

abbrev leftWeight := H.moving.diff H.z * H.r
abbrev rightWeight := H.moving.diff H.t * H.r
abbrev AC := crossed H.A H.C
abbrev AB := crossed H.A H.B

def weights : ((s → K) × (s → K)) →ₗ[K] (s → K) :=
  (scale H.leftWeight).coprod (scale H.rightWeight)

def extraWords := (H.axis.prod H.axis).map H.weights
abbrev scores := H.AC ⊔ H.extraWords

theorem over_N : H.AB ≤ ann H.N := by
  intro u hu
  rw [AB,cross_range] at hu
  exact mem_ann.mpr fun w hw => by rw [dotProduct_comm];exact mult_orth _ _ _ H.orth w hw u hu

theorem left_score [CharP K 3] (hu : u ∈ H.axis) (hv : v ∈ H.axis)
    (hw : H.weights (u,v) ∈ ann H.N) :
    u = 0 ∧ v = 0 := by
  obtain ⟨f,hf⟩ := dual_vector H.hq
  have he (i : s) : u i = 0 ∧ H.r i • v = 0 := by
    refine H.alone (smul_mem _ _ hv) ?_
    have hl := H.moving.detect hf (add_mem (smul_mem _ (u i) H.M₀_in)
      (zw H.toView H.ht (smul_mem _ (H.r i) hv.1)))
    apply hl.mpr
    intro w
    have hh := mem_ann.mp hw _ (LinearMap.mem_range_self (words b s) (dy (a i *ᵥ p) w))
    change (H.moving.diff H.z * H.r * u + H.moving.diff H.t * H.r * v) ⬝ᵥ
      words b s (dy (a i *ᵥ p) w) = 0 at hh
    rw [dotProduct_comm,dotProduct_add,mul_assoc,mul_assoc,
      H.moving.formula_derivative hf _ H.hz H.hr hu.1,
      H.moving.formula_derivative hf _ H.ht H.hr hv.1] at hh
    have ha := (H.moving.detect hf (H.sub hu.2)).mp hu.2 w
    have hb := (H.moving.detect hf (H.sub H.l_C)).mp H.l_C w
    change H.moving.probe f w (H.z * u) = 0 at ha
    change H.moving.probe f w (H.z * H.l) = 0 at hb
    rw [H.common] at hb
    simp only [map_add,map_smul,ha,hb,smul_zero,zero_add,add_zero,← neg_add,← mul_add,
      neg_eq_zero] at hh
    rw [mul_smul_comm,map_add,map_smul,map_smul]
    exact (mul_eq_zero.mp hh).resolve_left (H.live _)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp H.pair.hxy.symm.1
  exact ⟨funext fun j => (he j).1,(smul_eq_zero.mp (he i).2).resolve_left hi⟩

theorem score_size [CharP K 3] : finrank K H.scores = finrank K H.AC + 4 := by
  let T := H.axis.prod H.axis
  have hk : T ⊓ H.weights.ker = ⊥ := by
    refine eq_bot_iff.mpr ?_
    rintro ⟨u,v⟩ h
    obtain ⟨rfl,rfl⟩ := H.left_score h.1.1 h.1.2 (by rw [LinearMap.mem_ker.mp h.2];exact zero_mem _)
    exact zero_mem _
  have hh : H.AC ⊓ H.extraWords = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨hw,⟨u,v⟩,hu,rfl⟩
    obtain ⟨rfl,rfl⟩ := H.left_score hu.1 hu.2 (H.over_N (cross_mono le_rfl H.sub hw))
    exact (Submodule.mem_bot K).mpr H.weights.map_zero
  have he := finrank_sup_add_finrank_inf_eq H.AC H.extraWords
  rw [hh,finrank_bot,add_zero] at he
  have hm := dim_map H.weights T
  rw [hk,finrank_bot,add_zero] at hm
  have ht : finrank K T = 4 := by
    unfold T
    rw [(Submodule.prodEquiv _ _).finrank_eq,Module.finrank_prod,H.dim_axis]
  exact he.trans (by rw [← ht,← hm];rfl)

end Chart

end

/-- Rank after retaining a set of positions. -/
def retain (K : Type) [Field K] (T : Set I) := scale (fun i : I => if i ∈ T then (1:K) else 0)

def cost (A : Space K I) (T : Set I) := finrank K (A.map (retain K T))

omit [Fintype I] in
theorem hold (T : Set I) (x : I → K) (i : I) :
    retain K T x i = if i ∈ T then x i else 0 := by
  change (if i ∈ T then (1:K) else 0) * x i = _
  split <;> simp only [one_mul,zero_mul]

omit [Fintype I] in
theorem retained {T : Set I} (h : ∀ i ∈ T, x i = y i) : retain K T x = retain K T y := by
  ext i
  rw [hold,hold]
  split
  next hi => exact h i hi
  rfl

omit [Fintype I] in
theorem pullback {T : Set I} (h : ∀ x ∈ A, ∃ y ∈ B, ∀ i ∈ T, x i = y i) :
    A.map (retain K T) ≤ B.map (retain K T) := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,he⟩ := h x hx
  exact ⟨y,hy,(retained he).symm⟩

theorem cost_bound (A : Space K I) (T : Set I) : cost A T ≤ finrank K A :=
  Submodule.finrank_map_le _ _

theorem cost_pull {T : Set I} (h : ∀ x ∈ A, ∃ y ∈ B, ∀ i ∈ T, x i = y i) :
    cost A T ≤ finrank K B := (finrank_mono (pullback h)).trans (cost_bound _ _)

theorem score_mass (A : Space K I) (g : I → Fin 4) (T : Set I) (h : spots A ⊆ T) :
    finrank K A ≤ ∑ j : Fin 4, cost A {i ∈ T | g i = j} := by
  let T' := fun j : Fin 4 => {i ∈ T | g i = j}
  let W := fun j => A.map (retain K (T' j))
  have hl : A ≤ ⨆ j, W j := by
    intro x hx
    have hh : ∑ j : Fin 4, retain K (T' j) x = x := by
      funext i
      rw [Finset.sum_apply,sum_eq_single (g i)]
      · rw [hold]
        split
        · rfl
        next hn => exact (by_contra fun he => hn ⟨h ⟨_,hx,Ne.symm he⟩,rfl⟩)
      · intro j _ hj
        exact (hold (T' j) x i).trans (ite_eq_right fun hi => hj hi.2.symm)
      simp
    rw [← hh]
    exact sum_mem fun j _ => (le_iSup W j) ⟨_,hx,rfl⟩
  have hu : (⨆ j, W j) ≤ W 0 ⊔ W 1 ⊔ W 2 ⊔ W 3 := by
    refine iSup_le ?_
    intro j
    fin_cases j
    · exact le_sup_left.trans (le_sup_left.trans le_sup_left)
    · exact le_sup_right.trans (le_sup_left.trans le_sup_left)
    · exact le_sup_right.trans le_sup_left
    · exact le_sup_right
  refine (finrank_mono (hl.trans hu)).trans ?_
  change _ ≤ ∑ j : Fin 4, finrank K (W j)
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change _ ≤ finrank K (W 0) + (finrank K (W 1) + (finrank K (W 2) + finrank K (W 3)))
  have := dim_join (W 0 ⊔ W 1 ⊔ W 2) (W 3)
  have := dim_join (W 0 ⊔ W 1) (W 2)
  have := dim_join (W 0) (W 1)
  omega

theorem cost_add (A B : Space K I) (T : Set I) :
    cost (A ⊔ B) T ≤ cost A T + cost B T := by
  unfold cost
  rw [Submodule.map_sup]
  exact dim_join _ _

theorem cost_scale (A : Space K I) (x : I → K) (T : Set I) :
    cost (action A x) T ≤ cost A T := by
  have he : (action A x).map (retain K T) = (A.map (retain K T)).map (scale x) := by
    rw [action,← Submodule.map_comp,← Submodule.map_comp]
    congr 1
    apply LinearMap.ext
    intro y
    exact mul_left_comm _ _ _
  rw [cost,he]
  exact Submodule.finrank_map_le _ _

theorem cost_product (A B : Space K I) (T : Set I) (x : I → K) (_hx : x ∈ B)
    (h : ∀ y ∈ B, ∃ r : K, ∀ i ∈ T, y i = r * x i) :
    cost (crossed A B) T ≤ cost A T := by
  suffices hh : (crossed A B).map (retain K T) ≤ (action A x).map (retain K T) from
    (finrank_mono hh).trans (cost_scale _ _ _)
  rw [map_le_iff_le_comap,cross_le]
  intro a ha y hy
  obtain ⟨r,hr⟩ := h y hy
  refine ⟨_,⟨r • a,smul_mem _ r ha,rfl⟩,retained ?_⟩
  intro i hi
  change x i * (r * a i) = a i * y i
  rw [hr i hi]
  ring

section

variable {a b c : I → M K} {X Y Z : M K}
    {P Q L : Lines K} {S T : Family K} {p q x y z : V K} {s t u : Set I}

open Side
open High

namespace Chart

variable (H : Chart a b c P s p q) {u v d x y z w : s → K} {i j : s}

abbrev mark (j : Fin 4) := {i ∈ spots H.C | H.ray i = j}
abbrev rankG (j : Fin 4) := cost H.scores (H.mark j)
def special (g : Fin 4) := ∀ i ∈ H.mark g, H.l i = 0

section

variable {g j₀ : Fin 4}

theorem z_live (hi : Hit H.C i) : H.z i ≠ 0 :=
  (hit_action (hi.up H.pair.inner)).2

theorem reach (hi : Hit H.C i) : Hit H.axis i := by
  obtain ⟨x,hx,hxi⟩ := hi
  obtain ⟨u,hu,rfl⟩ := H.pair.member.le hx
  exact ⟨u,hu,right_ne_zero_of_mul hxi⟩

theorem fresh (hi : i ∈ H.mark g) (hj : j ∈ H.mark j₀) (h : g ≠ j₀) :
    Pair H.C i j := by
  obtain ⟨w,hw,_,he⟩ := H.zero g
  exact ⟨hi.1,w,⟨hw,(he i).mpr (Or.inr hi.2)⟩,fun h0 => h
    ((((he j).mp h0).resolve_left (H.live_weight _ ⟨j.property,(H.hit_C j).mp hj.1⟩)).symm.trans hj.2)⟩

theorem matched (hi : i ∈ H.mark g) (hj : j ∈ H.mark g) : ¬Pair H.C i j := by
  obtain ⟨w,hw,hw',he⟩ := H.zero g
  exact fun h => hw' (h.sparse H.dim_C hw ((he i).mpr (Or.inr hi.2)) ((he j).mpr (Or.inr hj.2)))

theorem matched_H (hi : i ∈ H.mark g) (hj : j ∈ H.mark g) : ¬Pair H.axis i j := by
  intro h
  have he := pair_scale h (H.z_live hi.1) (H.z_live hj.1)
  exact H.matched hi hj (he.up H.pair.member.ge)

theorem fresh_H (hi : i ∈ H.mark g) (hj : j ∈ H.mark j₀) (h : g ≠ j₀) :
    Pair H.axis i j := by
  obtain ⟨_,u,hu,hu'⟩ := H.fresh hi hj h
  obtain ⟨v,hv,he⟩ := H.pair.member.le hu.1
  refine ⟨H.reach hi.1,v,⟨hv,?_⟩,?_⟩
  · have hh : H.z i * v i = 0 := (congrFun he _).trans hu.2
    exact (mul_eq_zero.mp hh).resolve_left (H.z_live hi.1)
  exact right_ne_zero_of_mul (show H.z j * v j ≠ 0 from fun h => hu' ((congrFun he.symm _).trans h))

theorem ordinary (hi : i ∈ H.mark g) (hs : ¬H.special g) : H.l i ≠ 0 := by
  intro h
  apply hs
  intro j hj
  exact by_contra fun hn => H.matched_H hi hj ⟨H.reach hi.1,H.l,⟨H.hl,h⟩,hn⟩

theorem ordinary_values (hi : i ∈ H.mark g) (hs : ¬H.special g) :
    H.t i ≠ 0 ∧ H.r i ≠ 0 := by
  have he : H.t i * H.r i ≠ 0 := by
    change (H.t*H.y) i ≠ 0
    rw [← H.common]
    exact mul_ne_zero (H.z_live hi.1) (H.ordinary hi hs)
  exact ⟨left_ne_zero_of_mul he,right_ne_zero_of_mul he⟩

theorem axis_cost (g : Fin 4) : cost H.axis (H.mark g) ≤ 1 := by
  rcases (H.mark g).eq_empty_or_nonempty with h0|⟨i,hi⟩
  · refine (cost_pull (B := ⊥) ?_).trans (by rw [finrank_bot];omega)
    exact fun _ _ => ⟨0,zero_mem _,by simp [h0]⟩
  obtain ⟨u,hu,hu'⟩ := H.reach hi.1
  refine (cost_pull (B := K ∙ u) ?_).trans (Twin.one _ _)
  intro x hx
  let r := x i / u i
  exact ⟨r • u,smul_mem _ _ (mem_span_singleton_self _),fun j hj => by
    obtain ⟨d,hd⟩ := (H.reach hi.1).shared (fun h => H.matched_H hi hj ⟨H.reach hi.1,h⟩)
    rw [Pi.smul_apply,hd x hx,hd u hu,smul_eq_mul,mul_left_comm]
    unfold r
    rw [div_mul_cancel₀ _ hu']⟩

end

section

variable {g : Fin 4}

theorem point_cost (g : Fin 4) : cost H.A (H.mark g) ≤ 2 := by
  have he := cost_add H.axis (K ∙ H.y) (H.mark g)
  rw [H.plus] at he
  have hh := (cost_bound (K ∙ H.y) (H.mark g)).trans (Twin.one K H.y)
  exact he.trans (Nat.add_le_add (H.axis_cost g) hh)

theorem AC_cost (g : Fin 4) : cost H.AC (H.mark g) ≤ 2 := by
  rcases (H.mark g).eq_empty_or_nonempty with h0|⟨i,hi⟩
  · refine (cost_pull (B := ⊥) ?_).trans (by rw [finrank_bot];omega)
    exact fun _ _ => ⟨0,zero_mem _,by simp [h0]⟩
  obtain ⟨u,hu,hu'⟩ := hi.1
  refine (cost_product H.A H.C _ u hu ?_).trans (H.point_cost _)
  intro x hx
  refine ⟨x i / u i,fun j hj => ?_⟩
  obtain ⟨d,hd⟩ := (show Hit H.C i from hi.1).shared (fun h => H.matched hi hj ⟨hi.1,h⟩)
  rw [hd x hx,hd u hu,mul_left_comm,div_mul_cancel₀ _ hu']

theorem scores_le :
    H.scores ≤ H.AC ⊔ action H.axis H.leftWeight ⊔ action H.axis H.rightWeight := by
  refine sup_le (le_sup_left.trans le_sup_left) ?_
  rintro _ ⟨⟨u,v⟩,h,rfl⟩
  exact add_mem (mem_sup_left (mem_sup_right ⟨u,h.1,rfl⟩)) (mem_sup_right ⟨v,h.2,rfl⟩)

theorem weight_cost (g : Fin 4) :
    H.rankG g ≤ 3 + cost (action H.axis H.rightWeight) (H.mark g) :=
  (finrank_mono (Submodule.map_mono H.scores_le)).trans ((cost_add _ _ _).trans
    (Nat.add_le_add ((cost_add _ _ _).trans (Nat.add_le_add (H.AC_cost _)
      ((cost_scale _ _ _).trans (H.axis_cost _)))) le_rfl))

theorem cap (g : Fin 4) : H.rankG g ≤ 4 :=
  (H.weight_cost g).trans (Nat.add_le_add (le_refl 3) ((cost_scale _ _ _).trans (H.axis_cost _)))

theorem cap_special (hs : H.special g) : H.rankG g ≤ 3 := by
  have hr (i : s) (hi : i ∈ H.mark g) : H.rightWeight i = 0 := by
    change H.moving.diff H.t i * H.r i = 0
    by_cases h : H.r i = 0
    · rw [h,mul_zero]
    have h0 : H.t i = 0 := by
      have hh : H.t i * H.r i = H.z i * H.l i := congrFun H.common.symm i
      rw [hs i hi,mul_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_right h
    rw [H.moving.diff_zero h0,zero_mul]
  have h0 : cost (action H.axis H.rightWeight) (H.mark g) ≤ 0 := by
    refine (cost_pull (B := ⊥) ?_).trans (by rw [finrank_bot])
    rintro _ ⟨x,_,rfl⟩
    exact ⟨0,zero_mem _,fun i hi => by
      change H.rightWeight i * x i = 0
      rw [hr i hi,zero_mul]⟩
  have := H.weight_cost g
  omega

theorem only_labels : spots H.scores ⊆ spots H.C := by
  intro i hi
  by_contra hn
  have hc : H.C ≤ silent i := fun x hx => by_contra fun h => hn ⟨x,hx,h⟩
  have hd : H.axis ≤ silent i ∨ H.z i = 0 := by
    by_cases h : H.z i = 0
    · exact Or.inr h
    exact Or.inl fun x hx => (mul_eq_zero.mp (show H.z i * x i = 0 from hc hx.2)).resolve_left h
  have he : H.scores ≤ silent i := by
    apply H.scores_le.trans
    refine sup_le (sup_le (cross_le.mpr fun x _ y hy => ?_) ?_) ?_
    · change x i * y i = 0
      rw [show y i = 0 from hc hy,mul_zero]
    · rintro _ ⟨x,hx,rfl⟩
      change H.moving.diff H.z i * H.r i * x i = 0
      rcases hd with h|h
      · rw [show x i = 0 from h hx,mul_zero]
      rw [H.moving.diff_zero h,zero_mul,zero_mul]
    rintro _ ⟨x,hx,rfl⟩
    change H.moving.diff H.t i * H.r i * x i = 0
    have hh : H.t i * H.r i = 0 := (congrFun H.common.symm i).trans (hc H.l_C)
    rcases mul_eq_zero.mp hh with h|h
    · rw [H.moving.diff_zero h,zero_mul,zero_mul]
    rw [h,mul_zero,zero_mul]
  obtain ⟨x,hx,hx'⟩ := hi
  exact hx' (he hx)

theorem total_score [CharP K 3] :
    finrank K H.AC + 4 ≤ ∑ j : Fin 4, H.rankG j := by
  rw [← H.score_size]
  exact score_mass H.scores (fun i => H.ray i) (spots H.C) H.only_labels

end

abbrev rotations := crossed H.axis H.C

theorem rotation_le :
    H.rotations ≤ action H.axis H.C₁ ⊔ action H.axis H.C₂ := by
  refine cross_le.mpr ?_
  intro x hx c hc
  obtain ⟨u,v,rfl⟩ := H.extra hc
  rw [mul_add,mul_smul_comm,mul_smul_comm,mul_comm x H.C₁,mul_comm x H.C₂]
  exact add_mem (mem_sup_left (smul_mem _ _ ⟨_,hx,rfl⟩))
    (mem_sup_right (smul_mem _ _ ⟨_,hx,rfl⟩))

theorem polar_rotation (hu : u ∈ H.C) (h : H.r * u ∈ H.rotations) : u = 0 := by
  obtain ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,he⟩ := mem_sup.mp (H.rotation_le h)
  obtain ⟨a,b,rfl⟩ := H.extra hu
  let m := a • H.r - x
  let n := y - b • H.r
  have hm : m ∈ H.A := sub_mem (smul_mem _ _ H.hr) hx.1
  have hn : n ∈ H.A := sub_mem hy.1 (smul_mem _ _ H.hr)
  have he' : H.z * (H.l * m) = H.z * (H.n * n) := by
    change H.z * H.l * x + H.z * H.n * y =
      H.r * (a • (H.z * H.l) + b • (H.z * H.n)) at he
    unfold m n
    ext i
    have hl := congrFun he i
    simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hl ⊢
    linear_combination -hl
  have hh (i : s) : (a • H.l + b • H.n : s → K) i = 0 := by
    have hc := H.moving.polar H.hz H.l_in hm H.n_in hn he' i
    have ht : (H.l i • m + m i • H.l) - (H.n i • n + n i • H.n) ∈ H.axis :=
      ⟨sub_mem (add_mem (smul_mem _ _ hm) (smul_mem _ _ H.l_in))
        (add_mem (smul_mem _ _ hn) (smul_mem _ _ H.n_in)),hc⟩
    by_contra ht'
    apply H.beyond
    apply (H.axis.smul_mem_iff ht').mp
    convert add_mem ht
      (sub_mem (add_mem (smul_mem _ (H.l i) hx) (smul_mem _ (H.n i) hy))
        (sub_mem (smul_mem _ (m i) H.hl) (smul_mem _ (n i) H.hn))) using 1
    rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    unfold m n
    module
  change a • (H.z * H.l) + b • (H.z * H.n) = 0
  rw [← mul_smul_comm,← mul_smul_comm,← mul_add,show a • H.l + b • H.n = 0 from funext hh,mul_zero]

theorem spin : 2 + finrank K H.rotations ≤ finrank K H.AC := by
  let L := action H.C H.r
  have he : L ⊓ H.rotations = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨⟨x,hx,rfl⟩,h⟩
    rw [H.polar_rotation hx h,map_zero]
    exact zero_mem _
  have hk : H.C ⊓ (scale H.r).ker = ⊥ := by
    refine eq_bot_iff.mpr ?_
    intro x h
    exact H.polar_rotation h.1 (by
      change scale H.r x ∈ _
      rw [LinearMap.mem_ker.mp h.2]
      exact zero_mem _)
  have hh := dim_map (scale H.r) H.C
  rw [hk,finrank_bot,add_zero,H.dim_C] at hh
  have hl : L ⊔ H.rotations ≤ H.AC := by
    refine sup_le ?_ (cross_mono inf_le_left le_rfl)
    rintro _ ⟨c,hc,rfl⟩
    exact crossing H.hr hc
  have hm := finrank_sup_add_finrank_inf_eq L H.rotations
  rw [he,finrank_bot,add_zero,show finrank K L = 2 from hh] at hm
  exact hm ▸ finrank_mono hl

end Chart

end

theorem combined {S T : Set I} (h : spots A ⊆ S ∪ T) :
    finrank K A ≤ cost A S + cost A T := by
  let L := A.map (retain K S)
  let R := A.map (retain K T)
  let P := (retain K S).prod (retain K T)
  have he : A ⊓ P.ker = ⊥ := by
    refine eq_bot_iff.mpr fun x hx => ?_
    have hh := LinearMap.mem_ker.mp hx.2
    exact (Submodule.mem_bot _).mpr (funext fun i => by_contra fun hn => by
      rcases h (show i ∈ spots A from ⟨x,hx.1,hn⟩) with hi|hi
      · have ht : retain K S x i = 0 := congrFun (congrArg Prod.fst hh) i
        rw [hold,ite_eq_left hi] at ht
        exact hn ht
      have ht : retain K T x i = 0 := congrFun (congrArg Prod.snd hh) i
      rw [hold,ite_eq_left hi] at ht
      exact hn ht)
  have hl : A.map P ≤ L.prod R := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,⟨x,hx,rfl⟩⟩
  have hh := dim_map P A
  rw [he,finrank_bot,add_zero] at hh
  have := finrank_mono hl
  rw [hh,(Submodule.prodEquiv _ _).finrank_eq,Module.finrank_prod] at this
  exact this

section

variable {a b c : I → M K} {X Y Z : M K}
    {P Q L : Lines K} {S T : Family K} {p q x y z : V K} {s t u : Set I}

open Side
open High

namespace Chart

variable (H : Chart a b c P s p q) {u v d x y z w : s → K} {i j : s}

section

variable {g j₀ : Fin 4} {k : s}

theorem three (hij : Pair H.C i j) (hik : Pair H.C i k) (hjk : Pair H.C j k) :
    5 ≤ finrank K H.AC := by
  have hpa (i j : s) (h : Pair H.C i j) : Pair H.axis i j := by
    have hi : i ∈ H.mark (H.ray i) := ⟨h.1,rfl⟩
    exact H.fresh_H hi ⟨h.other,rfl⟩ (fun he => H.matched hi ⟨h.other,he.symm⟩ h)
  have he : Pair H.rotations i j := ⟨hit_mult (H.reach hij.1) hij.1 le_rfl,
    hit_mult (hpa i j hij).2 hij.other (silenced _ _ _)⟩
  obtain ⟨x,hx,hx'⟩ := (hpa i k hik).2
  obtain ⟨y,hy,hy'⟩ := hjk.2
  have hh : Hit (H.rotations ⊓ silent i ⊓ silent j) k := by
    refine ⟨x*y,⟨⟨crossing hx.1 hy.1,?_⟩,?_⟩,mul_ne_zero hx' hy'⟩
    · change x i * y i = 0
      rw [show x i = 0 from hx.2,zero_mul]
    change x j * y j = 0
    rw [show y j = 0 from hy.2,mul_zero]
  have := he.loss
  have := hh.loss
  have := H.spin
  omega

theorem two (h : finrank K H.AC ≤ 4) :
    ∃ g j : Fin 4, g ≠ j ∧ (H.mark g).Nonempty ∧ (H.mark j).Nonempty ∧
      spots H.C ⊆ H.mark g ∪ H.mark j := by
  obtain ⟨i,j,hij⟩ := pair_of_dim H.dim_C.ge
  have hi : i ∈ H.mark (H.ray i) := ⟨hij.1,rfl⟩
  have hj : j ∈ H.mark (H.ray j) := ⟨hij.other,rfl⟩
  refine ⟨H.ray i,H.ray j,fun he => H.matched hi ⟨hj.1,he.symm⟩ hij,⟨_,hi⟩,⟨_,hj⟩,?_⟩
  intro k hk
  by_contra hn
  have hk' : k ∈ H.mark (H.ray k) := ⟨hk,rfl⟩
  have hh := H.three hij (H.fresh hi hk' (fun he => hn (Or.inl ⟨hk,he.symm⟩)))
    (H.fresh hj hk' (fun he => hn (Or.inr ⟨hk,he.symm⟩)))
  omega

theorem both [CharP K 3] (h : spots H.C ⊆ H.mark g ∪ H.mark j₀) :
    8 ≤ H.rankG g + H.rankG j₀ ∧ ¬H.special g ∧ ¬H.special j₀ := by
  have hh := combined (A := H.scores) (H.only_labels.trans h)
  rw [H.score_size] at hh
  have ht := H.crossing_bound
  have he : 8 ≤ H.rankG g + H.rankG j₀ :=
    (Nat.add_le_add_right ht _).trans hh
  have := H.cap g
  have := H.cap j₀
  exact ⟨he,fun hs => by have := H.cap_special hs;omega,fun hs => by have := H.cap_special hs;omega⟩

end

theorem low_axis (hu : u ∈ H.axis) (hd : d ∈ action H.D H.r) :
    u * d = 0 := by
  obtain ⟨w,hw,rfl⟩ := hd
  change u * (H.r * w) = 0
  funext i
  simp only [Pi.mul_apply,Pi.zero_apply]
  by_cases h : w i = 0
  · rw [h,mul_zero,mul_zero]
  rw [← mul_assoc,mul_comm (u i),H.confined hu (show Hit H.D i from ⟨_,hw,h⟩),zero_mul]

theorem low_C (hu : u ∈ H.C) (hd : d ∈ action H.D H.r) : u*d = 0 := by
  obtain ⟨w,hw,rfl⟩ := H.pair.member.le hu
  change H.z * w * d = 0
  rw [mul_assoc,H.low_axis hw hd,mul_zero]

theorem low_A (hu : u ∈ H.A) (hd : d ∈ action H.D H.r) :
    ∃ r : K, u*d = r • (H.r * d) := by
  obtain ⟨r,x,y,rfl⟩ := H.repr hu
  refine ⟨r,?_⟩
  rw [add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,
    H.low_axis H.hl hd,H.low_axis H.hn hd,smul_zero,smul_zero,add_zero,add_zero]

theorem low_B (hu : u ∈ H.B) (hd : d ∈ action H.D H.r) :
    ∃ r : K, u*d = r • (H.M₀ * d) := by
  obtain ⟨r,x,y,h⟩ := H.M_repr hu
  have he := H.low_C h hd
  rw [sub_mul,sub_eq_zero,add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,
    smul_mul_assoc,M₁,M₂,mul_assoc H.t,mul_assoc H.t,H.low_axis H.hl hd,H.low_axis H.hn hd,
    mul_zero,smul_zero,smul_zero,add_zero,add_zero] at he
  exact ⟨_,he⟩

theorem one_axis : finrank K (action H.D H.r) ≤ 1 := by
  obtain ⟨x,hx,f,hf,he⟩ := H.dual_line
  let L : (s → K) →ₗ[K] K := dotProductBilin K K (H.adjust x * (H.r * H.M₀))
  have hk : action H.D H.r ⊓ L.ker = ⊥ := by
    refine eq_bot_iff.mpr fun d hd => ?_
    have ht : d ∈ H.D := H.stable (by rw [cross_comm];exact action_sub H.hr hd.1)
    apply H.outside_adjust hx hf he ht
    rw [cross_range]
    refine mem_ann.mpr (mult_orth (K ∙ (H.adjust x * d)) H.B H.m ?_ _ (mem_span_singleton_self _))
    intro v w hw u hu
    obtain ⟨e,rfl⟩ := mem_span_singleton.mp hw
    rw [smul_dotProduct]
    apply smul_eq_zero_of_right
    obtain ⟨r,hr⟩ := H.low_A (LinearMap.mem_range_self H.m v) hd.1
    obtain ⟨t,ht⟩ := H.low_B hu hd.1
    have hh : H.m v * u * d = (r*t) • (H.r*H.M₀*d) := by
      rw [mul_right_comm,hr,smul_mul_assoc,mul_right_comm H.r,mul_assoc H.r,
        ht,mul_smul_comm,← mul_assoc,smul_smul]
    have h0 : (H.adjust x * (H.r * H.M₀)) ⬝ᵥ d = 0 := hd.2
    have hh' : H.adjust x ⬝ᵥ (H.r * H.M₀ * d) = 0 := by
      simpa only [dotProduct,Pi.mul_apply,mul_assoc] using h0
    simpa only [dotProduct,Pi.mul_apply,mul_assoc,mul_left_comm,mul_comm] using
      (show H.adjust x ⬝ᵥ (H.m v*u*d) = 0 by rw [hh,dotProduct_smul,hh',smul_zero])
  have he := dim_map L (action H.D H.r)
  rw [hk,finrank_bot,add_zero] at he
  rw [← he]
  exact (Submodule.finrank_le _).trans (finrank_self K).le

abbrev level := H.D ⊓ (scale H.r).ker
abbrev floor := H.level.comap (words b s)

theorem floor_dim : 3 ≤ finrank K H.floor := by
  have he := dim_map (scale H.r) H.D
  have : finrank K (H.D.map (scale H.r)) ≤ 1 := H.one_axis
  rw [H.dimension] at he
  have hh : H.level ≤ H.floor.map (words b s) := by
    intro w hw
    obtain ⟨Y,rfl⟩ := H.left hw.1
    exact ⟨_,hw,rfl⟩
  have := (finrank_mono hh).trans (Submodule.finrank_map_le _ _)
  unfold level at *
  omega

theorem floor_zero (hy : Y ∈ H.floor) (i : s) (hi : H.r i ≠ 0) : words b s Y i = 0 :=
  (mul_eq_zero.mp (show H.r i * words b s Y i = 0 from congrFun (LinearMap.mem_ker.mp hy.2) i)).resolve_left hi

theorem floor_cols {v : V K} (hy : Y ∈ H.floor) (hv : H.m v = H.r) : Y ∈ byCols (normal (K ∙ v)) := by
  have he : H.fan' v * words b s Y = 0 := by
    rw [← ratio_mul H.live v]
    change H.m v * H.fan' q * words b s Y = _
    rw [hv,mul_right_comm,show H.r * words b s Y = 0 from LinearMap.mem_ker.mp hy.2,zero_mul]
  have hh (Z : M K) : v ⬝ᵥ Y *ᵥ Z *ᵥ p = 0 := by
    rw [← left_read H.computes H.hp]
    change _ ⬝ᵥ (H.fan' v * _) = _
    simpa only [dotProduct,Pi.mul_apply,mul_assoc,mul_left_comm,mul_comm] using
      (show (H.fan' v * words b s Y) ⬝ᵥ words c s Z = 0 by rw [he,zero_dotProduct])
  obtain ⟨u,hu⟩ := dual_vector H.hp0
  refine mem_cols.mpr fun i => normal_mem.mpr fun z hz => ?_
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp hz
  have h := hh (dy (Pi.single i (1:K)) u)
  rw [dy,vecMulVec_mulVec,dotProduct_comm u,hu,MulOpposite.op_one,one_smul,mulVec_single_one] at h
  rw [dotProduct_smul,dotProduct_comm]
  exact smul_eq_zero_of_right _ h

abbrev δ := H.moving.δ
abbrev step := H.δ.vec p
abbrev τ := H.fan' q

theorem floor_line {h : V K} (hh : h ≠ 0) (hy : ∀ Y ∈ H.floor, Y *ᵥ h = 0)
    {k : V K} (hk : ∀ Y ∈ H.floor, Y *ᵥ k = 0) : k ∈ K ∙ h := by
  by_contra ht
  obtain ⟨v,hv⟩ := H.hr
  have hv' : v ≠ 0 := by
    rintro rfl
    rw [map_zero] at hv
    exact H.pair.hxy.symm.1 hv.symm
  have hp := normal_dim (K ∙ v)
  rw [finrank_span_singleton hv'] at hp
  let L := K ∙ h ⊔ K ∙ k
  have hL : finrank K L = 2 := (show Apart K h k from ⟨hh,ht⟩).dim
  have hb : H.floor ≤ rectangle (normal (K ∙ v)) (normal L) := by
    intro Y hY
    refine ⟨H.floor_cols hY hv,?_⟩
    change Y ∈ byRows (normal (K ∙ h ⊔ K ∙ k))
    rw [← perp_cols,perp_vanish]
    intro x hx
    obtain ⟨y,hy',z,hz,rfl⟩ := mem_sup.mp hx
    obtain ⟨u,rfl⟩ := mem_span_singleton.mp hy'
    obtain ⟨v,rfl⟩ := mem_span_singleton.mp hz
    rw [mulVec_add,mulVec_smul,mulVec_smul,hy _ hY,hk _ hY,smul_zero,smul_zero,zero_add]
  have := finrank_mono hb
  rw [rect_dim (show finrank K (normal (K ∙ v)) = 2 by omega)] at this
  have := normal_dim L
  have := H.floor_dim
  omega

theorem floor_killed_of (he : scale H.τ (words c s X) = H.M₀)
    (hy : ∀ i, H.r i ≠ 0 → words b s Y i = 0) : Y *ᵥ X *ᵥ H.step = 0 := by
  refine dotProduct_eq_zero_iff.mp ?_
  intro v
  rw [dotProduct_comm,← left_read H.computes H.moving.movement]
  apply sum_eq_zero
  intro i _
  by_cases h : H.r i = 0
  · have hh : H.τ i * words c s X i = H.z i * H.r i := congrFun he i
    rw [h,mul_zero] at hh
    rw [Pi.mul_apply,(mul_eq_zero.mp hh).resolve_left (H.live _),mul_zero,mul_zero]
  rw [hy _ h,zero_mul]

theorem test_free (he : scale H.τ (words c s X) = H.M₀) :
    X *ᵥ H.step ≠ 0 := by
  intro hz
  apply H.free_axis
  rw [← he]
  obtain ⟨v,hv⟩ := dual_vector H.hq
  refine (H.moving.detect hv (he.symm ▸ H.M₀_in)).mpr ?_
  intro r
  rw [H.moving.probe_value hv,hz,dotProduct_zero]

theorem fixed_right (he : scale H.τ (words c s X) = H.M₀) :
    H.δ.vec (X *ᵥ H.step) ∈ K ∙ (X *ᵥ H.step) := by
  have hh (Y : M K) (hy : Y ∈ H.floor) := H.floor_killed_of he (H.floor_zero hy)
  refine H.floor_line (H.test_free he) hh ?_
  intro Y hy
  have hy' : ∀ i, H.r i ≠ 0 → words b s (H.δ.arr Y) i = 0 := by
    intro i hi
    rw [← H.δ.words_arr H.moving.fixed_b]
    change H.δ.d (words b s Y i) = 0
    rw [H.floor_zero hy i hi,map_zero]
  have h := H.δ.vec_mul Y (X *ᵥ H.step)
  rw [hh Y hy,H.floor_killed_of he hy',zero_add] at h
  exact h.symm.trans (funext fun _ => map_zero _)

theorem tilted {t : K} (h : H.δ.vec (X *ᵥ H.step) = t • X *ᵥ H.step) :
    H.δ.arr X *ᵥ H.step = t • X *ᵥ H.step := by
  rw [H.δ.vec_mul,show H.δ.vec H.step = 0 from H.moving.zero_accel,mulVec_zero,add_zero] at h
  exact h

theorem affine (hx : X *ᵥ p = 0) (he : scale H.τ (words c s X) = H.M₀) :
    ∃ r t : K, H.δ.arr (H.δ.arr X) - (r • X + t • H.δ.arr X) ∈ perp (byCols P) := by
  obtain ⟨d,hd⟩ := mem_span_singleton.mp (H.fixed_right he)
  let m := X *ᵥ H.step
  have hp : H.δ.arr X *ᵥ p = -m := by rw [H.moving.tilt hx,neg_mulVec]
  have hq : H.δ.arr X *ᵥ H.step = d • m := H.tilted hd.symm
  have h1 := H.δ.vec_mul (H.δ.arr X) p
  have h2 := H.δ.vec_mul (H.δ.arr X) H.step
  have h3 : H.δ.vec (-m) = -(d • m) := by
    rw [← show H.δ.vec m = d • m from hd.symm]
    exact funext fun _ => map_neg _ _
  have h4 : H.δ.vec (d • m) = H.δ.d d • m + d • (d • m) := by
    exact (show H.δ.vec (d • m) = H.δ.d d • m + d • H.δ.vec m from
      funext fun _ => H.δ.rule _ _).trans (by rw [show H.δ.vec m = d • m from hd.symm])
  rw [hp,h3,hq] at h1
  rw [hq,h4,show H.δ.vec H.step = 0 from H.moving.zero_accel,mulVec_zero,add_zero] at h2
  refine ⟨H.δ.d d - d*d,d+d,?_⟩
  let G := H.δ.arr (H.δ.arr X) - ((H.δ.d d - d*d) • X + (d+d) • H.δ.arr X)
  have he1 : G *ᵥ p = 0 := by
    unfold G
    rw [sub_mulVec,add_mulVec,smul_mulVec,smul_mulVec,hp,hx,smul_zero,zero_add,add_smul,
      smul_neg,eq_sub_of_add_eq h1.symm]
    abel
  have he2 : G *ᵥ H.step = 0 := by
    unfold G
    rw [sub_mulVec,add_mulVec,smul_mulVec,smul_mulVec,hq,← h2,sub_smul,add_smul,mul_smul]
    change _ - (H.δ.d d • m - d • d • m + _) = 0
    abel
  change G ∈ perp (byCols P)
  rw [← H.moving.independent.basis H.plane H.hp H.moving.movement,perp_vanish]
  intro y hy
  obtain ⟨x,hx,z,hz,rfl⟩ := mem_sup.mp hy
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hx
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp hz
  rw [mulVec_add,mulVec_smul,mulVec_smul,he1,he2,smul_zero,smul_zero,zero_add]

end Chart

end

omit [Fintype I] in
theorem agree_iff {T : Set I} :
    retain K T x = retain K T y ↔ ∀ i ∈ T, x i = y i := by
  refine ⟨fun h i hi => ?_,retained⟩
  have he := congrFun h i
  rwa [hold,hold,ite_eq_left hi,ite_eq_left hi] at he

theorem cost_one {T : Set I} (h : cost A T ≤ 1) (hx : x ∈ A)
    (hi : i ∈ T) (hi' : x i ≠ 0) (hy : y ∈ A) :
    ∃ r : K, ∀ j ∈ T, y j = r * x j := by
  have hn : retain K T x ≠ 0 := fun h => hi' (by simpa [hold,hi] using congrFun h i)
  have he : K ∙ retain K T x = A.map (retain K T) := by
    refine Submodule.eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr ⟨_,hx,rfl⟩) ?_
    rwa [finrank_span_singleton hn]
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (he.ge (show retain K T y ∈ _ from ⟨_,hy,rfl⟩))
  rw [← map_smul] at hr
  exact ⟨r,agree_iff.mp hr.symm⟩

theorem cost_two {T : Set I} (h : cost A T ≤ 2) (hx : x ∈ A) (hy : y ∈ A)
    (hi : i ∈ T) (hi' : x i ≠ 0) (hn : ¬∃ r : K, ∀ j ∈ T, y j = r * x j) (hz : z ∈ A) :
    ∃ u v : K, ∀ j ∈ T, z j = u * x j + v * y j := by
  have hxy : Apart K (retain K T x) (retain K T y) := by
    refine ⟨fun h => hi' (by simpa [hold,hi] using congrFun h i),?_⟩
    intro ht
    obtain ⟨r,hr⟩ := mem_span_singleton.mp ht
    rw [← map_smul] at hr
    exact hn ⟨r,agree_iff.mp hr.symm⟩
  have hl : retain K T x ∈ A.map (retain K T) := ⟨_,hx,rfl⟩
  have hr : retain K T y ∈ A.map (retain K T) := ⟨_,hy,rfl⟩
  have hh : finrank K (A.map (retain K T)) = 2 := le_antisymm h (by
    rw [← hxy.dim]
    exact finrank_mono (sup_le ((span_singleton_le_iff_mem _ _).mpr hl)
      ((span_singleton_le_iff_mem _ _).mpr hr)))
  obtain ⟨u,v,he⟩ := hxy.expand hh hl hr (show retain K T z ∈ _ from ⟨_,hz,rfl⟩)
  rw [← map_smul,← map_smul,← map_add] at he
  exact ⟨u,v,agree_iff.mp he⟩

section

variable {a b c : I → M K} {X Y Z : M K}
    {P Q L : Lines K} {S T : Family K} {p q x y z : V K} {s t u : Set I}

open Side
open High

namespace Chart

variable (H : Chart a b c P s p q) {u v d x y z w : s → K} {i j : s}

abbrev U (_ : Chart a b c P s p q) := (byCols P).map (words a s)
abbrev F (_ : Chart a b c P s p q) := exteriorTests c s P
abbrev UF := crossed H.U H.F
abbrev R := H.τ * H.r
abbrev L₀ := H.τ * H.l
abbrev Z₀ := H.moving.scalar H.z
abbrev Z₁ := H.moving.scalar H.t

theorem F_raw (hu : H.τ * u ∈ H.C) : u ∈ H.F := by
  obtain ⟨v,hv,he⟩ := hu
  rwa [← show v = u from scale_inj H.live he]

theorem F_scaled (hu : u ∈ H.F) : H.τ * u ∈ H.C := ⟨_,hu,rfl⟩

theorem U_raw (hu : u ∈ H.A) : H.τ * u ∈ H.U := by
  obtain ⟨v,rfl⟩ := hu
  rw [mul_comm,ratio_mul H.live]
  exact ⟨_,dy_cols H.hp v,(exteriorFan_apply a s p v).symm⟩

theorem U_rate (hu : u ∈ H.A) : H.δ.word (H.τ * u) ∈ H.U := by
  obtain ⟨v,rfl⟩ := hu
  rw [mul_comm,ratio_mul H.live]
  rw [H.δ.word_fan H.moving.fixed_a]
  exact add_mem (show exteriorFan a s H.step v ∈ H.U from
    ⟨_,dy_cols H.moving.movement v,(exteriorFan_apply a s H.step v).symm⟩)
    ⟨_,dy_cols H.hp (H.δ.vec v),(exteriorFan_apply a s p (H.δ.vec v)).symm⟩

theorem fixed_tests (hx : X ∈ perp (byCols P)) : H.δ.arr X ∈ perp (byCols P) := by
  have he (v : V K) (hv : v ∈ P) (hw : H.δ.vec v ∈ P) : H.δ.arr X *ᵥ v = 0 := by
    have hh := H.δ.vec_mul X v
    rw [(perp_vanish _ _).mp hx v hv,(perp_vanish _ _).mp hx _ hw,add_zero] at hh
    exact hh.symm.trans (funext fun _ => map_zero _)
  have h1 := he p H.hp H.moving.movement
  have h2 := he _ H.moving.movement (by rw [H.moving.zero_accel];exact zero_mem _)
  rw [perp_vanish]
  intro y hy
  rw [← H.moving.independent.basis H.plane H.hp H.moving.movement] at hy
  obtain ⟨x,hx,z,hz,rfl⟩ := mem_sup.mp hy
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hx
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp hz
  rw [mulVec_add,mulVec_smul,mulVec_smul,h1,h2,smul_zero,smul_zero,zero_add]

theorem F_rate (hu : u ∈ H.F) : H.δ.word u ∈ H.F := by
  obtain ⟨X,hx,rfl⟩ := hu
  rw [H.δ.words_arr H.moving.fixed_c]
  exact ⟨_,H.fixed_tests hx,rfl⟩

theorem unwrap (u z : s → K) :
    H.τ * (H.moving.scalar z * (H.τ * u)) = z * u := by
  funext i
  change H.τ i * (((H.τ i)⁻¹ * ((H.τ i)⁻¹ * z i)) * (H.τ i * u i)) = z i * u i
  field_simp [H.live i]

theorem F_member (hu : u ∈ H.axis) : H.Z₀ * (H.τ * u) ∈ H.F :=
  H.F_raw (by rw [Z₀,H.unwrap];exact hu.2)

theorem R_affine :
    ∃ r t : K, H.δ.word (H.δ.word (H.Z₀*H.R)) -
      (r • (H.Z₀*H.R) + t • H.δ.word (H.Z₀*H.R)) ∈ H.F := by
  obtain ⟨_,⟨X,hx,rfl⟩,he⟩ := H.M₀_in
  obtain ⟨r,t,hh⟩ := H.affine ((perp_line _ _).mp hx) he
  have h0 : H.Z₀ * H.R = words c s X :=
    scale_inj H.live ((H.unwrap _ _).trans he.symm)
  rw [h0,H.δ.words_arr H.moving.fixed_c,H.δ.words_arr H.moving.fixed_c]
  exact ⟨r,t,_,hh,by rw [map_sub,map_add,map_smul,map_smul]⟩

variable {g : Fin 4} {A : Space K s}

theorem mark_ratios (hi : i ∈ H.mark g) (hu : u ∈ H.axis) (hu' : u i ≠ 0) (hv : v ∈ H.axis) :
    ∃ r : K, ∀ j ∈ H.mark g, v j = r * u j := by
  refine ⟨v i / u i,fun j hj => ?_⟩
  obtain ⟨d,hd⟩ := (H.reach hi.1).shared (fun h => H.matched_H hi hj ⟨H.reach hi.1,h⟩)
  rw [hd v hv,hd u hu,mul_left_comm,div_mul_cancel₀ _ hu']

theorem label_ratios (hi : i ∈ H.mark g) (hu : u ∈ H.C) (hu' : u i ≠ 0) (hv : v ∈ H.C) :
    ∃ r : K, ∀ j ∈ H.mark g, v j = r * u j := by
  refine ⟨v i / u i,fun j hj => ?_⟩
  obtain ⟨d,hd⟩ := (show Hit H.C i from hi.1).shared (fun h => H.matched hi hj ⟨hi.1,h⟩)
  rw [hd v hv,hd u hu,mul_left_comm,div_mul_cancel₀ _ hu']

theorem raw_ratios (hi : i ∈ H.mark g) (hu : u ∈ H.F) (hu' : u i ≠ 0) (hv : v ∈ H.F) :
    ∃ r : K, ∀ j ∈ H.mark g, v j = r * u j := by
  obtain ⟨r,hr⟩ := H.label_ratios hi (H.F_scaled hu) (mul_ne_zero (H.live _) hu') (H.F_scaled hv)
  refine ⟨r,fun j hj => mul_left_cancel₀ (H.live j) ?_⟩
  simpa only [Pi.mul_apply,mul_left_comm] using hr j hj

theorem normalized_le (hi : i ∈ H.mark g) (hu : u ∈ H.axis) (hu' : u i ≠ 0)
    (h₁ : ∃ w ∈ A, ∀ j ∈ H.mark g, (H.Z₀ * (H.τ * u)) j * (H.τ * u) j = w j)
    (h₂ : ∃ w ∈ A, ∀ j ∈ H.mark g, (H.Z₀ * (H.τ * u)) j * H.R j = w j)
    (h₃ : ∃ w ∈ A, ∀ j ∈ H.mark g, H.δ.word H.Z₀ j * H.R j * (H.τ * u) j = w j)
    (h₄ : ∃ w ∈ A, ∀ j ∈ H.mark g, H.δ.word H.Z₁ j * H.R j * (H.τ * u) j = w j) :
    H.scores.map (retain K (H.mark g)) ≤ A.map (retain K (H.mark g)) := by
  let T := H.mark g
  let B := (A.map (retain K T)).comap (retain K T)
  have he (x : s → K) : x ∈ B ↔ ∃ w ∈ A, ∀ j ∈ H.mark g, x j = w j :=
    ⟨fun ⟨w,hw,h⟩ => ⟨_,hw,agree_iff.mp h.symm⟩,fun ⟨w,hw,h⟩ => ⟨w,hw,(agree_iff.mpr h).symm⟩⟩
  have hc : H.AC ≤ B := by
    refine cross_le.mpr ?_
    intro x hx y hy
    obtain ⟨r,v,w,rfl⟩ := H.repr hx
    obtain ⟨l,hl⟩ := H.mark_ratios hi hu hu' H.hl
    obtain ⟨n,hn⟩ := H.mark_ratios hi hu hu' H.hn
    obtain ⟨d,hd⟩ := H.label_ratios hi (show H.z * u ∈ H.C from hu.2)
      (mul_ne_zero (H.z_live hi.1) hu') hy
    obtain ⟨e,he',hh⟩ := h₁
    obtain ⟨f,hf,hf'⟩ := h₂
    refine (he _).mpr ⟨_,add_mem (smul_mem _ (d*r) hf) (smul_mem _ (d*(v*l+w*n)) he'),?_⟩
    intro j hj
    simp only [Pi.mul_apply,hd _ hj,Pi.add_apply,Pi.smul_apply,← hh _ hj,← hf' _ hj]
    simp only [Pi.mul_apply,smul_eq_mul,hl _ hj,hn _ hj,Z₀,Moving.scalar,
      Pi.inv_apply]
    field_simp [H.live j]
    ring
  have hw (z : s → K)
      (hz : ∃ w ∈ A, ∀ j ∈ H.mark g, H.δ.word (H.moving.scalar z) j * H.R j * (H.τ*u) j = w j) :
      action H.axis (H.moving.diff z * H.r) ≤ B := by
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨r,hr⟩ := H.mark_ratios hi hu hu' hv
    obtain ⟨w,hw,hh⟩ := hz
    refine (he _).mpr ⟨r • w,smul_mem _ _ hw,fun j hj => ?_⟩
    change H.moving.diff z j * H.r j * v j = r * w j
    rw [hr _ hj,← hh _ hj]
    simp only [Moving.diff,R,Pi.mul_apply]
    ring
  have hl := H.scores_le.trans (sup_le (sup_le hc (hw _ h₃)) (hw _ h₄))
  exact Submodule.map_le_iff_le_comap.mpr hl

theorem normalized (hi : i ∈ H.mark g) (hu : u ∈ H.axis) (hu' : u i ≠ 0)
    (h₁ : ∃ w ∈ A, ∀ j ∈ H.mark g, (H.Z₀ * (H.τ * u)) j * (H.τ * u) j = w j)
    (h₂ : ∃ w ∈ A, ∀ j ∈ H.mark g, (H.Z₀ * (H.τ * u)) j * H.R j = w j)
    (h₃ : ∃ w ∈ A, ∀ j ∈ H.mark g, H.δ.word H.Z₀ j * H.R j * (H.τ * u) j = w j)
    (h₄ : ∃ w ∈ A, ∀ j ∈ H.mark g, H.δ.word H.Z₁ j * H.R j * (H.τ * u) j = w j) :
    H.rankG g ≤ finrank K A :=
  (finrank_mono (H.normalized_le hi hu hu' h₁ h₂ h₃ h₄)).trans (cost_bound _ _)

theorem shifted : H.Z₁ * H.R = H.Z₀ * H.L₀ := by
  apply scale_inj H.live
  exact (H.unwrap H.r H.t).trans (H.common.symm.trans (H.unwrap H.l H.z).symm)

theorem no_values (h : H.mark g = ∅) : H.rankG g = 0 := by
  refine Nat.eq_zero_of_le_zero ((cost_pull (B := ⊥) ?_).trans (by rw [finrank_bot]))
  exact fun _ _ => ⟨0,zero_mem _,by simp [h]⟩

theorem narrow (h : cost H.U (H.mark g) ≤ 1) : H.rankG g ≤ 1 := by
  rcases (H.mark g).eq_empty_or_nonempty with h0|⟨i,hi⟩
  · rw [H.no_values h0];decide
  obtain ⟨u,hu,hu'⟩ := H.reach hi.1
  let L := H.τ * u
  let f := H.Z₀ * L
  have hf : f ∈ H.F := H.F_member hu
  have hL : L ∈ H.U := H.U_raw hu.1
  have hl : L i ≠ 0 := mul_ne_zero (H.live i) hu'
  have hz : f i ≠ 0 := left_ne_zero_of_mul (show f i * H.τ i ≠ 0 by
    rw [mul_comm]
    exact (show (H.τ * f) i ≠ 0 by
      change (H.τ * (H.moving.scalar H.z * (H.τ * u))) i ≠ 0
      rw [H.unwrap]
      exact mul_ne_zero (H.z_live hi.1) hu'))
  obtain ⟨v,hv⟩ := cost_one h hL hi hl (H.U_raw H.hr)
  obtain ⟨d,hd⟩ := cost_one h hL hi hl (H.U_rate hu.1)
  obtain ⟨e,he⟩ := H.raw_ratios hi hf hz (H.F_rate hf)
  have he' (j : s) (hj : j ∈ H.mark g) : H.δ.word H.Z₀ j * L j = (e-d) * f j := by
    have hh := he j hj
    change H.δ.word (H.Z₀ * L) j = e * f j at hh
    rw [H.δ.word_mul,Pi.add_apply,Pi.mul_apply,Pi.mul_apply,hd j hj] at hh
    unfold f L at *
    simp only [Pi.mul_apply] at *
    linear_combination hh
  let S := K ∙ (f * L)
  refine (H.normalized (A := S) hi hu hu' ⟨_,mem_span_singleton_self _,fun _ _ => rfl⟩
    ⟨_,smul_mem _ v (mem_span_singleton_self _),?_⟩
    ⟨_,smul_mem _ ((e-d)*v) (mem_span_singleton_self _),?_⟩ ?_).trans (Twin.one _ _)
  · intro j hj
    change f j * H.R j = v * (f j * L j)
    rw [show H.R j = v * L j from hv j hj,mul_left_comm]
  · intro j hj
    change H.δ.word H.Z₀ j * H.R j * L j = _ * (f j * L j)
    rw [mul_right_comm,he' j hj,show H.R j = v * L j from hv j hj]
    ring
  by_cases hv0 : v = 0
  · refine ⟨0,zero_mem _,fun j hj => ?_⟩
    rw [show H.R j = v * L j from hv j hj,hv0,zero_mul,mul_zero,zero_mul];rfl
  have ht : H.Z₁ * H.R ∈ H.F := H.shifted ▸ H.F_member H.hl
  obtain ⟨r,hr⟩ := H.raw_ratios hi hf hz ht
  obtain ⟨w,hw⟩ := H.raw_ratios hi hf hz (H.F_rate ht)
  obtain ⟨a,ha⟩ := cost_one h (H.U_raw H.hr) hi
    (by rw [hv i hi];exact mul_ne_zero hv0 hl) (H.U_rate H.hr)
  refine ⟨_,smul_mem _ (w-a*r) (mem_span_singleton_self _),fun j hj => ?_⟩
  have hh := hw j hj
  rw [H.δ.word_mul,Pi.add_apply,Pi.mul_apply,Pi.mul_apply,ha j hj,mul_left_comm,
    show H.Z₁ j * (H.τ * H.r) j = r * f j from hr j hj] at hh
  change H.δ.word H.Z₁ j * H.R j * L j = (w-a*r) * (f j * L j)
  linear_combination L j * hh

end Chart

end

namespace Velocity

variable (δ : Velocity K) {a b c d e f g h l r t x y z : K}

/-- A common quadratic differential equation and a common linear second-order
equation force a cubic relation unless the quadratic term vanishes. -/
theorem affine_ratio (hf : f ≠ 0) (hd : δ.d f = g*f)
    (hh : δ.d (δ.d (x*f)) - (e*(x*f)+t*δ.d (x*f)) = h*f) :
    δ.d (δ.d x) = h + (e + t*g - δ.d g - g*g)*x + (t - 2*g)*δ.d x := by
  apply mul_right_cancel₀ hf
  rw [δ.rule x f,hd,map_add,δ.rule,δ.rule x,δ.rule g,hd] at hh
  linear_combination hh

theorem first_order (hl : l ≠ 0) (he : r = x*l) (hx : δ.d l = a*l+b*r)
    (hy : δ.d r = c*l + d*r) : δ.d x = c + (d-a)*x - b*x^2 := by
  apply mul_right_cancel₀ hl
  rw [he,δ.rule,hx,he] at hy
  linear_combination hy

theorem third (hf : δ.d x = c + d*x - b*x^2) (hs : δ.d (δ.d x) = h + e*x + t*δ.d x) :
    2*b^2*x^3 = (h + t*c - δ.d c) + (e + t*d - δ.d d - d*d + 2*b*c)*x +
      (δ.d b + 3*b*d - t*b)*x^2 - d*c := by
  rw [hf] at hs
  rw [map_sub,map_add,δ.rule,δ.rule,pow_two x,δ.rule,hf] at hs
  linear_combination hs

theorem quadratic [CharP K 3] (b c d h e t : K) :
    ∃ r s u : K, ∀ x : K, δ.d x = c + d*x - b*x^2 →
      δ.d (δ.d x) = h + e*x + t*δ.d x → b*x^3 = r + s*x + u*x^2 := by
  by_cases hb : b = 0
  · exact ⟨0,0,0,fun x _ _ => by rw [hb,zero_mul,zero_mul,zero_mul,add_zero,add_zero]⟩
  have ht : (2:K) ≠ 0 := by
    have hh := CharP.cast_eq_zero K 3
    have h3 : (3:K) = 0 := by simpa using hh
    intro h2
    exact one_ne_zero (show (1:K)=0 by linear_combination h3 - h2)
  refine ⟨(h+t*c-δ.d c-d*c)/(2*b),(e+t*d-δ.d d-d*d+2*b*c)/(2*b),
    (δ.d b+3*b*d-t*b)/(2*b),fun x hf hs => ?_⟩
  field_simp
  linear_combination δ.third hf hs

end Velocity

section

variable {a b c : I → M K} {X Y Z : M K}
    {P Q L : Lines K} {S T : Family K} {p q x y z : V K} {s t u : Set I}

open Side
open High

namespace Chart

variable (H : Chart a b c P s p q) {u v d x y z w : s → K} {i j : s}
variable {g : Fin 4} {A : Space K s}

abbrev ratios : s → K := fun i => H.R i / H.L₀ i
abbrev lambda := H.Z₀ * H.L₀

theorem ratio_nonzero (hi : i ∈ H.mark g) (hs : ¬ H.special g) : H.L₀ i ≠ 0 :=
  mul_ne_zero (H.live i) (H.ordinary hi hs)

theorem lambda_nonzero (hi : i ∈ H.mark g) (hs : ¬ H.special g) : H.lambda i ≠ 0 := by
  refine right_ne_zero_of_mul (show H.τ i * H.lambda i ≠ 0 from ?_)
  rw [← Pi.mul_apply,lambda,L₀,Z₀,H.unwrap]
  exact mul_ne_zero (H.z_live hi.1) (H.ordinary hi hs)

theorem ratio_true (hi : i ∈ H.mark g) (hs : ¬ H.special g) :
    H.R i = H.ratios i * H.L₀ i :=
  (div_mul_cancel₀ _ (H.ratio_nonzero hi hs)).symm

theorem ratio_affine (h : (H.mark g).Nonempty) (hs : ¬H.special g) :
    ∃ r t w : K, ∀ i ∈ H.mark g, H.δ.d (H.δ.d (H.ratios i)) =
      r + t * H.ratios i + w * H.δ.d (H.ratios i) := by
  obtain ⟨j,hj⟩ := h
  have hf : H.lambda ∈ H.F := H.F_member H.hl
  obtain ⟨r,t,he⟩ := H.R_affine
  obtain ⟨e,he'⟩ := H.raw_ratios hj hf (H.lambda_nonzero hj hs) he
  obtain ⟨d,hd⟩ := H.raw_ratios hj hf (H.lambda_nonzero hj hs) (H.F_rate hf)
  refine ⟨e,r+t*d-H.δ.d d-d*d,t-2*d,fun i hi =>
    H.δ.affine_ratio (H.lambda_nonzero hi hs) (hd _ hi) ?_⟩
  have hh : H.ratios i * H.lambda i = (H.Z₀ * H.R) i := by
    change H.ratios i * (H.Z₀ i * H.L₀ i) = H.Z₀ i * H.R i
    rw [H.ratio_true hi hs,mul_left_comm]
  rw [hh]
  exact he' i hi

theorem short_rays (hi : i ∈ H.mark g) (hs : ¬H.special g)
    (h : ∃ t : K, ∀ j ∈ H.mark g, H.R j = t * H.L₀ j) : H.rankG g ≤ 3 := by
  obtain ⟨t,ht⟩ := h
  let e := H.lambda * H.L₀
  let f := H.δ.word H.Z₀ * H.R * H.L₀
  let w := H.δ.word H.Z₁ * H.R * H.L₀
  let A := K ∙ e ⊔ K ∙ f ⊔ K ∙ w
  have hA : finrank K A ≤ 3 := by
    have := dim_join (K ∙ e ⊔ K ∙ f) (K ∙ w)
    have := dim_join (K ∙ e) (K ∙ f)
    have := Twin.one K e
    have := Twin.one K f
    have := Twin.one K w
    unfold A
    omega
  have he : e ∈ A := mem_sup_left (mem_sup_left (mem_span_singleton_self _))
  have hf : f ∈ A := mem_sup_left (mem_sup_right (mem_span_singleton_self _))
  have hw : w ∈ A := mem_sup_right (mem_span_singleton_self _)
  refine (H.normalized hi H.hl (H.ordinary hi hs) ⟨_,he,fun _ _ => rfl⟩
    ⟨_,smul_mem _ t he,fun j hj => ?_⟩ ⟨_,hf,fun _ _ => rfl⟩ ⟨_,hw,fun _ _ => rfl⟩).trans hA
  change H.lambda j * H.R j = t * (H.lambda j * H.L₀ j)
  rw [ht j hj,mul_left_comm]

theorem left_value (hi : i ∈ H.mark g) (hs : ¬ H.special g) {v d e : K}
    (hd : H.δ.word H.L₀ i = v * H.L₀ i + d * H.R i) (he : H.δ.word H.lambda i = e * H.lambda i) :
    H.δ.word H.Z₀ i * H.R i * H.L₀ i * H.ratios i =
      H.lambda i * H.L₀ i * ((e-v) * H.ratios i^2 - d * H.ratios i^3) := by
  change H.δ.word (H.Z₀ * H.L₀) i = e * H.lambda i at he
  rw [H.δ.word_mul,Pi.add_apply,Pi.mul_apply,Pi.mul_apply,hd,H.ratio_true hi hs] at he
  rw [H.ratio_true hi hs]
  rw [show H.lambda i = H.Z₀ i * H.L₀ i from rfl] at he ⊢
  linear_combination H.ratios i^2 * H.L₀ i * he

theorem right_value (hi : i ∈ H.mark g) (hs : ¬ H.special g) {v d e : K}
    (hd : H.δ.word H.R i = v * H.L₀ i + d * H.R i) (he : H.δ.word H.lambda i = e * H.lambda i) :
    H.δ.word H.Z₁ i * H.R i * H.L₀ i * H.ratios i =
      H.lambda i * H.L₀ i * ((e-d) * H.ratios i - v) := by
  have ht : H.lambda i = H.Z₁ i * H.R i := congrFun H.shifted.symm _
  change H.δ.word (H.Z₀ * H.L₀) i = e * H.lambda i at he
  rw [← H.shifted,H.δ.word_mul,Pi.add_apply,Pi.mul_apply,Pi.mul_apply,hd,ht,H.ratio_true hi hs] at he
  rw [ht,H.ratio_true hi hs]
  linear_combination H.ratios i * H.L₀ i * he

theorem long_rays [CharP K 3] (h : cost H.U (H.mark g) ≤ 2)
    (hi : i ∈ H.mark g) (hs : ¬ H.special g)
    (ht : ¬ ∃ t : K, ∀ j ∈ H.mark g, H.R j = t * H.L₀ j) :
    ∃ B : Space K s, finrank K B ≤ 3 ∧ H.ratios⁻¹ * (H.lambda * H.L₀) ∈ B ∧
      H.scores.map (retain K (H.mark g)) ≤ B.map (retain K (H.mark g)) := by
  have hL : H.L₀ ∈ H.U := H.U_raw H.l_in
  have hR : H.R ∈ H.U := H.U_raw H.hr
  have hh {z : s → K} (hz : z ∈ H.U) := cost_two h hL hR hi (H.ratio_nonzero hi hs) ht hz
  obtain ⟨u,v,hl⟩ := hh (H.U_rate H.l_in)
  obtain ⟨w,d,hr⟩ := hh (H.U_rate H.hr)
  have hf : H.lambda ∈ H.F := H.F_member H.hl
  obtain ⟨e,he⟩ := H.raw_ratios hi hf (H.lambda_nonzero hi hs) (H.F_rate hf)
  obtain ⟨a,b,c,hf'⟩ := H.ratio_affine ⟨i,hi⟩ hs
  obtain ⟨r,t,l,hq⟩ := H.δ.quadratic v w (d-u) a b c
  have he' (j : s) (hj : j ∈ H.mark g) :
      v * H.ratios j ^ 3 = r + t * H.ratios j + l * H.ratios j^2 :=
    hq _ (H.δ.first_order (H.ratio_nonzero hj hs) (H.ratio_true hj hs) (hl _ hj) (hr _ hj)) (hf' _ hj)
  let y := H.lambda * H.L₀
  let x := y * H.ratios
  let z := H.ratios⁻¹ * y
  let A := K ∙ x ⊔ K ∙ y ⊔ K ∙ z
  have hx : x ∈ A := mem_sup_left (mem_sup_left (mem_span_singleton_self _))
  have hy : y ∈ A := mem_sup_left (mem_sup_right (mem_span_singleton_self _))
  have hz : z ∈ A := mem_sup_right (mem_span_singleton_self _)
  have hA : finrank K A ≤ 3 := by
    have := dim_join (K ∙ x ⊔ K ∙ y) (K ∙ z)
    have := dim_join (K ∙ x) (K ∙ y)
    have := Twin.one K x
    have := Twin.one K y
    have := Twin.one K z
    unfold A
    omega
  have hz' (j : s) (hj : j ∈ H.mark g) : H.ratios j ≠ 0 :=
    left_ne_zero_of_mul (show H.ratios j * H.L₀ j ≠ 0 by
      rw [← H.ratio_true hj hs]
      exact mul_ne_zero (H.live j) (H.ordinary_values hj hs).2)
  have hz'' (j : s) (hj : j ∈ H.mark g) : z j * H.ratios j = y j := by
    change ((H.ratios j)⁻¹ * y j) * H.ratios j = y j
    rw [mul_right_comm,inv_mul_cancel₀ (hz' _ hj),one_mul]
  refine ⟨A,hA,hz,H.normalized_le hi H.hl (H.ordinary hi hs) ⟨_,hy,fun _ _ => rfl⟩
    ⟨_,hx,fun j hj => ?_⟩
    ⟨_,sub_mem (sub_mem (smul_mem _ (e-u-l) hx) (smul_mem _ t hy)) (smul_mem _ r hz),
      fun j hj => ?_⟩
    ⟨_,sub_mem (smul_mem _ (e-d) hy) (smul_mem _ w hz),fun j hj => ?_⟩⟩
  · change H.lambda j * H.R j = H.lambda j * H.L₀ j * H.ratios j
    rw [H.ratio_true hj hs];ring
  · apply mul_right_cancel₀ (hz' _ hj)
    change H.δ.word H.Z₀ j * H.R j * H.L₀ j * H.ratios j =
      ((e-u-l) * x j - t * y j - r * z j) * H.ratios j
    rw [H.left_value hj hs (hl _ hj) (he _ hj),he' _ hj,sub_mul _ (r * z j),mul_assoc r,hz'' _ hj]
    change y j * _ = _;unfold x;rw [Pi.mul_apply];ring
  apply mul_right_cancel₀ (hz' _ hj)
  change H.δ.word H.Z₁ j * H.R j * H.L₀ j * H.ratios j =
    ((e-d) * y j - w * z j) * H.ratios j
  rw [H.right_value hj hs (hr _ hj) (he _ hj),sub_mul _ (w * z j),mul_assoc w,hz'' _ hj]
  change y j * _ = _
  ring

theorem cap_two [CharP K 3] (h : cost H.U (H.mark g) ≤ 2) : H.rankG g ≤ 3 := by
  by_cases hs : H.special g
  · exact H.cap_special hs
  obtain ⟨i,hi⟩ : (H.mark g).Nonempty := by
    by_contra ht
    exact hs (fun j hj => False.elim (ht ⟨j,hj⟩))
  by_cases ht : ∃ t : K, ∀ j ∈ H.mark g, H.R j = t * H.L₀ j
  · exact H.short_rays hi hs ht
  obtain ⟨B,hB,_,hh⟩ := H.long_rays h hi hs ht
  exact (finrank_mono hh).trans ((cost_bound _ _).trans hB)

end Chart

end

variable {S T E : Set I}

omit [Fintype I] in
theorem discard : x ∈ (retain K T).ker ↔ ∀ i ∈ T, x i = 0 := by
  rw [LinearMap.mem_ker,← map_zero (retain K T),agree_iff]
  rfl

theorem cost_pos (hi : i ∈ T) (h : Hit A i) : 1 ≤ cost A T := by
  by_contra ht
  have he := Submodule.finrank_eq_zero.mp (show cost A T = 0 by omega)
  obtain ⟨x,hx,hx'⟩ := h
  have hh : retain K T x ∈ A.map (retain K T) := ⟨_,hx,rfl⟩
  rw [he] at hh
  exact hx' (discard.mp (LinearMap.mem_ker.mpr ((Submodule.mem_bot _).mp hh)) _ hi)

theorem cost_mono (h : A ≤ B) (T : Set I) : cost A T ≤ cost B T :=
  finrank_mono (Submodule.map_mono h)

theorem cost_pay (A : Space K I) (T : Set I) :
    cost A T + finrank K (A ⊓ (retain K T).ker : Space K I) = finrank K A := dim_map _ _

theorem subcost (A : Space K I) (h : S ⊆ T) : cost A S ≤ cost A T := by
  have he : A ⊓ (retain K T).ker ≤ A ⊓ (retain K S).ker :=
    inf_le_inf le_rfl fun _ hx => discard.mpr fun _ hi => discard.mp hx _ (h hi)
  have := finrank_mono he
  have := cost_pay A T
  have := cost_pay A S
  omega

theorem cost_gap (h : A ≤ B) (T : Set I) :
    cost B T + finrank K A ≤ finrank K B + cost A T := by
  have := finrank_mono (inf_le_inf h (le_refl (retain K T).ker))
  have := cost_pay A T
  have := cost_pay B T
  omega

theorem cost_clear (hw : ∀ x ∈ A, (∀ i ∈ T, x i = 0) → x = 0) :
    cost A T = finrank K A := by
  have he : A ⊓ (retain K T).ker = ⊥ := eq_bot_iff.mpr fun _ hx =>
    (Submodule.mem_bot _).mpr (hw _ hx.1 (discard.mp hx.2))
  have hh := cost_pay A T
  rwa [he,finrank_bot,add_zero] at hh

omit [Fintype I] in
theorem cost_cut (A : Space K I) (h : S ⊆ T) :
    cost (A.map (retain K T)) S = cost A S := by
  apply congrArg (fun T : Space K I => finrank K T)
  rw [← Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  intro x
  exact retained fun i hi => by rw [hold,ite_eq_left (h hi)]

theorem cost_zero (h : ∀ i ∈ T, ¬Hit A i) : cost A T = 0 :=
  Nat.eq_zero_of_le_zero ((cost_pull (B := ⊥) (fun x hx =>
    ⟨0,zero_mem _,fun i hi => by_contra fun hn => h i hi ⟨x,hx,hn⟩⟩)).trans
      (by rw [finrank_bot]))

theorem cost_ignore (A : Space K I) (T : Set I) :
    cost A T = cost A (T ∩ spots A) := by
  refine le_antisymm ?_ (subcost _ Set.inter_subset_left)
  have he : A.map (retain K T) = A.map (retain K (T ∩ spots A)) := by
    have hh (x : I → K) (hx : x ∈ A) :
        retain K T x = retain K (T ∩ spots A) x := by
      funext i
      rw [hold,hold]
      by_cases hi : x i = 0
      · simp [hi]
      simp only [Set.mem_inter_iff,show i ∈ spots A from ⟨_,hx,hi⟩,and_true]
    exact le_antisymm (by rintro _ ⟨x,hx,rfl⟩;exact ⟨_,hx,(hh _ hx).symm⟩)
      (by rintro _ ⟨x,hx,rfl⟩;exact ⟨_,hx,hh _ hx⟩)
  exact (congrArg (fun T : Space K I => finrank K T) he).le

theorem cost_split (A : Space K I) (S T : Set I) :
    cost A (S ∪ T) ≤ cost A S + cost A T := by
  have hh := combined (A := A.map (retain K (S ∪ T))) (S := S) (T := T) (by
    rintro i ⟨_,⟨x,hx,rfl⟩,hn⟩
    exact by_contra fun h => hn ((hold _ _ _).trans (ite_eq_right h)))
  rw [cost_cut _ Set.subset_union_left,cost_cut _ Set.subset_union_right] at hh
  exact hh

theorem cost_no_loss (h : S ⊆ T) (he : cost A T ≤ cost A S)
    (hx : x ∈ A) (hz : ∀ i ∈ S, x i = 0) : ∀ i ∈ T, x i = 0 := by
  have hl : A ⊓ (retain K T).ker ≤ A ⊓ (retain K S).ker :=
    inf_le_inf le_rfl fun _ hx => discard.mpr fun _ hi => discard.mp hx _ (h hi)
  have he' := Submodule.eq_of_le_of_finrank_le hl (by
    have := cost_pay A S
    have := cost_pay A T
    omega)
  exact discard.mp (show x ∈ A ⊓ (retain K T).ker from he'.ge ⟨hx,discard.mpr hz⟩).2

theorem cost_faithful (A : Space K I) (hx : ∀ i ∈ T, x i ≠ 0) :
    cost (action A x) T = cost A T := by
  refine le_antisymm (cost_scale _ _ _) ?_
  have h : A.map (retain K T) ≤ (action (action A x) x⁻¹).map (retain K T) := by
    refine pullback ?_
    intro u hu
    exact ⟨_,⟨_,⟨u,hu,rfl⟩,rfl⟩,fun i hi => (inv_mul_cancel_left₀ (hx i hi) (u i)).symm⟩
  exact (finrank_mono h).trans (cost_scale _ _ _)

theorem cost_cross (A : Space K I) (hx : x ∈ B) (ht : ∀ i ∈ T, x i ≠ 0) :
    cost A T ≤ cost (crossed A B) T := by
  rw [← cost_faithful A ht]
  exact cost_mono (action_sub hx) _

theorem cost_combine (h : S ∪ T ⊆ E) (hw : ∀ x ∈ A, ∃ y ∈ A,
    (∀ i ∈ S, y i = x i) ∧ (∀ i ∈ T, y i = 0)) :
    cost A S + cost A T ≤ cost A E := by
  let L := A.map (retain K E)
  have he : L.map (retain K S) ≤ (L ⊓ (retain K T).ker).map (retain K S) := by
    refine pullback ?_
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,hs,ht⟩ := hw _ hx
    refine ⟨_,⟨⟨y,hy,rfl⟩,discard.mpr ?_⟩,fun i hi => ?_⟩
    · intro i hi
      rw [hold,ite_eq_left (h (Or.inr hi)),ht i hi]
    rw [hold,hold,hs _ hi]
  have hh : cost L S ≤ finrank K (L ⊓ (retain K T).ker : Space K I) :=
    (finrank_mono he).trans (cost_bound _ _)
  have ht := cost_pay L T
  unfold L at hh ht
  rw [cost_cut _ (Set.subset_union_left.trans h)] at hh
  rw [cost_cut _ (Set.subset_union_right.trans h)] at ht
  change _ ≤ finrank K (A.map (retain K E))
  omega

theorem disjoint_cost (h : S ∪ T ⊆ E) (hx : x ∈ B) (hs : ∀ i ∈ S, x i ≠ 0)
    (ht : ∀ i ∈ T, x i = 0) :
    cost A S + cost (crossed A B) T ≤ cost (crossed A B) E := by
  let L := (crossed A B).map (retain K E)
  have he : (action A x).map (retain K S) ≤ (L ⊓ (retain K T).ker).map (retain K S) := by
    refine pullback ?_
    rintro _ ⟨y,hy,rfl⟩
    refine ⟨_,⟨⟨_,action_sub hx ⟨_,hy,rfl⟩,rfl⟩,discard.mpr ?_⟩,fun i hi => ?_⟩
    · intro i hi
      rw [hold,ite_eq_left (h (Or.inr hi))]
      change x i * y i = 0
      rw [ht i hi,zero_mul]
    rw [hold,ite_eq_left (h (Or.inl hi))]
  have hh : cost (action A x) S ≤ finrank K (L ⊓ (retain K T).ker : Space K I) :=
    (finrank_mono he).trans (cost_bound _ _)
  rw [cost_faithful _ hs] at hh
  have hv := cost_pay L T
  unfold L at hh hv
  rw [cost_cut _ (Set.subset_union_right.trans h)] at hv
  change _ ≤ finrank K ((crossed A B).map (retain K E))
  omega

end

end Lemmata.MatmulRank23.Ternary.Splice
