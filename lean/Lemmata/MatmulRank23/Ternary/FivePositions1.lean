module

public import Lemmata.MatmulRank23.Ternary.SupportedDirections3

/-!
# Five remaining positions (1 of 4)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary.Splice

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

open Side

variable {I : Type} [Fintype I] {a b c : I → M F₃} {P Q L : Lines F₃} {X Y Z : M F₃}
    {s t u : Set I} {f x y z v w p q r g h d e : V F₃} {i j k l m n o : I}

namespace FiveLeaves

variable (D : FiveLeaves a b c P s)

theorem hide (hm : D.mark m) (Y : M F₃) :
    ∃ X ∈ hull b D.regular, X *ᵥ D.lead m = 0 ∧ trace (X*Y) = 0 ∧ X ≠ 0 := by
  let L := D.atPoint (D.lead m)
  have hl : 2 ≤ finrank F₃ L := D.two_hidden hm
  have ht := dim_map (pairing Y) L
  have hd := (L.map (pairing Y)).finrank_le
  rw [finrank_self] at hd
  obtain ⟨X,hX,hX'⟩ := nonzero_of_dim (A := L ⊓ (pairing Y).ker) (by omega)
  exact ⟨X,hX.1.1,hX.1.2,by rw [trace_mul_comm]; exact hX.2,hX'⟩

end FiveLeaves

namespace Ribbon

variable (D : Ribbon a b c P s f)

theorem reduce_ridge (hi : i ∈ D.circuit) (hX : X ∈ D.host)
    (h : ∀ k ∈ D.ridge, ∀ Y, D.pair i k Y → trace (X*Y) = 0) : X ∈ hull b D.spare := by
  let t := D.regular \ {i}
  obtain ⟨w,rfl⟩ := (sum_image _ _).ge (D.lump hi hX)
  rw [Fintype.linearCombination_apply]
  apply sum_mem
  intro k _
  have hk : k.val ∈ t := k.property
  by_cases hk' : k.val ∈ labels c P s
  swap
  · exact smul_mem _ _ (mem_hull b (show k.val ∈ D.spare from ⟨hk.1,hk'⟩))
  obtain ⟨Y,hy,hh⟩ := D.sector hi hk.1 hk.2
  have he := h _ ⟨hk.1,hk'⟩ _ ⟨hi,hk.1,hk.2,hy,hh⟩
  rw [Fintype.linearCombination_apply,sum_mul,trace_sum] at he
  have he' : (∑ j : t, trace (w j • onSet b t j * Y)) = 0 := by
    refine Eq.trans ?_ he
    exact sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)
  rw [sum_eq_single k (fun j _ hj => by
      rw [smul_mul_assoc,trace_smul,show trace (onSet b t j * Y) = 0 from
        hh _ j.property.1 (fun e => hj (Subtype.ext e)) j.property.2,smul_zero])
      (fun he => (he (mem_univ k)).elim),smul_mul_assoc,trace_smul] at he'
  rw [(smul_eq_zero_iff_left hy).mp he',zero_smul]
  exact zero_mem _

theorem visibility (hm : D.usable m) (hi : i ∈ D.circuit)
    (hX : X ∈ D.host) (hz : X *ᵥ D.lead m = 0) (hn : X ≠ 0) :
    ∃ k ∈ D.ridge, ∃ Y, D.pair i k Y ∧ trace (X*Y) ≠ 0 := by
  by_contra! h
  exact hn (hm.2 _ (D.reduce_ridge hi hX fun k hk Y hh => h _ hk _ hh) hz)

theorem at_one (hk : k ∈ D.single) (h : D.pair i k Y) : trace (b i*Y) = 0 := by
  by_contra hz
  have hh : b k ∉ hull b (D.regular \ {k}) := fun he => hk.2 ⟨hk.1,he⟩
  obtain ⟨Z,hZ,hz'⟩ := separator hh
  let r := trace (b k * Y) / trace (b k * Z)
  have he (o : I) (ho : o ∈ D.regular) (hne : o ≠ k) :
      trace (b o * (Y - r • Z)) = trace (b o * Y) := by
    rw [Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,mem_perp_hull.mp hZ _ ⟨ho,hne⟩,
      smul_zero,sub_zero]
  refine (D.other h.1.1 (Y := Y - r • Z) (by rwa [he i h.1.1 h.2.2.1.symm]) ?_).2 h.1
  intro o ho hne
  by_cases h' : o = k
  · rw [h',Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,smul_eq_mul,div_mul_cancel₀ _ hz',sub_self]
  rw [he _ ho h']
  exact h.2.2.2.2 _ ho h' hne

end Ribbon

/-- A usable mark in the image plane of every labelled regular input. -/
structure CommonPoint (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃) (m : I) : Prop
    extends Ribbon a b c P s f where
  use_mark : toRibbon.toFiveLeaves.usable m
  in_each : ∀ i ∈ toRibbon.toFiveLeaves.ridge, toRibbon.toFiveLeaves.lead m ∈ toRibbon.toFiveLeaves.source i

namespace Ribbon

variable (D : Ribbon a b c P s f)

abbrev residue (D : Ribbon a b c P s f) (X : M F₃) (F : M F₃ →ₗ[F₃] V F₃) (i : I) (v : V F₃) :=
  c i *ᵥ X *ᵥ a i *ᵥ v - F (D.transit f i v)

variable {F : M F₃ →ₗ[F₃] V F₃}

theorem resolve (h : D.pair i k Y) (hv : v ∈ P) (hF : D.Aligned f X F) :
    trace (b k*Y) • D.residue X F k v + trace (b i*Y) • D.residue X F i v = trace (X*Y) • v := by
  rw [← D.aligned_sum D.hf hv hF Y,D.two_sum _ h]

theorem residue_linear (h₁ : D.residue X F i v = 0) (h₂ : D.residue X F i w = 0)
    (hv : v ∈ P) (hw : w ∈ P) (ha : Apart F₃ v w) (hu : x ∈ P) :
    D.residue X F i x = 0 := by
  obtain ⟨r,t,he⟩ := ha.expand D.plane hv hw hu
  rw [residue,FiveLeaves.transit,he,mulVec_add,mulVec_smul,mulVec_smul,dy,
    add_vecMulVec,smul_vecMulVec,smul_vecMulVec,map_add,map_smul,map_smul]
  simp only [mulVec_add,mulVec_smul]
  unfold residue FiveLeaves.transit dy at h₁ h₂
  rw [sub_eq_zero.mp h₁,sub_eq_zero.mp h₂,sub_self]

theorem source_preimage (hp : p ∈ D.source i) (hp0 : p ≠ 0) :
    ∃ v ∈ P, v ≠ 0 ∧ a i *ᵥ v = p := by
  obtain ⟨v,hv,rfl⟩ := hp
  exact ⟨v,hv,fun h => hp0 (by rw [h,LinearMap.map_zero]),rfl⟩

end Ribbon

namespace CommonPoint

variable (D : CommonPoint a b c P s f m)
include D

abbrev pt (D : CommonPoint a b c P s f m) := D.lead m

theorem pt_ne : D.pt ≠ 0 := (D.point D.use_mark.1.1.1.1).2

theorem preimage (hi : i ∈ D.ridge) : ∃ v ∈ P, v ≠ 0 ∧ a i *ᵥ v = D.pt :=
  D.source_preimage (D.in_each _ hi) D.pt_ne

theorem pair_witness (hi : i ∈ D.circuit) :
    ∃ X ∈ D.host, X *ᵥ D.pt = 0 ∧ ∃ k ∈ D.ridge, ∃ Y, D.pair i k Y ∧ trace (X*Y) ≠ 0 := by
  obtain ⟨X,hX,hx,_,hne⟩ := D.hide D.use_mark.1 0
  exact ⟨X,hX,hx,D.visibility D.use_mark hi hX hx hne⟩

theorem basis_zero (h : D.label i ∉ F₃ ∙ D.label m) {F : M F₃ →ₗ[F₃] V F₃}
    (hi : i ∈ s) (hF : D.Aligned f X F) (hz : X *ᵥ D.pt = 0) (he : F (dy D.pt (D.label i)) = 0)
    (hk : k ∈ s) : F (dy D.pt (D.label k)) = 0 := by
  have hm := D.use_mark.1.1
  have hv : F (dy D.pt (D.label m)) = 0 := by
    change F (D.joint f m) = 0
    rw [hF m hm.1,FiveLeaves.response,hz,mulVec_zero]
  have ha : Apart F₃ (D.label m) (D.label i) := ⟨(D.flag_live D.hf hm.1.1).mpr hm.2,h⟩
  obtain ⟨r,t,hr⟩ := ha.expand (D.full_flag D.hf) (D.tag_space hm.1.1) (D.tag_space hi) (D.tag_space hk)
  rw [hr,dy,vecMulVec_add,vecMulVec_smul,vecMulVec_smul,map_add,map_smul,map_smul]
  change r • F (dy D.pt (D.label m)) + t • F (dy D.pt (D.label i)) = 0
  rw [hv,he,smul_zero,smul_zero,zero_add]

theorem align_zero (he : D.pt ∉ D.channel (D.label i)) (hi : i ∈ s)
    (hX : X ∈ D.host) (hz : X *ᵥ D.pt = 0) :
    ∃ F, D.Aligned f X F ∧ ∀ k ∈ s, F (dy D.pt (D.label k)) = 0 := by
  let J := dy D.pt (D.label i)
  obtain ⟨Z,hZ,ht⟩ := separator (show J ∉ D.network from fun h => he (D.via.mpr h))
  obtain ⟨F,hF⟩ := D.interpolate D.hf hX
  let G := F.comp (along J Z)
  have hG : D.Aligned f X G := by
    intro k hk
    rw [show G (D.joint f k) = F (along J Z (D.joint f k)) from rfl,
      along_fixed hZ (mem_hull (D.joint f) hk),hF _ hk]
  have hs : D.label i ∉ F₃ ∙ D.label m := by
    intro h
    obtain ⟨r,hr⟩ := mem_span_singleton.mp h
    apply he
    rw [D.via,← hr,dy,vecMulVec_smul]
    exact smul_mem D.network _ (mem_hull (D.joint f) D.use_mark.1.1.1)
  exact ⟨G,hG,fun _ hk => D.basis_zero hs hi hG hz (by
    change F (along J Z J) = 0
    rw [along_self ht,map_zero]) hk⟩

theorem residue_kill {F : M F₃ →ₗ[F₃] V F₃} (hz : X *ᵥ D.pt = 0)
    (hF : ∀ k ∈ s, F (dy D.pt (D.label k)) = 0) (hi : i ∈ s)
    (hv : a i *ᵥ v = D.pt) :
    D.residue X F i v = 0 := by
  rw [Ribbon.residue,FiveLeaves.transit,hv,hz,mulVec_zero,hF _ hi,sub_self]

theorem gap (hr : i ∈ D.ridge) : D.pt ∈ D.channel (D.label i) := by
  by_contra he
  obtain ⟨j,hj⟩ := D.present
  obtain ⟨X,hX,hx,k,hk,Y,hY,hne⟩ := D.pair_witness hj
  obtain ⟨F,hF,hF'⟩ := D.align_zero he hr.1.1 hX hx
  obtain ⟨v,hv,hv0,hv'⟩ := D.preimage (D.circuit_ridge hj)
  obtain ⟨w,hw,hw0,hw'⟩ := D.preimage hk
  have ha : Apart F₃ v w := by
    refine ⟨hv0,fun h => ?_⟩
    obtain ⟨t,ht⟩ := mem_span_singleton.mp h
    have hu := D.resolve hY hw hF
    have hv'' : D.residue X F j w = 0 := by
      rw [Ribbon.residue,FiveLeaves.transit,← ht,mulVec_smul,hv',mulVec_smul,hx,
        smul_zero,mulVec_zero,dy,smul_vecMulVec,map_smul,hF' _ hj.1.1,smul_zero,sub_self]
    rw [D.residue_kill hx hF' hk.1.1 hw',hv'',smul_zero,smul_zero,zero_add] at hu
    exact smul_ne_zero hne hw0 hu.symm
  have hjY : trace (b j * Y) ≠ 0 := by
    intro h
    have hu := D.resolve hY hw hF
    rw [D.residue_kill hx hF' hk.1.1 hw',h,smul_zero,zero_smul,zero_add] at hu
    exact smul_ne_zero hne hw0 hu.symm
  obtain ⟨U,hU,hu,huy,hune⟩ := D.hide D.use_mark.1 Y
  obtain ⟨G,hG,hG'⟩ := D.align_zero he hr.1.1 hU hu
  have hz := D.resolve hY hw hG
  rw [D.residue_kill hu hG' hk.1.1 hw',smul_zero,zero_add,huy,zero_smul] at hz
  have hjw := (smul_eq_zero_iff_right hjY).mp hz
  obtain ⟨l,hl,Z,hZ,ht⟩ := D.visibility D.use_mark hj hU hu hune
  obtain ⟨d,hd,hd0,hd'⟩ := D.preimage hl
  have hh := D.resolve hZ hd hG
  rw [D.residue_kill hu hG' hl.1.1 hd',
    D.residue_linear (D.residue_kill hu hG' hj.1.1 hv') hjw hv hw ha hd,
    smul_zero,smul_zero,zero_add] at hh
  exact smul_ne_zero ht hd0 hh.symm

theorem one_ray (hi : i ∈ D.circuit) (h : D.pair i k Y) (hk : k ∈ D.circuit)
    (hv : v ∈ P) (hv' : a i *ᵥ v = D.pt) : a k *ᵥ v ∈ F₃ ∙ D.pt := by
  have hh := D.closed hv Y
  rw [Ribbon.stack_eq,D.two_sum _ h,show D.transit f i v = dy D.pt (D.label i) from
    by rw [FiveLeaves.transit,hv']] at hh
  have he : D.transit f k v ∈ D.network :=
    (D.network.smul_mem_iff h.2.2.2.1).mp
      ((Submodule.add_mem_iff_left _ (smul_mem _ _ (D.via.mp (D.gap (D.circuit_ridge hi))))).mp hh)
  exact Twin.line_of_mem (D.narrow hk) (D.gap (D.circuit_ridge hk)) D.pt_ne (D.via.mpr he)

theorem needle (hi : i ∈ D.circuit) (h : D.pair i k Y) (hk : k ∈ D.ridge) :
    ∃ r ∈ (hull c s).map (scan f), ∃ w ∈ P, w ≠ 0 ∧
      ∀ X : M F₃, X *ᵥ D.pt = 0 → ∀ F, D.Aligned f X F →
        - F (dy D.pt r) = trace (X*Y) • w := by
  by_cases hh : k ∈ D.circuit
  · obtain ⟨v,hv,hv0,hv'⟩ := D.preimage (D.circuit_ridge hi)
    obtain ⟨t,ht⟩ := mem_span_singleton.mp (D.one_ray hi h hh hv hv')
    refine ⟨trace (b k*Y) • t • D.label k + trace (b i*Y) • D.label i,
      add_mem (smul_mem _ _ (smul_mem _ _ (D.tag_space hk.1.1))) (smul_mem _ _ (D.tag_space hi.1.1)),
      v,hv,hv0,fun X hz F hF => ?_⟩
    rw [← D.resolve h hv hF]
    simp only [Ribbon.residue,FiveLeaves.transit,hv',← ht,mulVec_smul,hz,smul_zero,
      mulVec_zero,zero_sub,smul_neg,dy,smul_vecMulVec,vecMulVec_add,vecMulVec_smul,
      map_smul,map_add,neg_add]
  obtain ⟨w,hw,hw0,hw'⟩ := D.preimage hk
  refine ⟨trace (b k*Y) • D.label k,smul_mem _ _ (D.tag_space hk.1.1),w,hw,hw0,fun X hz F hF => ?_⟩
  rw [← D.resolve h hw hF,D.at_one ⟨hk.1,hh⟩ h,zero_smul,add_zero,Ribbon.residue,
    FiveLeaves.transit,hw',hz,mulVec_zero,zero_sub,smul_neg,dy,vecMulVec_smul,map_smul]

theorem impossible : False := by
  obtain ⟨i,hi⟩ := D.present
  obtain ⟨X,hX,hx,k,hk,Y,hY,hne⟩ := D.pair_witness hi
  obtain ⟨r,hr,v,hv,hv0,h⟩ := D.needle hi hY hk
  obtain ⟨F,hF⟩ := D.interpolate D.hf hX
  have hm := D.use_mark.1.1
  have hp (U : M F₃) (hu : U *ᵥ D.pt = 0) (G : M F₃ →ₗ[F₃] V F₃)
      (hG : D.Aligned f U G) : G (dy D.pt (D.label m)) = 0 := by
    change G (D.joint f m) = 0
    rw [hG _ hm.1,FiveLeaves.response,hu,mulVec_zero]
  have ha : Apart F₃ (D.label m) r := by
    refine ⟨(D.flag_live D.hf hm.1.1).mpr hm.2,fun hh => ?_⟩
    obtain ⟨d,hd⟩ := mem_span_singleton.mp hh
    have hu := h X hx F hF
    rw [← hd,dy,vecMulVec_smul,map_smul,hp X hx F hF,smul_zero,neg_zero] at hu
    exact smul_ne_zero hne hv0 hu.symm
  obtain ⟨U,hU,hu,huy,hune⟩ := D.hide D.use_mark.1 Y
  obtain ⟨G,hG⟩ := D.interpolate D.hf hU
  have he := h U hu G hG
  rw [huy,zero_smul,neg_eq_zero] at he
  obtain ⟨l,hl,Z,hZ,ht⟩ := D.visibility D.use_mark hi hU hu hune
  obtain ⟨q,hq,w,_,hw0,h'⟩ := D.needle hi hZ hl
  obtain ⟨d,e,hd⟩ := ha.expand (D.full_flag D.hf) (D.tag_space hm.1.1) hr hq
  have hs := h' U hu G hG
  rw [hd,dy,vecMulVec_add,vecMulVec_smul,vecMulVec_smul,map_add,map_smul,map_smul,
    hp U hu G hG,he,smul_zero,smul_zero,zero_add,neg_zero] at hs
  exact smul_ne_zero ht hw0 hs.symm

end CommonPoint

namespace Ribbon

variable (D : Ribbon a b c P s f)

theorem escapes (hm : D.usable m) : ∃ k ∈ D.ridge, D.lead m ∉ D.source k := by
  by_contra! h
  exact CommonPoint.impossible (show CommonPoint a b c P s f m from ⟨D,hm,h⟩)

/-- The active circuit uses more than one projective label. -/
def mixed (D : Ribbon a b c P s f) : Prop :=
  ∃ i ∈ D.circuit, ∃ k ∈ D.circuit, D.label k ∉ F₃ ∙ D.label i

theorem contrast (h : D.mixed) (hk : k ∈ D.ridge) :
    ∃ i ∈ D.circuit, D.label k ∉ F₃ ∙ D.label i := by
  obtain ⟨i,hi,j,hj,h⟩ := h
  by_cases hh : D.label k ∈ F₃ ∙ D.label j
  · exact ⟨_,hi,fun hh' => h (mem_span_singleton_trans (Twin.other_eq (D.tag hk) hh) hh')⟩
  exact ⟨_,hj,hh⟩

theorem land (hy : D.label i ⬝ᵥ y ≠ 0) (hi : i ∈ D.painted) :
    D.source i ≤ D.network.map (BasisCase.pick y) := by
  rw [D.generated hi.1,span_singleton_le_iff_mem]
  apply ((D.network.map (BasisCase.pick y)).smul_mem_iff hy).mp
  exact ⟨_,mem_hull (D.joint f) hi.1,dy_project _ _ _⟩

theorem cover_level (h : ∀ i ∈ D.painted, D.label i ⬝ᵥ y ≠ 0 → D.lead i ∈ Q) :
    D.network.map (BasisCase.pick y) ≤ Q := by
  rw [map_le_iff_le_comap]
  refine D.in_network (fun i hi => ?_)
  change dy (D.lead i) (D.label i) *ᵥ y ∈ Q
  rw [dy_project]
  by_cases he : D.label i ⬝ᵥ y = 0
  · rw [he,zero_smul];exact zero_mem _
  exact smul_mem _ _ (h _ hi he)

theorem spread_marks (h : D.mixed) (hQ : finrank F₃ Q ≤ 2) :
    ∃ m ∈ D.painted, D.lead m ∉ Q := by
  by_contra! hh
  obtain ⟨m,hm⟩ := D.select_mark
  obtain ⟨k,hk,hk'⟩ := D.escapes hm
  obtain ⟨i,hi,hu⟩ := D.contrast h hk
  obtain ⟨y,hy,hy'⟩ := dual hu
  have he := (D.projects hi hk hy hy').trans (D.cover_level (y := y) fun i hi _ => hh i hi)
  exact hk' ((Submodule.eq_of_le_of_finrank_le he (hQ.trans (D.source_dim hk.1).ge)).ge
    (hh m hm.1.1))

theorem breadth_three (h : D.mixed) : (D.rays D.painted).ncard = 3 := by
  refine D.breadth.resolve_left fun hh => ?_
  obtain ⟨L,Q,_,he⟩ := Set.ncard_eq_two.mp hh
  obtain ⟨i,hi,rfl⟩ := he.ge (Set.mem_insert _ _)
  obtain ⟨k,hk,rfl⟩ := he.ge (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hl := dim_join (D.source i) (D.source k)
  rw [D.one_source hi.1,D.one_source hk.1] at hl
  obtain ⟨m,hm,hu⟩ := D.spread_marks h hl
  have hr : D.source m = D.source i ∨ D.source m = D.source k := he.le ⟨_,hm,rfl⟩
  rcases hr with hr|hr
  · exact hu (mem_sup_left (hr.le (D.point hm.1.1).1))
  exact hu (mem_sup_right (hr.le (D.point hm.1.1).1))

theorem rainbow (h : D.mixed) (hi : i ∈ D.painted) (hk : k ∈ D.painted)
    (he : D.source i = D.source k) : D.label k ∈ F₃ ∙ D.label i :=
  D.three_uniform (D.breadth_three h) hi hk he

end Ribbon

/-- The three marked column directions, in a chosen order. -/
structure Axes (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃)
    (m n o : I) : Prop extends Ribbon a b c P s f where
  rich : toRibbon.mixed
  hm : m ∈ toRibbon.toFiveLeaves.painted
  hn : n ∈ toRibbon.toFiveLeaves.painted
  ho : o ∈ toRibbon.toFiveLeaves.painted
  all_sources : ∀ i ∈ toRibbon.toFiveLeaves.painted,
    toRibbon.toFiveLeaves.source i = toRibbon.toFiveLeaves.source m ∨
    toRibbon.toFiveLeaves.source i = toRibbon.toFiveLeaves.source n ∨
    toRibbon.toFiveLeaves.source i = toRibbon.toFiveLeaves.source o

namespace Ribbon

theorem axes (D : Ribbon a b c P s f) (h : D.mixed) : ∃ m n o, Axes a b c P s f m n o := by
  obtain ⟨L,Q,R,_,_,_,he⟩ := Set.ncard_eq_three.mp (D.breadth_three h)
  obtain ⟨m,hm,rfl⟩ := he.ge (Set.mem_insert _ _)
  obtain ⟨n,hn,rfl⟩ := he.ge (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  obtain ⟨o,ho,rfl⟩ := he.ge (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  exact ⟨m,n,o,D,h,hm,hn,ho,fun i hi => he.le ⟨i,hi,rfl⟩⟩

end Ribbon

namespace Axes

variable (D : Axes a b c P s f m n o)
include D

theorem swap : Axes a b c P s f n m o :=
  ⟨D.toRibbon,D.rich,D.hn,D.hm,D.ho,fun i hi => by
    rcases D.all_sources i hi with h|h|h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    exact Or.inr (Or.inr h)⟩

theorem cycle : Axes a b c P s f n o m :=
  ⟨D.toRibbon,D.rich,D.hn,D.ho,D.hm,fun i hi => by
    rcases D.all_sources i hi with h|h|h
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
    exact Or.inr (Or.inl h)⟩

theorem mark_ne : D.lead m ≠ 0 := (D.point D.hm.1.1).2
theorem label_ne : D.label m ≠ 0 := (D.flag_live D.hf D.hm.1.1).mpr D.hm.2

theorem independent : D.lead m ∉ D.source n ⊔ D.source o := by
  intro he
  have hl := dim_join (D.source n) (D.source o)
  rw [D.one_source D.hn.1,D.one_source D.ho.1] at hl
  obtain ⟨i,hi,hu⟩ := D.spread_marks D.rich hl
  have hv := (D.point hi.1.1).1
  rcases D.all_sources i hi with h|h|h
  · exact hu ((span_singleton_le_iff_mem _ _).mpr he ((D.generated D.hm.1).le (h.le hv)))
  · exact hu (mem_sup_left (h.le hv))
  exact hu (mem_sup_right (h.le hv))

theorem apart : Apart F₃ (D.lead m) (D.lead n) := by
  refine ⟨D.mark_ne,fun he => D.swap.independent ?_⟩
  exact mem_sup_left ((D.generated D.hm.1).ge he)

theorem span_dim : finrank F₃ (D.source m ⊔ D.source n : Lines F₃) = 2 := by
  rw [D.generated D.hm.1,D.generated D.hn.1]
  exact D.apart.dim

theorem two (hx : x ∈ D.source m ⊔ D.source n) : ∃ r t : F₃, x = r • D.lead m + t • D.lead n :=
  D.apart.expand D.span_dim (mem_sup_left (D.point D.hm.1.1).1) (mem_sup_right (D.point D.hn.1.1).1) hx

theorem nonzero (hX : X ∈ D.host) (hm : X *ᵥ D.lead m = 0)
    (hn : X *ᵥ D.lead n = 0) : X = 0 := by
  by_contra he
  have hL : X ∈ byRows (normal (D.source m ⊔ D.source n)) := by
    rw [← perp_cols,← vanishes,shadow]
    intro x hx
    obtain ⟨r,t,h⟩ := D.two hx
    rw [h,mulVec_add,mulVec_smul,mulVec_smul,hm,hn,smul_zero,smul_zero,zero_add]
  obtain ⟨z,x,hz,hx,rfl⟩ := as_dy (pure_rows (normal_line D.span_dim) le_rfl _ hL he)
  have he (i) (hi : i ∈ D.painted) (hh : x ⬝ᵥ D.lead i ≠ 0) : D.source i = D.source o := by
    have hu : ∀ u ∈ D.source m ⊔ D.source n, x ⬝ᵥ u = 0 :=
      normal_mem.mp ((dy_rows_iff hz).mp hL)
    rcases D.all_sources _ hi with h|h|h
    · exact (hh (hu _ (mem_sup_left (h.le (D.point hi.1.1).1)))).elim
    · exact (hh (hu _ (mem_sup_right (h.le (D.point hi.1.1).1)))).elim
    exact h
  have h := D.hear_one hX (fun i hi h => (he i hi h).le) (D.one_source D.ho.1).le
  have ha : ∀ k ∈ D.circuit, D.label k ∈ F₃ ∙ D.label o :=
    fun k hk => D.local_label h hx hz (fun i hi h => D.rainbow D.rich D.ho hi (he i hi h).symm) hk
  obtain ⟨i,hi,k,hk,hik⟩ := D.rich
  exact hik (mem_span_singleton_trans (ha _ hk)
    (Twin.other_eq (D.tag (D.circuit_ridge hi)) (ha _ hi)))

def occurs (D : Axes a b c P s f m n o) (u : I) := ∃ i ∈ D.circuit, D.label i ∈ F₃ ∙ D.label u

theorem force_plane (h : D.occurs m) (hk : k ∈ D.ridge)
    (hu : D.label k ∉ F₃ ∙ D.label m) : D.source k = D.source n ⊔ D.source o := by
  obtain ⟨i,hi,he⟩ := h
  obtain ⟨y,hy,hy'⟩ := Ribbon.dual hu
  obtain ⟨r,hr⟩ := mem_span_singleton.mp he
  have hh : D.label i ⬝ᵥ y = 0 := by rw [← hr,smul_dotProduct,hy,smul_zero]
  refine Submodule.eq_of_le_of_finrank_le ((D.projects hi hk hh hy').trans
    (D.cover_level (y := y) fun l hl hly => ?_)) (by
      rw [D.source_dim hk.1];exact D.cycle.span_dim.le)
  rcases D.all_sources _ hl with h'|h'|h'
  · obtain ⟨t,ht⟩ := mem_span_singleton.mp (D.rainbow D.rich D.hm hl h'.symm)
    exact (hly (by rw [← ht,smul_dotProduct,hy,smul_zero])).elim
  · exact mem_sup_left (h'.le (D.point hl.1.1).1)
  exact mem_sup_right (h'.le (D.point hl.1.1).1)

theorem color_once (h : D.occurs m) : D.label n ∉ F₃ ∙ D.label m := by
  obtain ⟨i,hi,he⟩ := h
  intro hn
  have hc : D.source m ⊔ D.source n ≤ D.channel (D.label i) := by
    refine sup_le ?_ ?_
    · obtain ⟨r,hr⟩ := mem_span_singleton.mp he
      intro x hx
      rw [D.via,← hr,
        dy,vecMulVec_smul]
      exact smul_mem D.network _ (D.via.mp (D.in_channel D.hm hx))
    have ht := Twin.other_eq D.cycle.label_ne (mem_span_singleton_trans hn
      (Twin.other_eq (D.tag (D.circuit_ridge hi)) he))
    obtain ⟨r,hr⟩ := mem_span_singleton.mp ht
    intro x hx
    rw [D.via,← hr,dy,vecMulVec_smul]
    exact smul_mem D.network _ (D.via.mp (D.in_channel D.hn hx))
  have := D.span_dim.ge.trans ((finrank_mono hc).trans (D.narrow hi))
  omega

end Axes

/-- Two distinct painted label directions occur on the circuit. -/
structure Fork (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃)
    (m n o : I) : Prop extends Axes a b c P s f m n o where
  left : toAxes.occurs m
  right : toAxes.occurs n

namespace Fork

variable (D : Fork a b c P s f m n o)
include D

theorem rev : Fork a b c P s f n m o := ⟨D.swap,D.right,D.left⟩

abbrev side (D : Fork a b c P s f m n o) (u : I) :=
    {i ∈ D.ridge | D.label i ∈ F₃ ∙ D.label u}

theorem split (hi : i ∈ D.ridge) : i ∈ D.side m ∨ i ∈ D.side n := by
  by_cases hm : D.label i ∈ F₃ ∙ D.label m
  · exact Or.inl ⟨hi,hm⟩
  refine Or.inr ⟨hi,by_contra fun hn => ?_⟩
  have he := (D.force_plane D.left hi hm).symm.trans (D.swap.force_plane D.right hi hn)
  exact D.swap.independent (he.le (mem_sup_left (D.point D.hn.1.1).1))

theorem off (hi : i ∈ D.side m) : D.label i ∉ F₃ ∙ D.label n := fun h =>
  D.color_once D.left (mem_span_singleton_trans (Twin.other_eq (D.tag hi.1) h) hi.2)

theorem plane_side (hi : i ∈ D.side m) : D.source i = D.source m ⊔ D.source o :=
  D.swap.force_plane D.right hi.1 (D.off hi)

theorem on_circuit (hi : i ∈ D.side m) : i ∈ D.circuit := by
  obtain ⟨k,hk,h⟩ := D.left
  exact by_contra fun hn => D.missed hi.1 ⟨hi.1.1,hn⟩ hk
    (mem_span_singleton_trans h (Twin.other_eq (D.tag hi.1) hi.2))

theorem coupled (hi : i ∈ D.ridge) : i ∈ D.circuit :=
  (D.split hi).elim D.on_circuit D.rev.on_circuit

theorem center (hi : i ∈ D.ridge) : D.lead o ∈ D.source i := by
  rcases D.split hi with hi|hi
  · rw [D.plane_side hi]
    exact mem_sup_right (D.point D.ho.1.1).1
  rw [D.rev.plane_side hi]
  exact mem_sup_right (D.point D.ho.1.1).1

theorem normal_x : ∃ x ∈ normal (D.source m ⊔ D.source n), x ⬝ᵥ D.lead o = 1 := by
  have he := D.cycle.cycle.independent
  rw [← normal_normal (D.source m ⊔ D.source n),normal_mem] at he
  push Not at he
  obtain ⟨x,hx,h⟩ := he
  exact ⟨(D.lead o ⬝ᵥ x)⁻¹ • x,smul_mem _ _ hx,by
    rw [smul_dotProduct,dotProduct_comm x,smul_eq_mul,inv_mul_cancel₀ h]⟩

theorem clear_y (hi : i ∈ D.side m)
    (hy' : D.label m ⬝ᵥ y ≠ 0) : D.label i ⬝ᵥ y ≠ 0 := by
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (Twin.other_eq (D.tag hi.1) hi.2)
  exact fun h => hy' (by rw [← hr,smul_dotProduct,h,smul_zero])

theorem normal_y :
    ∃ y, D.label o ⬝ᵥ y = 0 ∧ ∀ i ∈ D.ridge, D.label i ⬝ᵥ y ≠ 0 := by
  have hm := D.swap.cycle.color_once D.left
  have hn := D.cycle.color_once D.right
  obtain ⟨y,hy,hy'⟩ := Ribbon.dual (show D.label m ∉ F₃ ∙ D.label o from
    fun h => hm (Twin.other_eq D.label_ne h))
  have ha : Apart F₃ (D.label m) (D.label o) := ⟨D.label_ne,hm⟩
  obtain ⟨r,t,he⟩ := ha.expand (D.full_flag D.hf) (D.tag_space D.hm.1.1) (D.tag_space D.ho.1.1)
    (D.tag_space D.hn.1.1)
  have he' : D.label n ⬝ᵥ y ≠ 0 := by
    have hr : r ≠ 0 := fun h => hn (Twin.other_eq D.cycle.label_ne
      (mem_span_singleton.mpr ⟨t,by rw [he,h,zero_smul,zero_add]⟩))
    rw [he,add_dotProduct,smul_dotProduct,smul_dotProduct,hy,smul_zero,add_zero]
    exact smul_ne_zero hr hy'
  refine ⟨y,hy,fun i hi => (D.split hi).elim (fun h => D.clear_y h hy')
    (fun h => D.rev.clear_y h he')⟩

abbrev weight (D : Fork a b c P s f m n o) (x y v : V F₃) (i : I) :=
    (D.label i ⬝ᵥ y) * (x ⬝ᵥ a i *ᵥ v)

theorem weight_rel (h : D.pair i k Y) (hv : v ∈ P)
    (hx : x ∈ normal (D.source m ⊔ D.source n)) (hy : D.label o ⬝ᵥ y = 0) :
    trace (b k * Y) * D.weight x y v k + trace (b i * Y) * D.weight x y v i = 0 := by
  have he : D.network.map (BasisCase.pick y) ≤ D.source m ⊔ D.source n := by
    refine D.cover_level fun l hl hly => ?_
    rcases D.all_sources _ hl with h|h|h
    · exact mem_sup_left (h.le (D.point hl.1.1).1)
    · exact mem_sup_right (h.le (D.point hl.1.1).1)
    obtain ⟨r,hr⟩ := mem_span_singleton.mp (D.rainbow D.rich D.ho hl h.symm)
    exact (hly (by rw [← hr,smul_dotProduct,hy,smul_zero])).elim
  have hh := normal_mem.mp hx _ (he (show D.stack v Y *ᵥ y ∈ D.network.map (BasisCase.pick y)
    from ⟨_,D.closed hv Y,rfl⟩))
  rw [Ribbon.stack_eq,D.two_sum _ h,add_mulVec,smul_mulVec,smul_mulVec,
    FiveLeaves.transit,FiveLeaves.transit,dy_project,dy_project] at hh
  simpa only [dotProduct_add,dotProduct_smul,smul_eq_mul] using hh

theorem zero_on (hi : i ∈ D.circuit) (hx : x ∈ normal (D.source m ⊔ D.source n))
    (hv : v ∈ P) (h : x ⬝ᵥ a i *ᵥ v = 0) (hk : k ∈ D.ridge) :
    x ⬝ᵥ a k *ᵥ v = 0 := by
  by_cases hn : k = i
  · rwa [hn]
  obtain ⟨y,hy,hy'⟩ := D.normal_y
  obtain ⟨Y,hY,hu⟩ := D.sector hi hk.1 hn
  have hh := D.weight_rel (show D.pair i k Y from ⟨hi,hk.1,hn,hY,hu⟩) hv hx hy
  rw [weight,weight,h,mul_zero,mul_zero,add_zero] at hh
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hY)).resolve_left (hy' _ hk)

end Fork

def pickFirst (x y : V F₃) : V F₃ :=
  if h : ∃ z, z ⬝ᵥ x = 1 ∧ z ⬝ᵥ y = 0 then h.choose else 0

theorem pickFirst_spec (h : Apart F₃ x y) :
    pickFirst x y ⬝ᵥ x = 1 ∧ pickFirst x y ⬝ᵥ y = 0 := by
  have he := h.symm.2
  rw [← normal_normal (F₃ ∙ y),normal_mem] at he
  push Not at he
  obtain ⟨z,hz,hz'⟩ := he
  have hs : ∃ z, z ⬝ᵥ x = 1 ∧ z ⬝ᵥ y = 0 :=
    ⟨(x ⬝ᵥ z)⁻¹ • z,by rw [smul_dotProduct,dotProduct_comm z,smul_eq_mul,inv_mul_cancel₀ hz'],
      by rw [smul_dotProduct,normal_mem.mp hz _ (mem_span_singleton_self _),smul_zero]⟩
  rw [pickFirst,dite_eq_left hs]
  exact hs.choose_spec

theorem pick_expand (h : Apart F₃ x y) (hd : finrank F₃ Q = 2)
    (hx : x ∈ Q) (hy : y ∈ Q) (hz : z ∈ Q) :
    z = (pickFirst x y ⬝ᵥ z) • x + (pickFirst y x ⬝ᵥ z) • y := by
  obtain ⟨r,t,he⟩ := h.expand hd hx hy hz
  simp only [he,dotProduct_add,dotProduct_smul,(pickFirst_spec h).1,(pickFirst_spec h).2,
    (pickFirst_spec h.symm).1,(pickFirst_spec h.symm).2,smul_eq_mul,mul_zero,mul_one,zero_add,add_zero]

/-- Normalize the two row readings on the common and the varying directions. -/
structure Gauge (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃)
    (m n o : I) (x y v w : V F₃) : Prop extends Fork a b c P s f m n o where
  hx : x ∈ normal (toFork.toAxes.toRibbon.toFiveLeaves.source m ⊔
    toFork.toAxes.toRibbon.toFiveLeaves.source n)
  xone : x ⬝ᵥ toFork.toAxes.toRibbon.toFiveLeaves.lead o = 1
  hy : toFork.toAxes.toRibbon.label o ⬝ᵥ y = 0
  ylive : ∀ i ∈ toFork.toAxes.toRibbon.toFiveLeaves.ridge, toFork.toAxes.toRibbon.label i ⬝ᵥ y ≠ 0
  hv : v ∈ P
  hw : w ∈ P
  base : Apart F₃ v w
  line : ∀ i ∈ toFork.toAxes.toRibbon.toFiveLeaves.ridge, x ⬝ᵥ a i *ᵥ v = 0

theorem Fork.gauge (D : Fork a b c P s f m n o) :
    ∃ x y v w, Gauge a b c P s f m n o x y v w := by
  obtain ⟨x,hx,hx'⟩ := D.normal_x
  obtain ⟨y,hy,hy'⟩ := D.normal_y
  obtain ⟨i,hi⟩ := D.present
  obtain ⟨v,hv,hv0,he⟩ := D.kernel x i
  obtain ⟨w,hw,ha⟩ := pair_inside D.plane.ge hv hv0
  exact ⟨x,y,v,w,D,hx,hx',hy,hy',hv,hw,ha,fun _ hk =>
    D.zero_on hi hx hv (by rw [dotProduct_mulVec];exact he) hk⟩

namespace Gauge

variable (D : Gauge a b c P s f m n o x y v w)
include D

theorem flip : Gauge a b c P s f n m o x y v w :=
  ⟨D.rev,by rw [sup_comm];exact D.hx,D.xone,D.hy,D.ylive,D.hv,D.hw,D.base,D.line⟩

abbrev zeta (D : Gauge a b c P s f m n o x y v w) (i : I) := D.label i ⬝ᵥ y
abbrev scaleU (_ : Gauge a b c P s f m n o x y v w) (i : I) := x ⬝ᵥ a i *ᵥ w
abbrev coeff (D : Gauge a b c P s f m n o x y v w) (i : I) := D.zeta i * D.scaleU i

theorem scale_live (hi : i ∈ D.ridge) : D.scaleU i ≠ 0 := by
  intro hh
  obtain ⟨u,hu,he⟩ := D.center hi
  obtain ⟨r,t,h⟩ := D.base.expand D.plane D.hv D.hw hu
  have hz := D.xone
  change a i *ᵥ u = D.lead o at he
  rw [← he,h,mulVec_add,mulVec_smul,mulVec_smul,dotProduct_add,dotProduct_smul,
    dotProduct_smul,D.line _ hi,show x ⬝ᵥ a i *ᵥ w = 0 from hh,smul_zero,smul_zero,zero_add] at hz
  exact zero_ne_one hz

theorem coeff_live (hi : i ∈ D.ridge) : D.coeff i ≠ 0 :=
  mul_ne_zero (D.ylive _ hi) (D.scale_live hi)

theorem zeta_m : D.zeta m ≠ 0 := by
  obtain ⟨i,hi,h⟩ := D.left
  obtain ⟨t,ht⟩ := mem_span_singleton.mp h
  exact fun hh => D.ylive i (D.circuit_ridge hi) (by rw [← ht,smul_dotProduct,show D.label m ⬝ᵥ y = 0 from hh,smul_zero])

theorem equal_coeff (h : D.pair i k Y) :
    trace (b k * Y) * D.coeff k + trace (b i * Y) * D.coeff i = 0 :=
  D.weight_rel h D.hw D.hx D.hy

abbrev pos (D : Gauge a b c P s f m n o x y v w) (i : I) (u : V F₃) :=
    (D.scaleU i)⁻¹ * (pickFirst (D.lead m) (D.lead o) ⬝ᵥ a i *ᵥ u)

abbrev av (D : Gauge a b c P s f m n o x y v w) (i : I) := D.pos i v
abbrev aw (D : Gauge a b c P s f m n o x y v w) (i : I) := D.pos i w

theorem entry (hi : i ∈ D.side m) (hq : q ∈ P) :
    a i *ᵥ q = D.scaleU i • D.pos i q • D.lead m + (x ⬝ᵥ a i *ᵥ q) • D.lead o := by
  have ha := D.swap.cycle.apart
  have hb : a i *ᵥ q ∈ D.source m ⊔ D.source o :=
    (D.plane_side hi).le ⟨_,hq,rfl⟩
  have he := pick_expand ha D.swap.cycle.span_dim (mem_sup_left (D.point D.hm.1.1).1)
    (mem_sup_right (D.point D.ho.1.1).1) hb
  have hh : x ⬝ᵥ a i *ᵥ q = pickFirst (D.lead o) (D.lead m) ⬝ᵥ a i *ᵥ q := by
    conv => lhs;rw [he]
    rw [dotProduct_add,dotProduct_smul,dotProduct_smul,D.xone,normal_mem.mp D.hx _
      (mem_sup_left (D.point D.hm.1.1).1),smul_zero,zero_add,smul_eq_mul,mul_one]
  rw [hh,pos,← mul_smul,mul_inv_cancel_left₀ (D.scale_live hi.1)]
  exact he

theorem at_v (hi : i ∈ D.side m) :
    a i *ᵥ v = D.scaleU i • D.av i • D.lead m := by
  have he := D.entry hi D.hv
  rw [D.line _ hi.1,zero_smul,add_zero] at he
  exact he

theorem at_w (hi : i ∈ D.side m) :
    a i *ᵥ w = D.scaleU i • (D.aw i • D.lead m + D.lead o) := by
  rw [smul_add]
  exact D.entry hi D.hw

theorem av_ne (hi : i ∈ D.side m) : D.av i ≠ 0 := by
  intro he
  exact D.point_nonzero hi.1.1 D.hv D.base.1 (by rw [D.at_v hi,he,zero_smul,smul_zero])

theorem scaled_tag (hi : i ∈ D.side m) :
    D.label i = D.zeta i • (D.zeta m)⁻¹ • D.label m := by
  obtain ⟨r,hr⟩ := mem_span_singleton.mp hi.2
  have he : D.zeta i = r * D.zeta m := by
    change D.label i ⬝ᵥ y = r * (D.label m ⬝ᵥ y)
    rw [← hr,smul_dotProduct,smul_eq_mul]
  rw [he,← mul_smul,mul_inv_cancel_right₀ D.zeta_m,hr]

abbrev cap (D : Gauge a b c P s f m n o x y v w) (i : I) := (D.zeta i)⁻¹ • c i
abbrev responseM (D : Gauge a b c P s f m n o x y v w) (i : I) := D.cap i - D.cap m

def correction (D : Gauge a b c P s f m n o x y v w) (X : M F₃) : M F₃ →ₗ[F₃] V F₃ :=
  if h : X ∈ D.host then (D.interpolate D.hf h).choose else 0

theorem aligned (hX : X ∈ D.host) : D.Aligned f X (D.correction X) := by
  rw [correction,dite_eq_left hX]
  exact (D.interpolate D.hf hX).choose_spec

abbrev bar (D : Gauge a b c P s f m n o x y v w) (i : I) (q : V F₃) (X : M F₃) :=
  (D.coeff i)⁻¹ • D.residue X (D.correction X) i q

theorem bar_pair (h : D.pair i k Y) (hk : k ∈ D.ridge) (hq : q ∈ P) (hX : X ∈ D.host) :
    (trace (b k * Y) * D.coeff k) • (D.bar k q X - D.bar i q X) = trace (X * Y) • q := by
  have he := D.equal_coeff h
  have hi := D.circuit_ridge h.1
  rw [← D.resolve h hq (D.aligned hX),smul_sub,sub_eq_add_neg,← neg_smul,
    neg_eq_of_add_eq_zero_right he,bar,bar,← mul_smul,← mul_smul,
    mul_inv_cancel_right₀ (D.coeff_live hk),mul_inv_cancel_right₀ (D.coeff_live hi)]

theorem eval_same (hi : i ∈ D.side m) (hd : a i *ᵥ q = D.scaleU i • d) :
    D.bar i q X = D.cap i *ᵥ X *ᵥ d -
      D.correction X (dy d ((D.zeta m)⁻¹ • D.label m)) := by
  rw [bar,Ribbon.residue,FiveLeaves.transit,hd,mulVec_smul,mulVec_smul,dy,smul_vecMulVec]
  have he : D.flag f i = D.zeta i • (D.zeta m)⁻¹ • D.label m := D.scaled_tag hi
  rw [he,vecMulVec_smul,smul_comm (D.scaleU i) (D.zeta i),← mul_smul,map_smul,smul_sub,
    coeff,inv_smul_smul₀ (D.coeff_live hi.1),← mul_smul,_root_.mul_inv_rev,
    mul_comm ((D.scaleU i)⁻¹),mul_assoc,inv_mul_cancel₀ (D.scale_live hi.1),mul_one]
  rw [cap,smul_mulVec]

theorem first (hi : i ∈ D.side m) (hX : X ∈ D.host) :
    D.bar i v X = D.av i • (D.responseM i *ᵥ X *ᵥ D.lead m) := by
  have he : D.correction X (dy (D.lead m) (D.label m)) = c m *ᵥ X *ᵥ D.lead m :=
    D.aligned hX _ D.hm.1
  rw [D.eval_same hi (D.at_v hi),mulVec_smul,mulVec_smul,dy,smul_vecMulVec,vecMulVec_smul,
    map_smul,map_smul,he,← smul_sub,responseM,sub_mulVec,cap,cap,smul_mulVec,smul_mulVec]

theorem second (hi : i ∈ D.side m) (hX : X ∈ D.host) :
    D.bar i w X = D.aw i • (D.responseM i *ᵥ X *ᵥ D.lead m) + D.cap i *ᵥ X *ᵥ D.lead o -
      D.correction X (dy (D.lead o) ((D.zeta m)⁻¹ • D.label m)) := by
  have he : D.correction X (dy (D.lead m) (D.label m)) = c m *ᵥ X *ᵥ D.lead m :=
    D.aligned hX _ D.hm.1
  rw [D.eval_same hi (D.at_w hi),mulVec_add,mulVec_add,mulVec_smul,mulVec_smul,dy,
    add_vecMulVec,smul_vecMulVec,vecMulVec_smul,map_add,map_smul,map_smul,he,
    ← sub_sub,add_sub_right_comm,← smul_sub,responseM,sub_mulVec,cap,cap,smul_mulVec,smul_mulVec,smul_mulVec]

abbrev time (D : Gauge a b c P s f m n o x y v w) (i : I) (X : M F₃) :=
    pickFirst v w ⬝ᵥ D.bar i v X

abbrev tone (D : Gauge a b c P s f m n o x y v w) (i : I) (X : M F₃) :=
    pickFirst w v ⬝ᵥ D.bar i v X

abbrev delta (D : Gauge a b c P s f m n o x y v w) (i k : I) (X : M F₃) :=
    D.time i X - D.time k X

theorem delta_pair (h : D.pair i k Y) (hk : k ∈ D.ridge) (hX : X ∈ D.host) :
    trace (b k * Y) * D.coeff k * D.delta k i X = trace (X * Y) := by
  have he := congrArg (fun q => pickFirst v w ⬝ᵥ q) (D.bar_pair h hk D.hv hX)
  conv at he => rhs; rw [dotProduct_smul,(pickFirst_spec D.base).1,smul_eq_mul,mul_one]
  rw [dotProduct_smul,dotProduct_sub,smul_eq_mul] at he
  exact he

theorem value (hi : i ∈ D.ridge) (hk : k ∈ D.ridge) (hik : i ≠ k)
    (hj : j ∈ D.regular) :
    D.delta i k (b j) ≠ 0 ↔ j = i ∨ j = k := by
  obtain ⟨Y,hy,h⟩ := D.sector (D.coupled hk) hi.1 hik
  have hp : D.pair k i Y := ⟨D.coupled hk,hi.1,hik,hy,h⟩
  have he := D.delta_pair hp hi (mem_hull b hj)
  have hc := mul_ne_zero hy (D.coeff_live hi)
  have hu : trace (b k * Y) ≠ 0 := by
    intro hz
    have hh := D.equal_coeff hp
    rw [hz,zero_mul,add_zero] at hh
    exact hc hh
  rw [← mul_ne_zero_iff_left hc,he]
  refine ⟨fun h' => or_iff_not_imp_left.mpr fun hn => by_contra fun hn' =>
    h' (h _ hj hn hn'),?_⟩
  rintro (rfl|rfl)
  · exact hy
  exact hu

theorem columns (hi : i ∈ D.ridge) (hk : k ∈ D.ridge) (hq : q ∈ P) (hX : X ∈ D.host) :
    D.bar i q X - D.bar k q X = D.delta i k X • q := by
  by_cases hn : i = k
  · rw [hn,sub_self,delta,sub_self,zero_smul]
  obtain ⟨Y,hy,h⟩ := D.sector (D.coupled hk) hi.1 hn
  have hp : D.pair k i Y := ⟨D.coupled hk,hi.1,hn,hy,h⟩
  apply smul_right_injective _ (mul_ne_zero hy (D.coeff_live hi))
  dsimp only
  rw [D.bar_pair hp hi hq hX,← mul_smul,D.delta_pair hp hi hX]

theorem same_tone (hi : i ∈ D.ridge) (hk : k ∈ D.ridge) (hX : X ∈ D.host) :
    D.tone i X = D.tone k X := by
  rw [tone,tone,← sub_eq_zero,← dotProduct_sub,D.columns hi hk D.hv hX,
    dotProduct_smul,(pickFirst_spec D.base.symm).2,smul_zero]

theorem separated (hX : X ∈ D.host) (ht : X ∈ hull b D.ridge)
    (he : ∀ i ∈ D.ridge, ∀ k ∈ D.ridge, D.time i X = D.time k X) : X = 0 := by
  obtain ⟨i,hi⟩ := D.present
  have hz : X ∈ hull b D.spare := by
    refine D.reduce_ridge hi hX fun k hk Y h => ?_
    rw [← D.delta_pair h hk hX,delta,he _ hk i (D.circuit_ridge hi),sub_self,mul_zero]
  by_cases hn : X = 0
  · exact hn
  have hh : D.spare.ncard ≠ 0 := by
    intro h
    rw [(Set.ncard_eq_zero (Set.toFinite _)).mp h] at hz
    exact hn (by simpa [hull] using hz)
  obtain ⟨k,hk⟩ := Set.ncard_eq_one.mp (Nat.le_antisymm D.one_spare (Nat.one_le_iff_ne_zero.mpr hh))
  have hs : k ∈ D.spare := hk.ge (Set.mem_singleton _)
  rw [hk,show hull b {k} = F₃ ∙ (b k) from by simp [hull]] at hz
  exact (D.without hs Set.inter_subset_left (fun h => hs.2 h.2)
    ((span_singleton_le_iff_mem _ _).mpr ht (Twin.other_eq hn hz))).elim

abbrev U (D : Gauge a b c P s f m n o x y v w) (i : I) := pickFirst v w ᵥ* D.responseM i
abbrev W (D : Gauge a b c P s f m n o x y v w) (i : I) := pickFirst w v ᵥ* D.responseM i

theorem eq_time (hi : i ∈ D.side m) (hX : X ∈ D.host) :
    D.time i X = D.av i * (D.U i ⬝ᵥ X *ᵥ D.lead m) := by
  rw [time,D.first hi hX,dotProduct_smul,smul_eq_mul,dotProduct_mulVec]

theorem eq_tone (hi : i ∈ D.side m) (hX : X ∈ D.host) :
    D.tone i X = D.av i * (D.W i ⬝ᵥ X *ᵥ D.lead m) := by
  rw [tone,D.first hi hX,dotProduct_smul,smul_eq_mul,dotProduct_mulVec]

theorem response_piece (hi : i ∈ D.side m) (hX : X ∈ D.host) :
    D.bar i w X = D.aw i • (D.responseM i *ᵥ X *ᵥ D.lead m) +
      (D.responseM i *ᵥ X *ᵥ D.lead o) +
      (D.cap m *ᵥ X *ᵥ D.lead o -
      D.correction X (dy (D.lead o) ((D.zeta m)⁻¹ • D.label m))) := by
  rw [D.second hi hX,responseM,sub_mulVec]
  simp only [sub_mulVec]; abel

theorem diff_col (hi : i ∈ D.side m) (hk : k ∈ D.side m) (hX : X ∈ D.host) :
    (D.aw i • (D.responseM i *ᵥ X *ᵥ D.lead m) + (D.responseM i *ᵥ X *ᵥ D.lead o)) -
    (D.aw k • (D.responseM k *ᵥ X *ᵥ D.lead m) + (D.responseM k *ᵥ X *ᵥ D.lead o))
      = D.delta i k X • w := by
  have he := D.columns hi.1 hk.1 D.hw hX
  rw [D.response_piece hi hX,D.response_piece hk hX,add_sub_add_right_eq_sub] at he
  exact he

theorem channel1 (hi : i ∈ D.side m) (hk : k ∈ D.side m) (hX : X ∈ D.host) :
    (D.U i - D.U k) ⬝ᵥ X *ᵥ D.lead o +
    (D.aw i * (D.U i ⬝ᵥ X *ᵥ D.lead m) - D.aw k * (D.U k ⬝ᵥ X *ᵥ D.lead m)) = 0 := by
  have he := congrArg (fun q => pickFirst v w ⬝ᵥ q) (D.diff_col hi hk hX)
  conv at he => rhs; rw [dotProduct_smul,(pickFirst_spec D.base).2,smul_zero]
  rw [dotProduct_sub,dotProduct_add,dotProduct_add,dotProduct_smul,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,dotProduct_mulVec _ (D.responseM i),dotProduct_mulVec _ (D.responseM i),
    dotProduct_mulVec _ (D.responseM k),dotProduct_mulVec _ (D.responseM k)] at he
  rw [sub_dotProduct,add_comm,sub_add_sub_comm]
  exact he

theorem channel2 (hi : i ∈ D.side m) (hk : k ∈ D.side m) (hX : X ∈ D.host) :
    (D.W i - D.W k) ⬝ᵥ X *ᵥ D.lead o +
    (D.aw i * (D.W i ⬝ᵥ X *ᵥ D.lead m) - D.aw k * (D.W k ⬝ᵥ X *ᵥ D.lead m)) = D.delta i k X := by
  have he := congrArg (fun q => pickFirst w v ⬝ᵥ q) (D.diff_col hi hk hX)
  conv at he => rhs; rw [dotProduct_smul,(pickFirst_spec D.base.symm).1,smul_eq_mul,mul_one]
  rw [dotProduct_sub,dotProduct_add,dotProduct_add,dotProduct_smul,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,dotProduct_mulVec _ (D.responseM i),dotProduct_mulVec _ (D.responseM i),
    dotProduct_mulVec _ (D.responseM k),dotProduct_mulVec _ (D.responseM k)] at he
  rw [sub_dotProduct,add_comm,sub_add_sub_comm]
  exact he

end Gauge

namespace Axes

variable (D : Axes a b c P s f m n o)
include D

abbrev levels (D : Axes a b c P s f m n o) (i : I) := D.host.map (BasisCase.pick (D.lead i))
abbrev shadowAt (D : Axes a b c P s f m n o) (i j : I) :=
    (D.atPoint (D.lead i)).map (BasisCase.pick (D.lead j))

theorem stamp (hX : X ∈ D.host) (i : I) : X *ᵥ D.lead i ∈ D.levels i := ⟨_,hX,rfl⟩

theorem level_count (i : I) :
    finrank F₃ (D.levels i) + finrank F₃ (D.atPoint (D.lead i)) = 4 :=
  (dim_map _ _).trans D.regular_width

theorem shadow_count : finrank F₃ (D.levels m) + finrank F₃ (D.shadowAt m n) = 4 := by
  let L := D.atPoint (D.lead m)
  let F := BasisCase.pick (D.lead n)
  have he : L ⊓ F.ker = ⊥ := by
    refine eq_bot_iff.mpr fun X hX => (Submodule.mem_bot _).mpr ?_
    exact D.nonzero hX.1.1 hX.1.2 hX.2
  have hh := dim_map F L
  rw [he,finrank_bot,add_zero] at hh
  exact (congrArg (finrank F₃ (D.levels m) + ·) hh).trans (D.level_count m)

theorem sub_shadow (i j : I) : D.shadowAt i j ≤ D.levels j := Submodule.map_mono inf_le_left

theorem pair_span : 4 ≤ finrank F₃ (D.levels m) + finrank F₃ (D.levels n) :=
  D.shadow_count.ge.trans (Nat.add_le_add_left (finrank_mono (D.sub_shadow m n)) _)

theorem full_shadow (hm : D.levels m ≠ ⊤) (hn : D.levels n ≠ ⊤) :
    D.shadowAt m n = D.levels n := by
  have hr (k : I) (h : D.levels k ≠ ⊤) : finrank F₃ (D.levels k) ≤ 2 := by
    have hh := finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr h)
    rw [finrank_top,dimV] at hh
    exact Nat.le_of_lt_succ hh
  refine Submodule.eq_of_le_of_finrank_le (D.sub_shadow m n) ?_
  have := D.shadow_count
  have := hr m hm
  have := hr n hn
  omega

theorem shrink_at (hi : D.mark i) (he : D.source i = D.source m) : D.levels m ≠ ⊤ := by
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

theorem inactive (h : D.levels m = ⊤) (hi : i ∈ D.painted)
    (he : D.source i = D.source m) : i = m := by
  by_contra hn
  have hh := D.rainbow D.rich D.hm hi he.symm
  have hu := D.duplicate D.hf hi D.hm hn (D.proportional D.hm hi he hh)
  exact D.shrink_at ⟨hi,hu⟩ he h

end Axes

namespace Gauge

variable (D : Gauge a b c P s f m n o x y v w)
include D

theorem inactive_column (h : D.levels m = ⊤) (hq : q ∈ P) (hq' : a m *ᵥ q = 0)
    (hi : i ∈ D.side m) : a i *ᵥ q ∈ D.source n ⊔ D.source o := by
  let L := D.source n ⊔ D.source o
  have he (Y) : D.stack q Y ∈ byCols L := by
    refine (hull_le (S := byCols L)).mpr (fun l hl => ?_)
      (D.sum_net hq Y Set.sdiff_subset (t := D.planePart \ {m}) ?_)
    · by_cases hh : l ∈ labels c P s
      · rcases D.all_sources _ ⟨hl.1,hh⟩ with hn|hn|hn
        · exact (hl.2 (D.inactive h ⟨hl.1,hh⟩ hn)).elim
        · exact dy_cols (mem_sup_left (hn.le (D.point hl.1.1).1)) _
        exact dy_cols (mem_sup_right (hn.le (D.point hl.1.1).1)) _
      have hu : D.flag f l = 0 := not_not.mp fun ht => hh ((D.flag_live D.hf hl.1.1).mp ht)
      rw [FiveLeaves.joint,hu,dy,vecMulVec_zero]
      exact zero_mem _
    intro k hk he
    have hh : k = m := by_contra fun hn => he ⟨hk,hn⟩
    rw [hh,FiveLeaves.transit,hq',dy,zero_vecMulVec]
  obtain ⟨k,hk,hk'⟩ := D.right
  have hn : i ≠ k := fun he => D.off hi (he.symm ▸ hk')
  obtain ⟨Y,hy,hY⟩ := D.sector hk hi.1.1 hn
  have hh := he Y
  rw [Ribbon.stack_eq,D.two_sum _ ⟨hk,hi.1.1,hn,hy,hY⟩] at hh
  have hu : D.transit f k q ∈ byCols L := by
    apply dy_cols
    exact (D.flip.plane_side ⟨D.circuit_ridge hk,hk'⟩).le ⟨_,hq,rfl⟩
  exact (dy_cols_iff (D.tag hi.1)).mp (((byCols L).smul_mem_iff hy).mp
    ((Submodule.add_mem_iff_left _ (smul_mem _ _ hu)).mp hh))

theorem inactive_pos (h : D.levels m = ⊤) (hq : q ∈ P) (hq' : a m *ᵥ q = 0)
    (hi : i ∈ D.side m) : D.pos i q = 0 := by
  have hh := D.inactive_column h hq hq' hi
  rw [D.entry hi hq] at hh
  have hu := ((D.source n ⊔ D.source o : Lines F₃).smul_mem_iff (D.scale_live hi.1)).mp
    ((Submodule.add_mem_iff_left _ (smul_mem _ _ (mem_sup_right (D.point D.ho.1.1).1))).mp hh)
  exact by_contra fun hn => D.independent (((D.source n ⊔ D.source o : Lines F₃).smul_mem_iff hn).mp hu)

theorem inactive_row (h : D.levels m = ⊤) :
    ∃ r : F₃, ∀ i ∈ D.side m, D.aw i = r * D.av i := by
  have hh := dim_map (a m).mulVecLin P
  rw [D.plane,show finrank F₃ (P.map (a m).mulVecLin) = 1 from D.one_source D.hm.1] at hh
  change 1 + finrank F₃ (P ⊓ (a m).mulVecLin.ker : Lines F₃) = 2 at hh
  obtain ⟨q,hq,hq0⟩ := nonzero_of_dim (A := P ⊓ (a m).mulVecLin.ker) (by omega)
  obtain ⟨r,t,he⟩ := D.base.expand D.plane D.hv D.hw hq.1
  refine ⟨-(r/t),fun i hi => ?_⟩
  have hp := D.inactive_pos h hq.1 hq.2 hi
  have hn : r * D.av i + t * D.aw i = 0 := by
    unfold av aw pos
    rw [pos,he,mulVec_add,mulVec_smul,mulVec_smul,dotProduct_add,dotProduct_smul,
      dotProduct_smul,smul_eq_mul,smul_eq_mul] at hp
    rw [← hp];ring
  have ht : t ≠ 0 := by
    intro hz
    rw [hz,zero_mul,add_zero] at hn
    have hr := (mul_eq_zero.mp hn).resolve_right (D.av_ne hi)
    exact hq0 (by rw [he,hr,hz,zero_smul,zero_smul,zero_add])
  rw [← mul_right_inj' ht,eq_neg_of_add_eq_zero_right hn]
  field_simp

omit D in
theorem align {L : Lines F₃} (h : finrank F₃ L ≤ 1) (hp : p ∈ L)
    (hp' : p ≠ 0) (hq : q ∈ L) : ∃ t : F₃, t • p = q := by
  have he := Submodule.eq_of_le_of_finrank_le
    ((span_singleton_le_iff_mem _ _).mpr hp) (by rwa [finrank_span_singleton hp'])
  exact mem_span_singleton.mp (he.ge hq)

omit D in
theorem signal {L : Lines F₃} (h : finrank F₃ L ≤ 1) (hp : p ∈ L)
    (hp' : p ⬝ᵥ r ≠ 0) (hq : q ∈ L) (hq' : q ⬝ᵥ r = 0) : q = 0 := by
  obtain ⟨t,ht⟩ := align h hp (by intro hz; exact hp' (by rw [hz,zero_dotProduct])) hq
  rw [← ht,smul_dotProduct,smul_eq_mul] at hq'
  rw [← ht,(mul_eq_zero.mp hq').resolve_right hp',zero_smul]

abbrev gap (D : Gauge a b c P s f m n o x y v w) := normal (D.shadowAt m o)

theorem thin (h : D.levels m ≠ ⊤) : finrank F₃ D.gap ≤ 1 := by
  have ht := finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr h)
  rw [finrank_top,dimV] at ht
  have hh : finrank F₃ (D.levels m) + finrank F₃ (D.shadowAt m o) = 4 :=
    D.swap.cycle.shadow_count
  have := normal_dim (D.shadowAt m o)
  unfold gap
  omega

theorem ugap (hi : i ∈ D.side m) (hk : k ∈ D.side m) : D.U i - D.U k ∈ D.gap := by
  rintro _ ⟨X,hX,rfl⟩
  have hh := D.channel1 hi hk hX.1
  rw [show X *ᵥ D.lead m = 0 from hX.2,dotProduct_zero,dotProduct_zero,mul_zero,
    mul_zero,sub_zero,add_zero] at hh
  exact hh

theorem wgap (hi : i ∈ D.side m) (hk : k ∈ D.side m) : D.W i - D.W k ∈ D.gap := by
  rintro _ ⟨X,hX,rfl⟩
  have hh := D.channel2 hi hk hX.1
  rw [delta,D.eq_time hi hX.1,D.eq_time hk hX.1,show X *ᵥ D.lead m = 0 from hX.2,
    dotProduct_zero,dotProduct_zero,dotProduct_zero,dotProduct_zero,mul_zero,
    mul_zero,mul_zero,mul_zero,sub_zero,add_zero] at hh
  exact hh

theorem ulive (hi : i ∈ D.side m) (hk : k ∈ D.side m) (hik : i ≠ k)
    (ha : D.av i = D.av k) :
    (D.U i - D.U k) ⬝ᵥ b i *ᵥ D.lead m ≠ 0 := by
  have hh := (D.value hi.1 hk.1 hik hi.1.1).mpr (.inl rfl)
  have ht : b i ∈ D.host := mem_hull b hi.1.1
  rw [delta,D.eq_time hi ht,D.eq_time hk ht,ha,← mul_sub,← sub_dotProduct] at hh
  exact right_ne_zero_of_mul hh

theorem weq_aux (hi : i ∈ D.side m) (hk : k ∈ D.side m) (ha : D.av i = D.av k)
    (hX : X ∈ D.host) : (D.W i - D.W k) ⬝ᵥ X *ᵥ D.lead m = 0 := by
  have hh := D.same_tone hi.1 hk.1 hX
  rw [D.eq_tone hi hX,D.eq_tone hk hX,ha] at hh
  rw [sub_dotProduct,mul_left_cancel₀ (D.av_ne hk) hh,sub_self]

theorem weq (hi : i ∈ D.side m) (hk : k ∈ D.side m) (hik : i ≠ k)
    (ha : D.av i = D.av k) : D.W i = D.W k := by
  rw [← sub_eq_zero]
  by_cases h : D.levels m = ⊤
  · rw [← dotProduct_eq_zero_iff]
    intro t
    obtain ⟨X,hX,rfl⟩ := h.ge (show t ∈ (⊤ : Lines F₃) from Submodule.mem_top)
    exact D.weq_aux hi hk ha hX
  exact signal (D.thin h) (D.ugap hi hk) (D.ulive hi hk hik ha)
    (D.wgap hi hk) (D.weq_aux hi hk ha (mem_hull b hi.1.1))

omit D in
theorem thrice (a : F₃) : -a - a = a := by
  revert a
  decide

omit D in
theorem no_double {a : F₃} (ha : -a = a) : a = 0 := by
  revert a
  decide

theorem twin (hi : i ∈ D.side m) (hk : k ∈ D.side m) (hik : i ≠ k)
    (ha : D.av i = D.av k) (hX : X ∈ D.host) :
    (D.aw i - D.aw k) * (D.W i ⬝ᵥ X *ᵥ D.lead m) = D.delta i k X := by
  have hh := D.channel2 hi hk hX
  rw [← D.weq hi hk hik ha,sub_self,zero_dotProduct,zero_add,← sub_mul] at hh
  exact hh

theorem distinct (hi : i ∈ D.side m) (hk : k ∈ D.side m) (hik : i ≠ k)
    (ha : D.av i = D.av k) : D.aw i - D.aw k ≠ 0 := by
  have hh := (D.value hi.1 hk.1 hik hi.1.1).mpr (.inl rfl)
  rw [← D.twin hi hk hik ha (mem_hull b hi.1.1)] at hh
  exact left_ne_zero_of_mul hh

theorem modest (hi : i ∈ D.side m) (hk : k ∈ D.side m) (hik : i ≠ k)
    (ha : D.av i = D.av k) : D.levels m ≠ ⊤ := by
  intro h
  obtain ⟨r,hr⟩ := D.inactive_row h
  exact D.distinct hi hk hik ha (by rw [hr i hi,hr k hk,ha,sub_self])

theorem invert (hi : i ∈ D.side m) (hl : l ∈ D.side m) (ha : D.av l = -D.av i)
    (hX : X ∈ D.host) : (D.W l - D.W i) ⬝ᵥ X *ᵥ D.lead m = D.W i ⬝ᵥ X *ᵥ D.lead m := by
  have hh := D.same_tone hl.1 hi.1 hX
  rw [D.eq_tone hl hX,D.eq_tone hi hX,ha,neg_mul,← mul_neg] at hh
  rw [sub_dotProduct,neg_eq_iff_eq_neg.mp (mul_left_cancel₀ (D.av_ne hi) hh),thrice]

theorem switch (hi : i ∈ D.side m) (hk : k ∈ D.side m) (hl : l ∈ D.side m)
    (hik : i ≠ k) (ha : D.av i = D.av k) (hal : D.av l = -D.av i) :
    (D.aw i - D.aw k) • (D.W l - D.W i) = D.av i • (D.U i - D.U k) := by
  have ht : b i ∈ D.host := mem_hull b hi.1.1
  apply sub_eq_zero.mp
  apply signal (D.thin (D.modest hi hk hik ha)) (D.ugap hi hk) (D.ulive hi hk hik ha)
  · exact D.gap.sub_mem (D.gap.smul_mem _ (D.wgap hl hi)) (D.gap.smul_mem _ (D.ugap hi hk))
  rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,
    D.invert hi hl hal ht,D.twin hi hk hik ha ht,delta,D.eq_time hi ht,D.eq_time hk ht,
    ← ha,← mul_sub,← sub_dotProduct,sub_self]

theorem no_three (hi : i ∈ D.side m) (hk : k ∈ D.side m) (hl : l ∈ D.side m)
    (hik : i ≠ k) (hil : i ≠ l) (hkl : k ≠ l) (ha : D.av i = D.av k) : False := by
  let X := b l
  let E := X *ᵥ D.lead m
  have ht : X ∈ D.host := mem_hull b hl.1.1
  have hz : D.delta i k X = 0 := by
    exact not_not.mp fun h => ((D.value hi.1 hk.1 hik hl.1.1).mp h).elim hil.symm hkl.symm
  have hn : D.delta l i X ≠ 0 := (D.value hl.1 hi.1 hil.symm hl.1.1).mpr (.inl rfl)
  have he : D.U k ⬝ᵥ E = D.U i ⬝ᵥ E := by
    have hu := sub_eq_zero.mp hz
    rw [D.eq_time hi ht,D.eq_time hk ht,← ha] at hu
    exact (mul_left_cancel₀ (D.av_ne hi) hu).symm
  have hg : D.U l ⬝ᵥ E = D.U i ⬝ᵥ E := by
    obtain ⟨r,hr⟩ := align (D.thin (D.modest hi hk hik ha)) (D.ugap hi hk)
      (by intro h; exact D.ulive hi hk hik ha (by rw [h,zero_dotProduct])) (D.ugap hl hi)
    rw [← sub_eq_zero,← sub_dotProduct,← hr,smul_dotProduct,sub_dotProduct,he,sub_self,smul_zero]
  have hw : D.W i ⬝ᵥ E = 0 :=
    (mul_eq_zero.mp ((D.twin hi hk hik ha ht).trans hz)).resolve_left (D.distinct hi hk hik ha)
  have hu : D.W l ⬝ᵥ E = 0 := by
    have hh := D.same_tone hl.1 hi.1 ht
    rw [D.eq_tone hl ht,D.eq_tone hi ht,hw,mul_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left (D.av_ne hl)
  have hal : D.av l = -D.av i := by
    refine Scalar.opposite (D.av_ne hl) (D.av_ne hi) ?_
    intro h
    exact hn (by rw [delta,D.eq_time hl ht,D.eq_time hi ht,h,hg,sub_self])
  have h1 := D.channel1 hi hk ht
  have h2 := D.channel2 hl hi ht
  rw [he,← sub_mul] at h1
  rw [hu,hw,mul_zero,mul_zero,sub_zero,add_zero] at h2
  have hd : D.delta l i X = D.av i * (D.U i ⬝ᵥ E) := by
    rw [delta,D.eq_time hl ht,D.eq_time hi ht,hg,hal,neg_mul,thrice]
  have hh := congrArg (fun q => q ⬝ᵥ X *ᵥ D.lead o) (D.switch hi hk hl hik ha hal)
  rw [smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,h2,
    eq_neg_of_add_eq_zero_left h1,mul_neg,mul_left_comm,← hd,← mul_neg] at hh
  exact hn (no_double (mul_left_cancel₀ (D.distinct hi hk hik ha) hh.symm))

theorem capacity : (D.side m).ncard ≤ 2 := by
  by_contra! h
  obtain ⟨i,k,l,hi,hk,hl,hik,hil,hkl⟩ := (Set.two_lt_ncard_iff (Set.toFinite _)).mp h
  by_cases ha : D.av i = D.av k
  · exact D.no_three hi hk hl hik hil hkl ha
  by_cases ha' : D.av i = D.av l
  · exact D.no_three hi hl hk hil hik hkl.symm ha'
  have he := Scalar.opposite (D.av_ne hk) (D.av_ne hi) (Ne.symm ha)
  have he' := Scalar.opposite (D.av_ne hl) (D.av_ne hi) (Ne.symm ha')
  exact D.no_three hk hl hi hkl hik.symm hil.symm (he.trans he'.symm)

theorem counts : (D.side m).ncard = 2 ∧ D.ridge.ncard = 4 := by
  have hh : D.ridge ⊆ D.side m ∪ D.side n := fun _ hi => D.split hi
  have hu := (Set.ncard_le_ncard hh).trans (Set.ncard_union_le _ _)
  have := D.ridge_size
  have := D.capacity
  have hn : (D.side n).ncard ≤ 2 := D.flip.capacity
  omega

theorem pairon (hi : i ∈ D.side m) : ∃ k ∈ D.side m, i ≠ k := by
  obtain ⟨j,k,hjk,h⟩ := Set.ncard_eq_two.mp D.counts.1
  rw [h] at hi ⊢
  rcases hi with h'|h'
  · exact ⟨k,Or.inr rfl,by rw [show i = j from h']; exact hjk⟩
  exact ⟨j,Or.inl rfl,by rw [show i = k from h']; exact hjk.symm⟩

theorem pairs : ∃ i ∈ D.side m, ∃ k ∈ D.side m, i ≠ k := by
  obtain ⟨i,hi,h'⟩ := D.left
  exact ⟨i,⟨D.circuit_ridge hi,h'⟩,D.pairon ⟨D.circuit_ridge hi,h'⟩⟩

theorem covered : D.ridge ∪ D.spare = D.regular := by
  ext i
  simp only [FiveLeaves.ridge,FiveLeaves.spare,Set.mem_union,Set.mem_inter_iff,Set.mem_sdiff]
  tauto

theorem one_more : ∃ k, D.spare = {k} := by
  have hh := D.five.ge.trans (show D.regular.ncard ≤ D.ridge.ncard + D.spare.ncard by
    conv => lhs;rw [← D.covered]
    exact Set.ncard_union_le _ _)
  rw [D.counts.2] at hh
  exact Set.ncard_eq_one.mp (Nat.le_antisymm D.one_spare (by omega))

theorem enough : 3 ≤ finrank F₃ (hull b D.ridge) := by
  have hh := width_union b D.ridge D.spare
  rw [D.covered,D.regular_width] at hh
  have := (width_le b D.spare).trans D.one_spare
  change 3 ≤ width b D.ridge
  omega

theorem silence (hi : i ∈ D.side m) (hk : k ∈ D.side m) (hik : i ≠ k)
    (hz : ∀ i ∈ D.ridge, ∀ X ∈ D.host, D.tone i X = 0)
    (hX : X ∈ D.host) : D.time i X = -D.time k X := by
  have hw (l) (hl : l ∈ D.side m) (Y) (hY : Y ∈ D.host) : D.W l ⬝ᵥ Y *ᵥ D.lead m = 0 :=
    (mul_eq_zero.mp ((D.eq_tone hl hY).symm.trans (hz l hl.1 Y hY))).resolve_left (D.av_ne hl)
  have ht : b i ∈ D.host := mem_hull b hi.1.1
  have hh := D.channel2 hi hk ht
  rw [hw i hi _ ht,hw k hk _ ht,mul_zero,mul_zero,sub_zero,add_zero] at hh
  have hn : (D.W i - D.W k) ⬝ᵥ b i *ᵥ D.lead o ≠ 0 := by
    rw [hh]; exact (D.value hi.1 hk.1 hik hi.1.1).mpr (.inl rfl)
  have ha := Scalar.opposite (D.av_ne hi) (D.av_ne hk) (by
    intro he
    exact hn (by rw [D.weq hi hk hik he,sub_self,zero_dotProduct]))
  have h : D.levels m ≠ ⊤ := by
    intro h
    obtain ⟨Y,hY,he⟩ := h.ge (show b i *ᵥ D.lead o ∈ (⊤ : Lines F₃) from Submodule.mem_top)
    change Y *ᵥ D.lead m = b i *ᵥ D.lead o at he
    exact hn (by rw [← he,sub_dotProduct,hw i hi _ hY,hw k hk _ hY,sub_self])
  obtain ⟨t,he⟩ := align (D.thin h) (D.wgap hi hk)
    (by intro h';exact hn (by rw [h',zero_dotProduct])) (D.ugap hi hk)
  have hu : D.U i ⬝ᵥ X *ᵥ D.lead m = D.U k ⬝ᵥ X *ᵥ D.lead m := by
    rw [← sub_eq_zero,← sub_dotProduct,← he,smul_dotProduct,sub_dotProduct,
      hw i hi _ hX,hw k hk _ hX,sub_self,smul_zero]
  rw [D.eq_time hi hX,D.eq_time hk hX,ha,neg_mul,hu]

theorem echo : ∃ i ∈ D.ridge, ∃ X ∈ D.host, D.tone i X ≠ 0 := by
  by_contra! hz
  obtain ⟨i,hi,k,hk,hik⟩ := D.pairs
  obtain ⟨l,hl,j,hj,hlj⟩ := D.flip.pairs
  have hi' : b i ∈ D.host := mem_hull b hi.1.1
  have hn := (D.value hi.1 hk.1 hik hi.1.1).mpr (.inl rfl)
  have he (r) (hr : r ∈ D.side n) : D.time k (b i) = D.time r (b i) := by
    apply sub_eq_zero.mp
    have hkr : k ≠ r := fun h => D.off hk (h.symm ▸ hr.2)
    exact not_not.mp fun h => ((D.value hk.1 hr.1 hkr hi.1.1).mp h).elim hik
      (fun h => D.off hi (h.symm ▸ hr.2))
  have hs : D.time l (b i) = -D.time j (b i) := D.flip.silence hl hj hlj hz hi'
  rw [← he _ hl,← he _ hj] at hs
  exact hn (by rw [delta,D.silence hi hk hik hz hi',hs.symm,sub_self])

end Gauge

namespace Axes

variable (D : Axes a b c P s f m n o)
include D

theorem marked_others (h : D.levels m = ⊤) (hi : i ∈ D.spare) :
    ∃ j k, D.mark j ∧ D.mark k ∧ D.source j = D.source n ∧ D.source k = D.source o := by
  obtain ⟨j,k,hj,hk,hjk⟩ := D.two_marks D.hf hi
  rcases D.all_sources _ hj.1 with h'|h'|h'
  · exact (D.shrink_at hj h' h).elim
  · rcases D.all_sources _ hk.1 with h''|h''|h''
    · exact (D.shrink_at hk h'' h).elim
    · exact (hjk (h'.trans h''.symm)).elim
    exact ⟨j,k,hj,hk,h',h''⟩
  rcases D.all_sources _ hk.1 with h''|h''|h''
  · exact (D.shrink_at hk h'' h).elim
  · exact ⟨k,j,hk,hj,h'',h'⟩
  exact (hjk (h'.trans h''.symm)).elim

theorem short_others (h : D.levels m = ⊤) (hi : i ∈ D.spare) :
    D.levels n ≠ ⊤ ∧ D.levels o ≠ ⊤ := by
  obtain ⟨_,_,hj,hk,he,he'⟩ := D.marked_others h hi
  exact ⟨D.cycle.shrink_at hj he,D.cycle.cycle.shrink_at hk he'⟩

end Axes

namespace Ribbon

variable (D : Ribbon a b c P s f)
include D

theorem spare_kills (hj : D.mark j) (hi : i ∈ D.spare)
    (hh : ∀ k ∈ D.ridge, D.lead j ∈ D.source k) (hx : x ∈ D.source j) : b i *ᵥ x = 0 := by
  have he : ¬ D.usable j := fun h =>
    let ⟨_,hk,hk'⟩ := D.escapes h
    hk' (hh _ hk)
  have hn : ∃ X ∈ hull b D.spare, X *ᵥ D.lead j = 0 ∧ X ≠ 0 := by
    by_contra! h
    exact he ⟨hj,h⟩
  obtain ⟨X,hX,hx',hX'⟩ := hn
  have hs : D.spare = {i} := by
    obtain ⟨j,hj⟩ := Set.ncard_eq_one.mp (Nat.le_antisymm D.one_spare
      (by simpa using Set.ncard_le_ncard (Set.singleton_subset_iff.mpr hi)))
    exact hj.trans (by rw [show i = j from hj.le hi])
  rw [hs,show hull b {i} = F₃ ∙ (b i) from by simp [hull]] at hX
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hX
  have hr : r ≠ 0 := fun h => hX' (by rw [h,zero_smul])
  rw [smul_mulVec,smul_eq_zero_iff_right hr] at hx'
  obtain ⟨t,ht⟩ := mem_span_singleton.mp ((D.generated hj.1.1).le hx)
  rw [← ht,mulVec_smul,hx',smul_zero]

end Ribbon

namespace Gauge

variable (D : Gauge a b c P s f m n o x y v w)
include D

theorem loud : D.levels m = ⊤ ∨ D.levels n = ⊤ := by
  by_contra! h
  obtain ⟨i,hi,X,hX,hn⟩ := D.echo
  obtain ⟨k,hk,_⟩ := D.pairs
  obtain ⟨j,hj,_⟩ := D.flip.pairs
  obtain ⟨Y,hY,he⟩ := (D.full_shadow h.1 h.2).ge (D.stamp hX n)
  have he' : D.tone j X = D.tone j Y := by
    change D.flip.tone j X = D.flip.tone j Y
    rw [D.flip.eq_tone hj hX,D.flip.eq_tone hj hY.1,
      show X *ᵥ D.lead n = Y *ᵥ D.lead n from he.symm]
  exact hn (by rw [D.same_tone hi hj.1 hX,he',D.same_tone hj.1 hk.1 hY.1,
    D.eq_tone hk hY.1,show Y *ᵥ D.lead m = 0 from hY.2,dotProduct_zero,mul_zero])

theorem others (h : D.levels m = ⊤) : D.levels n ≠ ⊤ ∧ D.levels o ≠ ⊤ := by
  obtain ⟨i,hi⟩ := D.one_more
  exact D.short_others h (hi.ge (Set.mem_singleton _))

theorem dark (h : D.levels m = ⊤) (hi : i ∈ D.spare) : b i *ᵥ D.lead o = 0 := by
  obtain ⟨_,j,_,hj,_,he⟩ := D.marked_others h hi
  apply D.spare_kills hj hi _ (he.ge (D.point D.ho.1.1).1)
  intro k hk
  exact (span_singleton_le_iff_mem _ _).mpr (D.center hk)
    ((D.generated D.ho.1).le (he.le (D.point hj.1.1.1).1))

theorem gap_at (hm : D.levels m ≠ ⊤) (ho : D.levels o ≠ ⊤) (hp : p ∈ D.gap)
    (hq : q ∈ D.levels o) : p ⬝ᵥ q = 0 :=
  (normal_mem.mp hp) _ ((D.swap.cycle.full_shadow hm ho).ge hq)

theorem low (hm : D.levels m ≠ ⊤) (ho : D.levels o ≠ ⊤)
    (hi : i ∈ D.side m) (hk : k ∈ D.side m) (hX : X ∈ D.host) :
    D.aw i * (D.U i ⬝ᵥ X *ᵥ D.lead m) = D.aw k * (D.U k ⬝ᵥ X *ᵥ D.lead m) ∧
    D.aw i * (D.W i ⬝ᵥ X *ᵥ D.lead m) - D.aw k * (D.W k ⬝ᵥ X *ᵥ D.lead m) =
      D.delta i k X := by
  have h1 := D.channel1 hi hk hX
  have h2 := D.channel2 hi hk hX
  rw [D.gap_at hm ho (D.ugap hi hk) (D.stamp hX o),zero_add] at h1
  rw [D.gap_at hm ho (D.wgap hi hk) (D.stamp hX o),zero_add] at h2
  exact ⟨sub_eq_zero.mp h1,h2⟩

theorem low_equal (hm : D.levels m ≠ ⊤) (ho : D.levels o ≠ ⊤)
    (hi : i ∈ D.side m) (hk : k ∈ D.side m) (hX : X ∈ D.host)
    (hz : D.tone i X = 0) : D.delta i k X = 0 := by
  have hu (j) (hj : j ∈ D.side m) : D.W j ⬝ᵥ X *ᵥ D.lead m = 0 :=
    (mul_eq_zero.mp ((D.eq_tone hj hX).symm.trans
      ((D.same_tone hj.1 hi.1 hX).trans hz))).resolve_left (D.av_ne hj)
  rw [← (D.low hm ho hi hk hX).2,hu i hi,hu k hk,mul_zero,mul_zero,sub_zero]

theorem low_inside (hm : D.levels m ≠ ⊤) (ho : D.levels o ≠ ⊤)
    (hi : i ∈ D.side m) (hX : X ∈ D.host) (hx : X *ᵥ D.lead m ∈ D.levels o) :
    D.tone i X = 0 := by
  obtain ⟨k,hk,hik⟩ := D.pairon hi
  rw [D.eq_tone hi hX]
  apply mul_eq_zero_of_right
  by_cases ha : D.av i = D.av k
  · have hh := D.twin hi hk hik ha hX
    rw [delta,D.eq_time hi hX,D.eq_time hk hX,← ha,← mul_sub,← sub_dotProduct,
      D.gap_at hm ho (D.ugap hi hk) hx,mul_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left (D.distinct hi hk hik ha)
  have he := Scalar.opposite (D.av_ne hk) (D.av_ne hi) (Ne.symm ha)
  rw [← D.invert hi hk he hX,D.gap_at hm ho (D.wgap hk hi) hx]

theorem low_silent (hm : D.levels m ≠ ⊤) (ho : D.levels o ≠ ⊤)
    (hi : i ∈ D.side m) (hX : X ∈ D.host) (hz : D.tone i X = 0) : D.time i X = 0 := by
  obtain ⟨k,hk,hik⟩ := D.pairon hi
  have he := sub_eq_zero.mp (D.low_equal hm ho hi hk hX hz)
  rw [D.eq_time hi hX,D.eq_time hk hX] at he
  rw [D.eq_time hi hX]
  by_cases ha : D.av i = D.av k
  · rw [← ha] at he
    have hh := (D.low hm ho hi hk hX).1
    rw [← mul_left_cancel₀ (D.av_ne hi) he,← sub_eq_zero,← sub_mul] at hh
    exact mul_eq_zero_of_right _ ((mul_eq_zero.mp hh).resolve_left (D.distinct hi hk hik ha))
  have hs := Scalar.opposite (D.av_ne hk) (D.av_ne hi) (Ne.symm ha)
  have hn : D.W k - D.W i ≠ 0 := by
    intro h
    obtain ⟨j,hj,Y,hY,hn⟩ := D.echo
    exact hn (by rw [D.same_tone hj hi.1 hY,D.eq_tone hi hY,← D.invert hi hk hs hY,h,
      zero_dotProduct,mul_zero])
  obtain ⟨r,hr⟩ := align (D.thin hm) (D.wgap hk hi) hn (D.ugap hk hi)
  have hu : D.U k ⬝ᵥ X *ᵥ D.lead m = D.U i ⬝ᵥ X *ᵥ D.lead m := by
    have hw := (mul_eq_zero.mp ((D.eq_tone hi hX).symm.trans hz)).resolve_left (D.av_ne hi)
    rw [← sub_eq_zero,← sub_dotProduct,← hr,smul_dotProduct,D.invert hi hk hs hX,hw,smul_zero]
  rw [hs,neg_mul,hu] at he
  exact no_double he.symm

theorem upper (h : D.levels m = ⊤) (hi : i ∈ D.side m) (hk : k ∈ D.side m)
    (hik : i ≠ k) : D.av k = -D.av i ∧ D.W k - D.W i = D.W i := by
  have he := Scalar.opposite (D.av_ne hk) (D.av_ne hi) (fun ha => D.modest hi hk hik ha.symm h)
  refine ⟨he,sub_eq_zero.mp ?_⟩
  rw [← dotProduct_eq_zero_iff]
  intro t
  obtain ⟨X,hX,hx⟩ := h.ge (show t ∈ (⊤ : Lines F₃) from Submodule.mem_top)
  rw [show t = X *ᵥ D.lead m from hx.symm,sub_dotProduct,D.invert hi hk he hX,sub_self]

theorem high (h : D.levels m = ⊤) (hi : i ∈ D.side m) (hk : k ∈ D.side m)
    (hik : i ≠ k) (hX : X ∈ D.host) : D.delta k i X = D.W i ⬝ᵥ X *ᵥ D.lead o := by
  obtain ⟨r,hr⟩ := D.inactive_row h
  have hh := D.channel2 hk hi hX
  rw [(D.upper h hi hk hik).2,hr _ hi,hr _ hk,mul_assoc r (D.av k),mul_assoc r (D.av i),
    ← D.eq_tone hk hX,← D.eq_tone hi hX,D.same_tone hi.1 hk.1 hX,sub_self,add_zero] at hh
  exact hh.symm

theorem part_host (hX : X ∈ hull b D.ridge) : X ∈ D.host :=
  hull_mono b Set.inter_subset_left hX

theorem hide_two (r v w : V F₃) :
    ∃ X ∈ hull b D.ridge, X ≠ 0 ∧ r ⬝ᵥ X *ᵥ v = 0 ∧ r ⬝ᵥ X *ᵥ w = 0 := by
  let L := hull b D.ridge
  let F := pairing (dy v r)
  let G := pairing (dy w r)
  have hl : 3 ≤ finrank F₃ L := D.enough
  have hh := dim_map F L
  have ht := dim_map G (L ⊓ F.ker)
  have hf := (L.map F).finrank_le
  have hg := ((L ⊓ F.ker : Family F₃).map G).finrank_le
  rw [finrank_self] at hf hg
  obtain ⟨X,hX,hX'⟩ := nonzero_of_dim (A := (L ⊓ F.ker) ⊓ G.ker) (by omega)
  have he (q : V F₃) : X ∈ (pairing (dy q r)).ker ↔ r ⬝ᵥ X *ᵥ q = 0 := by
    change trace (dy q r * X) = 0 ↔ _
    rw [trace_mul_comm,dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
  exact ⟨X,hX.1.1,hX',(he v).mp hX.1.2,(he w).mp hX.2⟩

theorem hide_o (h : D.levels m = ⊤) :
    ∃ X ∈ hull b D.ridge, X ≠ 0 ∧ X *ᵥ D.lead o = 0 := by
  let L := hull b D.ridge
  let F := BasisCase.pick (D.lead o)
  have ht : L.map F ≠ ⊤ := fun he => (D.others h).2
    (top_unique (he.ge.trans (Submodule.map_mono (hull_mono b Set.inter_subset_left))))
  have hd := finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr ht)
  rw [finrank_top,dimV] at hd
  have hl : 3 ≤ finrank F₃ L := D.enough
  have hh := dim_map F L
  obtain ⟨X,hX,hX'⟩ := nonzero_of_dim (A := L ⊓ F.ker) (by omega)
  exact ⟨X,hX.1,hX',hX.2⟩

theorem complement (h : D.levels m = ⊤) (hi : i ∈ D.spare) (p : V F₃) :
    ∃ t : F₃, ∀ X ∈ hull b D.ridge, X *ᵥ p - t • (X *ᵥ D.lead o) ∈ D.target i := by
  have hh : D.lead o ∉ D.source i := by
    intro ht
    have hc := D.coordinate hi _ ht
    rw [D.dark h hi,mulVec_zero,mulVec_zero] at hc
    exact (D.point D.ho.1.1).2 hc.symm
  have he : D.source i ⊔ F₃ ∙ (D.lead o) = ⊤ := by
    have hlt : D.source i < D.source i ⊔ F₃ ∙ (D.lead o) :=
      lt_of_le_not_ge le_sup_left (fun hn => hh (hn (mem_sup_right (mem_span_singleton_self _))))
    have hd := finrank_lt_finrank_of_lt hlt
    rw [D.source_dim hi.1] at hd
    exact Submodule.eq_of_le_of_finrank_le le_top (by rw [finrank_top,dimV]; exact hd)
  obtain ⟨q,hq,r,hr,hp⟩ := mem_sup.mp (he.ge (show p ∈ (⊤ : Lines F₃) from Submodule.mem_top))
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp hr
  refine ⟨t,fun X hX => ?_⟩
  rw [← hp,mulVec_add,mulVec_smul,add_sub_cancel_right]
  exact D.in_target hi hX hq

theorem pitch (h : D.levels m = ⊤) (hs : j ∈ D.spare)
    (hi : i ∈ D.side m) (hY : Y ∈ hull b D.ridge) (hn : Y ≠ 0)
    (ho : Y *ᵥ D.lead o = 0) : D.W i ⬝ᵥ Y *ᵥ D.lead m ≠ 0 := by
  intro hz
  have hy := D.part_host hY
  have ht : D.tone i Y = 0 := by rw [D.eq_tone hi hy,hz,mul_zero]
  have h2 : Y *ᵥ D.lead n ≠ 0 := fun h' => hn (D.cycle.nonzero hy h' ho)
  obtain ⟨t,hc⟩ := D.complement h hs (D.lead n)
  have he := hc _ hY
  rw [ho,smul_zero,sub_zero] at he
  obtain ⟨u,hu,l,hl,hul⟩ := D.flip.pairs
  have hu' : b u ∈ hull b D.ridge := mem_hull b hu.1
  obtain ⟨r,hr⟩ := align (D.target_small hs) he h2 (hc _ hu')
  let X := b u - r • Y
  have hx : X ∈ D.host := D.host.sub_mem (D.part_host hu') (D.host.smul_mem r hy)
  have hg : X *ᵥ D.lead n ∈ D.levels o := by
    have hu := D.stamp (D.part_host hu') o
    rw [show X = b u - r • Y from rfl,sub_mulVec,smul_mulVec,hr,sub_sub_cancel]
    exact (D.levels o).smul_mem t hu
  obtain ⟨hm,ho'⟩ := D.others h
  have hh : D.tone i X = 0 := (D.same_tone hi.1 hu.1 hx).trans (D.flip.low_inside hm ho' hu hx hg)
  have hi' : D.tone i (b u) = 0 := by
    rw [D.eq_tone hi hx,show X = b u - r • Y from rfl,sub_mulVec,smul_mulVec,
      dotProduct_sub,dotProduct_smul,hz,smul_zero,sub_zero] at hh
    exact (D.eq_tone hi (D.part_host hu')).trans hh
  exact ((D.value hu.1 hl.1 hul hu.1.1).mpr (.inl rfl)) (D.flip.low_equal hm ho' hu hl
    (D.part_host hu') ((D.same_tone hu.1 hi.1 (D.part_host hu')).trans hi'))

theorem through (h : D.levels m = ⊤) (hi : i ∈ D.side m)
    (hX : X ∈ hull b D.ridge) (hm : D.W i ⬝ᵥ X *ᵥ D.lead m = 0)
    (ho : D.W i ⬝ᵥ X *ᵥ D.lead o = 0) :
    ∃ t : F₃, X *ᵥ D.lead m = t • (X *ᵥ D.lead o) := by
  obtain ⟨j,hj⟩ := D.one_more
  have hs : j ∈ D.spare := hj.ge (Set.mem_singleton _)
  obtain ⟨t,hc⟩ := D.complement h hs (D.lead m)
  obtain ⟨Y,hY,hn,hy⟩ := D.hide_o h
  have he := hc _ hY
  rw [hy,smul_zero,sub_zero] at he
  refine ⟨t,sub_eq_zero.mp ?_⟩
  apply signal (D.target_small hs) he (p := Y *ᵥ D.lead m) (r := D.W i) _ (hc _ hX)
  · rw [dotProduct_comm,dotProduct_sub,dotProduct_smul,hm,ho,smul_zero,sub_zero]
  rw [dotProduct_comm]
  exact D.pitch h hs hi hY hn hy

theorem paused (h : D.levels m = ⊤) (hi : i ∈ D.side m) (hX : X ∈ hull b D.ridge)
    (hm : D.W i ⬝ᵥ X *ᵥ D.lead m = 0) (ho : D.W i ⬝ᵥ X *ᵥ D.lead o = 0) : D.time i X = 0 := by
  obtain ⟨k,hk,hik⟩ := D.pairon hi
  obtain ⟨r,hr⟩ := D.inactive_row h
  have hx := D.part_host hX
  have hh := D.channel1 hk hi hx
  have hd := (D.high h hi hk hik hx).trans ho
  rw [hr _ hi,hr _ hk,mul_assoc r (D.av k),mul_assoc r (D.av i),← D.eq_time hk hx,
    ← D.eq_time hi hx,← mul_sub,show D.time k X - D.time i X = 0 from hd,mul_zero,add_zero] at hh
  obtain ⟨t,ht⟩ := D.through h hi hX hm ho
  have hu : D.U k ⬝ᵥ X *ᵥ D.lead m = D.U i ⬝ᵥ X *ᵥ D.lead m := by
    rw [← sub_eq_zero,← sub_dotProduct,ht,dotProduct_smul,hh,smul_zero]
  have he := sub_eq_zero.mp hd
  rw [D.eq_time hk hx,(D.upper h hi hk hik).1,neg_mul,hu,← D.eq_time hi hx] at he
  exact no_double he

theorem impossible (h : D.levels m = ⊤) : False := by
  obtain ⟨i,hi,_⟩ := D.pairs
  obtain ⟨X,hX,hn,hm,ho⟩ := D.hide_two (D.W i) (D.lead m) (D.lead o)
  have hx := D.part_host hX
  have ht := D.paused h hi hX hm ho
  have he (k) (hk : k ∈ D.ridge) : D.time k X = 0 := by
    rcases D.split hk with hk|hk
    · by_cases hik : i = k
      · exact hik ▸ ht
      exact (sub_eq_zero.mp ((D.high h hi hk hik hx).trans ho)).trans ht
    have hu : D.tone i X = 0 := by rw [D.eq_tone hi hx,hm,mul_zero]
    exact D.flip.low_silent (D.others h).1 (D.others h).2 hk hx ((D.same_tone hk.1 hi.1 hx).trans hu)
  exact hn (D.separated hx hX fun k hk j hj => (he k hk).trans (he j hj).symm)

end Gauge

theorem Axes.no_fork (D : Axes a b c P s f m n o) (hm : D.occurs m) (hn : D.occurs n) : False := by
  obtain ⟨_,_,_,_,G⟩ := Fork.gauge ⟨D,hm,hn⟩
  exact G.loud.elim G.impossible G.flip.impossible

namespace Axes

variable (D : Axes a b c P s f m n o)
include D

theorem shade (ha : D.label i ∉ F₃ ∙ D.label m) :
    D.channel (D.label i) ≤ D.source n ⊔ D.source o := by
  obtain ⟨y,hy,hy'⟩ := Ribbon.dual ha
  have hh : D.network.map (BasisCase.pick y) ≤ D.source n ⊔ D.source o := by
    refine D.cover_level (y := y) fun l hl hly => ?_
    rcases D.all_sources _ hl with h|h|h
    · obtain ⟨t,ht⟩ := mem_span_singleton.mp (D.rainbow D.rich D.hm hl h.symm)
      exact (hly (by rw [← ht,smul_dotProduct,hy,smul_zero])).elim
    · exact mem_sup_left (h.le (D.point hl.1.1).1)
    exact mem_sup_right (h.le (D.point hl.1.1).1)
  intro x hx
  have he : dy x (D.label i) *ᵥ y ∈ D.source n ⊔ D.source o := hh ⟨_,D.via.mp hx,rfl⟩
  rw [dy_project] at he
  exact ((D.source n ⊔ D.source o : Lines F₃).smul_mem_iff hy').mp he

theorem overlap (hm : D.label i ∉ F₃ ∙ D.label m) (hn : D.label i ∉ F₃ ∙ D.label n) :
    D.channel (D.label i) ≤ D.source o := by
  intro x hx
  obtain ⟨r,t,he⟩ := D.cycle.two (D.shade hm hx)
  have hh := D.swap.shade hn hx
  rw [he] at hh
  have hu := (Submodule.add_mem_iff_left _ (smul_mem _ _ (mem_sup_right (D.point D.ho.1.1).1))).mp hh
  have hr : r = 0 := by_contra fun hr =>
    D.swap.independent (((D.source m ⊔ D.source o : Lines F₃).smul_mem_iff hr).mp hu)
  rw [he,hr,zero_smul,zero_add]
  exact smul_mem _ _ (D.point D.ho.1.1).1

theorem bare (hm : D.label i ∉ F₃ ∙ D.label m) (hn : D.label i ∉ F₃ ∙ D.label n)
    (ho : D.label i ∉ F₃ ∙ D.label o) (hx : x ∈ D.channel (D.label i)) : x = 0 := by
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp ((D.generated D.ho.1).le (D.overlap hm hn hx))
  have hh := D.cycle.cycle.shade ho hx
  have hr : r = 0 := by_contra fun hr =>
    D.cycle.cycle.independent (((D.source m ⊔ D.source n : Lines F₃).smul_mem_iff hr).mp hh)
  rw [hr,zero_smul]

theorem single_shade (hi : i ∈ D.ridge) (hn : D.label i ∉ F₃ ∙ D.label m)
    (ho : D.label i ∉ F₃ ∙ D.label n) : i ∈ D.circuit := by
  by_contra h
  have hh := finrank_mono ((D.through ⟨hi.1,h⟩).trans (D.overlap hn ho))
  rw [D.source_dim hi.1,D.one_source D.ho.1] at hh
  omega

end Axes

namespace Ribbon

variable (D : Ribbon a b c P s f)
include D

theorem shift (h : D.pair k i Y) {r : F₃} (hr : r • D.label k = D.label i)
    (v) : D.stack v Y = dy
      (trace (b i*Y) • r • (a i *ᵥ v) + trace (b k*Y) • (a k *ᵥ v)) (D.label k) := by
  rw [D.stack_eq,D.two_sum _ h]
  change trace (b i*Y) • dy (a i *ᵥ v) (D.label i) +
    trace (b k*Y) • dy (a k *ᵥ v) (D.label k) = _
  simp only [← hr,dy,vecMulVec_smul,add_vecMulVec,smul_vecMulVec]

theorem empty_channel (hi : i ∈ D.ridge) (h : D.pair k i Y)
    (hl : D.label i ∈ F₃ ∙ D.label k) (hz : ∀ x ∈ D.channel (D.label k), x = 0) :
    ∃ B : M F₃, finrank F₃ B.mulVecLin.ker ≤ 1 ∧
      ∀ X ∈ D.host, trace (X*Y) = 0 → ∀ x ∈ D.source i, B *ᵥ X *ᵥ x = 0 := by
  obtain ⟨r,hr⟩ := mem_span_singleton.mp hl
  have he (v) (hv : v ∈ P) (X) (hX : X ∈ D.host) :
      trace (b i*Y) • (c i - r • c k) *ᵥ X *ᵥ a i *ᵥ v = trace (X*Y) • v := by
    have hu := D.closed hv Y
    rw [D.shift h hr] at hu
    have h₀ := hz _ (D.via.mpr hu)
    have h₁ : ∑ l ∈ D.regular.toFinset, trace (b l*Y) • D.transit f l v = 0 := by
      rw [← D.stack_eq,D.shift h hr,h₀,dy,zero_vecMulVec]
    obtain ⟨F,hF⟩ := D.interpolate D.hf hX
    have ht := D.aligned_sum D.hf hv hF Y
    simp only [smul_sub,sum_sub_distrib,← map_smul F,← map_sum F,h₁,map_zero,sub_zero] at ht
    rw [D.two_sum _ h] at ht
    have hu := congrArg ((c k).mulVecLin.comp X.mulVecLin) h₀
    simp only [map_add,map_smul,map_zero,LinearMap.comp_apply,mulVecLin_apply] at hu
    rw [sub_mulVec,smul_mulVec,smul_sub,eq_neg_of_add_eq_zero_left hu,sub_neg_eq_add]
    exact ht
  let B := c i - r • c k
  have hy := h.2.2.2.1
  refine ⟨B,?_,?_⟩
  · have hh : P ≤ B.mulVecLin.range := fun v hv =>
      ⟨_,smul_right_injective _ hy (he v hv _ (mem_hull b hi.1))⟩
    have hd := finrank_mono hh
    have hu := B.mulVecLin.finrank_range_add_finrank_ker
    rw [D.plane] at hd
    rw [dimV] at hu
    change finrank F₃ B.mulVecLin.range + finrank F₃ B.mulVecLin.ker = 3 at hu
    change 2 ≤ finrank F₃ B.mulVecLin.range at hd
    omega
  rintro X hX he' _ ⟨v,hv,rfl⟩
  exact (smul_eq_zero_iff_right hy).mp (by
    change trace (b i * Y) • (c i - r • c k) *ᵥ X *ᵥ a i *ᵥ v = 0
    rw [he _ hv _ hX,he',zero_smul])

end Ribbon

namespace Axes

variable (D : Axes a b c P s f m n o)
include D

theorem one_bare (hi : i ∈ D.ridge) (hk : k ∈ D.circuit) (he : D.source i = D.source n ⊔ D.source o)
    (hl : D.label i ∈ F₃ ∙ D.label k) (hm : D.label k ∉ F₃ ∙ D.label m)
    (hn : D.label k ∉ F₃ ∙ D.label n) (ho : D.label k ∉ F₃ ∙ D.label o) : i = k := by
  by_contra hik
  obtain ⟨Y,hy,hu⟩ := D.sector hk hi.1 hik
  obtain ⟨B,hB,h⟩ := D.empty_channel hi ⟨hk,hi.1,hik,hy,hu⟩ hl (fun _ hx => D.bare hm hn ho hx)
  let L := D.host ⊓ (pairing Y).ker
  let F := BasisCase.pick (D.lead n)
  let G := BasisCase.pick (D.lead o)
  have hc : finrank F₃ D.host = 4 := D.regular_width
  have hh := dim_map (pairing Y) D.host
  have ht := (D.host.map (pairing Y)).finrank_le
  rw [finrank_self] at ht
  have hl : 3 ≤ finrank F₃ L := by
    change finrank F₃ (D.host.map (pairing Y)) + finrank F₃ L = finrank F₃ D.host at hh
    omega
  have hb (p) (hp : p ∈ D.source i) : L.map (BasisCase.pick p) ≤ B.mulVecLin.ker := by
    rintro _ ⟨X,hX,rfl⟩
    exact h _ hX.1 (by rw [trace_mul_comm]; exact hX.2) _ hp
  have hf : finrank F₃ (L.map F) ≤ 1 :=
    (finrank_mono (hb _ (he.ge (mem_sup_left (D.point D.hn.1.1).1)))).trans hB
  have hg : finrank F₃ ((L ⊓ F.ker : Family F₃).map G) ≤ 1 :=
    (finrank_mono ((Submodule.map_mono inf_le_left).trans
      (hb _ (he.ge (mem_sup_right (D.point D.ho.1.1).1))))).trans hB
  have := dim_map F L
  have := dim_map G (L ⊓ F.ker)
  obtain ⟨X,hX,hX'⟩ := nonzero_of_dim (A := (L ⊓ F.ker) ⊓ G.ker) (by omega)
  exact hX' (D.cycle.nonzero hX.1.1.1 hX.1.2 hX.2)

theorem signs_at (ha : D.label n ∉ F₃ ∙ D.label m) (hi : i ∈ s)
    (hm : D.label i ∉ F₃ ∙ D.label m) (hn : D.label i ∉ F₃ ∙ D.label n) :
    D.label i ∈ F₃ ∙ (D.label m + D.label n) ∨ D.label i ∈ F₃ ∙ (D.label m - D.label n) := by
  have hh : Apart F₃ (D.label m) (D.label n) := ⟨D.label_ne,ha⟩
  obtain ⟨r,t,he⟩ := hh.expand (D.full_flag D.hf) (D.tag_space D.hm.1.1)
    (D.tag_space D.hn.1.1) (D.tag_space hi)
  have hr : r ≠ 0 := fun h => hn (mem_span_singleton.mpr ⟨t,by rw [he,h,zero_smul,zero_add]⟩)
  have ht : t ≠ 0 := fun h => hm (mem_span_singleton.mpr ⟨r,by rw [he,h,zero_smul,add_zero]⟩)
  rcases Scalar.signs _ _ hr ht with rfl|rfl
  · exact Or.inl (mem_span_singleton.mpr ⟨_,(smul_add _ _ _).trans he.symm⟩)
  exact Or.inr (mem_span_singleton.mpr ⟨r,by rw [smul_sub,he,neg_smul,sub_eq_add_neg]⟩)

end Axes

/-- A circuit with one distinguished position in the plane of the last two axes,
all the other labelled positions carrying the first painted colour. -/
structure Harp (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃)
    (m n o j : I) : Prop extends Axes a b c P s f m n o where
  hj : j ∈ toAxes.toRibbon.circuit
  anchor : toAxes.toRibbon.toFiveLeaves.source j =
    toAxes.toRibbon.toFiveLeaves.source n ⊔ toAxes.toRibbon.toFiveLeaves.source o
  off_m : toAxes.toRibbon.label j ∉ F₃ ∙ toAxes.toRibbon.label m
  on_m : ∀ i ∈ toAxes.toRibbon.toFiveLeaves.ridge, i ≠ j →
    i ∈ toAxes.toRibbon.circuit ∧ toAxes.toRibbon.label i ∈ F₃ ∙ toAxes.toRibbon.label m

namespace Axes

variable (D : Axes a b c P s f m n o)
include D

def three (D : Axes a b c P s f m n o) :=
    D.label n ∉ F₃ ∙ D.label m ∧ D.label o ∉ F₃ ∙ D.label n ∧ D.label o ∉ F₃ ∙ D.label m

theorem fourth (h : D.three) (hi : i ∈ s) (hk : k ∈ s) (hk' : D.label k ≠ 0)
    (him : D.label i ∉ F₃ ∙ D.label m) (hin : D.label i ∉ F₃ ∙ D.label n)
    (hio : D.label i ∉ F₃ ∙ D.label o) (hkm : D.label k ∉ F₃ ∙ D.label m)
    (hkn : D.label k ∉ F₃ ∙ D.label n) (hko : D.label k ∉ F₃ ∙ D.label o) :
    D.label i ∈ F₃ ∙ D.label k := by
  rcases D.signs_at h.1 hi him hin with a|a <;>
    rcases D.signs_at h.1 hk hkm hkn with b|b
  · exact Twin.line_of_mem (Twin.one _ _) b hk' a
  · rcases D.signs_at h.1 D.ho.1.1 h.2.2 h.2.1 with c|c
    · exact (hio (Twin.line_of_mem (Twin.one _ _) c D.cycle.cycle.label_ne a)).elim
    exact (hko (Twin.line_of_mem (Twin.one _ _) c D.cycle.cycle.label_ne b)).elim
  · rcases D.signs_at h.1 D.ho.1.1 h.2.2 h.2.1 with c|c
    · exact (hko (Twin.line_of_mem (Twin.one _ _) c D.cycle.cycle.label_ne b)).elim
    exact (hio (Twin.line_of_mem (Twin.one _ _) c D.cycle.cycle.label_ne a)).elim
  exact Twin.line_of_mem (Twin.one _ _) b hk' a

theorem contains (h : D.three) : D.occurs m ∨ D.occurs n ∨ D.occurs o := by
  by_contra! hh
  obtain ⟨i,hi,k,hk,hik⟩ := D.rich
  exact hik (D.fourth h hk.1.1 hi.1.1 (D.tag (D.circuit_ridge hi))
    (fun h => hh.1 ⟨_,hk,h⟩) (fun h => hh.2.1 ⟨_,hk,h⟩) (fun h => hh.2.2 ⟨_,hk,h⟩)
    (fun h => hh.1 ⟨_,hi,h⟩) (fun h => hh.2.1 ⟨_,hi,h⟩) (fun h => hh.2.2 ⟨_,hi,h⟩))

theorem three_turn (h : D.three) : D.cycle.three :=
  ⟨h.2.1,fun h' => h.2.2 (Twin.other_eq D.label_ne h'),
    fun h' => h.1 (Twin.other_eq D.label_ne h')⟩

theorem three_coupled (h : D.three) (hi : i ∈ D.ridge) : i ∈ D.circuit := by
  by_cases hm : D.label i ∈ F₃ ∙ D.label m
  · have hh := Twin.other_eq (D.tag hi) hm
    exact D.cycle.single_shade hi (fun hn => h.1 (Twin.other_eq D.label_ne
      (mem_span_singleton_trans hh hn))) (fun ho => h.2.2 (Twin.other_eq D.label_ne
      (mem_span_singleton_trans hh ho)))
  by_cases hn : D.label i ∈ F₃ ∙ D.label n
  · exact D.cycle.cycle.single_shade hi (fun ho => h.2.1 (Twin.other_eq D.cycle.label_ne
      (mem_span_singleton_trans (Twin.other_eq (D.tag hi) hn) ho))) hm
  exact D.single_shade hi hm hn

theorem other : ∃ j ∈ D.circuit, D.label j ∉ F₃ ∙ D.label m := by
  by_contra! hh
  obtain ⟨i,hi,k,hk,hik⟩ := D.rich
  exact hik (mem_span_singleton_trans (hh _ hk) (Twin.other_eq (D.tag (D.circuit_ridge hi)) (hh _ hi)))

theorem harp (h : D.three) (hm : D.occurs m) : ∃ j, Harp a b c P s f m n o j := by
  obtain ⟨j,hj,hj'⟩ := D.other
  have hn (l) (hl : l ∈ D.circuit) : D.label l ∉ F₃ ∙ D.label n :=
    fun h => D.no_fork hm ⟨_,hl,h⟩
  have ho (l) (hl : l ∈ D.circuit) : D.label l ∉ F₃ ∙ D.label o :=
    fun h => D.swap.cycle.no_fork hm ⟨_,hl,h⟩
  refine ⟨j,D,hj,D.force_plane hm (D.circuit_ridge hj) hj',hj',fun i hi hij =>
    ⟨D.three_coupled h hi,by_contra fun him => hij ?_⟩⟩
  have hc := D.three_coupled h hi
  exact D.one_bare hi hj (D.force_plane hm hi him)
    (D.fourth h hi.1.1 hj.1.1 (D.tag (D.circuit_ridge hj))
      him (hn _ hc) (ho _ hc) hj' (hn _ hj) (ho _ hj)) hj' (hn _ hj) (ho _ hj)

end Axes

/-- A common two-dimensional calculation for three configurations of five
positions. The input maps agree on P modulo a line. The output maps
take values in P. For each X the differences of their compositions on P
are scalar. For each pair, the scalar detects the first position and
vanishes on the other positions outside the pair. -/
structure PlaneAction (P : Lines F₃) (G : Set I) (v : V F₃) (H : Family F₃)
    (b A C : I → M F₃) (δ : I → I → M F₃ → F₃) : Prop where
  plane : finrank F₃ P = 2
  size : 3 ≤ G.ncard
  members : ∀ {i}, i ∈ G → b i ∈ H
  close : ∀ {i k q}, i ∈ G → k ∈ G → q ∈ P → A i *ᵥ q - A k *ᵥ q ∈ F₃ ∙ v
  result : ∀ {i}, i ∈ G → ∀ x : V F₃, C i *ᵥ x ∈ P
  chord : ∀ {i k q X}, i ∈ G → k ∈ G → q ∈ P → X ∈ H →
    C i *ᵥ X *ᵥ A i *ᵥ q - C k *ᵥ X *ᵥ A k *ᵥ q = δ i k X • q
  loud : ∀ {i k}, i ∈ G → k ∈ G → i ≠ k → δ i k (b i) ≠ 0
  mute : ∀ {i k l}, i ∈ G → k ∈ G → l ∈ G → l ≠ i → l ≠ k → δ i k (b l) = 0

namespace PlaneAction

variable {G : Set I} {H : Family F₃} {A C : I → M F₃} {δ : I → I → M F₃ → F₃}
variable (D : PlaneAction P G v H b A C δ)
include D

def Fills (P : Lines F₃) (v : V F₃) (A : M F₃) :=
  ∀ x : V F₃, ∃ q ∈ P, ∃ t : F₃, x = A *ᵥ q + t • v

omit [Fintype I] in
theorem vary (hi : i ∈ G) (hk : k ∈ G) (hq : q ∈ P) (hX : X ∈ H)
    (hx : X *ᵥ v = 0) :
    (C i - C k) *ᵥ X *ᵥ A k *ᵥ q = δ i k X • q := by
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (D.close hi hk hq)
  have he := congrArg X.mulVecLin hr
  rw [map_smul,map_sub,mulVecLin_apply,mulVecLin_apply,mulVecLin_apply,
    show X *ᵥ v = 0 from hx,smul_zero] at he
  rw [← D.chord hi hk hq hX,sub_mulVec,sub_eq_zero.mp he.symm]

omit [Fintype I] in
theorem line_input (hi : i ∈ G) (hk : k ∈ G) :
    ∃ q ∈ P, q ≠ 0 ∧ A i *ᵥ q = A k *ᵥ q := by
  let F := (A i - A k).mulVecLin
  have he : P.map F ≤ F₃ ∙ v := by
    rintro _ ⟨q,hq,rfl⟩
    change (A i - A k) *ᵥ q ∈ F₃ ∙ v
    rw [sub_mulVec]
    exact D.close hi hk hq
  have ht := dim_map F P
  rw [D.plane] at ht
  have hh := (finrank_mono he).trans (Twin.one _ v)
  obtain ⟨q,hq,hq'⟩ := nonzero_of_dim (K := F₃) (A := P ⊓ F.ker) (by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,add_zero] at ht
    rw [ht] at hh
    exact Nat.not_succ_le_self _ hh)
  exact ⟨q,hq.1,hq',sub_eq_zero.mp (by rw [← sub_mulVec]; exact hq.2)⟩

omit [Fintype I] in
theorem displaced (hi : i ∈ G) (hk : k ∈ G) (hik : i ≠ k) :
    C i ≠ C k := by
  intro he
  obtain ⟨q,hq,hq',hh⟩ := D.line_input hi hk
  have hu := D.chord hi hk hq (D.members hi)
  rw [he,hh,sub_self] at hu
  exact hq' ((smul_eq_zero_iff_right (D.loud hi hk hik)).mp hu.symm)

theorem third (i k : I) : ∃ l ∈ G, l ≠ i ∧ l ≠ k := by
  by_contra! h
  have ht : G ⊆ {i,k} := by
    intro l hl
    exact or_iff_not_imp_left.mpr fun hn => h _ hl hn
  have hh := D.size.trans (Set.ncard_le_ncard ht)
  have := Set.ncard_insert_le i ({k} : Set I)
  rw [Set.ncard_singleton] at this
  omega

omit [Fintype I] in
theorem same_chord (hi : i ∈ G) (hk : k ∈ G) (ht : Fills P v (A k)) (hX : X ∈ H)
    (hx : X *ᵥ v = 0) (he : δ i k X = 0) (x : V F₃) :
    (C i - C k) *ᵥ X *ᵥ x = 0 := by
  obtain ⟨q,hq,r,rfl⟩ := ht x
  rw [mulVec_add,mulVec_smul,hx,smul_zero,add_zero,D.vary hi hk hq hX hx,he,zero_smul]

omit [Fintype I] in
theorem onto (hi : i ∈ G) (hk : k ∈ G)
    (hX : X ∈ H) (hx : X *ᵥ v = 0)
    (hd : δ i k X ≠ 0) :
    finrank F₃ (C i - C k).mulVecLin.ker ≤ 1 := by
  let B := C i - C k
  have ha : P ≤ B.mulVecLin.range := by
    intro q hq
    refine ⟨(δ i k X)⁻¹ • (X *ᵥ A k *ᵥ q),?_⟩
    rw [map_smul,mulVecLin_apply,show B = C i - C k from rfl,
      D.vary hi hk hq hX hx,inv_smul_smul₀ hd]
  have hh := finrank_mono ha
  have he := B.mulVecLin.finrank_range_add_finrank_ker
  rw [D.plane] at hh
  rw [dimV] at he
  have he' : finrank F₃ B.mulVecLin.range + finrank F₃ B.mulVecLin.ker = 3 := he
  exact Nat.le_of_add_le_add_left ((Nat.add_le_add_right hh _).trans he'.le : 2 + _ ≤ 2 + 1)

omit [Fintype I] in
theorem vanish (hi : i ∈ G) (hk : k ∈ G) (hl : l ∈ G)
    (hp : Fills P v (A k)) (hB : finrank F₃ (C i - C k).mulVecLin.ker ≤ 1)
    (hY : Y ∈ H) (hy : Y *ᵥ v = 0) (hd : δ i k Y = 0) :
    δ l k Y = 0 := by
  by_contra hn
  let L := (C i - C k).mulVecLin.ker
  let G := (C l - C k).mulVecLin
  have he : P ≤ L.map G := by
    intro q hq
    refine ⟨(δ l k Y)⁻¹ • (Y *ᵥ A k *ᵥ q),
      L.smul_mem _ (D.same_chord hi hk hp hY hy hd _),?_⟩
    rw [map_smul,mulVecLin_apply,D.vary hl hk hq hY hy,
      inv_smul_smul₀ hn]
  have hh := (finrank_mono he).trans ((Submodule.finrank_map_le _ _).trans hB)
  rw [D.plane] at hh
  exact Nat.not_succ_le_self _ hh

omit [Fintype I] in
theorem slope (hi : i ∈ G) (hk : k ∈ G)
    (hp : Fills P v (A k)) (hX : X ∈ H) (hx : X *ᵥ v = 0) (hd : δ i k X ≠ 0)
    (hY : Y ∈ H) (hy : Y *ᵥ v = 0) (hy' : Y ≠ 0) (hdy : δ i k Y = 0)
    (hl : l ∈ G) :
    ∃ r : F₃, C l - C k = r • (C i - C k) := by
  have hB := D.onto hi hk hX hx hd
  have hdl := D.vanish hi hk hl hp hB hY hy hdy
  obtain ⟨u,hu⟩ : ∃ u, Y *ᵥ u ≠ 0 := by
    by_contra! h
    exact hy' (Matrix.ext_of_mulVec_single (fun i => by rw [h,zero_mulVec]))
  let r := δ i k X
  have hr : r ≠ 0 := hd
  refine ⟨(δ l k X) * r⁻¹,?_⟩
  apply Matrix.ext_of_mulVec_single
  intro t
  let z : V F₃ := Pi.single t (1 : F₃)
  let B := C i - C k
  let G := C l - C k
  let q := r⁻¹ • B *ᵥ z
  have hq : q ∈ P := P.smul_mem _ (by
    rw [show B = C i - C k from rfl,sub_mulVec]
    exact P.sub_mem (D.result hi z) (D.result hk z))
  have hg : z - X *ᵥ A k *ᵥ q ∈ B.mulVecLin.ker := by
    change B *ᵥ _ = 0
    rw [mulVec_sub,D.vary hi hk hq hX hx]
    exact sub_eq_zero.mpr (smul_inv_smul₀ hr (B *ᵥ z)).symm
  obtain ⟨a,ha⟩ := Gauge.align hB (D.same_chord hi hk hp hY hy hdy u) hu hg
  have hh := congrArg G.mulVecLin ha
  rw [map_smul,map_sub,mulVecLin_apply,mulVecLin_apply,mulVecLin_apply,
    D.same_chord hl hk hp hY hy hdl,D.vary hl hk hq hX hx,smul_zero] at hh
  rw [smul_mulVec,mul_smul]
  exact sub_eq_zero.mp hh.symm

omit [Fintype I] in
theorem at_zero (hi : i ∈ G) (hk : k ∈ G) (hl : l ∈ G)
    {r : F₃} (hr : C i - C k = r • (C l - C k))
    (hX : X ∈ H) (hd : δ l k X = 0)
    (hq : q ∈ P) (he : A l *ᵥ q = A k *ᵥ q) :
    C i *ᵥ X *ᵥ (A i *ᵥ q - A k *ᵥ q) = (δ i k X) • q := by
  have hh := D.chord hl hk hq hX
  rw [he,← sub_mulVec,hd,zero_smul] at hh
  have ht : C i *ᵥ X *ᵥ A k *ᵥ q = C k *ᵥ X *ᵥ A k *ᵥ q := by
    rw [← sub_eq_zero,← sub_mulVec,hr,smul_mulVec,hh,smul_zero]
  rw [mulVec_sub,mulVec_sub,ht,D.chord hi hk hq hX]

omit [Fintype I] in
theorem intercept (hi : i ∈ G) (hk : k ∈ G) (hl : l ∈ G)
    (hik : i ≠ k) (hil : i ≠ l) {r : F₃}
    (hr : C i - C k = r • (C l - C k))
    (hY : Y ∈ H)
    (h0 : ∀ {i k}, i ∈ G → k ∈ G → δ i k Y = 0) : C i *ᵥ Y *ᵥ v = 0 := by
  obtain ⟨q,hq,hq',he⟩ := D.line_input hl hk
  obtain ⟨t,ht⟩ := mem_span_singleton.mp (D.close hi hk hq)
  have hz : t ≠ 0 := by
    intro hz
    have hh := D.at_zero hi hk hl hr (D.members hi) (D.mute hl hk hi hil hik) hq he
    rw [← ht,hz,zero_smul,mulVec_zero,mulVec_zero] at hh
    exact hq' ((smul_eq_zero_iff_right (D.loud hi hk hik)).mp hh.symm)
  have hh := D.at_zero hi hk hl hr hY (h0 hl hk) hq he
  rw [← ht,mulVec_smul,mulVec_smul,h0 hi hk,zero_smul] at hh
  exact (smul_eq_zero_iff_right hz).mp hh

omit [Fintype I] in
theorem crush (hi : i ∈ G) (hk : k ∈ G) (hp : Fills P v (A k)) (hY : Y ∈ H)
    (h0 : ∀ {i k}, i ∈ G → k ∈ G → δ i k Y = 0)
    (hi' : C i *ᵥ Y *ᵥ v = 0) (hk' : C k *ᵥ Y *ᵥ v = 0)
    (x : V F₃) : (C i - C k) *ᵥ Y *ᵥ x = 0 := by
  obtain ⟨q,hq,t,rfl⟩ := hp x
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (D.close hi hk hq)
  have hh := D.chord hi hk hq hY
  rw [eq_add_of_sub_eq hr.symm,mulVec_add,mulVec_smul,mulVec_add,mulVec_smul,hi',smul_zero,
    zero_add,h0 hi hk,zero_smul] at hh
  rw [sub_mulVec,mulVec_add,mulVec_smul,mulVec_add,mulVec_add,mulVec_smul,mulVec_smul,
    hi',hk',smul_zero,add_zero,add_zero,hh]

omit [Fintype I] in
theorem on_kernel (hi : i ∈ G) (hk : k ∈ G) (hl : l ∈ G)
    (hik : i ≠ k) (hil : i ≠ l) (hlk : l ≠ k) {r : F₃}
    (hr : C l - C k = r • (C i - C k)) (hp : Fills P v (A k))
    (hY : Y ∈ H)
    (h0 : ∀ {i k}, i ∈ G → k ∈ G → δ i k Y = 0) :
    C i *ᵥ Y *ᵥ v = 0 ∧ ∀ x : V F₃, (C i - C k) *ᵥ Y *ᵥ x = 0 := by
  have hr' : r ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at hr
    exact D.displaced hl hk hlk (sub_eq_zero.mp hr)
  have he : C i - C k = r⁻¹ • (C l - C k) := by
    rw [hr,inv_smul_smul₀ hr']
  have hi' := D.intercept hi hk hl hik hil he hY h0
  have hl' := D.intercept hl hk hi hlk hil.symm hr hY h0
  have hk' : C k *ᵥ Y *ᵥ v = 0 := by
    have hr1 : r ≠ 1 := by
      intro hz
      rw [hz,one_smul] at hr
      exact D.displaced hl hi hil.symm (sub_left_inj.mp hr)
    have hg := congrArg (fun B => B *ᵥ Y *ᵥ v) hr
    conv at hg => rhs; rw [smul_mulVec,sub_mulVec,hi']
    rw [sub_mulVec,hl'] at hg
    apply neg_eq_zero.mp
    apply (smul_eq_zero_iff_right (sub_ne_zero.mpr hr1)).mp
    rw [sub_smul,one_smul]
    simpa only [zero_sub] using sub_eq_zero.mpr hg.symm
  exact ⟨hi', D.crush hi hk hp hY h0 hi' hk'⟩

end PlaneAction

omit [Fintype I] in
theorem zero_on_subspace (L : Family F₃) (hu : 2 ≤ finrank F₃ L) (U : M F₃) :
    ∃ Y ∈ L, Y ≠ 0 ∧ trace (Y * U) = 0 := by
  let F := pairing U
  have hh := dim_map F L
  have ht := (L.map F).finrank_le
  rw [finrank_self] at ht
  obtain ⟨Y,hY,hY'⟩ := nonzero_of_dim (A := L ⊓ F.ker) (by omega)
  exact ⟨Y,hY.1,hY',by rw [trace_mul_comm]; exact hY.2⟩

omit [Fintype I] in
theorem equal_on_subspace (L : Family F₃) (hu : 2 ≤ finrank F₃ L)
    (test : I → M F₃) (i k : I) :
    ∃ Y ∈ L, Y ≠ 0 ∧ trace (Y * test i) - trace (Y * test k) = 0 := by
  obtain ⟨Y,hY,hy,h⟩ := zero_on_subspace L hu (test i - test k)
  exact ⟨Y,hY,hy,by rwa [← trace_sub,← mul_sub]⟩

/-- Three distinct coordinate functionals cannot have their input
differences in a fixed line and their output differences in another
fixed line. Modulo the output line all three pairwise differences
would be multiples of the same evaluation. -/
theorem three_outputs {A B C : I → M F₃} {z : V F₃} {σ : I → M F₃ → F₃}
    (hP : finrank F₃ P = 2) (hq : q ∈ P) (hq' : q ≠ 0) (ht : 3 ≤ t.ncard)
    (hi : ∀ ⦃i⦄, i ∈ t → σ i (B i) ≠ 0)
    (hk : ∀ ⦃i k⦄, i ∈ t → k ∈ t → i ≠ k → σ i (B k) = 0)
    (ha : ∀ ⦃i k⦄, i ∈ t → k ∈ t → ∀ ⦃w⦄, w ∈ P → A i *ᵥ w - A k *ᵥ w ∈ F₃ ∙ z)
    (hc : ∀ ⦃i k⦄, i ∈ t → k ∈ t → ∀ y, (C i - C k) *ᵥ y ∈ F₃ ∙ q)
    (he : ∀ ⦃i k l⦄, i ∈ t → k ∈ t → l ∈ t → ∀ ⦃w⦄, w ∈ P →
      C i *ᵥ B l *ᵥ A i *ᵥ w - C k *ᵥ B l *ᵥ A k *ᵥ w =
        (σ i (B l) - σ k (B l)) • w) : False := by
  obtain ⟨w,hw,hw'⟩ := pair_inside hP.ge hq hq'
  have hu {i k} (h : i ∈ t) (h' : k ∈ t) (hn : i ≠ k) :
      ∀ ⦃l⦄, l ∈ t → (σ i (B l) = σ k (B l) ↔ C i *ᵥ B l *ᵥ z ∈ F₃ ∙ q) := by
    obtain ⟨r,hr⟩ := mem_span_singleton.mp (ha h h' hw)
    have hz {l} (hl : l ∈ t) :
        σ i (B l) = σ k (B l) ↔ r • (C i *ᵥ B l *ᵥ z) ∈ F₃ ∙ q := by
      have hh := he h h' hl hw
      rw [eq_add_of_sub_eq hr.symm,mulVec_add,mulVec_smul,mulVec_add,
        mulVec_smul,add_sub_assoc,← sub_mulVec] at hh
      rw [← Submodule.add_mem_iff_left _ (hc h h' (B l *ᵥ A k *ᵥ w)),hh]
      exact ⟨fun h0 => by rw [h0,sub_self,zero_smul];exact zero_mem _,
        fun h0 => by_contra fun hn => hw'.2 (((F₃ ∙ q).smul_mem_iff (sub_ne_zero.mpr hn)).mp h0)⟩
    have hr' : r ≠ 0 := by
      intro h0
      have hh := (hz h).mpr (by rw [h0,zero_smul];exact zero_mem _)
      exact hi h (hh.trans (hk h' h hn.symm))
    exact fun _ hl => (hz hl).trans ((F₃ ∙ q).smul_mem_iff hr')
  obtain ⟨i,k,l,h₁,h₂,h₃,hik,hil,hkl⟩ := (Set.two_lt_ncard_iff (Set.toFinite _)).mp ht
  have hg := (hu h₃ h₂ hkl.symm h₁).mp ((hk h₃ h₁ hil.symm).trans (hk h₂ h₁ hik.symm).symm)
  have hh := hc h₁ h₃ (B i *ᵥ z)
  rw [sub_mulVec] at hh
  have he := (Submodule.sub_mem_iff_left _ hg).mp hh
  exact hi h₁ (((hu h₁ h₂ hik h₁).mpr he).trans (hk h₂ h₁ hik.symm))

namespace Harp

variable (D : Harp a b c P s f m n o j)
include D

abbrev gang (D : Harp a b c P s f m n o j) := D.ridge \ {j}

theorem gang_size : 3 ≤ D.gang.ncard := by
  rw [gang,Set.ncard_sdiff_singleton_of_mem (D.circuit_ridge D.hj)]
  have := D.ridge_size
  omega

theorem trio : ∃ i k l, i ∈ D.gang ∧ k ∈ D.gang ∧ l ∈ D.gang ∧ i ≠ k ∧ i ≠ l ∧ k ≠ l :=
  (Set.two_lt_ncard_iff (Set.toFinite _)).mp D.gang_size

theorem color (hi : i ∈ D.gang) : D.label i ∈ F₃ ∙ D.label m := (D.on_m _ hi.1 hi.2).2

theorem current (hi : i ∈ D.gang) : i ∈ D.circuit := (D.on_m _ hi.1 hi.2).1

theorem plays : D.occurs m :=
  let ⟨_,_,_,hi,_⟩ := D.trio
  ⟨_,D.current hi,D.color hi⟩

theorem avoid_n : D.label j ∉ F₃ ∙ D.label n := fun h => D.no_fork D.plays ⟨_,D.hj,h⟩
theorem avoid_o : D.label j ∉ F₃ ∙ D.label o := fun h => D.swap.cycle.no_fork D.plays ⟨_,D.hj,h⟩

theorem tuned (hi : i ∈ D.gang) : ∃ Y, D.pair j i Y ∧ trace (b j * Y) = 1 := by
  obtain ⟨Y,hy,h⟩ := D.sector D.hj hi.1.1 hi.2
  have he : trace (b j * Y) ≠ 0 := by
    intro hz
    refine (Ribbon.other D.toRibbon hi.1.1 hy (fun l hl hli => ?_)).2 (D.current hi)
    by_cases hj : l = j
    · exact hj.symm ▸ hz
    exact h _ hl hli hj
  refine ⟨(trace (b j * Y))⁻¹ • Y,⟨D.hj,hi.1.1,hi.2,?_,?_⟩,?_⟩
  · rw [mul_smul_comm,trace_smul,smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero he) hy
  · intro l hl hli hlj
    rw [mul_smul_comm,trace_smul,h _ hl hli hlj,smul_zero]
  rw [mul_smul_comm,trace_smul,smul_eq_mul,inv_mul_cancel₀ he]

def test (D : Harp a b c P s f m n o j) (i : I) :=
    if hi : i ∈ D.gang then (D.tuned hi).choose else 0

theorem tune (hi : i ∈ D.gang) : D.pair j i (D.test i) ∧ trace (b j * D.test i) = 1 := by
  rw [test,dite_eq_left hi]
  exact (D.tuned hi).choose_spec

abbrev sigma (D : Harp a b c P s f m n o j) (i : I) (X : M F₃) := trace (X * D.test i)

theorem loud (hi : i ∈ D.gang) : D.sigma i (b i) ≠ 0 := (D.tune hi).1.2.2.2.1

theorem mute (hi : i ∈ D.gang) (hk : k ∈ D.gang) (hik : i ≠ k) : D.sigma i (b k) = 0 :=
  (D.tune hi).1.2.2.2.2 _ hk.1.1 hik.symm hk.2

theorem mute_spare (hi : i ∈ D.gang) (hk : k ∈ D.spare) : D.sigma i (b k) = 0 :=
  (D.tune hi).1.2.2.2.2 _ hk.1 (D.ridge_ne hk hi.1).symm (D.ridge_ne hk (D.circuit_ridge D.hj)).symm

def ratio (D : Harp a b c P s f m n o j) (i : I) :=
    if hi : i ∈ D.gang then (mem_span_singleton.mp (D.color hi)).choose else 0
abbrev scale (D : Harp a b c P s f m n o j) (i : I) := D.sigma i (b i) * D.ratio i
abbrev input (D : Harp a b c P s f m n o j) (i : I) := D.scale i • a i
abbrev output (D : Harp a b c P s f m n o j) (i : I) := (D.ratio i)⁻¹ • c i - c m

theorem ratio_eq (hi : i ∈ D.gang) : D.ratio i • D.label m = D.label i := by
  rw [ratio,dite_eq_left hi]
  exact (mem_span_singleton.mp (D.color hi)).choose_spec

theorem ratio_ne (hi : i ∈ D.gang) : D.ratio i ≠ 0 :=
  fun h => D.tag hi.1 (by rw [← D.ratio_eq hi,h,zero_smul])

theorem scale_ne (hi : i ∈ D.gang) : D.scale i ≠ 0 := mul_ne_zero (D.loud hi) (D.ratio_ne hi)

theorem score (hi : i ∈ D.gang) (q : V F₃) :
    D.stack q (D.test i) =
      dy (D.input i *ᵥ q) (D.label m) + dy (a j *ᵥ q) (D.label j) := by
  rw [D.stack_eq,D.two_sum _ (D.tune hi).1,(D.tune hi).2,one_smul]
  change D.sigma i (b i) • dy (a i *ᵥ q) (D.label i) + _ = _
  rw [← D.ratio_eq hi,input,scale,smul_mulVec,dy,dy,vecMulVec_smul,smul_vecMulVec,mul_smul]

theorem one_color : D.channel (D.label m) = D.source m := by
  obtain ⟨i,_,_,hi,_⟩ := D.trio
  have hh : D.channel (D.label m) ≤ D.channel (D.label i) := by
    intro x hx
    rw [D.via,← D.ratio_eq hi,dy,vecMulVec_smul]
    exact smul_mem D.network _ (D.via.mp hx)
  exact (Submodule.eq_of_le_of_finrank_le (D.in_channel D.hm)
    ((finrank_mono hh).trans (by rw [D.one_source D.hm.1];exact D.narrow (D.current hi)))).symm

theorem close_pair (hi : i ∈ D.gang) (hk : k ∈ D.gang) (hq : q ∈ P) :
    D.input i *ᵥ q - D.input k *ᵥ q ∈ D.source m := by
  have hh := D.network.sub_mem (D.closed hq (D.test i)) (D.closed hq (D.test k))
  rw [D.score hi,D.score hk,add_sub_add_right_eq_sub] at hh
  rw [← D.one_color,D.via,dy,sub_vecMulVec]
  exact hh

theorem result (hi : i ∈ D.gang) (x : V F₃) : D.output i *ᵥ x ∈ P := by
  have hh : f ᵥ* D.output i = 0 := by
    rw [output,vecMul_sub,vecMul_smul]
    change (D.ratio i)⁻¹ • D.label i - D.label m = 0
    rw [← D.ratio_eq hi,inv_smul_smul₀ (D.ratio_ne hi),sub_self]
  apply (normal_normal P).le
  rw [D.hf]
  rintro t ht
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp ht
  rw [dotProduct_smul,dotProduct_comm,dotProduct_mulVec,hh,zero_dotProduct,smul_zero]

theorem solo (hi : i ∈ D.gang) (hq : q ∈ P)
    {F : M F₃ →ₗ[F₃] V F₃} (hF : D.Aligned f X F) :
    (D.output i + c m) *ᵥ X *ᵥ D.input i *ᵥ q + c j *ᵥ X *ᵥ a j *ᵥ q -
      F (D.stack q (D.test i)) = D.sigma i X • q := by
  have ht := D.aligned_sum D.hf hq hF (D.test i)
  simp only [smul_sub,sum_sub_distrib,← map_smul F,← map_sum F,← D.stack_eq] at ht
  rw [D.two_sum _ (D.tune hi).1,(D.tune hi).2,one_smul] at ht
  rw [output,sub_add_cancel,input,smul_mulVec,smul_mulVec,mulVec_smul,mulVec_smul,
    scale,mul_smul,smul_comm (D.ratio i)⁻¹ (D.sigma i (b i)),inv_smul_smul₀ (D.ratio_ne hi)]
  exact ht

theorem finish_m {F : M F₃ →ₗ[F₃] V F₃} (hF : D.Aligned f X F)
    (hx : x ∈ D.source m) : F (dy x (D.label m)) = c m *ᵥ X *ᵥ x := by
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp ((D.generated D.hm.1).le hx)
  rw [dy,smul_vecMulVec,map_smul,mulVec_smul,mulVec_smul]
  exact congrArg (r • ·) (hF m D.hm.1)

theorem chord (hi : i ∈ D.gang) (hk : k ∈ D.gang) (hq : q ∈ P) (hX : X ∈ D.host) :
    D.output i *ᵥ X *ᵥ D.input i *ᵥ q - D.output k *ᵥ X *ᵥ D.input k *ᵥ q =
      (D.sigma i X - D.sigma k X) • q := by
  obtain ⟨F,hF⟩ := D.interpolate D.hf hX
  rw [sub_smul,← D.solo hi hq hF,← D.solo hk hq hF,sub_sub_sub_comm,
    add_sub_add_right_eq_sub,← map_sub,D.score hi,D.score hk,add_sub_add_right_eq_sub,
    dy,dy,← sub_vecMulVec]
  have hh := D.finish_m hF (D.close_pair hi hk hq)
  rw [dy] at hh
  rw [hh,add_mulVec,add_mulVec,mulVec_sub,mulVec_sub]
  abel

theorem turn : Harp a b c P s f m o n j :=
  ⟨D.cycle.swap.cycle.cycle,D.hj,by rw [sup_comm]; exact D.anchor,D.off_m,D.on_m⟩

theorem away (hi : i ∈ D.gang) : D.lead m ∉ D.source i := by
  rintro ⟨q,hq,he⟩
  have hh : D.input i *ᵥ q ∈ D.source m := by
    rw [input,smul_mulVec,show a i *ᵥ q = D.lead m from he]
    exact smul_mem _ _ (D.point D.hm.1.1).1
  have ht := D.closed hq (D.test i)
  rw [D.score hi] at ht
  have hu := (Submodule.add_mem_iff_right _ (D.via.mp (D.in_channel D.hm hh))).mp ht
  have hz := D.bare D.off_m D.avoid_n D.avoid_o (D.via.mpr hu)
  have hn : q ≠ 0 := by
    intro h
    exact D.mark_ne (by rw [← he,h,mulVecLin_apply,mulVec_zero])
  exact D.tag_live (D.circuit_ridge D.hj) hq hn (by rw [FiveLeaves.transit,hz,dy,zero_vecMulVec])

theorem fill (hi : i ∈ D.gang) (x : V F₃) :
    ∃ q ∈ P, ∃ t : F₃, x = D.input i *ᵥ q + t • D.lead m := by
  have he : D.source i ⊔ F₃ ∙ (D.lead m) = ⊤ := by
    have hlt : D.source i < D.source i ⊔ F₃ ∙ (D.lead m) :=
      lt_of_le_not_ge le_sup_left (fun hn => D.away hi (hn (mem_sup_right (mem_span_singleton_self _))))
    have hd := finrank_lt_finrank_of_lt hlt
    rw [D.source_dim hi.1.1] at hd
    exact Submodule.eq_of_le_of_finrank_le le_top (by rw [finrank_top,dimV]; exact hd)
  obtain ⟨_,⟨q,hq,rfl⟩,u,hu,hx⟩ := mem_sup.mp (he.ge (show x ∈ (⊤ : Lines F₃) from Submodule.mem_top))
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp hu
  refine ⟨(D.scale i)⁻¹ • q,P.smul_mem _ hq,t,?_⟩
  rw [input,smul_mulVec,mulVec_smul,smul_inv_smul₀ (D.scale_ne hi)]
  exact hx.symm

theorem quiet (hX : X ∈ D.host) (h : ∀ i ∈ D.gang, D.sigma i X = 0) :
    X ∈ hull b D.spare := by
  let t := D.regular \ {j}
  obtain ⟨w,rfl⟩ := (sum_image _ _).ge (D.lump D.hj hX)
  rw [Fintype.linearCombination_apply]
  apply sum_mem
  intro k _
  have hk : k.val ∈ t := k.property
  by_cases hk' : k.val ∈ labels c P s
  swap
  · exact smul_mem _ _ (mem_hull b (show k.val ∈ D.spare from ⟨hk.1,hk'⟩))
  have hi : k.val ∈ D.gang := ⟨⟨hk.1,hk'⟩,hk.2⟩
  have he := h k.val hi
  rw [sigma,Fintype.linearCombination_apply,sum_mul,trace_sum] at he
  have he' : (∑ l : t, trace (w l • onSet b t l * D.test k.val)) = 0 := by
    refine Eq.trans ?_ he
    exact sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)
  rw [sum_eq_single k (fun l _ hl => by
      rw [smul_mul_assoc,trace_smul,show trace (onSet b t l * D.test k.val) = 0 from
        (D.tune hi).1.2.2.2.2 _ l.property.1 (fun e => hl (Subtype.ext e)) l.property.2,smul_zero])
      (fun he => (he (mem_univ k)).elim),smul_mul_assoc,trace_smul] at he'
  rw [(smul_eq_zero_iff_left (D.loud hi)).mp he',zero_smul]
  exact zero_mem _

theorem equal_all (hX : X ∈ D.host) (h : ∀ i ∈ D.gang, ∀ k ∈ D.gang, D.sigma i X = D.sigma k X) :
    X ∈ hull b (insert j D.spare) := by
  obtain ⟨k,_,_,hk,_⟩ := D.trio
  have hh : X - D.sigma k X • b j ∈ hull b D.spare := by
    apply D.quiet (D.host.sub_mem hX (D.host.smul_mem _ (mem_hull b D.hj.1)))
    intro i hi
    rw [sigma,sub_mul,trace_sub,smul_mul_assoc,trace_smul,(D.tune hi).2,smul_eq_mul,mul_one]
    exact sub_eq_zero.mpr (h _ hi _ hk)
  exact (Submodule.sub_mem_iff_left _ (smul_mem _ (D.sigma k X) (mem_hull b (Set.mem_insert j D.spare)))).mp
    (hull_mono b (Set.subset_insert _ _) hh)

theorem plane_action : PlaneAction P D.gang (D.lead m) D.host b D.input D.output
    (fun i k X => D.sigma i X - D.sigma k X) :=
  ⟨D.plane,D.gang_size,fun hi => mem_hull b hi.1.1,
    fun hi hk hq => (D.generated D.hm.1).le (D.close_pair hi hk hq),
    fun hi => D.result hi,fun hi hk hq hX => D.chord hi hk hq hX,
    fun hi hk he => sub_ne_zero.mpr (ne_of_ne_of_eq (D.loud hi) (D.mute hk hi he.symm).symm),
    fun hi hk hl hli hlk => sub_eq_zero.mpr ((D.mute hi hl hli.symm).trans (D.mute hk hl hlk.symm).symm)⟩

theorem covered_by_spare (hk : k ∈ D.spare) (hx : b k *ᵥ D.lead m = 0)
    (x : V F₃) : ∃ q ∈ D.source k, ∃ t : F₃, x = q + t • D.lead m := by
  have hh : D.lead m ∉ D.source k := by
    intro ht
    have hc := D.coordinate hk _ ht
    rw [hx,mulVec_zero,mulVec_zero] at hc
    exact D.mark_ne hc.symm
  have he : D.source k ⊔ F₃ ∙ (D.lead m) = ⊤ := by
    have hlt : D.source k < D.source k ⊔ F₃ ∙ (D.lead m) :=
      lt_of_le_not_ge le_sup_left (fun hn => hh (hn (mem_sup_right (mem_span_singleton_self _))))
    have hd := finrank_lt_finrank_of_lt hlt
    rw [D.source_dim hk.1] at hd
    exact Submodule.eq_of_le_of_finrank_le le_top (by rw [finrank_top,dimV]; exact hd)
  obtain ⟨q,hq,u,hu,hx⟩ := mem_sup.mp (he.ge (show x ∈ (⊤ : Lines F₃) from Submodule.mem_top))
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp hu
  exact ⟨q,hq,t,hx.symm⟩

theorem span_anchor (hk : k ∈ D.spare) (hx : b k *ᵥ D.lead m = 0) (hy : b j *ᵥ D.lead m = 0)
    (hB : ∀ x, X *ᵥ b k *ᵥ x = 0) (hC : ∀ x, X *ᵥ b j *ᵥ x = 0) : X = 0 := by
  have he : ∃ x ∈ D.source k, b j *ᵥ x ≠ 0 := by
    by_contra! h
    have hh : b j = 0 := by
      apply Matrix.ext_of_mulVec_single
      intro i
      obtain ⟨q,hq,t,he⟩ := D.covered_by_spare hk hx (Pi.single i 1)
      rw [he,mulVec_add,mulVec_smul,h _ hq,hy,smul_zero,zero_add,zero_mulVec]
    obtain ⟨i,_,_,hi,_⟩ := D.trio
    have ht := (D.tune hi).2
    rw [hh,zero_mul,trace_zero] at ht
    exact zero_ne_one ht
  obtain ⟨x,hx',hx0⟩ := he
  apply Matrix.ext_of_mulVec_single
  intro i
  let y := Pi.single i (1 : F₃) - b k *ᵥ a k *ᵥ c k *ᵥ Pi.single i 1
  have hu : c k *ᵥ Pi.single i 1 ∈ P := by
    have hc : c k ∈ byCols P := (perp_perp _).le (inactive.mp (fun h => hk.2 ⟨hk.1.1,h⟩))
    exact (cPart_le.mpr hc) ⟨_,rfl⟩
  have ht : y ∈ D.target k := by
    change c k *ᵥ y = 0
    unfold y
    rw [mulVec_sub,D.diagonal_spare hk _ hu,sub_self]
  obtain ⟨t,he⟩ := Gauge.align (D.target_small hk)
    (D.other_spare hk D.hj.1 (D.ridge_ne hk (D.circuit_ridge D.hj)) hx') hx0 ht
  have hh : X *ᵥ y = 0 := by rw [← he,mulVec_smul,hC,smul_zero]
  dsimp only [y] at hh
  rw [mulVec_sub,hB,sub_zero] at hh
  simpa only [zero_mulVec] using hh

theorem line_width (h : D.levels m ≠ ⊤) :
    2 ≤ finrank F₃ (D.atPoint (D.lead m)) := by
  have hh := D.level_count m
  have ht := finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr h)
  rw [finrank_top,dimV] at ht
  omega

theorem lit (h : D.levels m ≠ ⊤) :
    ∃ X ∈ D.atPoint (D.lead m), ∃ i ∈ D.gang, ∃ k ∈ D.gang, D.sigma i X ≠ D.sigma k X := by
  by_contra! hh
  have ht : D.atPoint (D.lead m) ≤ hull b (insert j D.spare) :=
    fun X hX => D.equal_all hX.1 (hh X hX)
  have he := (width_le b (insert j D.spare)).trans (Set.ncard_insert_le _ _)
  have hn := D.one_spare
  have hu := D.line_width h
  have hw : width b (insert j D.spare) ≤ finrank F₃ (D.atPoint (D.lead m)) := by omega
  have heq := Submodule.eq_of_le_of_finrank_le ht hw
  have hs : D.spare.Nonempty := by
    by_contra hp
    have hg : 2 ≤ width b (insert j D.spare) := hu.trans (finrank_mono ht)
    rw [Set.not_nonempty_iff_eq_empty.mp hp,Set.ncard_empty] at he
    rw [Set.not_nonempty_iff_eq_empty.mp hp] at hg
    omega
  obtain ⟨k,hk⟩ := hs
  have hK := heq.ge (mem_hull b (Set.mem_insert_of_mem j hk))
  have hJ := heq.ge (mem_hull b (Set.mem_insert _ _))
  obtain ⟨i,l,_,hi,hl,_,hil,_⟩ := D.trio
  exact D.plane_action.displaced hi hl hil (sub_eq_zero.mp (D.span_anchor hk hK.2 hJ.2
    (D.plane_action.same_chord hi hl (D.fill hl) hK.1 hK.2 (sub_eq_zero.mpr (hh _ hK _ hi _ hl)))
    (D.plane_action.same_chord hi hl (D.fill hl) hJ.1 hJ.2 (sub_eq_zero.mpr (hh _ hJ _ hi _ hl)))))

theorem spare_exists (h : D.gang.ncard ≤ 3) : D.spare.Nonempty := by
  by_contra hn
  have hh : D.regular ⊆ D.ridge := by
    intro k hk
    exact ⟨hk,by_contra fun h => hn ⟨k,hk,h⟩⟩
  have he := Set.ncard_le_ncard hh
  rw [gang,Set.ncard_sdiff_singleton_of_mem (D.circuit_ridge D.hj)] at h
  rw [D.five] at he
  omega

theorem spare_slope (i k : I) (h : ∀ l ∈ D.gang,
    ∃ r : F₃, D.output l - D.output k = r • (D.output i - D.output k)) : D.spare.Nonempty := by
  choose! r hr using h
  have hinj : Set.InjOn r D.gang := by
    intro l hl u hu he
    have hh := (hr l hl).trans ((congrArg (· • (D.output i - D.output k)) he).trans (hr u hu).symm)
    exact by_contra fun hn => D.plane_action.displaced hl hu hn (sub_left_inj.mp hh)
  have hh := Set.ncard_le_ncard_of_injOn r (fun _ _ => Set.mem_univ _) hinj
  rw [Set.ncard_univ,Nat.card_eq_fintype_card,ZMod.card] at hh
  exact D.spare_exists hh

theorem raise (hi : i ∈ D.gang) (hk : k ∈ D.gang) (hl : l ∈ D.gang)
    (hik : i ≠ k) (hil : i ≠ l) (hlk : l ≠ k) {r : F₃}
    (hr : D.output l - D.output k = r • (D.output i - D.output k))
    {u : I} (hu : u ∈ D.spare) (hB : finrank F₃ (D.output i - D.output k).mulVecLin.ker ≤ 1) : False := by
  obtain ⟨_,hc⟩ := D.plane_action.on_kernel hi hk hl hik hil hlk hr (D.fill hk)
    (mem_hull b hu.1) (fun hs ht => sub_eq_zero.mpr ((D.mute_spare hs hu).trans (D.mute_spare ht hu).symm))
  let L := (D.output i - D.output k).mulVecLin.ker
  have ha : P ≤ L.map (c u).mulVecLin := fun v hv =>
    ⟨_,hc (a u *ᵥ v),D.diagonal_spare hu _ hv⟩
  have hh := (finrank_mono ha).trans ((Submodule.finrank_map_le _ _).trans hB)
  rw [D.plane] at hh
  exact Nat.not_succ_le_self _ hh

theorem full_axis : D.levels m = ⊤ := by
  by_contra h
  obtain ⟨X,hX,i,hi,k,hk,hd⟩ := D.lit h
  have hik : i ≠ k := fun he => hd (he ▸ rfl)
  obtain ⟨Y,hY,hy,hdy⟩ := equal_on_subspace _ (D.line_width h) D.test i k
  have hh (l) (hl : l ∈ D.gang) := D.plane_action.slope hi hk (D.fill hk) hX.1 hX.2 (sub_ne_zero.mpr hd) hY.1 hY.2 hy hdy hl
  obtain ⟨u,hu⟩ := D.spare_slope i k hh
  obtain ⟨l,hl,hli,hlk⟩ := D.plane_action.third i k
  obtain ⟨r,hr⟩ := hh _ hl
  exact D.raise hi hk hl hik hli.symm hlk hr hu (D.plane_action.onto hi hk hX.1 hX.2 (sub_ne_zero.mpr hd))

abbrev wing (D : Harp a b c P s f m n o j) := D.source n ⊔ D.source o

theorem clear (hq : q ∈ P) (hq' : a m *ᵥ q = 0) (hi : i ∈ D.gang) :
    D.input i *ᵥ q ∈ D.wing := by
  have he (Y) : D.stack q Y ∈ byCols D.wing := by
    refine (hull_le (S := byCols D.wing)).mpr (fun l hl => ?_)
      (D.sum_net hq Y Set.sdiff_subset (t := D.planePart \ {m}) ?_)
    · by_cases hh : l ∈ labels c P s
      · rcases D.all_sources _ ⟨hl.1,hh⟩ with hn|hn|hn
        · exact (hl.2 (D.inactive D.full_axis ⟨hl.1,hh⟩ hn)).elim
        · exact dy_cols (mem_sup_left (hn.le (D.point hl.1.1).1)) _
        exact dy_cols (mem_sup_right (hn.le (D.point hl.1.1).1)) _
      have hu : D.flag f l = 0 := not_not.mp fun ht => hh ((D.flag_live D.hf hl.1.1).mp ht)
      rw [FiveLeaves.joint,hu,dy,vecMulVec_zero]
      exact zero_mem _
    intro k hk he
    have hh : k = m := by_contra fun hn => he ⟨hk,hn⟩
    rw [hh,FiveLeaves.transit,hq',dy,zero_vecMulVec]
  have hu := he (D.test i)
  rw [D.score hi] at hu
  exact (dy_cols_iff D.label_ne).mp ((Submodule.add_mem_iff_left _
    (dy_cols (D.anchor.le ⟨_,hq,rfl⟩) _)).mp hu)

theorem clear_pair (hq : q ∈ P) (hq' : a m *ᵥ q = 0) (hi : i ∈ D.gang) (hk : k ∈ D.gang) :
    D.input i *ᵥ q = D.input k *ᵥ q := by
  obtain ⟨r,hr⟩ := mem_span_singleton.mp ((D.generated D.hm.1).le (D.close_pair hi hk hq))
  have hh := D.wing.sub_mem (D.clear hq hq' hi) (D.clear hq hq' hk)
  rw [← hr] at hh
  have hz : r = 0 := by_contra fun he => D.independent ((D.wing.smul_mem_iff he).mp hh)
  exact sub_eq_zero.mp (by rw [← hr,hz,zero_smul])

theorem common_input : ∃ q ∈ P, q ≠ 0 ∧ ∃ x, ∀ i ∈ D.gang, D.input i *ᵥ q = x := by
  have hh := dim_map (a m).mulVecLin P
  rw [D.plane,show finrank F₃ (P.map (a m).mulVecLin) = 1 from D.one_source D.hm.1] at hh
  change 1 + finrank F₃ (P ⊓ (a m).mulVecLin.ker : Lines F₃) = 2 at hh
  obtain ⟨q,hq,hq0⟩ := nonzero_of_dim (A := P ⊓ (a m).mulVecLin.ker) (by omega)
  obtain ⟨k,_,_,hk,_⟩ := D.trio
  exact ⟨q,hq.1,hq0,D.input k *ᵥ q,fun i hi => D.clear_pair hq.1 hq.2 hi hk⟩

theorem position (h : D.spare = ∅) (hq : q ∈ P) (hq' : q ≠ 0)
    (hx : ∀ i ∈ D.gang, D.input i *ᵥ q = x) : D.host.map (BasisCase.pick x) = ⊤ := by
  let L := D.atPoint x
  have hh : L ≤ hull b {j} := by
    intro X hX
    have hu : X *ᵥ x = 0 := hX.2
    have he := D.equal_all hX.1 (fun i hi k hk => by
      have hs := D.chord hi hk hq hX.1
      rw [hx _ hi,hx _ hk,hu,mulVec_zero,mulVec_zero,sub_zero] at hs
      exact sub_eq_zero.mp ((smul_eq_zero_iff_left hq').mp hs.symm))
    rw [h] at he
    simpa using he
  have ht := (finrank_mono hh).trans (width_le b {j})
  rw [Set.ncard_singleton] at ht
  have hu : finrank F₃ (D.host.map (BasisCase.pick x)) + finrank F₃ L = 4 :=
    (dim_map _ _).trans D.regular_width
  exact Submodule.eq_of_le_of_finrank_le le_top (by rw [finrank_top,dimV]; omega)

theorem one_output (h : D.spare = ∅) (hq : q ∈ P) (hq' : q ≠ 0)
    (hx : ∀ i ∈ D.gang, D.input i *ᵥ q = x) (hi : i ∈ D.gang) (hk : k ∈ D.gang)
    (y : V F₃) : (D.output i - D.output k) *ᵥ y ∈ F₃ ∙ q := by
  obtain ⟨X,hX,hy⟩ := (D.position h hq hq' hx).ge (show y ∈ (⊤ : Lines F₃) from Submodule.mem_top)
  have he := D.chord hi hk hq hX
  rw [hx i hi,hx k hk,← sub_mulVec,show X *ᵥ x = y from hy] at he
  exact mem_span_singleton.mpr ⟨_,he.symm⟩

theorem has_spare : D.spare.Nonempty := by
  by_contra hn
  have h := Set.not_nonempty_iff_eq_empty.mp hn
  obtain ⟨q,hq,hq',x,hx⟩ := D.common_input
  exact three_outputs (A := D.input) (B := b) (C := D.output)
    (z := D.lead m) (σ := D.sigma) D.plane hq hq' D.gang_size
    (fun _ => D.loud) (fun _ _ => D.mute)
    (fun _ _ hi hk _ hw => (D.generated D.hm.1).le (D.close_pair hi hk hw))
    (fun _ _ => D.one_output h hq hq' hx)
    (fun _ _ _ hi hk hl _ hw => D.chord hi hk hw (mem_hull b hl.1.1))

end Harp

namespace Axes

variable (D : Axes a b c P s f m n o)
include D

theorem project (hy : D.label m ⬝ᵥ y = 0) (hX : X ∈ D.network) :
    X *ᵥ y ∈ D.source n ⊔ D.source o := by
  have hh : D.network.map (BasisCase.pick y) ≤ D.source n ⊔ D.source o := by
    refine D.cover_level (y := y) fun l hl hly => ?_
    rcases D.all_sources _ hl with h|h|h
    · obtain ⟨t,ht⟩ := mem_span_singleton.mp (D.rainbow D.rich D.hm hl h.symm)
      exact (hly (by rw [← ht,smul_dotProduct,hy,smul_zero])).elim
    · exact mem_sup_left (h.le (D.point hl.1.1).1)
    exact mem_sup_right (h.le (D.point hl.1.1).1)
  exact hh ⟨_,hX,rfl⟩

theorem sole (hh : dy (D.lead m) g ∈ D.network) : g ∈ F₃ ∙ D.label m := by
  by_contra hn
  rw [← normal_normal (F₃ ∙ D.label m),normal_mem] at hn
  push Not at hn
  obtain ⟨y,hy,he⟩ := hn
  have hz : D.label m ⬝ᵥ y = 0 := by
    rw [dotProduct_comm]
    exact normal_mem.mp hy _ (mem_span_singleton_self _)
  have ht := D.project hz hh
  rw [dy_project] at ht
  exact D.independent (((D.source n ⊔ D.source o : Lines F₃).smul_mem_iff he).mp ht)

theorem aligned_quiet {F : M F₃ →ₗ[F₃] V F₃}
    (hF : D.Aligned f X F) (hx : X *ᵥ D.lead m = 0)
    (hh : dy (D.lead m) g ∈ D.network) : F (dy (D.lead m) g) = 0 := by
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp (D.sole hh)
  have he : F (dy (D.lead m) (D.label m)) = c m *ᵥ X *ᵥ D.lead m := hF _ D.hm.1
  rw [dy,vecMulVec_smul,map_smul,he,hx,mulVec_zero,smul_zero]

end Axes

namespace Harp

variable (D : Harp a b c P s f m n o j)
include D

theorem choose_input : ∃ v ∈ P, a j *ᵥ v = D.lead n :=
  D.anchor.ge (mem_sup_left (D.point D.hn.1.1).1)

theorem chord_pair (hv' : a j *ᵥ v = D.lead n) (hw' : a j *ᵥ w = D.lead o) : Apart F₃ v w := by
  refine ⟨fun h => D.cycle.mark_ne (by rw [← hv',h,mulVec_zero]),?_⟩
  rintro h
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp h
  exact D.cycle.apart.2 (mem_span_singleton.mpr ⟨r,by rw [← hw',mulVec_smul,hv']⟩)

theorem line_n (hi : i ∈ D.gang) (hv : v ∈ P) (hv' : a j *ᵥ v = D.lead n) :
    ∃ r t : F₃, D.input i *ᵥ v = r • D.lead m + t • D.lead n := by
  have hh : D.label m ∉ F₃ ∙ D.label o :=
    fun h => D.swap.cycle.color_once D.plays (Twin.other_eq D.label_ne h)
  obtain ⟨y,hy,hy'⟩ := Ribbon.dual hh
  have ht := D.cycle.cycle.project hy (D.closed hv (D.test i))
  rw [D.score hi,hv',add_mulVec,dy_project,dy_project] at ht
  have hu := (Submodule.add_mem_iff_left _
    (smul_mem _ _ (mem_sup_right (D.point D.hn.1.1).1))).mp ht
  exact D.two (((D.source m ⊔ D.source n : Lines F₃).smul_mem_iff hy').mp hu)

theorem pitch (hi : i ∈ D.gang) (hv : v ∈ P) (hv' : a j *ᵥ v = D.lead n)
    {r t : F₃} (hr : D.input i *ᵥ v = r • D.lead m + t • D.lead n)
    (hX : X ∈ D.atPoint (D.lead n)) :
    r • (D.output i *ᵥ X *ᵥ D.lead m) = D.sigma i X • v := by
  have hn : X *ᵥ D.lead n = 0 := hX.2
  obtain ⟨F,hF⟩ := D.interpolate D.hf hX.1
  have hh : D.stack v (D.test i) = r • dy (D.lead m) (D.label m) +
      dy (D.lead n) (t • D.label m + D.label j) := by
    rw [D.score hi,hr,hv',dy,dy,dy,dy,add_vecMulVec,smul_vecMulVec,smul_vecMulVec,
      vecMulVec_add,vecMulVec_smul,add_assoc]
  have ht := D.closed hv (D.test i)
  rw [hh] at ht
  have hk := (Submodule.add_mem_iff_right _
    (smul_mem _ _ (D.via.mp (D.in_channel D.hm (D.point D.hm.1.1).1)))).mp ht
  have he := D.solo hi hv hF
  rw [hv',hn,mulVec_zero,add_zero,hr,mulVec_add,mulVec_smul,mulVec_smul,hn,smul_zero,add_zero,
    hh,map_add,map_smul,D.cycle.aligned_quiet hF hn hk,add_zero,
    D.finish_m hF (D.point D.hm.1.1).1,mulVec_smul,add_mulVec,smul_add,add_sub_cancel_right] at he
  exact he

theorem short_n : D.levels n ≠ ⊤ :=
  let ⟨_,hk⟩ := D.has_spare
  (D.short_others D.full_axis hk).1

theorem depth_n : 2 ≤ finrank F₃ (D.atPoint (D.lead n)) := by
  have hh := D.level_count n
  have ht := finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr D.short_n)
  rw [finrank_top,dimV] at ht
  omega

theorem zero_off (hi : i ∈ D.gang) (hv : v ∈ P) (hv' : a j *ᵥ v = D.lead n)
    (hy : D.input i *ᵥ v ∈ D.wing) (hX : X ∈ D.atPoint (D.lead n)) : D.sigma i X = 0 := by
  obtain ⟨r,t,he⟩ := D.line_n hi hv hv'
  rw [he] at hy
  have hu := (Submodule.add_mem_iff_left _
    (smul_mem _ _ (mem_sup_left (D.point D.hn.1.1).1))).mp hy
  have hz : r = 0 := by_contra fun hr => D.independent ((D.wing.smul_mem_iff hr).mp hu)
  have ht := D.pitch hi hv hv' he hX
  rw [hz,zero_smul] at ht
  have hv0 : v ≠ 0 := fun h => D.cycle.mark_ne (by rw [← hv',h,mulVec_zero])
  exact (smul_eq_zero_iff_left hv0).mp ht.symm

theorem reads (hv : v ∈ P) (hv' : a j *ᵥ v = D.lead n) : a m *ᵥ v ≠ 0 := by
  intro hz
  have hh : D.atPoint (D.lead n) ≤ hull b D.spare :=
    fun X hX => D.quiet hX.1 (fun _ hi => D.zero_off hi hv hv' (D.clear hv hz hi) hX)
  have := D.depth_n.trans ((finrank_mono hh).trans ((width_le b D.spare).trans D.one_spare))
  exact Nat.not_succ_le_self _ this

theorem or_all (hi : i ∈ D.gang) (hv : v ∈ P) (hv' : a j *ᵥ v = D.lead n)
    (hy : D.input i *ᵥ v ∈ D.wing) (hq : q ∈ P) : D.input i *ᵥ q ∈ D.wing := by
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (Twin.line_of_mem (D.one_source D.hm.1).le
    (show a m *ᵥ v ∈ D.source m from ⟨_,hv,rfl⟩) (D.reads hv hv') (show a m *ᵥ q ∈ D.source m from ⟨_,hq,rfl⟩))
  have hz : a m *ᵥ (q - r • v) = 0 := by rw [mulVec_sub,mulVec_smul,hr,sub_self]
  have ht := D.clear (P.sub_mem hq (P.smul_mem _ hv)) hz hi
  rw [mulVec_sub,mulVec_smul] at ht
  exact (Submodule.sub_mem_iff_left _ (D.wing.smul_mem _ hy)).mp ht

theorem quiet_pair (hi : i ∈ D.gang) (hX : X ∈ D.atPoint (D.lead n))
    (hY : Y ∈ D.atPoint (D.lead o)) (he : X *ᵥ D.lead m = Y *ᵥ D.lead m) : D.sigma i X = 0 := by
  obtain ⟨v,hv,hv'⟩ := D.choose_input
  obtain ⟨w,hw,hw'⟩ := D.turn.choose_input
  have ha := D.chord_pair hv' hw'
  obtain ⟨r,t,hr⟩ := D.line_n hi hv hv'
  obtain ⟨a,b,ha'⟩ := D.turn.line_n hi hw hw'
  by_cases hx : a = 0
  · have hh : D.turn.input i *ᵥ w ∈ D.turn.wing := by
      rw [ha',hx,zero_smul,zero_add]
      exact smul_mem _ _ (mem_sup_left (D.point D.ho.1.1).1)
    have hu := D.turn.or_all hi hw hw' hh hv
    rw [wing,sup_comm] at hu
    exact D.zero_off hi hv hv' hu hX
  have h1 := D.pitch hi hv hv' hr hX
  have h2 := D.turn.pitch hi hw hw' ha' hY
  have hh : D.output i *ᵥ Y *ᵥ D.lead m ∈ F₃ ∙ w :=
    ((F₃ ∙ w).smul_mem_iff hx).mp (mem_span_singleton.mpr ⟨_,h2.symm⟩)
  rw [he] at h1
  have hu := (F₃ ∙ w).smul_mem r hh
  rw [h1] at hu
  exact by_contra fun hn => ha.symm.2 (((F₃ ∙ w).smul_mem_iff hn).mp hu)

theorem overlap_m :
    ∃ X ∈ D.atPoint (D.lead n), ∃ Y ∈ D.atPoint (D.lead o),
      X *ᵥ D.lead m = Y *ᵥ D.lead m ∧ X *ᵥ D.lead m ≠ 0 := by
  have h1 : 2 ≤ finrank F₃ (D.shadowAt n m) := by
    have hh := D.swap.shadow_count
    have ht := finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr D.short_n)
    rw [finrank_top,dimV] at ht
    omega
  have h2 : 2 ≤ finrank F₃ (D.shadowAt o m) := by
    have hh := D.cycle.cycle.shadow_count
    have ht := finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr D.turn.short_n)
    rw [finrank_top,dimV] at ht
    omega
  have ht := finrank_sup_add_finrank_inf_eq (D.shadowAt n m) (D.shadowAt o m)
  have hu := (D.shadowAt n m ⊔ D.shadowAt o m : Lines F₃).finrank_le
  rw [dimV] at hu
  obtain ⟨z,⟨⟨X,hX,hx⟩,Y,hY,hy⟩,hz⟩ :=
    nonzero_of_dim (A := D.shadowAt n m ⊓ D.shadowAt o m) (by omega)
  exact ⟨X,hX,Y,hY,hx.trans hy.symm,fun h => hz (hx.symm.trans h)⟩

end Harp

theorem Harp.impossible (D : Harp a b c P s f m n o j) : False := by
  obtain ⟨X,hX,Y,hY,he,hn⟩ := D.overlap_m
  have hx := D.quiet hX.1 (fun _ hi => D.quiet_pair hi hX hY he)
  have hy := D.quiet hY.1 (fun _ hi => D.turn.quiet_pair hi hY hX he.symm)
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (Twin.line_of_mem ((width_le b D.spare).trans D.one_spare)
    hx (fun h => hn (by rw [h,zero_mulVec])) hy)
  rw [← hr,smul_mulVec] at he
  have hh : r = 1 := smul_left_injective F₃ hn (he.symm.trans (one_smul _ _).symm)
  rw [hh,one_smul] at hr
  have hz : X *ᵥ D.lead o = 0 := by rw [hr]; exact hY.2
  exact hn (by rw [D.cycle.nonzero hX.1 hX.2 hz,zero_mulVec])

theorem Axes.not_three (D : Axes a b c P s f m n o) (h : D.three) : False := by
  rcases D.contains h with hm|hn|ho
  · obtain ⟨_,H⟩ := D.harp h hm
    exact H.impossible
  · obtain ⟨_,H⟩ := D.cycle.harp (D.three_turn h) hn
    exact H.impossible
  obtain ⟨_,H⟩ := D.cycle.cycle.harp (D.cycle.three_turn (D.three_turn h)) ho
  exact H.impossible

/-- Exactly two colours, the second shared by the last two independent axes. -/
structure Reed (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃)
    (m n o : I) : Prop extends Axes a b c P s f m n o where
  diff : toAxes.toRibbon.label n ∉ F₃ ∙ toAxes.toRibbon.label m
  same : toAxes.toRibbon.label o ∈ F₃ ∙ toAxes.toRibbon.label n

namespace Axes

variable (D : Axes a b c P s f m n o)
include D

theorem two_only (h : D.label o ∈ F₃ ∙ D.label n) : Reed a b c P s f m n o := by
  refine ⟨D,fun he => ?_,h⟩
  obtain ⟨l,hl,hh⟩ := D.shapes (Twin.one _ (D.label m))
  rcases D.all_sources _ hl with h'|h'|h'
  · exact hh (D.rainbow D.rich D.hm hl h'.symm)
  · exact hh (mem_span_singleton_trans (D.rainbow D.rich D.hn hl h'.symm) he)
  exact hh (mem_span_singleton_trans (D.rainbow D.rich D.ho hl h'.symm)
    (mem_span_singleton_trans h he))

theorem reed : ∃ i j k, Reed a b c P s f i j k := by
  have hh := D.not_three
  rw [three] at hh
  by_cases hn : D.label n ∈ F₃ ∙ D.label m
  · exact ⟨_,_,_,D.cycle.cycle.two_only hn⟩
  by_cases ho : D.label o ∈ F₃ ∙ D.label n
  · exact ⟨_,_,_,D.two_only ho⟩
  have he : D.label o ∈ F₃ ∙ D.label m := by_contra fun he => hh ⟨hn,ho,he⟩
  exact ⟨_,_,_,D.swap.two_only he⟩

end Axes

namespace Reed

variable (D : Reed a b c P s f m n o)
include D

theorem turn : Reed a b c P s f m o n :=
  ⟨D.cycle.swap.cycle.cycle,
    fun h => D.diff (mem_span_singleton_trans (Twin.other_eq D.cycle.cycle.label_ne D.same) h),
    Twin.other_eq D.cycle.cycle.label_ne D.same⟩

abbrev planeQ (D : Reed a b c P s f m n o) := D.source n ⊔ D.source o
abbrev free (D : Reed a b c P s f m n o) := D.ridge \ D.circuit
abbrev plain (D : Reed a b c P s f m n o) :=
    {i ∈ D.circuit | D.label i ∈ F₃ ∙ D.label m}
abbrev extra (D : Reed a b c P s f m n o) :=
    {i ∈ D.circuit | D.label i ∉ F₃ ∙ D.label m}

theorem tagged (hi : i ∈ D.circuit) : D.label i ∉ F₃ ∙ D.label n := fun h =>
  D.cycle.color_once ⟨i,hi,h⟩ D.same

theorem missing (hi : i ∈ D.extra) : ∀ x ∈ D.channel (D.label i), x = 0 :=
  fun _ hx => D.bare hi.2 (D.tagged hi.1) (D.turn.tagged hi.1) hx

theorem label_free (hi : i ∈ D.free) : D.label i ∈ F₃ ∙ D.label n :=
  by_contra fun hh => hi.2 (D.cycle.single_shade hi.1 hh
    (fun h => hh (mem_span_singleton_trans h D.same)))

theorem free_plane (hi : i ∈ D.free) : D.source i = D.planeQ := by
  have hn := Twin.other_eq (D.tag hi.1) (D.label_free hi)
  have he : D.planeQ ≤ D.source i :=
    sup_le (D.on_label hi.1 ⟨hi.1.1,hi.2⟩ D.hn hn)
      (D.on_label hi.1 ⟨hi.1.1,hi.2⟩ D.ho (mem_span_singleton_trans D.same hn))
  exact (Submodule.eq_of_le_of_finrank_le he (by
    rw [D.source_dim hi.1.1,planeQ,D.cycle.span_dim])).symm

theorem extra_plane (ha : D.plain.Nonempty) (hi : i ∈ D.extra) : D.source i = D.planeQ :=
  D.force_plane (let ⟨l,hl⟩ := ha; ⟨l,hl.1,hl.2⟩) (D.circuit_ridge hi.1) hi.2

theorem extra_present : D.extra.Nonempty :=
  let ⟨i,hi,hh⟩ := D.other
  ⟨i,hi,hh⟩

end Reed

/-- A position whose response on its regular plane is scalar. -/
structure Port (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃)
    (i k : I) (B Y : M F₃) : Prop extends Ribbon a b c P s f where
  hi : i ∈ toRibbon.circuit
  pair_test : toRibbon.pair k i Y
  action : ∀ X ∈ toRibbon.host, ∀ v ∈ P, B *ᵥ X *ᵥ a i *ᵥ v = trace (X * Y) • v

section

variable {B C : M F₃}

theorem Reed.port (D : Reed a b c P s f m n o) (hi : i ∈ D.extra) (hk : k ∈ D.extra)
    (hne : i ≠ k) (hl : D.label i ∈ F₃ ∙ D.label k) :
    ∃ B Y, Port a b c P s f i k B Y := by
  obtain ⟨Y,hy,hu⟩ := D.sector hk.1 hi.1.1 hne
  have h : D.pair k i Y := ⟨hk.1,hi.1.1,hne,hy,hu⟩
  obtain ⟨r,hr⟩ := mem_span_singleton.mp hl
  refine ⟨trace (b i*Y) • (c i - r • c k),Y,D.toRibbon,hi.1,h,fun X hX v hv => ?_⟩
  have hc := D.closed hv Y
  rw [D.shift h hr] at hc
  have h₀ := D.missing hk _ (D.via.mpr hc)
  have h₁ : ∑ l ∈ D.regular.toFinset, trace (b l*Y) • D.transit f l v = 0 := by
    rw [← D.stack_eq,D.shift h hr,h₀,dy,zero_vecMulVec]
  obtain ⟨F,hF⟩ := D.interpolate D.hf hX
  have ht := D.aligned_sum D.hf hv hF Y
  simp only [smul_sub,sum_sub_distrib,← map_smul F,← map_sum F,h₁,map_zero,sub_zero] at ht
  rw [D.two_sum _ h] at ht
  have hz := congrArg ((c k).mulVecLin.comp X.mulVecLin) h₀
  simp only [map_add,map_smul,map_zero,LinearMap.comp_apply,mulVecLin_apply] at hz
  rw [smul_mulVec,sub_mulVec,smul_mulVec,smul_sub,eq_neg_of_add_eq_zero_left hz,sub_neg_eq_add]
  exact ht

namespace Port

variable (D : Port a b c P s f i k B Y)
include D

theorem pulse : trace (b i * Y) ≠ 0 := D.pair_test.2.2.2.1
theorem off (hl : l ∈ D.regular) (hli : l ≠ i) (hlk : l ≠ k) :
    trace (b l * Y) = 0 := D.pair_test.2.2.2.2 _ hl hli hlk

theorem reach (hX : X ∈ D.host) (ht : trace (X * Y) ≠ 0) : P ≤ B.mulVecLin.range := by
  intro v hv
  refine ⟨(trace (X*Y))⁻¹ • (X *ᵥ a i *ᵥ v),?_⟩
  rw [map_smul,mulVecLin_apply,D.action X hX _ hv,inv_smul_smul₀ ht]

theorem thin : finrank F₃ B.mulVecLin.ker ≤ 1 := by
  have hh := finrank_mono (D.reach (mem_hull b D.hi.1) D.pulse)
  have he := B.mulVecLin.finrank_range_add_finrank_ker
  rw [D.plane] at hh
  rw [dimV] at he
  have he' : finrank F₃ B.mulVecLin.range + finrank F₃ B.mulVecLin.ker = 3 := he
  exact Nat.le_of_add_le_add_left ((Nat.add_le_add_right hh _).trans he'.le : 2 + _ ≤ 2 + 1)

theorem exact_pulse (hv : v ∈ D.source i) (hv0 : v ≠ 0) : b i *ᵥ v ∉ B.mulVecLin.ker := by
  rintro h
  obtain ⟨w,hw,rfl⟩ := hv
  have he := D.action (b i) (mem_hull b D.hi.1) _ hw
  change B *ᵥ b i *ᵥ a i *ᵥ w = 0 at h
  rw [h] at he
  exact hv0 (by rw [mulVecLin_apply,(smul_eq_zero_iff_right D.pulse).mp he.symm,mulVec_zero])

theorem restricts (hX : X ∈ D.host) (ht : trace (X * Y) = 0)
    (hv : v ∈ D.source i) : X *ᵥ v ∈ B.mulVecLin.ker := by
  obtain ⟨w,hw,rfl⟩ := hv
  change B *ᵥ X *ᵥ a i *ᵥ w = 0
  rw [D.action X hX _ hw,ht,zero_smul]

theorem tiny (hX : X ∈ D.host) (hq : q ∈ D.source i) (hq0 : q ≠ 0)
    (hx : X *ᵥ q = 0) : trace (X * Y) = 0 := by
  obtain ⟨w,hw,rfl⟩ := hq
  have he := D.action X hX _ hw
  rw [mulVecLin_apply] at hx
  rw [hx,mulVec_zero] at he
  exact (smul_eq_zero_iff_left (by intro h; exact hq0 (by rw [h,map_zero]))).mp he.symm

theorem shared (hl : l ∈ D.regular) :
    ∃ q ∈ D.source i, q ∈ D.source l ∧ q ≠ 0 := by
  have hh := finrank_sup_add_finrank_inf_eq (D.source i) (D.source l)
  have he := (D.source i ⊔ D.source l : Lines F₃).finrank_le
  rw [D.source_dim D.hi.1,D.source_dim hl] at hh
  rw [dimV] at he
  obtain ⟨q,hq,hq'⟩ := nonzero_of_dim (A := D.source i ⊓ D.source l) (by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz,add_zero] at hh
    rw [hh] at he
    exact Nat.not_succ_le_self _ he)
  exact ⟨q,hq.1,hq.2,hq'⟩

theorem transverse (E : Port a b c P s f l j C Z) (hil : i ≠ l) (hij : i ≠ j)
    (hx : x ∈ B.mulVecLin.ker) (hx' : x ∈ C.mulVecLin.ker) : x = 0 := by
  by_contra hn
  obtain ⟨q,hq,hq',hq0⟩ := D.shared E.hi.1
  obtain ⟨r,hr⟩ := Gauge.align E.thin hx' hn
    (E.restricts (mem_hull b D.hi.1) (E.off D.hi.1 hil hij) hq')
  exact D.exact_pulse hq hq0 (hr ▸ B.mulVecLin.ker.smul_mem r hx)

theorem thin_two (E : Port a b c P s f l j C Z) (hil : i ≠ l) (hij : i ≠ j)
    (hX : X ∈ D.host) (ht : trace (X * Y) = 0) (ht' : trace (X * Z) = 0)
    (hq : q ∈ D.source i) (hq' : q ∈ D.source l) : X *ᵥ q = 0 :=
  D.transverse E hil hij (D.restricts hX ht hq) (E.restricts hX ht' hq')

theorem no_same (E : Port a b c P s f l j C Z) (hil : i ≠ l) (hij : i ≠ j) :
    D.source i ≠ D.source l := by
  intro he
  have hh : P ≤ C.mulVecLin.ker.map B.mulVecLin := by
    intro q hq
    have hu : a i *ᵥ q ∈ D.source l := he.le ⟨_,hq,rfl⟩
    refine ⟨_,C.mulVecLin.ker.smul_mem (trace (b i*Y))⁻¹
      (E.restricts (mem_hull b D.hi.1) (E.off D.hi.1 hil hij) hu),?_⟩
    rw [map_smul,mulVecLin_apply,D.action _ (mem_hull b D.hi.1) _ hq,inv_smul_smul₀ D.pulse]
  have hu := (finrank_mono hh).trans ((Submodule.finrank_map_le _ _).trans E.thin)
  rw [D.plane] at hu
  exact Nat.not_succ_le_self _ hu

theorem small_meets (E : Port a b c P s f l j C Z) (hil : i ≠ l) (hij : i ≠ j)
    (hu : x ∈ D.source i) (hu' : x ∈ D.source l) (hX : X ∈ D.host)
    (hL : finrank F₃ L = 2) (h : ∀ q ∈ L, X *ᵥ q = 0) : X *ᵥ x = 0 := by
  have hh (r) (hr : r ∈ D.regular) : ∃ q ∈ D.source r, q ∈ L ∧ q ≠ 0 := by
    have ht := finrank_sup_add_finrank_inf_eq (D.source r) L
    have he := (D.source r ⊔ L : Lines F₃).finrank_le
    rw [D.source_dim hr,hL] at ht
    rw [dimV] at he
    obtain ⟨q,hq,hq'⟩ := nonzero_of_dim (A := D.source r ⊓ L) (by
      apply Nat.pos_of_ne_zero
      intro hz
      rw [hz,add_zero] at ht
      rw [ht] at he
      exact Nat.not_succ_le_self _ he)
    exact ⟨q,hq.1,hq.2,hq'⟩
  obtain ⟨q,hq,hq',hq0⟩ := hh _ D.hi.1
  obtain ⟨r,hr,hr',hr0⟩ := hh _ E.hi.1
  exact D.thin_two E hil hij hX (D.tiny hX hq hq0 (h _ hq'))
    (E.tiny hX hr hr0 (h _ hr')) hu hu'

end Port

end

namespace Ribbon

variable (D : Ribbon a b c P s f)
include D

theorem regular_cover : D.ridge ∪ D.spare = D.regular := by
  ext i
  simp only [FiveLeaves.ridge,FiveLeaves.spare,Set.mem_union,Set.mem_inter_iff,Set.mem_sdiff]
  tauto

theorem wide : 3 ≤ finrank F₃ (hull b D.ridge) := by
  have hh := width_union b D.ridge D.spare
  rw [D.regular_cover,D.regular_width] at hh
  have := (width_le b D.spare).trans D.one_spare
  change 3 ≤ width b D.ridge
  omega

theorem kill_spare (hi : i ∈ D.spare) :
    ∃ X ∈ hull b D.ridge, X ≠ 0 ∧ ∀ x ∈ D.source i, X *ᵥ x = 0 := by
  obtain ⟨v,hv,hv'⟩ := nonzero_of_dim (A := D.source i) (by rw [D.source_dim hi.1];decide)
  obtain ⟨w,hw,ha⟩ := pair_inside (D.source_dim hi.1).ge hv hv'
  let H := hull b D.ridge
  let F := BasisCase.pick v
  let G := BasisCase.pick w
  have hu (x) (hx : x ∈ D.source i) : H.map (BasisCase.pick x) ≤ D.target i := by
    rintro _ ⟨Y,hY,rfl⟩
    exact D.in_target hi hY hx
  have hf : finrank F₃ (H.map F) ≤ 1 := (finrank_mono (hu _ hv)).trans (D.target_small hi)
  have hg : finrank F₃ ((H ⊓ F.ker : Family F₃).map G) ≤ 1 :=
    (finrank_mono ((Submodule.map_mono inf_le_left).trans (hu _ hw))).trans (D.target_small hi)
  have := dim_map F H
  have := dim_map G (H ⊓ F.ker)
  have : 3 ≤ finrank F₃ H := D.wide
  obtain ⟨X,hX,hX'⟩ := nonzero_of_dim (A := (H ⊓ F.ker) ⊓ G.ker) (by omega)
  refine ⟨X,hX.1.1,hX',fun x hx => ?_⟩
  obtain ⟨r,t,rfl⟩ := ha.expand (D.source_dim hi.1) hv hw hx
  rw [mulVec_add,mulVec_smul,mulVec_smul,show X *ᵥ v = 0 from hX.1.2,
    show X *ᵥ w = 0 from hX.2,smul_zero,smul_zero,zero_add]

omit D in
theorem outside_done (hL : finrank F₃ L = 2) (hx : x ∉ L)
    (h : ∀ q ∈ L, X *ᵥ q = 0) (hh : X *ᵥ x = 0) : X = 0 := by
  have he : L ⊔ F₃ ∙ x = ⊤ := by
    have hlt : L < L ⊔ F₃ ∙ x :=
      lt_of_le_not_ge le_sup_left (fun hn => hx (hn (mem_sup_right (mem_span_singleton_self _))))
    have hd := finrank_lt_finrank_of_lt hlt
    rw [hL] at hd
    exact Submodule.eq_of_le_of_finrank_le le_top (by rw [finrank_top,dimV]; exact hd)
  apply Matrix.ext_of_mulVec_single
  intro i
  obtain ⟨q,hq,u,hu,hx'⟩ := mem_sup.mp (he.ge (show (Pi.single i (1:F₃) : V F₃) ∈ (⊤ : Lines F₃) from Submodule.mem_top))
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp hu
  rw [← hx',mulVec_add,mulVec_smul,h _ hq,hh,smul_zero,zero_add,zero_mulVec]

end Ribbon

section

variable {B C : M F₃}

theorem Port.no_spare (D : Port a b c P s f i k B Y) (E : Port a b c P s f l j C Z)
    (hil : i ≠ l) (hij : i ≠ j) {u : I} (hu : u ∈ D.spare) : False := by
  obtain ⟨q,hq,hq',hq0⟩ := D.shared E.hi.1
  have hn : q ∉ D.source u := by
    intro h
    apply D.chosen hu _ h hq0
    have ht (r) (hr : r ∈ D.circuit) : u ≠ r :=
      (D.ridge_ne hu (D.circuit_ridge hr)).symm
    rw [D.thin_two E hil hij (mem_hull b hu.1)
      (D.off hu.1 (ht _ D.hi) (ht _ D.pair_test.1))
      (E.off hu.1 (ht _ E.hi) (ht _ E.pair_test.1)) hq hq']
    exact zero_mem _
  obtain ⟨X,hX,hX',hx⟩ := D.kill_spare hu
  exact hX' (Ribbon.outside_done (D.source_dim hu.1) hn hx
    (D.small_meets E hil hij hq hq' (hull_mono b Set.inter_subset_left hX) (D.source_dim hu.1) hx))

end

namespace Reed

variable (D : Reed a b c P s f m n o)
include D

theorem blind_n (hy : D.label n ⬝ᵥ y = 0) : D.label o ⬝ᵥ y = 0 := by
  obtain ⟨r,hr⟩ := mem_span_singleton.mp D.same
  rw [← hr,smul_dotProduct,hy,smul_zero]

theorem fibers (hy : D.label n ⬝ᵥ y = 0) (hX : X ∈ D.network) :
    X *ᵥ y ∈ D.source m := by
  have hh : D.network.map (BasisCase.pick y) ≤ D.source m := by
    refine D.cover_level (y := y) fun l hl hly => ?_
    rcases D.all_sources _ hl with h|h|h
    · exact h.le (D.point hl.1.1).1
    · obtain ⟨t,ht⟩ := mem_span_singleton.mp (D.rainbow D.rich D.hn hl h.symm)
      exact (hly (by rw [← ht,smul_dotProduct,hy,smul_zero])).elim
    obtain ⟨t,ht⟩ := mem_span_singleton.mp (D.rainbow D.rich D.ho hl h.symm)
    exact (hly (by rw [← ht,smul_dotProduct,D.blind_n hy,smul_zero])).elim
  exact hh ⟨_,hX,rfl⟩

theorem single_dy (hh : dy q g ∈ D.network) (hn : q ∉ D.source m) :
    g ∈ F₃ ∙ D.label n := by
  rw [← normal_normal (F₃ ∙ D.label n),normal_mem]
  intro y hy
  have hy' : D.label n ⬝ᵥ y = 0 := by
    rw [dotProduct_comm]
    exact normal_mem.mp hy _ (mem_span_singleton_self _)
  have ht := D.fibers hy' hh
  rw [dy_project] at ht
  exact by_contra fun he => hn (((D.source m).smul_mem_iff he).mp ht)

theorem other_coeff (hi : i ∈ D.circuit) (h : D.pair k i Y) : trace (b k * Y) ≠ 0 := by
  intro hz
  refine (Ribbon.other D.toRibbon hi.1 h.2.2.2.1 (fun l hl hli => ?_)).2 hi
  by_cases hk : l = k
  · exact hk.symm ▸ hz
  exact h.2.2.2.2 _ hl hli hk

theorem tracked (hi : i ∈ D.circuit) (hl : l ∈ D.circuit) (hil : i ≠ l) :
    ∃ r : F₃, r ≠ 0 ∧ ∀ v ∈ P, a l *ᵥ v - r • (a i *ᵥ v) ∈ D.source m := by
  obtain ⟨Y,hy,hu⟩ := D.sector hi hl.1 hil.symm
  have h : D.pair i l Y := ⟨hi,hl.1,hil.symm,hy,hu⟩
  obtain ⟨y,hn,hi'⟩ := Ribbon.dual (D.tagged hi)
  have hl' : D.label l ⬝ᵥ y ≠ 0 := by
    intro hz
    obtain ⟨r,t,he⟩ := (show Apart F₃ (D.label n) (D.label i) from
      ⟨D.cycle.label_ne,D.tagged hi⟩).expand (D.full_flag D.hf) (D.tag_space D.hn.1.1)
      (D.tag_space hi.1.1) (D.tag_space hl.1.1)
    rw [he,add_dotProduct,smul_dotProduct,smul_dotProduct,hn,smul_zero,zero_add,smul_eq_mul] at hz
    exact D.tagged hl (mem_span_singleton.mpr ⟨r,by
      rw [he,(mul_eq_zero.mp hz).resolve_right hi',zero_smul,add_zero]⟩)
  let r := trace (b l*Y) * (D.label l ⬝ᵥ y)
  let t := trace (b i*Y) * (D.label i ⬝ᵥ y)
  have hr : r ≠ 0 := mul_ne_zero hy hl'
  have ht : t ≠ 0 := mul_ne_zero (D.other_coeff hl h) hi'
  refine ⟨-(t/r),neg_ne_zero.mpr (div_ne_zero ht hr),fun v hv => ?_⟩
  have hh := D.fibers hn (D.closed hv Y)
  rw [D.stack_eq,D.two_sum _ h,add_mulVec,smul_mulVec,smul_mulVec] at hh
  change trace (b l*Y) • dy (a l *ᵥ v) (D.label l) *ᵥ y +
    trace (b i*Y) • dy (a i *ᵥ v) (D.label i) *ᵥ y ∈ _ at hh
  rw [dy_project,dy_project,← mul_smul,← mul_smul] at hh
  apply ((D.source m).smul_mem_iff hr).mp
  rw [neg_smul,sub_neg_eq_add,smul_add,← mul_smul,mul_div_cancel₀ _ hr]
  exact hh

end Reed

end

end Lemmata.MatmulRank23.Ternary.Splice
