module

public import Lemmata.MatmulRank23.Ternary.FivePositions3

/-!
# Five remaining positions (4 of 4)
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

variable {r₀ : I} {v₀ : V F₃}

namespace Stripe

variable (D : Stripe a b c P s f m j r₀ x v₀ v q X i k l w)
include D

theorem low (hp : D.pt ∉ D.planeQ) : D.level D.pt ≠ ⊤ := by
  intro hh
  obtain ⟨y,hy,hy'⟩ := Ribbon.dual (D.missed D.hj D.free D.hl)
  have hz : dy y f ∈ perp (byCols P) := by
    rw [perp_cols,D.hf]
    exact dy_rows (mem_span_singleton_self _) _
  have he (n : I) : trace (c n * dy y f) = D.label n ⬝ᵥ y := by
    rw [dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,dotProduct_mulVec]
  let t := s ∩ seen c (dy y f)
  have hsub : t \ {m} ⊆ D.circuit := by
    rintro n ⟨hn,hnm⟩
    have hu : D.label n ⬝ᵥ y ≠ 0 := by rw [← he]; exact hn.2
    have h : n ∈ D.regular := ⟨hn.1,fun h => hu (D.single_sight hp hh hy h hnm)⟩
    by_contra hn'
    obtain ⟨d,hd⟩ := mem_span_singleton.mp (D.same_single D.hj D.free (show n ∈ D.single from ⟨h,hn'⟩))
    exact hu (by rw [← hd,smul_dotProduct,hy,smul_zero])
  have hl : l ∈ t := ⟨D.hl.1.1,by rw [← he l] at hy'; exact hy'⟩
  have hne : l ≠ m := fun e => D.hl.1.2 (e.symm ▸ D.hm.1)
  obtain ⟨a',c',H',h'⟩ := trim_one D.toFrame rfl hl hne
    (Twin.other_eq (D.clean D.hm.1.1) (D.parallel_m hp hh))
  have hu := (H'.label_min H'.eight hz h' ⟨l,hl,hne⟩).trans
    ((Set.ncard_mono hsub).trans D.three_c.le)
  exact Nat.not_succ_le_self _ hu

theorem impossible (hp : D.pt ∉ D.planeQ) (hY : Y ∈ D.cspace) (hy : Y *ᵥ D.next ≠ 0) : False :=
  D.low hp (D.high hY hy (D.same_hue hp))

end Stripe

end

structure Screen (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃)
    (m j r₀ : I) (x v₀ v q : V F₃) (S L : Lines F₃) : Prop
    extends Hold a b c P s f m j r₀ x v₀ v q where
  dimS : finrank F₃ S = 2
  dimL : finrank F₃ L ≤ 1
  side : q ∉ S
  narrowS : ∀ X ∈ toHold.toTint.toMonoC.cone, ∀ p ∈ S, X *ᵥ p ∈ L

section

variable {S : Lines F₃}

namespace MonoC

theorem beyond (hS : finrank F₃ S = 2) (hq : q ∉ S) : S ⊔ F₃ ∙ q = ⊤ := by
  by_contra ht
  have he := finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr ht)
  rw [finrank_top,dimV] at he
  have hh : S = S ⊔ F₃ ∙ q := Submodule.eq_of_le_of_finrank_le le_sup_left (by omega)
  exact hq (hh.ge (mem_sup_right (mem_span_singleton_self _)))

theorem express (hS : finrank F₃ S = 2) (hq : q ∉ S) (p : V F₃) :
    ∃ r : F₃, ∃ y ∈ S, p = y + r • q := by
  obtain ⟨y,hy,z,hz,he⟩ := Submodule.mem_sup.mp ((beyond hS hq).ge (show p ∈ ⊤ from mem_top))
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hz
  exact ⟨r,y,hy,he.symm⟩

theorem visits (hS : finrank F₃ S = 2) (hq : q ∉ S) (hp : Apart F₃ q p)
    (hX : ∀ y ∈ S, y ≠ 0 → X *ᵥ y ≠ 0) (hx : X *ᵥ q = 0) : X *ᵥ p ≠ 0 := by
  obtain ⟨r,y,hy,rfl⟩ := express hS hq p
  rw [mulVec_add,mulVec_smul,hx,smul_zero,add_zero]
  exact hX _ hy (fun h => hp.2 (by rw [h,zero_add];exact mem_span_singleton.mpr ⟨_,rfl⟩))

end MonoC

end

section

variable {r₀ : I} {v₀ : V F₃} {S : Lines F₃}

namespace Screen

variable (D : Screen a b c P s f m j r₀ x v₀ v q S L)
include D

theorem lights : ∃ X ∈ D.cone, ∃ t ∈ S, X *ᵥ t ∉ D.area := by
  obtain ⟨X,hX,t,ht⟩ := D.spread
  obtain ⟨r,y,hy,rfl⟩ := MonoC.express D.dimS D.side t
  refine ⟨_,hX,_,hy,fun hh => ht ?_⟩
  rw [mulVec_add,mulVec_smul]
  exact D.area.add_mem hh (D.area.smul_mem r (show X *ᵥ q ∈ D.area from ⟨_,D.cone_le hX,rfl⟩))

theorem complementary (hz : z ∈ L) (hz' : z ∈ D.area) : z = 0 := by
  by_contra hn
  obtain ⟨X,hX,t,ht,hh⟩ := D.lights
  obtain ⟨r,hr⟩ := Gauge.align D.dimL hz hn (D.narrowS _ hX _ ht)
  exact hh (hr ▸ D.area.smul_mem r hz')

theorem total : D.area ⊔ L = ⊤ := by
  obtain ⟨X,hX,t,ht,hh⟩ := D.lights
  exact top_unique fun _ hz => (sup_le_sup_left
    ((span_singleton_le_iff_mem _ _).mpr (D.narrowS _ hX _ ht)) D.area)
    ((MonoC.beyond D.area_dim hh).ge hz)

theorem through (hp : p ∉ S) (hl : L ≤ D.level p) : D.level p = ⊤ := by
  refine top_unique (D.total.ge.trans (sup_le ?_ hl))
  intro t ht
  obtain ⟨Y,hY,rfl⟩ := D.cone_onto.ge ht
  obtain ⟨r,y,hy,he⟩ := MonoC.express D.dimS hp q
  change Y *ᵥ q ∈ D.level p
  conv_rhs => rw [he,mulVec_add,mulVec_smul]
  exact (D.level p).add_mem (hl (D.narrowS _ hY _ hy)) ((D.level p).smul_mem _
    (show Y *ᵥ p ∈ D.level p from ⟨_,D.cone_le hY,rfl⟩))

theorem detect (hp : p ∉ S) (hh : D.level p ≠ ⊤) (hz : z ∈ L) (hz' : z ∈ D.level p) :
    z = 0 := by
  by_contra hn
  refine hh (D.through hp (fun t ht => ?_))
  obtain ⟨r,rfl⟩ := Gauge.align D.dimL hz hn ht
  exact smul_mem _ _ hz'

theorem unique (hp : p ∈ S) (hr : r ∈ S)
    (hp' : ∀ X ∈ D.cone, X *ᵥ p = 0) (hr' : ∀ X ∈ D.cone, X *ᵥ r = 0)
    (hp0 : p ≠ 0) : r ∈ F₃ ∙ p := by
  by_contra hn
  obtain ⟨X,hX,t,ht,hh⟩ := D.lights
  obtain ⟨a,b,rfl⟩ := (show Apart F₃ p r from ⟨hp0,hn⟩).expand D.dimS hp hr ht
  exact hh (by
    rw [mulVec_add,mulVec_smul,mulVec_smul,hp' X hX,hr' X hX,smul_zero,smul_zero,zero_add]
    exact zero_mem _)

theorem peak (hp : p ∈ S) (hp0 : p ≠ 0) (hp' : ∀ X ∈ D.cone, X *ᵥ p = 0) :
    ∃ X, Peak a b c P s f m j r₀ x v₀ v q X ∧ ∀ t ∈ S, X *ᵥ t = 0 := by
  obtain ⟨r,hr,ha⟩ := pair_inside D.dimS.ge hp hp0
  let G := BasisCase.pick r
  have he := dim_map G D.cone
  have hh : finrank F₃ (D.cone.map G) ≤ 1 :=
    (finrank_mono (show D.cone.map G ≤ L from by
      rintro _ ⟨X,hX,rfl⟩;exact D.narrowS _ hX _ hr)).trans D.dimL
  rw [D.cone_dim] at he
  obtain ⟨X,hX,hx⟩ := nonzero_of_dim (A := D.cone ⊓ G.ker) (by omega)
  have shut (t) (ht : t ∈ S) : X *ᵥ t = 0 := by
    obtain ⟨d,e,rfl⟩ := ha.expand D.dimS hp hr ht
    rw [mulVec_add,mulVec_smul,mulVec_smul,hp' X hX.1,show X *ᵥ r = 0 from hX.2,
      smul_zero,smul_zero,zero_add]
  refine ⟨X,⟨D.toHold,hX.1,hx,fun t => ?_⟩,shut⟩
  obtain ⟨d,y,hy,rfl⟩ := MonoC.express D.dimS D.side t
  rw [mulVec_add,mulVec_smul,shut y hy,zero_add]
  exact mem_span_singleton.mpr ⟨_,rfl⟩

end Screen

end

section

variable {r₀ : I}

namespace MonoC

variable (D : MonoC a b c P s f m j r₀)
include D

abbrev traced (D : MonoC a b c P s f m j r₀) (p : V F₃) :=
    ∀ X ∈ D.host, ∀ F, D.Aligned f X F → X *ᵥ p = 0 → F (dy p (D.label j)) = 0

theorem on_trace (hn : n ∈ D.painted) (hn' : D.label n ∈ F₃ ∙ D.label j)
    (hp : p ∈ D.source n) : D.traced p := by
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (Twin.other_eq
    ((D.flag_live D.hf hn.1.1).mpr hn.2) hn')
  obtain ⟨t,ht⟩ := mem_span_singleton.mp ((D.generated hn.1).le hp)
  intro X _ F hF hx
  have he : F (dy p (D.label n)) = c n *ᵥ X *ᵥ p := by
    rw [← ht,dy,smul_vecMulVec,map_smul,mulVec_smul,mulVec_smul]
    exact congrArg (t • ·) (hF n hn.1)
  rw [← hr,dy,vecMulVec_smul,map_smul,← dy,he,hx,mulVec_zero,smul_zero]

theorem trace_read (hs : k ∈ D.single) (hp : p ∈ D.source k) (hp0 : p ≠ 0)
    (hh : D.traced p) (hX : X ∈ D.host) (hx : X *ᵥ p = 0) : D.beam k X = 0 := by
  obtain ⟨F,hF⟩ := D.interpolate D.hf hX
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (D.same_single D.hj D.free hs)
  obtain ⟨u,hu,he⟩ := hp
  have hu' : u ≠ 0 := fun h => hp0 (by rw [← he,h,map_zero])
  have ht := D.beam_value hs hu hF
  rw [mulVecLin_apply] at he
  rw [he,hx,mulVec_zero,← hr,dy,vecMulVec_smul,map_smul,← dy,hh _ hX _ hF hx,
    smul_zero,sub_zero] at ht
  exact (smul_eq_zero_iff_left hu').mp ht.symm

theorem lit_col (hs : k ∈ D.single) (hp : p ∈ D.source k) (hp0 : p ≠ 0)
    (hh : D.traced p) : b k *ᵥ p ≠ 0 :=
  fun h => one_ne_zero ((D.bright hs).symm.trans (D.trace_read hs hp hp0 hh (mem_hull b hs.1) h))

theorem cone_traced (hs : k ∈ D.single) (hp : p ∈ D.source k) (hp0 : p ≠ 0)
    (hh : D.traced p) (hX : X ∈ D.cone) (ht : X *ᵥ p ∈ F₃ ∙ (b k *ᵥ p)) :
    X *ᵥ p = 0 := by
  obtain ⟨r,hr⟩ := mem_span_singleton.mp ht
  have he := D.trace_read hs hp hp0 hh (D.host.sub_mem (D.cone_le hX)
    (D.host.smul_mem r (mem_hull b hs.1))) (by rw [sub_mulVec,smul_mulVec,hr,sub_self])
  rw [beam,sub_mul,smul_mul_assoc,trace_sub,trace_smul,
    show trace (X * D.torch k) = 0 from D.dark hs hX,
    show trace (b k * D.torch k) = 1 from D.bright hs,smul_eq_mul,mul_one,
    zero_sub,neg_eq_zero] at he
  rw [← hr,he,zero_smul]

end MonoC

end

structure SpareHold (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃)
    (m j r₀ : I) (x v₀ v q : V F₃) (o : I) : Prop
    extends Hold a b c P s f m j r₀ x v₀ v q where
  ho : o ∈ toHold.toTint.toMonoC.toRibbon.toFiveLeaves.spare

section

variable {r₀ : I} {v₀ : V F₃}

namespace SpareHold

variable (D : SpareHold a b c P s f m j r₀ x v₀ v q o)
include D

theorem single_o : o ∈ D.single := ⟨D.ho.1,fun h => D.ho.2 (D.circuit_ridge h).2⟩
theorem apart_j : o ≠ j := fun h => D.ho.2 (h.symm ▸ D.hj.2)
theorem killed_o : b o *ᵥ q = 0 := D.killed_at D.single_o
theorem outside : q ∉ D.source o := fun h => D.chosen D.ho _ h D.q_ne
  (by rw [D.killed_o];exact zero_mem _)

theorem screen : Screen a b c P s f m j r₀ x v₀ v q (D.source o) (D.target o) :=
  ⟨D.toHold,D.source_dim D.ho.1,D.target_small D.ho,D.outside,
    fun _ hX _ hp => D.in_target D.ho
      (hull_mono b (show D.circuit ⊆ D.ridge from fun _ hi => D.circuit_ridge hi) hX) hp⟩

theorem into (p : V F₃) : b j *ᵥ p ∈ D.target o := by
  obtain ⟨r,y,hy,rfl⟩ := MonoC.express D.screen.dimS D.outside p
  rw [mulVec_add,mulVec_smul,D.killed_at D.free,smul_zero,add_zero]
  exact D.in_target D.ho (mem_hull b D.hj) hy

theorem off (hp : p ∉ D.source o) (hh : D.level p ≠ ⊤) : b j *ᵥ p = 0 :=
  D.screen.detect hp hh (D.into p) ⟨_,mem_hull b D.hj.1,rfl⟩

theorem shift (hn : D.mark n) (ha : D.label n ∈ F₃ ∙ D.label j) :
    D.lead n ∈ D.source o ∧ ∀ X ∈ D.cone, X *ᵥ D.lead n = 0 := by
  have hp := (D.point hn.1.1.1).1
  have hp0 := (D.point hn.1.1.1).2
  have hu := D.on_label D.hj D.free hn.1 ha hp
  have ht := D.on_trace hn.1 ha hp
  have he := D.lit_col D.free hu hp0 ht
  have hs : D.lead n ∈ D.source o := by
    by_contra hl
    have hh : D.level (D.lead n) ≠ ⊤ := by
      obtain ⟨z,hz,h⟩ := D.mark_perp hn
      intro h'
      apply hz
      rw [← dotProduct_eq_zero_iff]
      intro t
      obtain ⟨X,hX,hx⟩ := h'.ge (show t ∈ (⊤ : Lines F₃) from Submodule.mem_top)
      exact hx ▸ h X hX
    exact he (D.off hl hh)
  refine ⟨hs,fun X hX => D.cone_traced D.free hu hp0 ht hX ?_⟩
  exact mem_span_singleton.mpr (Gauge.align D.screen.dimL (D.into _) he
    (D.screen.narrowS _ hX _ hs))

theorem unique (hn : D.mark n) (ha : D.label n ∈ F₃ ∙ D.label j)
    (hi : D.mark i) (hb : D.label i ∈ F₃ ∙ D.label j) : D.source n = D.source i := by
  obtain ⟨hn',hn''⟩ := D.shift hn ha
  obtain ⟨hi',hi''⟩ := D.shift hi hb
  apply Eq.symm
  apply Submodule.eq_of_le_of_finrank_le
  · rw [D.generated hn.1.1,D.generated hi.1.1,span_singleton_le_iff_mem]
    exact D.screen.unique hn' hi' hn'' hi'' (D.point hn.1.1.1).2
  rw [D.one_source hn.1.1,D.one_source hi.1.1]

theorem marks : ∃ n, D.mark n ∧ D.label n ∈ F₃ ∙ D.label j ∧ D.level D.pt ≠ ⊤ := by
  obtain ⟨n,i,hn,hi,he⟩ := D.two_marks D.hf D.ho
  by_cases ha : D.label n ∈ F₃ ∙ D.label j
  · have hb : D.label i ∉ F₃ ∙ D.label j := fun hb => he (D.unique hn ha hi hb)
    exact ⟨_,hn,ha,D.low_mark hi (D.off_ray ⟨hi.1,hb⟩)⟩
  have hh := D.off_ray (show n ∈ D.marked_off from ⟨hn.1,ha⟩)
  have hb : D.label i ∈ F₃ ∙ D.label j := by_contra fun h =>
    he (hh.trans (D.off_ray ⟨hi.1,h⟩).symm)
  exact ⟨_,hi,hb,D.low_mark hn hh⟩

theorem impossible : False := by
  obtain ⟨n,hn,ha,hh⟩ := D.marks
  obtain ⟨hp,hu⟩ := D.shift hn ha
  obtain ⟨X,hX,hx⟩ := D.screen.peak hp (D.point hn.1.1.1).2 hu
  obtain ⟨i,k,l,w,G⟩ := hX.stripe
  have hz : b j *ᵥ G.next = 0 := by
    have he := G.next_in (mem_hull b D.free)
    exact D.screen.complementary (D.into _) ((span_singleton_le_iff_mem _ _).mpr
      (show X *ᵥ q ∈ D.area from ⟨_,hX.host_peak,rfl⟩) he)
  have ho : b o *ᵥ G.next ≠ 0 := MonoC.visits D.screen.dimS D.outside G.next_ne
    (fun p hp hp0 h => D.chosen D.ho p hp hp0 (by rw [h];exact zero_mem _)) D.killed_o
  exact D.clean D.hj.1.1 (G.open_next (mem_hull b D.single_o) ho
    (.inr (D.dull D.free D.ho.1 D.apart_j)) (mem_hull b D.free) hz
    (D.off (fun h => hX.lit (hx _ h)) hh))

end SpareHold

end

section

variable {r₀ : I}

namespace MonoC

variable (D : MonoC a b c P s f m j r₀)
include D

abbrev other (D : MonoC a b c P s f m j r₀) (n : I) := n ∈ D.painted ∧ D.source n ≠ D.source m
abbrev outer (D : MonoC a b c P s f m j r₀) (n : I) :=
    {o ∈ D.painted | D.label o ∉ F₃ ∙ D.label m ∧ D.source o ≠ D.source n}

theorem another_ray : ∃ n, D.other n := by
  by_contra! h
  have he : D.rays D.painted ⊆ {D.source m} := by
    rintro _ ⟨i,hi,rfl⟩
    exact by_contra fun hh => h i ⟨hi,hh⟩
  have hh := Set.ncard_mono he
  rw [Set.ncard_singleton] at hh
  have := D.breadth
  omega

theorem on_j (hn : D.other n) : D.label n ∈ F₃ ∙ D.label j :=
  by_contra fun h => hn.2 (D.off_ray ⟨hn.1,h⟩)
theorem in_Q (hn : D.other n) : D.source n ≤ D.planeQ := D.on_label D.hj D.free hn.1 (D.on_j hn)

theorem tracked (ho : o ∈ D.painted) (ho' : D.label o ∉ F₃ ∙ D.label m)
    (hp : p ∈ D.source o) : D.traced p := by
  by_cases hh : D.label o ∈ F₃ ∙ D.label j
  · exact D.on_trace ho hh hp
  have hm := (D.off_ray ⟨ho,hh⟩).le hp
  have ha : Apart F₃ (D.label m) (D.label o) :=
    ⟨(D.flag_live D.hf D.hm.1.1).mpr D.hm.2,ho'⟩
  obtain ⟨r,t,he⟩ := ha.expand (D.full_flag D.hf) (D.tag_space D.hm.1.1) (D.tag_space ho.1.1)
    (D.tag_space D.hj.1.1)
  intro X _ F hF hx
  have hu (i) (hi : i ∈ D.planePart) (hp : p ∈ D.source i) : F (dy p (D.label i)) = 0 := by
    have hh : F (dy p (D.label i)) = c i *ᵥ X *ᵥ p := by
      obtain ⟨d,rfl⟩ := mem_span_singleton.mp ((D.generated hi).le hp)
      rw [dy,smul_vecMulVec,map_smul,mulVec_smul,mulVec_smul]
      exact congrArg (d • ·) (hF i hi)
    rw [hh,hx,mulVec_zero]
  rw [he,dy,vecMulVec_add,vecMulVec_smul,vecMulVec_smul,map_add,map_smul,map_smul,← dy,← dy,
    hu m D.hm.1 hm,hu o ho.1 hp,smul_zero,smul_zero,zero_add]

theorem same_outer (hn : D.other n) (ho : o ∈ D.outer n) (hi : i ∈ D.outer n) :
    D.source i = D.source o := by
  have h₀ := Set.ncard_sdiff_singleton_of_mem
    (show D.source n ∈ D.rays D.painted from ⟨_,hn.1,rfl⟩)
  have he (r) (hr : r ∈ D.outer n) :
      D.source r ∈ D.rays D.painted \ {D.source n} := ⟨⟨_,hr.1,rfl⟩,hr.2.2⟩
  rcases D.breadth with h|h
  · rw [h] at h₀
    obtain ⟨A,hA⟩ := Set.ncard_eq_one.mp h₀
    exact (show D.source i = A from hA.le (he i hi)).trans
      (show D.source o = A from hA.le (he o ho)).symm
  have hs : D.source m ∈ D.rays D.painted \ {D.source n} := ⟨⟨_,D.hm,rfl⟩,hn.2.symm⟩
  have ht := Set.ncard_sdiff_singleton_of_mem hs
  obtain ⟨A,hA⟩ := Set.ncard_eq_one.mp (show _ = 1 from ht.trans (by omega))
  have hu (r) (hr : r ∈ D.outer n) : D.source r = A :=
    hA.le ⟨he r hr,fun hh => hr.2.1 (D.three_uniform h D.hm hr.1 (Eq.symm hh))⟩
  exact (hu _ hi).trans (hu _ ho).symm

theorem projected_axis (hy : D.label m ⬝ᵥ y = 0)
    (ht : t ⊆ D.planePart)
    (hu : ∀ i ∈ D.painted, i ∈ t → D.label i ∉ F₃ ∙ D.label m → D.source i ≤ L)
    (hX : X ∈ hull (D.joint f) t) : X *ᵥ y ∈ L := by
  refine (hull_le (S := L.comap (BasisCase.pick y))).mpr (fun i hi => ?_) hX
  change dy (D.lead i) (D.label i) *ᵥ y ∈ L
  rw [dy_project]
  by_cases hh : D.label i ∈ F₃ ∙ D.label m
  · obtain ⟨r,hr⟩ := mem_span_singleton.mp hh
    rw [← hr,smul_dotProduct,hy,smul_zero,zero_smul];exact zero_mem _
  have hn : D.label i ≠ 0 := fun h => hh (by rw [h];exact zero_mem _)
  exact L.smul_mem _ (hu _ ⟨ht hi,(D.flag_live D.hf (ht hi).1).mp hn⟩ hi hh (D.point (ht hi).1).1)

theorem cross : D.label j ∉ F₃ ∙ D.label m := fun h => D.contrast (Twin.other_eq (D.tag D.hj) h)

theorem outer_exists (hn : D.other n) : (D.outer n).Nonempty := by
  obtain ⟨y,hy,hy'⟩ := Ribbon.dual D.cross
  by_contra ht
  have he : D.planeQ ≤ D.source n := by
    intro p hp
    apply ((D.source n).smul_mem_iff hy').mp
    rw [← dy_project]
    exact D.projected_axis hy (Set.Subset.refl _)
      (fun i hi _ hh => (show D.source i = D.source n from by_contra fun h =>
        ht ⟨_,hi,hh,h⟩).le) (D.via.mp (D.through D.free hp))
  have hh := finrank_mono he
  rw [D.plane_dim,D.one_source hn.1.1] at hh
  exact Nat.not_succ_le_self _ hh

theorem lone (hn : D.other n) (hh : D.level (D.lead n) = ⊤)
    (hi : i ∈ D.painted) (hs : D.source i = D.source n) : i = n := by
  have h : D.other i := ⟨hi,fun hu => hn.2 (hs.symm.trans hu)⟩
  have hu : D.label i ∈ F₃ ∙ D.label n :=
    (span_singleton_le_iff_mem _ _).mpr (Twin.other_eq
      ((D.flag_live D.hf hn.1.1.1).mpr hn.1.2) (D.on_j hn)) (D.on_j h)
  by_contra hne
  have hm := D.duplicate D.hf hn.1 hi (Ne.symm hne) (D.proportional hi hn.1 hs.symm
    (Twin.other_eq ((D.flag_live D.hf hi.1.1).mpr hi.2) hu))
  obtain ⟨z,hz,h⟩ := D.mark_perp ⟨hn.1,hm⟩
  apply hz
  rw [← dotProduct_eq_zero_iff]
  intro t
  obtain ⟨Y,hY,he⟩ := hh.ge (show t ∈ (⊤ : Lines F₃) from Submodule.mem_top)
  exact he ▸ h Y hY

theorem projected_outer (hn : D.other n) (ho : o ∈ D.outer n)
    (hh : D.level (D.lead n) = ⊤) (hv : v ∈ P) (ha : a n *ᵥ v = 0)
    (hs : k ∈ D.single) (hk : k ∈ D.ridge) : a k *ᵥ v ∈ D.source o := by
  obtain ⟨y,hy,hy'⟩ := Ribbon.dual D.cross
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (D.same_single D.hj D.free hs)
  have he : D.label k ⬝ᵥ y ≠ 0 := by
    rw [← hr,smul_dotProduct]
    exact smul_ne_zero (show r ≠ 0 from fun hz => D.tag hk (by rw [← hr,hz,zero_smul])) hy'
  have hu := D.sum_net hv (D.torch k) (t := D.planePart \ {n}) Set.sdiff_subset (by
    intro i hi h
    have hh : i = n := by_contra fun hh => h ⟨hi,hh⟩
    rw [hh,FiveLeaves.transit,ha,dy,zero_vecMulVec])
  rw [D.beam_signal hs] at hu
  apply ((D.source o).smul_mem_iff he).mp
  rw [← dy_project]
  exact D.projected_axis hy Set.sdiff_subset (fun i hi ht h => (D.same_outer hn ho
    ⟨hi,h,fun he => ht.2 (D.lone hn hh hi he)⟩).le) hu

theorem dropout (hn : D.other n) : ∃ v ∈ P, v ≠ 0 ∧ a n *ᵥ v = 0 := by
  have hh := dim_map (a n).mulVecLin P
  rw [D.plane,show finrank F₃ (P.map (a n).mulVecLin) = 1 from D.one_source hn.1.1] at hh
  change 1 + finrank F₃ (P ⊓ (a n).mulVecLin.ker : Lines F₃) = 2 at hh
  obtain ⟨q,hq,hq0⟩ := nonzero_of_dim (A := P ⊓ (a n).mulVecLin.ker) (by omega)
  exact ⟨q,hq.1,hq0,hq.2⟩

end MonoC

end

structure Duet (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃)
    (m j r₀ k : I) (d : F₃) : Prop extends MonoC a b c P s f m j r₀ where
  hk : k ∈ toMonoC.toRibbon.toFiveLeaves.ridge
  hs : k ∈ toMonoC.toRibbon.single
  hne : k ≠ j
  he : d • toMonoC.toRibbon.label j = toMonoC.toRibbon.label k

section

variable {r₀ : I} {d₀ : F₃}

namespace Duet

variable (D : Duet a b c P s f m j r₀ k d₀)
include D

abbrev key (_D : Duet a b c P s f m j r₀ k d₀) := d₀ • c j - c k

theorem ne : d₀ ≠ 0 := fun h => D.tag D.hk (by rw [← D.he];exact (smul_eq_zero.mpr (.inl h)))
theorem source_k : D.source k = D.planeQ := by
  apply Submodule.eq_of_le_of_finrank_le
  · intro p hp
    have hu := D.via.mp (D.through D.hs hp)
    rw [← D.he,dy,vecMulVec_smul] at hu
    exact (D.single_channel D.hj D.free).ge (D.via.mpr ((D.network.smul_mem_iff D.ne).mp hu))
  rw [D.source_dim D.hk.1,D.plane_dim]

theorem action (hX : X ∈ D.host) (hv : v ∈ P) (hw : w ∈ P)
    (hv' : a j *ᵥ v = p) (hw' : a k *ᵥ w = p) :
    D.key *ᵥ X *ᵥ p = d₀ • D.beam j X • v - D.beam k X • w := by
  obtain ⟨F,hF⟩ := D.interpolate D.hf hX
  rw [← D.beam_value D.free hv hF,← D.beam_value D.hs hw hF,
    hv',hw',← D.he,dy,dy,vecMulVec_smul,map_smul,smul_sub,sub_sub_sub_cancel_right,key,
    sub_mulVec,smul_mulVec]

theorem first (hv : v ∈ P) : D.key *ᵥ b j *ᵥ a j *ᵥ v = d₀ • v := by
  obtain ⟨w,hw,he⟩ := D.source_k.ge (show a j *ᵥ v ∈ D.planeQ from ⟨_,hv,rfl⟩)
  rw [D.action (mem_hull b D.hj.1) hv hw rfl he,D.bright D.free,
    D.dull D.hs D.hj.1 D.hne.symm,one_smul,zero_smul,sub_zero]

theorem second (hw : w ∈ P) : D.key *ᵥ b k *ᵥ a k *ᵥ w = -w := by
  obtain ⟨v,hv,he⟩ := D.source_k.le (show a k *ᵥ w ∈ D.source k from ⟨_,hw,rfl⟩)
  rw [D.action (mem_hull b D.hk.1) hv hw he rfl,D.bright D.hs,
    D.dull D.free D.hk.1 D.hne,one_smul,zero_smul,smul_zero,zero_sub]

theorem silent (hX : X ∈ D.cone) (hp : p ∈ D.planeQ) :
    X *ᵥ p ∈ D.key.mulVecLin.ker := by
  obtain ⟨w,hw,he'⟩ := D.source_k.ge hp
  obtain ⟨v,hv,he⟩ := hp
  change D.key *ᵥ X *ᵥ p = 0
  rw [D.action (D.cone_le hX) hv hw he he',D.dark D.free hX,D.dark D.hs hX,
    zero_smul,smul_zero,zero_smul,sub_zero]

theorem reaches : P ≤ D.key.mulVecLin.range := by
  intro v hv
  refine ⟨d₀⁻¹ • (b j *ᵥ a j *ᵥ v),?_⟩
  rw [map_smul,mulVecLin_apply,D.first hv,inv_smul_smul₀ D.ne]

theorem slim : finrank F₃ D.key.mulVecLin.ker ≤ 1 := by
  have hh := finrank_mono D.reaches
  have he := D.key.mulVecLin.finrank_range_add_finrank_ker
  rw [D.plane] at hh
  rw [dimV] at he
  have he' : finrank F₃ D.key.mulVecLin.range + finrank F₃ D.key.mulVecLin.ker = 3 := he
  exact Nat.le_of_add_le_add_left ((Nat.add_le_add_right hh _).trans he'.le : 2 + _ ≤ 2 + 1)

theorem tall_j (p) (hp : p ∈ D.planeQ) (hp' : p ≠ 0) : b j *ᵥ p ≠ 0 := by
  obtain ⟨v,hv,rfl⟩ := hp
  intro he
  have hh := D.first hv
  rw [mulVecLin_apply] at he
  rw [he,mulVec_zero] at hh
  exact hp' (by rw [(smul_eq_zero_iff_right D.ne).mp hh.symm,map_zero])

theorem tall_k (p) (hp : p ∈ D.planeQ) (hp' : p ≠ 0) : b k *ᵥ p ≠ 0 := by
  obtain ⟨v,hv,rfl⟩ := D.source_k.ge hp
  intro he
  have hh := D.second hv
  rw [mulVecLin_apply] at he
  rw [he,mulVec_zero,eq_comm,neg_eq_zero] at hh
  exact hp' (by rw [hh,map_zero])

theorem low (hv : v ∈ P) {r : F₃} (hr : a k *ᵥ (r • v) = a j *ᵥ v) :
    D.level (a j *ᵥ v) ≠ ⊤ := by
  intro hh
  have hu : P ≤ F₃ ∙ v := by
    intro w hw
    obtain ⟨z,rfl⟩ := D.reaches hw
    obtain ⟨X,hX,he⟩ := hh.ge (show z ∈ (⊤ : Lines F₃) from Submodule.mem_top)
    rw [← he]
    change D.key *ᵥ X *ᵥ a j *ᵥ v ∈ F₃ ∙ v
    rw [D.action hX hv (P.smul_mem r hv) rfl hr]
    exact sub_mem (smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self _)))
      (smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self _)))
  exact Nat.not_succ_le_self _ (D.plane.ge.trans ((finrank_mono hu).trans (Twin.one _ _)))

theorem low_traced : ∃ z ∈ D.planeQ, z ≠ 0 ∧ D.traced z ∧ D.level z ≠ ⊤ := by
  obtain ⟨n,hn⟩ := D.another_ray
  by_cases hh : D.level (D.lead n) = ⊤
  swap
  · have hs := D.point hn.1.1.1
    exact ⟨_,D.in_Q hn hs.1,hs.2,D.on_trace hn.1 (D.on_j hn) hs.1,hh⟩
  obtain ⟨o,ho⟩ := D.outer_exists hn
  obtain ⟨v,hv,hv0,ha⟩ := D.dropout hn
  have hej := D.projected_outer hn ho hh hv ha D.free D.hj
  have hek := D.projected_outer hn ho hh hv ha D.hs D.hk
  obtain ⟨r,hr⟩ := Gauge.align (D.one_source ho.1.1).le hek
    (D.point_nonzero D.hk.1 hv hv0) hej
  exact ⟨_,⟨v,hv,rfl⟩,D.point_nonzero D.hj.1 hv hv0,D.tracked ho.1 ho.2.1 hej,
    D.low hv (by rw [mulVec_smul];exact hr)⟩

theorem resolved (hz : z ∈ D.planeQ) (hz0 : z ≠ 0) (ht : D.traced z)
    (hX : X ∈ D.cone) {r t : F₃}
    (he : X *ᵥ z = r • b j *ᵥ z + t • b k *ᵥ z) : r = 0 ∧ t = 0 := by
  let Y := X - (r • b j + t • b k)
  have hY : Y ∈ D.host := D.host.sub_mem (D.cone_le hX)
    (add_mem (smul_mem _ _ (mem_hull b D.hj.1)) (smul_mem _ _ (mem_hull b D.hk.1)))
  have hy : Y *ᵥ z = 0 := by
    rw [show Y = _ from rfl,sub_mulVec,add_mulVec,smul_mulVec,smul_mulVec,he,sub_self]
  have hj := D.trace_read D.free hz hz0 ht hY hy
  have hk := D.trace_read D.hs (D.source_k.ge hz) hz0 ht hY hy
  rw [MonoC.beam,show Y = _ from rfl,sub_mul,add_mul,smul_mul_assoc,smul_mul_assoc,
    trace_sub,trace_add,trace_smul,trace_smul,
    show trace (X * D.torch j) = 0 from D.dark D.free hX,
    show trace (b j * D.torch j) = 1 from D.bright D.free,
    show trace (b k * D.torch j) = 0 from D.dull D.free D.hk.1 D.hne,smul_zero,
    smul_eq_mul,mul_one,add_zero,zero_sub,neg_eq_zero] at hj
  rw [MonoC.beam,show Y = _ from rfl,sub_mul,add_mul,smul_mul_assoc,smul_mul_assoc,
    trace_sub,trace_add,trace_smul,trace_smul,
    show trace (X * D.torch k) = 0 from D.dark D.hs hX,
    show trace (b k * D.torch k) = 1 from D.bright D.hs,
    show trace (b j * D.torch k) = 0 from D.dull D.hs D.hj.1 D.hne.symm,smul_zero,
    smul_eq_mul,mul_one,zero_add,zero_sub,neg_eq_zero] at hk
  exact ⟨hj,hk⟩

theorem drops : ∃ z ∈ D.planeQ, z ≠ 0 ∧ ∀ X ∈ D.cone, X *ᵥ z = 0 := by
  obtain ⟨z,hz,hz0,ht,hh⟩ := D.low_traced
  have ha : Apart F₃ (b j *ᵥ z) (b k *ᵥ z) := by
    refine ⟨D.tall_j _ hz hz0,fun h => ?_⟩
    obtain ⟨r,hr⟩ := mem_span_singleton.mp h
    exact one_ne_zero (D.resolved hz hz0 ht (D.cone.zero_mem) (r := -r) (t := 1) (by
      rw [zero_mulVec,one_smul,neg_smul,hr,neg_add_cancel])).2
  refine ⟨z,hz,hz0,fun X hX => ?_⟩
  obtain ⟨r,t,he⟩ := Stripe.expand (L := D.level z)
    (show b j *ᵥ z ∈ D.level z from ⟨_,mem_hull b D.hj.1,rfl⟩)
    (show b k *ᵥ z ∈ D.level z from ⟨_,mem_hull b D.hk.1,rfl⟩) ha hh
    (show X *ᵥ z ∈ D.level z from ⟨_,D.cone_le hX,rfl⟩)
  obtain ⟨rfl,rfl⟩ := D.resolved hz hz0 ht hX he
  rw [he,zero_smul,zero_smul,zero_add]

end Duet

end

section

variable {r₀ : I} {v₀ : V F₃}

namespace Hold

variable (D : Hold a b c P s f m j r₀ x v₀ v q)
include D

theorem no_duet {d₀ : F₃} (E : Duet a b c P s f m j r₀ k d₀) : False := by
  have hh : q ∉ D.planeQ := fun h => E.tall_j q h D.q_ne (D.killed_at D.free)
  have G : Screen a b c P s f m j r₀ x v₀ v q D.planeQ E.key.mulVecLin.ker :=
    ⟨D,D.plane_dim,E.slim,hh,fun _ hX _ hp => E.silent hX hp⟩
  obtain ⟨z,hz,hz0,hu⟩ := E.drops
  obtain ⟨X,hX,hx⟩ := G.peak hz hz0 hu
  obtain ⟨i,u,l,w,H⟩ := hX.stripe
  exact H.impossible (fun hp => hX.lit (hx _ hp)) (mem_hull b D.free)
    (MonoC.visits D.plane_dim hh H.next_ne E.tall_j (D.killed_at D.free))

theorem impossible : False := by
  obtain ⟨k,hk,hne⟩ := D.another
  by_cases hh : k ∈ labels c P s
  · obtain ⟨r,hr⟩ := mem_span_singleton.mp (D.same_single D.hj D.free hk)
    exact D.no_duet (k := k) ⟨D.toMonoC,⟨hk.1,hh⟩,hk,hne,hr⟩
  exact (show SpareHold a b c P s f m j r₀ x v₀ v q k from ⟨D,hk.1,hh⟩).impossible

end Hold

namespace Tint

variable (D : Tint a b c P s f m j r₀ x v₀)
include D

theorem shakes (hv : v ∈ P) (hv0 : v ≠ 0) :
    ∃ i ∈ D.circuit, D.input i *ᵥ v ≠ D.input r₀ *ᵥ v := by
  by_contra! h
  exact (show Hold a b c P s f m j r₀ x v₀ v (D.input r₀ *ᵥ v) from
    ⟨D,hv,hv0,h⟩).impossible

theorem avoids (hi : i ∈ D.planePart) :
    dy D.pt D.color ∈ hull (D.joint f) (D.planePart \ {i}) := by
  have hh := dim_map (a i).mulVecLin P
  rw [D.plane,show finrank F₃ (P.map (a i).mulVecLin) = 1 from D.one_source hi] at hh
  change 1 + finrank F₃ (P ⊓ (a i).mulVecLin.ker : Lines F₃) = 2 at hh
  obtain ⟨v,hv,hv0⟩ := nonzero_of_dim (A := P ⊓ (a i).mulVecLin.ker) (by omega)
  obtain ⟨k,hk,hne⟩ := D.shakes hv.1 hv0
  obtain ⟨r,hr⟩ := mem_span_singleton.mp
    ((D.generated D.hm.1).le (D.difference hk D.root hv.1))
  have hr' : r ≠ 0 := fun h => hne (sub_eq_zero.mp (hr.symm.trans (by rw [h,zero_smul])))
  have hu := D.sum_net hv.1 (D.test k r₀) (t := D.planePart \ {i}) Set.sdiff_subset (by
    intro l hl h
    have hh : l = i := by_contra fun hh => h ⟨hl,hh⟩
    rw [hh,FiveLeaves.transit,show a i *ᵥ v = 0 from hv.2,dy,zero_vecMulVec])
  rw [D.score hk D.root,← hr,dy,smul_vecMulVec] at hu
  exact ((hull (D.joint f) (D.planePart \ {i})).smul_mem_iff hr').mp hu

theorem dark_factor {i : D.planePart} (hi : i.val ∉ active b (leaves a b P s)) :
    ∃ F : M F₃ →ₗ[F₃] F₃, ∀ k ∈ D.planePart, F (D.joint f k) =
      if k = i.val then (1 : F₃) else 0 := by
  apply factor_hull
  intro w hw
  rw [sum_eq_single i (fun k _ hk => by
      rw [ite_eq_right (show k.val ≠ i.val from fun he => hk (Subtype.ext he)),smul_zero])
    (fun h => (h (mem_univ i)).elim),ite_eq_left rfl,
    show w i = 0 from by_contra fun h => hi (D.hit_joint D.hf hw h),zero_smul]

theorem lit_factor {w : D.planePart → F₃}
    (hw : synth (D.joint f) D.planePart w = dy D.pt D.color)
    {i : D.planePart} (hi : i.val ∉ active b (leaves a b P s)) : w i = 0 := by
  obtain ⟨F,hF⟩ := D.dark_factor hi
  have he : hull (D.joint f) (D.planePart \ {i.val}) ≤ F.ker :=
    hull_le.mpr fun k hk => LinearMap.mem_ker.mpr ((hF k hk.1).trans (ite_eq_right hk.2))
  have hh := LinearMap.mem_ker.mp (he (D.avoids i.property))
  rw [← hw,synth,Fintype.linearCombination_apply,map_sum,sum_eq_single i (fun k _ hk => by
      rw [map_smul,show F (onSet _ _ k) = _ from hF k.val k.property,
        ite_eq_right (show k.val ≠ i.val from fun he => hk (Subtype.ext he)),smul_zero])
    (fun h => (h (mem_univ i)).elim),map_smul,
    show F (onSet _ _ i) = _ from hF i.val i.property,ite_eq_left rfl,smul_eq_mul,mul_one] at hh
  exact hh

theorem lit (hy : D.color ⬝ᵥ y ≠ 0)
    (h : ∀ i, D.mark i → D.label i ⬝ᵥ y ≠ 0 → D.source i ≤ L) : D.pt ∈ L := by
  obtain ⟨w,hw⟩ := (sum_image _ _).ge D.channel_contains
  have hw' : synth (D.joint f) D.planePart w = dy D.pt D.color := hw
  apply (L.smul_mem_iff hy).mp
  rw [← dy_project,← hw',synth,Fintype.linearCombination_apply,sum_mulVec]
  refine sum_mem fun i _ => ?_
  by_cases hi : i.val ∈ active b (leaves a b P s)
  swap
  · rw [D.lit_factor hw' hi,zero_smul,zero_mulVec];exact zero_mem _
  rw [smul_mulVec]
  change w i • dy (D.lead i) (D.label i) *ᵥ y ∈ L
  rw [dy_project]
  by_cases he : D.label i ⬝ᵥ y = 0
  · rw [he,zero_smul,smul_zero];exact zero_mem _
  have hp := (D.flag_live D.hf i.property.1).mp
    (show D.label i ≠ 0 from fun e => he (by rw [e,zero_dotProduct]))
  exact L.smul_mem _ (L.smul_mem _ (h _ ⟨⟨i.property,hp⟩,hi⟩ he (D.point i.property.1).1))

theorem off_mark : ∃ n, D.mark n ∧ D.source n = D.source m := by
  obtain ⟨y,hy,hy'⟩ := Ribbon.dual D.apart
  by_contra! h
  apply D.pt_ne
  exact (Submodule.mem_bot _).mp (D.lit hy' (fun n hn hh =>
    (h _ hn (D.off_ray ⟨hn.1,fun he => by
      obtain ⟨r,hr⟩ := mem_span_singleton.mp he
      exact hh (by rw [← hr,smul_dotProduct,hy,smul_zero])⟩)).elim))

theorem low : D.level D.pt ≠ ⊤ := by
  obtain ⟨n,hn,he⟩ := D.off_mark
  exact D.low_mark hn he

theorem hidden : 2 ≤ finrank F₃ (D.atPoint D.pt) := by
  have hh := dim_map (BasisCase.pick D.pt) D.host
  have he := finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr D.low)
  rw [finrank_top,dimV] at he
  change finrank F₃ (D.level D.pt) + finrank F₃ (D.atPoint D.pt) = width b D.regular at hh
  rw [D.regular_width] at hh
  omega

theorem same_pt (hi : i ∈ D.painted) (he : D.source i = D.source m) :
    D.label i ∈ F₃ ∙ D.label m := by
  obtain ⟨n,hn,hh⟩ := D.off_mark
  exact D.same_color D.hf hn D.hm hi hh.symm (he.trans hh.symm)

theorem meets_pt (hi : i ∈ D.painted) (hp : D.pt ∈ D.source i) :
    D.source i = D.source m := by
  refine Eq.symm (Submodule.eq_of_le_of_finrank_le ?_ (by rw [D.one_source hi.1,D.one_source D.hm.1]))
  rw [D.generated D.hm.1,span_singleton_le_iff_mem]
  exact hp

theorem two_only (hp : D.pt ∈ D.planeQ)
    (hi : D.mark i) (hk : D.mark k) (hl : D.mark l)
    (hik : D.source i ≠ D.source k) (hil : D.source i ≠ D.source l)
    (hkl : D.source k ≠ D.source l) : False := by
  let t := fun i => Side.face a P s (D.source i)
  have he (m) (hm : D.mark m) (o) (ho : o ∈ t m) : D.source o = D.source m :=
    D.same_face (D.one_source hm.1.1) ho
  have hd (m n) (hm : D.mark m) (hn : D.mark n) (hh : D.source m ≠ D.source n) :
      Disjoint (t m) (t n) := Set.disjoint_left.mpr fun _ h h' =>
    hh ((he _ hm _ h).symm.trans (he _ hn _ h'))
  have hQ (n) (hn : n ∈ D.painted) : D.source n ≤ D.planeQ := by
    by_cases h : D.source n = D.source m
    · rw [h,D.generated D.hm.1,span_singleton_le_iff_mem];exact hp
    exact D.in_Q ⟨hn,h⟩
  have ht (m) (hm : D.mark m) :
      t m ⊆ {o ∈ D.planePart | D.source o ≤ D.planeQ} := fun _ h =>
    ⟨covers_linear (D.one_source hm.1.1) h,(D.le_face h).trans (hQ _ hm.1)⟩
  have hu := Set.ncard_mono (Set.union_subset (Set.union_subset (ht _ hi) (ht _ hk)) (ht _ hl))
  rw [Set.ncard_union_eq (Set.disjoint_union_left.mpr ⟨hd _ _ hi hl hil,hd _ _ hk hl hkl⟩),
    Set.ncard_union_eq (hd _ _ hi hk hik)] at hu
  have hz := le_trans (show 8 ≤ 3+3+3 from by decide) ((Nat.add_le_add (Nat.add_le_add
    (D.hit_count hi.1 hi.2) (D.hit_count hk.1 hk.2)) (D.hit_count hl.1 hl.2)).trans hu)
  obtain ⟨y,hy,z,hh,hz,hy'⟩ := D.under_plane D.plane_dim rfl D.five.ge hz
  exact D.blind_dyad hy' hz (fun _ hn _ hx => normal_mem.mp hy _ (hQ _ hn hx)) hh

theorem pure : D.color ∈ F₃ ∙ D.label m := by
  by_contra hn
  have hp : D.pt ∈ D.planeQ := by_contra (fun he => hn (D.same_hue he))
  obtain ⟨y,hy,hy'⟩ := Ribbon.dual hn
  have he (k) (hk : D.mark k) (hh : D.label k ⬝ᵥ y ≠ 0) : D.source k ≠ D.source m := by
    intro ht
    obtain ⟨r,hr⟩ := mem_span_singleton.mp (D.same_pt hk.1 ht)
    exact hh (by rw [← hr,smul_dotProduct,hy,smul_zero])
  obtain ⟨k,hk,hk'⟩ : ∃ k, D.mark k ∧ D.label k ⬝ᵥ y ≠ 0 := by
    by_contra! h
    exact D.pt_ne ((Submodule.mem_bot _).mp (D.lit hy' (fun k hk hh => (hh (h _ hk)).elim)))
  obtain ⟨n,hmark,he'⟩ := D.off_mark
  refine he _ hk hk' (D.meets_pt hk.1 (D.lit hy' fun l hl hhl => ?_))
  exact (show D.source l = D.source k from by_contra fun h => D.two_only hp hl hk hmark h
    (fun e => he _ hl hhl (e.trans he')) (fun e => he _ hk hk' (e.trans he'))).le

def coefficient (D : Tint a b c P s f m j r₀ x v₀) := (mem_span_singleton.mp D.pure).choose
abbrev tone (D : Tint a b c P s f m j r₀ x v₀) (i : I) := D.output i - D.coefficient • c m

theorem signal : D.coefficient • D.label m = D.color := (mem_span_singleton.mp D.pure).choose_spec
theorem tone_in (hi : i ∈ D.circuit) (z : V F₃) : D.tone i *ᵥ z ∈ P := by
  have he : f ᵥ* D.output i = D.color := by
    rw [output,vecMul_smul,show f ᵥ* c i = D.label i from rfl,← D.ratio_eq hi,
      inv_smul_smul₀ (D.ratio_ne hi)]
  apply (normal_normal P).le
  rw [normal_mem]
  intro y hy
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp (D.hf.le hy)
  rw [dotProduct_smul,dotProduct_comm,dotProduct_mulVec,tone,vecMul_sub,he,vecMul_smul,
    show D.coefficient • (f ᵥ* c m) = _ from D.signal,sub_self,zero_dotProduct,smul_zero]

theorem melody (hi : i ∈ D.circuit) (hk : k ∈ D.circuit) (hq : q ∈ P) (hX : X ∈ D.host) :
    D.tone i *ᵥ X *ᵥ D.input i *ᵥ q - D.tone k *ᵥ X *ᵥ D.input k *ᵥ q =
      D.delta i k X • q := by
  obtain ⟨F,hF⟩ := D.interpolate D.hf hX
  have he (z) (hz : z ∈ D.source m) :
      F (dy z D.color) = D.coefficient • c m *ᵥ X *ᵥ z := by
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp ((D.generated D.hm.1).le hz)
    rw [← D.signal,dy,vecMulVec_smul,smul_vecMulVec,map_smul,map_smul,mulVec_smul,mulVec_smul]
    exact congrArg (D.coefficient • ·) (congrArg (r • ·) (hF m D.hm.1))
  rw [← D.solo hi hk hq hF,he _ (D.difference hi hk hq),tone,tone,sub_mulVec,sub_mulVec,
    mulVec_sub,mulVec_sub,smul_sub,sub_sub_sub_comm,smul_mulVec D.coefficient,
    smul_mulVec D.coefficient]

theorem plane_action : PlaneAction P D.circuit D.pt D.host b D.input D.tone D.delta :=
  ⟨D.plane,D.many,fun hi => mem_hull b hi.1,
    fun hi hk hq => (D.generated D.hm.1).le (D.difference hi hk hq),
    fun hi => D.tone_in hi,fun hi hk hq hX => D.melody hi hk hq hX,
    fun hi hk he => D.loud hi hk he, fun hi hk hl => D.mute hi hk hl.1⟩

theorem fill (hi : i ∈ D.circuit) (ht : D.pt ∉ D.source i) (x : V F₃) :
    ∃ q ∈ P, ∃ t : F₃, x = D.input i *ᵥ q + t • D.pt := by
  obtain ⟨t,z,hz,hx⟩ := MonoC.express (D.source_dim hi.1) ht x
  obtain ⟨q,hq,rfl⟩ := (D.image hi).ge hz
  exact ⟨_,hq,t,hx⟩

theorem another (hc : D.circuit.ncard ≤ 3) : ∃ k ∈ D.single, k ≠ j := by
  by_contra! h
  have he := Set.ncard_le_ncard (show D.single ⊆ {j} from fun i hi => h i hi)
  rw [Set.ncard_singleton] at he
  have := D.sizes
  omega

theorem tall_second (hc : D.circuit.ncard ≤ 3) :
    ∃ k ∈ D.single, ∃ S : Lines F₃, finrank F₃ S = 2 ∧ ∀ z ∈ S, z ≠ 0 → b k *ᵥ z ≠ 0 := by
  obtain ⟨k,hk,hne⟩ := D.another hc
  by_cases hh : k ∈ labels c P s
  · obtain ⟨r,hr⟩ := mem_span_singleton.mp (D.same_single D.hj D.free hk)
    have E : Duet a b c P s f m j r₀ k r := ⟨D.toMonoC,⟨hk.1,hh⟩,hk,hne,hr⟩
    exact ⟨_,hk,_,D.plane_dim,E.tall_k⟩
  have ho : k ∈ D.spare := ⟨hk.1,hh⟩
  exact ⟨_,hk,_,D.source_dim hk.1,fun p hp hp0 h => D.chosen ho p hp hp0 (by rw [h];exact zero_mem _)⟩

theorem spread_single (hc : D.circuit.ncard ≤ 3) (hL : finrank F₃ L ≤ 1)
    (h : ∀ X ∈ D.cspace, ∀ z, X *ᵥ z ∈ L) : False := by
  obtain ⟨k,hk,S,hS,he⟩ := D.tall_second hc
  have hl : S ⊓ (b k).mulVecLin.ker = ⊥ :=
    eq_bot_iff.mpr (fun z hz => by_contra fun hn => he _ hz.1 hn hz.2)
  have hh := finrank_mono (show S.map (b k).mulVecLin ≤ L from by
    rintro _ ⟨z,_,rfl⟩
    exact h _ (mem_hull b hk) z)
  have hu := dim_map (b k).mulVecLin S
  rw [hl,finrank_bot,add_zero,hS] at hu
  rw [hu] at hh
  exact Nat.not_succ_le_self _ (hh.trans hL)

theorem three_tones (_hk : k ∈ D.circuit) (i : I)
    (h : ∀ l ∈ D.circuit, ∃ r : F₃, D.tone l - D.tone k = r • (D.tone i - D.tone k)) :
    D.circuit.ncard ≤ 3 := by
  let g : D.circuit → F₃ := fun l => (h _ l.property).choose
  have he (l : D.circuit) := show D.tone l - D.tone k = g l • (D.tone i - D.tone k) from
    (h _ l.property).choose_spec
  have hh : Function.Injective g := fun l o ho => Subtype.ext (by_contra fun hn =>
    D.plane_action.displaced l.property o.property hn (sub_left_inj.mp (by rw [he,he,ho] : D.tone l - D.tone k =
      D.tone o - D.tone k)))
  have ht := Fintype.card_le_of_injective g hh
  rwa [Set.fintypeCard_eq_ncard,show Fintype.card F₃ = 3 from ZMod.card 3] at ht

theorem subdued (hi : i ∈ D.circuit) (hk : k ∈ D.circuit)
    (hX : X ∈ D.host) (hx : X *ᵥ D.pt = 0) : D.delta i k X = 0 := by
  by_contra hd
  have hp : D.pt ∉ D.source k := by
    intro hp
    obtain ⟨q,hq,he⟩ := (D.image hk).ge hp
    have hu := D.plane_action.vary hi hk hq hX hx
    rw [mulVecLin_apply] at he
    rw [he,hx,mulVec_zero] at hu
    exact D.pt_ne (by rw [← he,(smul_eq_zero_iff_right hd).mp hu.symm,mulVec_zero])
  have hik : i ≠ k := fun he => hd (by rw [he,D.tune_self])
  obtain ⟨Y,hY,hy,hdy⟩ := zero_on_subspace _ D.hidden (D.test i k)
  have hs := fun l hl => D.plane_action.slope hi hk (D.fill hk hp) hX hx hd hY.1 hY.2 hy hdy (l := l) hl
  obtain ⟨l,hl,hli,hlk⟩ := D.plane_action.third i k
  obtain ⟨r,hr⟩ := hs l hl
  refine D.spread_single (D.three_tones hk i hs) (D.plane_action.onto hi hk hX hx hd) fun Z hZ => ?_
  exact (D.plane_action.on_kernel hi hk hl hik hli.symm hlk hr (D.fill hk hp) (D.cspace_le hZ)
    (fun ha hb => D.quiet ha hb hZ)).2

theorem silent : D.atPoint D.pt ≤ D.cspace :=
  fun _ h => D.asleep D.root h.1 (fun _ hi => D.subdued hi D.root h.1 h.2)

theorem two_s : D.single.ncard = 2 := by
  have hu := D.hidden.trans ((finrank_mono D.silent).trans D.counts.2.1.le)
  have := D.sizes
  have := D.many
  omega

theorem three_c : D.circuit.ncard = 3 := by have := D.sizes; have := D.two_s; omega
theorem single_dim : finrank F₃ D.cspace = 2 := D.counts.2.1.trans D.two_s
theorem cone_dim : finrank F₃ D.cone = 2 := by have := D.counts.1; have := D.three_c; omega

theorem single_eq : D.atPoint D.pt = D.cspace :=
  Submodule.eq_of_le_of_finrank_le D.silent (D.single_dim.le.trans D.hidden)

theorem killed (hX : X ∈ D.cspace) : X *ᵥ D.pt = 0 := (D.single_eq.ge hX).2
theorem killed_at (hi : i ∈ D.single) : b i *ᵥ D.pt = 0 := D.killed (mem_hull b hi)

theorem on_cone (hX : X ∈ D.cone) (hx : X *ᵥ D.pt = 0) : X = 0 :=
  D.cut_zero hX (D.silent ⟨D.cone_le hX,hx⟩)

end Tint

end

structure Chord (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃)
    (m j r₀ : I) (x v₀ : V F₃) (i k l : I) (v w : V F₃) : Prop
    extends Tint a b c P s f m j r₀ x v₀ where
  hi : i ∈ toTint.toMonoC.toRibbon.circuit
  hk : k ∈ toTint.toMonoC.toRibbon.circuit
  hl : l ∈ toTint.toMonoC.toRibbon.circuit
  hik : i ≠ k
  hlk : l ≠ k
  hil : i ≠ l
  hv' : v ∈ P
  hw : w ∈ P
  vi : toTint.input i *ᵥ v = toTint.input k *ᵥ v
  wl : toTint.input l *ᵥ w = toTint.input k *ᵥ w
  basis : Apart F₃ v w

section

variable {r₀ : I} {v₀ : V F₃}

namespace Tint

variable (D : Tint a b c P s f m j r₀ x v₀)
include D

theorem three_only (hi : i ∈ D.circuit) (hk : k ∈ D.circuit) (hl : l ∈ D.circuit)
    (hik : i ≠ k) (hlk : l ≠ k) (hil : i ≠ l)
    (hn : n ∈ D.circuit) : n = i ∨ n = k ∨ n = l := by
  by_contra! h
  have he := Set.ncard_sdiff_singleton_of_mem hi
  have hh := Set.ncard_le_ncard (show ({n,l,k} : Set I) ⊆ D.circuit \ {i} from
    Set.insert_subset ⟨hn,h.1⟩ (Set.insert_subset ⟨hl,hil.symm⟩
      (Set.singleton_subset_iff.mpr ⟨hk,hik.symm⟩)))
  rw [Set.ncard_insert_of_notMem (by simp [h.2.1,h.2.2]),Set.ncard_pair hlk,he,D.three_c] at hh
  exact Nat.not_succ_le_self _ hh

theorem separate (hi : i ∈ D.circuit) (hk : k ∈ D.circuit) (hl : l ∈ D.circuit)
    (hik : i ≠ k) (hlk : l ≠ k) (hil : i ≠ l) (hv : v ∈ P) (hv0 : v ≠ 0)
    (he : D.input i *ᵥ v = D.input k *ᵥ v) :
    D.input l *ᵥ v ≠ D.input k *ᵥ v := by
  intro hh
  have hu (n) (hn : n ∈ D.circuit) : D.input n *ᵥ v = D.input k *ᵥ v := by
    rcases D.three_only hi hk hl hik hlk hil hn with rfl|rfl|rfl
    · exact he
    · rfl
    exact hh
  exact (show Hold a b c P s f m j r₀ x v₀ v (D.input k *ᵥ v) from
    ⟨D,hv,hv0,hu⟩).impossible

theorem chord (hk : k ∈ D.circuit) :
    ∃ i l v w, Chord a b c P s f m j r₀ x v₀ i k l v w := by
  obtain ⟨i,hi,hik,_⟩ := D.plane_action.third k k
  obtain ⟨l,hl,hlk,hli⟩ := D.plane_action.third k i
  obtain ⟨v,hv,hv',vi⟩ := D.plane_action.line_input hi hk
  obtain ⟨w,hw,hw',wl⟩ := D.plane_action.line_input hl hk
  refine ⟨_,_,_,_,D,hi,hk,hl,hik,hlk,hli.symm,hv,hw,vi,wl,hv',fun he => ?_⟩
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp he
  exact D.separate hl hk hi hlk hik hli hw hw' wl (by rw [mulVec_smul,mulVec_smul,vi])

end Tint

namespace Chord

variable (D : Chord a b c P s f m j r₀ x v₀ i k l v w)
include D

theorem flip : Chord a b c P s f m j r₀ x v₀ l k i w v :=
  ⟨D.toTint,D.hl,D.hk,D.hi,D.hlk,D.hik,D.hil.symm,D.hw,D.hv',D.wl,D.vi,D.basis.symm⟩

abbrev bar (D : Chord a b c P s f m j r₀ x v₀ i k l v w) := D.tone i - D.tone k

theorem shift :
    ∃ r : F₃, r ≠ 0 ∧ D.input i *ᵥ w = r • D.pt + D.input k *ᵥ w := by
  obtain ⟨r,hr⟩ := mem_span_singleton.mp
    ((D.generated D.hm.1).le (D.difference D.hi D.hk D.hw))
  refine ⟨r,fun h => D.separate D.hl D.hk D.hi D.hlk D.hik D.hil.symm D.hw D.basis.symm.1
    D.wl ?_,eq_add_of_sub_eq hr.symm⟩
  exact sub_eq_zero.mp (hr.symm.trans (by rw [h,zero_smul]))

theorem first (hX : X ∈ D.host) :
    D.bar *ᵥ X *ᵥ D.input k *ᵥ v = D.delta i k X • v := by
  rw [← D.melody D.hi D.hk D.hv' hX,D.vi,bar,sub_mulVec]

theorem live : D.bar *ᵥ b i *ᵥ D.input k *ᵥ v ≠ 0 := by
  rw [D.first (mem_hull b D.hi.1)]
  exact smul_ne_zero (D.loud D.hi D.hk D.hik) D.basis.1

theorem hit : b i *ᵥ D.input k *ᵥ v ∉ D.bar.mulVecLin.ker := D.live

theorem ker_le : finrank F₃ D.bar.mulVecLin.ker ≤ 2 := by
  have he : D.bar.mulVecLin.ker ≠ ⊤ := fun h =>
    D.hit (h.ge Submodule.mem_top)
  have hh := finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr he)
  rw [finrank_top,dimV] at hh
  exact Nat.le_of_lt_succ hh

theorem full (hL : 2 ≤ finrank F₃ L) (h : L ≤ D.bar.mulVecLin.ker) :
    L = D.bar.mulVecLin.ker :=
  Submodule.eq_of_le_of_finrank_le h (D.ker_le.trans hL)

theorem one_image (hL : 2 ≤ finrank F₃ L) (h : L ≤ D.bar.mulVecLin.ker) (z : V F₃) :
    D.bar *ᵥ z ∈ F₃ ∙ v := by
  have hd := D.bar.mulVecLin.finrank_range_add_finrank_ker
  rw [dimV,← D.full hL h] at hd
  have ht : finrank F₃ D.bar.mulVecLin.range ≤ 1 := Nat.le_of_add_le_add_right
    ((Nat.add_le_add_left hL _).trans hd.le : _ + 2 ≤ 1 + 2)
  refine Twin.line_of_mem ht ?_ D.basis.1 ⟨_,rfl⟩
  apply (D.bar.mulVecLin.range.smul_mem_iff (D.loud D.hi D.hk D.hik)).mp
  exact ⟨_,D.first (mem_hull b D.hi.1)⟩

theorem projected (hX : X ∈ D.host)
    (hu : D.bar *ᵥ X *ᵥ D.input k *ᵥ w ∈ Q) (hh : D.delta i k X • w ∈ Q) :
    D.tone i *ᵥ X *ᵥ D.pt ∈ Q := by
  obtain ⟨r,hr,he⟩ := D.shift
  have ht := D.melody D.hi D.hk D.hw hX
  rw [he,mulVec_add,mulVec_smul,mulVec_add,mulVec_smul,add_sub_assoc,← sub_mulVec] at ht
  exact (Q.smul_mem_iff hr).mp ((Submodule.add_mem_iff_left _ hu).mp (ht.symm ▸ hh))

theorem cross_kernel (hL : 2 ≤ finrank F₃ L)
    (hl : L ≤ D.flip.bar.mulVecLin.ker) :
    b i *ᵥ D.input k *ᵥ w ∈ L := by
  rw [D.flip.full hL hl]
  change D.flip.bar *ᵥ _ = 0
  rw [D.flip.first (mem_hull b D.hi.1),D.mute D.hl D.hk D.hi.1 D.hil D.hik,zero_smul]

theorem killed_pt (hL : 2 ≤ finrank F₃ L)
    (hi : L ≤ D.bar.mulVecLin.ker) (hl : L ≤ D.flip.bar.mulVecLin.ker) :
    b i *ᵥ D.pt ∈ L := by
  have hb : b i ∈ D.host := mem_hull b D.hi.1
  have hu : D.tone i *ᵥ b i *ᵥ D.pt ∈ F₃ ∙ w :=
    D.projected hb (by rw [show D.bar *ᵥ b i *ᵥ D.input k *ᵥ w = 0 from
      hi (D.cross_kernel hL hl)];exact zero_mem _) (smul_mem _ _ (mem_span_singleton_self _))
  have hv : D.tone l *ᵥ b i *ᵥ D.pt ∈ F₃ ∙ w :=
    D.flip.projected hb (D.flip.one_image hL hl _)
      (by rw [D.mute D.hl D.hk D.hi.1 D.hil D.hik,zero_smul];exact zero_mem _)
  have ht : D.bar *ᵥ b i *ᵥ D.pt ∈ F₃ ∙ w := by
    have hh := D.flip.one_image hL hl (b i *ᵥ D.pt)
    change (D.tone l - D.tone k) *ᵥ _ ∈ _ at hh
    rw [sub_mulVec] at hh
    rw [bar,sub_mulVec]
    exact sub_mem hu ((Submodule.sub_mem_iff_right _ hv).mp hh)
  rw [D.full hL hi]
  change D.bar *ᵥ b i *ᵥ D.pt = 0
  exact by_contra fun hn => D.basis.2 ((span_singleton_le_iff_mem _ _).mpr
    (D.one_image hL hi _) (Twin.other_eq hn ht))

theorem peel (hL : 2 ≤ finrank F₃ L)
    (hi : L ≤ D.bar.mulVecLin.ker) (hl : L ≤ D.flip.bar.mulVecLin.ker)
    (hq : q ∈ P) (hq' : b i *ᵥ D.input k *ᵥ q ∈ L) :
    q ∈ F₃ ∙ w := by
  obtain ⟨r,t,rfl⟩ := D.basis.expand D.plane D.hv' D.hw hq
  rw [mulVec_add,mulVec_smul,mulVec_smul,mulVec_add,mulVec_smul,mulVec_smul] at hq'
  have hr : r = 0 := by_contra fun hr => D.hit (hi ((L.smul_mem_iff hr).mp
    ((Submodule.add_mem_iff_left _ (smul_mem L _ (D.cross_kernel hL hl))).mp hq')))
  rw [hr,zero_smul,zero_add]
  exact smul_mem _ _ (mem_span_singleton_self _)

end Chord

namespace Tint

variable (D : Tint a b c P s f m j r₀ x v₀)
include D

abbrev shut (D : Tint a b c P s f m j r₀ x v₀) (L : Lines F₃) :=
    ∀ i ∈ D.circuit, ∀ k ∈ D.circuit, L ≤ (D.tone i - D.tone k).mulVecLin.ker

theorem wide (hL : 2 ≤ finrank F₃ L) (hs : D.shut L) (hk : k ∈ D.circuit)
    (hq : q ∈ P) (r : F₃)
    (hh : ∀ X ∈ D.cone, X *ᵥ (D.input k *ᵥ q + r • D.pt) ∈ L) :
    q = 0 := by
  obtain ⟨i,l,v,w,G⟩ := D.chord hk
  have he (n) (hn : n ∈ D.circuit) (hx : b n *ᵥ D.pt ∈ L) :
      b n *ᵥ D.input k *ᵥ q ∈ L := by
    have hu := hh _ (mem_hull b hn)
    rw [mulVec_add,mulVec_smul] at hu
    exact (Submodule.add_mem_iff_left _ (L.smul_mem r hx)).mp hu
  have hi := hs _ G.hi _ hk
  have hl := hs _ G.hl _ hk
  have hv := G.flip.peel hL hl hi hq (he _ G.hl (G.flip.killed_pt hL hl hi))
  have hw := G.peel hL hi hl hq (he _ G.hi (G.killed_pt hL hi hl))
  exact by_contra fun hn => G.basis.2 ((span_singleton_le_iff_mem _ _).mpr hv (Twin.other_eq hn hw))

theorem off (hL : 2 ≤ finrank F₃ L) (hs : D.shut L) (hk : k ∈ D.circuit) :
    D.pt ∉ D.source k := by
  intro hp
  obtain ⟨q,hq,he⟩ := (D.image hk).ge hp
  rw [mulVecLin_apply] at he
  have hq0 := D.wide hL hs hk hq (-1) (fun X _ => by
    rw [he,neg_smul,one_smul,add_neg_cancel,mulVec_zero];exact zero_mem _)
  exact D.pt_ne (by rw [← he,hq0,mulVec_zero])

theorem slight (hL : 2 ≤ finrank F₃ L) (hs : D.shut L)
    (hh : ∀ X ∈ D.cone, X *ᵥ z ∈ L) : z ∈ F₃ ∙ D.pt := by
  obtain ⟨q,hq,r,rfl⟩ := D.fill D.root (D.off hL hs D.root) z
  rw [D.wide hL hs D.root hq r hh,mulVec_zero,zero_add]
  exact smul_mem _ _ (mem_span_singleton_self _)

theorem split (hs : D.shut L) (hu : D.shut Q) : D.shut (L ⊔ Q) :=
  fun i hi k hk => sup_le (hs i hi k hk) (hu i hi k hk)

theorem dual_hush (hX : X ∈ D.cspace) (hq : q ∈ D.source r₀) : D.shut (F₃ ∙ X *ᵥ q) := by
  obtain ⟨v,hv,rfl⟩ := (D.image D.root).ge hq
  have ht (i) (hi : i ∈ D.circuit) :
      D.tone i *ᵥ X *ᵥ D.input r₀ *ᵥ v = D.tone r₀ *ᵥ X *ᵥ D.input r₀ *ᵥ v := by
    rw [← sub_eq_zero,← sub_mulVec,D.plane_action.vary hi D.root hv (D.cspace_le hX) (D.killed hX),
      D.quiet hi D.root hX,zero_smul]
  intro i hi k hk
  rw [span_singleton_le_iff_mem,LinearMap.mem_ker,mulVecLin_apply,sub_mulVec,mulVecLin_apply,
    ht _ hi,ht _ hk,sub_self]

theorem no_large : ¬ D.shut ⊤ := by
  intro hs
  obtain ⟨q,hq⟩ := outside (A := D.planeQ) (B := F₃ ∙ D.pt) (by
    rw [D.plane_dim,finrank_span_singleton D.pt_ne];decide)
  exact hq.2 (D.slight (L := ⊤) (by rw [finrank_top,dimV]; decide) hs
    (fun _ _ => Submodule.mem_top))

theorem hush_all (hp : D.pt ∉ D.source r₀) (hX : X ∈ D.cspace) :
    D.shut X.mulVecLin.range := by
  intro i hi k hk
  rintro _ ⟨z,rfl⟩
  have he := D.plane_action.same_chord hi D.root (D.fill D.root hp) (D.cspace_le hX) (D.killed hX) (D.quiet hi D.root hX) z
  have hh := D.plane_action.same_chord hk D.root (D.fill D.root hp) (D.cspace_le hX) (D.killed hX) (D.quiet hk D.root hX) z
  rw [sub_mulVec] at he hh
  rw [LinearMap.mem_ker,mulVecLin_apply,sub_mulVec,mulVecLin_apply,sub_eq_zero.mp he,
    sub_eq_zero.mp hh,sub_self]

omit D in
theorem screen_size (hL : finrank F₃ L = 2)
    (hX : ∀ z ∈ L, z ≠ 0 → X *ᵥ z ≠ 0) : 2 ≤ finrank F₃ X.mulVecLin.range := by
  have he : L ⊓ X.mulVecLin.ker = ⊥ :=
    eq_bot_iff.mpr (fun z hz => by_contra fun hn => hX _ hz.1 hn hz.2)
  have hh := dim_map X.mulVecLin L
  rw [he,finrank_bot,add_zero,hL] at hh
  exact hh.ge.trans (finrank_mono (show L.map X.mulVecLin ≤ X.mulVecLin.range from by rintro _ ⟨z,_,rfl⟩;exact ⟨_,rfl⟩))

theorem spare_near (hp : D.pt ∉ D.source r₀) (ho : o ∈ D.spare) : False := by
  have hs : o ∈ D.single := ⟨ho.1,fun h => ho.2 (D.circuit_ridge h).2⟩
  have hv (z) (hz : z ∈ D.source o) (hz0 : z ≠ 0) : b o *ᵥ z ≠ 0 :=
    fun h => D.chosen ho z hz hz0 (by rw [h];exact zero_mem _)
  have hh : D.pt ∉ D.source o := fun h => hv _ h D.pt_ne (D.killed_at hs)
  have hB := screen_size (D.source_dim ho.1) hv
  obtain ⟨z,hz⟩ : ∃ z, b j *ᵥ z ≠ 0 := by
    by_contra! h
    exact D.clean D.hj.1.1 (Matrix.ext_of_mulVec_single (fun i => by rw [h,zero_mulVec]))
  obtain ⟨r,y,hy,he⟩ := MonoC.express (D.source_dim ho.1) hh z
  rw [he,mulVec_add,mulVec_smul,D.killed_at D.free,smul_zero,add_zero] at hz
  have hb : b j *ᵥ y ∉ (b o).mulVecLin.range := by
    rintro ⟨w,hw⟩
    obtain ⟨t,p,hp,rfl⟩ := MonoC.express (D.source_dim ho.1) hh w
    rw [mulVecLin_apply,mulVec_add,mulVec_smul,D.killed_at hs,smul_zero,add_zero] at hw
    exact D.chosen ho _ hp (fun h => hz (by rw [← hw,h,mulVec_zero]))
      (hw.symm ▸ D.in_target ho (mem_hull b D.hj) hy)
  have hu := finrank_lt_finrank_of_lt (lt_of_le_not_ge
    (show (b o).mulVecLin.range ≤ (b o).mulVecLin.range ⊔ (b j).mulVecLin.range from le_sup_left)
    (fun h => hb (h (mem_sup_right ⟨_,rfl⟩))))
  have ht := Submodule.eq_of_le_of_finrank_le
    (show (b o).mulVecLin.range ⊔ (b j).mulVecLin.range ≤ ⊤ from le_top)
    (by rw [finrank_top,dimV]; exact Nat.lt_of_le_of_lt hB hu)
  exact D.no_large (ht ▸ D.split (D.hush_all hp (mem_hull b hs)) (D.hush_all hp (mem_hull b D.free)))

theorem quiet_duet {d₀ : F₃} (E : Duet a b c P s f m j r₀ k d₀)
    (hs : D.shut L) (hL : 2 ≤ finrank F₃ L) : False := by
  obtain ⟨z,hz,hz0,h⟩ := E.drops
  have he := D.slight hL hs (z := z) (fun X hX => by rw [h _ hX];exact zero_mem _)
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp he
  exact E.tall_j _ hz hz0 (by rw [mulVec_smul,D.killed_at D.free,smul_zero])

theorem central : D.pt ∈ D.source r₀ := by
  by_contra hp
  obtain ⟨k,hk,hne⟩ := D.another D.three_c.le
  by_cases hh : k ∈ labels c P s
  · obtain ⟨r,hr⟩ := mem_span_singleton.mp (D.same_single D.hj D.free hk)
    have E : Duet a b c P s f m j r₀ k r := ⟨D.toMonoC,⟨hk.1,hh⟩,hk,hne,hr⟩
    exact D.quiet_duet E (D.hush_all hp (mem_hull b D.free))
      (screen_size D.plane_dim E.tall_j)
  exact D.spare_near hp ⟨hk.1,hh⟩

theorem slim (hs : D.shut L) : finrank F₃ L ≤ 1 :=
  Nat.le_of_not_gt (fun h => D.off h hs D.root D.central)

theorem one_read (hX : X ∈ D.cspace) (hq : q ∈ D.source r₀)
    (hx : X *ᵥ q ≠ 0) (hY : Y ∈ D.cspace) (hr : r ∈ D.source r₀) :
    Y *ᵥ r ∈ F₃ ∙ X *ᵥ q :=
  by_contra (fun he => Nat.not_succ_le_self 1
    ((show Apart F₃ (X *ᵥ q) (Y *ᵥ r) from ⟨hx,he⟩).dim.ge.trans
      (D.slim (D.split (D.dual_hush hX hq) (D.dual_hush hY hr)))))

theorem sample_zero (hv : v ∈ P) (hy : y ⬝ᵥ D.pt ≠ 0)
    (h : ∀ i ∈ D.circuit, y ⬝ᵥ D.input i *ᵥ v = y ⬝ᵥ D.input r₀ *ᵥ v) :
    v = 0 := by
  by_contra hv0
  obtain ⟨i,hi,hu⟩ := D.shakes hv hv0
  obtain ⟨r,hr⟩ := mem_span_singleton.mp
    ((D.generated D.hm.1).le (D.difference hi D.root hv))
  have hr' : r ≠ 0 := fun h => hu (sub_eq_zero.mp (hr.symm.trans (by rw [h,zero_smul])))
  have hh := sub_eq_zero.mpr (h _ hi)
  rw [← dotProduct_sub,← hr,dotProduct_smul] at hh
  exact smul_ne_zero hr' hy hh

theorem read_many (ht : D.circuit ⊆ t) : 3 ≤ readWidth a (byCols P) t := by
  obtain ⟨y,hy⟩ := dual_vector D.pt_ne
  have hy' : y ⬝ᵥ D.pt ≠ 0 := by rw [dotProduct_comm,hy];exact one_ne_zero
  let F := (words a t).comp (rowFan y)
  have he (v : V F₃) (i : I) (hi : i ∈ D.circuit) :
      y ⬝ᵥ D.input i *ᵥ v = (D.gain i)⁻¹ * F v ⟨i,ht hi⟩ := by
    rw [show F v = words a t (dy v y) by rw [show F = _ from rfl,LinearMap.comp_apply,rowFan_apply]]
    change _ = _ * trace (a i * dy v y)
    rw [input,smul_mulVec,dotProduct_smul,smul_eq_mul,dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
  have hk : P ⊓ F.ker = ⊥ := by
    refine eq_bot_iff.mpr (fun z hz => D.sample_zero hz.1 hy' fun i hi => ?_)
    rw [he _ _ hi,he _ _ D.root,show F z = 0 from hz.2,Pi.zero_apply,Pi.zero_apply,mul_zero,mul_zero]
  have hh := dim_map F P
  rw [hk,finrank_bot,add_zero,D.plane] at hh
  have hu : P.map F < (byCols P).map (words a t) := by
    refine lt_of_le_not_ge (fun _ hz => ?_) (fun hn => ?_)
    · obtain ⟨v,hv,rfl⟩ := hz
      exact ⟨_,dy_cols hv y,by rw [show F = _ from rfl,LinearMap.comp_apply,rowFan_apply]⟩
    obtain ⟨v,hv,ht'⟩ := hn (show words a t (dy v₀ x) ∈ (byCols P).map (words a t)
      from ⟨_,dy_cols D.hv x,rfl⟩)
    have hl (i) (hi : i ∈ D.circuit) : y ⬝ᵥ D.input i *ᵥ v = 1 := by
      rw [he _ _ hi,ht']
      change _ * trace (a i * dy v₀ x) = 1
      rw [dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,inv_mul_cancel₀ (D.heard i hi)]
    have hv0 := D.sample_zero hv hy' fun i hi => (hl _ hi).trans (hl _ D.root).symm
    exact zero_ne_one (by simpa only [hv0,mulVec_zero,dotProduct_zero] using hl _ D.root)
  exact lt_of_eq_of_lt hh.symm (finrank_lt_finrank_of_lt hu)

abbrev band (D : Tint a b c P s f m j r₀ x v₀) := D.circuit ∪ D.marked_off

theorem band_as (hy : D.label j ⬝ᵥ y = 0) (hy' : D.label m ⬝ᵥ y ≠ 0) :
    s ∩ seen c (dy y f) = D.band := by
  have he (n : I) : trace (c n * dy y f) = D.label n ⬝ᵥ y := by
    rw [dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,dotProduct_mulVec]
  have hu (n : I) (hn : D.label n ∈ F₃ ∙ D.label j) : D.label n ⬝ᵥ y = 0 := by
    obtain ⟨r,hr⟩ := mem_span_singleton.mp hn
    rw [← hr,smul_dotProduct,hy,smul_zero]
  have ht (n : I) (hn : n ∈ s) (hn' : D.label n ∈ F₃ ∙ D.label m)
      (hz : D.label n ≠ 0) : n ∈ s ∩ seen c (dy y f) := by
    obtain ⟨r,hr⟩ := mem_span_singleton.mp (Twin.other_eq hz hn')
    exact ⟨hn,fun h => hy' (by rw [← hr,smul_dotProduct,← he,h,smul_zero])⟩
  ext n
  constructor
  · intro hn
    have hh : D.label n ∉ F₃ ∙ D.label j := fun h => hn.2 ((he _).trans (hu _ h))
    by_cases hm : n ∈ D.planePart
    · exact Or.inr ⟨⟨hm,(D.flag_live D.hf hn.1).mp
        (fun h => hh (by rw [Ribbon.label,h];exact zero_mem _))⟩,hh⟩
    exact Or.inl (by_contra fun h => hh (D.same_single D.hj D.free ⟨⟨hn.1,hm⟩,h⟩))
  rintro (hn|hn)
  · exact ht n hn.1.1 (mem_span_singleton_trans (D.one_color hn) D.pure) (D.tag (D.circuit_ridge hn))
  exact ht n hn.1.1.1 (D.same_pt hn.1 (D.off_ray hn)) ((D.flag_live D.hf hn.1.1.1).mpr hn.1.2)

theorem covered : D.marked_off ⊆ D.classAt m :=
  fun _ hn => D.on_source hn.1.1.1 (D.off_ray hn).le

theorem outside_at (hn : D.mark n) : b n ∉ D.host := by
  obtain ⟨Y,hY,hy⟩ := hn.2
  rw [D.linear_eq] at hY
  exact fun h => hy (mem_perp'.mp hY _ h)

theorem charge : width b D.band + 3 ≤ D.band.ncard := by
  obtain ⟨y,hy,hy'⟩ := Ribbon.dual D.contrast
  have hz : dy y f ∈ perp (byCols P) := by
    rw [perp_cols,D.hf]
    exact dy_rows (mem_span_singleton_self _) _
  exact (Nat.add_le_add_left (D.read_many (t := D.band) Set.subset_union_left) _).trans
    (D.projected hz (D.band_as hy hy'))

theorem pt_mark : ∃ n ∈ D.marked_off, D.mark n := by
  obtain ⟨n,hn,he⟩ := D.off_mark
  refine ⟨n,⟨hn.1,fun h => D.contrast ?_⟩,hn⟩
  exact mem_span_singleton_trans (Twin.other_eq
    ((D.flag_live D.hf hn.1.1.1).mpr hn.1.2) (D.same_pt hn.1 he)) h

theorem band_strict : D.cone < hull b D.band := by
  obtain ⟨n,hn,hn'⟩ := D.pt_mark
  exact lt_of_le_not_ge (hull_mono b Set.subset_union_left) (fun h => D.outside_at hn'
    (D.cone_le (h (mem_hull b (Or.inr hn)))))

theorem band_size : D.classAt m = D.marked_off ∧ D.marked_off.ncard = 3 ∧ width b D.band = 3 := by
  have hh : finrank F₃ D.cone < width b D.band := finrank_lt_finrank_of_lt D.band_strict
  have hu : D.band.ncard ≤ D.circuit.ncard + D.marked_off.ncard := Set.ncard_union_le _ _
  have := D.cone_dim
  have := D.three_c
  have := D.charge
  have hk : (D.classAt m).ncard ≤ 3 := D.face_max D.hm
  have := Set.ncard_mono D.covered
  exact ⟨(Set.eq_of_subset_of_ncard_le D.covered (by omega)).symm, by omega, by omega⟩

theorem band_inter : hull b D.band ⊓ D.host = D.cone := by
  symm
  apply Submodule.eq_of_le_of_finrank_le (le_inf D.band_strict.le D.cone_le)
  have he : hull b D.band ⊓ D.host < hull b D.band := by
    obtain ⟨n,hn,hn'⟩ := D.pt_mark
    exact lt_of_le_not_ge inf_le_left (fun h => D.outside_at hn' (h (mem_hull b (Or.inr hn))).2)
  have hh : finrank F₃ (hull b D.band ⊓ D.host : Family F₃) < width b D.band :=
    finrank_lt_finrank_of_lt he
  rw [D.band_size.2.2] at hh
  rw [D.cone_dim]
  exact Nat.le_of_lt_succ hh

theorem band_test (hk : k ∈ D.single) :
    ∃ Y ∈ perp (hull b D.band), trace (b k * Y) ≠ 0 := by
  refine separator (fun h => D.clean hk.1.1 (D.cut_zero ?_ (mem_hull b hk)))
  exact D.band_inter.le ⟨h,mem_hull b hk.1⟩

end Tint

end

namespace Ribbon

variable (D : Ribbon a b c P s f)
include D

omit D in
theorem label_cap (H : Frame a b c P s) (hf : normal P = F₃ ∙ f)
    (hj : j ∈ s ∩ seen c (dy y f)) (hb : b j ≠ 0)
    (h : ∀ i ∈ s ∩ seen c (dy y f), i ≠ j → i ∈ Side.face a P s L) :
    j ∈ Side.face a P s L := by
  obtain ⟨Y,hy⟩ : ∃ Y, trace (b j * Y) ≠ 0 := by
    obtain ⟨Y,_,hy⟩ := separator (S := ⊥) (show b j ∉ (⊥ : Family F₃) from hb)
    exact ⟨_,hy⟩
  refine ⟨hj.1,fun v hv => ?_⟩
  have he : (∑ i ∈ s.toFinset, trace (b i*Y) • dy (a i *ᵥ v) (f ᵥ* c i)) = 0 := by
    rw [sum_subtype (p := (· ∈ s)) _ (fun i => Set.mem_toFinset)
      (fun i => trace (b i*Y) • dy (a i *ᵥ v) (f ᵥ* c i))]
    have hh := on_words H.computes hv Y f
    rw [dotProduct_comm,normal_mem.mp (hf.ge (mem_span_singleton_self f)) _ hv,
      zero_smul,forward_sum] at hh
    simp only [dy,mul_vecMulVec,vecMulVec_mul] at hh
    exact hh
  have ht (i) : trace (c i * dy y f) = (f ᵥ* c i) ⬝ᵥ y := by
    rw [dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,dotProduct_mulVec]
  have hu := congrArg (BasisCase.pick y) he
  rw [map_sum,map_zero,← add_sum_erase _ _ (Set.mem_toFinset.mpr hj.1)] at hu
  have hz : (f ᵥ* c j) ⬝ᵥ y ≠ 0 := by rw [← ht];exact hj.2
  apply (L.smul_mem_iff hz).mp
  apply (L.smul_mem_iff hy).mp
  rw [← dy_project,← smul_mulVec]
  change BasisCase.pick y (trace (b j * Y) • dy (a j *ᵥ v) (f ᵥ* c j)) ∈ L
  rw [eq_neg_of_add_eq_zero_left hu]
  apply neg_mem
  ·
      apply sum_mem
      intro i hi
      obtain ⟨hne,hi⟩ := mem_erase.mp hi
      rw [map_smul]
      change _ • dy _ _ *ᵥ y ∈ L
      rw [dy_project,← ht]
      by_cases hh : trace (c i * dy y f) = 0
      · rw [hh,zero_smul,smul_zero];exact zero_mem _
      exact smul_mem _ _ (smul_mem _ _ ((h _ ⟨Set.mem_toFinset.mp hi,hh⟩ hne).2 _ hv))

theorem trim_cap (hl : finrank F₃ L = 1) (hj : j ∈ s ∩ seen c (dy y f))
    (hik : j ≠ k) (hb : b j ∈ F₃ ∙ (b k))
    (h : ∀ i ∈ s ∩ seen c (dy y f), i ≠ j → i ≠ k → i ∈ Side.face a P s L) : False := by
  obtain ⟨d,hd⟩ := mem_span_singleton.mp hb
  have hd0 : d ≠ 0 := fun h => D.clean hj.1 (by rw [← hd,h,zero_smul])
  let r := -trace (c k*dy y f) / d / trace (c j*dy y f)
  let a' := fun m => if m = j then a j - r • a k else a m
  let c' := fun m => if m = k then c k + (r*d) • c j else c m
  have h' : Formula a' b c' := D.formula.pair_move hik hd.symm r
  have hs : active a' (byCols P) ⊆ s := by
    rintro m ⟨Q,hQ,hq⟩
    by_cases hm : m = j
    · exact hm ▸ hj.1
    exact D.active_eq.le ⟨_,hQ,by simpa [a',hm,seen] using hq⟩
  have ha' := Set.eq_of_subset_of_ncard_le hs
    (by rw [D.size];exact h'.block_support D.length D.plane (.refl _))
  have H' : Frame a' b c' P s := ⟨h',D.length,D.plane,ha',D.size⟩
  have hj' : j ∈ s ∩ seen c' (dy y f) := ⟨hj.1,by simpa only [seen,Set.mem_ofPred_eq,c',ite_eq_right hik]
    using hj.2⟩
  have hz : dy y f ∈ perp (byCols P) := by
    rw [perp_cols,D.hf]
    exact dy_rows (mem_span_singleton_self _) _
  have ht (i) (hi : i ∈ s ∩ seen c' (dy y f)) (hne : i ≠ j) : i ∈ Side.face a' P s L := by
    have hk : i ≠ k := by
      intro hk
      subst i
      apply hi.2
      have hh : trace (c j * dy y f) ≠ 0 := hj.2
      simp only [c',ite_true,Matrix.add_mul,smul_mul_assoc,trace_add,trace_smul,smul_eq_mul,r]
      field_simp
      ring
    have he := h i ⟨hi.1,by simpa only [seen,Set.mem_ofPred_eq,c',ite_eq_right hk] using hi.2⟩ hne hk
    exact ⟨he.1,by simpa only [a',ite_eq_right hne] using he.2⟩
  refine H'.unconfined _ hl _ hz ⟨_,hj'⟩ fun i hi => ?_
  by_cases he : i = j
  · subst i;exact label_cap H' D.hf hj' (D.clean hj.1) ht
  exact ht _ hi he

theorem pair_cap (hl : finrank F₃ L = 1) (hj : j ∈ s ∩ seen c (dy y f))
    (hj' : j ∈ D.regular) (hik : j ≠ k)
    (h : ∀ i ∈ s ∩ seen c (dy y f), i ≠ j → i ≠ k → i ∈ Side.face a P s L) : False := by
  by_cases hb : b j ∈ F₃ ∙ (b k)
  · exact D.trim_cap hl hj hik hb h
  obtain ⟨Y,hY,hy⟩ := separator hb
  have hz : trace (b k * Y) = 0 := mem_perp'.mp hY _ (mem_span_singleton_self _)
  have he (v) (hv : v ∈ P) := D.sum_label D.hf hv Y
  apply hj'.2
  refine ⟨hj'.1,L,hl,fun v hv => ?_⟩
  have ht (i) : trace (c i * dy y f) = D.flag f i ⬝ᵥ y := by
    rw [dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,dotProduct_mulVec]
  have hu := congrArg (BasisCase.pick y) (he v hv)
  rw [map_sum,map_zero,← add_sum_erase _ _ (Set.mem_toFinset.mpr hj.1)] at hu
  have hv' : D.flag f j ⬝ᵥ y ≠ 0 := by rw [← ht];exact hj.2
  apply (L.smul_mem_iff hv').mp
  apply (L.smul_mem_iff hy).mp
  rw [← dy_project,← smul_mulVec]
  change BasisCase.pick y (trace (b j * Y) • D.transit f j v) ∈ L
  rw [eq_neg_of_add_eq_zero_left hu]
  apply neg_mem
  apply sum_mem
  intro i hi
  obtain ⟨hne,hi⟩ := mem_erase.mp hi
  by_cases hk : i = k
  · rw [hk,hz,zero_smul,map_zero];exact zero_mem _
  rw [map_smul]
  change _ • dy _ _ *ᵥ y ∈ L
  rw [dy_project,← ht]
  by_cases hh : trace (c i * dy y f) = 0
  · rw [hh,zero_smul,smul_zero];exact zero_mem _
  exact smul_mem _ _ (smul_mem _ _ ((h _ ⟨Set.mem_toFinset.mp hi,hh⟩ hne hk).2 _ hv))

end Ribbon

section

variable {r₀ : I} {v₀ : V F₃}

namespace Tint

variable (D : Tint a b c P s f m j r₀ x v₀)
include D

theorem apart_pt (hn : D.other n) : D.label n ∉ F₃ ∙ D.label m :=
  fun h => D.cross (mem_span_singleton_trans (Twin.other_eq
    ((D.flag_live D.hf hn.1.1.1).mpr hn.1.2) (D.on_j hn)) h)

theorem side_other (_hn : D.other n) (ho : o ∈ D.outer n) : D.other o :=
  ⟨ho.1,fun h => ho.2.1 (D.same_pt ho.1 h)⟩

theorem two_other (hn : D.other n) (ho : o ∈ D.outer n) (hi : D.other i) :
    D.source i = D.source n ∨ D.source i = D.source o :=
  or_iff_not_imp_left.mpr fun h => D.same_outer hn ho ⟨hi.1,D.apart_pt hi,h⟩

theorem apart_other (hn : D.other n) (ho : o ∈ D.outer n) :
    Apart F₃ (D.lead n) (D.lead o) := by
  refine ⟨(D.point hn.1.1.1).2,fun h => ho.2.2 ?_⟩
  apply Submodule.eq_of_le_of_finrank_le
  · rw [D.generated ho.1.1,D.generated hn.1.1,span_singleton_le_iff_mem]
    exact h
  rw [D.one_source hn.1.1,D.one_source ho.1.1]

theorem spans_Q (hn : D.other n) (ho : o ∈ D.outer n) (hq : q ∈ D.planeQ) :
    ∃ r t : F₃, q = r • D.lead n + t • D.lead o :=
  (D.apart_other hn ho).expand D.plane_dim (D.in_Q hn (D.point hn.1.1.1).1)
    (D.in_Q (D.side_other hn ho) (D.point ho.1.1.1).1) hq

theorem single_ray (hn : D.other n) (h : ¬ D.mark n) (hi : D.other i)
    (he : D.source i = D.source n) : i = n := by
  have hb : D.label n ∈ F₃ ∙ D.label i := mem_span_singleton_trans (D.on_j hn)
    (Twin.other_eq ((D.flag_live D.hf hi.1.1.1).mpr hi.1.2) (D.on_j hi))
  exact by_contra fun hne => h ⟨hn.1,D.duplicate D.hf hn.1 hi.1 (Ne.symm hne)
    (D.proportional hi.1 hn.1 he.symm hb)⟩

theorem aim (hy : D.label m ⬝ᵥ y = 0) (hi : i ∈ s ∩ seen c (dy y f)) :
    D.other i ∨ (i ∈ D.single ∧ i ∈ D.ridge) := by
  have hh : D.label i ⬝ᵥ y ≠ 0 := by
    have hu : trace (c i * dy y f) = D.label i ⬝ᵥ y := by
      rw [dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,dotProduct_mulVec]
    exact fun h => hi.2 (hu.trans h)
  have he : D.label i ∉ F₃ ∙ D.label m := by
    intro ht
    obtain ⟨r,hr⟩ := mem_span_singleton.mp ht
    exact hh (by rw [← hr,smul_dotProduct,hy,smul_zero])
  have hl := (D.flag_live D.hf hi.1).mp
    (show D.label i ≠ 0 from fun e => hh (by rw [e,zero_dotProduct]))
  by_cases hp : i ∈ D.planePart
  · exact Or.inl ⟨⟨hp,hl⟩,fun h => he (D.same_pt ⟨hp,hl⟩ h)⟩
  exact Or.inr ⟨⟨⟨hi.1,hp⟩,fun h => he (mem_span_singleton_trans (D.one_color h) D.pure)⟩,
    ⟨⟨hi.1,hp⟩,hl⟩⟩

end Tint

end

structure SpareChime (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃)
    (m j r₀ : I) (x v₀ : V F₃) (k : I) : Prop
    extends Tint a b c P s f m j r₀ x v₀ where
  hk : k ∈ toTint.toMonoC.toRibbon.toFiveLeaves.spare

section

variable {r₀ : I} {v₀ : V F₃}

namespace SpareChime

variable (D : SpareChime a b c P s f m j r₀ x v₀ k)
include D

abbrev reserve (D : SpareChime a b c P s f m j r₀ x v₀ k) := D.source k

theorem single_k : k ∈ D.single := ⟨D.hk.1,fun h => D.hk.2 (D.circuit_ridge h).2⟩
theorem hne : k ≠ j := fun h => D.hk.2 (h.symm ▸ D.hj.2)
theorem free_only (hi : i ∈ D.single) (hi' : i ∈ D.ridge) : i = j := by
  by_contra hn
  have hik : i ≠ k := fun h => D.hk.2 (h ▸ hi'.2)
  have he := Set.ncard_mono (show ({i,k,j} : Set I) ⊆ D.single from
    Set.insert_subset hi (Set.insert_subset D.single_k (Set.singleton_subset_iff.mpr D.free)))
  rw [Set.ncard_insert_of_notMem (by simp [hn,hik]),Set.ncard_pair D.hne,D.two_s] at he
  exact Nat.not_succ_le_self _ he

theorem others_marked (hn : D.other n) : D.mark n := by
  by_contra hm
  obtain ⟨o,ho⟩ := D.outer_exists hn
  obtain ⟨y,hy,hy'⟩ := Ribbon.dual D.cross
  have hj : j ∈ s ∩ seen c (dy y f) := ⟨D.hj.1.1,by
    change trace _ ≠ 0
    rw [dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,dotProduct_mulVec]
    exact hy'⟩
  have hne : j ≠ n := fun h => D.hj.1.2 (h.symm ▸ hn.1.1)
  refine D.pair_cap (D.one_source ho.1.1) hj D.hj.1 hne fun i hi hij hin => ?_
  rcases D.aim hy hi with hi'|⟨hs,hr⟩
  · have hh := (D.two_other hn ho hi').resolve_left (fun h => hin (D.single_ray hn hm hi' h))
    exact D.on_source hi.1 hh.le
  exact (hij (D.free_only hs hr)).elim

theorem outside : D.pt ∉ D.planeQ := by
  intro hp
  obtain ⟨n,hn⟩ := D.another_ray
  obtain ⟨o,ho⟩ := D.outer_exists hn
  obtain ⟨i,hi,he⟩ := D.off_mark
  have hv := D.side_other hn ho
  exact D.two_only hp (D.others_marked hv) (D.others_marked hn) hi ho.2.2
    (fun h => hv.2 (h.trans he)) (fun h => hn.2 (h.trans he))

theorem outside_k : D.pt ∉ D.reserve := fun hp => D.chosen D.hk _ hp D.pt_ne
  (by rw [D.killed_at D.single_k];exact zero_mem _)

theorem reserve_dim : finrank F₃ D.reserve = 2 := D.source_dim D.hk.1
theorem inside (hX : X ∈ hull b D.ridge) (p : V F₃) (hp : p ∈ D.reserve) :
    X *ᵥ p ∈ D.target k := D.in_target D.hk hX hp
theorem in_target_j (p : V F₃) : b j *ᵥ p ∈ D.target k := by
  obtain ⟨r,y,hy,rfl⟩ := MonoC.express D.reserve_dim D.outside_k p
  rw [mulVec_add,mulVec_smul,D.killed_at D.free,smul_zero,add_zero]
  exact D.inside (mem_hull b D.hj) _ hy

theorem in_target_c (hX : X ∈ D.cone) (p : V F₃) (hp : p ∈ D.reserve) :
    X *ᵥ p ∈ D.target k :=
  D.inside (hull_mono b (show D.circuit ⊆ D.ridge from fun _ hi => D.circuit_ridge hi) hX) p hp

theorem low_other (hn : D.other n) : D.level (D.lead n) ≠ ⊤ := by
  obtain ⟨z,hz,h⟩ := D.mark_perp (D.others_marked hn)
  intro hh
  apply hz
  rw [← dotProduct_eq_zero_iff]
  intro y
  obtain ⟨X,hX,hx⟩ := hh.ge (show y ∈ (⊤ : Lines F₃) from Submodule.mem_top)
  exact hx ▸ h X hX

theorem h_live (hn : D.other n) : b j *ᵥ D.lead n ≠ 0 :=
  D.lit_col D.free (D.in_Q hn (D.point hn.1.1.1).1) (D.point hn.1.1.1).2
    (D.on_trace hn.1 (D.on_j hn) (D.point hn.1.1.1).1)

theorem one_column (hn : D.other n) :
    finrank F₃ (D.cone.map (BasisCase.pick (D.lead n))) ≤ 1 := by
  let T := D.cone.map (BasisCase.pick (D.lead n))
  have hs : T < D.level (D.lead n) := by
    refine lt_of_le_not_ge (Submodule.map_mono D.cone_le) (fun h => ?_)
    obtain ⟨X,hX,hx⟩ := h (show b j *ᵥ D.lead n ∈ D.level (D.lead n)
      from ⟨_,mem_hull b D.hj.1,rfl⟩)
    change X *ᵥ D.lead n = _ at hx
    exact D.h_live hn (hx.symm.trans (D.cone_traced D.free
      (D.in_Q hn (D.point hn.1.1.1).1) (D.point hn.1.1.1).2
      (D.on_trace hn.1 (D.on_j hn) (D.point hn.1.1.1).1) hX
      (hx.symm ▸ mem_span_singleton_self _)))
  have ht := finrank_lt_finrank_of_lt hs
  have hh := finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr (D.low_other hn))
  rw [finrank_top,dimV] at hh
  exact Nat.le_of_lt_succ (ht.trans_le (Nat.le_of_lt_succ hh))

theorem asleep_other (hn : D.other n) (hX : X ∈ D.cone)
    (hx : X *ᵥ D.lead n ∈ D.target k) : X *ᵥ D.lead n = 0 :=
  D.cone_traced D.free (D.in_Q hn (D.point hn.1.1.1).1) (D.point hn.1.1.1).2
    (D.on_trace hn.1 (D.on_j hn) (D.point hn.1.1.1).1) hX
    (Twin.line_of_mem (D.target_small D.hk) (D.in_target_j _) (D.h_live hn) hx)

theorem off_reserve : ∃ n, D.other n ∧ D.lead n ∉ D.reserve := by
  by_contra! h
  obtain ⟨n,hn⟩ := D.another_ray
  obtain ⟨o,ho⟩ := D.outer_exists hn
  have he (X) (hX : X ∈ D.cone) : X ∈ byRows (normal D.planeQ) := by
    rw [← perp_cols,← vanishes,shadow]
    intro q hq
    obtain ⟨r,t,rfl⟩ := D.spans_Q hn ho hq
    have hu (i) (hi : D.other i) := D.asleep_other hi hX (D.in_target_c hX _ (h _ hi))
    rw [mulVec_add,mulVec_smul,mulVec_smul,hu _ hn,hu _ (D.side_other hn ho),smul_zero,smul_zero,
      zero_add]
  obtain ⟨X,hX,hx⟩ := nonzero_of_dim (A := D.cone) (by rw [D.cone_dim];decide)
  obtain ⟨z,y,hz,hy,rfl⟩ := as_dy (pure_rows (normal_line D.plane_dim) le_rfl _ (he _ hX) hx)
  have hy' := (dy_rows_iff hz).mp (he _ hX)
  have hh : D.cone ≤ F₃ ∙ dy z y := by
    intro Y hY
    by_cases h : Y = 0
    · rw [h];exact zero_mem _
    obtain ⟨w,q,hw,_,rfl⟩ := as_dy (pure_rows (normal_line D.plane_dim) le_rfl _ (he _ hY) h)
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp
      (Twin.line_of_mem (normal_line D.plane_dim).le hy' hy ((dy_rows_iff hw).mp (he _ hY)))
    have hY' : dy (r • w) y ∈ D.cone := by simpa only [dy,vecMulVec_smul,smul_vecMulVec] using hY
    have hv := D.echoes_unique hy hz (D.on_hears D.hj D.free hy' (D.cone_le hX))
      (D.on_hears D.hj D.free hy' (D.cone_le hY'))
    obtain ⟨t,ht⟩ := mem_span_singleton.mp hv
    exact mem_span_singleton.mpr ⟨t,by simp only [dy,← smul_vecMulVec,← ht,vecMulVec_smul]⟩
  exact Nat.not_succ_le_self _ (D.cone_dim.ge.trans ((finrank_mono hh).trans (Twin.one _ _)))

theorem lights : ∃ X ∈ D.cone, X ≠ 0 ∧ X *ᵥ D.pt ∈ D.target k := by
  obtain ⟨n,hn,hh⟩ := D.off_reserve
  let F := BasisCase.pick (D.lead n)
  have he := dim_map F D.cone
  have ht : finrank F₃ (D.cone.map F) ≤ 1 := D.one_column hn
  rw [D.cone_dim] at he
  obtain ⟨X,hX,hx⟩ := nonzero_of_dim (A := D.cone ⊓ F.ker) (by omega)
  obtain ⟨r,y,hy,hu⟩ := MonoC.express D.reserve_dim hh D.pt
  refine ⟨X,hX.1,hx,?_⟩
  rw [hu,mulVec_add,mulVec_smul,show X *ᵥ D.lead n = 0 from hX.2,smul_zero,add_zero]
  exact D.in_target_c hX.1 _ hy

theorem bright_cone (hX : X ∈ D.cone) (hx : X *ᵥ D.pt ∈ D.target k) (p : V F₃) :
    X *ᵥ p ∈ D.target k := by
  obtain ⟨r,y,hy,rfl⟩ := MonoC.express D.reserve_dim D.outside_k p
  rw [mulVec_add,mulVec_smul]
  exact add_mem (D.in_target_c hX _ hy) (smul_mem _ _ hx)

theorem bright_q (hX : X ∈ D.cone) (hx : X *ᵥ D.pt ∈ D.target k)
    (hq : q ∈ D.planeQ) : X *ᵥ q = 0 := by
  obtain ⟨n,hn⟩ := D.another_ray
  obtain ⟨o,ho⟩ := D.outer_exists hn
  obtain ⟨r,t,rfl⟩ := D.spans_Q hn ho hq
  have hu (i) (hi : D.other i) := D.asleep_other hi hX (D.bright_cone hX hx _)
  rw [mulVec_add,mulVec_smul,mulVec_smul,hu _ hn,hu _ (D.side_other hn ho),smul_zero,smul_zero,
    zero_add]

theorem bright_away (hX : X ∈ D.cone) (hx : X ≠ 0) (ht : X *ᵥ D.pt ∈ D.target k)
    (hq : q ∉ D.planeQ) : X *ᵥ q ≠ 0 := by
  intro h
  obtain ⟨r,y,hy,hu⟩ := MonoC.express D.plane_dim hq D.pt
  have he : X *ᵥ D.pt = 0 := by
    rw [hu,mulVec_add,mulVec_smul,D.bright_q hX ht hy,h,smul_zero,zero_add]
  exact hx (D.on_cone hX he)

theorem off_silent (hi : i ∈ D.planePart) (hi' : i ∉ D.painted)
    (hn : D.lead i ∉ D.planeQ) (hz : z ∈ D.target k) : c i *ᵥ z = 0 := by
  obtain ⟨X,hX,hx,ht⟩ := D.lights
  obtain ⟨r,rfl⟩ := Gauge.align (D.target_small D.hk) (D.bright_cone hX ht _)
    (D.bright_away hX hx ht hn) hz
  obtain ⟨F,hF⟩ := D.interpolate D.hf (D.cone_le hX)
  have he := hF i hi
  have hu : D.flag f i = 0 := by_contra (fun h => hi' ⟨hi,(D.flag_live D.hf hi.1).mp h⟩)
  rw [FiveLeaves.joint,hu,dy,vecMulVec_zero,map_zero,FiveLeaves.response] at he
  rw [mulVec_smul,← he,smul_zero]

theorem hits_target (hi : i ∈ D.painted) :
    ∃ X ∈ D.host, X *ᵥ D.lead i ∈ D.target k ∧ X *ᵥ D.lead i ≠ 0 := by
  by_cases h : D.source i = D.source m
  · obtain ⟨X,hX,hx,ht⟩ := D.lights
    refine ⟨X,D.cone_le hX,D.bright_cone hX ht _,D.bright_away hX hx ht (fun hi' => D.outside ?_)⟩
    exact (show D.source m ≤ D.planeQ from by
      rw [← h,D.generated hi.1,span_singleton_le_iff_mem];exact hi') (D.point D.hm.1.1).1
  exact ⟨_,mem_hull b D.hj.1,D.in_target_j _,D.h_live ⟨hi,h⟩⟩

theorem sees (hi : i ∈ D.painted) (hz : z ∈ D.target k) : z ∈ D.level (D.lead i) := by
  obtain ⟨X,hX,ht,hx⟩ := D.hits_target hi
  exact (span_singleton_le_iff_mem _ _).mpr (show X *ᵥ D.lead i ∈ D.level (D.lead i)
    from ⟨X,hX,rfl⟩) (Twin.line_of_mem (D.target_small D.hk) ht hx hz)

theorem ray_normal (hl : finrank F₃ L = 1) (hi : i ∈ Side.face a P s L) (hp : i ∈ D.painted)
    (hz : z ∈ D.target k) (hY : Y ∈ missing b s (Side.face a P s L)) (w : V F₃) :
    trace (dy z w * Y) = 0 := by
  have he : L = F₃ ∙ D.lead i := (D.same_face hl hi).symm.trans (D.generated hp.1)
  have hc := D.long_block hl rfl hY
  rw [he,← fan_image] at hc
  obtain ⟨β,rfl⟩ := hc
  obtain ⟨X,hX,hx⟩ := D.sees hp hz
  change X *ᵥ D.lead i = z at hx
  have hu : dy (D.lead i) β ∈ perp D.host := by
    have hh := leaf hl (a := a) (b := b) (P := P) (s := s) hY
    rw [D.linear_eq] at hh
    exact hh
  have hh := mem_perp.mp hu X hX
  rw [trace_mul_comm,dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,hx] at hh
  change trace (dy z w * dy (D.lead i) β) = 0
  rw [show dy (D.lead i) β = vecMulVec (D.lead i) β from rfl,mul_vecMulVec,
    trace_vecMulVec,dy_project,smul_dotProduct,dotProduct_comm z,hh,smul_zero]

theorem ray_full (hz : z ∈ D.target k)
    (hu : ∀ i ∈ D.planePart, i ∉ D.painted → c i *ᵥ z = 0) (w : V F₃) :
    dy z w ∈ D.host := by
  suffices hh : leaves a b P s ≤ (pairing (dy z w)).ker by
    rw [← perp_perp D.host,mem_perp]
    intro Y hy
    rw [D.linear_eq] at hh
    exact hh hy
  refine leaves_le.mpr fun L hl Y hy => ?_
  by_cases h : ∃ i ∈ Side.face a P s L, i ∈ D.painted
  · obtain ⟨i,hi,hp⟩ := h
    exact D.ray_normal hl hi hp hz hy w
  obtain ⟨v,hv,hv0⟩ := nonzero_of_dim (A := P) (by rw [D.plane];decide)
  change trace (dy z w * Y) = 0
  apply (smul_eq_zero_iff_left hv0).mp
  rw [← D.sum_value hv]
  refine sum_eq_zero fun i hi => ?_
  by_cases hh : trace (b i * Y) = 0
  · rw [hh,zero_smul]
  have hi' := leaf_mem.mp hy ⟨Set.mem_toFinset.mp hi,hh⟩
  rw [dy_project,mulVec_smul,hu i (covers_linear hl hi') (fun hh => h ⟨i,hi',hh⟩),smul_zero,smul_zero]

theorem sees_out (hz : z ∈ D.target k) (hz0 : z ≠ 0) :
    ∃ i ∈ D.planePart, i ∉ D.painted ∧ c i *ᵥ z ≠ 0 := by
  by_contra! h
  let T := normal (F₃ ∙ D.pt)
  have he : T.map (fan z) = D.cspace := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨w,hw,rfl⟩
      apply D.silent
      refine ⟨D.ray_full hz h w,?_⟩
      change dy z w *ᵥ D.pt = 0
      rw [dy_project,normal_mem.mp hw _ (mem_span_singleton_self _),zero_smul]
    rw [dim_inj _ _ (dy_inj hz0),D.single_dim,show finrank F₃ T = 2 from
      plane_normal (finrank_span_singleton D.pt_ne)]
  obtain ⟨w,_,hw⟩ := he.ge (mem_hull b D.single_k)
  obtain ⟨r,hr,hr0⟩ := nonzero_of_dim (A := D.reserve) (by rw [D.reserve_dim];decide)
  apply D.chosen D.hk r hr hr0
  rw [← hw]
  change dy z w *ᵥ r ∈ D.target k
  rw [dy_project]
  exact smul_mem _ _ hz

end SpareChime

namespace Tint

variable (D : Tint a b c P s f m j r₀ x v₀)
include D

theorem plane_size : D.planePart.ncard = 13 := by
  have hh := Set.ncard_sdiff_add_ncard_of_subset (show D.planePart ⊆ s from fun _ hi => hi.1)
  change D.regular.ncard + _ = _ at hh
  rw [D.five,D.size] at hh
  omega

end Tint

namespace SpareChime

variable (D : SpareChime a b c P s f m j r₀ x v₀ k)
include D

theorem additional :
    ∃ i ∈ D.planePart, 2 ≤ (D.classAt i).ncard ∧ D.source i ≤ D.planeQ ∧
      ∀ o ∈ D.painted, D.source i ≠ D.source o := by
  obtain ⟨X,hX,hx,ht⟩ := D.lights
  obtain ⟨i,hi,hu,hh⟩ := D.sees_out ht (fun h => hx (D.on_cone hX h))
  have hs := D.bare_size D.hf hi hu
  refine ⟨i,hi,hs.1.trans hs.2,?_,?_⟩
  · rw [D.generated hi,span_singleton_le_iff_mem]
    exact by_contra fun hn => hh (D.off_silent hi hu hn ht)
  intro o ho he
  obtain ⟨Y,hY,hy,hy'⟩ := D.hits_target ho
  obtain ⟨r,hr⟩ := Gauge.align (D.target_small D.hk) hy hy' ht
  obtain ⟨t,ht⟩ := mem_span_singleton.mp ((D.generated hi).le (he.ge (D.point ho.1.1).1))
  refine hh (D.bare_silent D.hf hi hu ⟨r • t • Y,smul_mem _ _ (smul_mem _ _ hY),?_⟩)
  change (r • t • Y) *ᵥ D.lead i = _
  rw [smul_mulVec,smul_mulVec,← mulVec_smul,ht,hr]

abbrev remainder (D : SpareChime a b c P s f m j r₀ x v₀ k) :=
  {i ∈ D.planePart | D.source i ≠ D.source m ∧ ¬ D.source i ≤ D.planeQ}

theorem left_count : D.remainder.ncard ≤ 2 := by
  obtain ⟨i,hi,hs,hh,hu⟩ := D.additional
  obtain ⟨n,hn⟩ := D.another_ray
  obtain ⟨o,ho⟩ := D.outer_exists hn
  have hp := D.side_other hn ho
  let t := D.classAt n ∪ D.classAt o ∪ D.classAt i
  have hq : t.ncard ≥ 8 := by
    unfold t
    rw [Set.ncard_union_eq (Set.disjoint_union_left.mpr
      ⟨D.disjoint_faces hn.1.1 hi (hu n hn.1).symm,D.disjoint_faces hp.1.1 hi (hu o hp.1).symm⟩),
      Set.ncard_union_eq (D.disjoint_faces hn.1.1 hp.1.1 ho.2.2.symm)]
    exact Nat.add_le_add (Nat.add_le_add (D.hit_count hn.1 (D.others_marked hn).2)
      (D.hit_count hp.1 (D.others_marked hp).2)) hs
  have hj (l) (hl : l ∈ t) : l ∈ D.planePart ∧ D.source l ≤ D.planeQ := by
    rcases hl with (h|h)|h
    · exact ⟨covers_linear (D.one_source hn.1.1) h,(D.le_face h).trans (D.in_Q hn)⟩
    · exact ⟨covers_linear (D.one_source hp.1.1) h,(D.le_face h).trans (D.in_Q hp)⟩
    exact ⟨covers_linear (D.one_source hi) h,(D.le_face h).trans hh⟩
  have h1 : Disjoint (D.classAt m) t := Set.disjoint_left.mpr fun l hl h =>
    D.outside ((hj _ h).2 ((D.same_face (D.one_source D.hm.1) hl).ge (D.point D.hm.1.1).1))
  have h2 : Disjoint (D.classAt m ∪ t) D.remainder :=
    Set.disjoint_union_left.mpr
      ⟨Set.disjoint_left.mpr fun _ hl h => h.2.1 (D.same_face (D.one_source D.hm.1) hl),
        Set.disjoint_left.mpr fun l hl h => h.2.2 (hj l hl).2⟩
  have he := Set.ncard_mono (show D.classAt m ∪ t ∪ D.remainder ⊆ D.planePart from
    Set.union_subset (Set.union_subset (covers_linear (D.one_source D.hm.1))
      (fun l hl => (hj l hl).1)) (fun _ hl => hl.1))
  rw [Set.ncard_union_eq h2,Set.ncard_union_eq h1,D.band_size.1,D.band_size.2.1,D.plane_size] at he
  omega

theorem column :
    ∃ y, c k *ᵥ y ≠ 0 ∧ ∀ l ∈ D.remainder, c l *ᵥ y = 0 := by
  rcases D.remainder.eq_empty_or_nonempty with h|⟨i,hi⟩
  · obtain ⟨y,_,hy⟩ := Lemmata.MatmulRank23.Ternary.outside (A := ⊤) (B := D.target k)
      (by rw [finrank_top,dimV];have := D.target_small D.hk;omega)
    exact ⟨y,hy,fun _ hl => (Set.notMem_empty _ (h ▸ hl)).elim⟩
  have hp : i ∉ D.painted := fun h => hi.2.2 (D.in_Q ⟨h,hi.2.1⟩)
  have he : D.classAt i ⊆ D.remainder := by
    intro l hl
    have hh := D.same_face (D.one_source hi.1) hl
    exact ⟨covers_linear (D.one_source hi.1) hl,hh.symm ▸ hi.2⟩
  have ht := D.bare_size D.hf hi.1 hp
  have hu := (Set.ncard_mono he).trans D.left_count
  have h := Set.eq_of_subset_of_ncard_le he (D.left_count.trans (ht.1.trans ht.2))
  let R := rightDirs (missing b s (D.classAt i))
  have hr : finrank F₃ R = 1 := by
    change 2 ≤ 2 * finrank F₃ R ∧ 2 * finrank F₃ R ≤ _ at ht
    omega
  have hc : hull c D.remainder ≤ byRows R := by
    rw [← h]
    refine le_trans (Submodule.eq_of_le_of_finrank_le
      (D.computes.supported_rect D.plane (D.classAt i)) ?_).ge inf_le_right
    exact (width_le _ _).trans (by rw [rect_dim D.plane];exact hu.trans ht.1)
  obtain ⟨y,hy,hy'⟩ := Lemmata.MatmulRank23.Ternary.outside (A := normal R) (B := D.target k)
    (lt_of_le_of_lt (D.target_small D.hk) (by rw [plane_normal hr];decide))
  refine ⟨y,hy',fun l hl => ?_⟩
  funext t
  change c l t ⬝ᵥ y = 0
  rw [dotProduct_comm]
  exact normal_mem.mp hy _ (mem_rows.mp (hc (mem_hull c hl)) t)

theorem used (hi : i ∈ s) (hik : i ≠ k) (hb : i ∉ D.band) :
    D.source i ≤ D.planeQ ∨ i ∈ D.remainder := by
  by_cases hh : i ∈ D.planePart
  · refine or_iff_not_imp_left.mpr fun h => ⟨hh,fun he => hb (Or.inr ?_),h⟩
    rw [← D.band_size.1]
    exact D.on_source hi he.le
  have hs : i ∈ D.single := ⟨⟨hi,hh⟩,fun h => hb (Or.inl h)⟩
  have hr : i ∈ D.ridge := by
    refine ⟨hs.1,by_contra fun h => ?_⟩
    have ht := Set.ncard_mono (show ({i,k} : Set I) ⊆ D.spare from
      Set.insert_subset ⟨hs.1,h⟩ (Set.singleton_subset_iff.mpr D.hk))
    rw [Set.ncard_pair hik] at ht
    exact Nat.not_succ_le_self _ (ht.trans D.one_spare)
  left
  rw [D.free_only hs hr]

theorem off_q : ∃ w ∈ normal D.planeQ, ∃ v ∈ P, w ⬝ᵥ a k *ᵥ v ≠ 0 := by
  by_contra! h
  have hh : D.reserve ≤ D.planeQ := by
    rintro _ ⟨v,hv,rfl⟩
    rw [← normal_normal D.planeQ,normal_mem]
    intro w hw
    rw [dotProduct_comm]
    exact h w hw v hv
  obtain ⟨n,hn,hu⟩ := D.off_reserve
  exact hu ((Submodule.eq_of_le_of_finrank_le hh
    (by rw [D.plane_dim,D.reserve_dim])).ge (D.in_Q hn (D.point hn.1.1.1).1))

theorem isolate (hY : Y ∈ perp (hull b D.band)) (hw : w ∈ normal D.planeQ)
    (hy : ∀ l ∈ D.remainder, c l *ᵥ y = 0) (hv : v ∈ P) :
    trace (b k * Y) • (w ⬝ᵥ a k *ᵥ v) • c k *ᵥ y = trace (dy y w * Y) • v := by
  rw [← D.sum_value hv,sum_eq_single k _ (fun h => (h (Set.mem_toFinset.mpr D.hk.1.1)).elim),
    dy_project,mulVec_smul]
  intro i hi hik
  by_cases hb : i ∈ D.band
  · rw [mem_perp_hull.mp hY _ hb,zero_smul]
  rw [dy_project,mulVec_smul]
  rcases D.used (Set.mem_toFinset.mp hi) hik hb with hh|hh
  · rw [normal_mem.mp hw _ (hh (show a i *ᵥ v ∈ D.source i from ⟨v,hv,rfl⟩)),zero_smul,smul_zero]
  rw [hy i hh,smul_zero,smul_zero]

theorem impossible : False := by
  obtain ⟨w,hw,v,hv,hv'⟩ := D.off_q
  obtain ⟨y,hy,hu⟩ := D.column
  obtain ⟨Y,hY,hh⟩ := D.band_test D.single_k
  obtain ⟨r,hr,hr0,he⟩ := D.kernel w k
  rw [Ribbon.sample,← dotProduct_mulVec] at he
  have ht := D.isolate hY hw hu hr
  rw [he,zero_smul,smul_zero] at ht
  have hs := D.isolate hY hw hu hv
  rw [(smul_eq_zero_iff_left hr0).mp ht.symm,zero_smul] at hs
  exact hy ((smul_eq_zero_iff_right hv').mp ((smul_eq_zero_iff_right hh).mp hs))

end SpareChime

end

section

variable {r₀ : I} {d₀ : F₃}

namespace Duet

variable (D : Duet a b c P s f m j r₀ k d₀)
include D

theorem low_drops (hz : z ∈ D.planeQ) (hz0 : z ≠ 0) (ht : D.traced z)
    (hh : D.level z ≠ ⊤) (X) (hX : X ∈ D.cone) : X *ᵥ z = 0 := by
  have ha : Apart F₃ (b j *ᵥ z) (b k *ᵥ z) := by
    refine ⟨D.tall_j _ hz hz0,fun h => ?_⟩
    obtain ⟨r,hr⟩ := mem_span_singleton.mp h
    exact one_ne_zero (D.resolved hz hz0 ht (D.cone.zero_mem) (r := -r) (t := 1) (by
      rw [zero_mulVec,one_smul,neg_smul,hr,neg_add_cancel])).2
  obtain ⟨r,t,he⟩ := Stripe.expand (L := D.level z)
    (show b j *ᵥ z ∈ D.level z from ⟨_,mem_hull b D.hj.1,rfl⟩)
    (show b k *ᵥ z ∈ D.level z from ⟨_,mem_hull b D.hk.1,rfl⟩) ha hh
    (show X *ᵥ z ∈ D.level z from ⟨_,D.cone_le hX,rfl⟩)
  obtain ⟨rfl,rfl⟩ := D.resolved hz hz0 ht hX he
  rw [he,zero_smul,zero_smul,zero_add]

theorem sings : ∃ X ∈ D.cone, ∃ q ∈ D.planeQ, X *ᵥ q ≠ 0 := by
  by_contra! h
  have he (X) (hX : X ∈ D.cone) : X ∈ byRows (normal D.planeQ) := by
    rw [← perp_cols,← vanishes,shadow]
    exact h X hX
  obtain ⟨X,hX,hx⟩ := nonzero_of_dim (A := D.cone) (by have := D.cone_ge;omega)
  obtain ⟨z,y,hz,hy,rfl⟩ := as_dy (pure_rows (normal_line D.plane_dim) le_rfl _ (he _ hX) hx)
  have hy' := (dy_rows_iff hz).mp (he _ hX)
  have hh : D.cone ≤ F₃ ∙ dy z y := by
    intro Y hY
    by_cases h : Y = 0
    · rw [h];exact zero_mem _
    obtain ⟨w,q,hw,_,rfl⟩ := as_dy (pure_rows (normal_line D.plane_dim) le_rfl _ (he _ hY) h)
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp
      (Twin.line_of_mem (normal_line D.plane_dim).le hy' hy ((dy_rows_iff hw).mp (he _ hY)))
    have hY' : dy (r • w) y ∈ D.cone := by simpa only [dy,vecMulVec_smul,smul_vecMulVec] using hY
    have hv := D.echoes_unique hy hz (D.on_hears D.hj D.free hy' (D.cone_le hX))
      (D.on_hears D.hj D.free hy' (D.cone_le hY'))
    obtain ⟨t,ht⟩ := mem_span_singleton.mp hv
    exact mem_span_singleton.mpr ⟨t,by simp only [dy,← smul_vecMulVec,← ht,vecMulVec_smul]⟩
  exact Nat.not_succ_le_self _ (D.cone_ge.trans ((finrank_mono hh).trans (Twin.one _ _)))

end Duet

end

structure Choir (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃)
    (m j r₀ : I) (x v₀ : V F₃) (k : I) (d : F₃) : Prop
    extends Tint a b c P s f m j r₀ x v₀ where
  duo : Duet a b c P s f m j r₀ k d

structure Anthem (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃)
    (m j r₀ : I) (x v₀ : V F₃) (k : I) (d : F₃) (o n : I) : Prop
    extends Choir a b c P s f m j r₀ x v₀ k d where
  ho : toChoir.toMonoC.other o
  hn : n ∈ toChoir.toMonoC.outer o
  high : toChoir.toMonoC.level (toChoir.toFiveLeaves.lead o) = ⊤

section

variable {r₀ : I} {v₀ : V F₃} {d₀ : F₃}

namespace Choir

variable (D : Choir a b c P s f m j r₀ x v₀ k d₀)
include D

theorem outside : D.pt ∉ D.planeQ := fun h =>
  D.duo.tall_j D.pt h D.pt_ne (D.killed_at D.free)

theorem low_kill (hi : D.other i) (hh : D.level (D.lead i) ≠ ⊤) (X) (hX : X ∈ D.cone) :
    X *ᵥ D.lead i = 0 :=
  D.duo.low_drops (D.in_Q hi (D.point hi.1.1.1).1) (D.point hi.1.1.1).2
    (D.on_trace hi.1 (D.on_j hi) (D.point hi.1.1.1).1) hh X hX

theorem anthem : ∃ o n, Anthem a b c P s f m j r₀ x v₀ k d₀ o n := by
  obtain ⟨o,ho⟩ : ∃ o, D.other o ∧ D.level (D.lead o) = ⊤ := by
    by_contra! h
    obtain ⟨n,hn⟩ := D.another_ray
    obtain ⟨o,ho⟩ := D.outer_exists hn
    obtain ⟨X,hX,q,hq,hq'⟩ := D.duo.sings
    obtain ⟨r,t,rfl⟩ := D.spans_Q hn ho hq
    have hu (i) (hi : D.other i) := D.low_kill hi (h _ hi) X hX
    exact hq' (by rw [mulVec_add,mulVec_smul,mulVec_smul,hu _ hn,hu _ (D.side_other hn ho),
      smul_zero,smul_zero,zero_add])
  obtain ⟨n,hn⟩ := D.outer_exists ho.1
  exact ⟨o,n,D,ho.1,hn,ho.2⟩

abbrev hall (D : Choir a b c P s f m j r₀ x v₀ k d₀) := D.source r₀

theorem hall_dim : finrank F₃ D.hall = 2 := D.source_dim D.root.1

theorem center : ∃ r ∈ D.planeQ, r ∈ D.hall ∧ r ≠ 0 := by
  obtain ⟨r,hr,hr0⟩ := nonzero_of_dim (A := D.planeQ ⊓ D.hall) (by
    have hh := finrank_sup_add_finrank_inf_eq D.planeQ D.hall
    have hu := (D.planeQ ⊔ D.hall).finrank_le
    rw [D.plane_dim,D.hall_dim] at hh
    rw [dimV] at hu
    omega)
  exact ⟨r,hr.1,hr.2,hr0⟩

theorem middle (hr : r ∈ D.planeQ) (hh : r ∈ D.hall) (hr0 : r ≠ 0) :
    ∃ v ∈ P, ∃ t : F₃, a j *ᵥ v = r ∧ a k *ᵥ (t • v) = r ∧
      t • b j *ᵥ r + d₀ • b k *ᵥ r = 0 := by
  obtain ⟨v,hv,he⟩ := hr
  obtain ⟨w,hw,he'⟩ := D.duo.source_k.ge (show r ∈ D.planeQ from ⟨v,hv,he⟩)
  change a j *ᵥ v = r at he
  change a k *ᵥ w = r at he'
  have ht := D.duo.first hv
  have ht' := D.duo.second hw
  rw [he] at ht
  rw [he'] at ht'
  obtain ⟨t,hu⟩ := mem_span_singleton.mp (D.one_read (mem_hull b D.free) hh
    (D.duo.tall_j _ ⟨_,hv,he⟩ hr0) (mem_hull b D.duo.hs) hh)
  rw [← hu,mulVec_smul,ht] at ht'
  have ha : (-t*d₀) • v = w := by rw [mul_smul,neg_smul,ht',neg_neg]
  refine ⟨v,hv,-t*d₀,he,by rw [ha,he'],?_⟩
  rw [← hu,smul_smul,mul_comm d₀,neg_mul,neg_smul,neg_add_cancel]

theorem single_cases (hi : i ∈ D.single) : i = j ∨ i = k := by
  by_contra! h
  have he := Set.ncard_mono (show ({i,k,j} : Set I) ⊆ D.single from
    Set.insert_subset hi (Set.insert_subset D.duo.hs (Set.singleton_subset_iff.mpr D.free)))
  rw [Set.ncard_insert_of_notMem (by simp [h.1,h.2]),Set.ncard_pair D.duo.hne,D.two_s] at he
  exact Nat.not_succ_le_self _ he

theorem unique_outer (hn : D.other n) (ho : o ∈ D.outer n)
    (hh : ¬ D.mark n) (hv : v ∈ P) (ha : a n *ᵥ v = 0)
    (hs : l ∈ D.single) (hk : l ∈ D.ridge) : a l *ᵥ v ∈ D.source o := by
  obtain ⟨y,hy,hy'⟩ := Ribbon.dual D.cross
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (D.same_single D.hj D.free hs)
  have he : D.label l ⬝ᵥ y ≠ 0 := by
    rw [← hr,smul_dotProduct]
    exact smul_ne_zero (show r ≠ 0 from fun hz => D.tag hk (by rw [← hr,hz,zero_smul])) hy'
  have hu := D.sum_net hv (D.torch l) (t := D.planePart \ {n}) Set.sdiff_subset (by
    intro i hi h
    have hh : i = n := by_contra fun hh => h ⟨hi,hh⟩
    rw [hh,FiveLeaves.transit,ha,dy,zero_vecMulVec])
  rw [D.beam_signal hs] at hu
  apply ((D.source o).smul_mem_iff he).mp
  rw [← dy_project]
  exact D.projected_axis hy Set.sdiff_subset (fun i hi ht h => (D.same_outer hn ho
    ⟨hi,h,fun he => ht.2 (D.single_ray hn hh ⟨hi,fun hh => hn.2 (he.symm.trans hh)⟩ he)⟩).le) hu

end Choir

namespace Anthem

variable (D : Anthem a b c P s f m j r₀ x v₀ k d₀ o n)
include D

theorem other_n : D.other n := D.side_other D.ho D.hn
theorem outer_n : o ∈ D.outer n := ⟨D.ho.1,D.apart_pt D.ho,D.hn.2.2.symm⟩
theorem n_q : D.lead n ∈ D.planeQ := D.in_Q D.other_n (D.point D.hn.1.1.1).1
theorem n_ne : D.lead n ≠ 0 := (D.point D.hn.1.1.1).2
theorem t_n : D.traced (D.lead n) :=
  D.on_trace D.hn.1 (D.on_j D.other_n) (D.point D.hn.1.1.1).1

theorem n_mark : D.mark n := by
  by_contra ht
  obtain ⟨v,hv,hv0,ha⟩ := D.dropout D.other_n
  have hej := D.unique_outer D.other_n D.outer_n ht hv ha D.free D.hj
  have hek := D.unique_outer D.other_n D.outer_n ht hv ha D.duo.hs D.duo.hk
  obtain ⟨r,hr⟩ := Gauge.align (D.one_source D.ho.1.1).le hek
    (D.point_nonzero D.duo.hk.1 hv hv0) hej
  refine D.duo.low hv (r := r) (by rw [mulVec_smul,hr]) (eq_top_iff.mpr fun y _ => ?_)
  obtain ⟨d,hd⟩ := Gauge.align (D.one_source D.ho.1.1).le hej
    (D.point_nonzero D.hj.1 hv hv0) (D.point D.ho.1.1.1).1
  obtain ⟨X,hX,hx⟩ := D.high.ge (show y ∈ (⊤ : Lines F₃) from Submodule.mem_top)
  exact ⟨d • X,smul_mem _ _ hX,by
    change (d • X) *ᵥ a j *ᵥ v = _
    rw [smul_mulVec,← mulVec_smul,hd]
    exact hx⟩

theorem n_low : D.level (D.lead n) ≠ ⊤ := by
  obtain ⟨z,hz,h⟩ := D.mark_perp D.n_mark
  intro hh
  apply hz
  rw [← dotProduct_eq_zero_iff]
  intro y
  obtain ⟨X,hX,hx⟩ := hh.ge (show y ∈ (⊤ : Lines F₃) from Submodule.mem_top)
  exact hx ▸ h X hX

theorem n_pair : Apart F₃ (b j *ᵥ D.lead n) (b k *ᵥ D.lead n) := by
  refine ⟨D.duo.tall_j _ D.n_q D.n_ne,fun h => ?_⟩
  obtain ⟨r,hr⟩ := mem_span_singleton.mp h
  exact one_ne_zero (D.duo.resolved D.n_q D.n_ne D.t_n (D.cone.zero_mem)
    (r := -r) (t := 1) (by rw [zero_mulVec,one_smul,neg_smul,hr,neg_add_cancel])).2

theorem n_input :
    ∃ v ∈ P, ∃ d : F₃, d ≠ 0 ∧ a j *ᵥ v = D.lead n ∧ a k *ᵥ (d • v) = D.lead n := by
  obtain ⟨v,hv,hv0,ha⟩ := D.dropout D.ho
  have hej := D.projected_outer D.ho D.hn D.high hv ha D.free D.hj
  have hek := D.projected_outer D.ho D.hn D.high hv ha D.duo.hs D.duo.hk
  obtain ⟨d,hd⟩ := Gauge.align (D.one_source D.hn.1.1).le hek
    (D.point_nonzero D.duo.hk.1 hv hv0) hej
  obtain ⟨r,hr⟩ := Gauge.align (D.one_source D.hn.1.1).le hej
    (D.point_nonzero D.hj.1 hv hv0) (D.point D.hn.1.1.1).1
  refine ⟨r • v,smul_mem _ _ hv,d,?_,by rw [mulVec_smul,hr],?_⟩
  · intro h
    exact D.point_nonzero D.hj.1 hv hv0 (by rw [← hd,h,zero_smul])
  rw [mulVec_smul,mulVec_smul,smul_comm,hd,hr]

theorem n_off : D.lead n ∉ D.hall := fun h =>
  D.n_pair.2 (D.one_read (mem_hull b D.free) h D.n_pair.1 (mem_hull b D.duo.hs) h)

theorem n_kill (hX : X ∈ D.cone) : X *ᵥ D.lead n = 0 := D.low_kill D.other_n D.n_low _ hX

theorem r_n (hh : r ∈ D.hall) (hr0 : r ≠ 0) : Apart F₃ r (D.lead n) :=
  ⟨hr0,fun h => D.n_off ((span_singleton_le_iff_mem _ _).mpr hh h)⟩

theorem r_high (hr : r ∈ D.planeQ) (hh : r ∈ D.hall) (hr0 : r ≠ 0) :
    2 ≤ finrank F₃ (D.level r) := by
  obtain ⟨X,hX,q,hq,hq'⟩ := D.duo.sings
  have hx : X *ᵥ r ≠ 0 := by
    intro h
    obtain ⟨t,d,rfl⟩ := (D.r_n hh hr0).expand D.plane_dim hr D.n_q hq
    exact hq' (by rw [mulVec_add,mulVec_smul,mulVec_smul,h,D.n_kill hX,smul_zero,smul_zero,
      zero_add])
  by_contra! h
  obtain ⟨d,hd⟩ := Gauge.align (Nat.le_of_lt_succ h)
    (show X *ᵥ r ∈ D.level r from ⟨_,D.cone_le hX,rfl⟩) hx
    (show b j *ᵥ r ∈ D.level r from ⟨_,mem_hull b D.hj.1,rfl⟩)
  obtain ⟨v,hv,hv'⟩ := hr
  have he := D.duo.first hv
  rw [← mulVecLin_apply (a j),hv',← hd,mulVec_smul,show D.duo.key *ᵥ X *ᵥ r = 0 from
    D.duo.silent hX ⟨_,hv,hv'⟩,smul_zero] at he
  exact hr0 (by rw [← hv',(smul_eq_zero_iff_right D.duo.ne).mp he.symm,map_zero])

theorem o_off : D.lead o ∉ D.hall := by
  intro hh
  have he := D.on_trace D.ho.1 (D.on_j D.ho) (D.point D.ho.1.1.1).1
  have hp := D.in_Q D.ho (D.point D.ho.1.1.1).1
  have hp0 := (D.point D.ho.1.1.1).2
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (D.one_read (mem_hull b D.free) hh
    (D.duo.tall_j _ hp hp0) (mem_hull b D.duo.hs) hh)
  exact one_ne_zero (D.duo.resolved hp hp0 he (D.cone.zero_mem)
    (r := -r) (t := 1) (by rw [zero_mulVec,one_smul,neg_smul,hr,neg_add_cancel])).2

theorem cuts (hX : X ∈ D.host) (hx : X *ᵥ D.pt = 0)
    (hy : X *ᵥ D.lead n = 0) : X = 0 := by
  have hs : X ∈ D.cspace := D.silent ⟨hX,hx⟩
  refine D.beam_blocks hX (fun i hi => ?_) D.root (fun i hi Y h => ?_)
  · rcases D.single_cases hi with rfl|rfl
    · exact D.trace_read D.free D.n_q D.n_ne D.t_n hX hy
    exact D.trace_read D.duo.hs (D.duo.source_k.ge D.n_q) D.n_ne D.t_n hX hy
  have he : Y ∈ perp D.cspace :=
    mem_perp_hull.mpr fun l hl => h.2.2.2.2 _ hl.1
      (fun hh => hl.2 (hh.symm ▸ hi)) (fun hh => hl.2 (hh.symm ▸ D.root))
  exact mem_perp'.mp he X hs

theorem spur : ∃ X ∉ D.host, (∀ q ∈ D.hall, X *ᵥ q = 0) ∧ X *ᵥ D.lead n = b j *ᵥ D.lead n := by
  have hh := D.n_off
  rw [← normal_normal D.hall,normal_mem] at hh
  push Not at hh
  obtain ⟨w,hw,hn⟩ := hh
  let X := (w ⬝ᵥ D.lead n)⁻¹ • dy (b j *ᵥ D.lead n) w
  have h (q) (hq : q ∈ D.hall) : X *ᵥ q = 0 := by
    rw [show X = _ from rfl,smul_mulVec,dy_project,normal_mem.mp hw _ hq,zero_smul,smul_zero]
  have he : X *ᵥ D.lead n = b j *ᵥ D.lead n := by
    rw [show X = _ from rfl,smul_mulVec,dy_project,inv_smul_smul₀ (by rwa [dotProduct_comm])]
  refine ⟨X,fun hX => ?_,h,he⟩
  have hc := D.cuts (sub_mem hX (mem_hull b D.hj.1))
    (by rw [sub_mulVec,h _ D.central,D.killed_at D.free,sub_self]) (by rw [sub_mulVec,he,sub_self])
  obtain ⟨r,hr,hh,hr0⟩ := D.center
  exact D.duo.tall_j r hr hr0 (by rw [← sub_eq_zero.mp hc,h r hh])

theorem triple (hi : i ∈ D.painted) :
    D.source i = D.source m ∨ D.source i = D.source o ∨ D.source i = D.source n :=
  or_iff_not_imp_left.mpr fun h => D.two_other D.ho D.hn ⟨hi,h⟩

theorem leaf_cut (hY : Y ∈ missing b s (D.classAt i)) (hi : i ∈ D.planePart)
    (hx : X *ᵥ D.lead i ∈ D.level (D.lead i)) : trace (X * Y) = 0 := by
  obtain ⟨Z,hZ,hz⟩ := hx
  have hh : Y ∈ perp D.host := by
    have hu := leaf (D.one_source hi) hY
    rw [D.linear_eq] at hu
    exact hu
  have he := mem_perp'.mp hh _ hZ
  have hu := D.long_block (D.one_source hi) rfl hY
  rw [D.generated hi,← fan_image] at hu
  obtain ⟨β,rfl⟩ := hu
  change Z *ᵥ D.lead i = _ at hz
  change trace (Z * vecMulVec (D.lead i) β) = 0 at he
  change trace (X * vecMulVec (D.lead i) β) = 0
  rwa [mul_vecMulVec,hz,← mul_vecMulVec] at he

theorem more :
    ∃ i ∈ D.planePart, ¬ D.source i ≤ D.hall ∧ D.source i ≠ D.source n ∧
      D.source i ≠ D.source o ∧ i ∉ D.painted := by
  obtain ⟨X,hX,hx,hx'⟩ := D.spur
  have hh : ¬ leaves a b P s ≤ (pairing X).ker := by
    intro ht
    apply hX
    rw [← perp_perp D.host,mem_perp]
    rw [D.linear_eq] at ht
    exact fun _ hy => ht hy
  rw [leaves_le] at hh
  push Not at hh
  obtain ⟨L,hL,hne⟩ := hh
  obtain ⟨Y,hY,hy⟩ := Set.not_subset.mp hne
  change trace (X * Y) ≠ 0 at hy
  obtain ⟨i,hi⟩ : (s ∩ seen b Y).Nonempty := by
    by_contra ht
    obtain ⟨v,hv,hv0⟩ := nonzero_of_dim (A := P) (by rw [D.plane];decide)
    refine smul_ne_zero hy hv0 ?_
    rw [← D.sum_value hv]
    exact sum_eq_zero fun l hl => by
      rw [show trace (b l * Y) = 0 from by_contra (fun he => ht ⟨l,Set.mem_toFinset.mp hl,he⟩),
        zero_smul]
  have hs := leaf_mem.mp hY hi
  have hm := covers_linear hL hs
  have ht : ¬ L ≤ D.hall := fun h =>
    hy (mem_perp.mp (show X ∈ perp (byCols D.hall) by rw [← vanishes,shadow];exact hx) _
      (cols_sub h (D.long_block hL rfl hY)))
  have hn : L ≠ D.source n := by
    intro he
    rw [he] at hY
    exact hy (D.leaf_cut hY D.hn.1.1 ⟨_,mem_hull b D.hj.1,hx'.symm⟩)
  have ho : L ≠ D.source o := by
    intro he
    rw [he] at hY
    exact hy (D.leaf_cut hY D.ho.1.1 (D.high.ge Submodule.mem_top))
  refine ⟨i,hm,by rw [D.same_face hL hs];exact ht,by rw [D.same_face hL hs];exact hn,
    by rw [D.same_face hL hs];exact ho,fun h => ?_⟩
  have hu := D.triple h
  rw [D.same_face hL hs] at hu
  rcases hu with hu|hu|hu
  · exact ht (by rw [hu,D.generated D.hm.1,span_singleton_le_iff_mem];exact D.central)
  · exact ho hu
  exact hn hu

abbrev withinHall (D : Anthem a b c P s f m j r₀ x v₀ k d₀ o n) :=
  {i ∈ D.planePart | D.source i ≤ D.hall}
abbrev residue (D : Anthem a b c P s f m j r₀ x v₀ k d₀ o n) :=
  D.withinHall \ D.classAt m

theorem within_count : D.withinHall.ncard ≤ 7 := by
  obtain ⟨i,hi,hu,hen,heo,hn⟩ := D.more
  let t := D.classAt i ∪ D.classAt n ∪ D.classAt o
  have ht : t ⊆ D.planePart \ D.withinHall := by
    have hu' (l) (hl : l ∈ D.planePart) (hh : ¬ D.source l ≤ D.hall) :
        D.classAt l ⊆ D.planePart \ D.withinHall :=
      fun z hz => ⟨covers_linear (D.one_source hl) hz,fun h => hh
        ((D.same_face (D.one_source hl) hz).ge.trans h.2)⟩
    exact Set.union_subset (Set.union_subset (hu' i hi hu)
      (hu' n D.hn.1.1 (fun h => D.n_off (h (D.point D.hn.1.1.1).1))))
      (hu' o D.ho.1.1 (fun h => D.o_off (h (D.point D.ho.1.1.1).1)))
  have he := Set.ncard_mono ht
  unfold t at he
  rw [Set.ncard_union_eq (Set.disjoint_union_left.mpr
      ⟨D.disjoint_faces hi D.ho.1.1 heo,D.disjoint_faces D.hn.1.1 D.ho.1.1 D.hn.2.2⟩),
    Set.ncard_union_eq (D.disjoint_faces hi D.hn.1.1 hen)] at he
  have hs : 2 ≤ (D.classAt i).ncard := (D.bare_size D.hf hi hn).1.trans (D.bare_size D.hf hi hn).2
  have hs' : 3 ≤ (D.classAt n).ncard := D.hit_count D.hn.1 D.n_mark.2
  have hs'' : 0 < (D.classAt o).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨o,D.on_source D.ho.1.1.1 le_rfl⟩
  have hv := Set.ncard_sdiff_add_ncard_of_subset (show D.withinHall ⊆ D.planePart from fun _ h => h.1)
  rw [D.plane_size] at hv
  omega

theorem residue_count : D.residue.ncard ≤ 4 := by
  have he : D.classAt m ⊆ D.withinHall := by
    intro i hi
    refine ⟨covers_linear (D.one_source D.hm.1) hi,(D.le_face hi).trans ?_⟩
    rw [D.generated D.hm.1,span_singleton_le_iff_mem]
    exact D.central
  have hh := Set.ncard_sdiff_add_ncard_of_subset he
  change D.residue.ncard + (D.classAt m).ncard = _ at hh
  have hu : (D.classAt m).ncard = 3 := by rw [D.band_size.1,D.band_size.2.1]
  have := D.within_count
  omega

theorem residue_bare (hi : i ∈ D.residue) : i ∉ D.painted := by
  intro h
  rcases D.triple h with he|he|he
  · exact hi.2 (D.on_source h.1.1 he.le)
  · exact D.o_off (hi.1.2 (he.ge (D.point D.ho.1.1.1).1))
  exact D.n_off (hi.1.2 (he.ge (D.point D.hn.1.1.1).1))

theorem residue_face (hi : i ∈ D.residue) : D.classAt i ⊆ D.residue := by
  intro l hl
  have he := D.same_face (D.one_source hi.1.1) hl
  exact ⟨⟨covers_linear (D.one_source hi.1.1) hl,he.le.trans hi.1.2⟩,
    fun h => hi.2 (D.on_source hi.1.1.1 (he.ge.trans (D.le_face h)))⟩

theorem at_middle (hr : r ∈ D.planeQ) (hh : r ∈ D.hall) (hr0 : r ≠ 0)
    (ht : ∀ i ∈ D.residue, D.source i ≤ F₃ ∙ r) : D.residue.ncard ≤ 2 := by
  let L := D.level r
  have he : hull c D.residue ≤ rectangle P (normal L) := by
    refine hull_le.mpr fun i hi => ?_
    have hp := D.residue_bare hi
    have hc : c i ∈ byCols P := (D.flag_zero D.hf).mp
      (by_contra (fun hn => hp ⟨hi.1.1,(D.flag_live D.hf hi.1.1.1).mp hn⟩))
    obtain ⟨d,hd⟩ := mem_span_singleton.mp (ht i hi (D.point hi.1.1.1).1)
    have hd0 : d ≠ 0 := fun h => (D.point hi.1.1.1).2 (by rw [← hd,h,zero_smul])
    refine ⟨hc,mem_rows.mpr fun z => normal_mem.mpr fun y hy => ?_⟩
    obtain ⟨X,hX,rfl⟩ := hy
    have hu := D.bare_silent D.hf hi.1.1 hp
      (show X *ᵥ D.lead i ∈ D.level (D.lead i) from ⟨_,hX,rfl⟩)
    rw [← hd,mulVec_smul,mulVec_smul] at hu
    exact congrFun ((smul_eq_zero_iff_right hd0).mp hu) z
  have hs : D.residue ⊆ Side.face a P s (F₃ ∙ r) :=
    fun i hi => D.on_source hi.1.1.1 (ht i hi)
  have hw : D.residue.ncard ≤ width c D.residue := by
    let j' := extension F₃
    obtain ⟨p,q,H⟩ := view (extend j' D.toFrame)
    exact D.face_full j' H (finrank_span_singleton hr0) hs
  have hu := hw.trans (finrank_mono he)
  rw [rect_dim D.plane] at hu
  have ht := normal_dim L
  have hr' : 2 ≤ finrank F₃ L := D.r_high hr hh hr0
  omega

theorem axis (hr : r ∈ D.planeQ) (hh : r ∈ D.hall) (hr0 : r ≠ 0) :
    ∃ w, w ⬝ᵥ D.lead n = 0 ∧ w ⬝ᵥ r ≠ 0 ∧
      {i ∈ D.residue | w ∉ normal (D.source i)}.ncard ≤ 2 := by
  by_cases h : ∀ i ∈ D.residue, D.source i ≤ F₃ ∙ r
  · have hn : r ∉ F₃ ∙ D.lead n := fun h => (D.r_n hh hr0).2 (Twin.other_eq hr0 h)
    rw [← normal_normal (F₃ ∙ D.lead n),normal_mem] at hn
    push Not at hn
    obtain ⟨w,hw,hw'⟩ := hn
    refine ⟨w,normal_mem.mp hw _ (mem_span_singleton_self _),by rwa [dotProduct_comm],?_⟩
    exact (Set.ncard_mono (Set.sep_subset _ _)).trans (D.at_middle hr hh hr0 h)
  push Not at h
  obtain ⟨i,hi,hu⟩ := h
  have he : r ∉ D.source i ⊔ F₃ ∙ D.lead n := by
    intro ht
    obtain ⟨v,hv,y,hy,hy'⟩ := Submodule.mem_sup.mp ht
    obtain ⟨d,rfl⟩ := mem_span_singleton.mp hy
    have hd : d = 0 := by_contra fun hd => D.n_off
      ((D.hall.smul_mem_iff hd).mp ((Submodule.add_mem_iff_right D.hall (hi.1.2 hv)).mp
      (hy'.symm ▸ hh)))
    rw [hd,zero_smul,add_zero] at hy'
    exact hu (Submodule.eq_of_le_of_finrank_le
      ((span_singleton_le_iff_mem _ _).mpr (show r ∈ D.source i from hy' ▸ hv))
      (by rw [finrank_span_singleton hr0,D.one_source hi.1.1])).ge
  rw [← normal_normal (D.source i ⊔ F₃ ∙ D.lead n),normal_mem] at he
  push Not at he
  obtain ⟨w,hw,hw'⟩ := he
  refine ⟨w,normal_mem.mp hw _ (Submodule.mem_sup_right (mem_span_singleton_self _)),
    by rwa [dotProduct_comm],?_⟩
  have he : {l ∈ D.residue | w ∉ normal (D.source l)} ⊆ D.residue \ D.classAt i :=
    fun l hl => ⟨hl.1,fun hh => hl.2 (normal_mem.mpr fun v hv =>
      normal_mem.mp hw _ (Submodule.mem_sup_left (D.le_face hh hv)))⟩
  have ht := Set.ncard_sdiff_add_ncard_of_subset (D.residue_face hi)
  have hs := D.bare_size D.hf hi.1.1 (D.residue_bare hi)
  exact (Set.ncard_mono he).trans (by have := D.residue_count;omega)

end Anthem

namespace Choir

variable (D : Choir a b c P s f m j r₀ x v₀ k d₀)
include D

theorem polish (hX : X ∈ perp D.cone) :
    ∃ Y ∈ perp (hull b D.band), ∀ i ∈ D.regular, trace (b i * Y) = trace (b i * X) := by
  have he : X ∈ perp (hull b D.band) ⊔ perp D.host := by
    rw [← perp_perp (perp (hull b D.band) ⊔ perp D.host),mem_perp']
    intro Z hZ
    refine mem_perp'.mp hX Z (D.band_inter.le ⟨?_,?_⟩)
    · rw [← perp_perp (hull b D.band)]
      exact perp_anti le_sup_left hZ
    rw [← perp_perp D.host]
    exact perp_anti le_sup_right hZ
  obtain ⟨Y,hY,Z,hZ,rfl⟩ := Submodule.mem_sup.mp he
  refine ⟨Y,hY,fun i hi => ?_⟩
  rw [Matrix.mul_add,trace_add,mem_perp_hull.mp hZ _ hi,add_zero]

theorem test_pair (r t : F₃) :
    ∃ Y ∈ perp (hull b D.band), trace (b j * Y) = r ∧ trace (b k * Y) = t := by
  have he (l) (hl : l ∈ D.single) : D.torch l ∈ perp D.cone :=
    mem_perp'.mpr fun _ hX => D.dark hl hX
  obtain ⟨Y,hY,hy⟩ := D.polish (add_mem (smul_mem _ r (he _ D.free))
    (smul_mem _ t (he _ D.duo.hs)))
  refine ⟨Y,hY,?_,?_⟩
  · rw [hy _ D.hj.1,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,trace_add,trace_smul,
      trace_smul,show trace (b j * D.torch j) = 1 from D.bright D.free,
      show trace (b j * D.torch k) = 0 from D.dull D.duo.hs D.hj.1 D.duo.hne.symm,
      smul_zero,add_zero,smul_eq_mul,mul_one]
  rw [hy _ D.duo.hk.1,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,trace_add,trace_smul,
    trace_smul,show trace (b k * D.torch j) = 0 from D.dull D.free D.duo.hk.1 D.duo.hne,
    show trace (b k * D.torch k) = 1 from D.bright D.duo.hs,
    smul_zero,zero_add,smul_eq_mul,mul_one]

end Choir

end

structure Chant (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃)
    (m j r₀ : I) (x v₀ : V F₃) (k : I) (d₀ : F₃) (o n : I)
    (p q r w : V F₃) (t₀ u₀ : F₃) (Y : M F₃) : Prop
    extends Anthem a b c P s f m j r₀ x v₀ k d₀ o n where
  hp : p ∈ P
  hq : q ∈ P
  hr : r ∈ toAnthem.toChoir.hall
  hr0 : r ≠ 0
  hu : u₀ ≠ 0
  jp : a j *ᵥ p = r
  jq : a j *ᵥ q = toAnthem.toFiveLeaves.lead n
  kp : a k *ᵥ (t₀ • p) = r
  kq : a k *ᵥ (u₀ • q) = toAnthem.toFiveLeaves.lead n
  zero_r : t₀ • b j *ᵥ r + d₀ • b k *ᵥ r = 0
  wn : w ⬝ᵥ toAnthem.toFiveLeaves.lead n = 0
  wr : w ⬝ᵥ r ≠ 0
  few : {i ∈ toAnthem.residue | w ∉ normal (toAnthem.toFiveLeaves.source i)}.ncard ≤ 2
  hY : Y ∈ perp (hull b toAnthem.toTint.band)
  Yj : trace (b j * Y) = d₀
  Yk : trace (b k * Y) = -t₀

section

variable {r₀ : I} {v₀ : V F₃} {d₀ : F₃}

namespace Anthem

variable (D : Anthem a b c P s f m j r₀ x v₀ k d₀ o n)
include D

theorem chant : ∃ p q r w t₀ u₀ Y,
    Chant a b c P s f m j r₀ x v₀ k d₀ o n p q r w t₀ u₀ Y := by
  obtain ⟨r,hr,hh,hr0⟩ := D.center
  obtain ⟨p,hp,t₀,jp,kp,h⟩ := D.middle hr hh hr0
  obtain ⟨q,hq,u₀,hu,jq,kq⟩ := D.n_input
  obtain ⟨w,wn,wr,hw⟩ := D.axis hr hh hr0
  obtain ⟨Y,hY,Yj,Yk⟩ := D.test_pair d₀ (-t₀)
  exact ⟨p,q,r,w,t₀,u₀,Y,D,hp,hq,hh,hr0,hu,jp,jq,kp,kq,h,wn,wr,hw,hY,Yj,Yk⟩

end Anthem

end

section

variable {r₀ : I} {v₀ : V F₃} {d₀ t₀ u₀ : F₃}

namespace Chant

variable (D : Chant a b c P s f m j r₀ x v₀ k d₀ o n p q r w t₀ u₀ Y)
include D

abbrev bridge (_D : Chant a b c P s f m j r₀ x v₀ k d₀ o n p q r w t₀ u₀ Y) := t₀ • b j + d₀ • b k
abbrev col (D : Chant a b c P s f m j r₀ x v₀ k d₀ o n p q r w t₀ u₀ Y) := D.bridge *ᵥ D.lead n
abbrev voice (D : Chant a b c P s f m j r₀ x v₀ k d₀ o n p q r w t₀ u₀ Y) := D.duo.key *ᵥ D.col
abbrev notes (D : Chant a b c P s f m j r₀ x v₀ k d₀ o n p q r w t₀ u₀ Y) :=
  {i ∈ D.residue | w ∉ normal (D.source i)}

theorem basis : Apart F₃ p q := by
  refine ⟨fun h => D.hr0 (by rw [← D.jp,h,mulVec_zero]),fun h => ?_⟩
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp h
  exact D.n_off (by rw [← D.jq,mulVec_smul,D.jp];exact smul_mem _ _ D.hr)

theorem scales : t₀ ≠ u₀ := by
  intro he
  obtain ⟨v,hv,he'⟩ := D.in_Q D.ho (D.point D.ho.1.1.1).1
  change a j *ᵥ v = _ at he'
  have hu : a k *ᵥ (t₀ • v) = a j *ᵥ v := by
    obtain ⟨d,e,rfl⟩ := D.basis.expand D.plane D.hp D.hq hv
    rw [smul_add,smul_comm t₀ d,smul_comm t₀ e,mulVec_add,mulVec_smul,D.kp,mulVec_smul,
      he,D.kq,mulVec_add,mulVec_smul,mulVec_smul,D.jp,D.jq]
  exact D.duo.low hv hu (by rw [he',D.high])

theorem equality : D.voice = (d₀ * (t₀ - u₀)) • q := by
  have hh := D.duo.first D.hq
  have hk := D.duo.second (P.smul_mem u₀ D.hq)
  rw [D.jq] at hh
  rw [D.kq] at hk
  rw [voice,col,bridge,add_mulVec,smul_mulVec,smul_mulVec,mulVec_add,mulVec_smul,mulVec_smul,
    hh,hk,mul_comm d₀,mul_smul,sub_smul,smul_comm u₀,smul_neg,sub_eq_add_neg]

theorem voice_live : D.voice ≠ 0 := by
  rw [D.equality]
  exact smul_ne_zero (mul_ne_zero D.duo.ne (sub_ne_zero.mpr D.scales)) D.basis.symm.1

theorem voice_in : D.voice ∈ P := by rw [D.equality];exact smul_mem _ _ D.hq
theorem voice_drop : D.sample w j ⬝ᵥ D.voice = 0 := by
  rw [D.equality,dotProduct_smul,Ribbon.sample,← dotProduct_mulVec,D.jq,D.wn,smul_zero]
theorem voice_up : D.sample w j ⬝ᵥ p ≠ 0 := by
  rw [Ribbon.sample,← dotProduct_mulVec,D.jp]
  exact D.wr

theorem pitch (hv : v ∈ P) : t₀ • (w ⬝ᵥ a k *ᵥ v) = w ⬝ᵥ a j *ᵥ v := by
  have hh : w ⬝ᵥ a k *ᵥ q = 0 :=
    (smul_eq_zero_iff_right D.hu).mp (by rw [← dotProduct_smul,← mulVec_smul,D.kq,D.wn])
  obtain ⟨d,e,rfl⟩ := D.basis.expand D.plane D.hp D.hq hv
  rw [mulVec_add,mulVec_smul,mulVec_smul,mulVec_add,mulVec_smul,mulVec_smul,
    dotProduct_add,dotProduct_add,dotProduct_smul,dotProduct_smul,dotProduct_smul,dotProduct_smul,
    hh,D.jp,D.jq,D.wn,smul_zero,add_zero,add_zero,smul_comm,← dotProduct_smul,
    ← mulVec_smul,D.kp]

abbrev rest (_D : Chant a b c P s f m j r₀ x v₀ k d₀ o n p q r w t₀ u₀ Y) := (s.toFinset.erase j).erase k

theorem extract (F : I → V F₃) :
    ∑ i ∈ s.toFinset, trace (b i * Y) • F i =
      d₀ • F j + (-t₀) • F k + ∑ i ∈ D.rest, trace (b i * Y) • F i := by
  rw [← add_sum_erase _ _ (Set.mem_toFinset.mpr D.hj.1.1),
    ← add_sum_erase _ _ (mem_erase.mpr ⟨D.duo.hne,Set.mem_toFinset.mpr D.duo.hk.1.1⟩),
    D.Yj,D.Yk,add_assoc]

theorem reduce (hi : i ∈ D.rest) (hio : i ≠ o)
    (hy : trace (b i * Y) ≠ 0) (hw : w ∉ normal (D.source i)) :
    i ∈ D.planePart ∧ i ∉ D.painted ∧ D.source i ≠ D.source m := by
  obtain ⟨hik,hi'⟩ := mem_erase.mp hi
  obtain ⟨hij,hi'⟩ := mem_erase.mp hi'
  have hs := Set.mem_toFinset.mp hi'
  have hu : i ∉ D.band := fun h => hy (mem_perp_hull.mp D.hY _ h)
  have ht : i ∈ D.planePart := by_contra (fun hh =>
    (D.single_cases (show i ∈ D.single from ⟨⟨hs,hh⟩,fun h => hu (Or.inl h)⟩)).elim hij hik)
  have he : D.source i ≠ D.source m := fun h => hu (Or.inr
    (D.band_size.1.le (D.on_source hs h.le)))
  refine ⟨ht,fun h => ?_,he⟩
  rcases D.triple h with hh|hh|hh
  · exact he hh
  · exact hio (D.lone D.ho D.high h hh)
  apply hw
  rw [hh,D.generated D.hn.1.1,normal_mem]
  intro y hy
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp hy
  rw [dotProduct_smul,D.wn,smul_zero]

theorem expose (hv : v ∈ P) :
    ∑ i ∈ D.rest, trace (b i * Y) • (w ⬝ᵥ a i *ᵥ v) • D.label i = 0 := by
  have he := congrArg (fun Z => w ᵥ* Z) (D.sum_label D.hf hv Y)
  simp only [FiveLeaves.transit,vecMul_sum,vecMul_zero,vecMul_smul,dy,vecMul_vecMulVec] at he
  change (∑ i ∈ s.toFinset, trace (b i * Y) • (w ⬝ᵥ a i *ᵥ v) • D.label i) = 0 at he
  rw [D.extract (fun i => (w ⬝ᵥ a i *ᵥ v) • D.label i),← D.duo.he,
    smul_comm (w ⬝ᵥ a k *ᵥ v),neg_smul,smul_comm t₀,← smul_assoc t₀,D.pitch hv,
    add_neg_cancel,zero_add] at he
  exact he

theorem hear_o : w ⬝ᵥ D.lead o ≠ 0 := by
  intro h
  have hr : r ∈ D.planeQ := ⟨p,D.hp,D.jp⟩
  obtain ⟨t,u,he⟩ := D.spans_Q D.ho D.hn hr
  exact D.wr (by rw [he,dotProduct_add,dotProduct_smul,dotProduct_smul,h,D.wn,smul_zero,
    smul_zero,zero_add])

theorem faded : trace (b o * Y) = 0 := by
  obtain ⟨v,hv,he⟩ := (D.point D.ho.1.1.1).1
  change a o *ᵥ v = _ at he
  have ho : o ∈ D.rest := mem_erase.mpr
    ⟨fun h => D.duo.hk.1.2 (h ▸ D.ho.1.1),mem_erase.mpr
    ⟨fun h => D.hj.1.2 (h ▸ D.ho.1.1),Set.mem_toFinset.mpr D.ho.1.1.1⟩⟩
  have hh := D.expose hv
  rw [sum_eq_single_of_mem o ho,he] at hh
  · exact (smul_eq_zero_iff_left (smul_ne_zero D.hear_o
      (show D.label o ≠ 0 from (D.flag_live D.hf D.ho.1.1.1).mpr D.ho.1.2))).mp hh
  intro i hi hio
  by_cases hy : trace (b i * Y) = 0
  · rw [hy,zero_smul]
  by_cases hw : w ∈ normal (D.source i)
  · rw [normal_mem.mp hw _ (show a i *ᵥ v ∈ D.source i from ⟨_,hv,rfl⟩),zero_smul,smul_zero]
  have hu := D.reduce hi hio hy hw
  have he : D.label i = 0 :=
    by_contra (fun hn => hu.2.1 ⟨hu.1,(D.flag_live D.hf hu.1.1).mp hn⟩)
  rw [he,smul_zero,smul_zero]

theorem bridge_host : D.bridge ∈ D.host :=
  add_mem (smul_mem _ _ (mem_hull b D.hj.1)) (smul_mem _ _ (mem_hull b D.duo.hk.1))

theorem bridge_quiet (hv : v ∈ D.hall) : D.bridge *ᵥ v = 0 := by
  have he : Apart F₃ r D.pt := ⟨D.hr0,fun h => D.outside
    ((span_singleton_le_iff_mem _ _).mpr (show r ∈ D.planeQ from ⟨_,D.hp,D.jp⟩) h)⟩
  obtain ⟨d,e,rfl⟩ := he.expand D.hall_dim D.hr D.central hv
  have hr : D.bridge *ᵥ r = 0 := by
    rw [bridge,add_mulVec,smul_mulVec,smul_mulVec,D.zero_r]
  have hp : D.bridge *ᵥ D.pt = 0 :=
    D.killed (add_mem (smul_mem _ _ (mem_hull b D.free))
      (smul_mem _ _ (mem_hull b D.duo.hs)))
  rw [mulVec_add,mulVec_smul,mulVec_smul,hr,hp,smul_zero,smul_zero,zero_add]

theorem bare_away (hi : i ∈ D.planePart) (hi' : i ∉ D.painted)
    (hu : ¬ D.source i ≤ D.hall) : c i *ᵥ D.col = 0 := by
  rw [D.generated hi,span_singleton_le_iff_mem] at hu
  obtain ⟨t,y,hy,he⟩ := MonoC.express D.hall_dim hu (D.lead n)
  rw [col,he,mulVec_add,mulVec_smul,D.bridge_quiet hy,zero_add,mulVec_smul]
  rw [D.bare_silent D.hf hi hi' (show D.bridge *ᵥ D.lead i ∈ D.level (D.lead i) from
    ⟨_,D.bridge_host,rfl⟩),smul_zero]

theorem close_notes (hi : i ∈ D.notes) :
    i ∈ D.planePart ∧ i ∉ D.painted ∧ D.classAt i ⊆ D.notes :=
  ⟨hi.1.1.1,D.residue_bare hi.1,fun l hl => ⟨D.residue_face hi.1 hl,by
    rw [D.same_face (D.one_source hi.1.1.1) hl];exact hi.2⟩⟩

abbrev deck (t : Set I) := t.toFinset

omit D in
theorem deck_mem : i ∈ deck t ↔ i ∈ t := Set.mem_toFinset

theorem notes_in : deck D.notes ⊆ D.rest := by
  intro i hi
  have hh := D.close_notes (deck_mem.mp hi)
  exact mem_erase.mpr ⟨fun h => D.duo.hk.1.2 (h ▸ hh.1),mem_erase.mpr
    ⟨fun h => D.hj.1.2 (h ▸ hh.1),Set.mem_toFinset.mpr hh.1.1⟩⟩

theorem value (hv : v ∈ P) (hi : i ∈ D.rest) (hi' : i ∉ deck D.notes) :
    trace (b i * Y) • c i *ᵥ dy D.col w *ᵥ a i *ᵥ v = 0 := by
  by_cases hy : trace (b i * Y) = 0
  · rw [hy,zero_smul]
  rw [dy_project,mulVec_smul]
  by_cases hw : w ∈ normal (D.source i)
  · rw [normal_mem.mp hw _ (show a i *ᵥ v ∈ D.source i from ⟨_,hv,rfl⟩),zero_smul,smul_zero]
  have hu := D.reduce hi (fun h => hy (h.symm ▸ D.faded)) hy hw
  have ht : ¬ D.source i ≤ D.hall := fun h =>
    hi' (deck_mem.mpr ⟨⟨⟨hu.1,h⟩,fun hh => hu.2.2 (D.same_face (D.one_source D.hm.1) hh)⟩,hw⟩)
  rw [D.bare_away hu.1 hu.2.1 ht,smul_zero,smul_zero]

theorem impossible : False := by
  refine D.diagonal D.hf (X := dy D.col w) (Y := Y) (t := D.notes) (fun _ hi => D.close_notes hi)
    D.few D.voice_in D.voice_live D.voice_drop D.hp D.voice_up (fun v hv => ?_)
  rw [← D.sum_value hv,D.extract (fun i => c i *ᵥ dy D.col w *ᵥ a i *ᵥ v)]
  apply congrArg₂ (· + ·)
  swap
  · apply sum_subset
    · exact D.notes_in
    exact fun i hi hi' => D.value hv hi hi'
  rw [voice,Duet.key,sub_mulVec,smul_mulVec,smul_sub,Ribbon.sample,← dotProduct_mulVec,
    dy_project,dy_project,mulVec_smul,mulVec_smul,neg_smul,← smul_assoc t₀,D.pitch hv,
    smul_comm d₀,sub_eq_add_neg]

end Chant

end

variable {r₀ : I} {v₀ : V F₃}

namespace Tint

variable (D : Tint a b c P s f m j r₀ x v₀)
include D

theorem impossible : False := by
  obtain ⟨k,hk,hne⟩ := D.another D.three_c.le
  by_cases hh : k ∈ labels c P s
  · obtain ⟨r,hr⟩ := mem_span_singleton.mp (D.same_single D.hj D.free hk)
    have E : Choir a b c P s f m j r₀ x v₀ k r :=
      ⟨D,D.toMonoC,⟨hk.1,hh⟩,hk,hne,hr⟩
    obtain ⟨o,n,G⟩ := E.anthem
    obtain ⟨p,q,z,w,u,t,Y,H⟩ := G.chant
    exact H.impossible
  exact (show SpareChime a b c P s f m j r₀ x v₀ k from ⟨D,hk.1,hh⟩).impossible

end Tint

theorem Ribbon.impossible (D : Ribbon a b c P s f) : False := by
  obtain ⟨m,j,r₀,E⟩ := D.mono
  obtain ⟨x,v₀,G⟩ := E.pick
  exact G.impossible

namespace FiveLeaves

theorem no_five (D : FiveLeaves a b c P s) : D.regular.ncard ≠ 5 := by
  intro h
  obtain ⟨f,hf,hf0⟩ := nonzero_of_dim (A := normal P) (normal_line D.plane).ge
  have he : normal P = F₃ ∙ f := (Submodule.eq_of_le_of_finrank_le
    ((span_singleton_le_iff_mem _ _).mpr hf)
    (by rw [normal_line D.plane,finrank_span_singleton hf0])).symm
  exact (show Ribbon a b c P s f from ⟨D,h,he⟩).impossible

end FiveLeaves

end

end Lemmata.MatmulRank23.Ternary.Splice
