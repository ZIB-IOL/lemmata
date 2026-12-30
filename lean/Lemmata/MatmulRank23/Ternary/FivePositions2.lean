module

public import Lemmata.MatmulRank23.Ternary.FivePositions1

/-!
# Five remaining positions (2 of 4)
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

variable {B C : M F₃}

namespace Port

variable (D : Port a b c P s f i k B Y)
include D

theorem off_kernel :
    ∃ X ∈ D.host, X ≠ 0 ∧ ∀ x ∈ D.source i, X *ᵥ x = 0 := by
  obtain ⟨v,hv,hv'⟩ := nonzero_of_dim (A := D.source i) (by rw [D.source_dim D.hi.1];decide)
  obtain ⟨w,hw,ha⟩ := pair_inside (D.source_dim D.hi.1).ge hv hv'
  let H := D.host ⊓ (pairing Y).ker
  let F := BasisCase.pick v
  let G := BasisCase.pick w
  have hu (x) (hx : x ∈ D.source i) : H.map (BasisCase.pick x) ≤ B.mulVecLin.ker := by
    rintro _ ⟨Z,hZ,rfl⟩
    exact D.restricts hZ.1 (by rw [trace_mul_comm]; exact hZ.2) hx
  have hf : finrank F₃ (H.map F) ≤ 1 := (finrank_mono (hu _ hv)).trans D.thin
  have hg : finrank F₃ ((H ⊓ F.ker : Family F₃).map G) ≤ 1 :=
    (finrank_mono ((Submodule.map_mono inf_le_left).trans (hu _ hw))).trans D.thin
  have := dim_map F H
  have := dim_map G (H ⊓ F.ker)
  have hc : finrank F₃ D.host = 4 := D.regular_width
  have hh : finrank F₃ (D.host.map (pairing Y)) + finrank F₃ H = finrank F₃ D.host := dim_map _ _
  have ht := (D.host.map (pairing Y)).finrank_le
  rw [finrank_self] at ht
  obtain ⟨X,hX,hX'⟩ := nonzero_of_dim (A := (H ⊓ F.ker) ⊓ G.ker) (by omega)
  refine ⟨X,hX.1.1.1,hX',fun x hx => ?_⟩
  obtain ⟨r,t,rfl⟩ := ha.expand (D.source_dim D.hi.1) hv hw hx
  rw [mulVec_add,mulVec_smul,mulVec_smul,show X *ᵥ v = 0 from hX.1.2,
    show X *ᵥ w = 0 from hX.2,smul_zero,smul_zero,zero_add]

theorem no_small (hX : X ∈ hull b D.spare) (hX' : X ≠ 0)
    (hx : ∀ x ∈ D.source i, X *ᵥ x = 0) : False := by
  have hL : X ∈ byRows (normal (D.source i)) := by
    rw [← perp_cols,← vanishes,shadow]
    exact hx
  obtain ⟨z,x,hz,hx',rfl⟩ := as_dy (pure_rows (normal_line (D.source_dim D.hi.1)) le_rfl _ hL hX')
  exact D.no_spare_dyad hx' hz hX

end Port

end

namespace Reed

variable (D : Reed a b c P s f m n o)
include D

theorem n_in : D.lead n ∈ D.planeQ := mem_sup_left (D.point D.hn.1.1).1
theorem o_in : D.lead o ∈ D.planeQ := mem_sup_right (D.point D.ho.1.1).1

theorem transverse (hx : x ∈ D.planeQ) (hx' : x ∈ D.source m) : x = 0 := by
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp ((D.generated D.hm.1).le hx')
  by_cases hr : r = 0
  · rw [hr,zero_smul]
  exact (D.independent ((D.planeQ.smul_mem_iff hr).mp hx)).elim

theorem projectQ (hy : D.label m ⬝ᵥ y = 0) (hX : X ∈ D.network) :
    X *ᵥ y ∈ D.planeQ := by
  have hh : D.network.map (BasisCase.pick y) ≤ D.planeQ := by
    refine D.cover_level (y := y) fun l hl hly => ?_
    rcases D.all_sources _ hl with h|h|h
    · obtain ⟨t,ht⟩ := mem_span_singleton.mp (D.rainbow D.rich D.hm hl h.symm)
      exact (hly (by rw [← ht,smul_dotProduct,hy,smul_zero])).elim
    · exact mem_sup_left (h.le (D.point hl.1.1).1)
    exact mem_sup_right (h.le (D.point hl.1.1).1)
  exact hh ⟨_,hX,rfl⟩

theorem single_p (hh : dy (D.lead m) g ∈ D.network) : g ∈ F₃ ∙ D.label m := by
  rw [← normal_normal (F₃ ∙ D.label m),normal_mem]
  intro y hy
  have hy' : D.label m ⬝ᵥ y = 0 := by
    rw [dotProduct_comm]
    exact normal_mem.mp hy _ (mem_span_singleton_self _)
  have ht := D.projectQ hy' hh
  rw [dy_project] at ht
  exact by_contra fun he => D.independent ((D.planeQ.smul_mem_iff he).mp ht)

theorem pulled (hi : i ∈ D.circuit) (hl : l ∈ D.extra) (hv : v ∈ P)
    (hu : a i *ᵥ v ∈ D.planeQ) : a l *ᵥ v ∈ D.planeQ := by
  by_cases hil : l = i
  · rwa [hil]
  obtain ⟨Y,hy,hu'⟩ := D.sector hi hl.1.1 hil
  obtain ⟨y,hg,hg'⟩ := Ribbon.dual hl.2
  have hh := D.projectQ hg (D.closed hv Y)
  rw [D.stack_eq,D.two_sum _ ⟨hi,hl.1.1,hil,hy,hu'⟩,add_mulVec,smul_mulVec,smul_mulVec] at hh
  change trace (b l*Y) • dy (a l *ᵥ v) (D.label l) *ᵥ y +
    trace (b i*Y) • dy (a i *ᵥ v) (D.label i) *ᵥ y ∈ _ at hh
  rw [dy_project,dy_project] at hh
  exact ((D.planeQ.smul_mem_iff hg').mp ((D.planeQ.smul_mem_iff hy).mp
    ((Submodule.add_mem_iff_left _ (D.planeQ.smul_mem _ (D.planeQ.smul_mem _ hu))).mp hh)))

theorem matched (hi : i ∈ D.circuit) (hl : l ∈ D.extra) (hv : v ∈ P)
    (hu : a i *ᵥ v ∈ D.planeQ) : ∃ r : F₃, r • (a i *ᵥ v) = a l *ᵥ v := by
  by_cases hil : i = l
  · exact ⟨1,by rw [hil,one_smul]⟩
  obtain ⟨r,_,hr⟩ := D.tracked hi hl.1 hil
  exact ⟨r,(sub_eq_zero.mp (D.transverse
    (D.planeQ.sub_mem (D.pulled hi hl hv hu) (D.planeQ.smul_mem r hu)) (hr _ hv))).symm⟩

section

variable {F : M F₃ →ₗ[F₃] V F₃}

theorem fused (h : D.pair i k Y) (hk : k ∈ D.circuit) (hv : v ∈ P)
    (hi : a i *ᵥ v = q) (hl : a k *ᵥ v ∈ F₃ ∙ q) (hx : X *ᵥ q = 0)
    (hF : D.Aligned f X F) :
    ∃ g, dy q g ∈ D.network ∧ F (dy q g) = -(trace (X*Y) • v) ∧
      (g = 0 → D.label i ∈ F₃ ∙ D.label k) := by
  obtain ⟨r,hr⟩ := mem_span_singleton.mp hl
  let g := trace (b k*Y) • r • D.label k + trace (b i*Y) • D.label i
  have he : D.stack v Y = dy q g := by
    rw [D.stack_eq,D.two_sum _ h]
    change trace (b k*Y) • dy (a k *ᵥ v) (D.label k) +
      trace (b i*Y) • dy (a i *ᵥ v) (D.label i) = _
    rw [hi,← hr]
    simp only [g,dy,vecMulVec_add,vecMulVec_smul,smul_vecMulVec]
  refine ⟨g,he ▸ D.closed hv Y,?_,fun hz => ?_⟩
  · have hh := D.aligned_sum D.hf hv hF Y
    simp only [smul_sub,sum_sub_distrib,← map_smul F,← map_sum F,← D.stack_eq] at hh
    rw [he,D.two_sum _ h,hi,← hr,mulVec_smul,hx,smul_zero,mulVec_zero,mulVec_zero,
      smul_zero,smul_zero,zero_add,zero_sub] at hh
    rw [← hh,neg_neg]
  apply ((F₃ ∙ D.label k).smul_mem_iff (D.other_coeff hk h)).mp
  rw [eq_neg_of_add_eq_zero_right hz]
  exact neg_mem (smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self _)))

theorem silent_m (h : D.pair i k Y) (hk : k ∈ D.circuit) (hv : v ∈ P)
    (hv' : v ≠ 0) (hi : a i *ᵥ v = D.lead m) (hx : X *ᵥ D.lead m = 0)
    (hF : D.Aligned f X F) : trace (X*Y) = 0 := by
  obtain ⟨r,_,hr⟩ := D.tracked h.1 hk h.2.2.1.symm
  have hu : a k *ᵥ v ∈ F₃ ∙ D.lead m := by
    rw [← D.generated D.hm.1]
    exact (Submodule.sub_mem_iff_left _ (smul_mem _ r (hi.symm ▸ (D.point D.hm.1.1).1))).mp (hr _ hv)
  obtain ⟨g,hg,he,_⟩ := D.fused h hk hv hi hu hx hF
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp (D.single_p hg)
  have ht : F (dy (D.lead m) (D.label m)) = 0 := by
    change F (D.joint f m) = 0
    rw [hF m D.hm.1,FiveLeaves.response,hx,mulVec_zero]
  rw [dy,vecMulVec_smul,map_smul] at he
  rw [dy] at ht
  rw [ht,smul_zero,eq_neg_iff_add_eq_zero,zero_add] at he
  exact (smul_eq_zero_iff_left hv').mp he

theorem mixed_fused (hi : i ∈ D.circuit) (hk : k ∈ D.extra)
    (h : D.pair i k Y) (hv : v ∈ P) (hu : a i *ᵥ v = q) (hq : q ∈ D.planeQ)
    (hq' : q ≠ 0) (hx : X *ᵥ q = 0) (hF : D.Aligned f X F) :
    ∃ r : F₃, r • F (dy q (D.label n)) = -(trace (X*Y) • v) ∧
      (r = 0 → D.label i ∈ F₃ ∙ D.label k) := by
  obtain ⟨r,hr⟩ := D.matched hi hk hv (hu.symm ▸ hq)
  rw [hu] at hr
  obtain ⟨g,hg,he,ht⟩ := D.fused h hk.1 hv hu (mem_span_singleton.mpr ⟨r,hr⟩) hx hF
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp (D.single_dy hg (fun h => hq' (D.transverse hq h)))
  exact ⟨t,by rwa [dy,vecMulVec_smul,map_smul] at he,fun hh => ht (by rw [hh,zero_smul])⟩

theorem lit_q (hi : i ∈ D.circuit) (hall : D.circuit ⊆ D.extra)
    (hp : D.lead m ∈ D.source i) (hq : q ∈ D.planeQ)
    (hqi : q ∈ D.source i) (hq' : q ≠ 0)
    (hx : ∀ x ∈ D.source i, X *ᵥ x = 0) (hF : D.Aligned f X F) :
    F (dy q (D.label n)) = 0 := by
  obtain ⟨k,hk,hik⟩ := D.contrast D.rich (D.circuit_ridge hi)
  have he : k ≠ i := fun h => hik (h.symm ▸ mem_span_singleton_self _)
  obtain ⟨Y,hy,hY⟩ := D.sector hi hk.1 he
  have hh : D.pair i k Y := ⟨hi,hk.1,he,hy,hY⟩
  obtain ⟨v,hv,hv',hu⟩ := D.source_preimage hp D.mark_ne
  have hz := D.silent_m hh hk hv hv' hu (hx _ hp) hF
  obtain ⟨w,hw,_,hw'⟩ := D.source_preimage hqi hq'
  obtain ⟨r,hr,hr'⟩ := D.mixed_fused hi (hall hk) hh hw hw' hq hq' (hx _ hqi) hF
  rw [hz,zero_smul,neg_zero] at hr
  exact (smul_eq_zero_iff_right (fun h => hik (hr' h))).mp hr

theorem lit_free (h : D.pair i k Y) (hk : k ∈ D.free) (hq : q ∈ D.planeQ)
    (hq' : q ≠ 0) (hx : X *ᵥ q = 0) (hF : D.Aligned f X F) :
    trace (X*Y) = 0 ↔ F (dy q (D.label n)) = 0 := by
  obtain ⟨v,hv,hv',hu⟩ := D.source_preimage ((D.free_plane hk).ge hq) hq'
  have hh := D.resolve h hv hF
  rw [D.at_one ⟨hk.1.1,hk.2⟩ h,zero_smul,add_zero,Ribbon.residue,FiveLeaves.transit,hu,hx,mulVec_zero,zero_sub] at hh
  change _ • -F (dy q (D.label k)) = _ at hh
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (D.label_free hk)
  have hr' : r ≠ 0 := by
    intro hz
    exact D.tag hk.1 (by rw [← hr,hz,zero_smul])
  rw [← hr,dy,vecMulVec_smul,map_smul] at hh
  rw [← smul_eq_zero_iff_left hv',← hh,smul_eq_zero_iff_right h.2.2.2.1,neg_eq_zero,
    smul_eq_zero_iff_right hr']

end

theorem intersection (hi : i ∈ D.circuit) : ∃ q ∈ D.source i, q ∈ D.planeQ ∧ q ≠ 0 := by
  have hh := finrank_sup_add_finrank_inf_eq (D.source i) D.planeQ
  have he := (D.source i ⊔ D.planeQ : Lines F₃).finrank_le
  rw [D.source_dim hi.1,show finrank F₃ D.planeQ = 2 from D.cycle.span_dim] at hh
  rw [dimV] at he
  obtain ⟨q,hq,hq0⟩ := nonzero_of_dim (A := D.source i ⊓ D.planeQ) (by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz,add_zero] at hh
    rw [hh] at he
    exact Nat.not_succ_le_self _ he)
  exact ⟨q,hq.1,hq.2,hq0⟩

theorem clear (hi : i ∈ D.circuit) (hl : l ∈ D.extra) (hq : q ∈ D.planeQ)
    (hqi : q ∈ D.source i) (hq0 : q ≠ 0) : q ∈ D.source l := by
  obtain ⟨v,hv,hv',hu⟩ := D.source_preimage hqi hq0
  obtain ⟨r,hr⟩ := D.matched hi hl hv (hu.symm ▸ hq)
  have hr' : r ≠ 0 := by
    intro hz
    exact D.tag_live (D.circuit_ridge hl.1) hv hv'
      (by rw [FiveLeaves.transit,← hr,hz,zero_smul,dy,zero_vecMulVec])
  rw [hu] at hr
  exact ((D.source l).smul_mem_iff hr').mp ⟨_,hv,hr.symm⟩

theorem avoid {B : M F₃} (E : Port a b c P s f i k B Y)
    (hall : D.circuit ⊆ D.extra) : D.lead m ∉ D.source i := by
  intro hp
  obtain ⟨X,hX,hX',hx⟩ := E.off_kernel
  obtain ⟨q,hq,hqi,hq0⟩ := D.intersection E.hi
  obtain ⟨F,hF⟩ := D.interpolate D.hf hX
  have ht := D.lit_q E.hi hall hp hqi hq hq0 hx hF
  obtain ⟨v,hv,hv',hu⟩ := D.source_preimage hp D.mark_ne
  refine E.no_small (D.reduce_ridge E.hi hX (fun l hl Z hh => ?_)) hX' hx
  by_cases hc : l ∈ D.circuit
  · exact D.silent_m hh hc hv hv' hu (hx _ hp) hF
  exact (D.lit_free hh ⟨hl,hc⟩ hqi hq0 (hx _ hq) hF).mpr ht

theorem limit (hi : i ∈ D.extra) (hk : k ∈ D.extra)
    (he : D.label i ∈ F₃ ∙ D.label k) : D.source i = D.source k := by
  by_cases hik : i = k
  · rw [hik]
  obtain ⟨Y,hy,hu⟩ := D.sector hk.1 hi.1.1 hik
  obtain ⟨r,hr⟩ := mem_span_singleton.mp he
  have hr' : r ≠ 0 := fun h =>
    D.tag (D.circuit_ridge hi.1) (by rw [← hr,h,zero_smul])
  refine Submodule.eq_of_le_of_finrank_le ?_ (by rw [D.source_dim hi.1.1,D.source_dim hk.1.1])
  rintro _ ⟨v,hv,rfl⟩
  have hh := D.closed hv Y
  rw [D.shift ⟨hk.1,hi.1.1,hik,hy,hu⟩ hr] at hh
  have hz := D.missing hk _ (D.via.mpr hh)
  apply ((D.source k).smul_mem_iff hr').mp
  apply ((D.source k).smul_mem_iff hy).mp
  rw [mulVecLin_apply,eq_neg_of_add_eq_zero_left hz]
  exact neg_mem (smul_mem _ _ ⟨_,hv,rfl⟩)

theorem different_ports {B C : M F₃}
    (E : Port a b c P s f i k B Y) (G : Port a b c P s f l j C Z)
    (hil : i ≠ l) (hij : i ≠ j) (hkl : k ≠ l) (hkj : k ≠ j)
    (hl : l ∈ D.extra) (hfree : D.free.Nonempty) : False := by
  let t := trace (b i*Y) / trace (b k*Y)
  let X := b i - t • b k
  have hX : X ∈ D.host := D.host.sub_mem (mem_hull b E.hi.1)
    (D.host.smul_mem t (mem_hull b E.pair_test.1.1))
  have hy : trace (X*Y) = 0 := by
    rw [show X = b i - t • b k from rfl,Matrix.sub_mul,smul_mul_assoc,trace_sub,trace_smul,
      smul_eq_mul,show t = _ from rfl,div_mul_cancel₀ _ (D.other_coeff E.hi E.pair_test),sub_self]
  have hz : trace (X*Z) = 0 := by
    rw [show X = b i - t • b k from rfl,Matrix.sub_mul,smul_mul_assoc,trace_sub,trace_smul,
      G.off E.hi.1 hil hij,G.off E.pair_test.1.1 hkl hkj,smul_zero,sub_zero]
  obtain ⟨q,hq,hq',hq0⟩ := D.intersection E.hi
  have hx := E.thin_two G hil hij hX hy hz hq (D.clear E.hi hl hq' hq hq0)
  obtain ⟨u,hu⟩ := hfree
  obtain ⟨F,hF⟩ := D.interpolate D.hf hX
  have ht : F (dy q (D.label n)) = 0 := by
    obtain ⟨T,ht,ht'⟩ := D.take (show u ∈ D.single from ⟨hu.1.1,hu.2⟩)
    have hne (r) (hr : r ∈ D.circuit) : r ≠ u := fun h => hu.2 (h ▸ hr)
    apply (D.lit_free (Y := T) ⟨E.hi,hu.1.1,(hne _ E.hi).symm,ht,fun r hr h _ =>
      ht' r hr h⟩ hu hq' hq0 hx hF).mp
    rw [show X = b i - t • b k from rfl,Matrix.sub_mul,smul_mul_assoc,trace_sub,trace_smul,
      ht' _ E.hi.1 (hne _ E.hi),ht' _ E.pair_test.1.1 (hne _ E.pair_test.1),smul_zero,sub_zero]
  obtain ⟨T,hT,hT'⟩ := D.sector E.hi hl.1.1 hil.symm
  have hh : D.pair i l T := ⟨E.hi,hl.1.1,hil.symm,hT,hT'⟩
  obtain ⟨v,hv,hv',hu'⟩ := D.source_preimage hq hq0
  obtain ⟨r,hr,_⟩ := D.mixed_fused E.hi hl hh hv hu' hq' hq0 hx hF
  rw [ht,smul_zero,eq_neg_iff_add_eq_zero,zero_add,show X = b i - t • b k from rfl,
    Matrix.sub_mul,smul_mul_assoc,trace_sub,trace_smul,
    hT' _ E.pair_test.1.1 hkl E.pair_test.2.2.1.symm,smul_zero,sub_zero] at hr
  exact D.other_coeff hl.1 hh ((smul_eq_zero_iff_left hv').mp hr)

theorem no_three_extra (hi : i ∈ D.extra) (hk : k ∈ D.extra) (hl : l ∈ D.extra)
    (hik : i ≠ k) (hil : i ≠ l) (hkl : k ≠ l) (he : D.label i ∈ F₃ ∙ D.label l)
    (he' : D.label k ∈ F₃ ∙ D.label l) : False := by
  obtain ⟨_,_,E⟩ := D.port hi hl hil he
  obtain ⟨_,_,G⟩ := D.port hk hl hkl he'
  exact E.no_same G hik hil ((D.limit hi hl he).trans (D.limit hk hl he').symm)

theorem unique_label (hp : D.plain.Nonempty) (hi : i ∈ D.extra) (hk : k ∈ D.extra)
    (h : D.label i ∈ F₃ ∙ D.label k) : i = k :=
  D.one_bare (D.circuit_ridge hi.1) hk.1 (D.extra_plane hp hi) h hk.2
    (D.tagged hk.1) (D.turn.tagged hk.1)

theorem signs : ∃ t ⊆ D.extra,
    (∀ i ∈ t, ∀ k ∈ t, D.label i ∈ F₃ ∙ D.label k) ∧
    ∀ i ∈ D.extra \ t, ∀ k ∈ D.extra \ t, D.label i ∈ F₃ ∙ D.label k := by
  let t := {i ∈ D.extra | D.label i ∈ F₃ ∙ (D.label m + D.label n)}
  have hh (i) (hi : i ∈ D.extra \ t) : D.label i ∈ F₃ ∙ (D.label m - D.label n) :=
    (D.signs_at D.diff hi.1.1.1.1 hi.1.2 (D.tagged hi.1.1)).resolve_left fun h => hi.2 ⟨hi.1,h⟩
  exact ⟨t,fun _ h => h.1,fun i hi k hk =>
    Twin.line_of_mem (Twin.one _ _) hk.2 (D.tag (D.circuit_ridge hk.1.1)) hi.2,
    fun i hi k hk => Twin.line_of_mem (Twin.one _ _) (hh _ hk)
      (D.tag (D.circuit_ridge hk.1.1)) (hh _ hi)⟩

theorem plain_little (hp : D.plain.Nonempty) : D.extra.ncard ≤ 2 := by
  obtain ⟨t,ht,hu,hv⟩ := D.signs
  have he : t.ncard ≤ 1 :=
    (Set.ncard_le_one (Set.toFinite _)).mpr fun i hi k hk => D.unique_label hp (ht hi) (ht hk) (hu _ hi _ hk)
  have he' : (D.extra \ t).ncard ≤ 1 :=
    (Set.ncard_le_one (Set.toFinite _)).mpr fun i hi k hk => D.unique_label hp hi.1 hk.1 (hv _ hi _ hk)
  have := Set.ncard_sdiff_add_ncard_of_subset ht
  omega

theorem one_shade (ht : t ⊆ D.extra)
    (hu : ∀ i ∈ t, ∀ k ∈ t, D.label i ∈ F₃ ∙ D.label k) : t.ncard ≤ 2 := by
  by_contra! h
  obtain ⟨i,k,l,hi,hk,hl,hik,hil,hkl⟩ := (Set.two_lt_ncard_iff (Set.toFinite _)).mp h
  exact D.no_three_extra (ht hi) (ht hk) (ht hl) hik hil hkl (hu _ hi _ hl) (hu _ hk _ hl)

theorem all_little (hall : D.circuit ⊆ D.extra) : D.circuit.ncard = 3 := by
  obtain ⟨t,ht,hu,hv⟩ := D.signs
  have ht' : D.extra \ t ⊆ D.extra := Set.sdiff_subset
  have hc := Set.ncard_sdiff_add_ncard_of_subset ht
  have := D.one_shade ht hu
  have := D.one_shade ht' hv
  have he := Set.ncard_le_ncard hall
  refine Nat.le_antisymm ?_ D.many
  by_contra! h
  obtain ⟨i,k,hi,hk,hik⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).mp (show 1 < t.ncard by omega)
  obtain ⟨l,j,hl,hj,hlj⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).mp (show 1 < (D.extra \ t).ncard by omega)
  obtain ⟨_,_,E⟩ := D.port (ht hi) (ht hk) hik (hu i hi k hk)
  obtain ⟨_,_,G⟩ := D.port hl.1 hj.1 hlj (hv l hl j hj)
  have hd {i j} (hi : i ∈ t) (hj : j ∈ D.extra \ t) : i ≠ j := fun h => hj.2 (h ▸ hi)
  have hn : D.ridge = D.regular := by
    refine Set.Subset.antisymm Set.inter_subset_left fun r hr => ⟨hr,by_contra fun hh => ?_⟩
    exact E.no_spare G (hd hi hl) (hd hi hj) (u := r) ⟨hr,hh⟩
  have hf : D.free.Nonempty := by
    have hh := Set.ncard_sdiff_add_ncard_of_subset (show D.circuit ⊆ D.ridge from fun _ h => D.circuit_ridge h)
    rw [hn,D.five] at hh
    rw [free,hn,← Set.ncard_pos]
    omega
  exact D.different_ports E G (hd hi hl) (hd hi hj) (hd hk hl) (hd hk hj) hl.1 hf

theorem has_port (hall : D.circuit ⊆ D.extra) : ∃ i k B Y, Port a b c P s f i k B Y := by
  obtain ⟨t,ht,hu,hv⟩ := D.signs
  have hc := Set.ncard_sdiff_add_ncard_of_subset ht
  have he := D.many.trans (Set.ncard_le_ncard hall)
  by_cases hh : 1 < t.ncard
  · obtain ⟨i,k,hi,hk,hik⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).mp hh
    exact ⟨i,k,D.port (ht hi) (ht hk) hik (hu i hi k hk)⟩
  obtain ⟨i,k,hi,hk,hik⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).mp
    (show 1 < (D.extra \ t).ncard by omega)
  exact ⟨i,k,D.port hi.1 hk.1 hik (hv i hi k hk)⟩

theorem avoids : ∃ j ∈ D.circuit, D.lead m ∉ D.source j := by
  by_cases hp : D.plain.Nonempty
  · obtain ⟨j,hj⟩ := D.extra_present
    exact ⟨j,hj.1,fun h => D.independent ((D.extra_plane hp hj).le h)⟩
  have hall : D.circuit ⊆ D.extra := fun i hi => ⟨hi,fun hh => hp ⟨i,hi,hh⟩⟩
  obtain ⟨i,k,B,Y,E⟩ := D.has_port hall
  exact ⟨i,E.hi,D.avoid E hall⟩

theorem full_input (hi : i ∈ D.circuit) (hv : v ∈ P) (hv0 : v ≠ 0) :
    a i *ᵥ v ∉ D.source m := by
  obtain ⟨j,hj,hh⟩ := D.avoids
  intro hu
  have hj' : a j *ᵥ v ∈ D.source m := by
    by_cases hij : i = j
    · rwa [← hij]
    obtain ⟨r,_,hr⟩ := D.tracked hi hj hij
    exact (Submodule.sub_mem_iff_left _ (smul_mem _ r hu)).mp (hr _ hv)
  have he : a j *ᵥ v ≠ 0 := by
    intro hz
    exact D.tag_live (D.circuit_ridge hj) hv hv0 (by rw [FiveLeaves.transit,hz,dy,zero_vecMulVec])
  exact hh ((span_singleton_le_iff_mem _ _).mpr (show a j *ᵥ v ∈ D.source j from ⟨_,hv,rfl⟩)
    (Twin.line_of_mem (D.one_source D.hm.1).le hj' he (D.point D.hm.1.1).1))

theorem off_input (hi : i ∈ D.circuit) : D.lead m ∉ D.source i := by
  intro hh
  obtain ⟨v,hv,hv',hu⟩ := D.source_preimage hh D.mark_ne
  exact D.full_input hi hv hv' (hu.symm ▸ (D.point D.hm.1.1).1)

theorem scattered (hall : D.circuit ⊆ D.extra) : D.free.Nonempty := by
  have hh : D.free.ncard + D.circuit.ncard = D.ridge.ncard :=
    Set.ncard_sdiff_add_ncard_of_subset (fun _ h => D.circuit_ridge h)
  have := D.ridge_size
  rw [D.all_little hall] at hh
  rw [← Set.ncard_pos]
  omega

end Reed

/-- A response occupying the plane of the second and third axes. -/
structure Wave (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃)
    (m n o j : I) (B Y : M F₃) : Prop extends Reed a b c P s f m n o where
  hj : j ∈ toReed.toRibbon.toFiveLeaves.ridge
  anchor : toReed.toRibbon.toFiveLeaves.source j = toReed.planeQ
  pulse : trace (b j * Y) ≠ 0
  signal : ∀ v ∈ P, toReed.toRibbon.stack v Y =
    dy (a j *ᵥ v) (toReed.toRibbon.label n)
  action : ∀ X ∈ toReed.toRibbon.host, ∀ F, toReed.toRibbon.toFiveLeaves.Aligned f X F →
    ∀ v ∈ P, B *ᵥ X *ᵥ a j *ᵥ v - F (dy (a j *ᵥ v) (toReed.toRibbon.label n)) =
      trace (X * Y) • v

namespace Reed

variable (D : Reed a b c P s f m n o)
include D

theorem single_wave (hj : j ∈ D.free) : ∃ B Y, Wave a b c P s f m n o j B Y ∧
    ∀ k ∈ D.regular, k ≠ j → trace (b k * Y) = 0 := by
  obtain ⟨Y,hy,hu⟩ := D.take (show j ∈ D.single from ⟨hj.1.1,hj.2⟩)
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (D.label_free hj)
  have hr' : r ≠ 0 := by
    intro hz
    exact D.tag hj.1 (by rw [← hr,hz,zero_smul])
  let t := trace (b j*Y) * r
  let Z := t⁻¹ • Y
  have hz : trace (b j * Z) = r⁻¹ := by
    rw [show Z = t⁻¹ • Y from rfl,Matrix.mul_smul,trace_smul,smul_eq_mul]
    unfold t
    field_simp
  have h (k) (hk : k ∈ D.regular) (hne : k ≠ j) : trace (b k * Z) = 0 := by
    rw [show Z = t⁻¹ • Y from rfl,Matrix.mul_smul,trace_smul,hu k hk hne,smul_zero]
  have hs (v) : D.stack v Z = dy (a j *ᵥ v) (D.label n) := by
    rw [D.stack_eq,sum_eq_single_of_mem j (Set.mem_toFinset.mpr hj.1.1) (fun l hl hl' => by
      rw [h l (Set.mem_toFinset.mp hl) hl',zero_smul]),hz]
    change r⁻¹ • dy (a j *ᵥ v) (D.label j) = _
    rw [← hr,dy,vecMulVec_smul,inv_smul_smul₀ hr']
  refine ⟨r⁻¹ • c j,Z,⟨D,hj.1,D.free_plane hj,by rw [hz]; exact inv_ne_zero hr',
    fun v _ => hs v,fun X _ F hF v hv => ?_⟩,h⟩
  have hh := D.aligned_sum D.hf hv hF Z
  simp only [smul_sub,sum_sub_distrib,← map_smul F,← map_sum F,← D.stack_eq] at hh
  rw [hs,sum_eq_single_of_mem j (Set.mem_toFinset.mpr hj.1.1) (fun l hl hl' => by
    rw [h l (Set.mem_toFinset.mp hl) hl',zero_smul]),hz] at hh
  rw [smul_mulVec]
  exact hh

theorem linked (hp : D.plain.Nonempty) (hj : j ∈ D.extra) (hk : k ∈ D.extra)
    (hjk : j ≠ k) : ∃ r : F₃, r ≠ 0 ∧ ∀ v ∈ P, a k *ᵥ v = r • (a j *ᵥ v) := by
  obtain ⟨r,hr,h⟩ := D.tracked hj.1 hk.1 hjk
  exact ⟨r,hr,fun v hv => sub_eq_zero.mp (D.transverse (D.planeQ.sub_mem
    ((D.extra_plane hp hk).le ⟨_,hv,rfl⟩) (D.planeQ.smul_mem r
    ((D.extra_plane hp hj).le ⟨_,hv,rfl⟩))) (h _ hv))⟩

theorem pair_wave (hp : D.plain.Nonempty) (hj : j ∈ D.extra) (hk : k ∈ D.extra)
    (hjk : j ≠ k) : ∃ B Y, Wave a b c P s f m n o j B Y ∧ D.pair j k Y := by
  obtain ⟨r,_,hr⟩ := D.linked hp hj hk hjk
  obtain ⟨Y,hy,hu⟩ := D.sector hj.1 hk.1.1 hjk.symm
  have hh : D.pair j k Y := ⟨hj.1,hk.1.1,hjk.symm,hy,hu⟩
  let g := trace (b k*Y) • r • D.label k + trace (b j*Y) • D.label j
  have he (v) (hv : v ∈ P) : D.stack v Y = dy (a j *ᵥ v) g := by
    rw [D.stack_eq,D.two_sum _ hh]
    change trace (b k*Y) • dy (a k *ᵥ v) (D.label k) +
      trace (b j*Y) • dy (a j *ᵥ v) (D.label j) = _
    rw [hr v hv]
    simp only [g,dy,vecMulVec_add,vecMulVec_smul,smul_vecMulVec]
  have hy' := D.other_coeff hk.1 hh
  have hg : g ≠ 0 := by
    intro hz
    refine hjk (D.unique_label hp hj hk ?_)
    apply ((F₃ ∙ D.label k).smul_mem_iff hy').mp
    rw [eq_neg_of_add_eq_zero_right hz]
    exact neg_mem (smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self _)))
  obtain ⟨w,hw,hw'⟩ := nonzero_of_dim (A := P) (by rw [D.plane]; decide)
  obtain ⟨t,ht⟩ := mem_span_singleton.mp (D.single_dy (show dy (a j *ᵥ w) g ∈ D.network from
    (he w hw) ▸ D.closed hw Y) (D.full_input hj.1 hw hw'))
  have ht' : t ≠ 0 := fun h => hg (by rw [← ht,h,zero_smul])
  let Z := t⁻¹ • Y
  have hz (X : M F₃) : trace (X*Z) = t⁻¹ • trace (X*Y) := by
    rw [show Z = t⁻¹ • Y from rfl,Matrix.mul_smul,trace_smul]
  have hs : D.pair j k Z := ⟨hj.1,hk.1.1,hjk.symm,
    by rw [hz]; exact smul_ne_zero (inv_ne_zero ht') hy,fun l hl hlk hlj =>
      by rw [hz,hu _ hl hlk hlj,smul_zero]⟩
  have hs' (v) (hv : v ∈ P) : D.stack v Z = dy (a j *ᵥ v) (D.label n) := by
    have hu := he v hv
    rw [D.stack_eq,D.two_sum _ hh,← ht,dy,vecMulVec_smul] at hu
    rw [D.stack_eq,D.two_sum _ hs,hz,hz,smul_assoc,smul_assoc,← smul_add,hu,inv_smul_smul₀ ht']
  refine ⟨trace (b k*Z) • r • c k + trace (b j*Z) • c j,Z,
    ⟨D,D.circuit_ridge hj.1,D.extra_plane hp hj,D.other_coeff hk.1 hs,hs',
      fun X _ F hF v hv => ?_⟩,hs⟩
  have hm := D.aligned_sum D.hf hv hF Z
  simp only [smul_sub,sum_sub_distrib,← map_smul F,← map_sum F,← D.stack_eq] at hm
  rw [hs' _ hv,D.two_sum _ hs,hr _ hv,mulVec_smul,mulVec_smul] at hm
  rw [add_mulVec,smul_mulVec,smul_mulVec,smul_mulVec]
  exact hm

end Reed

section

variable {B C : M F₃}

namespace Wave

variable (D : Wave a b c P s f m n o j B Y)
include D

theorem n_zero (hX : X ∈ D.atPoint (D.lead n)) : trace (X*Y) = 0 := by
  obtain ⟨v,hv,hv',hu⟩ := D.source_preimage (D.anchor.ge D.n_in) D.cycle.mark_ne
  obtain ⟨F,hF⟩ := D.interpolate D.hf hX.1
  have hh := D.action _ hX.1 _ hF _ hv
  rw [hu] at hh
  have ht : F (dy (D.lead n) (D.label n)) = 0 := by
    change F (D.joint f n) = 0
    rw [hF n D.hn.1,FiveLeaves.response,show X *ᵥ D.lead n = 0 from hX.2,mulVec_zero]
  rw [ht,show X *ᵥ D.lead n = 0 from hX.2,mulVec_zero,sub_zero] at hh
  exact (smul_eq_zero_iff_left hv').mp hh.symm

theorem o_zero (hX : X ∈ D.atPoint (D.lead o)) : trace (X*Y) = 0 := by
  obtain ⟨v,hv,hv',hu⟩ := D.source_preimage (D.anchor.ge D.o_in) D.cycle.cycle.mark_ne
  obtain ⟨F,hF⟩ := D.interpolate D.hf hX.1
  have hh := D.action _ hX.1 _ hF _ hv
  have ht : F (dy (D.lead o) (D.label n)) = 0 := by
    obtain ⟨r,hr⟩ := mem_span_singleton.mp D.toReed.turn.same
    rw [← hr,dy,vecMulVec_smul,map_smul]
    change r • F (D.joint f o) = 0
    rw [hF o D.ho.1,FiveLeaves.response,show X *ᵥ D.lead o = 0 from hX.2,mulVec_zero,smul_zero]
  rw [hu,ht,show X *ᵥ D.lead o = 0 from hX.2,mulVec_zero,sub_zero] at hh
  exact (smul_eq_zero_iff_left hv').mp hh.symm

abbrev space (D : Wave a b c P s f m n o j B Y) :=
  D.atPoint (D.lead n) ⊔ D.atPoint (D.lead o)

theorem low (hX : X ∈ D.space) : trace (X*Y) = 0 := by
  obtain ⟨U,hU,W,hW,rfl⟩ := mem_sup.mp hX
  rw [Matrix.add_mul,trace_add,D.n_zero hU,D.o_zero hW,add_zero]

theorem dims : finrank F₃ D.space + (finrank F₃ (D.levels n) + finrank F₃ (D.levels o)) = 8 := by
  have he : D.atPoint (D.lead n) ⊓ D.atPoint (D.lead o) = ⊥ := by
    refine eq_bot_iff.mpr fun X hX => (Submodule.mem_bot _).mpr ?_
    exact D.cycle.nonzero hX.1.1 hX.1.2 hX.2.2
  have hh := finrank_sup_add_finrank_inf_eq (D.atPoint (D.lead n)) (D.atPoint (D.lead o))
  rw [he,finrank_bot,add_zero] at hh
  rw [space,hh,add_add_add_comm,add_comm (finrank F₃ (D.atPoint _)),D.level_count,
    add_comm (finrank F₃ (D.atPoint _)),D.level_count]

theorem space_le : D.space ≤ D.host := sup_le inf_le_left inf_le_left

theorem tight : finrank F₃ D.space < 4 :=
  (finrank_lt_finrank_of_lt (lt_of_le_not_ge D.space_le
    (fun h => D.pulse (D.low (h (mem_hull b D.hj.1)))))).trans_eq D.regular_width

theorem high : D.levels n = ⊤ ∨ D.levels o = ⊤ := by
  by_contra! h
  have hn := finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr h.1)
  have ho := finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr h.2)
  rw [finrank_top,dimV] at hn ho
  have := D.dims
  have := D.tight
  omega

theorem full (E : Wave a b c P s f m n o k C Z) (h : trace (b k * Y) = 0) :
    D.levels n = ⊤ ∧ D.levels o = ⊤ := by
  let L := D.space ⊔ F₃ ∙ (b k)
  have hh : D.space < L :=
    lt_of_le_not_ge le_sup_left (fun hn =>
      E.pulse (E.low (hn (mem_sup_right (mem_span_singleton_self _)))))
  have he : L < D.host := by
    refine lt_of_le_not_ge (sup_le D.space_le ((span_singleton_le_iff_mem _ _).mpr
      (mem_hull b E.hj.1))) (fun hn => D.pulse ?_)
    obtain ⟨U,hU,W,hW,hu⟩ := mem_sup.mp (hn (mem_hull b D.hj.1))
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp hW
    rw [← hu,Matrix.add_mul,trace_add,D.low hU,smul_mul_assoc,trace_smul,h,smul_zero,add_zero]
  have hs := finrank_lt_finrank_of_lt hh
  have ha := finrank_lt_finrank_of_lt he
  rw [show finrank F₃ D.host = 4 from D.regular_width] at ha
  have := D.dims
  have hn := (D.levels n).finrank_le
  have ho := (D.levels o).finrank_le
  rw [dimV] at hn ho
  constructor <;> apply Submodule.eq_of_le_of_finrank_le le_top <;> rw [finrank_top,dimV] <;> omega

end Wave

end

namespace Axes

variable (D : Axes a b c P s f m n o)
include D

theorem inactive_stack (h : D.levels m = ⊤) (hq : q ∈ P) (hq' : a m *ᵥ q = 0) (Y) :
    D.stack q Y ∈ byCols (D.source n ⊔ D.source o) := by
  let L := D.source n ⊔ D.source o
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

theorem inactive_vector : ∃ v ∈ P, v ≠ 0 ∧ a m *ᵥ v = 0 := by
  have hh := dim_map (a m).mulVecLin P
  rw [D.plane,show finrank F₃ (P.map (a m).mulVecLin) = 1 from D.one_source D.hm.1] at hh
  change 1 + finrank F₃ (P ⊓ (a m).mulVecLin.ker : Lines F₃) = 2 at hh
  obtain ⟨q,hq,hq0⟩ := nonzero_of_dim (A := P ⊓ (a m).mulVecLin.ker) (by omega)
  exact ⟨q,hq.1,hq0,hq.2⟩

theorem vertical (hx : x ∈ D.source n ⊔ D.source o) (hx' : x ∈ D.source m ⊔ D.source o) :
    x ∈ F₃ ∙ (D.lead o) := by
  obtain ⟨r,t,rfl⟩ := D.cycle.two hx
  have hu := (Submodule.add_mem_iff_left _ (smul_mem _ _ (mem_sup_right (D.point D.ho.1.1).1))).mp hx'
  have hr : r = 0 := by_contra fun hr =>
    D.swap.independent (((D.source m ⊔ D.source o : Lines F₃).smul_mem_iff hr).mp hu)
  exact mem_span_singleton.mpr ⟨t,by rw [hr,zero_smul,zero_add]⟩

end Axes

section

variable {B C : M F₃}

namespace Wave

variable (D : Wave a b c P s f m n o j B Y)
include D

theorem drop (hn : D.levels n = ⊤) (hv : v ∈ P) (hv' : v ≠ 0) (ha : a n *ᵥ v = 0) :
    ∃ r : F₃, r ≠ 0 ∧ a j *ᵥ (r • v) = D.lead o := by
  have hh := D.swap.inactive_stack hn hv ha Y
  rw [D.signal _ hv] at hh
  have hu := D.vertical (D.anchor.le ⟨_,hv,rfl⟩) ((dy_cols_iff D.cycle.label_ne).mp hh)
  rw [mulVecLin_apply] at hu
  have he : a j *ᵥ v ≠ 0 := by
    intro hz
    exact D.tag_live D.hj hv hv' (by rw [FiveLeaves.transit,hz,dy,zero_vecMulVec])
  obtain ⟨t,ht⟩ := mem_span_singleton.mp hu
  have ht' : t ≠ 0 := fun h => he (by rw [← ht,h,zero_smul])
  exact ⟨t⁻¹,inv_ne_zero ht',by rw [mulVec_smul,← ht,inv_smul_smul₀ ht']⟩

theorem difference (E : Wave a b c P s f m n o k C Z)
    (hv : v ∈ P) (hw : w ∈ P) (ha : a j *ᵥ v = q) (hb : a k *ᵥ w = q)
    (hX : X ∈ D.host) :
    (B - C) *ᵥ X *ᵥ q = trace (X*Y) • v - trace (X*Z) • w := by
  obtain ⟨F,hF⟩ := D.interpolate D.hf hX
  rw [← D.action _ hX _ hF _ hv,← E.action _ hX _ hF _ hw,ha,hb,
    sub_sub_sub_cancel_right,sub_mulVec]

theorem unique (E : Wave a b c P s f m n o k C Z) (h : trace (b k * Y) = 0) : False := by
  obtain ⟨hn,ho⟩ := D.full E h
  obtain ⟨v,hv,hv',ha⟩ := D.cycle.inactive_vector
  obtain ⟨r,_,hr⟩ := D.drop hn hv hv' ha
  obtain ⟨t,_,ht⟩ := E.drop hn hv hv' ha
  have hh (x : V F₃) : (B - C) *ᵥ x ∈ F₃ ∙ v := by
    obtain ⟨X,hX,hx⟩ := ho.ge (show x ∈ (⊤ : Lines F₃) from Submodule.mem_top)
    rw [← show X *ᵥ D.lead o = x from hx,
      D.difference E (P.smul_mem r hv) (P.smul_mem t hv) hr ht hX]
    exact sub_mem (smul_mem _ _ (smul_mem _ r (mem_span_singleton_self _)))
      (smul_mem _ _ (smul_mem _ t (mem_span_singleton_self _)))
  obtain ⟨w,hw,ha'⟩ := pair_inside D.plane.ge hv hv'
  have hu : a k *ᵥ w ∈ D.source j := D.anchor.ge (E.anchor.le ⟨_,hw,rfl⟩)
  obtain ⟨u,hu,hu'⟩ := hu
  have he := hh (b k *ᵥ a k *ᵥ w)
  rw [D.difference E hu hw hu' rfl (mem_hull b E.hj.1),h,zero_smul,zero_sub,neg_mem_iff] at he
  exact ha'.2 (((F₃ ∙ v).smul_mem_iff E.pulse).mp he)

end Wave

namespace Reed

variable (D : Reed a b c P s f m n o)
include D

theorem only_free (hi : i ∈ D.free) (hk : k ∈ D.free) : i = k := by
  by_contra h
  obtain ⟨_,_,E,he⟩ := D.single_wave hi
  obtain ⟨_,_,G,_⟩ := D.single_wave hk
  exact E.unique G (he _ hk.1.1 (Ne.symm h))

theorem one_extra (hp : D.plain.Nonempty) (hf : D.free.Nonempty)
    (hi : i ∈ D.extra) (hk : k ∈ D.extra) : i = k := by
  by_contra h
  obtain ⟨l,hl⟩ := hf
  obtain ⟨_,_,E,he⟩ := D.single_wave hl
  obtain ⟨_,_,G,_⟩ := D.pair_wave hp hi hk h
  exact E.unique G (he _ hi.1.1 (fun hh => hl.2 (hh ▸ hi.1)))

end Reed

end

/-- A second distinguished position in the ridge, besides the circuit reference point.
The response there is independent of the tests at all remaining positions. -/
structure Flute (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃)
    (m n o j k d₀ : I) (B Y : M F₃) : Prop extends Wave a b c P s f m n o j B Y where
  hk : k ∈ toWave.toReed.extra
  hd : d₀ ∈ toWave.toReed.toRibbon.toFiveLeaves.ridge
  apart_k : k ≠ d₀
  live : trace (b d₀ * Y) ≠ 0
  off : ∀ i ∈ toWave.toReed.toRibbon.toFiveLeaves.regular,
    i ≠ k → i ≠ d₀ → trace (b i * Y) = 0
  rest : ∀ i ∈ toWave.toReed.toRibbon.toFiveLeaves.ridge,
    i ≠ k → i ≠ d₀ → i ∈ toWave.toReed.toRibbon.circuit
  colors : toWave.toReed.plain.Nonempty →
    ∀ i ∈ toWave.toReed.extra, i = k ∨ i = d₀
  high_n : toWave.toReed.toAxes.levels n = ⊤

namespace Reed

variable (D : Reed a b c P s f m n o)
include D

theorem parts : ∃ j k d₀ B Y, Wave a b c P s f m n o j B Y ∧ k ∈ D.extra ∧
    d₀ ∈ D.ridge ∧ k ≠ d₀ ∧ trace (b d₀ * Y) ≠ 0 ∧
    (∀ i ∈ D.regular, i ≠ k → i ≠ d₀ → trace (b i * Y) = 0) ∧
    (∀ i ∈ D.ridge, i ≠ k → i ≠ d₀ → i ∈ D.circuit) ∧
    (D.plain.Nonempty → ∀ i ∈ D.extra, i = k ∨ i = d₀) := by
  obtain ⟨k,hk⟩ := D.extra_present
  by_cases hf : D.free.Nonempty
  · obtain ⟨j,hj⟩ := hf
    obtain ⟨B,Y,E,hu⟩ := D.single_wave hj
    exact ⟨j,k,j,B,Y,E,hk,hj.1,fun h => hj.2 (h ▸ hk.1),E.pulse,fun i hi _ => hu i hi,
      fun i hi _ h => by_contra fun he => h (D.only_free ⟨hi,he⟩ hj),
      fun hp i hi => Or.inl (D.one_extra hp ⟨_,hj⟩ hi hk)⟩
  have hc : D.ridge ⊆ D.circuit := fun i hi => by_contra fun he => hf ⟨i,hi,he⟩
  have hp : D.plain.Nonempty := by
    by_contra h
    exact hf (D.scattered fun i hi => ⟨hi,fun hh => h ⟨i,hi,hh⟩⟩)
  have he : ∃ l ∈ D.extra, l ≠ k := by
    by_contra! h
    refine Harp.impossible (j := k) ⟨D.toAxes,hk.1,D.extra_plane hp hk,hk.2,fun i hi hik =>
      ⟨hc hi,by_contra fun hh => hik (h _ ⟨hc hi,hh⟩)⟩⟩
  obtain ⟨l,hl,hlk⟩ := he
  obtain ⟨B,Y,E,hu⟩ := D.pair_wave hp hk hl hlk.symm
  refine ⟨k,k,l,B,Y,E,hk,D.circuit_ridge hl.1,hlk.symm,hu.2.2.2.1,
    fun i hi hik hil => hu.2.2.2.2 _ hi hil hik,fun _ hi _ _ => hc hi,fun _ i hi => ?_⟩
  by_contra! hh
  have hh' : 2 < D.extra.ncard := (Set.two_lt_ncard_iff (Set.toFinite _)).mpr
    ⟨i,l,k,hi,hl,hk,hh.2,hh.1,hlk⟩
  exact Nat.not_lt_of_ge (D.plain_little hp) hh'

theorem flute : ∃ i i' j k d₀ B Y, Flute a b c P s f m i i' j k d₀ B Y := by
  obtain ⟨j,k,d₀,B,Y,E,hk,hd,he,hj,hu,hx,ht⟩ := D.parts
  rcases E.high with hn|ho
  · exact ⟨_,_,_,_,_,_,_,E,hk,hd,he,hj,hu,hx,ht,hn⟩
  obtain ⟨j,k,d₀,B,Y,E,hk,hd,he,hj,hu,hx,ht⟩ := D.turn.parts
  exact ⟨_,_,_,_,_,_,_,E,hk,hd,he,hj,hu,hx,ht,ho⟩

end Reed

section

variable {B C : M F₃} {d₀ : I}

namespace Flute

variable (D : Flute a b c P s f m n o j k d₀ B Y)
include D

abbrev gang (D : Flute a b c P s f m n o j k d₀ B Y) := (D.ridge \ {k}) \ {d₀}

theorem current (hi : i ∈ D.gang) : i ∈ D.circuit := D.rest _ hi.1.1 hi.1.2 hi.2
theorem group (hi : i ∈ D.gang) : i ∈ D.ridge := hi.1.1
theorem regular_at (hi : i ∈ D.gang) : i ∈ D.regular := hi.1.1.1
theorem wave_off (hi : i ∈ D.gang) : trace (b i*Y) = 0 := D.off _ hi.1.1.1 hi.1.2 hi.2

theorem member (hp : D.plain.Nonempty) (hi : i ∈ D.gang) : i ∈ D.plain := by
  refine ⟨D.current hi,by_contra fun he => ?_⟩
  rcases D.colors hp i ⟨D.current hi,he⟩ with h|h
  · exact hi.1.2 h
  exact hi.2 h

theorem counts : D.gang.ncard + D.spare.ncard = 3 := by
  have hh : D.regular \ D.ridge = D.spare := by
    ext i
    simp only [FiveLeaves.ridge,FiveLeaves.spare,Set.mem_inter_iff,Set.mem_sdiff]
    tauto
  have hu := Set.ncard_sdiff_add_ncard_of_subset (show D.ridge ⊆ D.regular from Set.inter_subset_left)
  rw [hh,D.five] at hu
  rw [gang,Set.ncard_sdiff_singleton_of_mem (show d₀ ∈ D.ridge \ {k} from
    ⟨D.hd,D.apart_k.symm⟩),Set.ncard_sdiff_singleton_of_mem (D.circuit_ridge D.hk.1)]
  have := D.one_spare
  omega

theorem duo : ∃ i l, i ∈ D.gang ∧ l ∈ D.gang ∧ i ≠ l :=
  (Set.one_lt_ncard_iff (Set.toFinite _)).mp (by have := D.counts; have := D.one_spare; omega)

theorem triple (h : D.spare = ∅) : D.gang.ncard = 3 := by
  simpa [h] using D.counts

theorem rich_plain (h : D.spare = ∅) : D.plain.Nonempty := by
  by_contra hp
  have hall : D.circuit ⊆ D.extra := fun i hi => ⟨hi,fun hh => hp ⟨i,hi,hh⟩⟩
  have hh : D.ridge.ncard = 5 := by
    have hu := D.regular_cover
    rw [h,Set.union_empty] at hu
    rw [hu,D.five]
  have ha : D.free.ncard ≤ 1 :=
    (Set.ncard_le_one (Set.toFinite _)).mpr fun _ hi _ hk => D.only_free hi hk
  have ht : D.free.ncard + D.circuit.ncard = D.ridge.ncard :=
    Set.ncard_sdiff_add_ncard_of_subset (fun _ h => D.circuit_ridge h)
  rw [hh,D.all_little hall] at ht
  omega

theorem coordinates (hi : i ∈ D.circuit) :
    ∃ r t : F₃, r • (D.label m + t • D.label n) = D.label i := by
  obtain ⟨r,t,he⟩ := (show Apart F₃ (D.label m) (D.label n) from
    ⟨D.label_ne,D.diff⟩).expand (D.full_flag D.hf) (D.tag_space D.hm.1.1)
    (D.tag_space D.hn.1.1) (D.tag_space hi.1.1)
  have hr : r ≠ 0 := fun h =>
    D.tagged hi (mem_span_singleton.mpr ⟨t,by rw [he,h,zero_smul,zero_add]⟩)
  exact ⟨r,t/r,by rw [smul_add,← mul_smul,mul_div_cancel₀ _ hr,he]⟩

def ratio (D : Flute a b c P s f m n o j k d₀ B Y) (i : I) :=
    if hi : i ∈ D.circuit then (D.coordinates hi).choose else 0
def shade (D : Flute a b c P s f m n o j k d₀ B Y) (i : I) :=
    if hi : i ∈ D.circuit then (D.coordinates hi).choose_spec.choose else 0

theorem ratio_eq (hi : i ∈ D.circuit) :
    D.ratio i • (D.label m + D.shade i • D.label n) = D.label i := by
  rw [ratio,shade,dite_eq_left hi,dite_eq_left hi]
  exact (D.coordinates hi).choose_spec.choose_spec

theorem ratio_ne (hi : i ∈ D.circuit) : D.ratio i ≠ 0 :=
  fun h => D.tag (D.circuit_ridge hi) (by rw [← D.ratio_eq hi,h,zero_smul])

theorem shade_zero (hi : i ∈ D.plain) : D.shade i = 0 := by
  have hh := hi.2
  rw [← D.ratio_eq hi.1,Submodule.smul_mem_iff _ (D.ratio_ne hi.1),
    Submodule.add_mem_iff_right _ (mem_span_singleton_self _)] at hh
  exact by_contra fun hn => D.diff (((F₃ ∙ D.label m).smul_mem_iff hn).mp hh)

theorem shade_ne (hi : i ∈ D.extra) : D.shade i ≠ 0 := fun h =>
  hi.2 (mem_span_singleton.mpr ⟨D.ratio i,by
    rw [← D.ratio_eq hi.1,h,zero_smul,add_zero]⟩)

theorem tuned (hi : i ∈ D.gang) :
    ∃ T, D.pair k i T ∧ trace (b k * T) = -(D.ratio k)⁻¹ := by
  obtain ⟨T,ht,h⟩ := D.sector D.hk.1 (D.regular_at hi) hi.1.2
  have he := D.other_coeff (D.current hi) (Y := T) ⟨D.hk.1,D.regular_at hi,hi.1.2,ht,h⟩
  let r := -(D.ratio k)⁻¹ / trace (b k*T)
  refine ⟨r • T,⟨D.hk.1,D.regular_at hi,hi.1.2,?_,?_⟩,?_⟩
  · rw [mul_smul_comm,trace_smul,smul_eq_mul]
    exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr (inv_ne_zero (D.ratio_ne D.hk.1))) he) ht
  · intro l hl hli hlk
    rw [mul_smul_comm,trace_smul,h _ hl hli hlk,smul_zero]
  rw [mul_smul_comm,trace_smul,smul_eq_mul]
  exact div_mul_cancel₀ _ he

def test (D : Flute a b c P s f m n o j k d₀ B Y) (i : I) :=
    if hi : i ∈ D.gang then (D.tuned hi).choose else 0
abbrev sigma (D : Flute a b c P s f m n o j k d₀ B Y) (i : I) (X : M F₃) :=
    trace (X * D.test i)
abbrev scale (D : Flute a b c P s f m n o j k d₀ B Y) (i : I) :=
    D.sigma i (b i) * D.ratio i
abbrev input (D : Flute a b c P s f m n o j k d₀ B Y) (i : I) :=
    D.scale i • a i
abbrev output (D : Flute a b c P s f m n o j k d₀ B Y) (i : I) :=
    (D.ratio i)⁻¹ • c i - c m - D.shade i • B

theorem tune (hi : i ∈ D.gang) :
    D.pair k i (D.test i) ∧ D.sigma i (b k) = -(D.ratio k)⁻¹ := by
  rw [sigma,test,dite_eq_left hi]
  exact (D.tuned hi).choose_spec

theorem loud (hi : i ∈ D.gang) : D.sigma i (b i) ≠ 0 := (D.tune hi).1.2.2.2.1

theorem scale_ne (hi : i ∈ D.gang) : D.scale i ≠ 0 :=
  mul_ne_zero (D.loud hi) (D.ratio_ne (D.current hi))

theorem mute (hi : i ∈ D.gang) (hl : l ∈ D.gang) (hil : i ≠ l) : D.sigma i (b l) = 0 :=
  (D.tune hi).1.2.2.2.2 _ (D.regular_at hl) hil.symm hl.1.2

theorem mute_d (hi : i ∈ D.gang) : D.sigma i (b d₀) = 0 :=
  (D.tune hi).1.2.2.2.2 _ D.hd.1 (Ne.symm (show i ≠ d₀ from hi.2)) D.apart_k.symm

theorem result (hp : D.plain.Nonempty) (hi : i ∈ D.gang) (x : V F₃) : D.output i *ᵥ x ∈ P := by
  have hh : f ᵥ* D.output i = 0 := by
    rw [output,D.shade_zero (D.member hp hi),zero_smul,sub_zero,vecMul_sub,vecMul_smul]
    change (D.ratio i)⁻¹ • D.label i - D.label m = 0
    rw [← D.ratio_eq (D.current hi),D.shade_zero (D.member hp hi),zero_smul,add_zero,
      inv_smul_smul₀ (D.ratio_ne (D.current hi)),sub_self]
  apply (normal_normal P).le
  rw [D.hf]
  rintro t ht
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp ht
  rw [dotProduct_smul,dotProduct_comm,dotProduct_mulVec,hh,zero_dotProduct,smul_zero]

abbrev shift (D : Flute a b c P s f m n o j k d₀ B Y) (i : I) (v : V F₃) :=
    D.input i *ᵥ v - a k *ᵥ v
abbrev adjustment (D : Flute a b c P s f m n o j k d₀ B Y) (i : I) (v : V F₃) :=
    D.shade i • (D.input i *ᵥ v) - D.shade k • (a k *ᵥ v)

theorem score (hi : i ∈ D.gang) (v : V F₃) :
    D.stack v (D.test i) =
      dy (D.shift i v) (D.label m) + dy (D.adjustment i v) (D.label n) := by
  rw [D.stack_eq,D.two_sum _ (D.tune hi).1]
  change D.sigma i (b i) • dy (a i *ᵥ v) (D.label i) +
    D.sigma i (b k) • dy (a k *ᵥ v) (D.label k) = _
  rw [(D.tune hi).2,← D.ratio_eq (D.current hi),← D.ratio_eq D.hk.1,shift,adjustment,input,smul_mulVec,
    scale]
  simp only [dy,vecMulVec_smul,neg_smul,inv_smul_smul₀ (D.ratio_ne D.hk.1),
    sub_vecMulVec,smul_vecMulVec,vecMulVec_add,smul_add,mul_smul]
  rw [smul_comm (D.shade i) (D.sigma i (b i)),smul_comm (D.shade i) (D.ratio i)]
  abel

theorem at_m (hi : i ∈ D.gang) (hv : v ∈ P) : D.shift i v ∈ D.source m := by
  obtain ⟨y,hy,hy'⟩ := Ribbon.dual (show D.label m ∉ F₃ ∙ D.label n from
    fun h => D.diff (Twin.other_eq D.label_ne h))
  have hh := D.fibers hy (D.closed hv (D.test i))
  rw [D.score hi,add_mulVec,dy_project,dy_project,hy,zero_smul,add_zero] at hh
  exact ((D.source m).smul_mem_iff hy').mp hh

theorem at_q (hi : i ∈ D.gang) (hv : v ∈ P) : D.adjustment i v ∈ D.planeQ := by
  obtain ⟨y,hy,hy'⟩ := Ribbon.dual D.diff
  have hh := D.projectQ hy (D.closed hv (D.test i))
  rw [D.score hi,add_mulVec,dy_project,dy_project,hy,zero_smul,zero_add] at hh
  exact (D.planeQ.smul_mem_iff hy').mp hh

theorem close_pair (hi : i ∈ D.gang) (hl : l ∈ D.gang) (hv : v ∈ P) :
    D.input i *ᵥ v - D.input l *ᵥ v ∈ D.source m := by
  have hh := (D.source m).sub_mem (D.at_m hi hv) (D.at_m hl hv)
  rwa [shift,shift,sub_sub_sub_cancel_right] at hh

variable {F : M F₃ →ₗ[F₃] V F₃}

theorem solo (hi : i ∈ D.gang) (hv : v ∈ P) (hF : D.Aligned f X F) :
    ((D.ratio i)⁻¹ • c i) *ᵥ X *ᵥ D.input i *ᵥ v -
      ((D.ratio k)⁻¹ • c k) *ᵥ X *ᵥ a k *ᵥ v -
      F (D.stack v (D.test i)) = D.sigma i X • v := by
  have ht := D.aligned_sum D.hf hv hF (D.test i)
  simp only [smul_sub,sum_sub_distrib,← map_smul F,← map_sum F,← D.stack_eq] at ht
  rw [D.two_sum _ (D.tune hi).1] at ht
  rw [input,smul_mulVec,smul_mulVec,smul_mulVec,mulVec_smul,mulVec_smul,
    scale,mul_smul,smul_comm (D.ratio i)⁻¹ (D.sigma i (b i)),
    inv_smul_smul₀ (D.ratio_ne (D.current hi)),sub_eq_add_neg _ ((D.ratio k)⁻¹ • _),← neg_smul,← (D.tune hi).2]
  exact ht

theorem finish_m (hF : D.Aligned f X F) (hx : x ∈ D.source m) :
    F (dy x (D.label m)) = c m *ᵥ X *ᵥ x := by
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp ((D.generated D.hm.1).le hx)
  rw [dy,smul_vecMulVec,map_smul,mulVec_smul,mulVec_smul]
  exact congrArg (r • ·) (hF m D.hm.1)

omit D in
theorem reduce_chord (x y u v p q r : V F₃) :
    x - u - p - (y - v - q) = x - y - (u - v + r) - (p - q - r) := by
  abel

theorem chord (hi : i ∈ D.gang) (hv : v ∈ P) (hw : w ∈ P) (ha : a j *ᵥ w = D.adjustment i v)
    (hX : X ∈ D.host) :
    D.output i *ᵥ X *ᵥ D.input i *ᵥ v - D.output k *ᵥ X *ᵥ a k *ᵥ v =
      D.sigma i X • v - trace (X*Y) • w := by
  obtain ⟨F,hF⟩ := D.interpolate D.hf hX
  rw [← D.solo hi hv hF,← D.action _ hX _ hF _ hw,ha,D.score hi,map_add,
    D.finish_m hF (D.at_m hi hv)]
  rw [shift,adjustment]
  generalize D.input i *ᵥ v = z
  simp only [output,sub_mulVec,smul_mulVec,mulVec_sub,mulVec_smul]
  exact reduce_chord _ _ _ _ _ _ _

theorem response (hi : i ∈ D.gang) (hv : v ∈ P) :
    ∃ w ∈ P, ∀ X ∈ D.host, D.output i *ᵥ X *ᵥ D.input i *ᵥ v -
      D.output k *ᵥ X *ᵥ a k *ᵥ v = D.sigma i X • v - trace (X*Y) • w := by
  obtain ⟨w,hw,ha⟩ := D.anchor.ge (D.at_q hi hv)
  exact ⟨w,hw,fun _ => D.chord hi hv hw ha⟩

theorem balance (hp : D.plain.Nonempty) (hi : i ∈ D.gang) (hl : l ∈ D.gang)
    (hv : v ∈ P) (hX : X ∈ D.host) :
    D.output i *ᵥ X *ᵥ D.input i *ᵥ v - D.output l *ᵥ X *ᵥ D.input l *ᵥ v =
      (D.sigma i X - D.sigma l X) • v := by
  have he : D.adjustment i v = D.adjustment l v := by
    rw [adjustment,adjustment,D.shade_zero (D.member hp hi),D.shade_zero (D.member hp hl),
      zero_smul,zero_smul]
  obtain ⟨w,hw,ha⟩ := D.anchor.ge (D.at_q hi hv)
  rw [← sub_sub_sub_cancel_right _ _ (D.output k *ᵥ X *ᵥ a k *ᵥ v),
    D.chord hi hv hw ha hX,D.chord hl hv hw (ha.trans he) hX,sub_sub_sub_cancel_right,sub_smul]

end Flute

end

namespace Ribbon

variable (D : Ribbon a b c P s f)
include D

theorem same_pair (hY : D.pair k i Y) (hZ : D.pair k i Z)
    (hX : X ∈ D.host) (ht : trace (X*Y) = 0) : trace (X*Z) = 0 := by
  let r := trace (b i*Z) / trace (b i*Y)
  have he : Z - r • Y ∈ perp (hull b (D.regular \ {k})) := by
    refine mem_perp_hull.mpr fun l hl => ?_
    rw [Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul]
    by_cases h : l = i
    · rw [h,smul_eq_mul]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ hY.2.2.2.1).symm
    rw [hZ.2.2.2.2 _ hl.1 h hl.2,hY.2.2.2.2 _ hl.1 h hl.2,smul_zero,sub_zero]
  have hh := mem_perp'.mp he X (D.lump hY.1 hX)
  rwa [Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,ht,smul_zero,sub_zero] at hh

end Ribbon

section

variable {B C : M F₃} {d₀ : I}

namespace Flute

variable (D : Flute a b c P s f m n o j k d₀ B Y)
include D

theorem reduce (hX : X ∈ D.host) (hy : trace (X*Y) = 0)
    (h : ∀ i ∈ D.gang, D.sigma i X = 0) : X ∈ hull b D.spare := by
  refine D.reduce_ridge D.hk.1 hX (fun i hi Z hh => ?_)
  by_cases hd : i = d₀
  · subst i
    exact D.same_pair ⟨D.hk.1,D.hd.1,D.apart_k.symm,D.live,fun _ hl hlk hld => D.off _ hl hld hlk⟩ hh hX hy
  have he : i ∈ D.gang := ⟨⟨hi,hh.2.2.1⟩,hd⟩
  exact D.same_pair (D.tune he).1 hh hX (h i he)

theorem reduce_zero (hs : D.spare = ∅) (hX : X ∈ D.host) (hy : trace (X*Y) = 0)
    (h : ∀ i ∈ D.gang, D.sigma i X = 0) : X = 0 := by
  simpa [hs,hull] using D.reduce hX hy h

end Flute

end

structure Room (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃)
    (m n o j k d₀ : I) (B Y : M F₃) : Prop extends Flute a b c P s f m n o j k d₀ B Y where
  empty : toFlute.toRibbon.toFiveLeaves.spare = ∅

section

variable {B C Y₀ : M F₃} {d₀ k₀ : I}

namespace Room

variable (D : Room a b c P s f m n o j k₀ d₀ B Y₀)
include D

theorem gang_size : 3 ≤ D.gang.ncard := (D.triple D.empty).ge
theorem plain_rich : D.plain.Nonempty := D.rich_plain D.empty
theorem sresult (hi : i ∈ D.gang) (x : V F₃) : D.output i *ᵥ x ∈ P :=
  D.result D.plain_rich hi x

theorem schunk (hi : i ∈ D.gang) (hk : k ∈ D.gang) (hq : q ∈ P) (hX : X ∈ D.host) :
    D.output i *ᵥ X *ᵥ D.input i *ᵥ q - D.output k *ᵥ X *ᵥ D.input k *ᵥ q =
      (D.sigma i X - D.sigma k X) • q := D.balance D.plain_rich hi hk hq hX

theorem fill (hi : i ∈ D.gang) (x : V F₃) :
    ∃ q ∈ P, ∃ t : F₃, x = D.input i *ᵥ q + t • D.lead m := by
  have he : D.source i ⊔ F₃ ∙ (D.lead m) = ⊤ := by
    have hlt : D.source i < D.source i ⊔ F₃ ∙ (D.lead m) :=
      lt_of_le_not_ge le_sup_left (fun hn => D.off_input (D.current hi) (hn (mem_sup_right (mem_span_singleton_self _))))
    have hd := finrank_lt_finrank_of_lt hlt
    rw [D.source_dim hi.1.1.1] at hd
    exact Submodule.eq_of_le_of_finrank_le le_top (by rw [finrank_top,dimV]; exact hd)
  obtain ⟨_,⟨q,hq,rfl⟩,u,hu,hx⟩ := mem_sup.mp (he.ge (show x ∈ (⊤ : Lines F₃) from Submodule.mem_top))
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp hu
  refine ⟨(D.scale i)⁻¹ • q,P.smul_mem _ hq,t,?_⟩
  rw [Flute.input,smul_mulVec,mulVec_smul,smul_inv_smul₀ (D.scale_ne hi)]
  exact hx.symm

theorem plane_action : PlaneAction P D.gang (D.lead m) D.host b D.input D.output
    (fun i k X => D.sigma i X - D.sigma k X) :=
  ⟨D.plane,D.gang_size,fun hi => mem_hull b hi.1.1.1,
    fun hi hk hq => (D.generated D.hm.1).le (D.close_pair hi hk hq),
    fun hi => D.sresult hi,fun hi hk hq hX => D.schunk hi hk hq hX,
    fun hi hk he => sub_ne_zero.mpr (ne_of_ne_of_eq (D.loud hi) (D.mute hk hi he.symm).symm),
    fun hi hk hl hli hlk => sub_eq_zero.mpr ((D.mute hi hl hli.symm).trans (D.mute hk hl hlk.symm).symm)⟩

theorem reference : D.source k₀ = D.planeQ := D.extra_plane D.plain_rich D.hk

theorem clear (h : D.levels m = ⊤) (hq : q ∈ P) (hq' : a m *ᵥ q = 0)
    (hi : i ∈ D.gang) : D.input i *ᵥ q = a k₀ *ᵥ q := by
  have hh := D.inactive_stack h hq hq' (D.test i)
  rw [D.score hi] at hh
  have hx : D.shift i q ∈ D.planeQ := (dy_cols_iff D.label_ne).mp ((Submodule.add_mem_iff_left _
    (dy_cols (D.at_q hi hq) _)).mp hh)
  exact sub_eq_zero.mp (D.transverse hx (D.at_m hi hq))

theorem position (h : D.levels m = ⊤) (hq : q ∈ P) (hq' : q ≠ 0)
    (ha : a m *ᵥ q = 0) : D.host.map (BasisCase.pick (a k₀ *ᵥ q)) = ⊤ := by
  let L := D.host ⊓ (pairing Y₀).ker
  let F := BasisCase.pick (a k₀ *ᵥ q)
  have he : L ⊓ F.ker = ⊥ := by
    refine eq_bot_iff.mpr (fun X hX => (Submodule.mem_bot _).mpr ?_)
    have hx : X *ᵥ a k₀ *ᵥ q = 0 := hX.2
    have hy : trace (X*Y₀) = 0 := by rw [trace_mul_comm]; exact hX.1.2
    refine D.reduce_zero D.empty hX.1.1 hy (fun i hi => ?_)
    obtain ⟨_,_,hh⟩ := D.toFlute.response hi hq
    have ht := hh X hX.1.1
    rw [D.clear h hq ha hi,hx,mulVec_zero,mulVec_zero,sub_zero,hy,zero_smul,sub_zero] at ht
    exact (smul_eq_zero_iff_left hq').mp ht.symm
  have hh : finrank F₃ (D.host.map (pairing Y₀)) + finrank F₃ L = 4 :=
    (dim_map _ _).trans D.regular_width
  have hu := (D.host.map (pairing Y₀)).finrank_le
  rw [finrank_self] at hu
  have ht := dim_map F L
  rw [he,finrank_bot,add_zero] at ht
  apply Submodule.eq_of_le_of_finrank_le le_top
  rw [finrank_top,dimV]
  exact (show 3 ≤ finrank F₃ (L.map F) by omega).trans
    (finrank_mono (Submodule.map_mono inf_le_left))

theorem one_output (h : D.levels m = ⊤) (hq : q ∈ P) (hq' : q ≠ 0)
    (ha : a m *ᵥ q = 0) (hi : i ∈ D.gang) (hk : k ∈ D.gang)
    (y : V F₃) : (D.output i - D.output k) *ᵥ y ∈ F₃ ∙ q := by
  obtain ⟨X,hX,hy⟩ := (D.position h hq hq' ha).ge (show y ∈ (⊤ : Lines F₃) from Submodule.mem_top)
  have he := D.schunk hi hk hq hX
  rw [D.clear h hq ha hi,D.clear h hq ha hk,← sub_mulVec,show X *ᵥ a k₀ *ᵥ q = y from hy] at he
  exact mem_span_singleton.mpr ⟨_,he.symm⟩

theorem low_m : D.levels m ≠ ⊤ := by
  intro h
  obtain ⟨q,hq,hq',hx⟩ := D.inactive_vector
  exact three_outputs (A := D.input) (B := b) (C := D.output)
    (z := D.lead m) (σ := D.sigma) D.plane hq hq' D.gang_size
    (fun _ => D.loud) (fun _ _ => D.mute)
    (fun _ _ hi hk _ hw => (D.generated D.hm.1).le (D.close_pair hi hk hw))
    (fun _ _ => D.one_output h hq hq' hx)
    (fun _ _ _ hi hk hl _ hw => D.schunk hi hk hw (mem_hull b hl.1.1.1))

theorem line_width (h : D.levels m ≠ ⊤) :
    2 ≤ finrank F₃ (D.atPoint (D.lead m)) := by
  have hh := D.level_count m
  have ht := finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr h)
  rw [finrank_top,dimV] at ht
  omega

theorem raise (hi : i ∈ D.gang) (hk : k ∈ D.gang) (hl : l ∈ D.gang)
    (hik : i ≠ k) (hil : i ≠ l) (hlk : l ≠ k) {r : F₃}
    (hr : D.output l - D.output k = r • (D.output i - D.output k))
    (hB : finrank F₃ (D.output i - D.output k).mulVecLin.ker ≤ 1) : False := by
  obtain ⟨hi',hc⟩ := D.plane_action.on_kernel hi hk hl hik hil hlk hr (D.fill hk)
    (mem_hull b D.hd.1) (fun hs ht => sub_eq_zero.mpr ((D.mute_d hs).trans (D.mute_d ht).symm))
  let L := (D.output i - D.output k).mulVecLin.ker
  let G := (D.output i - D.output k₀).mulVecLin
  have ha : P ≤ L.map G := by
    intro w hw
    have hu : -(D.shade k₀)⁻¹ • (a j *ᵥ w) ∈ D.source k₀ :=
      D.reference.ge (D.planeQ.smul_mem _ (D.anchor.le ⟨_,hw,rfl⟩))
    obtain ⟨v,hv,he'⟩ := hu
    change a k₀ *ᵥ v = _ at he'
    have hw' : a j *ᵥ w = D.adjustment i v := by
      rw [Flute.adjustment,D.shade_zero (D.member D.plain_rich hi),zero_smul,zero_sub,
        he',neg_smul,smul_neg,smul_inv_smul₀ (D.shade_ne D.hk),neg_neg]
    have hh := D.chord hi hv hw hw' (mem_hull b D.hd.1)
    obtain ⟨t,ht'⟩ := mem_span_singleton.mp ((D.generated D.hm.1).le (D.at_m hi hv))
    rw [Flute.shift] at ht'
    rw [eq_add_of_sub_eq ht'.symm,mulVec_add,mulVec_smul,mulVec_add,mulVec_smul,hi',
      smul_zero,zero_add,← sub_mulVec,D.mute_d hi,zero_smul,zero_sub,← neg_smul] at hh
    refine ⟨_,L.smul_mem (-trace (b d₀*Y₀))⁻¹ (hc (a k₀ *ᵥ v)),?_⟩
    rw [map_smul,show G = _ from rfl,mulVecLin_apply,hh,inv_smul_smul₀ (neg_ne_zero.mpr D.live)]
  have hh := (finrank_mono ha).trans ((Submodule.finrank_map_le _ _).trans hB)
  rw [D.plane] at hh
  exact Nat.not_succ_le_self _ hh

theorem equal_all (hX : X ∈ D.atPoint (D.lead m)) (hi : i ∈ D.gang) (hk : k ∈ D.gang) :
    D.sigma i X = D.sigma k X := by
  by_contra hd
  have hik : i ≠ k := fun he => hd (he ▸ rfl)
  obtain ⟨Y,hY,hy,hdy⟩ := equal_on_subspace _ (D.line_width D.low_m) D.test i k
  obtain ⟨l,hl,hli,hlk⟩ := D.plane_action.third i k
  obtain ⟨r,hr⟩ := D.plane_action.slope hi hk (D.fill hk) hX.1 hX.2 (sub_ne_zero.mpr hd) hY.1 hY.2 hy hdy hl
  exact D.raise hi hk hl hik hli.symm hlk hr (D.plane_action.onto hi hk hX.1 hX.2 (sub_ne_zero.mpr hd))

end Room

end

section

variable {B C : M F₃} {d₀ : I}

namespace Flute

variable (D : Flute a b c P s f m n o j k d₀ B Y)
include D

theorem low_vector (hi : i ∈ D.gang) (hv : v ∈ P) (ha : a n *ᵥ v = 0) :
    D.adjustment i v ∈ F₃ ∙ (D.lead o) := by
  have hh := D.swap.inactive_stack D.high_n hv ha (D.test i)
  rw [D.score hi] at hh
  have hs : dy (D.shift i v) (D.label m) ∈ byCols (D.source m ⊔ D.source o) :=
    dy_cols (mem_sup_left (D.at_m hi hv)) _
  exact D.vertical (D.at_q hi hv)
    ((dy_cols_iff D.cycle.label_ne).mp ((Submodule.add_mem_iff_right _ hs).mp hh))

theorem low_preimage (hi : i ∈ D.gang) (hv : v ∈ P) (hv' : v ≠ 0) (ha : a n *ᵥ v = 0) :
    ∃ r : F₃, a j *ᵥ (r • v) = D.adjustment i v := by
  obtain ⟨t,ht⟩ := mem_span_singleton.mp (D.low_vector hi hv ha)
  obtain ⟨u,_,hu⟩ := D.drop D.high_n hv hv' ha
  exact ⟨t*u,by rw [mul_smul,mulVec_smul,hu,ht]⟩

theorem low_column (hp : D.plain.Nonempty) (hv : v ∈ P) (ha : a n *ᵥ v = 0) :
    a k *ᵥ v ∈ F₃ ∙ (D.lead o) := by
  obtain ⟨i,_,hi,_⟩ := D.duo
  have hh := D.low_vector hi hv ha
  rwa [adjustment,D.shade_zero (D.member hp hi),zero_smul,zero_sub,neg_mem_iff,
    Submodule.smul_mem_iff _ (D.shade_ne D.hk)] at hh

theorem hidden_pair (hi : i ∈ D.gang) (hv : v ∈ P) (hX : X ∈ D.atPoint (D.lead m)) :
    X *ᵥ D.input i *ᵥ v = X *ᵥ a k *ᵥ v := by
  obtain ⟨t,ht⟩ := mem_span_singleton.mp ((D.generated D.hm.1).le (D.at_m hi hv))
  rw [shift] at ht
  rw [← sub_eq_zero,← mulVec_sub,← ht,mulVec_smul,
    show X *ᵥ D.lead m = 0 from hX.2,smul_zero]

end Flute

end

variable {B C Y₀ : M F₃} {d₀ k₀ : I}

namespace Room

variable (D : Room a b c P s f m n o j k₀ d₀ B Y₀)
include D

theorem dark (Y) : ∃ X ∈ D.atPoint (D.lead m), X ≠ 0 ∧ trace (X*Y) = 0 := by
  let L := D.atPoint (D.lead m)
  let F := pairing Y
  have hh := dim_map F L
  have ht := (L.map F).finrank_le
  rw [finrank_self] at ht
  have hu : 2 ≤ finrank F₃ L := D.line_width D.low_m
  obtain ⟨X,hX,hX'⟩ := nonzero_of_dim (A := L ⊓ F.ker) (by omega)
  exact ⟨X,hX.1,hX',by rw [trace_mul_comm]; exact hX.2⟩

theorem small_image (hi : i ∈ D.gang) (hk : k ∈ D.gang) (hik : i ≠ k) :
    finrank F₃ (D.output i - D.output k).mulVecLin.ker ≤ 2 := by
  have he : (D.output i - D.output k).mulVecLin.ker < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun h => D.plane_action.displaced hi hk hik (sub_eq_zero.mp ?_)
    apply Matrix.ext_of_mulVec_single
    intro l
    rw [zero_mulVec]
    exact h.ge (show (Pi.single l (1:F₃) : V F₃) ∈ (⊤ : Lines F₃) from Submodule.mem_top)
  have := finrank_lt_finrank_of_lt he
  rw [finrank_top,dimV] at this
  exact Nat.le_of_lt_succ this

theorem injective_at (hi : i ∈ D.gang) (hk : k ∈ D.gang) (hik : i ≠ k)
    (hx : (D.output i - D.output k) *ᵥ x = 0)
    (hx' : (D.output i - D.output k₀) *ᵥ x = 0) : x = 0 := by
  obtain ⟨X,hX,hX',hy⟩ := D.dark Y₀
  have hs : D.sigma i X ≠ 0 := fun h =>
    hX' (D.reduce_zero D.empty hX.1 hy (fun _ hl => (D.equal_all hX hl hi).trans h))
  let L := (D.output i - D.output k).mulVecLin.ker
  let G := (D.output i - D.output k₀).mulVecLin
  have he : P ≤ L.map G := by
    intro v hv
    refine ⟨_,L.smul_mem (D.sigma i X)⁻¹
      (D.plane_action.same_chord hi hk (D.fill hk) hX.1 hX.2 (sub_eq_zero.mpr (D.equal_all hX hi hk)) (a k₀ *ᵥ v)),?_⟩
    obtain ⟨_,_,hh⟩ := D.toFlute.response hi hv
    have hu := hh X hX.1
    rw [D.hidden_pair hi hv hX,← sub_mulVec,hy,zero_smul,sub_zero] at hu
    rw [map_smul,show G = _ from rfl,mulVecLin_apply,hu,inv_smul_smul₀ hs]
  have hh := dim_map G L
  have hn := finrank_mono he
  rw [D.plane] at hn
  have hs' : finrank F₃ L ≤ 2 := D.small_image hi hk hik
  have hb : L ⊓ G.ker = ⊥ := finrank_eq_zero.mp (by
    have hl := (Nat.add_le_add_right hn (finrank F₃ (L ⊓ G.ker : Lines F₃))).trans (hh.le.trans hs')
    exact Nat.eq_zero_of_le_zero (Nat.le_of_add_le_add_left hl))
  exact (Submodule.mem_bot _).mp (hb.le (show x ∈ L ⊓ G.ker from ⟨hx,hx'⟩))

theorem impossible : False := by
  obtain ⟨i,k,hi,hk,hik⟩ := D.duo
  obtain ⟨v,hv,hv',ha⟩ := D.cycle.inactive_vector
  obtain ⟨r,hr⟩ := D.low_preimage hi hv hv' ha
  obtain ⟨X,hX,hX',ht⟩ := D.dark (D.test i - r • Y₀)
  rw [Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,smul_eq_mul,mul_comm r] at ht
  have hs := D.chord hi hv (P.smul_mem r hv) hr hX.1
  rw [D.hidden_pair hi hv hX,← sub_mulVec,← mul_smul,← sub_smul,Flute.sigma,ht,zero_smul] at hs
  have he := D.injective_at hi hk hik
    (D.plane_action.same_chord hi hk (D.fill hk) hX.1 hX.2 (sub_eq_zero.mpr (D.equal_all hX hi hk)) (a k₀ *ᵥ v)) hs
  obtain ⟨t,ht⟩ := mem_span_singleton.mp (D.low_column D.plain_rich hv ha)
  have ht' : t ≠ 0 := by
    intro hh
    exact D.full_input D.hk.1 hv hv' (by rw [← ht,hh,zero_smul];exact zero_mem _)
  rw [← ht,mulVec_smul,smul_eq_zero_iff_right ht'] at he
  exact hX' (D.swap.cycle.nonzero hX.1 hX.2 he)

end Room

end

end Lemmata.MatmulRank23.Ternary.Splice
