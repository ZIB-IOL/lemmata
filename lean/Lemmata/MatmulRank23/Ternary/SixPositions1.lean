module

public import Lemmata.MatmulRank23.Ternary.SupportedDirections3

/-!
# Six remaining positions (1 of 4)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary.Splice

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

open Side

variable {I : Type} [Fintype I] {a b c : I → M F₃} {P Q L : Lines F₃} {X Y Z : M F₃}
    {s t u : Set I} {f x y z v w p q r g h d e : V F₃} {i j k l m n o : I}

structure Sextet (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃) : Prop
    extends FiveLeaves a b c P s where
  hf : normal P = F₃ ∙ f
  /-- The six positions persist when a pair move changes the other two lists. -/
  regular_six : ∀ {a' c' : I → M F₃} (E : FiveLeaves a' b c' P s), E.regular.ncard = 6

namespace Sextet

variable (D : Sextet a b c P s f)
include D

abbrev network (D : Sextet a b c P s f) := hull (D.joint f) D.planePart
abbrev label (D : Sextet a b c P s f) := D.flag f
abbrev host (D : Sextet a b c P s f) := hull b D.regular

theorem six : D.regular.ncard = 6 := D.regular_six D.toFiveLeaves

theorem network_le : finrank F₃ D.network ≤ 2 := by
  have hh := D.joint_width (D.hf.ge (mem_span_singleton_self f))
  rw [D.six] at hh
  change width _ _ ≤ 2
  omega

theorem host_dim : finrank F₃ D.host = 4 := D.regular_width

theorem ray_bound : (D.rays D.painted).ncard ≤ 2 :=
  (D.rays_le D.hf (Set.Subset.refl _)).trans ((width_mono _ (show D.painted ⊆ D.planePart
    from Set.inter_subset_left)).trans D.network_le)

theorem split (hL : finrank F₃ L ≤ 1) : ∃ k ∈ D.ridge, D.label k ∉ L :=
  D.split_regular D.hf D.regular_five hL

theorem tag (hi : i ∈ D.ridge) : D.label i ≠ 0 := (D.flag_live D.hf hi.1.1).mpr hi.2
theorem tag_space (hi : i ∈ s) : D.label i ∈ (hull c s).map (scan f) :=
  ⟨_,mem_hull c hi,rfl⟩

theorem ridge_size : 5 ≤ D.ridge.ncard := by
  have he : D.regular ⊆ D.ridge ∪ D.spare :=
    (Set.inter_union_sdiff _ _).ge
  have := (Set.ncard_mono he).trans (Set.ncard_union_le _ _)
  have := D.one_spare
  have := D.six
  omega

theorem plane_size : D.planePart.ncard = 12 := by
  have hh := Set.ncard_sdiff_add_ncard_of_subset (show D.planePart ⊆ s from fun _ hi => hi.1)
  change D.regular.ncard + _ = _ at hh
  rw [D.six,D.size] at hh
  omega

theorem changed (hi : i ∈ s) (hne : i ≠ k) (hb : b i ∈ F₃ ∙ b k) (t : F₃) :
    ∃ (a' c' : I → M F₃) (E : Sextet a' b c' P s f), E.regular = D.regular ∧
      a' i = a i - t • a k := by
  obtain ⟨d,hd⟩ := mem_span_singleton.mp hb
  let a' : I → M F₃ := fun j => if j = i then a i - t • a k else a j
  let c' : I → M F₃ := fun j => if j = k then c k + (t*d) • c i else c j
  have hh : Formula a' b c' := D.formula.pair_move hne hd.symm t
  have ht : active a' (byCols P) ⊆ s := by
    rintro o ⟨Y,hy,he⟩
    by_cases h : o = i
    · rw [h];exact hi
    exact D.active_eq.le ⟨Y,hy,by simpa only [seen,Set.mem_ofPred,a',ite_eq_right h] using he⟩
  have F : Frame a' b c' P s := ⟨hh,D.length,D.plane,Set.eq_of_subset_of_ncard_le ht
    (D.size.le.trans (hh.block_support D.length D.plane (Set.Subset.refl _))),D.size⟩
  let E : Sextet a' b c' P s f := ⟨always_five F,D.hf,D.regular_six⟩
  refine ⟨_,_,E,?_,by simp [a']⟩
  have ha (l) (hl : l ≠ i) : l ∈ E.regular ↔ l ∈ D.regular := by
    change l ∈ s \ linearPart a' P s ↔ _
    simp only [Set.mem_sdiff,linearPart,Set.mem_ofPred,a',ite_eq_right hl]
  by_cases hu : i ∈ E.regular
  · symm
    exact Set.eq_of_subset_of_ncard_le (fun l hl => by
      by_cases h : l = i
      · exact h.symm ▸ hu
      exact (ha _ h).mpr hl) (by rw [D.six,E.six])
  exact Set.eq_of_subset_of_ncard_le
    (fun l hl => (ha l (fun h => hu (h ▸ hl))).mp hl) (by rw [D.six,E.six])

theorem combined (hi : i ∈ D.regular) (hne : i ≠ k)
    (hb : b i ∈ F₃ ∙ b k) (t : F₃) (hv : v ∈ P) (hv0 : v ≠ 0) :
    a i *ᵥ v ≠ t • a k *ᵥ v := by
  obtain ⟨a',c',E,he,h⟩ := D.changed hi.1 hne hb t
  exact fun hh => E.point_nonzero (he.ge hi) hv hv0
    (by rw [h,sub_mulVec,smul_mulVec,hh,sub_self])

theorem changed_line (hi : i ∈ D.planePart) (hk : k ∈ D.regular)
    (hb : b i ∈ F₃ ∙ b k) {t : F₃} (ht : t ≠ 0) (hv : v ∈ P) (hv0 : v ≠ 0)
    (he : a i *ᵥ v = 0) (hw : w ∈ P) : a i *ᵥ w - t • a k *ᵥ w ∈ F₃ ∙ a k *ᵥ v := by
  obtain ⟨a',c',E,hr,h⟩ := D.changed (k := k) hi.1 (fun h => hk.2 (h ▸ hi)) hb t
  have hi' : i ∈ E.planePart := by_contra (fun hn => (hr.le (show i ∈ E.regular from ⟨hi.1,hn⟩)).2 hi)
  have hy : a k *ᵥ v ∈ E.source i := by
    have hh : a' i *ᵥ v ∈ E.source i := ⟨_,hv,rfl⟩
    rw [h,sub_mulVec,smul_mulVec,he,zero_sub] at hh
    exact ((E.source i).smul_mem_iff ht).mp (neg_mem_iff.mp hh)
  have hh : a' i *ᵥ w ∈ E.source i := ⟨_,hw,rfl⟩
  rw [h,sub_mulVec,smul_mulVec] at hh
  exact Twin.line_of_mem (E.one_source hi').le hy (D.point_nonzero hk hv hv0) hh

theorem no_partner (hi : i ∈ D.planePart) (hk : k ∈ D.regular) :
    b i ∉ F₃ ∙ b k := by
  intro hb
  obtain ⟨v,hv,hv0,he⟩ := D.zero_on hi
  have hh : D.source k ≤ F₃ ∙ a k *ᵥ v := by
    rintro _ ⟨w,hw,rfl⟩
    have h1 := D.changed_line hi hk hb one_ne_zero hv hv0 he hw
    have h2 := D.changed_line hi hk hb (neg_ne_zero.mpr one_ne_zero) hv hv0 he hw
    have hs := sub_mem h2 h1
    rw [neg_smul,one_smul,sub_neg_eq_add,sub_sub_eq_add_sub,add_assoc,add_sub_cancel_left] at hs
    exact ((F₃ ∙ a k *ᵥ v).smul_mem_iff (show (2 : F₃) ≠ 0 by decide)).mp
      (by rw [two_smul];exact hs)
  exact Nat.not_succ_le_self _ (D.source_dim hk |>.ge.trans ((finrank_mono hh).trans (Twin.one _ _)))

theorem limited (hi : D.mark i) (hn : n ∈ D.painted)
    (he : D.source n = D.source i) : D.label n ∈ F₃ ∙ D.label i :=
  D.same_color D.hf hi hi.1 hn rfl he

theorem two_only (hi : i ∈ D.painted) (hn : n ∈ D.painted)
    (he : D.source n ≠ D.source i) (ho : o ∈ D.painted) :
    D.source o = D.source i ∨ D.source o = D.source n := by
  by_contra! h
  have hh := Set.ncard_mono (show ({D.source o,D.source n,D.source i} : Set (Lines F₃)) ⊆
      D.rays D.painted from Set.insert_subset ⟨_,ho,rfl⟩ (Set.insert_subset ⟨_,hn,rfl⟩
      (Set.singleton_subset_iff.mpr ⟨_,hi,rfl⟩)))
  rw [Set.ncard_insert_of_notMem (by simp [h.1,h.2]),Set.ncard_pair he] at hh
  exact Nat.not_succ_le_self _ (hh.trans D.ray_bound)

theorem net_span (hi : i ∈ D.painted) (hn : n ∈ D.painted)
    (he : D.source n ≠ D.source i) :
    D.network = F₃ ∙ D.joint f i ⊔ F₃ ∙ D.joint f n := by
  have hh : Apart F₃ (D.joint f i) (D.joint f n) := by
    refine ⟨dy_ne (D.point hi.1.1).2 ((D.flag_live D.hf hi.1.1).mpr hi.2),?_⟩
    rw [show F₃ ∙ D.joint f i = hull (D.joint f) {i} from by simp [hull]]
    refine D.distinct D.hf hn (Set.singleton_subset_iff.mpr hi.1) ?_
    rintro ⟨l,hl,hl'⟩
    exact he (hl'.symm.trans (congrArg _ (show l = i from hl)))
  exact (Submodule.eq_of_le_of_finrank_le
    (sup_le ((span_singleton_le_iff_mem _ _).mpr (mem_hull (D.joint f) hi.1))
      ((span_singleton_le_iff_mem _ _).mpr (mem_hull (D.joint f) hn.1)))
    (D.network_le.trans hh.dim.ge)).symm

theorem same_axis (hi : D.mark i) (hn : n ∈ D.painted) (ho : o ∈ D.painted)
    (he : D.source o = D.source n) : D.label o ∈ F₃ ∙ D.label n := by
  by_cases h : D.source n = D.source i
  · exact D.same_color D.hf hi hn ho h (he.trans h)
  have hh : D.lead o ∉ F₃ ∙ D.lead i := by
    intro ht
    apply h
    apply Submodule.eq_of_le_of_finrank_le
    · rw [← he,D.generated ho.1,D.generated hi.1.1,span_singleton_le_iff_mem];exact ht
    rw [D.one_source hi.1.1,D.one_source hn.1]
  rw [← normal_normal (F₃ ∙ D.lead i),normal_mem] at hh
  push Not at hh
  obtain ⟨x,hx,hx'⟩ := hh
  have hl : D.network ≤ (F₃ ∙ D.label n).comap (scan x) := by
    rw [D.net_span hi.1 hn h,sup_le_iff,span_singleton_le_iff_mem,span_singleton_le_iff_mem,
      Submodule.mem_comap,Submodule.mem_comap,FiveLeaves.joint,FiveLeaves.joint,scan_value,scan_value,
      normal_mem.mp hx _ (mem_span_singleton_self _),zero_smul]
    exact ⟨zero_mem _,smul_mem _ _ (mem_span_singleton_self _)⟩
  have hu := Submodule.mem_comap.mp (hl (mem_hull (D.joint f) ho.1))
  rw [FiveLeaves.joint,scan_value] at hu
  exact ((F₃ ∙ D.label n).smul_mem_iff (by rwa [dotProduct_comm])).mp hu

theorem uniform_axis (hn : n ∈ D.painted) (ho : o ∈ D.painted) (he : D.source o = D.source n) :
    D.label o ∈ F₃ ∙ D.label n := by
  obtain ⟨i,hi,hu,hh⟩ := D.marked
  exact D.same_axis ⟨⟨hi,hu⟩,hh⟩ hn ho he

abbrev stack (D : Sextet a b c P s f) := D.labelSum f

theorem stack_eq (v : V F₃) (Y : M F₃) : D.stack v Y =
    ∑ i ∈ D.regular.toFinset, trace (b i*Y) • D.transit f i v := rfl

theorem sum_net (hv : v ∈ P) (Y : M F₃) (ht : t ⊆ D.planePart)
    (he : ∀ i ∈ D.planePart, i ∉ t → D.transit f i v = 0) :
    D.stack v Y ∈ hull (D.joint f) t :=
  D.sum_labels D.hf hv Y ht he

theorem closed (hv : v ∈ P) (Y : M F₃) : D.stack v Y ∈ D.network :=
  D.sum_net hv Y (Set.Subset.refl _) (fun _ hi he => (he hi).elim)

theorem stack_source (hy : Y ∈ perp (hull b D.spare))
    (h : ∀ i ∈ D.ridge, a i *ᵥ v ∈ L) : D.stack v Y ∈ byCols L := by
  rw [stack_eq]
  refine sum_mem fun i hi => ?_
  have hi' := Set.mem_toFinset.mp hi
  by_cases hk : i ∈ labels c P s
  · exact smul_mem _ _ (dy_cols (h _ ⟨hi',hk⟩) _)
  rw [mem_perp_hull.mp hy _ ⟨hi',hk⟩,zero_smul]
  exact zero_mem _

theorem flag_dead (hi : i ∈ D.planePart) (hi' : i ∉ D.painted) : D.flag f i = 0 :=
  by_contra (fun h => hi' ⟨hi,(D.flag_live D.hf hi.1).mp h⟩)

theorem one_axis (hm : D.mark m) (h : ∀ i ∈ D.painted, D.source i = D.source m) :
    D.network ≤ F₃ ∙ D.joint f m := by
  refine hull_le.mpr fun i hi => ?_
  by_cases hh : i ∈ D.painted
  · obtain ⟨r,hr⟩ := mem_span_singleton.mp
      ((D.generated hm.1.1).le ((h _ hh).le (D.point hi.1).1))
    obtain ⟨t,ht⟩ := mem_span_singleton.mp (D.limited hm hh (h _ hh))
    change dy (D.lead i) (D.label i) ∈ F₃ ∙ D.joint f m
    rw [← hr,← ht,dy,smul_vecMulVec,vecMulVec_smul]
    exact smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self _))
  unfold FiveLeaves.joint dy
  rw [D.flag_dead hi hh,vecMulVec_zero]
  exact zero_mem _

theorem net_point (hm : D.mark m) (hX : X ∈ D.network) (hx : X ∈ byCols (D.source m)) :
    X ∈ F₃ ∙ D.joint f m := by
  by_cases h : ∀ i ∈ D.painted, D.source i = D.source m
  · exact D.one_axis hm h hX
  push Not at h
  obtain ⟨i,hi,hu⟩ := h
  rw [D.net_span hm.1 hi hu] at hX
  obtain ⟨Y,hY,Z,hZ,rfl⟩ := Submodule.mem_sup.mp hX
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hZ
  have hh : Y ∈ byCols (D.source m) :=
    (span_singleton_le_iff_mem _ _).mpr (show D.joint f m ∈ byCols (D.source m) from
      dy_cols (D.point hm.1.1.1).1 _) hY
  by_cases hr : r = 0
  · rwa [hr,zero_smul,add_zero]
  have hz := ((byCols (D.source m)).smul_mem_iff hr).mp
    ((Submodule.add_mem_iff_right _ hh).mp hx)
  have he := (dy_cols_iff ((D.flag_live D.hf hi.1.1).mpr hi.2)).mp hz
  exact (hu (Submodule.eq_of_le_of_finrank_le
    (by rw [D.generated hi.1,span_singleton_le_iff_mem];exact he)
    (by rw [D.one_source hi.1,D.one_source hm.1.1]))).elim

theorem blind (hm : D.mark m) (hv : v ∈ P) (hv0 : v ≠ 0)
    (h : ∀ i ∈ D.ridge, a i *ᵥ v ∈ D.source m)
    (hX : X ∈ D.host) (hx : X *ᵥ D.lead m = 0) : X ∈ hull b D.spare := by
  obtain ⟨F,hF⟩ := D.interpolate D.hf hX
  rw [← perp_perp (hull b D.spare),mem_perp]
  intro Y hY
  obtain ⟨t,ht⟩ := mem_span_singleton.mp
    (D.net_point hm (D.closed hv Y) (D.stack_source hY h))
  have hs : F (D.stack v Y) = 0 := by
    rw [← ht,map_smul,hF _ hm.1.1,FiveLeaves.response,hx,mulVec_zero,smul_zero]
  have hu := D.aligned_sum D.hf hv hF Y
  rw [D.stack_eq] at hs
  simp only [smul_sub,sum_sub_distrib,← map_smul F,← map_sum F,hs,sub_zero] at hu
  apply (smul_eq_zero_iff_left hv0).mp
  rw [← hu]
  refine sum_eq_zero fun i hi => ?_
  have hi' := Set.mem_toFinset.mp hi
  by_cases hl : i ∈ labels c P s
  · obtain ⟨r,hr⟩ := mem_span_singleton.mp ((D.generated hm.1.1).le (h i ⟨hi',hl⟩))
    rw [← hr,mulVec_smul,hx,smul_zero,mulVec_zero,smul_zero]
  rw [mem_perp_hull.mp hY _ ⟨hi',hl⟩,zero_smul]

theorem sight (hm : D.mark m) (hv : v ∈ P) (hv0 : v ≠ 0) :
    ∃ i ∈ D.ridge, a i *ᵥ v ∉ D.source m := by
  by_contra! h
  have hh : D.atPoint (D.lead m) ≤ hull b D.spare :=
    fun _ hX => D.blind hm hv hv0 h hX.1 hX.2
  exact Nat.not_succ_le_self _ ((D.two_hidden hm).trans ((finrank_mono hh).trans
    ((width_le _ _).trans D.one_spare)))

abbrev Pulse (D : Sextet a b c P s f) := P →ₗ[F₃] (M F₃ ⧸ D.network)
abbrev pulse (D : Sextet a b c P s f) (i : I) : D.Pulse :=
  D.network.mkQ.comp ((rowFan (D.label i)).comp ((a i).mulVecLin.domRestrict P))
abbrev weave (D : Sextet a b c P s f) :=
  Fintype.linearCombination F₃ (fun i : D.regular => D.pulse i)
abbrev fabric (D : Sextet a b c P s f) := D.weave.range

theorem pulse_eval (i : I) (v : P) :
    D.pulse i v = D.network.mkQ (dy (a i *ᵥ v.val) (D.label i)) := by
  rw [pulse,LinearMap.comp_apply,LinearMap.comp_apply,rowFan_apply]
  rfl

theorem pulse_in (hi : i ∈ D.regular) : D.pulse i ∈ D.fabric := by
  let l : D.regular := ⟨i,hi⟩
  refine ⟨Pi.single l 1,?_⟩
  simp [weave,l]

theorem weave_words : (words b D.regular).range ≤ D.weave.ker := by
  rintro _ ⟨Y,rfl⟩
  rw [LinearMap.mem_ker]
  apply LinearMap.ext
  intro v
  have he := (Submodule.Quotient.mk_eq_zero D.network).mpr (D.closed v.property Y)
  rw [D.stack_eq,sum_subtype (p := (· ∈ D.regular)) _ (fun i => Set.mem_toFinset)
    (fun i => trace (b i*Y) • D.transit f i v.val)] at he
  rw [weave,Fintype.linearCombination_apply,LinearMap.sum_apply]
  simp only [LinearMap.smul_apply,pulse_eval,← map_smul D.network.mkQ,← map_sum D.network.mkQ]
  exact he

theorem weave_dim : finrank F₃ D.fabric + finrank F₃ D.weave.ker = 6 := by
  rw [fabric,LinearMap.finrank_range_add_finrank_ker,finrank_fintype_fun_eq_card,
    Set.fintypeCard_eq_ncard,D.six]

theorem fabric_small : finrank F₃ D.fabric ≤ 2 := by
  have he := finrank_mono D.weave_words
  rw [words,read_rank,D.regular_width] at he
  have := D.weave_dim
  omega

theorem free_weave (h : 2 ≤ finrank F₃ D.fabric) :
    (words b D.regular).range = D.weave.ker := by
  refine Submodule.eq_of_le_of_finrank_le D.weave_words ?_
  rw [words,read_rank,D.regular_width]
  have := D.weave_dim
  omega

theorem pulse_eq {d : F₃} (he : D.pulse i = d • D.pulse k) (hv : v ∈ P) :
    dy (a i *ᵥ v) (D.label i) - d • dy (a k *ᵥ v) (D.label k) ∈ D.network := by
  have hh := DFunLike.congr_fun he (⟨v,hv⟩ : P)
  rw [LinearMap.smul_apply,pulse_eval,pulse_eval] at hh
  exact (Submodule.Quotient.mk_eq_zero D.network).mp (by
    rw [← Submodule.mkQ_apply,map_sub,map_smul,sub_eq_zero];exact hh)

omit D in
theorem dual {p q : V F₃} (h : q ∉ F₃ ∙ p) : ∃ y, p ⬝ᵥ y = 0 ∧ q ⬝ᵥ y ≠ 0 := by
  rw [← normal_normal (F₃ ∙ p),normal_mem] at h
  push Not at h
  obtain ⟨y,hy,hy'⟩ := h
  exact ⟨y,by rw [dotProduct_comm];exact normal_mem.mp hy _ (mem_span_singleton_self _),hy'⟩

theorem pulse_zero (_hi : i ∈ D.ridge) (he : D.pulse i = 0)
    (hy : D.label i ⬝ᵥ y ≠ 0) : D.source i ≤ D.network.map (BasisCase.pick y) := by
  rintro _ ⟨v,hv,rfl⟩
  have hh : dy (a i *ᵥ v) (D.label i) ∈ D.network :=
    (Submodule.Quotient.mk_eq_zero D.network).mp (by
      rw [← Submodule.mkQ_apply,← D.pulse_eval i (⟨v,hv⟩ : P),he,LinearMap.zero_apply])
  apply ((D.network.map (BasisCase.pick y)).smul_mem_iff hy).mp
  exact ⟨_,hh,(dy_project _ _ _)⟩

theorem project_full (hi : i ∈ D.ridge) (_hk : k ∈ D.ridge)
    (he : D.pulse i ∈ F₃ ∙ D.pulse k) (hy : D.label i ⬝ᵥ y ≠ 0)
    (hy' : D.label k ⬝ᵥ y = 0) : D.source i = D.network.map (BasisCase.pick y) := by
  obtain ⟨d,hd⟩ := mem_span_singleton.mp he
  apply Submodule.eq_of_le_of_finrank_le _
    ((Submodule.finrank_map_le _ _).trans (D.network_le.trans (D.source_dim hi.1).ge))
  rintro _ ⟨v,hv,rfl⟩
  have hs := D.pulse_eq hd.symm hv
  apply ((D.network.map (BasisCase.pick y)).smul_mem_iff hy).mp
  refine ⟨_,hs,?_⟩
  rw [map_sub,map_smul]
  change dy _ _ *ᵥ y - d • dy _ _ *ᵥ y = _ • a i *ᵥ v
  rw [dy_project,dy_project,hy',zero_smul,smul_zero,sub_zero]

end Sextet

structure SplitSix (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃) (m n : I) : Prop
    extends Sextet a b c P s f where
  hm : toSextet.toFiveLeaves.mark m
  hn : n ∈ toSextet.toFiveLeaves.painted
  cross : toSextet.label n ∉ F₃ ∙ toSextet.label m

namespace SplitSix

variable (D : SplitSix a b c P s f m n)

include D in
theorem apart : D.source n ≠ D.source m := fun h => D.cross (D.limited D.hm D.hn h)

include D

theorem net : D.network = F₃ ∙ D.joint f m ⊔ F₃ ∙ D.joint f n :=
  D.net_span D.hm.1 D.hn D.apart

theorem limit (hy : D.label n ⬝ᵥ y = 0) : D.network.map (BasisCase.pick y) ≤ D.source m := by
  rw [map_le_iff_le_comap,D.net,sup_le_iff,span_singleton_le_iff_mem,
    span_singleton_le_iff_mem,Submodule.mem_comap,Submodule.mem_comap]
  change dy _ _ *ᵥ y ∈ _ ∧ dy _ _ *ᵥ y ∈ _
  rw [dy_project,dy_project,hy,zero_smul]
  exact ⟨smul_mem _ _ (D.point D.hm.1.1.1).1,zero_mem _⟩

theorem pulse_live (hi : i ∈ D.ridge) : D.pulse i ≠ 0 := by
  intro he
  obtain ⟨y,hy⟩ := dual_vector (D.tag hi)
  have h (k) (hk : k ∈ D.painted) : D.label k ∈ F₃ ∙ D.label i := by
    by_contra ht
    obtain ⟨z,hz,hz'⟩ := Sextet.dual ht
    have hu : D.network ≤ (BasisCase.pick z).ker := by
      have hl : (D.source i).map (rowFan (D.label i)) ≤ D.network := by
        rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
        rw [rowFan_apply,mulVecLin_apply]
        exact (Submodule.Quotient.mk_eq_zero D.network).mp (by
          rw [← Submodule.mkQ_apply,← D.pulse_eval i (⟨v,hv⟩ : P),he,LinearMap.zero_apply])
      have hu : Function.Injective (rowFan (D.label i)) := by
        intro u v hh
        simpa [rowFan_apply,dy_project,hy] using congrArg (fun X => X *ᵥ y) hh
      rw [← Submodule.eq_of_le_of_finrank_le hl
        (by rw [dim_inj _ _ hu,D.source_dim hi.1];exact D.network_le)]
      rintro _ ⟨v,hv,rfl⟩
      rw [rowFan_apply]
      change dy _ _ *ᵥ z = 0
      rw [dy_project,hz,zero_smul]
    have hu' : dy (D.lead k) (D.label k) *ᵥ z = 0 := hu (mem_hull (D.joint f) hk.1)
    rw [dy_project] at hu'
    exact smul_ne_zero hz' (D.point hk.1.1).2 hu'
  exact D.cross (Twin.line_of_mem (Twin.one _ (D.label i)) (h _ D.hm.1)
    ((D.flag_live D.hf D.hm.1.1.1).mpr D.hm.1.2) (h _ D.hn))

theorem loaded (hi : i ∈ D.ridge) (h : finrank F₃ D.fabric ≤ 1) :
    D.label i ∉ F₃ ∙ D.label n := by
  obtain ⟨k,hk,hk'⟩ := D.split (Twin.one _ (D.label n))
  obtain ⟨y,hy,hy'⟩ := Sextet.dual hk'
  have hu : ¬ D.source k ≤ D.source m := fun e => Nat.not_succ_le_self _
    ((D.source_dim hk.1).ge.trans ((finrank_mono e).trans (D.one_source D.hm.1.1).le))
  intro hh
  obtain ⟨d,hd⟩ := mem_span_singleton.mp hh
  have he : D.label i ⬝ᵥ y = 0 := by rw [← hd,smul_dotProduct,hy,smul_zero]
  have hi' := D.pulse_live hi
  exact hu ((D.project_full hk hi (Twin.line_of_mem h (D.pulse_in hi.1)
    hi' (D.pulse_in hk.1)) hy' he).le.trans (D.limit hy))

theorem carry (hi : i ∈ D.ridge) (hk : k ∈ D.ridge)
    (he : D.pulse i ∈ F₃ ∙ D.pulse k) (ht : D.label i ∉ F₃ ∙ D.label k) :
    D.source m ≤ D.source i ∧ D.source n ≤ D.source i := by
  obtain ⟨y,hy,hy'⟩ := Sextet.dual ht
  have hh := D.project_full hi hk he hy' hy
  have hu (l) (hl : l ∈ D.painted) : D.label l ⬝ᵥ y ≠ 0 := by
    intro h
    have hu := dim_map (BasisCase.pick y) D.network
    rw [← hh,D.source_dim hi.1] at hu
    have hv : D.network ⊓ (BasisCase.pick y).ker = ⊥ :=
      Submodule.finrank_eq_zero.mp (by have := D.network_le;omega)
    have hz : D.joint f l = 0 := (Submodule.mem_bot _).mp (hv.le
      ⟨mem_hull (D.joint f) hl.1,
        show dy (D.lead l) (D.label l) *ᵥ y = 0 by rw [dy_project,h,zero_smul]⟩)
    exact dy_ne (D.point hl.1.1).2 ((D.flag_live D.hf hl.1.1).mpr hl.2) hz
  have hv (l) (hl : l ∈ D.painted) : D.source l ≤ D.source i := by
    rw [D.generated hl.1,span_singleton_le_iff_mem,hh]
    exact ((D.network.map (BasisCase.pick y)).smul_mem_iff (hu l hl)).mp
      ⟨_,mem_hull (D.joint f) hl.1,dy_project _ _ _⟩
  exact ⟨hv _ D.hm.1,hv _ D.hn⟩

theorem narrow (_hi : i ∈ D.ridge) (_hk : k ∈ D.ridge)
    (he : D.pulse i ∈ F₃ ∙ D.pulse k) (hu : D.label i ∉ F₃ ∙ D.label n)
    (hv : v ∈ P) (hh : a k *ᵥ v ∈ D.source m) : a i *ᵥ v ∈ D.source m := by
  obtain ⟨y,hy,hy'⟩ := Sextet.dual hu
  obtain ⟨d,hd⟩ := mem_span_singleton.mp he
  have ht := D.limit hy (show (dy (a i *ᵥ v) (D.label i) - d • dy (a k *ᵥ v) (D.label k)) *ᵥ y ∈
      D.network.map (BasisCase.pick y) from ⟨_,D.pulse_eq hd.symm hv,rfl⟩)
  rw [sub_mulVec,smul_mulVec,dy_project,dy_project] at ht
  exact ((D.source m).smul_mem_iff hy').mp
    ((Submodule.sub_mem_iff_left _ (smul_mem _ _ (smul_mem _ _ hh))).mp ht)

theorem fabric_dim : finrank F₃ D.fabric = 2 := by
  apply le_antisymm D.fabric_small
  by_contra! h
  have hs := Nat.le_of_lt_succ h
  obtain ⟨k,hk,hk'⟩ := D.split (Twin.one _ (D.label n))
  obtain ⟨l,hl,hl'⟩ := D.split (Twin.one _ (D.label k))
  have he (i) (hi : i ∈ D.ridge) : D.pulse i ∈ F₃ ∙ D.pulse l :=
    Twin.line_of_mem hs (D.pulse_in hl.1) (D.pulse_live hl) (D.pulse_in hi.1)
  obtain ⟨v,hv,ht⟩ := (D.carry hl hk
    (Twin.line_of_mem hs (D.pulse_in hk.1) (D.pulse_live hk) (D.pulse_in hl.1)) hl').1
    (D.point D.hm.1.1.1).1
  have hv0 : v ≠ 0 := fun h => (D.point D.hm.1.1.1).2 (by rw [← ht,h,map_zero])
  obtain ⟨i,hi,hu⟩ := D.sight D.hm hv hv0
  exact hu (D.narrow hi hl (he i hi) (D.loaded hi hs) hv
    (show a l *ᵥ v ∈ D.source m by rw [← mulVecLin_apply,ht];exact (D.point D.hm.1.1.1).1))

end SplitSix

namespace Sextet

variable (D : Sextet a b c P s f)
include D

theorem one_read (ht : t ⊆ s) (hr : readWidth a (byCols P) t ≤ 1) : t.ncard ≤ 2 := by
  let S := byCols P ⊓ perp (hull a t)
  have he : finrank F₃ S ≥ 5 := by
    have hh := read_sum a (byCols P) t
    rw [cols_dim,D.plane] at hh
    unfold S
    omega
  have hh : active a S ⊆ s \ t := fun _ h => ⟨D.active_eq.le (active_mono _ inf_le_left h),
    perp_scope _ _ (active_mono _ inf_le_right h)⟩
  have := D.formula.panel_five D.length D.plane (S := S) inf_le_left he hh
  have := Set.ncard_sdiff_add_ncard_of_subset ht
  have := D.size
  omega

theorem read_label (i : I) (y : V F₃) : trace (c i * dy y f) = D.label i ⬝ᵥ y := by
  rw [dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,dotProduct_mulVec]

theorem picked_label (y : V F₃) : dy y f ∈ perp (byCols P) := by
  rw [perp_cols,D.hf]
  exact dy_rows (mem_span_singleton_self _) _

theorem tag_read (hi : i ∈ s) (h : i ∈ seen c (dy y f)) : i ∈ labels c P s :=
  (D.flag_live D.hf hi).mp fun he =>
    h (by rw [D.read_label,label,he,zero_dotProduct])

end Sextet

structure Chorus (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f y : V F₃) : Prop
    extends Sextet a b c P s f where
  mute : ∀ i ∈ toSextet.toFiveLeaves.painted, toSextet.label i ⬝ᵥ y = 0
  present : (s ∩ seen c (dy y f)).Nonempty

namespace Chorus

variable (D : Chorus a b c P s f y)
include D

abbrev focus (_D : Chorus a b c P s f y) := s ∩ seen c (dy y f)

theorem inside (hi : i ∈ D.focus) : i ∈ D.ridge := by
  have hh := D.tag_read hi.1 hi.2
  exact ⟨⟨hi.1,fun h => hi.2 ((D.read_label _ _).trans (D.mute _ ⟨h,hh⟩))⟩,hh⟩

theorem sub : D.focus ⊆ D.regular := fun _ hi => (D.inside hi).1

theorem enough : 4 ≤ D.focus.ncard :=
  D.label_min D.eight (D.picked_label y) rfl D.present

theorem count : width b D.focus + 2 = D.focus.ncard ∧ readWidth a (byCols P) D.focus = 2 := by
  have hh := D.projected (D.picked_label y) (show s ∩ seen c (dy y f) = D.focus from rfl)
  have hl := D.two_reads (show D.focus ⊆ s from Set.inter_subset_left) D.enough
  have hu := (width_mono b (show D.regular ⊆ D.focus ∪ (D.regular \ D.focus) from by
    intro i hi
    by_cases h : i ∈ D.focus
    · exact Or.inl h
    exact Or.inr ⟨hi,h⟩)).trans (width_union _ _ _)
  have := width_le b (D.regular \ D.focus)
  have := Set.ncard_sdiff_add_ncard_of_subset D.sub
  have := D.regular_width
  have := D.six
  omega

theorem loud (hi : i ∈ D.focus) : D.label i ⬝ᵥ y ≠ 0 :=
  fun h => hi.2 ((D.read_label _ _).trans h)

theorem concealed (hX : X ∈ D.network) : X *ᵥ y = 0 := by
  have hh : D.network ≤ (BasisCase.pick y).ker := by
    refine hull_le.mpr fun i hi => ?_
    change dy (D.lead i) (D.label i) *ᵥ y = 0
    rw [dy_project]
    by_cases h : i ∈ D.painted
    · rw [D.mute _ h,zero_smul]
    rw [Sextet.label,D.flag_dead hi h,zero_dotProduct,zero_smul]
  exact hh hX

theorem read (hi : i ∈ D.focus) (_hk : k ∈ D.focus)
    (he : D.pulse i ∈ F₃ ∙ D.pulse k) :
    ∃ d : F₃, ∀ v ∈ P, d • a k *ᵥ v = a i *ᵥ v := by
  obtain ⟨d,hd⟩ := mem_span_singleton.mp he
  refine ⟨(D.label i ⬝ᵥ y)⁻¹ * d * (D.label k ⬝ᵥ y),fun v hv => ?_⟩
  have hh := D.concealed (D.pulse_eq hd.symm hv)
  rw [sub_mulVec,smul_mulVec,dy_project,dy_project,sub_eq_zero] at hh
  rw [mul_smul,mul_smul,← hh,inv_smul_smul₀ (D.loud hi)]

theorem pulse_live (hi : i ∈ D.focus) : D.pulse i ≠ 0 := by
  intro h
  have hh := D.pulse_zero (D.inside hi) h (D.loud hi)
  obtain ⟨v,hv,hv0⟩ := nonzero_of_dim (A := P) (by rw [D.plane];decide)
  obtain ⟨X,hX,hx⟩ := hh (show a i *ᵥ v ∈ D.source i from ⟨_,hv,rfl⟩)
  exact D.point_nonzero (D.sub hi) hv hv0 (hx.symm.trans (D.concealed hX))

theorem fabric_dim : finrank F₃ D.fabric = 2 := by
  apply le_antisymm D.fabric_small
  by_contra! h
  obtain ⟨k,hk⟩ := D.present
  have he : oneForm a P D.focus := ⟨a k,fun i hi =>
    D.read hi hk (Twin.line_of_mem (Nat.le_of_lt_succ h) (D.pulse_in (D.sub hk))
      (D.pulse_live hk) (D.pulse_in (D.sub hi)))⟩
  exact Nat.not_succ_le_self _ (D.count.2.ge.trans (Edge.one_read_of_one_form he))

end Chorus

namespace Sextet

variable (D : Sextet a b c P s f)
include D

theorem pulse_surprise (h : finrank F₃ D.fabric = 2)
    (hi : i ∈ D.regular) (hk : k ∈ D.regular) (hl : l ∈ D.regular)
    {r t : F₃} (he : D.pulse l = r • D.pulse i + t • D.pulse k) :
    ∃ Y, ∀ j ∈ D.regular, trace (b j * Y) =
      (if j = l then (1 : F₃) else 0) - (if j = i then r else 0) -
        (if j = k then t else 0) := by
  let G (j : I) (hj : j ∈ D.regular) (d : F₃) : D.regular → F₃ :=
    Pi.single (⟨j,hj⟩ : D.regular) d
  let w := G l hl 1 - G i hi r - G k hk t
  have hh : w ∈ D.weave.ker := by
    rw [LinearMap.mem_ker,show w = _ from rfl,map_sub,map_sub]
    simp [weave,G,he,add_sub_cancel_left]
  obtain ⟨Y,hY⟩ := (D.free_weave h.ge).ge hh
  refine ⟨Y,fun j hj => ?_⟩
  have hu := congrFun hY (⟨j,hj⟩ : D.regular)
  have he (k) (hk : k ∈ D.regular) (d : F₃) :
      G k hk d ⟨j,hj⟩ = if j = k then d else 0 := by
    by_cases h : j = k
    · subst k;simp [G]
    unfold G
    rw [Pi.single_eq_of_ne (show (⟨j,hj⟩ : D.regular) ≠ ⟨k,hk⟩ from
        fun he => h (congrArg Subtype.val he)),ite_eq_right h]
  unfold w at hu
  rw [Pi.sub_apply,Pi.sub_apply,he _ hl,he _ hi,he _ hk] at hu
  exact hu

theorem pulse_pair (h : finrank F₃ D.fabric = 2)
    (hi : i ∈ D.regular) (hk : k ∈ D.regular) {r : F₃} (he : D.pulse i = r • D.pulse k) :
    ∃ Y, ∀ j ∈ D.regular, trace (b j * Y) =
      (if j = i then (1 : F₃) else 0) - (if j = k then r else 0) := by
  obtain ⟨Y,hY⟩ := D.pulse_surprise h hk hk hi (r := r) (t := 0)
    (by rw [zero_smul,add_zero,he])
  exact ⟨Y,fun j hj => by simpa using hY j hj⟩

theorem three_vanish (hi : i ∈ D.regular) (hk : k ∈ D.regular)
    (hl : l ∈ D.regular) {r t : F₃}
    (hY : ∀ j ∈ D.regular, trace (b j * Y) =
      (if j = l then (1 : F₃) else 0) - (if j = i then r else 0) -
        (if j = k then t else 0))
    {E : Type} [AddCommGroup E] [Module F₃ E] (T : I → E) :
    ∑ j ∈ D.regular.toFinset, trace (b j*Y) • T j = T l - r • T i - t • T k := by
  rw [sum_congr rfl (fun j hj => congrArg (· • T j) (hY _ (Set.mem_toFinset.mp hj)))]
  simp only [sub_smul,sum_sub_distrib,ite_smul,one_smul,zero_smul,sum_ite_eq',
    Set.mem_toFinset,hi,hk,hl,ite_true]

end Sextet

namespace Chorus

variable (D : Chorus a b c P s f y)
include D

theorem solo (hi : i ∈ D.regular) (hi' : i ∉ D.focus) :
    ∃ Y, trace (b i * Y) ≠ 0 ∧ ∀ l ∈ D.regular, l ≠ i → trace (b l*Y) = 0 := by
  let t := D.regular \ {i}
  have ht : D.focus ⊆ t := fun j hj => ⟨D.sub hj,fun h => hi' ((show j = i from h) ▸ hj)⟩
  have he : width b t ≤ 3 := by
    have hu := (width_mono b (show t ⊆ D.focus ∪ (t \ D.focus) from by
      intro i hi
      by_cases h : i ∈ D.focus
      · exact Or.inl h
      exact Or.inr ⟨hi,h⟩)).trans (width_union _ _ _)
    have := width_le b (t \ D.focus)
    have := Set.ncard_sdiff_add_ncard_of_subset ht
    have := D.count.1
    have hh : t.ncard = 5 := by rw [show t = _ from rfl,Set.ncard_sdiff_singleton_of_mem hi,D.six]
    omega
  have hh : b i ∉ hull b t := by
    intro h
    have hu : D.host ≤ hull b t := by
      refine hull_le.mpr fun l hl => ?_
      by_cases hh : l = i
      · rwa [hh]
      exact mem_hull b ⟨hl,hh⟩
    exact Nat.not_succ_le_self _ (D.host_dim.ge.trans ((finrank_mono hu).trans he))
  obtain ⟨Y,hY,hy⟩ := separator hh
  exact ⟨Y,hy,fun _ hl h => mem_perp_hull.mp hY _ ⟨hl,h⟩⟩

theorem inactive (hi : i ∈ D.regular) (hi' : i ∉ D.focus) : D.pulse i = 0 := by
  obtain ⟨Y,hy,hY⟩ := D.solo hi hi'
  apply LinearMap.ext
  intro v
  have hh := D.closed v.property Y
  rw [Sextet.stack_eq,sum_eq_single_of_mem i (Set.mem_toFinset.mpr hi) (fun l hl hli => by
    rw [hY _ (Set.mem_toFinset.mp hl) hli,zero_smul])] at hh
  rw [D.pulse_eval]
  exact (Submodule.Quotient.mk_eq_zero D.network).mpr ((D.network.smul_mem_iff hy).mp hh)

theorem under (hi : i ∈ D.ridge) (hi' : i ∉ D.focus)
    (hL : ∀ l ∈ D.painted, D.source l ≤ L) : D.source i ≤ L := by
  obtain ⟨z,hz⟩ := dual_vector (D.tag hi)
  refine (D.pulse_zero hi (D.inactive hi.1 hi') (show D.label i ⬝ᵥ z ≠ 0 from
    by rw [hz];exact one_ne_zero)).trans ?_
  rw [map_le_iff_le_comap]
  refine hull_le.mpr fun l hl => ?_
  change dy (D.lead l) (D.label l) *ᵥ z ∈ L
  rw [dy_project]
  by_cases hh : l ∈ D.painted
  · exact smul_mem _ _ (hL _ hh (D.point hl.1).1)
  rw [Sextet.label,D.flag_dead hl hh,zero_dotProduct,zero_smul]
  exact zero_mem _

end Chorus

namespace Sextet

variable (D : Sextet a b c P s f)
include D

theorem part : (∃ m n, SplitSix a b c P s f m n) ∨ ∃ y, Chorus a b c P s f y := by
  obtain ⟨m,hm,hu,hh⟩ := D.marked
  by_cases he : ∃ n ∈ D.painted, D.label n ∉ F₃ ∙ D.label m
  · obtain ⟨n,hn,he'⟩ := he
    exact Or.inl ⟨m,n,D,⟨⟨hm,hu⟩,hh⟩,hn,he'⟩
  push Not at he
  obtain ⟨k,hk,hk'⟩ := D.split (Twin.one _ (D.label m))
  obtain ⟨y,hy,hy'⟩ := dual hk'
  refine Or.inr ⟨y,D,fun i hi => ?_,k,hk.1.1,fun h => hy' ((D.read_label _ _).symm.trans h)⟩
  obtain ⟨d,hd⟩ := mem_span_singleton.mp (he _ hi)
  rw [← hd,smul_dotProduct,hy,smul_zero]

theorem fabric_dim : finrank F₃ D.fabric = 2 := by
  rcases D.part with ⟨_,_,G⟩|⟨_,G⟩
  · exact G.fabric_dim
  exact G.fabric_dim

theorem key (hi : i ∈ D.regular) (hk : k ∈ D.regular)
    (ha : Apart F₃ (D.pulse i) (D.pulse k)) (hl : l ∈ D.regular) :
    ∃ r t : F₃, D.pulse l = r • D.pulse i + t • D.pulse k :=
  ha.expand D.fabric_dim (D.pulse_in hi) (D.pulse_in hk) (D.pulse_in hl)

theorem key_pair (hi : i ∈ D.regular) (hk : k ∈ D.regular)
    (ha : Apart F₃ (D.pulse i) (D.pulse k)) (hl : l ∈ D.regular) :
    ∃ (Y : M F₃) (r t : F₃), ∀ j ∈ D.regular, trace (b j * Y) =
      (if j = l then (1 : F₃) else 0) - (if j = i then r else 0) -
        (if j = k then t else 0) := by
  obtain ⟨r,t,he⟩ := D.key hi hk ha hl
  obtain ⟨Y,hY⟩ := D.pulse_surprise D.fabric_dim hi hk hl he
  exact ⟨_,_,_,hY⟩

abbrev away (D : Sextet a b c P s f) (Q : Lines F₃) := {i ∈ s | ¬ D.source i ≤ Q}

abbrev near (D : Sextet a b c P s f) (Q : Lines F₃) := {i ∈ s | D.source i ≤ Q}

theorem lens (_hQ : finrank F₃ Q = 2) :
    Computes a b c (D.away Q) (rectangle P (normal Q)) := by
  refine D.formula.computes fun i hi => ⟨D.active_eq.le (active_mono _ inf_le_left hi),?_⟩
  intro hi'
  obtain ⟨X,hX,hx⟩ := hi
  refine hx ((show rectangle P (normal Q) ≤ (pairing (a i)).ker from ?_) hX)
  apply rect_le D.plane
  intro p hp q hq
  change trace (a i * dy p q) = 0
  rw [dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,
    normal_mem.mp hq _ (hi' (show a i *ᵥ p ∈ D.source i from ⟨_,hp,rfl⟩))]

theorem eight_away (hQ : finrank F₃ Q = 2) {c' : I → M F₃}
    (ht : Computes a b c' t (rectangle P (normal Q))) : 8 ≤ t.ncard := by
  obtain ⟨hh,hu,hl⟩ := ht.on_pencil (normal_line hQ) inf_le_right
    (by rw [rect_dim D.plane,normal_line hQ])
  have hw : 5 ≤ width b t := by
    by_contra! h
    have := D.formula.cycle.panel_cut D.length (normal_line hQ) hh (by omega)
    have he := finrank_mono hh
    rw [rows_dim,normal_line hQ] at he
    change 3 * 1 ≤ width b t at he
    have hz : hull b t ≤ byRows (normal Q) := (Submodule.eq_of_le_of_finrank_le hh
      (by rw [rows_dim,normal_line hQ];change width b t ≤ _;omega)).ge
    have := D.formula.cycle.ruling_capacity D.length (normal_line hQ) hz
    have := D.length
    have := ncard_parts t
    omega
  omega

theorem split_plane (Q : Lines F₃) : (D.away Q).ncard + (D.near Q).ncard = 18 := by
  have he : D.away Q = s \ D.near Q := by ext i;simp [away,near]
  rw [he,Set.ncard_sdiff_add_ncard_of_subset (show D.near Q ⊆ s from Set.sep_subset _ _),D.size]

theorem near_max (hQ : finrank F₃ Q = 2) : (D.near Q).ncard ≤ 10 := by
  have := D.eight_away hQ (D.lens hQ)
  have := D.split_plane Q
  omega

theorem near_one (hQ : finrank F₃ Q = 2) (hi : i ∈ D.away Q)
    (hi' : D.label i ≠ 0) : (D.near Q).ncard ≤ 9 := by
  obtain ⟨y,hy⟩ := dual_vector hi'
  have hu := (D.lens hQ).move (cols_sends inf_le_left) (D.picked_label y)
    (show trace (c i * dy y f) ≠ 0 by rw [D.read_label,hy];exact one_ne_zero)
  have := D.eight_away hQ hu
  have := delete_size hi
  have := D.split_plane Q
  omega

theorem near_two (hQ : finrank F₃ Q = 2) (hi : i ∈ D.away Q) (hk : k ∈ D.away Q)
    (hi' : D.label i ≠ 0) (hk' : D.label k ∉ F₃ ∙ D.label i) : (D.near Q).ncard ≤ 8 := by
  obtain ⟨y,hy⟩ := dual_vector hi'
  obtain ⟨z,hz,hz'⟩ := Sextet.dual hk'
  have hki : k ≠ i := fun h => hk' (h ▸ mem_span_singleton_self _)
  have hu := (D.lens hQ).move (cols_sends inf_le_left) (D.picked_label y)
    (show trace (c i * dy y f) ≠ 0 by rw [D.read_label,hy];exact one_ne_zero)
  have he : trace ((along (c i) (dy y f) ∘ c) k * dy z f) ≠ 0 := by
    rw [Function.comp_apply,along_apply,Matrix.sub_mul,smul_mul_assoc,trace_sub,trace_smul,
      D.read_label,D.read_label,hz,smul_zero,sub_zero]
    exact hz'
  have := D.eight_away hQ (hu.move (cols_sends inf_le_left) (D.picked_label z) he)
  have := delete_size hi
  have := delete_size (show k ∈ D.away Q \ {i} from ⟨hk,hki⟩)
  have := D.split_plane Q
  omega

abbrev cast (D : Sextet a b c P s f) (i k : I) := D.regular \ {i,k}

theorem pulse_sum (Y : M F₃) :
    (∑ j ∈ D.regular.toFinset, trace (b j * Y) • D.pulse j) = 0 := by
  have hh : D.weave (words b D.regular Y) = 0 := D.weave_words ⟨_,rfl⟩
  rw [weave,Fintype.linearCombination_apply] at hh
  rw [sum_subtype (p := (· ∈ D.regular)) _ (fun j => Set.mem_toFinset)
    (fun j => trace (b j*Y) • D.pulse j)]
  exact hh

theorem uncast (hi : i ∈ D.regular) (hk : k ∈ D.regular)
    (ha : Apart F₃ (D.pulse i) (D.pulse k)) : D.host ≤ hull b (D.cast i k) := by
  have hki : k ≠ i := fun h => ha.2 (h ▸ mem_span_singleton_self _)
  rw [← perp_perp (hull b (D.cast i k))]
  intro X hX
  rw [mem_perp]
  intro Y hY
  refine mem_perp'.mp (show Y ∈ perp D.host from ?_) X hX
  have hh := D.pulse_sum Y
  rw [← sum_subset (s₁ := ({i,k} : Finset I)) (by simp only [insert_subset_iff,singleton_subset_iff,Set.mem_toFinset,hi,hk,and_self]) (by
    intro l hl hn
    rw [mem_perp_hull.mp hY _ ⟨Set.mem_toFinset.mp hl,by simpa using hn⟩,zero_smul]),
    sum_pair hki.symm] at hh
  obtain ⟨he,hf⟩ := ha.cancel _ _ hh
  refine mem_perp_hull.mpr fun l hl => ?_
  by_cases h : l ∈ ({i,k} : Set I)
  · rcases h with rfl|h
    · exact he
    rwa [show l = k from h]
  exact mem_perp_hull.mp hY _ ⟨hl,h⟩

theorem recover (hi : i ∈ D.regular) (hk : k ∈ D.regular)
    (ha : Apart F₃ (D.pulse i) (D.pulse k)) (hX : X ∈ D.host)
    (h : ∀ l ∈ D.cast i k, ∃ Y, trace (X * Y) = 0 ∧
      ∀ j ∈ D.cast i k, trace (b j * Y) = if j = l then (1 : F₃) else 0) : X = 0 := by
  obtain ⟨w,hw⟩ := (show X ∈ (synth b (D.cast i k)).range from by
    rw [show (synth b (D.cast i k)).range = _ from sum_image b (D.cast i k)];exact D.uncast hi hk ha hX)
  suffices w = 0 by rw [← hw,this,map_zero]
  funext l
  obtain ⟨Y,hy,hY⟩ := h l.val l.property
  have he := congrArg (pairing Y) hw
  change trace (Y * synth b _ w) = trace (Y * X) at he
  rw [trace_mul_comm Y X,hy,synth,Fintype.linearCombination_apply,
    Finset.mul_sum,trace_sum] at he
  have ht (j : D.cast i k) : trace (Y * onSet b (D.cast i k) j) =
      if j = l then 1 else 0 := by
    rw [trace_mul_comm]
    simpa [Subtype.ext_iff] using hY j.val j.property
  simpa only [Matrix.mul_smul,trace_smul,ht,smul_eq_mul,mul_ite,mul_one,mul_zero,
    sum_ite_eq',mem_univ,ite_true,Pi.zero_apply] using he

end Sextet

structure Shadow (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f y x : V F₃) : Prop
    extends Sextet a b c P s f where
  here : dy y x ∈ toSextet.host
  bright : dy y x ≠ 0
  shade : ∀ i ∈ toSextet.toFiveLeaves.painted, x ⬝ᵥ toSextet.toFiveLeaves.lead i = 0

namespace Shadow

variable (D : Shadow a b c P s f y x)
include D

abbrev lit (_D : Shadow a b c P s f y x) (i : I) := ∃ v ∈ P, x ⬝ᵥ a i *ᵥ v ≠ 0

theorem dark (hi : i ∈ D.planePart) (hx : i ∉ D.painted) :
    c i *ᵥ dy y x *ᵥ D.lead i = 0 := by
  obtain ⟨F,hF⟩ := D.interpolate D.hf D.here
  have hh := hF i hi
  rw [FiveLeaves.joint,D.flag_dead hi hx,dy,vecMulVec_zero,map_zero] at hh
  exact hh.symm

theorem still : D.Aligned f (dy y x) 0 := by
  intro i hi
  change 0 = c i *ᵥ dy y x *ᵥ D.lead i
  by_cases h : i ∈ D.painted
  · rw [dy_project,D.shade _ h,zero_smul,mulVec_zero]
  exact (D.dark hi h).symm

theorem value (hv : v ∈ P) (Y : M F₃) :
    (∑ i ∈ D.regular.toFinset, trace (b i*Y) •
      (x ⬝ᵥ a i *ᵥ v) • c i *ᵥ y) = trace (dy y x * Y) • v := by
  simpa only [LinearMap.zero_apply,sub_zero,dy_project,mulVec_smul] using D.aligned_sum D.hf hv D.still Y

theorem flat : D.network ≤ (scan x).ker := by
  refine hull_le.mpr fun i hi => ?_
  rw [LinearMap.mem_ker,FiveLeaves.joint,scan_value]
  by_cases h : i ∈ D.painted
  · rw [D.shade _ h,zero_smul]
  rw [D.flag_dead hi h,smul_zero]

theorem hollow (i : I) : ∃ v ∈ P, v ≠ 0 ∧ x ⬝ᵥ a i *ᵥ v = 0 := by
  let F := (High.dotDual x).comp (a i).mulVecLin
  have he := dim_map F P
  have hu := (P.map F).finrank_le
  rw [finrank_self] at hu
  rw [D.plane] at he
  obtain ⟨v,hv,hv'⟩ := nonzero_of_dim (K := F₃) (E := V F₃) (A := P ⊓ F.ker) (by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,add_zero] at he
    omega)
  exact ⟨_,hv.1,hv',hv.2⟩

theorem some_lit : ∃ i ∈ D.ridge, D.lit i := by
  obtain ⟨v,hv,hv',hh⟩ : ∃ v ∈ P, v ≠ 0 ∧ ∀ i ∈ D.spare, x ⬝ᵥ a i *ᵥ v = 0 := by
    by_cases h : D.spare.Nonempty
    · obtain ⟨i,hi⟩ := h
      obtain ⟨v,hv,hv',he⟩ := D.hollow i
      exact ⟨_,hv,hv',fun j hj => by rw [show j = i from (Set.ncard_le_one (Set.toFinite _)).mp D.one_spare j hj i hi];exact he⟩
    obtain ⟨v,hv,hv'⟩ := nonzero_of_dim (A := P) (by rw [D.plane];decide)
    exact ⟨_,hv,hv',fun j hj => (h ⟨_,hj⟩).elim⟩
  by_contra! h
  have he : dy y x ∈ perp (⊤ : Family F₃) := by
    refine mem_perp.mpr fun Y _ => (smul_eq_zero_iff_left hv').mp ?_
    rw [← D.value hv]
    apply sum_eq_zero
    intro i hi
    have hu := Set.mem_toFinset.mp hi
    have hx : x ⬝ᵥ a i *ᵥ v = 0 := by
      by_cases hl : i ∈ labels c P s
      · exact h i ⟨hu,hl⟩ v hv
      exact hh i ⟨hu,hl⟩
    rw [hx,zero_smul,smul_zero]
  have hu := perp_dim (⊤ : Family F₃)
  rw [finrank_top,dimM] at hu
  exact D.bright ((Submodule.mem_bot _).mp ((Submodule.finrank_eq_zero.mp
    (show finrank F₃ (perp (⊤ : Family F₃)) = 0 by omega)).le he))

theorem separate (hi : i ∈ D.ridge) (hl : D.lit i) (_hk : k ∈ D.ridge)
    (ht : D.label k ∉ F₃ ∙ D.label i) (he : D.pulse k ≠ 0) :
    Apart F₃ (D.pulse i) (D.pulse k) := by
  obtain ⟨v,hv,hv'⟩ := hl
  have hi' : D.pulse i ≠ 0 := by
    intro h
    have hu : scan x (dy (a i *ᵥ v) (D.label i)) = 0 :=
      D.flat ((Submodule.Quotient.mk_eq_zero D.network).mp (by
        rw [← Submodule.mkQ_apply,← D.pulse_eval i (⟨v,hv⟩ : P),h,LinearMap.zero_apply]))
    rw [scan_value] at hu
    exact smul_ne_zero hv' (D.tag hi) hu
  refine ⟨hi',fun h => ?_⟩
  obtain ⟨t,ht'⟩ := mem_span_singleton.mp h
  have ht0 : t ≠ 0 := fun h => he (by rw [← ht',h,zero_smul])
  have hu := LinearMap.mem_ker.mp (D.flat (D.pulse_eq ht'.symm hv))
  rw [map_sub,map_smul,scan_value,scan_value,sub_eq_zero] at hu
  have ht1 : x ⬝ᵥ a k *ᵥ v ≠ 0 := fun h => smul_ne_zero ht0 (smul_ne_zero hv' (D.tag hi))
    (hu.symm.trans (by rw [h,zero_smul]))
  exact ht (((F₃ ∙ D.label i).smul_mem_iff ht1).mp
    (by rw [hu];exact smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self _))))

theorem dim_key (hi : i ∈ D.regular) (hk : k ∈ D.regular) (hl : l ∈ D.regular)
    {r t : F₃}
    (hY : ∀ j ∈ D.regular, trace (b j * Y) =
      (if j = l then (1 : F₃) else 0) - (if j = i then r else 0) -
        (if j = k then t else 0))
    (hl' : D.label l ≠ 0) (ht : Apart F₃ (D.label i) (D.label k)) :
    trace (dy y x * Y) = 0 := by
  have ha (v) (hv : v ∈ P) :
      (x ⬝ᵥ a l *ᵥ v) • D.label l - r • (x ⬝ᵥ a i *ᵥ v) • D.label i -
        t • (x ⬝ᵥ a k *ᵥ v) • D.label k = 0 := by
    have hh := LinearMap.mem_ker.mp (D.flat (D.closed hv Y))
    rw [Sextet.stack_eq,D.three_vanish hi hk hl hY] at hh
    simp only [map_sub,map_smul,FiveLeaves.transit,scan_value] at hh
    exact hh
  have hh (v) (hv : v ∈ P) :
      (x ⬝ᵥ a l *ᵥ v) • c l *ᵥ y - r • (x ⬝ᵥ a i *ᵥ v) • c i *ᵥ y -
        t • (x ⬝ᵥ a k *ᵥ v) • c k *ᵥ y = trace (dy y x * Y) • v := by
    have he := D.value hv Y
    rw [D.three_vanish hi hk hl hY] at he
    exact he
  by_cases hu : D.label l ∈ F₃ ∙ D.label k
  · obtain ⟨v,hv,hv',he⟩ := D.hollow k
    have hz := ha v hv
    rw [he,zero_smul,smul_zero,sub_zero,← mul_smul] at hz
    have hr : r * (x ⬝ᵥ a i *ᵥ v) = 0 := by
      by_contra hn
      exact ht.symm.2 (((F₃ ∙ D.label k).smul_mem_iff hn).mp (by
        rw [← sub_eq_zero.mp hz];exact smul_mem _ _ hu))
    rw [hr,zero_smul,sub_zero] at hz
    have h := hh v hv
    rw [he,zero_smul,smul_zero,sub_zero,← mul_smul,hr,zero_smul,sub_zero] at h
    rw [(smul_eq_zero_iff_left hl').mp hz,zero_smul] at h
    exact (smul_eq_zero_iff_left hv').mp h.symm
  obtain ⟨v,hv,hv',he⟩ := D.hollow i
  have hz := ha v hv
  rw [he,zero_smul,smul_zero,sub_zero,sub_eq_zero] at hz
  have hr : x ⬝ᵥ a l *ᵥ v = 0 := by
    by_contra hn
    exact hu (((F₃ ∙ D.label k).smul_mem_iff hn).mp (by
      rw [hz];exact smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self _))))
  rw [hr,zero_smul,←mul_smul] at hz
  have h := hh v hv
  rw [he,zero_smul,smul_zero,sub_zero,hr,zero_smul,← mul_smul,
    (smul_eq_zero_iff_left ht.ne).mp hz.symm,zero_smul,sub_zero] at h
  exact (smul_eq_zero_iff_left hv').mp h.symm

theorem sole (hi : i ∈ D.ridge) (hl : D.lit i) (hk : k ∈ D.ridge)
    (ht : D.label k ∉ F₃ ∙ D.label i) : D.pulse k = 0 := by
  by_contra he
  have ha := D.separate hi hl hk ht he
  apply D.bright
  refine D.recover hi.1 hk.1 ha D.here fun l hL => ?_
  by_cases hu : D.label l = 0
  · have hh : D.pulse l = 0 := by
      apply LinearMap.ext
      intro v
      rw [D.pulse_eval,hu,dy,vecMulVec_zero,map_zero,LinearMap.zero_apply]
    obtain ⟨Y,hY⟩ := D.pulse_pair D.fabric_dim hL.1 hi.1 (r := 0) (by rw [hh,zero_smul])
    refine ⟨Y,?_,fun j hj => by rw [hY _ hj.1];simp⟩
    obtain ⟨v,hv,hv',hz⟩ := D.hollow l
    have hh := D.value hv Y
    rw [sum_eq_single_of_mem l (Set.mem_toFinset.mpr hL.1) (fun j hj h => by
      rw [hY _ (Set.mem_toFinset.mp hj),ite_eq_right h];simp),hz,zero_smul,smul_zero] at hh
    exact (smul_eq_zero_iff_left hv').mp hh.symm
  obtain ⟨Y,r,t,hY⟩ := D.key_pair hi.1 hk.1 ha hL.1
  refine ⟨Y,D.dim_key hi.1 hk.1 hL.1 hY hu ⟨D.tag hi,ht⟩,fun j hj => ?_⟩
  have hji : j ≠ i := fun h => hj.2 (Or.inl h)
  have hjk : j ≠ k := fun h => hj.2 (Or.inr h)
  rw [hY _ hj.1,ite_eq_right hji,ite_eq_right hjk,sub_zero,sub_zero]

end Shadow

namespace SplitSix

variable (D : SplitSix a b c P s f m n)
include D

abbrev deck (D : SplitSix a b c P s f m n) := D.source m ⊔ D.source n

theorem clear (hx : x ∈ normal D.deck) (hX : dy y x ∈ D.host) :
    dy y x = 0 := by
  by_contra hh
  have H : Shadow a b c P s f y x := ⟨D.toSextet,hX,hh,fun l hl => normal_mem.mp hx _
    (by rcases D.two_only D.hm.1 D.hn D.apart hl with he|he
        · exact mem_sup_left (he.le (D.point hl.1.1).1)
        exact mem_sup_right (he.le (D.point hl.1.1).1))⟩
  obtain ⟨i,hi,hu⟩ := H.some_lit
  obtain ⟨k,hk,hk'⟩ := D.split (Twin.one _ (D.label i))
  exact D.pulse_live hk (H.sole hi hu hk hk')

abbrev peg (D : SplitSix a b c P s f m n) := D.lead m
abbrev tip (D : SplitSix a b c P s f m n) := D.lead n

theorem axis : Apart F₃ D.peg D.tip := by
  refine ⟨(D.point D.hm.1.1.1).2,fun h => D.apart ?_⟩
  apply Submodule.eq_of_le_of_finrank_le
  · rw [D.generated D.hn.1,D.generated D.hm.1.1,span_singleton_le_iff_mem]
    exact h
  rw [D.one_source D.hn.1,D.one_source D.hm.1.1]

theorem deck_dim : finrank F₃ D.deck = 2 := by
  rw [deck,D.generated D.hn.1,D.generated D.hm.1.1]
  exact D.axis.dim

theorem joint_zero (hX : X ∈ D.host) (hp : X *ᵥ D.peg = 0) (hq : X *ᵥ D.tip = 0) :
    X = 0 := by
  have he : D.deck ≤ X.mulVecLin.ker := by
    rw [deck,sup_le_iff,D.generated D.hm.1.1,D.generated D.hn.1,
      span_singleton_le_iff_mem,span_singleton_le_iff_mem]
    exact ⟨hp,hq⟩
  have hh : X ∈ byRows (normal D.deck) :=
    mem_rows.mpr fun k => normal_mem.mpr fun x hx => congrFun (show X *ᵥ x = 0 from he hx) k
  by_contra hn
  obtain ⟨y,x,hy,_,rfl⟩ := as_dy (pure_rows (normal_line D.deck_dim) le_rfl _ hh hn)
  exact hn (D.clear ((dy_rows_iff hy).mp hh) hX)

end SplitSix

namespace Sextet

variable (D : Sextet a b c P s f)
include D

abbrev level (D : Sextet a b c P s f) (z : V F₃) := D.host.map (BasisCase.pick z)

end Sextet

namespace SplitSix

variable (D : SplitSix a b c P s f m n)
include D

abbrev awayPart (D : SplitSix a b c P s f m n) := {i ∈ D.planePart | ¬ D.source i ≤ D.deck}

abbrev rowsAt (_D : SplitSix a b c P s f m n) (t : Set I) := rightDirs (missing b s t)

theorem cover_off (h : ∀ L : Lines F₃, finrank F₃ L = 1 → ¬ L ≤ D.deck →
    Side.face a P s L ⊆ t ∨ Side.face a P s L ⊆ u) : D.rowsAt t ⊔ D.rowsAt u = ⊤ := by
  let R := D.rowsAt t ⊔ D.rowsAt u
  by_contra hn
  have he : finrank F₃ R ≠ 3 := fun hh =>
    hn (Submodule.eq_top_of_finrank_eq (by rw [dimV];exact hh))
  have := normal_dim R
  obtain ⟨y,hy,hy'⟩ := nonzero_of_dim (A := normal R) (by
    by_contra! h
    apply he
    rw [Nat.eq_zero_of_le_zero h,add_zero] at this
    exact this)
  obtain ⟨x,hx,hx'⟩ := nonzero_of_dim (A := normal D.deck) (by rw [normal_line D.deck_dim];decide)
  apply dy_ne hy' hx'
  refine D.clear hx ?_
  rw [← perp_perp D.host,mem_perp]
  have hh : leaves a b P s ≤ (pairing (dy y x)).ker := by
    refine leaves_le.mpr fun L hl Y hY => ?_
    by_cases hL : L ≤ D.deck
    · have hp : dy y x ∈ perp (byCols D.deck) := by rw [perp_cols];exact dy_rows hx _
      exact mem_perp.mp hp _ (cols_sub hL (D.long_block hl rfl hY))
    have hr : missing b s (Side.face a P s L) ≤ byRows R := by
      rcases h L hl hL with ht|hu
      · exact le_trans (leaf_mono ht) (right_min.mp (show D.rowsAt t ≤ R from le_sup_left))
      exact le_trans (leaf_mono hu) (right_min.mp (show D.rowsAt u ≤ R from le_sup_right))
    have hp : dy y x ∈ perp (byRows R) := by rw [perp_rows];exact dy_cols hy _
    exact mem_perp.mp hp _ (hr hY)
  rw [D.linear_eq] at hh
  exact fun _ hy => hh hy

theorem under_off (hl : finrank F₃ L = 1) (hn : ¬ L ≤ D.deck) :
    Side.face a P s L ⊆ D.awayPart :=
  fun _ hi => ⟨covers_linear hl hi,fun h => hn ((D.same_face hl hi).ge.trans h)⟩

theorem waste_rows : D.rowsAt D.awayPart = ⊤ := by
  simpa only [sup_idem] using D.cover_off (t := D.awayPart) (u := D.awayPart)
    (fun _ hl hn => Or.inl (D.under_off hl hn))

theorem waste_full : byCols P ≤ hull c D.awayPart := by
  refine cols_le_iff.mpr fun p hp q => D.computes.supported_rect D.plane _
    (dy_rect hp (D.waste_rows.ge mem_top))

theorem waste_six : 6 ≤ D.awayPart.ncard := by
  have hh := finrank_mono D.waste_full
  rw [cols_dim,D.plane] at hh
  exact hh.trans (width_le _ _)

end SplitSix

structure DoubleSix (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃) (m n : I) : Prop
    extends SplitSix a b c P s f m n where
  hn' : toSplitSix.toSextet.toFiveLeaves.mark n

namespace DoubleSix

variable (D : DoubleSix a b c P s f m n)
include D

abbrev crown (D : DoubleSix a b c P s f m n) := D.classAt m ∪ D.classAt n

theorem flip : DoubleSix a b c P s f n m :=
  ⟨⟨D.toSextet,D.hn',D.hm.1,(show Apart F₃ (D.label m) (D.label n) from
    ⟨(D.flag_live D.hf D.hm.1.1.1).mpr D.hm.1.2,D.cross⟩).symm.2⟩,D.hm⟩

theorem crown_size : D.crown.ncard = 6 := by
  rw [crown,Set.ncard_union_eq (D.disjoint_faces D.hm.1.1 D.hn.1 D.apart.symm)]
  exact congrArg₂ Nat.add ((D.face_max D.hm.1).antisymm (D.hit_count D.hm.1 D.hm.2))
    ((D.face_max D.hn).antisymm (D.hit_count D.hn D.hn'.2))

theorem crown_part : D.crown ⊆ D.planePart := Set.union_subset
  (fun _ hi => covers_linear (D.one_source D.hm.1.1) hi)
  (fun _ hi => covers_linear (D.one_source D.hn.1) hi)

theorem crown_compl : D.awayPart = D.planePart \ D.crown := by
  refine Set.eq_of_subset_of_ncard_le ?_ ?_
  · intro i hi
    refine ⟨hi.1,fun h => hi.2 ?_⟩
    rcases h with h|h
    · exact (D.same_face (D.one_source D.hm.1.1) h).le.trans le_sup_left
    exact (D.same_face (D.one_source D.hn.1) h).le.trans le_sup_right
  have := Set.ncard_sdiff_add_ncard_of_subset D.crown_part
  have := D.crown_size
  have := D.plane_size
  have := D.waste_six
  omega

theorem outside_bare (hi : i ∈ D.awayPart) : i ∉ D.painted := by
  intro h
  rcases D.two_only D.hm.1 D.hn D.apart h with he|he
  · exact hi.2 (he.le.trans le_sup_left)
  exact hi.2 (he.le.trans le_sup_right)

theorem away_size : D.awayPart.ncard = 6 := by
  rw [D.crown_compl]
  have := Set.ncard_sdiff_add_ncard_of_subset D.crown_part
  have := D.crown_size
  have := D.plane_size
  omega

theorem away_width : width c D.awayPart = 6 := by
  have hh := finrank_mono D.waste_full
  rw [cols_dim,D.plane] at hh
  exact ((width_le _ _).trans D.away_size.le).antisymm hh

theorem apart_face (hi : i ∈ D.awayPart) : D.classAt i ⊆ D.awayPart :=
  D.under_off (D.one_source hi.1) hi.2

theorem split_face (hi : i ∈ D.awayPart) :
    D.rowsAt (D.classAt i) ⊔ D.rowsAt (D.awayPart \ D.classAt i) = ⊤ := by
  refine D.cover_off fun L hl ht => ?_
  by_cases h : L = D.source i
  · exact Or.inl (h ▸ Set.Subset.refl _)
  exact Or.inr (fun _ hm => ⟨D.under_off hl ht hm,fun hn =>
    h ((D.same_face hl hm).symm.trans (D.same_face (D.one_source hi.1) hn))⟩)

theorem rows_size (t : Set I) : 2 * finrank F₃ (D.rowsAt t) ≤ t.ncard := by
  have hh := (finrank_mono (D.computes.supported_rect D.plane t)).trans (width_le _ _)
  rwa [rect_dim D.plane] at hh

theorem shelf (hi : i ∈ D.awayPart) :
    hull c (D.awayPart \ D.classAt i) = rectangle P (D.rowsAt (D.awayPart \ D.classAt i)) := by
  let t := D.classAt i
  let u := D.awayPart \ t
  refine (Submodule.eq_of_le_of_finrank_le (D.computes.supported_rect D.plane _) ?_).symm
  rw [rect_dim D.plane]
  apply le_trans (width_le _ _)
  have he := dim_join (D.rowsAt t) (D.rowsAt u)
  rw [show D.rowsAt t ⊔ D.rowsAt u = ⊤ from D.split_face hi,finrank_top,dimV] at he
  have hh : u.ncard + t.ncard = 6 := (Set.ncard_sdiff_add_ncard_of_subset
    (D.apart_face hi)).trans D.away_size
  have := D.rows_size t
  change u.ncard ≤ 2 * finrank F₃ (D.rowsAt u)
  omega

theorem invisible (hi : i ∈ D.awayPart)
    (hy : y ∈ normal (D.rowsAt (D.awayPart \ D.classAt i)))
    (hl : l ∈ D.awayPart) (hl' : l ∉ D.classAt i) : c l *ᵥ y = 0 := by
  have hh := mem_hull c (show l ∈ D.awayPart \ D.classAt i from ⟨hl,hl'⟩)
  rw [D.shelf hi] at hh
  funext k
  exact (dotProduct_comm _ _).trans (normal_mem.mp hy _ (mem_rows.mp hh.2 k))

theorem synth_one : Function.Injective (synth c D.awayPart) := by
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.finrank_eq_zero.mp
  have hh := synth_dim c D.awayPart
  rw [D.away_size,D.away_width] at hh
  omega

theorem isolate (hX : X ∈ byCols P) (hX' : X ≠ 0) :
    ∃ i ∈ D.awayPart, ∃ y ∈ normal (D.rowsAt (D.awayPart \ D.classAt i)),
      X *ᵥ y ≠ 0 := by
  by_contra! h
  obtain ⟨w,hw,_⟩ := synth_with_support (Set.Subset.refl _) (D.waste_full hX)
  suffices w = 0 by rw [← hw,this,map_zero] at hX';exact hX' rfl
  funext i
  have ht : X ∈ hull c (D.awayPart \ D.classAt i.val) := by
    rw [D.shelf i.property]
    refine ⟨hX,mem_rows.mpr fun k => ?_⟩
    rw [← normal_normal (D.rowsAt _),normal_mem]
    exact fun y hy => congrFun (h i.val i.property y hy) k
  obtain ⟨z,hz,hz'⟩ := synth_with_support Set.sdiff_subset ht
  rw [D.synth_one (hw.trans hz.symm)]
  exact hz' i (fun hi => hi.2 (D.on_source i.property.1.1 le_rfl))

theorem rack_dim (hi : i ∈ D.awayPart) :
    (D.classAt i).ncard = 2 * finrank F₃ (D.rowsAt (D.classAt i)) := by
  let t := D.classAt i
  let u := D.awayPart \ t
  have he := dim_join (D.rowsAt t) (D.rowsAt u)
  rw [show D.rowsAt t ⊔ D.rowsAt u = ⊤ from D.split_face hi,finrank_top,dimV] at he
  have hh : u.ncard + t.ncard = 6 := (Set.ncard_sdiff_add_ncard_of_subset
    (D.apart_face hi)).trans D.away_size
  have := D.rows_size t
  have := D.rows_size u
  change t.ncard = 2 * finrank F₃ (D.rowsAt t)
  omega

theorem rack (hi : i ∈ D.awayPart) :
    hull c (D.classAt i) = rectangle P (D.rowsAt (D.classAt i)) := by
  refine (Submodule.eq_of_le_of_finrank_le (D.computes.supported_rect D.plane _) ?_).symm
  rw [rect_dim D.plane]
  exact (width_le _ _).trans (D.rack_dim hi).le

theorem shelf_in (hX : X ∈ byCols P)
    (h : ∀ i ∈ D.awayPart, i ∉ t → ∀ y ∈ normal (D.rowsAt (D.awayPart \ D.classAt i)),
      X *ᵥ y = 0) : X ∈ hull c t := by
  obtain ⟨w,hw,_⟩ := synth_with_support (Set.Subset.refl _) (D.waste_full hX)
  rw [← hw,synth,Fintype.linearCombination_apply]
  refine sum_mem fun i _ => ?_
  by_cases hi : i.val ∈ t
  · exact smul_mem _ _ (mem_hull c hi)
  have ht : X ∈ hull c (D.awayPart \ D.classAt i.val) := by
    rw [D.shelf i.property]
    refine ⟨hX,mem_rows.mpr fun k => ?_⟩
    rw [← normal_normal (D.rowsAt _),normal_mem]
    exact fun y hy => congrFun (h i.val i.property hi y hy) k
  obtain ⟨z,hz,hz'⟩ := synth_with_support Set.sdiff_subset ht
  rw [D.synth_one (hw.trans hz.symm),hz' i (fun hi => hi.2 (D.on_source i.property.1.1 le_rfl)),zero_smul]
  exact zero_mem _

end DoubleSix

structure Spoke (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃)
    (m n k : I) (B Y : M F₃) : Prop extends DoubleSix a b c P s f m n where
  center : k ∈ toDoubleSix.toSplitSix.toSextet.toFiveLeaves.regular
  cols : B ∈ byCols P
  action : ∀ y w, w ⬝ᵥ toDoubleSix.toSplitSix.peg = 0 → ∀ v ∈ P,
    (w ⬝ᵥ a k *ᵥ v) • B *ᵥ y + ∑ l ∈ toDoubleSix.toSplitSix.awayPart.toFinset,
      trace (b l*Y) • c l *ᵥ dy y w *ᵥ a l *ᵥ v = trace (dy y w * Y) • v

section

variable {B : M F₃}

namespace Spoke

variable (D : Spoke a b c P s f m n k B Y)
include D

theorem reading (hi : i ∈ D.awayPart)
    (hy : y ∈ normal (D.rowsAt (D.awayPart \ D.classAt i)))
    (hw : w ⬝ᵥ D.peg = 0) (hv : v ∈ P) :
    (w ⬝ᵥ a k *ᵥ v) • B *ᵥ y + ∑ l ∈ (D.classAt i).toFinset,
      trace (b l*Y) • c l *ᵥ dy y w *ᵥ a l *ᵥ v = trace (dy y w * Y) • v := by
  rw [← D.action y w hw v hv]
  congr 1
  refine sum_subset (fun l hl => Set.mem_toFinset.mpr (D.apart_face hi (Set.mem_toFinset.mp hl))) ?_
  intro l hl hh
  rw [dy_project,mulVec_smul,D.invisible hi hy (Set.mem_toFinset.mp hl)
    (fun h => hh (Set.mem_toFinset.mpr h)),smul_zero,smul_zero]

theorem mute (hi : i ∈ D.awayPart)
    (hy : y ∈ normal (D.rowsAt (D.awayPart \ D.classAt i)))
    (hw : w ∈ normal (D.source m ⊔ D.source i))
    (hv : v ∈ P) : (w ⬝ᵥ a k *ᵥ v) • B *ᵥ y = trace (dy y w * Y) • v := by
  have hw' : w ⬝ᵥ D.peg = 0 := normal_mem.mp hw _ (mem_sup_left (D.point D.hm.1.1.1).1)
  have he := D.reading hi hy hw' hv
  rw [sum_eq_zero (fun l hl => ?_),add_zero] at he
  · exact he
  have hh : l ∈ Side.face a P s (D.source i) := Set.mem_toFinset.mp hl
  rw [dy_project,normal_mem.mp hw _ (mem_sup_right (hh.2 _ hv)),zero_smul,mulVec_zero,smul_zero]

theorem covered (hi : i ∈ D.awayPart)
    (hy : y ∈ normal (D.rowsAt (D.awayPart \ D.classAt i))) (hy' : B *ᵥ y ≠ 0) :
    D.source k ≤ D.source m ⊔ D.source i := by
  rintro _ ⟨v,hv,rfl⟩
  rw [← normal_normal (D.source m ⊔ D.source i),normal_mem]
  intro w hw
  obtain ⟨u,hu,hu',he⟩ := (show ∃ u ∈ P, u ≠ 0 ∧ w ⬝ᵥ a k *ᵥ u = 0 from by
    let F := (High.dotDual w).comp (a k).mulVecLin
    have hh := dim_map F P
    have hl := (P.map F).finrank_le
    rw [finrank_self] at hl
    rw [D.plane] at hh
    obtain ⟨u,hu,hu'⟩ := nonzero_of_dim (A := P ⊓ F.ker) (by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h,add_zero] at hh
      omega)
    exact ⟨_,hu.1,hu',hu.2⟩)
  have hh := D.mute hi hy hw hu
  rw [he,zero_smul] at hh
  rw [mulVecLin_apply,dotProduct_comm]
  exact (smul_eq_zero_iff_left hy').mp ((D.mute hi hy hw hv).trans (by
    rw [(smul_eq_zero_iff_left hu').mp hh.symm,zero_smul]))

theorem linked (hi : i ∈ D.awayPart)
    (hy : y ∈ normal (D.rowsAt (D.awayPart \ D.classAt i))) (hy' : B *ᵥ y ≠ 0) :
    D.source k = D.source m ⊔ D.source i := by
  refine Submodule.eq_of_le_of_finrank_le (D.covered hi hy hy') ?_
  apply le_trans (dim_join _ _)
  rw [D.source_dim D.center,D.one_source D.hm.1.1,D.one_source hi.1]

theorem close (hB : B ≠ 0) :
    D.source m ≤ D.source k ∧ ¬ D.source n ≤ D.source k := by
  obtain ⟨i,hi,y,hy,hx⟩ := D.isolate D.cols hB
  have hp := D.linked hi hy hx
  refine ⟨le_sup_left.trans hp.ge,fun hh => hi.2 ?_⟩
  have hu : D.deck = D.source k := Submodule.eq_of_le_of_finrank_le
    (sup_le (le_sup_left.trans hp.ge) hh) (by rw [D.deck_dim,D.source_dim D.center])
  rw [hu,hp]
  exact le_sup_right

theorem on_plane (hi : i ∈ D.awayPart) (hi' : D.source i ≤ D.source k)
    (hj : j ∈ D.regular) (hl : l ∈ D.regular) (hjk : j ≠ k) (hlk : l ≠ k)
    (hjl : j ≠ l) (hj' : D.source j = D.source k) (hl' : D.source l = D.source k)
    (hB : B ≠ 0) :
    (D.classAt i).ncard = 2 := by
  have hsub : D.classAt m ∪ D.classAt i ⊆ D.planePart := Set.union_subset
    (fun _ hm => covers_linear (D.one_source D.hm.1.1) hm)
    (fun _ hu => (D.apart_face hi hu).1)
  have he : D.source i ≠ D.source m := fun h => hi.2 (h.le.trans le_sup_left)
  have hs : ({j,l,k} : Set I) ⊆ D.regular := Set.insert_subset hj
    (Set.insert_subset hl (Set.singleton_subset_iff.mpr D.center))
  have hu : ({j,l,k} : Set I) ∪ (D.classAt m ∪ D.classAt i) ⊆ D.near (D.source k) := by
    refine Set.union_subset ?_ (Set.union_subset ?_ ?_)
    · refine Set.insert_subset ⟨hj.1,hj'.le⟩ (Set.insert_subset ⟨hl.1,hl'.le⟩
        (Set.singleton_subset_iff.mpr ⟨D.center.1,le_rfl⟩))
    · exact fun _ h => ⟨h.1,(D.same_face (D.one_source D.hm.1.1) h).le.trans (D.close hB).1⟩
    exact fun _ h => ⟨h.1,(D.same_face (D.one_source hi.1) h).le.trans hi'⟩
  have hh := (Set.ncard_mono hu).trans (D.near_one (D.source_dim D.center)
      (show n ∈ D.away (D.source k) from ⟨D.hn.1.1,(D.close hB).2⟩)
      ((D.flag_live D.hf D.hn.1.1).mpr D.hn.2))
  rw [Set.ncard_union_eq (Set.disjoint_left.mpr fun _ h h' => (hs h).2 (hsub h')),
    Set.ncard_insert_of_notMem (by simp [hjk,hjl]),Set.ncard_pair hlk,
    Set.ncard_union_eq (D.disjoint_faces D.hm.1.1 hi.1 he.symm)] at hh
  have hm : 3 ≤ (D.classAt m).ncard := D.hit_count D.hm.1 D.hm.2
  have := D.rack_dim hi
  have h := (D.bare_size D.hf hi.1 (D.outside_bare hi)).1
  change 2 ≤ 2 * finrank F₃ (D.rowsAt (D.classAt i)) at h
  omega

theorem small (hj : j ∈ D.regular) (hl : l ∈ D.regular)
    (hjk : j ≠ k) (hlk : l ≠ k) (hjl : j ≠ l)
    (hj' : D.source j = D.source k) (hl' : D.source l = D.source k)
    (hB : B ≠ 0) : {i ∈ D.awayPart | D.source i ≤ D.source k}.ncard ≤ 3 := by
  let t := {i ∈ D.awayPart | D.source i ≤ D.source k}
  have hsub : D.classAt m ∪ t ⊆ D.planePart := Set.union_subset
    (fun _ hm => covers_linear (D.one_source D.hm.1.1) hm) (fun _ hu => hu.1.1)
  have he : Disjoint (D.classAt m) t := Set.disjoint_left.mpr fun _ h h' =>
    h'.1.2 ((D.same_face (D.one_source D.hm.1.1) h).le.trans le_sup_left)
  have hs : ({j,l,k} : Set I) ⊆ D.regular := Set.insert_subset hj
    (Set.insert_subset hl (Set.singleton_subset_iff.mpr D.center))
  have hu : ({j,l,k} : Set I) ∪ (D.classAt m ∪ t) ⊆ D.near (D.source k) := by
    refine Set.union_subset ?_ (Set.union_subset ?_ ?_)
    · refine Set.insert_subset ⟨hj.1,hj'.le⟩ (Set.insert_subset ⟨hl.1,hl'.le⟩
        (Set.singleton_subset_iff.mpr ⟨D.center.1,le_rfl⟩))
    · exact fun _ h => ⟨h.1,(D.same_face (D.one_source D.hm.1.1) h).le.trans (D.close hB).1⟩
    exact fun _ h => ⟨h.1.1.1,h.2⟩
  have hh := (Set.ncard_mono hu).trans (D.near_one (D.source_dim D.center)
      (show n ∈ D.away (D.source k) from ⟨D.hn.1.1,(D.close hB).2⟩)
      ((D.flag_live D.hf D.hn.1.1).mpr D.hn.2))
  rw [Set.ncard_union_eq (Set.disjoint_left.mpr fun _ h h' => (hs h).2 (hsub h')),
    Set.ncard_insert_of_notMem (by simp [hjk,hjl]),Set.ncard_pair hlk,
    Set.ncard_union_eq he] at hh
  have hm : 3 ≤ (D.classAt m).ncard := D.hit_count D.hm.1 D.hm.2
  change t.ncard ≤ 3
  omega

theorem single_face (hi : i ∈ D.awayPart) (hi' : D.source i ≤ D.source k)
    (ht : {i ∈ D.awayPart | D.source i ≤ D.source k}.ncard ≤ 3)
    (ho : o ∈ D.awayPart) (ho' : D.source o ≤ D.source k) :
    o ∈ D.classAt i := by
  by_contra hn
  have he : D.source o ≠ D.source i := fun h => hn (D.on_source ho.1.1 h.le)
  have hu := Set.ncard_mono (show D.classAt o ∪ D.classAt i ⊆
      {i ∈ D.awayPart | D.source i ≤ D.source k} from Set.union_subset
    (fun _ hl => ⟨D.apart_face ho hl,(D.same_face (D.one_source ho.1) hl).le.trans ho'⟩)
    (fun _ hl => ⟨D.apart_face hi hl,(D.same_face (D.one_source hi.1) hl).le.trans hi'⟩))
  rw [Set.ncard_union_eq (D.disjoint_faces ho.1 hi.1 he)] at hu
  have := (D.bare_size D.hf ho.1 (D.outside_bare ho)).1.trans (D.bare_size D.hf ho.1 (D.outside_bare ho)).2
  have := (D.bare_size D.hf hi.1 (D.outside_bare hi)).1.trans (D.bare_size D.hf hi.1 (D.outside_bare hi)).2
  omega

theorem line (hi : i ∈ D.awayPart) (hi' : D.source i ≤ D.source k)
    (ht : {i ∈ D.awayPart | D.source i ≤ D.source k}.ncard ≤ 3)
    (hs : (D.classAt i).ncard = 2)
    (hz : B *ᵥ z ≠ 0) (y : V F₃) : B *ᵥ y ∈ F₃ ∙ B *ᵥ z := by
  have hh : B ∈ hull c (D.classAt i) := by
    refine D.shelf_in D.cols fun o ho hh y hy => ?_
    by_contra ht'
    exact hh (D.single_face hi hi' ht ho (le_sup_right.trans (D.linked ho hy ht').ge))
  rw [D.rack hi] at hh
  have he := D.rack_dim hi
  rw [hs] at he
  have hl : finrank F₃ (D.rowsAt (D.classAt i)) = 1 := by omega
  have hn : B ≠ 0 := fun h => hz (by rw [h,zero_mulVec])
  obtain ⟨p,q,_,_,rfl⟩ := as_dy (pure_rows hl le_rfl _ hh.2 hn)
  rw [dy_project] at hz
  rw [dy_project,dy_project]
  exact smul_mem _ _ (Twin.other_eq hz (smul_mem _ _ (mem_span_singleton_self _)))

theorem no_nilpotent (hj : j ∈ D.regular) (hl : l ∈ D.regular)
    (hjk : j ≠ k) (hlk : l ≠ k) (hjl : j ≠ l)
    (hj' : D.source j = D.source k) (hl' : D.source l = D.source k)
    (hz : B *ᵥ z ≠ 0) (hz' : a k *ᵥ B *ᵥ z ∈ D.source m) : False := by
  have hB : B ≠ 0 := fun h => hz (by rw [h,zero_mulVec])
  obtain ⟨i,hi,y,hy,hy'⟩ := D.isolate D.cols hB
  have hi' : D.source i ≤ D.source k := le_sup_right.trans (D.linked hi hy hy').ge
  have ht := D.small hj hl hjk hlk hjl hj' hl' hB
  have hs := D.on_plane hi hi' hj hl hjk hlk hjl hj' hl' hB
  have hm : a k *ᵥ B *ᵥ y ∈ D.source m := by
    obtain ⟨r,hr⟩ := mem_span_singleton.mp (D.line hi hi' ht hs hz y)
    rw [← hr,mulVec_smul]
    exact smul_mem _ _ hz'
  have hu : ∃ v ∈ P, a k *ᵥ v ∉ D.source m := by
    by_contra! h
    have hh := finrank_mono (show D.source k ≤ D.source m by
      rintro _ ⟨v,hv,rfl⟩
      exact h v hv)
    rw [D.source_dim D.center,D.one_source D.hm.1.1] at hh
    omega
  obtain ⟨v,hv,hu⟩ := hu
  rw [D.generated D.hm.1.1] at hu hm
  obtain ⟨w,hw,hw'⟩ := Sextet.dual hu
  obtain ⟨r,hr⟩ := mem_span_singleton.mp hm
  have hd : (w ᵥ* a k) ⬝ᵥ B *ᵥ y = 0 := by
    rw [← dotProduct_mulVec,← hr,dotProduct_smul,dotProduct_comm,hw,smul_zero]
  have hp : (w ᵥ* a k) ⬝ᵥ v ≠ 0 := by rwa [← dotProduct_mulVec,dotProduct_comm]
  refine D.diagonal D.hf (X := dy y w) (Y := Y) (fun o ho => ?_) hs.le
    ((cPart_le.mpr D.cols) ⟨_,rfl⟩) hy' hd hv hp (fun v hv => ?_)
  · have hh := D.apart_face hi ho
    exact ⟨hh.1,D.outside_bare hh,by rw [FiveLeaves.classAt,D.same_face (D.one_source hi.1) ho]⟩
  rw [← dotProduct_mulVec]
  exact D.reading hi hy (by rwa [dotProduct_comm]) hv

end Spoke

end

structure Unison (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃)
    (m : I) (t : Set I) (σ τ : I → F₃) : Prop extends Sextet a b c P s f where
  hm : m ∈ toSextet.toFiveLeaves.painted
  inside : t ⊆ toSextet.toFiveLeaves.ridge
  left : ∀ ⦃i⦄, i ∈ t → σ i ≠ 0
  right : ∀ ⦃i⦄, i ∈ t → τ i ≠ 0
  tone : ∀ ⦃i⦄, i ∈ t → τ i • toSextet.label i = toSextet.label m
  distance : ∀ ⦃i⦄, i ∈ t → ∀ ⦃k⦄, k ∈ t → ∀ ⦃v⦄, v ∈ P →
    (σ i • a i) *ᵥ v - (σ k • a k) *ᵥ v ∈ F₃ ∙ toSextet.toFiveLeaves.lead m

section

variable {σ τ : I → F₃}

namespace Unison

variable (D : Unison a b c P s f m t σ τ)
include D

abbrev pos (D : Unison a b c P s f m t σ τ) := D.lead m
abbrev note (D : Unison a b c P s f m t σ τ) := D.label m
abbrev input (_D : Unison a b c P s f m t σ τ) (i : I) := σ i • a i
abbrev output (_D : Unison a b c P s f m t σ τ) (i : I) := τ i • c i - c m
abbrev cost (_D : Unison a b c P s f m t σ τ) (i : I) := σ i * τ i
abbrev gap (D : Unison a b c P s f m t σ τ) (i k : I) := D.output i - D.output k

theorem regulars (hi : i ∈ t) : i ∈ D.regular := (D.inside hi).1
theorem bright (hi : i ∈ t) : D.cost i ≠ 0 := mul_ne_zero (D.left hi) (D.right hi)
theorem pos_ne : D.pos ≠ 0 := (D.point D.hm.1.1).2
theorem note_ne : D.note ≠ 0 := (D.flag_live D.hf D.hm.1.1).mpr D.hm.2

theorem image (hi : i ∈ t) : P.map (D.input i).mulVecLin = D.source i := by
  ext v
  constructor
  · rintro ⟨w,hw,rfl⟩
    rw [input,mulVecLin_apply,smul_mulVec]
    exact (D.source i).smul_mem _ ⟨w,hw,rfl⟩
  rintro ⟨w,hw,rfl⟩
  exact ⟨(σ i)⁻¹ • w,P.smul_mem _ hw,by
    simp only [input,mulVecLin_apply,smul_mulVec,mulVec_smul,inv_smul_smul₀ (D.left hi)]⟩

theorem inject (hi : i ∈ t) (hv : v ∈ P) (hv0 : v ≠ 0) : D.input i *ᵥ v ≠ 0 := by
  rw [input,smul_mulVec]
  exact smul_ne_zero (D.left hi) (D.point_nonzero (D.regulars hi) hv hv0)

theorem shift (hi : i ∈ t) (hk : k ∈ t) (hv : v ∈ P) :
    D.input i *ᵥ v - D.input k *ᵥ v ∈ F₃ ∙ D.pos := D.distance hi hk hv

theorem output_cols (hi : i ∈ t) : D.output i ∈ byCols P := by
  rw [mem_cols]
  intro j
  apply (normal_normal P).le
  rw [D.hf,normal_mem]
  intro x hx
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hx
  rw [dotProduct_smul,dotProduct_comm]
  have hh : f ᵥ* D.output i = 0 := by
    rw [output,vecMul_sub,vecMul_smul]
    exact sub_eq_zero.mpr (D.tone hi)
  rw [show f ⬝ᵥ (D.output i)ᵀ j = 0 from congrFun hh j,smul_zero]

theorem score (hi : i ∈ t) (v : V F₃) :
    D.cost i • D.transit f i v = dy (D.input i *ᵥ v) D.note := by
  rw [cost,mul_smul,FiveLeaves.transit,input,smul_mulVec,note,← D.tone hi,dy,dy,
    vecMulVec_smul,smul_vecMulVec]
  exact smul_comm _ _ _

theorem harmony (hi : i ∈ t) (hk : k ∈ t) :
    D.cost i • D.pulse i = D.cost k • D.pulse k := by
  apply LinearMap.ext
  intro v
  rw [LinearMap.smul_apply,LinearMap.smul_apply,D.pulse_eval,D.pulse_eval,
    ← map_smul D.network.mkQ,← map_smul D.network.mkQ,← sub_eq_zero,←map_sub,
    Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  change D.cost i • D.transit f i v.val - D.cost k • D.transit f k v.val ∈ D.network
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (D.shift hi hk v.property)
  rw [D.score hi,D.score hk,dy,dy,← sub_vecMulVec,← hr,smul_vecMulVec]
  exact smul_mem _ _ (mem_hull (D.joint f) D.hm.1)

theorem tune (hi : i ∈ t) (hk : k ∈ t) :
    ∃ Y, ∀ j ∈ D.regular, trace (b j * Y) =
      (if j = i then D.cost i else 0) - (if j = k then D.cost k else 0) := by
  let G (j : I) (hj : j ∈ t) : D.regular → F₃ :=
    Pi.single (⟨j,D.regulars hj⟩ : D.regular) (D.cost j)
  let w := G i hi - G k hk
  have hh : w ∈ D.weave.ker := by
    rw [LinearMap.mem_ker,show w = _ from rfl,map_sub]
    simp [Sextet.weave,G,D.harmony hi hk]
  obtain ⟨Y,hY⟩ := (D.free_weave D.fabric_dim.ge).ge hh
  refine ⟨Y,fun j hj => ?_⟩
  have hu := congrFun hY (⟨j,hj⟩ : D.regular)
  have he (k) (hk : k ∈ t) : G k hk ⟨j,hj⟩ = if j = k then D.cost k else 0 := by
    by_cases h : j = k
    · subst k;simp [G]
    unfold G
    rw [Pi.single_eq_of_ne (show (⟨j,hj⟩ : D.regular) ≠ ⟨k,D.regulars hk⟩ from
        fun he => h (congrArg Subtype.val he)),ite_eq_right h]
  unfold w at hu
  rw [Pi.sub_apply,he _ hi,he _ hk] at hu
  exact hu

def test (D : Unison a b c P s f m t σ τ) (i k : I) :=
  if h : i ∈ t ∧ k ∈ t then (D.tune h.1 h.2).choose else 0

abbrev delta (D : Unison a b c P s f m t σ τ) (i k : I) (X : M F₃) :=
  trace (X * D.test i k)

theorem value (hi : i ∈ t) (hk : k ∈ t) (hl : l ∈ D.regular) :
    D.delta i k (b l) = (if l = i then D.cost i else 0) - (if l = k then D.cost k else 0) := by
  rw [delta,test,dite_eq_left (show i ∈ t ∧ k ∈ t from ⟨hi,hk⟩)]
  exact (D.tune hi hk).choose_spec l hl

theorem select (hi : i ∈ t) (hk : k ∈ t)
    (hY : ∀ l ∈ D.regular, trace (b l*Y) = D.delta i k (b l))
    {E : Type} [AddCommGroup E] [Module F₃ E] (T : I → E) :
    ∑ l ∈ D.regular.toFinset, trace (b l*Y) • T l =
      D.cost i • T i - D.cost k • T k := by
  rw [sum_congr rfl (fun j hj => congrArg (· • T j)
    ((hY _ (Set.mem_toFinset.mp hj)).trans (D.value hi hk (Set.mem_toFinset.mp hj))))]
  simp only [sub_smul,sum_sub_distrib,ite_smul,zero_smul,sum_ite_eq',
    Set.mem_toFinset,D.regulars hi,D.regulars hk,ite_true]

theorem output_eq (i : I) (X : M F₃) (v : V F₃) :
    D.cost i • c i *ᵥ X *ᵥ a i *ᵥ v =
      (D.output i + c m) *ᵥ X *ᵥ D.input i *ᵥ v := by
  rw [cost,output,input,sub_add_cancel,smul_mulVec,smul_mulVec,mulVec_smul,mulVec_smul,
    mul_comm,mul_smul]

theorem glue (hi : i ∈ t) (hk : k ∈ t) (hv : v ∈ P)
    {F : M F₃ →ₗ[F₃] V F₃} (hF : D.Aligned f X F) :
    F (dy (D.input i *ᵥ v - D.input k *ᵥ v) D.note) =
      c m *ᵥ X *ᵥ (D.input i *ᵥ v - D.input k *ᵥ v) := by
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (D.shift hi hk hv)
  rw [← hr,dy,smul_vecMulVec,map_smul,mulVec_smul,mulVec_smul]
  exact congrArg (r • ·) (hF m D.hm.1)

theorem sound (hi : i ∈ t) (hk : k ∈ t) (hv : v ∈ P) (hX : X ∈ D.host) :
    D.output i *ᵥ X *ᵥ D.input i *ᵥ v - D.output k *ᵥ X *ᵥ D.input k *ᵥ v =
      D.delta i k X • v := by
  obtain ⟨F,hF⟩ := D.interpolate D.hf hX
  have hh := D.aligned_sum D.hf hv hF (D.test i k)
  simp only [smul_sub,sum_sub_distrib,← map_smul F,← map_sum F] at hh
  rw [D.select hi hk (fun _ _ => rfl),D.select hi hk (fun _ _ => rfl),
    D.score hi,D.score hk,D.output_eq,D.output_eq,dy,dy,← sub_vecMulVec,← dy,
    D.glue hi hk hv hF,add_mulVec,add_mulVec,mulVec_sub,mulVec_sub] at hh
  rw [delta,← hh]
  abel

theorem loud (hi : i ∈ t) (hk : k ∈ t) (hik : i ≠ k) : D.delta i k (b i) ≠ 0 := by
  rw [D.value hi hk (D.regulars hi),ite_eq_left rfl,ite_eq_right hik,sub_zero]
  exact D.bright hi

end Unison

end

structure Concert (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃)
    (m : I) (t : Set I) (σ τ : I → F₃) (k : I) (v z : V F₃) : Prop
    extends Unison a b c P s f m t σ τ where
  many : 3 ≤ t.ncard
  hk : k ∈ t
  hv : v ∈ P
  hv' : v ≠ 0
  fixed : ∀ ⦃i⦄, i ∈ t → toUnison.input i *ᵥ v = z

section

variable {σ τ : I → F₃}

namespace Concert

variable (D : Concert a b c P s f m t σ τ k v z)
include D

abbrev hall (D : Concert a b c P s f m t σ τ k v z) := D.level z

theorem shift_w (hi : i ∈ t) (hw : w ∈ P) (hX : X ∈ D.host)
    {r : F₃} (hr : r • D.pos = D.input i *ᵥ w - D.input k *ᵥ w) :
    D.gap i k *ᵥ X *ᵥ D.input i *ᵥ w + r • D.output k *ᵥ X *ᵥ D.pos =
      D.delta i k X • w := by
  rw [← D.sound hi D.hk hw hX,Unison.gap,sub_mulVec,← mulVec_smul,← mulVec_smul,hr,
    mulVec_sub,mulVec_sub]
  abel

theorem on_v (hi : i ∈ t) (hX : X ∈ D.host) :
    D.gap i k *ᵥ X *ᵥ z = D.delta i k X • v := by
  rw [← D.sound hi D.hk D.hv hX,D.fixed hi,D.fixed D.hk,Unison.gap,sub_mulVec]

theorem two : ∃ i ∈ t, ∃ j ∈ t, i ≠ k ∧ j ≠ k ∧ i ≠ j := by
  have hh := delete_size D.hk
  have := D.many
  obtain ⟨i,j,hi,hj,hij⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).mp
    (show 1 < (t \ {k}).ncard by omega)
  exact ⟨i,hi.1,j,hj.1,hi.2,hj.2,hij⟩

theorem gap_at (hi : i ∈ t) (hy : y ∈ D.hall) : D.gap i k *ᵥ y ∈ F₃ ∙ v := by
  obtain ⟨X,hX,rfl⟩ := hy
  exact mem_span_singleton.mpr ⟨_,(D.on_v hi hX).symm⟩

theorem strike (hi : i ∈ t) (hik : i ≠ k) (hw : w ∈ P) (ha : Apart F₃ v w)
    (hh : D.gap i k *ᵥ b i *ᵥ D.input i *ᵥ w ∈ F₃ ∙ v)
    {r : F₃} (hr : r • D.pos = D.input i *ᵥ w - D.input k *ᵥ w) :
    r ≠ 0 ∧ D.output k *ᵥ b i *ᵥ D.pos ∉ F₃ ∙ v := by
  have hu : r • D.output k *ᵥ b i *ᵥ D.pos ∉ F₃ ∙ v := by
    intro h
    apply ha.2
    apply ((F₃ ∙ v).smul_mem_iff (D.loud hi D.hk hik)).mp
    rw [← D.shift_w hi hw (mem_hull b (D.regulars hi)) hr]
    exact add_mem hh h
  exact ⟨fun h => hu (by rw [h,zero_smul];exact zero_mem _),fun h => hu (smul_mem _ _ h)⟩

theorem spread : ∃ i ∈ t, ∃ y, D.gap i k *ᵥ y ∉ F₃ ∙ v := by
  by_contra! h
  obtain ⟨w,hw,ha⟩ := pair_inside D.plane.ge D.hv D.hv'
  obtain ⟨i,hi,j,hj,hik,hjk,hij⟩ := D.two
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (D.shift hi D.hk hw)
  obtain ⟨r',hr'⟩ := mem_span_singleton.mp (D.shift hj D.hk hw)
  have he := D.shift_w hj hw (mem_hull b (D.regulars hi)) hr'
  rw [D.value hj D.hk (D.regulars hi),ite_eq_right hij,ite_eq_right hik,
    sub_zero,zero_smul] at he
  apply (D.strike hi hik hw ha (h _ hi _) hr).2
  apply ((F₃ ∙ v).smul_mem_iff (D.strike hj hjk hw ha (h _ hj _) hr').1).mp
  rw [eq_neg_of_add_eq_zero_right he]
  exact neg_mem (h _ hj _)

theorem note_pair (hi : i ∈ t) (hj : j ∈ t) (hik : i ≠ k) (hjk : j ≠ k)
    (hij : i ≠ j) : Apart F₃ (b i *ᵥ z) (b j *ᵥ z) := by
  have hh (i : I) (hi : i ∈ t) (hik : i ≠ k) :
      D.gap i k *ᵥ b i *ᵥ z ≠ 0 := by
    rw [D.on_v hi (mem_hull _ (D.regulars hi))]
    exact smul_ne_zero (D.loud hi D.hk hik) D.hv'
  refine ⟨fun h => hh i hi hik (by rw [h,mulVec_zero]),fun h => hh j hj hjk ?_⟩
  obtain ⟨r,hr⟩ := mem_span_singleton.mp h
  rw [← hr,mulVec_smul,D.on_v hj (mem_hull _ (D.regulars hi)),D.value hj D.hk (D.regulars hi),
    ite_eq_right hij,ite_eq_right hik,sub_zero,zero_smul,smul_zero]

theorem minimum : 2 ≤ finrank F₃ D.hall := by
  obtain ⟨i,hi,j,hj,hik,hjk,hij⟩ := D.two
  exact (D.note_pair hi hj hik hjk hij).dim.ge.trans (finrank_mono (sup_le
    ((span_singleton_le_iff_mem _ _).mpr ⟨_,mem_hull _ (D.regulars hi),rfl⟩)
    ((span_singleton_le_iff_mem _ _).mpr ⟨_,mem_hull _ (D.regulars hj),rfl⟩)))

theorem audible (h : ∀ i ∈ t, D.gap i k *ᵥ y = 0) : y ∈ D.hall := by
  by_contra hn
  obtain ⟨i,hi,x,hx⟩ := D.spread
  have he : D.hall ⊔ F₃ ∙ y = ⊤ := by
    have hu := finrank_lt_finrank_of_lt (show D.hall < D.hall ⊔ F₃ ∙ y from
      lt_of_le_not_ge le_sup_left (fun h => hn (h (mem_sup_right (mem_span_singleton_self _)))))
    have := D.minimum
    apply Submodule.eq_top_of_finrank_eq
    have hh := finrank_le (D.hall ⊔ F₃ ∙ y)
    rw [dimV] at hh ⊢
    omega
  obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp (he.ge (show x ∈ ⊤ from mem_top))
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hw
  exact hx (by rw [mulVec_add,mulVec_smul,h i hi,smul_zero,add_zero];exact D.gap_at hi hu)

theorem hall_dim : finrank F₃ D.hall = 2 := by
  obtain ⟨i,hi,y,hy⟩ := D.spread
  have hh := D.hall.finrank_le
  rw [dimV] at hh
  have := D.minimum
  by_contra hn
  have he : D.hall = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [dimV];omega)
  exact hy (D.gap_at hi (he.ge mem_top))

theorem resolve (h : ∀ i ∈ t, D.gap i k *ᵥ y = 0) : y = 0 := by
  obtain ⟨i,hi,j,hj,hik,hjk,hij⟩ := D.two
  obtain ⟨r,q,hx⟩ := (D.note_pair hi hj hik hjk hij).expand D.hall_dim
    ⟨_,mem_hull _ (D.regulars hi),rfl⟩ ⟨_,mem_hull _ (D.regulars hj),rfl⟩ (D.audible h)
  have he := h i hi
  rw [hx,mulVec_add,mulVec_smul,mulVec_smul,D.on_v hi (mem_hull _ (D.regulars hi)),
    D.on_v hi (mem_hull _ (D.regulars hj)),D.value hi D.hk (D.regulars hj),
    ite_eq_right hij.symm,ite_eq_right hjk,sub_zero,zero_smul,smul_zero,add_zero] at he
  rw [(smul_eq_zero_iff_left (smul_ne_zero (D.loud hi D.hk hik) D.hv')).mp he,
    zero_smul,zero_add] at hx
  have hu := h j hj
  rw [hx,mulVec_smul,D.on_v hj (mem_hull _ (D.regulars hj))] at hu
  rw [hx,(smul_eq_zero_iff_left (smul_ne_zero (D.loud hj D.hk hjk) D.hv')).mp hu,zero_smul]

theorem hush (hi : i ∈ t) (hX : X ∈ D.atPoint D.pos) (hw : w ∈ P) :
    D.gap i k *ᵥ X *ᵥ D.input k *ᵥ w = D.delta i k X • w := by
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (D.shift hi D.hk hw)
  have hh : X *ᵥ D.input i *ᵥ w = X *ᵥ D.input k *ᵥ w := by
    rw [← sub_eq_zero,← mulVec_sub,← hr,mulVec_smul,show X *ᵥ D.pos = 0 from hX.2,smul_zero]
  rw [← D.sound hi D.hk hw hX.1,Unison.gap,sub_mulVec,hh]

theorem loud_dim (hi : i ∈ t) (hX : X ∈ D.atPoint D.pos) (hl : D.delta i k X ≠ 0) :
    finrank F₃ (D.gap i k).mulVecLin.ker ≤ 1 := by
  have hp : P ≤ (D.gap i k).mulVecLin.range := by
    intro w hw
    exact ⟨(D.delta i k X)⁻¹ • X *ᵥ D.input k *ᵥ w,by
      rw [mulVecLin_apply,mulVec_smul,D.hush hi hX hw,inv_smul_smul₀ hl]⟩
  have hu := finrank_mono hp
  rw [D.plane] at hu
  have hh := (D.gap i k).mulVecLin.finrank_range_add_finrank_ker
  rw [dimV] at hh
  exact Nat.le_of_add_le_add_left (show 2 + finrank F₃ (D.gap i k).mulVecLin.ker ≤ 2 + 1 from
    (Nat.add_le_add_right hu _).trans hh.le)

theorem quiet (hi : i ∈ t) (hX : X ∈ D.atPoint D.pos) (hl : D.delta i k X ≠ 0)
    (hY : Y ∈ D.atPoint D.pos) (hz : D.delta i k Y = 0)
    (hj : j ∈ t) : D.delta j k Y = 0 := by
  let L := (D.gap i k).mulVecLin.ker
  by_contra hn
  have hh : P ≤ L.map (D.gap j k).mulVecLin := by
    intro w hw
    have hu : Y *ᵥ D.input k *ᵥ w ∈ L := by
      change D.gap i k *ᵥ Y *ᵥ D.input k *ᵥ w = 0
      rw [D.hush hi hY hw,hz,zero_smul]
    exact ⟨_,L.smul_mem (D.delta j k Y)⁻¹ hu,by
      rw [mulVecLin_apply,mulVec_smul,D.hush hj hY hw,inv_smul_smul₀ hn]⟩
  exact Nat.not_succ_le_self _ (D.plane.ge.trans ((finrank_mono hh).trans
    ((Submodule.finrank_map_le _ _).trans (D.loud_dim hi hX hl))))

theorem no_loud (hm : D.mark m) (hi : i ∈ t) (hX : X ∈ D.atPoint D.pos) :
    D.delta i k X = 0 := by
  by_contra hl
  let F := pairing (D.test i k)
  have he := dim_map F (D.atPoint D.pos)
  have hh := (Submodule.map F (D.atPoint D.pos)).finrank_le
  rw [finrank_self] at hh
  have hd : 2 ≤ finrank F₃ (D.atPoint D.pos) := D.two_hidden hm
  obtain ⟨Y,hY,hn⟩ := nonzero_of_dim (A := D.atPoint D.pos ⊓ F.ker) (by omega)
  have hz : D.delta i k Y = 0 := by rw [Unison.delta,trace_mul_comm];exact hY.2
  have hy : D.source k ≤ Y.mulVecLin.ker := by
    rw [← D.image D.hk]
    rintro _ ⟨w,hw,rfl⟩
    change Y *ᵥ D.input k *ᵥ w = 0
    refine D.resolve fun j hj => ?_
    rw [D.hush hj hY.1 hw,D.quiet hi hX hl hY.1 hz hj,zero_smul]
  have hp : D.pos ∉ D.source k := by
    rw [← D.image D.hk]
    rintro ⟨w,hw,hw'⟩
    rw [mulVecLin_apply] at hw'
    have h := D.hush hi hX hw
    rw [hw',show X *ᵥ D.pos = 0 from hX.2,mulVec_zero] at h
    exact D.pos_ne (by rw [← hw',(smul_eq_zero_iff_right hl).mp h.symm,mulVec_zero])
  have ht := finrank_lt_finrank_of_lt (show D.source k < Y.mulVecLin.ker from
    lt_of_le_not_ge hy (fun h => hp (h hY.1.2)))
  rw [D.source_dim (D.regulars D.hk)] at ht
  have he' : Y.mulVecLin.ker = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    have := Y.mulVecLin.ker.finrank_le
    rw [dimV] at this ⊢
    omega
  apply hn
  apply Matrix.mulVec_injective
  funext x
  rw [zero_mulVec]
  exact he'.ge mem_top

end Concert

end

namespace Sextet

variable (D : Sextet a b c P s f)
include D

abbrev wing (D : Sextet a b c P s f) (x : V F₃) := D.host.comap (rowFan x)

theorem wing_live (hy : y ∈ D.wing x) : dy y x ∈ D.host := by
  rwa [wing,Submodule.mem_comap,rowFan_apply] at hy

theorem wing_dim {H : Family F₃} (hH : H ≤ D.host) (hd : 2 ≤ finrank F₃ H)
    (hQ : finrank F₃ Q = 2) (he : ∀ X ∈ H, Q ≤ X.mulVecLin.ker)
    (hx : x ∈ normal Q) (hx' : x ≠ 0) : 2 ≤ finrank F₃ (D.wing x) := by
  have hh : H ≤ byRows (normal Q) := fun X hX => mem_rows.mpr fun k =>
    normal_mem.mpr fun u hu => congrFun (show X *ᵥ u = 0 from he X hX hu) k
  have hl : H ≤ (D.wing x).map (rowFan x) := by
    intro X hX
    by_cases hz : X = 0
    · rw [hz];exact zero_mem _
    obtain ⟨y,z,hy,_,rfl⟩ := as_dy (pure_rows (normal_line hQ) hh _ hX hz)
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp (Twin.line_of_mem (normal_line hQ).le hx hx'
      ((dy_rows_iff hy).mp (hh hX)))
    refine ⟨r • y,?_,by rw [rowFan_apply,dy,dy,smul_vecMulVec,vecMulVec_smul]⟩
    change rowFan x (r • y) ∈ D.host
    rw [rowFan_apply,dy,smul_vecMulVec,← vecMulVec_smul]
    exact hH hX
  exact hd.trans ((finrank_mono hl).trans (Submodule.finrank_map_le _ _))

theorem sees (hi : i ∈ D.planePart) (hi' : i ∈ D.away Q)
    (hQ : finrank F₃ Q = 2) (hx : x ∈ normal Q) (hx' : x ≠ 0) :
    x ⬝ᵥ D.lead i ≠ 0 := by
  intro he
  apply hi'.2
  rw [D.generated hi,span_singleton_le_iff_mem]
  apply (normal_normal Q).le
  refine normal_mem.mpr fun z hz => ?_
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp (Twin.line_of_mem (normal_line hQ).le hx hx' hz)
  rw [dotProduct_smul,dotProduct_comm,he,smul_zero]

theorem flag_cols {B : M F₃} (hB : f ᵥ* B = 0) : B ∈ byCols P := by
  refine mem_cols.mpr fun j => (normal_normal P).le ?_
  rw [D.hf,normal_mem]
  intro y hy
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hy
  rw [dotProduct_smul,dotProduct_comm,show f ⬝ᵥ Bᵀ j = 0 from congrFun hB j,smul_zero]

theorem match_output (hi : i ∈ D.painted) (hn : n ∈ D.painted)
    (he : D.source i = D.source n) (hx : x ⬝ᵥ D.lead n ≠ 0)
    {r : F₃} (hr : r • D.label n = D.label i) :
    c i - r • c n ∈ rectangle P (normal (D.wing x)) := by
  refine ⟨D.flag_cols (by rw [vecMul_sub,vecMul_smul];exact sub_eq_zero.mpr hr.symm),
    mem_rows.mpr fun k => normal_mem.mpr fun y hy => ?_⟩
  obtain ⟨F,hF⟩ := D.interpolate D.hf (D.wing_live hy)
  obtain ⟨t,ht⟩ := mem_span_singleton.mp ((D.generated hn.1).le (he.le (D.point hi.1.1).1))
  have ht' : t ≠ 0 := fun h => (D.point hi.1.1).2 (by rw [← ht,h,zero_smul])
  have hu := hF i hi.1
  change F (dy (D.lead i) (D.label i)) = c i *ᵥ dy y x *ᵥ D.lead i at hu
  rw [← hr,← ht,dy,smul_vecMulVec,vecMulVec_smul,map_smul,map_smul,
    ← dy,show F (dy (D.lead n) (D.label n)) = c n *ᵥ dy y x *ᵥ D.lead n from hF n hn.1,
    mulVec_smul,mulVec_smul] at hu
  have hh := (smul_right_injective _ ht') hu
  rw [dy_project,mulVec_smul,mulVec_smul,smul_comm r] at hh
  have hv : (c i - r • c n) *ᵥ y = 0 := by
    rw [sub_mulVec,smul_mulVec,sub_eq_zero]
    exact ((smul_right_injective _ hx) hh).symm
  exact congrFun hv k

theorem ignore (hi : i ∈ D.planePart) (hi' : i ∉ D.painted)
    (hx : x ⬝ᵥ D.lead i ≠ 0) : c i ∈ rectangle P (normal (D.wing x)) := by
  refine ⟨D.flag_cols (D.flag_dead hi hi'),mem_rows.mpr fun k =>
    normal_mem.mpr fun y hy => ?_⟩
  have he := D.bare_silent D.hf hi hi' (z := dy y x *ᵥ D.lead i) ⟨_,D.wing_live hy,rfl⟩
  rw [dy_project,mulVec_smul] at he
  exact congrFun ((smul_eq_zero_iff_right hx).mp he) k

omit D in
theorem pencil_true (hx : x ∈ normal Q) (hx' : x ≠ 0) {c' : I → M F₃}
    (ht : Computes a b c' t (rectangle P (normal Q))) :
    byCols P ≤ hull c' t := by
  refine cols_le_iff.mpr fun p hp q => ?_
  have he := (ht (dy_rect hp hx)).left_space
  rw [cPart_dy hx'] at he
  exact cols_ray.mp he q

theorem pencil_clean (hm : m ∈ D.painted) (hp : D.source m ≤ Q)
    (hQ : finrank F₃ Q = 2) (hx : x ∈ normal Q) (hx' : x ≠ 0) :
    ∃ c' : I → M F₃, byCols P ≤ hull c' (D.away Q) ∧
      ∀ i ∈ D.away Q, i ∈ D.planePart → c' i ∈ rectangle P (normal (D.wing x)) := by
  by_cases hn : ∃ n ∈ D.painted, n ∈ D.away Q
  · obtain ⟨n,hn,hu⟩ := hn
    obtain ⟨y,hy⟩ := dual_vector ((D.flag_live D.hf hn.1.1).mpr hn.2)
    have he := (D.lens hQ).move (cols_sends inf_le_left) (D.picked_label y)
      (show trace (c n * dy y f) ≠ 0 by rw [D.read_label];exact ne_of_eq_of_ne hy one_ne_zero)
    refine ⟨_,(pencil_true hx hx' he).trans (hull_mono _ Set.sdiff_subset),fun i hi hi' => ?_⟩
    rw [Function.comp_apply,along_apply,trace_mul_comm,trace_mul_comm (dy y f),
      D.read_label,D.read_label]
    by_cases h : i ∈ D.painted
    · have hne : D.source n ≠ D.source m := fun e => hu.2 (e.le.trans hp)
      have hh := (D.two_only hm hn hne h).resolve_left (fun e => hi.2 (e.le.trans hp))
      obtain ⟨r,hr⟩ := mem_span_singleton.mp (D.uniform_axis hn h hh)
      rw [← hr,smul_dotProduct,smul_eq_mul,mul_div_cancel_right₀ _ (show D.label n ⬝ᵥ y ≠ 0 from
        ne_of_eq_of_ne hy one_ne_zero)]
      exact D.match_output h hn hh (D.sees hn.1 hu hQ hx hx') hr
    rw [label,D.flag_dead hi' h,zero_dotProduct,zero_div,zero_smul,sub_zero]
    exact D.ignore hi' h (D.sees hi' hi hQ hx hx')
  exact ⟨c,pencil_true hx hx' (D.lens hQ),fun i hi hi' =>
    D.ignore hi' (fun h => hn ⟨_,h,hi⟩) (D.sees hi' hi hQ hx hx')⟩

theorem no_wing (hm : m ∈ D.painted) (hp : D.source m ≤ Q)
    (hQ : finrank F₃ Q = 2) (hx : x ∈ normal Q) (hx' : x ≠ 0)
    (ht : t ⊆ D.regular) (ht' : 3 ≤ t.ncard) (htQ : ∀ i ∈ t, D.source i ≤ Q)
    (hh : 2 ≤ finrank F₃ (D.wing x)) : False := by
  obtain ⟨c',hc,hu⟩ := D.pencil_clean hm hp hQ hx hx'
  let u := D.regular \ t
  have he : hull c' (D.away Q) ≤ hull c' u ⊔ rectangle P (normal (D.wing x)) := by
    refine hull_le.mpr fun i hi => ?_
    by_cases h : i ∈ D.planePart
    · exact mem_sup_right (hu i hi h)
    exact mem_sup_left (mem_hull c' (show i ∈ u from ⟨⟨hi.1,h⟩,fun ht => hi.2 (htQ i ht)⟩))
  have hl := (finrank_mono (hc.trans he)).trans (dim_join _ _)
  rw [cols_dim,D.plane,rect_dim D.plane] at hl
  have hw : finrank F₃ (hull c' u) ≤ u.ncard := width_le _ _
  have hn := normal_dim (D.wing x)
  have hc' : u.ncard + t.ncard = 6 := (Set.ncard_sdiff_add_ncard_of_subset ht).trans D.six
  omega

theorem no_hidden (hm : m ∈ D.painted) (hp : D.source m ≤ Q) (hQ : finrank F₃ Q = 2)
    (ht : t ⊆ D.regular) (ht' : 3 ≤ t.ncard) (htQ : ∀ i ∈ t, D.source i ≤ Q)
    {H : Family F₃} (hH : H ≤ D.host) (hd : 2 ≤ finrank F₃ H)
    (he : ∀ X ∈ H, Q ≤ X.mulVecLin.ker) : False := by
  obtain ⟨x,hx,hx'⟩ := nonzero_of_dim (A := normal Q) (by rw [normal_line hQ];decide)
  exact D.no_wing hm hp hQ hx hx' ht ht' htQ (D.wing_dim hH hd hQ he hx hx')

end Sextet

section

variable {σ τ : I → F₃}

namespace Concert

variable (D : Concert a b c P s f m t σ τ k v z)
include D

theorem kill (hm : D.mark m) (hX : X ∈ D.atPoint D.pos) :
    D.source k ≤ X.mulVecLin.ker := by
  rw [← D.image D.hk]
  rintro _ ⟨w,hw,rfl⟩
  change X *ᵥ D.input k *ᵥ w = 0
  refine D.resolve fun i hi => ?_
  rw [D.hush hi hX hw,D.no_loud hm hi hX,zero_smul]

theorem impossible (hm : D.mark m) : False := by
  have hd : 2 ≤ finrank F₃ (D.atPoint D.pos) := D.two_hidden hm
  obtain ⟨X,hX,hX'⟩ := nonzero_of_dim (A := D.atPoint D.pos) (by omega)
  have he : finrank F₃ X.mulVecLin.ker ≤ 2 := by
    have hh := X.mulVecLin.ker.finrank_le
    rw [dimV] at hh
    by_contra hn
    have hu : X.mulVecLin.ker = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [dimV];omega)
    exact hX' (Matrix.mulVec_injective (by funext u;rw [zero_mulVec];exact hu.ge mem_top))
  have hs : D.source m ≤ D.source k := by
    rw [D.generated D.hm.1,Submodule.eq_of_le_of_finrank_le (D.kill hm hX)
      (by rw [D.source_dim (D.regulars D.hk)];exact he),span_singleton_le_iff_mem]
    exact hX.2
  refine D.no_hidden D.hm hs (D.source_dim (D.regulars D.hk)) (fun _ hi => D.regulars hi)
    D.many ?_ inf_le_left hd (fun _ hy => D.kill hm hy)
  intro i hi
  rw [← D.image hi]
  rintro _ ⟨w,hw,rfl⟩
  have hh : D.input k *ᵥ w ∈ D.source k := by rw [← D.image D.hk];exact ⟨_,hw,rfl⟩
  exact (Submodule.sub_mem_iff_left _ hh).mp
    (hs ((D.generated D.hm.1).ge (D.shift hi D.hk hw)))

end Concert

end

namespace Sextet

variable (D : Sextet a b c P s f)
include D

theorem mark_test (hm : D.mark m) :
    ∃ Z ∈ missing b s (D.classAt m), trace (b m*Z) ≠ 0 := by
  by_contra! h
  have hh : leaves a b P s ≤ (pairing (b m)).ker := by
    refine leaves_le.mpr fun Q hq Y hy => ?_
    change trace (b m * Y) = 0
    by_contra hn
    have hh := D.same_face hq (leaf_mem.mp hy ⟨hm.1.1.1,hn⟩)
    rw [← hh] at hy
    exact hn (h _ hy)
  obtain ⟨Y,hy,hn⟩ := hm.2
  exact hn (hh hy)

theorem one_more (hm : D.mark m) (hi : i ∈ D.classAt m) (him : i ≠ m) :
    ∃ k ∈ D.classAt m, k ≠ i ∧ k ≠ m ∧ D.classAt m = {m,i,k} := by
  have hs : ({m,i} : Set I) ⊆ D.classAt m :=
    Set.insert_subset (D.on_source hm.1.1.1 le_rfl) (Set.singleton_subset_iff.mpr hi)
  have he := Set.ncard_sdiff_add_ncard_of_subset hs
  rw [Set.ncard_pair him.symm] at he
  have ht : (D.classAt m).ncard = 3 :=
    (D.face_max hm.1).antisymm (D.hit_count hm.1 hm.2)
  obtain ⟨k,hk⟩ := (Set.ncard_pos (Set.toFinite _)).mp
    (show 0 < (D.classAt m \ {m,i}).ncard by omega)
  have hki : k ≠ i := fun h => hk.2 (Or.inr h)
  have hkm : k ≠ m := fun h => hk.2 (Or.inl h)
  refine ⟨k,hk.1,hki,hkm,(Set.eq_of_subset_of_ncard_le (Set.insert_subset
    (D.on_source hm.1.1.1 le_rfl) (Set.insert_subset hi (Set.singleton_subset_iff.mpr hk.1))) ?_).symm⟩
  rw [Set.ncard_insert_of_notMem (by simp [Ne.symm him,Ne.symm hkm]),Set.ncard_pair hki.symm,ht]

theorem test_power (_hm : D.mark m) (hZ : Z ∈ missing b s (D.classAt m))
    (hz : trace (b m * Z) ≠ 0) (hv : v ∈ P) (hv0 : v ≠ 0) :
    ∃ i ∈ D.classAt m, trace (b i * Z) ≠ 0 ∧ a i *ᵥ v ≠ 0 := by
  by_contra! h
  refine smul_ne_zero hz hv0 ?_
  rw [← D.sum_value hv]
  refine sum_eq_zero fun i hi => ?_
  by_cases hh : trace (b i * Z) = 0
  · rw [hh,zero_smul]
  rw [h _ (leaf_mem.mp hZ ⟨Set.mem_toFinset.mp hi,hh⟩) hh,mulVec_zero,mulVec_zero,smul_zero]

theorem project_label (hv : v ∈ P) (Y : M F₃) (y : V F₃) :
    (∑ i ∈ s.toFinset, trace (b i*Y) • (D.label i ⬝ᵥ y) • a i *ᵥ v) = 0 := by
  have hh := congrArg (fun U => U *ᵥ y) (D.sum_label D.hf hv Y)
  simp only [sum_mulVec,smul_mulVec,FiveLeaves.transit,dy_project,zero_mulVec] at hh
  exact hh

theorem test_full (hm : D.mark m) (hZ : Z ∈ missing b s (D.classAt m))
    (hz : trace (b m * Z) ≠ 0) (hi : i ∈ D.classAt m) : trace (b i * Z) ≠ 0 := by
  by_cases him : i = m
  · rwa [him]
  obtain ⟨k,hk,hki,hkm,he⟩ := D.one_more hm hi him
  obtain ⟨v,hv,hv',hu⟩ := D.zero_on (covers_linear (D.one_source hm.1.1) hk)
  intro h
  have hh : a m *ᵥ v ≠ 0 := by
    obtain ⟨l,hl,hl',hl''⟩ := D.test_power hm hZ hz hv hv'
    rcases he.le hl with he'|he'|he'
    · rwa [← show l = m from he']
    · exact (hl' (by rw [show l = i from he',h])).elim
    exact (hl'' (by rw [show l = k from he',hu])).elim
  obtain ⟨y,hy⟩ := dual_vector ((D.flag_live D.hf hm.1.1.1).mpr hm.1.2)
  have ht := D.project_label hv Z y
  rw [sum_eq_single_of_mem m (Set.mem_toFinset.mpr hm.1.1.1)] at ht
  · exact smul_ne_zero hz (smul_ne_zero (show D.label m ⬝ᵥ y ≠ 0 from
      ne_of_eq_of_ne hy one_ne_zero) hh) ht
  intro l hl hlm
  by_cases hh : trace (b l*Z) = 0
  · rw [hh,zero_smul]
  rcases he.le (leaf_mem.mp hZ ⟨Set.mem_toFinset.mp hl,hh⟩) with he'|he'|he'
  · exact (hlm he').elim
  · rw [show l = i from he',h,zero_smul]
  rw [show l = k from he',hu,smul_zero,smul_zero]

theorem pale (hm : D.mark m) (hi : i ∈ D.classAt m) (hi' : i ∉ D.painted)
    (hv : v ∈ P) (he : a m *ᵥ v = 0)
    (hl : l ∈ D.painted) (hl' : D.source l = D.source m) : a l *ᵥ v = 0 := by
  obtain ⟨k,hk,hki,hkm,ht⟩ := D.one_more hm hi (fun h => hi' (h ▸ hm.1))
  have hlm : l ∈ D.classAt m := D.on_source hl.1.1 hl'.le
  rcases ht.le hlm with hu|hu|hu
  · rw [show l = m from hu,he]
  · exact (hi' ((show l = i from hu) ▸ hl)).elim
  obtain ⟨Z,hZ,hz⟩ := D.mark_test hm
  obtain ⟨y,hy⟩ := dual_vector ((D.flag_live D.hf hl.1.1).mpr hl.2)
  have hh := D.project_label hv Z y
  rw [sum_eq_single_of_mem l (Set.mem_toFinset.mpr hl.1.1)] at hh
  · exact (smul_eq_zero_iff_right (show D.label l ⬝ᵥ y ≠ 0 from ne_of_eq_of_ne hy one_ne_zero)).mp
      ((smul_eq_zero_iff_right (D.test_full hm hZ hz hlm)).mp hh)
  intro j hj hjl
  by_cases hh : trace (b j * Z) = 0
  · rw [hh,zero_smul]
  rcases ht.le (leaf_mem.mp hZ ⟨Set.mem_toFinset.mp hj,hh⟩) with hj'|hj'|hj'
  · rw [show j = m from hj',he,smul_zero,smul_zero]
  · rw [show j = i from hj',label,D.flag_dead (covers_linear (D.one_source hm.1.1) hi) hi',
      zero_dotProduct,zero_smul,smul_zero]
  exact (hjl ((show j = k from hj').trans (show l = k from hu).symm)).elim

theorem on_shade (hm : m ∈ D.painted) (hn : n ∈ D.painted)
    (hne : D.source n ≠ D.source m) (hy : D.label n ⬝ᵥ y = 0)
    (hv : v ∈ P) (he : ∀ i ∈ D.painted, D.source i = D.source m → a i *ᵥ v = 0)
    (Y : M F₃) :
    (∑ i ∈ D.regular.toFinset, trace (b i*Y) • (D.label i ⬝ᵥ y) • a i *ᵥ v) = 0 := by
  rw [← D.project_label hv Y y]
  refine sum_subset (fun _ hi => Set.mem_toFinset.mpr (Set.mem_toFinset.mp hi).1) ?_
  intro i hi hu
  have hh : i ∈ D.planePart := by_contra fun h => hu (Set.mem_toFinset.mpr ⟨Set.mem_toFinset.mp hi,h⟩)
  by_cases h : i ∈ D.painted
  · rcases D.two_only hm hn hne h with hi'|hi'
    · rw [he _ h hi',smul_zero,smul_zero]
    obtain ⟨r,hr⟩ := mem_span_singleton.mp (D.uniform_axis hn h hi')
    rw [← hr,smul_dotProduct,hy,smul_zero,zero_smul,smul_zero]
  rw [label,D.flag_dead hh h,zero_dotProduct,zero_smul,smul_zero]

end Sextet

variable {σ τ : I → F₃}

namespace Unison

variable (D : Unison a b c P s f m t σ τ)
include D

theorem score_y (hi : i ∈ t) (v y : V F₃) :
    D.cost i • (D.label i ⬝ᵥ y) • a i *ᵥ v = (D.note ⬝ᵥ y) • D.input i *ᵥ v := by
  have hh := congrArg (fun M => M *ᵥ y) (D.score hi v)
  simp only [FiveLeaves.transit,smul_mulVec,dy_project] at hh
  rw [input,smul_mulVec]
  exact hh

theorem fixed_input (hn : n ∈ D.painted) (hp : D.label n ∉ F₃ ∙ D.note)
    (hv : v ∈ P) (he : ∀ i ∈ D.painted, D.source i = D.source m → a i *ᵥ v = 0)
    (hi : i ∈ t) (hk : k ∈ t) : D.input i *ᵥ v = D.input k *ᵥ v := by
  have ha : Apart F₃ D.note (D.label n) := ⟨D.note_ne,hp⟩
  obtain ⟨y,hy,hy'⟩ := Sextet.dual ha.symm.2
  have hh := D.on_shade D.hm hn (fun h => hp (D.uniform_axis D.hm hn h)) hy hv he (D.test i k)
  rw [D.select hi hk (fun _ _ => rfl),D.score_y hi,D.score_y hk,sub_eq_zero] at hh
  exact smul_right_injective _ hy' hh

theorem fully (hm : D.mark m) (hn : n ∈ D.painted) (hp : D.label n ∉ F₃ ∙ D.note)
    (ht : 3 ≤ t.ncard) : D.classAt m ⊆ D.painted := by
  intro i hi
  by_contra hu
  obtain ⟨k,hk⟩ := (Set.ncard_pos (Set.toFinite _)).mp (show 0 < t.ncard by omega)
  obtain ⟨v,hv,hv',he⟩ := D.zero_on hm.1.1
  have h : Concert a b c P s f m t σ τ k v (D.input k *ᵥ v) :=
    ⟨D,ht,hk,hv,hv',fun _ hj =>
      D.fixed_input hn hp hv (fun _ hl hl' => D.pale hm hi hu hv he hl hl') hj hk⟩
  exact h.impossible hm

end Unison

end

end Lemmata.MatmulRank23.Ternary.Splice
