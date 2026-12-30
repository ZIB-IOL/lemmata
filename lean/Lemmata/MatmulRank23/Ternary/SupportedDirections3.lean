module

public import Lemmata.MatmulRank23.Ternary.BlockProjection3
public import Lemmata.MatmulRank23.Ternary.SupportedDirections2

/-!
# Directions supporting independent tests (3 of 3)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary.Splice

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

section

variable {K I : Type} [Field K] [Fintype I] {A Z B C N : Space K I}
    {x y z w u v : I → K} {i j k l r : I}
variable {a b c : I → M K} {X Y Z : M K}
    {P Q L : Lines K} {S T : Family K} {p q r x y z : V K} {s t u : Set I}

open Side

section

open High

namespace FiveLeaves

variable {a b c : I → M F₃} {P : Lines F₃} {X Y Z : M F₃}
    (j : F₃ →+* K) (H : View (upList j a) (upList j b) (upList j c) (grow j P) s p q)
    (D : FiveLeaves a b c P s)
variable {f v : V F₃}

theorem hit_joint (hf : normal P = F₃ ∙ f) {i : D.planePart}
    {w : D.planePart → F₃} (hw : synth (D.joint f) D.planePart w = 0)
    (hi : w i ≠ 0) : i.val ∈ active b (leaves a b P s) := by
  let j := extension F₃
  obtain ⟨p,q,H⟩ := view (extend j D.toFrame)
  obtain ⟨d,z,hd,hz,he,hz'⟩ := D.lift_test j H hf hw
  obtain ⟨u,_,r,hr,t,ht,h⟩ := D.supported_decomposition j H hz'
    (fun k hk => congrFun hz ⟨_,hk⟩)
  let i' : s := ⟨i.val,i.property.1⟩
  have hh : z i' ≠ 0 := by
    intro hn
    have hu : d i * z i' = j (w i) := congrFun he i
    rw [hn,mul_zero] at hu
    exact hi (j.injective (hu.symm.trans (map_zero j).symm))
  rw [← active_up j]
  by_contra hn
  have hz0 {r : s → AlgebraicClosure F₃} (hr : r ∈ H.D) : r i' = 0 := by
    rw [← all_leaves j H (D.rigid j H).2.1] at hr
    obtain ⟨Y,hy,rfl⟩ := hr
    exact by_contra fun hh => hn ⟨Y,hy,hh⟩
  exact hh (by rw [h,Pi.add_apply,Pi.mul_apply,hz0 hr,hz0 ht,mul_zero,zero_add])

theorem duplicate (hf : normal P = F₃ ∙ f) (hi : i ∈ D.painted)
    (hk : k ∈ D.painted) (hne : i ≠ k)
    (he : D.joint f i ∈ F₃ ∙ D.joint f k) : i ∈ active b (leaves a b P s) := by
  let u : D.planePart := ⟨i,hi.1⟩
  let v : D.planePart := ⟨k,hk.1⟩
  have huv : u ≠ v := fun h => hne (congrArg Subtype.val h)
  obtain ⟨r,hr⟩ := mem_span_singleton.mp he
  refine D.hit_joint (i := u) hf (w := Pi.single u 1 - Pi.single v r) ?_
    (by simp [Pi.single_eq_of_ne huv])
  rw [map_sub]
  simp [synth,onSet,u,v,hr]

theorem hit_count (hi : i ∈ D.painted) (hh : i ∈ active b (leaves a b P s)) :
    3 ≤ (Side.face a P s (D.source i)).ncard := by
  let L := D.source i
  let t := Side.face a P s L
  let E := missing b s t
  have ht : i ∈ t := D.on_source hi.1.1 le_rfl
  have hl := D.one_source hi.1
  have hz : E ≠ ⊥ := by
    intro he
    have hu : leaves a b P s ≤ (pairing (b i)).ker := by
      refine leaves_le.mpr fun Q hq Y hy => ?_
      change trace (b i * Y) = 0
      by_contra hn
      have hh := D.same_face hq (leaf_mem.mp hy ⟨hi.1.1,hn⟩)
      change L = Q at hh
      rw [← hh] at hy
      exact hn (by rw [show Y = 0 from (Submodule.mem_bot _).mp (he.le hy),mul_zero,trace_zero])
    obtain ⟨Y,hy,hn⟩ := hh
    exact hn (hu hy)
  have he : finrank F₃ (rightDirs E) ≠ 0 := by
    intro h
    have hh := (right_min (S := E) (Q := rightDirs E)).mp le_rfl
    have hu := finrank_mono hh
    rw [rows_dim,h,mul_zero] at hu
    exact hz (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hu))
  have hs : rectangle P (rightDirs E) < hull c t := by
    refine lt_of_le_not_ge (D.computes.supported_rect D.plane t) fun h => ?_
    have ht' : c i ∈ byCols P := (h (mem_hull c ht)).1
    rw [← perp_perp (byCols P),← inactive] at ht'
    exact ht' hi.2.2
  have hu := (finrank_lt_finrank_of_lt hs).trans_le (width_le _ _)
  rw [rect_dim D.plane] at hu
  change 3 ≤ t.ncard
  exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.one_le_iff_ne_zero.mpr he)) hu)

theorem under_plane {Q : Lines F₃}
    (hq : finrank F₃ Q = 2)
    (ht : t = {i ∈ D.planePart | D.source i ≤ Q}) (hh : 5 ≤ D.regular.ncard)
    (hz : 8 ≤ t.ncard) :
    ∃ x ∈ normal Q, ∃ z, dy z x ∈ hull b D.regular ∧ z ≠ 0 ∧ x ≠ 0 := by
  let u := D.planePart \ t
  let R := rightDirs (missing b s u)
  have hn := Set.ncard_sdiff_add_ncard_of_subset (show t ⊆ D.planePart from
    ht.le.trans (Set.sep_subset _ _))
  have hh' := Set.ncard_sdiff_add_ncard_of_subset (show D.planePart ⊆ s from fun _ hi => hi.1)
  have hs := D.size
  change (s \ D.planePart).ncard + _ = _ at hh'
  change 5 ≤ (s \ D.planePart).ncard at hh
  have hc : u.ncard ≤ 5 := by unfold u;omega
  have hr := (finrank_mono (D.computes.supported_rect D.plane u)).trans ((width_le _ _).trans hc)
  rw [rect_dim D.plane] at hr
  have hm := normal_dim R
  change 2 * finrank F₃ R ≤ _ at hr
  have hr' : 2 * finrank F₃ R ≤ 5 := hr
  have he : finrank F₃ R ≤ 2 := by_contra fun hh =>
    Nat.not_succ_le_self 5 ((Nat.mul_le_mul_left 2 (Nat.lt_of_not_ge hh)).trans hr')
  have he' : 0 < finrank F₃ (normal R) := by
    by_contra! h
    exact Nat.not_succ_le_self 2 (hm.ge.trans ((Nat.add_le_add he h).trans (add_zero _).le))
  obtain ⟨z,hz,hz'⟩ := nonzero_of_dim he'
  obtain ⟨x,hx,hx'⟩ := nonzero_of_dim (A := normal Q) ((normal_line hq).ge)
  refine ⟨x,hx,z,?_,hz',hx'⟩
  suffices hh : leaves a b P s ≤ (pairing (dy z x)).ker by
    rw [← perp_perp (hull b D.regular),mem_perp]
    intro Y hy
    rw [D.linear_eq] at hh
    exact hh hy
  refine leaves_le.mpr fun L hl Y hy => ?_
  by_cases h : L ≤ Q
  · have hh : dy z x ∈ perp (byCols Q) := by
      rw [perp_cols];exact dy_rows hx _
    exact mem_perp.mp hh _ (cols_sub h (D.long_block hl rfl hy))
  have he : missing b s (Side.face a P s L) ≤ byRows R := by
    refine le_trans (leaf_mono ?_) ((right_min (S := missing b s u)).mp le_rfl)
    intro i hi
    exact ⟨covers_linear hl hi,fun hh => h ((D.same_face hl hi).ge.trans (ht.le hh).2)⟩
  have hu : dy z x ∈ perp (byRows R) := by rw [perp_rows];exact dy_cols hz _
  exact mem_perp.mp hu _ (he hy)

end FiveLeaves

end

/-- The five-position remainder. -/
structure Ribbon (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃) : Prop
    extends FiveLeaves a b c P s where
  five : toFiveLeaves.regular.ncard = 5
  hf : normal P = F₃ ∙ f

section

variable {a b c : I → M F₃} {P Q L : Lines F₃} {X Y Z : M F₃}
    {f x y z u v w : V F₃} {m n o : I}

namespace FiveLeaves

variable (D : FiveLeaves a b c P s)

theorem point_nonzero (hi : i ∈ D.regular) (hv : v ∈ P) (hv0 : v ≠ 0) : a i *ᵥ v ≠ 0 := by
  intro he
  have hh := dim_map (a i).mulVecLin P
  rw [D.plane,show finrank F₃ (P.map (a i).mulVecLin) = 2 from D.source_dim hi] at hh
  have hh' : P ⊓ (a i).mulVecLin.ker = ⊥ := Submodule.finrank_eq_zero.mp
    (by change 2 + finrank F₃ (P ⊓ (a i).mulVecLin.ker : Lines F₃) = 2 at hh;omega)
  exact hv0 ((Submodule.mem_bot _).mp (hh'.le ⟨hv,he⟩))

def labelSum (D : FiveLeaves a b c P s) (f : V F₃) (v : V F₃) : M F₃ →ₗ[F₃] M F₃ where
  toFun Y := ∑ i ∈ D.regular.toFinset, trace (b i*Y) • D.transit f i v
  map_add' Y Z := by simp only [Matrix.mul_add,trace_add,add_smul,sum_add_distrib]
  map_smul' r Y := by simp only [RingHom.id_apply,Matrix.mul_smul,trace_smul,
    smul_eq_mul,mul_smul,smul_sum]

theorem labelSum_eq (f : V F₃) (v : V F₃) (Y : M F₃) : D.labelSum f v Y =
    ∑ i ∈ D.regular.toFinset, trace (b i*Y) • D.transit f i v := rfl

theorem sum_labels (hf : normal P = F₃ ∙ f) (hv : v ∈ P) (Y : M F₃) (ht : t ⊆ D.planePart)
    (he : ∀ i ∈ D.planePart, i ∉ t → D.transit f i v = 0) :
    D.labelSum f v Y ∈ hull (D.joint f) t := by
  have hh := D.sum_label hf hv Y
  have hs : D.regular.toFinset ⊆ s.toFinset :=
    fun m hm => Set.mem_toFinset.mpr (Set.mem_toFinset.mp hm).1
  rw [← sum_sdiff hs] at hh
  rw [labelSum_eq,eq_neg_of_add_eq_zero_right hh]
  apply neg_mem
  apply sum_mem
  intro m hm
  obtain ⟨hr,he'⟩ := mem_sdiff.mp hm
  have hs := Set.mem_toFinset.mp hr
  have hn : m ∈ D.planePart := by_contra fun h => he' (Set.mem_toFinset.mpr ⟨hs,h⟩)
  by_cases hm : m ∈ t
  · obtain ⟨r,hr⟩ := D.read_lead (ht hm) hv
    rw [FiveLeaves.transit,← hr,dy,smul_vecMulVec]
    exact smul_mem _ _ (smul_mem _ _ (mem_hull (D.joint f) hm))
  rw [he _ hn hm,smul_zero]
  exact zero_mem _

end FiveLeaves

namespace Ribbon

variable (D : Ribbon a b c P s f)

abbrev network (D : Ribbon a b c P s f) := hull (D.joint f) D.planePart
abbrev label (D : Ribbon a b c P s f) := D.flag f
abbrev host (D : Ribbon a b c P s f) := hull b D.regular
abbrev drop (D : Ribbon a b c P s f) := perp (hull b D.spare)

theorem network_le : finrank F₃ D.network ≤ 3 := by
  have hh := D.joint_width (D.hf.ge (mem_span_singleton_self f))
  rw [D.five] at hh
  change width _ _ ≤ 3
  omega

theorem ridge_size : 4 ≤ D.ridge.ncard := by
  have he : D.regular ⊆ D.ridge ∪ D.spare :=
    (Set.inter_union_sdiff _ _).ge
  have := (Set.ncard_mono he).trans (Set.ncard_union_le _ _)
  have := D.one_spare
  have := D.five
  omega

theorem drop_large : 8 ≤ finrank F₃ D.drop := by
  have hh := dim_perp_hull b D.spare
  have := (width_le b D.spare).trans D.one_spare
  unfold drop;omega

theorem tag (hi : i ∈ D.ridge) : D.label i ≠ 0 :=
  (D.flag_live D.hf hi.1.1).mpr hi.2

theorem drop_vanish (hy : Y ∈ D.drop) (hi : i ∈ D.regular) (hi' : i ∉ D.ridge) :
    trace (b i*Y) = 0 := mem_perp_hull.mp hy _ ⟨hi,fun hh => hi' ⟨hi,hh⟩⟩

theorem ridge_cancel
    (hy : Y ∈ D.drop) (hv : v ∈ P) (hX : X ∈ D.host)
    (hh : (∑ i ∈ D.regular.toFinset, trace (b i*Y) • D.transit f i v) = 0) :
    (∑ i ∈ D.ridge.toFinset, trace (b i*Y) • (c i *ᵥ X *ᵥ a i *ᵥ v)) =
      trace (X*Y) • v := by
  obtain ⟨F,hF⟩ := D.interpolate D.hf hX
  rw [← D.aligned_sum D.hf hv hF Y]
  simp only [smul_sub,sum_sub_distrib,← map_smul F,← map_sum F,hh,map_zero,sub_zero]
  exact sum_subset (fun _ hi => Set.mem_toFinset.mpr (Set.mem_toFinset.mp hi).1)
    fun _ hi he => by rw [D.drop_vanish hy (Set.mem_toFinset.mp hi)
      (fun hi => he (Set.mem_toFinset.mpr hi)),zero_smul]

abbrev stack (D : Ribbon a b c P s f) := D.labelSum f

theorem stack_eq (v : V F₃) (Y : M F₃) : D.stack v Y =
    ∑ i ∈ D.regular.toFinset, trace (b i*Y) • D.transit f i v := rfl

theorem sum_net (hv : v ∈ P) (Y : M F₃) (ht : t ⊆ D.planePart)
    (he : ∀ i ∈ D.planePart, i ∉ t → D.transit f i v = 0) :
    D.stack v Y ∈ hull (D.joint f) t :=
  D.sum_labels D.hf hv Y ht he

theorem closed (hv : v ∈ P) (Y : M F₃) : D.stack v Y ∈ D.network :=
  D.sum_net hv Y (Set.Subset.refl _) (fun _ hi he => (he hi).elim)

theorem picked {E : Type} [AddCommGroup E] [Module F₃ E] {T : I → E}
    (hi : i ∈ D.regular) (hT : ∀ Y : M F₃, ∑ k ∈ D.regular.toFinset, trace (b k*Y) • T k = 0)
    (hi' : T i ≠ 0) (hk : k ∈ D.regular) (hne : k ≠ i) :
    ∃ Y : M F₃, trace (b k*Y) ≠ 0 ∧ ∀ l ∈ D.regular, l ≠ k → l ≠ i → trace (b l*Y) = 0 := by
  let t := D.regular \ {i}
  have hh : b i ∈ hull b t := by
    by_contra hn
    obtain ⟨Y,hy,hy'⟩ := separator hn
    have hu := hT Y
    rw [sum_eq_single_of_mem i (Set.mem_toFinset.mpr hi) (fun n hn hn' => by
      rw [mem_perp_hull.mp hy _ ⟨Set.mem_toFinset.mp hn,hn'⟩,zero_smul])] at hu
    exact hi' ((smul_eq_zero_iff_right hy').mp hu)
  have he : D.host ≤ hull b t := by
    refine hull_le.mpr fun n hn => ?_
    by_cases h : n = i
    · rwa [h]
    exact mem_hull _ ⟨hn,h⟩
  have hw : b k ∉ hull b (t \ {k}) := by
    intro hn
    have hl : hull b t ≤ hull b (t \ {k}) := by
      refine hull_le.mpr fun n hn' => ?_
      by_cases h : n = k
      · rwa [h]
      exact mem_hull _ ⟨hn',h⟩
    have ht : width b D.regular ≤ (t \ {k}).ncard :=
      (finrank_mono (he.trans hl)).trans (width_le _ _)
    rw [D.regular_width,Set.ncard_sdiff_singleton_of_mem (show k ∈ t from ⟨hk,hne⟩),
      Set.ncard_sdiff_singleton_of_mem hi,D.five] at ht
    omega
  obtain ⟨Y,hy,hy'⟩ := separator hw
  exact ⟨_,hy',fun l hl hlk hli => mem_perp_hull.mp hy _ ⟨⟨hl,hli⟩,hlk⟩⟩

theorem two_only (T : I → M F₃) (hi : i ∈ D.regular)
    (hk : k ∈ D.regular) (hne : k ≠ i)
    (he : ∀ l ∈ D.regular, l ≠ k → l ≠ i → trace (b l*Y) = 0) :
    (∑ l ∈ D.regular.toFinset, trace (b l*Y) • T l) =
      trace (b k*Y) • T k + trace (b i*Y) • T i := by
  rw [← add_sum_erase _ _ (Set.mem_toFinset.mpr hk),sum_eq_single_of_mem i
    (mem_erase.mpr ⟨hne.symm,Set.mem_toFinset.mpr hi⟩) (fun l hl hli => by
      rw [he l (Set.mem_toFinset.mp (mem_erase.mp hl).2) (mem_erase.mp hl).1 hli,zero_smul])]

theorem flat_all {T : I → M F₃}
    (hi : i ∈ D.regular) (hT : ∀ Y : M F₃, ∑ k ∈ D.regular.toFinset, trace (b k*Y) • T k = 0)
    (hi' : T i ≠ 0) (hk : k ∈ D.regular) : T k ∈ F₃ ∙ T i := by
  by_cases he : k = i
  · rw [he];exact mem_span_singleton_self _
  obtain ⟨Y,hy,hh⟩ := D.picked hi hT hi' hk he
  have h := hT Y
  rw [D.two_only _ hi hk he hh] at h
  exact ((F₃ ∙ T i).smul_mem_iff hy).mp (by
    rw [eq_neg_of_add_eq_zero_left h];exact neg_mem (smul_mem _ _ (mem_span_singleton_self _)))

theorem tag_live (hi : i ∈ D.ridge) (hv : v ∈ P) (hv0 : v ≠ 0) : D.transit f i v ≠ 0 := by
  intro he
  have hh : (D.transit f i v).rank = 1 :=
    dy_rank (D.point_nonzero hi.1 hv hv0) (D.tag hi)
  rw [he,rank_zero] at hh
  contradiction

theorem no_lone (_hi : i ∈ D.ridge) : ∃ o ∈ D.painted, D.label o ∉ F₃ ∙ D.label i ∨
    ∃ k ∈ D.ridge, D.label k ∉ F₃ ∙ D.label i := by
  obtain ⟨m,hm,hm',_⟩ := D.marked
  obtain ⟨o,ho,he⟩ : ∃ o ∈ s, D.label o ∉ F₃ ∙ D.label i := by
    by_contra! h
    have := (D.full_flag D.hf).ge.trans ((finrank_mono ((scan_le f).mpr h)).trans
      (Twin.one _ _))
    omega
  have hh := (D.flag_live D.hf ho).mp (fun h => he (by rw [label,h];exact zero_mem _))
  by_cases hu : o ∈ D.planePart
  · exact ⟨_,⟨hu,hh⟩,Or.inl he⟩
  exact ⟨_,⟨hm,hm'⟩,Or.inr ⟨_,⟨⟨ho,hu⟩,hh⟩,he⟩⟩

theorem fiber_small (hi : i ∈ D.ridge)
    (hu : ∀ k ∈ D.ridge, D.label k ∈ F₃ ∙ D.label i) :
    finrank F₃ (D.network ⊓ byRows (F₃ ∙ D.label i) : Family F₃) ≤ 2 := by
  obtain ⟨o,ho,he|⟨k,hk,h⟩⟩ := D.no_lone hi
  · have hh := finrank_lt_finrank_of_lt (lt_of_le_not_ge
      (show D.network ⊓ byRows (F₃ ∙ D.label i) ≤ D.network from inf_le_left) (fun hd =>
        he ((dy_rows_iff (D.point ho.1.1).2).mp (hd (mem_hull (D.joint f) ho.1)).2)))
    exact Nat.le_of_lt_succ (hh.trans_le D.network_le)
  exact (h (hu k hk)).elim

theorem stack_in_fiber (_hi : i ∈ D.ridge)
    (hu : ∀ k ∈ D.ridge, D.label k ∈ F₃ ∙ D.label i) (Y : M F₃) (w : V F₃) :
    D.stack w Y ∈ byRows (F₃ ∙ D.label i) := by
  rw [D.stack_eq]
  apply sum_mem
  intro k hk
  have h := Set.mem_toFinset.mp hk
  apply smul_mem
  apply dy_rows
  by_cases hh : k ∈ labels c P s
  · exact hu k ⟨h,hh⟩
  rw [not_not.mp fun he => hh ((D.flag_live D.hf h.1).mp he)]
  exact zero_mem _

end Ribbon

end

/-- Quenching all regular joint responses at one nonzero argument. -/
structure Quiet (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f v : V F₃) (i : I) : Prop
    extends Ribbon a b c P s f where
  hv : v ∈ P
  hv0 : v ≠ 0
  hi : i ∈ toRibbon.toFiveLeaves.ridge
  quiet : ∀ Y : M F₃, toRibbon.stack v Y = 0

section

variable {a b c : I → M F₃} {P Q L : Lines F₃} {X Y Z : M F₃}
    {f x y z u v w : V F₃} {m n o : I}

namespace Quiet

variable (D : Quiet a b c P s f v i)
include D

abbrev pt (_D : Quiet a b c P s f v i) := a i *ᵥ v

theorem transit_in (hk : k ∈ D.regular) :
    D.transit f k v ∈ F₃ ∙ D.transit f i v :=
  D.flat_all (T := fun k => D.transit f k v) D.hi.1 D.quiet
    (D.tag_live D.hi D.hv D.hv0) hk

theorem line (hk : k ∈ D.ridge) : D.label k ∈ F₃ ∙ D.label i := by
  apply (dy_rows_iff (D.point_nonzero hk.1 D.hv D.hv0)).mp
  exact (span_singleton_le_iff_mem _ _).mpr
    (show D.transit f i v ∈ byRows (F₃ ∙ D.label i) from dy_rows (mem_span_singleton_self _) _)
      (D.transit_in hk.1)

theorem at_point (hk : k ∈ D.ridge) : a k *ᵥ v ∈ F₃ ∙ D.pt := by
  apply (dy_cols_iff (D.tag hk)).mp
  exact (span_singleton_le_iff_mem _ _).mpr
    (show D.transit f i v ∈ byCols (F₃ ∙ D.pt) from dy_cols (mem_span_singleton_self _) _)
      (D.transit_in hk.1)

theorem single (hX : X ∈ D.host) (hx : X *ᵥ D.pt = 0) : X ∈ hull b D.spare := by
  rw [← perp_perp (hull b D.spare)]
  refine mem_perp.mpr fun Y hY => (smul_eq_zero_iff_left D.hv0).mp ?_
  rw [← D.ridge_cancel hY D.hv hX (D.quiet Y)]
  apply sum_eq_zero
  intro k hk
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (D.at_point (Set.mem_toFinset.mp hk))
  rw [← hr,mulVec_smul,hx,smul_zero,mulVec_zero,smul_zero]

theorem domain : D.host.map (BasisCase.pick D.pt) = ⊤ := by
  have he := dim_map (BasisCase.pick D.pt) D.host
  have hl : D.host ⊓ (BasisCase.pick D.pt).ker ≤ hull b D.spare :=
    fun X hx => D.single hx.1 hx.2
  have hh := (finrank_mono hl).trans ((width_le _ _).trans D.one_spare)
  rw [show finrank F₃ D.host = 4 from D.regular_width] at he
  exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (by rw [dimV];omega))

theorem ratio (hk : k ∈ D.ridge) :
    ∃ r : F₃, D.label k = r • D.label i ∧
      ∀ z, c k *ᵥ z - r • (c i *ᵥ z) ∈ F₃ ∙ v := by
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (D.line hk)
  by_cases h : k = i
  · subst k
    exact ⟨1,by rw [one_smul],fun z => by rw [one_smul,sub_self];exact zero_mem _⟩
  obtain ⟨Y,hy,he⟩ := D.picked (T := fun k => D.transit f k v) D.hi.1 D.quiet
    (D.tag_live D.hi D.hv D.hv0) hk.1 h
  have hh := D.quiet Y
  rw [D.stack_eq,D.two_only _ D.hi.1 hk.1 h he] at hh
  obtain ⟨t,ht⟩ := mem_span_singleton.mp (D.at_point hk)
  have ht0 : t ≠ 0 := fun h => D.point_nonzero hk.1 D.hv D.hv0 (ht.symm.trans (by rw [h,zero_smul]))
  change trace (b k * Y) • dy (a k *ᵥ v) (D.label k) +
    trace (b i * Y) • dy D.pt (D.label i) = 0 at hh
  rw [← hr,← ht,dy,vecMulVec_smul,smul_vecMulVec,smul_comm r t,← mul_smul,← mul_smul,
    ← add_smul,mul_assoc] at hh
  have hscalar : trace (b i * Y) = -(trace (b k*Y)*(t*r)) :=
    eq_neg_of_add_eq_zero_right ((smul_eq_zero_iff_left (D.tag_live D.hi D.hv D.hv0)).mp hh)
  refine ⟨r,hr.symm,fun z => ?_⟩
  obtain ⟨X,hX,hx⟩ := D.domain.ge (show z ∈ (⊤ : Lines F₃) from mem_top)
  change X *ᵥ D.pt = z at hx
  obtain ⟨F,hF⟩ := D.interpolate D.hf hX
  have hu := D.aligned_sum D.hf D.hv hF Y
  simp only [smul_sub,sum_sub_distrib,← map_smul F,← map_sum F,
    show (∑ l ∈ D.regular.toFinset, trace (b l*Y) • D.transit f l v) = 0 from D.quiet Y,
    map_zero,sub_zero] at hu
  rw [← add_sum_erase _ _ (Set.mem_toFinset.mpr hk.1),sum_eq_single_of_mem i
    (mem_erase.mpr ⟨Ne.symm h,Set.mem_toFinset.mpr D.hi.1⟩) (fun l hl hli => by
      rw [he l (Set.mem_toFinset.mp (mem_erase.mp hl).2) (mem_erase.mp hl).1 hli,zero_smul])] at hu
  rw [← ht,mulVec_smul,hx,mulVec_smul,hscalar,
    neg_smul,mul_smul,mul_smul,← smul_neg,← smul_add,← smul_neg,← smul_add,← sub_eq_add_neg] at hu
  exact ((F₃ ∙ v).smul_mem_iff ht0).mp (((F₃ ∙ v).smul_mem_iff hy).mp
    (by rw [hu];exact smul_mem _ _ (mem_span_singleton_self _)))

theorem bound (hw : w ∈ P) (hw' : w ∉ F₃ ∙ v)
    (hy : Y ∈ D.drop) (he : D.stack w Y = 0) : Y ∈ leaves a b P s := by
  obtain ⟨z,hz⟩ := dual_vector (D.tag D.hi)
  let r := fun k => D.label k ⬝ᵥ z
  have hh (k) (hk : k ∈ D.ridge) (u : V F₃) :
      c k *ᵥ u - r k • (c i *ᵥ u) ∈ F₃ ∙ v := by
    obtain ⟨t,ht,hh⟩ := D.ratio hk
    rw [show r k = t from by rw [show r k = _ ⬝ᵥ _ from rfl,ht,smul_dotProduct,hz,
      smul_eq_mul,mul_one]]
    exact hh u
  have hv : (∑ k ∈ D.ridge.toFinset, trace (b k*Y) • r k • (a k *ᵥ w)) = 0 := by
    have hu := congrArg (BasisCase.pick z) he
    rw [D.stack_eq,map_sum,map_zero] at hu
    refine Eq.trans ?_ hu
    refine Eq.trans ?_ (sum_subset (show D.ridge.toFinset ⊆ D.regular.toFinset from
      fun _ h => Set.mem_toFinset.mpr (Set.mem_toFinset.mp h).1)
        (fun k hk he => by rw [D.drop_vanish hy (Set.mem_toFinset.mp hk)
          (fun h => he (Set.mem_toFinset.mpr h)),zero_smul,map_zero]))
    apply sum_congr rfl
    intro k hk
    rw [map_smul]
    exact congrArg (fun x => trace (b k*Y) • x) (dy_project _ _ _).symm
  rw [D.linear_eq]
  refine mem_perp'.mpr fun X hX => ?_
  have h : (trace (X*Y)) • w ∈ F₃ ∙ v := by
    have hu : (∑ k ∈ D.ridge.toFinset, trace (b k*Y) •
        (c k *ᵥ X *ᵥ a k *ᵥ w - r k • c i *ᵥ X *ᵥ a k *ᵥ w)) ∈ F₃ ∙ v :=
      sum_mem fun k hk => smul_mem _ _ (hh k (Set.mem_toFinset.mp hk) _)
    have ht := congrArg ((c i).mulVecLin.comp X.mulVecLin) hv
    simp only [map_sum,map_smul,map_zero,LinearMap.comp_apply,mulVecLin_apply] at ht
    simpa only [smul_sub,sum_sub_distrib,D.ridge_cancel hy hw hX he,ht,sub_zero] using hu
  exact by_contra fun hn => hw' (((F₃ ∙ v).smul_mem_iff hn).mp h)

theorem impossible : False := by
  obtain ⟨w,hw,hw'⟩ := outside (A := P) (B := F₃ ∙ v)
    (by rw [D.plane,finrank_span_singleton D.hv0];decide)
  have he : D.drop.map (D.stack w) ≤ D.network ⊓ byRows (F₃ ∙ D.label i) := by
    rintro _ ⟨Y,hy,rfl⟩
    exact ⟨D.closed hw _,D.stack_in_fiber D.hi (fun _ => D.line) _ _⟩
  have hh := (finrank_mono he).trans (D.fiber_small D.hi (fun _ => D.line))
  have hl : D.drop ⊓ (D.stack w).ker ≤ leaves a b P s := fun Y hy =>
    D.bound hw hw' hy.1 hy.2
  have ht := finrank_mono hl
  rw [D.dim] at ht
  have := D.drop_large
  have := dim_map (D.stack w) D.drop
  omega

end Quiet

namespace Ribbon

variable (D : Ribbon a b c P s f)

theorem responds (hv : v ∈ P) (hv0 : v ≠ 0) : ∃ Y, D.stack v Y ≠ 0 := by
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show D.ridge.ncard ≠ 0 from
    ne_of_gt (lt_of_lt_of_le (by decide : 0 < 4) D.ridge_size))
  by_contra! h
  exact Quiet.impossible (show Quiet a b c P s f v i from ⟨D,hv,hv0,hi,h⟩)

end Ribbon

end

/-- A nonzero label test invisible on all five regular positions. -/
structure Tone (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f y : V F₃) : Prop
    extends Ribbon a b c P s f where
  hidden : ∀ i ∈ toRibbon.toFiveLeaves.regular, toRibbon.label i ⬝ᵥ y = 0
  caught : ∃ i ∈ s, toRibbon.label i ⬝ᵥ y ≠ 0

section

variable {a b c : I → M F₃} {P Q L : Lines F₃} {X Y Z : M F₃}
    {f x y z u v w : V F₃} {m n o : I}

namespace Tone

variable (D : Tone a b c P s f y)
include D

abbrev spot (_D : Tone a b c P s f y) := s ∩ seen c (dy y f)
abbrev level (D : Tone a b c P s f y) := D.network.map (BasisCase.pick y)

theorem measured (i : I) : trace (c i * dy y f) = D.label i ⬝ᵥ y := by
  rw [dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,dotProduct_mulVec]

theorem live (hi : i ∈ D.spot) : D.label i ⬝ᵥ y ≠ 0 := by
  rw [← D.measured];exact hi.2

theorem normal_test : dy y f ∈ perp (byCols P) := by
  rw [perp_cols,D.hf]
  exact dy_rows (mem_span_singleton_self _) _

theorem spot_in (hi : i ∈ D.spot) : i ∈ D.painted :=
  ⟨by_contra fun h => D.live hi (D.hidden _ ⟨hi.1,h⟩),hi.1,_,D.normal_test,hi.2⟩

theorem seen3 : 3 ≤ (D.rays D.spot).ncard := by
  obtain ⟨i,hi,hu⟩ := D.caught
  exact D.three_rays D.normal_test (fun _ h => (D.spot_in h).1)
    ⟨i,hi,by rwa [seen,Set.mem_ofPred,D.measured]⟩

theorem rays3 : (D.rays D.painted).ncard ≤ 3 :=
  (D.rays_le D.hf (Set.Subset.refl _)).trans ((width_mono _ (show D.painted ⊆ D.planePart
    from Set.inter_subset_left)).trans D.network_le)

theorem axes : ∃ i ∈ D.spot, ∃ j ∈ D.spot, ∃ k ∈ D.spot,
    D.source i ≠ D.source j ∧ D.source i ≠ D.source k ∧ D.source j ≠ D.source k := by
  have hh : D.rays D.spot ⊆ D.rays D.painted := Set.image_mono fun _ hi => D.spot_in hi
  obtain ⟨L,Q,R,hlq,hlr,hqr,he⟩ := Set.ncard_eq_three.mp
    (le_antisymm ((Set.ncard_mono hh).trans D.rays3) D.seen3)
  obtain ⟨i,hi,rfl⟩ := he.ge (Set.mem_insert _ _)
  obtain ⟨j,hj,rfl⟩ := he.ge (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  obtain ⟨k,hk,rfl⟩ := he.ge (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  exact ⟨i,hi,j,hj,k,hk,hlq,hlr,hqr⟩

theorem disabled (v : V F₃) (Y : M F₃) : D.stack v Y ∈ (BasisCase.pick y).ker := by
  rw [LinearMap.mem_ker,D.stack_eq,map_sum]
  refine sum_eq_zero fun i hi => ?_
  rw [map_smul]
  change trace (b i*Y) • (dy (a i *ᵥ v) (D.label i) *ᵥ y) = 0
  rw [dy_project,D.hidden _ (Set.mem_toFinset.mp hi),zero_smul,smul_zero]

theorem level_bound : finrank F₃ D.level ≤ 2 := by
  obtain ⟨v,hv,hv0⟩ := nonzero_of_dim (A := P) (by rw [D.plane];decide)
  obtain ⟨Y,hy⟩ := D.responds hv hv0
  have hh : finrank F₃ (D.network ⊓ (BasisCase.pick y).ker : Family F₃) ≠ 0 := fun h =>
    hy ((Submodule.mem_bot _).mp ((Submodule.finrank_eq_zero.mp h).le
      ⟨D.closed hv Y,D.disabled v Y⟩))
  have := D.network_le
  have := dim_map (BasisCase.pick y) D.network
  unfold level;omega

theorem on_level (hi : i ∈ D.spot) : D.source i ≤ D.level := by
  rw [D.generated (D.spot_in hi).1,span_singleton_le_iff_mem]
  apply (D.level.smul_mem_iff (D.live hi)).mp
  exact ⟨_,mem_hull (D.joint f) (D.spot_in hi).1,dy_project _ _ _⟩

theorem on_level' (hi : i ∈ D.painted) : D.source i ≤ D.level := by
  have hh : D.rays D.spot ⊆ D.rays D.painted := Set.image_mono fun _ hi => D.spot_in hi
  have hu := Set.eq_of_subset_of_ncard_le hh (D.rays3.trans D.seen3)
  obtain ⟨j,hj,he⟩ := hu.ge (show D.source i ∈ D.rays D.painted from ⟨_,hi,rfl⟩)
  exact he.ge.trans (D.on_level hj)

theorem independent (hi : i ∈ D.spot) (hk : k ∈ D.spot) (hne : D.source i ≠ D.source k) :
    Apart F₃ (D.lead i) (D.lead k) := by
  refine ⟨(D.point hi.1).2,fun hh => hne ?_⟩
  apply (Submodule.eq_of_le_of_finrank_le ?_ (show finrank F₃ (D.source i) ≤ finrank F₃
    (D.source k) from by rw [D.one_source (D.spot_in hi).1,D.one_source (D.spot_in hk).1])).symm
  rw [D.generated (D.spot_in hi).1,D.generated (D.spot_in hk).1,span_singleton_le_iff_mem]
  exact hh

theorem catches (hi : i ∈ D.spot) (hk : k ∈ D.spot) (hne : D.source i ≠ D.source k)
    (R : Family F₃) (h1 : D.joint f i ∈ R) (h2 : D.joint f k ∈ R) :
    2 ≤ finrank F₃ (R.map (BasisCase.pick y)) := by
  have hl (m) (hm : m ∈ D.spot) (h : D.joint f m ∈ R) :
      F₃ ∙ D.lead m ≤ R.map (BasisCase.pick y) := by
    rw [span_singleton_le_iff_mem]
    apply ((R.map (BasisCase.pick y)).smul_mem_iff (D.live hm)).mp
    exact ⟨_,h,dy_project _ _ _⟩
  exact (D.independent hi hk hne).dim.ge.trans (finrank_mono (sup_le (hl _ hi h1) (hl _ hk h2)))

theorem level_dim : finrank F₃ D.level = 2 := by
  obtain ⟨i,hi,j,hj,k,hk,h,_⟩ := D.axes
  exact le_antisymm D.level_bound (D.catches hi hj h _ (mem_hull _ (D.spot_in hi).1)
    (mem_hull _ (D.spot_in hj).1))

theorem omit_one (hi : i ∈ D.spot) (ht : t ⊆ D.planePart)
    (he : ∀ k ∈ t, D.source i ≠ D.source k) : width (D.joint f) t ≤ 2 := by
  have hh : hull (D.joint f) t < D.network :=
    lt_of_le_not_ge (hull_mono _ ht) (fun h => D.distinct D.hf (D.spot_in hi) ht
      (by rintro ⟨k,hk,hke⟩;exact he _ hk hke.symm) (h (mem_hull _ (D.spot_in hi).1)))
  exact Nat.le_of_lt_succ ((finrank_lt_finrank_of_lt hh).trans_le D.network_le)

theorem meets (hi : i ∈ D.spot) (hj : j ∈ D.spot) (hk : k ∈ D.spot)
    (hij : D.source i ≠ D.source j) (hik : D.source i ≠ D.source k)
    (hjk : D.source j ≠ D.source k) (hv : v ∈ P) (hv0 : v ≠ 0) :
    ∃ o ∈ D.planePart, D.source i = D.source o ∧ D.transit f o v ≠ 0 := by
  let t := {n ∈ D.planePart | D.source i ≠ D.source n}
  obtain ⟨Y,hy⟩ := D.responds hv hv0
  by_contra! h
  have hh := D.sum_net hv Y (t := t) (fun _ hm => hm.1) fun o ho he =>
    h _ ho (not_not.mp fun h => he ⟨ho,h⟩)
  let R := hull (D.joint f) t
  have hu : finrank F₃ R ≤ 2 := D.omit_one hi (fun _ h => h.1) (fun _ h => h.2)
  have ht := D.catches hj hk hjk R (mem_hull _ ⟨(D.spot_in hj).1,hij⟩)
    (mem_hull _ ⟨(D.spot_in hk).1,hik⟩)
  have := dim_map (BasisCase.pick y) R
  have he : finrank F₃ (R ⊓ (BasisCase.pick y).ker : Family F₃) = 0 := by omega
  exact hy ((Submodule.mem_bot _).mp ((Submodule.finrank_eq_zero.mp he).le
    ⟨hh,D.disabled v Y⟩))

theorem parallel (hi : i ∈ D.spot) (hj : j ∈ D.spot) (hk : k ∈ D.spot)
    (hij : D.source i ≠ D.source j) (hik : D.source i ≠ D.source k)
    (hjk : D.source j ≠ D.source k) (ho : o ∈ D.painted) (he : D.source i = D.source o) :
    D.joint f i ∈ F₃ ∙ D.joint f o := by
  let t := {n ∈ D.planePart | D.source i = D.source n}
  have ht : t ⊆ D.planePart := fun _ h => h.1
  have hh : hull (D.joint f) t < hull (D.joint f) (insert j t) := by
    refine lt_of_le_not_ge (hull_mono _ (Set.subset_insert j t)) (fun h => ?_)
    exact D.distinct D.hf (D.spot_in hj) ht
      (by rintro ⟨k,hk,hke⟩;exact hij (hk.2.trans hke)) (h (mem_hull _ (Set.mem_insert _ _)))
  have hu := D.omit_one hk (Set.insert_subset (D.spot_in hj).1 ht) (by
    rintro n (rfl|hn)
    · exact hjk.symm
    exact fun h => hik (hn.2.trans h.symm))
  have hz : D.joint f o ≠ 0 := by
    have hh : (D.joint f o).rank = 1 :=
      dy_rank (D.point ho.1.1).2 ((D.flag_live D.hf ho.1.1).mpr ho.2)
    intro h
    rw [h,rank_zero] at hh
    contradiction
  exact Twin.line_of_mem (Nat.le_of_lt_succ ((finrank_lt_finrank_of_lt hh).trans_le hu))
    (mem_hull _ ⟨ho.1,he⟩) hz (mem_hull _ ⟨(D.spot_in hi).1,rfl⟩)

theorem triple (hi : i ∈ D.spot) (hj : j ∈ D.spot) (hk : k ∈ D.spot)
    (hij : D.source i ≠ D.source j) (hik : D.source i ≠ D.source k)
    (hjk : D.source j ≠ D.source k) : 3 ≤ (Side.face a P s (D.source i)).ncard := by
  have hd := dim_map (a i).mulVecLin P
  rw [D.plane,show finrank F₃ (P.map (a i).mulVecLin) = 1 from
    D.one_source (D.spot_in hi).1] at hd
  change 1 + finrank F₃ (P ⊓ (a i).mulVecLin.ker : Lines F₃) = 2 at hd
  obtain ⟨v,hv,hv0⟩ := nonzero_of_dim (A := P ⊓ (a i).mulVecLin.ker) (by omega)
  obtain ⟨o,ho,he,hu⟩ := D.meets hi hj hk hij hik hjk hv.1 hv0
  have hl : o ∈ D.painted := ⟨ho,(D.flag_live D.hf ho.1).mp
    (fun h => hu (by rw [FiveLeaves.transit,h,dy,vecMulVec_zero]))⟩
  have hne : i ≠ o := by
    intro h
    subst o
    exact hu (by rw [FiveLeaves.transit,show a i *ᵥ v = 0 from hv.2,dy,zero_vecMulVec])
  exact D.hit_count (D.spot_in hi) (D.duplicate D.hf (D.spot_in hi) hl hne
    (D.parallel hi hj hk hij hik hjk hl he))

theorem zone : 8 ≤ ({i ∈ D.planePart | D.source i ≤ D.level} : Set I).ncard := by
  obtain ⟨i,hi,j,hj,k,hk,h,h',h''⟩ := D.axes
  let t := fun i => Side.face a P s (D.source i)
  have he (m) (hm : m ∈ D.spot) (o) (ho : o ∈ t m) : D.source o = D.source m :=
    D.same_face (D.one_source (D.spot_in hm).1) ho
  have hd (m n) (hm : m ∈ D.spot) (hn : n ∈ D.spot) (hh : D.source m ≠ D.source n) :
      Disjoint (t m) (t n) := Set.disjoint_left.mpr fun _ h h' =>
    hh ((he _ hm _ h).symm.trans (he _ hn _ h'))
  have hl (m) (hm : m ∈ D.spot) :
      t m ⊆ {o ∈ D.planePart | D.source o ≤ D.level} := fun _ h =>
    ⟨covers_linear (D.one_source (D.spot_in hm).1) h,(D.le_face h).trans (D.on_level hm)⟩
  have hu := Set.ncard_mono (Set.union_subset (Set.union_subset (hl _ hi) (hl _ hj)) (hl _ hk))
  rw [Set.ncard_union_eq (Set.disjoint_union_left.mpr ⟨hd _ _ hi hk h',hd _ _ hj hk h''⟩),
    Set.ncard_union_eq (hd _ _ hi hj h)] at hu
  exact le_trans (show 8 ≤ 3+3+3 from by decide) ((Nat.add_le_add (Nat.add_le_add
    (D.triple hi hj hk h h' h'') (D.triple hj hi hk h.symm h'' h'))
      (D.triple hk hi hj h'.symm h''.symm h)).trans hu)

theorem broken : ∃ x ∈ normal D.level, ∃ z, dy z x ∈ D.host ∧ z ≠ 0 ∧ x ≠ 0 :=
  D.under_plane D.level_dim rfl D.five.ge D.zone

end Tone

namespace Ribbon

variable (D : Ribbon a b c P s f)

abbrev blind (D : Ribbon a b c P s f) (x : V F₃) :=
    ∀ i ∈ D.painted, ∀ z ∈ D.source i, x ⬝ᵥ z = 0

theorem network_ignored (hx : D.blind x) : D.network ≤ (scan x).ker := by
  apply hull_le.mpr
  intro i hi
  rw [LinearMap.mem_ker,FiveLeaves.joint,scan_value]
  by_cases hh : D.flag f i = 0
  · rw [hh,smul_zero]
  rw [hx _ ⟨hi,(D.flag_live D.hf hi.1).mp hh⟩ _ (D.point hi.1).1,zero_smul]

abbrev glimpse (D : Ribbon a b c P s f) (x v : V F₃) (i : I) :=
    scan x (D.transit f i v)

theorem unseen (hx : D.blind x) (hv : v ∈ P) (Y : M F₃) :
    ∑ i ∈ D.regular.toFinset, trace (b i*Y) • D.glimpse x v i = 0 := by
  have hh := D.network_ignored hx (D.closed hv Y)
  rw [LinearMap.mem_ker,D.stack_eq,map_sum] at hh
  simpa only [map_smul,glimpse] using hh

theorem vision (hx : D.blind x) :
    ∃ v ∈ P, v ≠ 0 ∧ ∀ k ∈ D.ridge, x ⬝ᵥ a k *ᵥ v = 0 := by
  have hh (i : I) (hi : i ∈ D.ridge) (v) : D.glimpse x v i = 0 ↔ x ⬝ᵥ a i *ᵥ v = 0 := by
    rw [glimpse,FiveLeaves.transit,scan_value]
    exact smul_eq_zero_iff_left (D.tag hi)
  by_cases h : ∀ i ∈ D.ridge, ∀ w ∈ P, x ⬝ᵥ a i *ᵥ w = 0
  · obtain ⟨v,hv,hv0⟩ := nonzero_of_dim (A := P) (by rw [D.plane];decide)
    exact ⟨v,hv,hv0,fun k hk => h _ hk _ hv⟩
  push Not at h
  obtain ⟨i,hi,w,hw,he⟩ := h
  let T := (D.glimpse x w)
  have he' : T i ≠ 0 := fun h => he ((hh _ hi _).mp h)
  let F := (dotProductBilin F₃ F₃ x).comp (a i).mulVecLin
  obtain ⟨v,hv,hv0⟩ := nonzero_of_dim (A := P ⊓ F.ker) (by
    have hu := dim_map F P
    have hh := (P.map F).finrank_le
    rw [finrank_self] at hh
    rw [D.plane] at hu
    exact by_contra fun hn => Nat.not_succ_le_self 1 (hu.ge.trans ((Nat.add_le_add hh (Nat.le_of_not_gt hn)).trans (add_zero _).le)))
  refine ⟨v,hv.1,hv0,fun k hk => ?_⟩
  have ht := (hh _ hi v).mpr hv.2
  by_cases hn : k = i
  · subst k;exact hv.2
  obtain ⟨Y,hy,hu⟩ := D.picked (T := T) hi.1 (D.unseen hx hw) he' hk.1 hn
  have hz := D.unseen hx hv.1 Y
  rw [← add_sum_erase _ _ (Set.mem_toFinset.mpr hk.1),sum_eq_single_of_mem i
    (mem_erase.mpr ⟨Ne.symm hn,Set.mem_toFinset.mpr hi.1⟩) (fun l hl hli => by
      rw [hu l (Set.mem_toFinset.mp (mem_erase.mp hl).2) (mem_erase.mp hl).1 hli,zero_smul]),
    ht,smul_zero,add_zero] at hz
  exact (hh _ hk _).mp ((smul_eq_zero_iff_right hy).mp hz)

theorem no_spare_dyad (hx : x ≠ 0) (hz : z ≠ 0) : dy z x ∉ hull b D.spare := by
  intro h
  have hn : dy z x ≠ 0 := by
    intro he
    have hh := dy_rank hz hx
    rw [he,rank_zero] at hh
    contradiction
  have he : D.spare.ncard ≠ 0 := by
    intro he
    rw [(Set.ncard_eq_zero (Set.toFinite _)).mp he] at h
    exact hn (by simpa [hull] using h)
  obtain ⟨i,hi⟩ := Set.ncard_eq_one.mp (le_antisymm D.one_spare (Nat.one_le_iff_ne_zero.mpr he))
  have hs : i ∈ D.spare := by simp [hi]
  rw [hi,show hull b {i} = F₃ ∙ (b i) from by simp [hull]] at h
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (Twin.other_eq hn h)
  have hh : P ≤ F₃ ∙ (c i *ᵥ z) := by
    intro v hv
    have hu := D.diagonal_spare hs _ hv
    rw [← hr,smul_mulVec,dy_project,mulVec_smul,mulVec_smul] at hu
    exact hu ▸ smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self _))
  have := D.plane.ge.trans ((finrank_mono hh).trans (Twin.one _ _))
  omega

theorem blind_dyad (hx : x ≠ 0) (hz : z ≠ 0) (hh : D.blind x) : dy z x ∉ D.host := by
  intro he
  obtain ⟨v,hv,hv0,hu⟩ := D.vision hh
  obtain ⟨F,hF⟩ := D.interpolate D.hf he
  have ht : D.network ≤ F.ker := by
    refine hull_le.mpr fun i hi => ?_
    rw [LinearMap.mem_ker]
    by_cases h : i ∈ labels c P s
    · rw [hF _ hi,FiveLeaves.response,dy_project,hh _ ⟨hi,h⟩ _ (D.point hi.1).1,zero_smul,mulVec_zero]
    have hz : D.flag f i = 0 := not_not.mp fun ht => h ((D.flag_live D.hf hi.1).mp ht)
    rw [FiveLeaves.joint,hz,dy,vecMulVec_zero,map_zero]
  apply D.no_spare_dyad hx hz
  rw [← perp_perp (hull b D.spare)]
  refine mem_perp.mpr fun Y hY => (smul_eq_zero_iff_left hv0).mp ?_
  have h := D.aligned_sum D.hf hv hF Y
  have h0 := LinearMap.mem_ker.mp (ht (D.closed hv Y))
  rw [D.stack_eq] at h0
  simp only [smul_sub,sum_sub_distrib,← map_smul F,← map_sum F,h0,sub_zero] at h
  rw [← h]
  refine sum_eq_zero fun k hk => ?_
  by_cases hk' : k ∈ D.ridge
  · rw [dy_project,hu k hk',zero_smul,mulVec_zero,smul_zero]
  rw [D.drop_vanish hY (Set.mem_toFinset.mp hk) hk',zero_smul]

theorem shadow_free (hy : ∀ i ∈ D.regular, D.label i ⬝ᵥ y = 0)
    (hi : i ∈ s) : D.label i ⬝ᵥ y = 0 := by
  by_contra hn
  let H : Tone a b c P s f y := ⟨D,hy,i,hi,hn⟩
  obtain ⟨x,hx,z,hz,hz',hx'⟩ := H.broken
  exact D.blind_dyad hx' hz' (fun _ ho _ he => normal_mem.mp hx _ (H.on_level' ho he)) hz

theorem unbound (hl : finrank F₃ L ≤ 1) : ∃ k ∈ D.ridge, D.label k ∉ L := by
  by_contra! h
  have hh (i : I) (hi : i ∈ s) : D.label i ∈ L := by
    rw [← normal_normal L,normal_mem]
    intro y hy
    refine D.shadow_free (fun k hk => ?_) hi
    rw [dotProduct_comm]
    apply normal_mem.mp hy
    by_cases h' : k ∈ labels c P s
    · exact h k ⟨hk,h'⟩
    rw [label,not_not.mp fun he => h' ((D.flag_live D.hf hk.1).mp he)]
    exact zero_mem _
  have := (D.full_flag D.hf).ge.trans ((finrank_mono ((scan_le f).mpr hh)).trans hl)
  omega

end Ribbon

namespace FiveLeaves

variable (D : FiveLeaves a b c P s)

theorem split_regular (hf : normal P = F₃ ∙ f) (hn : 5 ≤ D.regular.ncard)
    (hl : finrank F₃ L ≤ 1) : ∃ k ∈ D.ridge, D.flag f k ∉ L := by
  by_cases hh : D.regular.ncard = 5
  · exact Ribbon.unbound (show Ribbon a b c P s f from ⟨D,hh,hf⟩) hl
  have hu : width (D.joint f) D.planePart ≤ 2 := by
    have := D.joint_width (hf.ge (mem_span_singleton_self f))
    omega
  obtain ⟨i,hi,he⟩ := D.signal hf (Set.Subset.refl _) hu hl
  exact ⟨_,⟨hi,(D.flag_live hf hi.1).mp (fun h => he (by rw [h];exact zero_mem _))⟩,he⟩

end FiveLeaves

namespace Ribbon

variable (D : Ribbon a b c P s f)

/-- The nonzero coordinates of the sole relation on the regular b reads. -/
abbrev circuit (D : Ribbon a b c P s f) :=
    {i ∈ D.regular | b i ∈ hull b (D.regular \ {i})}
abbrev single (D : Ribbon a b c P s f) := D.regular \ D.circuit

theorem lump (hi : i ∈ D.circuit) : D.host ≤ hull b (D.regular \ {i}) := by
  refine hull_le.mpr fun k hk => ?_
  by_cases hh : k = i
  · rw [hh];exact hi.2
  exact mem_hull _ ⟨hk,hh⟩

theorem sector (hi : i ∈ D.circuit) (hk : k ∈ D.regular) (hne : k ≠ i) :
    ∃ Y : M F₃, trace (b k*Y) ≠ 0 ∧ ∀ l ∈ D.regular, l ≠ k → l ≠ i → trace (b l*Y) = 0 := by
  let t := D.regular \ {i}
  have hw : b k ∉ hull b (t \ {k}) := by
    intro hn
    have hl : hull b t ≤ hull b (t \ {k}) := by
      refine hull_le.mpr fun n hn' => ?_
      by_cases h : n = k
      · rwa [h]
      exact mem_hull _ ⟨hn',h⟩
    have ht : width b D.regular ≤ (t \ {k}).ncard :=
      (finrank_mono ((D.lump hi).trans hl)).trans (width_le _ _)
    rw [D.regular_width,Set.ncard_sdiff_singleton_of_mem (show k ∈ t from ⟨hk,hne⟩),
      Set.ncard_sdiff_singleton_of_mem hi.1,D.five] at ht
    omega
  obtain ⟨Y,hy,hy'⟩ := separator hw
  exact ⟨_,hy',fun l hl hlk hli => mem_perp_hull.mp hy _ ⟨⟨hl,hli⟩,hlk⟩⟩

theorem take (hi : i ∈ D.single) :
    ∃ Y : M F₃, trace (b i*Y) ≠ 0 ∧ ∀ l ∈ D.regular, l ≠ i → trace (b l*Y) = 0 := by
  obtain ⟨Y,hy,hy'⟩ := separator (show b i ∉ hull b (D.regular \ {i}) from
    fun h => hi.2 ⟨hi.1,h⟩)
  exact ⟨_,hy',fun l hl hli => mem_perp_hull.mp hy _ ⟨hl,hli⟩⟩

theorem other (hi : i ∈ D.regular)
    (hy : trace (b i*Y) ≠ 0) (hh : ∀ l ∈ D.regular, l ≠ i → trace (b l*Y) = 0) :
    i ∈ D.single := by
  refine ⟨hi,fun hh' => hy ?_⟩
  have he : Y ∈ perp (hull b (D.regular \ {i})) :=
    mem_perp_hull.mpr fun _ h => hh _ h.1 h.2
  exact mem_perp'.mp he _ hh'.2

theorem circuit_ridge (hi : i ∈ D.circuit) : i ∈ D.ridge := by
  refine ⟨hi.1,by_contra fun hh => ?_⟩
  obtain ⟨Y,hy,he⟩ := D.solo ⟨hi.1,hh⟩
  exact (D.other hi.1 hy he).2 hi

theorem present : D.circuit.Nonempty := by
  by_contra hn
  have he : ∀ i, ∀ h : i ∈ D.regular, Pi.single (⟨i,h⟩ : D.regular) (1 : F₃) ∈
      (words b D.regular).range := by
    intro i hi
    obtain ⟨Y,hy,hh⟩ := D.take (show i ∈ D.single from ⟨hi,fun h => hn ⟨i,h⟩⟩)
    refine ⟨(trace (b i*Y))⁻¹ • Y,?_⟩
    funext j
    rw [map_smul]
    change _ * trace (b j * Y) = _
    by_cases h : j.val = i
    · rw [show j = (⟨i,hi⟩ : D.regular) from Subtype.ext h,Pi.single_eq_same]
      exact inv_mul_cancel₀ hy
    rw [hh _ j.property h,mul_zero,Pi.single_eq_of_ne (fun hh => h (congrArg Subtype.val hh))]
  have hl : (words b D.regular).range = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro w
    rw [← Finset.univ_sum_single w]
    apply sum_mem
    intro i _
    have hh := smul_mem _ (w i) (he i.val i.property)
    convert hh using 1
    funext j
    by_cases h : j = i <;> simp [h]
  have hh := read_rank b D.regular
  rw [hl,finrank_top,finrank_fintype_fun_eq_card,Set.fintypeCard_eq_ncard,
    D.five,D.regular_width] at hh
  contradiction

abbrev sample (_D : Ribbon a b c P s f) (x : V F₃) (i : I) := x ᵥ* a i
abbrev silent (D : Ribbon a b c P s f) (x : V F₃) (i : I) :=
  ∀ v ∈ P, D.sample x i ⬝ᵥ v = 0

def echo (D : Ribbon a b c P s f) (x z : V F₃) (d : I → V F₃) :=
  ∀ Y : M F₃, ∀ v ∈ P, (∑ i ∈ D.regular.toFinset, trace (b i*Y) •
    ((D.sample x i ⬝ᵥ v) • d i)) = trace (dy z x * Y) • v

def hears (D : Ribbon a b c P s f) (x z : V F₃) :=
  dy z x ∈ D.host ∧ ∃ d : I → V F₃, D.echo x z d

theorem form (hz : dy z x ∈ D.host)
    (h : ∃ T : V F₃ →ₗ[F₃] V F₃, ∀ i ∈ D.planePart, x ⬝ᵥ D.lead i ≠ 0 →
      T (D.label i) = c i *ᵥ z) : D.hears x z := by
  obtain ⟨T,hT⟩ := h
  let F := T.comp (scan x)
  have he : D.Aligned f (dy z x) F := by
    intro m hm
    rw [FiveLeaves.joint,LinearMap.comp_apply,scan_value,map_smul,FiveLeaves.response,
      dy_project,mulVec_smul]
    by_cases h : x ⬝ᵥ D.lead m = 0
    · rw [h,zero_smul,zero_smul]
    rw [show T (D.flag f m) = _ from hT _ hm h]
  refine ⟨hz,fun i => c i *ᵥ z - T (D.label i),fun Y v hv => ?_⟩
  rw [← D.aligned_sum D.hf hv he Y]
  exact sum_congr rfl fun i _ => by
    rw [sample,← dotProduct_mulVec,smul_sub,dy_project,mulVec_smul,LinearMap.comp_apply,
      FiveLeaves.transit,scan_value,map_smul]

theorem hear_one (hz : dy z x ∈ D.host)
    (h : ∀ i ∈ D.painted, x ⬝ᵥ D.lead i ≠ 0 → D.source i ≤ L)
    (hl : finrank F₃ L ≤ 1) : D.hears x z := by
  obtain ⟨F,hF⟩ := D.interpolate D.hf hz
  obtain ⟨u,hu,hu'⟩ : ∃ u ∈ L, x ⬝ᵥ u = 1 ∨ ∀ v ∈ L, x ⬝ᵥ v = 0 := by
    by_cases h : ∀ v ∈ L, x ⬝ᵥ v = 0
    · exact ⟨0,zero_mem _,Or.inr h⟩
    push Not at h
    obtain ⟨v,hv,he⟩ := h
    exact ⟨(x ⬝ᵥ v)⁻¹ • v,smul_mem _ _ hv,Or.inl (by rw [dotProduct_smul,
      smul_eq_mul,inv_mul_cancel₀ he])⟩
  refine D.form hz ⟨F.comp (fan u),fun m hm he => ?_⟩
  have hh := hF _ hm
  rw [FiveLeaves.response,dy_project,mulVec_smul] at hh
  by_cases hn : D.flag f m = 0
  · rw [FiveLeaves.joint,hn,dy,vecMulVec_zero,map_zero] at hh
    rw [label,hn,map_zero,(smul_eq_zero_iff_right he).mp hh.symm]
  have hv := h _ ⟨hm,(D.flag_live D.hf hm.1).mp hn⟩ he (D.point hm.1).1
  rcases hu' with hu'|hu'
  · obtain ⟨r,hr⟩ := mem_span_singleton.mp (Twin.line_of_mem hl hu
      (fun hh => zero_ne_one (by rwa [hh,dotProduct_zero] at hu')) hv)
    have ht : x ⬝ᵥ D.lead m = r := by rw [← hr,dotProduct_smul,hu',smul_eq_mul,mul_one]
    rw [FiveLeaves.joint,← hr,dy,smul_vecMulVec,map_smul,
      dotProduct_smul,hu',smul_eq_mul,mul_one] at hh
    exact (smul_right_injective _ (ht ▸ he : r ≠ 0)) hh
  exact (he (hu' _ hv)).elim

def pair (D : Ribbon a b c P s f) (i k : I) (Y : M F₃) :=
  i ∈ D.circuit ∧ k ∈ D.regular ∧ k ≠ i ∧ trace (b k * Y) ≠ 0 ∧
    ∀ l ∈ D.regular, l ≠ k → l ≠ i → trace (b l*Y) = 0

theorem amplify (hi : i ∈ D.circuit) (hX : X ∈ D.host)
    (h : ∀ k Y, D.pair i k Y → trace (X*Y) = 0) : X = 0 := by
  let t := D.regular \ {i}
  obtain ⟨w,rfl⟩ := (sum_image _ _).ge (D.lump hi hX)
  rw [Fintype.linearCombination_apply]
  apply sum_eq_zero
  intro k _
  have hk : k.val ∈ t := k.property
  obtain ⟨Y,hy,hh⟩ := D.sector hi hk.1 hk.2
  have he := h _ _ ⟨hi,hk.1,hk.2,hy,hh⟩
  rw [Fintype.linearCombination_apply,sum_mul,trace_sum] at he
  have he' : (∑ j : t, trace (w j • onSet b t j * Y)) = 0 := by
    refine Eq.trans ?_ he
    exact sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)
  rw [sum_eq_single k (fun j _ hj => by
      rw [smul_mul_assoc,trace_smul,show trace (onSet b t j * Y) = 0 from
        hh _ j.property.1 (fun e => hj (Subtype.ext e)) j.property.2,smul_zero])
      (fun he => (he (mem_univ k)).elim),smul_mul_assoc,trace_smul] at he'
  rw [(smul_eq_zero_iff_left hy).mp he',zero_smul]

theorem two_sum {E : Type} [AddCommGroup E] [Module F₃ E] (T : I → E)
    (h : D.pair i k Y) :
    (∑ l ∈ D.regular.toFinset, trace (b l*Y) • T l) =
      trace (b k*Y) • T k + trace (b i*Y) • T i := by
  rw [← add_sum_erase _ _ (Set.mem_toFinset.mpr h.2.1),sum_eq_single_of_mem i
    (mem_erase.mpr ⟨h.2.2.1.symm,Set.mem_toFinset.mpr h.1.1⟩) (fun l hl hli => by
      rw [h.2.2.2.2 l (Set.mem_toFinset.mp (mem_erase.mp hl).2)
        (mem_erase.mp hl).1 hli,zero_smul])]

theorem kernel (x : V F₃) (i : I) : ∃ v ∈ P, v ≠ 0 ∧ D.sample x i ⬝ᵥ v = 0 := by
  let F := dotProductBilin F₃ F₃ (D.sample x i)
  obtain ⟨v,hv,hv0⟩ := nonzero_of_dim (A := P ⊓ F.ker) (by
    have hu := dim_map F P
    have hh := (P.map F).finrank_le
    rw [finrank_self] at hh
    rw [D.plane] at hu
    exact by_contra fun hn => Nat.not_succ_le_self 1 (hu.ge.trans
      ((Nat.add_le_add hh (Nat.le_of_not_gt hn)).trans (add_zero _).le)))
  exact ⟨v,hv.1,hv0,hv.2⟩

theorem detect (he : D.hears x z) (hx : x ≠ 0) (hz : z ≠ 0) (hi : i ∈ D.circuit) :
    ∃ k Y, D.pair i k Y ∧ trace (dy z x * Y) ≠ 0 := by
  by_contra! h
  have hh := dy_rank hz hx
  rw [D.amplify hi he.1 h,rank_zero] at hh
  contradiction

theorem unique_samples (he : D.hears x z)
    (hh : D.pair i k Y) (hz : trace (dy z x * Y) ≠ 0)
    (hv : v ∈ P) (hv0 : v ≠ 0) : D.sample x i ⬝ᵥ v ≠ 0 ∨ D.sample x k ⬝ᵥ v ≠ 0 := by
  obtain ⟨d,hd⟩ := he.2
  have ht := hd Y _ hv
  rw [D.two_sum _ hh] at ht
  by_contra! h
  rw [h.1,h.2,zero_smul,zero_smul,smul_zero,smul_zero,zero_add] at ht
  exact smul_ne_zero hz hv0 ht.symm

theorem sample_lines (he : D.hears x z)
    (hh : D.pair i k Y) (hz : trace (dy z x * Y) ≠ 0)
    (u : V F₃) (hu : ∀ o ∈ D.painted, x ⬝ᵥ D.lead o ≠ 0 → D.label o ⬝ᵥ u = 0) :
    D.label i ⬝ᵥ u = 0 := by
  obtain ⟨v,hv,hv0,hk⟩ := D.kernel x k
  have hi := (D.unique_samples he hh hz hv hv0).resolve_right (not_not.mpr hk)
  let T := (dotProductBilin F₃ F₃ x).comp (BasisCase.pick u)
  have hl : D.network ≤ T.ker := by
    refine hull_le.mpr fun o ho => ?_
    change x ⬝ᵥ dy (D.lead o) (D.label o) *ᵥ u = 0
    rw [dy_project,dotProduct_smul]
    by_cases h : x ⬝ᵥ D.lead o = 0
    · rw [h,smul_zero]
    by_cases h' : D.label o = 0
    · rw [h',zero_dotProduct,zero_smul]
    rw [hu _ ⟨ho,(D.flag_live D.hf ho.1).mp h'⟩ h,zero_smul]
  have ht := LinearMap.mem_ker.mp (hl (D.closed hv Y))
  rw [D.stack_eq,D.two_sum _ hh,map_add,map_smul,map_smul] at ht
  have ha (l) : T (D.transit f l v) = (D.label l ⬝ᵥ u) * (D.sample x l ⬝ᵥ v) := by
    change x ⬝ᵥ dy (a l *ᵥ v) (D.label l) *ᵥ u = _
    rw [dy_project,dotProduct_smul,smul_eq_mul,dotProduct_mulVec]
  rw [ha k,ha i,hk,mul_zero,smul_zero,zero_add] at ht
  have hn : trace (b i*Y) ≠ 0 := by
    intro hn
    obtain ⟨d,hd⟩ := he.2
    have hh' := hd Y _ hv
    rw [D.two_sum _ hh,hn,hk,zero_smul,zero_smul,smul_zero,zero_add] at hh'
    exact smul_ne_zero hz hv0 hh'.symm
  exact (mul_eq_zero.mp ((smul_eq_zero_iff_right hn).mp ht)).resolve_right hi

theorem local_label (he : D.hears x z) (hx : x ≠ 0) (hz : z ≠ 0)
    (hu : ∀ o ∈ D.painted, x ⬝ᵥ D.lead o ≠ 0 → D.label o ∈ L)
    (hi : i ∈ D.circuit) : D.label i ∈ L := by
  obtain ⟨k,Y,hh,hy⟩ := D.detect he hx hz hi
  rw [← normal_normal L,normal_mem]
  intro u hu'
  exact D.sample_lines he hh hy u fun _ ho h => (dotProduct_comm _ _).trans
    (normal_mem.mp hu' _ (hu _ ho h))

theorem echoes_unique (hx : x ≠ 0) (hz : z ≠ 0)
    (h : D.hears x z) (h' : D.hears x w) : w ∈ F₃ ∙ z := by
  obtain ⟨i,hi⟩ := D.present
  obtain ⟨k,Y,hh,hy⟩ := D.detect h hx hz hi
  obtain ⟨d,hd⟩ := h.2
  obtain ⟨d',hd'⟩ := h'.2
  obtain ⟨v,hv,hv0,hk⟩ := D.kernel x k
  have ht := hd Y _ hv
  have ht' := hd' Y _ hv
  rw [D.two_sum _ hh,hk,zero_smul,smul_zero,zero_add,← mul_smul] at ht ht'
  let r := trace (dy w x * Y) / trace (dy z x * Y)
  have he : d' i = r • d i := by
    have hu : trace (b i*Y) * (D.sample x i ⬝ᵥ v) ≠ 0 :=
      fun h => smul_ne_zero hy hv0 (ht.symm.trans (by rw [h,zero_smul]))
    apply smul_right_injective _ hu
    dsimp only
    rw [ht',smul_comm _ r,ht,← mul_smul,show r * trace (dy z x * Y) = _
      from div_mul_cancel₀ _ hy]
  have hX : dy (w - r • z) x ∈ D.host := by
    rw [dy,sub_vecMulVec,smul_vecMulVec]
    exact sub_mem h'.1 (smul_mem _ _ h.1)
  have hz' := D.amplify hi hX fun n U hn => by
    obtain ⟨v,hv,hv0,ht⟩ := D.kernel x n
    have h₁ := hd U _ hv
    have h₂ := hd' U _ hv
    rw [D.two_sum _ hn,ht,zero_smul,smul_zero,zero_add] at h₁ h₂
    rw [he,smul_comm (D.sample _ _ ⬝ᵥ _) r,smul_comm _ r,h₁,← mul_smul] at h₂
    rw [dy,sub_vecMulVec,smul_vecMulVec,sub_mul,smul_mul_assoc,trace_sub,trace_smul,
      smul_eq_mul,sub_eq_zero]
    exact (smul_left_injective F₃ hv0) h₂.symm
  obtain ⟨u,hu⟩ := dual_vector hx
  have hl := congrArg (fun M => M *ᵥ u) hz'
  rw [dy_project,hu,one_smul,zero_mulVec,sub_eq_zero] at hl
  exact mem_span_singleton.mpr ⟨r,hl.symm⟩

abbrev channel (D : Ribbon a b c P s f) (z : V F₃) := D.network.comap (rowFan z)

theorem via : x ∈ D.channel z ↔ dy x z ∈ D.network := by
  rw [channel,mem_comap,rowFan_apply]

theorem through (hi : i ∈ D.single) :
    D.source i ≤ D.channel (D.label i) := by
  obtain ⟨Y,hy,he⟩ := D.take hi
  rintro _ ⟨v,hv,rfl⟩
  have hh := D.closed hv Y
  rw [D.stack_eq,sum_eq_single_of_mem i (Set.mem_toFinset.mpr hi.1) (fun n hn hn' => by
    rw [he n (Set.mem_toFinset.mp hn) hn',zero_smul])] at hh
  exact D.via.mpr ((D.network.smul_mem_iff hy).mp hh)

theorem aperture (hi : i ∈ D.ridge) (hi' : i ∈ D.single)
    (hy : D.label i ⬝ᵥ y = 0) : finrank F₃ (D.network.map (BasisCase.pick y)) ≤ 1 := by
  have he : Function.Injective (rowFan (D.label i)) := by
    intro u v hh
    obtain ⟨w,hw⟩ := dual_vector (D.tag hi)
    simpa [rowFan_apply,dy_project,hw] using congrArg (fun X => X *ᵥ w) hh
  have hl : (D.source i).map (rowFan (D.label i)) ≤ D.network ⊓ (BasisCase.pick y).ker := by
    rintro _ ⟨v,hv,rfl⟩
    refine ⟨D.through hi' hv,?_⟩
    change rowFan (D.label i) v *ᵥ y = 0
    rw [rowFan_apply,dy_project,hy,zero_smul]
  have hu := finrank_mono hl
  rw [dim_inj _ _ he,D.source_dim hi.1] at hu
  have := D.network_le
  have := dim_map (BasisCase.pick y) D.network
  omega

theorem dual {D : Ribbon a b c P s f} (h : D.label k ∉ F₃ ∙ D.label i) :
    ∃ y, D.label i ⬝ᵥ y = 0 ∧ D.label k ⬝ᵥ y ≠ 0 := by
  rw [← normal_normal (F₃ ∙ D.label i),normal_mem] at h
  push Not at h
  obtain ⟨y,hy,he⟩ := h
  exact ⟨y,by rw [dotProduct_comm];exact normal_mem.mp hy _ (mem_span_singleton_self _),he⟩

theorem same_single (hi : i ∈ D.ridge) (hi' : i ∈ D.single)
    (hk : k ∈ D.single) : D.label k ∈ F₃ ∙ D.label i := by
  by_contra hn
  obtain ⟨y,hy,he⟩ := dual hn
  have hl : D.source k ≤ D.network.map (BasisCase.pick y) := by
    intro v hv
    apply ((D.network.map (BasisCase.pick y)).smul_mem_iff he).mp
    exact ⟨_,D.via.mp (D.through hk hv),dy_project _ _ _⟩
  have := (D.source_dim hk.1).ge.trans ((finrank_mono hl).trans (D.aperture hi hi' hy))
  omega

theorem tag_space (hi : i ∈ s) : D.label i ∈ (hull c s).map (scan f) :=
  ⟨_,mem_hull _ hi,rfl⟩

theorem limited (hi : i ∈ D.ridge) (hi' : i ∈ D.single)
    (hk : k ∈ s) (hk' : D.label k ∉ F₃ ∙ D.label i)
    (ho : o ∈ D.painted) (ho' : D.label o ∉ F₃ ∙ D.label i)
    (hm : m ∈ D.painted) (hm' : D.label m ∉ F₃ ∙ D.label i) :
    D.source o = D.source m := by
  obtain ⟨y,hy,he⟩ := dual hk'
  have h (u) (hu : u ∈ D.painted) (hu' : D.label u ∉ F₃ ∙ D.label i) :
      D.source u = D.network.map (BasisCase.pick y) := by
    have ha : Apart F₃ (D.label i) (D.label k) := ⟨D.tag hi,hk'⟩
    obtain ⟨r,t,ht⟩ := ha.expand (D.full_flag D.hf) (D.tag_space hi.1.1) (D.tag_space hk)
      (D.tag_space hu.1.1)
    have ht0 : t ≠ 0 := fun h => hu' (mem_span_singleton.mpr ⟨r,by rw [ht,h,zero_smul,add_zero]⟩)
    have hv : D.label u ⬝ᵥ y ≠ 0 := by
      rw [ht,add_dotProduct,smul_dotProduct,smul_dotProduct,hy,smul_zero,zero_add]
      exact smul_ne_zero ht0 he
    apply Submodule.eq_of_le_of_finrank_le _ ((D.aperture hi hi' hy).trans (D.one_source hu.1).ge)
    rw [D.generated hu.1,span_singleton_le_iff_mem]
    apply ((D.network.map (BasisCase.pick y)).smul_mem_iff hv).mp
    exact ⟨_,mem_hull (D.joint f) hu.1,dy_project _ _ _⟩
  exact (h _ ho ho').trans (h _ hm hm').symm

theorem shapes (hL : finrank F₃ L ≤ 1) : ∃ k ∈ D.painted, D.label k ∉ L := by
  by_contra! h
  obtain ⟨i,hi,he⟩ := D.unbound hL
  rw [← normal_normal L,normal_mem] at he
  push Not at he
  obtain ⟨y,hy,hu⟩ := he
  have hz : dy y f ∈ perp (byCols P) := by
    rw [perp_cols,D.hf]
    exact dy_rows (mem_span_singleton_self _) _
  have hh (k : I) : trace (c k * dy y f) = D.label k ⬝ᵥ y := by
    rw [dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,dotProduct_mulVec]
  let t := s ∩ seen c (dy y f)
  have ht : t ⊆ D.regular := by
    intro k hk
    refine ⟨hk.1,fun h' => hk.2 ?_⟩
    rw [hh,dotProduct_comm,normal_mem.mp hy _ (h _ ⟨h',hk.1,_,hz,hk.2⟩)]
  have he : t.Nonempty := ⟨i,hi.1.1,by rwa [seen,Set.mem_ofPred,hh]⟩
  have := D.projected hz (t := t) rfl
  have := D.two_reads (ht.trans Set.sdiff_subset) (D.label_min D.eight hz rfl he)
  have := width_drop b ht
  have := D.regular_width
  have := D.five
  omega

theorem single_channel (hi : i ∈ D.ridge) (hi' : i ∈ D.single) :
    D.source i = D.channel (D.label i) := by
  obtain ⟨o,ho,he⟩ := D.shapes (Twin.one _ (D.label i))
  have hs : (D.channel (D.label i)).map (rowFan (D.label i)) < D.network := by
    refine lt_of_le_not_ge (Submodule.map_comap_le _ _) (fun h => ?_)
    obtain ⟨v,hv,hh⟩ := h (mem_hull (D.joint f) ho.1)
    rw [rowFan_apply] at hh
    exact he ((dy_rows_iff (D.point ho.1.1).2).mp (show D.joint f o ∈ byRows (F₃ ∙ D.label i)
      from hh ▸ dy_rows (mem_span_singleton_self (D.label i)) v))
  have ht := (finrank_lt_finrank_of_lt hs).trans_le D.network_le
  have hu : Function.Injective (rowFan (D.label i)) := by
    intro u v hh
    obtain ⟨w,hw⟩ := dual_vector (D.tag hi)
    simpa [rowFan_apply,dy_project,hw] using congrArg (fun X => X *ᵥ w) hh
  rw [dim_inj _ _ hu] at ht
  apply Submodule.eq_of_le_of_finrank_le (D.through hi')
  rw [D.source_dim hi.1]
  exact Nat.le_of_lt_succ ht

theorem in_channel (ho : o ∈ D.painted) : D.source o ≤ D.channel (D.label o) := by
  rw [D.generated ho.1,span_singleton_le_iff_mem,D.via]
  exact mem_hull (D.joint f) ho.1

theorem on_label (hi : i ∈ D.ridge) (hi' : i ∈ D.single)
    (ho : o ∈ D.painted) (hh : D.label o ∈ F₃ ∙ D.label i) : D.source o ≤ D.source i := by
  rw [D.single_channel hi hi']
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (Twin.other_eq
    ((D.flag_live D.hf ho.1.1).mpr ho.2) hh)
  intro v hv
  rw [D.via,← hr,dy,vecMulVec_smul]
  exact smul_mem _ _ (D.via.mp (D.in_channel ho hv))

theorem off_label (hi : i ∈ D.ridge) (hi' : i ∈ D.single)
    (hm : m ∈ D.painted) (hm' : D.label m ∉ F₃ ∙ D.label i)
    (hm'' : D.lead m ∉ D.source i)
    (ho : o ∈ D.painted) (ho' : D.label o ∉ F₃ ∙ D.label i) :
    D.label o ∈ F₃ ∙ D.label m := by
  have ha : Apart F₃ (D.label i) (D.label m) := ⟨D.tag hi,hm'⟩
  obtain ⟨r,t,ht⟩ := ha.expand (D.full_flag D.hf) (D.tag_space hi.1.1) (D.tag_space hm.1.1)
    (D.tag_space ho.1.1)
  have he := D.limited hi hi' hm.1.1 hm' ho ho' hm hm'
  have hu := D.via.mp (D.in_channel ho (he.ge (D.point hm.1.1).1))
  rw [ht,dy,vecMulVec_add,vecMulVec_smul,vecMulVec_smul] at hu
  by_cases hn : r = 0
  · rw [ht,hn,zero_smul,zero_add];exact smul_mem _ _ (mem_span_singleton_self _)
  apply (hm'' ?_).elim
  rw [D.single_channel hi hi',D.via]
  exact (D.network.smul_mem_iff hn).mp ((Submodule.add_mem_iff_left _
    (smul_mem _ t (D.via.mp (D.in_channel hm (D.point hm.1.1).1)))).mp hu)

theorem on_hears (hi : i ∈ D.ridge) (hi' : i ∈ D.single)
    (hx : x ∈ normal (D.source i)) (hh : dy z x ∈ D.host) :
    D.hears x z := by
  obtain ⟨m,hm,hm'⟩ := D.shapes (Twin.one _ (D.label i))
  refine D.hear_one hh (L := D.source m) ?_ (D.one_source hm.1).le
  intro o ho hn
  exact (D.limited hi hi' hm.1.1 hm' ho
    (fun h => hn (normal_mem.mp hx _ (D.on_label hi hi' ho h (D.point ho.1.1).1))) hm hm').le

theorem combined (hi : i ∈ D.regular) (hne : i ≠ k)
    (hb : b i ∈ F₃ ∙ b k) (t : F₃) (hL : finrank F₃ L ≤ 1) :
    ¬∀ v ∈ P, (a i - t • a k) *ᵥ v ∈ L := by
  intro h
  obtain ⟨d,hd⟩ := mem_span_singleton.mp hb
  let a' : I → M F₃ := fun j => if j = i then a i - t • a k else a j
  let c' : I → M F₃ := fun j => if j = k then c k + (t*d) • c i else c j
  have hh : Formula a' b c' := D.formula.pair_move hne hd.symm t
  have ht : active a' (byCols P) ⊆ s := by
    rintro o ⟨Y,hy,he⟩
    by_cases h : o = i
    · rw [h];exact hi.1
    exact D.active_eq.le ⟨Y,hy,by simpa only [seen,Set.mem_ofPred,a',ite_eq_right h] using he⟩
  have F : Frame a' b c' P s := ⟨hh,D.length,D.plane,Set.eq_of_subset_of_ncard_le ht
    (D.size.le.trans (hh.block_support D.length D.plane (Set.Subset.refl _))),D.size⟩
  let E := always_five F
  have ha (l) (hl : l ∈ E.regular) : l ≠ i := by
    rintro rfl
    have hu : E.source l ≤ L := by
      rintro _ ⟨v,hv,rfl⟩
      change a' l *ᵥ v ∈ L
      simpa only [a',ite_eq_left rfl] using h v hv
    have := (E.source_dim hl).ge.trans ((finrank_mono hu).trans hL)
    omega
  have hs : E.regular ⊆ D.regular \ {i} := by
    intro l hl
    have hi' := ha _ hl
    refine ⟨⟨hl.1,fun h => hl.2 ?_⟩,hi'⟩
    obtain ⟨L,hL,h⟩ := h
    refine ⟨L,hL,h.1,fun v hv => ?_⟩
    simpa only [a',ite_eq_right hi'] using h.2 v hv
  have := E.regular_five.trans (Set.ncard_mono hs)
  rw [Set.ncard_sdiff_singleton_of_mem hi,D.five] at this
  omega

theorem pair_ridge (hi : i ∈ D.regular) (hk : k ∈ D.regular) (hne : i ≠ k)
    (hb : b i ∈ F₃ ∙ b k) : i ∈ D.circuit := by
  exact ⟨hi,(span_singleton_le_iff_mem _ _).mpr (mem_hull b (s := D.regular \ {i}) ⟨hk,hne.symm⟩) hb⟩

theorem pair_remainder (hi : i ∈ D.regular) (hk : k ∈ D.regular) (hne : i ≠ k)
    (hb : b i ∈ F₃ ∙ b k) (ho : o ∈ D.regular) (hoi : o ≠ i) (hok : o ≠ k) :
    o ∈ D.single := by
  obtain ⟨Y,hy,hu⟩ := D.sector (D.pair_ridge hi hk hne hb) ho hoi
  refine D.other ho hy fun l hl hlo => ?_
  by_cases h : l = i
  · obtain ⟨d,hd⟩ := mem_span_singleton.mp hb
    rw [h,← hd,smul_mul_assoc,trace_smul,hu _ hk hok.symm hne.symm,smul_zero]
  exact hu _ hl hlo h

theorem off_pair (hi : i ∈ D.regular) (hk : k ∈ D.regular) (hne : i ≠ k)
    (hb : b i ∈ F₃ ∙ b k) (ho : o ∈ D.ridge) (ho' : o ∈ D.single) :
    D.label i ∈ F₃ ∙ D.label o := by
  by_contra hn
  obtain ⟨y,hy,he⟩ := dual hn
  obtain ⟨Y,hY,hu⟩ := D.sector (D.pair_ridge hi hk hne hb) hk hne.symm
  have ha : trace (b i*Y) ≠ 0 := by
    intro ht
    apply (D.other hk hY fun l hl hlk => by
      by_cases h : l = i
      · rwa [h]
      exact hu l hl hlk h).2
    exact D.pair_ridge hk hi hne.symm (Twin.other_eq (D.clean hi.1) hb)
  let r := trace (b i * Y) * (D.label i ⬝ᵥ y)
  let t := trace (b k * Y) * (D.label k ⬝ᵥ y)
  have hr : r ≠ 0 := mul_ne_zero ha he
  refine D.combined hi hne hb (-(t/r)) (D.aperture ho ho' hy) (fun v hv => ?_)
  have hl : BasisCase.pick y (D.stack v Y) ∈ D.network.map (BasisCase.pick y) :=
    ⟨_,D.closed hv Y,rfl⟩
  rw [D.stack_eq,D.two_sum _ ⟨D.pair_ridge hi hk hne hb,hk,hne.symm,hY,hu⟩,
    map_add,map_smul,map_smul,add_comm] at hl
  change trace (b i*Y) • dy (a i *ᵥ v) (D.label i) *ᵥ y +
    trace (b k*Y) • dy (a k *ᵥ v) (D.label k) *ᵥ y ∈ _ at hl
  rw [dy_project,dy_project,← mul_smul,← mul_smul] at hl
  apply ((D.network.map (BasisCase.pick y)).smul_mem_iff hr).mp
  rw [sub_mulVec,smul_mulVec,neg_smul,sub_neg_eq_add,smul_add,← mul_smul,mul_div_cancel₀ _ hr]
  exact hl

/-- On five regular positions the b factors are projectively distinct. -/
theorem apart_reads (hi : i ∈ D.regular) (hk : k ∈ D.regular) (hne : i ≠ k) :
    Apart F₃ (b k) (b i) := by
  refine ⟨D.clean hk.1,fun hb => ?_⟩
  obtain ⟨o,ho,h⟩ := Set.not_subset.mp (show ¬ D.ridge ⊆ {i,k} from fun hh => by
    have := D.ridge_size.trans ((Set.ncard_mono hh).trans (Set.ncard_pair hne).le)
    omega)
  have ho' := D.pair_remainder hi hk hne hb ho.1 (fun he => h (Or.inl he)) (fun he => h (Or.inr he))
  obtain ⟨l,hl,he⟩ := D.unbound (Twin.one _ (D.label o))
  by_cases h : l = i
  · subst l;exact he (D.off_pair hi hk hne hb ho ho')
  by_cases h' : l = k
  · subst l;exact he (D.off_pair hk hi hne.symm (Twin.other_eq (D.clean hi.1) hb) ho ho')
  exact he (D.same_single ho ho' (D.pair_remainder hi hk hne hb hl.1 h h'))

end Ribbon

end

/-- Restricting to the case where the joint labels span at most two dimensions. -/
structure DuoLabel (a b c : I → M F₃) (P : Lines F₃) (s : Set I) (f : V F₃) : Prop
    extends Ribbon a b c P s f where
  small : finrank F₃ toRibbon.network ≤ 2

variable {a b c : I → M F₃} {P Q L : Lines F₃} {X Y Z : M F₃}
    {f x y z u v w : V F₃} {m n o : I}

namespace DuoLabel

variable (D : DuoLabel a b c P s f)

theorem coupled (hi : i ∈ D.ridge) : i ∈ D.circuit := by
  by_contra hn
  have hi' : i ∈ D.single := ⟨hi.1,hn⟩
  have hl : D.network ≤ byRows (F₃ ∙ D.label i) := by
    have hh : (D.source i).map (rowFan (D.label i)) ≤ D.network := by
      rintro _ ⟨v,hv,rfl⟩
      exact D.through hi' hv
    have he : Function.Injective (rowFan (D.label i)) := by
      intro u v hh
      obtain ⟨w,hw⟩ := dual_vector (D.tag hi)
      simpa [rowFan_apply,dy_project,hw] using congrArg (fun X => X *ᵥ w) hh
    rw [← Submodule.eq_of_le_of_finrank_le hh
      (by rw [dim_inj _ _ he,D.source_dim hi.1];exact D.small)]
    rintro _ ⟨v,_,rfl⟩
    rw [rowFan_apply]
    exact dy_rows (mem_span_singleton_self _) _
  obtain ⟨o,ho,he⟩ := D.shapes (Twin.one _ (D.label i))
  exact he ((dy_rows_iff (D.point ho.1.1).2).mp (hl (mem_hull (D.joint f) ho.1)))

theorem projection (hi : i ∈ D.ridge) (hk : k ∈ D.ridge)
    (hy : D.label i ⬝ᵥ y = 0) (hy' : D.label k ⬝ᵥ y ≠ 0) :
    D.source k = D.network.map (BasisCase.pick y) := by
  have hn : k ≠ i := fun h => hy' (by rwa [h])
  obtain ⟨Y,hY,hu⟩ := D.sector (D.coupled hi) hk.1 hn
  apply Submodule.eq_of_le_of_finrank_le _ ((Submodule.finrank_map_le _ _).trans
    (D.small.trans (D.source_dim hk.1).ge))
  rintro _ ⟨v,hv,rfl⟩
  have hl : BasisCase.pick y (D.stack v Y) ∈ D.network.map (BasisCase.pick y) :=
    ⟨_,D.closed hv Y,rfl⟩
  rw [D.stack_eq,D.two_sum _ ⟨D.coupled hi,hk.1,hn,hY,hu⟩,
    map_add,map_smul,map_smul] at hl
  change trace (b k*Y) • dy (a k *ᵥ v) (D.label k) *ᵥ y +
    trace (b i*Y) • dy (a i *ᵥ v) (D.label i) *ᵥ y ∈ _ at hl
  rw [dy_project,dy_project,hy,zero_smul,smul_zero,add_zero] at hl
  exact ((D.network.map (BasisCase.pick y)).smul_mem_iff hy').mp
    (((D.network.map (BasisCase.pick y)).smul_mem_iff hY).mp hl)

theorem hollow (hi : i ∈ D.ridge) (h : x ∈ D.channel (D.label i)) : x = 0 := by
  obtain ⟨k,hk,hk'⟩ := D.unbound (Twin.one _ (D.label i))
  obtain ⟨y,hy,he⟩ := Ribbon.dual hk'
  have hu := dim_map (BasisCase.pick y) D.network
  rw [← D.projection hi hk hy he,D.source_dim hk.1] at hu
  have := D.small
  have ht : D.network ⊓ (BasisCase.pick y).ker = ⊥ :=
    Submodule.finrank_eq_zero.mp (show finrank F₃ (D.network ⊓ (BasisCase.pick y).ker :
      Family F₃) = 0 by omega)
  have he' : dy x (D.label i) = 0 := (Submodule.mem_bot _).mp (ht.le
    ⟨D.via.mp h,show dy x (D.label i) *ᵥ y = 0 by rw [dy_project,hy,zero_smul]⟩)
  obtain ⟨u,hu⟩ := dual_vector (D.tag hi)
  simpa only [dy_project,hu,one_smul,zero_mulVec] using congrArg (fun M => M *ᵥ u) he'

theorem avoided (hi : i ∈ D.ridge) (hm : m ∈ D.painted) : D.label m ∉ F₃ ∙ D.label i := by
  intro hn
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (Twin.other_eq
    ((D.flag_live D.hf hm.1.1).mpr hm.2) hn)
  apply (D.point hm.1.1).2
  apply D.hollow hi
  rw [D.via,← hr,dy,vecMulVec_smul]
  exact smul_mem D.network r (mem_hull (D.joint f) hm.1)

theorem includes (hk : k ∈ D.ridge) (hm : m ∈ D.painted) : D.lead m ∈ D.source k := by
  obtain ⟨i,hi,he⟩ := D.unbound (Twin.one _ (D.label k))
  obtain ⟨y,hy,hy'⟩ := Ribbon.dual (show D.label k ∉ F₃ ∙ D.label i from
    fun h => he (Twin.other_eq (D.tag hk) h))
  have ha : Apart F₃ (D.label i) (D.label k) :=
    ⟨D.tag hi,fun h => he (Twin.other_eq (D.tag hk) h)⟩
  obtain ⟨r,t,ht⟩ := ha.expand (D.full_flag D.hf) (D.tag_space hi.1.1) (D.tag_space hk.1.1)
    (D.tag_space hm.1.1)
  have hu : D.label m ⬝ᵥ y ≠ 0 := by
    rw [ht,add_dotProduct,smul_dotProduct,smul_dotProduct,hy,smul_zero,zero_add]
    exact smul_ne_zero (show t ≠ 0 from fun h =>
      D.avoided hi hm (mem_span_singleton.mpr ⟨r,by rw [ht,h,zero_smul,add_zero]⟩)) hy'
  rw [D.projection hi hk hy hy']
  apply ((D.network.map (BasisCase.pick y)).smul_mem_iff hu).mp
  exact ⟨_,mem_hull (D.joint f) hm.1,dy_project _ _ _⟩

theorem common (hk : k ∈ D.ridge) (hl : l ∈ D.ridge) : D.source k = D.source l := by
  obtain ⟨i,hi,he⟩ := D.unbound (Twin.one _ (D.label k))
  obtain ⟨y,hy,hy'⟩ := Ribbon.dual (show D.label k ∉ F₃ ∙ D.label i from
    fun h => he (Twin.other_eq (D.tag hk) h))
  apply Submodule.eq_of_le_of_finrank_le _ (by rw [D.source_dim hk.1,D.source_dim hl.1])
  rw [D.projection hi hk hy hy',map_le_iff_le_comap]
  apply hull_le.mpr
  intro o ho
  change dy (D.lead o) (D.label o) *ᵥ y ∈ D.source l
  rw [dy_project]
  by_cases h : D.label o = 0
  · rw [h,zero_dotProduct,zero_smul];exact zero_mem _
  exact smul_mem _ _ (D.includes hl ⟨ho,(D.flag_live D.hf ho.1).mp h⟩)

/-- Compare two same-color positions using the word supported on the pair. -/
theorem linked (hi : i ∈ D.ridge) (hk : k ∈ D.ridge) (hne : i ≠ k)
    (hl : D.label i ∈ F₃ ∙ D.label k) :
    ∃ C : M F₃, (∀ v ∈ P, C *ᵥ b i *ᵥ a i *ᵥ v = v) ∧
      ∀ o ∈ D.regular, o ≠ i → o ≠ k → ∀ x ∈ D.source i, C *ᵥ b o *ᵥ x = 0 := by
  obtain ⟨Y,hy,hu⟩ := D.sector (D.coupled hk) hi.1 hne
  have hh : D.pair k i Y := ⟨D.coupled hk,hi.1,hne,hy,hu⟩
  obtain ⟨r,hr⟩ := mem_span_singleton.mp hl
  have hstack (v) : D.stack v Y = dy
      (trace (b i*Y) • r • (a i *ᵥ v) + trace (b k*Y) • (a k *ᵥ v)) (D.label k) := by
    rw [D.stack_eq,D.two_sum _ hh]
    change trace (b i*Y) • dy (a i *ᵥ v) (D.label i) +
      trace (b k*Y) • dy (a k *ᵥ v) (D.label k) = _
    simp only [← hr,dy,vecMulVec_smul,add_vecMulVec,smul_vecMulVec]
  have he (v) (hv : v ∈ P) (o) (ho : o ∈ D.regular) :
      trace (b i*Y) • (c i - r • c k) *ᵥ b o *ᵥ a i *ᵥ v = trace (b o*Y) • v := by
    have hu := D.closed hv Y
    rw [hstack] at hu
    have h₀ := D.hollow hk (D.via.mpr hu)
    have h₁ : ∑ l ∈ D.regular.toFinset, trace (b l*Y) • D.transit f l v = 0 := by
      rw [← D.stack_eq,hstack,h₀,dy,zero_vecMulVec]
    obtain ⟨F,hF⟩ := D.interpolate D.hf (mem_hull _ ho)
    have ht := D.aligned_sum D.hf hv hF Y
    simp only [smul_sub,sum_sub_distrib,← map_smul F,← map_sum F,h₁,map_zero,sub_zero] at ht
    rw [D.two_sum _ hh] at ht
    have hz := congrArg ((c k).mulVecLin.comp (b o).mulVecLin) h₀
    simp only [map_add,map_smul,map_zero,LinearMap.comp_apply,mulVecLin_apply] at hz
    rw [sub_mulVec,smul_mulVec,smul_sub,eq_neg_of_add_eq_zero_left hz,sub_neg_eq_add]
    exact ht
  refine ⟨_,fun v hv => smul_right_injective _ hy (he v hv i hi.1),?_⟩
  rintro o ho hoi hok _ ⟨v,hv,rfl⟩
  exact (smul_eq_zero_iff_right hy).mp (by
    change trace (b i * Y) • (c i - r • c k) *ᵥ b o *ᵥ a i *ᵥ v = 0
    rw [he _ hv _ ho,hu o ho hoi hok,zero_smul])

theorem restricts (hi : i ∈ D.ridge) (hk : k ∈ D.ridge) (hne : i ≠ k)
    (hl : D.label i ∈ F₃ ∙ D.label k) (hm : m ∈ D.ridge) (hn : n ∈ D.ridge)
    (hmn : m ≠ n) (hu : D.label m ∈ F₃ ∙ D.label n) : m = i ∨ m = k := by
  by_contra! hne'
  obtain ⟨C,hC,h⟩ := D.linked hi hk hne hl
  obtain ⟨B,hB,_⟩ := D.linked hm hn hmn hu
  have he : P ≤ C.mulVecLin.range := fun v hv => ⟨_,hC _ hv⟩
  have ht : D.source m ⊓ (b m).mulVecLin.ker = ⊥ := by
    refine disjoint_iff.mp (disjoint_def.mpr ?_)
    rintro _ ⟨v,hv,rfl⟩ he
    have hu := hB v hv
    change b m *ᵥ a m *ᵥ v = 0 at he
    rw [he,mulVec_zero] at hu
    rw [← hu,mulVecLin_apply,mulVec_zero]
  have hl' : (D.source m).map (b m).mulVecLin ≤ C.mulVecLin.ker := by
    rintro _ ⟨x,hx,rfl⟩
    exact h _ hm.1 hne'.1 hne'.2 x ((D.common hm hi).le hx)
  have hc := finrank_mono he
  rw [D.plane] at hc
  have hh := C.mulVecLin.finrank_range_add_finrank_ker
  rw [dimV] at hh
  have hi' := dim_map (b m).mulVecLin (D.source m)
  rw [D.source_dim hm.1,ht,finrank_bot] at hi'
  have := finrank_mono hl'
  change finrank F₃ C.mulVecLin.range + finrank F₃ C.mulVecLin.ker = 3 at hh
  change 2 ≤ finrank F₃ C.mulVecLin.range at hc
  omega

theorem signs : ∃ u v, ∀ i ∈ D.ridge, D.label i ∈ F₃ ∙ u ∨ D.label i ∈ F₃ ∙ v := by
  obtain ⟨m,hm,_⟩ := D.shapes (L := ⊥) (by rw [finrank_bot];omega)
  obtain ⟨n,hn,he⟩ := D.shapes (Twin.one _ (D.label m))
  have ha : Apart F₃ (D.label m) (D.label n) := ⟨(D.flag_live D.hf hm.1.1).mpr hm.2,he⟩
  refine ⟨D.label m + D.label n,D.label m - D.label n,fun i hi => ?_⟩
  obtain ⟨r,t,ht⟩ := ha.expand (D.full_flag D.hf) (D.tag_space hm.1.1) (D.tag_space hn.1.1)
    (D.tag_space hi.1.1)
  have hr0 : r ≠ 0 := fun h => D.avoided hi hn
    (Twin.other_eq (D.tag hi) (mem_span_singleton.mpr ⟨t,by rw [ht,h,zero_smul,zero_add]⟩))
  have ht0 : t ≠ 0 := fun h => D.avoided hi hm
    (Twin.other_eq (D.tag hi) (mem_span_singleton.mpr ⟨r,by rw [ht,h,zero_smul,add_zero]⟩))
  rcases Scalar.signs _ _ hr0 ht0 with rfl|rfl
  · exact Or.inl (mem_span_singleton.mpr ⟨_,(smul_add _ _ _).trans ht.symm⟩)
  exact Or.inr (mem_span_singleton.mpr ⟨r,by rw [smul_sub,ht,neg_smul,sub_eq_add_neg]⟩)

abbrev cluster (D : DuoLabel a b c P s f) (x : V F₃) :=
  {i ∈ D.ridge | D.label i ∈ F₃ ∙ x}

theorem scarce (h : ∀ i ∈ D.ridge, D.label i ∈ F₃ ∙ u ∨ D.label i ∈ F₃ ∙ v) :
    (D.cluster u).ncard ≤ 1 := by
  by_contra! hn
  obtain ⟨i,k,hi,hk,hne⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).mp hn
  have he : D.label i ∈ F₃ ∙ D.label k := Twin.line_of_mem (Twin.one _ u)
    hk.2 (D.tag hk.1) hi.2
  have hl : D.ridge ⊆ {i,k} ∪ D.cluster v := by
    intro l hl
    by_cases h' : l = i
    · exact Or.inl (Or.inl h')
    rcases h l hl with ht|ht
    · exact Or.inl (D.restricts hi.1 hk.1 hne he hl hi.1 h'
        (Twin.line_of_mem (Twin.one _ u) hi.2 (D.tag hi.1) ht))
    exact Or.inr ⟨hl,ht⟩
  have hh : 1 < (D.cluster v).ncard := by
    have := D.ridge_size.trans ((Set.ncard_mono hl).trans (Set.ncard_union_le _ _))
    rw [Set.ncard_pair hne] at this;omega
  obtain ⟨m,n,hm,hn,hmn⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).mp hh
  have hw (l) (hl : l ∈ D.cluster v) : l = i ∨ l = k := by
    by_cases h : l = m
    · subst l;exact D.restricts hi.1 hk.1 hne he hm.1 hn.1 hmn
        (Twin.line_of_mem (Twin.one _ v) hn.2 (D.tag hn.1) hm.2)
    exact D.restricts hi.1 hk.1 hne he hl.1 hm.1 h
      (Twin.line_of_mem (Twin.one _ v) hm.2 (D.tag hm.1) hl.2)
  have hu : D.ridge ⊆ {i,k} := fun l h => (hl h).elim id (hw _)
  have := D.ridge_size.trans ((Set.ncard_mono hu).trans (Set.ncard_pair hne).le)
  omega

include D in
theorem impossible : False := by
  obtain ⟨u,v,h⟩ := D.signs
  have he : D.ridge ⊆ D.cluster u ∪ D.cluster v :=
    fun i hi => (h i hi).imp (fun hu => ⟨hi,hu⟩) (fun hv => ⟨hi,hv⟩)
  have := D.ridge_size.trans ((Set.ncard_mono he).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add (D.scarce h) (D.scarce (fun i hi => (h i hi).symm)))))
  omega

end DuoLabel

namespace Ribbon

variable (D : Ribbon a b c P s f)

theorem full_network : finrank F₃ D.network = 3 :=
  le_antisymm D.network_le (Nat.le_of_not_gt (fun h => DuoLabel.impossible
    (show DuoLabel a b c P s f from ⟨D,Nat.le_of_lt_succ h⟩)))

theorem regular_circuit (hi : i ∈ D.circuit) : b i ∈ hull b (D.circuit \ {i}) := by
  obtain ⟨w,hw⟩ := (sum_image _ _).ge hi.2
  rw [← hw,Fintype.linearCombination_apply]
  refine sum_mem fun o _ => ?_
  by_cases h : o.val ∈ D.circuit
  · exact smul_mem _ _ (mem_hull b (s := D.circuit \ {i}) ⟨h,o.property.2⟩)
  obtain ⟨Y,hy,hu⟩ := D.take (show o.val ∈ D.single from ⟨o.property.1,h⟩)
  have he := hu i hi.1 (Ne.symm (show o.val ≠ i from o.property.2))
  rw [← hw,Fintype.linearCombination_apply,sum_mul,trace_sum] at he
  have he' : (∑ j : (D.regular \ {i} : Set I), trace (w j • onSet b (D.regular \ {i}) j * Y)) = 0 := by
    refine Eq.trans ?_ he
    exact sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)
  rw [sum_eq_single_of_mem o (mem_univ _) (fun l _ hl => by
      rw [smul_mul_assoc,trace_smul,show trace (onSet b _ l*Y) = _ from
        hu _ l.property.1 (fun h => hl (Subtype.ext h)),smul_zero]),
    smul_mul_assoc,trace_smul] at he'
  rw [(smul_eq_zero_iff_left hy).mp he',zero_smul];exact zero_mem _

theorem many : 3 ≤ D.circuit.ncard := by
  obtain ⟨i,hi⟩ := D.present
  have he := D.regular_circuit hi
  by_contra! h
  have ht := Set.ncard_sdiff_singleton_of_mem hi
  rcases Nat.eq_zero_or_pos (D.circuit \ {i}).ncard with hn|hn
  · rw [(Set.ncard_eq_zero (Set.toFinite _)).mp hn] at he
    exact D.clean hi.1.1 (by simpa [hull] using he)
  obtain ⟨k,hk⟩ := Set.ncard_eq_one.mp (show (D.circuit \ {i}).ncard = 1 by omega)
  have hk' : k ∈ D.circuit \ {i} := hk.ge (Set.mem_singleton _)
  rw [hk,show hull b {k} = F₃ ∙ (b k) from by simp [hull]] at he
  exact (D.apart_reads hi.1 hk'.1.1 (Ne.symm (show k ≠ i from hk'.2))).2 he

theorem projects (hi : i ∈ D.circuit) (hk : k ∈ D.ridge)
    (hy : D.label i ⬝ᵥ y = 0) (hy' : D.label k ⬝ᵥ y ≠ 0) :
    D.source k ≤ D.network.map (BasisCase.pick y) := by
  have hn : k ≠ i := fun h => hy' (by rwa [h])
  obtain ⟨Y,hY,hu⟩ := D.sector hi hk.1 hn
  rintro _ ⟨v,hv,rfl⟩
  have hl : BasisCase.pick y (D.stack v Y) ∈ D.network.map (BasisCase.pick y) :=
    ⟨_,D.closed hv Y,rfl⟩
  rw [D.stack_eq,D.two_sum _ ⟨hi,hk.1,hn,hY,hu⟩,map_add,map_smul,map_smul] at hl
  change trace (b k*Y) • dy (a k *ᵥ v) (D.label k) *ᵥ y +
    trace (b i*Y) • dy (a i *ᵥ v) (D.label i) *ᵥ y ∈ _ at hl
  rw [dy_project,dy_project,hy,zero_smul,smul_zero,add_zero] at hl
  exact ((D.network.map (BasisCase.pick y)).smul_mem_iff hy').mp
    (((D.network.map (BasisCase.pick y)).smul_mem_iff hY).mp hl)

theorem capture (hi : i ∈ D.circuit) (hk : k ∈ D.ridge)
    (hy : D.label i ⬝ᵥ y = 0) (hy' : D.label k ⬝ᵥ y ≠ 0) :
    finrank F₃ (D.network.map (BasisCase.pick y)) +
      finrank F₃ (D.channel (D.label i)) ≤ 3 ∧
    2 ≤ finrank F₃ (D.network.map (BasisCase.pick y)) := by
  have he : Function.Injective (rowFan (D.label i)) := by
    intro u v hh
    obtain ⟨w,hw⟩ := dual_vector (D.tag (D.circuit_ridge hi))
    simpa [rowFan_apply,dy_project,hw] using congrArg (fun X => X *ᵥ w) hh
  have hl : (D.channel (D.label i)).map (rowFan (D.label i)) ≤
      D.network ⊓ (BasisCase.pick y).ker := by
    rintro _ ⟨v,hv,rfl⟩
    refine ⟨hv,?_⟩
    change rowFan (D.label i) v *ᵥ y = 0
    rw [rowFan_apply,dy_project,hy,zero_smul]
  have hu := finrank_mono hl
  rw [dim_inj _ _ he] at hu
  refine ⟨?_,(D.source_dim hk.1).ge.trans (finrank_mono (D.projects hi hk hy hy'))⟩
  have := D.network_le
  have := dim_map (BasisCase.pick y) D.network
  omega

theorem narrow (hi : i ∈ D.circuit) : finrank F₃ (D.channel (D.label i)) ≤ 1 := by
  obtain ⟨k,hk,hk'⟩ := D.unbound (Twin.one _ (D.label i))
  obtain ⟨y,hy,he⟩ := dual hk'
  have := D.capture hi hk hy he
  omega

theorem missed (hi : i ∈ D.ridge) (hi' : i ∈ D.single) (hk : k ∈ D.circuit) :
    D.label k ∉ F₃ ∙ D.label i := by
  intro hn
  have hl : D.source i ≤ D.channel (D.label k) := by
    intro x hx
    obtain ⟨r,hr⟩ := mem_span_singleton.mp hn
    rw [D.via,← hr,dy,vecMulVec_smul]
    exact smul_mem D.network r (D.via.mp (D.through hi' hx))
  have := (D.source_dim hi.1).ge.trans ((finrank_mono hl).trans (D.narrow hk))
  omega

theorem in_network {T : Family F₃} (h : ∀ i ∈ D.painted, D.joint f i ∈ T) :
    D.network ≤ T := by
  apply hull_le.mpr
  intro i hi
  by_cases hn : D.flag f i = 0
  · rw [FiveLeaves.joint,hn,dy,vecMulVec_zero];exact zero_mem _
  exact h _ ⟨hi,(D.flag_live D.hf hi.1).mp hn⟩

theorem breadth : (D.rays D.painted).ncard = 2 ∨ (D.rays D.painted).ncard = 3 := by
  have hh : (D.rays D.painted).ncard ≤ 3 :=
    (D.rays_le D.hf (Set.Subset.refl _)).trans ((width_mono _ (show D.painted ⊆ D.planePart
      from Set.inter_subset_left)).trans D.network_le)
  obtain ⟨i,hi,_⟩ := D.shapes (L := ⊥) (by rw [finrank_bot];omega)
  have he : D.source i ∈ D.rays D.painted := ⟨_,hi,rfl⟩
  have ht := (Set.ncard_pos (Set.toFinite _)).mpr (show (D.rays D.painted).Nonempty from ⟨_,he⟩)
  by_contra hn
  obtain ⟨L,hL⟩ := Set.ncard_eq_one.mp (show (D.rays D.painted).ncard = 1 by omega)
  have hl : D.network ≤ ((hull c s).map (scan f)).map (fan (D.lead i)) := by
    refine D.in_network (fun m hm => ?_)
    have hv : D.source m = D.source i := (show D.source m = L from hL.le ⟨_,hm,rfl⟩).trans
      (show D.source i = L from hL.le he).symm
    obtain ⟨r,hr⟩ := mem_span_singleton.mp
      ((D.generated hi.1).le (hv.le (D.point hm.1.1).1))
    exact ⟨_,smul_mem _ r (D.tag_space hm.1.1),
      by simp only [label,map_smul,fan_apply,FiveLeaves.joint,← hr,dy,smul_vecMulVec]⟩
  have := D.full_network.ge.trans ((finrank_mono hl).trans
    ((Submodule.finrank_map_le _ _).trans (D.full_flag D.hf).le))
  omega

theorem proportional (hi : i ∈ D.painted) (hm : m ∈ D.painted)
    (hs : D.source m = D.source i) (hl : D.label m ∈ F₃ ∙ D.label i) :
    D.joint f m ∈ F₃ ∙ D.joint f i := by
  obtain ⟨r,hr⟩ := mem_span_singleton.mp
    ((D.generated hi.1).le (hs.le (D.point hm.1.1).1))
  obtain ⟨t,ht⟩ := mem_span_singleton.mp hl
  change dy (D.lead m) (D.label m) ∈ F₃ ∙ D.joint f i
  rw [← hr,← ht,dy,smul_vecMulVec,vecMulVec_smul]
  exact smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self _))

theorem three_uniform (hh : (D.rays D.painted).ncard = 3)
    (hi : i ∈ D.painted) (hk : k ∈ D.painted) (hs : D.source i = D.source k) :
    D.label k ∈ F₃ ∙ D.label i := by
  by_contra hn
  have ha : Apart F₃ (D.joint f i) (D.joint f k) := by
    refine ⟨?_,fun h => hn ?_⟩
    · have h := dy_rank (D.point hi.1.1).2 ((D.flag_live D.hf hi.1.1).mpr hi.2)
      change (D.joint f i).rank = 1 at h
      intro he;rw [he,rank_zero] at h;contradiction
    exact (dy_rows_iff (D.point hk.1.1).2).mp ((span_singleton_le_iff_mem _ _).mpr
      (show D.joint f i ∈ byRows (F₃ ∙ D.label i) from dy_rows (mem_span_singleton_self _) _) h)
  have he : D.source i ∈ D.rays D.painted := ⟨_,hi,rfl⟩
  have hu := Set.ncard_sdiff_singleton_of_mem he
  rw [hh] at hu
  obtain ⟨L,Q,hLQ,h⟩ := Set.ncard_eq_two.mp hu
  obtain ⟨⟨m,hm,rfl⟩,hm'⟩ := h.ge (Set.mem_insert _ _)
  obtain ⟨⟨n,hn,rfl⟩,hn'⟩ := h.ge (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hl : ({i,k} : Set I) ⊆ D.planePart := Set.insert_subset hi.1 (Set.singleton_subset_iff.mpr hk.1)
  have hl' : insert m ({i,k} : Set I) ⊆ D.planePart := Set.insert_subset hm.1 hl
  have h₀ : 2 ≤ width (D.joint f) {i,k} := by
    refine ha.dim.ge.trans (finrank_mono (sup_le ((span_singleton_le_iff_mem _ _).mpr ?_)
      ((span_singleton_le_iff_mem _ _).mpr ?_)))
    · exact mem_hull _ (Set.mem_insert _ _)
    exact mem_hull _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have h₁ : width (D.joint f) {i,k} < width (D.joint f) (insert m {i,k}) := by
    apply finrank_lt_finrank_of_lt
    refine lt_of_le_not_ge (hull_mono _ (Set.subset_insert _ _)) fun he =>
      D.distinct D.hf hm hl ?_ (he (mem_hull _ (Set.mem_insert _ _)))
    rintro ⟨o,ho,ho'⟩
    rcases (show o = i ∨ o = k from ho) with rfl|rfl
    · exact hm' ho'.symm
    exact hm' (ho'.symm.trans hs.symm)
  have h₂ : width (D.joint f) (insert m {i,k}) < finrank F₃ D.network := by
    apply finrank_lt_finrank_of_lt
    refine lt_of_le_not_ge (hull_mono _ hl') fun he =>
      D.distinct D.hf hn hl' ?_ (he (mem_hull _ hn.1))
    rintro ⟨o,ho,ho'⟩
    rcases (show o = m ∨ o = i ∨ o = k from ho) with rfl|rfl|rfl
    · exact hLQ ho'
    · exact hn' ho'.symm
    exact hn' (ho'.symm.trans hs.symm)
  have := D.network_le
  omega

end Ribbon

end

open Side

variable {I : Type} [Fintype I] {a b c : I → M F₃} {P Q L : Lines F₃} {X Y Z : M F₃}
    {s t u : Set I} {f x y z v w p q r g h d e : V F₃} {i j k l m n o : I}

namespace FiveLeaves

variable (D : FiveLeaves a b c P s)
include D

/-- All positions supported on the same column line as position i. -/
abbrev classAt (D : FiveLeaves a b c P s) (n : I) := Side.face a P s (D.source n)

theorem face_max (hi : i ∈ D.painted) :
    (Side.face a P s (D.source i)).ncard ≤ 3 :=
  Nat.le_of_not_gt (fun h => Side.Confined.impossible
    (L := D.source i) ⟨D.toFrame,D.one_source hi.1,rfl,h,i,D.on_source hi.1.1 le_rfl,hi.2.2⟩)

theorem disjoint_faces (hi : i ∈ D.planePart) (hn : n ∈ D.planePart)
    (he : D.source i ≠ D.source n) : Disjoint (D.classAt i) (D.classAt n) :=
  Set.disjoint_left.mpr fun _ h h' =>
    he ((D.same_face (D.one_source hi) h).symm.trans (D.same_face (D.one_source hn) h'))

theorem zero_on (hi : i ∈ D.planePart) : ∃ v ∈ P, v ≠ 0 ∧ a i *ᵥ v = 0 := by
  have hh := dim_map (a i).mulVecLin P
  rw [D.plane,show finrank F₃ (P.map (a i).mulVecLin) = 1 from D.one_source hi] at hh
  change 1 + finrank F₃ (P ⊓ (a i).mulVecLin.ker : Lines F₃) = 2 at hh
  obtain ⟨v,hv,hv0⟩ := nonzero_of_dim (A := P ⊓ (a i).mulVecLin.ker) (by omega)
  exact ⟨v,hv.1,hv0,hv.2⟩

/-- On a column line, an active position sees an input supported on that line. -/
theorem face_test (hi : i ∈ D.planePart) (ha : i ∈ active b (leaves a b P s)) :
    ∃ Z ∈ missing b s (D.classAt i), trace (b i * Z) ≠ 0 := by
  by_contra! h
  have hu : leaves a b P s ≤ (pairing (b i)).ker := by
    refine leaves_le.mpr fun Q hq Y hy => ?_
    change trace (b i * Y) = 0
    by_contra hn
    have hh := D.same_face hq (leaf_mem.mp hy ⟨hi.1,hn⟩)
    rw [← hh] at hy
    exact hn (h _ hy)
  obtain ⟨Y,hy,hn⟩ := ha
  exact hn (hu hy)

theorem face_active (hi : i ∈ D.planePart) (ha : i ∈ active b (leaves a b P s)) :
    missing b s (D.classAt i) ≠ ⊥ := by
  obtain ⟨Y,hy,hn⟩ := D.face_test hi ha
  exact fun he => hn (by rw [show Y = 0 from (Submodule.mem_bot _).mp (he.le hy),mul_zero,trace_zero])

variable (hf : normal P = F₃ ∙ f)
include hf

/-- At marked positions, the labels of a face lie on one line. -/
theorem mark_color (hi : D.mark i) :
    finrank F₃ ((hull c (Side.face a P s (D.source i))).map (scan f)) ≤ 1 := by
  let t := Side.face a P s (D.source i)
  let E := missing b s t
  have he : finrank F₃ (rightDirs E) ≠ 0 := by
    intro h
    have hh := (right_min (S := E) (Q := rightDirs E)).mp le_rfl
    have hu := finrank_mono hh
    rw [rows_dim,h,mul_zero] at hu
    exact D.face_active hi.1.1 hi.2 (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hu))
  have hl : rectangle P (rightDirs E) ≤ hull c t ⊓ (scan f).ker := by
    refine le_inf (D.computes.supported_rect D.plane t) ?_
    intro Y hY
    change f ᵥ* Y = 0
    funext p
    exact normal_mem.mp (hf.ge (mem_span_singleton_self f)) _ (mem_cols.mp hY.1 p)
  have hh := finrank_mono hl
  rw [rect_dim D.plane] at hh
  have hu := dim_map (scan f) (hull c t)
  have ht : finrank F₃ (hull c t) ≤ 3 := (width_le _ _).trans (D.face_max hi.1)
  have hh' : 2 ≤ finrank F₃ (hull c t ⊓ (scan f).ker : Family F₃) :=
    (Nat.mul_le_mul_left 2 (Nat.one_le_iff_ne_zero.mpr he)).trans hh
  change finrank F₃ ((hull c t).map (scan f)) ≤ 1
  omega

theorem same_color (hi : D.mark i) (hn : n ∈ D.painted) (ho : o ∈ D.painted)
    (he : D.source n = D.source i) (he' : D.source o = D.source i) :
    D.flag f o ∈ F₃ ∙ D.flag f n :=
  Twin.line_of_mem (D.mark_color hf hi)
    ⟨_,mem_hull c (D.on_source hn.1.1 he.le),rfl⟩
    ((D.flag_live hf hn.1.1).mpr hn.2)
    ⟨_,mem_hull c (D.on_source ho.1.1 he'.le),rfl⟩

theorem bare (hi : i ∈ D.planePart) (hi' : i ∉ D.painted) : D.joint f i = 0 := by
  have hu : D.flag f i = 0 := by_contra (fun h => hi' ⟨hi,(D.flag_live hf hi.1).mp h⟩)
  rw [FiveLeaves.joint,hu,dy,vecMulVec_zero]

theorem bare_silent (hi : i ∈ D.planePart) (hi' : i ∉ D.painted) (hz : z ∈ (hull b D.regular).map (BasisCase.pick (D.lead i))) :
    c i *ᵥ z = 0 := by
  obtain ⟨X,hX,rfl⟩ := hz
  obtain ⟨F,hF⟩ := D.interpolate hf hX
  have he := hF i hi
  rw [D.bare hf hi hi',map_zero] at he
  exact he.symm

theorem bare_seen (hi : i ∈ D.planePart) (hi' : i ∉ D.painted) :
    i ∈ active b (leaves a b P s) := by
  let u : D.planePart := ⟨i,hi⟩
  exact D.hit_joint (i := u) hf (w := Pi.single u 1) (by simp [synth,onSet,u,D.bare hf hi hi']) (by simp)

theorem bare_test (hi : i ∈ D.planePart) (hi' : i ∉ D.painted) :
    ∃ Z ∈ missing b s (D.classAt i), trace (b i * Z) ≠ 0 :=
  D.face_test hi (D.bare_seen hf hi hi')

theorem bare_size (hi : i ∈ D.planePart) (hi' : i ∉ D.painted) :
    2 ≤ 2 * finrank F₃ (rightDirs (missing b s (D.classAt i))) ∧
    2 * finrank F₃ (rightDirs (missing b s (D.classAt i))) ≤ (D.classAt i).ncard := by
  let E := missing b s (D.classAt i)
  have he : finrank F₃ (rightDirs E) ≠ 0 := by
    intro h
    have hh := (right_min (S := E) (Q := rightDirs E)).mp le_rfl
    have hu := finrank_mono hh
    rw [rows_dim,h,mul_zero] at hu
    exact D.face_active hi (D.bare_seen hf hi hi') (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hu))
  have ht := (finrank_mono (D.computes.supported_rect D.plane (D.classAt i))).trans
    (width_le _ _)
  rw [rect_dim D.plane] at ht
  exact ⟨Nat.mul_le_mul_left 2 (Nat.one_le_iff_ne_zero.mpr he),ht⟩

theorem one_note (hi : i ∈ D.planePart) (hi' : i ∉ D.painted) (hv : v ∈ P)
    (X : M F₃) (h : ∀ l ∈ D.classAt i, l ≠ i → a l *ᵥ v = 0) :
    c i *ᵥ X *ᵥ a i *ᵥ v ∈ F₃ ∙ v := by
  obtain ⟨Z,hZ,hz⟩ := D.bare_test hf hi hi'
  have he := D.sum_value hv X Z
  rw [sum_eq_single_of_mem i (Set.mem_toFinset.mpr hi.1)] at he
  · apply ((F₃ ∙ v).smul_mem_iff hz).mp
    rw [he]
    exact smul_mem _ _ (mem_span_singleton_self _)
  intro l hl hli
  by_cases hh : trace (b l * Z) = 0
  · rw [hh,zero_smul]
  rw [h l (leaf_mem.mp hZ ⟨Set.mem_toFinset.mp hl,hh⟩) hli,mulVec_zero,mulVec_zero,smul_zero]

theorem some_note (hi : i ∈ D.planePart) (hi' : i ∉ D.painted) (hv : v ∈ P) (hv0 : v ≠ 0) :
    ∃ l ∈ D.classAt i, a l *ᵥ v ≠ 0 := by
  obtain ⟨Z,hZ,hz⟩ := D.bare_test hf hi hi'
  by_contra! h
  refine smul_ne_zero hz hv0 ?_
  rw [← D.sum_value hv]
  refine sum_eq_zero fun l hl => ?_
  by_cases hh : trace (b l * Z) = 0
  · rw [hh,zero_smul]
  rw [h l (leaf_mem.mp hZ ⟨Set.mem_toFinset.mp hl,hh⟩),mulVec_zero,mulVec_zero,smul_zero]

/-- Two remaining positions on unmarked faces cannot cancel a nonzero
nilpotent of rank one. This argument works with five or six regular positions. -/
theorem diagonal (ht : ∀ i ∈ t, i ∈ D.planePart ∧ i ∉ D.painted ∧ D.classAt i ⊆ t)
    (ht' : t.ncard ≤ 2) (hz : z ∈ P) (hz0 : z ≠ 0) (hd : d ⬝ᵥ z = 0)
    (hp : p ∈ P) (hp' : d ⬝ᵥ p ≠ 0)
    (h : ∀ v ∈ P, (d ⬝ᵥ v) • z + ∑ i ∈ t.toFinset, trace (b i * Y) • c i *ᵥ X *ᵥ a i *ᵥ v =
      trace (X * Y) • v) : False := by
  obtain ⟨v,hv,hv0,he,hv'⟩ :
      ∃ v ∈ P, v ≠ 0 ∧ z ∉ F₃ ∙ v ∧
        ∀ i ∈ t, ∀ l ∈ t, l ≠ i → a i *ᵥ v = 0 ∨ a l *ᵥ v = 0 := by
    rcases t.eq_empty_or_nonempty with h0|⟨i,hi⟩
    · refine ⟨p,hp,fun he => hp' (by rw [he,dotProduct_zero]),fun he => ?_,by simp [h0]⟩
      obtain ⟨r,hr⟩ := mem_span_singleton.mp (Twin.other_eq hz0 he)
      exact hp' (by rw [← hr,dotProduct_smul,hd,smul_zero])
    obtain ⟨k,hk,hk'⟩ := D.some_note hf (ht _ hi).1 (ht _ hi).2.1 hz hz0
    have hk'' := (ht _ hi).2.2 hk
    obtain ⟨v,hv,hv0,hu⟩ := D.zero_on (ht _ hk'').1
    refine ⟨v,hv,hv0,fun h => ?_,fun i hi l hl hli => ?_⟩
    · obtain ⟨r,rfl⟩ := mem_span_singleton.mp h
      exact hk' (by rw [mulVec_smul,hu,smul_zero])
    have he := Set.eq_of_subset_of_ncard_le (show ({l,i} : Set I) ⊆ t from
      Set.insert_subset hl (Set.singleton_subset_iff.mpr hi)) (by rw [Set.ncard_pair hli];exact ht')
    rcases he.ge hk'' with h|h
    · exact Or.inr (by rw [← show k = l from h,hu])
    exact Or.inl (by rw [← show k = i from h,hu])
  have hd' : d ⬝ᵥ v ≠ 0 := by
    intro hh
    obtain ⟨r,t,rfl⟩ := (show Apart F₃ v z from ⟨hv0,he⟩).expand D.plane hv hz hp
    exact hp' (by rw [dotProduct_add,dotProduct_smul,dotProduct_smul,hh,hd,smul_zero,smul_zero,
      zero_add])
  apply he
  apply ((F₃ ∙ v).smul_mem_iff hd').mp
  rw [eq_sub_of_add_eq (h v hv)]
  refine sub_mem (smul_mem _ _ (mem_span_singleton_self _)) (sum_mem fun i hi => smul_mem _ _ ?_)
  have hi' := Set.mem_toFinset.mp hi
  by_cases hh : a i *ᵥ v = 0
  · rw [hh,mulVec_zero,mulVec_zero];exact zero_mem _
  exact D.one_note hf (ht _ hi').1 (ht _ hi').2.1 hv X fun l hl hli =>
    (hv' i hi' l ((ht _ hi').2.2 hl) hli).resolve_left hh

end FiveLeaves

end

end Lemmata.MatmulRank23.Ternary.Splice
