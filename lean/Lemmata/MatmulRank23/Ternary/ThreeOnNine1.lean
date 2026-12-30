module

public import Lemmata.MatmulRank23.Ternary.NineLabels2

/-!
# Three block tests on nine positions (1 of 3)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary.Cp

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

namespace Board

section

variable {I : Type} [Fintype I] (h : Board I) {i j k l : I} {m n o : Axis}
    {X Y Z D E : M F₃} {x y z u v w q r : V F₃} {α β γ : F₃} {t g e f : Set I}
    {L R Q : Lines F₃} {S T : Family F₃}
    {o₀ i₀ i₁ i₂ i₃ : I}

structure Exceptional (i : I) : Prop where
  live : i ∈ h.light
  local_rank : h.privateDim i = 1
  width : h.dimB (h.group i) = 3
  size : (h.group i).ncard = 4

structure Regular (i : I) : Prop where
  live : i ∈ h.light
  dim : h.d (h.group i) = 1
  local_rank : h.privateDim i = 0
  width : h.dimB (h.group i) = (h.group i).ncard
  size : (h.group i).ncard ≤ 3

theorem no_six (hi : i ∈ h.s) : 7 ≤ h.dimB (h.other i) := by
  by_contra! hh
  have he : h.dimB (h.other i) = 6 := le_antisymm (by omega) (h.six hi)
  have ht := h.trim_six (h.wide_stencil h.wide_case) hi he
  have hu : h.d (h.group i) + finrank F₃ (normal (h.D (h.group i))) = 3 := normal_dim _
  rw [eq_bot_iff.mpr ht,finrank_bot] at hu
  have := h.d_le_two hi
  omega

theorem dependent_bill (hi : i ∈ h.light) :
    h.dimB (h.group i) + h.privateDim i = (h.group i).ncard :=
  h.dependent_eq h.dependent (h.shared_all _ hi.1 hi.2)

theorem dependent_size (hi : i ∈ h.s) : (h.group i).ncard ≤ h.d (h.group i) + 2 := by
  have := h.no_six hi
  have := h.other_eq h.rank4 i
  omega

theorem light_shape (hi : i ∈ h.light) : h.Exceptional i ∨ h.Regular i := by
  have := h.light_rank hi
  have := h.private_le hi.1
  have := h.dependent_bill hi
  have := h.dependent_size hi.1
  by_cases hn : 0 < h.privateDim i
  · have := h.private_pay hi.1 hn
    exact Or.inl ⟨hi,by omega,by omega,by omega⟩
  exact Or.inr ⟨hi,by omega,by omega,by omega,by omega⟩

theorem dependent_drop (hi : i ∈ h.light) : h.dimG (h.other i) + h.privateDim i = 4 := by
  have := h.dependent_bill hi
  have hh : h.dimB (h.group i) + 4 = (h.group i).ncard + h.dimG (h.other i) :=
    h.exact_at h.rank4 (h.group_sub _)
  omega

theorem dependent_observe (hi : i ∈ h.light) :
    finrank F₃ (h.observe i (h.other i)) + h.dimB (h.group i) = 4 := by
  have := h.observe_dim hi.1
  have := h.other_eq h.rank4 i
  have := h.dependent_bill hi
  have := h.light_rank hi
  omega

theorem all_lit (hi : i ∈ h.light) : h.group i ⊆ h.light := by
  obtain ⟨q,hq⟩ := h.has_plane
  exact h.light_group hq hi

theorem light_plane (hi : i ∈ h.light) (hj : j ∈ h.light) (hj' : j ∉ h.group i)
    (hk : k ∈ h.light) : h.x k ∈ h.sector i j := by
  obtain ⟨q,hq⟩ := h.has_plane
  have he : h.sector i j ≤ h.xSpan h.light := by
    exact sup_le ((span_singleton_le_iff_mem _ _).mpr (h.x_mem hi))
      ((span_singleton_le_iff_mem _ _).mpr (h.x_mem hj))
  exact (eq_of_le_of_finrank_le he ((h.light_rank_cap hq Set.Subset.rfl).trans
    (h.sector_dim hi.1 ⟨hj.1,hj'⟩).ge)).ge (h.x_mem hk)

theorem light_ratio (hi : i ∈ h.light) (hj : j ∈ h.light) (hj' : j ∉ h.group i)
    (hk : k ∈ h.light) (hki : k ∉ h.group i) (hkj : k ∉ h.group j) :
    h.x k ∈ F₃ ∙ (h.x i + h.x j) ∨ h.x k ∈ F₃ ∙ (h.x i - h.x j) := by
  obtain ⟨a,b,he⟩ := h.span_two.mp (h.light_plane hi hj hj' hk)
  have ha : a ≠ 0 := by
    intro hh
    rw [hh,zero_smul,zero_add] at he
    exact hkj (h.group_at.mpr ⟨hk.1,mem_span_singleton.mpr ⟨b,he.symm⟩⟩)
  have hb : b ≠ 0 := by
    intro hh
    rw [hh,zero_smul,add_zero] at he
    exact hki (h.group_at.mpr ⟨hk.1,mem_span_singleton.mpr ⟨a,he.symm⟩⟩)
  rcases Scalar.signs a b ha hb with hab|hab <;> subst b
  · exact Or.inl (mem_span_singleton.mpr ⟨a,by rw [smul_add,←he]⟩)
  · exact Or.inr (mem_span_singleton.mpr ⟨a,by rw [smul_sub,he,neg_smul,sub_eq_add_neg]⟩)

theorem same_group (hi : i ∈ h.s) (hj : j ∈ h.s) (hu : h.x i ∈ F₃ ∙ u)
    (hv : h.x j ∈ F₃ ∙ u) : j ∈ h.group i := by
  have hn : u ≠ 0 := by
    intro hh
    simp [hh] at hu
    exact h.x_ne hi hu
  have hh := line_of_mem hu (h.x_ne hi) (finrank_span_singleton hn).le
  exact h.group_at.mpr ⟨hj,hh.le hv⟩

theorem no_five (hi : i ∈ h.light) (hj : j ∈ h.light) (hk : k ∈ h.light) (hl : l ∈ h.light)
    (hm : o₀ ∈ h.light) (hji : j ∉ h.group i) (hki : k ∉ h.group i) (hkj : k ∉ h.group j)
    (hli : l ∉ h.group i) (hlj : l ∉ h.group j) (hlk : l ∉ h.group k)
    (hmi : o₀ ∉ h.group i) (hmj : o₀ ∉ h.group j) (hmk : o₀ ∉ h.group k)
    (hml : o₀ ∉ h.group l) : False := by
  rcases h.light_ratio hi hj hji hk hki hkj with ha|ha <;>
    rcases h.light_ratio hi hj hji hl hli hlj with hb|hb <;>
    rcases h.light_ratio hi hj hji hm hmi hmj with hc|hc <;>
    first | exact hlk (h.same_group hk.1 hl.1 ha hb)
          | exact hmk (h.same_group hk.1 hm.1 ha hc)
          | exact hml (h.same_group hl.1 hm.1 hb hc)

structure Distinct (i j k l : I) : Prop where
  a : i ∈ h.light
  b : j ∈ h.light
  c : k ∈ h.light
  d : l ∈ h.light
  ba : j ∉ h.group i
  ca : k ∉ h.group i
  cb : k ∉ h.group j
  da : l ∉ h.group i
  db : l ∉ h.group j
  dc : l ∉ h.group k

theorem distinct_cover (hd : h.Distinct i j k l) (ht : o₀ ∈ h.light) :
    o₀ ∈ h.group i ∨ o₀ ∈ h.group j ∨ o₀ ∈ h.group k ∨ o₀ ∈ h.group l := by
  by_contra! hh
  exact h.no_five hd.a hd.b hd.c hd.d ht hd.ba hd.ca hd.cb hd.da hd.db hd.dc
    hh.1 hh.2.1 hh.2.2.1 hh.2.2.2

theorem bundle_peel (ht : h.Bundle t) (hi : i ∈ t) :
    h.dimG t ≤ h.dimG (t \ h.group i) + h.d (h.group i) := by
  rw [← h.group_rank i]
  calc
    _ = h.dimG ((t \ h.group i) ∪ h.group i) :=
      congrArg h.dimG (Set.sdiff_union_of_subset (ht.closed _ hi)).symm
    _ ≤ _ := width_union _ _ _

theorem distinct_three (hi : i ∈ h.light)
    (hr : ∀ j ∈ h.light, j ∉ h.group i → h.Regular j) :
    ∃ j k l, h.Distinct i j k l ∧ h.dimG (h.other i) ≤ 3 := by
  have he : 3 ≤ h.dimG (h.other i) := by
    have := h.dependent_drop hi
    have := h.private_le hi.1
    omega
  have ht : h.Bundle (h.other i) := h.remove h.full_bundle i
  obtain ⟨j,hj,hj'⟩ := h.bundle_light ht (by omega)
  have he₁ := h.bundle_peel ht hj
  rw [(hr j hj' hj.2).dim] at he₁
  have ht₁ := h.remove ht j
  obtain ⟨k,hk,hk'⟩ := h.bundle_light ht₁ (by omega)
  have he₂ := h.bundle_peel ht₁ hk
  rw [(hr k hk' hk.1.2).dim] at he₂
  have ht₂ := h.remove ht₁ k
  obtain ⟨l,hl,hl'⟩ := h.bundle_light ht₂ (by omega)
  have he₃ := h.bundle_peel ht₂ hl
  rw [(hr l hl' hl.1.1.2).dim] at he₃
  have ht₃ := h.remove ht₂ l
  have hd : h.Distinct i j k l :=
    ⟨hi,hj',hk',hl',hj.2,hk.1.2,hk.2,hl.1.1.2,hl.1.2,hl.2⟩
  refine ⟨j,k,l,hd,?_⟩
  by_contra! hn
  obtain ⟨m,hm,hm'⟩ := h.bundle_light ht₃ (by omega)
  exact h.no_five hi hj' hk' hl' hm' hd.ba hd.ca hd.cb hd.da hd.db hd.dc
    hm.1.1.1.2 hm.1.1.2 hm.1.2 hm.2

theorem exceptional : ∃ i, h.Exceptional i := by
  by_contra! hn
  obtain ⟨i,_,hi⟩ := h.bundle_light h.full_bundle (by rw [h.rank4];decide)
  obtain ⟨_,_,_,_,hh⟩ := h.distinct_three hi fun j hj _ => (h.light_shape hj).resolve_left (hn _)
  have := ((h.light_shape hi).resolve_left (hn i)).local_rank
  have := h.dependent_drop hi
  omega

theorem regular_line (hi : h.Regular i) : h.D (h.group i) = F₃ ∙ h.w i :=
  line_of_mem (h.mem_D (h.point hi.live.1)) hi.live.2 hi.dim.le

theorem regular_full (hi : h.Regular i) : h.G (h.other i) = h.G h.s := by
  refine eq_of_le_of_finrank_le (hull_mono _ Set.sdiff_subset) ?_
  change h.dimG h.s ≤ h.dimG (h.other i)
  have := h.dependent_drop hi.live
  have := hi.local_rank
  rw [h.rank4]
  omega

theorem after_regular (hj : h.Regular j) (i : I) :
    h.D (h.other i) = h.D (h.other i \ h.group j) := by
  apply le_antisymm _ (h.D_mono Set.sdiff_subset)
  refine h.D_le.mpr fun k hk => ?_
  obtain ⟨z,hz,hz'⟩ := h.other_vec hk
  let L := h.D (h.other i \ h.group j)
  have he : h.G h.s ≤ L.comap (rowMap z) := by
    rw [← h.regular_full hj]
    refine hull_le.mpr fun l hl => ?_
    change z ᵥ* h.product l ∈ L
    rw [product,dy,vecMul_vecMulVec]
    by_cases hn : l ∈ h.group i
    · rw [hz' _ (h.group_at.mp hn).2,zero_smul]
      exact zero_mem _
    exact smul_mem _ _ (h.mem_D ⟨⟨hl.1,hn⟩,hl.2⟩)
  have ht : z ᵥ* h.product k ∈ L := he (mem_hull _ hk.1)
  rw [product,dy,vecMul_vecMulVec,dotProduct_comm] at ht
  exact (smul_mem_iff _ hz).mp ht

theorem regular_pair (hi : h.Exceptional i) (hd : h.Distinct i j k l)
    (hj : h.Regular j) (hk : h.Regular k) (hl : h.Regular l) :
    h.w l ∉ F₃ ∙ h.w k := by
  intro hn
  have he : h.D (h.other i) ≤ F₃ ∙ h.w k := by
    rw [h.after_regular hj i]
    refine h.D_le.mpr fun m hm => ?_
    by_cases hv : h.w m = 0
    · rw [hv]
      exact zero_mem _
    rcases h.distinct_cover hd (show m ∈ h.light from ⟨hm.1.1,hv⟩) with hm'|hm'|hm'|hm'
    · exact (hm.1.2 hm').elim
    · exact (hm.2 hm').elim
    · exact (h.regular_line hk).le (h.mem_D hm')
    exact (span_singleton_le_iff_mem _ _).mpr hn ((h.regular_line hl).le (h.mem_D hm'))
  have hh : h.d (h.other i) ≤ 1 :=
    (finrank_mono he).trans (finrank_span_singleton hk.live.2).le
  have := h.private_eq i
  have := hi.local_rank
  omega

structure Trio (i j k l : I) : Prop where
  center : h.Exceptional i
  first : h.Regular j
  second : h.Regular k
  third : h.Regular l
  diff : h.Distinct i j k l

theorem trio_of (hi : h.Exceptional i) (hn : ∀ j ∉ h.group i, ¬ h.Exceptional j) :
    ∃ j k l, h.Trio i j k l := by
  have hr : ∀ j ∈ h.light, j ∉ h.group i → h.Regular j :=
    fun j hj hj' => (h.light_shape hj).resolve_left (hn _ hj')
  obtain ⟨j,k,l,hd,_⟩ := h.distinct_three hi.live hr
  exact ⟨j,k,l,hi,hr _ hd.b hd.ba,hr _ hd.c hd.ca,hr _ hd.d hd.da,hd⟩

theorem trio_left (ht : h.Trio i j k l) : h.Trio i k j l := by
  have d := ht.diff
  exact ⟨ht.center,ht.second,ht.first,ht.third,d.a,d.c,d.b,d.d,d.ca,d.ba,
    (h.other_flip d.b.1 ⟨d.c.1,d.cb⟩).2,d.da,d.dc,d.db⟩

theorem trio_right (ht : h.Trio i j k l) : h.Trio i j l k := by
  have d := ht.diff
  exact ⟨ht.center,ht.first,ht.third,ht.second,d.a,d.b,d.d,d.c,d.ba,d.da,d.db,d.ca,
    d.cb,(h.other_flip d.c.1 ⟨d.d.1,d.dc⟩).2⟩

theorem trio_apart (ht : h.Trio i j k l) : Apart F₃ (h.w k) (h.w l) :=
  ⟨ht.second.live.2,h.regular_pair ht.center ht.diff ht.first ht.second ht.third⟩

theorem trio_cover (ht : h.Trio i j k l) :
    h.light = h.group i ∪ (h.group j ∪ (h.group k ∪ h.group l)) := by
  have d := ht.diff
  exact Set.Subset.antisymm (fun _ hm => h.distinct_cover d hm)
    (Set.union_subset (h.all_lit d.a) (Set.union_subset (h.all_lit d.b)
      (Set.union_subset (h.all_lit d.c) (h.all_lit d.d))))

theorem trio_count (ht : h.Trio i j k l) :
    (h.group j).ncard + (h.group k).ncard + (h.group l).ncard = 6 := by
  obtain ⟨q,hq⟩ := h.has_plane
  have d := ht.diff
  have he := h.light_size hq
  rw [h.trio_cover ht,Set.ncard_union_eq (Set.disjoint_union_right.mpr
      ⟨h.group_disjoint d.ba,Set.disjoint_union_right.mpr
        ⟨h.group_disjoint d.ca,h.group_disjoint d.da⟩⟩),
    Set.ncard_union_eq (Set.disjoint_union_right.mpr ⟨h.group_disjoint d.cb,h.group_disjoint d.db⟩),
    Set.ncard_union_eq (h.group_disjoint d.dc),ht.center.size] at he
  omega

theorem trio_sort (ht : h.Trio i j k l) :
    ∃ j k l, h.Trio i j k l ∧
      (h.group k).ncard ≤ (h.group j).ncard ∧ (h.group l).ncard ≤ (h.group k).ncard := by
  by_cases hj : (h.group k).ncard ≤ (h.group j).ncard
  · by_cases hk : (h.group l).ncard ≤ (h.group k).ncard
    · exact ⟨_,_,_,ht,hj,hk⟩
    by_cases hl : (h.group l).ncard ≤ (h.group j).ncard
    · exact ⟨_,_,_,h.trio_right ht,hl,le_of_not_ge hk⟩
    exact ⟨_,_,_,h.trio_left (h.trio_right ht),le_of_not_ge hl,hj⟩
  by_cases hk : (h.group l).ncard ≤ (h.group j).ncard
  · exact ⟨_,_,_,h.trio_left ht,le_of_not_ge hj,hk⟩
  by_cases hl : (h.group l).ncard ≤ (h.group k).ncard
  · exact ⟨_,_,_,h.trio_right (h.trio_left ht),hl,le_of_not_ge hk⟩
  exact ⟨_,_,_,h.trio_left (h.trio_right (h.trio_left ht)),le_of_not_ge hl,le_of_not_ge hj⟩

theorem trio_cases (ht : h.Trio i j k l) :
    ∃ j k l, h.Trio i j k l ∧ (h.group k).ncard = 2 ∧
      ((h.group j).ncard = 2 ∧ (h.group l).ncard = 2 ∨
       (h.group j).ncard = 3 ∧ (h.group l).ncard = 1) := by
  obtain ⟨j,k,l,hd,hej,hek⟩ := h.trio_sort ht
  have hn := h.trio_count hd
  have := hd.first.size
  have : 0 < (h.group l).ncard := (Set.ncard_pos (s := h.group l)).mpr ⟨_,h.point hd.diff.d.1⟩
  exact ⟨j,k,l,hd,by omega,by omega⟩

end

variable {I : Type} [Fintype I] (h : Board I) {i j k l : I} {m n o : Axis}
    {X Y Z D E : M F₃} {x y z u v w q r : V F₃} {α β γ : F₃} {t g e f : Set I}
    {L R Q : Lines F₃} {S T : Family F₃}

abbrev window (i : I) := normal (h.observe i (h.other i))

theorem window_size (hi : i ∈ h.light) :
    finrank F₃ (h.window i) + 1 = h.dimB (h.group i) := by
  have := h.dependent_observe hi
  have := normal_dim (h.observe i (h.other i))
  unfold window
  omega

theorem window_plane (hi : i ∈ h.light) (hv : h.dimB (h.group i) = 3) :
    ∃ z, z ≠ 0 ∧ h.window i = normal (F₃ ∙ z) := by
  have ht := h.dependent_observe hi
  have he : finrank F₃ (h.observe i (h.other i)) = 1 := by omega
  obtain ⟨z,hz,hz'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show h.observe i (h.other i) ≠ ⊥ by
    intro hh
    rw [hh,finrank_bot] at he
    omega)
  exact ⟨z,hz',congrArg normal (line_of_mem hz hz' he.le)⟩

theorem window_all (hu : u ∈ h.window i) (hx : X ∈ h.B (h.other i)) :
    u ⬝ᵥ X *ᵥ h.x i = 0 := hu _ ⟨X,hx,rfl⟩

theorem window_kill (hu : u ∈ h.window i) (hj : j ∈ h.other i) :
    trace (h.b j * dy (h.x i) u) = 0 := by
  rw [dy_trace,← dotProduct_mulVec]
  exact h.window_all hu (mem_hull _ hj)

theorem window_dy (hi : i ∈ h.s) (hu : u ∈ h.window i) :
    dy h.p u ∈ hull h.c (h.group i) := by
  obtain ⟨v,hv⟩ := dual_vector (h.x_ne hi)
  have he := h.rim.formula.output (dy h.p v) (dy (h.x i) u)
  rw [dy,dy,vecMulVec_mul_vecMulVec,dotProduct_comm,hv,one_smul] at he
  rw [dy,he]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj : j ∈ h.group i
  · exact smul_mem _ _ (mem_hull _ hj)
  by_cases hs : j ∈ h.s
  · rw [h.window_kill hu ⟨hs,hj⟩,mul_zero,zero_smul]
    exact zero_mem _
  rw [h.ray_read,h.x_inside hs,dotProduct_zero,zero_mul,zero_smul]
  exact zero_mem _

theorem window_width (hi : i ∈ h.light) : width h.c (h.group i) = (h.group i).ncard := by
  let L := byCols h.P ⊓ hull h.c (h.group i)
  have he : h.window i ≤ L.map (rowMap h.dualP) := by
    intro u hu
    refine ⟨dy h.p u,⟨dy_cols (mem_span_singleton_self _) _,h.window_dy hi.1 hu⟩,?_⟩
    change h.dualP ᵥ* dy h.p u = u
    rw [dy,vecMul_vecMulVec,h.dualP_dot,one_smul]
  have hh : finrank F₃ (h.window i) ≤ finrank F₃ (byCols h.P ⊓ hull h.c (h.group i) : Family F₃) :=
    (finrank_mono he).trans (finrank_map_le _ _)
  have hv := read_ext h.c (byCols h.P) (h.group i)
  have hp : perp (byCols h.P) = h.block := perp_cols _
  rw [hp,← h.dim_D (h.group_sub _)] at hv
  have := h.window_size hi
  have := h.light_rank hi
  have := h.dependent_bill hi
  exact le_antisymm (width_le _ _) (by omega)

theorem window_select (hi : i ∈ h.light) (hu : u ∈ h.window i) (hx : h.x i ∈ L)
    (hj : j ∈ h.group i) (hj' : j ∈ seen h.b (dy (h.x i) u))
    (hl : ∀ k ∉ h.s, k ∈ seen h.b (dy (h.x i) u) → h.a k ∈ byCols L) :
    h.a j ∈ byCols L := by
  obtain ⟨Z,hz,hz'⟩ := free_dual (h.window_width hi) hj
  let Y := dy (h.x i) u
  let f := fun k => (trace (h.b k * Y) * trace (h.c k * Z)) • h.a k
  have ht : ∑ k, f k ∈ byCols L := by
    rw [show ∑ k, f k = Y * Z from (h.rim.formula.cycle.output _ _).symm]
    unfold Y
    rw [dy,vecMulVec_mul]
    exact dy_cols hx _
  rw [←add_sum_erase _ _ (mem_univ j)] at ht
  have hh : ∑ k ∈ univ.erase j, f k ∈ byCols L := by
    refine Submodule.sum_mem _ fun k hk => ?_
    unfold f
    by_cases hn : k ∈ h.group i
    · rw [hz' k hn (mem_erase.mp hk).1,mul_zero,zero_smul]
      exact zero_mem _
    by_cases hs : k ∈ h.s
    · rw [h.window_kill hu ⟨hs,hn⟩,zero_mul,zero_smul]
      exact zero_mem _
    by_cases h0 : trace (h.b k * Y) = 0
    · rw [h0,zero_mul,zero_smul]
      exact zero_mem _
    exact smul_mem _ _ (hl _ hs h0)
  have hv := sub_mem ht hh
  rw [add_sub_cancel_right] at hv
  unfold f at hv
  rw [hz,mul_one] at hv
  exact (smul_mem_iff _ (show trace (h.b j * Y) ≠ 0 from hj')).mp hv

abbrev localHits (i : I) (u : V F₃) := h.group i ∩ seen h.b (dy (h.x i) u)

theorem nonzero_read (hy : Y ≠ 0) : ∃ j ∈ h.s, trace (h.b j * Y) ≠ 0 := by
  by_contra! hh
  have he : Y ∈ perp (h.B h.s) := mem_perp_hull.mpr hh
  have ht := perp_dim (h.B h.s)
  have hn : finrank F₃ (h.B h.s) = 9 := h.b_full
  rw [hn] at ht
  have hu : perp (h.B h.s) = ⊥ := finrank_eq_zero.mp (by omega)
  rw [hu,mem_bot] at he
  exact hy he

theorem local_nonempty (hi : i ∈ h.s) (hu : u ∈ h.window i) (hn : u ≠ 0) :
    (h.localHits i u).Nonempty := by
  obtain ⟨j,hj,hj'⟩ := h.nonzero_read (dy_ne (h.x_ne hi) hn)
  exact ⟨j,by by_contra hv;exact hj' (h.window_kill hu ⟨hj,hv⟩),hj'⟩

theorem confined_only (hi : i ∈ h.s) (hc : h.confined i x r)
    (ht : trace (h.b i * dy x r) ≠ 0) : h.w i = 0 := by
  by_contra hn
  obtain ⟨z,hz⟩ := dual_vector hn
  have he := h.block_zero (h.actor_block z (dy x r))
  rw [h.actor_sum,sum_eq_single_of_mem i (Set.mem_toFinset.mpr hi) (by
    intro j hj hj'
    rw [dy_trace,← dotProduct_mulVec,hc _ (Set.mem_toFinset.mp hj) hj',mul_zero,zero_smul]),
    smul_mulVec,weight,hz,one_mul] at he
  exact h.x_ne hi ((smul_eq_zero.mp he).resolve_left ht)

theorem window_hits (hi : i ∈ h.light) (hu : u ∈ h.window i) (hn : u ≠ 0) :
    2 ≤ (h.localHits i u).ncard := by
  obtain ⟨j,hj⟩ := h.local_nonempty hi.1 hu hn
  by_contra! ht
  have he : h.confined j (h.x i) u := by
    intro k hk hk'
    rw [dotProduct_mulVec,←dy_trace]
    by_cases hv : k ∈ h.group i
    · by_contra hz
      exact hk' ((Set.ncard_le_one (s := h.localHits i u)).mp (by omega) k ⟨hv,hz⟩ j hj)
    exact h.window_kill hu ⟨hk,hv⟩
  have hl := h.all_lit hi hj.1
  exact hl.2 (h.confined_only hl.1 he hj.2)

structure Seed (i : I) (z : V F₃) : Prop where
  center : h.Exceptional i
  trim : z ∈ h.trim (h.group i)
  nz : z ≠ 0

theorem seed (hi : h.Exceptional i) : ∃ z, h.Seed i z := by
  obtain ⟨z,hz,hz'⟩ := h.trim_nonzero (i := i) (by rw [hi.local_rank];decide)
  exact ⟨z,hi,hz,hz'⟩

theorem seed_probe (hz : h.Seed i z) : ∃ r q, h.probe r q ∧ h.reading r q z ≠ 0 :=
  (h.wide_stencil h.wide_case).ordinary _ (fun ht => hz.nz (by simpa using ht))

theorem seed_hit (hz : h.Seed i z) : h.hit z = h.group i := by
  obtain ⟨r,q,hp,hy⟩ := h.seed_probe hz
  have he := h.proj_dim (h.proj_of_probe (h.hit_trim.mp Set.Subset.rfl) hp hy)
  have := h.hit_budget z
  have := h.hit_positive hz.nz
  exact Set.eq_of_subset_of_ncard_le (h.hit_trim.mpr hz.trim) (by rw [hz.center.size];omega)

theorem seed_range (hz : h.Seed i z) : (h.actor z).range = h.floor (h.group i) := by
  obtain ⟨r,q,hp,hy⟩ := h.seed_probe hz
  have he := h.floor_cap (h.group_sub i) ⟨_,h.point hz.center.live.1⟩
  rw [hz.center.size] at he
  exact eq_of_le_of_finrank_le (h.actor_le hz.trim) ((show finrank F₃ (h.floor (h.group i)) ≤ 3
    from by omega).trans (h.actor_large hp hy))

theorem seed_free (hz : h.Seed i z) : h.dimU (h.group i) = (h.group i).ncard := by
  obtain ⟨r,q,hp,hy⟩ := h.seed_probe hz
  have he := h.actor_large hp hy
  rw [h.seed_range hz] at he
  have hh := h.hit_positive hz.nz
  rw [h.seed_hit hz] at hh
  have := h.x_floor (h.group i)
  exact le_antisymm (width_le _ _) (by rw [hz.center.size];omega)

theorem seed_scale (hz : h.Seed i z) (ha : α ≠ 0) : h.Seed i (α • z) :=
  ⟨hz.center,smul_mem _ _ hz.trim,smul_ne_zero ha hz.nz⟩

theorem seed_off (hz : h.Seed i z) (hw : h.Seed j w) (hj : j ∉ h.group i) :
    Apart F₃ z w := by
  refine ⟨hz.nz,?_⟩
  intro hv
  obtain ⟨a,ha⟩ := mem_span_singleton.mp hv
  have he : w ∈ h.trim (h.group i) := ha ▸ smul_mem _ a hz.trim
  exact hw.nz (Submodule.disjoint_def.mp (h.trim_disjoint (h.group_disjoint hj)) _ he hw.trim)

abbrev tile (z r q : V F₃) := slice h.a h.b h.c h.s (h.sectionMap z) r q

theorem tile_row (x z r q : V F₃) :
    x ᵥ* h.tile z r q = h.actor z (dy x r) *ᵥ q := by
  rw [tile,slice,vecMul_sum,h.actor_sum,sum_mulVec]
  refine sum_congr rfl fun j _ => ?_
  rw [vecMul_smul,dy,vecMul_vecMulVec,h.section_eval,dy_trace,dotProduct_comm x,
    smul_smul,smul_mulVec]

theorem tile_diag (hp : h.probe r q) (z : V F₃) :
    h.tile z r q = h.reading r q z • 1 := by
  apply Matrix.vecMul_injective
  funext x
  change x ᵥ* h.tile z r q = x ᵥ* _
  rw [h.tile_row,h.actor_probe hp,vecMul_smul,vecMul_one]

theorem tile_zadd (z w r q : V F₃) :
    h.tile (z + w) r q = h.tile z r q + h.tile w r q := by
  simp only [tile,map_add,slice_add]

theorem tile_zmul (z r q : V F₃) (a : F₃) :
    h.tile (a • z) r q = a • h.tile z r q := by
  simp only [tile,map_smul,slice_scale]

theorem tile_sum (z r : V F₃) (t : Axis → V F₃) (ht : ∑ i, t i = 0) :
    ∑ i, h.tile z r (t i) = 0 := by
  apply Matrix.vecMul_injective
  funext x
  change x ᵥ* ∑ i, h.tile z r (t i) = x ᵥ* 0
  rw [vecMul_sum]
  simp only [tile_row,←mulVec_sum,ht,mulVec_zero,vecMul_zero]

theorem tile_add (z r q v : V F₃) :
    h.tile z (r + v) q = h.tile z r q + h.tile z v q := by
  apply Matrix.vecMul_injective
  funext x
  change x ᵥ* h.tile z (r + v) q = x ᵥ* _
  rw [vecMul_add,h.tile_row,h.tile_row,h.tile_row,dy,vecMulVec_add,map_add,add_mulVec]

theorem tile_smul (z r q : V F₃) (a : F₃) :
    h.tile z (a • r) q = a • h.tile z r q := by
  apply Matrix.vecMul_injective
  funext x
  change x ᵥ* h.tile z (a • r) q = x ᵥ* _
  rw [vecMul_smul,h.tile_row,h.tile_row,dy,vecMulVec_smul,map_smul,smul_mulVec]

structure Pivot (i : I) (z r q : V F₃) : Prop extends h.Seed i z where
  probe : h.probe r q
  scale : h.reading r q z = 1

theorem pivot_onto (hp : h.Pivot i z r q) : h.onto (h.group i) r :=
  h.proj_of_probe hp.trim hp.probe (by rw [hp.scale];exact one_ne_zero)

theorem pivot_diag (hp : h.Pivot i z r q) : h.tile z r q = 1 := by
  rw [h.tile_diag hp.probe,hp.scale,one_smul]

theorem pivot_actor (hp : h.Pivot i z r q) (x : V F₃) : h.actor z (dy x r) *ᵥ q = x := by
  rw [h.actor_probe hp.probe,hp.scale,one_smul]

theorem pivot_floor (hp : h.Pivot i z r q) (hx : X ∈ h.floor (h.group i)) :
    X = h.actor z (dy (X *ᵥ q) r) := by
  rw [← h.seed_range hp.toSeed] at hx
  obtain ⟨Y,rfl⟩ := hx
  obtain ⟨v,hv⟩ := h.actor_rows hp.trim (h.pivot_onto hp) hp.center.width.le Y
  rw [hv,h.pivot_actor hp]

theorem pivot_rank (hp : h.Pivot i z r q) : (h.actor z).ker = perp (h.B (h.group i)) := by
  apply Eq.symm
  apply eq_of_le_of_finrank_le (h.actor_image hp.trim).bound
  have he := (h.actor z).finrank_range_add_finrank_ker
  rw [dimM] at he
  have ht := perp_dim (h.B (h.group i))
  have hn : finrank F₃ (h.B (h.group i)) = 3 := hp.center.width
  have hh := h.actor_large hp.probe (z := z) (by rw [hp.scale];exact one_ne_zero)
  omega

theorem pivot_move (hp : h.Pivot i z r q) (x u : V F₃) :
    h.actor z (dy x u) = h.actor z (dy (x ᵥ* h.tile z u q) r) := by
  rw [h.tile_row]
  exact h.pivot_floor hp (h.actor_le hp.trim ⟨_,rfl⟩)

theorem pivot_graph (hp : h.Pivot i z r q) (hx : X ∈ h.floor (h.group i)) (v : V F₃) :
    X *ᵥ v = (X *ᵥ q) ᵥ* h.tile z r v := by
  rw [h.tile_row,←h.pivot_floor hp hx]

theorem pivot_product (hp : h.Pivot i z r q) (u v : V F₃) :
    h.tile z u q * h.tile z r v = h.tile z u v := by
  apply Matrix.vecMul_injective
  funext x
  change x ᵥ* (_ * _) = x ᵥ* h.tile z u v
  rw [←vecMul_vecMul,h.tile_row (x ᵥ* _),←h.pivot_move hp,h.tile_row]

theorem pivot_col_aux (hp : h.Pivot i z r q) (hx : X ∈ h.B (h.group i)) (x u : V F₃) :
    u ᵥ* X ⬝ᵥ x = r ᵥ* X ⬝ᵥ x ᵥ* h.tile z u q := by
  have he : dy x u - dy (x ᵥ* h.tile z u q) r ∈ perp (h.B (h.group i)) := by
    rw [← h.pivot_rank hp,LinearMap.mem_ker,map_sub,sub_eq_zero]
    exact h.pivot_move hp x u
  have hh := mem_perp.mp he X hx
  rw [trace_mul_comm,mul_sub,trace_sub,sub_eq_zero,dy_trace,dy_trace] at hh
  exact hh

theorem pivot_col (hp : h.Pivot i z r q) (hx : X ∈ h.B (h.group i)) (u : V F₃) :
    u ᵥ* X = h.tile z u q *ᵥ (r ᵥ* X) := by
  rw [←sub_eq_zero,←dotProduct_eq_zero_iff]
  intro x
  rw [sub_dotProduct,h.pivot_col_aux hp hx,dotProduct_comm (r ᵥ* X),
    dotProduct_comm (_ *ᵥ _),dotProduct_mulVec,sub_self]

theorem pivot_kill (hp : h.Pivot i z r q)
    (hu : ∀ X ∈ h.B (h.group i), u ⬝ᵥ X *ᵥ x = 0) : x ᵥ* h.tile z u q = 0 := by
  simp only [dotProduct_mulVec] at hu
  rw [← dotProduct_eq_zero_iff]
  intro v
  obtain ⟨X,hx,rfl⟩ := h.proj_full (h.pivot_onto hp) v
  rw [dotProduct_comm,← h.pivot_col_aux hp hx]
  exact hu X hx

theorem window_floor (hu : u ∈ h.window i) (w : V F₃) :
    h.actor w (dy (h.x i) u) ∈ h.floor (h.group i) := by
  refine ⟨?_,h.actor_block _ _⟩
  rw [h.actor_sum]
  refine Submodule.sum_mem _ fun j hj => ?_
  by_cases hn : j ∈ h.group i
  · exact smul_mem _ _ (mem_hull _ hn)
  rw [h.window_kill hu ⟨Set.mem_toFinset.mp hj,hn⟩,mul_zero,zero_smul]
  exact zero_mem _

theorem window_graph (hp : h.Pivot i z r q) (hu : u ∈ h.window i) (w v : V F₃) :
    h.x i ᵥ* h.tile w u v = h.x i ᵥ* h.tile w u q ᵥ* h.tile z r v := by
  rw [h.tile_row (h.x i),h.tile_row (h.x i)]
  exact h.pivot_graph hp (h.window_floor hu w) v

theorem tile_sub (z r q v : V F₃) :
    h.tile z (r - v) q = h.tile z r q - h.tile z v q := by
  rw [sub_eq_add_neg,←neg_one_smul F₃ v,h.tile_add,h.tile_smul,neg_one_smul,sub_eq_add_neg]

theorem window_ratio (hp : h.Pivot i z r q) (hx : x ≠ 0) (he : h.window i = normal (F₃ ∙ x))
    (w v : V F₃) :
    ∃ y, ∀ u, h.x i ᵥ* h.tile w u v - h.x i ᵥ* h.tile w u q ᵥ* h.tile z r v =
      (x ⬝ᵥ u) • y := by
  obtain ⟨a,ha⟩ := dual_vector hx
  refine ⟨h.x i ᵥ* h.tile w a v - h.x i ᵥ* h.tile w a q ᵥ* h.tile z r v,fun u => ?_⟩
  have ht : u - (x ⬝ᵥ u) • a ∈ h.window i := by
    rw [he,dot_at_line,dotProduct_sub,dotProduct_smul,ha,smul_eq_mul,mul_one,sub_self]
  have hh := h.window_graph hp ht w v
  rw [h.tile_sub,h.tile_sub,h.tile_smul,h.tile_smul,vecMul_sub,vecMul_sub,
    vecMul_smul,vecMul_smul,sub_vecMul,smul_vecMul] at hh
  rw [smul_sub]
  linear_combination (norm := abel) hh

end Board

structure Frame {I : Type} [Fintype I] (h : Board I) where
  p : Axis → V F₃
  r : Axis → V F₃
  t : Axis → V F₃
  q : Axis → V F₃
  shape : h.Triplet p r t q

theorem Board.to_frame {I : Type} [Fintype I] (h : Board I) : Nonempty (Frame h) := by
  obtain ⟨p,r,t,q,ht⟩ := h.triplet h.wide_case
  exact ⟨p,r,t,q,ht⟩

namespace Frame

section

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {m n : Axis} {z : V F₃}

abbrev values := h.signal d.r d.q
abbrev M₀ (z : V F₃) (m n : Axis) := h.tile z (d.r m) (d.q n)
abbrev P (z : V F₃) := d.M₀ z 0 1
abbrev S (z : V F₃) := d.M₀ z 1 0
abbrev H (z : V F₃) := d.M₀ z 2 0
abbrev ring (m : Axis) := seen h.c (dy (d.p m) (d.t m))
theorem atomic (m : Axis) : Atomic h.c h.a h.b (dy (d.p m) (d.t m)) := d.shape.atomic m

theorem dual (m : Axis) : d.r m ⬝ᵥ d.p m = 1 := by rw [d.shape.dual,ite_eq_left rfl]

theorem off (hmn : m ≠ n) : d.r m ⬝ᵥ d.p n = 0 := by rw [d.shape.dual,ite_eq_right hmn]

theorem probe (m : Axis) : h.probe (d.r m) (d.q m) := h.triplet_probe d.shape m

theorem values_onto : Function.Surjective d.values := h.signal_onto d.shape

theorem values_injective : Function.Injective d.values :=
  LinearMap.injective_iff_surjective.mpr d.values_onto

theorem values_nz (hz : z ≠ 0) : ∃ m, d.values z m ≠ 0 := h.signal_nz d.shape hz

abbrev coord (m : Axis) := (d.values_onto (Pi.single m 1)).choose

theorem values_coord (m : Axis) : d.values (d.coord m) = Pi.single m 1 :=
  (d.values_onto (Pi.single m 1)).choose_spec

theorem diag (z : V F₃) (m : Axis) : d.M₀ z m m = d.values z m • 1 :=
  h.tile_diag (d.probe m) z

theorem total (z : V F₃) (m : Axis) :
    d.M₀ z m 0 + d.M₀ z m 1 + d.M₀ z m 2 = 0 := by
  have hh := h.tile_sum z (d.r m) d.q d.shape.total
  rw [Fin.sum_univ_three] at hh
  exact hh

end

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}

theorem ring_size (m : Axis) : (d.ring m).ncard = 3 := (d.atomic m).three

theorem ring_inner (m : Axis) : d.ring m ⊆ h.sᶜ := by
  intro i hi hs
  have he : d.t m ⬝ᵥ h.p = 0 := d.shape.short m _ (mem_span_singleton_self _)
  exact h.x_ne hs ((d.atomic m).kill_a he hi)

theorem ring_sep (hmn : m ≠ n) : Disjoint (d.ring m) (d.ring n) := by
  refine Set.disjoint_left.mpr fun i hi hj => ?_
  have he := (d.atomic n).kill_b (d.off hmn) hj
  have hh := (d.atomic m).recover_b (d.dual m) hi
  rw [he,dy,vecMulVec_zero] at hh
  exact (d.atomic m).nz_b hi hh.symm

theorem inner_kill (hi : i ∉ h.s) (hn : i ∉ d.ring m) : d.r m ᵥ* h.b i = 0 := by
  obtain ⟨n,hk⟩ := d.shape.cover _ hi
  have hm : m ≠ n := by rintro rfl;exact hn hk
  exact (d.atomic n).kill_b (d.off hm) hk

theorem balance (z v : V F₃) (m : Axis) :
    h.tile z (d.r m) v + slice h.a h.b h.c (d.ring m) (h.sectionMap z) (d.r m) v =
    h.reading (d.r m) v z • 1 := by
  have he := slice_pair h.rim.formula h.s (h.sectionMap z) (d.r m) v
  rw [slice_of_subset (d.ring_inner m)
    (fun _ hi hn => Or.inr (Or.inl (d.inner_kill hi hn)))] at he
  exact he

theorem commute (m : Axis) (z w v u : V F₃) :
    h.tile z (d.r m) v * h.tile w (d.r m) u =
    h.tile w (d.r m) u * h.tile z (d.r m) v :=
  (d.atomic m).commute (d.dual m) (d.balance z v m) (d.balance w u m)

theorem cube (m : Axis) (z v : V F₃) :
    h.tile z (d.r m) v * h.tile z (d.r m) v * h.tile z (d.r m) v = h.tile z (d.r m) v :=
  (d.atomic m).cube (d.dual m) (d.balance z v m)

abbrev cross (m : Axis) := (dual_vector (d.atomic m).xnz).choose
abbrev middle (m : Axis) (i : I) :=
  trace (h.c i * dy (d.p m) (d.t m)) • (h.a i *ᵥ d.cross m)
abbrev col (m : Axis) (i : I) := d.r m ᵥ* h.b i

theorem transverse (m : Axis) : d.t m ⬝ᵥ d.cross m = 1 :=
  (dual_vector (d.atomic m).xnz).choose_spec

theorem paired (hi : i ∈ d.ring m) (hj : j ∈ d.ring m) :
    d.middle m i ⬝ᵥ d.col m j = if j = i then 1 else 0 := by
  rw [middle,col,smul_dotProduct,smul_eq_mul,(d.atomic m).dual (d.dual m) hj hi,d.transverse]

theorem basis_pair (hi : i ∈ d.ring m) : d.middle m i ⬝ᵥ d.col m i = 1 := by
  rw [d.paired hi hi,ite_eq_left rfl]

theorem middle_ne (hi : i ∈ d.ring m) : d.middle m i ≠ 0 := by
  intro hh
  have he := d.basis_pair hi
  rw [hh,zero_dotProduct] at he
  exact zero_ne_one he

theorem col_ne (hi : i ∈ d.ring m) : d.col m i ≠ 0 := by
  intro hh
  have he := d.basis_pair hi
  rw [hh,dotProduct_zero] at he
  exact zero_ne_one he

theorem col_span (m : Axis) (v : V F₃) :
    v = ∑ i ∈ (d.ring m).toFinset, (d.middle m i ⬝ᵥ v) • d.col m i := by
  have he := congrArg (fun X => d.r m ᵥ* X) ((d.atomic m).action (d.cross m) v)
  rw [d.transverse,one_smul,dy,vecMul_vecMulVec,d.dual,one_smul,vecMul_sum] at he
  exact he.trans (sum_congr rfl fun i _ => by rw [vecMul_smul,middle,smul_dotProduct];rfl)

theorem col_total (m : Axis) (he : ∀ i ∈ d.ring m, x ⬝ᵥ d.col m i = y ⬝ᵥ d.col m i) :
    x = y := by
  rw [←sub_eq_zero,←dotProduct_eq_zero_iff]
  intro v
  rw [d.col_span m v,dotProduct_sum]
  refine sum_eq_zero fun i hi => ?_
  rw [dotProduct_smul,sub_dotProduct,he _ (Set.mem_toFinset.mp hi),sub_self,smul_zero]

abbrev picks (m : Axis) (x : V F₃) := d.ring m ∩ seen h.b (dy x (d.r m))
def basisAt (m : Axis) (x : V F₃) := (d.picks m x).ncard = 1

theorem picked_iff : i ∈ d.picks m x ↔ i ∈ d.ring m ∧ x ⬝ᵥ d.col m i ≠ 0 := by
  change _ ∧ trace (h.b i * dy x (d.r m)) ≠ 0 ↔ _
  rw [Board.dy_trace,dotProduct_comm,col]

theorem picked (hi : i ∈ d.picks m x) : x ⬝ᵥ d.col m i ≠ 0 := (d.picked_iff.mp hi).2

theorem picks_some (m : Axis) (hx : x ≠ 0) : (d.picks m x).Nonempty := by
  by_contra hn
  apply hx
  refine d.col_total m fun i hi => ?_
  rw [zero_dotProduct]
  by_contra ht
  exact hn ⟨_,d.picked_iff.mpr ⟨hi,ht⟩⟩

theorem picks_one (hb : d.basisAt m x) (hi : i ∈ d.picks m x) :
    x = (x ⬝ᵥ d.col m i) • d.middle m i := by
  refine d.col_total m fun j hj => ?_
  rw [smul_dotProduct,d.paired hi.1 hj]
  by_cases hn : j = i
  · rw [hn,ite_eq_left rfl,smul_eq_mul,mul_one]
  rw [ite_eq_right hn,smul_zero]
  by_contra ht
  have hh := d.picked_iff.mpr ⟨hj,ht⟩
  exact hn ((Set.ncard_le_one (s := d.picks m x)).mp hb.le j hh i hi)

theorem picks_small (hx : x ≠ 0)
    (ht : ∀ i ∈ d.picks m x, d.middle m i ∈ F₃ ∙ x) : d.basisAt m x := by
  refine le_antisymm ((Set.ncard_le_one (s := d.picks m x)).mpr ?_)
    ((Set.ncard_pos (s := d.picks m x)).mpr (d.picks_some _ hx))
  intro i hi j hj
  obtain ⟨a,ha⟩ := mem_span_singleton.mp (ht i hi)
  have he : a ≠ 0 := by
    intro hn
    rw [hn,zero_smul] at ha
    exact d.middle_ne hi.1 ha.symm
  by_contra hn
  have hh := d.paired hi.1 hj.1
  rw [ite_eq_right (Ne.symm hn),←ha,smul_dotProduct] at hh
  exact d.picked hj ((smul_eq_zero.mp hh).resolve_left he)

theorem row_mem (hi : i ∈ d.ring m) (hm : d.middle m i ∈ L) :
    h.a i ∈ byCols L := by
  have hn : trace (h.c i * dy (d.p m) (d.t m)) ≠ 0 := hi
  rw [←(d.atomic m).recover_a (d.transverse m) hi]
  exact dy_cols ((smul_mem_iff _ hn).mp hm) _

theorem basis_row (hb : d.basisAt m x) (hi : i ∈ d.picks m x) : h.a i ∈ byCols (F₃ ∙ x) := by
  refine d.row_mem hi.1 ((smul_mem_iff _ (d.picked hi)).mp ?_)
  rw [← d.picks_one hb hi]
  exact mem_span_singleton_self _

theorem uses (hi : i ∈ d.ring m) :
    i ∈ seen h.b (dy x u) ↔ u ⬝ᵥ d.p m ≠ 0 ∧ i ∈ d.picks m x := by
  have he : u ᵥ* h.b i = (u ⬝ᵥ d.p m) • d.col m i := by
    conv_lhs => rw [←(d.atomic m).recover_b (d.dual m) hi,dy,vecMul_vecMulVec]
  change trace (h.b i * dy x u) ≠ 0 ↔ _
  rw [Board.dy_trace,he,smul_dotProduct,dotProduct_comm (d.col m i),smul_eq_mul,mul_ne_zero_iff,
    d.picked_iff,and_iff_right hi]

theorem selected (hi : i ∉ h.s) (hj : i ∈ seen h.b (dy x u)) :
    ∃ m, u ⬝ᵥ d.p m ≠ 0 ∧ i ∈ d.picks m x := by
  obtain ⟨m,hm⟩ := d.shape.cover _ hi
  exact ⟨m,(d.uses hm).mp hj⟩

theorem col_eigen (hi : i ∈ d.ring m) (z v : V F₃) :
    ∃ a : F₃, h.tile z (d.r m) v *ᵥ d.col m i = a • d.col m i :=
  (d.atomic m).outer_eigen (d.dual m) hi v (d.balance z v m)

theorem row_eigen (hi : i ∈ d.ring m) (z v : V F₃) :
    ∃ a : F₃, d.middle m i ᵥ* h.tile z (d.r m) v = a • d.middle m i := by
  obtain ⟨a,ha⟩ := d.col_eigen hi z v
  refine ⟨a,d.col_total m fun j hj => ?_⟩
  rw [←dotProduct_mulVec,smul_dotProduct a]
  by_cases hn : j = i
  · rw [hn,ha,dotProduct_smul]
  obtain ⟨b,hb⟩ := d.col_eigen hj z v
  rw [hb,dotProduct_smul,d.paired hi hj,ite_eq_right hn,smul_zero,smul_zero]

theorem picked_eigen (hi : i ∈ d.picks m x)
    (he : x ᵥ* h.tile z (d.r m) v = α • x) :
    d.middle m i ᵥ* h.tile z (d.r m) v = α • d.middle m i := by
  obtain ⟨b,hb⟩ := d.row_eigen hi.1 z v
  obtain ⟨a,ha⟩ := d.col_eigen hi.1 z v
  have hh := congrArg (· ⬝ᵥ d.col m i) hb
  rw [←dotProduct_mulVec,ha,dotProduct_smul,smul_dotProduct b,d.basis_pair hi.1,
    smul_eq_mul,smul_eq_mul,mul_one,mul_one] at hh
  have ht := congrArg (· ⬝ᵥ d.col m i) he
  rw [←dotProduct_mulVec,ha,dotProduct_smul,smul_dotProduct α,smul_eq_mul,smul_eq_mul] at ht
  rw [hb,←hh,mul_right_cancel₀ (d.picked hi) ht]

theorem simple (hx : x ≠ 0) (he : x ᵥ* h.tile z (d.r m) v = α • x)
    (hl : ∀ y, y ᵥ* h.tile z (d.r m) v = α • y → y ∈ F₃ ∙ x) :
    d.basisAt m x :=
  d.picks_small hx fun _ hi => hl _ (d.picked_eigen hi he)

theorem basis_eigen (hb : d.basisAt m x) (hx : x ≠ 0) (z v : V F₃) :
    ∃ a : F₃, x ᵥ* h.tile z (d.r m) v = a • x := by
  obtain ⟨i,hi⟩ := d.picks_some m hx
  obtain ⟨a,ha⟩ := d.row_eigen hi.1 z v
  exact ⟨a,by rw [d.picks_one hb hi,smul_vecMul,ha,smul_comm]⟩

theorem picks_off (m : Axis) (x : V F₃) : d.picks m x ⊆ h.sᶜ := fun _ hi => d.ring_inner _ hi.1

theorem picks_apart (hmn : m ≠ n) (x : V F₃) : Disjoint (d.picks m x) (d.picks n x) :=
  Set.disjoint_of_subset Set.inter_subset_left Set.inter_subset_left (d.ring_sep hmn)

theorem no_pair (hi : i ∈ h.light) (hu : u ∈ h.window i) (hu' : u ≠ 0)
    (ht : ∀ o, u ⬝ᵥ d.p o ≠ 0 → d.basisAt o (h.x i))
    (hmn : m ≠ n) (hm : d.basisAt m (h.x i)) (hn : d.basisAt n (h.x i)) : False := by
  let L : Lines F₃ := F₃ ∙ h.x i
  have he : ∀ k ∉ h.s, k ∈ seen h.b (dy (h.x i) u) → h.a k ∈ byCols L := by
    intro k hk hk'
    obtain ⟨o,ho,hk₀⟩ := d.selected hk hk'
    exact d.basis_row (ht o ho) hk₀
  let U := d.picks m (h.x i) ∪ d.picks n (h.x i)
  have hc : hull h.a (h.localHits i u ∪ U) ≤ byCols L := by
    apply hull_le.mpr
    rintro k (hk|hk|hk)
    · exact h.window_select hi hu (mem_span_singleton_self _) hk.1 hk.2 he
    · exact d.basis_row hm hk
    · exact d.basis_row hn hk
  have hp := Residual.col_cap h.rim.formula h.rim.count
    (finrank_span_singleton (h.x_ne hi.1)) hc
  have hh : Disjoint (h.localHits i u) U := Set.disjoint_of_subset
    (Set.inter_subset_left.trans (h.group_sub i))
    (Set.union_subset (d.picks_off _ _) (d.picks_off _ _)) disjoint_compl_right
  rw [Set.ncard_union_eq hh] at hp
  unfold U at hp
  unfold basisAt at hm hn
  rw [Set.ncard_union_eq (d.picks_apart hmn _),hm,hn] at hp
  have := h.window_hits hi hu hu'
  omega

theorem no_axis (hi : i ∈ h.light) (hu : d.r m ∈ h.window i)
    (hb : d.basisAt m (h.x i)) (hmn : m ≠ n) : ¬ d.basisAt n (h.x i) := by
  have hr : d.r m ≠ 0 := by
    intro hn
    have hh := d.dual m
    rw [hn,zero_dotProduct] at hh
    exact zero_ne_one hh
  exact d.no_pair hi hu hr (fun o ho => (not_ne_iff.mp (fun hmo => ho (d.off hmo))) ▸ hb) hmn hb

theorem r_ne (m : Axis) : d.r m ≠ 0 := by
  intro hn
  have hh := d.dual m
  rw [hn,zero_dotProduct] at hh
  exact zero_ne_one hh

theorem two_axis (hi : i ∈ h.light) (hv : h.dimB (h.group i) = 3)
    (hmn : m ≠ n) (hm : d.basisAt m (h.x i)) : ¬ d.basisAt n (h.x i) := by
  intro hn
  by_cases hu : d.r m ∈ h.window i
  · exact d.no_axis hi hu hm hmn hn
  obtain ⟨z,_,he⟩ := h.window_plane hi hv
  rw [he,dot_at_line] at hu
  let u := (z ⬝ᵥ d.r m) • d.r n - (z ⬝ᵥ d.r n) • d.r m
  have ht : u ∈ h.window i := by
    rw [he,dot_at_line]
    unfold u
    rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      mul_comm,sub_self]
  have hv : u ≠ 0 := by
    intro hz
    have hh := congrArg (· ⬝ᵥ d.p n) hz
    unfold u at hh
    rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,d.dual,d.off hmn,
      smul_zero,sub_zero,smul_eq_mul,mul_one,zero_dotProduct] at hh
    exact hu hh
  apply d.no_pair hi ht hv _ hmn hm hn
  intro o ho
  by_cases ha : m = o
  · exact ha ▸ hm
  by_cases hb : n = o
  · exact hb ▸ hn
  unfold u at ho
  rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,d.off ha,d.off hb,
    smul_zero,smul_zero,sub_self] at ho
  exact (ho rfl).elim

theorem ring_ker (m : Axis) : h.U (d.ring m) ≤ (evalColumn (d.q m)).ker := by
  refine hull_le.mpr fun _ hj => ?_
  exact (d.atomic m).kill_a (d.shape.kill m) hj

theorem ring_floor (m : Axis) : h.U (d.ring m) ≤ h.block := by
  have he : h.U (d.ring m) ≤ (evalColumn h.p).ker :=
    hull_le.mpr fun _ hj => h.x_inside (d.ring_inner _ hj)
  rw [evalColumn_ker] at he
  exact he

theorem ring_inter (hp : h.Pivot i z (d.r m) (d.q m)) :
    Disjoint (h.U (h.group i)) (h.U (d.ring m)) := by
  refine Submodule.disjoint_def.mpr fun X hx hy => ?_
  have he := h.pivot_floor hp (show X ∈ h.floor (h.group i) from ⟨hx,d.ring_floor _ hy⟩)
  have ht : X *ᵥ d.q m = 0 := d.ring_ker _ hy
  rw [ht,dy,zero_vecMulVec,map_zero] at he
  exact he

theorem axis_free (hp : h.Pivot i z (d.r m) (d.q m)) :
    h.dimU (h.group i ∪ d.ring m) = (h.group i ∪ d.ring m).ncard := by
  have he := finrank_sup_add_finrank_inf_eq (h.U (h.group i)) (h.U (d.ring m))
  have hl : h.U (h.group i ∪ d.ring m) = h.U (h.group i) ⊔ h.U (d.ring m) := by
    simp only [Board.U,hull,Set.image_union,span_union]
  rw [(d.ring_inter hp).eq_bot,finrank_bot,add_zero,←hl] at he
  change h.dimU _ = h.dimU _ + width h.a _ at he
  rw [h.seed_free hp.toSeed,show width h.a (d.ring m) = _ from (d.atomic m).free_a] at he
  exact le_antisymm (width_le _ _) ((Set.ncard_union_le _ _).trans he.ge)

theorem axis_seen (hu : d.r m ∈ h.window i) :
    seen h.b (dy (h.x i) (d.r m)) ⊆ h.group i ∪ d.ring m := by
  intro j hj
  by_cases hn : j ∈ h.s
  · exact Or.inl (by by_contra ht;exact hj (h.window_kill hu ⟨hn,ht⟩))
  apply Or.inr
  by_contra ht
  exact hj (by rw [Board.dy_trace,d.inner_kill hn ht,zero_dotProduct])

theorem axis_support (hp : h.Pivot i z (d.r m) (d.q m)) (hu : d.r m ∈ h.window i) :
    hull h.c (seen h.b (dy (h.x i) (d.r m))) ≤ byRows (F₃ ∙ d.r m) := by
  let Y := dy (h.x i) (d.r m)
  apply hull_le.mpr
  intro j hj
  obtain ⟨X,hx,hx'⟩ := free_dual (d.axis_free hp) (d.axis_seen hu hj)
  have he := h.rim.formula.output X Y
  rw [sum_eq_single_of_mem j (mem_univ _) (by
    intro k _ hkj
    by_cases hn : trace (h.b k * Y) ≠ 0
    · rw [hx' k (d.axis_seen hu hn) hkj,zero_mul,zero_smul]
    rw [not_ne_iff.mp hn,mul_zero,zero_smul]),hx,one_mul] at he
  apply (smul_mem_iff _ (show trace (h.b j * Y) ≠ 0 from hj)).mp
  rw [←he]
  unfold Y
  rw [dy,mul_vecMulVec]
  exact dy_rows (mem_span_singleton_self _) _

theorem axis_cap (hp : h.Pivot i z (d.r m) (d.q m)) (hu : d.r m ∈ h.window i) :
    (seen h.b (dy (h.x i) (d.r m))).ncard ≤ 3 :=
  Residual.row_cap h.rim.formula.cycle.cycle h.rim.count
    (finrank_span_singleton (d.r_ne m)) (d.axis_support hp hu)

theorem axis_basis (hp : h.Pivot i z (d.r m) (d.q m)) (hu : d.r m ∈ h.window i) :
    d.basisAt m (h.x i) := by
  have he : h.localHits i (d.r m) ∪ d.picks m (h.x i) ⊆ seen h.b (dy (h.x i) (d.r m)) :=
    Set.union_subset Set.inter_subset_right Set.inter_subset_right
  have hd : Disjoint (h.localHits i (d.r m)) (d.picks m (h.x i)) := Set.disjoint_of_subset
    (Set.inter_subset_left.trans (h.group_sub i)) (d.picks_off _ _) disjoint_compl_right
  have ht := (Set.ncard_le_ncard he).trans (d.axis_cap hp hu)
  rw [Set.ncard_union_eq hd] at ht
  have := h.window_hits hp.center.live hu (d.r_ne m)
  have := (Set.ncard_pos (s := d.picks m (h.x i))).mpr
    (d.picks_some _ (h.x_ne hp.center.live.1))
  unfold basisAt
  omega

theorem unused : ∀ m : Axis, ∃ n o : Axis, m ≠ n ∧ m ≠ o ∧ n ≠ o := by decide

theorem inner_six (m : Axis) :
    ∃ U ⊆ h.sᶜ, U.ncard = 6 ∧ ∀ j ∈ U, d.r m ᵥ* h.b j = 0 := by
  obtain ⟨n,o,hn,ho,hno⟩ := unused m
  refine ⟨d.ring n ∪ d.ring o,Set.union_subset (d.ring_inner _) (d.ring_inner _),?_,?_⟩
  · rw [Set.ncard_union_eq (d.ring_sep hno),d.ring_size,d.ring_size]
  rintro j (hj|hj)
  · exact (d.atomic n).kill_b (d.off hn) hj
  exact (d.atomic o).kill_b (d.off ho) hj

theorem column_live (hi : h.Exceptional i) (m : Axis) :
    ∃ j ∈ h.group i, d.r m ᵥ* h.b j ≠ 0 := by
  by_contra! hh
  obtain ⟨U,hu,hv,he⟩ := d.inner_six m
  have ht : hull h.b (h.group i ∪ U) ≤ Board.panel (d.r m) := by
    refine hull_le.mpr fun j hj => Board.panel_iff.mpr (hj.elim (hh j) (he j))
  have hl := physical9' h.rim.count h.rim.formula.cycle (normal_two (d.r_ne m)) ht
  rw [Set.ncard_union_eq (Set.disjoint_of_subset (h.group_sub i) hu disjoint_compl_right),
    hi.size,hv] at hl
  omega

theorem E_ne (hp : h.Pivot i z r q) (m : Axis) : h.tile z (d.r m) q ≠ 0 := by
  intro hn
  obtain ⟨j,hj,hj'⟩ := d.column_live hp.center m
  exact hj' (by rw [h.pivot_col hp (mem_hull _ hj),hn,zero_mulVec])

theorem q_onto (m : Axis) : h.block.map (evalColumn (d.q m)) = ⊤ := by
  obtain ⟨n,hn⟩ := exists_ne m
  have he := d.shape.hit n m hn
  refine eq_top_iff.mpr fun x _ => ?_
  refine ⟨dy ((d.t n ⬝ᵥ d.q m)⁻¹ • x) (d.t n),dy_rows (d.shape.short n) _,?_⟩
  change dy _ _ *ᵥ _ = x
  rw [dy_project,smul_smul,mul_inv_cancel₀ he,one_smul]

theorem ring_full (m : Axis) :
    h.U (d.ring m) = h.block ⊓ (evalColumn (d.q m)).ker := by
  have hh := dim_map (evalColumn (d.q m)) h.block
  have ht : finrank F₃ h.block = 6 := by rw [Board.block,rows_dim,h.rim.plane]
  rw [d.q_onto,finrank_top,dimV,ht] at hh
  have he : finrank F₃ (h.U (d.ring m)) = 3 :=
    (d.atomic m).free_a.trans (d.ring_size m)
  exact eq_of_le_of_finrank_le (le_inf (d.ring_floor _) (d.ring_ker _)) (by omega)

theorem row_live (hz : h.Seed i z) (m : Axis) :
    ¬ h.floor (h.group i) ≤ h.U (d.ring m) := by
  intro hn
  obtain ⟨r,q,hp,hy⟩ := h.seed_probe hz
  have he := h.actor_large hp hy
  rw [h.seed_range hz] at he
  have ht : h.U (d.ring m) ≤ h.U (h.group i) := by
    have hh := eq_of_le_of_finrank_le hn
      (((d.atomic m).free_a.trans (d.ring_size m)).le.trans he)
    exact hh.ge.trans inf_le_left
  let U := h.group i ∪ d.ring m
  have hv : h.dimU U ≤ 4 := by
    have hh : h.U U ≤ h.U (h.group i) := hull_le.mpr (fun k hk =>
      hk.elim (fun h₀ => mem_hull _ h₀) (fun h₀ => ht (mem_hull _ h₀)))
    exact (finrank_mono hh).trans ((h.seed_free hz).le.trans hz.center.size.le)
  have hu : byRows (rPart (dy (d.p m) (d.t m))) ≤ h.U U :=
    (d.atomic m).rows.ge.trans (hull_mono _ Set.subset_union_right)
  have hl := h.rim.formula.panel_four h.rim.count (d.atomic m).rline hu hv
  have hh : Disjoint (h.group i) (d.ring m) :=
    Set.disjoint_of_subset (h.group_sub i) (d.ring_inner _) disjoint_compl_right
  have h₀ : U.ncard = 7 := by
    unfold U
    rw [Set.ncard_union_eq hh,hz.center.size,d.ring_size]
  have h₁ := Set.ncard_add_ncard_compl U
  rw [Nat.card_eq_fintype_card] at h₁
  have := h.rim.count
  omega

theorem G_ne (hp : h.Pivot i z r q) (m : Axis) : h.tile z r (d.q m) ≠ 0 := by
  intro hn
  apply d.row_live hp.toSeed m
  rw [d.ring_full]
  intro X hx
  refine ⟨hx.2,?_⟩
  change X *ᵥ d.q m = 0
  rw [h.pivot_graph hp hx,hn,vecMul_zero]

def linear (t : V F₃) := ∑ m, t m • d.r m

def coeff (u : V F₃) : V F₃ := fun m => u ⬝ᵥ d.p m

theorem linear_dot (t : V F₃) (m : Axis) : d.linear t ⬝ᵥ d.p m = t m := by
  rw [linear,sum_dotProduct,sum_eq_single_of_mem m (mem_univ _) (by
    intro n _ hn
    rw [smul_dotProduct,d.off hn,smul_zero]),smul_dotProduct,d.dual,smul_eq_mul,mul_one]

theorem coeff_linear (t : V F₃) : d.coeff (d.linear t) = t := funext (d.linear_dot _)

theorem coeff_injective : Function.Injective d.coeff :=
  (Finite.injective_iff_surjective).mpr fun t => ⟨_,d.coeff_linear t⟩

theorem linear_coeff (u : V F₃) : d.linear (d.coeff u) = u :=
  d.coeff_injective (d.coeff_linear _)

theorem linear_smul (x : V F₃) (a : F₃) : d.linear (a • x) = a • d.linear x := by
  simp only [linear,Pi.smul_apply,smul_eq_mul,←smul_smul,Finset.smul_sum]

theorem linear_zero : d.linear 0 = 0 := by simp [linear]

theorem linear_full (t : V F₃) :
    d.linear t = t 0 • d.r 0 + t 1 • d.r 1 + t 2 • d.r 2 := by rw [linear,Fin.sum_univ_three]

theorem tile_linear (t z v : V F₃) :
    h.tile z (d.linear t) v = t 0 • h.tile z (d.r 0) v +
      t 1 • h.tile z (d.r 1) v + t 2 • h.tile z (d.r 2) v := by
  rw [d.linear_full,h.tile_add,h.tile_add,h.tile_smul,h.tile_smul,h.tile_smul]

end Frame

namespace Board

variable {I : Type} [Fintype I] (h : Board I) {i j k l : I} {m n o : Axis}
    {X Y Z D E : M F₃} {x y z u v w q r : V F₃} {α β γ : F₃} {t g e f : Set I}
    {L R Q : Lines F₃} {S T : Family F₃}

def response (x z q : V F₃) : V F₃ →ₗ[F₃] V F₃ where
  toFun u := x ᵥ* h.tile z u q
  map_add' u v := by rw [h.tile_add,vecMul_add]
  map_smul' a u := by rw [h.tile_smul,vecMul_smul];rfl

theorem window_inner (hp : h.Pivot i z r q) (hu : u ∈ h.window i) (hn : u ≠ 0) :
    h.x i ᵥ* h.tile z u q ≠ 0 := by
  intro hh
  obtain ⟨j,hj,hj'⟩ := h.local_nonempty hp.center.live.1 hu hn
  apply hj'
  rw [dy_trace,h.pivot_col_aux hp (mem_hull _ hj),hh,dotProduct_zero]

theorem response_ker (hp : h.Pivot i z r q) :
    Disjoint (h.window i) (h.response (h.x i) z q).ker := by
  refine Submodule.disjoint_def.mpr fun u hu hh => ?_
  by_contra hn
  exact h.window_inner hp hu hn hh

theorem response_rank (hp : h.Pivot i z r q) :
    finrank F₃ ((h.window i).map (h.response (h.x i) z q)) = 2 := by
  have he := dim_map (h.response (h.x i) z q) (h.window i)
  rw [(h.response_ker hp).eq_bot,finrank_bot] at he
  have := h.window_size hp.center.live
  have := hp.center.width
  omega

theorem response_line (hp : h.Pivot i z r q)
    (hh : ∀ u, h.x i ᵥ* h.tile z u q ∈ F₃ ∙ h.x i) : False := by
  have he : (h.window i).map (h.response (h.x i) z q) ≤ F₃ ∙ h.x i := by
    rintro _ ⟨u,_,rfl⟩
    exact hh u
  have ht := finrank_mono he
  rw [h.response_rank hp,finrank_span_singleton (h.x_ne hp.center.live.1)] at ht
  omega

end Board

namespace Frame

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}

abbrev pivot (i : I) (z : V F₃) (m : Axis) := h.Pivot i z (d.r m) (d.q m)

theorem pivot_of (hz : h.Seed i z) (he : d.values z m = 1) : d.pivot i z m :=
  ⟨hz,d.probe m,he⟩

theorem normalize (hz : h.Seed i z) (he : d.values z m ≠ 0) :
    d.pivot i ((d.values z m)⁻¹ • z) m := by
  refine d.pivot_of (h.seed_scale hz (inv_ne_zero he)) ?_
  rw [map_smul,Pi.smul_apply,smul_eq_mul,inv_mul_cancel₀ he]

theorem pivot_value (hp : d.pivot i z m) : d.values z m = 1 := hp.scale

theorem product (hp : d.pivot i z m) (n : Axis) :
    d.M₀ z n m * d.M₀ z m n = d.values z n • 1 :=
  (h.pivot_product hp _ _).trans (d.diag z n)

theorem row_unit (hp : d.pivot i z m) (hn : d.values z n ≠ 0) :
    IsUnit (d.M₀ z m n) := by
  apply IsUnit.of_mul_eq_one ((d.values z n)⁻¹ • d.M₀ z n m)
  apply mul_eq_one_comm.mp
  rw [Matrix.smul_mul,d.product hp,inv_smul_smul₀ hn]

theorem row_square (hp : d.pivot i z m) (hn : d.values z n ≠ 0) :
    d.M₀ z m n * d.M₀ z m n = 1 := by
  apply (d.row_unit hp hn).mul_left_inj.mp
  rw [one_mul]
  exact d.cube m z (d.q n)

theorem col_scaled (hp : d.pivot i z m) (hn : d.values z n ≠ 0) :
    d.M₀ z n m = d.values z n • d.M₀ z m n := by
  apply (d.row_unit hp hn).mul_left_inj.mp
  rw [d.product hp,Matrix.smul_mul,d.row_square hp hn]

theorem pivot_line (hp : d.pivot i z m)
    (hh : ∀ n, h.x i ᵥ* d.M₀ z n m ∈ F₃ ∙ h.x i) : False := by
  apply h.response_line hp
  intro u
  rw [←d.linear_coeff u,d.tile_linear,vecMul_add,vecMul_add,
    vecMul_smul,vecMul_smul,vecMul_smul]
  exact add_mem (add_mem (smul_mem _ _ (hh 0)) (smul_mem _ _ (hh 1))) (smul_mem _ _ (hh 2))

theorem row_scalar (hp : d.pivot i z 0) (hn : ∀ n, d.values z n ≠ 0) :
    d.M₀ z 0 1 = 1 ∧ d.M₀ z 0 2 = 1 := by
  have he := d.total z 0
  rw [d.diag,d.pivot_value hp,one_smul] at he
  have hv : 1 + d.M₀ z 0 1 = -d.M₀ z 0 2 := eq_neg_of_add_eq_zero_left he
  have hu : d.M₀ z 0 2 + 1 = -d.M₀ z 0 1 := by
    apply eq_neg_of_add_eq_zero_left
    rw [add_assoc,add_comm]
    exact he
  constructor
  · apply (d.row_unit hp (hn 2)).neg.mul_right_inj.mp
    rw [←hv,Matrix.add_mul,one_mul,d.row_square hp (hn 1),add_comm,mul_one]
  apply (d.row_unit hp (hn 1)).neg.mul_right_inj.mp
  rw [←hu,Matrix.add_mul,one_mul,d.row_square hp (hn 2),add_comm,mul_one]

theorem no_full (hp : d.pivot i z 0) (hn : ∀ n, d.values z n ≠ 0) : False := by
  have hh : ∀ n, d.M₀ z 0 n = 1 := by
    intro n
    fin_cases n
    · exact h.pivot_diag hp
    · exact (d.row_scalar hp hn).1
    exact (d.row_scalar hp hn).2
  apply d.pivot_line hp
  intro n
  rw [d.col_scaled hp (hn n),hh,vecMul_smul,vecMul_one]
  exact smul_mem _ _ (mem_span_singleton_self _)

theorem sparse (hz : h.Seed i z) : ∃ n, d.values z n = 0 := by
  by_contra! hn
  apply d.no_full (d.normalize hz (hn 0))
  intro n
  rw [map_smul,Pi.smul_apply,smul_eq_mul]
  exact mul_ne_zero (inv_ne_zero (hn 0)) (hn n)

end Frame

namespace Board

variable {I : Type} [Fintype I] (h : Board I) {i j k l : I} {m n o : Axis}
    {X Y Z D E : M F₃} {x y z u v w q r : V F₃} {α β γ : F₃} {t g e f : Set I}
    {L R Q : Lines F₃} {S T : Family F₃}

abbrev leg (i : I) := h.dualP ᵥ* h.c i
abbrev pin (i : I) := h.b i *ᵥ h.x i

theorem rel_eq : h.rel = h.productWords :=
  (eq_of_le_of_finrank_le h.productWords_rel (by rw [h.rel_dim,h.productWords_dim,h.rank4])).symm

theorem dark_pair (hi : i ∈ h.dark) (hj : j ∈ h.s) :
    h.leg i ⬝ᵥ h.b j *ᵥ h.x i = if i = j then 1 else 0 := by
  let k : h.s := ⟨i,hi.1⟩
  let m : h.s := ⟨j,hj⟩
  let v : h.F := Pi.single m 1
  have he : synth h.b h.s v = h.b j := by
    rw [synth,Fintype.linearCombination_apply,sum_eq_single_of_mem m (mem_univ _) (by
      intro n _ hn
      simp only [v,Pi.single_apply,ite_eq_right hn,zero_smul])]
    simp [v,m]
  have ht : h.assembly (h.b j) - v ∈ h.rel := by
    rw [rel,LinearMap.mem_ker,map_sub,h.assembly_total,he,sub_self]
  rw [h.rel_eq] at ht
  obtain ⟨X,hx⟩ := ht
  have hh := congrFun hx k
  change trace (h.product i * X) = h.leg i ⬝ᵥ h.b j *ᵥ h.x i - v k at hh
  rw [product,hi.2,dy,vecMulVec_zero,zero_mul,trace_zero,eq_comm,sub_eq_zero] at hh
  rw [hh]
  simp [k,m,v,Pi.single_apply]

theorem leg_pin (hi : i ∈ h.dark) : h.leg i ⬝ᵥ h.pin i = 1 := by
  rw [pin,h.dark_pair hi hi.1,ite_eq_left rfl]

theorem leg_ne (hi : i ∈ h.dark) : h.leg i ≠ 0 := by
  intro hn
  have he := h.leg_pin hi
  rw [hn,zero_dotProduct] at he
  exact zero_ne_one he

theorem dark_confined (hi : i ∈ h.dark) : h.confined i (h.x i) (h.leg i) := by
  intro j hj hn
  rw [h.dark_pair hi hj,ite_eq_right hn.symm]

theorem dark_tile (hi : i ∈ h.dark) (z v : V F₃) : h.x i ᵥ* h.tile z (h.leg i) v = 0 := by
  rw [h.tile_row,h.confined_actor (h.dark_confined hi) (by rw [weight,hi.2,zero_dotProduct]),
    zero_mulVec]

theorem pin_off (hi : i ∈ h.dark) (hj : j ∈ h.dark) (hn : i ≠ j) :
    h.leg i ⬝ᵥ h.pin j = 0 := by
  obtain ⟨q,hq⟩ := h.has_plane
  obtain ⟨x,hx⟩ := hq.atom.dy_a (hq.dark.ge hj)
  have he := h.dark_pair hi hj.1
  rw [ite_eq_right hn,←hx,dy_project,dotProduct_smul,dotProduct_comm q] at he
  have ht := (smul_eq_zero.mp he).resolve_left (h.dark_axis hq hi)
  rw [pin,←hx,dy_project,dotProduct_smul,ht,smul_zero]

theorem leg_total (ht : ∀ i ∈ h.dark, h.leg i ⬝ᵥ x = 0) : x = 0 := by
  obtain ⟨q,hq⟩ := h.has_plane
  have he : dy x h.dualP ∈ perp (hull h.c h.dark) :=
    mem_perp_hull.mpr (fun i hi => by rw [dy_trace];exact ht i hi)
  rw [h.dark_C hq] at he
  rw [←dotProduct_eq_zero_iff]
  intro v
  have hh := mem_perp.mp he (dy h.p v) (dy_cols (mem_span_singleton_self _) _)
  rw [dy,dy,vecMulVec_mul_vecMulVec,h.dualP_dot,one_smul,trace_vecMulVec] at hh
  exact hh

theorem pin_span (x : V F₃) :
    x = ∑ i ∈ h.dark.toFinset, (h.leg i ⬝ᵥ x) • h.pin i := by
  rw [←sub_eq_zero]
  apply h.leg_total
  intro i hi
  rw [dotProduct_sub,dotProduct_sum,sum_eq_single_of_mem i (Set.mem_toFinset.mpr hi) (by
    intro j hj hn
    rw [dotProduct_smul,h.pin_off hi (Set.mem_toFinset.mp hj) hn.symm,smul_zero]),
    dotProduct_smul,h.leg_pin hi,smul_eq_mul,mul_one,sub_self]

theorem leg_span (u : V F₃) :
    u = ∑ i ∈ h.dark.toFinset, (u ⬝ᵥ h.pin i) • h.leg i := by
  rw [←sub_eq_zero,←dotProduct_eq_zero_iff]
  intro x
  rw [sub_dotProduct,sum_dotProduct]
  conv_lhs => lhs;rw [h.pin_span x,dotProduct_sum]
  rw [sub_eq_zero]
  refine sum_congr rfl fun i _ => ?_
  rw [dotProduct_smul,smul_dotProduct,smul_eq_mul,smul_eq_mul,mul_comm]

theorem dark_third (hi : i ∈ h.dark) (hj : j ∈ h.dark) (hn : i ≠ j) :
    ∃ k ∈ h.dark, ∀ l ∈ h.dark, l ≠ k → l = i ∨ l = j := by
  obtain ⟨q,hq⟩ := h.has_plane
  have he : (h.dark \ {i,j}).ncard = 1 := by
    rw [Set.ncard_sdiff (Set.insert_subset hi (Set.singleton_subset_iff.mpr hj)),
      h.dark_size hq,Set.ncard_pair hn]
  obtain ⟨k,hk⟩ := Set.ncard_eq_one.mp he
  refine ⟨k,(show k ∈ h.dark \ {i,j} from hk.ge rfl).1,fun l hl hlk => ?_⟩
  by_contra ht
  exact hlk (hk.le ⟨hl,ht⟩)

def repeats (x u v : V F₃) :=
  ∀ t z q, x ᵥ* h.tile z t q = (t ⬝ᵥ u) • (x ᵥ* h.tile z v q)

theorem dark_repeat (hi : i ∈ h.dark) (hj : j ∈ h.dark) (hn : i ≠ j)
    (hx : h.x j ∈ F₃ ∙ h.x i) : ∃ u v, h.repeats (h.x j) u v := by
  obtain ⟨a,ha⟩ := mem_span_singleton.mp hx
  obtain ⟨k,hk,hk'⟩ := h.dark_third hi hj hn
  refine ⟨h.pin k,h.leg k,fun t z q => ?_⟩
  change h.response (h.x j) z q t = _ • h.response (h.x j) z q (h.leg k)
  conv_lhs => rw [h.leg_span t,map_sum,sum_eq_single_of_mem k (Set.mem_toFinset.mpr hk) (by
    intro l hl hn
    rw [map_smul]
    have hh : h.response (h.x j) z q (h.leg l) = 0 := by
      change h.x j ᵥ* h.tile z (h.leg l) q = 0
      rcases hk' l (Set.mem_toFinset.mp hl) hn with he|he
      · rw [he,←ha,smul_vecMul,h.dark_tile hi,smul_zero]
      rw [he,h.dark_tile hj]
    rw [hh,smul_zero])]
  rw [map_smul]

end Board

namespace Frame

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}

theorem row_diag (x z : V F₃) (m : Axis) : x ᵥ* d.M₀ z m m = d.values z m • x := by
  rw [d.diag,vecMul_smul,vecMul_one]

theorem repeat_ne (hx : x ≠ 0) (hr : h.repeats x u v) (m : Axis) : d.r m ⬝ᵥ u ≠ 0 := by
  intro hn
  have he := hr (d.r m) (d.coord m) (d.q m)
  change x ᵥ* d.M₀ (d.coord m) m m = _ at he
  rw [d.row_diag,d.values_coord,Pi.single_eq_same,one_smul,hn,zero_smul] at he
  exact hx he

theorem repeat_zero (hx : x ≠ 0) (hr : h.repeats x u v) (hmn : m ≠ n) :
    x ᵥ* d.M₀ (d.coord m) m n = 0 := by
  have he := hr (d.r n) (d.coord m) (d.q n)
  change x ᵥ* d.M₀ (d.coord m) n n = _ at he
  rw [d.row_diag,d.values_coord,Pi.single_apply,ite_eq_right hmn.symm,zero_smul] at he
  have ht := (smul_eq_zero.mp he.symm).resolve_left (d.repeat_ne hx hr n)
  rw [M₀,hr,ht,smul_zero]

section

include d

theorem no_repeat (hx : x ≠ 0) (hr : h.repeats x u v) : False := by
  have ht := congrArg (x ᵥ* ·) (d.total (d.coord 0) 0)
  rw [vecMul_add,vecMul_add,d.repeat_zero hx hr (show (0 : Axis) ≠ 1 by decide),
    d.repeat_zero hx hr (show (0 : Axis) ≠ 2 by decide),d.row_diag,d.values_coord,
    Pi.single_eq_same,one_smul,add_zero,add_zero,vecMul_zero] at ht
  exact hx ht

theorem dark_apart (hi : i ∈ h.dark) (hj : j ∈ h.dark) (hn : i ≠ j) :
    Apart F₃ (h.x i) (h.x j) := by
  refine ⟨h.x_ne hi.1,fun hx => ?_⟩
  obtain ⟨u,v,hr⟩ := h.dark_repeat hi hj hn hx
  exact d.no_repeat (h.x_ne hj.1) hr

end

abbrev coeffs (i : I) := d.coeff (h.leg i)

theorem leg_linear (i : I) : d.linear (d.coeffs i) = h.leg i := d.linear_coeff _

theorem leg_basis (hi : i ∈ h.dark) (m : Axis) : h.leg i ∉ F₃ ∙ d.r m := by
  intro hn
  obtain ⟨a,ha⟩ := mem_span_singleton.mp hn
  have he := h.dark_tile hi (d.coord m) (d.q m)
  rw [←ha,h.tile_smul,vecMul_smul] at he
  change a • (h.x i ᵥ* d.M₀ (d.coord m) m m) = 0 at he
  rw [d.row_diag,d.values_coord,Pi.single_eq_same,one_smul] at he
  rw [(smul_eq_zero.mp he).resolve_right (h.x_ne hi.1),zero_smul] at ha
  exact h.leg_ne hi ha.symm

theorem pin_basis (hi : i ∈ h.dark) (m : Axis) : h.pin i ∉ F₃ ∙ d.p m := by
  intro hn
  obtain ⟨q,hq⟩ := h.has_plane
  obtain ⟨x,hx⟩ := hq.atom.dy_a (hq.dark.ge hi)
  rw [Board.pin,←hx,dy_project] at hn
  have he : x ∈ F₃ ∙ d.p m := (smul_mem_iff _ (show q ⬝ᵥ h.x i ≠ 0 from by
    rw [dotProduct_comm]
    exact h.dark_axis hq hi)).mp hn
  have ht : i ∈ d.ring m := by
    apply (d.atomic m).at_col.mp
    rw [cPart_dy (d.atomic m).xnz,←hx]
    exact dy_cols he _
  exact d.ring_inner _ ht hi.1

theorem another (hi : i ∈ h.dark) (m : Axis) :
    ∃ j ∈ h.dark, j ≠ i ∧ d.coeffs j m ≠ 0 := by
  by_contra! hn
  have he := h.pin_span (d.p m)
  rw [sum_eq_single_of_mem i (Set.mem_toFinset.mpr hi) (by
    intro j hj hj'
    rw [show h.leg j ⬝ᵥ d.p m = 0 from hn j (Set.mem_toFinset.mp hj) hj',zero_smul])] at he
  have ht : h.leg i ⬝ᵥ d.p m ≠ 0 := by
    intro ht
    rw [ht,zero_smul] at he
    exact (d.atomic m).pnz he
  exact d.pin_basis hi m ((smul_mem_iff _ ht).mp (he ▸ mem_span_singleton_self _))

theorem dark_zero (hi : i ∈ h.dark) (z v : V F₃) :
    h.x i ᵥ* h.tile z (d.linear (d.coeffs i)) v = 0 := by
  rw [d.leg_linear,h.dark_tile hi]

end Frame

namespace Board

variable {I : Type} [Fintype I] (h : Board I) {i j k l : I} {m n o : Axis}
    {X Y Z D E : M F₃} {x y z u v w q r : V F₃} {α β γ : F₃} {t g e f : Set I}
    {L R Q : Lines F₃} {S T : Family F₃}

def annihilates (x u : V F₃) := ∀ j ∈ h.light, u ⬝ᵥ h.b j *ᵥ x = 0

theorem light_kill (he : h.annihilates x u) (hx : X ∈ h.B h.light) :
    u ⬝ᵥ X *ᵥ x = 0 := by
  have ht : dy x u ∈ perp (h.B h.light) :=
    mem_perp_hull.mpr fun j hj => by rw [dy_trace,← dotProduct_mulVec,he j hj]
  have hv := mem_perp.mp ht X hx
  rwa [trace_mul_comm,dy_trace,←dotProduct_mulVec] at hv

theorem light_construct (hi : i ∈ h.dark) (hv : v ⬝ᵥ h.x i = 0) :
    dy (h.pin i) v ∈ h.B h.light := by
  rw [← h.assembly_total (dy (h.pin i) v),synth,Fintype.linearCombination_apply]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj : j.val ∈ h.light
  · exact smul_mem _ _ (mem_hull _ hj)
  have he : j.val ∈ h.dark := ⟨j.property,by by_contra ht;exact hj ⟨j.property,ht⟩⟩
  have ht : h.assembly (dy (h.pin i) v) j = 0 := by
    change h.leg j ⬝ᵥ dy (h.pin i) v *ᵥ h.x j = 0
    rw [dy_project,dotProduct_smul]
    by_cases hn : j.val = i
    · rw [hn,hv,zero_smul]
    rw [h.pin_off he hi hn,smul_zero]
  rw [ht,zero_smul]
  exact zero_mem _

theorem annihilator_pin (he : h.annihilates x u) (hi : i ∈ h.dark)
    (hu : u ⬝ᵥ h.pin i ≠ 0) : x ∈ F₃ ∙ h.x i := by
  by_contra hn
  obtain ⟨_,v,_,_,hv,hv'⟩ := dual_two (show Apart F₃ (h.x i) x from ⟨h.x_ne hi.1,hn⟩)
  have ht := h.light_kill he (h.light_construct hi (v := v) (by rwa [dotProduct_comm]))
  rw [dy_project,dotProduct_comm v,hv',one_smul] at ht
  exact hu ht

theorem pinned (hu : u ≠ 0) : ∃ i ∈ h.dark, u ⬝ᵥ h.pin i ≠ 0 := by
  by_contra! hh
  exact hu ((h.leg_span u).trans (sum_eq_zero fun i hi => by
    rw [hh i (Set.mem_toFinset.mp hi),zero_smul]))

end Board

namespace Frame

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}

include d in
theorem annihilator (he : h.annihilates x u) (hx : x ≠ 0) (hu : u ≠ 0) :
    ∃ i ∈ h.dark, x ∈ F₃ ∙ h.x i ∧ u ∈ F₃ ∙ h.leg i := by
  obtain ⟨i,hi,ht⟩ := h.pinned hu
  have hh := h.annihilator_pin he hi ht
  refine ⟨i,hi,hh,mem_span_singleton.mpr ⟨u ⬝ᵥ h.pin i,?_⟩⟩
  have hv := h.leg_span u
  rw [sum_eq_single_of_mem i (Set.mem_toFinset.mpr hi) (by
    intro j hj hn
    by_cases hz : u ⬝ᵥ h.pin j = 0
    · rw [hz,zero_smul]
    have hj' := Set.mem_toFinset.mp hj
    have hh' := h.annihilator_pin he hj' hz
    have hs := line_of_mem hh' hx (finrank_span_singleton (h.x_ne hj'.1)).le
    exact ((d.dark_apart hi hj' hn.symm).2
      ((span_singleton_le_iff_mem _ _).mpr hh (hs.le (mem_span_singleton_self _)))).elim)] at hv
  exact hv.symm

theorem coeff_injective_dark (hi : i ∈ h.dark) (hj : j ∈ h.dark)
    (he : d.coeffs i ∈ F₃ ∙ d.coeffs j) : i = j := by
  obtain ⟨a,ha⟩ := mem_span_singleton.mp he
  have ht := congrArg d.linear ha
  rw [d.linear_smul,d.leg_linear,d.leg_linear] at ht
  by_contra hn
  have hv := h.leg_pin hi
  rw [←ht,smul_dotProduct,h.pin_off hj hi (Ne.symm hn),smul_zero] at hv
  exact zero_ne_one hv

theorem coeff_total (he : ∀ i ∈ h.dark, d.coeffs i ⬝ᵥ t = 0) : t = 0 := by
  have ht : ∀ u, d.coeff u ⬝ᵥ t = 0 := by
    intro u
    let L : V F₃ →ₗ[F₃] V F₃ :=
      { toFun := d.coeff
        map_add' := by intro x y;ext m;exact add_dotProduct _ _ _
        map_smul' := by intro a x;ext m;exact smul_dotProduct _ _ _ }
    change L u ⬝ᵥ t = 0
    rw [h.leg_span u,map_sum,sum_dotProduct]
    refine sum_eq_zero fun i hi => ?_
    rw [map_smul,smul_dotProduct,show L (h.leg i) ⬝ᵥ t = 0 from he i (Set.mem_toFinset.mp hi),
      smul_zero]
  rw [←dotProduct_eq_zero_iff]
  intro y
  have hv := ht (d.linear y)
  rwa [d.coeff_linear,dotProduct_comm] at hv

def permute (σ : Equiv.Perm Axis) : Frame h where
  p m := d.p (σ m)
  r m := d.r (σ m)
  t m := d.t (σ m)
  q m := d.q (σ m)
  shape := by
    refine ⟨?_,fun i => d.shape.short _,fun i => d.shape.kill _,?_,
      (Equiv.sum_comp σ d.q).trans d.shape.total,fun i => d.atomic _,?_⟩
    · intro i j
      simp only [d.shape.dual,σ.injective.eq_iff]
    · exact fun i j hn => d.shape.hit _ _ (σ.injective.ne hn)
    intro k hk
    obtain ⟨i,hi⟩ := d.shape.cover _ hk
    exact ⟨σ.symm i,by rwa [σ.apply_symm_apply]⟩

abbrev swap01 := d.permute (Equiv.swap 0 1)
abbrev swap12 := d.permute (Equiv.swap 1 2)

theorem permute_values (σ : Equiv.Perm Axis) (z : V F₃) (m : Axis) :
    (d.permute σ).values z m = d.values z (σ m) := rfl

theorem permute_coord (σ : Equiv.Perm Axis) (m : Axis) :
    (d.permute σ).coord m = d.coord (σ m) := by
  apply (d.permute σ).values_injective
  funext n
  rw [values_coord,d.permute_values,d.values_coord]
  simp only [Pi.single_apply,σ.injective.eq_iff]

theorem swap01_coord0 : d.swap01.coord 0 = d.coord 1 := d.permute_coord _ _

theorem swap01_coord1 : d.swap01.coord 1 = d.coord 0 := d.permute_coord _ _

theorem swap01_coord2 : d.swap01.coord 2 = d.coord 2 := d.permute_coord _ _

theorem swap12_coord0 : d.swap12.coord 0 = d.coord 0 := d.permute_coord _ _

structure PairCase (i : I) (z : V F₃) : Prop where
  pivot : d.pivot i z 0
  second : d.values z 1 ≠ 0

def Solo (i : I) := h.Seed i (d.coord 0)

theorem solo_pivot (hi : d.Solo i) : d.pivot i (d.coord 0) 0 :=
  d.pivot_of hi (by rw [d.values_coord,Pi.single_eq_same])

theorem single_case (hp : d.pivot i z 0) (hh : d.values z 1 = 0) (ht : d.values z 2 = 0) :
    z = d.coord 0 := by
  apply d.values_injective
  rw [d.values_coord]
  funext m
  fin_cases m
  · exact d.pivot_value hp
  · exact hh
  exact ht

theorem pair_zero (hp : d.PairCase i z) : d.values z 2 = 0 := by
  obtain ⟨m,hm⟩ := d.sparse hp.pivot.toSeed
  fin_cases m
  · exact (one_ne_zero ((d.pivot_value hp.pivot).symm.trans hm)).elim
  · exact (hp.second hm).elim
  exact hm

include d

theorem first_pivot (hz : h.Seed i z) : ∃ e : Frame h, ∃ w, e.pivot i w 0 := by
  obtain ⟨m,hm⟩ := d.values_nz hz.nz
  let e := d.permute (Equiv.swap 0 m)
  have he : e.values z 0 ≠ 0 := by
    change (d.permute _).values z 0 ≠ 0
    rw [d.permute_values,Equiv.swap_apply_left]
    exact hm
  exact ⟨e,_,e.normalize hz he⟩

theorem pivot_cases (hp : d.pivot i z 0) :
    d.PairCase i z ∨ d.swap12.PairCase i z ∨ (z = d.coord 0 ∧ d.Solo i) := by
  by_cases hn : d.values z 1 = 0
  · by_cases ht : d.values z 2 = 0
    · have he := d.single_case hp hn ht
      exact Or.inr (Or.inr ⟨he,(show h.Seed i (d.coord 0) from he ▸ hp.toSeed)⟩)
    exact Or.inr (Or.inl ⟨hp,ht⟩)
  exact Or.inl ⟨hp,hn⟩

theorem entry_cases (hi : h.Exceptional i) :
    (∃ (e : Frame h) (z : V F₃), e.PairCase i z) ∨ ∃ e : Frame h, e.Solo i := by
  obtain ⟨z,hz⟩ := h.seed hi
  obtain ⟨e,w,hw⟩ := d.first_pivot hz
  rcases e.pivot_cases hw with ha|ha|ha
  · exact Or.inl ⟨_,_,ha⟩
  · exact Or.inl ⟨_,_,ha⟩
  exact Or.inr ⟨_,ha.2⟩

end Frame

namespace Row

variable {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}

abbrev eig (X : M F₃) (a : F₃) : Lines F₃ :=
  (X.vecMulLinear - a • LinearMap.id).ker

theorem mem : x ∈ eig X α ↔ x ᵥ* X = α • x := by
  rw [eig,LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
  rfl

theorem zero : x ∈ eig X 0 ↔ x ᵥ* X = 0 := by rw [mem,zero_smul]

theorem pos : x ∈ eig X 1 ↔ x ᵥ* X = x := by rw [mem,one_smul]

theorem neg : x ∈ eig X (-1) ↔ x ᵥ* X = -x := by rw [mem,neg_one_smul]

theorem fixed (hx : x ᵥ* X = α • x) (hz : z ∈ F₃ ∙ x) : z ᵥ* X = α • z := by
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp hz
  rw [smul_vecMul,hx,smul_comm]

theorem disjoint (hne : α ≠ β) : Disjoint (eig X α) (eig X β) := by
  apply Submodule.disjoint_def.mpr
  intro x hx hy
  have he : (α - β) • x = 0 := by rw [sub_smul,←mem.mp hx,←mem.mp hy,sub_self]
  exact (smul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hne)

theorem bound (X : M F₃) (hne : α ≠ β) :
    finrank F₃ (eig X α) + finrank F₃ (eig X β) ≤ 3 := by
  rw [←finrank_sup_add_finrank_inf_eq,(disjoint hne).eq_bot,finrank_bot,add_zero]
  exact (Submodule.finrank_le _).trans dimV.le

theorem proper (hne : X ≠ α • 1) : finrank F₃ (eig X α) ≤ 2 := by
  have ht : eig X α ≠ ⊤ := by
    intro ht
    apply hne
    apply Matrix.vecMul_injective
    funext x
    change x ᵥ* X = x ᵥ* _
    rw [vecMul_smul,vecMul_one]
    exact mem.mp (ht.ge mem_top)
  have he := Submodule.finrank_lt ht
  rw [dimV] at he
  omega

theorem eigen_unique (hx : x ≠ 0) (he : x ᵥ* X = α • x) (hf : x ᵥ* X = β • x) :
    α = β := by
  by_contra hn
  exact hx (Submodule.disjoint_def.mp (disjoint hn) _ (mem.mpr he) (mem.mpr hf))

abbrev minus (C : M F₃) (x : V F₃) := x - x ᵥ* C
abbrev plus (C : M F₃) (x : V F₃) := x + x ᵥ* C

theorem minus_mem (hc : C * C = 1) (x : V F₃) : minus C x ∈ eig C (-1) := by
  rw [neg,minus,sub_vecMul,vecMul_vecMul,hc,vecMul_one,neg_sub]

theorem plus_mem (hc : C * C = 1) (x : V F₃) : plus C x ∈ eig C 1 := by
  rw [pos,plus,add_vecMul,vecMul_vecMul,hc,vecMul_one,add_comm]

theorem minus_zero : minus C x = 0 ↔ x ∈ eig C 1 := by rw [pos,minus,sub_eq_zero,eq_comm]

theorem plus_zero : plus C x = 0 ↔ x ∈ eig C (-1) := by rw [neg,plus,add_eq_zero_iff_eq_neg']

theorem minus_comm (hc : C * X = X * C) (x : V F₃) :
    minus C (x ᵥ* X) = minus C x ᵥ* X := by
  rw [minus,minus,sub_vecMul,vecMul_vecMul,vecMul_vecMul,hc]

theorem plus_comm (hc : C * X = X * C) (x : V F₃) :
    plus C (x ᵥ* X) = plus C x ᵥ* X := by
  rw [plus,plus,add_vecMul,vecMul_vecMul,vecMul_vecMul,hc]

theorem minus_smul (C : M F₃) (a : F₃) (x : V F₃) : minus C (a • x) = a • minus C x := by
  rw [minus,minus,smul_vecMul,smul_sub]

theorem plus_smul (C : M F₃) (a : F₃) (x : V F₃) : plus C (a • x) = a • plus C x := by
  rw [plus,plus,smul_vecMul,smul_add]

theorem plus_add (C : M F₃) (x y : V F₃) : plus C (x + y) = plus C x + plus C y := by
  simp only [plus,add_vecMul]
  abel

theorem minus_sub (C : M F₃) (x y : V F₃) : minus C (x - y) = minus C x - minus C y := by
  simp only [minus,sub_vecMul]
  abel

theorem minus_right (hc : C * C = 1) (x : V F₃) :
    minus C (x ᵥ* C) = -minus C x := by rw [minus_comm rfl,neg.mp (minus_mem hc _)]

theorem plus_right (hc : C * C = 1) (x : V F₃) : plus C (x ᵥ* C) = plus C x := by
  rw [plus_comm rfl,pos.mp (plus_mem hc _)]

theorem stable (hc : C * X = X * C) (hx : x ∈ eig C α) : x ᵥ* X ∈ eig C α := by
  rw [mem,vecMul_vecMul,←hc,←vecMul_vecMul,mem.mp hx,smul_vecMul]

theorem scalar_sign : ∀ a : F₃, a ≠ 0 → a = 1 ∨ a = -1 := by decide

theorem sign (hc : C * C = 1) (hx : x ≠ 0) (he : x ᵥ* C = α • x) :
    α = 1 ∨ α = -1 := by
  apply scalar_sign
  intro hn
  have ht : x ᵥ* C ᵥ* C = x := by rw [vecMul_vecMul,hc,vecMul_one]
  rw [he,hn,zero_smul,zero_vecMul] at ht
  exact hx ht.symm

end Row

namespace Frame

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}

theorem pair_square (hp : d.PairCase i z) : d.P z * d.P z = 1 :=
  d.row_square hp.pivot hp.second

theorem pair_second (hp : d.PairCase i z) : d.S z = d.values z 1 • d.P z :=
  d.col_scaled hp.pivot hp.second

theorem pair_tail (hp : d.PairCase i z) : d.M₀ z 0 2 = -(1 + d.P z) := by
  have he := d.total z 0
  rw [d.diag,d.pivot_value hp.pivot,one_smul] at he
  exact eq_neg_of_add_eq_zero_right he

theorem pair_kernel (hp : d.PairCase i z) : d.H z * (1 + d.P z) = 0 := by
  have he := d.product hp.pivot 2
  rw [d.pair_zero hp,zero_smul,d.pair_tail hp,mul_neg,neg_eq_zero] at he
  exact he

theorem pair_negative (hp : d.PairCase i z) (x : V F₃) :
    x ᵥ* d.H z ∈ Row.eig (d.P z) (-1) := by
  have he := congrArg (x ᵥ* ·) (d.pair_kernel hp)
  rw [←vecMul_vecMul,vecMul_add,vecMul_one,vecMul_zero] at he
  exact Row.plus_zero.mp he

theorem pair_P_comm (z w : V F₃) : d.P z * d.P w = d.P w * d.P z :=
  d.commute _ _ _ _ _

theorem pair_S_comm (hp : d.PairCase i z) (w : V F₃) : d.P z * d.S w = d.S w * d.P z := by
  have he : d.S z * d.S w = d.S w * d.S z := d.commute _ _ _ _ _
  rw [d.pair_second hp,Matrix.smul_mul,Matrix.mul_smul] at he
  exact smul_right_injective _ hp.second he

theorem pair_nontrivial (hp : d.PairCase i z) : d.P z ≠ 1 := by
  intro hn
  have he := d.pair_kernel hp
  rw [hn,mul_add,mul_one] at he
  have ht := congrArg (fun X => (2 : F₃)⁻¹ • X) he
  have h2 : (2 : F₃) ≠ 0 := by decide
  have hh : d.H z + d.H z = (2 : F₃) • d.H z := by rw [←one_add_one_eq_two,add_smul,one_smul]
  rw [hh,inv_smul_smul₀ h2,smul_zero] at ht
  exact d.E_ne hp.pivot 2 ht

theorem pair_positive (hp : d.PairCase i z) : d.P z ≠ -1 := by
  intro hn
  have he := d.pair_tail hp
  rw [hn,add_neg_cancel,neg_zero] at he
  exact d.G_ne hp.pivot 2 he

end Frame

namespace Board

variable {I : Type} [Fintype I] (h : Board I) {i j k l : I} {m n o : Axis}
    {X Y Z D E : M F₃} {x y z u v w q r : V F₃} {α β γ : F₃} {t g e f : Set I}
    {L R Q : Lines F₃} {S T : Family F₃}

structure Heavy (i : I) : Prop where
  live : i ∈ h.light
  width : h.dimB (h.group i) = 3

structure Screen (i : I) (y : V F₃) : Prop where
  nz : y ≠ 0
  cut : h.window i = normal (F₃ ∙ y)

theorem heavy (hi : h.Exceptional i) : h.Heavy i := ⟨hi.live,hi.width⟩

theorem heavy_regular (hi : h.Regular i) (hs : (h.group i).ncard = 3) : h.Heavy i :=
  ⟨hi.live,hi.width.trans hs⟩

theorem screen (hi : h.Heavy i) : ∃ y, h.Screen i y := by
  obtain ⟨y,hy,he⟩ := h.window_plane hi.live hi.width
  exact ⟨_,hy,he⟩

theorem on_screen (he : h.Screen i y) : u ∈ h.window i ↔ y ⬝ᵥ u = 0 := by
  rw [he.cut,dot_at_line]

theorem screen_scale (he : h.Screen i y) (hn : y ⬝ᵥ u ≠ 0) :
    ∃ v, h.Screen i v ∧ v ⬝ᵥ u = 1 := by
  have ha := inv_ne_zero hn
  refine ⟨(y ⬝ᵥ u)⁻¹ • y,⟨smul_ne_zero ha he.nz,?_⟩,?_⟩
  · rw [span_singleton_smul_eq (isUnit_iff_ne_zero.mpr ha),he.cut]
  rw [smul_dotProduct,smul_eq_mul,inv_mul_cancel₀ hn]

theorem window_against (hp : h.Pivot i z r q) (hj : j ∈ h.other i) (hu : u ∈ h.window j) :
    h.x j ᵥ* h.tile z u q = 0 := by
  apply h.pivot_kill hp
  exact fun _ hx => h.window_all hu
    (hull_mono _ (h.group_other (h.other_flip hp.center.live.1 hj).2) hx)

theorem screen_ne (hp : h.Pivot i z r q) (hj : j ∈ h.other i) (he : h.Screen j y) :
    y ⬝ᵥ r ≠ 0 := by
  intro hn
  have ht := h.window_against hp hj ((h.on_screen he).mpr hn)
  rw [h.pivot_diag hp,vecMul_one] at ht
  exact h.x_ne hj.1 ht

theorem screen_pivot (hp : h.Pivot i z r q) (hj : h.Heavy j) (hn : j ∉ h.group i) :
    ∃ y, h.Screen j y ∧ y ⬝ᵥ r = 1 := by
  obtain ⟨y,he⟩ := h.screen hj
  exact h.screen_scale he (h.screen_ne hp ⟨hj.live.1,hn⟩ he)

theorem screen_eigen (hp : h.Pivot i z r q) (hj : j ∈ h.other i)
    (he : h.Screen j y) (hr : y ⬝ᵥ r = 1) (u : V F₃) :
    h.x j ᵥ* h.tile z u q = (y ⬝ᵥ u) • h.x j := by
  have ht : u - (y ⬝ᵥ u) • r ∈ h.window j := by
    rw [h.on_screen he,dotProduct_sub,dotProduct_smul,hr,smul_eq_mul,mul_one,sub_self]
  have hh := h.window_against hp hj ht
  rw [h.tile_sub,h.tile_smul,h.pivot_diag hp,vecMul_sub,vecMul_smul,vecMul_one,sub_eq_zero] at hh
  exact hh

end Board

namespace Frame

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}

theorem pair_scale (hp : d.PairCase i z) (x : V F₃) :
    x ᵥ* d.S z = d.values z 1 • (x ᵥ* d.P z) := by
  rw [d.pair_second hp,vecMul_smul]

theorem pair_multi (hp : d.PairCase i z) (hj : h.Heavy j)
    (he : h.x j ∈ Row.eig (d.P z) α) : 2 ≤ finrank F₃ (Row.eig (d.P z) α) := by
  by_contra! hh
  have hn := h.x_ne hj.live.1
  have hl := line_of_mem he hn (show finrank F₃ (Row.eig (d.P z) α) ≤ 1 by omega)
  have h₀ : d.basisAt 0 (h.x j) :=
    d.simple hn (Row.mem.mp he) (fun _ hx => hl.le (Row.mem.mpr hx))
  apply d.two_axis hj.live hj.width (show (0 : Axis) ≠ 1 by decide) h₀
  have ht : h.x j ᵥ* d.S z = (d.values z 1 * α) • h.x j := by
    rw [d.pair_scale hp,Row.mem.mp he,smul_smul]
  apply d.simple hn ht
  intro x hx
  change x ᵥ* d.S z = _ at hx
  rw [d.pair_scale hp,← smul_smul] at hx
  exact hl.le (Row.mem.mpr (smul_right_injective _ hp.second hx))

theorem pair_other (hp : d.PairCase i z) (hj : h.Heavy j) (hn : j ∉ h.group i) :
    ∃ α, h.x j ∈ Row.eig (d.P z) α := by
  obtain ⟨y,he,hr⟩ := h.screen_pivot hp.pivot hj hn
  have ht : h.x j ᵥ* d.S z = (y ⬝ᵥ d.r 1) • h.x j :=
    h.screen_eigen hp.pivot ⟨hj.live.1,hn⟩ he hr _
  rw [d.pair_scale hp] at ht
  refine ⟨(d.values z 1)⁻¹ * (y ⬝ᵥ d.r 1),Row.mem.mpr ?_⟩
  rw [←smul_smul,←ht,inv_smul_smul₀ hp.second]

theorem pair_shared (hp : d.PairCase i z) (hj : h.Heavy j)
    (hx : h.x i ∈ Row.eig (d.P z) α) (hy : h.x j ∈ Row.eig (d.P z) β) : α = β := by
  by_contra hn
  have := d.pair_multi hp (h.heavy hp.pivot.center) hx
  have := d.pair_multi hp hj hy
  have := Row.bound (d.P z) hn
  omega

theorem third_row (z : V F₃) :
    d.M₀ z 2 1 = -(d.values z 2 • 1) - d.H z := by
  have he := d.total z 2
  rw [d.diag] at he
  exact eq_sub_of_add_eq' (eq_neg_of_add_eq_zero_left he)

theorem row_zero (hi : i ∈ h.dark) (z : V F₃) (m : Axis) :
    d.coeffs i 0 • (h.x i ᵥ* d.M₀ z 0 m) +
    d.coeffs i 1 • (h.x i ᵥ* d.M₀ z 1 m) +
    d.coeffs i 2 • (h.x i ᵥ* d.M₀ z 2 m) = 0 := by
  have he := d.dark_zero hi z (d.q m)
  rw [d.tile_linear,vecMul_add,vecMul_add,vecMul_smul,vecMul_smul,vecMul_smul] at he
  exact he

theorem dark_top (hi : i ∈ h.dark) (z : V F₃) :
    d.coeffs i 0 • (d.values z 0 • h.x i) +
    d.coeffs i 1 • (h.x i ᵥ* d.S z) +
    d.coeffs i 2 • (h.x i ᵥ* d.H z) = 0 := by
  have he := d.row_zero hi z 0
  rw [d.row_diag] at he
  exact he

theorem dark_bottom (hi : i ∈ h.dark) (z : V F₃) :
    d.coeffs i 0 • (h.x i ᵥ* d.P z) +
    d.coeffs i 1 • (d.values z 1 • h.x i) +
    d.coeffs i 2 • (-(d.values z 2 • h.x i) - h.x i ᵥ* d.H z) = 0 := by
  have he := d.row_zero hi z 1
  rw [d.row_diag,d.third_row,vecMul_sub,vecMul_neg,vecMul_smul,vecMul_one] at he
  exact he

theorem coeff_not_pair (hi : i ∈ h.dark) (hn : d.coeffs i 0 = 0) : d.coeffs i 1 ≠ 0 := by
  intro hh
  have he := d.leg_linear i
  rw [d.linear_full,hn,hh,zero_smul,zero_smul,zero_add,zero_add] at he
  exact d.leg_basis hi 2 (mem_span_singleton.mpr ⟨_,he⟩)

theorem pair_coeff (hp : d.PairCase i z) (hj : j ∈ h.dark)
    (hn : h.x j ∉ Row.eig (d.P z) (-1)) :
    d.coeffs j 0 + d.coeffs j 1 * d.values z 1 = 0 := by
  have he := d.dark_top hj z
  rw [d.pivot_value hp.pivot,one_smul,d.pair_scale hp] at he
  have ht := congrArg (Row.plus (d.P z)) he
  rw [Row.plus_add,Row.plus_add,Row.plus_smul,Row.plus_smul,Row.plus_smul,
    Row.plus_smul,Row.plus_right (d.pair_square hp),
    Row.plus_zero.mpr (d.pair_negative hp _),smul_zero,add_zero,smul_smul,←add_smul] at ht
  have hh : Row.plus (d.P z) 0 = 0 := by rw [Row.plus,zero_vecMul,add_zero]
  rw [hh] at ht
  exact (smul_eq_zero.mp ht).resolve_right (fun hs => hn (Row.plus_zero.mp hs))

theorem pair_lead (hp : d.PairCase i z) (hj : j ∈ h.dark)
    (hn : h.x j ∉ Row.eig (d.P z) (-1)) : d.coeffs j 0 ≠ 0 := by
  intro ht
  have he := d.pair_coeff hp hj hn
  rw [ht,zero_add] at he
  exact mul_ne_zero (d.coeff_not_pair hj ht) hp.second he

theorem pair_dark (hp : d.PairCase i z) :
    ∃ j ∈ h.dark, h.x j ∈ Row.eig (d.P z) (-1) := by
  by_contra! hh
  let t : V F₃ := ![1,d.values z 1,0]
  have he : t = 0 := by
    refine d.coeff_total fun j hj => ?_
    rw [dotProduct,Fin.sum_univ_three]
    change d.coeffs j 0 * 1 + d.coeffs j 1 * d.values z 1 + d.coeffs j 2 * 0 = 0
    rw [mul_one,mul_zero,add_zero]
    exact d.pair_coeff hp hj (hh _ hj)
  exact one_ne_zero (show (1 : F₃) = 0 from congrFun he 0)

abbrev slope (j : I) := (d.coeffs j 0)⁻¹ * d.coeffs j 2
abbrev difference (z : V F₃) := d.P (d.coord 2) - (d.values z 1)⁻¹ • d.S (d.coord 2)

theorem slope_coeff (hp : d.PairCase i z) (hj : j ∈ h.dark)
    (hn : h.x j ∉ Row.eig (d.P z) (-1)) :
    d.coeffs j 1 = -(d.coeffs j 0 * (d.values z 1)⁻¹) := by
  apply mul_right_cancel₀ hp.second
  rw [neg_mul,mul_assoc,inv_mul_cancel₀ hp.second,mul_one]
  exact eq_neg_of_add_eq_zero_right (d.pair_coeff hp hj hn)

theorem slope_eq (hp : d.PairCase i z) (hj : j ∈ h.dark)
    (hn : h.x j ∉ Row.eig (d.P z) (-1)) :
    h.x j ᵥ* d.difference z = d.slope j • h.x j := by
  have ht := d.dark_top hj (d.coord 2)
  have hb := d.dark_bottom hj (d.coord 2)
  have hv : d.values (d.coord 2) = ![0,0,1] := by
    rw [d.values_coord]
    funext m
    fin_cases m <;> rfl
  rw [hv,show (![0,0,1] : V F₃) 0 = 0 from rfl,zero_smul,smul_zero,zero_add] at ht
  rw [hv,show (![0,0,1] : V F₃) 1 = 0 from rfl,show (![0,0,1] : V F₃) 2 = 1 from rfl,
    zero_smul,smul_zero,add_zero,one_smul,smul_sub,smul_neg] at hb
  apply smul_right_injective _ (d.pair_lead hp hj hn)
  change d.coeffs j 0 • (_ ᵥ* _) = _ • _
  rw [difference,vecMul_sub,vecMul_smul,smul_sub,smul_smul,slope,smul_smul,
    ← mul_assoc,mul_inv_cancel₀ (d.pair_lead hp hj hn),one_mul]
  rw [d.slope_coeff hp hj hn,neg_smul] at ht
  linear_combination (norm := abel) hb + ht

theorem slope_project (hp : d.PairCase i z) (hj : j ∈ h.dark)
    (hn : h.x j ∉ Row.eig (d.P z) (-1)) :
    Row.minus (d.P z) (h.x j) ᵥ* d.difference z =
    d.slope j • Row.minus (d.P z) (h.x j) := by
  have he : d.P z * d.difference z = d.difference z * d.P z := by
    rw [difference,mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,d.pair_P_comm z,
      d.pair_S_comm hp]
  rw [←Row.minus_comm he,d.slope_eq hp hj hn,Row.minus_smul]

theorem slope_vector (hp : d.PairCase i z) (hj : j ∈ h.dark)
    (hn : h.x j ∉ Row.eig (d.P z) (-1)) :
    d.coeffs j = d.coeffs j 0 • ![1,-(d.values z 1)⁻¹,d.slope j] := by
  funext m
  rw [Pi.smul_apply,smul_eq_mul]
  fin_cases m
  · exact (mul_one _).symm
  · exact (d.slope_coeff hp hj hn).trans (mul_neg _ _).symm
  change d.coeffs j 2 = d.coeffs j 0 * d.slope j
  rw [slope,←mul_assoc,mul_inv_cancel₀ (d.pair_lead hp hj hn),one_mul]

theorem slope_unique (hp : d.PairCase i z) (hj : j ∈ h.dark) (hk : k ∈ h.dark)
    (hn : h.x j ∉ Row.eig (d.P z) (-1)) (ho : h.x k ∉ Row.eig (d.P z) (-1))
    (he : d.slope j = d.slope k) : j = k := by
  apply d.coeff_injective_dark hj hk
  apply mem_span_singleton.mpr
  refine ⟨d.coeffs j 0 * (d.coeffs k 0)⁻¹,?_⟩
  have hh := d.slope_vector hp hj hn
  rw [he] at hh
  conv_lhs => rhs;rw [d.slope_vector hp hk ho]
  rw [←smul_smul,inv_smul_smul₀ (d.pair_lead hp hk ho)]
  exact hh.symm

theorem projected_unique (hp : d.PairCase i z) (hj : j ∈ h.dark) (hk : k ∈ h.dark)
    (hn : h.x j ∉ Row.eig (d.P z) (-1)) (ho : h.x k ∉ Row.eig (d.P z) (-1))
    (ha : h.x j ∉ Row.eig (d.P z) 1) (hb : h.x k ∉ Row.eig (d.P z) 1)
    (hr : finrank F₃ (Row.eig (d.P z) (-1)) ≤ 1) : j = k := by
  have hz : Row.minus (d.P z) (h.x j) ≠ 0 := fun hh => ha (Row.minus_zero.mp hh)
  have hw : Row.minus (d.P z) (h.x k) ≠ 0 := fun hh => hb (Row.minus_zero.mp hh)
  have he := line_of_mem (Row.minus_mem (d.pair_square hp) (h.x j)) hz hr
  have hv := he.le (Row.minus_mem (d.pair_square hp) (h.x k))
  exact d.slope_unique hp hj hk hn ho
    (Row.eigen_unique hw (Row.fixed (d.slope_project hp hj hn) hv) (d.slope_project hp hk ho))

end Frame

namespace Board

variable {I : Type} [Fintype I] (h : Board I) {i j k l : I} {m n o : Axis}
    {X Y Z D E : M F₃} {x y z u v w q r : V F₃} {α β γ : F₃} {t g e f : Set I}
    {L R Q : Lines F₃} {S T : Family F₃}

theorem light_away (hi : i ∈ h.light) (hj : j ∈ h.light) (hn : j ∉ h.group i)
    (hx : h.x i ∈ L) (hy : h.x j ∈ L) (hl : finrank F₃ L ≤ 2)
    (hk : k ∈ h.dark) : h.x k ∉ L := by
  obtain ⟨q,hq⟩ := h.has_plane
  have he : h.sector i j ≤ L :=
    sup_le ((span_singleton_le_iff_mem _ _).mpr hx) ((span_singleton_le_iff_mem _ _).mpr hy)
  have ht := eq_of_le_of_finrank_le he (hl.trans (h.sector_dim hi.1 ⟨hj.1,hn⟩).ge)
  intro hh
  obtain ⟨a,b,ha⟩ := h.span_two.mp (ht.ge hh)
  apply h.dark_axis hq hk
  rw [ha,add_dotProduct,smul_dotProduct,smul_dotProduct,h.light_axis hq hi,
    h.light_axis hq hj,smul_zero,smul_zero,add_zero]

theorem dark_four (he : ∀ i ∈ h.dark, ∀ j ∈ h.dark, i ≠ j → h.x i ∈ L → h.x j ∈ L → False)
    (hf : ∀ i ∈ h.dark, ∀ j ∈ h.dark, i ≠ j → h.x i ∉ L → h.x j ∉ L → False) : False := by
  obtain ⟨q,hq⟩ := h.has_plane
  obtain ⟨i,j,k,hij,hik,hjk,hh⟩ := Set.ncard_eq_three.mp (h.dark_size hq)
  have hi : i ∈ h.dark := hh.ge (Or.inl rfl)
  have hj : j ∈ h.dark := hh.ge (Or.inr (Or.inl rfl))
  have hk : k ∈ h.dark := hh.ge (Or.inr (Or.inr rfl))
  by_cases ha : h.x i ∈ L
  · exact hf j hj k hk hjk (he i hi j hj hij ha) (he i hi k hk hik ha)
  exact he j hj k hk hjk (by by_contra hb;exact hf i hi j hj hij ha hb)
    (by by_contra hc;exact hf i hi k hk hik ha hc)

end Board

namespace Frame

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}

theorem pair_not_negative (hp : d.PairCase i z) (hj : h.Heavy j) (hn : j ∉ h.group i)
    (hx : h.x i ∈ Row.eig (d.P z) (-1)) (hy : h.x j ∈ Row.eig (d.P z) (-1)) : False := by
  obtain ⟨k,hk,hk'⟩ := d.pair_dark hp
  have he : finrank F₃ (Row.eig (d.P z) (-1)) ≤ 2 :=
    Row.proper (by rw [neg_one_smul];exact d.pair_positive hp)
  exact h.light_away hp.pivot.center.live hj.live hn hx hy he hk hk'

theorem pair_not_positive (hp : d.PairCase i z) (hj : h.Heavy j) (hn : j ∉ h.group i)
    (hx : h.x i ∈ Row.eig (d.P z) 1) (hy : h.x j ∈ Row.eig (d.P z) 1) : False := by
  have he : finrank F₃ (Row.eig (d.P z) 1) ≤ 2 :=
    Row.proper (by rw [one_smul];exact d.pair_nontrivial hp)
  have hh : finrank F₃ (Row.eig (d.P z) (-1)) ≤ 1 := by
    have := Row.bound (d.P z) (show (1 : F₃) ≠ -1 by decide)
    have := d.pair_multi hp hj hy
    omega
  have hu : ∀ k ∈ h.dark, h.x k ∉ Row.eig (d.P z) 1 :=
    fun _ hk => h.light_away hp.pivot.center.live hj.live hn hx hy he hk
  apply h.dark_four (L := Row.eig (d.P z) (-1))
  · intro k hk l hl hkl ha hb
    exact (d.dark_apart hk hl hkl).2 ((line_of_mem ha (h.x_ne hk.1) hh).le hb)
  intro k hk l hl hkl ha hb
  exact hkl (d.projected_unique hp hk hl ha hb (hu _ hk) (hu _ hl) hh)

theorem pair_mixed (hp : d.PairCase i z) (hj : h.Heavy j) (hn : j ∉ h.group i) (a : F₃) :
    h.x i ∉ Row.eig (d.P z) a := by
  intro hx
  obtain ⟨b,hy⟩ := d.pair_other hp hj hn
  have he := d.pair_shared hp hj hx hy
  subst b
  rcases Row.sign (d.pair_square hp) (h.x_ne hp.pivot.center.live.1) (Row.mem.mp hx) with ha|ha
  · subst a
    exact d.pair_not_positive hp hj hn hx hy
  subst a
  exact d.pair_not_negative hp hj hn hx hy

structure Graph (i : I) (z y w v : V F₃) : Prop where
  first : h.x i ᵥ* d.P w - d.values w 0 • (h.x i ᵥ* d.P z) = (y ⬝ᵥ d.r 0) • v
  second : d.values w 1 • h.x i - h.x i ᵥ* d.S w ᵥ* d.P z = (y ⬝ᵥ d.r 1) • v
  third : -(d.values w 2 • h.x i) - Row.plus (d.P z) (h.x i ᵥ* d.H w) =
    (y ⬝ᵥ d.r 2) • v

theorem graph (hp : d.pivot i z 0) (he : h.Screen i y) (w : V F₃) :
    ∃ v, d.Graph i z y w v := by
  obtain ⟨v,hv⟩ := h.window_ratio hp he.nz he.cut w (d.q 1)
  have ht : ∀ n, h.x i ᵥ* d.M₀ w n 1 - h.x i ᵥ* d.M₀ w n 0 ᵥ* d.P z =
      (y ⬝ᵥ d.r n) • v := fun n => hv (d.r n)
  refine ⟨v,?_,?_,?_⟩
  · have hh := ht 0
    rw [d.row_diag,smul_vecMul] at hh
    exact hh
  · have hh := ht 1
    rw [d.row_diag] at hh
    exact hh
  have hh := ht 2
  rw [d.third_row,vecMul_sub,vecMul_neg,vecMul_smul,vecMul_one,sub_sub] at hh
  exact hh

abbrev X₀ (i : I) (z : V F₃) := Row.minus (d.P z) (h.x i)
abbrev X₁ (i : I) (z : V F₃) := Row.plus (d.P z) (h.x i)

theorem graph_tail (hp : d.PairCase i z) (hg : d.Graph i z y w v) :
    -(d.values w 2 • d.X₀ i z) = (y ⬝ᵥ d.r 2) • Row.minus (d.P z) v := by
  have ht := congrArg (Row.minus (d.P z)) hg.third
  rw [←neg_one_smul F₃,Row.minus_sub,Row.minus_smul,Row.minus_smul,
    Row.minus_zero.mpr (Row.plus_mem (d.pair_square hp) _),sub_zero,Row.minus_smul,
    neg_one_smul] at ht
  exact ht

theorem projected_P (hp : d.PairCase i z) (hg : d.Graph i z y w v) :
    d.X₀ i z ᵥ* d.P w + d.values w 0 • d.X₀ i z =
      (y ⬝ᵥ d.r 0) • Row.minus (d.P z) v := by
  have ht := congrArg (Row.minus (d.P z)) hg.first
  rw [Row.minus_sub,Row.minus_comm (d.pair_P_comm z w),Row.minus_smul,
    Row.minus_right (d.pair_square hp),smul_neg,sub_neg_eq_add,Row.minus_smul] at ht
  exact ht

theorem projected_S (hp : d.PairCase i z) (hg : d.Graph i z y w v) :
    d.X₀ i z ᵥ* d.S w + d.values w 1 • d.X₀ i z =
      (y ⬝ᵥ d.r 1) • Row.minus (d.P z) v := by
  have ht := congrArg (Row.minus (d.P z)) hg.second
  rw [Row.minus_sub,Row.minus_smul,Row.minus_right (d.pair_square hp),
    Row.minus_comm (d.pair_S_comm hp w),sub_neg_eq_add,add_comm,Row.minus_smul] at ht
  exact ht

theorem screen_tail (hp : d.PairCase i z) (he : h.Screen i y) (hx : d.X₀ i z ≠ 0) :
    y ⬝ᵥ d.r 2 ≠ 0 := by
  intro hn
  obtain ⟨v,hv⟩ := d.graph hp.pivot he (d.coord 2)
  have ht := d.graph_tail hp hv
  rw [d.values_coord,Pi.single_eq_same,one_smul,hn,zero_smul,neg_eq_zero] at ht
  exact hx ht

theorem screen_first (hp : d.PairCase i z) (he : h.Screen i y)
    (hx : ∀ a, h.x i ∉ Row.eig (d.P z) a) : y ⬝ᵥ d.r 0 ≠ 0 := by
  intro hn
  have hb := d.axis_basis hp.pivot ((h.on_screen he).mpr hn)
  obtain ⟨a,ha⟩ := d.basis_eigen hb (h.x_ne hp.pivot.center.live.1) z (d.q 1)
  exact hx a (Row.mem.mpr ha)

theorem screen_second (hp : d.PairCase i z) (he : h.Screen i y)
    (hx : ∀ a, h.x i ∉ Row.eig (d.P z) a) : y ⬝ᵥ d.r 1 ≠ 0 := by
  intro hn
  have hb := d.axis_basis (d.normalize hp.pivot.toSeed hp.second) ((h.on_screen he).mpr hn)
  obtain ⟨a,ha⟩ := d.basis_eigen hb (h.x_ne hp.pivot.center.live.1) z (d.q 0)
  change h.x i ᵥ* d.S z = _ at ha
  rw [d.pair_scale hp] at ha
  apply hx ((d.values z 1)⁻¹ * a)
  rw [Row.mem,←smul_smul,←ha,inv_smul_smul₀ hp.second]

def entire (y : V F₃) := ∀ n, y ⬝ᵥ d.r n ≠ 0

theorem pair_minus_ne (hp : d.PairCase i z) (hj : h.Heavy j) (hn : j ∉ h.group i) :
    d.X₀ i z ≠ 0 :=
  fun hx => d.pair_mixed hp hj hn 1 (Row.minus_zero.mp hx)

theorem pair_entire (hp : d.PairCase i z) (hj : h.Heavy j) (hn : j ∉ h.group i)
    (he : h.Screen i y) : d.entire y := by
  intro n
  fin_cases n
  · exact d.screen_first hp he (d.pair_mixed hp hj hn)
  · exact d.screen_second hp he (d.pair_mixed hp hj hn)
  exact d.screen_tail hp he (d.pair_minus_ne hp hj hn)

theorem projected_graph (hp : d.PairCase i z) (he : h.Screen i y) (hy : y ⬝ᵥ d.r 2 = 1)
    (w : V F₃) :
    d.X₀ i z ᵥ* d.P w = (-d.values w 0 - (y ⬝ᵥ d.r 0) * d.values w 2) • d.X₀ i z ∧
    d.X₀ i z ᵥ* d.S w = (-d.values w 1 - (y ⬝ᵥ d.r 1) * d.values w 2) • d.X₀ i z := by
  obtain ⟨v,hv⟩ := d.graph hp.pivot he w
  have ht := d.graph_tail hp hv
  rw [hy,one_smul] at ht
  have hm := d.projected_P hp hv
  have hn := d.projected_S hp hv
  rw [←ht,smul_neg,smul_smul] at hm hn
  constructor
  · rw [sub_smul,neg_smul]
    linear_combination (norm := abel) hm
  rw [sub_smul,neg_smul]
  linear_combination (norm := abel) hn

theorem entire_graph (hp : d.PairCase i z) (hx : d.X₀ i z ≠ 0) :
    ∃ y, h.Screen i y ∧ y ⬝ᵥ d.r 2 = 1 := by
  obtain ⟨y,he⟩ := h.screen (h.heavy hp.pivot.center)
  exact h.screen_scale he (d.screen_tail hp he hx)

end Frame

end

end Lemmata.MatmulRank23.Ternary.Cp
