module

public import Lemmata.MatmulRank23.Ternary.PencilTen2

/-!
# Ten positions for a ruling pencil (3 of 3)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z : M F₃}
    {S T H : Family F₃} {P Q L : Lines F₃} {p x z q y r : V F₃}
    {s t w u v D E F G : Set I} {i j k l e : I}

namespace Oc.Scene

open FiveOuter FyArray

variable {γ η ξ m n f g u' p' y' : V F₃} {W A B C : M F₃}
    {ρ σ τ : Set (Lines F₃)} {R R' Q' L' O : Lines F₃}
variable (h : Scene a b c t P Q q γ)

theorem no_many (hs : ∀ R ∈ ρ, h.small R) : ρ.ncard ≤ 2 := by
  by_contra! hh
  obtain ⟨R,R',L,hR,hR',hL,h₁,h₂,h₃⟩ := (Set.two_lt_ncard_iff (Set.toFinite ρ)).mp hh
  obtain ⟨G,hg,y,p,hg'⟩ := hs _ hR
  obtain ⟨D,hd,y',p',hd'⟩ := hs _ hR'
  obtain ⟨E,he,ξ,η,he'⟩ := hs _ hL
  exact hg'.no_three hd' he' ((h.grid.g_disj h₁).mono hg hd)
    ((h.grid.g_disj h₂).mono hg he) ((h.grid.g_disj h₃).mono hd he)

theorem sizes (hR : R ∈ h.grid.points) (hp : h.grid.p R = h.grid.a R) :
    h.grid.a R = 1 ∧ 3 ≤ h.grid.m R ∧ h.grid.m R ≤ 4 := by
  have hp' := h.grid.p_t R
  have : h.grid.p R + 3 ≤ h.grid.r := (h.chart.sub_bound hR).2.2.2
  have : h.grid.r = 4 := h.chart.four
  have : 1 ≤ h.grid.a R ∧ h.grid.m R ≤ 4 ∧
      (1 ≤ h.grid.t R → h.grid.t R + 2 ≤ h.grid.m R) := by
    obtain ⟨hu,hv,_,hw,_⟩ := h.chart.point_bounds hR
    exact ⟨hu,hv,hw⟩
  omega

theorem pair_not_four (hk : h.grid.k = 4) (hR : R ∈ h.grid.points)
    (hl : L ∈ h.grid.points) (hne : R ≠ L) (hm : h.grid.m R = 4) (hm' : h.grid.m L = 4) : False := by
  have hh : h.grid.k ≤ h.grid.r := hk.le.trans h.chart.four.ge
  have hu := (h.sizes hR (h.grid.minimal hh R).1).1
  have hv := (h.sizes hl (h.grid.minimal hh L).1).1
  have he : finrank F₃ (R ⊔ L : Lines F₃) = 2 := by
    have := dim_join R L
    have := finrank_lt_finrank_of_lt (show R < R ⊔ L from
      lt_of_le_not_ge le_sup_left (fun hm => hne (Submodule.eq_of_le_of_finrank_eq
        (le_sup_right.trans hm) ((h.grid.point_dim hl).trans (h.grid.point_dim hR).symm)).symm))
    have := h.grid.point_dim hR;have := h.grid.point_dim hl;omega
  let G := h.grid.g R ∪ h.grid.g L
  have hG : G ⊆ h.grid.band (R ⊔ L) := by
    rintro i (hi|hi)
    · exact ⟨hi.1,mem_sup_left (h.grid.g_le hi)⟩
    exact ⟨hi.1,mem_sup_right (h.grid.g_le hi)⟩
  have hn : G.ncard = 8 := by
    rw [show G = h.grid.g R ∪ h.grid.g L from rfl,Set.ncard_union_eq (h.grid.g_disj hne),← FyArray.m,← FyArray.m,hm,hm']
  have hd : h.grid.d G ≤ 2 := by
    have := h.grid.dadd (h.grid.g R) (h.grid.g L)
    rw [h.grid.g_rank,h.grid.g_rank,hu,hv] at this
    exact this
  have ht := (h.chart.band_short he hG).2.1
  have hl : G.ncard + 9 + h.grid.k ≤ fyDim b tᶜ G + h.grid.d G + tᶜ.ncard :=
    (h.chart.costs (hG.trans (h.grid.band_in _))).2.1
  have := h.complement
  omega

theorem five : h.grid.k = 5 := by
  have hu : h.grid.r ≤ h.grid.k ∧ h.grid.k ≤ 5 := h.chart.range
  have he : h.grid.r = 4 := h.chart.four
  by_contra hn
  have hk : h.grid.k = 4 := by omega
  have hh : h.grid.k ≤ h.grid.r := by omega
  have hv := h.grid.k_exact (fun R _ => (h.grid.minimal hh R).2)
  have he' := total_eq (ρ := h.grid.points) (f := h.grid.a) (g' := fun _ => 1)
    (fun R hR => (h.sizes hR (h.grid.minimal hh R).1).1)
  rw [he',total_const,mul_one] at hv
  let ρ := {R ∈ h.grid.points | h.grid.m R = 4}
  have hs : ρ.ncard ≤ 1 := (Set.ncard_le_one (Set.toFinite ρ)).mpr fun R hR L hl =>
    by_contra fun hm => h.pair_not_four hk hR.1 hl.1 hm hR.2 hl.2
  have ht : (h.grid.points \ ρ).ncard ≤ 2 := by
    apply h.no_many
    intro R hR
    have hp := (h.grid.minimal hh R).1
    have := h.sizes hR.1 hp
    have hm : h.grid.m R ≠ 4 := fun he => hR.2 ⟨hR.1,he⟩
    obtain ⟨y,p,hg⟩ := h.small_at_three hR.1 (by omega) (by omega)
    exact ⟨_,Set.Subset.rfl,y,p,hg⟩
  rw [Set.ncard_sdiff (show ρ ⊆ h.grid.points from fun _ hi => hi.1)] at ht
  omega

theorem exact_depth (R : Lines F₃) : h.depth R + h.grid.a R = h.grid.m R := by
  have hh := h.chart.cost_five h.five (h.grid.g_in R)
  rw [h.grid.g_rank] at hh
  exact hh

theorem over : h.grid.k ≤ h.grid.r + 1 := by rw [h.five];exact Nat.succ_le_succ h.chart.four.ge

theorem dependent_point : ∃ R, h.grid.t R < h.grid.a R := h.chart.not_direct h.five

theorem same_private (R : Lines F₃) : h.grid.t R = h.grid.p R := by
  obtain ⟨R',hr⟩ := h.dependent_point
  exact h.grid.one_drops h.over hr _

theorem not_alone (hR : R ∈ h.grid.points) : h.grid.p R < h.grid.a R := by
  refine lt_of_le_of_ne ((h.grid.p_t _).trans (h.grid.t_a _)) fun he => ?_
  have := h.sizes hR he
  have : h.depth R ≤ 2 := (h.chart.sub_bound hR).2.2.1
  have := h.exact_depth R
  have := h.at_five h.five hR (by omega) (by omega)
  omega

theorem local_sizes (hR : R ∈ h.grid.points) :
    h.grid.a R = 1 + h.grid.p R ∧ h.grid.p R ≤ 1 ∧ h.depth R ≤ 2 := by
  have := h.grid.overlap R;have := h.grid.o_bound R
  have := h.five;have : h.grid.r = 4 := h.chart.four
  have := h.not_alone hR
  have hm : h.grid.a R ≤ 2 := (h.chart.sub_bound hR).2.1
  exact ⟨by omega,by omega,(h.chart.sub_bound hR).2.2.1⟩

theorem line_of_points : ∃ L : Lines F₃, finrank F₃ L = 2 ∧ h.grid.points ⊆ lanes L := by
  obtain ⟨R,hR⟩ := h.dependent_point
  obtain ⟨L,hl,_,_,hoff⟩ := h.grid.codim_one h.over hR
  exact ⟨L,hl,fun _ hS => ⟨h.grid.point_dim hS,by_contra fun hn =>
    (h.not_alone hS).ne (hoff _ hn)⟩⟩

theorem num_points : h.grid.points.ncard ≤ 4 := by
  obtain ⟨L,hl,hS⟩ := h.line_of_points
  exact (Set.ncard_mono hS).trans (FyArray.four hl).le

abbrev activeSet := h.grid.marks h.grid.points

theorem atom_decomp (hz : z ≠ 0) (hL : h.grid.points ⊆ lanes (normal (F₃ ∙ z))) :
    seen a (dy γ z) = h.grid.off ∧ h.grid.off.ncard = 3 := by
  have hs : seen a (dy γ z) ⊆ h.grid.off := by
    intro i hi
    have hu := h.support.le (seen_active a (dy_cols h.chart.basis z) hi)
    refine ⟨hu,fun hn => ?_⟩
    have hl := (h.grid.marks_here _).le (h.grid.marks_le hL hn)
    exact (h.chart.tests z i).mp hi (normal_mem.mp hl.2 _ (mem_span_singleton_self _))
  have hd := h.formula.initial _ (dy_rank h.chart.basis0 hz)
  have he : h.grid.off.ncard ≤ 3 := h.chart.population.2
  exact ⟨Set.eq_of_subset_of_ncard_le hs (he.trans hd),le_antisymm he (hd.trans (Set.ncard_mono hs))⟩

theorem off_size : h.grid.off.ncard = 3 := by
  obtain ⟨L,hl,hS⟩ := h.line_of_points
  obtain ⟨z,hz,hz'⟩ := line_shape (normal_line hl)
  exact (h.atom_decomp hz (by rw [← hz',normal_normal];exact hS)).2

theorem sum_size : total h.grid.points h.grid.m = 11 := by
  have hh := h.grid.population;rw [h.off_size,show h.grid.s.ncard = 14 from h.complement] at hh
  omega

theorem active_rank : width b h.activeSet = 6 := by
  have hh := h.chart.cost_five h.five (show h.grid.off ⊆ tᶜ from Set.sdiff_subset)
  rw [h.grid.d_off,h.off_size] at hh
  have hu := dim_perp_hull b (tᶜ \ h.grid.off)
  have ht : tᶜ \ h.grid.off = h.activeSet :=
    Set.sdiff_sdiff_cancel_left (h.grid.marks_in _)
  rw [ht] at hu
  unfold fyDim focus at hh
  rw [ht] at hh;omega

theorem solo_plane (hi : i ∈ t) (hb : b i = dy q r) :
    byRows (F₃ ∙ r) ≤ hull b h.activeSet ⊔ F₃ ∙ b i := by
  obtain ⟨A,hA,hA'⟩ := h.isolated hi
  rw [(h.in_single hi).mp (by rw [hb];exact dy_cols h.base _)] at hA
  obtain ⟨X,hx,hx'⟩ := h.scope.ge hi
  have he : F₃ ∙ q = Q := Submodule.eq_of_le_of_finrank_eq
    ((span_singleton_le_iff_mem _ _).mpr h.base) ((finrank_span_singleton h.base0).trans h.line.symm)
  rw [← he,ray_rectangle _ h.base0] at hx
  obtain ⟨p,hp,rfl⟩ := Submodule.mem_map.mp hx
  change i ∈ seen c (dy q p) at hx'
  refine rows_ray.mpr fun y => ?_
  have hs : seen c (dy y p) ∩ seen a A ⊆ h.activeSet ∪ {i} := by
    intro j hj
    by_cases hm : j ∈ t
    · exact .inr (on_isol hA hm hj.2)
    refine .inl (by_contra fun hn => ?_)
    have hv := h.grid.b_off
    rw [h.measure,read_zero] at hv
    exact hv (show j ∈ h.grid.off from ⟨hm,hn⟩) ⟨_,dy_rows hp y,hj.1⟩
  have hh := hull_mono b hs (h.formula.cycle.cycle.inter_product (Set.Subset.refl _) (.refl _))
  rw [hull_union_eq,one_hull,dy,vecMulVec_mul,h.singleton_eval hi h.base h.base0 hb hp hA,
    vecMulVec_smul] at hh
  exact (smul_mem_iff _ (mul_ne_zero hx' hA')).mp hh

theorem outer_span (hz : z ≠ 0) (hL : h.grid.points ⊆ lanes (normal (F₃ ∙ z))) :
    byRows (F₃ ∙ z) ≤ hull b h.grid.off := by
  have hh := (h.formula.gives (h.atom_decomp hz hL).1.le).right_space
  rw [rPart_dy h.chart.basis0] at hh
  exact hh

theorem no_cover (hz : z ≠ 0) (hL : h.grid.points ⊆ lanes (normal (F₃ ∙ z)))
    (link : Link a b c t P Q q i j r x) : z ∉ F₃ ∙ r ⊔ F₃ ∙ x := by
  intro hn
  let W := (hull b h.activeSet ⊔ (F₃ ∙ b i ⊔ F₃ ∙ b j) : Family F₃)
  have he : hull b h.grid.off = byRows (F₃ ∙ z) :=
    (Submodule.eq_of_le_of_finrank_le (h.outer_span hz hL)
      (by rw [rows_dim,finrank_span_singleton hz,← width];exact (width_le _ _).trans h.off_size.le)).symm
  have hu : hull b h.grid.off ≤ W := by
    rw [he]
    have hl : byRows (F₃ ∙ r ⊔ F₃ ∙ x) ≤ W := by
      rw [rows_sup]
      exact sup_le ((h.solo_plane link.left link.first).trans (sup_le_sup_left le_sup_left _))
        ((h.solo_plane link.right link.second).trans (sup_le_sup_left le_sup_right _))
    exact fun _ hh => hl (rPart_le.mp ((rPart_le.mpr hh).trans
      ((span_singleton_le_iff_mem _ _).mpr hn)))
  have ht : h.grid.off ∪ h.activeSet = tᶜ := Set.sdiff_union_of_subset (h.grid.marks_in _)
  have hh : hull b tᶜ ≤ W := by
    rw [← ht,hull_union_eq];exact sup_le hu le_sup_left
  have hm := (finrank_mono hh).trans (dim_join _ _)
  rw [← width,h.chart.full,← width,h.active_rank] at hm
  have hh := dim_join (F₃ ∙ b i) (F₃ ∙ b j)
  rw [finrank_span_singleton (h.formula.cycle.live22 h.count _),
    finrank_span_singleton (h.formula.cycle.live22 h.count _)] at hh
  omega

end Oc.Scene

namespace Oc

variable {g d f g' w' : Set I} {R Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}

theorem transverse_vector (hR : finrank F₃ R = 1) (hz : z ∈ R) (hz0 : z ≠ 0) :
    r ∈ normal R ↔ z ⬝ᵥ r = 0 := by
  refine ⟨fun hm => (dotProduct_comm _ _).trans (normal_mem.mp hm _ hz),fun hm =>
    normal_mem.mpr fun y hy => ?_⟩
  have he := Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hz)
    ((finrank_span_singleton hz0).trans hR.symm)
  obtain ⟨α,rfl⟩ := mem_span_singleton.mp (he.ge hy)
  rw [dotProduct_comm,smul_dotProduct,hm,smul_zero]

end Oc

namespace Oc.Scene

open FiveOuter FyArray

variable {γ η ξ m n f g u' p' y' : V F₃} {W A B C : M F₃}
    {ρ σ τ : Set (Lines F₃)} {R R' Q' L' O : Lines F₃}
variable (h : Scene a b c t P Q q γ)

theorem located : ∃ z, z ≠ 0 ∧ h.grid.points ⊆ lanes (normal (F₃ ∙ z)) := by
  obtain ⟨L,hl,hS⟩ := h.line_of_points
  obtain ⟨z,hz,hz'⟩ := line_shape (normal_line hl)
  exact ⟨z,hz,by rw [← hz',normal_normal];exact hS⟩

theorem lit (link : Link a b c t P Q q i j r x) (hR : R ∈ h.grid.points) :
    r ∉ normal R ∨ x ∉ normal R := by
  obtain ⟨z,hz,hL⟩ := h.located
  have he : z ∈ normal R := normal_mem.mpr (fun _ hm =>
    (dotProduct_comm _ _).trans (normal_mem.mp ((hL hR).2 hm) _ (mem_span_singleton_self _)))
  by_contra! hh
  have hn := Submodule.eq_of_le_of_finrank_eq (sup_le ((span_singleton_le_iff_mem _ _).mpr hh.1)
    ((span_singleton_le_iff_mem _ _).mpr hh.2)) (link.apart.dim.trans
      (plane_normal (h.grid.point_dim hR)).symm)
  exact h.no_cover hz hL link (hn.ge he)

theorem one_dark (link : Link a b c t P Q q i j r x) (hu : m ∈ F₃ ∙ r ⊔ F₃ ∙ x) (hm : m ≠ 0) :
    {R ∈ h.grid.points | m ∈ normal R}.ncard ≤ 1 := by
  obtain ⟨L,hl,hL⟩ := h.line_of_points
  refine (Set.ncard_le_one (Set.toFinite _)).mpr fun R hR S hS => ?_
  by_contra hne
  have hd := FyArray.join_dim (h.grid.point_dim hR.1) (h.grid.point_dim hS.1) hne
  have he := Submodule.eq_of_le_of_finrank_eq (sup_le (hL hR.1).2 (hL hS.1).2) (hd.trans hl.symm)
  have he' : R ⊔ S = normal (F₃ ∙ m) := by
    refine Submodule.eq_of_le_of_finrank_eq (sup_le ?_ ?_)
      (hd.trans (plane_normal (finrank_span_singleton hm)).symm)
    · exact fun _ hh => (transverse_vector (finrank_span_singleton hm)
        (mem_span_singleton_self _) hm).mpr (normal_mem.mp hR.2 _ hh)
    exact fun _ hh => (transverse_vector (finrank_span_singleton hm)
      (mem_span_singleton_self _) hm).mpr (normal_mem.mp hS.2 _ hh)
  exact h.no_cover hm (by rw [← he',he];exact hL) link hu

theorem two_dark (link : Link a b c t P Q q i j r x)
    (hs : ρ ⊆ h.grid.points) (ht : ∀ R ∈ ρ, r ∈ normal R ∨ x ∈ normal R) : ρ.ncard ≤ 2 := by
  have hh : ρ ⊆ {R ∈ h.grid.points | r ∈ normal R} ∪ {R ∈ h.grid.points | x ∈ normal R} :=
    fun _ hi => (ht _ hi).imp (fun hr => ⟨hs hi,hr⟩) (fun hx => ⟨hs hi,hx⟩)
  have := (Set.ncard_mono hh).trans (Set.ncard_union_le _ _)
  have := h.one_dark link (mem_sup_left (mem_span_singleton_self _)) link.apart.1
  have := h.one_dark link (mem_sup_right (mem_span_singleton_self _)) link.apart.symm.1
  omega

abbrev full (R : Lines F₃) : Prop := h.grid.m R = 2 * h.grid.a R

theorem pair_capacity (hG : G ⊆ h.activeSet) (ha : h.grid.b G ≤ 1) : G.ncard ≤ 2 := by
  have hh := h.grid.badd G h.grid.off
  rw [h.grid.b_off,add_zero] at hh
  have ht := h.chart.mark_cap (hh.trans ha)
  rw [Set.ncard_union_eq (show Disjoint G h.grid.off from
    Set.disjoint_left.mpr fun _ hi hj => hj.2 (hG hi)),h.off_size] at ht
  omega

theorem restricted_sizes (hR : R ∈ h.grid.points) :
    (h.grid.a R = 1 ∧ h.grid.p R = 0 ∧ 1 ≤ h.grid.m R ∧ h.grid.m R ≤ 2) ∨
    (h.grid.a R = 2 ∧ h.grid.p R = 1 ∧ 3 ≤ h.grid.m R ∧ h.grid.m R ≤ 4) := by
  have := h.local_sizes hR;have := h.exact_depth R
  have h₁ : h.grid.a R = 1 → h.grid.m R ≤ 2 :=
    fun he => h.pair_capacity (h.grid.marks_g hR) he.le
  have h₂ : 1 ≤ h.grid.t R → h.grid.t R + 2 ≤ h.grid.m R := (h.chart.point_bounds hR).2.2.2.1
  rw [h.same_private] at h₂
  omega

theorem at_three (hR : R ∈ h.grid.points) (hm : h.grid.m R = 3) : h.small R := by
  have := h.restricted_sizes hR
  obtain ⟨y,p,hg⟩ := h.small_at_three hR (by omega) hm
  exact ⟨_,Set.Subset.rfl,y,p,hg⟩

theorem full_depth (hR : R ∈ h.grid.points) (hf : h.full R) :
    h.depth R = h.grid.a R ∧ 1 ≤ h.depth R := by
  have := h.exact_depth R;have := h.local_sizes hR
  unfold full at hf;omega

theorem kill (hY : dy z n ∈ h.privatePart R) (hU : dy u' r ∈ hull b G)
    (hg : G ⊆ h.grid.g R') (hne : R ≠ R') (hr : z ⬝ᵥ r ≠ 0) : n ⬝ᵥ u' = 0 := by
  have hh : G ⊆ tᶜ \ h.grid.g R :=
    fun _ hj => ⟨(hg hj).1,Set.disjoint_right.mp (h.grid.g_disj hne) (hg hj)⟩
  have hz := mem_perp.mp hY _ (hull_mono b hh hU)
  rw [dy,dy,vecMulVec_mul,trace_vecMulVec,vecMul_vecMulVec,dotProduct_smul,smul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_right hr

theorem narrow (hR : R ∈ h.grid.points) (hz : z ∈ R) (hz0 : z ≠ 0) (hd : finrank F₃ L = 2)
    (hh : ∀ n : V F₃, dy z n ∈ h.privatePart R → n ∈ normal L) : h.depth R ≤ 1 := by
  have hu : h.privatePart R ≤ rectangle R (normal L) := by
    intro Y hY
    obtain ⟨n,rfl⟩ := h.direction hR hz hz0 hY
    exact dy_rect hz (hh _ hY)
  have := finrank_mono hu
  rwa [line_rect (h.grid.point_dim hR),normal_line hd] at this

end Oc.Scene

namespace Oc

variable {g d f g' w' : Set I} {R Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}

theorem perp_pair (hx : n ⬝ᵥ x = 0) (hy : n ⬝ᵥ y = 0) :
    n ∈ normal (F₃ ∙ x ⊔ F₃ ∙ y) := by
  refine normal_mem.mpr fun w hw => ?_
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp hw
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp hu
  obtain ⟨e,rfl⟩ := mem_span_singleton.mp hv
  rw [dotProduct_add,dotProduct_smul,dotProduct_smul,hx,hy,smul_zero,smul_zero,add_zero]

end Oc

namespace Oc.Scene

open FiveOuter FyArray

section

variable {γ η ξ m n f g u' p' y' : V F₃} {W A B C : M F₃}
    {ρ σ τ : Set (Lines F₃)} {R R' Q' L' O : Lines F₃}
variable (h : Scene a b c t P Q q γ)

theorem full_dark (link : Link a b c t P Q q i j r x) (hR : R ∈ h.grid.points)
    (hf : h.full R) (hs : h.small R') (hne : R ≠ R') :
    r ∈ normal R ∨ x ∈ normal R := by
  obtain ⟨E,he,y,p,hg⟩ := hs
  obtain ⟨u,v,hu,huv,hh⟩ := link.frame hg
  obtain ⟨z,hz,hz0⟩ := nonzero_of_dim (A := R) (h.grid.point_dim hR).ge
  by_contra! hn
  have hr := mt (transverse_vector (h.grid.point_dim hR) hz hz0).mpr hn.1
  have hx := mt (transverse_vector (h.grid.point_dim hR) hz hz0).mpr hn.2
  have hm (n : V F₃) (hY : dy z n ∈ h.privatePart R) : n ∈ normal (Q ⊔ F₃ ∙ y) := by
    rw [← huv]
    exact perp_pair
      (h.kill hY (hh.ge (mem_sup_left (mem_span_singleton_self _))) he hne hr)
      (h.kill hY (hh.ge (mem_sup_right (mem_span_singleton_self _))) he hne hx)
  have hl := h.narrow hR hz hz0 (L := Q ⊔ F₃ ∙ y)
    (by rw [finrank_sup_span_singleton hg.fresh,h.line]) hm
  obtain ⟨hd,hmin⟩ := h.full_depth hR hf
  obtain ⟨Y,hY,hY0⟩ := nonzero_of_dim (A := h.privatePart R) hmin
  obtain ⟨n,rfl⟩ := h.direction hR hz hz0 hY
  have hn : n ≠ 0 := fun he => hY0 (by rw [dy,he];simp)
  have := h.rate hY (normal_mem.mp (hm n hY) _ (mem_sup_left h.base)) hn hr hx link
  omega

theorem away (hR : R ∈ h.grid.points) (hs : h.small R') (hs' : h.small L)
    (hne : R ≠ R') (hne' : R ≠ L) (hne'' : R' ≠ L) : h.depth R ≤ 1 := by
  obtain ⟨E,he,y,p,hg⟩ := hs
  obtain ⟨G,he',y',p',hg'⟩ := hs'
  obtain ⟨i,j,r,x,link⟩ := hg.link
  obtain ⟨u,v,hu,huv,hh⟩ := link.frame hg
  obtain ⟨u',v',hu',huv',hh'⟩ := link.frame hg'
  obtain ⟨z,hz,hz0⟩ := nonzero_of_dim (A := R) (h.grid.point_dim hR).ge
  have hy := hg.distinction hg' ((h.grid.g_disj hne'').mono he he')
  have fresh {w m : V F₃} (hw : w ∈ Q ⊔ F₃ ∙ y') (hw' : dy w m ∈ hull b G)
      (hw0 : w ≠ 0) (hm : m ≠ 0) : w ∉ Q ⊔ F₃ ∙ y := by
    intro hn
    have hq : w ∉ Q := by
      intro hx
      have hh := (Submodule.mem_bot _).mp (hg'.splits.le
        (show dy w m ∈ hull b t ⊓ hull b G from ⟨h.inside_left (dy_cols hx _),hw'⟩))
      have := dy_rank hw0 hm;rw [hh,rank_zero] at this;omega
    have hH : Q ⊔ F₃ ∙ w = Q ⊔ F₃ ∙ y' := Submodule.eq_of_le_of_finrank_eq
      (sup_le le_sup_left ((span_singleton_le_iff_mem _ _).mpr hw))
      (by rw [finrank_sup_span_singleton hq,finrank_sup_span_singleton hg'.fresh])
    have hL : Q ⊔ F₃ ∙ y' ≤ Q ⊔ F₃ ∙ y := by
      rw [← hH];exact sup_le le_sup_left ((span_singleton_le_iff_mem _ _).mpr hn)
    exact hy (hL (mem_sup_right (mem_span_singleton_self _)))
  rcases h.lit link hR with hr|hx
  · have hm := mt (transverse_vector (h.grid.point_dim hR) hz hz0).mpr hr
    have hv := fresh (m := r) (huv'.le (mem_sup_left (mem_span_singleton_self _)))
      (hh'.ge (mem_sup_left (mem_span_singleton_self _))) hu'.1 link.apart.1
    have ha : Apart F₃ u u' := ⟨hu.1,fun hs => hv (huv.le (mem_sup_left hs))⟩
    exact h.narrow hR hz hz0 ha.dim fun _ hY => perp_pair
      (h.kill hY (hh.ge (mem_sup_left (mem_span_singleton_self _))) he hne hm)
      (h.kill hY (hh'.ge (mem_sup_left (mem_span_singleton_self _))) he' hne' hm)
  have hm := mt (transverse_vector (h.grid.point_dim hR) hz hz0).mpr hx
  have hv := fresh (m := x) (huv'.le (mem_sup_right (mem_span_singleton_self _)))
    (hh'.ge (mem_sup_right (mem_span_singleton_self _))) hu'.symm.1 link.apart.symm.1
  have ha : Apart F₃ v v' := ⟨hu.symm.1,fun hs => hv (huv.le (mem_sup_right hs))⟩
  exact h.narrow hR hz hz0 ha.dim fun _ hY => perp_pair
    (h.kill hY (hh.ge (mem_sup_right (mem_span_singleton_self _))) he hne hm)
    (h.kill hY (hh'.ge (mem_sup_right (mem_span_singleton_self _))) he' hne' hm)

abbrev fullSet := {R ∈ h.grid.points | h.full R}
abbrev high := {R ∈ h.grid.points | 3 ≤ h.grid.m R}
abbrev triples := {R ∈ h.grid.points | h.grid.m R = 3}

theorem balance :
    h.grid.points.ncard + 2 * h.high.ncard + h.fullSet.ncard = 11 := by
  let d (R : Lines F₃) := if h.full R then 1 else 0
  have he := total_eq (ρ := h.grid.points) (f := h.grid.m)
    (g' := fun R => 1 + 2 * h.grid.p R + d R) (by
      intro R hR
      have := h.restricted_sizes hR
      unfold d full;split <;> omega)
  rw [h.sum_size,total_add,total_add,total_const,total_mul] at he
  have hb := diff (show h.high ⊆ h.grid.points from fun _ hh => hh.1) h.grid.p
  have hh : total h.high h.grid.p = h.high.ncard * 1 := by
    refine (total_eq (g' := fun _ => 1) ?_).trans (total_const h.high 1)
    intro R hr
    have := h.restricted_sizes hr.1;have := hr.2;omega
  have hh' : total (h.grid.points \ h.high) h.grid.p = (h.grid.points \ h.high).ncard * 0 := by
    refine (total_eq (g' := fun _ => 0) ?_).trans (total_const _ _)
    intro R hr
    have := h.restricted_sizes hr.1
    have : ¬ 3 ≤ h.grid.m R := fun hm => hr.2 ⟨hr.1,hm⟩
    omega
  have hc := diff (show h.fullSet ⊆ h.grid.points from fun _ hh => hh.1) d
  have hd : total h.fullSet d = h.fullSet.ncard * 1 :=
    (total_eq (g' := fun _ => 1) (fun _ hr => ite_eq_left hr.2)).trans (total_const _ _)
  have he' : total (h.grid.points \ h.fullSet) d = (h.grid.points \ h.fullSet).ncard * 0 :=
    (total_eq (g' := fun _ => 0) (fun _ hr => ite_eq_right (fun hm => hr.2 ⟨hr.1,hm⟩))).trans
      (total_const _ _)
  omega

theorem two_only (_hR : R ∈ h.grid.points) (_hL : L ∈ h.grid.points)
    (hs : h.small R) (ht : h.small L) (hne : R ≠ L) : False := by
  have h₀ : ∀ R' ∈ h.high, h.small R' := by
    intro R' hr
    by_cases h₁ : R' = R
    · exact h₁.symm ▸ hs
    by_cases h₂ : R' = L
    · exact h₂.symm ▸ ht
    have := h.away hr.1 hs ht h₁ h₂ hne
    have := h.restricted_sizes hr.1;have := h.exact_depth R';have := hr.2
    exact h.at_three hr.1 (by omega)
  have := h.no_many h₀
  obtain ⟨E,_,y,p,hg⟩ := id hs
  obtain ⟨i,j,r,x,link⟩ := hg.link
  have hd : h.fullSet.ncard ≤ 2 := by
    refine h.two_dark link (fun _ hh => hh.1) fun O hO => ?_
    by_cases hh : O = R
    · exact h.full_dark link hO.1 hO.2 ht (hh.symm ▸ hne)
    exact h.full_dark link hO.1 hO.2 hs hh
  have := h.balance;have := h.num_points
  omega

theorem full_else (_hR : R ∈ h.grid.points) (hs : h.small R)
    (link : Link a b c t P Q q i j r x) :
    (h.fullSet \ {R}).ncard ≤ 2 := by
  refine h.two_dark link (fun _ hh => hh.1.1) fun _ hh =>
    h.full_dark link hh.1.1 hh.1.2 hs hh.2

theorem high_in : h.high ⊆ h.grid.points := fun _ hR => hR.1

theorem full_in : h.fullSet ⊆ h.grid.points := fun _ hR => hR.1

theorem triples_bound : h.triples.ncard ≤ 1 := by
  refine (Set.ncard_le_one (Set.toFinite _)).mpr fun R hR L hL =>
    by_contra fun hn => h.two_only hR.1 hL.1 (h.at_three hR.1 hR.2) (h.at_three hL.1 hL.2) hn

theorem size_three (hR : R ∈ h.triples) : h.fullSet.ncard ≤ 2 := by
  have hs := h.at_three hR.1 hR.2
  obtain ⟨E,_,y,p,hg⟩ := id hs
  obtain ⟨i,j,r,x,link⟩ := hg.link
  have hn : R ∉ h.fullSet := by
    intro hm
    have := hR.2;have hv := hm.2
    unfold full at hv;omega
  have := h.full_else hR.1 hs link
  rwa [Set.sdiff_singleton_eq_self hn] at this

theorem number_cases :
    (h.grid.points.ncard = 3 ∧ h.high.ncard = 3 ∧ h.fullSet.ncard = 2) ∨
    (h.grid.points.ncard = 4 ∧ h.high.ncard = 2 ∧ h.fullSet.ncard = 3) := by
  have hh : h.high ⊆ h.fullSet ∪ h.triples := by
    intro R hr
    by_cases hm : h.grid.m R = 3
    · exact .inr ⟨hr.1,hm⟩
    have := h.restricted_sizes hr.1;have := hr.2
    exact .inl ⟨hr.1,by unfold full;omega⟩
  have := (Set.ncard_mono hh).trans (Set.ncard_union_le _ _)
  have := h.triples_bound;have := h.balance;have := h.num_points
  have := Set.ncard_mono h.high_in;have := Set.ncard_mono h.full_in
  omega

theorem three_points (hh : h.grid.points.ncard = 3) :
    ∃ R L O, R ∈ h.grid.points ∧ L ∈ h.grid.points ∧ O ∈ h.grid.points ∧
      R ≠ L ∧ R ≠ O ∧ L ≠ O ∧ h.grid.m R = 4 ∧ h.grid.m L = 4 ∧ h.grid.m O = 3 := by
  obtain ⟨_,hh',hf⟩ := h.number_cases.resolve_right (fun hn => by omega)
  have hm := Set.eq_of_subset_of_ncard_le h.high_in (hh.le.trans hh'.ge)
  obtain ⟨R,L,hne,he⟩ := Set.ncard_eq_two.mp hf
  have hh : (h.grid.points \ h.fullSet).ncard = 1 := by rw [Set.ncard_sdiff h.full_in,hh,hf]
  obtain ⟨O,hO⟩ := Set.ncard_eq_one.mp hh
  have hR : R ∈ h.fullSet := he.ge (by simp)
  have hL : L ∈ h.fullSet := he.ge (by simp)
  have ho : O ∈ h.grid.points \ h.fullSet := hO.ge rfl
  have hv : h.grid.m O ≠ 4 := by
    intro hn
    have := h.restricted_sizes ho.1
    exact ho.2 ⟨ho.1,by unfold full;omega⟩
  have four (Q : Lines F₃) (hp : Q ∈ h.fullSet) : h.grid.m Q = 4 := by
    have := (hm.ge hp.1).2
    have := h.restricted_sizes hp.1;have hh := hp.2
    unfold full at hh;omega
  have := (hm.ge ho.1).2;have := h.restricted_sizes ho.1
  exact ⟨R,L,O,hR.1,hL.1,ho.1,hne,fun he => ho.2 (he ▸ hR),fun he => ho.2 (he ▸ hL),
    four _ hR,four _ hL,by omega⟩

theorem size_four (hh : h.grid.points.ncard = 4) (hR : R ∈ h.high) :
    h.grid.m R = 4 ∧ R ∈ h.fullSet := by
  obtain ⟨_,_,hf⟩ := h.number_cases.resolve_left (fun hn => by omega)
  have hn : h.grid.m R ≠ 3 := fun he => by
    have := h.size_three ⟨hR.1,he⟩;omega
  have := h.restricted_sizes hR.1;have := hR.2
  exact ⟨by omega,hR.1,by unfold full;omega⟩

theorem four_points (hh : h.grid.points.ncard = 4) :
    ∃ R L O R', R ∈ h.grid.points ∧ L ∈ h.grid.points ∧ O ∈ h.grid.points ∧ R' ∈ h.grid.points ∧
      R ≠ L ∧ R ≠ O ∧ R ≠ R' ∧ L ≠ O ∧ L ≠ R' ∧ O ≠ R' ∧
      h.grid.m R = 4 ∧ h.grid.m L = 4 ∧ h.grid.m O = 2 ∧ h.grid.m R' = 1 := by
  obtain ⟨_,hh',hf⟩ := h.number_cases.resolve_left (fun hn => by omega)
  have hsub : h.high ⊆ h.fullSet := fun _ hR => (h.size_four hh hR).2
  obtain ⟨R,L,hne,he⟩ := Set.ncard_eq_two.mp hh'
  obtain ⟨O,hO⟩ := Set.ncard_eq_one.mp
    (show (h.fullSet \ h.high).ncard = 1 by rw [Set.ncard_sdiff hsub,hf,hh'])
  obtain ⟨R',hr⟩ := Set.ncard_eq_one.mp
    (show (h.grid.points \ h.fullSet).ncard = 1 by rw [Set.ncard_sdiff h.full_in,hh,hf])
  have hR : R ∈ h.high := he.ge (by simp)
  have hL : L ∈ h.high := he.ge (by simp)
  have ho : O ∈ h.fullSet \ h.high := hO.ge rfl
  have hs : R' ∈ h.grid.points \ h.fullSet := hr.ge rfl
  have hl : h.grid.m O < 3 := not_le.mp (fun he => ho.2 ⟨ho.1.1,he⟩)
  have hm : h.grid.m R' < 3 := not_le.mp (fun he => hs.2 (hsub ⟨hs.1,he⟩))
  have hv : h.grid.m R' ≠ 2 := fun he => by
    have := h.restricted_sizes hs.1
    exact hs.2 ⟨hs.1,by unfold full;omega⟩
  have := h.restricted_sizes ho.1.1;have := h.restricted_sizes hs.1
  have hf' := ho.1.2;unfold full at hf'
  exact ⟨R,L,O,R',hR.1,hL.1,ho.1.1,hs.1,hne,fun he => ho.2 (he ▸ hR),
    fun he => hs.2 (hsub (he ▸ hR)),fun he => ho.2 (he ▸ hL),fun he => hs.2 (hsub (he ▸ hL)),
    fun he => hs.2 (he ▸ ho.1),(h.size_four hh hR).1,(h.size_four hh hL).1,by omega,by omega⟩

theorem four_lit (hh : h.grid.points.ncard = 4) (_hR : R ∈ h.grid.points)
    (link : Link a b c t P Q q i j r x) (hs : h.small R) :
    r ∉ normal R ∧ x ∉ normal R := by
  obtain ⟨_,_,hf⟩ := h.number_cases.resolve_left (fun hn => by omega)
  by_contra hn
  have hu : h.fullSet.ncard ≤ 2 := by
    refine h.two_dark link h.full_in fun L hL => ?_
    by_cases he : L = R
    · subst L;tauto
    exact h.full_dark link hL.1 hL.2 hs he
  omega

variable {α β δ : F₃} {y₁ y₂ p₁ p₂ v₁ v₂ d₁ d₂ : V F₃} {U J H₀ W₀ : Family F₃}

theorem repeated_ratio (hg : (Triplet a b c t G P Q q y p)) (hw : wt c (dy q p) = 5) :
    ∃ α, (level c q y p α).ncard = 3 ∧ width b (level c q y p α) = 2 := by
  by_contra hn
  have hi : Set.InjOn (ratio c q y p) (seen c (dy q p)) := by
    intro i hi j hj he
    by_contra hne
    exact hn ⟨_,hg.level_rank hw ((Set.one_lt_ncard_iff (s := level c q y p (ratio c q y p j))).mpr
      ⟨i,j,(level_iff hi).mpr he,(level_iff hj).mpr rfl,hne⟩)⟩
  have hm := Set.ncard_le_ncard_of_injOn _ (t := Set.univ) (by simp) hi
  rw [← wt,hw,Set.ncard_univ,Nat.card_eq_fintype_card,ZMod.card] at hm
  omega

theorem repeated_member (hg : (Triplet a b c t G P Q q y p)) (hw : wt c (dy q p) = 5)
    (hi : i ∈ (seen c (dy q p))) (hd : (Pencil.packet c P Q i).ncard = 3) (hu : ∀ j ∈ (seen c (dy q p)), j ∉ (Pencil.packet c P Q i) → b j ∈ (byCols Q)) :
    ∃ k ∈ (seen c (dy q p)), ∃ r, b k = dy q r ∧ r ∈ (fiber b q (Pencil.packet c P Q i)) := by
  obtain ⟨α,hα,hb⟩ := repeated_ratio hg hw
  have hn : ¬(level c q y p α) ⊆ (Pencil.packet c P Q i) := by
    intro hs
    have hh := Set.eq_of_subset_of_ncard_le hs (by omega)
    rw [hh,(hg.part_three (hg.hit hi) hd).2.2] at hb;omega
  obtain ⟨k,hk,hk'⟩ := Set.not_subset.mp hn
  have hks := hu k hk.1 hk'
  obtain ⟨r,hr,_⟩ := hg.solo hk.1 hks
  let U := (level c q y p α) \ {k}
  have hs : U ⊆ (Pencil.packet c P Q i) := by
    intro l hl
    by_contra hbad
    exact hg.different hl.1.1 hk.1 hl.2 (hu _ hl.1.1 hbad) hks
      (((level_iff hl.1.1).mp hl.1).trans ((level_iff hk.1).mp hk).symm)
  have hc : U.ncard = 2 := by
    rw [show U = (level c q y p α) \ {k} from rfl,Set.ncard_sdiff (Set.singleton_subset_iff.mpr hk),
      hα,Set.ncard_singleton]
  have hm := width_union b ((Pencil.packet c P Q i) \ U) U
  rw [Set.sdiff_union_of_subset hs,(hg.part_three (hg.hit hi) hd).2.2] at hm
  have hl := width_le b ((Pencil.packet c P Q i) \ U)
  rw [Set.ncard_sdiff hs,hd,hc] at hl
  have he := Submodule.eq_of_le_of_finrank_le
    (hull_mono b (show U ⊆ (level c q y p α) from Set.sdiff_subset))
    (show width b (level c q y p α) ≤ width b U by omega)
  refine ⟨k,hk.1,r,hr,?_⟩
  change dy q r ∈ (hull b (Pencil.packet c P Q i))
  rw [← hr]
  exact hull_mono _ hs (he.ge (mem_hull b hk))

theorem repeated_of_two (hg : (Triplet a b c t G P Q q y p)) (hi : i ∈ t) (hj : j ∈ t) (hd : (Pencil.packet c P Q i).ncard = 3)
    (he : (Pencil.packet c P Q j).ncard = 3) (hu : Disjoint (Pencil.packet c P Q i) (Pencil.packet c P Q j)) :
    wt c (dy q p) = 5 ∧ ∃ i ∈ (seen c (dy q p)), (Pencil.packet c P Q i).ncard = 3 ∧ ∃ k ∈ (seen c (dy q p)), ∃ r, b k = dy q r ∧ r ∈ (fiber b q (Pencil.packet c P Q i)) := by
  have hw := hg.type_two hi hj hd he hu
  refine ⟨hw,?_⟩
  have hm : ∀ l ∈ t, (Pencil.packet c P Q l).ncard = 3 → l ∉ (seen c (dy q p)) → (seen c (dy q p)) = t \ (Pencil.packet c P Q l) := by
    intro l hl hl' hn
    refine Set.eq_of_subset_of_ncard_le (fun k hk => ⟨hg.hit hk,fun hv => hn ?_⟩) ?_
    · exact cell_seen hg.basic hk ((cell_eq hv).le (in_cell (hg.scope.ge hl)))
    rw [Set.ncard_sdiff (hg.sub _),hg.size,hl',← wt,hw]
  by_cases hi' : i ∈ (seen c (dy q p))
  · have hj' : j ∉ (seen c (dy q p)) := by
      intro hj'
      have hl := Set.ncard_mono (Set.union_subset (cell_seen hg.basic hi' : (Pencil.packet c P Q i) ⊆ (seen c (dy q p)))
        (cell_seen hg.basic hj' : (Pencil.packet c P Q j) ⊆ (seen c (dy q p))))
      rw [Set.ncard_union_eq hu,hd,he,← wt,hw] at hl;omega
    refine ⟨i,hi',hd,repeated_member hg hw hi' hd fun k hk hk' => ?_⟩
    exact (hg.left_three hi hj hd he hu ⟨hg.hit hk,fun h => h.elim hk' ((hm j hj he hj').le hk).2⟩).2
  have hj' := (hm i hi hd hi').ge (show j ∈ t \ (Pencil.packet c P Q i) from
    ⟨hj,fun hn => Set.disjoint_left.mp hu hn (in_cell (hg.scope.ge hj))⟩)
  refine ⟨j,hj',he,repeated_member hg hw hj' he fun k hk hk' => ?_⟩
  exact (hg.left_three hi hj hd he hu ⟨hg.hit hk,fun h => h.elim ((hm i hi hd hi').le hk).2 hk'⟩).2

theorem covered (hZ : Z ∈ (byRows P)) : seen c Z ⊆ t ∪ (h.activeSet) := by
  intro j hj
  by_cases hm : j ∈ t
  · exact .inl hm
  refine .inr (by_contra fun hn => ?_)
  have hv := h.grid.b_off
  rw [h.measure,read_zero] at hv
  exact hv (show j ∈ (h.grid.off) from ⟨hm,hn⟩) ⟨_,hZ,hj⟩

theorem row_block (hp : p ∈ P) (hA : A ∈ isol a t E) :
    byRows (F₃ ∙ (p ᵥ* A)) ≤ (hull b h.activeSet) ⊔ hull b E := by
  refine rows_ray.mpr fun y => ?_
  have ht := h.formula.cycle.cycle.inter_product (h.covered (dy_rows hp y)) (Set.Subset.refl (seen a A))
  rw [dy,vecMulVec_mul,← hull_union_eq] at *
  refine hull_mono _ ?_ ht
  rintro j ⟨hj|hj,hj'⟩
  · exact .inr (on_isol hA hj hj')
  exact .inl hj

theorem full_outer (hz : z ≠ 0) (hL : (h.grid.points) ⊆ lanes (normal (F₃ ∙ z))) :
    finrank F₃ ((hull b h.activeSet) ⊔ byRows (F₃ ∙ z) : Family F₃) = 9 := by
  have he : (hull b h.grid.off) = byRows (F₃ ∙ z) :=
    (Submodule.eq_of_le_of_finrank_le (h.outer_span hz hL)
      (by rw [rows_dim,finrank_span_singleton hz,← width];exact (width_le _ _).trans h.off_size.le)).symm
  have ht : (h.grid.off) ∪ (h.activeSet) = tᶜ := Set.sdiff_union_of_subset (h.grid.marks_in _)
  rw [← he,sup_comm,← hull_union_eq,ht,← width,h.chart.full]

theorem outer_direct (hz : z ≠ 0) (hL : (h.grid.points) ⊆ lanes (normal (F₃ ∙ z)))
    (hu : byRows (F₃ ∙ z) ≤ (hull b h.activeSet) ⊔ hull b E) (hd : width b E ≤ 3) :
    ((hull b h.activeSet) ⊓ hull b E : Family F₃) = ⊥ := by
  have hh := finrank_mono (sup_le le_sup_left hu)
  rw [h.full_outer hz hL] at hh
  have he := Submodule.finrank_sup_add_finrank_inf_eq (hull b h.activeSet) (hull b E)
  rw [← width,h.active_rank,← width] at he
  exact Submodule.finrank_eq_zero.mp (by omega)

theorem row_hide (hp : p ≠ 0) (hd : E.ncard ≤ 2) (c : I → M F₃) :
    ∃ y ≠ 0, dy y p ∈ perp (hull c E) := by
  have hh := dim_inter (byRows (F₃ ∙ p)) (perp (hull c E))
  rw [rows_dim,finrank_span_singleton hp,dimM] at hh
  have := dim_perp_hull c E;have := width_le c E
  obtain ⟨X,hX,hX'⟩ := nonzero_of_dim (A := byRows (F₃ ∙ p) ⊓ perp (hull c E)) (by omega)
  have he := flip_cols.mpr hX.1
  rw [← fan_eq] at he
  obtain ⟨y,hy⟩ := he
  change dy p y = Xᵀ at hy
  have hh : dy y p = X := by
    rw [← transpose_transpose X,← hy,dy,transpose_vecMulVec]
  exact ⟨y,by rintro rfl;simp [dy] at hh;exact hX' hh.symm,hh.symm ▸ hX.2⟩

theorem outer_missed (hz : z ≠ 0) (hL : (h.grid.points) ⊆ lanes (normal (F₃ ∙ z)))
    (hp : p ∈ P) (hA : A ∈ isol a t E) (he : p ᵥ* A = z)
    (hy : y ≠ 0) (hj : dy y p ∈ perp (hull c (E \ {j}))) : j ∈ (seen c (dy y p)) := by
  by_contra hn
  have hh := h.formula.cycle.cycle.inter_product (Set.Subset.refl (seen c (dy y p))) (Set.Subset.refl (seen a A))
  have hs : dy y p * A ∈ (hull b h.activeSet) := by
    refine hull_mono _ ?_ hh
    intro k hk
    rcases h.covered (dy_rows hp y) hk.1 with ht|ht
    · have hE := on_isol hA ht hk.2
      exact (hk.1 (mem_perp_hull.mp hj k ⟨hE,fun he => hn ((show k = j from he) ▸ hk.1)⟩)).elim
    exact ht
  rw [dy,vecMulVec_mul,he] at hs
  have hl := h.outer_direct hz hL ((h.outer_span hz hL).trans le_sup_right)
    (show width b (h.grid.off) ≤ 3 from (width_le _ _).trans h.off_size.le)
  have h0 := (Submodule.mem_bot _).mp (hl.le (show dy y z ∈ (hull b h.activeSet) ⊓ (hull b h.grid.off) from
    ⟨hs,h.outer_span hz hL (dy_rows (mem_span_singleton_self _) _)⟩))
  exact (vecMulVec_eq_zero.mp h0).elim hy hz

theorem single_residue (hp : p ∈ P) (hA : A ∈ isol a t E)
    (hj : dy y p ∈ perp (hull c (E \ {j}))) (ht : j ∈ t) :
    dy y (p ᵥ* A) - (trace (c j * (dy y p)) * trace (a j * A)) • b j ∈ (hull b h.activeSet) := by
  have hh : dy y (p ᵥ* A) = (dy y p) * A := by rw [dy,dy,vecMulVec_mul]
  let f (i : I) := (trace (c i * (dy y p)) * trace (a i * A)) • b i
  rw [hh,(h.formula.cycle.cycle.gives (h.covered (dy_rows hp y))).out]
  have strip (D : Set I) (hd : j ∈ D)
      (hs : ∀ i ∈ D, i ≠ j → f i ∈ (hull b h.activeSet)) : (∑ i ∈ D.toFinset, f i) - f j ∈ (hull b h.activeSet) := by
    rw [← sum_erase_eq_sub (Set.mem_toFinset.mpr hd)]
    exact sum_mem fun i hi => hs i (Set.mem_toFinset.mp (Finset.mem_erase.mp hi).2) (Finset.mem_erase.mp hi).1
  refine strip _ (Or.inl ht) ?_
  rintro i (hi|hi) hne
  · unfold f
    by_cases hm : i ∈ E
    · rw [mem_perp_hull.mp hj _ ⟨hm,hne⟩,zero_mul,zero_smul];exact zero_mem _
    rw [mem_perp_hull.mp hA _ ⟨hi,hm⟩,mul_zero,zero_smul];exact zero_mem _
  exact smul_mem _ _ (mem_hull b hi)

theorem no_outer (hz : z ≠ 0) (hL : (h.grid.points) ⊆ lanes (normal (F₃ ∙ z)))
    (hg : (Triplet a b c t G P Q q y p)) (hi : i ∈ (seen c (dy q p))) (hd : (Pencil.packet c P Q i).ncard = 3)
    (hk : k ∈ (seen c (dy q p))) (hb : b k = dy q r) (hr : r ∈ (fiber b q (Pencil.packet c P Q i))) : z ∉ (fiber b q (Pencil.packet c P Q i)) := by
  intro hn
  obtain ⟨A,hA,hAz⟩ := hg.recover hi hn
  obtain ⟨B,hB,hBr⟩ := hg.recover hi hr
  have hd' := h.row_block hg.along hA
  rw [hAz] at hd'
  have hu := h.outer_direct hz hL hd' ((width_le _ _).trans hd.le)
  obtain ⟨j,hj,hj'⟩ : ∃ j ∈ (Pencil.packet c P Q i), j ∈ seen a B := by
    by_contra! hbad
    have hh : (dy q p) * B = 0 := by
      apply h.formula.cycle.cycle.product_disjoint hg.hit
      exact fun _ ha ht => hbad _ (on_isol hB ht ha) ha
    rw [dy,vecMulVec_mul,hBr] at hh
    exact h.formula.cycle.live22 h.count _ (hb.trans hh)
  have he : ((Pencil.packet c P Q i) \ {j}).ncard = 2 := by
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hj),hd,Set.ncard_singleton]
  obtain ⟨v,hv,hv'⟩ := row_hide hg.along0 he.le c
  have h1 := h.outer_missed hz hL hg.along hA hAz hv hv'
  have h2 := h.single_residue hg.along hB hv' (h.sub i hj)
  rw [hBr] at h2
  obtain ⟨W,hW,C,hC,hW'⟩ := mem_sup.mp
    (rows_ray.mp (h.solo_plane (hg.hit hk) hb) v)
  have hc : C ∈ (hull b (Pencil.packet c P Q i)) := (span_singleton_le_iff_mem _ _).mpr
    (show b k ∈ (hull b (Pencil.packet c P Q i)) by rw [hb];exact hr) hC
  let d := trace (c j * dy v p) * trace (a j * B)
  have hs : C - d • b j ∈ (hull b h.activeSet) ⊓ (hull b (Pencil.packet c P Q i)) := by
    refine ⟨?_,sub_mem hc (smul_mem _ _ (mem_hull b hj))⟩
    rw [← hW',add_sub_assoc] at h2
    simpa using sub_mem h2 hW
  have ht := sub_eq_zero.mp ((Submodule.mem_bot _).mp (hu.le hs))
  exact hg.out_cell (hg.hit hi) (by omega) hj ((smul_mem_iff _ (show d ≠ 0 from
    mul_ne_zero h1 hj')).mp (ht ▸ (span_singleton_le_iff_mem _ _).mpr
      (show b k ∈ (byCols Q) by rw [hb];exact dy_cols hg.point _) hC))

theorem normal_base (hR : R ∈ (h.grid.points)) (hL : (h.grid.points) ⊆ lanes (normal (F₃ ∙ z))) : z ∈ normal R :=
  normal_mem.mpr fun _ hm => (dotProduct_comm _ _).trans
    (normal_mem.mp ((hL hR).2 hm) _ (mem_span_singleton_self _))

theorem different_normal (hR : R ∈ (h.grid.points)) (hi : i ∈ t) (hj : j ∈ t) (hne : i ≠ j)
    (hb : b i = dy q r) (hc : b j = dy q x) (hr : r ∈ normal R) (hx : x ∈ normal R) : False := by
  obtain ⟨z,hz,hL⟩ := h.located
  have ha := h.single_pair hi hj hne
    ((h.in_single hi).mp (by rw [hb];exact dy_cols h.base _))
    ((h.in_single hj).mp (by rw [hc];exact dy_cols h.base _))
  have hap : Apart F₃ r x := by
    refine ⟨?_,?_⟩
    · rintro rfl;exact ha.1 (by simp [hb,dy])
    rintro hn
    obtain ⟨d,rfl⟩ := mem_span_singleton.mp hn
    exact ha.2 (by rw [hb,hc,dy,dy,vecMulVec_smul];exact smul_mem _ _ (mem_span_singleton_self _))
  have he := Submodule.eq_of_le_of_finrank_eq (sup_le ((span_singleton_le_iff_mem _ _).mpr hr)
    ((span_singleton_le_iff_mem _ _).mpr hx)) (hap.dim.trans (plane_normal (h.grid.point_dim hR)).symm)
  have hl : byRows (F₃ ∙ z) ≤ (hull b h.activeSet) ⊔ (F₃ ∙ b i ⊔ F₃ ∙ b j) := by
    have hu : byRows (F₃ ∙ r ⊔ F₃ ∙ x : Lines F₃) ≤ (hull b h.activeSet) ⊔ (F₃ ∙ b i ⊔ F₃ ∙ b j) := by
      rw [rows_sup]
      exact sup_le ((h.solo_plane hi hb).trans (sup_le_sup_left le_sup_left _))
        ((h.solo_plane hj hc).trans (sup_le_sup_left le_sup_right _))
    exact fun _ hh => hu (rPart_le.mp ((rPart_le.mpr hh).trans
      ((span_singleton_le_iff_mem _ _).mpr (he.ge (h.normal_base hR hL)))))
  have hh := (finrank_mono (sup_le le_sup_left hl)).trans (dim_join _ _)
  rw [h.full_outer hz hL,← width,h.active_rank,ha.dim] at hh
  omega

theorem lit_label (hR : R ∈ (h.grid.points)) (hm : m ∈ R) (hm0 : m ≠ 0) (hg : (Triplet a b c t G P Q q y p)) :
    ∃ k ∈ (seen c (dy q p)), ∃ r, b k = dy q r ∧ m ⬝ᵥ r ≠ 0 := by
  obtain ⟨i,j,r,x,link⟩ := hg.link
  obtain ⟨hi,hj⟩ := link.sees hg
  rcases h.lit link hR with hr|hx
  · exact ⟨i,hi,r,link.first,fun hh => hr ((transverse_vector (h.grid.point_dim hR) hm hm0).mpr hh)⟩
  exact ⟨j,hj,x,link.second,fun hh => hx ((transverse_vector (h.grid.point_dim hR) hm hm0).mpr hh)⟩

theorem lit_orth (hY : dy m n ∈ (h.privatePart R)) (hn : n ⬝ᵥ q = 0)
    (hg : (Triplet a b c t G P Q q y p)) (hu : G ⊆ (h.grid.g O)) (hne : R ≠ O) (hk : k ∈ (seen c (dy q p)))
    (hb : b k = dy q r) (hr : m ⬝ᵥ r ≠ 0) : n ∈ (normal (Q ⊔ F₃ ∙ y)) := by
  obtain ⟨r',he,_,hd,_⟩ := hg.solo hk (by rw [hb];exact dy_cols hg.point _)
  obtain rfl : r' = r := dy_inj hg.point0 (he.symm.trans hb)
  have hh := h.kill hY hd hu hne hr
  rw [dotProduct_sub,dotProduct_smul,hn,smul_zero,sub_zero] at hh
  refine normal_mem.mpr fun d hd' => ?_
  obtain ⟨u,hu',v,hv,rfl⟩ := mem_sup.mp hd'
  obtain ⟨α,rfl⟩ := mem_span_singleton.mp (hg.basis.ge hu')
  obtain ⟨β,rfl⟩ := mem_span_singleton.mp hv
  rw [dotProduct_add,dotProduct_smul,dotProduct_smul,hn,hh,smul_zero,smul_zero,add_zero]

include h in
theorem left_out (hh : seen c X = t \ {k}) (hi : i ∈ t) (hd : (Pencil.packet c P Q i).ncard = 5) :
    ∃ j ∈ seen c X, ∃ l ∈ seen c X, j ≠ l ∧ b j ∈ (byCols Q) ∧ b l ∈ (byCols Q) := by
  let D := t \ (Pencil.packet c P Q i)
  have hd' : D.ncard = 3 := (h.last_five hi hd).1
  have hu : 1 < (D \ {k}).ncard := by
    have := Set.le_ncard_sdiff {k} D
    rw [Set.ncard_singleton] at this
    omega
  obtain ⟨j,l,hj,hl,hne⟩ := (Set.one_lt_ncard_iff (s := D \ {k})).mp hu
  rw [hh]
  exact ⟨j,⟨hj.1.1,hj.2⟩,l,⟨hl.1.1,hl.2⟩,hne,(h.left_five hi hd hj.1).2,(h.left_five hi hd hl.1).2⟩

theorem lit_five (hR : R ∈ (h.grid.points)) (hm : m ∈ R) (hm0 : m ≠ 0)
    (hY : dy m n ∈ (h.privatePart R)) (hn : n ⬝ᵥ q = 0) (hZ : Z ∈ (excess c P (h.grid.g R)))
    (hS : seen c (dy q (n ᵥ* Z)) = t \ {k})
    (hi : i ∈ t) (hd : (Pencil.packet c P Q i).ncard = 5) : False := by
  obtain ⟨j,hj,l,hl,hne,hb',hc⟩ := h.left_out hS hi hd
  have hm' := hS.le hj
  have hn' := hS.le hl
  have he : F₃ ∙ q = Q := Submodule.eq_of_le_of_finrank_eq
    ((span_singleton_le_iff_mem _ _).mpr h.base) ((finrank_span_singleton h.base0).trans h.line.symm)
  rw [← he,← fan_eq] at hb' hc
  obtain ⟨r,hr⟩ := hb'
  obtain ⟨x,hx⟩ := hc
  refine h.different_normal hR hm'.1 hn'.1 hne hr.symm hx.symm
    ((transverse_vector (h.grid.point_dim hR) hm hm0).mpr ?_)
    ((transverse_vector (h.grid.point_dim hR) hm hm0).mpr ?_)
  · exact not_not.mp fun ha => h.single_cut hm'.1 h.base h.base0 hr.symm hY hn ha hZ.1 hZ.2 hj
  exact not_not.mp fun ha => h.single_cut hn'.1 h.base h.base0 hx.symm hY hn ha hZ.1 hZ.2 hl

theorem killed_trace (hn : n ∈ normal L) (hx : X ∈ byCols L) (m : V F₃) :
    trace (X * dy m n) = 0 := by
  rw [dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
  exact normal_mem.mp hn _ (cPart_le.mpr hx ⟨_,rfl⟩)

theorem port_normal (hR : R ∈ (h.grid.points)) (hm : m ∈ R) (hm0 : m ≠ 0)
    (hY : dy m n ∈ (h.privatePart R)) (hZ : Z ∈ (excess c P (h.grid.g R))) (hi : i ∈ seen c (dy q (n ᵥ* Z)))
    (hb : ∀ j ∈ (Pencil.packet c P Q i), trace (b j * dy m n) = 0) : (fiber b q (Pencil.packet c P Q i)) ≤ normal R := by
  intro r hr
  have hp : n ᵥ* Z ∈ P := rPart_le.mpr hZ.1 ⟨_,rfl⟩
  have hv : dy q r ∈ port b Q (Pencil.packet c P Q i) := ⟨dy_cols h.base _,hr⟩
  rw [← (h.range_iso (dy_rect h.base hp) hi).2.2] at hv
  obtain ⟨A,hA,hA'⟩ := Submodule.mem_map.mp hv
  change dy q (n ᵥ* Z) * A = dy q r at hA'
  rw [dy,vecMulVec_mul] at hA'
  have he : (n ᵥ* Z) ᵥ* A = r := dy_inj h.base0 hA'
  have hh : trace (dy m n * Z * A) = 0 := by
    rw [h.formula.cycle]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j ∈ t
    · by_cases hm : j ∈ (Pencil.packet c P Q i)
      · rw [hb _ hm,zero_mul,zero_mul]
      rw [mem_perp_hull.mp hA j ⟨hj,hm⟩,mul_zero]
    by_cases hg : j ∈ (h.grid.g R)
    · rw [mem_perp_hull.mp hZ.2 j hg,mul_zero,zero_mul]
    rw [mem_perp_hull.mp hY j ⟨hj,hg⟩,zero_mul,zero_mul]
  rw [dy,vecMulVec_mul,vecMulVec_mul,trace_vecMulVec,he] at hh
  exact (transverse_vector (h.grid.point_dim hR) hm hm0).mpr hh

theorem lit_three (hR : R ∈ (h.grid.points)) (hm : m ∈ R) (hm0 : m ≠ 0)
    (hY : dy m n ∈ (h.privatePart R)) (hZ : Z ∈ (excess c P (h.grid.g R))) (hg : (Triplet a b c t G P Q q y p)) (hn : n ∈ (normal (Q ⊔ F₃ ∙ y)))
    (hk : b k ∈ (byCols Q)) (hS : seen c (dy q (n ᵥ* Z)) = t \ {k})
    (hw : wt c (dy q p) = 5) (hi : i ∈ (seen c (dy q p))) (hd : (Pencil.packet c P Q i).ncard = 3)
    (hl : l ∈ (seen c (dy q p))) (hb : b l = dy q r) (hr : r ∈ (fiber b q (Pencil.packet c P Q i))) : False := by
  obtain ⟨z,hz,hL⟩ := h.located
  have hi' : i ∈ seen c (dy q (n ᵥ* Z)) := by
    refine hS.ge ⟨hg.hit hi,fun he => ?_⟩
    exact hg.out_cell (hg.hit hi) (by omega) (in_cell (h.scope.ge (hg.hit hi)))
      ((show i = k from he).symm ▸ hk)
  have he := h.port_normal hR hm hm0 hY hZ hi' (fun j hj => killed_trace hn
    (hg.five_plane hw (mem_hull b (Or.inl (cell_seen hg.basic hi hj)))) _)
  have he' := Submodule.eq_of_le_of_finrank_eq he
    (by rw [hg.fiber_rank hi,(hg.part_three (hg.hit hi) hd).1,plane_normal (h.grid.point_dim hR)])
  exact h.no_outer hz hL hg hi hd hl hb hr (he'.ge (h.normal_base hR hL))

theorem matched (hR : R ∈ (h.grid.points)) (hd : h.grid.m R = 4) (hh : (excess c P (h.grid.g R)) ≤ rectangle L P)
    (hl : finrank F₃ L = 2) : (excess c P (h.grid.g R)) = rectangle L P := by
  apply Submodule.eq_of_le_of_finrank_eq hh
  rw [rect_dim hl,h.plane]
  have ha : h.grid.b (h.grid.g R) = 2 := (h.restricted_sizes hR).resolve_left (by omega) |>.1
  have := h.length (h.grid.g R);omega

theorem same_square (hR : R ∈ (h.grid.points)) (hd : h.grid.m R = 4)
    (hg : (Triplet a b c t G P Q q y p)) (hu : G ⊆ (h.grid.g O)) (hne : R ≠ O) : (excess c P (h.grid.g R)) = rectangle (Q ⊔ F₃ ∙ y : Lines F₃) P := by
  obtain ⟨m,hm,hm0⟩ := nonzero_of_dim (A := R) (h.grid.point_dim hR).ge
  obtain ⟨n,hn0,hY,hn⟩ := h.tilted hR hm hm0 (by
    have := h.exact_depth R;have := h.restricted_sizes hR;omega)
  obtain ⟨k,hk,r,hb,hr⟩ := h.lit_label hR hm hm0 hg
  have hk' : b k ∈ (byCols Q) := by rw [hb];exact dy_cols h.base _
  have hn' := h.lit_orth hY hn hg hu hne hk hb hr
  have hl : finrank F₃ (Q ⊔ F₃ ∙ y : Lines F₃) = 2 := by rw [finrank_sup_span_singleton hg.fresh,h.line]
  have he : (normal (F₃ ∙ n)) = (Q ⊔ F₃ ∙ y : Lines F₃) := by
    have he := Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hn')
      ((finrank_span_singleton hn0).trans (normal_line hl).symm)
    rw [he,normal_normal]
  refine h.matched hR hd (fun Z hZ => ⟨?_,hZ.1⟩) hl
  rw [← he]
  apply left_null
  by_contra ht
  have hp : n ᵥ* Z ∈ P := rPart_le.mpr hZ.1 ⟨_,rfl⟩
  have hh := h.missed_cell (hg.hit hk) (dy_rect h.base hp)
    (fun hx => (vecMulVec_eq_zero.mp hx).elim h.base0 ht)
    (h.single_cut (hg.hit hk) h.base h.base0 hb hY hn hr hZ.1 hZ.2)
  rw [(h.in_single (hg.hit hk)).mp hk'] at hh
  rcases h.pattern with ⟨i,hi,hd⟩|⟨i,hi,j,hj,hd,hd',hu⟩
  · exact h.lit_five hR hm hm0 hY hn hZ hh hi hd
  obtain ⟨hw,l,hl,he,o,ho,x,hb,hx⟩ := repeated_of_two hg hi hj hd hd' hu
  exact h.lit_three hR hm hm0 hY hZ hg hn' hk' hh hw hl he ho hb hx

theorem apart_excess (hR : R ∈ (h.grid.points)) (hd : h.grid.m R = 4) (hne : R ≠ L) :
    ¬ (excess c P (h.grid.g L)) ≤ (excess c P (h.grid.g R)) := by
  obtain ⟨E,hu,X,hs,_⟩ := h.representative hR (by have := h.restricted_sizes hR;omega)
  have he : X ∈ (excess c P (h.grid.g L)) := by
    refine ⟨hs.test,mem_perp_hull.mpr fun i hi => not_not.mp fun hm => ?_⟩
    exact Set.disjoint_left.mp (h.grid.g_disj hne) (hu (hs.support'.le ⟨hm,hi.1⟩)) hi
  obtain ⟨j,hj⟩ := (Set.ncard_pos (Set.toFinite E)).mp (by have := hs.length;omega)
  exact fun hn => (hs.support'.ge hj).1 (mem_perp_hull.mp (hn he).2 _ (hu hj))

theorem count_four : (h.grid.points).ncard = 4 := by
  rcases h.number_cases with ⟨hh,_⟩|⟨hh,_⟩
  · obtain ⟨R,L,O,hR,hL,hO,hne,hno,hnl,hd,hd',ho⟩ := h.three_points hh
    obtain ⟨y,p,hg⟩ := h.small_at_three hO (by have := h.restricted_sizes hO;omega) ho
    exact (h.apart_excess hR hd hne ((h.same_square hL hd' hg (Set.Subset.refl _) hnl).trans
      (h.same_square hR hd hg (Set.Subset.refl _) hno).symm).le).elim
  exact hh

end

variable {γ η ξ m n f u' p' y' : V F₃} {W A B C : M F₃}
    {ρ σ τ : Set (Lines F₃)} {R R' Q' L' O : Lines F₃}
variable (h : Scene a b c t P Q q γ)
variable {α β δ : F₃} {y₁ y₂ p₁ p₂ v₁ v₂ d₁ d₂ : V F₃} {U J H₀ W₀ : Family F₃}

theorem price (hs : E ⊆ tᶜ) : width b E + 5 = E.ncard + h.grid.d (tᶜ \ E) := by
  have hh := h.chart.cost_five h.five (show tᶜ \ E ⊆ tᶜ from Set.sdiff_subset)
  unfold fyDim focus at hh
  rw [Set.sdiff_sdiff_cancel_left hs,Set.ncard_sdiff hs,h.complement] at hh
  change finrank F₃ (perp (hull b E)) + h.grid.d (tᶜ \ E) = 14 - E.ncard at hh
  have hdim := dim_perp_hull b E
  have := Set.ncard_mono hs
  rw [h.complement] at this
  omega

theorem point_price (R : Lines F₃) : width b (h.grid.g R) + h.grid.p R = h.grid.m R := by
  have hh := h.price (h.grid.g_in R)
  have he := h.grid.t_eq R
  rw [h.same_private,h.five] at he
  change _ + h.grid.d (tᶜ \ (h.grid.g R)) = 5 at he
  unfold FyArray.m
  omega

theorem exact_reduction {U : Type} [AddCommGroup U] [Module F₃ U] [FiniteDimensional F₃ U]
    (H : FyArray I U) (E F : Set I) : H.b (E ∪ F) = (H.reduce E).b F + H.b E := by
  have hh := H.reduced_b E F
  have ht := Submodule.finrank_sup_add_finrank_inf_eq (H.W F) (H.W E)
  have he : (H.W F ⊔ H.W E : Submodule F₃ U) = H.W (E ∪ F) := by
    refine le_antisymm (sup_le (FyProd.mono _ Set.subset_union_right)
      (FyProd.mono _ Set.subset_union_left)) ?_
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact hi.elim (fun h => mem_sup_right (FyProd.mem H.w h)) (fun h => mem_sup_left (FyProd.mem H.w h))
  rw [he] at ht
  change H.b (E ∪ F) + _ = H.b F + H.b E at ht
  omega

theorem across (hO : O ∈ (h.grid.points)) (hF : R' ∈ (h.grid.points)) (hne : O ≠ R')
    (hs : E ⊆ tᶜ) (hc : (h.activeSet) ⊆ E ∪ (h.grid.g O) ∪ (h.grid.g R')) :
    4 ≤ h.grid.b E + h.grid.p O + h.grid.p R' := by
  let H := h.grid.reduce E
  have hh := h.grid.reduced_k hs
  have hl := H.pair_add (h.grid.point_dim hO) (h.grid.point_dim hF) hne
  have hd := H.dmono (Set.union_subset (H.g_in O) (H.g_in R'))
  rw [hl] at hd
  change H.a O + H.a R' ≤ H.k at hd
  have h₁ := h.grid.b_complete (t := tᶜ \ (h.grid.g O)) Set.sdiff_subset (u := E ∪ (h.grid.g R')) (by grind)
  have h₂ := h.grid.b_complete (t := tᶜ \ (h.grid.g R')) Set.sdiff_subset (u := E ∪ (h.grid.g O)) (by grind)
  have h₃ := h.grid.d_complete (t := tᶜ \ (h.grid.g O)) Set.sdiff_subset (u := E ∪ (h.grid.g R')) (by grind)
  have h₄ := h₃.trans (h.grid.dadd _ _)
  rw [h.grid.g_rank] at h₄
  have ho := h.grid.p_eq O;have hf := h.grid.p_eq R';have he := h.grid.t_eq O
  rw [h.same_private,h.five] at he
  change _ + h.grid.d (tᶜ \ (h.grid.g O)) = _ at he
  have hr : h.grid.r = 4 := h.chart.four
  rw [hr] at ho hf
  change _ + h.grid.b (tᶜ \ (h.grid.g O)) = 4 at ho
  change _ + h.grid.b (tᶜ \ (h.grid.g R')) = 4 at hf
  rw [exact_reduction] at h₁ h₂
  change _ ≤ H.a R' + h.grid.b E at h₁
  change _ ≤ H.a O + h.grid.b E at h₂
  change H.k + h.grid.d E ≤ _ at hh
  rw [h.five] at hh
  have := h.local_sizes hF
  omega

structure Layout (R L O R' : Lines F₃) : Prop where
  first : R ∈ (h.grid.points)
  second : L ∈ (h.grid.points)
  third : O ∈ (h.grid.points)
  last : R' ∈ (h.grid.points)
  ab : R ≠ L
  ac : R ≠ O
  ad : R ≠ R'
  bc : L ≠ O
  bd : L ≠ R'
  cd : O ≠ R'
  ra : h.grid.m R = 4
  rb : h.grid.m L = 4
  rc : h.grid.m O = 2
  rd : h.grid.m R' = 1

theorem layout : ∃ R L O R', h.Layout R L O R' := by
  obtain ⟨R,L,O,R',hR,hL,hO,hF,a,b,c,d,e,f,hr,hl,ho,hf⟩ := h.four_points h.count_four
  exact ⟨R,L,O,R',hR,hL,hO,hF,a,b,c,d,e,f,hr,hl,ho,hf⟩

theorem at_big (hR : R ∈ (h.grid.points)) (hd : h.grid.m R = 4) :
    h.grid.a R = 2 ∧ h.grid.p R = 1 ∧ h.depth R = 2 ∧ width b (h.grid.g R) = 3 := by
  have := h.restricted_sizes hR;have := h.exact_depth R;have := h.point_price R
  omega

namespace Layout

variable {h} (g : h.Layout R L O R')
include g

theorem flip : h.Layout L R O R' :=
  ⟨g.second,g.first,g.third,g.last,g.ab.symm,g.bc,g.bd,g.ac,g.ad,g.cd,g.rb,g.ra,g.rc,g.rd⟩

theorem small_sizes :
    h.grid.a O = 1 ∧ h.grid.p O = 0 ∧ h.grid.a R' = 1 ∧ h.grid.p R' = 0 ∧
    width b (h.grid.g O) = 2 ∧ width b (h.grid.g R') = 1 := by
  have := h.restricted_sizes g.third;have := h.restricted_sizes g.last
  have := h.point_price O;have := h.point_price R'
  have := g.rc;have := g.rd
  omega

theorem cover : (h.activeSet) = (h.grid.g R) ∪ (h.grid.g L) ∪ (h.grid.g O) ∪ (h.grid.g R') := by
  have he : {R,L,O,R'} = (h.grid.points) := by
    refine Set.eq_of_subset_of_ncard_le (by
      simp only [Set.insert_subset_iff,Set.singleton_subset_iff];exact ⟨g.first,g.second,g.third,g.last⟩) ?_
    rw [h.count_four,Set.ncard_insert_of_notMem (by simp [g.ab,g.ac,g.ad]),
      Set.ncard_insert_of_notMem (by simp [g.bc,g.bd]),Set.ncard_pair g.cd]
  unfold activeSet
  rw [← he,h.grid.marks_add,h.grid.marks_add,h.grid.marks_add,h.grid.marks_one]
  simp only [Set.union_assoc]

theorem big_pair : h.grid.b ((h.grid.g R) ∪ (h.grid.g L)) = 4 := by
  have := h.across g.third g.last g.cd (Set.union_subset (h.grid.g_in R) (h.grid.g_in L)) g.cover.le
  have hm := h.grid.badd (h.grid.g R) (h.grid.g L)
  change _ ≤ h.grid.a R + h.grid.a L at hm
  have := h.at_big g.first g.ra;have := h.at_big g.second g.rb;have := g.small_sizes
  omega

omit g in
theorem price_two (hE : E ⊆ tᶜ) (hD : Disjoint E F)
    (hU : F ⊆ tᶜ) (hu : (h.activeSet) ⊆ E ∪ F) :
    width b E + 5 = E.ncard + h.grid.d F := by
  rw [h.price hE]
  have hl : h.grid.d (tᶜ \ E) = h.grid.d F := by
    refine le_antisymm (h.grid.d_complete Set.sdiff_subset (fun j hj =>
      (hu hj.1).resolve_left hj.2.2)) (h.grid.dmono ?_)
    exact fun _ hj => ⟨hU hj, Set.disjoint_right.mp hD hj⟩
  rw [hl]

theorem end_line : width b ((h.grid.g O) ∪ (h.grid.g R')) = 2 ∧ (hull b (h.grid.g R')) ≤ (hull b (h.grid.g O)) := by
  have he := price_two (h := h) (Set.union_subset (h.grid.g_in O) (h.grid.g_in R'))
    (Disjoint.union_left
      (Disjoint.union_right (h.grid.g_disj g.ac.symm) (h.grid.g_disj g.bc.symm))
      (Disjoint.union_right (h.grid.g_disj g.ad.symm) (h.grid.g_disj g.bd.symm)))
    (Set.union_subset (h.grid.g_in R) (h.grid.g_in L)) (by rw [g.cover];grind)
  rw [h.grid.pair_add (h.grid.point_dim g.first) (h.grid.point_dim g.second) g.ab,
    Set.ncard_union_eq (h.grid.g_disj g.cd),← FyArray.m,← FyArray.m,g.rc,g.rd] at he
  have hh : width b ((h.grid.g O) ∪ (h.grid.g R')) = 2 := by
    have := h.at_big g.first g.ra;have := h.at_big g.second g.rb;omega
  have hl := Submodule.eq_of_le_of_finrank_eq (hull_mono b (show (h.grid.g O) ⊆ ((h.grid.g O) ∪ (h.grid.g R')) from Set.subset_union_left))
    (g.small_sizes.2.2.2.2.1.trans hh.symm)
  exact ⟨hh,(hull_mono _ Set.subset_union_right).trans hl.ge⟩

theorem middle_line : width b ((h.grid.g R) ∪ (h.grid.g R')) = 3 ∧ (hull b (h.grid.g R')) ≤ (hull b (h.grid.g R)) := by
  have he := price_two (h := h) (Set.union_subset (h.grid.g_in R) (h.grid.g_in R'))
    (Disjoint.union_left
      (Disjoint.union_right (h.grid.g_disj g.ab) (h.grid.g_disj g.ac))
      (Disjoint.union_right (h.grid.g_disj g.bd.symm) (h.grid.g_disj g.cd.symm)))
    (Set.union_subset (h.grid.g_in L) (h.grid.g_in O)) (by rw [g.cover];grind)
  rw [h.grid.pair_add (h.grid.point_dim g.second) (h.grid.point_dim g.third) g.bc,
    Set.ncard_union_eq (h.grid.g_disj g.ad),← FyArray.m,← FyArray.m,g.ra,g.rd] at he
  have hh : width b ((h.grid.g R) ∪ (h.grid.g R')) = 3 := by
    have := h.at_big g.second g.rb;have := g.small_sizes;omega
  have hl := Submodule.eq_of_le_of_finrank_eq (hull_mono b (show (h.grid.g R) ⊆ (h.grid.g R) ∪ (h.grid.g R') from Set.subset_union_left))
    ((h.at_big g.first g.ra).2.2.2.trans hh.symm)
  exact ⟨hh,(hull_mono _ Set.subset_union_right).trans hl.ge⟩

theorem low_pairs : h.grid.b ((h.grid.g R) ∪ (h.grid.g O)) = 3 ∧ h.grid.b ((h.grid.g R) ∪ (h.grid.g R')) = 3 := by
  have ha := h.at_big g.first g.ra;have hb := h.at_big g.second g.rb;have hc := g.small_sizes
  constructor
  · have := h.across g.second g.last g.bd (Set.union_subset (h.grid.g_in R) (h.grid.g_in O))
      (by rw [g.cover];grind)
    have hm := h.grid.badd (h.grid.g R) (h.grid.g O)
    change _ ≤ h.grid.a R + h.grid.a O at hm
    omega
  have := h.across g.second g.third g.bc (Set.union_subset (h.grid.g_in R) (h.grid.g_in R'))
    (by rw [g.cover];grind)
  have hm := h.grid.badd (h.grid.g R) (h.grid.g R')
  change _ ≤ h.grid.a R + h.grid.a R' at hm
  omega

omit g in
theorem excess_read (h : (Scene a b c t P Q q γ)) (R : Lines F₃) (E : Set I) :
    h.grid.a R + readWidth c (excess c P (h.grid.g R)) E = h.grid.b ((h.grid.g R) ∪ E) := by
  have hh := h.length (h.grid.g R)
  have he := h.length ((h.grid.g R) ∪ E)
  have ht := read_sum c (excess c P (h.grid.g R)) E
  have hu : (excess c P (h.grid.g R)) ⊓ perp (hull c E) = excess c P ((h.grid.g R) ∪ E) := by
    rw [excess,excess,hull_union_eq,FyAngle.perp_join,inf_assoc]
  rw [hu] at ht
  change h.grid.a R + _ = 6 at hh
  omega

omit g in
theorem excess_on (h : (Scene a b c t P Q q γ)) (hl : h.grid.b ((h.grid.g R) ∪ E) = h.grid.a R + h.grid.b E)
    (hu : F ⊆ E) : readWidth c (excess c P (h.grid.g R)) F = h.grid.b F := by
  have hv := h.grid.bmod ((h.grid.g R) ∪ F) E
  rw [Set.union_assoc,Set.union_eq_self_of_subset_left hu,hl] at hv
  have := h.grid.bmono (show F ⊆ ((h.grid.g R) ∪ F) ∩ E from
    fun _ hi => ⟨Or.inr hi,hu hi⟩)
  have hm := h.grid.badd (h.grid.g R) F
  have := excess_read h R F
  unfold FyArray.a at *
  omega

theorem on_second (hu : E ⊆ (h.grid.g L)) : readWidth c (excess c P (h.grid.g R)) E = h.grid.b E := by
  refine excess_on h (E := (h.grid.g L)) ?_ hu
  rw [g.big_pair,(h.at_big g.first g.ra).1]
  exact (by rw [show h.grid.b (h.grid.g L) = 2 from (h.at_big g.second g.rb).1])

theorem on_third (hu : E ⊆ (h.grid.g O)) : readWidth c (excess c P (h.grid.g R)) E = h.grid.b E := by
  refine excess_on h (E := (h.grid.g O)) ?_ hu
  rw [g.low_pairs.1,(h.at_big g.first g.ra).1,show h.grid.b (h.grid.g O) = 1 from g.small_sizes.1]

theorem on_last (hu : E ⊆ (h.grid.g R')) : readWidth c (excess c P (h.grid.g R)) E = h.grid.b E := by
  refine excess_on h (E := (h.grid.g R')) ?_ hu
  rw [g.low_pairs.2,(h.at_big g.first g.ra).1,show h.grid.b (h.grid.g R') = 1 from g.small_sizes.2.2.1]

theorem full_cover : (h.activeSet) = (h.grid.g R) ∪ ((h.grid.g L) ∪ ((h.grid.g O) ∪ (h.grid.g R'))) := by rw [g.cover,Set.union_assoc,Set.union_assoc]

theorem outer_marks : ((h.grid.g L) ∪ ((h.grid.g O) ∪ (h.grid.g R'))) ⊆ (h.activeSet) := Set.subset_union_right.trans g.full_cover.ge

theorem outer_in : ((h.grid.g L) ∪ ((h.grid.g O) ∪ (h.grid.g R'))) ⊆ tᶜ := g.outer_marks.trans (h.grid.marks_in _)

theorem seven : ((h.grid.g L) ∪ ((h.grid.g O) ∪ (h.grid.g R'))).ncard = 7 := by
  rw [Set.ncard_union_eq (Disjoint.union_right (h.grid.g_disj g.bc) (h.grid.g_disj g.bd)),
    Set.ncard_union_eq (h.grid.g_disj g.cd),← FyArray.m,← FyArray.m,← FyArray.m,g.rb,g.rc,g.rd]

theorem fifteen : (t ∪ ((h.grid.g L) ∪ ((h.grid.g O) ∪ (h.grid.g R')))).ncard = 15 := by
  rw [Set.ncard_union_eq (Set.disjoint_left.mpr fun _ hi hj => g.outer_in hj hi),g.seven,h.size]

theorem exterior : 2 ≤ readWidth a (byCols (normal P)) ((h.grid.g L) ∪ ((h.grid.g O) ∪ (h.grid.g R'))) := by
  obtain ⟨i,hi⟩ := h.grid.point_nonempty g.second
  obtain ⟨j,hj⟩ := h.grid.point_nonempty g.third
  have ha : i ∈ active a (byCols (normal P)) := h.support.ge hi.1
  have hb : j ∈ active a (byCols (normal P)) := h.support.ge hj.1
  have hc : j ∉ cell a (byCols (normal P)) i := by
    change j ∉ group a (normal P) i
    rw [← h.chart.g_eq hi.1]
    exact Set.disjoint_right.mp (h.grid.g_disj (hi.2 ▸ g.bc)) hj
  obtain ⟨X,hX,hj'⟩ := by_contra (fun hn => hc
    (show j ∈ cell a (byCols (normal P)) i from ⟨hb,hn⟩))
  have hd : 0 < readWidth a (byCols (normal P)) {i} := Nat.pos_of_ne_zero
    (fun he => (read_zero _ _ _).mp he rfl ha)
  have := read_near hj' hX.1 (show j ∈ ((h.grid.g L) ∪ ((h.grid.g O) ∪ (h.grid.g R'))) from Or.inr (Or.inl hj))
    (Set.singleton_subset_iff.mpr (Or.inl hi)) (Set.disjoint_singleton_left.mpr (fun hm => hm hX.2))
  omega

theorem outer_active : ((h.grid.g L) ∪ ((h.grid.g O) ∪ (h.grid.g R'))) ⊆ active c (excess c P (h.grid.g R)) := by
  intro i hi
  have hh := g.outer_marks hi
  have he : readWidth c (excess c P (h.grid.g R)) {i} = h.grid.b {i} := by
    rcases hi with hl|ho|hf
    · exact g.on_second (Set.singleton_subset_iff.mpr hl)
    · exact g.on_third (Set.singleton_subset_iff.mpr ho)
    exact g.on_last (Set.singleton_subset_iff.mpr hf)
  by_contra hn
  have ht := h.grid.badd {i} (h.grid.off)
  rw [← he,(read_zero _ _ _).mpr (Set.singleton_subset_iff.mpr hn),h.grid.b_off] at ht
  have hu := h.chart.blank_cap (Nat.eq_zero_of_le_zero ht)
  rw [Set.ncard_union_eq (Set.disjoint_singleton_left.mpr (fun hj => hj.2 hh)),h.off_size,
    Set.ncard_singleton] at hu
  omega

theorem scope : active c (excess c P (h.grid.g R)) = (t ∪ ((h.grid.g L) ∪ ((h.grid.g O) ∪ (h.grid.g R')))) := by
  refine Set.Subset.antisymm ?_ (Set.union_subset ?_ g.outer_active)
  · rintro i ⟨X,hX,hi⟩
    have hh := h.covered hX.1 hi
    have hn : i ∉ (h.grid.g R) := fun hm => hi (mem_perp_hull.mp hX.2 _ hm)
    exact hh.imp_right fun h' => (g.full_cover.le h').resolve_left hn
  refine h.scope.ge.trans ?_
  refine active_mono _ (le_inf inf_le_right ?_)
  exact fun _ hZ => mem_perp_hull.mpr fun i hi => not_not.mp fun hm =>
    hi.1 (h.scope.le ⟨_,hZ,hm⟩)

theorem left_input (hS : ((h.grid.g L) ∪ ((h.grid.g O) ∪ (h.grid.g R'))) ⊆ E) (he : (byRows P) ≤ hull a E) : 8 ≤ width a E := by
  have hh := read_ext a (byRows P) E
  rw [inf_eq_left.mpr he,rows_dim,h.plane,perp_rows] at hh
  have := g.exterior.trans (read_mono a _ hS)
  omega

theorem right_input (hS : (t ∪ ((h.grid.g L) ∪ ((h.grid.g O) ∪ (h.grid.g R')))) ⊆ E) (hl : finrank F₃ L' = 2)
    (he : byCols L' ≤ hull b E) : 8 ≤ width b E := by
  by_contra! hbad
  have hv := perp_anti he
  rw [perp_cols] at hv
  have := h.formula.cycle.flip.panel_pencil_cols h.count (normal_line hl) (flip_subset hv)
    (by rw [turn_dim];have := dim_perp_hull b E;omega) (s := Eᶜ) (by rw [flip_active];exact perp_scope _ _)
  have := ncard_parts E;have := h.count;have := g.fifteen.ge.trans (Set.ncard_mono hS)
  omega

theorem square_on (he : (excess c P (h.grid.g R)) = (rectangle L' P)) (hl : finrank F₃ L' = 2) :
    Five.Square c a b (t ∪ ((h.grid.g L) ∪ ((h.grid.g O) ∪ (h.grid.g R')))) L' P ∧ width a (t ∪ ((h.grid.g L) ∪ ((h.grid.g O) ∪ (h.grid.g R')))) = 8 ∧ width b (t ∪ ((h.grid.g L) ∪ ((h.grid.g O) ∪ (h.grid.g R')))) = 8 := by
  have hs : active c (rectangle L' P) = (t ∪ ((h.grid.g L) ∪ ((h.grid.g O) ∪ (h.grid.g R')))) := he ▸ g.scope
  have hc := h.formula.cycle.cycle.computes hs.le
  have ha := g.left_input Set.subset_union_right (h.widths.2.ge.trans (hull_mono a Set.subset_union_left))
  have hb := g.right_input (Set.Subset.refl _) hl (hc.has_plane hl inf_le_left
    (by rw [rect_dim hl,h.plane]))
  have hh := (square_lb I hl h.plane).joint hc hs.ge inf_le_left inf_le_right
  rw [hl,h.plane] at hh
  have := g.fifteen
  exact ⟨⟨hl,h.plane,hc,hs.ge,by omega⟩,by omega,by omega⟩

theorem row_escape : ∃ A ∈ perp (hull a ((h.grid.g L) ∪ ((h.grid.g O) ∪ (h.grid.g R')))), ∃ p ∈ P, p ᵥ* A ≠ 0 := by
  by_contra! hbad
  have hh : perp (hull a ((h.grid.g L) ∪ ((h.grid.g O) ∪ (h.grid.g R')))) ≤ byCols (normal P) := by
    refine fun A hA => mem_cols.mpr fun i => normal_mem.mpr fun p hp => ?_
    rw [dotProduct_comm]
    exact congrFun (hbad A hA p hp) i
  have hv := perp_anti hh
  rw [perp_cols,normal_normal,perp_perp] at hv
  have := (g.left_input (Set.Subset.refl _) hv).trans (width_le _ _)
  rw [g.seven] at this;omega

theorem interior_plane (he : (excess c P (h.grid.g R)) = (rectangle L' P)) (hl : finrank F₃ L' = 2)
    (hu : Q ≤ L') : 4 ≤ finrank F₃ ((hull b t) ⊓ byCols L' : Family F₃) := by
  obtain ⟨y,hy,hy'⟩ := outside (A := L') (B := Q) (by rw [hl,h.line];omega)
  obtain ⟨A,hA,p,hp,hp'⟩ := g.row_escape
  let X := dy y (p ᵥ* A)
  have hn : X ∉ (byCols Q) := by
    intro hh
    have hu := cPart_le.mpr hh
    unfold X at hu
    rw [cPart_dy hp'] at hu
    exact hy' (hu (mem_span_singleton_self _))
  have hx : X ∈ (hull b t) := by
    have hc := h.formula.cycle.cycle.inter_product (seen_active c (dy_rect hy hp)) (Set.Subset.refl (seen a A))
    rw [← he,g.scope,dy,vecMulVec_mul] at hc
    exact hull_mono _ (fun j hj => hj.1.resolve_right (fun hm => hj.2 (mem_perp_hull.mp hA j hm))) hc
  have hi : (byCols Q) ≤ byCols L' := fun _ hX => cPart_le.mp ((cPart_le.mpr hX).trans hu)
  have hh := finrank_mono (sup_le (le_inf h.inside_left hi)
    ((span_singleton_le_iff_mem _ _).mpr (show X ∈ (hull b t) ⊓ byCols L' from ⟨hx,dy_cols hy _⟩)))
  rw [finrank_sup_span_singleton hn,cols_dim,h.line] at hh
  exact hh

theorem exterior_value (he : (excess c P (h.grid.g R)) = (rectangle L' P)) (hl : finrank F₃ L' = 2)
    (hu : Q ≤ L') : ∃ i ∈ ((h.grid.g L) ∪ ((h.grid.g O) ∪ (h.grid.g R'))), b i ∉ byCols L' := by
  by_contra! hn
  have hh : hull b (t ∪ ((h.grid.g L) ∪ ((h.grid.g O) ∪ (h.grid.g R')))) ≤ (hull b t) ⊔ byCols L' := by
    rw [hull_union_eq];exact sup_le_sup_left (hull_le.mpr hn) _
  have ht := finrank_mono hh
  have he' := Submodule.finrank_sup_add_finrank_inf_eq (hull b t) (byCols L')
  rw [← width,h.widths.1,cols_dim,hl] at he'
  rw [← width,(g.square_on he hl).2.2] at ht
  have := g.interior_plane he hl hu
  omega

omit g in
theorem least_rows (h : (Scene a b c t P Q q γ)) : LeastSupport c (byRows P) := by
  intro a' b' c' h'
  have hu : hull a' (active a' (byRows P))ᶜ ≤ byCols (normal P) := by
    rw [← perp_rows];exact hull_le.mpr fun _ hi => inactive.mp hi
  have hh := Residual.col_cap h' h.count (normal_line h.plane) hu
  have he := h.grid.b_off
  rw [h.measure,read_zero] at he
  have := h.off_size.ge.trans (Set.ncard_mono he)
  have := ncard_parts (active c (byRows P));have := ncard_parts (active a' (byRows P))
  omega

omit g [Fintype I] in
theorem one_cell (hi : i ∈ active a S) (hu : E ⊆ cell a S i) :
    readWidth a S E ≤ 1 := by
  have hl : cut a S i ≤ S ⊓ perp (hull a E) := by
    refine le_inf inf_le_left (fun X hX => mem_perp_hull.mpr ?_)
    exact fun j hj => not_not.mp fun hm => (hu hj).2 ⟨_,hX,hm⟩
  have hm := finrank_mono hl;have := dim_cut a S hi;have := read_sum a S E
  unfold cut at hm;omega

omit g [Fintype I] in
theorem together (hi : i ∈ active a S) (hj : j ∈ active a S) (hi' : i ∈ E)
    (hj' : j ∈ E) (hd : readWidth a S E ≤ 1) : j ∈ cell a S i := by
  refine ⟨hj,?_⟩
  rintro ⟨X,hX,hjX⟩
  have hh : 1 ≤ readWidth a S {i} :=
    Nat.one_le_iff_ne_zero.mpr fun h => (read_zero _ _ _).mp h rfl hi
  have := read_near hjX hX.1 hj' (Set.singleton_subset_iff.mpr hi')
    (Set.disjoint_singleton_left.mpr fun hm => hm hX.2)
  omega

theorem short_free (hu : E ⊆ ((h.grid.g L) ∪ ((h.grid.g O) ∪ (h.grid.g R')))) (hd : h.grid.b E ≤ 1) : width a E = E.ncard := by
  have ht := h.pair_capacity (hu.trans g.outer_marks) hd
  refine le_antisymm (width_le _ _) (le_of_not_gt fun hn => ?_)
  obtain ⟨i,hi⟩ := (Set.ncard_pos (Set.toFinite E)).mp (Nat.zero_le _ |>.trans_lt hn)
  have hv := finrank_mono ((span_singleton_le_iff_mem _ _).mpr (mem_hull a hi))
  rw [finrank_span_singleton (h.formula.live22 h.count _),← width] at hv
  obtain ⟨j,k,hj,hk,hjk⟩ := (Set.one_lt_ncard_iff (s := E)).mp (hv.trans_lt hn)
  have ha := hu.trans (g.outer_active.trans (active_mono _ inf_le_left))
  rw [h.measure] at hd
  have hp := (least_rows h).apart h.formula.cycle.cycle (ha hj) (together (ha hj) (ha hk) hj hk hd) hjk
  have hm := finrank_mono (sup_le ((span_singleton_le_iff_mem _ _).mpr (mem_hull a hk))
    ((span_singleton_le_iff_mem _ _).mpr (mem_hull a hj)))
  rw [hp.dim,← width] at hm
  omega

theorem full_private (hn : ¬ h.small R) : ∃ X, Seed a b c t (h.grid.g R) P Q X := by
  obtain ⟨E,he,X,hX,hb⟩ := h.representative g.first (h.at_big g.first g.ra).2.1.ge
  by_cases hh : E = (h.grid.g R)
  · exact ⟨X,hh ▸ hX⟩
  have ht := Nat.lt_of_not_ge (fun hm => hh (Set.eq_of_subset_of_ncard_le he hm))
  rw [← FyArray.m,g.ra] at ht
  obtain ⟨hw,hd⟩ := hX.direct (by omega)
  obtain ⟨y,p,hp⟩ := hX.dyad h.base h.base0 hd
  exact (hn ⟨E,he,y,p,hp,by have := hX.length;omega,hw⟩).elim

theorem private_in (hs : Seed a b c t (h.grid.g L) P Q X) : X ∈ (excess c P (h.grid.g R)) := by
  refine ⟨hs.test,mem_perp_hull.mpr fun i hi => not_not.mp fun hm => ?_⟩
  exact Set.disjoint_left.mp (h.grid.g_disj g.ab) hi (hs.support'.le ⟨hm,hi.1⟩)

theorem second_only (hn : ¬h.small L) (hi : i ∈ (h.grid.g L)) :
    cell c (excess c P (h.grid.g R)) i ⊆ (h.grid.g L) := by
  obtain ⟨X,hs⟩ := g.flip.full_private hn
  intro j hj
  have ht : j ∉ t := by
    intro ht
    obtain ⟨Z,hZ,hz⟩ := h.scope.ge ht
    have hu : Z ∈ (excess c P (h.grid.g R)) := ⟨hZ.2,mem_perp_hull.mpr fun _ hl => not_not.mp fun hm =>
      hl.1 (h.scope.le ⟨_,hZ,hm⟩)⟩
    exact hi.1 (h.scope.le ⟨_,hZ,cell_seen hu hz ((cell_eq hj).le (in_cell (g.outer_active (Or.inl hi))))⟩)
  exact hs.support'.le ⟨cell_seen (g.private_in hs) (hs.support'.ge hi).1 hj,ht⟩

theorem cell_short (hn : ¬h.small L) (hu : E ⊆ ((h.grid.g L) ∪ ((h.grid.g O) ∪ (h.grid.g R'))))
    (hs : ∀ i ∈ E, ∀ j ∈ E, Five.same c (excess c P (h.grid.g R)) i j) : E.ncard ≤ 3 := by
  by_cases he : (E ∩ (h.grid.g L)).Nonempty
  · obtain ⟨i,hi,hl⟩ := he
    have ha := g.outer_active (hu hi)
    have hc : E ⊆ cell c (excess c P (h.grid.g R)) i := fun j hj => Five.same_cell_mem (hs _ hi j hj) (in_cell ha)
    have hm := one_cell ha hc
    rw [g.on_second (hc.trans (g.second_only hn hl))] at hm
    exact (h.pair_capacity (hu.trans g.outer_marks) hm).trans (by decide)
  have hc : E ⊆ ((h.grid.g O) ∪ (h.grid.g R')) := fun i hi => (hu hi).resolve_left fun hl => he ⟨_,hi,hl⟩
  apply (Set.ncard_mono hc).trans
  rw [Set.ncard_union_eq (h.grid.g_disj g.cd),← FyArray.m,← FyArray.m,g.rc,g.rd]

section

open Hyper Five

omit g in
theorem split_test (hf : Formula a b c) (H : Square a b c s P Q)
    (hs : active a (rectangle P Q) = s) (hc : width c s = 8)
    (ht : s ∩ active c (perp (byCols P)) = E) (hd : E.ncard = 7)
    (hm : ∀ F ⊆ E, (∀ i ∈ F, ∀ j ∈ F, same a (rectangle P Q) i j) → F.ncard ≤ 3) (i : I) :
    byCols (normal Q) ≤
      (byCols (normal Q) ⊓ perp (hull b (s \ cell a (rectangle P Q) i))) ⊔
      (byCols (normal Q) ⊓ perp (hull b (cell a (rectangle P Q) i))) := by
  let f := extension F₃
  refine split_down f ((H.extend f).split ?_) hs _
  refine rigid_of_many f hf H (S := rectangle P Q) inf_le_left ?_ ?_ ?_
  · rw [hs];exact Set.inter_subset_left
  · rw [ht];exact hm
  rw [ht,hd,hc]
  decide

omit g [Fintype I] in
theorem turn_same (ha : same (flipList a) (turn S) i j) : same a S i j := by
  intro X hx
  have hh := ha Xᵀ (turn_mem.mpr (by rwa [transpose_transpose]))
  have he (k : I) : trace (flipList a k * Xᵀ) = trace (a k * X) := by
    change trace ((a k)ᵀ * Xᵀ) = _
    rw [← transpose_mul,trace_transpose,trace_mul_comm]
  rwa [he,he] at hh

omit g in
theorem turned (P Q : Lines F₃) : rectangle Q P = turn (rectangle P Q) := by
  apply le_antisymm
  · exact fun _ hx => turn_mem.mpr ⟨flip_cols.mpr hx.2,flip_rows.mpr hx.1⟩
  exact fun _ hx => ⟨flip_rows.mp (turn_mem.mp hx).2,flip_cols.mp (turn_mem.mp hx).1⟩

theorem reverse_split (he : (excess c P (h.grid.g R)) = (rectangle L' P)) (hl : finrank F₃ L' = 2)
    (hn : ¬h.small L) (i : I) :
    byCols (normal L') ≤
      (byCols (normal L') ⊓ perp (hull (flipList b) ((t ∪ ((h.grid.g L) ∪ ((h.grid.g O) ∪ (h.grid.g R')))) \ cell (flipList c) (turn (excess c P (h.grid.g R))) i))) ⊔
      (byCols (normal L') ⊓ perp (hull (flipList b) (cell (flipList c) (turn (excess c P (h.grid.g R))) i))) := by
  have hf := h.formula.cycle.cycle.flip
  have ht : rectangle P L' = turn (excess c P (h.grid.g R)) := by rw [he];exact turned L' P
  have hs : active (flipList c) (rectangle P L') = (t ∪ ((h.grid.g L) ∪ ((h.grid.g O) ∪ (h.grid.g R')))) := by rw [ht,flip_active,g.scope]
  have hw := g.square_on he hl
  have hh : Square (flipList c) (flipList b) (flipList a) (t ∪ ((h.grid.g L) ∪ ((h.grid.g O) ∪ (h.grid.g R')))) P L' := by
    refine ⟨h.plane,hl,hf.computes hs.le,hs.ge,?_⟩
    rw [flip_width,flip_width,hw.2.1,hw.2.2,g.fifteen]
  have ha : (t ∪ ((h.grid.g L) ∪ ((h.grid.g O) ∪ (h.grid.g R')))) ∩ active (flipList a) (perp (byCols P)) = ((h.grid.g L) ∪ ((h.grid.g O) ∪ (h.grid.g R'))) := by
    rw [perp_cols,← turn_cols,flip_active,h.support]
    exact Set.Subset.antisymm (fun _ hi => hi.1.resolve_left hi.2) (fun _ hi => ⟨.inr hi,g.outer_in hi⟩)
  rw [← ht]
  refine split_test hf hh hs (by rw [flip_width,hw.2.1]) ha g.seven ?_ i
  intro E hu hE
  rw [ht] at hE
  exact g.cell_short hn hu (fun i hi j hj => turn_same (hE i hi j hj))

theorem hit (he : (excess c P (h.grid.g R)) = (rectangle L' P)) (hl : finrank F₃ L' = 2)
    (hn : ¬h.small L) (hi : i ∈ ((h.grid.g L) ∪ ((h.grid.g O) ∪ (h.grid.g R')))) (hb : b i ∉ byCols L') :
    ∃ V ∈ perp (byCols L'), i ∈ seen b V ∧ seen b V ∩ (t ∪ ((h.grid.g L) ∪ ((h.grid.g O) ∪ (h.grid.g R')))) ⊆ cell c (excess c P (h.grid.g R)) i := by
  have ha : i ∈ active b (perp (byCols L')) :=
    by_contra fun hm => hb (by have := inactive.mp hm;rwa [perp_perp] at this)
  rw [← flip_active,perp_cols,turn_rows] at ha
  obtain ⟨Y,hY,hY'⟩ := ha
  obtain ⟨U,hU,W,hW,rfl⟩ := mem_sup.mp (g.reverse_split he hl hn i hY)
  have hc : i ∈ active (flipList c) (turn (excess c P (h.grid.g R))) := by rw [flip_active];exact g.outer_active hi
  have hw := mem_perp_hull.mp hW.2 _ (in_cell hc)
  refine ⟨Uᵀ,by rw [perp_cols];exact flip_rows.mpr hU.1,?_,?_⟩
  · rw [← seen_transpose,transpose_transpose]
    exact fun hm => hY' (by rw [Matrix.mul_add,trace_add,hw,hm,add_zero])
  rw [← seen_transpose,transpose_transpose]
  exact fun j hj => (turn_cell c (excess c P (h.grid.g R)) i).le (by_contra fun hm =>
    hj.1 (mem_perp_hull.mp hU.2 _ ⟨hj.2,hm⟩))

end

theorem exterior_cell (hi : i ∈ ((h.grid.g L) ∪ ((h.grid.g O) ∪ (h.grid.g R')))) : cell c (excess c P (h.grid.g R)) i ⊆ tᶜ := by
  intro j hj ht
  obtain ⟨Z,hZ,hz⟩ := h.scope.ge ht
  have hu : Z ∈ (excess c P (h.grid.g R)) := ⟨hZ.2,mem_perp_hull.mpr fun _ hl => not_not.mp fun hm =>
    hl.1 (h.scope.le ⟨_,hZ,hm⟩)⟩
  exact g.outer_in hi (h.scope.le ⟨_,hZ,cell_seen hu hz ((cell_eq hj).le (in_cell (g.outer_active hi)))⟩)

theorem forced (he : (excess c P (h.grid.g R)) = (rectangle L' P)) (hl : finrank F₃ L' = 2)
    (hn : ¬h.small L) (hi : i ∈ ((h.grid.g L) ∪ ((h.grid.g O) ∪ (h.grid.g R')))) (hb : b i ∉ byCols L') :
    ∃ E ⊆ ((h.grid.g L) ∪ ((h.grid.g O) ∪ (h.grid.g R'))), E ⊆ cell c (excess c P (h.grid.g R)) i ∧ (∀ j ∈ E, b j ∉ byCols L') ∧ width a E < E.ncard := by
  obtain ⟨V,hV,hv,hv'⟩ := g.hit he hl hn hi hb
  obtain ⟨Z,hZ,hz⟩ := g.outer_active hi
  have h₀ := g.scope.le.trans (Set.Subset.refl _)
  have hc : seen b V ∩ seen c Z ⊆ cell c (excess c P (h.grid.g R)) i :=
    fun _ hj => hv' ⟨hj.1,h₀ ⟨_,hZ,hj.2⟩⟩
  refine ⟨_,?_,hc,fun j hj h => hj.1 ((trace_mul_comm _ _).trans (mem_perp.mp hV _ h)),?_⟩
  · exact fun _ hj => (g.scope.le ⟨_,hZ,hj.2⟩).resolve_left (g.exterior_cell hi (hc hj))
  exact h.formula.cycle.inter_relation (Set.Subset.refl _) ⟨hv,hz⟩ (perp_cols_mul hV (he.le hZ).1)

theorem no_square (he : (excess c P (h.grid.g R)) = (rectangle L' P)) (hl : finrank F₃ L' = 2)
    (hu : Q ≤ L') (hn : ¬h.small L) : False := by
  have hm : (hull b (h.grid.g L)) ≤ byCols L' := by
    refine hull_le.mpr fun i hi => by_contra fun hb => ?_
    obtain ⟨E,he',hc,_,hw⟩ := g.forced he hl hn (Or.inl hi) hb
    have hh := one_cell (g.outer_active (Or.inl hi)) hc
    rw [g.on_second (hc.trans (g.second_only hn hi))] at hh
    exact (g.short_free he' hh).not_lt hw
  have hm' := g.flip.middle_line.2.trans hm
  obtain ⟨i,hi,hb⟩ := g.exterior_value he hl hu
  obtain ⟨E,he',_,hb',hw⟩ := g.forced he hl hn hi hb
  have hs : E ⊆ (h.grid.g O) := by
    intro j hj
    rcases he' hj with hj'|hj'|hj'
    · exact (hb' j hj (hm (mem_hull b hj'))).elim
    · exact hj'
    exact (hb' j hj (hm' (mem_hull b hj'))).elim
  exact (g.short_free he' ((h.grid.bmono hs).trans g.small_sizes.1.le)).not_lt hw

theorem nonsmall : ¬ h.small R := by
  intro hs
  have hn : ¬h.small L := fun ht => h.two_only g.first g.second hs ht g.ab
  obtain ⟨E,_,y,p,hg⟩ := id hs
  obtain ⟨i,j,r,x,link⟩ := hg.link
  obtain ⟨hr,hx⟩ := h.four_lit h.count_four g.first link hs
  obtain ⟨m,hm,hm0⟩ := nonzero_of_dim (A := R) (h.grid.point_dim g.first).ge
  obtain ⟨n,hn0,hY,hq⟩ := h.tilted g.first hm hm0 (h.at_big g.first g.ra).2.2.1.ge
  have hv := h.square hY hq
    (fun he => hr ((transverse_vector (h.grid.point_dim g.first) hm hm0).mpr he))
    (fun he => hx ((transverse_vector (h.grid.point_dim g.first) hm hm0).mpr he)) link
  have hl := plane_normal (finrank_span_singleton (K := F₃) hn0)
  have he := h.matched g.first g.ra hv hl
  refine g.no_square he hl ?_ hn
  rw [← hg.basis]
  exact (span_singleton_le_iff_mem _ _).mpr ((transverse_vector (finrank_span_singleton hn0)
    (mem_span_singleton_self _) hn0).mpr hq)

theorem no_rectangle (he : (excess c P (h.grid.g R)) ≤ byCols L') (hl : finrank F₃ L' = 2) : False := by
  have hu : Q ≤ L' := by
    obtain ⟨p,hp,hp0⟩ := nonzero_of_dim (A := P) (by rw [h.plane];decide)
    intro y hy
    have hh : dy y p ∈ (excess c P (h.grid.g R)) := ⟨dy_rows hp _,mem_perp_hull.mpr fun _ hj => not_not.mp fun hm =>
      hj.1 (h.scope.le ⟨_,dy_rect hy hp,hm⟩)⟩
    have hv := cPart_le.mpr (he hh)
    rw [cPart_dy hp0] at hv
    exact hv (mem_span_singleton_self _)
  exact g.no_square (h.matched g.first g.ra (le_inf he inf_le_left) hl) hl hu g.flip.nonsmall

theorem wide : finrank F₃ (leftDirs (excess c P (h.grid.g R))) = 3 := by
  have he : finrank F₃ (leftDirs (excess c P (h.grid.g R))) ≤ 3 := (finrank_le _).trans dimV.le
  have hl : (excess c P (h.grid.g R)) ≤ byCols (leftDirs (excess c P (h.grid.g R))) := left_min.mp le_rfl
  have hd : finrank F₃ (excess c P (h.grid.g R)) ≤ 3 * finrank F₃ (leftDirs (excess c P (h.grid.g R))) := by
    rw [← cols_dim];exact finrank_mono hl
  have hh := h.length (h.grid.g R)
  change h.grid.a R + _ = 6 at hh
  have := h.at_big g.first g.ra
  refine le_antisymm he (le_of_not_gt fun hn => ?_)
  have he' : finrank F₃ (leftDirs (excess c P (h.grid.g R))) = 2 := by omega
  exact g.no_rectangle hl he'

theorem projected : width b (t ∪ (h.grid.g R)) = 8 ∧ ((hull b t) ⊓ (hull b (h.grid.g R)) : Family F₃) = ⊥ := by
  have hh : 9 ≤ width b (t ∪ ((h.grid.g R) ∪ ((h.grid.g O) ∪ (h.grid.g R')))) := by
    have := (h.formula.cycle.cycle.computes g.flip.scope.le).left_dim
    rw [g.flip.wide] at this
    exact this
  have hu : (hull b (h.grid.g R')) ≤ hull b (t ∪ (h.grid.g R)) := g.middle_line.2.trans (hull_mono b Set.subset_union_right)
  have he : (hull b (h.grid.g R')) ≤ (hull b (t ∪ (h.grid.g R))) ⊓ (hull b ((h.grid.g O) ∪ (h.grid.g R'))) := le_inf hu (hull_mono b Set.subset_union_right)
  have hm := finrank_mono he
  rw [← width,g.small_sizes.2.2.2.2.2] at hm
  have hv := Submodule.finrank_sup_add_finrank_inf_eq (hull b (t ∪ (h.grid.g R))) (hull b ((h.grid.g O) ∪ (h.grid.g R')))
  rw [← hull_union_eq,Set.union_assoc,← width,← width,← width,g.end_line.1] at hv
  have hw := Submodule.finrank_sup_add_finrank_inf_eq (hull b t) (hull b (h.grid.g R))
  rw [← hull_union_eq,← width,← width,← width,h.widths.1,(h.at_big g.first g.ra).2.2.2] at hw
  exact ⟨by omega,Submodule.finrank_eq_zero.mp (by omega)⟩

theorem private_dyad : ∃ y p, (Cross a b c t (h.grid.g R) P Q q y p) := by
  obtain ⟨X,hX⟩ := g.full_private g.nonsmall
  exact hX.dyad h.base h.base0 g.projected.2

theorem full_relation (hg : (Cross a b c t (h.grid.g R) P Q q y p)) (hi : i ∈ (h.grid.g R)) : width b ((h.grid.g R) \ {i}) = ((h.grid.g R) \ {i}).ncard := by
  obtain ⟨A,hA,hA'⟩ := h.support.ge hi.1
  have h₀ : (dy y p) * A = 0 := perp_cols_mul (by rw [perp_cols,normal_normal];exact hg.test) hA
  have hs : (seen c (dy y p)) ∩ seen a A ⊆ (h.grid.g R) := fun _ hj =>
    hg.support'.le ⟨hj.1,h.support.le ⟨_,hA,hj.2⟩⟩
  have hh : b i ∈ hull b ((h.grid.g R) \ {i}) := by
    by_contra hn
    obtain ⟨B,hB,hB'⟩ := separator hn
    have he := h.formula.cycle.cycle (dy y p) A B
    rw [h₀,zero_mul,trace_zero,Finset.sum_eq_single_of_mem i (mem_univ i)] at he
    · exact mul_ne_zero (mul_ne_zero (hg.support'.ge hi).1 hA') hB' he.symm
    intro j _ hj
    by_cases hz : trace (c j * (dy y p)) * trace (a j * A) = 0
    · rw [hz,zero_mul]
    rw [mem_perp_hull.mp hB _ ⟨hs (not_or.mp (mt mul_eq_zero.mpr hz)),hj⟩,mul_zero]
  have hv : (hull b (h.grid.g R)) ≤ hull b ((h.grid.g R) \ {i}) := by
    refine hull_le.mpr fun j hj => ?_
    by_cases he : j = i
    · subst j;exact hh
    exact mem_hull _ ⟨hj,he⟩
  have hu := finrank_mono hv
  rw [← width,← width,(h.at_big g.first g.ra).2.2.2] at hu
  refine le_antisymm (width_le _ _) ?_
  rw [Set.ncard_sdiff_singleton_of_mem hi,← FyArray.m,g.ra]
  exact hu

theorem private_zero (hg : (Cross a b c t (h.grid.g R) P Q q y p)) (hi : i ∈ (h.grid.g R))
    (hA : p ᵥ* A = 0) (hA' : i ∉ seen a A) : Disjoint (h.grid.g R) (seen a A) := by
  have he : (dy y p) * A ∈ (hull b t) := by rw [dy,vecMulVec_mul,hA,vecMulVec_zero];exact zero_mem _
  have hs : (seen c (dy y p)) ∩ seen a A ⊆ ((h.grid.g R) \ {i}) ∪ t := by
    intro j hj
    by_cases hm : j ∈ t
    · exact .inr hm
    exact .inl ⟨hg.support'.le ⟨hj.1,hm⟩,fun hn => hA' ((show j = i from hn) ▸ hj.2)⟩
  have hd : (hull b ((h.grid.g R) \ {i}) ⊓ (hull b t) : Family F₃) = ⊥ := by
    rw [inf_comm];exact le_bot_iff.mp ((inf_le_inf_left _ (hull_mono b Set.sdiff_subset)).trans hg.splits.le)
  exact Set.disjoint_left.mpr fun j hj hj' => (g.full_relation hg hi).not_lt
    (isolated_label h.formula.cycle.cycle ⟨(hg.support'.ge hj).1,hj'⟩ he hs
      ⟨hj,fun hn => hA' ((show j = i from hn) ▸ hj')⟩ hd)

theorem private_product (hg : (Cross a b c t (h.grid.g R) P Q q y p)) (hA : p ᵥ* A = 0) (hZ : Z ∈ (excess c P (h.grid.g O))) : Z * A ∈ (hull b (t ∪ (h.grid.g L))) := by
  obtain ⟨i,hi⟩ := h.grid.point_nonempty g.first
  obtain ⟨B,hB,hB'⟩ := h.support.ge hi.1
  let d := trace (a i * A) / trace (a i * B)
  let C := A - d • B
  have hh : ∀ X ∈ (byRows P), X * B = 0 := fun _ hX =>
    perp_cols_mul (by rw [perp_cols,normal_normal];exact hX) hB
  have hb : p ᵥ* B = 0 := by
    have hu := hh _ hg.test
    rw [dy,vecMulVec_mul,vecMulVec_eq_zero] at hu
    exact hu.resolve_left hg.fresh0
  have he : p ᵥ* C = 0 := by
    unfold C;rw [vecMul_sub,vecMul_smul,hA,hb,smul_zero,sub_zero]
  have hm : i ∉ seen a C := by
    intro hm
    exact hm (by rw [show C = A - d • B from rfl,Matrix.mul_sub,trace_sub,
      Matrix.mul_smul,trace_smul,smul_eq_mul,show d * trace (a i * B) = _ from div_mul_cancel₀ _ hB',sub_self])
  have hd := g.private_zero hg hi he hm
  have hu : Z * C = Z * A := by unfold C;rw [Matrix.mul_sub,Matrix.mul_smul,hh _ hZ.1,smul_zero,sub_zero]
  rw [← hu]
  have hv := h.formula.cycle.cycle.inter_product (Set.Subset.refl (seen c Z)) (Set.Subset.refl (seen a C))
  refine (hull_le.mpr ?_) hv
  intro j hj
  rcases h.covered hZ.1 hj.1 with ht|ht
  · exact mem_hull b (Or.inl ht)
  rcases g.full_cover.le ht with hr|hl|ho|hf
  · exact (Set.disjoint_left.mp hd hr hj.2).elim
  · exact mem_hull b (Or.inr hl)
  · exact (hj.1 (mem_perp_hull.mp hZ.2 _ ho)).elim
  exact hull_mono b Set.subset_union_right (g.flip.middle_line.2 (mem_hull b hf))

theorem normal_witness (hg : (Cross a b c t (h.grid.g R) P Q q y p)) :
    ∃ m n, m ≠ 0 ∧ n ≠ 0 ∧ dy m n ∈ perp (hull b (t ∪ (h.grid.g R))) ∧ (normal (F₃ ∙ n)) = (Q ⊔ F₃ ∙ y : Lines F₃) := by
  have he := dim_perp_hull b (t ∪ (h.grid.g R))
  rw [g.projected.1] at he
  obtain ⟨Y,hY,hY0⟩ := nonzero_of_dim (A := perp (hull b (t ∪ (h.grid.g R)))) (by omega)
  have hl : finrank F₃ (Q ⊔ F₃ ∙ y : Lines F₃) = 2 := by rw [finrank_sup_span_singleton hg.fresh,h.line]
  have hv : byCols (Q ⊔ F₃ ∙ y : Lines F₃) ≤ (hull b (t ∪ (h.grid.g R))) := by
    have hc := hg.crossing;rw [cPart_dy hg.along0] at hc;exact hc
  obtain ⟨n,hn,hn'⟩ := line_shape (normal_line hl)
  have hh := flip_cols.mpr (perp_hull_le_rows hv hY)
  rw [hn',← fan_eq] at hh
  obtain ⟨m,hm⟩ := hh
  change dy n m = Yᵀ at hm
  have hh : dy m n = Y := by rw [← transpose_transpose Y,← hm,dy,transpose_vecMulVec]
  refine ⟨m,n,?_,hn,hh.symm ▸ hY,by rw [← hn',normal_normal]⟩
  rintro rfl
  exact hY0 (by rw [← hh,dy];simp)

theorem forward (hg : (Cross a b c t (h.grid.g R) P Q q y p)) (hm : m ≠ 0) (hY : dy m n ∈ perp (hull b (t ∪ (h.grid.g L))))
    (hZ : Z ∈ (excess c P (h.grid.g O))) : n ᵥ* Z ∈ (F₃ ∙ p) := by
  have hh : dy m n * Z ∈ byRows (F₃ ∙ p) := by
    rw [← perp_perp (byRows (F₃ ∙ p))]
    refine mem_perp.mpr fun A hA => ?_
    have hp : p ᵥ* A = 0 := by
      rw [perp_rows] at hA
      funext i
      exact (dotProduct_comm _ _).trans (normal_mem.mp (mem_cols.mp hA i) _ (mem_span_singleton_self _))
    rw [Matrix.mul_assoc]
    exact mem_perp.mp hY _ (g.private_product hg hp hZ)
  rw [dy,vecMulVec_mul] at hh
  exact (dy_rows_iff hm).mp hh

omit g in
theorem test_row (hn : n ≠ 0) : ∃ y, n ⬝ᵥ y ≠ 0 := by
  by_contra! hh
  have he : n ∈ normal (⊤ : Lines F₃) := normal_mem.mpr fun y _ => hh y
  have hm := normal_dim (⊤ : Lines F₃)
  rw [finrank_top,dimV] at hm
  exact hn ((Submodule.mem_bot _).mp ((Submodule.finrank_eq_zero.mp
    (show finrank F₃ (normal (⊤ : Lines F₃)) = 0 by omega)).le he))

theorem flag (hg : (Cross a b c t (h.grid.g R) P Q q y p)) (hm : m ≠ 0) (hn : n ≠ 0) (hY : dy m n ∈ perp (hull b (t ∪ (h.grid.g L))))
    (hZ : Z ∈ (byRows P)) : Z ∈ (excess c P (h.grid.g O)) ↔ n ᵥ* Z ∈ (F₃ ∙ p) := by
  let S := (byRows P ⊓ (byRows (F₃ ∙ p)).comap (LinearMap.mulLeft F₃ (dy m n)) : Family F₃)
  have hi (X : M F₃) : X ∈ S ↔ X ∈ (byRows P) ∧ n ᵥ* X ∈ (F₃ ∙ p) := by
    change X ∈ (byRows P) ∧ dy m n * X ∈ byRows (F₃ ∙ p) ↔ _
    rw [dy,vecMulVec_mul]
    exact and_congr_right (fun _ => dy_rows_iff hm)
  have hs : (excess c P (h.grid.g O)) ≤ S := fun X hX => (hi X).mpr ⟨hX.1,g.forward hg hm hY hX⟩
  have ht : S < (byRows P) := by
    refine lt_of_le_not_ge inf_le_left fun hu => ?_
    obtain ⟨v,hv⟩ := test_row hn
    obtain ⟨r,hr,hr'⟩ := outside (A := P) (B := (F₃ ∙ p)) (by rw [h.plane,finrank_span_singleton hg.along0];decide)
    have hh := ((hi _).mp (hu (dy_rows hr v))).2
    rw [dy,vecMul_vecMulVec] at hh
    exact hr' ((smul_mem_iff _ hv).mp hh)
  have hr := Submodule.finrank_lt_finrank_of_lt ht
  rw [rows_dim,h.plane] at hr
  have hh := h.length (h.grid.g O)
  rw [show h.grid.b (h.grid.g O) = 1 from g.small_sizes.1] at hh
  have he := Submodule.eq_of_le_of_finrank_le hs (by omega)
  rw [he,hi,and_iff_right hZ]

theorem line_visible (hg : (Cross a b c t (h.grid.g R) P Q q y p)) (hg' : (Cross a b c t (h.grid.g L) P Q q y' p')) : y' ∈ (Q ⊔ F₃ ∙ y : Lines F₃) ∧ p ∈ F₃ ∙ p' := by
  obtain ⟨m,n,hm,hn,hY,he⟩ := g.normal_witness hg
  obtain ⟨f,d₁,hf,hd,hB,he'⟩ := g.flip.normal_witness hg'
  obtain ⟨v,hv⟩ := test_row hn
  have hp : p ∈ F₃ ∙ p' := by
    have hu := dy_rows hg.along v
    have hh := g.flip.forward hg' hm hY ((g.flag hg hf hd hB hu).mpr (by
      rw [dy,vecMul_vecMulVec]
      exact smul_mem _ _ (mem_span_singleton_self _)))
    rw [dy,vecMul_vecMulVec] at hh
    exact (smul_mem_iff _ hv).mp hh
  refine ⟨?_,hp⟩
  have h₀ : d₁ ⬝ᵥ y' = 0 := (transverse_vector (finrank_span_singleton hd)
    (mem_span_singleton_self _) hd).mp (he'.ge (mem_sup_right (mem_span_singleton_self _)))
  rw [← he]
  refine (transverse_vector (finrank_span_singleton hn) (mem_span_singleton_self _) hn).mpr ?_
  by_contra ht
  obtain ⟨r,hr,hr'⟩ := outside (A := P) (B := F₃ ∙ p')
    (by rw [h.plane,finrank_span_singleton hg'.along0];decide)
  have hh := g.flip.forward hg' hm hY ((g.flag hg hf hd hB (dy_rows hr y')).mpr (by
    rw [dy,vecMul_vecMulVec,h₀,zero_smul];exact zero_mem _))
  rw [dy,vecMul_vecMulVec] at hh
  exact hr' ((smul_mem_iff _ ht).mp hh)

theorem impossible : False := by
  obtain ⟨y,p,hg⟩ := g.private_dyad
  obtain ⟨y',p',hg'⟩ := g.flip.private_dyad
  obtain ⟨hy,hp⟩ := g.flip.line_visible hg' hg
  obtain ⟨v,hv,u,hu,rfl⟩ := mem_sup.mp hy
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp hu
  obtain ⟨d',rfl⟩ := mem_span_singleton.mp (g.line_visible hg hg').2
  obtain ⟨i,hi⟩ := h.grid.point_nonempty g.first
  have h₁ := (hg.support'.ge hi).1
  have h₂ : trace (c i * dy v p') = 0 := not_not.mp fun hm =>
    hi.1 (h.scope.le ⟨_,dy_rect hv hg'.along,hm⟩)
  have h₃ : trace (c i * dy y' p') = 0 := not_not.mp fun hm =>
    Set.disjoint_left.mp (h.grid.g_disj g.ab) hi (hg'.support'.le ⟨hm,hi.1⟩)
  unfold dy at h₂ h₃
  exact h₁ (by rw [dy,vecMulVec_smul,add_vecMulVec,smul_vecMulVec,
    Matrix.mul_smul,Matrix.mul_add,Matrix.mul_smul,trace_smul,trace_add,trace_smul,
    h₂,h₃,smul_zero,add_zero,smul_zero])

end Layout

end Oc.Scene

namespace Oc.Gap

open Pencil

variable {g d f g' w' : Set I} {R Q' L' O : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}
variable (h : Gap a b c t v P Q R L)
include h

theorem triple (hn : ∀ i ∈ t, (Pencil.packet c P Q i).ncard ≠ 5)
    (hn' : ∀ i ∈ v, (Pencil.packet b R L i).ncard ≠ 5) : (t ∩ v).ncard = 3 := by
  obtain ⟨i,hi,j,hj,hne,hb,hb'⟩ := h.left.singles
  have hv := h.single hi hb
  have hjv := h.single hj hb'
  have hu := h.packet_of hi hb hj hb'
  have hiu := in_cell (h.right.scope.ge hv)
  let G := Pencil.packet b R L i
  have hG : G.ncard = 3 := by
    have := (Set.one_lt_ncard_iff (s := G)).mpr ⟨i,j,hiu,hu,hne⟩
    have := h.right.alternatives hv;have := hn' i hv
    unfold G Pencil.packet at *;omega
  obtain ⟨ha,hc⟩ := h.left.single_join hi hj hne hb hb'
  have he : F₃ ∙ c i ⊔ F₃ ∙ c j = hull c G :=
    Submodule.eq_of_le_of_finrank_eq (sup_le ((span_singleton_le_iff_mem _ _).mpr (mem_hull c hiu))
      ((span_singleton_le_iff_mem _ _).mpr (mem_hull c hu)))
      (ha.dim.trans (h.right.part_three hv hG).1.symm)
  have hm : G ⊆ t ∩ v := fun k hk =>
    ⟨hc k (he.ge (mem_hull c hk)),h.right.sub _ hk⟩
  suffices hh : t ∩ v ⊆ G from (congrArg Set.ncard (Set.Subset.antisymm hh hm)).trans hG
  intro k hk
  by_contra hk'
  obtain ⟨X,hx,hx',hx0⟩ := h.cut
  have hseen := h.slice hi hb hx hx' hx0
  have hX := hseen.ge ⟨hk.2,hk'⟩
  have hb₁ : b k ∉ byCols Q := fun he => hk' (h.packet_of hi hb hk.1 he)
  have hd : (Pencil.packet c P Q k).ncard = 3 ∧ Pencil.out b Q (Pencil.packet c P Q k) = 1 := by
    have hd := h.left.alternatives hk.1
    have ht := hn k hk.1
    have hz : Pencil.out b Q (Pencil.packet c P Q k) ≠ 0 :=
      fun hh => hb₁ (h.left.single_read hk.1 hh).2
    omega
  have hl : Pencil.packet c P Q k ⊆ seen b X := by
    intro l hl
    by_contra he
    have hr := read_near hX hx' (in_cell (h.left.scope.ge hk.1)) (Set.singleton_subset_iff.mpr hl)
      (Set.disjoint_left.mpr (by rintro _ rfl;exact he))
    have hz : readWidth b (perp (byCols Q)) {l} = 0 := by
      change _ < Pencil.out b Q (Pencil.packet c P Q k) at hr
      omega
    have hb' : b l ∈ byCols Q := by
      have hh := inactive.mp ((read_zero _ _ _).mp hz (Set.mem_singleton _))
      rwa [perp_perp] at hh
    have he := (h.left.in_single (h.left.sub k hl)).mp hb'
    have hh := hd.1
    rw [show Pencil.packet c P Q k = {l} from (cell_eq hl).trans he,Set.ncard_singleton] at hh
    omega
  rw [hseen] at hl
  have hh := Set.ncard_mono (Set.union_subset hm
    (Set.subset_inter (h.left.sub k) (hl.trans Set.sdiff_subset)))
  have ht : Disjoint G (Pencil.packet c P Q k) :=
    Set.disjoint_right.mpr (fun _ hm => (hl hm).2)
  rw [Set.ncard_union_eq ht,hG,hd.1] at hh
  have := h.at_most
  omega

theorem fourth (H : Pencil a b c w O (normal R)) : 14 ≤ (t ∪ w).ncard := by
  have he : Q ≠ normal R := fun hh =>
    h.proper (by rw [hh,normal_normal])
  have hd : finrank F₃ (Q ⊔ normal R : Lines F₃) = 2 := by
    have := dim_join Q (normal R)
    have := finrank_lt_finrank_of_lt (show Q < Q ⊔ normal R from
      lt_of_le_not_ge le_sup_left (fun hm => he (Submodule.eq_of_le_of_finrank_eq
        (le_sup_right.trans hm) (H.line.trans h.left.line.symm)).symm))
    have := h.left.line;have := H.line;omega
  have hb : (rectangle Q P ⊓ rectangle (normal R) O : Family F₃) = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun X hx => ?_
    by_contra hn
    have hs := rank_nonzero hn
    have hm := Submodule.eq_of_le_of_finrank_le (cPart_le.mpr hx.1.1)
      (by rw [h.left.line,cPart_dim];exact hs)
    have hm' := Submodule.eq_of_le_of_finrank_le (cPart_le.mpr hx.2.1)
      (by rw [H.line,cPart_dim];exact hs)
    exact he (hm.symm.trans hm')
  have hd' := Submodule.finrank_sup_add_finrank_inf_eq (rectangle Q P)
    (rectangle (normal R) O)
  rw [hb,finrank_bot,h.left.dim,H.dim] at hd'
  have hl : rectangle Q P ⊔ rectangle (normal R) O ≤ byCols (Q ⊔ normal R) :=
    sup_le (fun _ hx => cPart_le.mp ((cPart_le.mpr hx.1).trans le_sup_left))
      (fun _ hx => cPart_le.mp ((cPart_le.mpr hx.1).trans le_sup_right))
  exact h.left.caps.four14 h.left.formula.cycle.cycle hd hl (by omega)
    ((active_join _ _ _).trans (Set.union_subset_union h.left.scope.le H.scope.le))

end Oc.Gap

namespace Oc

def Blocked (I : Type) [Fintype I] : Prop :=
  ∀ {a b c : I → M F₃} {t : Set I} {P Q : Lines F₃}, Pencil a b c t P Q →
    Ray a b c tᶜ (normal P) → False

variable {g d f g' w' : Set I} {R Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}
variable (no : Blocked I)
include no

theorem Blocked.more (h : Pencil a b c t P Q) :
    ∃ u L, Pencil b c a u L (normal P) ∧ u ⊆ tᶜ := h.next.resolve_left (no h)

omit no in
theorem gap (h : Pencil a b c t P Q) (h' : Pencil b c a u L (normal P))
    (h'' : Pencil c a b v R (normal L)) (hu : u ⊆ tᶜ) (hv : v ⊆ uᶜ) :
    Gap a b c t v P Q R (normal L) := by
  have ht : t ⊆ uᶜ := by grind
  have := Set.ncard_mono (Set.union_subset ht hv)
  have := Set.ncard_union_add_ncard_inter t v
  have := h.size;have := h''.size;have := h'.complement
  exact ⟨h,h'',ht.trans h'.support.ge,by omega⟩

theorem Blocked.layer (h : Pencil a b c t P Q) :
    ∃ v R L, Gap a b c t v P Q R L := by
  obtain ⟨u,L,h',hu⟩ := no.more h
  obtain ⟨v,R,h'',hv⟩ := no.more h'
  exact ⟨_,_,_,gap h h' h'' hu hv⟩

theorem Blocked.no_large (h : Pencil a b c t P Q) : ∀ i ∈ t, (Pencil.packet c P Q i).ncard ≠ 5 := by
  obtain ⟨v,R,L,hv⟩ := no.layer h
  obtain ⟨w,O,L',hw⟩ := no.layer hv.right
  exact fun _ => hv.no_large hw

theorem Blocked.none (h : Pencil a b c t P Q) : False := by
  obtain ⟨u,L,h',hu⟩ := no.more h
  obtain ⟨v,R,h'',hv⟩ := no.more h'
  obtain ⟨w,O,h''',hw⟩ := no.more h''
  have hg := gap h h' h'' hu hv
  have hg' := gap h' h'' h''' hv hw
  have := hg.fourth h'''
  have he := hg.triple (no.no_large h) (no.no_large h'')
  have he' := hg'.triple (no.no_large h') (no.no_large h''')
  have hh : (t ∪ w) ∩ (u ∪ v) ⊆ (t ∩ v) ∪ (u ∩ w) := by grind
  have := (Set.ncard_mono hh).trans (Set.ncard_union_le _ _)
  have := Set.ncard_union_add_ncard_inter (t ∪ w) (u ∪ v)
  have hc := Set.ncard_le_card ((t ∪ w) ∪ (u ∪ v))
  rw [Nat.card_eq_fintype_card] at hc
  have hm := Set.ncard_union_eq (show Disjoint u v from Set.disjoint_right.mpr fun _ hj => hv hj)
  rw [h'.size,h''.size] at hm
  have := h.count
  omega

end Oc

structure Oc.Nine (a b c b' : I → M F₃) (s t : Set I) (S : Family F₃) (P : Lines F₃) : Prop where
  caps : Oc.Small I
  count : Fintype.card I ≤ 22
  formula : Formula a b c
  size : s.ncard = 10
  scope : active a S = s
  dim : finrank F₃ S = 3
  full : finrank F₃ (rightDirs S) = 3
  plane : finrank F₃ P = 2
  labels : hull b' t ≤ byCols P
  subset : t ⊆ s
  short : t.ncard ≤ 9
  computes : Computes a b b' t S

namespace Oc.Nine

variable {b' : I → M F₃} (h : Nine a b c b' s t S P)
include h

theorem rank : width b t = 9 := by
  have := h.computes.right_dim
  rw [h.full] at this
  exact le_antisymm (width_le_dim _ _) this

theorem size' : t.ncard = 9 := le_antisymm h.short (h.rank.ge.trans (width_le _ _))

theorem ordinary (hx : X ∈ S) (hi : i ∈ seen a X) (his : i ∈ t) :
    b' i ∈ byCols (cPart X) := by
  have hb : b i ∉ hull b (t \ {i}) := by
    intro hm
    have hu : hull b t ≤ hull b (t \ {i}) := hull_le.mpr fun j hj => by
      by_cases hj' : j = i
      · rwa [hj']
      exact mem_hull _ ⟨hj,hj'⟩
    have hu' := h.rank.ge.trans ((finrank_mono hu).trans (width_le _ _))
    rw [Set.ncard_sdiff_singleton_of_mem his,h.size'] at hu'
    omega
  obtain ⟨Y,hY,hy⟩ := separator hb
  have he := (h.computes hx).out Y
  rw [Finset.sum_eq_single_of_mem i (Set.mem_toFinset.mpr his)] at he
  · have hm : X * Y ∈ byCols (cPart X) := by rw [← image_left]; exact ⟨Y,rfl⟩
    rw [he] at hm
    exact (smul_mem_iff _ (mul_ne_zero hi hy)).mp hm
  intro j hj hji
  rw [mem_perp_hull.mp hY j ⟨Set.mem_toFinset.mp hj,hji⟩,mul_zero,zero_smul]

theorem nonzero (hi : i ∈ t) : b' i ≠ 0 := by
  intro hz
  generalize hw : t \ {i} = w
  have hh : Computes a b b' w S := by
    intro X hx Y Z
    rw [h.computes hx Y Z]
    apply Eq.symm
    have hw' : w ⊆ t := hw ▸ Set.sdiff_subset
    refine Finset.sum_subset (fun j hj => Set.mem_toFinset.mpr (hw' (Set.mem_toFinset.mp hj)))
      (fun j hj hj' => ?_)
    have : j = i := by
      by_contra hm
      exact hj' (Set.mem_toFinset.mpr (by rw [← hw];exact ⟨Set.mem_toFinset.mp hj,hm⟩))
    simp [this,hz]
  have hm := hh.right_dim.trans (width_le _ _)
  rw [← hw] at hm
  rw [h.full,Set.ncard_sdiff_singleton_of_mem hi,h.size'] at hm
  omega

theorem apart (hx : X ∈ S) (hy : Y ∈ S) (hx' : X.rank = 1) (hy' : Y.rank = 1)
    (hyx : Y ∉ F₃ ∙ X) : Disjoint (t ∩ seen a X) (t ∩ seen a Y) := by
  refine Set.disjoint_left.mpr fun i hi hi' => ?_
  have hxy : cPart X = cPart Y := by
    have hh := rank_nonzero (h.nonzero hi.1)
    have h₁ := cPart_le.mpr (h.ordinary hx hi.2 hi.1)
    have h₂ := cPart_le.mpr (h.ordinary hy hi'.2 hi'.1)
    exact (Submodule.eq_of_le_of_finrank_le h₁ (by rw [cPart_dim,cPart_dim,hx'];exact hh)).symm.trans
      (Submodule.eq_of_le_of_finrank_le h₂ (by rw [cPart_dim,cPart_dim,hy'];exact hh))
  have hl : (F₃ ∙ X ⊔ F₃ ∙ Y) ≤ byCols (cPart X) :=
    sup_le ((span_singleton_le_iff_mem _ _).mpr (cPart_le.mp le_rfl))
      ((span_singleton_le_iff_mem _ _).mpr (cPart_le.mp hxy.ge))
  have he : finrank F₃ ↥(F₃ ∙ X ⊔ F₃ ∙ Y) = 2 := by
    have hn : X ≠ 0 := by rintro rfl;simp at hx'
    rw [finrank_sup_span_singleton hyx,finrank_span_singleton hn]
  have ha : active a (F₃ ∙ X ⊔ F₃ ∙ Y) ⊆ s := by
    rw [← h.scope]
    exact active_mono _ (sup_le ((span_singleton_le_iff_mem _ _).mpr hx)
      ((span_singleton_le_iff_mem _ _).mpr hy))
  have hh := h.caps.pencil h.count h.formula ((cPart_dim _).trans hx') hl he.ge rfl
  have eq := Set.eq_of_subset_of_ncard_le ha (h.size.le.trans hh.1)
  have := (hh.2 (by rw [eq,h.size])).2
  rw [eq] at this
  have := h.rank.ge.trans (width_mono b h.subset)
  omega

theorem basis (hl : T ≤ S) (hd : finrank F₃ T = 2) : ∃ X ∈ S, X ∉ T ∧ X.rank = 1 := by
  obtain ⟨X,hx,hx',hr⟩ := h.computes.flip.projected_dyad (by have := h.short;omega)
    (by rw [flip_width,h.rank]) h.plane (by rw [turn_hull];exact flip_subset h.labels)
    (by rw [turn_dim,h.dim]) (flip_subset hl) (by rwa [turn_dim])
  exact ⟨Xᵀ,turn_mem.mp hx,fun hm => hx' (turn_mem.mpr hm),(Matrix.rank_transpose _).trans hr⟩

theorem three (hx : X ∈ S) (hr : X.rank = 1) : 3 ≤ (t ∩ seen a X).ncard := by
  have hh := ((h.computes hx).shrink Set.inter_subset_left (.refl _)).size
  rwa [hr,mul_one] at hh

theorem impossible : False := by
  obtain ⟨i,hi,hi'⟩ : (s \ t).Nonempty :=
    (Set.ncard_pos (Set.toFinite _)).mp (by rw [Set.ncard_sdiff h.subset,h.size,h.size'];decide)
  obtain ⟨W,hw,hw'⟩ := h.scope.ge hi
  let T := S ⊓ perp (hull a {i})
  have hT : T < S := lt_of_le_not_ge inf_le_left
    (fun he => hw' (mem_perp_hull.mp (he hw).2 i rfl))
  have hd : finrank F₃ T = 2 := by
    have := finrank_lt_finrank_of_lt hT
    have hd := dim_inter S (perp (hull a {i}))
    rw [dimM] at hd
    have := dim_perp_hull a {i};have hl := width_le a {i};have := h.dim
    rw [Set.ncard_singleton] at hl
    unfold T at *;omega
  obtain ⟨X,hx,hx',hr⟩ := h.basis hT.le hd
  have hn : X ≠ 0 := by rintro rfl;exact hx' (zero_mem _)
  have hh : i ∈ seen a X := by
    intro hm
    exact hx' ⟨hx,mem_perp_hull.mpr (fun j hj => by rw [show j = i from hj];exact hm)⟩
  obtain ⟨R,hR,hR',hR''⟩ := plane_through h.dim hx hn
  obtain ⟨Y,hy,hy',hr'⟩ := h.basis hR hR'
  have hyx : Y ∉ F₃ ∙ X := fun he => hy' ((span_singleton_le_iff_mem _ _).mpr hR'' he)
  have hl : F₃ ∙ X ⊔ F₃ ∙ Y ≤ S := sup_le ((span_singleton_le_iff_mem _ _).mpr hx)
    ((span_singleton_le_iff_mem _ _).mpr hy)
  have he : finrank F₃ ↥(F₃ ∙ X ⊔ F₃ ∙ Y) = 2 := by
    rw [finrank_sup_span_singleton hyx,finrank_span_singleton hn]
  obtain ⟨Z,hz,hz',hr''⟩ := h.basis hl he
  have ha := h.apart hx hy hr hr' hyx
  have hb := h.apart hx hz hr hr'' (fun he => hz' (mem_sup_left he))
  have hc := h.apart hy hz hr' hr'' (fun he => hz' (mem_sup_right he))
  have hm := Set.ncard_mono (show (t ∩ seen a X) ∪ (t ∩ seen a Y) ∪ (t ∩ seen a Z) ⊆ t from
    Set.union_subset (Set.union_subset Set.inter_subset_left Set.inter_subset_left) Set.inter_subset_left)
  rw [Set.ncard_union_eq (Set.disjoint_union_left.mpr ⟨hb,hc⟩),Set.ncard_union_eq ha,h.size'] at hm
  have := h.three hx hr;have := h.three hy hr';have := h.three hz hr''
  have he' : (t ∩ seen a X).ncard < (seen a X).ncard :=
    Set.ncard_lt_ncard ⟨Set.inter_subset_right, fun h => hi' (h hh).1⟩
  have hs : seen a X ⊆ s := fun j hj => h.scope.le ⟨_,hx,hj⟩
  have hu : seen a X ⊆ (t ∩ seen a X) ∪ (s \ t) := by grind
  have ht := (Set.ncard_mono hu).trans (Set.ncard_union_le _ _)
  rw [Set.ncard_sdiff h.subset,h.size,h.size'] at ht
  have hg := dyad h.caps.toCqMiddle h.formula h.count hr
  unfold wt at hg;omega

end Oc.Nine

namespace Oc.Small

variable {g d f g' w' : Set I} {R Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}
variable (hc : Small I) (hn : Fintype.card I ≤ 22)
include hc hn

theorem triple (hf : Formula a b c) (hp : finrank F₃ P = 2)
    (hl : S ≤ byCols P) (hd : 3 ≤ finrank F₃ S) (ha : active a S ⊆ s) : 11 ≤ s.ncard := by
  let w := active a S
  by_contra! hbad
  have hw : w.ncard = 10 := le_antisymm ((Set.ncard_mono ha).trans (by omega))
    (hc.triple10 hf hp hl hd (.refl _))
  have hd' : finrank F₃ S = 3 := by
    by_contra hh
    have := hc.four14 hf hp hl (by omega) ha;omega
  have hh := hf.computes (Set.Subset.refl w)
  have he : leftDirs S = P := by
    have hu : S ≤ byCols (leftDirs S) := left_min.mp le_rfl
    refine Submodule.eq_of_le_of_finrank_le (left_min.mpr hl) ?_
    have hl := finrank_mono hu;rw [cols_dim] at hl
    rw [hp]
    by_contra! hm
    change finrank F₃ (leftDirs S) < 2 at hm
    have hu' : 3 ≤ 3 * finrank F₃ (leftDirs S) := hd.trans hl
    have h₁ : finrank F₃ (leftDirs S) = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hm) (by omega)
    have he : S = byCols (leftDirs S) := Submodule.eq_of_le_of_finrank_eq hu (by rw [cols_dim,h₁,hd'])
    have := Cp.ruling13 hn hf h₁ (he ▸ ha)
    omega
  have hd₂ : 7 ≤ width c w := by
    by_contra! hsmall
    have hh' := hh.left_dirs;rw [he] at hh'
    have heq := (Submodule.eq_of_le_of_finrank_le hh' (by rw [cols_dim,hp];exact Nat.le_of_lt_succ hsmall)).ge
    have := hc.physical hn hf.cycle.cycle.flip hp (t := w)
      (by rw [turn_hull];exact flip_subset heq)
    omega
  have hr : finrank F₃ (rightDirs S) = 3 := by
    by_contra hm
    have hm' := finrank_le (rightDirs S);rw [dimV] at hm'
    have hm'' := rect_bound hp hl
    have hq : finrank F₃ (rightDirs S) = 2 := by omega
    have hl' : S ≤ rectangle P (rightDirs S) := le_inf hl (right_min.mp le_rfl)
    have hu := square_hyperplane_lb I hp hq hl' hd'
    have hv := hu.joint hh (.refl _) hl (right_min.mp le_rfl)
    rw [hq] at hv
    have hd₁ : 7 ≤ width b w := by
      by_contra! hsmall
      have heq := (Submodule.eq_of_le_of_finrank_le hh.right_dirs
        (by rw [rows_dim,hq];exact Nat.le_of_lt_succ hsmall)).ge
      have := hc.physical hn hf.cycle hq heq
      omega
    omega
  obtain ⟨t,c',ht,H,_,hc',hst⟩ := hh.project (cols_sends hl) (.refl _)
  rw [cols_dim,hp] at hst
  exact Nine.impossible (a := a) (b := b) (c := c) (b' := c') (s := w) (t := t) (S := S) (P := P)
    ⟨hc,hn,hf,hw,rfl,hd',hr,hp,hc',ht,by omega,H⟩

theorem limits : CqCaps I where
  toCpCaps := hc.toCpCaps
  physical8 := hc.physical hn
  eight := hc.eight hn
  triple11 := hc.triple hn
  four14 := hc.four14
  five17 := hc.five17
  pencil10 := hc.pencil hn

end Oc.Small

namespace Oc

theorem blocked : Blocked I := by
  intro a b c t P Q h r
  obtain ⟨γ,hc⟩ := r.chart
  obtain ⟨q,hq,hq0⟩ := nonzero_of_dim (A := Q) h.line.ge
  have H : Scene a b c t P Q q γ := ⟨h,hc,hq,hq0⟩
  obtain ⟨_,_,_,_,g⟩ := H.layout
  exact g.impossible

theorem small (hc : CqMiddle I) : Small I where
  toCqMiddle := hc
  none := blocked.none

theorem limits (hc : CqMiddle I) (hn : Fintype.card I ≤ 22) : CqCaps I :=
  (small hc).limits hn

end Oc

end

end Lemmata.MatmulRank23.Ternary
