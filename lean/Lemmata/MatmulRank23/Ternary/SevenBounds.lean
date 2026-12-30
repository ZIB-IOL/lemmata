module

public import Lemmata.MatmulRank23.Ternary.ShortPencils

/-!
# Support bounds when all dyads have weight at least seven
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary.Five

open Hyper Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {X Y Z : M K}
    {P Q L : Lines K} {S T : Family K} {p q r x y z : V K} {s t u : Set I}

section

variable {a b c : I → M F₃} {X Y Z : M F₃} {P Q L : Lines F₃}
    {S T : Family F₃} {i j k : I}

namespace Slice

theorem ruling (H : Slice a b c u s P Q Z) :
    14 ≤ (active b (byCols (normal Q))).ncard :=
  H.formula.cycle.ruling_support14 H.count (normal_line H.right) (.refl _)

theorem lower_inter (H : Slice a b c u s P Q Z) (t : Set I) :
    t.ncard ≤ (t ∩ active b (byCols (normal Q))).ncard + 7 := by
  have he := Set.ncard_union_add_ncard_inter t (active b (byCols (normal Q)))
  have ht := Set.ncard_mono (Set.subset_univ (t ∪ active b (byCols (normal Q))))
  rw [Set.ncard_univ,Nat.card_eq_fintype_card] at ht
  have := H.ruling
  have := H.count
  omega

theorem reads (H : Slice a b c u s P Q Z) :
    readWidth b (byCols (normal Q)) s + 13 = s.ncard := by
  have := H.b_dim
  have := ruling_read H.right H.square.rows
  omega

theorem cell_cap (H : Slice a b c u s P Q Z) (hi : i ∈ s) :
    (cell a (rectangle P Q) i).ncard ≤ 3 := by
  by_contra! hlarge
  obtain ⟨hs,hg,hw⟩ := H.large hi hlarge
  let G := cell a (rectangle P Q) i
  have hG : G ⊆ s := cell_sub_active.trans H.scope.le
  have ht := Set.ncard_sdiff_add_ncard_of_subset hG
  change G.ncard = 5 at hg
  change readWidth b _ (s \ G) ≤ 1 at hw
  obtain ⟨j,hj,hj'⟩ : ∃ j ∈ s \ G, 4 ≤ (cell a (rectangle P Q) j).ncard := by
    by_contra! hsmall
    have := H.cutSquare.cover (t := s \ G) Set.sdiff_subset
      (fun j hj => Nat.le_of_lt_succ (hsmall j hj))
    have := H.lower_inter (s \ G)
    omega
  have hv := (H.large hj.1 hj').2.2
  have hl : s ⊆ (s \ G) ∪ (s \ cell a (rectangle P Q) j) := by
    intro k hk
    by_cases h : k ∈ G
    · exact Or.inr ⟨hk,Set.disjoint_left.mp (distinct_cells hj.2) h⟩
    exact Or.inl ⟨hk,h⟩
  have := (read_mono b (byCols (normal Q)) hl).trans (read_union _ _ _ _)
  have := H.reads
  omega

theorem all (H : Slice a b c u s P Q Z) :
    s = uᶜ ∧ u ⊆ active b (byCols (normal Q)) := by
  have hh := H.cutSquare.cover (Set.Subset.refl s) (fun _ => H.cell_cap)
  have := H.lower_inter s
  have := H.reads
  have := H.upper
  have := H.outer
  have hs := Set.eq_of_subset_of_ncard_le H.subset (by omega)
  refine ⟨hs,?_⟩
  let E := active b (byCols (normal Q))
  have hu : E \ (s ∩ E) ⊆ u := by
    intro i hi
    exact by_contra fun hn => hi.2 ⟨hs.ge hn,hi.1⟩
  have ht := Set.ncard_sdiff_add_ncard_of_subset
    (Set.inter_subset_right (s := s) (t := E))
  have he : 14 ≤ E.ncard := H.ruling
  change (s ∩ E).ncard ≤ _ at hh
  have := H.size
  exact (Set.eq_of_subset_of_ncard_le hu (by omega)).ge.trans Set.sdiff_subset

theorem hits (H : Slice a b c u s P Q Z) (hi : i ∈ seen b Y) :
    ∃ j ∈ s, j ∈ seen b Y := by
  by_contra! h
  have he : Y ∈ perp (hull b s) := mem_perp_hull.mpr (fun j hj => not_not.mp (h j hj))
  have hd := dim_perp_hull b s
  rw [H.all.1,H.b_full] at hd
  rw [H.all.1,Submodule.finrank_eq_zero.mp
    (show finrank F₃ (perp (hull b uᶜ)) = 0 by omega),mem_bot] at he
  exact hi (by rw [he,Matrix.mul_zero,trace_zero])

/-- Every inside position is seen by a ruling word supported outside
on a single square cell. -/
theorem isolated (H : Slice a b c u s P Q Z) (hi : i ∈ u) :
    ∃ Y ∈ byCols (normal Q), i ∈ seen b Y ∧
      (s ∩ seen b Y).ncard ≤ 3 := by
  let T := byCols (normal Q)
  let A := {Y ∈ T | i ∈ seen b Y}
  have hn : A.Nonempty := by
    obtain ⟨Y,hY,hy⟩ := H.all.2 hi
    exact ⟨Y,hY,hy⟩
  obtain ⟨Y,⟨hY,hy⟩,hm⟩ := A.exists_min_image (fun Y => (s ∩ seen b Y).ncard) (by toFinite_tac) hn
  obtain ⟨j,hj,hjy⟩ := H.hits hy
  let G := cell a (rectangle P Q) j
  obtain ⟨V,hV,hv,he⟩ := H.cutSquare.piece hY j
  by_cases hh : i ∈ seen b V
  · exact ⟨V,hV,hh,(Set.ncard_mono (show s ∩ seen b V ⊆ G from
      fun _ h => hv ⟨h.2,h.1⟩)).trans (H.cell_cap hj)⟩
  have ht : Y - V ∈ A := by
    refine ⟨sub_mem hY hV,?_⟩
    change trace (b i * (Y - V)) ≠ 0
    rwa [Matrix.mul_sub,trace_sub,show trace (b i * V) = 0 from not_not.mp hh,sub_zero]
  have hl : s ∩ seen b (Y - V) ⊂ s ∩ seen b Y := by
    refine ⟨?_,fun h => (h (show j ∈ s ∩ seen b Y from ⟨hj,hjy⟩)).2 ?_⟩
    · intro l hl
      refine ⟨hl.1,fun hz => hl.2 ?_⟩
      have hv' : trace (b l * V) = 0 := by
        by_contra hn
        exact hn ((he l (hv ⟨hn,hl.1⟩)).trans hz)
      rw [Matrix.mul_sub,trace_sub,hv',show trace (b l * Y) = 0 from hz,sub_zero]
    rw [Matrix.mul_sub,trace_sub,he _ (in_cell (H.scope.ge hj)),sub_self]
  exact ((Set.ncard_lt_ncard hl).not_ge (hm _ ht)).elim

end Slice

end

omit [Fintype I] in
theorem ruling_pair (hp : finrank K P = 1) (hq : finrank K Q = 1) :
    finrank K (byCols P ⊔ byRows Q : Family K) = 5 := by
  have he : finrank K (rectangle P Q) = 1 := by
    obtain ⟨p,hp0,rfl⟩ := line_shape hp
    rw [ray_rectangle _ hp0,dim_inj _ _ (dy_inj hp0),hq]
  have hh := finrank_sup_add_finrank_inf_eq (byCols P) (byRows Q)
  rw [cols_dim,rows_dim,hp,hq] at hh
  unfold rectangle at he
  omega

omit [Fintype I] in
theorem outside_perp (hq : Q ≤ L) :
    byCols (normal L) ≤ perp (rectangle P Q) := by
  have he := perp_anti ((show rectangle P Q ≤ byRows Q from inf_le_right).trans (rows_sub hq))
  rwa [perp_rows] at he

section

variable {a b c : I → M F₃} {X Y Z : M F₃} {P Q L : Lines F₃}
    {S T : Family F₃} {i j k : I}

namespace Slice

theorem transverse (H : Slice a b c u s P Q Z) :
    5 ≤ finrank F₃ (byCols (normal Q) ⊔ hull a u : Family F₃) := by
  have hl := (H.formula.cycle.cycle.gives H.support.le).right_space
  rw [← ruling_pair (normal_line H.right) ((rPart_dim Z).trans H.rank)]
  exact finrank_mono (sup_le_sup le_rfl hl)

theorem start (H : Slice a b c u s P Q Z) :
    ∃ i ∈ u, a i ∉ byCols (normal Q) := by
  by_contra! h
  have he := H.transverse
  rw [sup_eq_left.mpr (hull_le.mpr h),cols_dim,normal_line H.right] at he
  omega

theorem loses_dimension (H : Slice a b c u s P Q Z)
    (hi : i ∈ u) (hai : a i ∉ byCols (normal Q)) (hy : Y ∈ byCols (normal Q))
    (hyi : i ∈ seen b Y) :
    Y.rank = 1 ∧ 4 ≤ finrank F₃ (byCols (normal Q) ⊔ hull a (u ∩ seen b Y) : Family F₃) ∧
    finrank F₃ (byCols (normal Q) ⊔ hull a (u ∩ seen b Y) : Family F₃) <
      width a (seen b Y) := by
  have hD := normal_line H.right
  have hr : Y.rank = 1 := pure_cols hD le_rfl _ hy (fun h => hyi (by rw [h,Matrix.mul_zero,trace_zero]))
  have he := Submodule.eq_of_le_of_finrank_eq (cPart_le.mpr hy) ((cPart_dim Y).trans (hr.trans hD.symm))
  let D := byCols (normal Q)
  have he' : D ≤ hull a (seen b Y) := by
    unfold D
    rw [← he]
    exact (H.formula.cycle.gives (.refl _)).left_space
  have hu : hull a (u ∩ seen b Y) ≤ hull a (seen b Y) := hull_mono _ Set.inter_subset_right
  refine ⟨hr,?_,finrank_lt_finrank_of_lt (lt_of_le_not_ge (sup_le he' hu) ?_)⟩
  · have hh := finrank_mono (sup_le_sup (le_refl D)
      ((span_singleton_le_iff_mem _ _).mpr (mem_hull a (show i ∈ u ∩ seen b Y from ⟨hi,hyi⟩))))
    unfold D at hh
    rw [dim_extend hai,cols_dim,hD] at hh
    exact hh
  intro hl
  obtain ⟨j,hj,hjy⟩ := H.hits hyi
  have hh : D ⊔ hull a (u ∩ seen b Y) ≤ perp (rectangle P Q) :=
    sup_le (outside_perp le_rfl)
      ((hull_mono _ Set.inter_subset_left).trans (le_perp.mp H.incl))
  exact inactive.mpr (hh (hl (mem_hull _ hjy))) (H.scope.ge hj)

theorem omitted (H : Slice a b c u s P Q Z)
    (hi : i ∈ u) (hai : a i ∉ byCols (normal Q)) :
    ∃ Y ∈ byCols (normal Q), ∃ k ∈ u, i ∈ seen b Y ∧ k ∉ seen b Y ∧
      a k ∉ byCols (normal Q) ⊔ hull a (u \ {k}) := by
  obtain ⟨Y,hY,hyi,hm⟩ := H.isolated hi
  obtain ⟨hr,hl,hh⟩ := H.loses_dimension hi hai hY hyi
  have hw : wt b Y ≤ (u ∩ seen b Y).ncard + (s ∩ seen b Y).ncard := by
    refine (Set.ncard_mono ?_).trans (Set.ncard_union_le _ _)
    intro k hk
    by_cases h : k ∈ u
    · exact Or.inl ⟨h,hk⟩
    exact Or.inr ⟨H.all.1.ge h,hk⟩
  have hs := H.size
  have hu : (u ∩ seen b Y).ncard ≤ u.ncard := Set.ncard_mono Set.inter_subset_left
  have he := H.formula.cycle.short_dyad H.count hr
  have hw' : width a (seen b Y) ≤ wt b Y := width_le _ _
  have hv : wt b Y = 7 := by omega
  have hk : ∃ k ∈ u, a k ∉ byCols (normal Q) ⊔ hull a (u ∩ seen b Y) := by
    by_contra! h
    have := finrank_mono (sup_le le_sup_left (hull_le.mpr h))
    have := H.transverse
    omega
  obtain ⟨k,hk,hk'⟩ := hk
  have hky : k ∉ seen b Y :=
    fun h => hk' (mem_sup_right (mem_hull _ ⟨hk,h⟩))
  have hi' : u ∩ seen b Y ⊆ u \ {k} :=
    fun j hj => ⟨hj.1,fun h => hky ((show j = k from h) ▸ hj.2)⟩
  have ht := delete_size hk
  have heq := Set.eq_of_subset_of_ncard_le hi' (by omega)
  exact ⟨Y,hY,k,hk,hyi,hky,by rwa [← heq]⟩

end Slice

end

variable {i j : I}

omit [Fintype I] in
theorem aligned (hp : finrank K P = 1) (hq : finrank K Q = 1)
    (hi : b i ∈ byCols P) (hj : b j ∈ byCols P)
    (ha : j ∈ active b (byCols Q)) (hy : Y ∈ byCols Q) (hyi : i ∈ seen b Y) :
    j ∈ seen b Y := by
  obtain ⟨p,_,rfl⟩ := line_shape hp
  obtain ⟨q,_,rfl⟩ := line_shape hq
  obtain ⟨V,hV,hv⟩ := ha
  rw [← fan_image] at hi hj hy hV
  obtain ⟨x,hx⟩ := hi
  obtain ⟨y,hh⟩ := hj
  obtain ⟨r,rfl⟩ := hy
  obtain ⟨z,rfl⟩ := hV
  have he (u v : V K) : trace (fan p u * fan q v) = (u ⬝ᵥ q) * (p ⬝ᵥ v) := by
    rw [fan_apply,fan_apply,dy,dy,vecMulVec_mul,vecMul_vecMulVec,trace_vecMulVec,
      dotProduct_smul,smul_eq_mul]
  change trace (b i * fan q r) ≠ 0 at hyi
  change trace (b j * fan q z) ≠ 0 at hv
  change trace (b j * fan q r) ≠ 0
  rw [← hx,he] at hyi
  rw [← hh,he] at hv ⊢
  exact mul_ne_zero (left_ne_zero_of_mul hv) (right_ne_zero_of_mul hyi)

variable {a b c : I → M F₃} {X Y Z : M F₃} {P Q L : Lines F₃}
    {S T : Family F₃} {i j k : I}

namespace Slice

theorem inside_col (H : Slice a b c u s P Q Z) (hi : i ∈ u)
    (hai : a i ∉ byCols (normal Q) ⊔ hull a (u \ {i})) : b i ∈ byCols (cPart Z) := by
  obtain ⟨X,hX,hx⟩ := separator (show a i ∉ hull a (u \ {i}) from
    fun h => hai (mem_sup_right h))
  have hs : seen c Z ∩ seen a X ⊆ {i} := by
    intro j hj
    exact by_contra fun hn => hj.2 (mem_perp_hull.mp hX _ ⟨H.support.le hj.1,hn⟩)
  have he := cols_sends le_rfl (cPart_le.mp (le_refl (cPart Z))) X
  rw [Formula.single_test H.formula.cycle.cycle hs] at he
  exact ((byCols (cPart Z)).smul_mem_iff (mul_ne_zero (H.support.ge hi) hx)).mp he

/-- An isolated read missing one interior position forces that position
onto the true column ruling. Isolating it next would separate two
active labels in the very same ruling cell. -/
theorem impossible (H : Slice a b c u s P Q Z) : False := by
  obtain ⟨i,hi,hai⟩ := H.start
  obtain ⟨_,_,j,hj,_,_,haj⟩ := H.omitted hi hai
  obtain ⟨Y,hY,k,hk,hyj,hyk,hak⟩ := H.omitted hj (fun h => haj (mem_sup_left h))
  exact hyk (aligned ((cPart_dim Z).trans H.rank) (normal_line H.right)
    (H.inside_col hj haj) (H.inside_col hk hak) (H.all.2 hk) hY hyj)

end Slice

end

end Lemmata.MatmulRank23.Ternary.Five

namespace Lemmata.MatmulRank23.Ternary

section

variable {I : Type} [Fintype I] {a b c : I → M F₃}

/-- A formula of length at most twenty-one cannot have a rank-one
read of weight five, even if a shorter read is present. -/
theorem Formula.no_five (h : Formula a b c) (hn : Fintype.card I ≤ 21) :
    ¬ Attains c 5 := by
  rintro ⟨Z,hz,hw⟩
  obtain ⟨_,_,_,_,H⟩ := Five.make_slice h hn hz hw
  exact H.impossible

end

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

section

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {X Y Z : M K}
    {S T L : Family K} {P Q : Lines K} {p q r : V K}
    {s t u : Set I} {i j : I}

omit [Fintype I] in
theorem active_join (a : I → M K) (S T : Family K) :
    active a (S ⊔ T) ⊆ active a S ∪ active a T := by
  apply active_confined.mpr
  exact sup_le (active_confined.mp Set.subset_union_left) (active_confined.mp Set.subset_union_right)

omit [Fintype I] in
theorem unmask (a : I → M K) (s : Set I) (S : Family K) :
    active a S ⊆ sᶜ ∪ active (maskList a s) S := by
  rintro i ⟨X,hx,hxi⟩
  by_cases hi : i ∈ s
  · exact Or.inr ⟨X,hx,(mask_seen _ _ _).ge ⟨hi,hxi⟩⟩
  exact Or.inl hi

omit [Fintype I] in
/-- Cutting a three-space at a position of a test supported outside
the chosen set gives a complementary pencil with the same restricted support. -/
theorem masked_pencil (c : I → M K) (hr : finrank K T = 3)
    (hz : Z ∈ T) (hi : i ∈ seen c Z) (hs : seen c Z ⊆ sᶜ) :
    ∃ U ≤ T, finrank K U = 2 ∧ Z ∉ U ∧
      active c T ⊆ sᶜ ∪ active (maskList c s) U := by
  let U := cut c T i
  have hu : finrank K U = 2 := by
    have := dim_cut c T (seen_active c hz hi)
    unfold U cut
    omega
  have hn : Z ∉ U := fun h => hi h.2
  have he : U ⊔ K ∙ Z = T := by
    refine Submodule.eq_of_le_of_finrank_eq (sup_le cut_le
      ((span_singleton_le_iff_mem _ _).mpr hz)) ?_
    rw [dim_extend hn,hr,hu]
  refine ⟨U,cut_le,hu,hn,?_⟩
  rw [← he]
  refine (active_join c U _).trans (Set.union_subset (unmask c s U) ?_)
  rw [active_line]
  exact hs.trans Set.subset_union_left

theorem Formula.word_cost (h : Formula a b c) (hl : SendsTo S L)
    (hs : active a S ⊆ s) (hz : Z ∈ perp L) (ht : s ∩ seen c Z = t) :
    width b t + readWidth a S t ≤ t.ncard := by
  have hh := h.projected_relations hl hs hz
    (ht.ge.trans Set.inter_subset_right) (ht.le.trans (Set.subset_union_left (t := ∅)))
    (ht.ge.trans Set.inter_subset_left)
  have he : perp (hull b ∅) = ⊤ := by simp [hull,perp]
  rwa [he,read_top] at hh

theorem Formula.two_costs (h : Formula a b c) (hl : SendsTo S L)
    (hs : active a S ⊆ s) (hz : Z ∈ perp L) (hy : Y ∈ perp L)
    (ht : s ∩ seen c Z = t) (hu : (s ∩ seen c Y) ∪ t = u) :
    width b u + readWidth a S t + readWidth a S (u \ t) ≤ u.ncard := by
  have hh := h.word_cost hl hs hz ht
  have ht' : t ⊆ u := Set.subset_union_right.trans hu.le
  have hv : u \ t ⊆ s ∩ seen c Y := fun _ h => (hu.ge h.1).resolve_right h.2
  have he := h.projected_relations hl hs hy
    (hv.trans Set.inter_subset_right)
    (show s ∩ seen c Y ⊆ (u \ t) ∪ t by
      rw [Set.sdiff_union_of_subset ht'];exact Set.subset_union_left.trans hu.le)
    (hv.trans Set.inter_subset_left)
  have hd : width b u ≤ readWidth b (perp (hull b t)) (u \ t) + width b t := dim_shortened _ _ _
  have := Set.ncard_sdiff_add_ncard_of_subset ht'
  omega

variable {a b c : I → M F₃} {P Q : Lines F₃} {X Y Z : M F₃} {S T : Family F₃}

theorem Uniform.sparse_ruling (hu : Uniform I 7) (h : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hp : finrank F₃ P = 1)
    (hl : LeastSupport a (byCols P))
    (ht : active a (byCols P) = s) (hs : s.ncard ≤ 13) : False := by
  let S := byCols P
  have he := hu h
  have hdim : finrank F₃ S = 3 := by rw [show S = _ from rfl,cols_dim,hp]
  obtain ⟨hc,hb,hw⟩ := (h.computes ht.le).ruling_width hp
  have hsize := h.ruling_support hn hp ht.le
  have hh : width c s + 6 = s.ncard := by
    have := ncard_parts s
    have := dim_perp_hull c s
    by_cases hsz : s.ncard = 12
    · by_contra hn'
      have := h.cycle.cycle.four_support' hn (plane_normal hp) (perp_hull_le_rows hc)
        (by omega) (perp_scope _ _)
      omega
    by_contra hn'
    have h3 : 3 ≤ finrank F₃ (perp (hull c s)) := by omega
    obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero
      (show (active c (perp (hull c s))).ncard ≠ 0 from
        Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 3) (h3.trans ((h.cycle.cycle.support _).trans (width_le _ _)))))
    have hh := dim_cut c _ hi
    have ha : active c (cut c (perp (hull c s)) i) ⊆ sᶜ \ {i} := by
      rintro j ⟨Y,hy,hyi⟩
      exact ⟨perp_scope c s ⟨Y,hy.1,hyi⟩,fun e => hyi (by change j = i at e;subst j;exact hy.2)⟩
    have := he.cycle.cycle.seven_pencil' (plane_normal hp) (cut_le.trans (perp_hull_le_rows hc))
      (by unfold cut;omega) ha
    have := delete_size (perp_scope c s hi)
    omega
  let L := perp (byCols P)
  have hd : readWidth c L s + 3 * finrank F₃ P = width c s := exteriorTests_dim hc
  rw [hp] at hd
  have hg (i) (hi : i ∈ active a S) (hi' : 1 ≤ readWidth c L (cell a S i)) :
      (cell a S i).ncard = 3 ∧ readWidth c L (cell a S i) = 1 ∧ s.ncard = 13 := by
    have hd' : finrank F₃ (cut a S i) = 2 := by
      have := dim_cut a S hi
      unfold cut;omega
    have := (he.fst.counts (by decide) (pure_cols hp cut_le)
      (Set.Subset.refl (active a (cut a S i)))).2.1 hd'
    have hh' : 2 + readWidth c L (cell a S i) ≤ (cell a S i).ncard :=
      hl.cell_bound h (cols_sends le_rfl) ht (by change width b s + readWidth c L s = _;omega) hi hi'
    have hs' := Set.ncard_sdiff_add_ncard_of_subset (active_mono a (cut_le (a := a) (i := i) (S := S)))
    change (cell a S i).ncard + _ = _ at hs'
    rw [show active a S = s from ht] at hs'
    omega
  have hd' : s.ncard = 13 := by
    obtain ⟨i,hi,_,hi'⟩ := new_cell (a := a) (S := S) (c := c) (L := L) (t := ∅)
      (by rw [show active a S = s from ht];have := read_le c L ∅;rw [Set.ncard_empty] at this;omega)
    exact (hg _ hi hi').2.2
  exact no_cells_thirteen hp (fun X _ hx => he.fst X hx) (show S = _ from rfl) (ht ▸ hd' : (active a S).ncard = 13)
    (c := c) (T := L) (by rw [show active a S = s from ht];omega)
    (fun i hi h' => ⟨(hg _ hi h').1,(hg _ hi h').2.1⟩)

theorem Uniform.ray14 (hu : Uniform I 7) (h : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hp : finrank F₃ P = 1)
    (ha : active a (byCols P) ⊆ s) : 14 ≤ s.ncard := by
  by_contra! hsmall
  have hh : (active a (byCols P)).ncard ≤ 13 := (Set.ncard_mono ha).trans (by omega)
  apply hu.sparse_ruling h hn hp _ rfl hh
  intro a' b' c' h'
  by_contra! hsm
  have he := h'.ruling_support hn hp (Set.Subset.refl _)
  exact hu.sparse_ruling h' hn hp
    (fun _ _ _ h'' => le_trans (by omega : (active a' (byCols P)).ncard ≤ 12)
      (h''.ruling_support hn hp (.refl _))) rfl (by omega)

theorem Uniform.plane_cap (hu : Uniform I 7) (h : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hp : finrank F₃ P = 2)
    (ha : hull a s ≤ byRows P) : s.ncard ≤ 8 := by
  have := hu.ray14 h hn (normal_line hp) (s := sᶜ)
    (by rw [← perp_rows];exact (active_mono _ (perp_anti ha)).trans (perp_scope _ _))
  have := ncard_parts s
  omega

theorem Uniform.plane_cap' (hu : Uniform I 7) (h : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hp : finrank F₃ P = 2)
    (ha : hull a s ≤ byCols P) : s.ncard ≤ 8 := by
  apply hu.plane_cap h.flip hn hp
  rw [turn_hull,← turn_cols]
  exact flip_subset ha

end

section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z : M F₃}
    {S T : Family F₃} {P Q L : Lines F₃} {p x z q y u v r : V F₃}
    {s t w : Set I} {i j k l e : I}

omit [Fintype I] in
theorem mul_zero_columns : X * Y = 0 ↔ cPart Y ≤ X.mulVecLin.ker := by
  constructor
  · rintro he _ ⟨v,rfl⟩
    rw [LinearMap.mem_ker,mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,he,zero_mulVec]
  intro hl
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [← mulVec_mulVec,zero_mulVec]
  exact hl ⟨_,rfl⟩

omit [Fintype I] in
theorem zero_at_vector (hx : X *ᵥ v = 0) : X ∈ byRows (normal (F₃ ∙ v)) := by
  intro i w hw
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hw
  rw [dotProduct_smul,show X i ⬝ᵥ v = 0 from congrFun hx i,smul_zero]

omit [Fintype I] in
theorem apart_by_index (hy : Y ≠ 0) (hxi : i ∈ seen a X) (hyi : i ∉ seen a Y) :
    Apart F₃ X Y := by
  apply Apart.symm
  refine ⟨hy,fun hh => hxi ?_⟩
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp hh
  rw [Matrix.mul_smul,trace_smul,not_not.mp hyi,smul_zero]

end

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {X Y Z : M K}
    {S T L : Family K} {P Q : Lines K} {p q r : V K}
    {s t u : Set I} {i j : I}

section

variable {a b c : I → M F₃} {P Q : Lines F₃} {X Y Z : M F₃} {S T : Family F₃}

theorem Uniform.six_true (hu : Uniform I 7) (h : Formula a b c)
    (hx : X ≠ 0) (hw : wt a X ≤ 6) :
    X.rank = 2 ∧ hull c (seen a X) = byCols (cPart X) ∧ hull b (seen a X) = byRows (rPart X) := by
  have := rank_nonzero hx
  have := (hu h).fst X
  have := h.weight X
  have he : wt a X = 3 * X.rank := by omega
  exact ⟨by omega,h.left_at_min he,h.right_at_min he⟩

theorem Uniform.short_outside (hu : Uniform I 7) (h : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hp : finrank F₃ P = 2)
    (hl : S ≤ byCols P) (hd : finrank F₃ S = 2)
    (ha : active a S = s) (hs : s.ncard = 9)
    (_hi : i ∈ s) (ho : c i ∉ byCols P)
    (hx : X ∈ S) (hxi : i ∈ seen a X) (hw : wt a X ≤ 7)
    (hy : Y ∈ S) (hy0 : Y ≠ 0) (hw' : wt a Y ≤ 6) : X.rank = 1 := by
  obtain ⟨_,hc,hb⟩ := hu.six_true h hy0 hw'
  have hyi : i ∉ seen a Y := fun he =>
    ho (cols_sub (cPart_le.mpr (hl hy)) (hc.le (mem_hull c he)))
  by_contra hr
  have hx0 : X ≠ 0 := by intro h0;apply hxi;simp [h0]
  have hX : X.rank = 2 := by
    have := rank_nonzero hx0;have := h.weight X;omega
  have hg := h.gives (Set.Subset.refl (seen a X))
  have hspace : byCols P ≤ hull c (seen a X) := by
    rw [← Submodule.eq_of_le_of_finrank_eq (cPart_le.mpr (hl hx))
      ((cPart_dim X).trans (hX.trans hp.symm))]
    exact hg.left_space
  have hlt : byCols P < hull c (seen a X) :=
    lt_of_le_not_ge hspace fun hl' => ho (hl' (mem_hull c hxi))
  have hwc : 6 < width c (seen a X) := by
    have hv := finrank_lt_finrank_of_lt hlt
    rwa [cols_dim,hp] at hv
  have hbe : hull b (seen a X) = byRows (rPart X) :=
    (Submodule.eq_of_le_of_finrank_le hg.right_space (by
      rw [rows_dim,rPart_dim,hX]
      change width b (seen a X) ≤ 6
      have := h.factor_rank X;omega)).symm
  have hbn : 7 ≤ width c s :=
    (Nat.succ_le_of_lt hwc).trans (finrank_mono (hull_mono c ((seen_active a hx).trans ha.le)))
  obtain ⟨u,c',_,_,hh,_,hu'⟩ := (h.computes ha.le).project (cols_sends hl) ha.ge
  have hv := width_le b u
  rw [width,hh] at hv
  rw [cols_dim,hp] at hu'
  change width b s ≤ u.ncard at hv
  have hq : finrank F₃ (rightDirs S) = 2 := by
    have hv' := (h.computes ha.le).right_dim
    have hi' := finrank_mono (rPart_le.mpr ((right_min.mp le_rfl) hx))
    rw [rPart_dim,hX] at hi'
    omega
  have hap := apart_by_index hy0 hxi hyi
  have hb' : hull b s ≤ byRows (rightDirs S) := by
    apply hull_le.mpr
    intro j hj
    rcases (hap.seen_union hd hx hy a).ge (ha.ge hj) with hj|hj
    · exact rows_sub (rPart_le.mpr ((right_min.mp le_rfl) hx)) (hbe.le (mem_hull b hj))
    exact rows_sub (rPart_le.mpr ((right_min.mp le_rfl) hy)) (hb.le (mem_hull b hj))
  have := hu.plane_cap h.cycle hn hq hb'
  omega

theorem Uniform.pencil10 (hu : Uniform I 7) (h : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hp : finrank F₃ P = 2)
    (hl : S ≤ byCols P) (hd : finrank F₃ S = 2)
    (ha : active a S ⊆ s) : 10 ≤ s.ncard := by
  let t := active a S
  by_contra! hsmall
  have he := hu h
  have hh := he.seven_pencil hp hl hd.ge (Set.Subset.refl t)
  have ht : t.ncard = 9 := le_antisymm ((Set.ncard_mono ha).trans (by omega)) hh
  obtain ⟨i,hi,ho⟩ : ∃ i ∈ t, c i ∉ byCols P := by
    by_contra! h'
    have := hu.plane_cap' h.cycle.cycle hn hp (hull_le.mpr h')
    omega
  obtain ⟨Y,hy,hy0,hy'⟩ : ∃ Y ∈ S, Y ≠ 0 ∧ wt a Y ≤ 6 := by
    by_contra! h'
    have := (counts (by decide) (Set.Subset.refl t) h').2.1 hd
    omega
  obtain ⟨Yrank,hc,_⟩ := hu.six_true h hy0 hy'
  have hyi : i ∉ seen a Y := fun he =>
    ho (cols_sub (cPart_le.mpr (hl hy)) (hc.le (mem_hull c he)))
  have hm (X) (hx : X ∈ S) (hxi : i ∈ seen a X) : 7 ≤ wt a X := by
    have hx0 : X ≠ 0 := by intro h0;apply hxi;simp [h0]
    by_contra! hw
    have hx' := hu.six_true h hx0 (by omega)
    exact ho (cols_sub (cPart_le.mpr (hl hx)) (hx'.2.1.le (mem_hull c hxi)))
  have hr (X) (hx : X ∈ S) (hxi : i ∈ seen a X) : X.rank = 1 :=
    hu.short_outside h hn hp hl hd rfl ht hi ho hx hxi
      (point_pencil (by decide) hd ht.le (fun _ _ => he.distance_seven) hi hm hx) hy hy0 hy'
  obtain ⟨X,hx,hxi⟩ := hi
  apply (by decide : (2 : ℕ) ≠ 1)
  rw [← Yrank]
  apply dyad_third (hr _ hx hxi) _ _ hy0
  · apply hr _ (add_mem hx hy)
    intro h; rw [Matrix.mul_add,trace_add,not_not.mp hyi,add_zero] at h; exact hxi h
  apply hr _ (sub_mem hx hy)
  intro h; rw [Matrix.mul_sub,trace_sub,not_not.mp hyi,sub_zero] at h; exact hxi h

theorem MinBound.five17 (h : MinBound a b c 7)
    (hn : Fintype.card I ≤ 22) (hp : finrank F₃ P = 2)
    (hl : S ≤ byCols P) (hd : 5 ≤ finrank F₃ S) (ha : active a S ⊆ s) :
    17 ≤ s.ncard := by
  have hc := h.formula.computes ha
  have ht := (five_lb I hp hl hd).output hc (cols_sends hl)
  have he := h.trd.plane (by decide) hp (hc.has_plane hp hl (by omega))
  have := ncard_parts s
  rw [cols_dim,hp] at ht
  omega

theorem MinBound.four14 (h : MinBound a b c 7)
    (hn : Fintype.card I ≤ 22) (hp : finrank F₃ P = 2)
    (hl : S ≤ byCols P) (hd : 4 ≤ finrank F₃ S) :
    14 ≤ (active a S).ncard := by
  have hc := h.formula.computes (Set.Subset.refl (active a S))
  have hk := four_lb I hp hl hd
  have ht := h.formula.four_support hn hp hl hd (.refl _)
  have hm := ncard_parts (active a S)
  have he := h.trd.plane (by decide) hp (hc.has_plane hp hl hd)
  by_cases hr : finrank F₃ (rightDirs S) = 3
  · have := (wide_four_lb I hp hl hd hr).output hc (cols_sends hl)
    rw [cols_dim,hp] at this
    omega
  have hr' : finrank F₃ (rightDirs S) = 2 := by
    have := rect_bound hp hl
    have hj := (rightDirs S).finrank_le
    rw [dimV] at hj
    omega
  have hb := h.snd.plane' (by decide) hr' hc.right_dirs
  have hf := hk.joint hc (.refl _) hl (right_min.mp le_rfl)
  rw [hp,hr'] at hf
  omega

theorem MinBound.side22 (h : MinBound a b c 7)
    (hn : Fintype.card I ≤ 22) (hx : X.rank = 1) :
    5 ≤ width b (seen a X) ∧ (9 ≤ wt a X → 6 ≤ width b (seen a X)) := by
  have he := dim_perp_hull b (seen a X)
  have hp := plane_normal ((rPart_dim _).trans hx)
  have hl := perp_hull_le_cols (h.formula.gives (Set.Subset.refl (seen a X))).right_space
  have := h.fst X hx
  have := ncard_parts (seen a X)
  have hh := h.cycle.five17 hn hp hl (ha := perp_scope b _)
  have hf := fun hd => (h.cycle.four14 hn hp hl hd).trans (Set.ncard_mono (perp_scope b _))
  unfold wt at *
  omega

theorem MinBound.small22 (h : MinBound a b c 7)
    (hn : Fintype.card I ≤ 22) (hx : X.rank = 1) (hw : wt a X ≤ 8) :
    (wt a X = 7 ∧ width b (seen a X) = 5 ∧ width c (seen a X) = 5) ∨
    (wt a X = 8 ∧ (width b (seen a X) = 5 ∨ width c (seen a X) = 5)) := by
  have := h.fst X hx
  have := (h.side22 hn hx).1
  have hh := (h.flip.side22 hn (X := Xᵀ) (by rwa [rank_transpose])).1
  rw [seen_transpose,flip_width] at hh
  have := h.formula.factor_rank X
  omega

section

variable {k l m : I} {p : V F₃}

theorem MinBound.seven_read (h : MinBound a b c 7) (hn : Fintype.card I ≤ 22)
    (hp : finrank F₃ P = 1) (hx : X ∈ byCols P) (hx0 : X ≠ 0) (hw : wt a X = 7) :
    width b (seen a X) = 5 ∧ width c (seen a X) = 5 ∧
    readWidth c (perp (byCols P)) (seen a X) = 2 := by
  have hr := pure_cols hp le_rfl _ hx hx0
  have hl := (h.formula.gives (Set.Subset.refl (seen a X))).left_space
  rw [Submodule.eq_of_le_of_finrank_eq (cPart_le.mpr hx)
    ((cPart_dim _).trans (hr.trans hp.symm))] at hl
  have hh : readWidth c (perp (byCols P)) (seen a X) + 3 * finrank F₃ P =
      width c (seen a X) := exteriorTests_dim hl
  have := h.small22 hn hr (by omega)
  omega

theorem Uniform.ray15 (hu : Uniform I 7) (h : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hp : finrank F₃ P = 1)
    (ha : active a (byCols P) ⊆ s) : 15 ≤ s.ncard := by
  let t := active a (byCols P)
  have he := hu.ray14 h hn hp (Set.Subset.refl t)
  have hts : t.ncard ≤ s.ncard := Set.ncard_mono ha
  by_contra! hsmall
  have ht : t.ncard = 14 := by omega
  have hl : LeastSupport a (byCols P) := by
    intro a' b' c' h'
    exact ht.le.trans (hu.ray14 h' hn hp (.refl _))
  obtain ⟨hc,hb,hw⟩ := (h.computes (Set.Subset.refl t)).ruling_width hp
  have hv := dim_perp_hull c t
  have hh : width c t = 8 := by
    have := ncard_parts t
    by_contra heq
    have := (hu h.cycle.cycle).seven_pencil' (plane_normal hp) (perp_hull_le_rows hc)
      (by omega) (perp_scope _ _)
    omega
  have hd : readWidth c (perp (byCols P)) t + 3 * finrank F₃ P = width c t :=
    exteriorTests_dim hc
  rw [hp,hh] at hd
  have he : (active a (byCols P)).ncard = 14 := ht
  have hL : readWidth c (perp (byCols P)) (active a (byCols P)) = 5 := by change readWidth c _ t = 5;omega
  refine no_large_cells (a := a) (c := c) hp rfl (by omega) (S := byCols P) (T := perp (byCols P))
    (by omega) (by omega) ?_ ?_ ?_
  · exact fun X hx h0 => ⟨(hu h).fst _ (pure_cols hp le_rfl _ hx h0),by omega⟩
  · exact fun _ _ hx h0 hw => ((hu h).seven_read hn hp hx h0 hw).2.2.le
  intro i hi hr
  exact ⟨hl.cell_bound h (cols_sends le_rfl) (show active a (byCols P) = t from rfl)
    (by omega) hi hr,by omega⟩

theorem Uniform.cap7 (hu : Uniform I 7) (h : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hp : finrank F₃ P = 2)
    (ha : hull a s ≤ byRows P) : s.ncard ≤ 7 := by
  have := hu.ray15 h hn (normal_line hp) (s := sᶜ)
    (by rw [← perp_rows];exact (active_mono _ (perp_anti ha)).trans (perp_scope _ _))
  have := ncard_parts s
  omega

theorem Uniform.cap7' (hu : Uniform I 7) (h : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hp : finrank F₃ P = 2)
    (ha : hull a s ≤ byCols P) : s.ncard ≤ 7 := by
  apply hu.cap7 h.flip hn hp
  rw [turn_hull,← turn_cols]
  exact flip_subset ha

end

theorem Uniform.three_in_row (hu : Uniform I 7) (h : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hp : finrank F₃ P = 1) (hs : hull a s ≤ byRows P) :
    s.ncard ≤ 3 := by
  by_contra! hh
  obtain ⟨Z,_,hz,ht⟩ := h.ruling_short hn hp hs hh
  have := ((hu h).trd.mono_support hz ht)
  have := h.ruling_capacity hn hp hs
  have := ncard_parts s
  omega

theorem Uniform.same_rows (hu : Uniform I 7) (h : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hp : finrank F₃ P = 2) (hq : finrank F₃ Q = 2)
    (hs : hull a s ≤ byRows P) (ht : hull a t ≤ byRows Q)
    (hs' : s.ncard = 7) (ht' : t.ncard = 7) (hc : 4 ≤ (s ∩ t).ncard) :
    s = t := by
  have he : P = Q := by
    by_contra hne
    have hl : P ⊓ Q < P := lt_of_le_not_ge inf_le_left
      (fun hh => hne (Submodule.eq_of_le_of_finrank_eq (hh.trans inf_le_right) (hp.trans hq.symm)))
    have hh := finrank_lt_finrank_of_lt hl
    have hd := dim_inter P Q
    rw [dimV] at hd
    have hd' : finrank F₃ (P ⊓ Q : Lines F₃) = 1 := by omega
    have hsub : hull a (s ∩ t) ≤ byRows (P ⊓ Q) :=
      fun X hx i => ⟨mem_rows.mp (hs (hull_mono _ Set.inter_subset_left hx)) i,
        mem_rows.mp (ht (hull_mono _ Set.inter_subset_right hx)) i⟩
    have := hu.three_in_row h hn hd' hsub
    omega
  subst Q
  have hm : hull a (s ∪ t) ≤ byRows P :=
    hull_le.mpr fun _ hi => hi.elim (fun h => hs (mem_hull _ h)) (fun h => ht (mem_hull _ h))
  have hs₁ := hu.cap7 h hn hp hm
  exact (Set.eq_of_subset_of_ncard_le Set.subset_union_left (hs₁.trans hs'.ge)).trans
    (Set.eq_of_subset_of_ncard_le Set.subset_union_right (hs₁.trans ht'.ge)).symm

theorem Formula.seven_case (h : Formula a b c)
    (hx : X ∈ byCols P) (hr : X.rank = 2) (hw : wt a X = 7) :
    hull b (seen a X) ≤ byRows (rPart X) ∨ hull c (seen a X) ≤ byCols P := by
  have hh := h.gives (Set.Subset.refl (seen a X))
  have := h.factor_rank X
  rcases le_or_gt (width b (seen a X)) 6 with hb|hb
  · exact Or.inl (Submodule.eq_of_le_of_finrank_le hh.right_space
      (by rw [rows_dim,rPart_dim,hr];exact hb)).ge
  have hc := (Submodule.eq_of_le_of_finrank_le hh.left_space
    (by rw [cols_dim,cPart_dim,hr];change width c (seen a X) ≤ _;omega)).ge
  exact Or.inr (hc.trans (cols_sub (cPart_le.mpr hx)))

theorem Uniform.cross_plane (hu : Uniform I 7) (h : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hp : finrank F₃ P = 2)
    (hq : finrank F₃ Q = 2) (hl : S ≤ byCols P)
    (hs : hull b s ≤ byRows Q) (ht : hull c t ≤ byCols P)
    (hs' : s.ncard = 7) (ht' : t.ncard = 7)
    (hi : i ∈ active a S \ (s ∪ t))
    (hi' : (active a S \ (s ∪ t)).ncard = 1) : False := by
  have hb : b i ∉ byRows Q := by
    intro he
    have := hu.cap7 h.cycle hn hq (s := insert i s) (hull_le.mpr (by
      rintro j (rfl|hj)
      · exact he
      exact hs (mem_hull b hj)))
    rw [Set.ncard_insert_of_notMem (fun hj => hi.2 (Or.inl hj))] at this
    omega
  have hc : c i ∉ byCols P := by
    intro he
    have := hu.cap7' h.cycle.cycle hn hp (s := insert i t) (hull_le.mpr (by
      rintro j (rfl|hj)
      · exact he
      exact ht (mem_hull c hj)))
    rw [Set.ncard_insert_of_notMem (fun hj => hi.2 (Or.inr hj))] at this
    omega
  obtain ⟨Y,hy,hyi⟩ := separator hb
  obtain ⟨Z,hz,hzi⟩ := separator hc
  obtain ⟨X,hx,hxi⟩ := hi.1
  have hm := mem_perp'.mp hz _ (cols_sends hl hx Y)
  rw [h,Finset.sum_eq_single i] at hm
  · exact mul_ne_zero (mul_ne_zero hxi hyi) hzi hm
  · intro j _ hji
    by_cases hj : j ∈ seen a X
    · have hst : j ∈ s ∪ t := by_contra fun he => hji ((Set.ncard_le_one).mp hi'.le
        j ⟨seen_active a hx hj,he⟩ i hi)
      rcases hst with hs'|ht'
      · rw [mem_perp'.mp hy _ (hs (mem_hull b hs')),mul_zero,zero_mul]
      rw [mem_perp'.mp hz _ (ht (mem_hull c ht')),mul_zero]
    rw [not_not.mp hj,zero_mul,zero_mul]
  simp

theorem Uniform.not_both (hu : Uniform I 7) (h : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hp : finrank F₃ P = 2)
    (hl : S ≤ byCols P) (hc : ElevenCode a S)
    (hx : X ∈ S) (hy : Y ∈ S) (hw : wt a X = 7) (hv : wt a Y = 7)
    (hxy : Apart F₃ X Y) : X.rank = 1 ∨ Y.rank = 1 := by
  by_contra! hne
  have hX : X.rank = 2 := by
    have := rank_nonzero hxy.1;have := h.weight X;omega
  have hY : Y.rank = 2 := by
    have := rank_nonzero hxy.ne;have := h.weight Y;omega
  have hw' : (seen a X).ncard = 7 := hw
  have hv' : (seen a Y).ncard = 7 := hv
  have ht : (seen a X ∪ seen a Y).ncard = 10 := by
    have := hc.pencils (sup_le ((span_singleton_le_iff_mem _ _).mpr hx)
      ((span_singleton_le_iff_mem _ _).mpr hy)) hxy.dim
    rw [← hxy.seen_union hxy.dim (mem_sup_left (mem_span_singleton_self X))
      (mem_sup_right (mem_span_singleton_self Y))] at this
    have := hc.upper (add_mem hx hy)
    have := hc.upper (sub_mem hx hy)
    have := four_weights a X Y
    omega
  have hsub := Set.union_subset (seen_active a hx) (seen_active a hy)
  have he : (active a S \ (seen a X ∪ seen a Y)).ncard = 1 := by
    have := Set.ncard_sdiff_add_ncard_of_subset hsub
    have := hc.size_eq;omega
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show
    (active a S \ (seen a X ∪ seen a Y)).ncard ≠ 0 by omega)
  have hi' := Set.ncard_union_add_ncard_inter (seen a X) (seen a Y)
  have hn' : seen a X ≠ seen a Y := by intro hh;rw [hh,Set.union_self] at ht;omega
  have hx' := (rPart_dim X).trans hX
  have hy' := (rPart_dim Y).trans hY
  rcases h.seven_case (hl hx) hX hw with hb|hb <;>
    rcases h.seven_case (hl hy) hY hv with hd|hd
  · exact hn' (hu.same_rows h.cycle hn hx' hy' hb hd hw' hv' (by omega))
  · exact hu.cross_plane h hn hp hx' hl hb hd hw' hv' hi he
  · rw [Set.union_comm] at hi he
    exact hu.cross_plane h hn hp hy' hl hd hb hv' hw' hi he
  have := hu.cap7' h.cycle.cycle hn hp
    (s := seen a X ∪ seen a Y)
    (hull_le.mpr fun _ hj => hj.elim (fun h => hb (mem_hull _ h)) (fun h => hd (mem_hull _ h)))
  omega

theorem ElevenCode.alt (hc : ElevenCode a S) (hi : i ∈ active a S) (hx : X ∈ S) (hX : wt a X = 9)
    (hxi : i ∉ seen a X) :
    (∃ P : Lines F₃, finrank F₃ P = 1 ∧ cut a S i ≤ byCols P) ∨
    (∃ Q : Lines F₃, finrank F₃ Q = 1 ∧ cut a S i ≤ byRows Q) ∨
    ∃ Y ∈ cut a S i, wt a Y = 7 ∧ Y.rank ≠ 1 := by
  obtain ⟨hd,hs,_⟩ := hc.at_point hi
  have hx' : X ∈ cut a S i := ⟨hx,not_not.mp hxi⟩
  have hx0 : X ≠ 0 := by intro h0; simp [h0,wt,seen] at hX
  obtain ⟨Y,hy,hxy⟩ := pair_inside hd.ge hx' hx0
  obtain ⟨hY,hp,hm⟩ := triples_at_nine hX hd hs hx' hy hxy fun _ hz => hc.lower hz.1
  by_cases hn : ∃ Z ∈ cut a S i, wt a Z = 7 ∧ Z.rank ≠ 1
  · exact Or.inr (Or.inr hn)
  push Not at hn
  have hm' := hn _ (sub_mem hx' hy) hm
  have hs' : Y + (X + Y) = X - Y := by
    have hh : Y + Y = -Y := by
      ext k j
      simp only [Matrix.add_apply,Matrix.neg_apply]
      exact (by decide : ∀ t : F₃, t + t = -t) (Y k j)
    rw [add_left_comm,hh,sub_eq_add_neg]
  have he {L : Family F₃} (h₁ : Y ∈ L) (h₂ : X + Y ∈ L) : cut a S i ≤ L := by
    rw [← hxy.basis hd hx' hy]
    exact sup_le ((span_singleton_le_iff_mem _ _).mpr (by simpa using sub_mem h₂ h₁))
      ((span_singleton_le_iff_mem _ _).mpr h₁)
  rcases dyad_sum (hn Y hy hY) (hn _ (add_mem hx' hy) hp) (by rwa [hs']) with ⟨P,hP,h₁,h₂⟩ | ⟨Q,hQ,h₁,h₂⟩
  · exact Or.inl ⟨P,hP,he h₁ h₂⟩
  exact Or.inr (Or.inl ⟨Q,hQ,he h₁ h₂⟩)

theorem Uniform.nine_clean (hu : Uniform I 7) (h : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hp : finrank F₃ P = 2)
    (hl : S ≤ byCols P) (hc : ElevenCode a S)
    (hi : i ∈ active a S) (hx : X ∈ S) (hX : wt a X = 9)
    (hxi : i ∉ seen a X) (hxr : X.rank = 1) :
    (∃ P : Lines F₃, finrank F₃ P = 1 ∧ cut a S i ≤ byCols P) ∨
    (∃ Q : Lines F₃, finrank F₃ Q = 1 ∧ cut a S i ≤ byRows Q) := by
  rcases hc.alt hi hx hX hxi with he|he|⟨Y,hy,hw,hy'⟩
  · exact Or.inl he
  · exact Or.inr he
  obtain ⟨hd,hs,_⟩ := hc.at_point hi
  have hx' : X ∈ cut a S i := ⟨hx,not_not.mp hxi⟩
  have hx0 : X ≠ 0 := by intro h0; simp [h0,wt,seen] at hX
  have hy0 : Y ≠ 0 := by intro h0; simp [h0,wt,seen] at hw
  have hyx : Apart F₃ Y X := by
    refine ⟨hy0,fun h => ?_⟩
    have hh : seen a X ⊆ seen a Y := by
      rw [← active_line a Y];exact seen_active _ h
    have := Set.ncard_mono hh;unfold wt at *;omega
  obtain ⟨_,h₁,h₂⟩ := triples_at_nine hX hd hs hx' hy hyx.symm (fun _ hz => hc.lower hz.1)
  apply False.elim
  apply hy'
  apply dyad_third hxr _ _ hy0
  · have hh := hyx.plus
    rw [add_comm] at hh
    exact (hu.not_both h hn hp hl hc hy.1 (add_mem hx hy.1) hw h₁ hh).resolve_left hy'
  have hh : Apart F₃ Y (X-Y) := by
    refine ⟨hy0,fun h => hyx.2 ?_⟩
    simpa using add_mem h (mem_span_singleton_self Y)
  exact (hu.not_both h hn hp hl hc hy.1 (sub_mem hx hy.1) hw h₂ hh).resolve_left hy'

theorem Uniform.nine_rank (hu : Uniform I 7) (h : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hp : finrank F₃ P = 2)
    (hl : S ≤ byCols P) (hc : ElevenCode a S)
    (hx : X ∈ S) (hX : wt a X = 9)
    (hi : i ∈ active a S \ seen a X) (hj : j ∈ active a S \ seen a X) (hne : i ≠ j) :
    X.rank = 1 := by
  have hx0 : X ≠ 0 := by intro h0; simp [h0,wt,seen] at hX
  rcases hc.alt hi.1 hx hX hi.2 with ⟨Q,hq,hl'⟩|⟨Q,hq,hl'⟩|⟨Y,hy,hw,hy'⟩
  · exact pure_cols hq hl' _ ⟨hx,not_not.mp hi.2⟩ hx0
  · exact pure_rows hq hl' _ ⟨hx,not_not.mp hi.2⟩ hx0
  rcases hc.alt hj.1 hx hX hj.2 with ⟨Q,hq,hl'⟩|⟨Q,hq,hl'⟩|⟨Z,hz,hw',hz'⟩
  · exact pure_cols hq hl' _ ⟨hx,not_not.mp hj.2⟩ hx0
  · exact pure_rows hq hl' _ ⟨hx,not_not.mp hj.2⟩ hx0
  have hyx : Apart F₃ Y X := by
    refine ⟨by intro h0; simp [h0,wt,seen] at hw,fun h => ?_⟩
    have hh : seen a X ⊆ seen a Y := by rw [← active_line a Y];exact seen_active _ h
    have := Set.ncard_mono hh;unfold wt at *;omega
  have hyj : j ∈ seen a Y := by
    by_contra he
    have hle : cut a S i ≤ cut a S j := by
      rw [← hyx.basis (hc.at_point hi.1).1 hy ⟨hx,not_not.mp hi.2⟩]
      exact sup_le ((span_singleton_le_iff_mem _ _).mpr ⟨hy.1,not_not.mp he⟩)
        ((span_singleton_le_iff_mem _ _).mpr ⟨hx,not_not.mp hj.2⟩)
    have h' := hc.together hi.1 hj.1 hne
    rw [sup_eq_right.mpr hle] at h'
    have hh := (hc.at_point hj.1).1
    rw [h',hc.dim] at hh
    contradiction
  have hap := apart_by_index (X := Y) (Y := Z)
    (by intro h0;simp [h0,wt,seen] at hw') hyj (fun hn => hn hz.2)
  exact ((hu.not_both h hn hp hl hc hy.1 hz.1 hw hw' hap).elim hy' hz').elim

theorem Uniform.full_private (hu : Uniform I 7) (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank F₃ P = 1) (hl : S ≤ byCols P)
    (hd : finrank F₃ S = 2) (hs : (active a S).ncard = 10)
    (hx : X ∈ S) (hX : wt a X = 9) (hi : i ∈ seen a X) :
    ∃ Z ∈ perp (byCols P), i ∈ seen c Z ∧ seen c Z ∩ active a S ⊆ cell a S i := by
  have hpure := pure_cols hp hl
  have least : LeastSupport a S := by
    intro a' b' c' h'
    have hh := ((hu h').fst.counts (by decide) hpure (Set.Subset.refl _)).2.1 hd
    omega
  have he : finrank F₃ (cut a S i) = 1 := by
    have := dim_cut a S (seen_active a hx hi)
    unfold cut;omega
  obtain ⟨Y,hy,hy0⟩ := nonzero_of_dim he.ge
  have hxy : Apart F₃ X Y := by
    apply Apart.symm
    refine ⟨hy0,fun h => hi ?_⟩
    obtain ⟨t,rfl⟩ := mem_span_singleton.mp h
    rw [Matrix.mul_smul,trace_smul,show trace (a i * Y) = 0 from hy.2,smul_zero]
  have hw := (triples_at_nine hX hd hs hx hy.1 hxy
    fun _ hz h0 => (hu h).fst _ (hpure _ hz h0)).1
  have ht : active a (cut a S i) = seen a Y := by
    rw [← Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hy)
      ((finrank_span_singleton hy0).trans he.symm),active_line]
  have hh := hpure _ hy.1 hy0
  have hcy := ((hu h).small22 hn hh (by omega)).resolve_right (fun he => by omega)
  have hc : byCols P ≤ hull c (seen a Y) := by
    have hm := (h.gives (Set.Subset.refl (seen a Y))).left_space
    rwa [Submodule.eq_of_le_of_finrank_eq (cPart_le.mpr (hl hy.1))
      ((cPart_dim _).trans (hh.trans hp.symm))] at hm
  refine least.isolate_three h rfl ht (seen_active a hx hi) ?_ (cols_sends hl) hc ?_
  · have := Set.ncard_sdiff_add_ncard_of_subset (seen_active a hy.1)
    unfold wt at hw;omega
  have ha := hc.trans (hull_mono c (seen_active a hy.1))
  have hv := fun hd => ((hu h.cycle.cycle.flip).four14 hn (plane_normal hp)
    (show turn (perp (hull c (active a S))) ≤ byCols (normal P) by
      rw [← turn_rows];exact flip_subset (perp_hull_le_rows ha)) hd).trans
    (Set.ncard_mono (show active (flipList c) (turn (perp (hull c (active a S)))) ⊆
      (active a S)ᶜ by rw [flip_active];exact perp_scope _ _))
  simp only [turn_dim] at hv
  have := dim_perp_hull c (active a S)
  have := ncard_parts (active a S)
  omega

theorem Uniform.full_private' (hu : Uniform I 7) (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank F₃ P = 1) (hl : S ≤ byRows P)
    (hd : finrank F₃ S = 2) (hs : (active a S).ncard = 10)
    (hx : X ∈ S) (hX : wt a X = 9) (hi : i ∈ seen a X) :
    ∃ Y, i ∈ seen b Y ∧ seen b Y ∩ active a S ⊆ cell a S i := by
  obtain ⟨Y,_,hyi,hy⟩ := hu.full_private h.flip hn hp (flip_subset hl)
    (by rwa [turn_dim]) (by rwa [flip_active]) (X := Xᵀ)
    (by rwa [turn_mem,transpose_transpose]) (by rwa [wt_transpose]) (by rwa [seen_transpose])
  rw [flip_active,turn_cell] at hy
  have he : seen (flipList b) Y = seen b Yᵀ := by
    simpa using seen_transpose b Yᵀ
  rw [he] at hy hyi
  exact ⟨_,hyi,hy⟩

theorem Uniform.wide_cross (hu : Uniform I 7) (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank F₃ P = 1) (hq : finrank F₃ Q = 1) (hl : S ≤ byCols P) (hr : T ≤ byRows Q)
    (hd : finrank F₃ S = 2) (hd' : finrank F₃ T = 2)
    (hs : (active a S).ncard = 10) (ht : (active a T).ncard = 10)
    (hx : X ∈ S) (hx' : X ∈ T) (hX : wt a X = 9) (hc : ElevenCode a (S ⊔ T)) : False := by
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show (seen a X).ncard ≠ 0 from by unfold wt at hX;omega)
  obtain ⟨Z,hz,hzi,hZ⟩ := hu.full_private h hn hp hl hd hs hx hX hi
  obtain ⟨Y,hyi,hY⟩ := hu.full_private' h hn hq hr hd' ht hx' hX hi
  have he := (hc.at_point (seen_active a (show X ∈ S ⊔ T from mem_sup_left hx) hi)).2.2
  have hm := mem_perp'.mp hz _ (cols_sends hl hx Y)
  rw [h,Finset.sum_eq_single i] at hm
  · exact mul_ne_zero (mul_ne_zero hi hyi) hzi hm
  · intro j _ hji
    by_cases hj : j ∈ seen a X
    · by_cases hjy : j ∈ seen b Y
      · by_cases hjz : j ∈ seen c Z
        · exact (hji (he.le (cell_inter hx hx' hi
            ⟨hZ ⟨hjz,seen_active _ hx hj⟩,hY ⟨hjy,seen_active _ hx' hj⟩⟩))).elim
        rw [not_not.mp hjz,mul_zero]
      rw [not_not.mp hjy,mul_zero,zero_mul]
    rw [not_not.mp hj,zero_mul,zero_mul]
  simp

theorem Uniform.wide_exclude (hu : Uniform I 7) (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp0 : finrank F₃ P = 2) (hl : S ≤ byCols P) (hc : ElevenCode a S) : False := by
  obtain ⟨X,hx,hX⟩ := hc.nine
  have hx0 : X ≠ 0 := by intro h0; simp [h0,wt,seen] at hX
  have hsize := Set.ncard_sdiff_add_ncard_of_subset (seen_active a hx)
  rw [hc.size_eq,show (seen a X).ncard = 9 from hX] at hsize
  obtain ⟨i,hi,j,hj,hne⟩ := (Set.one_lt_ncard (s := active a S \ seen a X)).mp (by omega)
  have hX' := hu.nine_rank h hn hp0 hl hc hx hX hi hj hne
  have he := hc.together hi.1 hj.1 hne
  obtain ⟨hdi,hsi,_⟩ := hc.at_point hi.1
  obtain ⟨hdj,hsj,_⟩ := hc.at_point hj.1
  have hxi : X ∈ cut a S i := ⟨hx,not_not.mp hi.2⟩
  have hxj : X ∈ cut a S j := ⟨hx,not_not.mp hj.2⟩
  rcases hu.nine_clean h hn hp0 hl hc hi.1 hx hX hi.2 hX' with ⟨P,hP,hp⟩|⟨P,hP,hp⟩ <;>
    rcases hu.nine_clean h hn hp0 hl hc hj.1 hx hX hj.2 hX' with ⟨Q,hQ,hq⟩|⟨Q,hQ,hq⟩
  · have hr := pure_cols hP hp _ hxi hx0
    have ep := Submodule.eq_of_le_of_finrank_eq (cPart_le.mpr (hp hxi))
      ((cPart_dim _).trans (hr.trans hP.symm))
    have eq := Submodule.eq_of_le_of_finrank_eq (cPart_le.mpr (hq hxj))
      ((cPart_dim _).trans (hr.trans hQ.symm))
    rw [eq.symm.trans ep] at hq
    have hl := Submodule.eq_of_le_of_finrank_le
      (show S ≤ byCols P by rw [← he];exact sup_le hp hq) (by rw [cols_dim,hP,hc.dim])
    have hs := hc.size_eq
    rw [hl] at hs
    have := hu.ray15 h hn hP (Set.Subset.refl _)
    omega
  · exact hu.wide_cross h hn hP hQ hp hq hdi hdj hsi hsj hxi hxj hX (by rwa [he])
  · exact hu.wide_cross h hn hQ hP hq hp hdj hdi hsj hsi hxj hxi hX (by rwa [sup_comm,he])
  have hr := pure_rows hP hp _ hxi hx0
  have ep := Submodule.eq_of_le_of_finrank_eq (rPart_le.mpr (hp hxi))
    ((rPart_dim _).trans (hr.trans hP.symm))
  have eq := Submodule.eq_of_le_of_finrank_eq (rPart_le.mpr (hq hxj))
    ((rPart_dim _).trans (hr.trans hQ.symm))
  rw [eq.symm.trans ep] at hq
  have hl := Submodule.eq_of_le_of_finrank_le
    (show S ≤ byRows P by rw [← he];exact sup_le hp hq) (by rw [rows_dim,hP,hc.dim])
  have hs := hc.size_eq
  rw [hl] at hs
  have := h.ruling_support' hn hP (Set.Subset.refl _)
  omega

theorem Uniform.triple12 (hu : Uniform I 7) (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank F₃ P = 2) (hl : S ≤ byCols P) (hd : 3 ≤ finrank F₃ S)
    (ha : active a S ⊆ s) : 12 ≤ s.ncard := by
  by_contra! hsmall
  have hs : (active a S).ncard ≤ 11 := (Set.ncard_mono ha).trans (by omega)
  have hd' : finrank F₃ S = 3 := by
    have := h.four_support hn hp hl (ha := ha)
    omega
  refine hu.wide_exclude h hn hp hl (S := S) ⟨hd',hs,?_,fun T ht hd => hu.pencil10 h hn hp (ht.trans hl) hd (.refl _)⟩
  intro X hx hx0
  exact Set.nonempty_of_ncard_ne_zero (show (seen a X).ncard ≠ 0 from
    Nat.ne_of_gt ((show 0 < 6 by decide).trans_le ((hu h).distance_seven hx0)))

theorem Uniform.triple12' (hu : Uniform I 7) (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank F₃ P = 2) (hl : S ≤ byRows P) (hd : 3 ≤ finrank F₃ S)
    (ha : active a S ⊆ s) : 12 ≤ s.ncard := by
  apply hu.triple12 h.flip hn hp (S := turn S)
  · exact flip_subset hl
  · rwa [turn_dim]
  rwa [flip_active]

/-- A four-dimensional block used in both extremal support cases.
The estimates below apply before deciding whether the support has size 14 or 15. -/
structure FourSection (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (S : Family F₃) : Prop where
  min : Uniform I 7
  formula : Formula a b c
  length : Fintype.card I ≤ 22
  plane : finrank F₃ P = 2
  block : S ≤ byCols P
  dim : finrank F₃ S = 4
  scope : active a S = s
  least : LeastSupport a S

namespace FourSection

theorem read_bounds (h : FourSection a b c s P S) (ht : t ⊆ s) :
    (1 ≤ t.ncard → 1 ≤ readWidth a S t) ∧
    (s.ncard ≤ t.ncard + 11 → 2 ≤ readWidth a S t) ∧
    (s.ncard ≤ t.ncard + 9 → 3 ≤ readWidth a S t) ∧
    (s.ncard ≤ t.ncard + 5 → 4 ≤ readWidth a S t) := by
  let L := S ⊓ perp (hull a t)
  have he : readWidth a S t + finrank F₃ L = 4 := (read_sum a S t).trans h.dim
  have ha : active a L ⊆ s \ t :=
    Set.subset_inter ((active_mono _ inf_le_left).trans h.scope.le)
      ((active_mono _ inf_le_right).trans (perp_scope a t))
  have hl : L ≤ byCols P := inf_le_left.trans h.block
  have hd := Set.ncard_sdiff_add_ncard_of_subset ht
  refine ⟨?_,?_,?_,?_⟩
  · intro hn
    obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show t.ncard ≠ 0 by omega)
    exact Nat.pos_of_ne_zero fun hz => (read_zero _ _ _).mp hz hi (h.scope.ge (ht hi))
  · intro hn
    by_contra! hsmall
    have := h.min.triple12 h.formula h.length h.plane hl (by omega) ha
    omega
  · intro hn
    by_contra! hsmall
    obtain ⟨X,hx,Y,hy,hxy⟩ := some_pair (A := L) (by omega)
    have hv := sup_le ((span_singleton_le_iff_mem _ _).mpr hx) ((span_singleton_le_iff_mem _ _).mpr hy)
    have := h.min.pencil10 h.formula h.length h.plane (hv.trans hl) hxy.dim ((active_mono _ hv).trans ha)
    omega
  intro hn
  by_contra! hsmall
  obtain ⟨X,hx,hx0⟩ := nonzero_of_dim (A := L) (by omega)
  have := ((h.min h.formula).distance_seven hx0).trans (Set.ncard_mono ((seen_active _ hx).trans ha))
  omega

theorem pair_width (h : FourSection a b c s P S) (ht : t ⊆ s)
    (ht' : t.ncard = 2) (hr : readWidth a S t ≤ 1) : 2 ≤ width b t := by
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show t.ncard ≠ 0 by omega)
  have he : S ⊓ perp (hull a t) = cut a S i := by
    refine Submodule.eq_of_le_of_finrank_le
      (fun _ hx => ⟨hx.1,mem_perp_hull.mp hx.2 _ hi⟩) ?_
    have := dim_cut a S (h.scope.ge (ht hi))
    have := read_sum a S t
    unfold cut;omega
  apply h.least.cell_pair h.formula (i := i) _ ht'.ge
  intro j hj
  refine ⟨h.scope.ge (ht hj),?_⟩
  rw [← he]
  exact fun ⟨_,hx,hxj⟩ => hxj (mem_perp_hull.mp hx.2 _ hj)

theorem on_word (h : FourSection a b c s P S) (hz : Z ∈ byRows (normal P))
    (ht : seen (maskList c s) Z = t) :
    width b t + readWidth a S t ≤ t.ncard := by
  rw [mask_seen] at ht
  exact h.formula.word_cost (cols_sends h.block) h.scope.le ((perp_cols P).ge hz) ht

theorem on_pair (h : FourSection a b c s P S) (hz : Z ∈ byRows (normal P))
    (hy : Y ∈ byRows (normal P)) (ht : seen (maskList c s) Z = t)
    (hu : seen (maskList c s) Y ∪ t = u) :
    width b u + readWidth a S t + readWidth a S (u \ t) ≤ u.ncard := by
  rw [mask_seen] at hu ht
  exact h.formula.two_costs (cols_sends h.block) h.scope.le
    ((perp_cols P).ge hz) ((perp_cols P).ge hy) ht hu

/-- After deleting at most three positions the block still contains a
nonzero test. Its row space supplies a plane for the two support bounds. -/
theorem surviving (h : FourSection a b c s P S) (hv : u ⊆ s)
    (hu : s.ncard ≤ u.ncard + 3) :
    (11 ≤ u.ncard → 7 ≤ width b u) ∧ (13 ≤ u.ncard → 8 ≤ width b u) := by
  have hh := Set.ncard_sdiff_add_ncard_of_subset hv
  have := read_sum a S (s \ u)
  have := read_le a S (s \ u)
  have := h.dim
  obtain ⟨X,hx,hx0⟩ := nonzero_of_dim (A := S ⊓ perp (hull a (s \ u))) (by omega)
  have hw : seen a X ⊆ u := by
    intro k hk
    by_contra hk'
    exact hk (mem_perp_hull.mp hx.2 _ ⟨h.scope.le (seen_active a hx.1 hk),hk'⟩)
  obtain ⟨p,hp,hp0⟩ := nonzero_of_dim (A := rPart X) (by rw [rPart_dim]; exact rank_nonzero hx0)
  have hb := (rows_sub ((span_singleton_le_iff_mem _ _).mpr hp)).trans (h.formula.gives hw).right_space
  have hl := perp_hull_le_cols hb
  have hp := plane_normal (finrank_span_singleton hp0)
  have := ncard_parts u
  have := h.length
  have := dim_perp_hull b u
  have := h.min.triple12 h.formula.cycle h.length hp hl (ha := perp_scope b u)
  refine ⟨by omega,?_⟩
  intro hn
  by_contra! hsmall
  obtain ⟨Y,hy,Z,hz,hyz⟩ := some_pair (A := perp (hull b u)) (by omega)
  have he := sup_le ((span_singleton_le_iff_mem _ _).mpr hy) ((span_singleton_le_iff_mem _ _).mpr hz)
  have := h.min.pencil10 h.formula.cycle h.length hp (he.trans hl) hyz.dim
    ((active_mono _ he).trans (perp_scope b u))
  omega

end FourSection

structure Slim (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (S : Family F₃) :
    Prop extends FourSection a b c s P S where
  size : s.ncard = 14

namespace Slim

theorem fresh (h : Slim a b c s P S) : finrank F₃ (rightDirs S) = 3 := by
  by_contra hq
  have hc := h.formula.computes h.scope.le
  have hq' : finrank F₃ (rightDirs S) = 2 := by
    have := rect_bound h.plane h.block
    have hh := (rightDirs S).finrank_le
    rw [dimV] at hh
    have := h.dim
    omega
  have := (h.min h.formula).snd.plane' (by decide) hq' hc.right_dirs
  have := (h.min h.formula).trd.plane (by decide) h.plane (hc.has_plane h.plane h.block h.dim.ge)
  have := ncard_parts s
  have := h.length
  have := h.size
  have hv := (four_lb I h.plane h.block h.dim.ge).joint hc h.scope.ge h.block (right_min.mp le_rfl)
  rw [h.plane,hq'] at hv
  omega

theorem wide (h : Slim a b c s P S) : width b s = 9 :=
  (h.formula.computes h.scope.le).right_full h.fresh

theorem tight (h : Slim a b c s P S) : width c s = 8 := by
  have hc := h.formula.computes h.scope.le
  have := (h.min h.formula).trd.plane (by decide) h.plane (hc.has_plane h.plane h.block h.dim.ge)
  have := ncard_parts s
  have := h.length
  have := h.size
  have hv := (wide_four_lb I h.plane h.block h.dim.ge h.fresh).output hc (cols_sends h.block)
  rw [cols_dim,h.plane] at hv
  omega

theorem limits (h : Slim a b c s P S) (ht : t ⊆ s) :
    (1 ≤ t.ncard → 1 ≤ readWidth a S t) ∧
    (3 ≤ t.ncard → 2 ≤ readWidth a S t) ∧
    (5 ≤ t.ncard → 3 ≤ readWidth a S t) ∧
    (9 ≤ t.ncard → 4 ≤ readWidth a S t) := by
  have := h.read_bounds ht
  have := h.size
  omega

theorem drop (h : Slim a b c s P S) (ht : t ⊆ s) (ht' : t.ncard ≤ 11) :
    t.ncard ≤ width b t + 4 := by
  obtain ⟨v,htv,hv,hv'⟩ := Set.exists_subsuperset_card_eq ht ht' (by rw [h.size];decide)
  have := h.size
  have := (h.surviving hv (by omega)).1 hv'.ge
  have := width_drop b htv
  omega

end Slim

theorem FourSection.full_read (h : FourSection a b c s P S)
    (hp : T ≤ byRows (normal P)) (ha : active (maskList c s) T = u)
    (hu : s.ncard < u.ncard + 6) (ht : t ⊆ s) (ht' : s.ncard ≤ t.ncard + 6) :
    4 ≤ readWidth a S t := by
  by_contra! hsmall
  have := read_sum a S t
  have := h.dim
  obtain ⟨X,hx,hx0⟩ := nonzero_of_dim (A := S ⊓ perp (hull a t)) (by omega)
  have he : seen a X ⊆ s \ t := Set.subset_inter
    ((seen_active a hx.1).trans h.scope.le) ((seen_active a hx.2).trans (perp_scope a t))
  have := Set.ncard_sdiff_add_ncard_of_subset ht
  have := Set.ncard_mono he
  obtain ⟨hr,hh,_⟩ := h.min.six_true h.formula hx0 (by unfold wt;omega)
  have hpX := Submodule.eq_of_le_of_finrank_eq (cPart_le.mpr (h.block hx.1))
    (by rw [cPart_dim,hr,h.plane])
  rw [hpX] at hh
  have hv : seen a X ⊆ s \ u := by
    refine fun k hk => ⟨(he hk).1,?_⟩
    intro hku
    obtain ⟨Z,hz,hkz⟩ := ha.ge hku
    have hz' : Z ∈ perp (hull c (seen a X)) := by rw [hh,perp_cols];exact hp hz
    exact (mask_seen _ _ _).le hkz |>.2 <| mem_perp_hull.mp hz' k hk
  have := Set.ncard_mono hv
  have := Set.ncard_sdiff_add_ncard_of_subset (ha.ge.trans (mask_sub _ _ _))
  have hh : 6 ≤ (seen a X).ncard := (h.min h.formula).distance_seven hx0
  omega

structure SlimProj (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (S T : Family F₃)
    (u : Set I) : Prop extends Slim a b c s P S where
  pencil : T ≤ byRows (normal P)
  two : finrank F₃ T = 2
  total : active (maskList c s) T = u
  scope' : active c (byRows (normal P)) ⊆ sᶜ ∪ u
  lower : ∀ Z ∈ T, Z ≠ 0 → 0 < wt (maskList c s) Z

theorem Slim.project (h : Slim a b c s P S) : ∃ T u, SlimProj a b c s P S T u := by
  let R := byRows (normal P)
  have he : finrank F₃ (perp (hull c s)) = 1 := by
    have := dim_perp_hull c s
    rw [h.tight] at this
    omega
  obtain ⟨Z,hz,hz0⟩ := nonzero_of_dim (A := perp (hull c s)) (by omega)
  have hr : finrank F₃ R = 3 := by unfold R; rw [rows_dim,normal_line h.plane]
  have hz' : Z ∈ R := perp_hull_le_rows
    ((h.formula.computes h.scope.le).has_plane h.plane h.block h.dim.ge) hz
  have hw : 6 ≤ wt c Z := (h.min h.formula.cycle.cycle).distance_seven hz0
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show (seen c Z).ncard ≠ 0 by unfold wt at hw;omega)
  obtain ⟨T,hl,ht,hzt,hR⟩ := masked_pencil c hr hz' hi ((seen_active c hz).trans (perp_scope _ _))
  refine ⟨T,_,h,hl,ht,rfl,hR,?_⟩
  intro Y hy hy0
  have hy' : Y ∉ perp (hull c s) := by
    intro hy0'
    have he := Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hy0')
      ((finrank_span_singleton hy0).trans he.symm)
    exact hzt ((span_singleton_le_iff_mem _ _).mpr hy (he.ge hz))
  have he : (seen (maskList c s) Y).Nonempty := by
    rw [mask_seen]
    by_contra ht
    exact hy' (mem_perp_hull.mpr fun k hk => by_contra fun h => ht ⟨k,hk,h⟩)
  obtain ⟨k,hk⟩ := he
  have := Set.ncard_mono (Set.singleton_subset_iff.mpr hk)
  rwa [Set.ncard_singleton] at this

namespace SlimProj

theorem sub (h : SlimProj a b c s P S T u) : u ⊆ s :=
  h.total.ge.trans (mask_sub _ _ _)

theorem large (h : SlimProj a b c s P S T u) : 7 ≤ u.ncard := by
  have := h.min.ray15 h.formula.cycle.cycle.flip h.length (normal_line h.plane)
    (s := sᶜ ∪ u) (by rw [← turn_rows,flip_active]; exact h.scope')
  have := Set.ncard_union_le sᶜ u
  have := h.size
  have := h.length
  have := ncard_parts s
  omega

theorem three (h : SlimProj a b c s P S T u) (hz : Z ∈ T) (hz0 : Z ≠ 0)
    (ht : seen (maskList c s) Z = t) : 3 ≤ t.ncard := by
  have hts := ht.ge.trans ((seen_active _ hz).trans (mask_sub _ _ _))
  have hl := h.lower Z hz hz0
  rw [wt,ht] at hl
  have he := h.toSlim.on_word (h.pencil hz) ht
  have := (h.toSlim.limits hts).1 hl
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero hl.ne'
  have hb := h.toSlim.least.nonzero h.formula (h.scope.ge (hts hi))
  have hd : 0 < width b t := by
    unfold width
    have hl : finrank F₃ (F₃ ∙ b i) ≤ finrank F₃ (hull b t) := finrank_mono ((span_singleton_le_iff_mem _ _).mpr (mem_hull b hi))
    rwa [finrank_span_singleton hb] at hl
  by_contra! hsmall
  have := h.toSlim.pair_width hts (by omega) (by omega)
  omega

theorem eight (h : SlimProj a b c s P S T u) (hu : 9 ≤ u.ncard)
    (ht : t ⊆ s) (ht' : 8 ≤ t.ncard) : 4 ≤ readWidth a S t := by
  have := h.size
  exact h.full_read h.pencil h.total (by omega) ht (by omega)

theorem loss (h : SlimProj a b c s P S T u) (hz : Z ∈ T) (hz0 : Z ≠ 0)
    (ht : seen (maskList c s) Z = t) :
    (9 ≤ u.ncard → (u \ t).ncard ≤ 2) ∧
    (2 ≤ (u \ t).ncard → width b u + 4 ≤ u.ncard) := by
  obtain ⟨Y,hy,hzy⟩ := pair_inside h.two.ge hz hz0
  have he := hzy.symm.seen_union h.two hy hz (maskList c s)
  rw [h.total,ht] at he
  have htu := Set.subset_union_right.trans he.le
  have hh := h.toSlim.on_pair (h.pencil hz) (h.pencil hy) ht he
  have ht' := htu.trans h.sub
  have hg' : u \ t ⊆ s := Set.sdiff_subset.trans h.sub
  have := h.toSlim.limits ht'
  have := h.toSlim.limits hg'
  have := h.three hz hz0 ht
  have := Set.ncard_sdiff_add_ncard_of_subset htu
  have := h.large
  constructor
  · intro hn
    have := width_drop b h.sub
    have := h.size
    have := h.toSlim.wide
    have := h.toSlim.drop h.sub
    have := h.eight hn ht'
    have := h.eight hn hg'
    omega
  omega

theorem small (h : SlimProj a b c s P S T u) : u.ncard ≤ 8 := by
  by_contra! hbig
  have hm (Z) (hz : Z ∈ T) (hz0 : Z ≠ 0) : u.ncard - 2 ≤ wt (maskList c s) Z := by
    have := (h.loss hz hz0 rfl).1 hbig
    have := Set.ncard_sdiff_add_ncard_of_subset ((seen_active _ hz).trans h.total.le)
    unfold wt;omega
  have := (counts (by decide) h.total.le hm).2.1 h.two
  omega

theorem low (h : SlimProj a b c s P S T u) : width b u + 4 ≤ u.ncard := by
  by_contra! hbig
  have hm (Z) (hz : Z ∈ T) (hz0 : Z ≠ 0) : u.ncard - 1 ≤ wt (maskList c s) Z := by
    have := (h.loss hz hz0 rfl).2
    have := Set.ncard_sdiff_add_ncard_of_subset ((seen_active _ hz).trans h.total.le)
    unfold wt;omega
  have := (counts (by decide) h.total.le hm).2.1 h.two
  have := h.large
  omega

end SlimProj

end

theorem remove_independent (b : I → M K) (ht : t ⊆ s)
    (hi : ∀ i ∈ t, b i ∉ hull b (s \ {i})) :
    width b (s \ t) + t.ncard ≤ width b s := by
  induction t, Set.toFinite t using Set.Finite.induction_on with
  | empty => simp
  | @insert i t hit _ ih =>
    rw [Set.ncard_insert_of_notMem hit]
    have hlt : hull b (s \ insert i t) < hull b (s \ t) := by
      refine lt_of_le_not_ge (hull_mono b (Set.sdiff_subset_sdiff (Set.Subset.refl _)
        (Set.subset_insert _ _))) ?_
      intro h
      exact hi i (by simp) (hull_mono b
        (Set.sdiff_subset_sdiff (Set.Subset.refl _) (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
        (h (mem_hull b ⟨ht (Set.mem_insert i _),hit⟩)))
    have hh : width b (s \ insert i t) < width b (s \ t) := finrank_lt_finrank_of_lt hlt
    have := ih ((Set.subset_insert _ _).trans ht) (fun j hj => hi j (Set.mem_insert_of_mem _ hj))
    omega

section

variable {a b c : I → M F₃} {P Q : Lines F₃} {X Y Z : M F₃} {S T : Family F₃}

/-- There are at most two independent omissions at size 14, and at most
one at size 15. Use the same estimate after excluding an arbitrary set. -/
theorem FourSection.ordinary (h : FourSection a b c s P S) (hw : width b s = 9)
    (hu : u ⊆ s) :
    ∃ t ⊆ s \ u, (s.ncard = 14 → 12 ≤ t.ncard + u.ncard) ∧
      (s.ncard = 15 → 14 ≤ t.ncard + u.ncard) ∧ ∀ i ∈ t, b i ∈ hull b (s \ {i}) := by
  let v := {i ∈ s | b i ∉ hull b (s \ {i})}
  obtain ⟨w,hwv,hsize⟩ := Set.exists_subset_card_eq (min_le_right 3 v.ncard)
  have he : w ⊆ s := fun i hi => (hwv hi).1
  have := remove_independent b he (fun i hi => (hwv hi).2)
  have := Set.ncard_sdiff_add_ncard_of_subset he
  have := h.surviving (show s \ w ⊆ s from Set.sdiff_subset) (by omega)
  have := Set.ncard_sdiff_add_ncard_of_subset (Set.union_subset hu (show v ⊆ s from fun _ hi => hi.1))
  have := Set.ncard_union_le u v
  refine ⟨s \ (u ∪ v),Set.sdiff_subset_sdiff (Set.Subset.refl _) Set.subset_union_left,
    by omega,by omega,?_⟩
  exact fun i hi => by_contra fun hh => hi.2 (Or.inr ⟨hi.1,hh⟩)

/-- If removing two individually redundant positions lowers the width,
a test missing the remaining positions sees both of them. -/
theorem sees_pair (hw : width b s = 9) (hu : u ⊆ s)
    (hl : width b u + s.ncard ≤ u.ncard + 10) (hi : i ∈ s \ u) (hj : j ∈ s \ u)
    (hij : i ≠ j) (hbi : b i ∈ hull b (s \ {i})) (hbj : b j ∈ hull b (s \ {j})) :
    ∃ Y ∈ perp (hull b (s \ {i,j})), i ∈ seen b Y ∧ j ∈ seen b Y := by
  have hsub : u ⊆ s \ {i,j} := by grind
  have ht := Set.ncard_sdiff_add_ncard_of_subset (show ({i,j} : Set I) ⊆ s from
    Set.insert_subset hi.1 (Set.singleton_subset_iff.mpr hj.1))
  rw [Set.ncard_pair hij] at ht
  have := width_drop b hsub
  have := dim_perp_hull b (s \ {i,j})
  obtain ⟨Y,hy,hy0⟩ := nonzero_of_dim (A := perp (hull b (s \ {i,j}))) (by omega)
  have he (k : I) (hk : b k ∈ hull b (s \ {k})) : ¬ seen b Y ∩ s ⊆ {k} := by
    intro hy'
    have hmiss : Y ∈ perp (hull b (s \ {k})) :=
      mem_perp_hull.mpr fun _ h => by_contra fun hn => h.2 (hy' ⟨hn,h.1⟩)
    have hzero : Y ∈ perp (hull b s) := by
      refine mem_perp_hull.mpr fun l hh => by_contra fun hn => ?_
      obtain rfl : l = k := hy' ⟨hn,hh⟩
      exact hn (mem_perp'.mp hmiss _ hk)
    have := dim_perp_hull b s
    rw [Submodule.finrank_eq_zero.mp (show finrank F₃ (perp (hull b s)) = 0 by omega)] at hzero
    exact hy0 hzero
  have hv : seen b Y ∩ s ⊆ {i,j} :=
    fun l h => by_contra fun hh => h.1 (mem_perp_hull.mp hy _ ⟨h.2,hh⟩)
  exact ⟨Y,hy,by have := he j hbj; grind,by have := he i hbi; grind⟩

namespace SlimProj

theorem dense (h : SlimProj a b c s P S T u) :
    ∃ t ⊆ s \ u, 4 ≤ t.ncard ∧ ∀ i ∈ t, b i ∈ hull b (s \ {i}) := by
  obtain ⟨t,ht,ht',_,hb⟩ := h.toFourSection.ordinary h.toSlim.wide h.sub
  have := ht' h.size
  have := h.small
  exact ⟨t,ht,by omega,hb⟩

theorem pair (h : SlimProj a b c s P S T u) (hi : i ∈ s \ u) (hj : j ∈ s \ u)
    (hij : i ≠ j) (hbi : b i ∈ hull b (s \ {i})) (hbj : b j ∈ hull b (s \ {j})) :
    ∃ Y ∈ perp (hull b (s \ {i,j})), i ∈ seen b Y ∧ j ∈ seen b Y := by
  exact sees_pair h.toSlim.wide h.sub (by rw [h.size]; have := h.low;omega) hi hj hij hbi hbj

end SlimProj

end

theorem Computes.rect_cols (h : Computes a b c s (rectangle P Q))
    (hQ : finrank K Q = 1) : byCols P ≤ hull c s := by
  obtain ⟨q,hq,hq0⟩ := nonzero_of_dim (A := Q) (by omega)
  apply cols_le_iff.mpr
  intro p hp v
  have he := (h (dy_rect hp hq)).left_space
  rw [cPart_dy hq0] at he
  exact he (dy_rect (mem_span_singleton_self p) (show v ∈ ⊤ from trivial)).1

theorem Formula.width_sum (h : Formula a b c) (hl : S ≤ byRows Q) :
    width c (active a S) + width b (active a S) ≤ (active a S).ncard + 3 * finrank K Q := by
  have hd : turn S ≤ byCols Q := by rw [← turn_rows];exact flip_subset hl
  have hv := h.flip.active_read (cols_sends hd)
  rw [flip_active,flip_width] at hv
  have := read_sum (flipList b) (perp (byCols Q)) (active a S)
  have := finrank_mono (show perp (byCols Q) ⊓ perp (hull (flipList b) (active a S))
    ≤ perp (hull (flipList b) (active a S)) from inf_le_right)
  have hh := perp_dim (byCols Q)
  rw [cols_dim] at hh
  have he := dim_perp_hull (flipList b) (active a S)
  rw [flip_width] at he
  omega

section

variable {a b c : I → M F₃} {P Q : Lines F₃} {X Y Z : M F₃} {S T : Family F₃}

end

theorem right_submodular (S T : Family K) :
    finrank K (rightDirs (S ⊔ T)) + finrank K (rightDirs (S ⊓ T)) ≤
    finrank K (rightDirs S) + finrank K (rightDirs T) := by
  rw [← finrank_sup_add_finrank_inf_eq (rightDirs S) (rightDirs T)]
  have hs : S ≤ byRows (rightDirs S) := right_min.mp le_rfl
  have ht : T ≤ byRows (rightDirs T) := right_min.mp le_rfl
  exact Nat.add_le_add (finrank_mono (right_min.mpr (sup_le (hs.trans (rows_sub le_sup_left))
    (ht.trans (rows_sub le_sup_right))))) (finrank_mono (le_inf (right_min.mpr (inf_le_left.trans hs))
      (right_min.mpr (inf_le_right.trans ht))))

section

variable {a b c : I → M F₃} {P Q : Lines F₃} {X Y Z : M F₃} {S T : Family F₃}

omit [Fintype I] in
theorem perfect_cut (hp : finrank F₃ P = 2) (hl : S ≤ byCols P)
    (hd : finrank F₃ S = 4) (hw : finrank F₃ (rightDirs S) = 3)
    (hit : ∀ U ≤ S, finrank F₃ (rightDirs U) < finrank F₃ U → ∃ i ∈ t, i ∈ active a U) :
    ∃ i ∈ t, ∀ U ≤ cut a S i, finrank F₃ U ≤ finrank F₃ (rightDirs U) := by
  have hex : ∃ n : ℕ, ∃ U ≤ S, finrank F₃ U = n ∧ finrank F₃ (rightDirs U) < n :=
    ⟨4,S,le_rfl,hd,by rw [hw];decide⟩
  obtain ⟨U,hu,hud,hur⟩ := Nat.find_spec hex
  have hv := hit U hu (by omega)
  obtain ⟨i,hi,hia⟩ := hv
  refine ⟨i,hi,?_⟩
  intro V hv
  by_contra! hv'
  have hsup := sup_le hu (hv.trans cut_le)
  have he : finrank F₃ (U ⊔ V : Family F₃) ≤ finrank F₃ (rightDirs (U ⊔ V)) + 1 := by
    by_cases h4 : 4 ≤ finrank F₃ (U ⊔ V : Family F₃)
    · rw [Submodule.eq_of_le_of_finrank_le hsup (hd.le.trans h4),hd,hw]
    have := rect_bound hp (hsup.trans hl)
    omega
  have := finrank_sup_add_finrank_inf_eq U V
  have := right_submodular U V
  have hmin : Nat.find hex ≤ finrank F₃ (U ⊓ V : Family F₃) := Nat.find_min' hex
    ⟨U ⊓ V,inf_le_left.trans hu,rfl,by omega⟩
  have heq : U ⊓ V = U := Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
  obtain ⟨X,hx,hxi⟩ := hia
  exact hxi (hv (show X ∈ V from (show X ∈ U ⊓ V from heq.ge hx).2)).2

/-- The only possible obstruction to the cut is a two-dimensional
rectangle on a line. Its active set would use ten or eleven positions. -/
theorem FourSection.find_cut (h : FourSection a b c s P S)
    (hs : s.ncard ≤ 15) (hf : finrank F₃ (rightDirs S) = 3)
    (ht : t ⊆ s) (ht' : 4 ≤ t.ncard)
    (hrect : ∀ Q : Lines F₃, finrank F₃ Q = 1 → rectangle P Q ≤ S →
      active a (rectangle P Q) ⊆ s \ t → False) :
    ∃ i ∈ t, ∀ U ≤ cut a S i, finrank F₃ U ≤ finrank F₃ (rightDirs U) := by
  apply perfect_cut h.plane h.block h.dim hf
  intro U hu hd'
  by_contra! hmiss
  have ha : active a U ⊆ s \ t :=
    fun i hi => ⟨h.scope.le (active_mono a hu hi),fun hi' => hmiss i hi' hi⟩
  have hl := hu.trans h.block
  have := h.min.triple12 h.formula h.length h.plane hl (ha := ha)
  have := Set.ncard_sdiff_add_ncard_of_subset ht
  have := rect_bound h.plane hl
  have hr : finrank F₃ (rightDirs U) = 1 := by omega
  have he : U = rectangle P (rightDirs U) := Submodule.eq_of_le_of_finrank_eq
    (le_inf hl (right_min.mp le_rfl)) (by rw [rect_dim h.plane,hr];omega)
  exact hrect _ hr (he.ge.trans hu) ((active_mono _ he.ge).trans ha)

theorem FourSection.projected_cut (h : FourSection a b c s P S)
    (hs : s.ncard ≤ 15) (hf : finrank F₃ (rightDirs S) = 3)
    (ht : t ⊆ s) (ht' : 4 ≤ t.ncard)
    (hc : ∀ v ⊆ s \ t, 10 ≤ v.ncard → byCols P ≤ hull c v → 8 ≤ width c v) :
    ∃ i ∈ t, ∀ U ≤ cut a S i, finrank F₃ U ≤ finrank F₃ (rightDirs U) := by
  apply h.find_cut hs hf ht ht'
  intro Q hq _ hv
  let v := active a (rectangle P Q)
  have hd : finrank F₃ (rectangle P Q) = 2 := by rw [rect_dim h.plane,hq]
  have hv' : 10 ≤ v.ncard := h.min.pencil10 h.formula h.length h.plane inf_le_left hd (.refl _)
  have hh := h.formula.computes (Set.Subset.refl v)
  have := hc v hv hv' (hh.rect_cols hq)
  have := Set.ncard_sdiff_add_ncard_of_subset ht
  have : v.ncard ≤ (s \ t).ncard := Set.ncard_mono hv
  have hl := perp_hull_le_cols (hh.rect_rows h.plane)
  have := (h.min h.formula.cycle).four14 h.length (plane_normal hq) hl
  have := Set.ncard_mono (perp_scope b v)
  have := h.min.triple12 h.formula.cycle h.length (plane_normal hq) hl (ha := perp_scope b v)
  have := ncard_parts v
  have := h.length
  have := dim_perp_hull b v
  have hm : width c v + width b v ≤ v.ncard + 3 * finrank F₃ Q :=
    h.formula.width_sum inf_le_right
  omega

namespace SlimProj

theorem pivot (h : SlimProj a b c s P S T u) (ht : t ⊆ s \ u) (ht' : 4 ≤ t.ncard) :
    ∃ i ∈ t, ∀ U ≤ cut a S i, finrank F₃ U ≤ finrank F₃ (rightDirs U) := by
  have hs := h.size
  have ha : t ⊆ s := ht.trans Set.sdiff_subset
  apply h.projected_cut (by omega) h.toSlim.fresh ha ht'
  intro v hv hv' hc
  have he : v = s \ t := Set.eq_of_subset_of_ncard_le hv (by
    have := Set.ncard_sdiff_add_ncard_of_subset ha
    omega)
  have hh : hull c t ≤ byCols P := by
    rw [← perp_perp (byCols P),le_perp,perp_cols]
    intro Z hz
    exact mem_perp_hull.mpr fun i hi => by_contra fun h0 => (h.scope' (seen_active c hz h0)).elim
      (fun he => he (ht hi).1) (ht hi).2
  have hs' : hull c s ≤ hull c v := by
    apply hull_le.mpr
    intro k hk
    by_cases hkt : k ∈ t
    · exact hc (hh (mem_hull c hkt))
    exact mem_hull _ (he.ge ⟨hk,hkt⟩)
  exact h.toSlim.tight.ge.trans (finrank_mono hs')

end SlimProj

end

theorem LeastSupport.last_nonzero (hl : LeastSupport a S) (h : Formula a b c)
    (hi : i ∈ active a S) : c i ≠ 0 := by
  have he : LeastSupport (flipList a) (turn S) := by
    intro a' b' c' h'
    have hh := hl h'.flip
    rw [flip_active,← flip_active a' (turn S)]
    rwa [show turn (turn S) = S by ext X;simp]
  have hh := he.nonzero h.flip (show i ∈ active (flipList a) (turn S) by rwa [flip_active])
  intro hc
  apply hh
  simp [flipList,hc]

theorem single_row (h : Formula a b c) (hs : seen a X ∩ seen b Y ⊆ {i})
    (hi : i ∈ seen a X) (hi' : i ∈ seen b Y) : c i ∈ byRows (rPart Y) := by
  have hm : X * Y ∈ byRows (rPart Y) := by
    rw [← Matrix.transpose_transpose (X * Y),← turn_mem,Matrix.transpose_mul,turn_rows]
    exact rows_sends (show byRows (rPart Y) ≤ byRows (rPart Y) from le_rfl)
      (turn_mem.mpr (by rw [Matrix.transpose_transpose];exact row_space Y)) _
  rw [Formula.single_test h hs] at hm
  exact (Submodule.smul_mem_iff _ (mul_ne_zero (show trace (a i * X) ≠ 0 from hi)
    (show trace (b i * Y) ≠ 0 from hi'))).mp hm

variable {a b c : I → M F₃} {P Q : Lines F₃} {X Y Z : M F₃} {S T : Family F₃}

/-- Cutting a four-dimensional section at two positions leaves
two dimensions if the second test is nonzero and the first cut sees
only the second position. The second test then specifies a row line. -/
theorem row_of_cut (h : Formula a b c) (hdim : finrank F₃ S = 4)
    (hscope : active a S = s) (hleast : LeastSupport a S) (hi : i ∈ s) (hj : j ∈ s)
    (hp : ∀ U ≤ cut a S i, finrank F₃ U ≤ finrank F₃ (rightDirs U))
    (hyj : j ∈ seen b Y) (hs : ∀ X ∈ cut a S i, seen a X ∩ seen b Y ⊆ {j}) :
    (∃ X ∈ cut a S j, i ∈ seen a X) ∧ rPart (c j) = rPart Y ∧ finrank F₃ (rPart Y) = 1 := by
  let U := cut a S i ⊓ cut a S j
  have ha : active a U ⊆ (seen b Y)ᶜ := by
    rintro k ⟨X,hx,hk⟩ hh
    obtain rfl : k = j := hs _ hx.1 ⟨hk,hh⟩
    exact hk hx.2.2
  have hy : Y ∈ perp (hull b (seen b Y)ᶜ) := mem_perp_hull.mpr fun _ hl => not_not.mp hl
  have hd : finrank F₃ (cut a S i) = 3 := Nat.add_right_cancel ((dim_cut a S (hscope.ge hi)).trans hdim)
  have he : finrank F₃ (cut a S j) = 3 := Nat.add_right_cancel ((dim_cut a S (hscope.ge hj)).trans hdim)
  have hu : 2 ≤ finrank F₃ U := by
    have := finrank_sup_add_finrank_inf_eq (cut a S i) (cut a S j)
    have := finrank_mono (sup_le (cut_le (a := a) (S := S) (i := i)) (cut_le (i := j) (a := a)))
    have := hdim
    unfold U;omega
  have hy0 : Y ≠ 0 := by intro h0;apply hyj;simp [h0]
  have hr := rank_le_cols (perp_hull_le_cols (h.computes ha).right_dirs hy)
  have hr' : finrank F₃ (rightDirs U) + finrank F₃ (normal (rightDirs U)) = 3 := normal_dim _
  have hm := hp U inf_le_left
  have hw := rank_nonzero hy0
  have hd' : finrank F₃ U = 2 := by omega
  have hr'' : finrank F₃ (rPart Y) = 1 := by rw [rPart_dim];omega
  obtain ⟨A,hA,hA'⟩ := outside (show finrank F₃ U < finrank F₃ (cut a S j) by omega)
  obtain ⟨B,hB,hB'⟩ := outside (show finrank F₃ U < finrank F₃ (cut a S i) by omega)
  have hc := single_row h (hs B hB) (fun hj' => hB' ⟨hB,⟨hB.1,hj'⟩⟩) hyj
  refine ⟨⟨A,hA,fun hi' => hA' ⟨⟨hA.1,hi'⟩,hA⟩⟩,?_,hr''⟩
  apply Submodule.eq_of_le_of_finrank_le (rPart_le.mpr hc)
  rw [hr'',rPart_dim]
  exact rank_nonzero (hleast.last_nonzero h (hscope.ge hj))

theorem row_pair (h : Formula a b c) (hdim : finrank F₃ S = 4)
    (hscope : active a S = s) (hleast : LeastSupport a S) (hi : i ∈ s) (hj : j ∈ s)
    (hp : ∀ U ≤ cut a S i, finrank F₃ U ≤ finrank F₃ (rightDirs U))
    (hy : Y ∈ perp (hull b (s \ {i,j}))) (hyi : i ∈ seen b Y) (hyj : j ∈ seen b Y) :
    rPart (c i) = rPart Y ∧ finrank F₃ (rPart (c i)) = 1 ∧ c j ∈ byRows (rPart (c i)) := by
  have hv (A : M F₃) (hA : A ∈ S) : seen a A ∩ seen b Y ⊆ {i,j} :=
    fun k hk => by_contra fun hn =>
      hk.2 (mem_perp_hull.mp hy _ ⟨hscope.le (seen_active a hA hk.1),hn⟩)
  obtain ⟨⟨A,hA,hAi⟩,hj',hr⟩ := row_of_cut h hdim hscope hleast hi hj hp hyj
    fun _ hx _ hk => (hv _ hx.1 hk).resolve_left (by rintro rfl;exact hk.1 hx.2)
  have hc : c i ∈ byRows (rPart Y) := single_row h
    (fun _ hk => (hv _ hA.1 hk).resolve_right (by rintro rfl;exact hk.1 hA.2)) hAi hyi
  have he := Submodule.eq_of_le_of_finrank_le (rPart_le.mpr hc)
    (by rw [hr,rPart_dim];exact rank_nonzero (hleast.last_nonzero h (hscope.ge hi)))
  rw [he,← hj']
  exact ⟨rfl,hj'.symm ▸ hr,row_space _⟩

namespace SlimProj

theorem same (h : SlimProj a b c s P S T u) (hi : i ∈ s) (hj : j ∈ s)
    (hp : ∀ U ≤ cut a S i, finrank F₃ U ≤ finrank F₃ (rightDirs U))
    (hy : Y ∈ perp (hull b (s \ {i,j}))) (hyi : i ∈ seen b Y) (hyj : j ∈ seen b Y) :
    rPart (c i) = rPart Y ∧ finrank F₃ (rPart (c i)) = 1 ∧ c j ∈ byRows (rPart (c i)) :=
  row_pair h.formula h.dim h.scope h.toSlim.least hi hj hp hy hyi hyj

end SlimProj

theorem Slim.impossible (h : Slim a b c s P S) : False := by
  obtain ⟨T,u,g⟩ := h.project
  obtain ⟨t,ht,ht',hbt⟩ := g.dense
  obtain ⟨i,hi,hp⟩ := g.pivot ht ht'
  have he (j) (hj : j ∈ t) (hij : i ≠ j) :
      finrank F₃ (rPart (c i)) = 1 ∧ c j ∈ byRows (rPart (c i)) := by
    obtain ⟨Y,hy,hyi,hyj⟩ := g.pair (ht hi) (ht hj) hij (hbt _ hi) (hbt _ hj)
    exact (g.same (ht hi).1 (ht hj).1 hp hy hyi hyj).2
  obtain ⟨j,hj,hji⟩ := Set.exists_ne_of_one_lt_ncard (show 1 < t.ncard by omega) i
  have hh : hull c t ≤ byRows (rPart (c i)) := by
    refine hull_le.mpr fun k hk => ?_
    by_cases hik : i = k
    · rw [← hik];exact row_space _
    exact (he _ hk hik).2
  have := h.min.three_in_row h.formula.cycle.cycle h.length (he _ hj hji.symm).1 hh
  omega

theorem Uniform.four15 (hu : Uniform I 7) (h : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hp : finrank F₃ P = 2)
    (hl : S ≤ byCols P) (hd : 4 ≤ finrank F₃ S) (ha : active a S ⊆ s) :
    15 ≤ s.ncard := by
  by_contra! hsmall
  have := Set.ncard_mono ha
  have := (hu h).four14 hn hp hl hd
  have := (hu h).five17 hn hp hl (ha := ha)
  have hh : (active a S).ncard = 14 := by omega
  refine Slim.impossible (s := active a S) ⟨⟨hu,h,hn,hp,hl,by omega,rfl,?_⟩,hh⟩
  intro a' b' c' h'
  rw [hh]
  exact (hu h').four14 hn hp hl hd

theorem Uniform.four15' (hu : Uniform I 7) (h : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hp : finrank F₃ P = 2)
    (hl : S ≤ byRows P) (hd : 4 ≤ finrank F₃ S) (ha : active a S ⊆ s) :
    15 ≤ s.ncard := by
  apply hu.four15 h.flip hn hp (S := turn S)
  · exact flip_subset hl
  · rwa [turn_dim]
  rwa [flip_active]

theorem Uniform.no_eight (hu : Uniform I 7) (h : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hx : X.rank = 1) : wt a X ≠ 8 := by
  intro hw
  have hb := hu.four15 h.cycle hn (plane_normal ((rPart_dim _).trans hx))
    (perp_hull_le_cols (h.gives (Set.Subset.refl (seen a X))).right_space)
    (ha := perp_scope b (seen a X))
  have hc := hu.four15' h.cycle.cycle hn (plane_normal ((cPart_dim _).trans hx))
    (perp_hull_le_rows (h.gives (Set.Subset.refl (seen a X))).left_space)
    (ha := perp_scope c (seen a X))
  have := dim_perp_hull b (seen a X)
  have := dim_perp_hull c (seen a X)
  have := ncard_parts (seen a X)
  have := h.factor_rank X
  unfold wt at *
  omega

end

end Lemmata.MatmulRank23.Ternary
