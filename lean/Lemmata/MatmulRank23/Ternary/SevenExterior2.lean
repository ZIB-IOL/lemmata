module

public import Lemmata.MatmulRank23.Ternary.SevenExterior1

/-!
# The exterior of a weight-seven test (2 of 5)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {X Y Z : M K}
    {S T L : Family K} {P Q : Lines K} {p q r : V K}
    {s t u : Set I} {i j : I}

section

variable {a b c : I → M F₃} {P Q : Lines F₃} {X Y Z : M F₃} {S T : Family F₃}

theorem Uniform.six_labels (hu : Uniform I 7) (h : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hx : X.rank = 2) (hw : wt a X = 7) :
    7 ≤ width b (seen a X) := by
  by_contra! hsmall
  let D := seen a X
  have hd : D.ncard = 7 := hw
  have hl := (h.gives (Set.Subset.refl D)).right_space
  have hm := (h.gives (Set.Subset.refl D)).b_width
  rw [hx] at hm
  have hb : width b D = 6 := by change width b D < 7 at hsmall;omega
  have hq : finrank F₃ (rPart X) = 2 := (rPart_dim _).trans hx
  have he := Submodule.eq_of_le_of_finrank_eq hl (by rw [rows_dim,hq];exact hb.symm)
  let P := normal (rPart X)
  have hp : finrank F₃ P = 1 := normal_line hq
  have ht : active b (byCols P) ⊆ Dᶜ := by
    unfold P
    rw [← perp_rows,he]
    exact perp_scope b D
  have hv := hu.ray15 h.cycle hn hp (.refl (active b (byCols P)))
  have hs : Dᶜ.ncard = 15 := by
    have := ncard_parts D
    have := Set.ncard_mono ht
    omega
  have ha := Set.eq_of_subset_of_ncard_le ht (hs.le.trans hv)
  have hc := ((h.cycle.computes ht).ruling_width hp).1
  have hh : width a Dᶜ = 8 := by
    have := dim_perp_hull a Dᶜ
    have := (hu h).seven_pencil' (plane_normal hp) (perp_hull_le_rows hc)
      (ha := perp_scope a Dᶜ)
    rw [compl_compl] at this
    have hX : X ∈ perp (hull a Dᶜ) := mem_perp_hull.mpr fun _ hi => not_not.mp hi
    have hX0 : X ≠ 0 := by intro h0;rw [h0,rank_zero] at hx;contradiction
    have hh := finrank_mono ((span_singleton_le_iff_mem _ _).mpr hX)
    rw [finrank_span_singleton hX0] at hh
    omega
  have hr : RaySeven b c a Dᶜ P :=
    ⟨hu,h.cycle,hn,hp,ha,hs,by rwa [compl_compl],hh⟩
  exact hr.impossible (hr.separate (by rwa [compl_compl]))

theorem Uniform.weight_seven_dyad (hu : Uniform I 7) (h : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hw : wt a X = 7) : X.rank = 1 := by
  have hx0 : X ≠ 0 := by intro h0; simp [h0,wt,seen] at hw
  have := rank_nonzero hx0
  have := h.weight X
  by_contra hn'
  have hr : X.rank = 2 := by omega
  have := hu.six_labels h hn hr hw
  have hh := hu.six_labels h.flip hn (X := Xᵀ) (by rwa [rank_transpose]) (by rwa [wt_transpose])
  rw [seen_transpose,flip_width] at hh
  have := h.factor_rank X
  omega

structure SmallRay (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (S : Family F₃) : Prop where
  min : Uniform I 7
  formula : Formula a b c
  length : Fintype.card I ≤ 22
  line : finrank F₃ P = 1
  sub : S ≤ byCols P
  dim : finrank F₃ S = 2
  scope : active a S = s
  size : s.ncard ≤ 11

namespace SmallRay

theorem data (h : SmallRay a b c s P S) :
    10 ≤ s.ncard ∧ width b s = 7 ∧ width c s + 4 = s.ncard ∧
    finrank F₃ (rightDirs S) = 2 ∧
    width b s + readWidth c (perp (byCols P)) s = s.ncard := by
  have := h.min.seven_pencil h.formula h.length h.line h.sub h.dim h.scope
  have := h.size
  omega

theorem split (h : SmallRay a b c s P S) (hi : i ∈ s) (Y : M F₃) :
    ∃ Z, ∀ j ∈ s, j ∈ seen b Z ↔ j ∈ cell a S i ∩ seen b Y := by
  have hh := Diag.tight h.formula h.scope h.sub h.data.2.2.2.2 hi
  exact Diag.extract (cell_sub_active.trans h.scope.le) hh.1 Y

theorem at_seven (h : SmallRay a b c s P S) (hi : i ∈ s) :
    ∃ X ∈ S, wt a X = 7 ∧ i ∈ seen a X := by
  obtain ⟨X,hx,hxi⟩ := h.scope.ge hi
  have he : finrank F₃ (cut a S i) = 1 := by
    have := dim_cut a S (h.scope.ge hi)
    have := h.dim
    unfold cut;omega
  obtain ⟨Y,hy,hy0⟩ := nonzero_of_dim he.ge
  have hxy : Apart F₃ X Y := by
    apply Apart.symm
    refine ⟨hy0,fun h => hxi ?_⟩
    obtain ⟨t,rfl⟩ := mem_span_singleton.mp h
    rw [Matrix.mul_smul,trace_smul,show trace (a i * Y) = 0 from hy.2,smul_zero]
  have hw (Z) (hz : Z ∈ S) (hz0 : Z ≠ 0) : wt a Z = 7 ∨ 9 ≤ wt a Z := by
    have hr := pure_cols h.line h.sub Z hz hz0
    have := (h.min h.formula).fst Z hr
    have := h.min.no_eight h.formula h.length hr
    omega
  have hh := four_weights a X Y
  rw [hxy.seen_union h.dim hx hy.1,h.scope] at hh
  have := hw _ hy.1 hy0
  have := h.size
  rcases hw _ hx hxy.1 with h₁|h₁
  · exact ⟨X,hx,h₁,hxi⟩
  rcases hw _ (add_mem hx hy.1) hxy.add_nonzero with h₂|h₂
  · exact ⟨_,add_mem hx hy.1,h₂,by
      change trace (a i * (X + Y)) ≠ 0
      rw [Matrix.mul_add,trace_add,show trace (a i * Y) = 0 from hy.2,add_zero];exact hxi⟩
  have := hw _ (sub_mem hx hy.1) hxy.sub_nonzero
  refine ⟨_,sub_mem hx hy.1,by omega,?_⟩
  change trace (a i * (X - Y)) ≠ 0
  rw [Matrix.mul_sub,trace_sub,show trace (a i * Y) = 0 from hy.2,sub_zero];exact hxi

end SmallRay

theorem Uniform.saw_pair (hu : Uniform I 7) (h : Formula a b c) (hx : X.rank = 1)
    (hw : wt a X = 7) (ht : t ⊆ seen a X) (ht' : 2 ≤ t.ncard) : 2 ≤ width b t := by
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show t.ncard ≠ 0 by omega)
  have hl : LeastSupport a (F₃ ∙ X) := by
    intro a' b' c' h'
    rw [active_line,active_line,show (seen a X).ncard = 7 from hw]
    exact (hu h').fst _ hx
  refine hl.cell_pair h (i := i) ?_ ht'
  intro j hj
  refine ⟨(active_line a X).ge (ht hj),?_⟩
  rintro ⟨Y,hy,hyj⟩
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp hy.1
  have he : trace (a i * (d • X)) = 0 := hy.2
  rw [Matrix.mul_smul,trace_smul,smul_eq_mul] at he
  rw [(mul_eq_zero.mp he).resolve_right (ht hi),zero_smul] at hyj
  exact hyj (by simp)

theorem SmallRay.pair (h : SmallRay a b c s P S) (hi : i ∈ s)
    (ht : t ⊆ cell a S i) (ht' : 2 ≤ t.ncard) : 2 ≤ width b t := by
  obtain ⟨X,hx,hw,hxi⟩ := h.at_seven hi
  exact h.min.saw_pair h.formula (h.min.weight_seven_dyad h.formula h.length hw)
    hw (ht.trans (cell_seen hx hxi)) ht'

theorem SmallRay.use (h : SmallRay a b c s P S) (hi : i ∈ s) (hiy : i ∈ seen b Y)
    (ht : (s ∩ seen b Y).ncard + 8 ≤ s.ncard) : ∃ X ∈ S, X * Y ≠ 0 := by
  by_contra! hno
  have hl : S ≤ byRows (Y.vecMulLinear.ker) := by
    intro X hx
    apply rPart_le.mp
    rintro _ ⟨v,rfl⟩
    change (v ᵥ* X) ᵥ* Y = 0
    rw [vecMul_vecMul,hno X hx,vecMul_zero]
  have hy : Y ∈ byCols (normal (rightDirs S)) := Hyper.normal_test.mpr
    (fun v hv => right_min.mpr hl hv)
  have hp := normal_line h.data.2.2.2.1
  have hr : byRows (rightDirs S) ≤ hull b s ⊓ perp (F₃ ∙ Y) :=
    le_inf (h.formula.computes h.scope.le).right_dirs (le_perp.mpr
      ((span_singleton_le_iff_mem _ _).mpr (by rwa [perp_rows])))
  have he : hull b s ⊓ perp (F₃ ∙ Y) < hull b s := by
    refine lt_of_le_not_ge inf_le_left fun hh => hiy ?_
    exact mem_perp.mp (hh (mem_hull b hi)).2 Y (mem_span_singleton_self Y)
  have he' := finrank_lt_finrank_of_lt he
  have hw : width b s = 7 := h.data.2.1
  have hh := Submodule.eq_of_le_of_finrank_le hr (by
    rw [rows_dim,h.data.2.2.2.1]
    unfold width at hw;omega)
  have hs : hull b (s \ seen b Y) ≤ byRows (rightDirs S) := by
    rw [hh]
    refine le_inf (hull_mono b Set.sdiff_subset) (le_perp.mpr ?_)
    exact (span_singleton_le_iff_mem _ _).mpr (mem_perp_hull.mpr (fun _ hi => not_not.mp hi.2))
  have := h.min.cap7 h.formula.cycle h.length h.data.2.2.2.1 hs
  have := Set.ncard_sdiff_add_ncard_of_subset (show s ∩ seen b Y ⊆ s from Set.inter_subset_left)
  rw [show s \ (s ∩ seen b Y) = s \ seen b Y by grind] at this
  omega

namespace FarSeven

theorem dense (h : FarSeven a b c s P S T u) {v₀ : Set I} (hv₀ : v₀ ⊆ s) (hv' : v₀.ncard ≤ 11) :
    ∃ t ⊆ s \ v₀, 3 ≤ t.ncard ∧ ∀ i ∈ t, b i ∈ hull b (s \ {i}) := by
  obtain ⟨t,ht,_,ht',hb⟩ := h.toFourSection.ordinary h.toOuterSeven.wide hv₀
  have := ht' h.size
  exact ⟨t,ht,by omega,hb⟩

theorem pair (h : FarSeven a b c s P S T u) {v : Set I}
    (hv : v ⊆ s) (hw : width b v + 5 ≤ v.ncard) (hi : i ∈ s \ v) (hj : j ∈ s \ v)
    (hij : i ≠ j) (hpi : ∀ U ≤ cut a S i, finrank F₃ U ≤ finrank F₃ (rightDirs U))
    (hbj : b j ∈ hull b (s \ {j})) :
    ∃ Y ∈ perp (hull b (s \ {i,j})), i ∈ seen b Y ∧ j ∈ seen b Y := by
  refine sees_pair h.toOuterSeven.wide hv (by rw [h.size];omega) hi hj hij ?_ hbj
  have ha : active a (cut a S i) ⊆ s \ {i} := by
    rintro k ⟨X,hx,hk⟩
    refine ⟨h.scope.le (seen_active a hx.1 hk),?_⟩
    rintro (rfl : k = i)
    exact hk hx.2
  have := (h.formula.computes ha).right_dim
  have := hpi _ le_rfl
  have hm : finrank F₃ (cut a S i) + 1 = 4 := (dim_cut _ _ (h.scope.ge hi.1)).trans h.dim
  have he : hull b (s \ {i}) = hull b s :=
    Submodule.eq_of_le_of_finrank_le (hull_mono b Set.sdiff_subset)
      (by change width b s ≤ width b _;rw [h.toOuterSeven.wide];unfold cut at *;omega)
  rw [he]
  exact mem_hull _ hi.1

theorem drop (h : FarSeven a b c s P S T u) (ht : t ⊆ s) (ht' : t.ncard ≤ 11) :
    t.ncard ≤ width b t + 4 := by
  by_contra! hsmall
  have := Set.ncard_sdiff_add_ncard_of_subset ht
  have := h.size
  obtain ⟨i,hi,hpi⟩ := h.pivot (show s \ t ⊆ s from Set.sdiff_subset) (by omega)
  obtain ⟨d,hd,hd',hdense⟩ := h.dense ht ht'
  obtain ⟨j,hj,k,hk,hjk⟩ := (Set.one_lt_ncard (s := d \ {i})).mp (by
    have := Set.ncard_le_ncard (show d ⊆ d \ {i} ∪ {i} by grind)
    have hu := Set.ncard_union_le (d \ {i}) {i}
    rw [Set.ncard_singleton] at hu
    omega)
  have hij : i ≠ j := Ne.symm hj.2
  have hik : i ≠ k := Ne.symm hk.2
  obtain ⟨Y,hy,hyi,hyj⟩ := h.pair ht (by omega) hi (hd hj.1) hij hpi (hdense j hj.1)
  obtain ⟨Z,hz,hzi,hzk⟩ := h.pair ht (by omega) hi (hd hk.1) hik hpi (hdense k hk.1)
  obtain ⟨hry,hr,hcj⟩ := row_pair h.formula h.dim h.scope h.toOuterSeven.least hi.1
    (hd hj.1).1 hpi hy hyi hyj
  obtain ⟨hrz,_,hck⟩ := row_pair h.formula h.dim h.scope h.toOuterSeven.least hi.1
    (hd hk.1).1 hpi hz hzi hzk
  have hYZ : Apart F₃ Y Z := by
    refine ⟨by intro h0;apply hyi;simp [h0],?_⟩
    intro he
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp he
    have he := mem_perp_hull.mp hy k ⟨(hd hk.1).1,fun e => e.elim hik.symm hjk.symm⟩
    exact hzk (by rw [Matrix.mul_smul,trace_smul,he,smul_zero])
  have hl : F₃ ∙ Y ⊔ F₃ ∙ Z ≤ byRows (rPart (c i)) := sup_le
    ((span_singleton_le_iff_mem _ _).mpr (by rw [hry];exact row_space _))
    ((span_singleton_le_iff_mem _ _).mpr (by rw [hrz];exact row_space _))
  let v : Set I := sᶜ ∪ insert i {j,k}
  have ha : active b (F₃ ∙ Y ⊔ F₃ ∙ Z) ⊆ v := by
    rw [← hYZ.seen_union hYZ.dim (mem_sup_left (mem_span_singleton_self Y))
      (mem_sup_right (mem_span_singleton_self Z))]
    have h₁ := (seen_active b hy).trans (perp_scope b _)
    have h₂ := (seen_active b hz).trans (perp_scope b _)
    unfold v
    grind
  have hv : v.ncard ≤ 10 := by
    have hu := Set.ncard_union_le sᶜ (insert i {j,k})
    have hw := Set.ncard_insert_le i ({j,k} : Set I)
    rw [Set.ncard_pair hjk] at hw
    have := h.inner
    unfold v;omega
  have hh : hull c {j,k} ≤ byRows (rPart (c i)) := by
    apply hull_le.mpr
    rintro l (rfl|rfl)
    · exact hcj
    exact hck
  have he := h.min.ten_common' h.formula.cycle h.length hr hl hYZ.dim ha hv
    (show ({j,k} : Set I) ⊆ v by unfold v;grind) hh
  rw [Set.ncard_pair hjk] at he
  omega

end FarSeven

omit [Fintype I] in
theorem seen_cross (a : I → M F₃) (Y Z : M F₃) (hu : seen a Y ⊆ u) :
    seen a Y ∩ seen a Z ⊆ (u \ seen a (Z+Y)) ∪ (u \ seen a (Z-Y)) := by
  intro i hi
  have he : ∀ x y : F₃, x ≠ 0 → y ≠ 0 → x + y = 0 ∨ x - y = 0 := by decide
  rcases he _ _ hi.2 hi.1 with h|h
  · exact Or.inl ⟨hu hi.1,fun e => e (by rw [Matrix.mul_add,trace_add,h])⟩
  exact Or.inr ⟨hu hi.1,fun e => e (by rw [Matrix.mul_sub,trace_sub,h])⟩

namespace FarSeven

theorem nine (h : FarSeven a b c s P S T u) (hu : 10 ≤ u.ncard)
    (ht : t ⊆ s) (ht' : 9 ≤ t.ncard) : 4 ≤ readWidth a S t := by
  have := h.size
  exact h.full_read h.pencil h.total (by omega) ht (by omega)

theorem ranks (h : FarSeven a b c s P S T u) (hz : Z ∈ T) (hz0 : Z ≠ 0)
    (ht : seen (maskList c s) Z = t) :
    t ⊆ u ∧ 6 ≤ t.ncard ∧ 3 ≤ readWidth a S t ∧
    width b u + readWidth a S t + readWidth a S (u \ t) ≤ u.ncard := by
  have hm := h.lower Z hz hz0
  rw [wt,ht] at hm
  have ht' := ht.ge.trans ((seen_active _ hz).trans h.total.le)
  exact ⟨ht',hm,(h.toOuterSeven.limits (ht'.trans h.sub)).2.2.1 hm,h.sum hz hz0 ht⟩

theorem group_rank (h : FarSeven a b c s P S T u) (hk : u.ncard ≤ width b u + 4)
    (hz : Z ∈ T) (hz0 : Z ≠ 0) : readWidth a S (u \ seen (maskList c s) Z) ≤ 1 := by
  obtain ⟨_,_,_,_⟩ := h.ranks hz hz0 rfl
  omega

theorem group_three (h : FarSeven a b c s P S T u) (hk : u.ncard ≤ width b u + 4)
    (hz : Z ∈ T) (hz0 : Z ≠ 0) (ht : seen (maskList c s) Z = t) :
    (u \ t).ncard = 3 := by
  obtain ⟨Y,hy,hzy⟩ := pair_inside h.two.ge hz hz0
  let d := maskList c s
  let v := seen d Y
  let g := u \ t
  have he : v ∪ t = u := by rw [← ht];exact (hzy.symm.seen_union h.two hy hz d).trans h.total
  have hv : v ⊆ u := Set.subset_union_left.trans he.le
  have hg : g ⊆ s := Set.sdiff_subset.trans h.sub
  have hbg : readWidth a S g ≤ 1 := by unfold g;rw [← ht];exact h.group_rank hk hz hz0
  have hm : readWidth a S (v ∩ t) ≤ 2 := by
    have hh : v ∩ t ⊆ (u \ seen d (Z+Y)) ∪ (u \ seen d (Z-Y)) := by
      rw [← ht]; exact seen_cross d Y Z hv
    have := (read_mono a S hh).trans (read_union a S _ _)
    have h₁ : readWidth a S (u \ seen d (Z+Y)) ≤ 1 :=
      h.group_rank hk (add_mem hz hy) hzy.add_nonzero
    have h₂ : readWidth a S (u \ seen d (Z-Y)) ≤ 1 :=
      h.group_rank hk (sub_mem hz hy) hzy.sub_nonzero
    omega
  let L := S ⊓ perp (hull a (v ∩ t))
  have hr : 1 ≤ readWidth a L g := by
    have hh : readWidth a S v ≤ readWidth a L g + readWidth a S (v ∩ t) := by
      have hh := read_drop a S v (v ∩ t)
      rwa [show v \ (v ∩ t) = g by unfold g;rw [← he];grind] at hh
    have hh' : 3 ≤ readWidth a S v := (h.ranks hy hzy.ne rfl).2.2.1
    omega
  have hvg : g ⊆ s ∩ seen c Y := by
    rw [← mask_seen]
    exact fun _ hh => (he.ge hh.1).resolve_right hh.2
  have ha : active a L ⊆ s := (active_mono a inf_le_left).trans h.scope.le
  have ha' : active a L ⊆ (v ∩ t)ᶜ := (active_mono a inf_le_right).trans (perp_scope _ _)
  have hy' : Y ∈ perp (byCols P) := by rw [perp_cols];exact h.pencil hy
  have hh := h.formula.projected_relations (cols_sends (show L ≤ byCols P from inf_le_left.trans h.block))
    (Set.Subset.refl _) hy' (hvg.trans Set.inter_subset_right)
    (show active a L ∩ seen c Y ⊆ g ∪ ∅ by
      intro i hi
      have hiv : i ∈ v := (mask_seen _ _ _).ge ⟨ha hi.1,hi.2⟩
      exact Or.inl ⟨hv hiv,fun hit => ha' hi.1 ⟨hiv,hit⟩⟩)
    (show g ⊆ active a L from ?_)
  · rw [show perp (hull b ∅) = ⊤ by simp [hull,perp],read_top] at hh
    obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show g.ncard ≠ 0 by have := read_le a L g;omega)
    have hb := h.toOuterSeven.least.nonzero h.formula (h.scope.ge (hg hi))
    have hl : finrank F₃ (F₃ ∙ b i) ≤ width b g :=
      finrank_mono ((span_singleton_le_iff_mem _ _).mpr (mem_hull b hi))
    rw [finrank_span_singleton hb] at hl
    have := h.toOuterSeven.pair_width hg
    have := (h.toOuterSeven.limits hg).2.1
    change g.ncard = 3
    by_cases h2 : g.ncard = 2
    · have := h.toOuterSeven.pair_width hg h2 hbg
      omega
    omega
  have hw : ¬g ⊆ (active a L)ᶜ := fun h0 => by have := (read_zero _ _ _).mpr h0;omega
  obtain ⟨j,hj,hj'⟩ := Set.not_subset.mp hw
  obtain ⟨X,hx,hxj⟩ := not_not.mp hj'
  exact (all_if_one (hg.trans h.scope.ge) hbg hj hx.1 hxj).trans (seen_active a hx)

end FarSeven

theorem FarSeven.five_loss (h : FarSeven a b c s P S T u) : width b u + 5 ≤ u.ncard := by
  by_contra! hsmall
  have hk : u.ncard ≤ width b u + 4 := by omega
  have hm (Z) (hz : Z ∈ T) (hz0 : Z ≠ 0) : wt (maskList c s) Z + 3 = u.ncard := by
    have := h.group_three hk hz hz0 rfl
    have := Set.ncard_sdiff_add_ncard_of_subset ((seen_active _ hz).trans h.total.le)
    unfold wt;omega
  obtain ⟨Z,hz,Y,hy,hzy⟩ := some_pair h.two.ge
  have hh := four_weights (maskList c s) Z Y
  rw [hzy.seen_union h.two hz hy,h.total] at hh
  have hh' := hm _ hz hzy.1
  have := hm _ hy hzy.ne
  have := hm _ (add_mem hz hy) hzy.add_nonzero
  have := hm _ (sub_mem hz hy) hzy.sub_nonzero
  have he : u.ncard = 12 := by omega
  obtain ⟨ht,_,_,_⟩ := h.ranks hz hzy.1 rfl
  have := h.nine (by omega) (ht.trans h.sub) (by unfold wt at hh';omega)
  have := h.group_three hk hz hzy.1 rfl
  have := (h.toOuterSeven.limits (show u \ seen (maskList c s) Z ⊆ s from Set.sdiff_subset.trans h.sub)).1
  omega

theorem FarSeven.twelve (h : FarSeven a b c s P S T u) : 12 ≤ u.ncard := by
  have := h.drop h.sub
  have := h.five_loss
  omega

namespace FarSeven

theorem upper (h : FarSeven a b c s P S T u) : u.ncard ≤ width b u + 6 := by
  have := width_drop b h.sub
  have := h.toOuterSeven.wide
  have := h.size
  omega

theorem small_loss (h : FarSeven a b c s P S T u) (ht : u.ncard ≤ 13) :
    width b u + 5 = u.ncard := by
  have := h.toOuterSeven.drop h.sub ht
  have := h.five_loss
  omega

theorem private_width (h : FarSeven a b c s P S T u)
    (hz : Z ∈ T) (ht : seen (maskList c s) Z = t) :
    width b (s \ (u \ t)) + readWidth a S t + (u \ t).ncard ≤ 15 := by
  have ht' := ht.ge.trans ((seen_active _ hz).trans h.total.le)
  have := h.toOuterSeven.on_word (h.pencil hz) ht
  have := width_drop b (show t ⊆ s \ (u \ t) from
    fun i hi => ⟨h.sub (ht' hi),fun hn => hn.2 hi⟩)
  have := Set.ncard_sdiff_add_ncard_of_subset (show u \ t ⊆ s from Set.sdiff_subset.trans h.sub)
  have := h.size
  omega

theorem priv (h : FarSeven a b c s P S T u) (_ht : t ⊆ s)
    (hr : readWidth a S t ≤ 3) :
    ∃ Q : Lines F₃, finrank F₃ Q = 2 ∧ perp (hull b (s \ t)) ≤ byCols Q := by
  have := read_sum a S t
  have := h.dim
  obtain ⟨X,hx,hx0⟩ := nonzero_of_dim (A := S ⊓ perp (hull a t)) (by omega)
  have he : seen a X ⊆ s \ t := Set.subset_inter
    ((seen_active a hx.1).trans h.scope.le) ((seen_active a hx.2).trans (perp_scope a t))
  obtain ⟨p,hp,hp0⟩ := nonzero_of_dim (A := rPart X) (by rw [rPart_dim]; exact rank_nonzero hx0)
  have hb := (rows_sub ((span_singleton_le_iff_mem _ _).mpr hp)).trans (h.formula.gives he).right_space
  exact ⟨_,plane_normal (finrank_span_singleton hp0),perp_hull_le_cols hb⟩

theorem narrow (h : FarSeven a b c s P S T u) (ht : t ⊆ s)
    (ht' : 4 ≤ t.ncard) (hr : readWidth a S t ≤ 2)
    (hb : width b (s \ t) ≤ 8) :
    ∃ Q : Lines F₃, finrank F₃ Q = 1 ∧ perp (hull b (s \ t)) ≤ byCols Q := by
  obtain ⟨i,hi,hpi⟩ := h.pivot ht ht'
  let L := S ⊓ perp (hull a t)
  have hl : L ≤ cut a S i := fun X hx => ⟨hx.1,mem_perp_hull.mp hx.2 _ hi⟩
  have ha : active a L ⊆ s \ t :=
    Set.subset_inter ((active_mono _ inf_le_left).trans h.scope.le)
      ((active_mono _ inf_le_right).trans (perp_scope a t))
  have hs := perp_hull_le_cols (h.formula.computes ha).right_dirs
  have hh : readWidth a S t + finrank F₃ L = 4 := (read_sum _ _ _).trans h.dim
  have := hpi L hl
  have he : finrank F₃ (rightDirs L) + finrank F₃ (normal (rightDirs L)) = 3 := normal_dim _
  have := dim_perp_hull b (s \ t)
  have hf := finrank_mono hs
  rw [cols_dim] at hf
  exact ⟨_,by omega,hs⟩

theorem group_six (h : FarSeven a b c s P S T u) (hz : Z ∈ T) (hz0 : Z ≠ 0)
    (ht : seen (maskList c s) Z = t) : (u \ t).ncard ≤ 6 := by
  by_contra! hbig
  obtain ⟨ht',ht'',hr,hh⟩ := h.ranks hz hz0 ht
  have hg : u \ t ⊆ s := Set.sdiff_subset.trans h.sub
  have := h.upper
  obtain ⟨Q,hq,hl⟩ := h.priv hg (by omega)
  have := h.private_width hz ht
  have := dim_perp_hull b (s \ (u \ t))
  have := Set.ncard_sdiff_add_ncard_of_subset hg
  have := ncard_parts (s \ (u \ t))
  have := h.length
  have := h.size
  have := h.min.four15 h.formula.cycle h.length hq hl (by omega) (perp_scope _ _)
  have := (h.min h.formula.cycle).five17 h.length hq hl (ha := perp_scope b _)
  have := Set.ncard_sdiff_add_ncard_of_subset ht'
  have := Set.ncard_mono h.sub
  omega

end FarSeven

theorem FarSeven.four_group (h : FarSeven a b c s P S T u)
    (hz : Z ∈ T) (hz0 : Z ≠ 0) (ht : seen (maskList c s) Z = t)
    (hg : 4 ≤ (u \ t).ncard) (hr : 4 ≤ readWidth a S t) :
    (u \ t).ncard = 4 ∧ readWidth a S (u \ t) = 2 ∧
    width b (s \ (u \ t)) = 7 ∧ ∃ Q : Lines F₃, finrank F₃ Q = 1 ∧
    perp (hull b (s \ (u \ t))) ≤ byCols Q := by
  have hh := h.sum hz hz0 ht
  have hs := h.upper
  have := h.private_width hz ht
  have hgs : u \ t ⊆ s := Set.sdiff_subset.trans h.sub
  have := (h.toOuterSeven.limits hgs).2.1 hg
  obtain ⟨Q,hq,hl⟩ := h.narrow hgs hg (by omega) (by omega)
  have := dim_perp_hull b (s \ (u \ t))
  have hv := finrank_mono hl
  rw [cols_dim,hq] at hv
  have := Set.ncard_sdiff_add_ncard_of_subset hgs
  have := ncard_parts (s \ (u \ t))
  have := h.length
  have := h.size
  have he : width b (s \ (u \ t)) ≠ 6 := by
    intro he
    have hu := Submodule.eq_of_le_of_finrank_eq hl (by rw [cols_dim,hq];omega)
    have := h.min.ray15 h.formula.cycle h.length hq
      (s := (s \ (u \ t))ᶜ) (by rw [← hu];exact perp_scope _ _)
    omega
  exact ⟨by omega,by omega,by omega,_,hq,hl⟩

theorem FarSeven.size_cases (h : FarSeven a b c s P S T u) (hz : Z ∈ T) (hz0 : Z ≠ 0)
    (ht : seen (maskList c s) Z = t) (hg : 4 ≤ (u \ t).ncard) :
    (u.ncard = 12 ∧ 4 ≤ (u \ t).ncard ∧ (u \ t).ncard ≤ 5) ∨
    (u.ncard = 13 ∧ (u \ t).ncard = 5) ∨
    (u.ncard = 14 ∧ (u \ t).ncard = 6) ∨
    (14 ≤ u.ncard ∧ (u \ t).ncard = 4 ∧ 4 ≤ readWidth a S t) := by
  obtain ⟨ht',ht'',hr,hh⟩ := h.ranks hz hz0 ht
  have hgs : u \ t ⊆ s := Set.sdiff_subset.trans h.sub
  have := h.toOuterSeven.limits hgs
  have := h.twelve
  have := h.small_loss
  have := h.nine (by omega) (ht'.trans h.sub)
  have hv : 4 ≤ readWidth a S t → (u \ t).ncard = 4 := fun hr => (h.four_group hz hz0 ht hg hr).1
  have := h.group_six hz hz0 ht
  have := Set.ncard_sdiff_add_ncard_of_subset ht'
  omega

end

section

variable {a b c : I → M F₃} {P Q : Lines F₃} {X Y Z : M F₃} {S T L : Family F₃}

namespace FarSeven

theorem on_cut (h : FarSeven a b c s P S T u) (ht : t ⊆ s)
    (hi : i ∈ t) (hi' : i ∈ u) :
    width b s + 1 ≤ width b (s \ t) + t.ncard := by
  obtain ⟨Z,hz,hiZ⟩ := h.total.ge hi'
  have hz' : Z ∈ perp (byCols P) := by rw [perp_cols];exact h.pencil hz
  let v := t ∩ seen c Z
  have hv : v ⊆ s := Set.inter_subset_left.trans ht
  have hiv : i ∈ v := ⟨hi,((mask_seen _ _ _).le hiZ).2⟩
  have hh := h.formula.projected_relations (cols_sends h.block) h.scope.le hz'
    (show v ⊆ seen c Z from Set.inter_subset_right)
    (show s ∩ seen c Z ⊆ v ∪ (s \ v) by grind) hv
  have hd : width b s ≤ readWidth b (perp (hull b (s \ v))) v + width b (s \ v) := by
    have := dim_shortened b s (s \ v)
    rwa [Set.sdiff_sdiff_cancel_left hv] at this
  have := (h.toOuterSeven.limits hv).1 ((Set.ncard_pos (s := v)).mpr ⟨_,hiv⟩)
  have := width_drop b (show s \ t ⊆ s \ v from Set.sdiff_subset_sdiff_right Set.inter_subset_left)
  have := Set.ncard_sdiff_add_ncard_of_subset hv
  have := Set.ncard_sdiff_add_ncard_of_subset ht
  omega

theorem ten_hole (h : FarSeven a b c s P S T u) (ht : t ⊆ s)
    (ht' : t.ncard = 12) (ha : width a tᶜ ≤ 6) : 8 ≤ width c t := by
  let L := perp (hull c t)
  have hc := h.formula.cycle.cycle.computes (perp_scope c t)
  have hr : 3 * finrank F₃ (rightDirs L) ≤ width a tᶜ := hc.right_dim
  obtain ⟨Z,hz,hz'⟩ := h.seven
  have hz0 : Z ≠ 0 := by
    intro he
    have := h.inner
    rw [← hz',he] at this
    simp [seen] at this
  have hzL : Z ∈ L := mem_perp_hull.mpr fun i hi => by
    by_contra he
    exact hz'.le he (ht hi)
  have hm := rPart_le.mpr hz
  have hn := rank_nonzero hz0
  have he := Submodule.eq_of_le_of_finrank_le hm
    (by rw [rPart_dim,normal_line h.plane];omega)
  have hl : normal P ≤ rightDirs L := by
    rw [← he]
    exact rPart_le.mpr (right_min.mp le_rfl hzL)
  by_cases hh : finrank F₃ (rightDirs L) ≤ 1
  · have hh' := Submodule.eq_of_le_of_finrank_le hl (by rwa [normal_line h.plane])
    apply h.hits ht (by omega)
    rw [← perp_perp (hull c t),le_perp,perp_cols,hh']
    exact right_min.mp le_rfl
  have hq : finrank F₃ (rightDirs L) = 2 := by omega
  have hh' := Submodule.eq_of_le_of_finrank_le hc.right_dirs
    (by rw [rows_dim,hq];exact ha)
  have := h.min.cap7 h.formula h.length hq hh'.ge
  have := ncard_parts t
  have := ncard_parts s
  have := h.inner
  have := h.size
  omega

end FarSeven

theorem FarSeven.no_ten (h : FarSeven a b c s P S T u)
    (r : RaySeven a b c s Q) (hl : L ≤ byCols Q) (hd : finrank F₃ L = 2)
    (ha : active a L = t) (ht : t.ncard = 12) (hb : width b t = 7) :
    5 ≤ readWidth c (perp (byCols Q)) t := by
  have hs : t ⊆ s := ha.ge.trans ((active_mono a hl).trans r.scope.le)
  have hc := h.formula.computes ha.le
  have := column_ruling_dim r.line hl
  have := hc.right_dim
  have hq : finrank F₃ (rightDirs L) = 2 := by omega
  have hL := perp_hull_le_cols hc.right_dirs
  have h₂ : finrank F₃ (perp (hull b t)) = 2 := by have := dim_perp_hull b t;omega
  have hv := h.min.varying7 h.formula.cycle h.length (normal_line hq) hL h₂
    (Set.Subset.refl _)
  have := ncard_parts t
  have := h.length
  have hu := Set.ncard_mono (perp_scope b t)
  have hv' : active b (perp (hull b t)) = tᶜ := Set.eq_of_subset_of_ncard_le (perp_scope b t) (by omega)
  have hw := h.min.ten_width h.formula.cycle h.length (normal_line hq) hL h₂ hv' (by omega)
  have := h.ten_hole hs ht hw
  have he : byCols Q ≤ hull c t := by
    obtain ⟨X,hx,hx0⟩ := nonzero_of_dim (A := L) (by omega)
    have hv := (hc hx).left_space
    rwa [Submodule.eq_of_le_of_finrank_eq (cPart_le.mpr (hl hx))
      ((cPart_dim _).trans ((pure_cols r.line hl _ hx hx0).trans r.line.symm))] at hv
  have hr : readWidth c (perp (byCols Q)) t + 3 * finrank F₃ Q = width c t :=
    exteriorTests_dim he
  rw [r.line] at hr
  omega

theorem FarSeven.no_split_cell (h : FarSeven a b c s P S T u)
    (r : RaySeven a b c s Q) (hi : i ∈ u) (ht : cell a (byCols Q) i = t)
    (hb : width b t + width b (s \ t) ≤ width b s)
    (hc : width b (s \ t) + readWidth c (perp (byCols Q)) (s \ t) + 1 ≤ (s \ t).ncard) :
    False := by
  obtain ⟨hts,hm,hm',_,_,_⟩ := r.data (h.sub hi) ht
  have hp := r.scope.ge (h.sub hi)
  have he : active a (cut a (byCols Q) i) = s \ t := by
    rw [← ht,cell,r.scope]
    exact (Set.sdiff_sdiff_cancel_left ((active_mono _ cut_le).trans r.scope.le)).symm
  have hd : finrank F₃ (cut a (byCols Q) i) = 2 := by
    have := dim_cut a _ hp
    rw [cols_dim,r.line] at this
    unfold cut;omega
  have hw : finrank F₃ (F₃ ∙ b i) ≤ width b t :=
    finrank_mono ((span_singleton_le_iff_mem _ _).mpr (mem_hull b (ht.le (in_cell hp))))
  rw [finrank_span_singleton (r.least.nonzero r.formula hp)] at hw
  have := h.on_cut hts (ht.le (in_cell hp)) hi
  have := r.least.cell_pair r.formula ht.ge
  obtain ⟨_,_,_,_,_,_⟩ := r.at_pencil cut_le hd he
  have := h.no_ten r cut_le hd he
  have := Set.ncard_sdiff_add_ncard_of_subset hts
  have := r.wide
  have := h.size
  omega

theorem FarSeven.no_line (h : FarSeven a b c s P S T u)
    (hq : finrank F₃ Q = 1) (hl : byCols Q ≤ S)
    (hx : X ∈ byCols Q) (hw : wt a X = 7) (hb : 5 ≤ width b (s \ seen a X)) : False := by
  have ha := (active_mono a hl).trans h.scope.le
  have he := h.min.ray15 h.formula h.length hq (Set.Subset.refl _)
  have hh := Set.eq_of_subset_of_ncard_le ha (h.size.le.trans he)
  have hc := ((h.formula.computes ha).ruling_width hq).1
  obtain ⟨Z,hz,hz'⟩ := h.seven
  have hs : width c s = 8 := by
    have hZ : Z ∈ perp (hull c s) := mem_perp_hull.mpr fun i hi => by
      by_contra hn
      exact hz'.le hn hi
    have hZ0 : Z ≠ 0 := by
      intro he
      have := h.inner
      rw [← hz',he] at this
      simp [seen] at this
    have := dim_perp_hull c s
    have := (h.min h.formula.cycle.cycle).seven_pencil' (plane_normal hq)
      (perp_hull_le_rows hc) (ha := perp_scope c s)
    have := h.inner
    have := finrank_mono ((span_singleton_le_iff_mem _ _).mpr hZ)
    rw [finrank_span_singleton hZ0] at this
    omega
  have r : RaySeven a b c s Q := ⟨h.min,h.formula,h.length,hq,hh,h.size,h.inner,hs⟩
  have hu : readWidth a (byCols Q) u = finrank F₃ (byCols Q) := by
    have := read_sum a (byCols Q) u
    by_contra hn
    obtain ⟨A,hA,hA0⟩ := nonzero_of_dim (A := byCols Q ⊓ perp (hull a u)) (by omega)
    have he := (h.min h.formula).fst A (pure_cols hq le_rfl _ hA.1 hA0)
    have hv : seen a A ⊆ s \ u := Set.subset_inter
      ((seen_active a hA.1).trans ha) ((seen_active a hA.2).trans (perp_scope _ _))
    have := Set.ncard_mono hv
    have := Set.ncard_sdiff_add_ncard_of_subset h.sub
    have := h.size
    have := h.twelve
    unfold wt at he;omega
  have hd := Diag.cases h.formula hh le_rfl (by rw [cols_dim,hq]) h.sub hu hx
    (by rw [r.wide,r.projection,r.size])
  rcases hd with hd | ⟨_,hb'⟩ | ⟨i,hi,hb',hc'⟩
  · exact r.impossible (by rw [← r.projection];exact hd)
  · have := (h.min h.formula).small22 h.length (h.min.weight_seven_dyad h.formula h.length hw) (by omega)
    have := r.wide
    omega
  exact h.no_split_cell r hi rfl hb' hc'

end

namespace Compress

theorem select (hp : finrank K P = 2) (hq : finrank K Q = 1) (hl : Q ≤ P) :
    ∃ m : V K, ∀ X ∈ byCols P, m ᵥ* X = 0 ↔ X ∈ byCols Q := by
  obtain ⟨m,hm,hm'⟩ := outside (B := normal P) (A := normal Q)
    (by rw [plane_normal hq,normal_line hp];omega)
  have he : normal P ⊔ K ∙ m = normal Q := by
    refine Submodule.eq_of_le_of_finrank_eq
      (sup_le (fun _ hx _ hy => hx _ (hl hy)) ((span_singleton_le_iff_mem _ _).mpr hm)) ?_
    rw [dim_extend hm',normal_line hp,plane_normal hq]
  refine ⟨m,fun X hx => ?_⟩
  have hh : X ∈ byCols (normal (normal P)) := by rwa [normal_normal]
  rw [← normal_normal Q,Hyper.normal_test,← he]
  constructor
  · intro hm0 v hv
    obtain ⟨w,hw,u,hu,rfl⟩ := mem_sup.mp hv
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp hu
    rw [add_vecMul,smul_vecMul,Hyper.normal_test.mp hh _ hw,hm0,smul_zero,add_zero]
  intro hz
  exact hz _ (mem_sup_right (mem_span_singleton_self m))

theorem covering (hq : finrank K Q = 1)
    (hs : S ≤ byCols P) (hd : finrank K S = 4) (hn : ¬byCols Q ≤ S)
    (hm : ∀ X ∈ byCols P, p ᵥ* X = 0 ↔ X ∈ byCols Q)
    (hf : ∀ X ∈ S, X * Y ∈ byCols Q) (hg : Z * Y ≠ 0) :
    S.map (vecMulBilin K K p) ⊔ rPart Z = ⊤ := by
  let f : M K →ₗ[K] V K := vecMulBilin K K p
  have hh : S ⊓ f.ker < byCols Q := by
    refine lt_of_le_not_ge (fun X hx => (hm X (hs hx.1)).mp hx.2) (fun h => hn (h.trans inf_le_left))
  have hr : 2 ≤ finrank K (S.map f) := by
    have := dim_map f S
    have := finrank_lt_finrank_of_lt hh
    rw [cols_dim,hq] at this
    omega
  have hl : S.map f ≤ Y.vecMulLinear.ker := by
    rintro _ ⟨X,hx,rfl⟩
    change (p ᵥ* X) ᵥ* Y = 0
    rw [vecMul_vecMul]
    exact (hm _ (cols_sends hs hx _)).mpr (hf _ hx)
  have hlt : S.map f < S.map f ⊔ rPart Z := by
    refine lt_of_le_not_ge le_sup_left (fun h => hg ?_)
    have hZ : rPart Z ≤ Y.vecMulLinear.ker := le_sup_right.trans (h.trans hl)
    ext i j
    exact congrFun (show (Z i) ᵥ* Y = 0 from hZ ((mem_rows.mp (row_space Z)) i)) j
  have hh := finrank_lt_finrank_of_lt hlt
  apply Submodule.eq_top_of_finrank_eq
  have he : finrank K (Axis → K) = 3 := by simp [Axis]
  have he' : finrank K (V K) = 3 := he
  have := Submodule.finrank_le (S.map f ⊔ rPart Z : Lines K)
  change finrank K (S.map f ⊔ rPart Z : Lines K) = _
  omega

end Compress

theorem Compress.bound (hp : finrank K P = 2) (hq : finrank K Q = 1) (hl : Q ≤ P)
    (hs : S ≤ byCols P) (hd : finrank K S = 4) (hn : ¬byCols Q ≤ S)
    (hc : finrank K T ≤ 4) (ht : byCols Q ≤ T)
    (hf : ∀ X ∈ S, X * Y ∈ byCols Q) (hg : Z * Y ≠ 0)
    (hw : ∀ B ∈ L, Z * B = 0 ∧ ∀ X ∈ S, X * B ∈ T) :
    ∃ R : Lines K, finrank K R ≤ 1 ∧ L ≤ byRows R := by
  obtain ⟨p,hp'⟩ := select hp hq hl
  have he := covering hq hs hd hn hp' hf hg
  let f : M K →ₗ[K] V K := vecMulBilin K K p
  refine ⟨T.map f,?_,?_⟩
  · have hh : byCols Q ≤ T ⊓ f.ker := le_inf ht (fun X hx =>
      (hp' X (cols_sub hl hx)).mpr hx)
    have := finrank_mono hh
    rw [cols_dim,hq] at this
    have := dim_map f T
    omega
  intro B hB
  apply rPart_le.mp
  rintro _ ⟨v,rfl⟩
  obtain ⟨x,⟨A,hA,rfl⟩,y,⟨w,rfl⟩,rfl⟩ := mem_sup.mp (he.ge (show v ∈ ⊤ from trivial))
  change ((p ᵥ* A) + w ᵥ* Z) ᵥ* B ∈ T.map f
  rw [add_vecMul,vecMul_vecMul,vecMul_vecMul,(hw _ hB).1,vecMul_zero,add_zero]
  exact ⟨_,(hw _ hB).2 A hA,rfl⟩

/-- Three disjoint subsets of positions that each span the specified matrix. -/
def ThreeCovers (a : I → M K) (s : Set I) (X : M K) :=
  ∃ A B C : Set I, (A ∪ B) ∪ C ⊆ s ∧ Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
    X ∈ hull a A ∧ X ∈ hull a B ∧ X ∈ hull a C

namespace ThreeCovers

variable {A B C : Set I}

omit [Fintype I] in
theorem submod (a : I → M K) (s t : Set I) :
    width a (s ∪ t) + finrank K (hull a s ⊓ hull a t : Family K) ≤ width a s + width a t := by
  have hh : hull a (s ∪ t) ≤ hull a s ⊔ hull a t := by
    refine hull_le.mpr ?_
    rintro i (hi|hi)
    · exact mem_sup_left (mem_hull a hi)
    exact mem_sup_right (mem_hull a hi)
  exact (Nat.add_le_add_right (finrank_mono hh) _).trans (finrank_sup_add_finrank_inf_eq _ _).le

omit [Fintype I] in
theorem overlap (ht : Y ∉ hull a t) (ha : Y ∈ hull a A) (hb : Y ∈ hull a B) :
    width a ((t ∪ A) ∪ B) + width a t + 1 ≤ width a (t ∪ A) + width a (t ∪ B) := by
  have hh : hull a t < hull a (t ∪ A) ⊓ hull a (t ∪ B) :=
    lt_of_le_not_ge (le_inf (hull_mono _ Set.subset_union_left) (hull_mono _ Set.subset_union_left))
      (fun he => ht (he ⟨hull_mono _ Set.subset_union_right ha,hull_mono _ Set.subset_union_right hb⟩))
  have hv : width a t < finrank K (hull a (t ∪ A) ⊓ hull a (t ∪ B) : Family K) :=
    finrank_lt_finrank_of_lt hh
  have hm := submod a (t ∪ A) (t ∪ B)
  rw [show (t ∪ A) ∪ (t ∪ B) = (t ∪ A) ∪ B by grind] at hm
  omega

omit [Fintype I] in
theorem two (hx : X ≠ 0) (ha : X ∈ hull a A) (hb : X ∈ hull a B) :
    width a (A ∪ B) + 1 ≤ width a A + width a B := by
  have hh : K ∙ X ≤ hull a A ⊓ hull a B := (span_singleton_le_iff_mem _ _).mpr ⟨ha,hb⟩
  have hm := finrank_mono hh
  rw [finrank_span_singleton hx] at hm
  have := submod a A B
  omega

theorem restrict (h : ThreeCovers a s Y) (hs : s.ncard ≤ width a s + 2)
    (ht : t ⊆ s) (hw : width a t < t.ncard) : Y ∈ hull a t := by
  obtain ⟨A,B,C,he,h₁,h₂,h₃,hA,hB,hC⟩ := h
  by_contra hn
  have := overlap hn hA hB
  have := overlap (A := A ∪ B) hn (hull_mono a Set.subset_union_left hA) hC
  rw [← Set.union_assoc t A B] at this
  have aux (u : Set I) : width a (t ∪ u) ≤ width a t + (u \ t).ncard := by
    have := width_drop a (Set.subset_union_left (s := t) (t := u))
    have := Set.ncard_sdiff_add_ncard_of_subset (Set.subset_union_left (s := t) (t := u))
    rw [Set.union_sdiff_left] at this
    omega
  have := aux A
  have := aux B
  have := aux C
  have hv := width_drop a (show ((t ∪ A) ∪ B) ∪ C ⊆ s by grind)
  have he' : ((t ∪ A) ∪ B) ∪ C = ((t ∪ (A \ t)) ∪ (B \ t)) ∪ (C \ t) := by grind
  have hc := congrArg Set.ncard he'
  rw [Set.ncard_union_eq (by grind : Disjoint ((t ∪ (A \ t)) ∪ (B \ t)) (C \ t)),
    Set.ncard_union_eq (by grind : Disjoint (t ∪ (A \ t)) (B \ t)),
    Set.ncard_union_eq (by grind : Disjoint t (A \ t))] at hc
  omega

end ThreeCovers

theorem ThreeCovers.unique (h : ThreeCovers a s X) (h' : ThreeCovers a s Y)
    (hs : s.ncard ≤ width a s + 2) (hx : X ≠ 0) : Y ∈ K ∙ X := by
  obtain ⟨A,B,C,he,h₁,h₂,h₃,hA,hB,hC⟩ := h
  have ha := width_le a A
  have hb := width_le a B
  have hc := width_le a C
  have hm := width_drop a he
  rw [Set.ncard_union_eq (Set.disjoint_union_left.mpr ⟨h₂,h₃⟩),
    Set.ncard_union_eq h₁] at hm
  have := two hx hA hB
  have := two hx hA hC
  have := two hx hB hC
  have hAB := h'.restrict hs (show A ∪ B ⊆ s by grind) (by rw [Set.ncard_union_eq h₁];omega)
  have hAC := h'.restrict hs (show A ∪ C ⊆ s by grind) (by rw [Set.ncard_union_eq h₂];omega)
  have hBC := h'.restrict hs (show B ∪ C ⊆ s by grind) (by rw [Set.ncard_union_eq h₃];omega)
  have hY : Y ∈ hull a A := by
    by_contra hn
    have := overlap hn hAB hAC
    simp only [← Set.union_assoc,Set.union_self,show (A ∪ B) ∪ A = A ∪ B by grind] at this
    omega
  by_contra hn
  have hv := finrank_mono (show K ∙ X ⊔ K ∙ Y ≤ hull a A ⊓ hull a (B ∪ C) from
    sup_le ((span_singleton_le_iff_mem _ _).mpr ⟨hA,hull_mono _ Set.subset_union_left hB⟩)
      ((span_singleton_le_iff_mem _ _).mpr ⟨hY,hBC⟩))
  rw [dim_extend hn,finrank_span_singleton hx] at hv
  have := submod a A (B ∪ C)
  rw [← Set.union_assoc] at this
  omega

variable {a b c : I → M F₃} {P Q : Lines F₃} {X Y Z : M F₃} {S T : Family F₃}

namespace SmallRay

theorem bound (h : SmallRay a b c s P S) (hi : i ∈ s) :
    (cell a S i).ncard + 7 ≤ s.ncard := by
  have he : finrank F₃ (cut a S i) = 1 := by
    have := dim_cut a S (h.scope.ge hi)
    have := h.dim
    unfold cut;omega
  obtain ⟨Y,hy,hy0⟩ := nonzero_of_dim he.ge
  have hm := (h.min h.formula).fst Y (pure_cols h.line h.sub _ hy.1 hy0)
  have := Set.ncard_mono (seen_active a hy)
  have hh := Set.ncard_sdiff_add_ncard_of_subset (active_mono a (cut_le (S := S) (a := a) (i := i)))
  rw [← cell,h.scope] at hh
  unfold wt at hm
  omega

theorem center_piece (h : SmallRay a b c s P S) (ht : seen b Y = t)
    (hi : i ∈ s ∩ t) (hm : (cell a S i ∩ t).ncard + 8 ≤ s.ncard)
    (hd : finrank F₃ (byCols P ⊓ hull c t : Family F₃) ≤ 1) (hz : Z ∈ byCols P ⊓ hull c t) :
    Z ∈ hull c (cell a S i ∩ t) := by
  obtain ⟨B,hB⟩ := h.split hi.1 Y
  have he : s ∩ seen b B = cell a S i ∩ t := by
    refine Set.Subset.antisymm (fun j hj => ?_) (fun j hj => ?_)
    · rw [← ht]
      exact (hB _ hj.1).mp hj.2
    have hj' : j ∈ s := h.scope.le hj.1.1
    rw [← ht] at hj
    exact ⟨hj',(hB _ hj').mpr hj⟩
  have hiB := he.ge (show i ∈ cell a S i ∩ t from ⟨in_cell (h.scope.ge hi.1),hi.2⟩)
  obtain ⟨A,hA,hAB⟩ := h.use hi.1 hiB.2 (by rwa [he])
  have hv := h.formula.inter_product ((seen_active a hA).trans h.scope.le)
    (Set.Subset.refl (seen b B))
  rw [he] at hv
  have hl : F₃ ∙ (A * B) ≤ byCols P ⊓ hull c t :=
    (span_singleton_le_iff_mem _ _).mpr
      ⟨cols_sends h.sub hA _,hull_mono c Set.inter_subset_right hv⟩
  have hh := Submodule.eq_of_le_of_finrank_le hl (by rwa [finrank_span_singleton hAB])
  exact (span_singleton_le_iff_mem _ _).mpr hv (hh.ge hz)

theorem center (h : SmallRay a b c s P S) (ht : seen b Y = t)
    (he : s.ncard ≤ (s ∩ t).ncard + 4)
    (hm : ∀ i ∈ s ∩ t, (cell a S i ∩ t).ncard + 8 ≤ s.ncard)
    (hd : finrank F₃ (byCols P ⊓ hull c t : Family F₃) ≤ 1) (hz : Z ∈ byCols P ⊓ hull c t) :
    ThreeCovers c t Z := by
  have := h.data.1
  have := h.size
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show (s ∩ t).ncard ≠ 0 by omega)
  have hc := hm _ hi
  obtain ⟨j,hj,hji⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (show (cell a S i ∩ t).ncard < (s ∩ t).ncard by omega)
  have := hm _ hj
  have := Set.ncard_union_le (cell a S i ∩ t) (cell a S j ∩ t)
  obtain ⟨k,hk,hk'⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (show ((cell a S i ∩ t) ∪ (cell a S j ∩ t)).ncard < (s ∩ t).ncard by omega)
  refine ⟨_,_,_,Set.union_subset (Set.union_subset Set.inter_subset_right Set.inter_subset_right)
    Set.inter_subset_right,?_,?_,?_,h.center_piece ht hi hc hd hz,h.center_piece ht hj (hm _ hj) hd hz,
    h.center_piece ht hk (hm _ hk) hd hz⟩
  · exact (distinct_cells (fun hj' => hji ⟨hj',hj.2⟩)).mono Set.inter_subset_left Set.inter_subset_left
  · exact (distinct_cells (fun hk'' => hk' (.inl ⟨hk'',hk.2⟩))).mono Set.inter_subset_left Set.inter_subset_left
  exact (distinct_cells (fun hk'' => hk' (.inr ⟨hk'',hk.2⟩))).mono Set.inter_subset_left Set.inter_subset_left

end SmallRay

namespace FarSeven

theorem private_seven (h : FarSeven a b c s P S T u) (ht : t ⊆ s)
    (ht' : t.ncard = 8) (hr : readWidth a S t ≤ 3) :
    ∃ X ∈ S, X.rank = 1 ∧ wt a X = 7 ∧ seen a X = s \ t := by
  have := read_sum a S t
  have := h.dim
  obtain ⟨X,hx,hx0⟩ := nonzero_of_dim (A := S ⊓ perp (hull a t)) (by omega)
  have he : seen a X ⊆ s \ t := Set.subset_inter
    ((seen_active a hx.1).trans h.scope.le) ((seen_active a hx.2).trans (perp_scope a t))
  have hs : seen a X ⊆ s := he.trans Set.sdiff_subset
  have := h.size
  have := Set.ncard_sdiff_add_ncard_of_subset ht
  have := Set.ncard_mono he
  have hh : wt a X = 7 := by
    unfold wt
    by_contra hn
    have := Set.ncard_sdiff_add_ncard_of_subset hs
    have := h.twelve
    have := h.nine (by omega) (show s \ seen a X ⊆ s from Set.sdiff_subset) (by omega)
    have hX : X ∈ S ⊓ perp (hull a (s \ seen a X)) :=
      ⟨hx.1,mem_perp_hull.mpr (fun _ hi => not_not.mp hi.2)⟩
    have he := finrank_mono ((span_singleton_le_iff_mem _ _).mpr hX)
    rw [finrank_span_singleton hx0] at he
    have := read_sum a S (s \ seen a X)
    omega
  exact ⟨_,hx.1,h.min.weight_seven_dyad h.formula h.length hh,hh,
    Set.eq_of_subset_of_ncard_le he (by unfold wt at hh;omega)⟩

theorem four_contra (h : FarSeven a b c s P S T u)
    (ht : 8 ≤ t.ncard) (hb : width b t ≤ 5) (hx : X ≠ 0) (hs : seen a X ⊆ t) : False := by
  obtain ⟨p,hp,hp0⟩ := nonzero_of_dim (A := rPart X) (by rw [rPart_dim]; exact rank_nonzero hx)
  have hh := (rows_sub ((span_singleton_le_iff_mem _ _).mpr hp)).trans (h.formula.gives hs).right_space
  have := dim_perp_hull b t
  have := h.min.four15 h.formula.cycle h.length (plane_normal (finrank_span_singleton hp0))
    (perp_hull_le_cols hh) (by omega) (perp_scope b t)
  have := ncard_parts t
  have := h.length
  omega

theorem six_input (h : FarSeven a b c s P S T u)
    (ht : t ⊆ u) (ht' : t.ncard = 8) (hu : u.ncard = 14)
    (hi : s \ u = {i}) (hb : width b t ≤ 5) (hr : readWidth a S (u \ t) ≤ 3) :
    width b t = 5 ∧ width b (s \ (u \ t)) ≤ 6 ∧
    ∃ Z ∈ S, seen a Z ⊆ s \ (u \ t) ∧ i ∈ seen a Z := by
  have := read_sum a S (u \ t)
  have := h.dim
  obtain ⟨Z,hz,hz0⟩ := nonzero_of_dim (A := S ⊓ perp (hull a (u \ t))) (by omega)
  have he : seen a Z ⊆ s \ (u \ t) := Set.subset_inter
    ((seen_active a hz.1).trans h.scope.le) ((seen_active a hz.2).trans (perp_scope a _))
  have htu := h.sub
  have := Set.ncard_sdiff_add_ncard_of_subset (show u \ t ⊆ s from Set.sdiff_subset.trans h.sub)
  have := Set.ncard_sdiff_add_ncard_of_subset ht
  have := h.size
  have := width_drop b (show t ⊆ s \ (u \ t) by grind)
  have hh : ¬width b (s \ (u \ t)) ≤ 5 := fun hw => h.four_contra (by omega) hw hz0 he
  refine ⟨by omega,by omega,_,hz.1,he,?_⟩
  by_contra hn
  apply h.four_contra ht'.ge hb hz0
  intro j hj
  by_contra htj
  have heq : j = i := hi.le ⟨(he hj).1,fun hu => (he hj).2 ⟨hu,htj⟩⟩
  exact hn (heq ▸ hj)

end FarSeven

theorem FarSeven.quotient (h : FarSeven a b c s P S T u)
    (hx : X ∈ S) (hx1 : X.rank = 1) (hw : wt a X = 7) :
    byCols (cPart X) ≤ hull c (seen a X) ⊓ byCols P ∧
    finrank F₃ (hull c (seen a X) ⊓ byCols P : Family F₃) ≤ 4 := by
  refine ⟨le_inf (h.formula.gives (Set.Subset.refl _)).left_space
    (cols_sub (cPart_le.mpr (h.block hx))),?_⟩
  have hc : ¬hull c (seen a X) ≤ byCols P := by
    intro he
    have hh : seen a X ⊆ s \ u := by
      refine fun i hi => ⟨h.scope.le (seen_active a hx hi),?_⟩
      intro hi'
      obtain ⟨Z,hz,hiZ⟩ := h.total.ge hi'
      have hZ : Z ∈ perp (byCols P) := by rw [perp_cols];exact h.pencil hz
      exact ((mask_seen _ _ _).le hiZ).2 (mem_perp'.mp hZ _ (he (mem_hull c hi)))
    have := Set.ncard_mono hh
    have := Set.ncard_sdiff_add_ncard_of_subset h.sub
    have := h.twelve
    have := h.size
    unfold wt at hw;omega
  have := finrank_lt_finrank_of_lt (inf_lt_left.mpr hc)
  have := (h.min h.formula).small22 h.length hx1 (by omega)
  unfold width at *
  omega

theorem FarSeven.singleton (h : FarSeven a b c s P S T u)
    (hi : s \ u = {i}) (hb : width b u ≤ 8) (hx : X ∈ S)
    (hxi : i ∈ seen a X) (hz : i ∈ seen a Z) (hz' : seen a Z ⊆ s) :
    ∃ Y, Z * Y ≠ 0 ∧ ∀ A ∈ S, A * Y ∈ byCols (cPart X) := by
  have he : s \ {i} = u := by rw [← hi,Set.sdiff_sdiff_cancel_left h.sub]
  obtain ⟨Y,hy,hy'⟩ := Five.unit_input b (s := s) (i := i) (by rw [he,h.toOuterSeven.wide];omega)
  have hout (A) (ha : seen a A ⊆ s) :=
    Formula.single_test h.formula (X := A) (Y := Y) (i := i) (fun _ hj => hy' ⟨hj.2,ha hj.1⟩)
  have hc : c i ∈ byCols (cPart X) := by
    have hl := cols_sends (le_refl (byCols (cPart X))) (cPart_le.mp le_rfl) Y
    rw [hout X ((seen_active a hx).trans h.scope.le)] at hl
    exact (Submodule.smul_mem_iff _ (mul_ne_zero hxi hy)).mp hl
  refine ⟨Y,?_,?_⟩
  · rw [hout _ hz']
    exact smul_ne_zero (mul_ne_zero hz hy)
      (h.toOuterSeven.least.last_nonzero h.formula (seen_active a hx hxi))
  intro A hA
  rw [hout _ ((seen_active a hA).trans h.scope.le)]
  exact smul_mem _ _ hc

theorem FarSeven.no_six (h : FarSeven a b c s P S T u) (hz : Z ∈ T) (hz0 : Z ≠ 0)
    (ht : seen (maskList c s) Z = t) : (u \ t).ncard ≤ 5 := by
  by_contra! hbig
  obtain ⟨ht',ht'',hr,hh⟩ := h.ranks hz hz0 ht
  have hg : u \ t ⊆ s := Set.sdiff_subset.trans h.sub
  have htu : t ⊆ s := ht'.trans h.sub
  have := h.size_cases hz hz0 ht (by omega)
  have := h.upper
  have := Set.ncard_sdiff_add_ncard_of_subset ht'
  have := (h.toOuterSeven.limits hg).2.2.1 hbig
  have := h.size
  have := Set.ncard_sdiff_add_ncard_of_subset h.sub
  have := h.toOuterSeven.on_word (h.pencil hz) ht
  obtain ⟨i,hi⟩ := Set.ncard_eq_one.mp (show (s \ u).ncard = 1 by omega)
  obtain ⟨X,hx,hx1,hw,hx'⟩ := h.private_seven htu (by omega) (by omega)
  obtain ⟨hb,hb',A,hA,hA',hiA⟩ := h.six_input ht' (by omega) (by omega) hi (by omega) (by omega)
  obtain ⟨hl,hc⟩ := h.quotient hx hx1 hw
  have hq := (cPart_dim _).trans hx1
  have hn : ¬byCols (cPart X) ≤ S := fun he => h.no_line hq he
    (cPart_le.mp le_rfl) hw (by rw [hx',Set.sdiff_sdiff_cancel_left htu,hb])
  have hi' := hi.ge (Set.mem_singleton i)
  have hxi : i ∈ seen a X := hx'.ge ⟨hi'.1,fun ht => hi'.2 (ht' ht)⟩
  obtain ⟨Y,hy,hy'⟩ := h.singleton hi (by omega) hx hxi hiA (hA'.trans Set.sdiff_subset)
  let v := s \ (u \ t)
  let W := perp (hull b v)
  have hW : ∀ B ∈ W, A * B = 0 ∧ ∀ D ∈ S, D * B ∈ hull c (seen a X) ⊓ byCols P := by
    intro B hB
    have hB' := (seen_active b hB).trans (perp_scope b v)
    constructor
    · have he := h.formula.inter_product hA' hB'
      change A * B ∈ hull c (v ∩ vᶜ) at he
      simpa [hull] using he
    intro D hD
    refine ⟨hull_mono c ?_ (h.formula.inter_product
      ((seen_active a hD).trans h.scope.le) hB'),cols_sends h.block hD B⟩
    rw [hx']
    exact fun _ hh => ⟨hh.1,fun he => hh.2 ⟨hh.1,fun hf => hf.2 he⟩⟩
  obtain ⟨R,hR,hR'⟩ := Compress.bound h.plane hq (cPart_le.mpr (h.block hx)) h.block h.dim hn
    hc hl hy' hy hW
  have hd := dim_perp_hull b v
  have hdim := finrank_mono hR'
  rw [rows_dim] at hdim
  change width b v ≤ 6 at hb'
  unfold W at *
  have he := Submodule.eq_of_le_of_finrank_eq hR' (by rw [rows_dim];omega)
  have hv := h.min.ray15 h.formula.cycle.flip h.length (P := R) (by omega) (s := vᶜ)
    (by rw [← turn_rows,flip_active,← he];exact perp_scope b _)
  have hh : v.ncard + (u \ t).ncard = s.ncard := Set.ncard_sdiff_add_ncard_of_subset hg
  have := ncard_parts v
  have := h.length
  omega

section

variable {g v : Set I}

theorem kill_column (hq : finrank F₃ Q = 1) (hy : Y ∈ byCols Q) (hy0 : Y ≠ 0) :
    X * Y = 0 ↔ X ∈ perp (byCols Q) := by
  have he := Submodule.eq_of_le_of_finrank_eq (cPart_le.mpr hy)
    ((cPart_dim _).trans ((pure_cols hq le_rfl _ hy hy0).trans hq.symm))
  constructor
  · intro hm
    refine mem_perp.mpr fun U hU => ?_
    have hh := columns_killed.mpr ((cPart_le.mpr hU).trans (he.ge.trans (columns_killed.mp hm)))
    rw [hh,trace_zero]
  intro hx
  rw [perp_cols] at hx
  exact normal_product hy hx

theorem OuterSeven.first (h : OuterSeven a b c s P S) :
    width a sᶜ = 5 ∧ S = perp (hull a sᶜ) := by
  obtain ⟨Z,hz,he⟩ := h.seven
  have hw : wt c Z = 7 := by rw [wt,he,h.inner]
  have hh := (h.min h.formula.cycle.cycle).small22 h.length
    (h.min.weight_seven_dyad h.formula.cycle.cycle h.length hw) (by omega)
  rw [he] at hh
  have hd := dim_perp_hull a sᶜ
  have := h.dim
  exact ⟨by omega,Submodule.eq_of_le_of_finrank_eq (active_confined.mp h.scope.le) (by omega)⟩

/-- An exterior group of four with its pencil in the second slot. -/
structure FarArm (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (S : Family F₃)
    (g : Set I) (Q : Lines F₃) : Prop extends OuterSeven a b c s P S where
  inside : g ⊆ s
  four : g.ncard = 4
  cover : ∃ Z ∈ byRows (normal P), g ⊆ seen c Z
  line : finrank F₃ Q = 1
  sub : perp (hull b (s \ g)) ≤ byCols Q
  seven_width : width b (s \ g) = 7

theorem FarSeven.arm (h : FarSeven a b c s P S T u)
    (hz : Z ∈ T) (hz0 : Z ≠ 0) (ht : seen (maskList c s) Z = t)
    (hu : 14 ≤ u.ncard) (hg : 4 ≤ (u \ t).ncard) :
    ∃ Q, FarArm a b c s P S (u \ t) Q := by
  have := h.no_six hz hz0 ht
  have := h.size_cases hz hz0 ht hg
  obtain ⟨hg',_,hw,Q,hq,hl⟩ := h.four_group hz hz0 ht hg (by omega)
  obtain ⟨Y,hy,hzy⟩ := pair_inside h.two.ge hz hz0
  have he := hzy.symm.seen_union h.two hy hz (maskList c s)
  rw [h.total,ht,mask_seen] at he
  exact ⟨Q,h.toOuterSeven,Set.sdiff_subset.trans h.sub,hg',⟨Y,h.pencil hy,
    fun _ hi => ((he.ge hi.1).resolve_right hi.2).2⟩,hq,hl,hw⟩

namespace FarArm

theorem two (h : FarArm a b c s P S g Q) :
    finrank F₃ (perp (hull b (s \ g))) = 2 := by
  have := dim_perp_hull b (s \ g)
  have := h.seven_width
  omega

theorem scope_arm (_h : FarArm a b c s P S g Q) :
    active b (perp (hull b (s \ g))) ⊆ sᶜ ∪ g := by
  refine (perp_scope _ _).trans ?_
  grind

theorem ray (h : FarArm a b c s P S g Q) :
    SmallRay b c a (active b (perp (hull b (s \ g)))) Q (perp (hull b (s \ g))) := by
  refine ⟨h.min,h.formula.cycle,h.length,h.line,h.sub,h.two,rfl,(Set.ncard_mono h.scope_arm).trans ?_⟩
  have := h.inner
  have := h.four
  have := Set.ncard_union_le sᶜ g
  omega

theorem dual_size (h : FarArm a b c s P S g Q) :
    finrank F₃ (byCols Q ⊓ hull a sᶜ : Family F₃) + 1 =
      finrank F₃ (S ⊓ perp (byCols Q) : Family F₃) := by
  have he : perp (byCols Q ⊔ hull a sᶜ) = S ⊓ perp (byCols Q) := by
    rw [h.toOuterSeven.first.2]
    refine le_antisymm (le_inf (perp_anti le_sup_right) (perp_anti le_sup_left)) ?_
    exact le_perp.mp (sup_le (le_perp.mp inf_le_right) (le_perp.mp inf_le_left))
  have hh := perp_dim (byCols Q ⊔ hull a sᶜ)
  rw [he] at hh
  have hm := finrank_sup_add_finrank_inf_eq (byCols Q) (hull a sᶜ)
  rw [cols_dim,h.line] at hm
  have := h.toOuterSeven.first.1
  unfold width at this
  omega

theorem on_arm (h : FarArm a b c s P S g Q)
    (hy : Y ∈ perp (hull b (s \ g))) (hy0 : Y ≠ 0)
    (hv : s ∩ seen b Y = v) :
    v ⊆ g ∧ readWidth a S v + 1 ≤ v.ncard ∧
    S ⊓ perp (hull a v) ≤ S ⊓ perp (byCols Q) := by
  have he : v ⊆ g := fun i hi => (h.scope_arm (seen_active b hy (hv.ge hi).2)).resolve_left
    (not_not.mpr (hv.ge hi).1)
  have hs := he.trans h.inside
  have hY : Y ∈ perp (hull b (s \ v)) := by
    refine mem_perp_hull.mpr (fun i hi => ?_)
    by_contra hn
    exact hi.2 (hv.le ⟨hi.1,hn⟩)
  have hnot : 1 ≤ readWidth b (perp (hull b (s \ v))) v := by
    by_contra! hsmall
    have hh := (read_zero b (perp (hull b (s \ v))) v).mp (by omega)
    have hY' : Y ∈ perp (hull b s) := by
      refine mem_perp_hull.mpr fun i hi => ?_
      by_contra hn
      exact hh (hv.le ⟨hi,hn⟩) (seen_active b hY hn)
    have := dim_perp_hull b s
    have := h.toOuterSeven.wide
    have := finrank_mono ((span_singleton_le_iff_mem _ _).mpr hY')
    rw [finrank_span_singleton hy0] at this
    omega
  obtain ⟨Z,hz,hZ⟩ := h.cover
  have hz' : Z ∈ perp (byCols P) := by rwa [perp_cols]
  have hh := h.formula.projected_relations (cols_sends h.block) h.scope.le hz' (he.trans hZ)
    (show s ∩ seen c Z ⊆ v ∪ (s \ v) by grind) hs
  refine ⟨he,by omega,fun X hx => ⟨hx.1,(kill_column h.line (h.sub hy) hy0).mp ?_⟩⟩
  have he' : seen a X ∩ seen b Y = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro i hi
    exact hi.1 (mem_perp_hull.mp hx.2 _ (hv.le ⟨h.scope.le (seen_active a hx.1 hi.1),hi.2⟩))
  have hm := h.formula.inter_product (Set.Subset.refl (seen a X)) (Set.Subset.refl (seen b Y))
  simpa [he',hull] using hm

theorem cell_two (h : FarArm a b c s P S g Q)
    (hi : i ∈ active b (perp (hull b (s \ g)))) :
    (cell b (perp (hull b (s \ g))) i ∩ g).ncard + 2 ≤ 4 ∧
    (finrank F₃ (S ⊓ perp (byCols Q) : Family F₃) ≤ 2 →
      (cell b (perp (hull b (s \ g))) i ∩ g).ncard ≤ 1) := by
  let W := perp (hull b (s \ g))
  have he : finrank F₃ (cut b W i) = 1 := by
    have := dim_cut b W hi
    have hd : finrank F₃ W = 2 := h.two
    unfold cut;omega
  obtain ⟨Y,hy,hy0⟩ := nonzero_of_dim he.ge
  obtain ⟨hv,hr,hl⟩ := h.on_arm hy.1 hy0 rfl
  have hh := Set.ncard_sdiff_add_ncard_of_subset hv
  have hm : cell b W i ∩ g ⊆ g \ (s ∩ seen b Y) :=
    fun _ hj => ⟨hj.2,fun hh => hj.1.2 (seen_active b hy hh.2)⟩
  have := Set.ncard_mono hm
  have := h.four
  have := (h.toOuterSeven.limits (show s ∩ seen b Y ⊆ s from Set.inter_subset_left)).1
  have := read_sum a S (s ∩ seen b Y)
  have := h.dim
  have := finrank_mono hl
  unfold W at *
  omega

theorem upper_seven (h : FarArm a b c s P S g Q)
    (hd : finrank F₃ (S ⊓ perp (byCols Q) : Family F₃) ≤ 2)
    (hy : Y ∈ perp (hull b (s \ g))) (hy0 : Y ≠ 0) : (s ∩ seen b Y).ncard ≤ 3 ∧
    4 ≤ (active b (perp (hull b (s \ g))) ∩ s).ncard := by
  let W := perp (hull b (s \ g))
  have hh (A) (ha : A ∈ W) (ha0 : A ≠ 0) : 3 ≤ wt (maskList b s) A := by
    obtain ⟨_,hr,hl⟩ := h.on_arm ha ha0 rfl
    have := read_sum a S (s ∩ seen b A)
    have := (finrank_mono hl).trans hd
    have := h.dim
    rw [wt,mask_seen];omega
  obtain ⟨Z,hz,hyz⟩ := pair_inside h.two.ge hy hy0
  have hw := four_weights (maskList b s) Y Z
  have hl : seen (maskList b s) Y ∪ seen (maskList b s) Z ⊆ g := by
    rw [mask_seen,mask_seen]
    exact Set.union_subset (h.on_arm hy hy0 rfl).1 (h.on_arm hz hyz.ne rfl).1
  have := Set.ncard_mono hl
  have he : seen (maskList b s) Y ∪ seen (maskList b s) Z ⊆ active b W ∩ s := by
    rw [mask_seen,mask_seen]
    exact Set.union_subset (fun _ hi => ⟨seen_active b hy hi.2,hi.1⟩)
      (fun _ hi => ⟨seen_active b hz hi.2,hi.1⟩)
  have := Set.ncard_mono he
  have := hh _ hy hy0
  unfold W at *
  have := h.four
  have := hh _ hz hyz.ne
  have := hh _ (add_mem hy hz) hyz.add_nonzero
  have := hh _ (sub_mem hy hz) hyz.sub_nonzero
  rw [← mask_seen]
  unfold wt at *
  omega

theorem covers (h : FarArm a b c s P S g Q)
    (hd : finrank F₃ (S ⊓ perp (byCols Q) : Family F₃) ≤ 2) :
    ∃ X ∈ byCols Q, X ≠ 0 ∧ ThreeCovers a sᶜ X := by
  let W := perp (hull b (s \ g))
  let E := active b W
  obtain ⟨Z,hz,hz'⟩ := h.seven
  have hw : wt c Z = 7 := by rw [wt,hz',h.inner]
  have hr := h.min.weight_seven_dyad h.formula.cycle.cycle h.length hw
  obtain ⟨q,hq,hq0⟩ := nonzero_of_dim (A := Q) (by rw [h.line];decide)
  obtain ⟨r,hr',hr0⟩ := nonzero_of_dim (A := rPart Z) (by rw [rPart_dim,hr];decide)
  refine ⟨dy q r,dy_cols hq _,dy_ne hq0 hr0,h.ray.center hz' ?_ ?_ ?_
    ⟨dy_cols hq _,(h.formula.cycle.cycle.gives hz'.le).right_space (dy_rows hr' q)⟩⟩
  · have hh : E ⊆ (E ∩ sᶜ) ∪ g := by
      intro i hi
      rcases h.scope_arm hi with hh|hh
      · exact Or.inl ⟨hi,hh⟩
      exact Or.inr hh
    exact (Set.ncard_mono hh).trans ((Set.ncard_union_le _ _).trans (by rw [h.four]))
  · intro i hi
    have he : finrank F₃ (cut b W i) = 1 := by
      have := dim_cut b W hi.1
      have hd' : finrank F₃ W = 2 := h.two
      unfold cut;omega
    obtain ⟨Y,hy,hy0⟩ := nonzero_of_dim he.ge
    obtain ⟨hh,hf⟩ := h.upper_seven hd hy.1 hy0
    change 4 ≤ (E ∩ s).ncard at hf
    have hu : seen b Y ∪ (E ∩ s) ⊆ E \ (cell b W i ∩ sᶜ) := by
      rintro j (hj|hj)
      · exact ⟨seen_active b hy.1 hj,fun he => he.1.2 (seen_active b hy hj)⟩
      exact ⟨hj.1,fun he => he.2 hj.2⟩
    have hm := Set.ncard_mono hu
    have := Set.ncard_union_add_ncard_inter (seen b Y) (E ∩ s)
    have := Set.ncard_mono (show seen b Y ∩ (E ∩ s) ⊆ s ∩ seen b Y from fun _ hj => ⟨hj.2.2,hj.1⟩)
    have := Set.ncard_sdiff_add_ncard_of_subset (show cell b W i ∩ sᶜ ⊆ E from
      Set.inter_subset_left.trans cell_sub_active)
    have hw' := (h.min h.formula.cycle).fst Y (pure_cols h.line h.sub _ hy.1 hy0)
    unfold wt at hw'
    change (cell b W i ∩ sᶜ).ncard + 8 ≤ E.ncard
    omega
  have := h.dual_size
  omega

end FarArm

theorem FarArm.distinct {Q' : Lines F₃}
    (h : FarArm a b c s P S g Q) (h' : FarArm a b c s P S v Q')
    (hd : Disjoint g v) (hr : finrank F₃ (S ⊓ perp (byCols Q) : Family F₃) ≤ 2)
    (hr' : finrank F₃ (S ⊓ perp (byCols Q') : Family F₃) ≤ 2) : False := by
  obtain ⟨X,hx,hx0,hX⟩ := h.covers hr
  obtain ⟨Y,hy,hy0,hY⟩ := h'.covers hr'
  have he := hX.unique hY (by rw [h.inner,h.toOuterSeven.first.1]) hx0
  have hy' := (span_singleton_le_iff_mem _ _).mpr hx he
  have hh : Q' = Q := by
    have hc := (cPart_dim _).trans (pure_cols h.line le_rfl _ hy' hy0)
    exact (Submodule.eq_of_le_of_finrank_eq (cPart_le.mpr hy) (hc.trans h'.line.symm)).symm.trans
      (Submodule.eq_of_le_of_finrank_eq (cPart_le.mpr hy') (hc.trans h.line.symm))
  subst Q'
  have hl : perp (hull b (s \ g)) ⊓ perp (hull b (s \ v)) ≤ perp (hull b s) := by
    intro Z hz
    refine mem_perp_hull.mpr (fun i hi => ?_)
    by_cases h : i ∈ g
    · exact mem_perp_hull.mp hz.2 _ ⟨hi,Set.disjoint_left.mp hd h⟩
    exact mem_perp_hull.mp hz.1 _ ⟨hi,h⟩
  have hs := finrank_mono (sup_le h.sub h'.sub)
  rw [cols_dim,h.line] at hs
  have hm := finrank_sup_add_finrank_inf_eq (perp (hull b (s \ g))) (perp (hull b (s \ v)))
  rw [h.two,h'.two] at hm
  have := finrank_mono hl
  have := dim_perp_hull b s
  have := h.toOuterSeven.wide
  omega

def deficient (a : I → M F₃) (S : Family F₃) (s : Set I) :=
  {i ∈ s | ∃ L ≤ cut a S i, finrank F₃ (rightDirs L) < finrank F₃ L}

theorem FarSeven.faults (h : FarSeven a b c s P S T u) : (deficient a S s).ncard ≤ 3 := by
  by_contra! hbig
  obtain ⟨i,⟨_,L,hl,hL⟩,hp⟩ := h.pivot (show deficient a S s ⊆ s from fun _ hi => hi.1) hbig
  exact hL.not_ge (hp _ hl)

theorem FarArm.miss (h : FarArm a b c s P S g Q)
    (hi : i ∈ active b (perp (hull b (s \ g)))) (hig : i ∈ g) :
    S ⊓ perp (byCols Q) ≤ cut a S i := by
  let W := perp (hull b (s \ g))
  let v := cell b W i ∩ g
  have hiv : i ∈ v := ⟨in_cell hi,hig⟩
  have hc : width c (v \ {i}) < width c v := by
    have := (h.cell_two hi).1
    have := Set.ncard_sdiff_singleton_add_one hiv
    have := width_le c (v \ {i})
    have hh := h.ray.pair hi (show v ⊆ cell b W i from Set.inter_subset_left)
    have hz : c i ≠ 0 := by
      obtain ⟨Z,hz,he⟩ := h.cover
      intro h0
      exact he hig (by simp [h0])
    have he := finrank_mono ((span_singleton_le_iff_mem _ _).mpr (mem_hull c hiv))
    rw [finrank_span_singleton hz] at he
    change 1 ≤ width c v at he
    unfold v W at *
    omega
  obtain ⟨Z,hzi,hz⟩ := Five.unit_input c hc
  obtain ⟨B,hB⟩ := h.ray.split hi Z
  obtain ⟨Y,hy,hyi⟩ := hi
  have hBi := (hB i (seen_active b hy hyi)).mpr ⟨in_cell (seen_active b hy hyi),hzi⟩
  intro X hx
  refine ⟨hx.1,?_⟩
  change trace (a i * X) = 0
  by_contra hn
  have hh := h.formula X Y B
  have hy0 : Y ≠ 0 := by intro h0;apply hyi;simp [h0]
  have hxy := (kill_column h.line (h.sub hy) hy0).mpr hx.2
  rw [hxy,Matrix.zero_mul,trace_zero,Finset.sum_eq_single i] at hh
  · exact (mul_ne_zero (mul_ne_zero hn hyi) hBi) hh.symm
  · intro j _ hj
    by_cases hjx : trace (a j * X) = 0
    · simp [hjx]
    by_cases hjy : trace (b j * Y) = 0
    · simp [hjy]
    have hj' := seen_active b hy (show j ∈ seen b Y from hjy)
    have hjg := (h.scope_arm hj').resolve_left (not_not.mpr (h.scope.le (seen_active a hx.1 hjx)))
    suffices h0 : trace (c j * B) = 0 by rw [h0,mul_zero]
    by_contra hjb
    have hiZ := (hB _ hj').mp hjb
    exact hj (hz ⟨hiZ.2,hiZ.1,hjg⟩)
  simp

theorem FarArm.fault (h : FarArm a b c s P S g Q)
    (hd : 3 ≤ finrank F₃ (S ⊓ perp (byCols Q) : Family F₃)) :
    3 ≤ (g ∩ deficient a S s).ncard := by
  let W := perp (hull b (s \ g))
  have hs : active b W ⊆ sᶜ ∪ (g ∩ deficient a S s) := by
    intro i hi
    rcases h.scope_arm hi with h'|hi'
    · exact Or.inl h'
    refine Or.inr ⟨hi',h.inside hi',_,h.miss hi hi',?_⟩
    have he : S ⊓ perp (byCols Q) ≤ byRows (normal Q) := by rw [← perp_cols];exact inf_le_right
    have hh := finrank_mono (right_min.mpr he)
    rw [plane_normal h.line] at hh
    omega
  have hv : 10 ≤ (active b W).ncard := h.ray.data.1
  have := Set.ncard_mono hs
  have := Set.ncard_union_le sᶜ (g ∩ deficient a S s)
  have := h.inner
  omega

theorem FarSeven.void (h : FarSeven a b c s P S T u)
    (hu : u.ncard = 14) (hb : width b u ≤ 8) :
    s \ u ⊆ deficient a S s := by
  intro i hi
  have hh : s \ u = {i} := by
    refine (Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr hi) ?_).symm
    rw [Set.ncard_singleton]
    have := Set.ncard_sdiff_add_ncard_of_subset h.sub
    have := h.size
    omega
  have he : s \ {i} = u := by rw [← hh,Set.sdiff_sdiff_cancel_left h.sub]
  obtain ⟨Y,hy,hy'⟩ := Five.unit_input b (s := s) (i := i) (by rw [he,h.toOuterSeven.wide];omega)
  have hy0 : Y ≠ 0 := by intro h0;apply hy;simp [h0]
  have hl : cut a S i ≤ byRows (Y.vecMulLinear.ker) := by
    intro X hx
    have hxy : X * Y = 0 := by
      have hh := Formula.single_test h.formula (X := X) (Y := Y) (i := i)
        (fun _ hj => hy' ⟨hj.2,h.scope.le (seen_active a hx.1 hj.1)⟩)
      rw [hh,show trace (a i * X) = 0 from hx.2,zero_mul,zero_smul]
    apply rPart_le.mp
    rintro _ ⟨v,rfl⟩
    change (v ᵥ* X) ᵥ* Y = 0
    rw [vecMul_vecMul,hxy,vecMul_zero]
  have hr := finrank_mono (right_min.mpr hl)
  have hv := Y.vecMulLinear.finrank_range_add_finrank_ker
  change finrank F₃ (rPart Y) + _ = _ at hv
  rw [rPart_dim,show finrank F₃ (Axis → F₃) = 3 by simp [Axis]] at hv
  have := rank_nonzero hy0
  have := dim_cut a S (h.scope.ge hi.1)
  have := h.dim
  exact ⟨hi.1,_,le_rfl,by unfold cut at *;omega⟩

theorem FarArm.one_regular
    {Q' : Lines F₃} (hg : FarArm a b c s P S g Q)
    (hv : FarArm a b c s P S v Q') (hd : Disjoint g v) :
    3 ≤ (g ∩ deficient a S s).ncard ∨ 3 ≤ (v ∩ deficient a S s).ncard := by
  by_contra! hsmall
  have hr := hg.fault
  have hr' := hv.fault
  exact hg.distinct hv hd (by omega) (by omega)

end

variable {g v w : Set I}

structure Quads (u s t v w : Set I) : Prop where
  cover : ((s ∪ t) ∪ v) ∪ w = u
  st : Disjoint s t
  sv : Disjoint s v
  sw : Disjoint s w
  tv : Disjoint t v
  tw : Disjoint t w
  vw : Disjoint v w

omit [Fintype I] in
theorem quad (a : I → M F₃) (X Y : M F₃) (hu : seen a X ∪ seen a Y = u) :
    Quads u (u \ seen a X) (u \ seen a Y) (u \ seen a (X+Y)) (u \ seen a (X-Y)) := by
  have hh (i : I) (hi : i ∈ u) : trace (a i * X) ≠ 0 ∨ trace (a i * Y) ≠ 0 := hu.ge hi
  have he : ∀ x y : F₃, x ≠ 0 ∨ y ≠ 0 →
      (x ≠ 0 ∨ y ≠ 0) ∧ (x ≠ 0 ∨ x+y ≠ 0) ∧ (x ≠ 0 ∨ x-y ≠ 0) ∧
      (y ≠ 0 ∨ x+y ≠ 0) ∧ (y ≠ 0 ∨ x-y ≠ 0) ∧ (x+y ≠ 0 ∨ x-y ≠ 0) := by decide
  have hc := seen_cross a Y X (Set.subset_union_right.trans hu.le)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · refine Set.Subset.antisymm (by grind) (fun i hi => ?_)
    by_cases hx : i ∈ seen a X
    · by_cases hy : i ∈ seen a Y
      · exact (hc (show i ∈ seen a Y ∩ seen a X from ⟨hy,hx⟩)).imp_left
          (fun h => Or.inr h)
      exact Or.inl (Or.inl (Or.inr ⟨hi,hy⟩))
    exact Or.inl (Or.inl (Or.inl ⟨hi,hx⟩))
  all_goals
    apply Set.disjoint_left.mpr
    intro i hi hj
    obtain ⟨e₁,e₂,e₃,e₄,e₅,e₆⟩ := he _ _ (hh i hi.1)
    simp only [Set.mem_sdiff,seen,Set.mem_ofPred,ne_eq,not_not,Matrix.mul_add,
      Matrix.mul_sub,trace_add,trace_sub] at hi hj
    first
    | exact (e₁.resolve_left (not_not.mpr hi.2)) hj.2
    | exact (e₂.resolve_left (not_not.mpr hi.2)) hj.2
    | exact (e₃.resolve_left (not_not.mpr hi.2)) hj.2
    | exact (e₄.resolve_left (not_not.mpr hi.2)) hj.2
    | exact (e₅.resolve_left (not_not.mpr hi.2)) hj.2
    | exact (e₆.resolve_left (not_not.mpr hi.2)) hj.2

omit [Fintype I] in
/-- Complete a given direction of a pencil to all four directions. The
sets in the partition are the positions missed by each direction. -/
theorem quad_from (hd : finrank F₃ T = 2) (ha : active a T = u)
    (hx : X ∈ T) (hn : X ≠ 0) (hg : g = u \ seen a X)
    (G : Set I → Prop) (hG : ∀ Y ∈ T, Y ≠ 0 → G (u \ seen a Y)) :
    ∃ d e f, Quads u g d e f ∧ G d ∧ G e ∧ G f := by
  obtain ⟨Y,hy,hxy⟩ := pair_inside hd.ge hx hn
  rw [hg]
  exact ⟨_,_,_,quad _ _ _ ((hxy.seen_union hd hx hy a).trans ha),
    hG Y hy hxy.ne,hG _ (add_mem hx hy) hxy.add_nonzero,hG _ (sub_mem hx hy) hxy.sub_nonzero⟩

omit [Fintype I] in
theorem quad_groups (hd : finrank F₃ T = 2) (ha : active a T = u)
    (G : Set I → Prop) (hG : ∀ Y ∈ T, Y ≠ 0 → G (u \ seen a Y)) :
    ∃ d e f g, Quads u d e f g ∧ G d ∧ G e ∧ G f ∧ G g := by
  obtain ⟨X,hx,hn⟩ := nonzero_of_dim (A := T) (by omega)
  obtain ⟨e,f,g,hq,h₁,h₂,h₃⟩ := quad_from hd ha hx hn rfl G hG
  exact ⟨_,_,_,_,hq,hG X hx hn,h₁,h₂,h₃⟩

omit [Fintype I] in
/-- On positions missed by a fixed test in a three-space, use the four
directions of a complementary pencil. -/
theorem quad_outside (hd : finrank F₃ T = 3) (hx : X ∈ T) (hn : X ≠ 0)
    (ha : u ⊆ active a T) (hdj : Disjoint u (seen a X)) (G : Set I → Prop)
    (hG : ∀ Y ∈ T, Y ∉ F₃ ∙ X → G (u \ seen a Y)) :
    ∃ d e f g, Quads u d e f g ∧ G d ∧ G e ∧ G f ∧ G g := by
  obtain ⟨H,hH⟩ := (F₃ ∙ X).exists_isCompl
  let R := H ⊓ T
  have he : F₃ ∙ X ⊔ R = T := by
    unfold R
    rw [← sup_inf_assoc_of_le _ ((span_singleton_le_iff_mem _ _).mpr hx),hH.sup_eq_top,top_inf_eq]
  have hdis : Disjoint (F₃ ∙ X) R := hH.disjoint.mono_right inf_le_left
  have hr : finrank F₃ R = 2 := by
    have := finrank_sup_add_finrank_inf_eq (F₃ ∙ X) R
    rw [he,hdis.eq_bot,finrank_bot,hd,finrank_span_singleton hn] at this
    omega
  have ht : active (maskList a u) R = u := by
    have hh := active_join a (F₃ ∙ X) R
    rw [active_line,he] at hh
    exact Set.Subset.antisymm (mask_sub _ _ _) fun i hi =>
      (unmask a u R ((hh (ha hi)).resolve_left (Set.disjoint_left.mp hdj hi))).resolve_left
        (not_not.mpr hi)
  apply quad_groups hr ht G
  intro Y hy hy'
  rw [mask_seen,show u \ (u ∩ seen a Y) = u \ seen a Y by grind]
  exact hG _ hy.2 fun hv => hy' (hdis.eq_bot.le ⟨hv,hy⟩)

namespace Quads

theorem size (h : Quads u s t v w) : s.ncard + t.ncard + v.ncard + w.ncard = u.ncard := by
  rw [← h.cover,Set.ncard_union_eq (Set.disjoint_union_left.mpr
    ⟨Set.disjoint_union_left.mpr ⟨h.sw,h.tw⟩,h.vw⟩),
    Set.ncard_union_eq (Set.disjoint_union_left.mpr ⟨h.sv,h.tv⟩),Set.ncard_union_eq h.st]

omit [Fintype I] in
theorem restrict (h : Quads u s t v w) (g : Set I) :
    Quads (u ∩ g) (s ∩ g) (t ∩ g) (v ∩ g) (w ∩ g) := by
  refine ⟨by rw [← h.cover];grind,?_,?_,?_,?_,?_,?_⟩
  all_goals
    apply Disjoint.mono Set.inter_subset_left Set.inter_subset_left
    first | exact h.st | exact h.sv | exact h.sw | exact h.tv | exact h.tw | exact h.vw

end Quads

end

end Lemmata.MatmulRank23.Ternary
