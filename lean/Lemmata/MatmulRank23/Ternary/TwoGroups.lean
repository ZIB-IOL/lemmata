module

public import Lemmata.MatmulRank23.Ternary.ConfinedTests2
public import Lemmata.MatmulRank23.Ternary.TwoAtoms5

/-!
# Interaction between the groups at an atom
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {X Y Z : M K}
    {S T L : Family K} {P Q : Lines K} {p q r : V K}
    {s t u : Set I} {i j : I}
variable {a b c : I → M F₃} {P Q : Lines F₃} {X Y Z : M F₃} {S T : Family F₃}
variable {D E G H v w : Set I} {x y z p q r : V F₃} {L R : Lines F₃} {k l : I}

section

open Hyper High FiveOuter

variable {Z₀ : M F₃} {d e f g : Set I} {A B C : M F₃} {W : Family F₃}

namespace AtSecond

variable (h : AtSecond a b c Z₀ i P s u T g X Y j B)
include h

theorem heavy_c (hZ : Z ∈ ((perp (byRows (rPart B))))) (hz : Z ≠ 0) : 5 ≤ wt c Z := by
  refine Residual.any_weight h.formula.cycle.cycle h.length hz ?_
  rintro ⟨hr,hw⟩
  have hc : Ds.Cover I := Ds.triple.cover h.caps h.length
  have hh := hc.all_right h.formula h.caps
    (show Ds.Node c ((sᶜ)) from ⟨Z₀,h.rank,h.weight,by rw [h.seen_eq]⟩)
    (show Ds.Node b (seen b B) from ⟨B,h.atom.rank_y,h.atom.weight_y,rfl⟩)
    (show Ds.Node c (seen c Z) from ⟨Z,hr,hw,rfl⟩) ⟨_,h.atom.hits,h.pin⟩
  obtain ⟨l,hl,hl'⟩ := hh
  exact h.c_missed hl (seen_active _ hZ hl')

theorem confined_c : active c (((perp (byRows (rPart B)) ⊓ perp (hull c (((u \ g) ∪ ((sᶜ) \ {i})) ∩ active b ((byRows (rPart B)) ⊓ perp (hull b ((s \ (u \ g)) \ seen b B)))))) : Family F₃)) ⊆ (((s \ (u \ g)) \ seen b B)) ∪ ((((u \ g) ∪ ((sᶜ) \ {i})) \ active b ((byRows (rPart B)) ⊓ perp (hull b ((s \ (u \ g)) \ seen b B))))) := by
  rintro l ⟨Z,hZ,hz⟩
  refine or_iff_not_imp_left.mpr fun hn => sparse_c hZ ⟨hz,?_⟩
  exact (h.others.le hn).resolve_right (fun hs => h.c_missed hs (seen_active _ hZ.1 hz))

theorem outside_l : ((active b ((byRows (rPart B)) ⊓ perp (hull b ((s \ (u \ g)) \ seen b B))))) ⊆ ((((u \ g) ∪ ((sᶜ) \ {i})) ∩ active b ((byRows (rPart B)) ⊓ perp (hull b ((s \ (u \ g)) \ seen b B))))) ∪ seen b B := by
  intro l hl
  exact or_iff_not_imp_right.mpr fun hn => ⟨(h.active_l hl).resolve_right hn,hl⟩

theorem at_most : ((((u \ g) ∪ ((sᶜ) \ {i})) \ active b ((byRows (rPart B)) ⊓ perp (hull b ((s \ (u \ g)) \ seen b B))))).ncard ≤ 4 := by
  have := h.size_m.trans ((Set.ncard_mono h.outside_l).trans (Set.ncard_union_le _ _))
  have := h.unused_size;have := h.atom.weight_y;unfold wt at *;omega

theorem two_c : finrank F₃ (((perp (byRows (rPart B)) ⊓ perp (hull c (((u \ g) ∪ ((sᶜ) \ {i})) ∩ active b ((byRows (rPart B)) ⊓ perp (hull b ((s \ (u \ g)) \ seen b B)))))) : Family F₃)) = 2 := by
  refine h.two_tests_c.antisymm' ?_
  by_contra! hlarge
  have := h.caps.heavy_twelve h.formula.cycle.cycle h.length (plane_normal h.line_b)
    (show (((perp (byRows (rPart B)) ⊓ perp (hull c (((u \ g) ∪ ((sᶜ) \ {i})) ∩ active b ((byRows (rPart B)) ⊓ perp (hull b ((s \ (u \ g)) \ seen b B)))))) : Family F₃)) ≤ ((byCols (normal (rPart B)))) by rw [← perp_rows];exact inf_le_left) hlarge h.confined_c
    (fun _ hz => h.heavy_c hz.1)
  have := Set.ncard_union_le (((s \ (u \ g)) \ seen b B)) ((((u \ g) ∪ ((sᶜ) \ {i})) \ active b ((byRows (rPart B)) ⊓ perp (hull b ((s \ (u \ g)) \ seen b B)))));have := h.at_most;have := h.seven;omega

end AtSecond

namespace AtSides

variable (h : AtSides a b c Z₀ i P s u T g X Y j)
include h

theorem bound_seen (hB : B ∈ (perp (hull b (u \ g)))) :
    wt b B ≤ ((((sᶜ) ∩ seen b B))).ncard + ((((seen a X) \ {j}) ∩ seen b B)).ncard + ((((seen a Y) \ {j}) ∩ seen b B)).ncard + 1 := by
  have he := h.count ((span_singleton_le_iff_mem _ _).mpr hB)
  rwa [active_line] at he

theorem upper_d (hB : B ∈ (perp (hull b (u \ g)))) (hr : B.rank = 1) : ((((sᶜ) ∩ seen b B))).ncard ≤ 2 := by
  have := Set.ncard_lt_ncard (show ((((sᶜ) ∩ seen b B))) ⊂ ((sᶜ)) from
    ⟨Set.inter_subset_left,fun hp => h.no_all hB hr (hp.trans Set.inter_subset_right)⟩)
  have := h.inside;omega

theorem member_g (hB : B ∈ (perp (hull b (u \ g)))) (hr : B.rank = 1) (hj : j ∈ seen b B)
    (ht : ((((seen a Y) \ {j}) ∩ seen b B)).ncard ≤ 1) : wt b B = 5 := by
  have := h.bound_seen hB;have := h.upper_d hB hr;have := h.swap.side_count hB hr
  have hd := h.caps.dyad_width h.formula.cycle h.length hr
  have hw : wt b B ≠ 3 := fun hh =>
    hj (mem_perp_hull.mp (show AtStar a b c Z₀ i P s u B from ⟨h.toAtFrame,hr,hh⟩).confined _ (h.small h.center))
  unfold wt at *;dsimp only at hd;omega

theorem member_f (hB : B ∈ (perp (hull b (u \ g)))) (hr : B.rank = 1) (hj : j ∉ seen b B)
    (ht : ((((seen a Y) \ {j}) ∩ seen b B)).ncard ≤ 1) : wt b B = 3 := by
  have hb : B ≠ 0 := by intro he;rw [he,rank_zero] at hr;omega
  obtain ⟨k,hk⟩ := h.hits hB hb
  have he := (Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr hk)
    (ht.trans (Set.ncard_singleton _).ge)).symm
  have hh : k ∈ ((s \ u)) := ⟨h.swap.x_inside_s hk.1,fun hl =>
    hj ((h.hits_center hB hk.1 he).mpr (by_contra fun hp => (h.swap.x_inside hk.1.1).2 ⟨hl,hp⟩))⟩
  exact h.three_only (h.confined_single hB hr hh he) hr

omit [Fintype I] h in
theorem confined_here (hB : B ∈ (perp (hull b (u \ g)))) : seen b B ⊆ ((u \ g))ᶜ := fun _ hl hp => hl (mem_perp_hull.mp hB _ hp)

theorem twelve_zone : ((u \ g))ᶜ.ncard = 12 := by
  have := ncard_parts ((u \ g));have := h.length;have := Near.twenty_two h.formula;have := h.rest;omega

theorem two_only (hB : B ∈ (perp (hull b (u \ g)))) (hr : B.rank = 1) (hw : wt b B = 5) (hb : j ∈ seen b B)
    (hC : C ∈ (perp (hull b (u \ g)))) (hs : C.rank = 1) (hv : wt b C = 5) (hc : j ∈ seen b C)
    (hn : seen b B ≠ seen b C) : seen b B ∩ seen b C = {j} ∧
    ∀ A ∈ (perp (hull b (u \ g))), A.rank = 1 → wt b A = 5 → j ∈ seen b A → seen b A = seen b B ∨ seen b A = seen b C := by
  have h₁ : ∀ {U V : M F₃}, U.rank = 1 → wt b U = 5 → wt b V = 5 → seen b U ≠ seen b V →
      Apart F₃ U V := by
    intro U V hu h₅ h₅' hne
    refine ⟨by intro he;rw [he,rank_zero] at hu;omega,fun he => hne ?_⟩
    have hh := seen_active b he
    rw [active_line] at hh
    exact (Set.eq_of_subset_of_ncard_le hh (h₅.trans h₅'.symm).le).symm
  have ha := h₁ hr hw hv hn
  have he := h.caps.union_five h.formula.cycle h.length ha hr hs hw hv
  have hi := Set.ncard_union_add_ncard_inter (seen b B) (seen b C)
  have heq : seen b B ∩ seen b C = {j} :=
    (Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr (show j ∈ seen b B ∩ seen b C from ⟨hb,hc⟩))
       (by rw [Set.ncard_singleton];unfold wt at *;omega)).symm
  refine ⟨heq,?_⟩
  intro A hA ht h5 hj
  by_contra! hne
  have hd := h.caps.union_five h.formula.cycle h.length (h₁ hr hw h5 hne.1.symm) hr ht hw h5
  have hf := h.caps.union_five h.formula.cycle h.length (h₁ hs hv h5 hne.2.symm) hs ht hv h5
  have h₀ : (seen b B ∪ seen b C ∪ seen b A).ncard ≤ 12 :=
    (Set.ncard_mono (Set.union_subset (Set.union_subset (confined_here hB) (confined_here hC))
      (confined_here hA))).trans h.twelve_zone.le
  have := Set.ncard_union_add_ncard_inter (seen b B) (seen b A)
  have := Set.ncard_union_add_ncard_inter (seen b C) (seen b A)
  have := Set.ncard_union_add_ncard_inter (seen b B ∪ seen b C) (seen b A)
  have hh := Set.ncard_union_add_ncard_inter (seen b B ∩ seen b A) (seen b C ∩ seen b A)
  rw [← Set.union_inter_distrib_right] at hh
  have := (show ((seen b B ∩ seen b A) ∩ (seen b C ∩ seen b A)).Nonempty from ⟨j,⟨hb,hj⟩,hc,hj⟩).ncard_pos
  unfold wt at *;omega

theorem twin (hn : ∀ B : M F₃, B.rank = 1 → wt b B ≠ 3) :
    ∃ B ∈ (perp (hull b (u \ g))), B.rank = 1 ∧ wt b B = 5 ∧ j ∈ seen b B ∧ ((((seen a Y) \ {j}) ∩ seen b B)).ncard = 1 ∧
    ∃ C ∈ (perp (hull b (u \ g))), C.rank = 1 ∧ wt b C = 5 ∧ j ∈ seen b C ∧ ((((seen a Y) \ {j}) ∩ seen b C)).ncard = 1 ∧ seen b B ≠ seen b C := by
  obtain ⟨k,hk,l,hl,hkl⟩ := (Set.one_lt_ncard (hs := Set.toFinite _)).mp h.pure_count
  obtain ⟨B,hB,hr,hk'⟩ := h.single hk
  obtain ⟨C,hC,hs,hl'⟩ := h.single hl
  have hd : ((((seen a Y) \ {j}) ∩ seen b B)).ncard = 1 := by rw [hk',Set.ncard_singleton]
  have he : ((((seen a Y) \ {j}) ∩ seen b C)).ncard = 1 := by rw [hl',Set.ncard_singleton]
  have hb : j ∈ seen b B := by_contra fun hp => hn _ hr (h.member_f hB hr hp hd.le)
  have hc : j ∈ seen b C := by_contra fun hp => hn _ hs (h.member_f hC hs hp he.le)
  refine ⟨_,hB,hr,h.member_g hB hr hb hd.le,hb,hd,_,hC,hs,h.member_g hC hs hc he.le,hc,he,?_⟩
  intro hem
  rw [hem,hl'] at hk'
  exact hkl (hk'.ge (Set.mem_singleton k))

theorem second : ∃ B, AtSecond a b c Z₀ i P s u T g X Y j B := by
  by_contra hn
  have he : ∀ B : M F₃, B.rank = 1 → wt b B ≠ 3 :=
    fun B hr hw => hn ⟨_,h,⟨h.toAtFrame,hr,hw⟩⟩
  obtain ⟨B,hB,hr,hw,hb,hd,C,hC,hs,hv,hc,hf,hne⟩ := h.twin he
  obtain ⟨U,hU,hu,hu',hju,h₁,V,hV,hv₁,hv₂,hjv,h₂,hne'⟩ := h.swap.twin he
  obtain ⟨hi,hp⟩ := h.two_only hB hr hw hb hC hs hv hc hne
  have hu₀ := hp U hU hu hu' hju
  have hv₀ := hp V hV hv₁ hv₂ hjv
  have hu₁ : ((((seen a X) \ {j}) ∩ seen b B)).ncard = 1 ∧ ((((seen a X) \ {j}) ∩ seen b C)).ncard = 1 := by
    rcases hu₀ with hu₀|hu₀ <;> rcases hv₀ with hv₀|hv₀
    · exact (hne' (hu₀.trans hv₀.symm)).elim
    · rw [← hu₀,← hv₀];exact ⟨h₁,h₂⟩
    · rw [← hv₀,← hu₀];exact ⟨h₂,h₁⟩
    exact (hne' (hu₀.trans hv₀.symm)).elim
  have hdis : Disjoint ((((sᶜ) ∩ seen b B))) ((((sᶜ) ∩ seen b C))) := Set.disjoint_left.mpr fun _ hl hl' =>
    hl.1 (by rw [show _ = j from hi.le ⟨hl.2,hl'.2⟩];exact h.out h.center)
  have hh := Set.ncard_mono (Set.union_subset
    (Set.inter_subset_left (s := ((sᶜ))) (t := seen b B))
    (Set.inter_subset_left (s := ((sᶜ))) (t := seen b C)))
  rw [Set.ncard_union_eq hdis,h.inside] at hh
  have := h.bound_seen hB;have := h.bound_seen hC;omega

end AtSides

/-- A position shared by a private five, the second atom, and a third atom. -/
structure AtVertex (a b c : I → M F₃) (X B C : M F₃) (k : I) : Prop where
  west : k ∈ ((seen a X))
  mid : k ∈ seen b B
  east : k ∈ seen c C
  rank : C.rank = 1
  weight : wt c C = 3

def AtTint (a c : I → M F₃) (X C : M F₃) (k : I) : Prop :=
  ∃ l ∈ seen a X, l ∈ seen c C ∧ l ≠ k

omit [Fintype I] in
theorem AtVertex.node (p : AtVertex a b c X B C k) : Ds.Node c (seen c C) :=
  ⟨_,p.rank,p.weight,rfl⟩

namespace AtSecond

variable (h : AtSecond a b c Z₀ i P s u T g X Y j B)
include h

theorem origin : Ds.Node c ((sᶜ)) := ⟨Z₀,h.rank,h.weight,h.seen_eq⟩

theorem pivot : Ds.Node b (seen b B) := ⟨_,h.atom.rank_y,h.atom.weight_y,rfl⟩

theorem unique_hit (hk : k ∈ ((seen a X))) (hk' : k ∈ seen b B) (hl : l ∈ ((seen a X)))
    (hl' : l ∈ seen b B) : k = l :=
  (Set.ncard_le_one).mp h.x_only_one.le _ ⟨hk,hk'⟩ _ ⟨hl,hl'⟩

theorem away_y (p : AtVertex a b c X B C k) : k ∉ ((seen a Y)) := fun hp =>
  h.away_j ((show k = j from h.inter.le ⟨p.west,hp⟩) ▸ p.mid)

theorem skip (p : AtVertex a b c X B C k) : C * Y = 0 := by
  by_contra hn
  have hn' : B * C ≠ 0 := fun he =>
    h.formula.cycle.zero_on_independent (Set.Subset.refl _) he
      (Near.independent h.formula.cycle h.atom.rank_y h.atom.weight_y) p.mid p.east
  apply Near.triple h.y_dyad h.atom.rank_y p.rank h.reverse.x_nonzero hn' hn
  rw [h.formula Y B C]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hb : l ∈ seen b B
  · by_cases hc : l ∈ seen c C
    · rw [h.pivot.only h.formula.cycle p.node hb hc p.mid p.east,
          not_not.mp (h.away_y p),zero_mul,zero_mul]
    rw [not_not.mp hc,mul_zero]
  rw [not_not.mp hb,mul_zero,zero_mul]

theorem off (p : AtVertex a b c X B C k) : Disjoint (seen c C) ((seen a Y)) := by
  exact Set.disjoint_left.mpr fun _ hl =>
    h.formula.cycle.cycle.zero_on_independent (Set.Subset.refl _) (h.skip p)
      (Near.independent h.formula.cycle.cycle p.rank p.weight) hl

theorem disjoint_col (p : AtVertex a b c X B C k) : Y ∈ byCols (normal (rPart C)) := by
  rw [← perp_rows,← h.formula.cycle.cycle.right_at_min (X := C) (by rw [p.rank,p.weight])]
  exact mem_perp_hull.mpr fun _ hl => by_contra (Set.disjoint_left.mp (h.off p) hl)

end AtSecond

namespace AtVertex

omit [Fintype I]

theorem right_inter (hr : A.rank = 1) (hs : C.rank = 1) (hne : cPart A ≠ cPart C)
    (hu : B ∈ byRows L ⊔ byCols (cPart A)) (hv : B ∈ byRows L ⊔ byCols (cPart C)) :
    B ∈ byRows L := by
  rw [← normal_normal L,← perp_cols]
  refine mem_perp.mpr fun U hU => ?_
  have h₀ {Z : M F₃} (hz : B ∈ byRows L ⊔ byCols (cPart Z)) : B * U ∈ byCols (cPart Z) := by
    obtain ⟨V,hV,W,hW,he⟩ := Submodule.mem_sup.mp hz
    rw [← he,add_mul,perp_cols_mul (show V ∈ perp (byCols (normal L)) by
      rwa [perp_cols,normal_normal]) hU,zero_add]
    exact cols_sends le_rfl hW _
  rw [Submodule.disjoint_def.mp (AtCaps.columns_meet hr hs hne) _ (h₀ hu) (h₀ hv),trace_zero]

theorem left_inter (hr : X.rank = 1) (hs : Y.rank = 1) (hne : rPart X ≠ rPart Y)
    (hu : B ∈ ((byRows (rPart X)))) (hv : B ∈ ((byRows (rPart Y))) ⊔ byCols L) : B ∈ byCols L := by
  rw [← perp_perp (byCols L)]
  refine mem_perp'.mpr fun U hU => ?_
  have h₀ {Z : M F₃} (hz : B ∈ byRows (rPart Z) ⊔ byCols L) : U * B ∈ byRows (rPart Z) := by
    obtain ⟨V,hV,W,hW,he⟩ := Submodule.mem_sup.mp hz
    rw [← he,mul_add,perp_cols_mul hU hW,add_zero,← flip_cols,transpose_mul]
    exact cols_sends le_rfl (flip_cols.mpr hV) _
  rw [different_rulings hr hs hne (h₀ (mem_sup_left hu)) (h₀ hv),trace_zero]

end AtVertex

namespace AtSecond

variable (h : AtSecond a b c Z₀ i P s u T g X Y j B)
include h

theorem col_hit (p : AtVertex a b c X B C k) : hull b (seen c C) = byCols (cPart C) :=
  h.formula.cycle.cycle.left_at_min (by rw [p.rank,p.weight])

theorem not_here (p : AtVertex a b c X B C k) : b j ∉ byCols (cPart C) := by
  intro hj
  have hh := Residual.col_cap h.formula.cycle h.length ((cPart_dim _).trans p.rank)
    (show hull b (insert j (seen c C)) ≤ byCols (cPart C) from hull_le.mpr fun l hl =>
      hl.elim (fun he => he ▸ hj) (fun ht => (h.col_hit p).le (mem_hull b ht)))
  rw [Set.ncard_insert_of_notMem (fun hj => Set.disjoint_left.mp (h.off p) hj h.swap.in_x)] at hh
  have := p.weight;unfold wt at *;omega

theorem marked_span (p : AtVertex a b c X B C k) (hm : AtTint a c X C k) :
    hull b ((seen a X)) ≤ ((byRows (rPart X))) ⊔ byCols (cPart C) := by
  obtain ⟨l,hl,hl',hne⟩ := hm
  have hp := h.formula.five_apart h.length h.x_dyad h.x_five hl p.west hne
  obtain ⟨m,hm,hm',ht⟩ : ∃ m ∈ ((seen a X)), m ∈ seen c C ∧ b m ∉ ((byRows (rPart X))) := by
    by_contra! hno
    have hh := finrank_mono (sup_le ((span_singleton_le_iff_mem _ _).mpr
      (show b l ∈ rectangle (cPart C) (rPart X) from ⟨(h.col_hit p).le (mem_hull _ hl'),hno l hl hl'⟩))
      ((span_singleton_le_iff_mem _ _).mpr ⟨(h.col_hit p).le (mem_hull _ p.east),hno k p.west p.east⟩))
    obtain ⟨r,hr,he⟩ := line_shape ((cPart_dim _).trans p.rank)
    rw [hp.symm.dim,he,ray_rectangle _ hr,dim_inj _ _ (dy_inj hr),rPart_dim,h.x_dyad] at hh
    omega
  have he := eq_of_le_of_finrank_eq (sup_le (h.formula.gives (Set.Subset.refl ((seen a X)))).right_space
      ((span_singleton_le_iff_mem _ _).mpr (mem_hull b hm))) (by
        rw [dim_extend ht,rows_dim,rPart_dim,h.x_dyad,← width,
          (h.formula.five_width h.length h.x_dyad h.x_five).1])
  rw [← he]
  exact sup_le_sup_left ((span_singleton_le_iff_mem _ _).mpr ((h.col_hit p).le (mem_hull _ hm'))) _

theorem outside_joint (p : AtVertex a b c X B C k) (hm : AtTint a c X C k) :
    b j ∉ ((byRows (rPart Y))) := fun ht => h.not_here p (AtVertex.left_inter h.y_dyad h.x_dyad h.rows_ne.symm ht
      (h.marked_span p hm (mem_hull b h.in_x)))

theorem joint_basis (hj : b j ∉ ((byRows (rPart X)))) : hull b ((seen a X)) = ((byRows (rPart X))) ⊔ F₃ ∙ b j := by
  refine Eq.symm (eq_of_le_of_finrank_eq (sup_le (h.formula.gives (Set.Subset.refl _)).right_space
      ((span_singleton_le_iff_mem _ _).mpr (mem_hull b h.in_x))) ?_)
  rw [dim_extend hj,rows_dim,rPart_dim,h.x_dyad,← width,
    (h.formula.five_width h.length h.x_dyad h.x_five).1]

theorem different_columns (p : AtVertex a b c X B C k) (q : AtVertex a b c Y B A l) :
    cPart C ≠ cPart A := by
  intro he
  have ht := Residual.col_cap h.formula.cycle h.length ((cPart_dim _).trans p.rank)
    (show hull b (seen c C ∪ seen c A) ≤ byCols (cPart C) by
      rw [hull_union_eq,h.col_hit p,h.reverse.col_hit q,he,sup_idem])
  have hh := Set.eq_of_subset_of_ncard_le (Set.subset_union_left (s := seen c C) (t := seen c A))
    (ht.trans p.node.size.ge)
  exact Set.disjoint_left.mp (h.off p) (hh.ge (Or.inr q.east)) q.west

theorem not_both (p : AtVertex a b c X B C k) (q : AtVertex a b c Y B A l)
    (hm : AtTint a c X C k) (hn : AtTint a c Y A l) : False := by
  have hr : b j ∈ byRows ((rPart X ⊔ rPart Y)) := AtVertex.right_inter p.rank q.rank (h.different_columns p q)
    ((h.marked_span p hm |>.trans (sup_le_sup_right (rows_sub le_sup_left) _)) (mem_hull _ h.in_x))
    ((h.reverse.marked_span q hn |>.trans (sup_le_sup_right (rows_sub le_sup_right) _)) (mem_hull _ h.swap.in_x))
  have he : hull b ((s \ (u \ g))) ≤ byRows ((rPart X ⊔ rPart Y)) := by
    rw [← h.cover,hull_union_eq,h.joint_basis (h.reverse.outside_joint q hn),
      h.reverse.joint_basis (h.outside_joint p hm)]
    have hh := (span_singleton_le_iff_mem _ _).mpr hr
    exact sup_le (sup_le (rows_sub le_sup_left) hh) (sup_le (rows_sub le_sup_right) hh)
  have := h.caps.physical h.formula.cycle (by have := normal_dim ((rPart X ⊔ rPart Y));have := h.z_dim;omega) he
  have := h.nine;omega

end AtSecond

namespace AtSides

variable (h : AtSides a b c Z₀ i P s u T g X Y j)
include h

theorem two_more (hk : k ∈ ((((seen a Y) \ {j}) \ active a (byCols (cPart X))))) :
    ∃ B ∈ (perp (hull b (u \ g))), B.rank = 1 ∧ k ∉ seen b B ∧
    ∃ C ∈ (perp (hull b (u \ g))), C.rank = 1 ∧ k ∉ seen b C ∧ Apart F₃ B C := by
  obtain ⟨l,hl⟩ := Set.nonempty_of_ncard_ne_zero (show (((((seen a Y) \ {j}) \ active a (byCols (cPart X)))) \ {k}).ncard ≠ 0 by
    rw [Set.ncard_sdiff_singleton_of_mem hk];have := h.pure_count;omega)
  obtain ⟨B,hB,hr,he⟩ := h.single hl.1
  have hh : k ∉ seen b B := fun hp => hl.2 (show l = k from (show k = l from he.le ⟨hk.1,hp⟩).symm)
  obtain ⟨C,hC,hc,hc'⟩ := AtRead.proper (show readWidth b (perp (hull b (u \ g))) {l,k} < finrank F₃ (perp (hull b (u \ g))) by
    have := read_le b (perp (hull b (u \ g))) {l,k}
    rw [Set.ncard_pair (show l ≠ k from hl.2)] at this;rw [h.three];omega)
  have hc₀ : k ∉ seen b C := fun hp => hp (mem_perp_hull.mp hc' _ (by simp))
  have hc₁ : l ∉ seen b C := fun hp => hp (mem_perp_hull.mp hc' _ (by simp))
  refine ⟨B,hB,hr,hh,C,hC,?_,hc₀,Apart.symm ⟨hc,fun hp => hc₁
    (High.seen_le_span b hp (he.ge rfl).2)⟩⟩
  apply (h.one_body hC hc (Set.Subset.refl _) ?_).1
  by_cases hm : 2 ≤ ((((seen a Y) \ {j}) ∩ active a (byCols (cPart X)))).ncard
  · have heq : ((((seen a Y) \ {j}) \ active a (byCols (cPart X)))) = {l,k} := by
      exact (Set.eq_of_subset_of_ncard_le (Set.insert_subset hl.1 (Set.singleton_subset_iff.mpr hk))
        (by rw [Set.ncard_pair (show l ≠ k from hl.2)];have := h.cards;omega)).symm
    exact (read_mono c (perp (hull c (seen a X))) (show ((((seen a Y) \ {j}) ∩ seen b C)) ⊆ ((((seen a Y) \ {j}) ∩ active a (byCols (cPart X)))) from fun _ hp =>
      ⟨hp.1,by_contra fun ht => hp.2 (mem_perp_hull.mp hc' _ (heq.le ⟨hp.1,ht⟩))⟩)).trans h.mixed.1.le
  have hu : ((((seen a Y) \ {j}) ∩ seen b C)) ⊆ (((((seen a Y) \ {j}) \ active a (byCols (cPart X)))) \ {k}) \ {l} := by
    rintro m ⟨hm',ht⟩
    refine ⟨⟨⟨hm',fun hx => ?_⟩,fun he => hc₀ ((show m = k from he) ▸ ht)⟩,
      fun he => hc₁ ((show m = l from he) ▸ ht)⟩
    exact (read_zero b (perp (hull b (u \ g))) ((((seen a Y) \ {j}) ∩ active a (byCols (cPart X))))).mp (by have := h.mixed;omega) ⟨hm',hx⟩ (seen_active b hC ht)
  refine (read_le _ _ _).trans ((Set.ncard_mono hu).trans ?_)
  rw [Set.ncard_sdiff_singleton_of_mem hl,Set.ncard_sdiff_singleton_of_mem hk]
  have := h.cards;have := h.mixed;omega

end AtSides

namespace AtSecond

variable (h : AtSecond a b c Z₀ i P s u T g X Y j B)
include h

theorem pure (p : AtVertex a b c X B C k) : k ∈ ((((seen a X) \ {j}) \ active a (byCols (cPart Y)))) := by
  refine ⟨⟨p.west,fun he => h.away_j ((show k = j from he) ▸ p.mid)⟩,?_⟩
  have hh : ((byCols (cPart Y))) ≤ perp (hull a (seen c C)) := by
    rw [h.formula.cycle.cycle.right_at_min (by rw [p.rank,p.weight]),perp_rows]
    exact cols_sub (cPart_le.mpr (h.disjoint_col p))
  exact fun hp => perp_scope _ _ (active_mono a hh hp) p.east

theorem parallel (p : AtVertex a b c X B C k) (hA : A ∈ (perp (hull b (u \ g)))) (hr : A.rank = 1)
    (hk : k ∈ seen b A) : seen b B ⊆ seen b A := by
  have he := h.swap.common (h.pure p) h.member p.mid h.atom.rank_y hA hk hr
  apply High.seen_le_span
  have ht := h.line_dim ((cPart_dim _).trans hr)
  have heq : F₃ ∙ A = (perp (hull b (u \ g))) ⊓ byCols (cPart A) :=
    eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr ⟨hA,columns _⟩) (by
      rw [finrank_span_singleton (show A ≠ 0 from fun ht => hk (by rw [ht,mul_zero,trace_zero]))]
      exact ht)
  rw [heq,← he];exact ⟨h.member,columns _⟩

theorem avoids (p : AtVertex a b c X B C k) (hp : ¬ AtTint a c X C k) (hA : A ∈ (perp (hull b (u \ g))))
    (hk : k ∉ seen b A) : A ∈ perp (byCols (cPart C)) := by
  rw [← h.col_hit p]
  refine mem_perp_hull.mpr fun m hm => by_contra fun ht => ?_
  have hi : m ∈ s := by
    by_contra hd
    have hh := p.node.unique h.formula.cycle.cycle h.caps h.origin hm hd
    exact hh.le p.east (h.x_inside p.west).1
  have hx := (h.cover.ge ⟨hi,AtSides.confined_here hA ht⟩).resolve_right (Set.disjoint_left.mp (h.off p) hm)
  exact hp ⟨m,hx,hm,fun he => hk (he ▸ ht)⟩

theorem one_mark (p : AtVertex a b c X B C k) (q : AtVertex a b c Y B A l)
    (hp : ¬ AtTint a c X C k) : AtTint a c Y A l := by
  by_contra hq
  obtain ⟨Q,hQ,hsub⟩ := AtCaps.in_plane (show finrank F₃ (cPart C ⊔ cPart A : Lines F₃) ≤ 2 by
    have hh := finrank_sup_add_finrank_inf_eq (cPart C) (cPart A)
    rw [cPart_dim,cPart_dim,p.rank,q.rank] at hh;exact le_trans (Nat.le_add_right _ _) hh.le)
  have he := AtCaps.columns_join hQ p.rank q.rank (h.different_columns p q)
    (cPart_le.mp (le_sup_left.trans hsub)) (cPart_le.mp (le_sup_right.trans hsub))
  have hl (U : M F₃) (hU : U ∈ (perp (hull b (u \ g)))) (hu : U.rank = 1) (hk : k ∉ seen b U) :
      U ∈ byRows (normal Q) := by
    have hx := h.avoids p hp hU hk
    have hy := h.reverse.avoids q hq hU (fun hv => hk (h.reverse.parallel q hU hu hv p.mid))
    rw [← perp_cols,← he]
    refine mem_perp.mpr fun V hV => ?_
    obtain ⟨D,hD,E,hE,rfl⟩ := Submodule.mem_sup.mp hV
    rw [mul_add,trace_add,mem_perp.mp hx _ hD,mem_perp.mp hy _ hE,add_zero]
  obtain ⟨U,hU,hu,hk,V,hV,hv,hk',hap⟩ := h.swap.two_more (h.pure p)
  have hb : B ∉ F₃ ∙ U ⊔ F₃ ∙ V := by
    intro ht
    have hm := seen_active b ht p.mid
    rw [← hap.seen_union hap.dim (mem_sup_left (mem_span_singleton_self _))
      (mem_sup_right (mem_span_singleton_self _))] at hm
    exact hm.elim hk hk'
  have heq : F₃ ∙ U ⊔ F₃ ∙ V ⊔ F₃ ∙ B = (perp (hull b (u \ g))) :=
    eq_of_le_of_finrank_eq (sup_le (sup_le ((span_singleton_le_iff_mem _ _).mpr hU)
      ((span_singleton_le_iff_mem _ _).mpr hV)) ((span_singleton_le_iff_mem _ _).mpr h.member))
      (by rw [dim_extend hb,hap.dim,h.three])
  have ht : (perp (hull b (u \ g))) ≤ byRows (normal Q ⊔ rPart B) := by
    rw [← heq]
    exact sup_le ((sup_le ((span_singleton_le_iff_mem _ _).mpr (hl U hU hu hk))
      ((span_singleton_le_iff_mem _ _).mpr (hl V hV hv hk'))).trans (rows_sub le_sup_left))
      (((span_singleton_le_iff_mem _ _).mpr (row_space _)).trans (rows_sub le_sup_right))
  have hh := finrank_sup_add_finrank_inf_eq (normal Q) (rPart B)
  rw [normal_line hQ,h.line_b] at hh
  have := h.long.trans (finrank_mono (right_min.mpr ht)); have hh₀ := this.trans ((Nat.le_add_right _ _).trans hh.le);exact absurd hh₀ (by decide)

end AtSecond

end

open Hyper High FiveOuter

variable {Z₀ : M F₃} {d e f g : Set I} {A B C : M F₃} {W : Family F₃}

namespace AtSecond

variable (h : AtSecond a b c Z₀ i P s u T g X Y j B)
include h

theorem touch_a (hd : Ds.Node a d) : Ds.Touch ((sᶜ)) d := by
  obtain ⟨A,hr,hw,rfl⟩ := hd
  by_contra hn
  have ha : A ∈ (byCols P) := by
    rw [← perp_perp (byCols P),← h.inner]
    exact mem_perp_hull.mpr fun l hl => by_contra fun hp => hn ⟨_,hl,hp⟩
  have := h.heavy A ha (by intro ht;rw [ht,rank_zero] at hr;omega)
  omega

theorem new_frame (hC : C.rank = 1) (hw : wt c C = 3)
    (hk : k ∈ seen c C) (hb : k ∈ seen b B) : ∃ Q t d, AtFrame a b c C k Q t d := by
  refine AtFrame.of_meet h.caps h.length h.formula hC hw hk ?_ ?_
  · intro U hu hu'
    have hd : Ds.Node a (seen a U) := ⟨U,hu,hu',rfl⟩
    have hc : Ds.Cover I := Ds.triple.cover h.caps h.length
    have ht := hc.all_left h.formula.cycle.cycle h.caps h.origin hd (show Ds.Node c (seen c C) from
      ⟨C,hC,hw,rfl⟩) (h.touch_a hd)
    exact Set.not_disjoint_iff_nonempty_inter.mpr (Ds.Touch.symm ht)
  intro U hu hu'
  have ht : AtStar a b c Z₀ i P s u U := ⟨h.toAtFrame,hu,hu'⟩
  exact (h.pivot.unique h.formula.cycle h.caps ⟨U,hu,hu',rfl⟩ h.atom.hits ht.hits).le hb

end AtSecond

theorem AtFrame.five_here (h : AtFrame a b c Z₀ i P s u)
    (hx : X ∈ (byCols P)) (hr : X.rank = 1) (hw : wt a X = 5) :
    ∃ T g, AtDouble a b c Z₀ i P s u T g ∧ X ∈ ((omitOn a (byCols P) (u \ g))) := by
  obtain ⟨T,ht⟩ := h.pencil
  have hh : (byCols (cPart X)) ≤ hull c ((seen a X)) ⊓ perp T := by
    refine le_inf (h.formula.gives (Set.Subset.refl _)).left_space ?_
    have he : T ≤ perp (byCols P) := by rw [perp_cols];exact ht.pencil
    exact (cols_sub (cPart_le.mpr hx)).trans ((perp_perp _).ge.trans (perp_anti he))
  have hd := finrank_mono hh
  rw [cols_dim,cPart_dim,hr] at hd
  have he := Splice.read_defect c T ((seen a X))
  rw [(h.formula.five_width h.length hr hw).2] at he
  obtain ⟨C,hC,hc,hc'⟩ := AtRead.proper (show readWidth c T ((seen a X)) < finrank F₃ T by rw [ht.two];omega)
  let d := u \ seen (maskList c s) C
  have hg : AtGroup a b c Z₀ i P s u T d := ⟨ht,C,hC,hc,rfl⟩
  have hs : ((seen a X)) ⊆ s \ (u \ d) := by
    rintro l hl
    exact ⟨h.outer.le (seen_active a hx hl),fun hp =>
      hp.2 ⟨hp.1,fun hv => (mask_seen _ _ _).le hv |>.2 <| mem_perp_hull.mp hc' l hl⟩⟩
  exact ⟨_,_,⟨hg,hg.private_five hx hw hs⟩,hx,mem_perp_hull.mpr
    fun _ hl => by_contra fun hp => (hs hp).2 hl⟩

theorem AtSides.replace (h : AtSides a b c Z₀ i P s u T g X Y j)
    (hz : Z ∈ ((omitOn a (byCols P) (u \ g)))) (hr : Z.rank = 1) (hw : wt a Z = 5) (hs : seen a Z = ((seen a X))) :
    AtSides a b c Z₀ i P s u T g Z Y j := by
  have ha : Apart F₃ Z Y := by
    refine ⟨by intro he;rw [he,rank_zero] at hr;omega,fun ht => ?_⟩
    have hh := High.seen_le_span a ht
    rw [hs] at hh
    have := h.cover
    rw [Set.union_eq_self_of_subset_right hh] at this
    have := (Set.ncard_mono this.ge).trans (show (seen a X).ncard ≤ 5 from h.x_five.le);have := h.nine;omega
  exact ⟨h.toAtDouble,hz,h.y_here,hr,h.y_dyad,ha,hw,h.y_five,by rw [hs,h.inter]⟩

theorem AtDouble.start (h : AtDouble a b c Z₀ i P s u T g)
    (hx : X ∈ ((omitOn a (byCols P) (u \ g)))) (hr : X.rank = 1) (hw : wt a X = 5) :
    ∃ Y j, AtSides a b c Z₀ i P s u T g X Y j := by
  obtain ⟨U,V,k,hk⟩ := h.sides
  by_cases hu : seen a X = seen a U
  · exact ⟨_,_,hk.replace hx hr hw hu⟩
  by_cases hv : seen a X = seen a V
  · exact ⟨_,_,hk.swap.replace hx hr hw hv⟩
  have hn : X ≠ 0 := by intro he;rw [he,rank_zero] at hr;omega
  have ha (A : M F₃) (hA : wt a A = 5) (hne : seen a X ≠ seen a A) : Apart F₃ X A :=
    ⟨hn,fun hp => hne (Set.eq_of_subset_of_ncard_le (High.seen_le_span a hp) (hw.trans hA.symm).le).symm⟩
  have he := h.caps.three_fives h.formula h.length hr hk.x_dyad hk.y_dyad hw hk.x_five hk.y_five
    (ha U hk.x_five hu) (ha V hk.y_five hv) hk.apart
  rw [Set.union_assoc,hk.cover,Set.union_eq_self_of_subset_left
    ((seen_active a hx).trans h.used_double.le),h.nine] at he
  omega

theorem AtSecond.turn_five (h : AtSecond a b c Z₀ i P s u T g X Y j B)
    (p : AtVertex a b c X B C k) :
    ∃ Q t d W e A l, AtSecond a b c C k Q t d W e Y A l B := by
  obtain ⟨Q,t,d,hF⟩ := h.new_frame p.rank p.weight p.east p.mid
  have hy : Y ∈ byCols Q := by
    have hh := h.disjoint_col p
    rwa [← hF.normal_eq,normal_normal] at hh
  obtain ⟨W,e,he,he'⟩ := hF.five_here hy h.y_dyad h.y_five
  obtain ⟨A,l,hl⟩ := he.start he' h.y_dyad h.y_five
  exact ⟨_,_,_,_,_,_,_,hl,hF,h.atom.rank_y,h.atom.weight_y⟩

namespace AtSecond

variable (h : AtSecond a b c Z₀ i P s u T g X Y j B)
include h

theorem hit_or (hk : k ∈ seen b B) (hi : k ≠ i) (hx : k ∉ ((seen a X))) : k ∈ ((seen a Y)) := by
  have hs : k ∈ s := by_contra fun hp => hi (h.atom.single.le ⟨hk,hp⟩)
  exact (h.cover.ge ⟨hs,AtSides.confined_here h.member hk⟩).resolve_left hx

theorem again (p : AtVertex a b c X B C k) (q : AtVertex a b c Y B A l) :
    ∃ Q t d W e U m, AtSecond a b c C k Q t d W e Y U m B ∧
      AtVertex a b c U B Z₀ i ∧ U ∈ byCols (normal (rPart A)) := by
  obtain ⟨Q,t,d,W,e,U,m,hh⟩ := h.turn_five p
  have hi := hh.hit_or h.atom.hits (fun he => h.pin (he.symm ▸ (h.x_inside p.west).1))
    (fun hs => h.pin (h.swap.x_inside hs).1)
  exact ⟨Q,t,d,W,e,U,m,hh,⟨hi,h.atom.hits,h.seen_eq.ge h.pin,h.rank,h.weight⟩,hh.disjoint_col q⟩

theorem agree (p : AtVertex a b c X B C k) (q : AtVertex a b c Y B A l)
    {U V : M F₃} (hr : U.rank = 1) (hs : V.rank = 1) (hu : wt a U = 5) (hv : wt a V = 5)
    (hu₁ : U ∈ byCols (normal (rPart C))) (hu₂ : U ∈ byCols (normal (rPart A)))
    (hv₁ : V ∈ byCols (normal (rPart C))) (hv₂ : V ∈ byCols (normal (rPart A))) :
    seen a U = seen a V := by
  by_contra hne
  have ha : Apart F₃ U V := ⟨by intro he;rw [he,rank_zero] at hr;omega,
    fun hp => hne (Set.eq_of_subset_of_ncard_le (High.seen_le_span a hp) (hu.trans hv.symm).le).symm⟩
  have he := AtCaps.columns_join (plane_normal ((rPart_dim _).trans p.rank)) hr hs
    (h.caps.no_match h.formula h.length hr hs hu hv ha) hu₁ hv₁
  have ht := h.disjoint_col p
  rw [← he] at ht
  have hh : Y ∈ byCols (normal (rPart A)) :=
    (sup_le (cols_sub (cPart_le.mpr hu₂)) (cols_sub (cPart_le.mpr hv₂))) ht
  rw [← perp_rows,← h.formula.cycle.cycle.right_at_min (X := A) (by rw [q.rank,q.weight])] at hh
  exact q.west (mem_perp_hull.mp hh _ q.east)

theorem opposite_tint (p : AtVertex a b c X B C k) (q : AtVertex a b c Y B A l) :
    AtTint a c X C k ↔ ¬ AtTint a c Y A l :=
  ⟨h.not_both p q,h.reverse.one_mark q p⟩

theorem no_triangle (p : AtVertex a b c X B C k) (q : AtVertex a b c Y B A l) : False := by
  obtain ⟨Q,t,d,W,e,U,m,hh,p',hu⟩ := h.again p q
  obtain ⟨R,v,f,S,w,V,n,hh',q',hv⟩ := h.reverse.again q p
  have he := h.agree p q hh.y_dyad hh'.y_dyad hh.y_five hh'.y_five
    (by rw [← hh.normal_eq,normal_normal];exact hh.y_here.1) hu hv
    (by rw [← hh'.normal_eq,normal_normal];exact hh'.y_here.1)
  have heq : AtTint a c U Z₀ i ↔ AtTint a c V Z₀ i := by unfold AtTint;rw [he]
  have := h.opposite_tint p q
  have := hh.opposite_tint q p'
  have := hh'.opposite_tint p q'
  tauto

theorem meet_all (hd : Ds.Node a d) : Ds.Touch (seen b B) d := by
  by_contra hn
  have he : Disjoint (seen b B) d := not_not.mp (mt Set.not_disjoint_iff_nonempty_inter.mp hn)
  have hc : Ds.Cover I := Ds.triple.cover h.caps h.length
  obtain ⟨k,hk,hk'⟩ := h.seen_on_x
  obtain ⟨l,hl,hl'⟩ := h.reverse.seen_on_x
  obtain ⟨_,⟨C,hr,hw,rfl⟩,hp,_⟩ := hc h.formula.cycle h.pivot hd he hk'
  obtain ⟨_,⟨A,hs,hu,rfl⟩,hq,_⟩ := hc h.formula.cycle h.pivot hd he hl'
  exact h.no_triangle (show AtVertex a b c X B C k from ⟨hk,hk',hp,hr,hw⟩)
    (show AtVertex a b c Y B A l from ⟨hl,hl',hq,hs,hu⟩)

theorem frame_b : ∃ Q t d, AtFrame c a b B i Q t d := by
  have hc : Ds.Cover I := Ds.triple.cover h.caps h.length
  refine AtFrame.of_meet h.caps h.length h.formula.cycle.cycle h.atom.rank_y h.atom.weight_y h.atom.hits ?_ ?_
  · intro U hu hu'
    exact Set.not_disjoint_iff_nonempty_inter.mpr (Ds.Touch.symm
      (hc.all_right h.formula h.caps h.origin h.pivot ⟨U,hu,hu',rfl⟩ ⟨i,h.atom.hits,h.pin⟩))
  intro V hv hv'
  have hd : Ds.Node a (seen a V) := ⟨V,hv,hv',rfl⟩
  exact h.pivot.closure h.formula.cycle h.origin hd h.atom.hits h.pin (h.meet_all hd) (h.touch_a hd)

theorem at_b : ∃ Q t d W e, AtDouble c a b B i Q t d W e ∧ d \ e = ((((u \ g) ∪ ((sᶜ) \ {i})) ∩ active b ((byRows (rPart B)) ⊓ perp (hull b ((s \ (u \ g)) \ seen b B))))) := by
  obtain ⟨Q,t,d,hF⟩ := h.frame_b
  obtain ⟨W,hW⟩ := hF.pencil
  have hw : W ≤ ((byRows (rPart B))) := by rw [← hF.normal_eq];exact hW.pencil
  have hh := read_subspace b (((s \ (u \ g)) \ seen b B)) hw
  obtain ⟨C,hC,hc,hc'⟩ := AtRead.proper (show readWidth b W (((s \ (u \ g)) \ seen b B)) < finrank F₃ W by
    rw [hW.two];have := h.nonzero;omega)
  have he : finrank F₃ ((((byRows (rPart B)) ⊓ perp (hull b ((s \ (u \ g)) \ seen b B))) : Family F₃)) = 2 := by
    have hh := read_sum b ((byRows (rPart B))) (((s \ (u \ g)) \ seen b B))
    rw [rows_dim,h.line_b,h.nonzero] at hh
    exact Nat.add_left_cancel (show 1 + finrank F₃ ((((byRows (rPart B)) ⊓ perp (hull b ((s \ (u \ g)) \ seen b B))) : Family F₃)) = 1 + 2 from hh)
  have ha : Apart F₃ C B :=
    ⟨hc,fun ht => hW.away (((span_singleton_le_iff_mem _ _).mpr hC) ht)⟩
  have ht := ha.seen_union he ⟨hw hC,hc'⟩ includes b
  have hs : seen (maskList b t) C = ((((u \ g) ∪ ((sᶜ) \ {i})) ∩ active b ((byRows (rPart B)) ⊓ perp (hull b ((s \ (u \ g)) \ seen b B))))) := by
    rw [mask_seen]
    refine Set.Subset.antisymm ?_ ?_
    · rintro l ⟨hl,hl'⟩
      have hp := ht.le (Or.inl hl')
      exact ⟨(h.active_l hp).resolve_right (fun hs => hF.seen_eq.le hs hl),hp⟩
    rintro l ⟨hl,hl'⟩
    have hn := Set.disjoint_left.mp h.clear_set hl
    exact ⟨by_contra (fun he => hn (hF.seen_eq.ge he)),(ht.ge hl').resolve_right hn⟩
  have he' : d \ (d \ seen (maskList b t) C) = ((((u \ g) ∪ ((sᶜ) \ {i})) ∩ active b ((byRows (rPart B)) ⊓ perp (hull b ((s \ (u \ g)) \ seen b B))))) :=
    (Set.sdiff_sdiff_cancel_left ((seen_active _ hC).trans hW.union.le)).trans hs
  refine ⟨_,_,_,_,_,⟨⟨hW,C,hC,hc,rfl⟩,?_⟩,he'⟩
  rw [he',← normal_normal Q,hF.normal_eq,← perp_rows]
  have := h.projected;have := h.two_c;omega

theorem rotated : ∃ Q t d W e U V k A, AtSecond c a b B i Q t d W e U V k A ∧ d \ e = ((((u \ g) ∪ ((sᶜ) \ {i})) ∩ active b ((byRows (rPart B)) ⊓ perp (hull b ((s \ (u \ g)) \ seen b B))))) := by
  obtain ⟨Q,t,d,W,e,he,he'⟩ := h.at_b
  obtain ⟨U,V,k,hk⟩ := he.sides
  obtain ⟨A,hA⟩ := hk.second
  exact ⟨_,_,_,_,_,_,_,_,_,hA,he'⟩

theorem pure_pin (hx : k ∈ ((seen a X))) (hk : k ∈ seen b B) : k ∈ ((((seen a X) \ {j}) \ active a (byCols (cPart Y)))) := by
  have he : k ∈ (((seen a X) \ {j})) := ⟨hx,fun he => h.away_j ((show k = j from he) ▸ hk)⟩
  refine ⟨he,?_⟩
  rintro ⟨A,hA,ha⟩
  obtain ⟨Z,hZ,hz⟩ := h.swap.c_full he
  have hh := h.formula A B Z
  rw [mem_perp'.mp (perp_anti (h.formula.gives (Set.Subset.refl _)).left_space hZ) _
    (cols_sends le_rfl hA B),Finset.sum_eq_single k] at hh
  · exact mul_ne_zero (mul_ne_zero ha hk) hz hh.symm
  · intro l _ hl
    by_contra hn
    obtain ⟨hh,hz⟩ := mul_ne_zero_iff.mp hn
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hh
    have hu := h.cover.ge (h.on_z (h.swap.x_col hA) h.member ⟨ha,hb⟩)
    exact hl (h.unique_hit (hu.resolve_right (fun hs => hz (mem_perp_hull.mp hZ _ hs))) hb hx hk)
  simp

theorem hits_pin (hx : k ∈ ((seen a X))) (hk : k ∈ seen b B) (hA : A ∈ (perp (hull b (u \ g)))) (hr : A.rank = 1)
    (ha : k ∈ seen b A) : i ∈ seen b A := by
  have he := h.swap.common (h.pure_pin hx hk) h.member hk h.atom.rank_y hA ha hr
  have ht := h.line_dim ((cPart_dim _).trans hr)
  have heq : F₃ ∙ A = (perp (hull b (u \ g))) ⊓ byCols (cPart A) :=
    eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr ⟨hA,columns _⟩) (by
      rw [finrank_span_singleton (show A ≠ 0 from fun ht => ha (by rw [ht,mul_zero,trace_zero]))]
      exact ht)
  exact High.seen_le_span b (show B ∈ F₃ ∙ A by rw [heq,← he];exact ⟨h.member,columns _⟩) h.atom.hits

theorem different_atom (hA : A ∈ (perp (hull b (u \ g)))) (hr : A.rank = 1) (hi : i ∉ seen b A) :
    Disjoint (seen b A) (seen b B) := by
  refine Set.disjoint_left.mpr fun k ha hk => ?_
  have he : k ≠ i := fun hp => hi (hp ▸ ha)
  by_cases hx : k ∈ ((seen a X))
  · exact hi (h.hits_pin hx hk hA hr ha)
  exact hi (h.reverse.hits_pin (h.hit_or hk he hx) hk hA hr ha)

end AtSecond

namespace AtSides

variable (h : AtSides a b c Z₀ i P s u T g X Y j)
include h

omit h in
theorem split_seen (hC : C ∈ (perp (hull b (u \ g)))) : wt b C = ((((sᶜ) ∩ seen b C))).ncard + (((s \ (u \ g)) ∩ seen b C)).ncard := by
  have he : seen b C = ((((sᶜ) ∩ seen b C))) ∪ (((s \ (u \ g)) ∩ seen b C)) := by
    refine Set.Subset.antisymm ?_ (Set.union_subset Set.inter_subset_right Set.inter_subset_right)
    intro l hl
    by_cases hn : l ∈ s
    · exact Or.inr ⟨⟨hn,confined_here hC hl⟩,hl⟩
    exact Or.inl ⟨hn,hl⟩
  have hd : Disjoint ((((sᶜ) ∩ seen b C))) (((s \ (u \ g)) ∩ seen b C)) := Set.disjoint_left.mpr fun _ hl hl' => hl.1 hl'.1.1
  exact (congrArg (fun t : Set I => t.ncard) he).trans (Set.ncard_union_eq hd)

theorem side_sizes (hC : C ∈ (perp (hull b (u \ g)))) (hw : wt b C = 5) (hd : ((((sᶜ) ∩ seen b C))).ncard = 1) :
    (j ∈ seen b C → ((((seen a X) \ {j}) ∩ seen b C)).ncard + ((((seen a Y) \ {j}) ∩ seen b C)).ncard = 3) ∧ (j ∉ seen b C → ((((seen a X) \ {j}) ∩ seen b C)).ncard + ((((seen a Y) \ {j}) ∩ seen b C)).ncard = 4) := by
  have he : ((((seen a X) \ {j}) ∩ seen b C)) ∪ ((((seen a Y) \ {j}) ∩ seen b C)) = (((s \ (u \ g)) ∩ seen b C)) \ {j} := by rw [← h.cover];grind
  have hh := Set.ncard_union_eq (show Disjoint ((((seen a X) \ {j}) ∩ seen b C)) ((((seen a Y) \ {j}) ∩ seen b C)) from
    Set.disjoint_left.mpr fun _ hl hl' => Set.disjoint_left.mp h.x_only hl.1 hl'.1.1)
  rw [he] at hh
  have := split_seen (s := s) hC
  constructor
  · intro hj
    rw [Set.ncard_sdiff_singleton_of_mem (show j ∈ (((s \ (u \ g)) ∩ seen b C)) from ⟨h.x_inside h.in_x,hj⟩)] at hh;omega
  intro hj
  rw [Set.sdiff_singleton_eq_self (show j ∉ (((s \ (u \ g)) ∩ seen b C)) from fun hn => hj hn.2)] at hh;omega

theorem cannot_share_pair (hC : C ∈ (perp (hull b (u \ g)))) (hc : C.rank = 1)
    (hA : A ∈ (perp (hull b (u \ g)))) (ha : A.rank = 1) (hi : (seen b C ∩ seen b A).ncard ≤ 1)
    (hd : 2 ≤ ((((seen a Y) \ {j}) ∩ seen b C)).ncard) : ((((seen a Y) \ {j}) ∩ seen b A)).ncard ≤ 1 := by
  by_contra! hlarge
  have ht := Set.eq_of_subset_of_ncard_le ((h.side_count hC hc).2 hd) (h.mixed.2.2.2.trans hd)
  have hu := (h.side_count hA ha).2 hlarge
  have := (Set.ncard_mono (show ((((seen a Y) \ {j}) ∩ seen b A)) ⊆ seen b C ∩ seen b A from fun _ hp =>
    ⟨(ht.ge (hu hp)).2,hp.2⟩)).trans hi
  omega

theorem center_required (hC : C ∈ (perp (hull b (u \ g)))) (hc : C.rank = 1) (hw : wt b C = 5) (hd : ((((sᶜ) ∩ seen b C))).ncard = 1)
    (hA : A ∈ (perp (hull b (u \ g)))) (ha : A.rank = 1) (hw' : wt b A = 5) (hd' : ((((sᶜ) ∩ seen b A))).ncard = 1)
    (hi : (seen b C ∩ seen b A).ncard ≤ 1) : j ∈ seen b C := by
  by_contra hn
  have hh := (h.side_sizes hC hw hd).2 hn
  have := h.side_count hC hc;have := h.swap.side_count hC hc
  have := h.cannot_share_pair hC hc hA ha hi (by omega)
  have := h.swap.cannot_share_pair hC hc hA ha hi (by omega)
  have := h.bound_seen hA;omega

end AtSides

namespace AtSecond

variable (h : AtSecond a b c Z₀ i P s u T g X Y j B)
include h

theorem x_core : (((seen a X) \ seen b B)).ncard = 4 := by
  have hh := Set.ncard_sdiff_add_ncard_of_subset (show ((seen a X)) ∩ seen b B ⊆ ((seen a X)) from Set.inter_subset_left)
  rw [Set.inter_comm,Set.sdiff_inter_self_eq_sdiff,Set.inter_comm,h.x_only_one] at hh
  have := h.x_five;unfold wt at *;omega

theorem on_turn (h' : AtSecond c a b B i Q t d W e A C k Z) (he : d \ e = ((((u \ g) ∪ ((sᶜ) \ {i})) ∩ active b ((byRows (rPart B)) ⊓ perp (hull b ((s \ (u \ g)) \ seen b B)))))) :
    X ∈ perp (hull a (d \ e)) ∧ (tᶜ ∩ seen a X).ncard = 1 ∧
    (((seen a X) \ seen b B)) ⊆ ((t \ (d \ e)) \ seen a Z) := by
  have hx : X ∈ perp (hull a (d \ e)) := by
    rw [he];refine mem_perp_hull.mpr fun l hl => by_contra fun hp => ?_
    have hh := h.x_inside hp
    exact hl.1.elim hh.2 (fun hn => hn.1 hh.1)
  have hi : i ∉ ((seen a X)) := fun ht => h.pin (h.x_inside ht).1
  have hd := h'.different_atom hx h.x_dyad hi
  refine ⟨hx,by rw [← h'.seen_eq,Set.inter_comm];exact h.x_only_one,?_⟩
  rintro l ⟨hl,hl'⟩
  exact ⟨⟨by_contra (fun hp => hl' (h'.seen_eq.ge hp)),AtSides.confined_here hx hl⟩,
    Set.disjoint_left.mp hd hl⟩

theorem center_turn (h' : AtSecond c a b B i Q t d W e A C k Z) (he : d \ e = ((((u \ g) ∪ ((sᶜ) \ {i})) ∩ active b ((byRows (rPart B)) ⊓ perp (hull b ((s \ (u \ g)) \ seen b B)))))) :
    k ∈ ((seen a X)) := by
  obtain ⟨hx,hd,_⟩ := h.on_turn h' he
  obtain ⟨hy,hf,_⟩ := h.reverse.on_turn h' he
  exact h'.center_required hx h.x_dyad h.x_five hd hy h.y_dyad h.y_five hf
    (by rw [h.inter,Set.ncard_singleton])

theorem aligned : ∃ Q t d W e A C Z, AtSecond c a b B i Q t d W e A C j Z ∧
    ((t \ (d \ e)) \ seen a Z) = (((s \ (u \ g)) \ seen b B)) := by
  obtain ⟨Q,t,d,W,e,A,C,k,Z,h',he⟩ := h.rotated
  have heq : k = j := h.inter.le ⟨h.center_turn h' he,h.reverse.center_turn h' he⟩
  subst k
  refine ⟨_,_,_,_,_,_,_,_,h',Eq.symm (Set.eq_of_subset_of_ncard_le ?_ (h'.seven.trans h.seven.symm).le)⟩
  rw [← h.combined]
  exact Set.union_subset (h.on_turn h' he).2.2 (h.reverse.on_turn h' he).2.2

end AtSecond

def AtRound (a b c : I → M F₃) (X Y B C : M F₃) (i j : I) (t : Set I) :=
  ∃ P s u T g, AtSecond a b c C i P s u T g X Y j B ∧ ((s \ (u \ g)) \ seen b B) = t

/-- All three private pencils, aligned at the common position j on the same seven positions. -/
structure AtOrbit (a b c : I → M F₃) (X Y U V J N A B C : M F₃) (i j : I) (t : Set I) : Prop where
  west : AtRound a b c X Y B C i j t
  middle : AtRound b c a U V C A i j t
  east : AtRound c a b J N A B i j t

section

variable {U V J N : M F₃}

theorem AtSecond.orbit (h : AtSecond a b c Z₀ i P s u T g X Y j B) :
    ∃ U V J N A, AtOrbit a b c X Y U V J N A B Z₀ i j (((s \ (u \ g)) \ seen b B)) := by
  obtain ⟨Q,d,e,W,f,J,N,A,h₁,hf⟩ := h.aligned
  obtain ⟨R,v,w,S,H,U,V,C,h₂,hh⟩ := h₁.aligned
  have hc : seen c C = seen c Z₀ := h₂.pivot.unique h.formula.cycle.cycle h.caps
    ⟨Z₀,h.rank,h.weight,rfl⟩ h₂.atom.hits (h.seen_eq.ge h.pin)
  rw [hc,hf] at hh
  exact ⟨_,_,_,_,_,⟨P,s,u,T,g,h,rfl⟩,⟨R,v,w,S,H,⟨h₂.toAtSides,h₂.toAtFrame,h.rank,h.weight⟩,hh⟩,
    ⟨Q,d,e,W,f,h₁,hf⟩⟩

namespace AtOrbit

variable (h : AtOrbit a b c X Y U V J N A B C i j t)
include h

theorem cycle : AtOrbit b c a U V J N X Y B C A i j t := ⟨h.middle,h.east,h.west⟩

theorem swap : AtOrbit a b c Y X U V J N A B C i j t := by
  obtain ⟨P,s,u,T,g,h₁,hg⟩ := h.west
  exact ⟨⟨_,_,_,_,_,h₁.reverse,hg⟩,h.middle,h.east⟩

theorem other : AtOrbit a b c X Y V U J N A B C i j t := h.cycle.swap.cycle.cycle

theorem last : AtOrbit a b c X Y U V N J A B C i j t := h.cycle.cycle.swap.cycle

end AtOrbit

end

namespace AtRound

variable (h : AtRound a b c X Y B C i j t)
include h

theorem swap : AtRound a b c Y X B C i j t := by
  obtain ⟨P,s,u,T,g,hg,he⟩ := h
  exact ⟨_,_,_,_,_,hg.reverse,he⟩

theorem formula : Formula a b c := by obtain ⟨_,_,_,_,_,h,_⟩ := h;exact h.formula
theorem size : Fintype.card I ≤ 22 := by obtain ⟨_,_,_,_,_,h,_⟩ := h;exact h.length
theorem dyad : X.rank = 1 := by obtain ⟨_,_,_,_,_,h,_⟩ := h;exact h.x_dyad
theorem five : wt a X = 5 := by obtain ⟨_,_,_,_,_,h,_⟩ := h;exact h.x_five
theorem in_x : j ∈ ((seen a X)) := by obtain ⟨_,_,_,_,_,h,_⟩ := h;exact h.in_x
theorem inter : ((seen a X)) ∩ ((seen a Y)) = {j} := by obtain ⟨_,_,_,_,_,h,_⟩ := h;exact h.inter

theorem total : ((seen a X)) ∪ ((seen a Y)) = t ∪ ((seen b B) \ {i}) := by
  obtain ⟨P,s,u,T,g,hg,rfl⟩ := h
  rw [hg.cover]
  have he : ((s \ (u \ g))) ∩ seen b B = (seen b B) \ {i} := by
    ext l
    constructor
    · rintro ⟨hl,hh⟩
      exact ⟨hh,fun hp => hg.pin ((show l = i from hp) ▸ hl.1)⟩
    rintro ⟨hl,hn⟩
    exact ⟨⟨by_contra (fun he => hn (hg.atom.single.le ⟨hl,he⟩)),AtSides.confined_here hg.member hl⟩,hl⟩
  rw [← he];grind

theorem inside : ((seen a X)) ⊆ t ∪ seen b B :=
  Set.subset_union_left.trans (h.total.le.trans (Set.union_subset_union_right _ Set.sdiff_subset))

theorem off : Disjoint (seen c C) ((seen a X)) := by
  obtain ⟨P,s,u,T,g,hg,rfl⟩ := h
  exact Set.disjoint_left.mpr fun _ hl hh => hg.seen_eq.le hl (hg.x_inside hh).1

theorem three : (((seen a X) ∩ (t \ {j}))).ncard = 3 := by
  obtain ⟨P,s,u,T,g,hg,rfl⟩ := h
  rw [show ((seen a X)) ∩ ((((s \ (u \ g)) \ seen b B)) \ {j}) = (((seen a X) \ seen b B)) \ {j} by
    have := hg.x_inside;grind,
    Set.ncard_sdiff_singleton_of_mem hg.center_x,hg.x_core]

theorem cover : (((seen a X) ∩ (t \ {j}))) ∪ (((seen a Y) ∩ (t \ {j}))) = ((t \ {j})) := by
  rw [← Set.union_inter_distrib_right,h.total];grind

end AtRound

namespace AtOrbit

variable {U V J N : M F₃} (h : AtOrbit a b c X Y U V J N A B C i j t)
include h

theorem touch : ((seen a X)) ∩ ((seen b U)) ⊆ t :=
  fun _ hl => (h.middle.inside hl.2).resolve_right (fun hs => Set.disjoint_left.mp h.west.off hs hl.1)

theorem read : (((seen a X ∩ seen b U) \ {j})) = (((seen a X) ∩ (t \ {j}))) ∩ (((seen b U) ∩ (t \ {j}))) := by
  have := h.touch
  ext l;grind

theorem count : (((seen a X ∩ seen b U) \ {j})).ncard + (((seen a X ∩ seen b V) \ {j})).ncard = 3 := by
  have hd : Disjoint (((seen a X ∩ seen b U) \ {j})) (((seen a X ∩ seen b V) \ {j})) := Set.disjoint_left.mpr fun _ hl hl' => hl.2 (h.middle.inter.le ⟨hl.1.2,hl'.1.2⟩)
  rw [← Set.ncard_union_eq hd,h.read,h.other.read,← Set.inter_union_distrib_left,h.middle.cover,
    Set.inter_eq_self_of_subset_left Set.inter_subset_right,h.west.three]

theorem basis :
    ∃ P s u T g, AtSecond a b c C i P s u T g X Y j B ∧
      U ∈ (perp (hull b (u \ g))) ∧ V ∈ (perp (hull b (u \ g))) := by
  obtain ⟨P,s,u,T,g,hg,rfl⟩ := h.west
  have hh : (((s \ (u \ g)) \ seen b B)) ∪ seen c C ⊆ ((u \ g))ᶜ := by
    rw [hg.seen_eq]
    exact Set.union_subset (fun _ hl => hl.1.2) (fun _ hl hp => hl (hg.sub hp.1))
  refine ⟨_,_,_,_,_,hg,mem_perp_hull.mpr ?_,mem_perp_hull.mpr ?_⟩
  · exact fun _ hl => by_contra fun hp => hh (h.middle.inside hp) hl
  exact fun _ hl => by_contra fun hp => hh (h.middle.swap.inside hp) hl

theorem two : (((seen a X ∩ seen b U) \ {j})).ncard ≤ 2 := by
  obtain ⟨_,_,_,_,_,hg,hu,_⟩ := h.basis
  have hh := hg.swap.side_count hu h.middle.dyad
  exact (Set.ncard_mono (show (((seen a X ∩ seen b U) \ {j})) ⊆ (((seen a X) \ {j})) ∩ ((seen b U)) from fun _ hl => ⟨⟨hl.1.1,hl.2⟩,hl.1.2⟩)).trans hh.1

theorem one : 1 ≤ (((seen a X ∩ seen b U) \ {j})).ncard := by have := h.count;have := h.other.two;omega

theorem pair : (((seen a X ∩ seen b U) \ {j})).ncard = 2 ∨ (((seen a X ∩ seen b V) \ {j})).ncard = 2 := by
  have := h.count;have := h.two;have := h.other.two;omega

theorem label (hk : k ∈ (((seen a X ∩ seen b U) \ {j}))) : c k ∈ (((rectangle (cPart X) (rPart U)) ⊔ F₃ ∙ c j)) := by
  obtain ⟨P,s,u,T,g,hg,hu,_⟩ := h.basis
  have he : (((seen a X) \ {j})) ∩ ((seen b U)) = (((seen a X ∩ seen b U) \ {j})) := by grind
  have hd : readWidth c (perp (hull c ((seen a Y)))) ((((seen a X) \ {j})) ∩ ((seen b U))) ≤ 1 := by
    by_cases hn : 2 ≤ ((((seen a X) \ {j})) ∩ ((seen b U))).ncard
    · exact (read_mono _ _ ((hg.swap.side_count hu h.middle.dyad).2 hn)).trans hg.swap.mixed.1.le
    exact (read_le _ _ _).trans (by omega)
  have hh := (hg.swap.one_body hu (by
    intro ht;have := h.middle.dyad;rw [ht,rank_zero] at this;omega) (Set.Subset.refl _) hd).2
  obtain ⟨V,hV,D,hD,heq⟩ := Submodule.mem_sup.mp (hh (mem_hull c (he.ge hk)))
  obtain ⟨R,hR,S,hS,heq'⟩ := Submodule.mem_sup.mp (hg.c_x.le (mem_hull c hk.1.1))
  have hs : S ∈ hull c ((seen a Y)) := ((span_singleton_le_iff_mem _ _).mpr (mem_hull c hg.swap.in_x)) hS
  have hu₁ : R - D = V - S := by rw [← sub_eq_iff_eq_add'.mpr (heq'.trans heq.symm)];abel
  have ht := Submodule.disjoint_def.mp hg.swap.disjoint_y (R - D) (sub_mem hR hD.1)
    (by rw [hu₁];exact sub_mem hV hs)
  rw [← heq',sub_eq_zero.mp ht]
  exact Submodule.mem_sup.mpr ⟨_,hD,_,hS,rfl⟩

theorem outside : c j ∉ ((rectangle (cPart X) (rPart U))) := by
  obtain ⟨P,s,u,T,g,hg,_⟩ := h.west
  exact fun hp => hg.outside (hg.x_col hp.1)

theorem plane : finrank F₃ ((((rectangle (cPart X) (rPart U)) ⊔ F₃ ∙ c j)) : Family F₃) = 2 := by
  obtain ⟨p,hp,he⟩ := line_shape ((cPart_dim _).trans h.west.dyad)
  rw [dim_extend h.outside,he,ray_rectangle _ hp,dim_inj _ _ (dy_inj hp),rPart_dim,h.middle.dyad]

theorem plane_basis (hk : k ∈ (((seen a X ∩ seen b U) \ {j}))) (hl : l ∈ (((seen a X ∩ seen b U) \ {j}))) (hne : k ≠ l) :
    (((rectangle (cPart X) (rPart U)) ⊔ F₃ ∙ c j)) = F₃ ∙ c k ⊔ F₃ ∙ c l := by
  have ha := h.middle.formula.five_apart h.middle.size h.middle.dyad h.middle.five
    hl.1.2 hk.1.2 hne.symm
  exact (eq_of_le_of_finrank_eq (sup_le ((span_singleton_le_iff_mem _ _).mpr (h.label hk))
    ((span_singleton_le_iff_mem _ _).mpr (h.label hl))) (ha.dim.trans h.plane.symm)).symm

theorem split (hk : k ∈ (((seen a X ∩ seen b U) \ {j}))) (hl : l ∈ (((seen a X ∩ seen b U) \ {j}))) (hne : k ≠ l) : k ∈ ((seen c J)) ∨ l ∈ ((seen c J)) := by
  by_contra! hn
  have hh : (((rectangle (cPart X) (rPart U)) ⊔ F₃ ∙ c j)) ≤ perp (F₃ ∙ J) := by
    have hu (m : I) (hm : m ∉ ((seen c J))) : c m ∈ perp (F₃ ∙ J) := by
      refine mem_perp.mpr fun Z hZ => ?_
      obtain ⟨r,rfl⟩ := mem_span_singleton.mp hZ
      rw [Matrix.mul_smul,trace_smul,not_not.mp hm,smul_zero]
    rw [h.plane_basis hk hl hne]
    exact sup_le ((span_singleton_le_iff_mem _ _).mpr (hu _ hn.1))
      ((span_singleton_le_iff_mem _ _).mpr (hu _ hn.2))
  exact h.east.in_x (mem_perp.mp (hh (mem_sup_right (mem_span_singleton_self _))) _ (mem_span_singleton_self _))

theorem separate (hk : k ∈ (((seen a X ∩ seen b U) \ {j}))) (hl : l ∈ (((seen a X ∩ seen b U) \ {j}))) (hne : k ≠ l) (hk' : k ∈ ((seen c J))) : l ∉ ((seen c J)) := by
  intro hl'
  exact (h.last.split hk hl hne).elim (fun hh => hk.2 (h.east.inter.le ⟨hk',hh⟩))
    (fun hh => hl.2 (h.east.inter.le ⟨hl',hh⟩))

theorem choose_third (hk : k ∈ (((seen a X ∩ seen b U) \ {j}))) : k ∈ ((seen c J)) ∨ k ∈ ((seen c N)) := by
  exact h.east.total.ge (Or.inl (h.touch hk.1))

theorem no_consecutive (hk : k ∈ (((seen a X ∩ seen b U) \ {j}))) (ht : (((seen a X ∩ seen b U) \ {j})) ⊆ {k}) (hs : (((seen b U ∩ seen c J) \ {j})) ⊆ {k}) : False := by
  have he : (((seen a Y ∩ seen b U) \ {j})).ncard = 2 := by
    have hv : (((seen a X ∩ seen b U) \ {j})).ncard + (((seen a Y ∩ seen b U) \ {j})).ncard = 3 := by
      have hd : Disjoint (((seen a X ∩ seen b U) \ {j})) (((seen a Y ∩ seen b U) \ {j})) := Set.disjoint_left.mpr fun _ hl hl' => hl.2 (h.west.inter.le ⟨hl.1.1,hl'.1.1⟩)
      rw [← Set.ncard_union_eq hd,h.read,h.swap.read,← Set.union_inter_distrib_right,h.west.cover,
        Set.inter_eq_self_of_subset_right Set.inter_subset_right,h.middle.three]
    rw [Set.Subset.antisymm ht (Set.singleton_subset_iff.mpr hk),Set.ncard_singleton] at hv;omega
  have hm (l : I) (hl : l ∈ (((seen a Y ∩ seen b U) \ {j}))) : l ∉ ((seen c J)) := by
    intro hn
    have he : l = k := hs ⟨⟨hl.1.2,hn⟩,hl.2⟩
    subst l
    exact hk.2 (h.west.inter.le ⟨hk.1.1,hl.1.1⟩)
  obtain ⟨l,m,hne,hp⟩ := Set.ncard_eq_two.mp he
  have hl := hp.ge (show l ∈ ({l,m} : Set I) by simp)
  have hn := hp.ge (show m ∈ ({l,m} : Set I) by simp)
  exact (h.swap.split hl hn hne).elim (hm _ hl) (hm _ hn)

theorem pure_forces (hk : k ∈ ((seen b U))) (hk' : k ≠ j) (hl : k ∈ ((seen c J)))
    (hp : k ∉ active b (byCols (cPart V))) : (((seen b U ∩ seen c J) \ {j})) ⊆ {k} := by
  obtain ⟨P,s,u,T,g,hg,hu,_⟩ := h.cycle.basis
  have ht := hg.swap.pure_single hu h.east.dyad ⟨⟨hk,hk'⟩,hp⟩ hl
  exact fun _ hh => ht.le ⟨⟨hh.1.1,hh.2⟩,hh.1.2⟩

theorem always_mixed (hk : k ∈ (((seen a X ∩ seen b U) \ {j}))) (ht : (((seen a X ∩ seen b U) \ {j})) ⊆ {k}) :
    k ∈ active b (byCols (cPart V)) := by
  by_contra hp
  rcases h.choose_third hk with hl|hl
  · exact h.no_consecutive hk ht (h.pure_forces hk.1.2 hk.2 hl hp)
  exact h.last.no_consecutive hk ht (h.last.pure_forces hk.1.2 hk.2 hl hp)

theorem left_single (hk : k ∈ (((seen a X ∩ seen b U) \ {j}))) (ht : (((seen a X ∩ seen b U) \ {j})) ⊆ {k}) : X * V ≠ 0 := by
  intro hz
  have hv : byCols (cPart V) ≤ perp ((byRows (rPart X))) := by
    rw [perp_rows]
    refine cols_sub fun p hp => normal_mem.mpr ?_
    rintro _ ⟨q,rfl⟩
    have hh : X *ᵥ p = 0 := mul_zero_columns.mp hz hp
    change p ⬝ᵥ (q ᵥ* X) = 0
    rw [dotProduct_comm,← dotProduct_mulVec,hh,dotProduct_zero]
  have hev : V ∈ perp ((byRows (rPart X))) := hv (columns _)
  have hj : b j ∉ ((byRows (rPart X))) := fun he => h.middle.swap.in_x (mem_perp'.mp hev _ he)
  obtain ⟨_,_,_,_,_,hg,_⟩ := h.west
  obtain ⟨D,hD,E,hE,he⟩ := Submodule.mem_sup.mp ((hg.joint_basis hj).le (mem_hull b hk.1.1))
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hE
  have hn : k ∉ ((seen b V)) := fun hp => hk.2 (h.middle.inter.le ⟨hk.1.2,hp⟩)
  have hh := not_not.mp hn
  change trace (b k * V) = 0 at hh
  rw [← he,add_mul,trace_add,mem_perp'.mp hev _ hD,zero_add,Matrix.smul_mul,trace_smul] at hh
  rw [(smul_eq_zero.mp hh).resolve_right h.middle.swap.in_x,zero_smul,add_zero] at he
  subst D
  obtain ⟨Z,hZ,hz⟩ := h.always_mixed hk ht
  exact hz (mem_perp'.mp (hv hZ) _ hD)

theorem product : X * U ≠ 0 := by
  by_cases hn : (((seen a X ∩ seen b V) \ {j})).ncard = 1
  · obtain ⟨k,hk⟩ := Set.ncard_eq_one.mp hn
    exact h.other.left_single (hk.ge rfl) hk.le
  intro hz
  have hs : (((seen a X)) ∩ ((seen b U))).ncard ≤ 2 := by
    have hh := Set.ncard_sdiff_singleton_of_mem (show j ∈ ((seen a X)) ∩ ((seen b U)) from ⟨h.west.in_x,h.middle.in_x⟩)
    have := h.count;have := h.other.one;omega
  obtain ⟨_,_,_,_,_,hg,_⟩ := h.west
  exact (h.west.formula.inter_relation (Set.Subset.refl _)
    (show j ∈ ((seen a X)) ∩ ((seen b U)) from ⟨h.west.in_x,h.middle.in_x⟩) hz).ne (hg.pair_free Set.inter_subset_left hs)

omit [Fintype I] h in
theorem ternary : ∀ x y : F₃, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → x + y = 2 * x := by decide

theorem equal_read (hk : k ∈ (((seen a X ∩ seen b U) \ {j}))) (hk' : k ∈ ((seen c J))) :
    trace ((X * U - ((((2 : F₃) * (trace (a j * X) * trace (b j * U))) • c j))) * J) = 0 := by
  let f (l : I) := trace (a l * X) * trace (b l * U) * trace (c l * J)
  have he : trace (X * U * J) = f j + f k := by
    have hj : j ≠ k := fun he => hk.2 he.symm
    rw [h.west.formula X U J,← Finset.sum_pair hj]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro l _ hl
    by_contra hn
    obtain ⟨hu₀,hj₀⟩ := mul_ne_zero_iff.mp hn
    have hh := not_or.mp (mt Finset.mem_insert.mpr hl)
    exact h.separate hk (show l ∈ (((seen a X ∩ seen b U) \ {j})) from ⟨mul_ne_zero_iff.mp hu₀,hh.1⟩)
      (Ne.symm (fun hv => hh.2 (Finset.mem_singleton.mpr hv))) hk' hj₀
  have hn := Near.triple h.west.dyad h.middle.dyad h.east.dyad
    h.product h.cycle.product h.cycle.cycle.product
  have ht := ternary (f j) (f k)
    (mul_ne_zero (mul_ne_zero h.west.in_x h.middle.in_x) h.east.in_x)
    (mul_ne_zero (mul_ne_zero hk.1.1 hk.1.2) hk') (he ▸ hn)
  rw [sub_mul,trace_sub,he,ht,Matrix.smul_mul,trace_smul,smul_eq_mul,mul_assoc]
  exact sub_self _

theorem detect (hk : k ∈ (((seen a X ∩ seen b U) \ {j}))) (hl : l ∈ (((seen a X ∩ seen b U) \ {j}))) (hne : k ≠ l)
    (hk' : k ∈ ((seen c J))) (hl' : l ∈ ((seen c N))) (hz : Z ∈ (((rectangle (cPart X) (rPart U)) ⊔ F₃ ∙ c j)))
    (he : trace (Z * J) = 0) (hf : trace (Z * N) = 0) : Z = 0 := by
  rw [h.plane_basis hk hl hne] at hz
  obtain ⟨D,hD,E,hE,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hD
  obtain ⟨s,rfl⟩ := mem_span_singleton.mp hE
  rw [add_mul,trace_add,Matrix.smul_mul,Matrix.smul_mul,trace_smul,trace_smul,
    not_not.mp (h.separate hk hl hne hk'),smul_zero,add_zero] at he
  rw [(smul_eq_zero.mp he).resolve_right hk',zero_smul,zero_add] at hf ⊢
  rw [Matrix.smul_mul,trace_smul] at hf
  rw [(smul_eq_zero.mp hf).resolve_right hl',zero_smul]

theorem impossible_pair (hk : k ∈ (((seen a X ∩ seen b U) \ {j}))) (hl : l ∈ (((seen a X ∩ seen b U) \ {j}))) (hne : k ≠ l)
    (hk' : k ∈ ((seen c J))) (hl' : l ∈ ((seen c N))) : False := by
  have hp : X * U ∈ ((rectangle (cPart X) (rPart U))) :=
    ⟨cols_sends le_rfl (columns _) _,flip_cols.mp (by
      rw [transpose_mul];exact cols_sends le_rfl (flip_cols.mpr (row_space _)) _)⟩
  have hr : ((((2 : F₃) * (trace (a j * X) * trace (b j * U))) • c j)) ∈ F₃ ∙ c j := smul_mem _ _ (mem_span_singleton_self _)
  have he := h.detect hk hl hne hk' hl' (sub_mem (mem_sup_left hp) (mem_sup_right hr))
    (h.equal_read hk hk') (h.last.equal_read hl hl')
  have hn := mul_ne_zero (show (2 : F₃) ≠ 0 by decide) (mul_ne_zero h.west.in_x h.middle.in_x)
  apply h.outside
  have hh := smul_mem ((rectangle (cPart X) (rPart U))) ((2 * ((trace (a j * X) * trace (b j * U))))⁻¹) hp
  rwa [sub_eq_zero.mp he,inv_smul_smul₀ hn] at hh

theorem single_inter : (((seen a X ∩ seen b U) \ {j})).ncard ≠ 2 := by
  intro he
  obtain ⟨k,l,hne,he⟩ := Set.ncard_eq_two.mp he
  have hk := he.ge (show k ∈ ({k,l} : Set I) by simp)
  have hl := he.ge (show l ∈ ({k,l} : Set I) by simp)
  rcases h.split hk hl hne with hk'|hl'
  · exact h.impossible_pair hk hl hne hk' ((h.choose_third hl).resolve_left (h.separate hk hl hne hk'))
  exact h.impossible_pair hl hk hne.symm hl' ((h.choose_third hk).resolve_left (h.separate hl hk hne.symm hl'))

theorem impossible : False := h.pair.elim h.single_inter h.other.single_inter

end AtOrbit

theorem AtDouble.impossible (h : AtDouble a b c Z₀ i P s u T g) : False := by
  obtain ⟨X,Y,j,hg⟩ := h.sides
  obtain ⟨B,hB⟩ := hg.second
  obtain ⟨_,_,_,_,_,h'⟩ := hB.orbit
  exact h'.impossible

theorem AtGroup.five_rest (h : AtGroup a b c Z₀ i P s u T g) : 5 ≤ readWidth a (byCols P) ((u \ g)) := by
  have := h.sizes
  by_contra! hsmall
  exact (show AtDouble a b c Z₀ i P s u T g from ⟨h,by omega⟩).impossible

theorem AtGroup.eight (h : AtGroup a b c Z₀ i P s u T g) : ((s \ (u \ g))).ncard ≤ 8 := by
  have hh := h.estimate;dsimp only at hh
  have := h.zone;have := h.five_rest;have := h.at_most_three;omega

theorem AtFrame.six_weight (h : AtFrame a b c Z₀ i P s u)
    (hx : X ∈ (byCols P)) (hn : X ≠ 0) : 6 ≤ wt a X := by
  have := h.heavy X hx hn
  by_contra! hsmall
  have hr : X.rank = 1 := by have := rank_nonzero hn;have := h.formula.weight X;omega
  obtain ⟨_,_,h',_⟩ := h.five_here hx hr (by omega)
  exact h'.impossible

/-- A ruling pencil that stays within the six-dimensional block of tests. -/
structure AtRay (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (L : Lines F₃) (t : Set I) : Prop extends AtFrame a b c Z₀ i P s u where
  row : finrank F₃ L = 1
  support : ((active a (rectangle P L))) = t

namespace AtRay

variable (h : AtRay a b c Z₀ i P s u L t)
include h

theorem dim : finrank F₃ ((rectangle P L)) = 2 := by rw [rect_dim h.plane,h.row]

theorem ten : 10 ≤ t.ncard := h.caps.pencil' h.formula h.row inf_le_right h.dim.ge h.support.le

theorem allcols : (byCols P) ≤ hull c t := by
  refine cols_le_iff.mpr fun p hp q => ?_
  obtain ⟨r,hr,hr'⟩ := nonzero_of_dim h.row.ge
  have hh := (h.formula.gives ((seen_active a (show dy p r ∈ ((rectangle P L)) from
    ⟨dy_cols hp _,dy_rows hr _⟩)).trans h.support.le)).left_space
  refine hh (dy_cols ?_ q)
  by_cases hn : p = 0
  · rw [hn];exact zero_mem _
  have he := eq_of_le_of_finrank_le (cPart_le.mpr (dy_cols (show p ∈ F₃ ∙ p from
    mem_span_singleton_self _) r)) (by rw [cPart_dim,finrank_span_singleton hn];exact rank_nonzero (dy_ne hn hr'))
  rw [he];exact mem_span_singleton_self _

theorem eight : 8 ≤ width c t := by
  have hh : t ⊆ s := (h.support.ge.trans (active_mono a inf_le_left)).trans h.outer.le
  obtain ⟨W,hw⟩ := h.pencil
  have he := Splice.read_defect c W t
  have hd := finrank_mono (le_inf h.allcols ((perp_perp _).ge.trans (perp_anti hw.annihilator)))
  rw [h.six] at hd
  by_contra! hsmall
  obtain ⟨A,hA,ha,ha'⟩ := AtRead.proper (show readWidth c W t < finrank F₃ W by rw [hw.two];omega)
  have hg : AtGroup a b c Z₀ i P s u W (u \ seen (maskList c s) A) := ⟨hw,A,hA,ha,rfl⟩
  have hl : t ⊆ s \ (u \ (u \ seen (maskList c s) A)) := fun l hl =>
    ⟨hh hl,fun hn => hn.2 ⟨hn.1,fun hp => (mask_seen _ _ _).le hp |>.2 <| mem_perp_hull.mp ha' _ hl⟩⟩
  have := (Set.ncard_mono hl).trans hg.eight;have := h.ten;omega

theorem cost : finrank F₃ (relations b a (perp (byRows L)) (rectangle P L) t) + 8 ≤ t.ncard := by
  have hh := AtRead.upper h.formula (S := ((rectangle P L))) (W := (perp (byRows L))) (T := ⊤) (t := t)
    (fun _ hl => h.support.le hl.1.1) (fun U hU V hV Z _ => by
      rw [perp_rows] at hV
      rw [perp_cols_mul (show U ∈ perp (byCols (normal L)) by rw [perp_cols,normal_normal];exact hU.2)
        hV,zero_mul,trace_zero])
  rw [read_top] at hh
  exact le_trans (Nat.add_le_add_left h.eight _) hh

theorem dyad (hx : X ∈ ((rectangle P L))) (hn : X ≠ 0) : X.rank = 1 ∧ rPart X = L := by
  have hh := finrank_mono (rPart_le.mpr hx.2)
  rw [rPart_dim,h.row] at hh
  have := rank_nonzero hn
  exact ⟨by omega,eq_of_le_of_finrank_le (rPart_le.mpr hx.2) (by rw [rPart_dim,h.row];omega)⟩

theorem projected (hx : X ∈ ((rectangle P L))) (hn : X ≠ 0) (ht : ((seen a X)) ⊆ d) :
    readWidth b (perp (byRows L)) d + 3 = width b d := by
  have hh := Splice.read_defect b (perp (byRows L)) d
  have hv := (h.formula.gives ht).right_space
  rw [(h.dyad hx hn).2] at hv
  rwa [perp_perp,inf_eq_right.mpr hv,rows_dim,h.row] at hh

theorem any (hx : X ∈ ((rectangle P L))) (hn : X ≠ 0) :
    wt a X = 7 ∧ readWidth b (perp (byRows L)) ((seen a X)) = 2 ∨ 9 ≤ wt a X ∧ 3 ≤ readWidth b (perp (byRows L)) ((seen a X)) := by
  have hh := h.caps.dyad_width h.formula h.length (h.dyad hx hn).1
  dsimp only at hh
  have := h.six_weight hx.1 hn;have := h.projected hx hn (Set.Subset.refl _);unfold wt at *;omega

theorem lower : 3 ≤ readWidth b (perp (byRows L)) t := by
  by_contra! hsmall
  have ht (U : M F₃) (hU : U ∈ ((rectangle P L))) (hu : U ≠ 0) : wt a U = 7 := by
    have := read_mono b (perp (byRows L)) ((seen_active a hU).trans h.support.le)
    have := h.any hU hu;omega
  obtain ⟨U,hU,V,hV,ha⟩ := some_pair h.dim.ge
  have he := four_weights a U V
  rw [ha.seen_union h.dim hU hV,h.support,ht _ hU ha.1,ht _ hV ha.ne,
    ht _ (add_mem hU hV) ha.add_nonzero,ht _ (sub_mem hU hV) ha.sub_nonzero] at he
  omega

theorem cut (hc : t.ncard ≤ 11) (hx : X ∈ ((rectangle P L))) (hn : X ≠ 0) :
    4 * readWidth b ((perp (byRows L))) (t \ ((seen a X))) ≤ (t \ ((seen a X))).ncard := by
  have hh := AtRead.part_cut h.support.ge (show finrank F₃ ((relations b a (perp (byRows L)) (rectangle P L) t)) ≤ readWidth b ((perp (byRows L))) t by
    have := h.cost;have := h.lower;omega) hx rfl
  have hv := (seen_active a hx).trans h.support.le
  rw [Set.sdiff_sdiff_cancel_left hv] at hh
  have := AtRead.rel_lower b a ((perp (byRows L))) ((rectangle P L)) h.support.ge
  have := h.cost;have := h.lower
  have := h.any hx hn;have := Set.ncard_sdiff_add_ncard_of_subset hv
  unfold wt at *;omega

theorem twelve : 12 ≤ t.ncard := by
  by_contra! hsmall
  have hc : t.ncard ≤ 11 := by omega
  obtain ⟨U,hU,V,hV,ha⟩ := some_pair h.dim.ge
  have hq := quad a U V ((ha.seen_union h.dim hU hV a).trans h.support)
  have := h.cut hc hU ha.1;have := h.cut hc hV ha.ne
  have := h.cut hc (add_mem hU hV) ha.add_nonzero
  have := h.cut hc (sub_mem hU hV) ha.sub_nonzero
  have := hq.size
  have he := read_union b ((perp (byRows L))) (t \ seen a U ∪ (t \ seen a V) ∪ (t \ seen a (U+V))) (t \ seen a (U-V))
  rw [hq.cover] at he
  have := read_union b ((perp (byRows L))) (t \ seen a U ∪ (t \ seen a V)) (t \ seen a (U+V))
  have := read_union b ((perp (byRows L))) (t \ seen a U) (t \ seen a V)
  have := h.lower;omega

theorem exact_at (ht : t.ncard = 12) (hb : width b t = 7) :
    width c t = 8 ∧ readWidth b ((perp (byRows L))) t = 4 ∧ finrank F₃ ((relations b a (perp (byRows L)) (rectangle P L) t)) = 4 := by
  obtain ⟨X,hx,hn⟩ := nonzero_of_dim (A := ((rectangle P L))) (by rw [h.dim];decide)
  have hh := h.projected hx hn ((seen_active a hx).trans h.support.le)
  have he := AtRead.upper h.formula (S := ((rectangle P L))) (W := ((perp (byRows L)))) (T := ⊤) (t := t)
    (fun _ hl => h.support.le hl.1.1) (fun U hU V hV Z _ => by
      rw [perp_rows] at hV
      rw [perp_cols_mul (show U ∈ perp (byCols (normal L)) by rw [perp_cols,normal_normal];exact hU.2)
        hV,zero_mul,trace_zero])
  rw [read_top] at he
  have := h.eight;have := AtRead.rel_lower b a ((perp (byRows L))) ((rectangle P L)) h.support.ge;omega

theorem parts (ht : t.ncard = 12) (hb : width b t = 7) (hx : X ∈ ((rectangle P L))) (hn : X ≠ 0)
    (hd : d = t \ ((seen a X))) :
    readWidth b ((perp (byRows L))) d + readWidth b ((perp (byRows L))) ((seen a X)) = 4 ∧ readWidth b ((perp (byRows L))) d ≤ 2 ∧
    (0 < readWidth b ((perp (byRows L))) d → d.ncard ≤ 2 * readWidth b ((perp (byRows L))) d + 1) := by
  have ha := h.exact_at ht hb
  have hh := AtRead.part_cut h.support.ge (show finrank F₃ ((relations b a (perp (byRows L)) (rectangle P L) t)) ≤ readWidth b ((perp (byRows L))) t by omega) hx hd
  have hv := (seen_active a hx).trans h.support.le
  have hh' := read_union b ((perp (byRows L))) (t \ d) d
  rw [Set.sdiff_union_of_subset (hd.le.trans Set.sdiff_subset),hd,
    Set.sdiff_sdiff_cancel_left hv] at hh'
  rw [hd,Set.sdiff_sdiff_cancel_left hv] at hh
  rw [hd]
  have := h.any hx hn;have := Set.ncard_sdiff_add_ncard_of_subset hv
  unfold wt at *;omega

end AtRay

/-- A private seven with at least two inputs on its own support and the atom. -/
structure AtRow (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (g : Set I) (X : M F₃) : Prop
    extends AtGroup a b c Z₀ i P s u T g where
  inside_x : X ∈ (byCols P)
  rank_x : X.rank = 1
  seven : wt a X = 7
  subset : ((seen a X)) ⊆ ((s \ (u \ g)))
  two_inputs : 2 ≤ finrank F₃ (perp (hull b (s \ seen a X)))

namespace AtRow

variable (h : AtRow a b c Z₀ i P s u T g X)
include h

theorem h_in : ((seen a X)) ⊆ s := h.subset.trans Set.sdiff_subset

theorem twelve : ((s \ seen a X)).ncard = 12 := by
  have := Set.ncard_sdiff_add_ncard_of_subset h.h_in
  have := h.outside;have := h.seven;unfold wt at *;omega

theorem ten : ((((sᶜ) ∪ seen a X))).ncard = 10 := by
  rw [Set.ncard_union_eq (show Disjoint sᶜ (seen a X) from Set.disjoint_left.mpr fun _ hl hh => hl (h.h_in hh)),h.inside,← wt,h.seven]

omit [Fintype I] h in
theorem w_support : active b (perp (hull b (s \ seen a X))) ⊆ ((((sᶜ) ∪ seen a X))) := by
  refine (perp_scope _ _).trans ?_;grind

theorem c_five : width c ((seen a X)) = 5 := by
  have hh := h.caps.dyad_width h.formula h.length h.rank_x
  have := h.seven;unfold wt at *;dsimp only at hh;omega

theorem inside_dim : finrank F₃ (((hull c (seen a X) ⊓ byCols P) : Family F₃)) ≤ 4 := by
  have he : (((hull c (seen a X) ⊓ byCols P) : Family F₃)) < hull c ((seen a X)) := by
    refine lt_of_le_not_ge inf_le_left fun hh => ?_
    have ht : ((seen a X)) ⊆ ((s \ u)) := fun k hk =>
      ⟨h.h_in hk,(h.on_zero (h.h_in hk)).mpr (hh (mem_hull c hk)).2⟩
    have := (Set.ncard_mono ht).trans h.at_most_four
    have := h.seven;unfold wt at *;omega
  have := finrank_lt_finrank_of_lt he
  rw [← width,h.c_five] at this;omega

theorem line_x : finrank F₃ (cPart X) = 1 := (cPart_dim _).trans h.rank_x

theorem new_axis : ∃ p ∈ P, p ∉ cPart X := by
  by_contra! hsmall
  have hh := finrank_mono (show P ≤ cPart X from fun p => hsmall p)
  rw [h.plane,h.line_x] at hh;omega

theorem reach (hp : p ∈ P) (hn : p ≠ 0) : ((rectangle (F₃ ∙ p) (rightDirs (perp (hull b (s \ seen a X)))))) ≤ hull c ((seen a X)) := by
  rw [ray_rectangle _ hn,Submodule.map_le_iff_le_comap]
  refine iSup_le fun B => ?_
  rintro _ ⟨q,rfl⟩
  have hh := h.formula.inter_product
    ((seen_active a (dy_cols hp q)).trans h.outer.le)
    ((seen_active b B.property).trans w_support)
  rw [dy,vecMulVec_mul] at hh
  exact hull_mono c (show s ∩ ((((sᶜ) ∪ seen a X))) ⊆ ((seen a X)) from fun _ hl =>
    hl.2.resolve_left (not_not.mpr hl.1)) hh

theorem bound : finrank F₃ ((rightDirs (perp (hull b (s \ seen a X))))) ≤ 1 := by
  obtain ⟨p,hp,hp'⟩ := h.new_axis
  have hn : p ≠ 0 := by intro he;exact hp' (he.symm ▸ zero_mem _)
  have he : (byCols (cPart X)) ⊔ ((rectangle (F₃ ∙ p) (rightDirs (perp (hull b (s \ seen a X)))))) ≤ (((hull c (seen a X) ⊓ byCols P) : Family F₃)) :=
    le_inf (sup_le (h.formula.gives (Set.Subset.refl _)).left_space (h.reach hp hn))
      (sup_le (cols_sub (cPart_le.mpr h.inside_x))
        (le_trans inf_le_left (cols_sub ((span_singleton_le_iff_mem _ _).mpr hp))))
  have hd : Disjoint (byCols (cPart X)) ((rectangle (F₃ ∙ p) (rightDirs (perp (hull b (s \ seen a X)))))) := (AtPort.line_disjoint h.line_x (finrank_span_singleton hn)
    (fun he => hp' (he.symm ▸ mem_span_singleton_self _))).mono_right inf_le_left
  have hh := finrank_sup_add_finrank_inf_eq (byCols (cPart X)) ((rectangle (F₃ ∙ p) (rightDirs (perp (hull b (s \ seen a X))))))
  rw [hd.eq_bot,finrank_bot,add_zero,cols_dim,h.line_x,ray_rectangle _ hn,
    dim_inj _ _ (dy_inj hn)] at hh
  have := (finrank_mono he).trans h.inside_dim
  rw [ray_rectangle _ hn] at this;have hh₀ : 3*1 + finrank F₃ ((rightDirs (perp (hull b (s \ seen a X))))) ≤ 4 := hh.ge.trans this;omega

theorem line : finrank F₃ ((rightDirs (perp (hull b (s \ seen a X))))) = 1 := by
  have hv := finrank_mono (show (perp (hull b (s \ seen a X))) ≤ byRows ((rightDirs (perp (hull b (s \ seen a X))))) from right_min.mp le_rfl)
  rw [rows_dim] at hv
  have hh : 2 ≤ 3 * finrank F₃ ((rightDirs (perp (hull b (s \ seen a X))))) := h.two_inputs.trans hv
  have := h.bound;omega

theorem ten_support : active b (perp (hull b (s \ seen a X))) = ((((sᶜ) ∪ seen a X))) :=
  Set.eq_of_subset_of_ncard_le w_support (h.ten.le.trans
    (h.caps.pencil' h.formula.cycle h.line (right_min.mp le_rfl) h.two_inputs (Set.Subset.refl _)))

theorem ranks : width a ((((sᶜ) ∪ seen a X))) = 7 ∧ width c ((((sᶜ) ∪ seen a X))) = 6 := by
  have hh := h.caps.pencil h.formula.cycle.flip h.line
    (flip_subset (right_min.mp (le_refl ((rightDirs (perp (hull b (s \ seen a X)))))))) (by rw [turn_dim];exact h.two_inputs)
    ((flip_active b (perp (hull b (s \ seen a X)))).trans h.ten_support)
  have he := hh.2.1 h.ten
  rw [flip_width,flip_width] at he
  exact he.symm

theorem dim_w : finrank F₃ (perp (hull b (s \ seen a X))) = 2 := by
  obtain ⟨Q,hq,hl⟩ := AtCaps.in_plane (h.line.le.trans (by decide : 1 ≤ 2))
  have hh := (h.caps.block' h.formula.cycle hq (right_min.mp hl) h.ten_support.le).1
  have := h.ten;have := h.two_inputs;omega

theorem plane_w : finrank F₃ ((leftDirs (perp (hull b (s \ seen a X))))) = 2 := by
  have he : finrank F₃ ((leftDirs (perp (hull b (s \ seen a X))))) ≤ 2 := by
    by_contra! hbig
    have hh := (h.formula.cycle.computes h.ten_support.le).left_dim
    have := h.ranks
    exact absurd ((Nat.mul_le_mul_left 3 (show 3 ≤ finrank F₃ ((leftDirs (perp (hull b (s \ seen a X))))) from hbig)).trans
      (hh.trans this.1.le)) (by decide)
  by_contra hne
  have hk : (perp (hull b (s \ seen a X))) ≤ rectangle ((leftDirs (perp (hull b (s \ seen a X))))) ((rightDirs (perp (hull b (s \ seen a X))))) := le_inf (left_min.mp le_rfl) (right_min.mp le_rfl)
  have hl : finrank F₃ ((leftDirs (perp (hull b (s \ seen a X))))) = 1 := by
    have hh : 2 ≤ 3 * finrank F₃ ((leftDirs (perp (hull b (s \ seen a X))))) := h.dim_w.ge.trans ((finrank_mono (left_min.mp (le_refl ((leftDirs (perp (hull b (s \ seen a X)))))))).trans
      (cols_dim _).le)
    omega
  obtain ⟨p,hp,hp'⟩ := line_shape hl
  have hh := finrank_mono hk
  rw [h.dim_w,hp',ray_rectangle _ hp,dim_inj _ _ (dy_inj hp),h.line] at hh
  omega

theorem complementary : finrank F₃ ((normal (leftDirs (perp (hull b (s \ seen a X)))))) = 1 := normal_line h.plane_w

theorem omits : perp (hull a ((((sᶜ) ∪ seen a X)))) = ((rectangle P (normal (leftDirs (perp (hull b (s \ seen a X))))))) := by
  have hh := perp_anti ((h.formula.cycle.computes h.ten_support.le).left_dirs)
  rw [perp_cols] at hh
  have ht := perp_anti (hull_mono a (Set.subset_union_left (s := ((sᶜ))) (t := ((seen a X)))))
  rw [h.inner,perp_perp] at ht
  refine eq_of_le_of_finrank_eq (le_inf ht hh) ?_
  rw [rect_dim h.plane,h.complementary]
  have := h.ranks;have := dim_perp_hull a ((((sᶜ) ∪ seen a X)));omega

theorem ray : AtRay a b c Z₀ i P s u ((normal (leftDirs (perp (hull b (s \ seen a X)))))) ((s \ seen a X)) := by
  have hr : AtRay a b c Z₀ i P s u ((normal (leftDirs (perp (hull b (s \ seen a X)))))) (active a ((rectangle P (normal (leftDirs (perp (hull b (s \ seen a X)))))))) :=
    ⟨h.toAtFrame,h.complementary,rfl⟩
  refine ⟨h.toAtFrame,h.complementary,Set.eq_of_subset_of_ncard_le ?_ (h.twelve.le.trans hr.twelve)⟩
  rw [← h.omits]
  exact (perp_scope _ _).trans (by grind)

theorem b_rank : width b ((s \ seen a X)) = 7 := by
  have := dim_perp_hull b ((s \ seen a X));have := h.dim_w;omega

theorem small_kernel : readWidth a (byCols P) ((s \ seen a X)) = 5 := by
  have hh : ((u \ g)) ⊆ ((s \ seen a X)) := fun l hl => ⟨h.sub hl.1,fun hp => (h.subset hp).2 hl⟩
  refine (h.five_rest.trans (read_mono a _ hh)).antisymm' ?_
  have hx : F₃ ∙ X ≤ (byCols P) ⊓ perp (hull a ((s \ seen a X))) :=
    (span_singleton_le_iff_mem _ _).mpr ⟨h.inside_x,mem_perp_hull.mpr fun _ hl => by_contra hl.2⟩
  have hd := finrank_mono hx
  rw [finrank_span_singleton (show X ≠ 0 from by intro he;have := h.rank_x;rw [he,rank_zero] at this;omega)] at hd
  have := h.six;have := read_sum a (byCols P) ((s \ seen a X));omega

theorem col : (byCols (cPart X)) ≤ (byCols P) := cols_sub (cPart_le.mpr h.inside_x)

theorem z_sub : (perp (hull c (seen a X))) ≤ perp (byCols (cPart X)) := perp_anti (h.formula.gives (Set.Subset.refl _)).left_space

theorem within : active a (byCols P) ∩ active c (perp (hull c (seen a X))) ⊆ ((s \ seen a X)) :=
  Set.inter_subset_inter h.outer.le (perp_scope _ _)

theorem base (heq : t = s \ seen a X) (hz : Z ∈ perp (byCols P)) (ht : t ⊆ seen c Z) (he : Z ∈ (perp (hull c (seen a X)))) :
    rawWord a c (byCols P) t Z = ann (words b t).range := by
  have he' : rawWord a c (byCols P) t Z ≤ ann (words b t).range := by
    rintro _ ⟨_,⟨A,hA,rfl⟩,rfl⟩
    rw [scale,LinearMap.mulLeft_apply]
    apply AtSolo.prod_dot h.formula
      ((Set.inter_subset_inter (seen_active a hA) (seen_active c he)).trans (h.within.trans heq.ge))
    exact fun Y => mem_perp'.mp hz _ (cols_sends le_rfl hA Y)
  apply eq_of_le_of_finrank_le he'
  rw [raw_size _ _ ht,heq,h.small_kernel]
  have hh := ann_dim (words b t).range
  rw [Set.fintypeCard_eq_ncard,show finrank F₃ (words b t).range = width b t from read_rank _ _,
    heq,h.twelve,h.b_rank] at hh
  omega

theorem lift (heq : t = s \ seen a X) (hz : Z ∈ perp (byCols P)) (ht : t ⊆ seen c Z) (hz' : Z ∈ (perp (hull c (seen a X))))
    (hA : A ∈ (byCols (cPart X))) (hu : B ∈ (perp (hull c (seen a X)))) :
    ∃ C ∈ (byCols P), words c t Z * words a t C = words c t B * words a t A := by
  have hh : words c t B * words a t A ∈ rawWord a c (byCols P) t Z := by
    rw [h.base heq hz ht hz']
    exact AtSolo.prod_dot h.formula
      ((Set.inter_subset_inter (seen_active a (h.col hA)) (seen_active c hu)).trans (h.within.trans heq.ge))
      (fun Y => mem_perp'.mp (h.z_sub hu) _ (cols_sends le_rfl hA Y))
  obtain ⟨_,⟨C,hC,rfl⟩,he⟩ := hh
  exact ⟨_,hC,he⟩

theorem on_g : ∃ l ∈ ((seen a X)), l ∈ g := by
  by_contra! hh
  have ht : ((seen a X)) ⊆ ((s \ u)) := fun l hl => ⟨(h.subset hl).1,fun hu => (h.subset hl).2 ⟨hu,hh l hl⟩⟩
  have := (Set.ncard_mono ht).trans h.at_most_four
  have := h.seven;unfold wt at *;omega

theorem narrow : finrank F₃ ((perp (hull c (seen a X))) ⊓ perp (byCols P) : Family F₃) ≤ 2 := by
  have he : ((perp (hull c (seen a X))) ⊓ perp (byCols P) : Family F₃) < perp (byCols P) := by
    refine lt_of_le_not_ge inf_le_right fun hs => ?_
    obtain ⟨l,hl,hg⟩ := h.on_g
    obtain ⟨_,_,_,_,_,A,ha,ha'⟩ := h.covered
    exact ha' hg (mem_perp_hull.mp (hs (h.annihilator ha)).1 _ hl)
  have := finrank_lt_finrank_of_lt he
  have := perp_dim (byCols P);have := h.six;omega

theorem split (hp : p ∈ P) (hp' : p ∉ cPart X) : cPart X ⊔ F₃ ∙ p = P := by
  refine eq_of_le_of_finrank_eq (sup_le (cPart_le.mpr h.inside_x)
    ((span_singleton_le_iff_mem _ _).mpr hp)) ?_
  rw [dim_extend hp',h.line_x,h.plane]

theorem push (hp : p ∈ P) (hp' : p ∉ cPart X) : 2 ≤ finrank F₃ ((perp (hull c (seen a X))).map (evalColumn p)) := by
  have hh : (perp (hull c (seen a X))) ⊓ (evalColumn p).ker ≤ (perp (hull c (seen a X))) ⊓ perp (byCols P) := by
    rintro A ⟨ha,hz⟩
    refine ⟨ha,?_⟩
    rw [perp_cols]
    apply mem_rows.mpr
    intro l
    have hl := sup_le (mul_zero_columns.mp (perp_cols_mul (h.z_sub ha) (columns X)))
      ((span_singleton_le_iff_mem _ _).mpr (show p ∈ A.mulVecLin.ker from hz))
    rw [h.split hp hp'] at hl
    exact fun q hq => congrFun (show A *ᵥ q = 0 from hl hq) l
  have := (finrank_mono hh).trans h.narrow
  have := dim_map (evalColumn p) (perp (hull c (seen a X)))
  have := dim_perp_hull c (seen a X);have := h.c_five;omega

theorem commute {U V D : M F₃}
    (hu : U ∈ (perp (hull c (seen a X)))) (hv : V ∈ (perp (hull c (seen a X))))
    (ht : ((s \ seen a X)) ⊆ seen c Z) (hC : C ∈ (byCols P)) (hD : D ∈ (byCols P))
    (he : words c ((s \ seen a X)) Z * words a ((s \ seen a X)) C = words c ((s \ seen a X)) U * words a ((s \ seen a X)) A)
    (hf : words c ((s \ seen a X)) Z * words a ((s \ seen a X)) D = words c ((s \ seen a X)) V * words a ((s \ seen a X)) A) :
    V * C = U * D := by
  have hh : words c ((s \ seen a X)) V * words a ((s \ seen a X)) C = words c ((s \ seen a X)) U * words a ((s \ seen a X)) D := by
    have hw : words c ((s \ seen a X)) Z * (words c ((s \ seen a X)) V * words a ((s \ seen a X)) C) =
        words c ((s \ seen a X)) Z * (words c ((s \ seen a X)) U * words a ((s \ seen a X)) D) := by
      rw [mul_left_comm,he,mul_left_comm (words c ((s \ seen a X)) Z),hf,mul_left_comm]
    exact funext fun l => mul_left_cancel₀ (show words c ((s \ seen a X)) Z l ≠ 0 from ht l.property) (congrFun hw l)
  have he : V * C - U * D ∈ perp (⊤ : Family F₃) := by
    refine mem_perp.mpr fun Y _ => ?_
    have h₁ := h.formula.inter_dot
      ((Set.inter_subset_inter (seen_active a hC) (seen_active c hv)).trans h.within) Y
    have h₂ := h.formula.inter_dot
      ((Set.inter_subset_inter (seen_active a hD) (seen_active c hu)).trans h.within) Y
    rw [hh, h₂] at h₁
    rw [sub_mul,trace_sub,← trace_mul_cycle C,← trace_mul_cycle D,h₁,sub_self]
  have h0 : perp (⊤ : Family F₃) = ⊥ := Submodule.finrank_eq_zero.mp
    (by have := perp_dim (⊤ : Family F₃);rw [finrank_top,dimM] at this;omega)
  exact sub_eq_zero.mp (h0.le he)

theorem low_image (hu : A ∈ (perp (hull c (seen a X)))) : finrank F₃ (P.map A.mulVecLin) ≤ 1 := by
  have hh := finrank_mono (le_inf (cPart_le.mpr h.inside_x)
    (mul_zero_columns.mp (perp_cols_mul (h.z_sub hu) (columns X))))
  have hd := dim_map A.mulVecLin P;rw [h.plane] at hd;rw [h.line_x] at hh;omega

theorem keep (hz : Z ∈ perp (byCols P)) (ht : ((s \ seen a X)) ⊆ seen c Z) (hz' : Z ∈ (perp (hull c (seen a X))))
    (hA : A ∈ (byCols (cPart X))) (hu : B ∈ (perp (hull c (seen a X)))) :
    ∃ C ∈ (byCols (cPart X)), words c ((s \ seen a X)) Z * words a ((s \ seen a X)) C = words c ((s \ seen a X)) B * words a ((s \ seen a X)) A := by
  obtain ⟨C,hC,he⟩ := h.lift rfl hz ht hz' hA hu
  refine ⟨C,cPart_le.mp ?_,he⟩
  rintro p ⟨q,rfl⟩
  by_contra hn
  have hh : (perp (hull c (seen a X))).map (evalColumn (C *ᵥ q)) ≤ P.map B.mulVecLin := by
    rintro _ ⟨V,hV,rfl⟩
    obtain ⟨D,hD,hf⟩ := h.lift rfl hz ht hz' hA hV
    refine ⟨D *ᵥ q,column_value hD _,?_⟩
    change B *ᵥ D *ᵥ q = V *ᵥ C *ᵥ q
    rw [mulVec_mulVec,mulVec_mulVec,h.commute hu hV ht hC hD he hf]
  have hi := h.push (column_value hC q) hn
  exact absurd (hi.trans ((finrank_mono hh).trans (h.low_image hu))) (by decide)

theorem keep_rank (hz : Z ∈ perp (byCols P)) (ht : ((s \ seen a X)) ⊆ seen c Z) (hz' : Z ∈ (perp (hull c (seen a X))))
    (hd : d ⊆ ((s \ seen a X))) :
    finrank F₃ (relations a c (byCols (cPart X)) (perp (hull c (seen a X))) d) ≤ readWidth a (byCols (cPart X)) d := by
  have hh : relations a c (byCols (cPart X)) (perp (hull c (seen a X))) d ≤ rawWord a c (byCols (cPart X)) d Z := by
    refine iSup_le fun U => iSup_le fun hU => ?_
    rintro _ ⟨_,⟨A,hA,rfl⟩,rfl⟩
    obtain ⟨C,hC,he⟩ := h.keep hz ht hz' hA hU
    exact ⟨_,⟨C,hC,rfl⟩,funext fun l => congrFun he ⟨l,hd l.property⟩⟩
  exact (finrank_mono hh).trans (raw_size _ _ (hd.trans ht)).le

omit h [Fintype I] in
theorem sub_p : (perp (hull b (s \ seen a X))) ≤ ((perp (byRows (normal (leftDirs (perp (hull b (s \ seen a X)))))))) := by
  rw [perp_rows,normal_normal];exact left_min.mp le_rfl

omit h [Fintype I] in
theorem target (hp : p ∈ P) (hB : B ∈ ((perp (byRows (normal (leftDirs (perp (hull b (s \ seen a X)))))))))
    (he : ∀ A ∈ (byCols P), ∀ U ∈ (perp (hull c (seen a X))), trace (A * B * U) = 0) : B ∈ ((rectangle (leftDirs (perp (hull b (s \ seen a X)))) (normal ((perp (hull c (seen a X))).map (evalColumn p))))) := by
  rw [perp_rows,normal_normal] at hB
  refine ⟨hB,?_⟩
  change B ∈ byRows (normal ((perp (hull c (seen a X))).map (evalColumn p)))
  rw [← rPart_le]
  apply le_trans (show rPart B ≤ normal (normal (rPart B)) by rw [normal_normal])
  have hn : ∀ {P Q : Lines F₃}, P ≤ Q → normal Q ≤ normal P := fun {_ _} hp _ hv _ hw => hv _ (hp hw)
  apply hn
  rw [← AtPort.ker_eq]
  rintro _ ⟨U,hU,rfl⟩
  change B *ᵥ U *ᵥ p = 0
  rw [mulVec_mulVec]
  have hu : B * U ∈ perp (byCols P) := by
    refine mem_perp'.mpr fun A hA => ?_
    rw [← mul_assoc];exact he A hA U hU
  have hh := perp_cols_mul hu (dy_cols hp p)
  by_cases hn : p = 0
  · rw [hn,mulVec_zero]
  rw [dy,mul_vecMulVec] at hh
  exact by_contra fun hp => dy_ne hp hn hh

theorem detects (hB : B ∈ ((perp (byRows (normal (leftDirs (perp (hull b (s \ seen a X))))))))) (he : ∀ A ∈ (byCols P), ∀ U ∈ (perp (hull c (seen a X))), trace (A * B * U) = 0) :
    B ∈ (perp (hull b (s \ seen a X))) := by
  obtain ⟨p,hp,hp'⟩ := h.new_axis
  have hl : (perp (hull b (s \ seen a X))) ≤ ((rectangle (leftDirs (perp (hull b (s \ seen a X)))) (normal ((perp (hull c (seen a X))).map (evalColumn p))))) := by
    intro V hV
    refine target hp (sub_p hV) fun A hA U hU => ?_
    rw [← h.formula.inter_dot ((Set.inter_subset_inter (seen_active a hA) (seen_active c hU)).trans h.within)]
    have hz : ∀ t : Set I, t ⊆ s \ seen a X → words b t V = 0 := fun _ h => funext fun l => mem_perp_hull.mp hV _ (h l.property)
    rw [hz _ le_rfl]
    exact @zero_dotProduct _ F₃ (@Subtype.fintype I (Membership.mem (s \ seen a X)) (fun k => Classical.propDecidable _) _) _ _
  have hh : (perp (hull b (s \ seen a X))) = ((rectangle (leftDirs (perp (hull b (s \ seen a X)))) (normal ((perp (hull c (seen a X))).map (evalColumn p))))) := by
    refine eq_of_le_of_finrank_le hl ?_
    rw [h.dim_w,rect_dim h.plane_w]
    have := normal_dim ((perp (hull c (seen a X))).map (evalColumn p))
    have := h.push hp hp';omega
  rw [hh];exact target hp hB he

theorem point : ∃ U ∈ ((rectangle P (normal (leftDirs (perp (hull b (s \ seen a X))))))), U ≠ 0 ∧
    0 < readWidth b ((perp (byRows (normal (leftDirs (perp (hull b (s \ seen a X)))))))) (((s \ seen a X)) \ seen a U) ∧ ((s \ seen a X)) \ seen a U ⊆ active a (byCols (cPart X)) := by
  obtain ⟨p,hp,hp'⟩ := nonzero_of_dim h.line_x.ge
  obtain ⟨q,hq,hq'⟩ := nonzero_of_dim h.ray.row.ge
  have hx : dy p q ∈ (byCols (cPart X)) := dy_cols hp _
  have hr : dy p q ∈ ((rectangle P (normal (leftDirs (perp (hull b (s \ seen a X))))))) := ⟨h.col hx,dy_rows hq _⟩
  have hh : ¬seen a (dy p q) ⊆ (active b ((perp (byRows (normal (leftDirs (perp (hull b (s \ seen a X)))))))))ᶜ := by
    rw [← read_zero];have := h.ray.any hr (dy_ne hp' hq');omega
  obtain ⟨l,hl,hl'⟩ := Set.not_subset.mp hh
  have hd : readWidth a ((rectangle P (normal (leftDirs (perp (hull b (s \ seen a X))))))) {l} < finrank F₃ ((rectangle P (normal (leftDirs (perp (hull b (s \ seen a X))))))) := by
    have := read_le a ((rectangle P (normal (leftDirs (perp (hull b (s \ seen a X))))))) {l};rw [Set.ncard_singleton] at this;rw [h.ray.dim];omega
  obtain ⟨U,hU,hu,hv⟩ := AtRead.proper hd
  have hn : l ∉ seen a U := fun ht => ht (mem_perp_hull.mp hv _ rfl)
  have he := (apart_by_index hu hl hn).seen_union h.ray.dim hr hU a
  rw [h.ray.support] at he
  refine ⟨U,hU,hu,Nat.pos_of_ne_zero fun hw => hl' ((read_zero _ _ _).mp hw
    ⟨he.le (.inl hl),hn⟩),?_⟩
  exact fun k hk => seen_active a hx ((he.ge hk.1).resolve_right hk.2)

end AtRow

/-- A nonempty part of the complementary pencil on which the projected second input
has positive rank. The third input contains a test visible on the whole pencil. -/
structure AtCell (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (g : Set I) (X Z : M F₃) (d : Set I) : Prop
    extends AtRow a b c Z₀ i P s u T g X where
  z_left : Z ∈ perp (byCols P)
  z_free : Z ∈ (perp (hull c (seen a X)))
  cover_z : ((s \ seen a X)) ⊆ seen c Z
  part : d ⊆ ((s \ seen a X))
  live : d ⊆ active a (byCols (cPart X))
  occurs : 0 < readWidth b (((perp (byRows (normal (leftDirs (perp (hull b (s \ seen a X)))))) ⊓ perp (hull b ((s \ seen a X) \ d))) : Family F₃)) d
  short : d.ncard ≤ 2 * readWidth b (((perp (byRows (normal (leftDirs (perp (hull b (s \ seen a X)))))) ⊓ perp (hull b ((s \ seen a X) \ d))) : Family F₃)) d + 1

theorem AtRow.cell (h : AtRow a b c Z₀ i P s u T g X)
    (hz : Z ∈ perp (byCols P)) (ht : ((s \ seen a X)) ⊆ seen c Z) (hz' : Z ∈ (perp (hull c (seen a X)))) :
    ∃ d, AtCell a b c Z₀ i P s u T g X Z d := by
  obtain ⟨U,hU,hu,hp,ha⟩ := h.point
  generalize he : ((s \ seen a X)) \ seen a U = d at *
  have hv := (seen_active a hU).trans h.ray.support.le
  have hh := h.ray.parts h.twelve h.b_rank hU hu he.symm
  have hw := read_drop b ((perp (byRows (normal (leftDirs (perp (hull b (s \ seen a X)))))))) ((s \ seen a X)) (((s \ seen a X)) \ d)
  rw [(h.ray.exact_at h.twelve h.b_rank).2.1,Set.sdiff_sdiff_cancel_left
    (show d ⊆ ((s \ seen a X)) from he.ge.trans Set.sdiff_subset)] at hw
  have hh' : ((s \ seen a X)) \ d = seen a U := by rw [← he,Set.sdiff_sdiff_cancel_left hv]
  have hk : readWidth b ((perp (byRows (normal (leftDirs (perp (hull b (s \ seen a X)))))))) d ≤ readWidth b (((perp (byRows (normal (leftDirs (perp (hull b (s \ seen a X)))))) ⊓ perp (hull b ((s \ seen a X) \ d))) : Family F₃)) d := by
    have := read_mono b ((perp (byRows (normal (leftDirs (perp (hull b (s \ seen a X)))))))) hh'.le
    omega
  exact ⟨d,⟨h,hz,hz',ht,he.ge.trans Set.sdiff_subset,ha,hp.trans_le hk,
    (hh.2.2 hp).trans (by omega)⟩⟩

namespace AtCell

variable (h : AtCell a b c Z₀ i P s u T g X Z d)
include h

theorem scalar (ht : t ⊆ d) (hr : readWidth c (perp (hull c (seen a X))) t ≤ 1) (hB : B ∈ (perp (hull c (seen a X)))) :
    ∃ r : F₃, B - r • Z ∈ perp (hull c t) := by
  rcases t.eq_empty_or_nonempty with rfl | ⟨l,hl⟩
  · exact ⟨0,mem_perp_hull.mpr fun _ hl => False.elim hl⟩
  have hn : words c t Z ≠ 0 := fun hh => h.cover_z (h.part (ht hl)) (congrFun hh ⟨l,hl⟩)
  have he : F₃ ∙ (words c t Z) = (perp (hull c (seen a X))).map (words c t) :=
    eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr ⟨Z,h.z_free,rfl⟩)
      (by rw [finrank_span_singleton hn];exact hr)
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (he.ge (show words c t B ∈ (perp (hull c (seen a X))).map (words c t) from ⟨B,hB,rfl⟩))
  have hz : words c t (B - r • Z) = 0 := by rw [map_sub,map_smul,hr,sub_self]
  exact ⟨r,mem_perp_hull.mpr fun k hk => congrFun hz ⟨k,hk⟩⟩

theorem vanishes (hB : B ∈ (((perp (byRows (normal (leftDirs (perp (hull b (s \ seen a X)))))) ⊓ perp (hull b ((s \ seen a X) \ d))) : Family F₃))) (hb : B ∈ perp (hull b (d \ t))) (hA : A ∈ (byCols P))
    (hu : C ∈ (perp (hull c (seen a X)))) (hv : C ∈ perp (hull c t)) : trace (A * B * C) = 0 := by
  rw [h.formula]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_contra hn
  obtain ⟨hp,hq⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨ha,hb'⟩ := mul_ne_zero_iff.mp hp
  have hk := h.within (show k ∈ active a (byCols P) ∩ active c (perp (hull c (seen a X))) from ⟨⟨A,hA,ha⟩,⟨C,hu,hq⟩⟩)
  by_cases hd : k ∈ d
  · exact hb' (mem_perp_hull.mp hb k ⟨hd,fun h => hq (mem_perp_hull.mp hv _ h)⟩)
  · exact hb' (mem_perp_hull.mp hB.2 k ⟨hk,hd⟩)

theorem remove (ht : t ⊆ d) (hr : readWidth c (perp (hull c (seen a X))) t ≤ 1) :
    readWidth b (((perp (byRows (normal (leftDirs (perp (hull b (s \ seen a X)))))) ⊓ perp (hull b ((s \ seen a X) \ d))) : Family F₃)) d ≤ readWidth b (((perp (byRows (normal (leftDirs (perp (hull b (s \ seen a X)))))) ⊓ perp (hull b ((s \ seen a X) \ d))) : Family F₃)) (d \ t) := by
  have hh : (((perp (byRows (normal (leftDirs (perp (hull b (s \ seen a X)))))) ⊓ perp (hull b ((s \ seen a X) \ d))) : Family F₃)) ⊓ perp (hull b (d \ t)) ≤ (((perp (byRows (normal (leftDirs (perp (hull b (s \ seen a X)))))) ⊓ perp (hull b ((s \ seen a X) \ d))) : Family F₃)) ⊓ perp (hull b d) := by
    intro B hB
    refine ⟨hB.1,perp_anti (hull_mono b h.part) (h.detects hB.1.1 ?_)⟩
    intro A hA U hU
    obtain ⟨r,hz⟩ := h.scalar ht hr hU
    have hu := h.vanishes hB.1 hB.2 hA (sub_mem hU (smul_mem _ r h.z_free)) hz
    rw [mul_sub,trace_sub,mul_smul_comm,trace_smul,
      mem_perp'.mp h.z_left _ (cols_sends le_rfl hA B),smul_zero,sub_zero] at hu
    exact hu
  have := finrank_mono hh;have := read_sum b (((perp (byRows (normal (leftDirs (perp (hull b (s \ seen a X)))))) ⊓ perp (hull b ((s \ seen a X) \ d))) : Family F₃)) d;have := read_sum b (((perp (byRows (normal (leftDirs (perp (hull b (s \ seen a X)))))) ⊓ perp (hull b ((s \ seen a X) \ d))) : Family F₃)) (d \ t);omega

theorem two_c : 2 ≤ readWidth c (perp (hull c (seen a X))) d := by
  by_contra! hn
  have hh := (h.remove (Set.Subset.refl d) (by omega)).trans (read_le _ _ _)
  rw [Set.sdiff_self,Set.ncard_empty] at hh
  exact h.occurs.not_ge hh

theorem two_a : readWidth a (byCols (cPart X)) d ≤ 2 := by
  have hx : X ∈ (byCols (cPart X)) ⊓ perp (hull a d) :=
    ⟨columns X,mem_perp_hull.mpr fun k hk => by_contra (h.part hk).2⟩
  have hn : X ≠ 0 := by intro he;have := h.rank_x;rw [he,rank_zero] at this;omega
  have hh := finrank_mono ((span_singleton_le_iff_mem _ _).mpr hx)
  rw [finrank_span_singleton hn] at hh
  have he := read_sum a (byCols (cPart X)) d
  rw [cols_dim,h.line_x] at he;omega

theorem compare (ht : t ⊆ d) (hn : t.Nonempty) :
    0 < readWidth a (byCols (cPart X)) t ∧ readWidth c (perp (hull c (seen a X))) t ≤ readWidth a (byCols (cPart X)) t := by
  obtain ⟨l,hl⟩ := hn
  refine ⟨Nat.pos_of_ne_zero fun he => (read_zero _ _ _).mp he hl (h.live (ht hl)),?_⟩
  have hh := AtRead.rel_lower c a (perp (hull c (seen a X))) (byCols (cPart X)) (ht.trans h.live)
  rw [AtRead.swap] at hh
  exact hh.trans (h.keep_rank h.z_left h.cover_z h.z_free (ht.trans h.part))

theorem split : ∃ t ⊆ d, readWidth c (perp (hull c (seen a X))) t ≤ 1 ∧ readWidth c (perp (hull c (seen a X))) (d \ t) ≤ 1 := by
  obtain ⟨U,hU,h₁,h₂⟩ := AtRead.some_split h.two_c
  generalize he : d \ seen c U = t at *
  have ht := he.ge.trans Set.sdiff_subset
  have hf := h.part.trans (h.cover_z.trans (seen_active c h.z_free))
  have := AtRead.part_cut hf (h.keep_rank h.z_left h.cover_z h.z_free h.part) hU he.symm
  have := h.two_a;have := h.compare ht h₁;have := h.compare Set.sdiff_subset h₂
  exact ⟨t,ht,by omega,by omega⟩

theorem side (ht : t ⊆ d) (hr : readWidth c (perp (hull c (seen a X))) t ≤ 1) :
    readWidth b (((perp (byRows (normal (leftDirs (perp (hull b (s \ seen a X)))))) ⊓ perp (hull b ((s \ seen a X) \ d))) : Family F₃)) d + 1 ≤ (d \ t).ncard := by
  have hs : active a ((rectangle P (normal (leftDirs (perp (hull b (s \ seen a X))))))) ∩ active b (((perp (byRows (normal (leftDirs (perp (hull b (s \ seen a X)))))) ⊓ perp (hull b ((s \ seen a X) \ d))) : Family F₃)) ∩ active c ((((perp (hull c (seen a X))) ⊓ perp (hull c t)) : Family F₃)) ⊆ d \ t := by
    rintro k ⟨⟨ha,hb⟩,hc⟩
    refine ⟨by_contra fun hn => ?_,perp_scope c t (active_mono c inf_le_right hc)⟩
    exact perp_scope b (((s \ seen a X)) \ d) (active_mono b inf_le_right hb) ⟨h.ray.support.le ha,hn⟩
  have hc := read_drop c (perp (hull c (seen a X))) d t
  have hd := AtRead.triple h.formula hs
    (Set.sdiff_subset.trans (h.part.trans h.ray.support.ge)) (by
      intro A hA B hB U _
      have hh := hB.1
      rw [perp_rows] at hh
      rw [perp_cols_mul (show A ∈ perp (byCols (normal ((normal (leftDirs (perp (hull b (s \ seen a X)))))))) by rw [perp_cols,normal_normal];exact hA.2)
        hh,zero_mul,trace_zero])
  have := h.two_c;have := h.remove ht hr;omega

theorem impossible : False := by
  obtain ⟨t,ht,h₁,h₂⟩ := h.split
  have hh := h.side Set.sdiff_subset h₂
  rw [Set.sdiff_sdiff_cancel_left ht] at hh
  have := h.side ht h₁
  have := Set.ncard_sdiff_add_ncard_of_subset ht
  have := h.short;omega

end AtCell

namespace AtGroup

variable (h : AtGroup a b c Z₀ i P s u T g)
include h

theorem private_word (hw : readWidth a (byCols P) ((u \ g)) ≤ 5) :
    ∃ X ∈ (byCols P), X ≠ 0 ∧ ((seen a X)) ⊆ ((s \ (u \ g))) ∧ 7 ≤ wt a X := by
  obtain ⟨X,hx,hx',hm⟩ := AtRead.proper (hw.trans_lt (by rw [h.six];decide))
  refine ⟨X,hx,hx',((seen_active a (show X ∈ omitOn a (byCols P) ((u \ g)) from ⟨hx,hm⟩)).trans (h.shortened _)),?_⟩
  have hh := h.formula.weight X
  by_contra! hsmall
  have hr : X.rank = 1 := by
    have := rank_nonzero hx'
    by_contra hn
    exact hsmall.not_ge (h.seven_or_more hx (by omega))
  have hd := h.caps.dyad_width h.formula h.length hr
  have := h.six_weight hx hx';dsimp only at hd;unfold wt at *;omega

theorem no_seven (hw : readWidth a (byCols P) ((u \ g)) ≤ 5) : ((s \ (u \ g))).ncard = 8 := by
  obtain ⟨X,hx,hx',hs,h₇⟩ := h.private_word hw
  have hh := h.estimate;dsimp only at hh
  have := h.zone;have := h.eight;have := h.five_rest
  have he := Set.ncard_mono hs;unfold wt at h₇
  by_contra hn
  have hm : wt a X = 7 := by unfold wt;omega
  have hr : ((s \ seen a X)) = ((u \ g)) := by
    rw [Set.eq_of_subset_of_ncard_le hs (by omega),Set.sdiff_sdiff_cancel_left
      (Set.sdiff_subset.trans h.sub)]
  have hw' : 2 ≤ finrank F₃ (perp (hull b (s \ seen a X))) := by rw [hr];omega
  have hrx : X.rank = 1 := by
    by_contra hn'
    have hw := h.formula.weight X
    have := rank_nonzero hx'
    have := h.seven_private hx (by unfold wt at *;omega) hm hs
    omega
  have hj : AtRow a b c Z₀ i P s u T g X := ⟨h,hx,hrx,hm,hs,hw'⟩
  obtain ⟨Z,hZ,_,hz,_⟩ := h.covered
  rw [mask_seen] at hz
  obtain ⟨d,hc⟩ := hj.cell (h.annihilator hZ)
    (hr.le.trans (hz.ge.trans Set.inter_subset_right)) (mem_perp_hull.mpr fun k hk =>
      by_contra fun hp => (hs hk).2 (hz.le ⟨(hs hk).1,hp⟩))
  exact hc.impossible

theorem with_atom : (((u \ g)ᶜ)).ncard = 3 + ((s \ (u \ g))).ncard := by
  have := Set.ncard_sdiff_add_ncard_of_subset (show ((u \ g)) ⊆ s from Set.sdiff_subset.trans h.sub)
  have := ncard_parts ((u \ g));have := h.outside;have := h.length;have := ncard_parts s;have := h.inside;omega

omit h in
theorem combined : readWidth a (byCols P) ((s \ (u \ g))) ≤ readWidth a (byCols P) g + ((s \ u)).ncard := by
  have hh : ((s \ (u \ g))) ⊆ g ∪ ((s \ u)) := fun l hl => or_iff_not_imp_left.mpr fun hn => ⟨hl.1,fun hu => hl.2 ⟨hu,hn⟩⟩
  exact ((read_mono a (byCols P) hh).trans (read_union a (byCols P) _ _)).trans (Nat.add_le_add_left (read_le _ _ _) _)

theorem low : readWidth a (byCols P) ((s \ (u \ g))) + readWidth a (byCols P) ((u \ g)) ≤ 11 := by
  have := h.ceiling;have := h.at_most_one;have := h.bounds;have := combined (s := s) (u := u) (g := g) (a := a) (P := P);omega

theorem dichotomy : ((s \ (u \ g))).ncard ≤ 6 ∨ ((s \ (u \ g))).ncard = 8 ∧ readWidth a (byCols P) ((u \ g)) = 5 := by
  by_cases hn : readWidth a (byCols P) ((u \ g)) ≤ 5
  · exact .inr ⟨h.no_seven hn,hn.antisymm h.five_rest⟩
  left
  by_contra! hbig
  have hh := h.estimate;dsimp only at hh
  have := h.at_most_three;have := h.zone
  have hv := Near.columns_bound (t := ((u \ g))) h.formula h.plane h.outer.le
  have hp : finrank F₃ ((leftDirs (perp (hull b (u \ g))))) ≤ 2 := by change 2 * finrank F₃ ((leftDirs (perp (hull b (u \ g))))) ≤ _ at hv;have := h.low;omega
  obtain ⟨Q,hq,hl⟩ := AtCaps.in_plane hp
  have := (h.caps.block h.formula.cycle hq (left_min.mp hl) (perp_scope b ((u \ g)))).1 (by omega)
  have := h.with_atom;omega

end AtGroup

/-- A block triple with short rank at least eight and only one atom direction. -/
structure AtTall (a b c : I → M F₃) (P : Lines F₃) (s : Set I)
    (S : Family F₃) (X : M F₃) : Prop where
  caps : AtCaps I
  formula : Formula a b c
  length : Fintype.card I ≤ 22
  plane : finrank F₃ P = 2
  block : S ≤ (byCols P)
  dim : finrank F₃ S = 3
  scope : active a S = s
  size : s.ncard = 11
  wide : 8 ≤ width c s
  atom : X ∈ S
  dyad : X.rank = 1
  three : wt a X = 3
  lone : ∀ Y ∈ S, Apart F₃ X Y → 5 ≤ wt a Y

namespace AtTall

variable (h : AtTall a b c P s S X)
include h

theorem sub (hy : Y ∈ S) : seen a Y ⊆ s := (seen_active a hy).trans h.scope.le

theorem long : width b s = 9 := by
  have hh := h.formula.computes h.scope.le
  by_cases he : finrank F₃ (rightDirs S) = 3
  · exact hh.right_full he
  have hd := (rightDirs S).finrank_le
  rw [dimV] at hd
  obtain ⟨Q,hq,hl⟩ := AtCaps.in_plane (show finrank F₃ (rightDirs S) ≤ 2 by omega)
  have hc := (three_lb I h.plane h.block h.dim.ge).joint hh h.scope.ge h.block (right_min.mp le_rfl)
  rw [h.size,h.plane] at hc
  have hw : hull b s ≤ byRows Q := by
    refine le_trans (eq_of_le_of_finrank_le hh.right_dirs ?_).ge (rows_sub hl)
    rw [rows_dim,← width];have := h.wide;omega
  have := h.caps.physical h.formula.cycle hq hw;have := h.size;omega

theorem nz_b (hi : i ∈ s) : b i ≠ 0 := by
  intro he
  have hh : active (fun k => if k = i then 0 else a k) S ⊆ s \ {i} := by
    rintro k ⟨A,hA,hk⟩
    have hn : k ≠ i := by rintro rfl;simp [seen] at hk
    simp [seen,hn] at hk
    exact ⟨h.sub hA hk,hn⟩
  have ht := (h.caps.block (h.formula.erase_zero he) h.plane h.block hh).1 h.dim.ge
  rw [Set.ncard_sdiff_singleton_of_mem hi,h.size] at ht;omega

theorem excess : 2 ≤ readWidth c ((perp (byCols P))) s := by
  have hh := Splice.read_defect c ((perp (byCols P))) s
  rw [perp_perp] at hh
  have hd := finrank_mono (inf_le_right (a := hull c s) (b := (byCols P)))
  rw [cols_dim,h.plane] at hd
  have := h.wide;omega

theorem two : finrank F₃ (ann (words b s).range) = 2 := by
  have hh := ann_dim (words b s).range
  rw [Set.fintypeCard_eq_ncard,show finrank F₃ (words b s).range = width b s from read_rank _ _,
    h.long,h.size] at hh;omega

theorem rel : ((relations a c S (perp (byCols P)) s)) = ann (words b s).range := by
  refine eq_of_le_of_finrank_le ?_ ?_
  · refine iSup_le fun Z => iSup_le fun hZ => ?_
    rintro _ ⟨_,⟨A,hA,rfl⟩,rfl⟩
    rw [scale,LinearMap.mulLeft_apply]
    exact AtSolo.prod_dot h.formula (Set.inter_subset_left.trans (h.sub hA))
      (fun B => mem_perp'.mp hZ _ (cols_sends h.block hA B))
  · rw [h.two,AtRead.swap]
    exact h.excess.trans (AtRead.rel_lower c a _ _ h.scope.ge)

theorem true_x (hi : i ∈ ((seen a X))) : c i ∈ (byCols (cPart X)) := by
  rw [← h.formula.left_at_min (X := X) (by rw [h.dyad,h.three])]
  exact mem_hull _ hi

theorem quiet (hi : i ∈ ((seen a X))) : i ∉ active c ((perp (byCols P))) :=
  inactive.mpr (by rw [perp_perp];exact cols_sub (cPart_le.mpr (h.block h.atom)) (h.true_x hi))

theorem vanish (hi : i ∈ ((seen a X))) (hi' : i ∈ s) {w : s → F₃} (hw : w ∈ ann (words b s).range) :
    w ⟨i,hi'⟩ = 0 := by
  have hh : ((relations a c S (perp (byCols P)) s)) ≤ (LinearMap.proj (R := F₃) (φ := fun _ : s => F₃) ⟨i,hi'⟩).ker := by
    refine iSup_le fun Z => iSup_le fun hZ => ?_
    rintro _ ⟨_,⟨A,hA,rfl⟩,rfl⟩
    change trace (c i * Z) * trace (a i * A) = 0
    exact mul_eq_zero_of_left (by_contra fun hn => h.quiet hi ⟨Z,hZ,hn⟩) _
  exact hh (h.rel.ge hw)

theorem nz_c (hi : i ∈ ((seen a X))) : c i ≠ 0 := by
  intro he
  have hh : hull c ((seen a X)) ≤ hull c (((seen a X)) \ {i}) := by
    refine hull_le.mpr fun k hk => ?_
    by_cases hn : k = i
    · rw [hn,he];exact zero_mem _
    exact mem_hull _ ⟨hk,hn⟩
  have hd := (finrank_mono hh).trans (width_le c _)
  rw [← width,Near.independent h.formula h.dyad h.three,Set.ncard_sdiff_singleton_of_mem hi] at hd
  have := h.three;unfold wt at *;omega

theorem separate (hy : Y ∈ S) (hr : Y.rank = 1) (ha : Apart F₃ X Y)
    (ht : (((seen a X)) ∪ seen a Y).ncard ≤ 9) : Disjoint ((seen a X)) (seen a Y) := by
  have hn : cPart X ≠ cPart Y := by
    intro he
    have hl := sup_le ((span_singleton_le_iff_mem _ _).mpr (columns X))
      ((span_singleton_le_iff_mem _ _).mpr (show Y ∈ (byCols (cPart X)) by rw [he];exact columns _))
    have hh := h.caps.pencil h.formula ((cPart_dim _).trans h.dyad) hl ha.dim.ge
      (ha.seen_union ha.dim (mem_sup_left (mem_span_singleton_self _))
        (mem_sup_right (mem_span_singleton_self _)) a).symm
    omega
  refine Set.disjoint_left.mpr fun i hi hi' => h.nz_c hi (Submodule.disjoint_def.mp
    (AtCaps.columns_meet h.dyad hr hn) _ (h.true_x hi) ?_)
  rw [← perp_perp (byCols (cPart Y))]
  refine mem_perp.mpr fun Z hZ => ?_
  have hw := AtSolo.prod_dot h.formula
    (show seen a Y ∩ seen c Z ⊆ s from Set.inter_subset_left.trans (h.sub hy))
    (fun B => mem_perp'.mp hZ _ (cols_sends le_rfl (columns Y) B))
  exact (mul_eq_zero.mp (h.vanish hi (h.sub hy hi') hw)).resolve_right hi'

theorem split (ht : T ≤ S) (hd : finrank F₃ T = 2) (hs : (active a T).ncard ≤ 9) :
    ∃ Y ∈ T, ∃ Z ∈ T, Y.rank = 1 ∧ Z.rank = 1 ∧ Apart F₃ Y Z := by
  by_cases he : (active a T).ncard = 9
  · exact h.caps.split_nine h.formula h.plane (ht.trans h.block) hd rfl he
  have hh := (h.formula.computes (Set.Subset.refl (active a T))).right_dim
  have := width_le b (active a T)
  obtain ⟨Q,hq,hl⟩ := AtCaps.in_plane (show finrank F₃ (rightDirs T) ≤ 2 by omega)
  exact h.caps.split h.formula h.plane hq (le_inf (ht.trans h.block) (right_min.mp hl))
    hd (Set.Subset.refl _) (by omega)

theorem five (ht : T ≤ S) (hd : finrank F₃ T = 2) (hs : (active a T).ncard ≤ 9)
    (hx : X ∈ T) :
    ∃ Y ∈ T, Y.rank = 1 ∧ wt a Y = 5 ∧ Disjoint ((seen a X)) (seen a Y) ∧ ((seen a X)) ∪ seen a Y = active a T := by
  obtain ⟨Y,hY,hr,ha⟩ : ∃ Y ∈ T, Y.rank = 1 ∧ Apart F₃ X Y := by
    obtain ⟨A,hA,B,hB,h₁,h₂,hab⟩ := h.split ht hd hs
    have hn : X ≠ 0 := by intro he;have := h.dyad;rw [he,rank_zero] at this;omega
    by_cases hV : A ∈ F₃ ∙ X
    · refine ⟨B,hB,h₂,hn,fun hu => ?_⟩
      have hh := finrank_mono (sup_le ((span_singleton_le_iff_mem _ _).mpr hV)
        ((span_singleton_le_iff_mem _ _).mpr hu))
      rw [hab.dim,finrank_span_singleton hn] at hh;omega
    exact ⟨A,hA,h₁,hn,hV⟩
  have hh := ha.seen_union hd hx hY a
  have hdis := h.separate (ht hY) hr ha (by rw [hh];exact hs)
  refine ⟨Y,hY,hr,?_,hdis,hh⟩
  rw [← hh,Set.ncard_union_eq hdis] at hs
  have := h.lone Y (ht hY) ha;have := h.three
  have := h.caps.dyad h.formula h.length hr;unfold wt at *;omega

theorem part (hd : d ⊆ ((s ∩ active c (perp (byCols P))))) (hr : readWidth a S d ≤ 1) (hw : width b d < d.ncard) :
    width b d + 1 = d.ncard ∧
    ∃ Y ∈ ((S ⊓ perp (hull a d) : Family F₃)), Y.rank = 1 ∧ wt a Y = 5 ∧ Disjoint ((seen a X)) (seen a Y) ∧ ((seen a X)) ∪ seen a Y = active a ((S ⊓ perp (hull a d) : Family F₃)) := by
  obtain ⟨j,hj⟩ := Set.nonempty_of_ncard_ne_zero (show d.ncard ≠ 0 by omega)
  have hh : d ⊆ s := hd.trans Set.inter_subset_left
  have hn : 0 < width b d := by
    have hu := finrank_mono ((span_singleton_le_iff_mem _ _).mpr (mem_hull b hj))
    rw [finrank_span_singleton (h.nz_b (hh hj))] at hu;exact hu
  have ha : active a ((S ⊓ perp (hull a d) : Family F₃)) ⊆ s \ d :=
    Set.subset_inter ((active_mono _ inf_le_left).trans h.scope.le)
      ((active_mono _ inf_le_right).trans (perp_scope _ _))
  have hs : (active a ((S ⊓ perp (hull a d) : Family F₃))).ncard ≤ 9 := by
    have := Set.ncard_mono ha;have := Set.ncard_sdiff_add_ncard_of_subset hh
    have := h.size;omega
  have hd' : finrank F₃ ((S ⊓ perp (hull a d) : Family F₃)) = 2 := by
    have hz : readWidth a S d ≠ 0 := fun h₀ => (read_zero _ _ _).mp h₀ hj (h.scope.ge (hh hj))
    have := read_sum a S d;have := h.dim;omega
  have hx : X ∈ ((S ⊓ perp (hull a d) : Family F₃)) := ⟨h.atom,mem_perp_hull.mpr fun k hk =>
    by_contra fun hp => h.quiet hp (hd hk).2⟩
  obtain ⟨Y,hY,hr,hy,hdis,hu⟩ := h.five inf_le_left hd' hs hx
  refine ⟨?_,Y,hY,hr,hy,hdis,hu⟩
  have he : d ∪ seen a Y ⊆ s := Set.union_subset hh (h.sub hY.1)
  have hv := width_drop b he
  rw [h.long,h.size,Set.ncard_union_eq (show Disjoint d (seen a Y) from
    Set.disjoint_left.mpr fun _ hl hl' => hl' (mem_perp_hull.mp hY.2 _ hl))] at hv
  have := width_union b d (seen a Y)
  have := h.formula.five_width h.length hr hy;unfold wt at *;omega

theorem cap (hd : d ⊆ ((s ∩ active c (perp (byCols P))))) :
    width b d + readWidth c ((perp (byCols P))) ((s ∩ active c (perp (byCols P)))) ≤ d.ncard + readWidth c ((perp (byCols P))) (((s ∩ active c (perp (byCols P)))) \ d) := by
  let V := ((perp (byCols P))) ⊓ perp (hull c (((s ∩ active c (perp (byCols P)))) \ d))
  have hs : active c V ∩ active a S ∩ active b ⊤ ⊆ d := by
    rintro k ⟨⟨hc,ha⟩,_⟩
    exact by_contra fun hn => perp_scope _ _ (active_mono _ inf_le_right hc)
      ⟨⟨h.scope.le ha,active_mono _ inf_le_left hc⟩,hn⟩
  have hh := AtRead.upper h.formula.cycle.cycle hs (by
    intro Z hZ A hA B _
    rw [← trace_mul_cycle A B Z]
    exact mem_perp'.mp hZ.1 _ (cols_sends h.block hA B))
  rw [AtRead.swap,read_top] at hh
  have := AtRead.rel_lower c a V S (hd.trans (Set.inter_subset_left.trans h.scope.ge))
  have hw := read_drop c ((perp (byCols P))) ((s ∩ active c (perp (byCols P)))) (((s ∩ active c (perp (byCols P)))) \ d)
  rw [Set.sdiff_sdiff_cancel_left hd] at hw
  change _ ≤ readWidth c V d + _ at hw
  omega

theorem upper :
    finrank F₃ (relations c a ((perp (byCols P))) S ((s ∩ active c (perp (byCols P))))) = 2 ∧ readWidth c ((perp (byCols P))) ((s ∩ active c (perp (byCols P)))) = 2 ∧
    readWidth a S ((s ∩ active c (perp (byCols P)))) = 2 := by
  have hh : finrank F₃ (relations c a ((perp (byCols P))) S ((s ∩ active c (perp (byCols P))))) ≤ 2 := by
    have hu := pull_relations (a := a) (c := c) (S := S) (T := ((perp (byCols P))))
      (show ((s ∩ active c (perp (byCols P)))) ⊆ s from Set.inter_subset_left)
    rw [AtRead.swap,← hu]
    refine (Submodule.finrank_map_le _ _).trans ?_
    rw [h.rel,h.two]
  have hc : 2 ≤ readWidth c ((perp (byCols P))) ((s ∩ active c (perp (byCols P)))) := by
    have hp := read_union c ((perp (byCols P))) (s \ ((s ∩ active c (perp (byCols P))))) ((s ∩ active c (perp (byCols P))))
    rw [Set.sdiff_union_of_subset Set.inter_subset_left,
      (read_zero _ _ _).mpr (show s \ ((s ∩ active c (perp (byCols P)))) ⊆ (active c ((perp (byCols P))))ᶜ from
        fun k hk h => hk.2 ⟨hk.1,h⟩),zero_add] at hp
    exact h.excess.trans hp
  have := AtRead.rel_lower c a ((perp (byCols P))) S (Set.inter_subset_left.trans h.scope.ge : ((s ∩ active c (perp (byCols P)))) ⊆ active a S)
  have he := AtRead.rel_lower a c S ((perp (byCols P))) (Set.inter_subset_right : ((s ∩ active c (perp (byCols P)))) ⊆ active c ((perp (byCols P))))
  rw [AtRead.swap] at he
  refine ⟨by omega,by omega,?_⟩
  have hw := h.cap (Set.Subset.refl ((s ∩ active c (perp (byCols P)))))
  rw [Set.sdiff_self,(read_zero _ _ _).mpr (Set.empty_subset _)] at hw
  by_contra hn
  have := (h.part (Set.Subset.refl ((s ∩ active c (perp (byCols P))))) (by omega) (by omega)).1;omega

theorem partition : ∃ d ⊆ ((s ∩ active c (perp (byCols P)))), ∃ A ∈ S, ((s ∩ active c (perp (byCols P)))) \ seen a A = d ∧
    width b d < d.ncard ∧ width b (((s ∩ active c (perp (byCols P)))) \ d) < (((s ∩ active c (perp (byCols P)))) \ d).ncard ∧
    readWidth a S d ≤ 1 ∧ readWidth a S (((s ∩ active c (perp (byCols P)))) \ d) ≤ 1 := by
  obtain ⟨A,hA,hp,hq⟩ := AtRead.some_split h.upper.2.2.ge
  generalize he : ((s ∩ active c (perp (byCols P)))) \ seen a A = d at *
  have hd : d ⊆ ((s ∩ active c (perp (byCols P)))) := he.ge.trans Set.sdiff_subset
  have ha := (Set.inter_subset_left.trans h.scope.ge : ((s ∩ active c (perp (byCols P)))) ⊆ active a S)
  have he' := h.upper
  have hh := AtRead.tight_parts ha (show finrank F₃ (relations c a ((perp (byCols P))) S ((s ∩ active c (perp (byCols P))))) ≤ readWidth c ((perp (byCols P))) ((s ∩ active c (perp (byCols P)))) by omega)
    hA he.symm
  have hl (t : Set I) (ht : t ⊆ ((s ∩ active c (perp (byCols P))))) (hn : t.Nonempty) :
      0 < finrank F₃ (relations c a ((perp (byCols P))) S t) ∧ readWidth c ((perp (byCols P))) t ≤ finrank F₃ (relations c a ((perp (byCols P))) S t) ∧
      readWidth a S t ≤ finrank F₃ (relations c a ((perp (byCols P))) S t) := by
    obtain ⟨i,hi⟩ := hn
    have hu := AtRead.rel_lower c a ((perp (byCols P))) S (ht.trans ha)
    refine ⟨lt_of_lt_of_le (Nat.pos_of_ne_zero fun he => (read_zero _ _ _).mp he hi (ht hi).2) hu,hu,?_⟩
    rw [AtRead.swap];exact AtRead.rel_lower a c S ((perp (byCols P))) (ht.trans Set.inter_subset_right)
  have := hl d hd hp;have := hl _ Set.sdiff_subset hq
  have := h.cap hd
  have hc := h.cap (show ((s ∩ active c (perp (byCols P)))) \ d ⊆ ((s ∩ active c (perp (byCols P)))) from Set.sdiff_subset)
  rw [Set.sdiff_sdiff_cancel_left hd] at hc
  exact ⟨d,hd,A,hA,he,by omega,by omega,by omega,by omega⟩

theorem impossible : False := by
  obtain ⟨d,hd,A,hA,he,h₁,h₂,h₃,h₄⟩ := h.partition
  obtain ⟨_,Y,hy,hr,hf,hs,_⟩ := h.part hd h₃ h₁
  obtain ⟨_,Z,hz,hr',hf',hs',_⟩ := h.part Set.sdiff_subset h₄ h₂
  have hn : Apart F₃ X Y := by
    obtain ⟨k,hk⟩ := Set.nonempty_of_ncard_ne_zero (show ((seen a X)).ncard ≠ 0 by have := h.three;unfold wt at *;omega)
    exact apart_by_index (by intro he;rw [he,rank_zero] at hr;omega) hk (Set.disjoint_left.mp hs hk)
  have he' : Apart F₃ Y Z := by
    by_contra hn'
    have hz' : Y ∈ F₃ ∙ Z := by_contra fun hp => hn' (Apart.symm
      ⟨by intro he;rw [he,rank_zero] at hr';omega,hp⟩)
    have hx : X ∈ S ⊓ perp (hull a ((s ∩ active c (perp (byCols P))))) :=
      ⟨h.atom,mem_perp_hull.mpr fun k hk => by_contra fun hp => h.quiet hp hk.2⟩
    have hu : Y ∈ S ⊓ perp (hull a ((s ∩ active c (perp (byCols P))))) := by
      refine ⟨hy.1,mem_perp_hull.mpr fun k hk => ?_⟩
      by_cases hl : k ∈ d
      · exact mem_perp_hull.mp hy.2 k hl
      exact mem_perp_hull.mp (((span_singleton_le_iff_mem _ _).mpr hz.2) hz') k ⟨hk,hl⟩
    have hh := finrank_mono (sup_le ((span_singleton_le_iff_mem _ _).mpr hx)
      ((span_singleton_le_iff_mem _ _).mpr hu))
    rw [hn.dim] at hh
    have := read_sum a S ((s ∩ active c (perp (byCols P))));have := h.upper;have := h.dim;omega
  have hh : seen a Y ∪ seen a Z ⊆ s \ ((seen a X)) :=
    Set.union_subset (fun _ hk => ⟨h.sub hy.1 hk,Set.disjoint_left.mp hs.symm hk⟩)
      (fun _ hk => ⟨h.sub hz.1 hk,Set.disjoint_left.mp hs'.symm hk⟩)
  have := (h.caps.union_five h.formula h.length he' hr hr' hf hf').trans (Set.ncard_mono hh)
  have := Set.ncard_sdiff_add_ncard_of_subset (h.sub h.atom)
  have := h.three;have := h.size;unfold wt at *;omega

end AtTall

end

end Lemmata.MatmulRank23.Ternary
