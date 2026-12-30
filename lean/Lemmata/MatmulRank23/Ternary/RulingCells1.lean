module

public import Lemmata.MatmulRank23.Ternary.Fourteen2

/-!
# Cells in a ruling section (1 of 2)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary.Cq

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

namespace Slice

open Hyper Five Panel

variable {I : Type} [Fintype I] {a b c : I → M F₃} {u s : Set I} {P Q : Lines F₃}
    (H : Slice a b c u s P Q) {i j k l : I}
    {X Y Z D E : M F₃} {x y z p q : V F₃} {t v w : Set I} {L R : Lines F₃}
include H
theorem picked (hi : i ∈ s) :
    ∃ x ∈ P, ∃ v ∈ Q, trace (a i * dy x v) ≠ 0 := by
  by_contra! hno
  obtain ⟨X,hx,hxi⟩ := H.scope.ge hi
  exact hxi (rect_le H.left (S := (pairing (a i)).ker) hno hx)

omit H [Fintype I] in
theorem second_vector {K : Type} [Field K] {Q : Lines K}
    {X : M K} {u v : V K} (hd : finrank K Q = 2)
    (hv : v ∈ Q) (hx : trace (X * dy u v) ≠ 0) :
    ∃ w ∈ Q, w ≠ 0 ∧ trace (X * dy u w) = 0 := by
  obtain ⟨y,hy,he⟩ := pair_inside hd.ge hv (by
    intro h0;apply hx;rw [h0,dy,vecMulVec_zero,Matrix.mul_zero,trace_zero])
  let d := trace (X * dy u y) / trace (X * dy u v)
  refine ⟨y-d • v,sub_mem hy (smul_mem _ _ hv),
    sub_ne_zero.mpr (fun h => he.2 (mem_span_singleton.mpr ⟨d,h.symm⟩)),?_⟩
  rw [dy,vecMulVec_sub,vecMulVec_smul,Matrix.mul_sub,Matrix.mul_smul,trace_sub,
    trace_smul,smul_eq_mul,div_mul_cancel₀ _ hx,sub_self]

omit H [Fintype I] in
theorem up_pairing {K : Type} [Field K] (f : F₃ →+* K) (X : M F₃) (u v : V F₃) :
    trace (up f X * dy (upVec f u) (upVec f v)) = f (trace (X * dy u v)) := by
  rw [← up_dy,← up_mul,up_trace]

omit H [Fintype I] in
theorem comes_down {K : Type} [Field K] {Q : Lines K}
    {X : M K} {u v w z : V K} (hd : finrank K Q = 2)
    (hv : v ∈ Q) (hx : trace (X * dy u v) ≠ 0)
    (hw : w ∈ Q) (hw₀ : trace (X * dy u w) = 0)
    (hz : z ∈ Q) (hz₀ : z ≠ 0) (he : trace (X * dy u z) = 0) : w ∈ K ∙ z := by
  by_contra hno
  have ha : Apart K z w := ⟨hz₀,hno⟩
  obtain ⟨d,e,rfl⟩ := ha.expand hd hz hw hv
  apply hx
  rw [dy,vecMulVec_add,vecMulVec_smul,vecMulVec_smul,Matrix.mul_add,
    Matrix.mul_smul,Matrix.mul_smul,trace_add,trace_smul,trace_smul,hw₀,he,smul_zero,
    smul_zero,add_zero]

theorem descend (ht : t ⊆ s) (ht' : t.Nonempty)
    {z : V (AlgebraicClosure F₃)} (hz : z ∈ (grow (extension F₃) Q)) (hz' : z ≠ 0)
    (he : ∀ i ∈ t, ∀ v ∈ (grow (extension F₃) P), trace ((upList (extension F₃) a) i * dy v z) = 0) :
    ∃ L ≤ Q, finrank F₃ L = 1 ∧ ∀ i ∈ t, i ∉ active a (rectangle P L) := by
  obtain ⟨i,hi⟩ := ht'
  obtain ⟨x,hx,v,hv,hv'⟩ := H.picked (ht hi)
  obtain ⟨w,hw,hw',hw₀⟩ := second_vector H.right hv hv'
  let f := extension F₃
  have hg (P : Lines F₃) (u : V F₃) (hu : u ∈ P) : upVec f u ∈ grow f P :=
    (grow_le f).mp le_rfl _ hu
  have hh : upVec f w ∈ (AlgebraicClosure F₃) ∙ z :=
    comes_down ((grow_dim f _).trans H.right) (hg _ _ hv)
      (u := upVec f x) (X := up f (a i))
      (by rw [up_pairing];exact map_ne_zero_iff f f.injective |>.mpr hv')
      (hg _ _ hw) (by rw [up_pairing,hw₀,map_zero]) hz hz' (he i hi _ (hg _ _ hx))
  obtain ⟨d,hd⟩ := mem_span_singleton.mp hh
  refine ⟨F₃ ∙ w,(span_singleton_le_iff_mem _ _).mpr hw,finrank_span_singleton hw',?_⟩
  intro j hj
  apply inactive.mpr
  refine mem_perp.mpr fun Y hY => ?_
  have hl : rectangle P (F₃ ∙ w) ≤ (pairing (a j)).ker := by
    refine rect_le H.left ?_
    intro u hu y hy
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hy
    have hu' : trace (a j * dy u w) = 0 := by
      apply f.injective
      rw [map_zero,← up_pairing,← hd,dy,vecMulVec_smul,Matrix.mul_smul,trace_smul,
        show trace (up f (a j) * vecMulVec (upVec f u) z) = 0 from he j hj _ (hg _ _ hu),smul_zero]
    change trace (a j * dy u (c • w)) = 0
    rw [dy,vecMulVec_smul,Matrix.mul_smul,trace_smul,hu',smul_zero]
  exact hl hY

abbrev Dir (Q : Lines F₃) := {L : Lines F₃ // L ≤ Q ∧ finrank F₃ L = 1}

abbrev row (a : I → M F₃) (s : Set I) (P L : Lines F₃) :=
  s \ active a (rectangle P L)

abbrev body {K : Type} [Field K] (b : I → M K) (s t : Set I) :=
  perp (hull b (s \ t))

abbrev domainCover (a b : I → M F₃) (s : Set I) (P Q : Lines F₃) :=
  (byCols (normal Q)) ⊔ ⨆ L : Dir Q, body b s (row a s P L)

theorem row_disjoint {L R : Dir Q} (hne : L ≠ R) :
    Disjoint (row a s P L) (row a s P R) := by
  have he : L.val ⊔ R.val = Q := by
    have hh : L.val < L.val ⊔ R.val :=
      lt_of_le_not_ge le_sup_left (fun hn => hne (Subtype.ext
        (Submodule.eq_of_le_of_finrank_eq (le_sup_right.trans hn)
          (R.property.2.trans L.property.2.symm)).symm))
    refine Submodule.eq_of_le_of_finrank_le (sup_le L.property.1 R.property.1) ?_
    have := finrank_lt_finrank_of_lt hh
    rw [H.right]
    have := L.property.2
    omega
  refine Set.disjoint_left.mpr fun i hi hi' => ?_
  have hh : rectangle P Q ≤ (pairing (a i)).ker := by
    apply rect_le H.left
    intro x hx v hv
    rw [← he] at hv
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_sup.mp hv
    rw [dy,vecMulVec_add]
    exact add_mem (show dy x y ∈ (pairing (a i)).ker from
      by_contra fun hn => hi.2 ⟨_,dy_rect hx hy,hn⟩)
      (show dy x z ∈ (pairing (a i)).ker from by_contra fun hn => hi'.2 ⟨_,dy_rect hx hz,hn⟩)
  obtain ⟨X,hx,hxi⟩ := H.scope.ge hi.1
  exact hxi (hh hx)

section

variable {ξ η ζ ν : V (AlgebraicClosure F₃)} {ω : s → (AlgebraicClosure F₃)} {δ : (AlgebraicClosure F₃)}

theorem dyad_support (G : Groups (upList (extension F₃) a) (upList (extension F₃) c) s (grow (extension F₃) P) (grow (extension F₃) Q) ζ ξ η ν)
    (hd : Dyadic (upList (extension F₃) a) s ζ ξ η ν ω) (he : multiplier (upList (extension F₃) a) s ζ ξ ν * ω = δ • ω)
    (hw : ω ≠ 0) : ∃ L : Dir Q, ∀ i : s, ω i ≠ 0 → i.val ∈ row a s P L := by
  let t := Subtype.val '' Function.support ω
  have ht : t ⊆ s := Set.image_subset_iff.mpr fun i _ => i.property
  have ht' : t.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
    exact ⟨_,i,hi,rfl⟩
  have hz : ζ - δ • ν ∈ (grow (extension F₃) Q) :=
    sub_mem (in_rows G.first).2 (smul_mem _ _ (in_rows G.first).1)
  have hz' : ζ - δ • ν ≠ 0 :=
    sub_ne_zero.mpr fun hh => G.first.apart.2 (mem_span_singleton.mpr ⟨δ,hh.symm⟩)
  have hh : ∀ i ∈ t, ∀ v ∈ (grow (extension F₃) P), trace ((upList (extension F₃) a) i * dy v (ζ - δ • ν)) = 0 := by
    rintro _ ⟨i,hi,rfl⟩ v hv
    have h₁ : trace ((upList (extension F₃) a) i * dy ξ (ζ - δ • ν)) = 0 := by
      rw [dy,vecMulVec_sub,vecMulVec_smul,Matrix.mul_sub,Matrix.mul_smul,trace_sub,
        trace_smul,smul_eq_mul,sub_eq_zero]
      exact ((congrArg (· * _) (on_eigen he i hi).symm).trans (Five.ratio_mul G.first i)).symm
    have h₂ : trace ((upList (extension F₃) a) i * dy η (ζ - δ • ν)) = 0 := by
      rw [dy,vecMulVec_sub,vecMulVec_smul,Matrix.mul_sub,Matrix.mul_smul,trace_sub,
        trace_smul,smul_eq_mul,sub_eq_zero]
      exact ((congrArg (· * _) ((on_eigen he i hi).symm.trans (hd i hi))).trans
        (Five.ratio_mul G.second i)).symm
    obtain ⟨d,e,rfl⟩ := G.apart.expand H.cutSquare.lifted.left G.first.hp G.second.hp hv
    rw [dy,add_vecMulVec,smul_vecMulVec,smul_vecMulVec,Matrix.mul_add,
      Matrix.mul_smul,Matrix.mul_smul,trace_add,trace_smul,trace_smul,h₁,h₂,smul_zero,
      smul_zero,add_zero]
  obtain ⟨L,hL,hL',hl⟩ := H.descend ht ht' hz hz' hh
  exact ⟨⟨L,hL,hL'⟩,fun i hi => ⟨i.property,hl _ ⟨i,hi,rfl⟩⟩⟩

end

section

variable {ξ η ζ ν : V (AlgebraicClosure F₃)}

theorem domain_in_cover (G : Groups (upList (extension F₃) a) (upList (extension F₃) c) s (grow (extension F₃) P) (grow (extension F₃) Q) ζ ξ η ν) :
    domain (upList (extension F₃) a) (upList (extension F₃) b) s ζ ξ ν ≤
      (spread (extension F₃) (domainCover a b s P Q)).map (words (upList (extension F₃) b) s) := by
  refine (H.cutSquare.rigid _ _ _ G.first).stable.lift ?_
  intro ω hω δ he
  have hw : ω ∈ (words (upList (extension F₃) b) s).range := hω.1
  by_cases hw' : ω = 0
  · rw [hw'];exact zero_mem _
  by_cases hd : Dyadic (upList (extension F₃) a) s ζ ξ η ν ω
  · obtain ⟨L,hL⟩ := H.dyad_support G hd he hw'
    obtain ⟨Y,rfl⟩ := hw
    refine ⟨Y,spread_mono (extension F₃) (show (body b s (row a s P L)) ≤ domainCover a b s P Q from
      (le_iSup (fun L : Dir Q => (body b s (row a s P L))) L).trans le_sup_right) ?_,rfl⟩
    rw [body,spread_ann,← up_hull]
    refine mem_perp_hull.mpr ?_
    intro i hi
    exact not_ne_iff.mp fun h => hi.2 (hL ⟨i,hi.1⟩ h)
  unfold Five.Dyadic at hd
  push Not at hd
  obtain ⟨i,hi,hne⟩ := hd
  have hs (j : s) (hj : ω j ≠ 0) : slope (upList (extension F₃) a) s ξ η ν j = slope (upList (extension F₃) a) s ξ η ν i :=
    (G.separate _ _ ((on_eigen he i hi).trans (on_eigen he j hj).symm) hne).symm
  have hh : ω ∈ (inputs (upList (extension F₃) b) s (grow (extension F₃) Q)) :=
    confined_input H.cutSquare.lifted G.first G.second G.apart hw hs (Or.inr ⟨δ,on_eigen he⟩)
  apply Submodule.map_mono (spread_mono (extension F₃) (show (byCols (normal Q)) ≤ domainCover a b s P Q from le_sup_left))
  rw [← perp_rows,spread_ann,spread_rows,perp_rows]
  exact hh

theorem cover_size : 7 ≤ finrank F₃ (domainCover a b s P Q) := by
  let f := extension F₃
  let E := domainCover a b s P Q
  obtain ⟨ζ,ξ,η,ν,G⟩ := H.cutSquare.lifted.groups
  let m := multiplier (upList (extension F₃) a) s ζ ξ ν
  let J := dom m (exteriorAnn (words (upList (extension F₃) b) s).range)
  have hj : raw (upList (extension F₃) a) (upList (extension F₃) c) s ((AlgebraicClosure F₃) ∙ ξ) ξ ν ≤ J := G.first.raw_in H.cutSquare.lifted.computes
  have hj' := finrank_mono hj
  have hb := (raw_dim H.cutSquare.lifted G.first).2
  rw [up_width,H.c_full.1] at hb
  have hc := H.square.count
  rw [H.c_full.1] at hc
  have hh : finrank (AlgebraicClosure F₃) (domain (upList (extension F₃) a) (upList (extension F₃) b) s ζ ξ ν) + s.ncard =
      2 * width b s + finrank (AlgebraicClosure F₃) J := by
    have hh := dom_dim m (words (upList (extension F₃) b) s).range
    rw [Set.fintypeCard_eq_ncard,show finrank (AlgebraicClosure F₃) (words (upList (extension F₃) b) s).range = width (upList (extension F₃) b) s from
      read_rank _ _,up_width] at hh
    exact hh
  have hD : finrank (AlgebraicClosure F₃) (domain (upList (extension F₃) a) (upList (extension F₃) b) s ζ ξ ν) ≤ readWidth (upList (extension F₃) b) (spread f E) s :=
    finrank_mono (H.domain_in_cover G)
  rw [Diag.spread_read] at hD
  have ha : perp (hull b s) ≤ E :=
    (perp_anti H.square.rows).trans (by rw [perp_rows]; exact le_sup_left)
  have he := read_sum b E s
  rw [inf_eq_right.mpr ha] at he
  have := dim_perp_hull b s
  change 7 ≤ finrank F₃ E
  omega

noncomputable instance (Q : Lines F₃) : Fintype (Dir Q) := Fintype.ofFinite _

abbrev bank (b : I → M F₃) (s : Set I) (Q : Lines F₃) (t : Set I) :=
  (byCols (normal Q)) ⊔ body b s t

abbrev meter (b : I → M F₃) (s : Set I) (Q : Lines F₃) (t : Set I) :=
  finrank F₃ (bank b s Q t) - 3

theorem tang_dim : finrank F₃ (byCols (normal Q)) = 3 := by
  rw [cols_dim,normal_line H.right]

theorem cover_bound (F : Finset (Dir Q)) :
    finrank F₃ ↥((byCols (normal Q)) ⊔ ⨆ L ∈ F, (body b s (row a s P L))) ≤ 3 + ∑ L ∈ F, (meter b s Q (row a s P L)) := by
  induction F using Finset.induction_on with
  | empty =>
    rw [show (⨆ L ∈ (∅ : Finset (Dir Q)), (body b s (row a s P L))) = ⊥ from bot_unique (iSup_le fun i =>
      iSup_le fun hi => (Finset.notMem_empty _ hi).elim),sup_bot_eq,H.tang_dim]
    exact Nat.le_add_right _ _
  | @insert L F hL ih =>
    let U := (byCols (normal Q)) ⊔ ⨆ L ∈ F, (body b s (row a s P L))
    have hh : (byCols (normal Q)) ≤ (bank b s Q (row a s P L)) ⊓ U := le_inf le_sup_left le_sup_left
    have hl := finrank_mono hh
    rw [H.tang_dim] at hl
    have := finrank_sup_add_finrank_inf_eq (bank b s Q (row a s P L)) U
    rw [Finset.iSup_insert,Finset.sum_insert hL,
      show (byCols (normal Q)) ⊔ ((body b s (row a s P L)) ⊔ ⨆ L ∈ F, (body b s (row a s P L))) = (bank b s Q (row a s P L)) ⊔ U by unfold bank U; rw [sup_assoc,sup_left_comm (body b s (row a s P L)),← sup_assoc (byCols (normal Q)) (byCols (normal Q)),sup_idem]]
    change finrank F₃ U ≤ _ at ih
    change finrank F₃ ↥((bank b s Q (row a s P L)) ⊔ U) ≤ 3 + (finrank F₃ (bank b s Q (row a s P L)) - 3 + _)
    omega

theorem four : 4 ≤ ∑ L : Dir Q, (meter b s Q (row a s P L)) := by
  have hh := H.cover_bound univ
  have hc : (⨆ L ∈ (univ : Finset (Dir Q)), (body b s (row a s P L))) = ⨆ L : Dir Q, (body b s (row a s P L)) := by
    apply iSup_congr
    intro L
    rw [iSup_pos (mem_univ L)]
  rw [hc] at hh
  exact Nat.le_of_add_le_add_left (H.cover_size.trans hh : 3 + 4 ≤ _ )

end

theorem row_active (L : Dir Q) : active a (rectangle P L) = (s \ row a s P L) := by
  have hh : active a (rectangle P L) ⊆ s :=
    (active_mono a (inf_le_inf_left _ (rows_sub L.property.1))).trans H.scope.le
  exact (Set.sdiff_sdiff_cancel_left hh).symm

theorem row_closed (L : Dir Q) (hi : i ∈ (row a s P L)) : (group a P Q i) ⊆ (row a s P L) := by
  intro j hj
  refine ⟨H.scope.le hj.1,?_⟩
  rintro ⟨X,hx,hxj⟩
  exact hi.2 ⟨X, hx, ((cell_seen
    (show X ∈ (rectangle P Q) from ⟨hx.1,rows_sub L.property.1 hx.2⟩) hxj) ((cell_eq hj) ▸ in_cell (H.scope.ge hi.1)))⟩

theorem union_cost (ht : t ⊆ s) (hcell : ∀ i ∈ t, (group a P Q i) ⊆ t) :
    readWidth b (byCols (normal Q)) t + width c t ≤ t.ncard := by
  induction hn : t.ncard using Nat.strong_induction_on generalizing t with
  | h n ih =>
    rcases t.eq_empty_or_nonempty with h0 | ⟨i,hi⟩
    · have h₁ := read_le b (byCols (normal Q)) t
      have h₂ := width_le c t
      rw [h0,Set.ncard_empty] at hn
      subst t
      simp only [Set.ncard_empty] at *
      omega
    let G := (group a P Q i)
    have hu := hcell i hi
    have hc : ∀ j ∈ t \ G, (group a P Q j) ⊆ t \ G := by
      intro j hj k hk
      refine ⟨hcell _ hj.1 hk,fun h => hj.2 ?_⟩
      change j ∈ cell a (rectangle P Q) i
      rw [cell_eq h,← cell_eq hk]
      exact in_cell (H.scope.ge (ht hj.1))
    have hg : G.Nonempty := ⟨_,in_cell (H.scope.ge (ht hi))⟩
    have hh := Set.ncard_sdiff_add_ncard_of_subset hu
    change (t \ G).ncard + G.ncard = _ at hh
    have : 0 < G.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hg
    have hm := ih _ (by omega : (t \ G).ncard < n) (Set.sdiff_subset.trans ht) hc rfl
    have hb := read_union b (byCols (normal Q)) (t \ G) G
    have hd := width_union c (t \ G) G
    rw [Set.sdiff_union_of_subset hu] at hb hd
    have he : readWidth b (byCols (normal Q)) G + width c G ≤ G.ncard := H.cutSquare.cell_cost (ht hi)
    omega

theorem meter_count (t : Set I) :
    meter b s Q t + width b (s \ t) = 6 + readWidth b (byCols (normal Q)) (s \ t) := by
  have hk := finrank_sup_add_finrank_inf_eq (byCols (normal Q)) (body b s t)
  have hr := read_sum b (byCols (normal Q)) (s \ t)
  have ht := dim_perp_hull b (s \ t)
  rw [H.tang_dim] at hk hr
  have := finrank_mono (show (byCols (normal Q)) ≤ bank b s Q t from le_sup_left)
  rw [H.tang_dim] at this
  unfold meter bank body at *
  omega

omit H [Fintype I] in
theorem inside_count (c : I → M F₃) (P : Lines F₃) (t : Set I) :
    Ray.extras c P t + finrank F₃ ↥((byCols P) ⊓ hull c t) = width c t := by
  have hj : perp ((byCols P) ⊔ hull c t) = (perp (byCols P)) ⊓ perp (hull c t) := by
    refine le_antisymm (le_inf (perp_anti le_sup_left) (perp_anti le_sup_right)) ?_
    exact le_perp.mp (sup_le (le_perp.mp inf_le_left) (le_perp.mp inf_le_right))
  have hr := read_sum c (perp (byCols P)) t
  rw [← hj] at hr
  have := perp_dim ((byCols P) ⊔ hull c t)
  have := perp_dim (byCols P)
  have := finrank_sup_add_finrank_inf_eq (byCols P) (hull c t)
  unfold Ray.extras width
  omega

omit H in
theorem row_hull {c : I → M F₃} (L : Dir Q)
    (hc : Computes a b c t (rectangle P L)) : (byCols P) ≤ hull c t := by
  obtain ⟨r,hr,he⟩ := line_shape L.property.2
  refine cols_le_iff.mpr fun x hx y => ?_
  have hh := (hc (dy_rect hx (show r ∈ L.val by rw [he];exact mem_span_singleton_self _))).left_space
  rw [cPart_dy hr] at hh
  exact hh (dy_cols (mem_span_singleton_self _) y)

theorem row_cost (L : Dir Q) : Cost I (rectangle P L) 6 := by
  intro a' b' c' t' h'
  have := finrank_mono (row_hull L h')
  rw [cols_dim,H.left,← width] at this
  exact this.trans (width_le _ _)

theorem row_count (L : Dir Q) :
    (row a s P L).ncard + (Ray.extras c P (s \ row a s P L)) ≤ 4 + (meter b s Q (row a s P L)) + (readWidth b (byCols (normal Q)) (row a s P L)) := by
  have hc := H.formula.computes (H.row_active L).le
  have hh := (H.row_cost L).joint hc (H.row_active L).ge inf_le_left inf_le_right
  rw [H.left,L.property.2] at hh
  have he := inside_count c P (s \ row a s P L)
  rw [inf_eq_left.mpr (row_hull L hc),cols_dim,H.left] at he
  have ht : (row a s P L) ⊆ s := Set.sdiff_subset
  have hw := read_union b (byCols (normal Q)) (s \ row a s P L) (row a s P L)
  rw [Set.sdiff_union_of_subset ht] at hw
  have := H.reads
  have := H.meter_count (row a s P L)
  have := Set.ncard_sdiff_add_ncard_of_subset ht
  omega

theorem body_rows (L : Dir Q) : (body b s (row a s P L)) ≤ perp (byRows L) := by
  obtain ⟨x,hx,hx'⟩ := nonzero_of_dim (A := P) (by rw [H.left];decide)
  refine perp_anti (rows_le_iff.mpr fun r hr y => ?_)
  have hh := (H.formula.gives ((seen_active a (dy_rect hx hr)).trans (H.row_active L).le)).right_space
  rw [rPart_dy hx'] at hh
  exact hh (dy_rows (mem_span_singleton_self _) y)

abbrev foot (b : I → M F₃) (s t : Set I) (q : V F₃) :=
  (body b s t).map (Cp.Board.rowMap q)

theorem meter_foot {r : V F₃} (L : Dir Q) (hr : r ∈ L.val)
    (hq : q ∈ Q) (ha : Apart F₃ r q) :
    finrank F₃ (foot b s (row a s P L) q) = (meter b s Q (row a s P L)) := by
  have he : (body b s (row a s P L)) ⊓ (Cp.Board.rowMap q).ker = (byCols (normal Q)) ⊓ (body b s (row a s P L)) := by
    refine le_antisymm ?_ ?_
    · rintro Y ⟨hy,hq'⟩
      refine ⟨?_,hy⟩
      rw [← perp_rows,← ha.basis H.right (L.property.1 hr) hq,rows_sup]
      apply mem_perp.mpr
      intro A hA
      obtain ⟨X,hX,Z,hZ,rfl⟩ := mem_sup.mp hA
      rw [Matrix.mul_add,trace_add,mem_perp.mp (H.body_rows L hy) _
        (rows_sub ((span_singleton_le_iff_mem _ _).mpr hr) hX),
        mem_perp.mp (rows_perp_of_mul (show q ᵥ* Y = 0 from hq')) _ hZ,add_zero]
    rintro Y ⟨hY,hy⟩
    exact ⟨hy,Cp.Board.panel_iff.mp
      (show Y ∈ Cp.Board.panel q from by
        unfold Cp.Board.panel;rw [← perp_rows];exact perp_anti
          (rows_sub ((span_singleton_le_iff_mem _ _).mpr hq)) (by rwa [perp_rows]))⟩
  have hh := dim_map (Cp.Board.rowMap q) (body b s (row a s P L))
  rw [he] at hh
  have hu := finrank_sup_add_finrank_inf_eq (byCols (normal Q)) (body b s (row a s P L))
  rw [H.tang_dim] at hu
  unfold foot meter bank
  omega

theorem foot_in (t : Set I) (hq : q ∈ Q) :
    rectangle P (foot b s t q) ≤ hull c t := by
  refine rect_le H.left ?_
  rintro x hx _ ⟨Y,hY,rfl⟩
  have hh := H.formula.inter_product
    ((seen_active a (dy_rect hx hq)).trans H.scope.le) (Set.Subset.refl (seen b Y))
  rw [dy,vecMulVec_mul] at hh
  exact hull_mono c (show s ∩ seen b Y ⊆ t from
    fun _ hi => by_contra fun hn => hi.2 (mem_perp_hull.mp hY _ ⟨hi.1,hn⟩)) hh

theorem row_width (L : Dir Q) :
    2 * (meter b s Q (row a s P L)) + (Ray.extras c P (row a s P L)) ≤ width c (row a s P L) := by
  obtain ⟨r,hr,hr'⟩ := nonzero_of_dim (A := L.val) (by rw [L.property.2];decide)
  obtain ⟨q,hq,ha⟩ := pair_inside H.right.ge (L.property.1 hr) hr'
  have hh := finrank_mono (le_inf (show rectangle P (foot b s (row a s P L) q) ≤ (byCols P) from inf_le_left)
    (H.foot_in (row a s P L) hq))
  rw [rect_dim H.left,H.meter_foot L hr hq ha] at hh
  have := inside_count c P (row a s P L)
  omega

theorem extra_total : Ray.extras c P s = 2 := by
  have he := inside_count c P s
  rw [inf_eq_left.mpr H.square.cols,cols_dim,H.left,H.c_full.1] at he
  omega

theorem row_limits (L : Dir Q) :
    2 * (meter b s Q (row a s P L)) + (Ray.extras c P (row a s P L)) + (readWidth b (byCols (normal Q)) (row a s P L)) ≤ (row a s P L).ncard ∧
    (meter b s Q (row a s P L)) + (Ray.extras c P (row a s P L)) + (Ray.extras c P (s \ row a s P L)) ≤ 4 ∧ (meter b s Q (row a s P L)) ≤ 2 := by
  have hc := H.union_cost (t := (row a s P L)) Set.sdiff_subset (fun _ => H.row_closed L)
  have := H.row_width L
  have := H.row_count L
  have he := read_union c (perp (byCols P)) (s \ row a s P L) (row a s P L)
  rw [Set.sdiff_union_of_subset (show (row a s P L) ⊆ s from Set.sdiff_subset)] at he
  change Ray.extras c P s ≤ (Ray.extras c P (s \ row a s P L)) + (Ray.extras c P (row a s P L)) at he
  rw [H.extra_total] at he
  omega

abbrev invert (a : I → M F₃) (s : Set I) (P Q : Lines F₃) :=
  s \ ⋃ L : Dir Q, (row a s P L)

theorem inv_closed (hi : i ∈ (invert a s P Q)) : (group a P Q i) ⊆ (invert a s P Q) := by
  intro j hj
  refine ⟨H.sub _ hj,fun h => ?_⟩
  obtain ⟨L,hL⟩ := Set.mem_iUnion.mp h
  exact hi.2 (Set.mem_iUnion.mpr ⟨L,H.row_closed L hL ((cell_eq hj).le (in_cell (H.scope.ge hi.1)))⟩)

omit H [Fintype I] in
theorem inv_away (L : Dir Q) : (invert a s P Q) ⊆ (s \ row a s P L) :=
  fun _ hi => ⟨hi.1,fun h => hi.2 (Set.mem_iUnion.mpr ⟨L,h⟩)⟩

abbrev matrixPair (a c : I → M F₃) (i : I) (p x y : V F₃) :=
  (trace (a i * dy p x) • c i, trace (a i * dy p y) • c i)

abbrev flat (a c : I → M F₃) (P : Lines F₃) (x y : V F₃) (t : Set I) :=
  span F₃ {v | ∃ i ∈ t, ∃ p ∈ P, (matrixPair a c i p x y) = v}

omit H [Fintype I] in
theorem pair_in (hi : i ∈ t) (hp : p ∈ P) (x y : V F₃) :
    (matrixPair a c i p x y) ∈ (flat a c P x y t) := subset_span ⟨_,hi,_,hp,rfl⟩

omit H [Fintype I] in
theorem flat_all (a c : I → M F₃) (P : Lines F₃) (x y : V F₃) (t : Set I) :
    finrank F₃ (flat a c P x y t) ≤ 2 * width c t := by
  let f := LinearMap.inl F₃ (M F₃) (M F₃)
  have he : (flat a c P x y t) ≤ (hull c t).map f ⊔ (hull c t).map (LinearMap.inr F₃ (M F₃) (M F₃)) := by
    refine span_le.mpr ?_
    rintro _ ⟨i,hi,p,hp,rfl⟩
    exact mem_sup.mpr ⟨_,mem_map_of_mem (smul_mem _ (trace (a i * dy p x)) (mem_hull c hi)),
      _,mem_map_of_mem (smul_mem _ (trace (a i * dy p y)) (mem_hull c hi)),
      Prod.ext (add_zero _) (zero_add _)⟩
  have := finrank_mono he
  have := finrank_sup_add_finrank_inf_eq ((hull c t).map f) ((hull c t).map (LinearMap.inr F₃ (M F₃) (M F₃)))
  have := Submodule.finrank_map_le f (hull c t)
  have := Submodule.finrank_map_le (LinearMap.inr F₃ (M F₃) (M F₃)) (hull c t)
  unfold width
  omega

omit H [Fintype I] in
theorem row_zero {r : V F₃} (hi : i ∈ (row a s P L)) (hp : p ∈ P) (hr : r ∈ L) :
    trace (a i * dy p r) = 0 := by
  exact not_ne_iff.mp (fun h => hi.2 ⟨_,dy_rect hp hr,h⟩)

omit H [Fintype I] in
theorem flat_line (h : x ∈ L) :
    finrank F₃ (flat a c P x y (row a s P L)) ≤ width c (row a s P L) := by
  have he : (flat a c P x y (row a s P L)) ≤ (hull c (row a s P L)).map (LinearMap.inr F₃ (M F₃) (M F₃)) := by
    refine span_le.mpr ?_
    rintro _ ⟨i,hi,p,hp,rfl⟩
    unfold matrixPair
    rw [row_zero hi hp h,zero_smul]
    exact mem_map_of_mem (smul_mem _ (trace (a i * dy p y)) (mem_hull c hi))
  exact (finrank_mono he).trans (Submodule.finrank_map_le _ _)

theorem flat_rank (L : Dir Q) (hx : x ∈ Q) (hy : y ∈ Q) :
    finrank F₃ (flat a c P x y (row a s P L)) ≤ width c (row a s P L) := by
  by_cases hh : x ∈ L.val
  · exact flat_line hh
  obtain ⟨r,hr,he⟩ := line_shape L.property.2
  have hr' : r ∈ L.val := by rw [he];exact mem_span_singleton_self _
  have ha : Apart F₃ r x := ⟨hr,by rwa [← he]⟩
  obtain ⟨d,e,rfl⟩ := ha.expand H.right (L.property.1 hr') hx hy
  let f : M F₃ →ₗ[F₃] M F₃ × M F₃ :=
    LinearMap.id.prod (e • LinearMap.id)
  have hf : (flat a c P x (d • r + e • x) (row a s P L)) ≤ (hull c (row a s P L)).map f := by
    refine span_le.mpr ?_
    rintro _ ⟨i,hi,p,hp,rfl⟩
    refine ⟨_,smul_mem _ (trace (a i * dy p x)) (mem_hull c hi),?_⟩
    refine Prod.ext rfl ?_
    change e • (trace (a i * dy p x) • c i) = trace (a i * dy p (d • r + e • x)) • c i
    rw [dy,dy,vecMulVec_add,vecMulVec_smul,vecMulVec_smul,Matrix.mul_add,
      Matrix.mul_smul,Matrix.mul_smul,trace_add,trace_smul,trace_smul,
      show trace (a i * vecMulVec p r) = 0 from row_zero hi hp hr',smul_zero,zero_add,
      smul_eq_mul,smul_smul]
  exact (finrank_mono hf).trans (Submodule.finrank_map_le _ _)

abbrev bucket (a : I → M F₃) (s : Set I) (P Q : Lines F₃) (F : Finset (Dir Q)) :=
  ⋃ L ∈ F, (row a s P L)

omit H [Fintype I] in
theorem flat_union (a c : I → M F₃) (P : Lines F₃) (x y : V F₃) (t v : Set I) :
    finrank F₃ (flat a c P x y (t ∪ v)) ≤ finrank F₃ (flat a c P x y t) + finrank F₃ (flat a c P x y v) := by
  have he : flat a c P x y (t ∪ v) ≤ (flat a c P x y t) ⊔ flat a c P x y v := by
    refine span_le.mpr ?_
    rintro _ ⟨i,hi,p,hp,rfl⟩
    exact hi.elim (fun h => mem_sup_left (pair_in h hp x y))
      (fun h => mem_sup_right (pair_in h hp x y))
  have := finrank_mono he
  have := finrank_sup_add_finrank_inf_eq (flat a c P x y t) (flat a c P x y v)
  omega

theorem bucket_bound (hx : x ∈ Q) (hy : y ∈ Q) (F : Finset (Dir Q)) :
    finrank F₃ (flat a c P x y (bucket a s P Q F)) ≤ ∑ L ∈ F, (width c (row a s P L)) ∧
    (∑ L ∈ F, (width c (row a s P L))) + readWidth b (byCols (normal Q)) (bucket a s P Q F) ≤ (bucket a s P Q F).ncard ∧
    2 * (∑ L ∈ F, (meter b s Q (row a s P L))) + (∑ L ∈ F, (Ray.extras c P (row a s P L))) ≤ ∑ L ∈ F, (width c (row a s P L)) := by
  induction F using Finset.induction_on with
  | empty =>
    have he : bucket a s P Q ∅ = ∅ := by
      exact Set.eq_empty_of_forall_notMem fun _ hi => by
        obtain ⟨L,h,_⟩ := Set.mem_iUnion₂.mp hi;exact notMem_empty L h
    rw [he,sum_empty,sum_empty,sum_empty]
    refine ⟨?_,by rw [zero_add];apply read_le,by decide⟩
    exact (flat_all _ _ _ _ _ _).trans (by have := width_le c ∅;rw [Set.ncard_empty] at this;omega)
  | @insert L F hL ih =>
    have he : bucket a s P Q (insert L F) = (row a s P L) ∪ (bucket a s P Q F) := by
      ext i
      simp [bucket,Set.mem_iUnion]
    have hd : Disjoint (row a s P L) (bucket a s P Q F) := by
      refine Set.disjoint_left.mpr fun i hi hi' => ?_
      obtain ⟨R,hR,hr⟩ := Set.mem_iUnion₂.mp hi'
      exact Set.disjoint_left.mp (H.row_disjoint (show L ≠ R by rintro rfl;exact hL hR)) hi hr
    rw [he,Set.ncard_union_eq hd,sum_insert hL,sum_insert hL,sum_insert hL]
    have := read_union b (byCols (normal Q)) (row a s P L) (bucket a s P Q F)
    have := H.flat_rank L hx hy
    have := flat_union a c P x y (row a s P L) (bucket a s P Q F)
    have := H.union_cost (t := (row a s P L)) Set.sdiff_subset (fun _ => H.row_closed L)
    have := H.row_width L
    omega

omit H [Fintype I] in
theorem separate (a : I → M F₃) (s : Set I) (P Q : Lines F₃) :
    s = (invert a s P Q) ∪ bucket a s P Q univ ∧ Disjoint (invert a s P Q) (bucket a s P Q univ) := by
  have he : bucket a s P Q univ = ⋃ L : Dir Q, (row a s P L) := by
    ext i
    simp [bucket]
  rw [he]
  have hu : (⋃ L : Dir Q, (row a s P L)) ⊆ s := Set.iUnion_subset (fun _ => Set.sdiff_subset)
  exact ⟨(Set.sdiff_union_of_subset hu).symm,Set.disjoint_sdiff_left⟩

abbrev nonrow (a b : I → M F₃) (s : Set I) (P Q : Lines F₃) :=
  (invert a s P Q).ncard - (readWidth b (byCols (normal Q)) (invert a s P Q))

theorem cost_flat (hx : x ∈ Q) (hy : y ∈ Q) :
    finrank F₃ (flat a c P x y s) ≤ 13 + nonrow a b s P Q ∧
    2 * (∑ L : Dir Q, (meter b s Q (row a s P L))) + (∑ L : Dir Q, (Ray.extras c P (row a s P L))) + nonrow a b s P Q ≤ 13 := by
  obtain ⟨he,hd⟩ := separate a s P Q
  have ht := H.bucket_bound hx hy univ
  have hb := read_union b (byCols (normal Q)) (invert a s P Q) (bucket a s P Q univ)
  have hc := flat_union a c P x y (invert a s P Q) (bucket a s P Q univ)
  have hw := Set.ncard_union_eq hd
  rw [← he] at hb hc hw
  have := H.union_cost (t := (invert a s P Q)) Set.sdiff_subset (fun _ => H.inv_closed)
  have := flat_all a c P x y (invert a s P Q)
  have := H.reads
  unfold nonrow
  omega

omit H [Fintype I] in
theorem ray_kill (h : ∀ p ∈ P, trace (a i * dy p x) = 0)
    (hp : finrank F₃ P = 2) : i ∉ active a (rectangle P (F₃ ∙ x)) := by
  have hh : rectangle P (F₃ ∙ x) ≤ (pairing (a i)).ker := by
    refine rect_le hp ?_
    intro p hp z hz
    obtain ⟨d,rfl⟩ := mem_span_singleton.mp hz
    change trace (a i * dy p (d • x)) = 0
    rw [dy,vecMulVec_smul,Matrix.mul_smul,trace_smul,h _ hp,smul_zero]
  exact fun ⟨_,hX,h⟩ => h (hh hX)

theorem ray_pick (hi : i ∈ s) (h : i ∉ row a s P (F₃ ∙ x)) :
    ∃ p ∈ P, trace (a i * dy p x) ≠ 0 := by
  by_contra! hno
  exact h ⟨hi,ray_kill hno H.left⟩

theorem regular_pick (hi : i ∈ (invert a s P Q)) (hx : x ∈ Q) (hx' : x ≠ 0) :
    ∃ p ∈ P, trace (a i * dy p x) ≠ 0 :=
  H.ray_pick hi.1 fun h => hi.2 (Set.mem_iUnion.mpr
    ⟨⟨(F₃ ∙ x),(span_singleton_le_iff_mem _ _).mpr hx,finrank_span_singleton hx'⟩,h⟩)

theorem regular_pair (hi : i ∈ (invert a s P Q)) (hx : x ∈ Q) (hy : y ∈ Q) (ha : Apart F₃ x y) :
    ∃ p ∈ P, trace (a i * dy p x) = 0 ∧ trace (a i * dy p y) ≠ 0 := by
  obtain ⟨v,hv,hv'⟩ := H.regular_pick hi hx ha.1
  let d := trace (a i * dy v y) / trace (a i * dy v x)
  obtain ⟨w,hw,hw'⟩ := H.regular_pick hi (sub_mem hy (smul_mem _ d hx))
    (sub_ne_zero.mpr fun h => ha.2 (mem_span_singleton.mpr ⟨_,h.symm⟩))
  let e := trace (a i * dy w x) / trace (a i * dy v x)
  refine ⟨w - e • v,sub_mem hw (smul_mem _ _ hv),?_,?_⟩
  · rw [dy,sub_vecMulVec,smul_vecMulVec,Matrix.mul_sub,Matrix.mul_smul,
      trace_sub,trace_smul,smul_eq_mul,div_mul_cancel₀ _ hv',sub_self]
  rw [dy,sub_vecMulVec,smul_vecMulVec,Matrix.mul_sub,Matrix.mul_smul,
    trace_sub,trace_smul,smul_eq_mul]
  rw [dy,vecMulVec_sub,vecMulVec_smul,Matrix.mul_sub,Matrix.mul_smul,
    trace_sub,trace_smul,smul_eq_mul] at hw'
  have he : e * trace (a i * dy v y) = d * trace (a i * dy w x) := by
    unfold e d;ring
  rwa [he]

omit H [Fintype I] in
theorem second_in (hi : i ∈ s) (hp : p ∈ P)
    (hx : trace (a i * dy p x) = 0) (hy : trace (a i * dy p y) ≠ 0) :
    (0,c i) ∈ (flat a c P x y s) := by
  apply ((flat a c P x y s).smul_mem_iff hy).mp
  have he := pair_in (a := a) (c := c) hi hp x y
  simpa only [matrixPair,hx,zero_smul,Prod.smul_mk,smul_zero] using he

theorem flat_product (hp : p ∈ P) (hx : x ∈ Q) (hy : y ∈ Q) (Y : M F₃) :
    (dy p x * Y, dy p y * Y) ∈ (flat a c P x y s) := by
  rw [(H.short (dy_rect hp hx)).out,(H.short (dy_rect hp hy)).out]
  have hh : ∑ i ∈ s.toFinset, trace (b i * Y) • (matrixPair a c i p x y) ∈ (flat a c P x y s) :=
    sum_mem fun i hi => smul_mem _ _ (pair_in (Set.mem_toFinset.mp hi) hp x y)
  convert hh using 1
  apply Prod.ext <;> simp [Prod.fst_sum,Prod.snd_sum,matrixPair,smul_smul,mul_comm (trace (_ * Y))]

theorem flat_true (hx : x ∈ Q) (hy : y ∈ Q) (ha : Apart F₃ x y) :
    (byCols P) ≤ (flat a c P x y s).comap (LinearMap.inr F₃ (M F₃) (M F₃)) := by
  obtain ⟨v,hv,he⟩ := ha.symm.dual_first
  refine cols_le_iff.mpr fun p hp q => ?_
  have hh := H.flat_product hp hx hy (dy v q)
  rw [dy,dy,dy,vecMulVec_mul,vecMulVec_mul,vecMul_vecMulVec,vecMul_vecMulVec,
    hv,he,zero_smul,one_smul,vecMulVec_zero] at hh
  exact hh

theorem flat_first (L : Dir Q) (hx : x ∈ L.val) (hx' : x ≠ 0) (y : V F₃) :
    hull c (s \ row a s P L) ≤ (flat a c P x y s).map (LinearMap.fst F₃ (M F₃) (M F₃)) := by
  refine hull_le.mpr ?_
  intro i hi
  obtain ⟨p,hp,hp'⟩ := H.ray_pick (x := x) hi.1 (by
    rw [Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hx)
      ((finrank_span_singleton hx').trans L.property.2.symm)]
    exact hi.2)
  apply (Submodule.smul_mem_iff _ hp').mp
  exact mem_map_of_mem (pair_in hi.1 hp _ _)

theorem flat_second (L : Dir Q) (hx : x ∈ L.val) (hy : y ∈ Q) (ha : Apart F₃ x y) :
    (byCols P) ⊔ hull c ((row a s P L) ∪ (invert a s P Q)) ≤ (flat a c P x y s).comap (LinearMap.inr F₃ (M F₃) (M F₃)) := by
  have hx' := L.property.1 hx
  refine sup_le (H.flat_true hx' hy ha) (hull_le.mpr ?_)
  rintro i (hi|hi)
  · obtain ⟨p,hp,hp'⟩ := H.ray_pick (x := y) hi.1 (by
      intro hk
      obtain ⟨z,hz,r,hr,he⟩ := H.picked hi.1
      obtain ⟨d,e,rfl⟩ := ha.expand H.right hx' hy hr
      apply he
      rw [dy,vecMulVec_add,vecMulVec_smul,vecMulVec_smul,Matrix.mul_add,
        Matrix.mul_smul,Matrix.mul_smul,trace_add,trace_smul,trace_smul,
        show trace (a i * vecMulVec z x) = 0 from row_zero hi hz hx,
        show trace (a i * vecMulVec z y) = 0 from row_zero hk hz (mem_span_singleton_self _),
        smul_zero,smul_zero,add_zero])
    exact second_in hi.1 hp (row_zero hi hp hx) hp'
  obtain ⟨p,hp,hp',he⟩ := H.regular_pair hi hx' hy ha
  exact second_in hi.1 hp hp' he

theorem flat_lower (L : Dir Q) (hx : x ∈ L.val) (hy : y ∈ Q) (ha : Apart F₃ x y) :
    14 + (Ray.extras c P (invert a s P Q)) ≤ finrank F₃ (flat a c P x y s) := by
  let A := hull c (s \ row a s P L)
  let B := (byCols P) ⊔ hull c ((row a s P L) ∪ (invert a s P Q))
  have he : B.map (LinearMap.inr F₃ (M F₃) (M F₃)) ≤ (flat a c P x y s) ⊓ (LinearMap.fst F₃ (M F₃) (M F₃)).ker := by
    rintro _ ⟨Y,hY,rfl⟩
    exact ⟨H.flat_second L hx hy ha hY,rfl⟩
  have hk := finrank_mono he
  rw [dim_inj B (LinearMap.inr F₃ (M F₃) (M F₃)) LinearMap.inr_injective] at hk
  have h₁ := finrank_mono (H.flat_first L hx ha.1 y)
  have h₂ := dim_map (LinearMap.fst F₃ (M F₃) (M F₃)) (flat a c P x y s)
  have hB : (byCols P) ≤ A := row_hull L (H.formula.computes (H.row_active L).le)
  have hs : hull c s ≤ A ⊔ B := by
    refine hull_le.mpr fun i hi => ?_
    by_cases h : i ∈ (row a s P L)
    · exact mem_sup_right (mem_sup_right (mem_hull c (Or.inl h)))
    exact mem_sup_left (mem_hull c ⟨hi,h⟩)
  have hi : (byCols P) ⊔ hull c (invert a s P Q) ≤ A ⊓ B :=
    le_inf (sup_le hB (hull_mono c (inv_away L))) (sup_le_sup le_rfl (hull_mono c Set.subset_union_right))
  have h₃ : width c s ≤ finrank F₃ ↥(A ⊔ B) := finrank_mono hs
  rw [H.c_full.1] at h₃
  have h₄ := finrank_mono hi
  have h₅ := finrank_sup_add_finrank_inf_eq A B
  have h₆ := finrank_sup_add_finrank_inf_eq (byCols P) (hull c (invert a s P Q))
  rw [cols_dim,H.left] at h₆
  have h₇ := inside_count c P (invert a s P Q)
  unfold width at h₇
  change finrank F₃ A ≤ _ at h₁
  omega

theorem balance :
    1 + (Ray.extras c P (invert a s P Q)) ≤ (nonrow a b s P Q) ∧
    2 * (∑ L : Dir Q, (meter b s Q (row a s P L))) + (∑ L : Dir Q, (Ray.extras c P (row a s P L))) + (nonrow a b s P Q) ≤ 13 ∧
    (Ray.extras c P (invert a s P Q)) + (∑ L : Dir Q, (Ray.extras c P (row a s P L))) + 1 ≤ 5 ∧ (∑ L : Dir Q, (Ray.extras c P (row a s P L))) + (nonrow a b s P Q) ≤ 5 ∧ 2 ≤ (Ray.extras c P (invert a s P Q)) + (∑ L : Dir Q, (Ray.extras c P (row a s P L))) ∧ (∑ L : Dir Q, (meter b s Q (row a s P L))) ≤ 5 := by
  obtain ⟨x,hx,y,hy,ha⟩ := some_pair H.right.ge
  let L : Dir Q := ⟨(F₃ ∙ x),(span_singleton_le_iff_mem _ _).mpr hx,finrank_span_singleton ha.1⟩
  have hh := H.flat_lower L (mem_span_singleton_self x) hy ha
  have hc := H.cost_flat hx hy
  have hm := H.four
  have hsum : 2 ≤ (Ray.extras c P (invert a s P Q)) + (∑ L : Dir Q, (Ray.extras c P (row a s P L))) := by
    have hu : ∀ F : Finset (Dir Q), Ray.extras c P (bucket a s P Q F) ≤ ∑ L ∈ F, (Ray.extras c P (row a s P L)) := by
      intro F
      induction F using Finset.induction_on with
      | empty =>
        have he : bucket a s P Q ∅ = ∅ := by ext;simp [bucket]
        rw [he,sum_empty]
        exact (read_le c (perp (byCols P)) _).trans (by simp)
      | @insert L F hL ih =>
        rw [show bucket a s P Q (insert L F) = (row a s P L) ∪ (bucket a s P Q F) by ext;simp [bucket,Set.mem_iUnion],
          sum_insert hL]
        exact (read_union c (perp (byCols P)) _ _).trans (Nat.add_le_add_left ih _)
    have he := read_union c (perp (byCols P)) (invert a s P Q) (bucket a s P Q univ)
    rw [← (separate a s P Q).1] at he
    exact H.extra_total.ge.trans (he.trans (Nat.add_le_add_left (hu univ) _))
  omega

abbrev K₀ := (AlgebraicClosure F₃)
abbrev f₀ := extension F₃

abbrev relationSpace (a b : I → M F₃) (s : Set I) (ζ ξ ν : V K₀) :=
  dom (multiplier (upList f₀ a) s ζ ξ ν) (exteriorAnn (words (upList f₀ b) s).range)

section

variable {ξ η ζ ν : V K₀} (G : (Groups (upList f₀ a) (upList f₀ c) s (grow f₀ P) (grow f₀ Q) ζ ξ η ν)) {δ : K₀} {ω : s → K₀}

section

include G

theorem size_data :
    finrank K₀ (raw (upList f₀ a) (upList f₀ c) s (grow f₀ P) ξ ν) = 2 ∧ finrank K₀ (raw (upList f₀ a) (upList f₀ c) s (K₀ ∙ ξ) ξ ν) = 5 ∧
    finrank K₀ (domain (upList f₀ a) (upList f₀ b) s ζ ξ ν) + s.ncard = 2 * width b s + finrank K₀ (relationSpace a b s ζ ξ ν) := by
  obtain ⟨hl,hr⟩ := raw_dim H.cutSquare.lifted G.first
  rw [up_width,H.c_full.1] at hl hr
  refine ⟨?_,?_,?_⟩
  · unfold f₀ K₀;omega
  · unfold f₀ K₀;omega
  have hh := dom_dim (multiplier (upList f₀ a) s ζ ξ ν) (words (upList f₀ b) s).range
  rw [Set.fintypeCard_eq_ncard,show finrank K₀ (words (upList f₀ b) s).range = width (upList f₀ b) s from
      read_rank _ _,up_width] at hh
  exact hh

theorem ratio_dim :
    finrank K₀ (Hyper.join (multiplier (upList f₀ a) s ζ ξ ν) (raw (upList f₀ a) (upList f₀ c) s (grow f₀ P) ξ ν)) + finrank K₀ (relationSpace a b s ζ ξ ν) ≤ 8 := by
  have hd : (domain (upList f₀ a) (upList f₀ b) s ζ ξ ν) ≤ reading (upList f₀ a) (upList f₀ b) (upList f₀ c) s (grow f₀ P) ζ ξ ν η :=
    le_sup_left.trans (Five.domain_in H.cutSquare.lifted G.first G.second.hp)
  have he := reading_bound H.cutSquare.lifted G.first G.apart
  rw [(H.cutSquare.rigid _ _ _ G.first).exact_space,
    show finrank K₀ (words (upList (extension F₃) b) s).range = width (upList (extension F₃) b) s from read_rank _ _,up_width] at he
  have ha := finrank_mono hd
  have hh := H.size_data G
  have := H.b_dim
  change _ + finrank K₀ (Hyper.join (multiplier (upList f₀ a) s ζ ξ ν) (raw (upList f₀ a) (upList f₀ c) s (grow f₀ P) ξ ν)) + _ + 6 ≤ _ at he
  unfold f₀ K₀ at *
  omega

theorem ratio_cover : finrank K₀ (relationSpace a b s ζ ξ ν) ≤ 1 + (∑ L : Dir Q, (meter b s Q (row a s P L))) := by
  let E := domainCover a b s P Q
  have hD : finrank K₀ (domain (upList f₀ a) (upList f₀ b) s ζ ξ ν) ≤ readWidth (upList f₀ b) (spread f₀ E) s :=
    finrank_mono (H.domain_in_cover G)
  rw [Diag.spread_read] at hD
  have ha : perp (hull b s) ≤ E :=
    (perp_anti H.square.rows).trans (by rw [perp_rows]; exact le_sup_left)
  have he := read_sum b E s
  rw [inf_eq_right.mpr ha] at he
  have ht := H.cover_bound univ
  have hc : (⨆ L ∈ (univ : Finset (Dir Q)), (body b s (row a s P L))) = ⨆ L : Dir Q, (body b s (row a s P L)) := by
    apply iSup_congr
    intro L
    rw [iSup_pos (mem_univ L)]
  rw [hc] at ht
  change finrank F₃ E ≤ _ at ht
  have := H.size_data G
  have := dim_perp_hull b s
  have := H.b_dim
  omega

theorem eigen_product (hJ : (relationSpace a b s ζ ξ ν) = (raw (upList f₀ a) (upList f₀ c) s (K₀ ∙ ξ) ξ ν)) (hω : ω ∈ (exteriorTests (upList f₀ c) s (grow f₀ P)))
    (he : (multiplier (upList f₀ a) s ζ ξ ν) * ω = δ • ω) (X : M K₀) (hX : X ∈ spread f₀ (perp (hull a u))) :
    cellMult (upList f₀ a) s ξ ν X * ω ∈ (exteriorTests (upList f₀ c) s (grow f₀ P)) := by
  let v := words (upList f₀ a) s X * ω
  have ha : active (upList f₀ a) (spread f₀ (perp (hull a u))) ∩ active (upList f₀ c) (perp (byCols (grow f₀ P))) ⊆ s := by
    rw [active_up,H.full,← spread_cols,← spread_ann,active_up]
    exact fun _ hi => (H.cutSquare.extras_active hi.2).resolve_right hi.1
  have hl : spread f₀ (perp (hull a u)) ≤ byCols (grow f₀ P) := by
    rw [← spread_cols];exact spread_mono _ H.block
  have hv : v ∈ exteriorAnn (words (upList f₀ b) s).range :=
    shorten_orth (H.formula.baseChange f₀) hl ha hX ⟨_,hω,rfl⟩
  have hev : (multiplier (upList f₀ a) s ζ ξ ν) * v = δ • v := by
    unfold v
    rw [mul_left_comm,he,mul_smul_comm]
  have hv' : v ∈ (raw (upList f₀ a) (upList f₀ c) s (K₀ ∙ ξ) ξ ν) := by
    rw [← hJ]
    exact ⟨hv,show (multiplier (upList f₀ a) s ζ ξ ν) * v ∈ exteriorAnn (words (upList f₀ b) s).range by rw [hev];exact smul_mem _ _ hv⟩
  obtain ⟨w,hw,hw'⟩ := G.first.eigen_extra H.cutSquare.lifted.computes v hv' δ hev
  have h₀ : (exteriorFan (upList f₀ a) s ξ ν)⁻¹ * (exteriorFan (upList f₀ a) s ξ ν) = 1 := ratio_one G.first.full
  change (exteriorFan (upList f₀ a) s ξ ν) * w = words (upList f₀ a) s X * ω at hw'
  rw [cellMult,mul_assoc,← hw',← mul_assoc,h₀,one_mul]
  exact hw

theorem ratio_not_both (hJ : (relationSpace a b s ζ ξ ν) = (raw (upList f₀ a) (upList f₀ c) s (K₀ ∙ ξ) ξ ν)) (hs : Stable (multiplier (upList f₀ a) s ζ ξ ν) (exteriorTests (upList f₀ c) s (grow f₀ P))) : False := by
  have hst (X : spread f₀ (perp (hull a u))) : Stable (cellMult (upList f₀ a) s ξ ν X) (exteriorTests (upList f₀ c) s (grow f₀ P)) := by
    have hh : (exteriorTests (upList f₀ c) s (grow f₀ P)) ≤ (exteriorTests (upList f₀ c) s (grow f₀ P)).comap (scale (cellMult (upList f₀ a) s ξ ν X)) :=
      hs.lift fun w hw _ he => H.eigen_product G hJ hw he X X.property
    exact fun _ hw => hh hw
  exact no_exterior_stability f₀ H.square H.cutSquare.small_exterior H.cutSquare.many G.first hst

theorem price :
    (Stable (multiplier (upList f₀ a) s ζ ξ ν) (exteriorTests (upList f₀ c) s (grow f₀ P)) ∧ (∑ L : Dir Q, (meter b s Q (row a s P L))) = 5 ∧ (nonrow a b s P Q) = 1 + (Ray.extras c P (invert a s P Q)) ∧ (∑ L : Dir Q, (Ray.extras c P (row a s P L))) + (Ray.extras c P (invert a s P Q)) = 2) ∨
    ((relationSpace a b s ζ ξ ν) = (raw (upList f₀ a) (upList f₀ c) s (K₀ ∙ ξ) ξ ν) ∧ ¬ Stable (multiplier (upList f₀ a) s ζ ξ ν) (exteriorTests (upList f₀ c) s (grow f₀ P)) ∧
      ∃ ω ∈ (exteriorTests (upList f₀ c) s (grow f₀ P)), ω ≠ 0 ∧ (multiplier (upList f₀ a) s ζ ξ ν) * ω ∈ (exteriorTests (upList f₀ c) s (grow f₀ P))) := by
  have he := H.size_data G
  have hd := H.ratio_dim G
  have hg : finrank (AlgebraicClosure F₃) (raw (upList f₀ a) (upList f₀ c) s (K₀ ∙ ξ) ξ ν) = 5 := he.2.1
  unfold K₀ at he hd
  have hj : (raw (upList f₀ a) (upList f₀ c) s (K₀ ∙ ξ) ξ ν) ≤ (relationSpace a b s ζ ξ ν) := G.first.raw_in H.cutSquare.lifted.computes
  have hj' := finrank_mono hj
  have hD := dom_join_dim (multiplier (upList f₀ a) s ζ ξ ν) (raw (upList f₀ a) (upList f₀ c) s (grow f₀ P) ξ ν)
  have hx : Stable (multiplier (upList f₀ a) s ζ ξ ν) (exteriorTests (upList f₀ c) s (grow f₀ P)) ↔ Hyper.join (multiplier (upList f₀ a) s ζ ξ ν) (raw (upList f₀ a) (upList f₀ c) s (grow f₀ P) ξ ν) = (raw (upList f₀ a) (upList f₀ c) s (grow f₀ P) ξ ν) :=
    ⟨fun h => join_stable.mpr (h.scale _),fun h => stable_unscale G.first.full (join_stable.mp h)⟩
  have hc : (raw (upList f₀ a) (upList f₀ c) s (grow f₀ P) ξ ν) ≤ Hyper.join (multiplier (upList f₀ a) s ζ ξ ν) (raw (upList f₀ a) (upList f₀ c) s (grow f₀ P) ξ ν) := le_sup_left
  by_cases hs : Stable (multiplier (upList f₀ a) s ζ ξ ν) (exteriorTests (upList f₀ c) s (grow f₀ P))
  · have hJ : (relationSpace a b s ζ ξ ν) ≠ (raw (upList f₀ a) (upList f₀ c) s (K₀ ∙ ξ) ξ ν) := by
      intro hJ
      exact H.ratio_not_both G hJ hs
    have := finrank_lt_finrank_of_lt (lt_of_le_of_ne hj (Ne.symm hJ))
    have hu := H.ratio_cover G
    unfold K₀ at hu
    have := H.balance
    exact Or.inl ⟨hs,by omega,by omega,by omega⟩
  have := finrank_lt_finrank_of_lt (lt_of_le_of_ne hc
    (Ne.symm (mt hx.mpr hs)))
  refine Or.inr ⟨(Submodule.eq_of_le_of_finrank_eq hj (by omega)).symm,hs,?_⟩
  obtain ⟨w,hw,hw'⟩ := nonzero_of_dim (A := dom (multiplier (upList f₀ a) s ζ ξ ν) (raw (upList f₀ a) (upList f₀ c) s (grow f₀ P) ξ ν)) (by omega)
  obtain ⟨ω,hω,rfl⟩ := hw.1
  refine ⟨ω,hω,fun h => hw' (by rw [h,map_zero]),?_⟩
  obtain ⟨w,hw,heq⟩ := hw.2
  have hh : scale (exteriorFan (upList f₀ a) s ξ ν) w = scale (exteriorFan (upList f₀ a) s ξ ν) ((multiplier (upList f₀ a) s ζ ξ ν) * ω) := heq.trans (mul_left_comm (multiplier (upList f₀ a) s ζ ξ ν) (exteriorFan (upList f₀ a) s ξ ν) ω)
  rwa [← scale_inj G.first.full hh]

end

def Clean (a c : I → M F₃) (s : Set I) (P Q : Lines F₃) :=
  ∀ i ∈ s, Ray.extras c P (s \ (group a P Q i)) = 2

abbrev lit (c : I → M F₃) (s : Set I) (P : Lines F₃) :=
  s ∩ active c (perp (byCols P))

omit H [Fintype I] in
theorem over_dim (c : I → M F₃) (P : Lines F₃) (t : Set I) :
    readWidth (upList f₀ c) (perp (byCols (grow f₀ P))) t = Ray.extras c P t := by
  rw [← spread_cols,← spread_ann,Diag.spread_read]

theorem dim_ext : finrank K₀ (exteriorTests (upList f₀ c) s (grow f₀ P)) = 2 := (over_dim c P s).trans H.extra_total

omit H [Fintype I] in
theorem lit_up {i : I} (hi : i ∈ s) :
    i ∈ lit c s P ↔ ∃ w ∈ (exteriorTests (upList f₀ c) s (grow f₀ P)), w ⟨i,hi⟩ ≠ 0 := by
  have he : active (upList f₀ c) (perp (byCols (grow f₀ P))) = active c (perp (byCols P)) := by
    rw [← spread_cols,← spread_ann,active_up]
  rw [lit,← he]
  exact ⟨fun ⟨_,Z,hZ,hz⟩ => ⟨_,⟨Z,hZ,rfl⟩,hz⟩,
    by rintro ⟨_,⟨Z,hZ,rfl⟩,hz⟩;exact ⟨hi,Z,hZ,hz⟩⟩

theorem leaves (hc : Clean a c s P Q) (hω : ω ∈ (exteriorTests (upList f₀ c) s (grow f₀ P))) (hw : ω ≠ 0)
    (hi : i ∈ s) : ∃ j : s, ω j ≠ 0 ∧ j.val ∉ (group a P Q i) := by
  let t := s \ (group a P Q i)
  obtain ⟨Z,hZ,rfl⟩ := hω
  by_contra! hno
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hw
  let S := perp (byCols (grow f₀ P))
  have hh : S ⊓ perp (hull (upList f₀ c) s) < S ⊓ perp (hull (upList f₀ c) t) := by
    refine lt_of_le_not_ge (inf_le_inf_left _ (perp_anti (hull_mono _ Set.sdiff_subset))) ?_
    intro he
    have hu : Z ∈ perp (hull (upList f₀ c) t) := mem_perp_hull.mpr
      fun _ hk => by_contra fun hn => hk.2 (hno ⟨_,hk.1⟩ hn)
    exact hj (mem_perp_hull.mp (he ⟨hZ,hu⟩).2 _ j.property)
  have := finrank_lt_finrank_of_lt hh
  have ha := read_sum (upList f₀ c) S s
  have hb := read_sum (upList f₀ c) S t
  have hr : readWidth (upList f₀ c) S s = 2 := H.dim_ext
  have hr' : readWidth (upList f₀ c) S t = 2 := (over_dim _ _ _).trans (hc i hi)
  omega

section

include G

theorem zero_on_cell (hc : Clean a c s P Q) (hJ : (relationSpace a b s ζ ξ ν) = (raw (upList f₀ a) (upList f₀ c) s (K₀ ∙ ξ) ξ ν))
    (hω : ω ∈ (exteriorTests (upList f₀ c) s (grow f₀ P))) (he : (multiplier (upList f₀ a) s ζ ξ ν) * ω = δ • ω) : ω = 0 := by
  by_contra hw
  have hl (X : M K₀) (hX : X ∈ spread f₀ (perp (hull a u))) :
      cellMult (upList f₀ a) s ξ ν X * ω ∈ K₀ ∙ ω := by
    by_contra hn
    have ha : Apart K₀ ω (cellMult (upList f₀ a) s ξ ν X * ω) := ⟨hw,hn⟩
    refine H.ratio_not_both G hJ ?_
    intro w h
    obtain ⟨d,e,rfl⟩ := ha.expand H.dim_ext hω (H.eigen_product G hJ hω he X hX) h
    have he' : (multiplier (upList f₀ a) s ζ ξ ν) * (cellMult (upList f₀ a) s ξ ν X * ω) =
        δ • (cellMult (upList f₀ a) s ξ ν X * ω) := by
      rw [mul_left_comm,he,mul_smul_comm]
    rw [mul_add,mul_smul_comm,mul_smul_comm,he,he',← smul_comm δ d,← smul_comm δ e,← smul_add]
    exact smul_mem _ _ h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
  obtain ⟨j,hj,hij⟩ := H.leaves hc hω hw i.property
  have hh : same a (perp (hull a u)) i j := by
    refine same_down f₀ ?_
    intro X hX
    obtain ⟨d,hd⟩ := mem_span_singleton.mp (hl X hX)
    have h' : ((exteriorFan (upList f₀ a) s ξ ν) i)⁻¹ * trace ((upList f₀ a) i * X) = ((exteriorFan (upList f₀ a) s ξ ν) j)⁻¹ * trace ((upList f₀ a) j * X) :=
      (on_eigen hd.symm i hi).trans (on_eigen hd.symm j hj).symm
    exact ⟨fun h0 => (mul_eq_zero.mp (h'.symm.trans (by rw [h0,mul_zero]))).resolve_left
      (inv_ne_zero (G.first.full _)),fun h0 => (mul_eq_zero.mp (h'.trans (by rw [h0,mul_zero]))).resolve_left
      (inv_ne_zero (G.first.full _))⟩
  exact hij (same_cell_mem (show same a (rectangle P Q) i j from fun _ hx => hh _ (H.incl hx))
    (in_cell (H.scope.ge i.property)))

theorem eigen_row (hc : (Clean a c s P Q)) (hω : ω ∈ (exteriorTests (upList f₀ c) s (grow f₀ P))) (hw : ω ≠ 0)
    (he : (multiplier (upList f₀ a) s ζ ξ ν) * ω = δ • ω) : ∃ L : Dir Q, ∀ i : s, ω i ≠ 0 → i.val ∈ (row a s P L) := by
  refine H.dyad_support G ?_ he hw
  intro i hi
  by_contra hn
  obtain ⟨j,hj,hij⟩ := H.leaves hc hω hw i.property
  have hh := (on_eigen he i hi).trans (on_eigen he j hj).symm
  have hs := G.same_cell H.cutSquare.lifted.left H.cutSquare.lifted.right i j hh (G.separate _ _ hh hn)
  rw [← spread_rectangle] at hs
  exact hij (same_cell_mem (same_down f₀ hs) (in_cell (H.scope.ge i.property)))

theorem stable_rows (hc : (Clean a c s P Q)) (hs : Stable (multiplier (upList f₀ a) s ζ ξ ν) (exteriorTests (upList f₀ c) s (grow f₀ P))) :
    (Ray.extras c P (invert a s P Q)) = 0 := by
  refine (read_zero _ _ _).mpr ?_
  intro i hi h
  obtain ⟨w,hw,hiw⟩ := (lit_up hi.1).mp ⟨hi.1,h⟩
  have he : (exteriorTests (upList f₀ c) s (grow f₀ P)) ≤ silent (K := K₀) (⟨i,hi.1⟩ : s) := by
    refine hs.lift ?_
    intro v hv d hd
    by_cases hz : v = 0
    · rw [hz];exact zero_mem _
    obtain ⟨L,hL⟩ := H.eigen_row G hc hv hz hd
    exact show v ⟨i,hi.1⟩ = 0 from by_contra fun hh =>
      hi.2 (Set.mem_iUnion.mpr ⟨L,hL ⟨i,hi.1⟩ hh⟩)
  exact hiw (he hw)

end

def Peer (a : I → M F₃) (s : Set I) (P Q : Lines F₃) (i j : I) :=
  j ∈ (group a P Q i) ∨ ∃ L : Dir Q, i ∈ (row a s P L) ∧ j ∈ (row a s P L)

section

include G

theorem peer_of_eq (i j : s) (he : (multiplier (upList f₀ a) s ζ ξ ν) i = (multiplier (upList f₀ a) s ζ ξ ν) j) :
    Peer a s P Q i j := by
  by_cases hn : (multiplier (upList f₀ a) s ζ ξ ν) i ≠ multiplier (upList f₀ a) s ζ η ν i
  · have hs := G.same_cell H.cutSquare.lifted.left H.cutSquare.lifted.right i j he (G.separate _ _ he hn)
    rw [← spread_rectangle] at hs
    exact .inl (same_cell_mem (same_down f₀ hs) (in_cell (H.scope.ge i.property)))
  let w : s → K₀ := fun k => if (multiplier (upList f₀ a) s ζ ξ ν) k = (multiplier (upList f₀ a) s ζ ξ ν) i then 1 else 0
  have hw (k : s) : w k ≠ 0 ↔ (multiplier (upList f₀ a) s ζ ξ ν) k = (multiplier (upList f₀ a) s ζ ξ ν) i := by simp [w]
  have hw' : ∀ k, w k ≠ 0 → (multiplier (upList f₀ a) s ζ ξ ν) k = (multiplier (upList f₀ a) s ζ ξ ν) i := fun k => (hw k).mp
  have hd : Five.Dyadic (upList f₀ a) s ζ ξ η ν w := fun k hk =>
    (hw' k hk).trans ((not_ne_iff.mp hn).trans (G.agree _ _ (hw' k hk).symm))
  obtain ⟨L,hL⟩ := H.dyad_support G hd (scaled_on hw') (fun hh => (hw i).mpr rfl (congrFun hh i))
  exact .inr ⟨L,hL i ((hw i).mpr rfl),hL j ((hw j).mpr he.symm)⟩

theorem cell_eq_ratio (i j : s) (hj : j.val ∈ group a P Q i.val) : (multiplier (upList f₀ a) s ζ ξ ν) i = (multiplier (upList f₀ a) s ζ ξ ν) j := by
  have hh : j.val ∈ cell (upList f₀ a) (rectangle (grow f₀ P) (grow f₀ Q)) i := by
    rw [← spread_rectangle,Diag.spread_cell];exact hj
  obtain ⟨d,hd⟩ := cell_ratio (H.cutSquare.lifted.present i.property) hh
  have he (r) (hr : r ∈ (grow f₀ Q)) :
      exteriorFan (upList f₀ a) s ξ r i = d * exteriorFan (upList f₀ a) s ξ r j := by
    have hu := hd _ (dy_rect G.first.hp hr)
    rw [Matrix.sub_mul,Matrix.smul_mul,trace_sub,trace_smul,smul_eq_mul] at hu
    exact sub_eq_zero.mp hu
  apply mul_right_cancel₀ (G.first.full i)
  rw [Five.ratio_mul G.first,he _ (in_rows G.first).2,
    he _ (in_rows G.first).1,mul_left_comm ((multiplier (upList f₀ a) s ζ ξ ν) j),Five.ratio_mul G.first]

omit H G in
theorem grow_le_of_le {L Q : Lines F₃} (h : L ≤ Q) : grow f₀ L ≤ grow f₀ Q :=
  (grow_le _).mpr fun _ hp => (grow_le _).mp le_rfl _ (h hp)

omit H G [Fintype I] in
theorem row_up {v r : V K₀} (hi : i ∈ (row a s P L)) (hv : v ∈ (grow f₀ P)) (hr : r ∈ grow f₀ L) :
    trace ((upList f₀ a) i * dy v r) = 0 := by
  have hh : i ∉ active (upList f₀ a) (rectangle (grow f₀ P) (grow f₀ L)) := by
    rw [← spread_rectangle,active_up]
    exact hi.2
  exact not_ne_iff.mp fun h => hh ⟨_,dy_rect hv hr,h⟩

theorem row_eq_ratio (i j : s) (L : Dir Q) (hi : i.val ∈ (row a s P L)) (hj : j.val ∈ (row a s P L)) :
    (multiplier (upList f₀ a) s ζ ξ ν) i = (multiplier (upList f₀ a) s ζ ξ ν) j := by
  obtain ⟨r,hr,hr'⟩ := nonzero_of_dim (A := grow f₀ L.val) (by rw [grow_dim,L.property.2];decide)
  have he : ζ - (multiplier (upList f₀ a) s ζ ξ ν) i • ν ∈ K₀ ∙ r := by
    refine comes_down H.cutSquare.lifted.right (in_rows G.first).1
      (X := (upList f₀ a) i) (u := ξ) (G.first.full i)
      (sub_mem (in_rows G.first).2 (smul_mem _ _ (in_rows G.first).1)) ?_
      (grow_le_of_le L.property.1 hr) hr' (row_up hi G.first.hp hr)
    rw [dy,vecMulVec_sub,vecMulVec_smul,Matrix.mul_sub,Matrix.mul_smul,trace_sub,
      trace_smul,smul_eq_mul,sub_eq_zero]
    exact (Five.ratio_mul G.first i).symm
  have hh := row_up hj G.first.hp ((span_singleton_le_iff_mem _ _).mpr hr he)
  rw [dy,vecMulVec_sub,vecMulVec_smul,Matrix.mul_sub,Matrix.mul_smul,trace_sub,
      trace_smul,smul_eq_mul,sub_eq_zero] at hh
  exact mul_right_cancel₀ (G.first.full j) (hh.symm.trans (Five.ratio_mul G.first j).symm)

theorem peer_iff (i j : s) : Peer a s P Q i j ↔ (multiplier (upList f₀ a) s ζ ξ ν) i = (multiplier (upList f₀ a) s ζ ξ ν) j :=
  ⟨fun h => h.elim (H.cell_eq_ratio G i j) (fun ⟨L,hi,hj⟩ => H.row_eq_ratio G i j L hi hj),
    H.peer_of_eq G i j⟩

end

def Matched (a c : I → M F₃) (s : Set I) (P Q : Lines F₃) :=
  ∀ i ∈ (lit c s P), ∀ j ∈ (lit c s P), Peer a s P Q i j ↔ j ∈ cell c (perp (byCols P)) i

section

include G

theorem matching (hω : ω ∈ (exteriorTests (upList f₀ c) s (grow f₀ P))) (he : (multiplier (upList f₀ a) s ζ ξ ν) * ω ∈ (exteriorTests (upList f₀ c) s (grow f₀ P))) (ha : Apart K₀ ω ((multiplier (upList f₀ a) s ζ ξ ν) * ω)) :
    Matched a c s P Q := by
  have hn (i : s) (hi : i.val ∈ (lit c s P)) : ω i ≠ 0 := by
    obtain ⟨w,hw,hwi⟩ := (lit_up i.property).mp hi
    obtain ⟨d,e,rfl⟩ := ha.expand H.dim_ext hω he hw
    intro hz;apply hwi;simp [hz]
  intro i hi j hj
  let k : s := ⟨i,hi.1⟩
  let l : s := ⟨j,hj.1⟩
  rw [H.peer_iff G k l]
  constructor
  · intro hm
    have hs : same c (perp (byCols P)) i j := by
      refine same_down f₀ ?_
      rw [spread_ann,spread_cols]
      intro Z hZ
      have hh : words (upList f₀ c) s Z ∈ (exteriorTests (upList f₀ c) s (grow f₀ P)) := ⟨Z,hZ,rfl⟩
      obtain ⟨d,e,hde⟩ := ha.expand H.dim_ext hω he hh
      have hv (r : s) (hr : r.val ∈ (lit c s P)) :
          trace ((upList f₀ c) r * Z) = 0 ↔ d + e * (multiplier (upList f₀ a) s ζ ξ ν) r = 0 := by
        change words (upList f₀ c) s Z r = 0 ↔ _
        rw [hde,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,
          smul_eq_mul,← mul_assoc,← add_mul,mul_eq_zero,or_iff_left (hn _ hr)]
      exact (hv k hi).trans (by rw [hm];exact (hv l hj).symm)
    exact same_cell_mem hs (in_cell hi.2)
  intro h
  have hi' : i ∈ active (upList f₀ c) (perp (byCols (grow f₀ P))) := by
    rw [← spread_cols,← spread_ann,active_up];exact hi.2
  have hj' : j ∈ cell (upList f₀ c) (perp (byCols (grow f₀ P))) i := by
    rw [← spread_cols,← spread_ann,Diag.spread_cell];exact h
  obtain ⟨d,hd⟩ := cell_ratio hi' hj'
  have hu (w) (hw : w ∈ (exteriorTests (upList f₀ c) s (grow f₀ P))) : w k = d * w l := by
    obtain ⟨Z,hZ,rfl⟩ := hw
    have hh := hd Z hZ
    rw [Matrix.sub_mul,Matrix.smul_mul,trace_sub,trace_smul,smul_eq_mul] at hh
    exact sub_eq_zero.mp hh
  have hh := hu _ he
  rw [Pi.mul_apply,Pi.mul_apply,mul_left_comm d,← hu _ hω] at hh
  exact mul_right_cancel₀ (hn k hi) hh

end

def Rich (a c : I → M F₃) (s : Set I) (P Q : Lines F₃) :=
  ∀ i j k : s, ∃ l ∈ (lit c s P),
    ¬ Peer a s P Q i l ∧ ¬ Peer a s P Q j l ∧ ¬ Peer a s P Q k l

include G

theorem no_eigen (hc : (Clean a c s P Q)) (hJ : (relationSpace a b s ζ ξ ν) = (raw (upList f₀ a) (upList f₀ c) s (K₀ ∙ ξ) ξ ν))
    (hω : ω ∈ exteriorAnn (words (upList f₀ b) s).range) (he : (multiplier (upList f₀ a) s ζ ξ ν) * ω = δ • ω) : ω = 0 := by
  have hh : ω ∈ (raw (upList f₀ a) (upList f₀ c) s (K₀ ∙ ξ) ξ ν) := by
    rw [← hJ];exact ⟨hω,show (multiplier (upList f₀ a) s ζ ξ ν) * ω ∈ exteriorAnn (words (upList f₀ b) s).range by
      rw [he];exact smul_mem _ _ hω⟩
  obtain ⟨w,hw,rfl⟩ := G.first.eigen_extra H.cutSquare.lifted.computes ω hh δ he
  have he' : (multiplier (upList f₀ a) s ζ ξ ν) * w = δ • w := by
    apply scale_inj G.first.full
    rw [map_smul,← he]
    exact mul_left_comm _ _ _
  rw [H.zero_on_cell G hc hJ hw he',map_zero]

theorem skips_two (hc : (Clean a c s P Q)) (hJ : (relationSpace a b s ζ ξ ν) = (raw (upList f₀ a) (upList f₀ c) s (K₀ ∙ ξ) ξ ν)) (hω : ω ∈ (exteriorTests (upList f₀ c) s (grow f₀ P)))
    (hw : ω ≠ 0) (d e : K₀) :
    ∃ i : s, ω i ≠ 0 ∧ (multiplier (upList f₀ a) s ζ ξ ν) i ≠ d ∧ (multiplier (upList f₀ a) s ζ ξ ν) i ≠ e := by
  by_contra! hno
  let v := scale (exteriorFan (upList f₀ a) s ξ ν) ω
  have hv : v ∈ (raw (upList f₀ a) (upList f₀ c) s (grow f₀ P) ξ ν) := ⟨ω,hω,rfl⟩
  have hh : v ∈ (relationSpace a b s ζ ξ ν) := by
    refine G.first.raw_in H.cutSquare.lifted.computes ?_
    obtain ⟨Z,hZ,rfl⟩ := hω
    exact ⟨_,⟨Z,perp_anti (cols_sub ((span_singleton_le_iff_mem _ _).mpr G.first.hp)) hZ,rfl⟩,rfl⟩
  have hv' : (multiplier (upList f₀ a) s ζ ξ ν) * v - d • v ∈ exteriorAnn (words (upList f₀ b) s).range :=
    sub_mem hh.2 (smul_mem _ _ hh.1)
  have he : (multiplier (upList f₀ a) s ζ ξ ν) * ((multiplier (upList f₀ a) s ζ ξ ν) * v - d • v) = e • ((multiplier (upList f₀ a) s ζ ξ ν) * v - d • v) := by
    refine scaled_on ?_
    intro i hi
    apply hno i
    · intro h
      have hh : v i = 0 := by change (exteriorFan (upList f₀ a) s ξ ν) i * ω i = 0;rw [h,mul_zero]
      exact hi (by simp [hh])
    intro h
    exact hi (by simp [h])
  have he' := sub_eq_zero.mp (H.no_eigen G hc hJ hv' he)
  have he'' := H.no_eigen G hc hJ hh.1 he'
  exact hw (scale_inj G.first.full (he''.trans (map_zero _).symm))

theorem rich_in (hc : (Clean a c s P Q)) (hJ : (relationSpace a b s ζ ξ ν) = (raw (upList f₀ a) (upList f₀ c) s (K₀ ∙ ξ) ξ ν))
    (hω : ω ∈ (exteriorTests (upList f₀ c) s (grow f₀ P))) (he : (multiplier (upList f₀ a) s ζ ξ ν) * ω ∈ (exteriorTests (upList f₀ c) s (grow f₀ P))) (ha : Apart K₀ ω ((multiplier (upList f₀ a) s ζ ξ ν) * ω))
    (i j k : s) :
    ∃ l ∈ (lit c s P), ¬ Peer a s P Q i l ∧ ¬ Peer a s P Q j l ∧ ¬ Peer a s P Q k l := by
  let w := (multiplier (upList f₀ a) s ζ ξ ν) * ω - (multiplier (upList f₀ a) s ζ ξ ν) i • ω
  have hw : w ∈ (exteriorTests (upList f₀ c) s (grow f₀ P)) := sub_mem he (smul_mem _ _ hω)
  have hw' : w ≠ 0 := sub_ne_zero.mpr (fun h => ha.2 (mem_span_singleton.mpr ⟨_,h.symm⟩))
  obtain ⟨l,hl,hj,hk⟩ := H.skips_two G hc hJ hw hw' ((multiplier (upList f₀ a) s ζ ξ ν) j) ((multiplier (upList f₀ a) s ζ ξ ν) k)
  refine ⟨l,(lit_up l.property).mpr ⟨w,hw,hl⟩,?_,mt (H.peer_iff G j l).mp (Ne.symm hj),
    mt (H.peer_iff G k l).mp (Ne.symm hk)⟩
  intro hi
  exact hl (by simp [w, (H.peer_iff G i l).mp hi])

def Free (a b : I → M F₃) (s : Set I) (P Q : Lines F₃) :=
  ∀ i ∈ s, ∀ t ⊆ s, (∀ j ∈ t, Peer a s P Q i j) → width b t = t.ncard

theorem peer_independent (hc : (Clean a c s P Q)) (hJ : (relationSpace a b s ζ ξ ν) = (raw (upList f₀ a) (upList f₀ c) s (K₀ ∙ ξ) ξ ν)) :
    Free a b s P Q := by
  intro i hi t ht ht'
  refine Nat.le_antisymm (width_le _ _) (le_of_not_gt fun hsmall => ?_)
  rw [← up_width f₀] at hsmall
  obtain ⟨v,⟨j,hj,hjv⟩,hv,he⟩ := unused_relation hsmall ht
  let w : s → K₀ := fun k => v k
  have hw : w ∈ exteriorAnn (words (upList f₀ b) s).range := by
    refine exteriorAnn_mem.mpr ?_
    rintro _ ⟨Y,rfl⟩
    rw [dotProduct_comm]
    have hh := he Y
    rw [sum_subtype (F := inferInstanceAs (Fintype s)) (p := (· ∈ s)) s.toFinset
      (fun i => Set.mem_toFinset) (fun i => trace ((upList f₀ b) i * Y) * v i)] at hh
    exact hh
  have hw' : (multiplier (upList f₀ a) s ζ ξ ν) * w = (multiplier (upList f₀ a) s ζ ξ ν) ⟨i,hi⟩ • w :=
    scaled_on (fun k hk => ((H.peer_iff G ⟨i,hi⟩ k).mp (ht' k (hv _ hk))).symm)
  exact hjv (congrFun (H.no_eigen G hc hJ hw hw') ⟨j,ht hj⟩)

structure FourGroups (a b c : I → M F₃) (s : Set I) (P Q : Lines F₃) : Prop where
  clean : (Clean a c s P Q)
  free : Free a b s P Q
  matched : Matched a c s P Q
  rich : Rich a c s P Q

omit G in
theorem types (hc : (Clean a c s P Q)) :
    ((∑ L : Dir Q, (meter b s Q (row a s P L))) = 5 ∧ (∑ L : Dir Q, (Ray.extras c P (row a s P L))) = 2 ∧ (nonrow a b s P Q) = 1 ∧ (Ray.extras c P (invert a s P Q)) = 0) ∨ FourGroups a b c s P Q := by
  obtain ⟨ζ,ξ,η,ν,G⟩ := H.cutSquare.lifted.groups
  rcases H.price G with ⟨hs,hk,hb,he⟩ | ⟨hJ,_,w,hw,hw',he⟩
  · have := H.stable_rows G hc hs
    exact Or.inl ⟨hk,by omega,by omega,this⟩
  have ha : Apart K₀ w (multiplier (upList f₀ a) s ζ ξ ν * w) := by
    refine ⟨hw',?_⟩
    intro hh
    obtain ⟨d,hd⟩ := mem_span_singleton.mp hh
    exact hw' (H.zero_on_cell G hc hJ hw hd.symm)
  exact Or.inr ⟨hc,H.peer_independent G hc hJ,H.matching G hw he ha,H.rich_in G hc hJ hw he ha⟩

end

theorem flat_gain (L : Dir Q) : (Ray.extras c P (s \ row a s P L)) + (Ray.extras c P (row a s P L ∪ invert a s P Q)) ≤ (nonrow a b s P Q) + 1 := by
  obtain ⟨x,hx,hx'⟩ := nonzero_of_dim (A := L.val) (by rw [L.property.2];decide)
  obtain ⟨y,hy,ha⟩ := pair_inside H.right.ge (L.property.1 hx) hx'
  let A := hull c (s \ row a s P L)
  let B := (byCols P) ⊔ hull c (row a s P L ∪ invert a s P Q)
  have he : B.map (LinearMap.inr F₃ (M F₃) (M F₃)) ≤ (flat a c P x y s) ⊓ (LinearMap.fst F₃ (M F₃) (M F₃)).ker := by
    rintro _ ⟨Y,hY,rfl⟩
    exact ⟨H.flat_second L hx hy ha hY,rfl⟩
  have hk := finrank_mono he
  rw [dim_inj B (LinearMap.inr F₃ (M F₃) (M F₃)) LinearMap.inr_injective] at hk
  have h₁ := finrank_mono (H.flat_first L hx ha.1 y)
  have h₂ := dim_map (LinearMap.fst F₃ (M F₃) (M F₃)) (flat a c P x y s)
  have hB : (byCols P) ≤ A := row_hull L (H.formula.computes (H.row_active L).le)
  have hg := inside_count c P (s \ row a s P L)
  rw [inf_eq_left.mpr hB,cols_dim,H.left] at hg
  have h₆ := finrank_sup_add_finrank_inf_eq (byCols P) (hull c (row a s P L ∪ invert a s P Q))
  rw [cols_dim,H.left] at h₆
  have h₇ := inside_count c P (row a s P L ∪ invert a s P Q)
  unfold width at hg h₇
  have := H.cost_flat (L.property.1 hx) hy
  unfold B at hk
  omega

omit H [Fintype I] in
theorem lit_pos (hi : i ∈ (lit c s P)) (ht : i ∈ t) : 1 ≤ Ray.extras c P t := by
  by_contra! h
  exact (read_zero _ _ _).mp (Nat.lt_one_iff.mp h) ht hi.2

omit H [Fintype I] in
theorem lit_two (hi : i ∈ (lit c s P)) (hj : j ∈ (lit c s P)) (hn : j ∉ cell c (perp (byCols P)) i)
    (ht : i ∈ t) (ht' : j ∈ t) : 2 ≤ Ray.extras c P t := by
  obtain ⟨Z,hZ,hz⟩ := show j ∈ active c (cut c (perp (byCols P)) i) from by_contra fun h => hn ⟨hj.2,h⟩
  exact Nat.succ_le_of_lt (lt_of_le_of_lt (lit_pos hi (Set.mem_singleton i))
    (read_strict (Set.singleton_subset_iff.mpr ht) hZ.1 ht' hz
      (by rintro _ rfl;exact hZ.2)))

theorem extra_le (ht : t ⊆ s) : Ray.extras c P t ≤ 2 :=
  (read_mono c (perp (byCols P)) ht).trans H.extra_total.le

omit H [Fintype I] in
theorem lit_pick (ht : t ⊆ s) (h : 1 ≤ Ray.extras c P t) : ∃ i ∈ t, i ∈ (lit c s P) := by
  by_contra! hh
  have he : Ray.extras c P t = 0 := (read_zero _ _ _).mpr (fun i hi hi' => hh i hi ⟨ht hi,hi'⟩)
  omega

theorem lit_row_inv {L : Dir Q} (hi : i ∈ (row a s P L)) (hj : j ∈ (invert a s P Q)) : ¬ (Peer a s P Q i j) := by
  rintro (h|⟨R,_,hr⟩)
  · exact hj.2 (Set.mem_iUnion.mpr ⟨L,⟨hj.1,by
      rintro ⟨X,hx,hxj⟩
      exact hi.2 ⟨X,hx,cell_seen (show X ∈ (rectangle P Q) from ⟨hx.1,rows_sub L.property.1 hx.2⟩)
        hxj ((cell_eq h).le (in_cell (H.scope.ge hi.1)))⟩⟩⟩)
  exact hj.2 (Set.mem_iUnion.mpr ⟨R,hr⟩)

section

variable (F : (FourGroups a b c s P Q))
include F

theorem lit_off (L : Dir Q) : (Ray.extras c P (s \ row a s P L)) = 2 := by
  refine Nat.le_antisymm (H.extra_le Set.sdiff_subset) ?_
  by_cases hh : 1 ≤ (Ray.extras c P (row a s P L))
  · obtain ⟨i,hi,hi'⟩ := lit_pick Set.sdiff_subset hh
    let x : s := ⟨i,hi.1⟩
    obtain ⟨j,hj,hij,_⟩ := F.rich x x x
    obtain ⟨k,hk,hik,hjk,_⟩ := F.rich x ⟨j,hj.1⟩ x
    exact lit_two hj hk (mt (F.matched j hj k hk).mpr hjk)
      ⟨hj.1,fun h => hij (.inr ⟨L,hi,h⟩)⟩ ⟨hk.1,fun h => hik (.inr ⟨L,hi,h⟩)⟩
  have he := read_union c (perp (byCols P)) (s \ row a s P L) (row a s P L)
  rw [Set.sdiff_union_of_subset (show (row a s P L) ⊆ s from Set.sdiff_subset)] at he
  change Ray.extras c P s ≤ (Ray.extras c P (s \ row a s P L)) + (Ray.extras c P (row a s P L)) at he
  rw [H.extra_total] at he
  omega

theorem lift_row (L : Dir Q) (hh : 1 ≤ (Ray.extras c P (row a s P L))) : 2 + min (Ray.extras c P (invert a s P Q)) 1 ≤ (nonrow a b s P Q) := by
  have hh' := H.lit_off F L
  have hg := H.flat_gain L
  have ha := read_mono c (perp (byCols P)) (Set.subset_union_left (s := (row a s P L)) (t := (invert a s P Q)))
  change (Ray.extras c P (row a s P L)) ≤ (Ray.extras c P (row a s P L ∪ invert a s P Q)) at ha
  by_cases hc : 1 ≤ (Ray.extras c P (invert a s P Q))
  · obtain ⟨i,hi,hi'⟩ := lit_pick Set.sdiff_subset hh
    obtain ⟨j,hj,hj'⟩ := lit_pick Set.sdiff_subset hc
    have := lit_two hi' hj' (mt (F.matched i hi' j hj').mpr (H.lit_row_inv hi hj))
      (show i ∈ (row a s P L ∪ invert a s P Q) from Or.inl hi) (Or.inr hj)
    omega
  omega

end

omit H [Fintype I] in
theorem which (hi : i ∈ s) :
    i ∈ (invert a s P Q) ∨ ∃ L : Dir Q, i ∈ (row a s P L) := by
  by_cases hh : i ∈ ⋃ L : Dir Q, (row a s P L)
  · exact Or.inr (Set.mem_iUnion.mp hh)
  exact Or.inl ⟨hi,hh⟩

omit H [Fintype I] in
theorem outside_row {L R : Dir Q} (hi : i ∈ (row a s P L)) (hj : j ∈ (row a s P R)) (hn : ¬ (Peer a s P Q i j)) : L ≠ R :=
  fun h => hn (.inr ⟨L,hi,h.symm ▸ hj⟩)

omit H [Fintype I] in
theorem sum_three {L R S : Dir Q} (hlr : L ≠ R) (hls : L ≠ S) (hrs : R ≠ S)
    (hl : 1 ≤ (Ray.extras c P (row a s P L))) (hr : 1 ≤ Ray.extras c P (row a s P R))
    (hs : 1 ≤ Ray.extras c P (row a s P S)) :
    3 ≤ (∑ L : Dir Q, (Ray.extras c P (row a s P L))) := by
  have hh : (∑ L ∈ ({L,R,S} : Finset _), (Ray.extras c P (row a s P L))) ≤ (∑ L : Dir Q, (Ray.extras c P (row a s P L))) := sum_le_sum_of_subset (subset_univ _)
  rw [sum_insert (by simp [hlr,hls]),sum_pair hrs] at hh
  omega

section

variable (F : (FourGroups a b c s P Q))
include F

theorem lit_regular : 1 ≤ (Ray.extras c P (invert a s P Q)) := by
  by_contra! h
  have hu (i : I) (hi : i ∈ (lit c s P)) : ∃ L : Dir Q, i ∈ (row a s P L) :=
    (which (a := a) (P := P) (Q := Q) hi.1).resolve_left fun he => h.not_ge (lit_pos hi he)
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show (lit c s P).ncard ≠ 0 from
    Nat.ne_of_gt ((by decide : 0 < 7).trans_le H.many))
  let a₁ : s := ⟨i,hi.1⟩
  obtain ⟨j,hj,hij,_⟩ := F.rich a₁ a₁ a₁
  let a₂ : s := ⟨j,hj.1⟩
  obtain ⟨k,hk,hik,hjk,_⟩ := F.rich a₁ a₂ a₂
  obtain ⟨l,hl,hil,hjl,hkl⟩ := F.rich a₁ a₂ ⟨k,hk.1⟩
  obtain ⟨L,hL⟩ := hu i hi
  obtain ⟨R,hR⟩ := hu j hj
  obtain ⟨U,hU⟩ := hu k hk
  obtain ⟨V,hV⟩ := hu l hl
  have hm : (∑ L ∈ ({L,R,U,V} : Finset _), (Ray.extras c P (row a s P L))) ≤ (∑ L : Dir Q, (Ray.extras c P (row a s P L))) :=
    sum_le_sum_of_subset (subset_univ _)
  rw [sum_insert (by simp [outside_row hL hR hij,outside_row hL hU hik,outside_row hL hV hil]),
      sum_insert (by simp [outside_row hR hU hjk,outside_row hR hV hjl]),
      sum_pair (outside_row hU hV hkl)] at hm
  have := H.lift_row F L (lit_pos hi hL)
  have := lit_pos hi hL
  have := lit_pos hj hR
  have := lit_pos hk hU
  have := lit_pos hl hV
  have := H.balance
  omega

theorem lit_pair :
    ∃ i ∈ (invert a s P Q), i ∈ (lit c s P) ∧ ∃ j ∈ (invert a s P Q), j ∈ (lit c s P) ∧ j ∉ (group a P Q i) := by
  have hp := H.lit_regular F
  obtain ⟨i,hi,hi'⟩ := lit_pick Set.sdiff_subset hp
  refine ⟨i,hi,hi',?_⟩
  by_contra! h
  let a₁ : s := ⟨i,hi.1⟩
  have hu (j : I) (hj : j ∈ (lit c s P)) (hn : ¬ (Peer a s P Q i j)) : ∃ L : Dir Q, j ∈ (row a s P L) :=
    (which (a := a) (P := P) (Q := Q) hj.1).resolve_left fun he => hn (.inl (h j he hj))
  obtain ⟨j,hj,hij,_⟩ := F.rich a₁ a₁ a₁
  let a₂ : s := ⟨j,hj.1⟩
  obtain ⟨k,hk,hik,hjk,_⟩ := F.rich a₁ a₂ a₂
  obtain ⟨l,hl,hil,hjl,hkl⟩ := F.rich a₁ a₂ ⟨k,hk.1⟩
  obtain ⟨R,hR⟩ := hu j hj hij
  obtain ⟨U,hU⟩ := hu k hk hik
  obtain ⟨V,hV⟩ := hu l hl hil
  have := sum_three (outside_row hR hU hjk) (outside_row hR hV hjl) (outside_row hU hV hkl)
    (lit_pos hj hR) (lit_pos hk hU) (lit_pos hl hV)
  have := H.lift_row F R (lit_pos hj hR)
  have := H.balance
  omega

end

omit H [Fintype I] in
theorem ternary_pair : ∀ d e : F₃, d ≠ 0 → e ≠ 0 →
    (d + e ≠ 0 ∧ d - e = 0) ∨ (d - e ≠ 0 ∧ d + e = 0) := by decide

theorem same_zero (hi : i ∈ (lit c s P)) (hj : j ∈ (lit c s P))
    (hZ : Z ∈ (perp (byCols P))) (hz : trace (c i * Z) = 0) (hz' : trace (c j * Z) = 0)
    (he : (s ∩ seen c Z).Nonempty) : j ∈ (cell c (perp (byCols P)) i) := by
  by_contra hn
  obtain ⟨k,hk,hk'⟩ := he
  have ha := lit_two hi hj hn (Set.mem_insert i {j}) (Set.mem_insert_of_mem _ (Set.mem_singleton j))
  have hh : Ray.extras c P {i,j} < Ray.extras c P s :=
    read_strict (Set.pair_subset_iff.mpr ⟨hi.1,hj.1⟩) hZ hk hk'
      (by rintro _ (rfl|rfl);exact hz;exact hz')
  rw [H.extra_total] at hh
  omega

omit H [Fintype I] in
theorem different_form (_hi : i ∈ (lit c s P)) (hj : j ∈ (lit c s P)) (hn : j ∉ (cell c (perp (byCols P)) i)) :
    ∃ Z ∈ (perp (byCols P)), trace (c i * Z) = 0 ∧ j ∈ seen c Z := by
  obtain ⟨Z,hZ,hz⟩ := (show j ∈ active c (cut c (perp (byCols P)) i) from by_contra fun h => hn ⟨hj.2,h⟩)
  exact ⟨Z,hZ.1,hZ.2,hz⟩

theorem only_two (hi : i ∈ (lit c s P)) (hj : j ∈ (lit c s P)) (hn : j ∉ (cell c (perp (byCols P)) i))
    (hk : k ∈ (lit c s P)) (hk₁ : k ∉ (cell c (perp (byCols P)) i)) (hk₂ : k ∉ (cell c (perp (byCols P)) j)) :
    ∃ Z ∈ (perp (byCols P)), k ∈ seen c Z ∧
      ∀ l ∈ (lit c s P), l ∉ (cell c (perp (byCols P)) i) → l ∉ (cell c (perp (byCols P)) j) → l ∈ seen c Z → l ∈ (cell c (perp (byCols P)) k) := by
  obtain ⟨D,hD,hd,hd'⟩ := different_form hi hj hn
  have hn' : i ∉ (cell c (perp (byCols P)) j) := fun h => hn ((cell_eq h).le (in_cell hj.2))
  obtain ⟨E,hE,he,he'⟩ := different_form hj hi hn'
  have hu (l) (hl : l ∈ (lit c s P)) (h₁ : l ∉ (cell c (perp (byCols P)) i)) (h₂ : l ∉ (cell c (perp (byCols P)) j)) :
      (trace (c l * (D + E)) ≠ 0 ∧ trace (c l * (D - E)) = 0) ∨
      (trace (c l * (D - E)) ≠ 0 ∧ trace (c l * (D + E)) = 0) := by
    rw [Matrix.mul_add,Matrix.mul_sub,trace_add,trace_sub]
    exact ternary_pair _ _ (fun h => h₁ (H.same_zero hi hl hD hd h ⟨_,hj.1,hd'⟩))
      (fun h => h₂ (H.same_zero hj hl hE he h ⟨_,hi.1,he'⟩))
  rcases hu k hk hk₁ hk₂ with ⟨h,h'⟩ | ⟨h,h'⟩
  · refine ⟨D+E,add_mem hD hE,h,fun l hl h₁ h₂ h₃ => H.same_zero hk hl
      (sub_mem hD hE) h' ((hu l hl h₁ h₂).resolve_right (fun h => h₃ h.2)).2 ?_⟩
    exact ⟨j,hj.1,by change trace (c j * (D - E)) ≠ 0;rw [Matrix.mul_sub,trace_sub,he,sub_zero];exact hd'⟩
  refine ⟨D-E,sub_mem hD hE,h,fun l hl h₁ h₂ h₃ => H.same_zero hk hl
    (add_mem hD hE) h' ((hu l hl h₁ h₂).resolve_left (fun h => h₃ h.2)).2 ?_⟩
  exact ⟨j,hj.1,by change trace (c j * (D + E)) ≠ 0;rw [Matrix.mul_add,trace_add,he,add_zero];exact hd'⟩

section

variable (F : (FourGroups a b c s P Q))
include F

theorem avoids (hi : i ∈ (lit c s P)) (hj : j ∈ (lit c s P)) (hn : j ∉ (cell c (perp (byCols P)) i))
    (hx : X ∈ (perp (hull a u))) (hh : ∀ l ∈ (lit c s P), l ∈ (cell c (perp (byCols P)) i) ∨ l ∈ (cell c (perp (byCols P)) j) → l ∉ seen a X) :
    ∀ k ∈ (lit c s P), k ∉ seen a X := by
  intro k hk hk'
  obtain ⟨Z,hZ,hz,he⟩ := H.only_two hi hj hn hk
    (fun h => hh k hk (.inl h) hk') (fun h => hh k hk (.inr h) hk')
  let t := seen c Z ∩ seen a X
  have ht : t ⊆ s := fun l hl =>
    (H.cutSquare.extras_active ⟨Z,hZ,hl.1⟩).resolve_right (H.full.le ⟨_,hx,hl.2⟩)
  have ha : width b t = t.ncard := by
    refine F.free k hk.1 t ht ?_
    intro l hl
    have H' : l ∈ (lit c s P) := ⟨ht hl,Z,hZ,hl.1⟩
    exact (F.matched k hk l H').mpr
      (he l H' (fun h => hh l H' (.inl h) hl.2) (fun h => hh l H' (.inr h) hl.2) hl.1)
  exact (H.formula.cycle.cycle.inter_relation (Set.Subset.refl t)
    ⟨hz,hk'⟩ (perp_cols_mul hZ (H.block hx))).ne ha

theorem line : ∃ S : Family F₃, S ≤ (rectangle P Q) ∧ finrank F₃ S = 2 ∧ active a S ⊆ s \ (lit c s P) := by
  obtain ⟨i,hi,hi',j,hj,hj',hne⟩ := H.lit_pair F
  obtain ⟨S,hS,hS',hS''⟩ := H.kill_two hi.1 hj.1 hne
  have hn (k : I) (hk : k ∈ (lit c s P)) (hi₀ : i ∈ (invert a s P Q)) (hi₁ : i ∈ (lit c s P)) (hh : k ∈ (cell c (perp (byCols P)) i)) :
      k ∈ (group a P Q i) :=
    ((F.matched i hi₁ k hk).mpr hh).resolve_right fun ⟨L,h,_⟩ => hi₀.2 (Set.mem_iUnion.mpr ⟨L,h⟩)
  have hn' (k : I) (hk : k ∈ (lit c s P)) (hh : k ∈ (cell c (perp (byCols P)) j)) : k ∈ (group a P Q j) :=
    ((F.matched j hj' k hk).mpr hh).resolve_right fun ⟨L,h,_⟩ => hj.2 (Set.mem_iUnion.mpr ⟨L,h⟩)
  refine ⟨S,hS,hS',fun k h => ⟨(hS'' h).1,fun hk => ?_⟩⟩
  obtain ⟨X,hx,hxk⟩ := h
  exact H.avoids F hi' hj' (mt (hn j hj' hi hi') hne) (H.incl (hS hx))
    (fun l hl h hl' => (hS'' ⟨_,hx,hl'⟩).2 (h.imp (hn _ hl hi hi') (hn' _ hl))) _ hk hxk

end

structure Axes (a b c : I → M F₃) (u s : Set I) (P Q : Lines F₃) (x y p q : V F₃)
    extends Slice a b c u s P Q where
  xP : x ∈ P
  yP : y ∈ P
  pQ : p ∈ Q
  qQ : q ∈ Q
  xy : Apart F₃ x y
  pq : Apart F₃ p q
  physical : hull c (seen a (dy x q) ∪ seen a (dy y p)) ≤ (byCols P)

omit H [Fintype I] in
theorem unlit : hull c (s \ (lit c s P)) ≤ (byCols P) := by
  rw [← perp_perp (byCols P)]
  exact hull_le.mpr fun _ hi => inactive.mp fun h => hi.2 ⟨hi.1,h⟩

theorem dyads (F : (FourGroups a b c s P Q)) :
    ∃ x ∈ P, ∃ y ∈ P, ∃ p ∈ Q, ∃ q ∈ Q, x ≠ 0 ∧ y ≠ 0 ∧ p ≠ 0 ∧ q ≠ 0 ∧
      dy y p ∉ F₃ ∙ dy x q ∧ (seen a (dy x q) ∪ seen a (dy y p)) ⊆ s \ (lit c s P) := by
  obtain ⟨S,hS,hd,hs⟩ := H.line F
  have hh : ∃ X ∈ S, X.rank = 1 ∧ ∃ Y ∈ S, Y.rank = 1 ∧ Y ∉ F₃ ∙ X := by
    by_contra! hno
    have := nonsecant11 H.caps H.formula H.count H.left H.right hS hd hno hs
    have := Cp.physical9' H.count H.formula.cycle.cycle H.left (unlit (s := s))
    omega
  obtain ⟨X,hx,hx',Y,hy,hy',hne⟩ := hh
  obtain ⟨x,q,h₁,h₂,rfl⟩ := as_dy hx'
  obtain ⟨y,p,h₃,h₄,rfl⟩ := as_dy hy'
  exact ⟨x,(dy_cols_iff h₂).mp (hS hx).1,y,(dy_cols_iff h₄).mp (hS hy).1,
    p,(dy_rows_iff h₃).mp (hS hy).2,q,(dy_rows_iff h₁).mp (hS hx).2,
    h₁,h₃,h₄,h₂,hne,(Set.union_subset (seen_active a hx) (seen_active a hy)).trans hs⟩

theorem axes (F : (FourGroups a b c s P Q)) : ∃ x y p q, Axes a b c u s P Q x y p q := by
  obtain ⟨x,hx,y,hy,p,hp,q,hq,h₁,h₂,h₃,h₄,hne,ht⟩ := H.dyads F
  obtain ⟨i,hi,hi',_⟩ := H.lit_pair F
  have ha : trace (a i * dy x q) = 0 := not_ne_iff.mp fun h => (ht (Or.inl h)).2 hi'
  have hb : trace (a i * dy y p) = 0 := not_ne_iff.mp fun h => (ht (Or.inr h)).2 hi'
  have hxy : y ∈ F₃ ∙ x → trace (a i * dy x p) = 0 := by
    intro hy
    obtain ⟨d,rfl⟩ := mem_span_singleton.mp hy
    rw [dy,smul_vecMulVec,Matrix.mul_smul,trace_smul,smul_eq_mul] at hb
    exact (mul_eq_zero.mp hb).resolve_left (by rintro rfl;exact h₂ (zero_smul _ _))
  have hpq : q ∈ F₃ ∙ p → trace (a i * dy x p) = 0 := by
    intro hq
    obtain ⟨d,rfl⟩ := mem_span_singleton.mp hq
    rw [dy,vecMulVec_smul,Matrix.mul_smul,trace_smul,smul_eq_mul] at ha
    exact (mul_eq_zero.mp ha).resolve_left (by rintro rfl;exact h₄ (zero_smul _ _))
  have hn : trace (a i * dy x p) ≠ 0 := by
    intro h
    by_cases h₅ : y ∈ F₃ ∙ x
    · have h₆ : Apart F₃ q p := by
        refine ⟨h₄,fun h => hne ?_⟩
        obtain ⟨d,rfl⟩ := mem_span_singleton.mp h₅
        obtain ⟨e,rfl⟩ := mem_span_singleton.mp h
        rw [dy,dy,smul_vecMulVec,vecMulVec_smul]
        exact smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self _))
      obtain ⟨z,hz,hz'⟩ := H.regular_pick hi hp h₃
      obtain ⟨w,hw,hw',hw''⟩ := H.regular_pair hi hp hq h₆.symm
      have hxz : Apart F₃ x z := by
        refine ⟨h₁,?_⟩
        intro h'
        obtain ⟨d,rfl⟩ := mem_span_singleton.mp h'
        exact hz' (by rw [dy,smul_vecMulVec,Matrix.mul_smul,trace_smul,h,smul_zero])
      obtain ⟨d,e,rfl⟩ := hxz.expand H.left hx hz hw
      rw [dy,add_vecMulVec,smul_vecMulVec,smul_vecMulVec,Matrix.mul_add,Matrix.mul_smul,
        Matrix.mul_smul,trace_add,trace_smul,trace_smul,h,smul_zero,zero_add,smul_eq_mul] at hw'
      have he := (mul_eq_zero.mp hw').resolve_right hz'
      exact hw'' (by rw [he,zero_smul,add_zero,dy,smul_vecMulVec,Matrix.mul_smul,trace_smul,ha,smul_zero])
    have hx' : Apart F₃ x y := ⟨h₁,h₅⟩
    obtain ⟨z,hz,hz'⟩ := H.regular_pick hi hp h₃
    obtain ⟨d,e,rfl⟩ := hx'.expand H.left hx hy hz
    exact hz' (by rw [dy,add_vecMulVec,smul_vecMulVec,smul_vecMulVec,Matrix.mul_add,
      Matrix.mul_smul,Matrix.mul_smul,trace_add,trace_smul,trace_smul,h,hb,smul_zero,smul_zero,add_zero])
  exact ⟨x,y,p,q,H,hx,hy,hp,hq,⟨h₁,mt hxy hn⟩,⟨h₃,mt hpq hn⟩,(hull_mono c ht).trans unlit⟩

omit H [Fintype I] in
theorem turn_trace (a : I → M F₃) (i : I) (W : M F₃) :
    trace (flipList a i * W) = trace (a i * Wᵀ) := by
  rw [← trace_transpose (a i * Wᵀ),transpose_mul,transpose_transpose,trace_mul_comm]

theorem lit_length (hs : (lit c s P).ncard ≤ 7) :
    (active c (perp (byCols P))).ncard = 13 := by
  have hh : active c (perp (byCols P)) ⊆ (lit c s P) ∪ u := fun _ h =>
    (H.cutSquare.extras_active h).imp_left fun hi => ⟨hi,h⟩
  have hu := (Set.ncard_mono hh).trans (Set.ncard_union_le _ _)
  have := H.size
  have hl : 13 ≤ (active c (perp (byCols P))).ncard := by
    rw [perp_cols]
    exact Cp.ruling13' H.count H.formula.cycle.cycle (normal_line H.left) (.refl _)
  omega

theorem lit_isolate (hs : (lit c s P).ncard ≤ 7) (hi : i ∈ (lit c s P)) (hX : X ∈ (byCols P)) (hx : i ∈ seen a X) :
    ∃ W ∈ (byCols P), i ∈ seen a W ∧ seen a W ∩ active c (perp (byCols P)) ⊆ seen a X ∩ (cell c (perp (byCols P)) i) := by
  have he : turn (perp (byCols P)) = byCols (normal P) := by rw [perp_cols,turn_rows]
  have hr : Ray (flipList c) (flipList b) (flipList a) (active c (perp (byCols P))) (normal P) :=
    ⟨⟨H.formula.flip.cycle,normal_line H.left,by rw [← he,flip_active]⟩,H.caps,H.count,H.lit_length hs⟩
  have hv : Xᵀ ∈ byRows (normal (normal P)) := by
    rw [normal_normal,← turn_cols,turn_mem,transpose_transpose]
    exact hX
  obtain ⟨W,hW,hw,hh⟩ := hr.isolate hi.2 hv
  rw [normal_normal,← turn_cols,turn_mem] at hW
  have hu : Ray.group (flipList c) (normal P) i ⊆ (cell c (perp (byCols P)) i) := by rw [Ray.group,← he,turn_cell]
  have hx' (j) (hj : j ∈ Ray.group (flipList c) (normal P) i) :
      trace (a j * Wᵀ) = trace (a j * X) := by
    have := hw j hj
    rwa [turn_trace,turn_trace,transpose_transpose] at this
  refine ⟨Wᵀ,hW,?_,?_⟩
  · exact ne_of_eq_of_ne (hx' i (in_cell (hr.scope.ge hi.2))) hx
  intro j hj
  have hj' := hh (show j ∈ active c (perp (byCols P)) ∩ seen (flipList a) W from
    ⟨hj.2,ne_of_eq_of_ne (turn_trace _ _ _) hj.1⟩)
  exact ⟨ne_of_eq_of_ne (hx' j hj').symm hj.1,hu hj'⟩

theorem eight (F : (FourGroups a b c s P Q)) : 8 ≤ (lit c s P).ncard := by
  by_contra! hno
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show (lit c s P).ncard ≠ 0 from
    Nat.ne_of_gt ((by decide : 0 < 7).trans_le H.many))
  obtain ⟨X,hX,hx⟩ := H.scope.ge hi.1
  obtain ⟨Z,hZ,hz⟩ := hi.2
  obtain ⟨W,hW,hw,hh⟩ := H.lit_isolate (by omega) hi hX.1 hx
  let t := seen c Z ∩ seen a W
  have hu (j : I) (hj : j ∈ t) : j ∈ seen a X ∩ (cell c (perp (byCols P)) i) :=
    hh ⟨hj.2,Z,hZ,hj.1⟩
  have ht : t ⊆ s := fun j hj => H.scope.le ⟨_,hX,(hu _ hj).1⟩
  have hb : width b t = t.ncard :=
    F.free i hi.1 _ ht fun j hj => (F.matched i hi j ⟨ht hj,Z,hZ,hj.1⟩).mpr (hu _ hj).2
  exact (H.formula.cycle.cycle.inter_relation (Set.Subset.refl t)
    ⟨hz,hw⟩ (perp_cols_mul hZ hW)).ne hb

section

omit H

namespace Axes

variable (h : Axes a b c u s P Q x y p q)
include h

theorem swap : Axes a b c u s P Q y x q p :=
  ⟨h.toSlice,h.yP,h.xP,h.qQ,h.pQ,h.xy.symm,h.pq.symm,by rw [Set.union_comm];exact h.physical⟩

theorem short_cross : (seen a (dy x q) ∪ seen a (dy y p)) ⊆ s :=
  (Set.union_subset (seen_active a (dy_rect h.xP h.qQ))
    (seen_active a (dy_rect h.yP h.pQ))).trans h.scope.le

theorem diag_lit : (lit c s P) ⊆ (s \ (seen a (dy x q) ∪ seen a (dy y p))) := by
  intro i hi
  refine ⟨hi.1,fun h' => ?_⟩
  have he := h.physical (mem_hull c h')
  rw [← perp_perp (byCols P)] at he
  exact inactive.mpr he hi.2

theorem diag_closed (hi : i ∈ (s \ (seen a (dy x q) ∪ seen a (dy y p)))) : (group a P Q i) ⊆ (s \ (seen a (dy x q) ∪ seen a (dy y p))) := by
  intro j hj
  refine ⟨h.toSlice.sub _ hj,?_⟩
  have he := (cell_eq hj).le (in_cell (h.scope.ge hi.1))
  exact fun hk => hi.2 (hk.imp (fun hu => cell_seen (dy_rect h.xP h.qQ) hu he)
    (fun hv => cell_seen (dy_rect h.yP h.pQ) hv he))

theorem cross_rows : (byRows Q) ≤ hull b (seen a (dy x q) ∪ seen a (dy y p)) := by
  have hx := (h.formula.gives (Set.subset_union_left (s := (seen a (dy x q))) (t := (seen a (dy y p))))).right_space
  have hy := (h.formula.gives (Set.subset_union_right (s := (seen a (dy x q))) (t := (seen a (dy y p))))).right_space
  rw [rPart_dy h.xy.1] at hx
  rw [rPart_dy h.xy.ne] at hy
  rw [← h.pq.basis h.right h.pQ h.qQ,rows_sup]
  exact sup_le hy hx

theorem cross_size : 6 + (readWidth b (byCols (normal Q)) (seen a (dy x q) ∪ seen a (dy y p))) ≤ (seen a (dy x q) ∪ seen a (dy y p)).ncard := by
  have := ruling_read h.right h.cross_rows
  have := width_le b (seen a (dy x q) ∪ seen a (dy y p))
  omega

theorem diag_size : (s \ (seen a (dy x q) ∪ seen a (dy y p))).ncard ≤ 7 + (readWidth b (byCols (normal Q)) (s \ (seen a (dy x q) ∪ seen a (dy y p)))) := by
  have hh := read_union b (byCols (normal Q)) (s \ (seen a (dy x q) ∪ seen a (dy y p))) (seen a (dy x q) ∪ seen a (dy y p))
  rw [Set.sdiff_union_of_subset h.short_cross] at hh
  have := Set.ncard_sdiff_add_ncard_of_subset h.short_cross
  have := h.toSlice.reads
  have := h.cross_size
  omega

theorem tight (he : 7 + (readWidth b (byCols (normal Q)) (s \ (seen a (dy x q) ∪ seen a (dy y p)))) ≤ (s \ (seen a (dy x q) ∪ seen a (dy y p))).ncard) : width b (seen a (dy x q) ∪ seen a (dy y p)) = (seen a (dy x q) ∪ seen a (dy y p)).ncard := by
  have hh := read_union b (byCols (normal Q)) (s \ (seen a (dy x q) ∪ seen a (dy y p))) (seen a (dy x q) ∪ seen a (dy y p))
  rw [Set.sdiff_union_of_subset h.short_cross] at hh
  have := Set.ncard_sdiff_add_ncard_of_subset h.short_cross
  have := h.toSlice.reads
  have := ruling_read h.right h.cross_rows
  have := width_le b (seen a (dy x q) ∪ seen a (dy y p))
  omega

theorem first_size : 3 + (readWidth b (byCols (normal Q)) (seen a (dy x q))) ≤ (seen a (dy x q)).ncard := by
  have hx := (h.formula.gives (Set.Subset.refl (seen a (dy x q)))).right_space
  rw [rPart_dy h.xy.1] at hx
  have he := finrank_mono (le_inf hx
    (rows_sub ((span_singleton_le_iff_mem _ _).mpr h.qQ)))
  rw [rows_dim,finrank_span_singleton h.pq.ne] at he
  have hh := read_extra b (byRows Q) (seen a (dy x q))
  rw [perp_rows] at hh
  have := width_le b (seen a (dy x q))
  omega

theorem pure (ht : width b (seen a (dy x q) ∪ seen a (dy y p)) = (seen a (dy x q) ∪ seen a (dy y p)).ncard) :
    hull c (seen a (dy x q)) ≤ byCols (F₃ ∙ x) := by
  refine hull_le.mpr fun i hi => ?_
  have hi' : i ∈ (seen a (dy x q) ∪ seen a (dy y p)) := Or.inl hi
  obtain ⟨Y,hy,hy'⟩ := unit_input b (lt_of_le_of_lt (width_le b ((seen a (dy x q) ∪ seen a (dy y p)) \ {i}))
    (by rw [ht];have := delete_size hi';omega))
  have hh := Formula.single_test h.formula (show (seen a (dy x q)) ∩ seen b Y ⊆ {i} from
    fun _ hj => hy' ⟨hj.2,Or.inl hj.1⟩)
  have hc := cols_sends le_rfl (dy_cols (mem_span_singleton_self x) q) Y
  rw [hh] at hc
  exact ((byCols (F₃ ∙ x)).smul_mem_iff (mul_ne_zero hi hy)).mp hc

theorem apart (hm : Optimal I s) (ht : width b (seen a (dy x q) ∪ seen a (dy y p)) = (seen a (dy x q) ∪ seen a (dy y p)).ncard) : Disjoint (seen a (dy x q)) (seen a (dy y p)) := by
  have he := h.swap.pure (by rw [Set.union_comm];exact ht)
  refine Set.disjoint_left.mpr fun i hi hi' => ?_
  have hv := (h.pure ht) (mem_hull c hi)
  have hw := he (mem_hull c hi')
  apply h.toSlice.c_ne hm (h.short_cross (Or.inl hi))
  ext j k
  have hh : (c i).col k = 0 := by
    obtain ⟨d,hd⟩ := mem_span_singleton.mp (hv k)
    obtain ⟨e,he⟩ := mem_span_singleton.mp (hw k)
    by_contra hn
    have he' : e ≠ 0 := by rintro rfl;exact hn (he.symm.trans (zero_smul _ _))
    exact h.xy.2 (((F₃ ∙ x).smul_mem_iff he').mp (he ▸ hv k))
  exact congrFun hh j

theorem row_sup (ht : width b (seen a (dy x q) ∪ seen a (dy y p)) = (seen a (dy x q) ∪ seen a (dy y p)).ncard) : (byRows Q) ≤ hull b ((s \ (seen a (dy x q) ∪ seen a (dy y p))) ∪ (seen a (dy x q))) := by
  let t := (s \ (seen a (dy x q) ∪ seen a (dy y p))) ∪ (seen a (dy x q))
  have he : byRows (F₃ ∙ p) ≤ hull b t := by
    rw [← perp_perp (hull b t)]
    refine le_perp.mpr ?_
    intro Y hY
    have hz : dy x p * Y ∈ byCols (F₃ ∙ y) := by
      have hh := h.formula.inter_product
        ((seen_active a (dy_rect h.xP h.pQ)).trans h.scope.le) (Set.Subset.refl (seen b Y))
      have hk : s ∩ seen b Y ⊆ (seen a (dy y p)) := by
        intro j hj
        have hn : j ∉ t := fun ht => hj.2 (mem_perp_hull.mp hY _ ht)
        have hu : j ∈ (seen a (dy x q) ∪ seen a (dy y p)) := by_contra fun h => hn (.inl ⟨hj.1,h⟩)
        exact hu.resolve_left fun hh => hn (.inr hh)
      exact h.swap.pure (by rw [Set.union_comm];exact ht) (hull_mono c hk hh)
    rw [dy,vecMulVec_mul] at hz
    exact rows_perp_of_mul (by_contra fun hn => h.xy.symm.2 ((dy_cols_iff hn).mp hz))
  have hx := (h.formula.gives (Set.Subset.refl (seen a (dy x q)))).right_space
  rw [rPart_dy h.xy.1] at hx
  rw [← h.pq.basis h.right h.pQ h.qQ,rows_sup]
  exact sup_le he (hx.trans (hull_mono b Set.subset_union_right))

theorem diag_rank (hm : Optimal I s) (he : 7 + (readWidth b (byCols (normal Q)) (s \ (seen a (dy x q) ∪ seen a (dy y p)))) ≤ (s \ (seen a (dy x q) ∪ seen a (dy y p))).ncard) :
    3 + (readWidth b (byCols (normal Q)) (s \ (seen a (dy x q) ∪ seen a (dy y p)))) ≤ width b (s \ (seen a (dy x q) ∪ seen a (dy y p))) := by
  have ht := h.tight he
  have hb := read_union b (byCols (normal Q)) ((s \ (seen a (dy x q) ∪ seen a (dy y p))) ∪ (seen a (dy x q))) (seen a (dy y p))
  rw [Set.union_assoc,Set.sdiff_union_of_subset h.short_cross] at hb
  have hd := Set.ncard_sdiff_add_ncard_of_subset h.short_cross
  rw [Set.ncard_union_eq (h.apart hm ht)] at hd
  have := h.toSlice.reads
  have := h.swap.first_size
  have := width_union b (s \ (seen a (dy x q) ∪ seen a (dy y p))) (seen a (dy x q))
  have := width_le b (seen a (dy x q))
  have := ruling_read h.right (h.row_sup ht)
  omega

end Axes

end

/-- Two families of relations from exterior tests.  The first is zero on w
and the second reads all the evaluations on w. -/
theorem two_relations (ht : (lit c s P) ⊆ t) (hZ : Z ∈ (perp (byCols P))) (hY : Y ∈ (perp (byCols P)))
    (hw : w ⊆ t ∩ seen c Y) (hz : ∀ i ∈ w, trace (c i * Z) = 0) :
    width b t + readWidth a (perp (hull a u)) (t ∩ seen c Z) + readWidth a (perp (hull a u)) w ≤ t.ncard := by
  let S := (perp (hull a u))
  let T := S ⊓ perp (hull a w)
  let f (D : M F₃) := (scale (words c t D)).comp (words a t)
  have he (D) (hD : D ∈ (perp (byCols P))) : S.map (f D) ≤ exteriorAnn (words b t).range := by
    rintro _ ⟨X,hX,rfl⟩
    have hh : active a S ∩ active c (perp (byCols P)) ⊆ t := by
      intro i hi
      exact ht ⟨(H.cutSquare.extras_active hi.2).resolve_right (H.full.le hi.1),hi.2⟩
    exact shorten_orth H.formula H.block hh hX
      ⟨_,⟨D,hD,rfl⟩,mul_comm (words a t X) (words c t D)⟩
  have h₁ : S.map (f Z) ⊓ S.map (f Y) ≤ T.map (f Y) := by
    rintro _ ⟨⟨X,_,rfl⟩,⟨D,hD,hd⟩⟩
    refine ⟨D,⟨hD,mem_perp_hull.mpr fun i hi => ?_⟩,hd⟩
    have hh := congrFun hd ⟨i,(hw hi).1⟩
    change trace (c i * Y) * trace (a i * D) = trace (c i * Z) * trace (a i * X) at hh
    rw [hz i hi,zero_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left (hw hi).2
  have h₂ : S ⊓ (f Y).ker ≤ T ⊓ (f Y).ker := by
    intro X hx
    refine ⟨⟨hx.1,mem_perp_hull.mpr fun i hi => ?_⟩,hx.2⟩
    exact (mul_eq_zero.mp (show trace (c i * Y) * trace (a i * X) = 0 from
      congrFun (LinearMap.mem_ker.mp hx.2) ⟨i,(hw hi).1⟩)).resolve_left (hw hi).2
  have h₃ : S ⊓ (f Z).ker ≤ S ⊓ perp (hull a (t ∩ seen c Z)) := by
    intro X hx
    refine ⟨hx.1,mem_perp_hull.mpr fun i hi => ?_⟩
    exact (mul_eq_zero.mp (show trace (c i * Z) * trace (a i * X) = 0 from
      congrFun (LinearMap.mem_ker.mp hx.2) ⟨i,hi.1⟩)).resolve_left hi.2
  have hh := exteriorAnn_dim (words b t).range
  rw [Set.fintypeCard_eq_ncard] at hh
  have hr : finrank F₃ (words b t).range = width b t := read_rank _ _
  have := finrank_mono (sup_le (he Z hZ) (he Y hY))
  have := finrank_mono h₁
  have := finrank_mono h₂
  have := finrank_mono h₃
  have := finrank_sup_add_finrank_inf_eq (S.map (f Z)) (S.map (f Y))
  have := dim_map (f Y) S
  have := dim_map (f Y) T
  have := dim_map (f Z) S
  have := read_sum a S (t ∩ seen c Z)
  have hw' : readWidth a S w + finrank F₃ T = finrank F₃ S := read_sum a S w
  change width b t + readWidth a S (t ∩ seen c Z) + readWidth a S w ≤ _
  omega

theorem clean_small (hm : Optimal I s) (hc : (Clean a c s P Q)) (hi : i ∈ s) : (group a P Q i).ncard ≤ 3 := by
  by_contra! h
  obtain ⟨Z,hZ,hz,j,hj⟩ := H.large hm hi h
  have hh : Ray.extras c P (s \ (group a P Q i)) < Ray.extras c P s :=
    read_strict Set.sdiff_subset hZ (H.sub _ (hz hj)) hj.2 (fun k hk =>
      not_ne_iff.mp fun he => hk.2 (hz ⟨H.full.le (active_mono a H.incl (H.scope.ge hk.1)),he⟩))
  rw [hc _ hi,H.extra_total] at hh
  omega

theorem marked (hm : Optimal I s) (hc : (Clean a c s P Q)) (ht : t ⊆ s)
    (hcell : ∀ i ∈ t, (group a P Q i) ⊆ t) (hw : w ⊆ t)
    (he : t.ncard < w.ncard + readWidth b (byCols (normal Q)) t) :
    ∃ i ∈ t, 1 ≤ (weight a b P Q i) ∧ (group a P Q i) ⊆ w := by
  induction hn : t.ncard using Nat.strong_induction_on generalizing t w with
  | h n ih =>
    have hg : t.Nonempty := by
      have := Set.ncard_mono hw
      have := read_le b (byCols (normal Q)) t
      exact Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨i,hi⟩ := hg
    let G := (group a P Q i)
    have hu := hcell i hi
    have hcl : ∀ j ∈ t \ G, (group a P Q j) ⊆ t \ G := by
      intro j hj k hk
      refine ⟨hcell _ hj.1 hk,fun h => hj.2 ?_⟩
      change j ∈ cell a (rectangle P Q) i
      rw [cell_eq h,← cell_eq hk]
      exact in_cell (H.scope.ge (ht hj.1))
    have hg' : G.Nonempty := ⟨_,in_cell (H.scope.ge (ht hi))⟩
    have hh := Set.ncard_sdiff_add_ncard_of_subset hu
    change (t \ G).ncard + G.ncard = _ at hh
    have : 0 < G.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hg'
    have hb := read_union b (byCols (normal Q)) (t \ G) G
    rw [Set.sdiff_union_of_subset hu] at hb
    have hd := Set.ncard_union_le (w ∩ G) (w \ G)
    rw [Set.inter_union_sdiff] at hd
    have hl := Set.ncard_mono (Set.inter_subset_right (s := w) (t := G))
    by_cases h₁ : G.ncard < (w ∩ G).ncard + readWidth b (byCols (normal Q)) G
    · have h₂ : 1 ≤ (weight a b P Q i) := by change 1 ≤ readWidth b (byCols (normal Q)) G;omega
      have h₃ : (weight a b P Q i) = 1 :=
        ((H.sizes hm (ht hi) h₂).resolve_right (fun h => (H.clean_small hm hc (ht hi)).not_gt h.1)).2
      refine ⟨i,hi,h₂,?_⟩
      change readWidth b (byCols (normal Q)) G = 1 at h₃
      have heq : w ∩ G = G := Set.eq_of_subset_of_ncard_le Set.inter_subset_right (by omega)
      exact heq.ge.trans Set.inter_subset_left
    obtain ⟨j,hj,hj',hj''⟩ := ih _ (by omega : (t \ G).ncard < n)
      (Set.sdiff_subset.trans ht) hcl (Set.sdiff_subset_sdiff_left hw : w \ G ⊆ t \ G) (by omega) rfl
    exact ⟨_,hj.1,hj',hj''.trans Set.sdiff_subset⟩

section

omit H

namespace Axes

variable (h : Axes a b c u s P Q x y p q)
include h

theorem picked (hm : Optimal I s) (F : (FourGroups a b c s P Q)) :
    ∃ i ∈ (s \ (seen a (dy x q) ∪ seen a (dy y p))), 1 ≤ (weight a b P Q i) ∧ (group a P Q i) ⊆ (lit c s P) := by
  refine h.toSlice.marked hm F.clean Set.sdiff_subset (fun _ => h.diag_closed)
    h.diag_lit ?_
  have := h.diag_size
  have := h.toSlice.eight F
  omega

theorem less_five (hm : Optimal I s) (F : (FourGroups a b c s P Q)) : (s \ (seen a (dy x q) ∪ seen a (dy y p))).ncard < width b (s \ (seen a (dy x q) ∪ seen a (dy y p))) + 5 := by
  by_cases hh : 7 + (readWidth b (byCols (normal Q)) (s \ (seen a (dy x q) ∪ seen a (dy y p)))) ≤ (s \ (seen a (dy x q) ∪ seen a (dy y p))).ncard
  · have := h.diag_rank hm hh
    have := h.diag_size
    omega
  obtain ⟨i,hi,hw,_⟩ := h.picked hm F
  obtain ⟨hg,hw'⟩ := (h.toSlice.sizes hm hi.1 hw).resolve_right fun he =>
    (h.toSlice.clean_small hm F.clean hi.1).not_gt he.1
  have hb : width b (group a P Q i) = (group a P Q i).ncard := F.free i hi.1 _ (h.toSlice.sub _) (fun _ hj => .inl hj)
  have he := read_extra b (byRows Q) (group a P Q i)
  have he' := read_extra b (byRows Q) (s \ (seen a (dy x q) ∪ seen a (dy y p)))
  rw [perp_rows] at he he'
  have := finrank_mono (inf_le_inf (hull_mono b (h.diag_closed hi)) (le_refl (byRows Q)))
  change readWidth b (byCols (normal Q)) (group a P Q i) = 1 at hw'
  omega

end Axes

end

theorem full_active (hi : i ∈ s) : i ∈ active a (perp (hull a u)) :=
  active_mono a H.incl (H.scope.ge hi)

theorem read_two (hi : i ∈ s) (hj : j ∈ s) (hn : j ∉ cell a (perp (hull a u)) i)
    (ht : i ∈ t) (ht' : j ∈ t) : 2 ≤ readWidth a (perp (hull a u)) t := by
  obtain ⟨X,hX,hx⟩ := show j ∈ active a (cut a (perp (hull a u)) i) from
    by_contra fun h => hn ⟨H.full_active hj,h⟩
  have hh : 1 ≤ readWidth a (perp (hull a u)) {i} :=
    Nat.one_le_iff_ne_zero.mpr fun h => (read_zero _ _ _).mp h (Set.mem_singleton _) (H.full_active hi)
  exact Nat.succ_le_of_lt (lt_of_le_of_lt hh
    (read_strict (Set.singleton_subset_iff.mpr ht) hX.1 ht' hx
      (by rintro _ rfl;exact hX.2)))

theorem read_three (hi : i ∈ s) (hw : 1 ≤ (weight a b P Q i))
    (hl : l ∈ s) (hn : l ∉ (group a P Q i)) (ht : (group a P Q i) ⊆ t) (ht' : l ∈ t) :
    3 ≤ readWidth a (perp (hull a u)) t := by
  obtain ⟨X,hX,j,hj,hj'⟩ := H.different hi hw
  obtain ⟨Y,hY,hy⟩ := show l ∈ active a (cut a (rectangle P Q) i) from
    by_contra fun h => hn ⟨H.scope.ge hl,h⟩
  have hh := H.read_two hi (H.sub _ hj') (fun h => h.2 ⟨X,hX,hj⟩) (in_cell (H.scope.ge hi)) hj'
  exact Nat.succ_le_of_lt (lt_of_le_of_lt hh
    (read_strict ht (H.incl hY.1) ht' hy
      (fun _ hk => not_ne_iff.mp fun he => hk.2 ⟨_,hY,he⟩)))

theorem single (F : (FourGroups a b c s P Q)) (ht : (lit c s P) ⊆ t) (hb : t.ncard < width b t + 5)
    (hi : i ∈ s) (hw : 1 ≤ (weight a b P Q i)) (hg : (group a P Q i) ⊆ (lit c s P))
    (hk : k ∈ (lit c s P)) (hn : k ∉ (cell c (perp (byCols P)) i)) (hj : j ∈ (lit c s P)) (hj' : j ∈ (cell c (perp (byCols P)) k)) :
    j ∈ cell a (perp (hull a u)) k := by
  have hi' := hg (in_cell (H.scope.ge hi))
  obtain ⟨Z,hZ,hz,hi₀⟩ := different_form hk hi' (fun h => hn ((cell_eq h).le (in_cell hk.2)))
  obtain ⟨Y,hY,hy⟩ := hk.2
  obtain ⟨l,hl,hl₁,hl₂,_⟩ := F.rich ⟨i,hi⟩ ⟨k,hk.1⟩ ⟨k,hk.1⟩
  have hl' : l ∈ seen c Z := fun he =>
    hl₂ ((F.matched k hk l hl).mpr (H.same_zero hk hl hZ hz he ⟨i,hi,hi₀⟩))
  have hg' : (group a P Q i) ⊆ t ∩ seen c Z := fun m hm =>
    ⟨ht (hg hm),cell_seen hZ hi₀ ((F.matched i hi' m (hg hm)).mp (.inl hm))⟩
  have := H.read_three hi hw hl.1 (fun h => hl₁ (.inl h)) hg' ⟨ht hl,hl'⟩
  let w := (lit c s P) ∩ (cell c (perp (byCols P)) k)
  have hw' : w ⊆ t ∩ seen c Y := fun _ h => ⟨ht h.1,cell_seen hY hy h.2⟩
  have := H.two_relations ht hZ hY hw' (fun _ h =>
    not_ne_iff.mp fun he => h.2.2 ⟨_,⟨hZ,hz⟩,he⟩)
  by_contra hno
  have := H.read_two hk.1 hj.1 hno (t := w) ⟨hk,in_cell hk.2⟩ ⟨hj,hj'⟩
  omega

theorem no_four_groups (hm : Optimal I s) (F : (FourGroups a b c s P Q)) : False := by
  obtain ⟨x,y,p,q,h⟩ := H.axes F
  obtain ⟨i,hi,hw,hg⟩ := h.picked hm F
  have hh {j k : I} := H.single (j := j) (k := k) F h.diag_lit (h.less_five hm F) hi.1 hw hg
  have hi' := hg (in_cell (H.scope.ge hi.1))
  let a₁ : s := ⟨i,hi.1⟩
  obtain ⟨j,hj,hij,_⟩ := F.rich a₁ a₁ a₁
  obtain ⟨k,hk,hik,hjk,_⟩ := F.rich a₁ ⟨j,hj.1⟩ a₁
  have he : (perp (hull a u)) ⊓ perp (hull a {j,k}) ≤ (perp (hull a u)) ⊓ perp (hull a (lit c s P)) := by
    intro X hx
    refine ⟨hx.1,mem_perp_hull.mpr fun l hl => not_ne_iff.mp
      (H.avoids F hj hk (mt (F.matched j hj k hk).mpr hjk) hx.1 ?_ l hl)⟩
    intro m hm he hm'
    rcases he with he | he
    · exact (hh hj (mt (F.matched i hi' j hj).mpr hij) hm he).2
        ⟨X,⟨hx.1,mem_perp_hull.mp hx.2 _ (Set.mem_insert _ _)⟩,hm'⟩
    exact (hh hk (mt (F.matched i hi' k hk).mpr hik) hm he).2
      ⟨X,⟨hx.1,mem_perp_hull.mp hx.2 _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩,hm'⟩
  have := finrank_mono he
  have := read_sum a (perp (hull a u)) {j,k}
  have := read_sum a (perp (hull a u)) (lit c s P)
  have := read_le a (perp (hull a u)) {j,k}
  have := Set.ncard_insert_le j ({k} : Set I)
  rw [Set.ncard_singleton] at this
  have := H.read_three hi.1 hw hj.1 (fun h => hij (.inl h)) hg hj
  omega

abbrev splitTerm (p x y : V F₃) :=
  (LinearMap.mulLeft F₃ (dy p x)).prod (LinearMap.mulLeft F₃ (dy p y))

abbrev splitMap (p q x y : V F₃) :=
  (splitTerm p x y).coprod (splitTerm q x y)

abbrev paired (a c : I → M F₃) (P : Lines F₃) (x y : V F₃) (t : Set I) :=
  (flat a c P x y t) ⊓ (byCols P).prod (byCols P)

omit H [Fintype I] in
theorem sum_dy (e : Apart F₃ p q) (h : dy p x * Y + dy q x * Z = 0) : x ᵥ* Y = 0 := by
  obtain ⟨r,hr,hr'⟩ := e.dual_first
  have hh := congrArg (fun A => r ᵥ* A) h
  simp only [dy,vecMulVec_mul,vecMul_add,vecMul_vecMulVec,dotProduct_comm r,hr,hr',
    one_smul,zero_smul,add_zero,vecMul_zero] at hh
  exact hh

theorem split_kernel (hx : x ∈ Q) (hy : y ∈ Q) (ha : Apart F₃ x y)
    (e : Apart F₃ p q) : (splitMap p q x y).ker ≤ (byCols (normal Q)).prod (byCols (normal Q)) := by
  rintro ⟨Y,Z⟩ h
  change (dy p x * Y + dy q x * Z,dy p y * Y + dy q y * Z) = (0,0) at h
  rw [← perp_rows,← ha.basis H.right hx hy,rows_sup]
  have hi {D : M F₃} (h₁ : x ᵥ* D = 0) (h₂ : y ᵥ* D = 0) :
      D ∈ perp (byRows (F₃ ∙ x) ⊔ byRows (F₃ ∙ y)) := by
    refine mem_perp.mpr ?_
    rintro _ h
    obtain ⟨A,hA,B,hB,rfl⟩ := mem_sup.mp h
    rw [Matrix.mul_add,trace_add,mem_perp.mp (rows_perp_of_mul h₁) _ hA,
        mem_perp.mp (rows_perp_of_mul h₂) _ hB,add_zero]
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  exact ⟨hi (sum_dy e h₁) (sum_dy e h₂),
    hi (sum_dy e.symm ((add_comm _ _).trans h₁)) (sum_dy e.symm ((add_comm _ _).trans h₂))⟩

theorem split_bound (t : Set I) (hx : x ∈ Q) (hy : y ∈ Q) (ha : Apart F₃ x y)
    (e : Apart F₃ p q) :
    12 + 2 * readWidth b (byCols (normal Q)) t ≤ finrank F₃ (((perp (hull b t)).prod (perp (hull b t))).map (splitMap p q x y)) + 2 * width b t := by
  let N := (perp (hull b t))
  let K := (byCols (normal Q))
  have he : N.prod N ⊓ (splitMap p q x y).ker ≤ (K ⊓ N : Family F₃).prod (K ⊓ N) := by
    intro w hw
    have hu := H.split_kernel hx hy ha e hw.2
    exact ⟨⟨hu.1,hw.1.1⟩,⟨hu.2,hw.1.2⟩⟩
  have hh := dim_map (splitMap p q x y) (N.prod N)
  have hl := finrank_mono he
  rw [(N.prodEquiv N).finrank_eq,finrank_prod] at hh
  rw [((K ⊓ N : Family F₃).prodEquiv (K ⊓ N)).finrank_eq,finrank_prod] at hl
  have hw : width b t + finrank F₃ N = 9 := dim_perp_hull b t
  have hr : readWidth b (byCols (normal Q)) t + finrank F₃ (K ⊓ N : Family F₃) = 3 :=
    (read_sum _ _ _).trans H.tang_dim
  unfold N K at *
  omega

theorem split_sum (hp : p ∈ P) (hx : x ∈ Q) (hy : y ∈ Q) (Y : M F₃) :
    (splitTerm p x y) Y = ∑ i ∈ s.toFinset, trace (b i * Y) • (matrixPair a c i p x y) := by
  change (dy p x * Y, dy p y * Y) = _
  rw [(H.short (dy_rect hp hx)).out,(H.short (dy_rect hp hy)).out]
  apply Prod.ext <;> simp [Prod.fst_sum,Prod.snd_sum,matrixPair,smul_smul,mul_comm (trace (_ * Y))]

omit H [Fintype I] in
theorem split_cols (hp : p ∈ P) (x y : V F₃) (Y : M F₃) : (splitTerm p x y) Y ∈ (byCols P).prod (byCols P) :=
  ⟨cols_sends le_rfl (dy_cols hp x) Y,cols_sends le_rfl (dy_cols hp y) Y⟩

theorem split_off (hp : p ∈ P) (hx : x ∈ Q) (hy : y ∈ Q) (hY : Y ∈ (perp (hull b t))) :
    (splitTerm p x y) Y ∈ (paired a c P x y (s \ t)) := by
  refine ⟨?_,split_cols hp _ _ _⟩
  rw [H.split_sum hp hx hy]
  refine sum_mem fun i hi => ?_
  by_cases hh : i ∈ t
  · rw [mem_perp_hull.mp hY _ hh,zero_smul];exact zero_mem _
  exact smul_mem _ _ (pair_in (t := s \ t) ⟨Set.mem_toFinset.mp hi,hh⟩ hp x y)

theorem split_onto (hp : p ∈ P) (hq : q ∈ P) (e : Apart F₃ p q)
    (hx : x ∈ Q) (hy : y ∈ Q) (ha : Apart F₃ x y)
    (h : finrank F₃ (paired a c P x y (s \ t)) + 2 * width b t ≤ 12 + 2 * readWidth b (byCols (normal Q)) t) :
    (paired a c P x y (s \ t)) = ( (perp (hull b t)).prod (perp (hull b t)) ).map (splitMap p q x y) := by
  symm
  refine Submodule.eq_of_le_of_finrank_le ?_ (by have := H.split_bound t hx hy ha e;omega)
  rintro _ ⟨⟨Y,Z⟩,h,rfl⟩
  exact add_mem (H.split_off hp hx hy h.1) (H.split_off hq hx hy h.2)

omit H [Fintype I] in
theorem paired_bound (hP : finrank F₃ P = 2)
    (hd : Disjoint (flat a c P x y t) (flat a c P x y v)) :
    finrank F₃ (paired a c P x y t) + finrank F₃ (paired a c P x y v) ≤ 12 := by
  have he : Disjoint (paired a c P x y t) (paired a c P x y v) := hd.mono inf_le_left inf_le_left
  have hh := finrank_sup_add_finrank_inf_eq (paired a c P x y t) (paired a c P x y v)
  rw [he.eq_bot,finrank_bot,add_zero] at hh
  have hl := finrank_mono (show (paired a c P x y t) ⊔ paired a c P x y v ≤ (byCols P).prod (byCols P) from sup_le inf_le_right inf_le_right)
  rw [((byCols P).prodEquiv _).finrank_eq,finrank_prod,cols_dim,hP,hh] at hl
  exact hl

structure Rows (a b c : I → M F₃) (u s : Set I) (P Q : Lines F₃) (i : I)
    extends Slice a b c u s P Q where
  minimal_size : Optimal I s
  exterior : (Clean a c s P Q)
  only : (invert a s P Q) = {i}
  plain : c i ∈ (byCols P)
  meters : (∑ L : Dir Q, (meter b s Q (row a s P L))) = 5
  extra_rows : (∑ L : Dir Q, (Ray.extras c P (row a s P L))) = 2

theorem single_invert (hm : Optimal I s) (hc : (Clean a c s P Q)) (hb : (nonrow a b s P Q) = 1) :
    ∃ i, (invert a s P Q) = {i} := by
  apply Set.ncard_eq_one.mp
  unfold nonrow at hb
  by_contra hn
  obtain ⟨i,hi,hw,hg⟩ := H.marked hm hc (t := (invert a s P Q)) Set.sdiff_subset
    (fun _ => H.inv_closed) (Set.Subset.refl _) (by omega)
  have he : (group a P Q i).ncard = 3 :=
    ((H.sizes hm hi.1 hw).resolve_right (fun h => (H.clean_small hm hc hi.1).not_gt h.1)).1
  obtain ⟨j,hj,hij⟩ : ∃ j ∈ (group a P Q i), i ≠ j := by
    by_contra! h
    have := (Set.ncard_le_one (s := (group a P Q i))).mpr fun j hj k hk => (h _ hj).symm.trans (h _ hk)
    omega
  have ha := finrank_mono (sup_le ((span_singleton_le_iff_mem _ _).mpr (mem_hull c (hg hj)))
    ((span_singleton_le_iff_mem _ _).mpr (mem_hull c hi)))
  rw [(H.c_apart hm hi.1 hj hij).dim,← width] at ha
  have := H.union_cost (t := (invert a s P Q)) Set.sdiff_subset (fun _ => H.inv_closed)
  omega

theorem rows (hm : Optimal I s) (hc : (Clean a c s P Q)) : ∃ i, Rows a b c u s P Q i := by
  obtain ⟨hk,he,hb,hc'⟩ := (H.types hc).resolve_right (H.no_four_groups hm)
  obtain ⟨i,h⟩ := H.single_invert hm hc hb
  refine ⟨i,H,hm,hc,h,?_,hk,he⟩
  rw [← perp_perp (byCols P)]
  exact inactive.mp ((read_zero _ _ _).mp hc' (h.ge (Set.mem_singleton _)))

omit H [Fintype I] in
theorem flat_join (a c : I → M F₃) (P : Lines F₃) (x y : V F₃) (t v : Set I) :
    flat a c P x y (t ∪ v) ≤ (flat a c P x y t) ⊔ flat a c P x y v := by
  refine span_le.mpr ?_
  rintro _ ⟨i,hi,p,hp,rfl⟩
  exact hi.elim (fun h => mem_sup_left (pair_in h hp x y))
    (fun h => mem_sup_right (pair_in h hp x y))

omit H [Fintype I] in
theorem apart_flat (he : s = t ∪ v)
    (hh : finrank F₃ (flat a c P x y t) + finrank F₃ (flat a c P x y v) ≤ finrank F₃ (flat a c P x y s)) :
    Disjoint (flat a c P x y t) (flat a c P x y v) := by
  have hl := finrank_mono (flat_join a c P x y t v)
  rw [← he] at hl
  have := finrank_sup_add_finrank_inf_eq (flat a c P x y t) (flat a c P x y v)
  exact disjoint_iff.mpr (Submodule.finrank_eq_zero.mp (by omega))

omit H

namespace Rows

variable (h : Rows a b c u s P Q i)
include h

theorem index : i ∈ (invert a s P Q) := h.only.ge (Set.mem_singleton _)

theorem rest : (s \ {i}) = (bucket a s P Q univ) := by
  obtain ⟨he,hd⟩ := separate a s P Q
  rw [h.only] at he hd
  exact Set.ext fun j => ⟨fun hj => (he.le hj.1).resolve_left hj.2,
    fun hj => ⟨he.ge (.inr hj),fun hk => Set.disjoint_left.mp hd hk hj⟩⟩

theorem lower (hx : x ∈ Q) (hy : y ∈ Q) (ha : Apart F₃ x y) :
    14 ≤ finrank F₃ (flat a c P x y s) := by
  let L : Dir Q := ⟨(F₃ ∙ x),(span_singleton_le_iff_mem _ _).mpr hx,finrank_span_singleton ha.1⟩
  exact (Nat.le_add_right _ _).trans (h.toSlice.flat_lower L (mem_span_singleton_self _) hy ha)

theorem budget : (∑ L : Dir Q, (width c (row a s P L))) ≤ 12 := by
  have hh := (h.toSlice.bucket_bound (zero_mem _) (zero_mem _) univ).2.1
  have hk := read_union b (byCols (normal Q)) (invert a s P Q) (bucket a s P Q univ)
  obtain ⟨he,hd⟩ := separate a s P Q
  have hn := Set.ncard_union_eq hd
  rw [← he] at hk hn
  have := h.toSlice.union_cost (t := (invert a s P Q)) Set.sdiff_subset (fun _ => h.toSlice.inv_closed)
  have hc : 1 ≤ width c (invert a s P Q) := by
    have hu := finrank_mono ((span_singleton_le_iff_mem _ _).mpr (mem_hull c h.index))
    rwa [finrank_span_singleton (h.toSlice.c_ne h.minimal_size h.index.1)] at hu
  have := h.toSlice.reads
  omega

theorem direct (hx : x ∈ Q) (hy : y ∈ Q) (ha : Apart F₃ x y) :
    Disjoint (flat a c P x y {i}) (flat a c P x y (s \ {i})) := by
  refine apart_flat (Set.union_sdiff_cancel (Set.singleton_subset_iff.mpr h.index.1)).symm ?_
  rw [h.rest]
  have := h.lower hx hy ha
  have := flat_all a c P x y {i}
  have : width c {i} ≤ 1 := by simpa using width_le c {i}
  have := (h.toSlice.bucket_bound hx hy univ).1
  have := h.budget
  omega

theorem row_exact (L : Dir Q) : (width c (row a s P L)) = 2 * (meter b s Q (row a s P L)) + (Ray.extras c P (row a s P L)) := by
  have he : ∑ L : Dir Q, (2 * (meter b s Q (row a s P L)) + (Ray.extras c P (row a s P L))) = 12 := by rw [sum_add_distrib,← mul_sum,h.meters,h.extra_rows];decide
  have hl := h.toSlice.row_width L
  by_contra hn
  have hh : (∑ L : Dir Q, (2 * (meter b s Q (row a s P L)) + (Ray.extras c P (row a s P L)))) < ∑ L : Dir Q, (width c (row a s P L)) :=
    sum_lt_sum (fun L _ => h.toSlice.row_width L) ⟨L,mem_univ _,lt_of_le_of_ne hl (Ne.symm hn)⟩
  exact he.not_lt (hh.trans_le h.budget)

theorem row_rest (L : Dir Q) : (s \ row a s P L) = {i} ∪ (bucket a s P Q (univ.erase L)) := by
  ext j
  constructor
  · intro hj
    by_cases he : j = i
    · exact .inl he
    obtain ⟨R,_,hr⟩ := Set.mem_iUnion₂.mp (h.rest.le ⟨hj.1,he⟩)
    exact .inr (Set.mem_iUnion₂.mpr ⟨R,mem_erase.mpr
      ⟨by rintro rfl;exact hj.2 hr,mem_univ _⟩,hr⟩)
  rintro (rfl|hj)
  · exact inv_away L h.index
  obtain ⟨R,hr,hj⟩ := Set.mem_iUnion₂.mp hj
  exact ⟨hj.1,Set.disjoint_left.mp (h.toSlice.row_disjoint (mem_erase.mp hr).1) hj⟩

theorem row_direct (L : Dir Q) (hx : x ∈ Q) (hy : y ∈ Q) (ha : Apart F₃ x y) :
    Disjoint (flat a c P x y (row a s P L)) (flat a c P x y (s \ row a s P L)) := by
  refine apart_flat (Set.union_sdiff_cancel (s := (row a s P L)) Set.sdiff_subset).symm ?_
  rw [h.row_rest L]
  have := h.lower hx hy ha
  have := flat_all a c P x y {i}
  have : width c {i} ≤ 1 := by simpa using width_le c {i}
  have := flat_union a c P x y {i} (bucket a s P Q (univ.erase L))
  have := (h.toSlice.bucket_bound hx hy (univ.erase L)).1
  have := h.toSlice.flat_rank L hx hy
  have := sum_erase_add univ (fun L : Dir Q => (width c (row a s P L))) (mem_univ L)
  have := h.budget
  omega

theorem no_tangent : readWidth b (byCols (normal Q)) {i} = 0 := by
  have := h.toSlice.union_cost (t := (invert a s P Q)) Set.sdiff_subset (fun _ => h.toSlice.inv_closed)
  rw [h.only,Set.ncard_singleton] at this
  have hu := finrank_mono ((span_singleton_le_iff_mem _ _).mpr (mem_hull c (Set.mem_singleton i)))
  rw [finrank_span_singleton (h.toSlice.c_ne h.minimal_size h.index.1),← width] at hu
  omega

theorem row_size (L : Dir Q) : (row a s P L).ncard = 2 * (meter b s Q (row a s P L)) + (Ray.extras c P (row a s P L)) + (readWidth b (byCols (normal Q)) (row a s P L)) := by
  have ht := (h.toSlice.bucket_bound (zero_mem _) (zero_mem _) (univ.erase L)).2.1
  have hh := (h.toSlice.bucket_bound (zero_mem _) (zero_mem _) univ).2.2
  rw [h.meters,h.extra_rows] at hh
  have := sum_erase_add univ (fun L : Dir Q => (width c (row a s P L))) (mem_univ L)
  have hk := read_union b (byCols (normal Q)) {i} (bucket a s P Q (univ.erase L))
  rw [h.no_tangent,← h.row_rest] at hk
  have hv := read_union b (byCols (normal Q)) (row a s P L) (s \ row a s P L)
  rw [Set.union_sdiff_cancel (show (row a s P L) ⊆ s from Set.sdiff_subset)] at hv
  have he := Set.ncard_sdiff_add_ncard_of_subset (show (row a s P L) ⊆ s from Set.sdiff_subset)
  have hu : Disjoint {i} (bucket a s P Q (univ.erase L)) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ rfl hj
    obtain ⟨R,_,hr⟩ := Set.mem_iUnion₂.mp hj
    exact h.index.2 (Set.mem_iUnion.mpr ⟨R,hr⟩)
  rw [h.row_rest,Set.ncard_union_eq hu,Set.ncard_singleton] at he
  have := h.toSlice.reads
  have := h.row_exact L
  have := h.toSlice.row_limits L
  omega

theorem left_copy (hx : x ∈ Q) (hy : y ∈ Q) (ha : Apart F₃ x y) :
    (c i,0) ∈ (paired a c P x y {i}) := by
  obtain ⟨p,hp,hx',hy'⟩ := h.toSlice.regular_pair h.index hy hx ha.symm
  refine ⟨?_,h.plain,zero_mem _⟩
  apply (Submodule.smul_mem_iff _ hy').mp
  have he := pair_in (a := a) (c := c) (Set.mem_singleton i) hp x y
  simpa only [matrixPair,hx',zero_smul,Prod.smul_mk,smul_zero] using he

theorem right_copy (hx : x ∈ Q) (hy : y ∈ Q) (ha : Apart F₃ x y) :
    (0,c i) ∈ (paired a c P x y {i}) := by
  obtain ⟨p,hp,hx',hy'⟩ := h.toSlice.regular_pair h.index hx hy ha
  exact ⟨second_in (Set.mem_singleton i) hp hx' hy',zero_mem _,h.plain⟩

theorem ten (hx : x ∈ Q) (hy : y ∈ Q) (ha : Apart F₃ x y) :
    finrank F₃ (paired a c P x y (s \ {i})) ≤ 10 := by
  have hn := h.toSlice.c_ne h.minimal_size h.index.1
  have he : Apart F₃ (c i,(0 : M F₃)) (0,c i) := by
    refine ⟨fun h => hn (congrArg Prod.fst h),?_⟩
    intro he
    obtain ⟨d,hd⟩ := mem_span_singleton.mp he
    exact hn ((congrArg Prod.snd hd).symm.trans (smul_zero _))
  have hl := finrank_mono (sup_le ((span_singleton_le_iff_mem _ _).mpr (h.left_copy hx hy ha))
    ((span_singleton_le_iff_mem _ _).mpr (h.right_copy hx hy ha)))
  rw [he.dim] at hl
  have := paired_bound h.left (h.direct hx hy ha)
  omega

theorem omit_invert (hp : p ∈ P) (hx : x ∈ Q) (hy : y ∈ Q) (Y : M F₃) :
    (splitTerm p x y) Y - trace (b i * Y) • (matrixPair a c i p x y) ∈ (paired a c P x y (s \ {i})) := by
  refine ⟨?_,sub_mem (split_cols hp _ _ _) (smul_mem _ _
    ⟨smul_mem _ _ h.plain,smul_mem _ _ h.plain⟩)⟩
  rw [h.toSlice.split_sum hp hx hy,← sum_erase_add _ _ (Set.mem_toFinset.mpr h.index.1),
    add_sub_cancel_right]
  refine sum_mem fun j hj => smul_mem _ _ (pair_in (t := (s \ {i}))
    ⟨Set.mem_toFinset.mp (mem_erase.mp hj).2,(mem_erase.mp hj).1⟩ hp _ _)

omit h [Fintype I] in
theorem recover {r : V F₃} {A : M F₃} (hr : p ⬝ᵥ r = 1) (hr' : q ⬝ᵥ r = 0)
    (hz : r ᵥ* A = 0) (hh : dy p x * Z + dy q x * D = dy p x * Y - A) :
    x ᵥ* (Y - Z) = 0 := by
  have he := congrArg (fun B => r ᵥ* B) hh
  simp only [dy,vecMulVec_mul,vecMul_add,vecMul_sub,vecMul_vecMulVec,dotProduct_comm r,hr,hr',
    one_smul,zero_smul,add_zero,hz,sub_zero] at he
  rw [vecMul_sub,he,sub_self]

theorem outside_dy (q z : V F₃) : c i ≠ dy q z := by
  intro hc
  have h₁ : q ≠ 0 := by
    intro he
    apply h.toSlice.c_ne h.minimal_size h.index.1
    rw [hc,he,dy,zero_vecMulVec]
  have h₂ : z ≠ 0 := by
    intro he
    apply h.toSlice.c_ne h.minimal_size h.index.1
    rw [hc,he,dy,vecMulVec_zero]
  have hq : q ∈ P := (dy_cols_iff h₂).mp (hc ▸ h.plain)
  obtain ⟨p,hp,he⟩ := pair_inside h.left.ge hq h₁
  obtain ⟨x,hx,hx'⟩ := nonzero_of_dim (A := Q) (by rw [h.right];decide)
  obtain ⟨y,hy,ha⟩ := pair_inside h.right.ge hx hx'
  obtain ⟨Y,_,hY⟩ := separator (show b i ∉ (⊥ : Family F₃) from h.toSlice.b_ne h.minimal_size h.index.1)
  have hw : width b {i} ≤ 1 := by simpa using width_le b {i}
  have hh := h.omit_invert hp hx hy Y
  rw [h.toSlice.split_onto hp hq he.symm hx hy ha (by have := h.ten hx hy ha;omega)] at hh
  obtain ⟨⟨Z,D⟩,hZ,hd⟩ := hh
  obtain ⟨r,hr,hr'⟩ := he.symm.dual_first
  have hz (d : F₃) : r ᵥ* (trace (b i * Y) • (d • c i)) = 0 := by
    rw [hc,dy,vecMul_smul,vecMul_smul,vecMul_vecMulVec,dotProduct_comm,hr',zero_smul,
      smul_zero,smul_zero]
  have hu : Y - Z ∈ (byCols (normal Q)) := by
    rw [← perp_rows,← ha.basis h.right hx hy,rows_sup]
    have h₃ := recover hr hr' (hz (trace (a i * dy p x))) (x := x) (Y := Y) (Z := Z)
      (D := D) (congrArg Prod.fst hd)
    have h₄ := recover hr hr' (hz (trace (a i * dy p y))) (x := y) (Y := Y) (Z := Z)
      (D := D) (congrArg Prod.snd hd)
    apply mem_perp.mpr
    intro A hA
    obtain ⟨B,hB,C,hC,rfl⟩ := mem_sup.mp hA
    rw [Matrix.mul_add,trace_add,mem_perp.mp (rows_perp_of_mul h₃) _ hB,
      mem_perp.mp (rows_perp_of_mul h₄) _ hC,add_zero]
  have hm := mem_perp_hull.mp hZ.1 i (Set.mem_singleton _)
  have hk : trace (b i * (Y - Z)) = 0 :=
    not_ne_iff.mp fun hh => (read_zero _ _ _).mp h.no_tangent (Set.mem_singleton i) ⟨_,hu,hh⟩
  rw [Matrix.mul_sub,trace_sub,hm,sub_zero] at hk
  exact hY hk

end Rows

end Slice

end

end Lemmata.MatmulRank23.Ternary.Cq
