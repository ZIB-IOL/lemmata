module

public import Lemmata.MatmulRank23.Ternary.SevenComplements2

/-!
# Tests supported on a single group (1 of 2)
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

open Hyper High FiveOuter

variable {Z₀ : M F₃} {d e f g : Set I} {A B C : M F₃} {W : Family F₃}

/- Sg denotes the group together with the zero positions. -/
local notation "Sg" => s \ (u \ g)
/- Bg denotes the B tests supported there on the exterior. -/
local notation "Bg" => perp (hull b (u \ g))

structure AtHex (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (X : M F₃) : Prop extends AtAxis a b c Z₀ i P s u T where
  zeros : (s \ u).ncard = 6
  mem : X ∈ byCols P
  rk : X.rank = 2
  wt6 : wt a X = 6
  supp : seen a X = s \ u

namespace AtHex

section

variable (h : AtHex a b c Z₀ i P s u T X)
include h

theorem counts : readWidth a (byCols P) u = 5 ∧
    finrank F₃ (relations a c (byCols P) T s) = 6 ∧ finrank F₃ (perp (hull b u)) = 2 := by
  have := h.zeros
  have := h.possibilities (by omega)
  omega

theorem thirteen : u.ncard = 13 := by
  have := h.zeros;have := h.outside;have := Set.ncard_sdiff_add_ncard_of_subset h.sub;omega

theorem right : hull b (s \ u) = byRows (rPart X) := by
  rw [← h.supp,h.formula.right_at_min (by rw [h.wt6,h.rk])]

theorem left : hull c (s \ u) = byCols P := by
  rw [← h.supp,h.formula.left_at_min (by rw [h.wt6,h.rk]),
    Submodule.eq_of_le_of_finrank_eq (cPart_le.mpr h.mem) ((cPart_dim _).trans
      (h.rk.trans h.plane.symm))]

theorem basis : width c (s \ u) = (s \ u).ncard := by rw [width,h.left,h.six,h.zeros]

theorem short (hx : A ∈ byCols P) (hy : Y ∈ perp (hull b u))
    (hi : j ∈ seen b Y) (hz : A * Y = 0) : j ∉ seen a A := by
  intro hj
  have ht := h.formula.inter_relation (t := s \ u)
    (fun k hk => ⟨h.outer.le (seen_active a hx hk.1),fun hu => hk.2 (mem_perp_hull.mp hy _ hu)⟩)
    ⟨hj,hi⟩ hz
  exact ht.ne h.basis

theorem triple (hz : A ∈ byRows (normal P)) (hy : Y ∈ perp (hull b u))
    (hi : j ∈ seen b Y) (hh : Y * A = 0) : j ∉ seen c A := by
  intro hj
  have ht := h.formula.cycle.inter_relation (t := sᶜ)
    (fun k hk hs => hk.1 (mem_perp_hull.mp hy _ (h.scope.ge ⟨hs,A,hz,hk.2⟩)))
    ⟨hi,hj⟩ hh
  rw [width,← h.seen_eq,h.formula.cycle.cycle.right_at_min (by rw [h.weight,h.rank]),
    rows_dim,rPart_dim,h.rank,h.seen_eq,h.inside] at ht
  omega

end

omit [Fintype I] in
theorem planes (hp : finrank F₃ P = 1) (hq : finrank F₃ Q = 1) (hne : P ≠ Q)
    (x : V F₃) : x ∈ normal P ⊔ normal Q := by
  have hn : ¬ normal Q ≤ normal P := by
    intro hl
    have := eq_of_le_of_finrank_eq hl ((plane_normal hq).trans (plane_normal hp).symm)
    apply hne
    simpa only [normal_normal] using congrArg normal this.symm
  have hh := finrank_lt_finrank_of_lt (show normal P < normal P ⊔ normal Q from
    lt_of_le_not_ge le_sup_left (fun h => hn (le_sup_right.trans h)))
  rw [plane_normal hp] at hh
  have ht := Submodule.finrank_le (normal P ⊔ normal Q)
  rw [dimV] at ht
  rw [eq_top_of_finrank_eq (S := normal P ⊔ normal Q) (by rw [dimV];omega)]
  trivial

omit [Fintype I] in
theorem vanish (hi : j ∉ seen a A) : A ∈ perp (F₃ ∙ a j) := by
  refine mem_perp.mpr fun B hB => ?_
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hB
  rw [trace_mul_comm,Matrix.smul_mul,trace_smul,show trace (a j * A) = 0 from not_not.mp hi,smul_zero]

variable (h : AtHex a b c Z₀ i P s u T X)
include h

theorem separate (hy : Y ∈ perp (hull b u)) (hz : Z ∈ perp (hull b u))
    (hr : Y.rank = 1) (hr' : Z.rank = 1) (hc : cPart Y ≠ cPart Z) (hw : rPart Y ≠ rPart Z) :
    Disjoint (seen b Y) (seen b Z) := by
  refine Set.disjoint_left.mpr fun j hj hk => ?_
  by_cases hs : j ∈ s
  · have hl : byCols P ≤ perp (F₃ ∙ a j) := by
      refine cols_le_iff.mpr fun p hp q => ?_
      obtain ⟨v,hv,w,hw',rfl⟩ := Submodule.mem_sup.mp
        (planes ((cPart_dim _).trans hr) ((cPart_dim _).trans hr') hc q)
      rw [dy,vecMulVec_add]
      have h₁ := h.short (dy_cols hp v) hy hj (perp_cols_mul
        (by rw [perp_cols];exact dy_rows hv p) (cPart_le.mp le_rfl))
      have h₂ := h.short (dy_cols hp w) hz hk (perp_cols_mul
        (by rw [perp_cols];exact dy_rows hw' p) (cPart_le.mp le_rfl))
      exact add_mem (vanish h₁) (vanish h₂)
    obtain ⟨A,hA,hA'⟩ := h.outer.ge hs
    exact hA' ((trace_mul_comm _ _).trans (mem_perp.mp (hl hA) _ (mem_span_singleton_self _)))
  have hl : byRows (normal P) ≤ perp (F₃ ∙ c j) := by
    refine rows_le_iff.mpr fun p hp q => ?_
    obtain ⟨v,hv,w,hw',rfl⟩ := Submodule.mem_sup.mp
      (planes ((rPart_dim _).trans hr) ((rPart_dim _).trans hr') hw q)
    rw [dy,add_vecMulVec]
    have h₁ := h.triple (dy_rows hp v) hy hj (perp_cols_mul
      (by rw [perp_cols,normal_normal];exact row_space _) (dy_cols hv p))
    have h₂ := h.triple (dy_rows hp w) hz hk (perp_cols_mul
      (by rw [perp_cols,normal_normal];exact row_space _) (dy_cols hw' p))
    exact add_mem (vanish h₁) (vanish h₂)
  have hZ : Z₀ ∈ byRows (normal P) := by rw [h.normal_eq];exact row_space _
  exact h.seen_eq.ge hs ((trace_mul_comm _ _).trans (mem_perp.mp (hl hZ) _ (mem_span_singleton_self _)))

theorem used : 5 ≤ ((s \ u) ∩ active b (perp (hull b u))).ncard := by
  let W := perp (hull b u)
  have he : finrank F₃ W = 2 := h.counts.2.2
  have ht : active b W ⊆ sᶜ ∪ ((s \ u) ∩ active b W) := by
    intro k hk
    refine or_iff_not_imp_left.mpr fun hn => ⟨⟨by_contra hn,?_⟩,hk⟩
    obtain ⟨Y,hy,hy'⟩ := hk
    exact fun hu => hy' (mem_perp_hull.mp hy _ hu)
  by_contra! hsmall
  have hm : (active b W).ncard ≤ 7 := by
    have := (Set.ncard_mono ht).trans (Set.ncard_union_le _ _)
    have := h.inside
    unfold W at *;omega
  obtain ⟨P,Q,hP,hQ,hsub⟩ := AtCaps.small_square h.formula.cycle (by omega : (active b W).ncard ≤ 8)
  obtain ⟨Y,hy,Z,hz,hr,hr',ha⟩ := h.caps.split h.formula.cycle hP hQ hsub he
    (Set.Subset.refl _) (by omega)
  have hc : cPart Y ≠ cPart Z := by
    intro hh
    have hl : W ≤ byCols (cPart Z) := by
      rw [← ha.basis he hy hz]
      exact sup_le ((span_singleton_le_iff_mem _ _).mpr (cPart_le.mp hh.le))
        ((span_singleton_le_iff_mem _ _).mpr (cPart_le.mp le_rfl))
    have := (h.caps.pencil h.formula.cycle ((cPart_dim _).trans hr') hl he.ge rfl).1
    omega
  have hw : rPart Y ≠ rPart Z := by
    intro hh
    have hl : W ≤ byRows (rPart Z) := by
      rw [← ha.basis he hy hz]
      exact sup_le ((span_singleton_le_iff_mem _ _).mpr (rPart_le.mp hh.le))
        ((span_singleton_le_iff_mem _ _).mpr (row_space _))
    have := h.caps.pencil' h.formula.cycle ((rPart_dim _).trans hr') hl he.ge (Set.Subset.refl _)
    omega
  have hd := h.separate hy hz hr hr' hc hw
  rw [← ha.seen_union he hy hz,Set.ncard_union_eq hd] at hm
  have := h.formula.cycle.weight Y
  have := h.formula.cycle.weight Z
  change wt b Y + wt b Z ≤ 7 at hm
  by_cases hi : i ∈ seen b Y
  · have := h.missed _ ha.ne (Set.disjoint_left.mp hd hi);omega
  have := h.missed _ ha.1 hi;omega

end AtHex

structure AtHexEdge (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (X : M F₃) (g : Set I) (L : Lines F₃) : Prop
    extends AtHex a b c Z₀ i P s u T X, AtGroup a b c Z₀ i P s u T g where
  dim : finrank F₃ L = 1
  part : L ≤ P
  sends : byCols L ≤ hull c g

theorem AtHex.edge (h : AtHex a b c Z₀ i P s u T X) (hg : AtGroup a b c Z₀ i P s u T g)
    (hA : A ∈ omitOn a (byCols P) (u \ g)) (hn : A ∉ byRows (rPart X)) :
    ∃ L, AtHexEdge a b c Z₀ i P s u T X g L := by
  obtain ⟨p,hp,r⟩ := line_shape (normal_line ((rPart_dim _).trans h.rk))
  have hp' : p ∈ normal (rPart X) := by rw [r];exact mem_span_singleton_self _
  have hx : A *ᵥ p ≠ 0 := by
    intro he
    apply hn
    have := rows_of_kill he
    rwa [← r,normal_normal] at this
  refine ⟨_,⟨h,hg.word,finrank_span_singleton hx,
    (span_singleton_le_iff_mem _ _).mpr (column_value hA.1 p),?_⟩⟩
  refine cols_le_iff.mpr fun y hy q => ?_
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp hy
  rw [dy,smul_vecMulVec,← mul_vecMulVec]
  apply smul_mem
  have hh : dy p q ∈ perp (hull b (s \ u)) := by rw [h.right,perp_rows]; exact dy_cols hp' _
  have hr := (seen_active b hh).trans (perp_scope _ _)
  have he := (seen_active a hA).trans (h.shortened _)
  exact hull_mono c (show Sg ∩ (s \ u)ᶜ ⊆ g by grind)
    (h.formula.inter_product he hr)

namespace AtHexEdge

variable (h : AtHexEdge a b c Z₀ i P s u T X g L)
include h

theorem meet : hull c g ⊓ byCols P = byCols L ∧ width c g = g.ncard ∧ g.ncard = 4 := by
  have hh : byCols L ≤ hull c g ⊓ byCols P := le_inf h.sends (cols_sub h.part)
  have hm := finrank_mono h.sends
  have hd : finrank F₃ (byCols L) = 3 := by rw [cols_dim,h.dim]
  have hw := width_le c g
  have hf := h.few (by have := h.zeros;omega) h.counts.1
  unfold width at *
  obtain ⟨j,hj⟩ := Set.nonempty_of_ncard_ne_zero (show g.ncard ≠ 0 by omega)
  have ht := finrank_lt_finrank_of_lt (show hull c g ⊓ byCols P < hull c g from
    lt_of_le_not_ge inf_le_left (fun hl =>
      (h.on_zero (h.out hj)).mpr (hl (mem_hull c hj)).2 (h.small hj)))
  have := finrank_mono hh
  exact ⟨(Submodule.eq_of_le_of_finrank_le hh (by omega)).symm,by omega,by omega⟩

theorem four : finrank F₃ Bg = 4 := by
  have hz : 5 ≤ (s \ u).ncard := by rw [h.zeros];decide
  have := h.small_lift hz (Set.Subset.refl _)
  have := h.counts
  have := h.few hz h.counts.1
  have := h.meet
  have := h.limit
  omega

end AtHexEdge

theorem at_read_select {n : ℕ} (hm : n ≤ readWidth a S s) :
    ∃ t ⊆ s, t.ncard = n ∧ readWidth a S t = n := by
  induction n with
  | zero =>
    have := read_le a S ∅
    rw [Set.ncard_empty] at this
    exact ⟨_,Set.empty_subset _,Set.ncard_empty _,by omega⟩
  | succ n ih =>
    obtain ⟨t,ht,hn,hr⟩ := ih (by omega)
    have hl : ¬ S ⊓ perp (hull a t) ≤ S ⊓ perp (hull a s) := by
      intro he
      have := finrank_mono he;have := read_sum a S s;have := read_sum a S t;omega
    obtain ⟨A,hA,hA'⟩ := Set.not_subset.mp hl
    have hu : A ∉ perp (hull a s) := fun h => hA' ⟨hA.1,h⟩
    rw [mem_perp_hull] at hu
    push Not at hu
    obtain ⟨j,hj,hj'⟩ := hu
    have he := Set.ncard_insert_of_notMem (show j ∉ t from fun h => hj' (mem_perp_hull.mp hA.2 _ h))
    have hh := finrank_lt_finrank_of_lt
      (show S ⊓ perp (hull a (insert j t)) < S ⊓ perp (hull a t) from
        lt_of_le_not_ge (inf_le_inf_left _ (perp_anti (hull_mono _ (Set.subset_insert _ _))))
          (fun h => hj' (mem_perp_hull.mp (h hA).2 _ (Set.mem_insert _ _))))
    have := read_sum a S t;have := read_sum a S (insert j t);have := read_le a S (insert j t)
    exact ⟨_,Set.insert_subset hj ht,by omega,by omega⟩

namespace AtHexEdge

variable (h : AtHexEdge a b c Z₀ i P s u T X g L)
include h

theorem product (hA : A ∈ byCols P) (hy : Y ∈ perp (hull b (u \ g)))
    (ha : ∀ j ∈ s \ u, j ∈ seen b Y → j ∉ seen a A) : A * Y ∈ byCols L := by
  rw [← h.meet.1]
  refine ⟨hull_mono _ ?_ (h.formula.inter_product (Set.Subset.refl (seen a A))
    (Set.Subset.refl (seen b Y))),cols_sends le_rfl hA _⟩
  intro j hj
  by_contra hn
  exact ha j ⟨h.outer.le (seen_active a hA hj.1),fun hu =>
    hj.2 (mem_perp_hull.mp hy j ⟨hu,hn⟩)⟩ hj.2 hj.1

theorem outside : ∃ p ∈ P, p ∉ L := by
  by_contra! hh
  have := finrank_mono (show P ≤ L from fun _ hp => hh _ hp)
  rw [h.plane,h.dim] at this
  omega

theorem annihilate (hy : Y ∈ perp (hull b (u \ g))) (ht : t.ncard = 3)
    (ht' : Y ∈ perp (hull b ((s \ u) \ t))) (hr : readWidth a (byCols L) t = 3) : Y = 0 := by
  have hh : byCols P ≤ byCols L ⊔ (byCols P ⊓ perp (hull a t)) := by
    refine (Submodule.eq_of_le_of_finrank_le (sup_le (cols_sub h.part) (inf_le_left
      (b := perp (hull a t)))) ?_).ge
    have he : byCols L ⊓ (byCols P ⊓ perp (hull a t)) ≤ byCols L ⊓ perp (hull a t) :=
      le_inf inf_le_left (inf_le_right.trans inf_le_right)
    have := finrank_mono he
    have := finrank_sup_add_finrank_inf_eq (byCols L) (byCols P ⊓ perp (hull a t))
    have := read_sum a (byCols P) t;have := read_sum a (byCols L) t
    have := h.six
    have : finrank F₃ (byCols L) = 3 := by rw [cols_dim,h.dim]
    have := read_le a (byCols P) t
    omega
  obtain ⟨p,hp,hp'⟩ := h.outside
  ext j k
  obtain ⟨B,hB,C,hC,he⟩ := Submodule.mem_sup.mp (hh (dy_cols hp (Pi.single j 1)))
  have ht := h.product hC.1 hy (fun j hj hj' ha => ha (mem_perp_hull.mp hC.2 _
    (by_contra fun hn => hj' (mem_perp_hull.mp ht' _ ⟨hj,hn⟩))))
  have hu := add_mem (cols_sends le_rfl hB Y) ht
  rw [← Matrix.add_mul,he,dy,vecMulVec_mul] at hu
  have he : Pi.single j (1 : F₃) ᵥ* Y = 0 := by_contra fun hn => hp' ((dy_cols_iff hn).mp hu)
  simpa using congrFun he k

theorem missing : ∃ A ∈ byCols L, A ≠ 0 ∧ A ∈ perp (hull a (s \ u)) := by
  have hs : readWidth a (byCols L) (s \ u) < 3 := by
    by_contra! hr
    obtain ⟨t,ht,ht',ht''⟩ := at_read_select hr
    have := Set.ncard_sdiff_add_ncard_of_subset ht
    have := h.zeros
    have := read_sum b Bg ((s \ u) \ t)
    have := read_le b Bg ((s \ u) \ t)
    have := h.four
    obtain ⟨Y,hy,hy'⟩ := nonzero_of_dim
      (A := perp (hull b (u \ g)) ⊓ perp (hull b ((s \ u) \ t))) (by omega)
    exact hy' (h.annihilate hy.1 ht' hy.2 ht'')
  have := read_sum a (byCols L) (s \ u)
  rw [cols_dim,h.dim] at this
  obtain ⟨A,hA,hA'⟩ := nonzero_of_dim (A := byCols L ⊓ perp (hull a (s \ u))) (by omega)
  exact ⟨_,hA.1,hA',hA.2⟩

end AtHexEdge

omit [Fintype I] in
theorem at_zero_cols (he : A * Y = 0) : Y ∈ byCols (normal (rPart A)) := by
  refine mem_cols.mpr fun j => normal_mem.mpr fun p hp => ?_
  have h₀ : A *ᵥ (Yᵀ j) = 0 := by
    funext k
    exact congrArg (fun M => M k j) he
  rw [dotProduct_comm]
  exact normal_mem.mp (rPart_le.mpr (rows_of_kill h₀) hp) _ (mem_span_singleton_self _)

namespace AtHexEdge

variable (h : AtHexEdge a b c Z₀ i P s u T X g L)
include h

theorem hit (ha : A ∈ byCols L) (ha' : A ≠ 0) (hf : A ∈ perp (hull a (s \ u))) :
    2 ≤ (g ∩ seen a A).ncard := by
  have hn := rank_nonzero ha'
  have := rank_le_cols ha
  have hp := plane_normal ((rPart_dim _).trans (show A.rank = 1 by have := h.dim;omega))
  by_contra! hsmall
  have he : perp (hull b (u \ g)) ≤ byCols (normal (rPart A)) := by
    intro Y hy
    apply at_zero_cols
    have hc : seen a A ∩ seen b Y ⊆ g ∩ seen a A := by
      intro j hj
      have hm := h.outer.le (seen_active a (cols_sub h.part ha) hj.1)
      exact ⟨by_contra (fun he => hj.2 (mem_perp_hull.mp hy j
        ⟨by_contra (fun hu => hj.1 (mem_perp_hull.mp hf j ⟨hm,hu⟩)),he⟩)),hj.1⟩
    have hv := hull_mono c hc (h.formula.inter_product
      (Set.Subset.refl (seen a A)) (Set.Subset.refl (seen b Y)))
    have hh := cols_sends (cols_sub h.part) ha Y
    by_contra hm
    have hu : F₃ ∙ (A * Y) ≤ hull c (g ∩ seen a A) := (span_singleton_le_iff_mem _ _).mpr hv
    have hw := width_le c (g ∩ seen a A)
    have hd := finrank_span_singleton (K := F₃) hm
    have ht := Submodule.eq_of_le_of_finrank_le hu (by rw [hd];exact Nat.le_of_lt_succ (hw.trans_lt hsmall))
    obtain ⟨j,hj⟩ := Set.nonempty_of_ncard_ne_zero (show (g ∩ seen a A).ncard ≠ 0 from
      ne_of_gt ((hd.ge.trans (finrank_mono hu)).trans hw))
    exact (h.on_zero (h.out hj.1)).mpr (((span_singleton_le_iff_mem _ _).mpr hh)
      (ht.ge (mem_hull c hj))) (h.small hj.1)
  have := (h.caps.block h.formula.cycle hp he (perp_scope _ _)).2.1 h.four.ge
  have := ncard_parts (u \ g)
  have := h.length
  have := h.sizes
  omega

theorem confined (ha : A ∈ byCols L) (hf : A ∈ perp (hull a (s \ u)))
    (hy : Y ∈ perp (hull b u)) : A * Y = 0 := by
  apply h.formula.product_disjoint (s := u)
  · intro j hj
    have hs := h.outer.le (seen_active a (cols_sub h.part ha) hj)
    exact by_contra fun hu => hj (mem_perp_hull.mp hf _ ⟨hs,hu⟩)
  exact (seen_active _ hy).trans (perp_scope _ _)

theorem narrow (ha : A ∈ byCols L) (hf : A ∈ perp (hull a (s \ u)))
    (hy : Y ∈ perp (hull b (u \ g)))
    (ht : Y ∈ perp (hull b ((s \ u) \ active b (perp (hull b u))))) :
    Y ∈ byCols (normal (rPart A)) := by
  obtain ⟨p,hp,hp'⟩ := h.outside
  refine mem_cols.mpr fun j => normal_mem.mpr fun q hq => ?_
  have he : dy p q * Y ∈ byCols L := by
    refine h.product (dy_cols hp _) hy ?_
    intro k hk hk'
    have hm : k ∈ active b (perp (hull b u)) :=
      by_contra fun hn => hk' (mem_perp_hull.mp ht _ ⟨hk,hn⟩)
    obtain ⟨W,hw,hw'⟩ := hm
    have hl := at_zero_cols (h.confined ha hf hw)
    exact h.short (dy_cols hp _) hw hw' (perp_cols_mul
      (by rw [perp_cols,normal_normal];exact dy_rows hq p) hl)
  rw [dy,vecMulVec_mul] at he
  have hh : q ᵥ* Y = 0 := by_contra fun hn => hp' ((dy_cols_iff hn).mp he)
  rw [dotProduct_comm]
  exact congrFun hh j

theorem avoid (ha : A ∈ byCols L) (hf : A ∈ perp (hull a (s \ u)))
    (hy : Y ∈ perp (hull b (u \ g))) (ht : Y ∈ byCols (normal (rPart A))) :
    Disjoint (seen a A) (seen b Y) := by
  refine Set.disjoint_left.mpr fun j hj hj' => ?_
  have hh : seen a A ∩ seen b Y ⊆ g := by
    intro k hk
    have hm := h.outer.le (seen_active a (cols_sub h.part ha) hk.1)
    exact by_contra fun hn => hk.2 (mem_perp_hull.mp hy _
      ⟨by_contra (fun he => hk.1 (mem_perp_hull.mp hf _ ⟨hm,he⟩)),hn⟩)
  have he : A * Y = 0 := perp_cols_mul (by rw [perp_cols,normal_normal];exact row_space _) ht
  exact (h.formula.inter_relation hh ⟨hj,hj'⟩ he).ne h.meet.2.1

end AtHexEdge

theorem AtHexEdge.impossible (h : AtHexEdge a b c Z₀ i P s u T X g L) : False := by
  obtain ⟨A,ha,ha',hf⟩ := h.missing
  let t := (s \ u) ∩ active b (perp (hull b u))
  let v := (s \ u) \ active b (perp (hull b u))
  let W := perp (hull b (u \ g)) ⊓ perp (hull b v)
  have hl : W ≤ byCols (normal (rPart A)) := fun _ hy => h.narrow ha hf hy.1 hy.2
  have hp := plane_normal ((rPart_dim _).trans (show A.rank = 1 by
    have := rank_nonzero ha';have := rank_le_cols ha;have := h.dim;omega))
  have hs : active b W ⊆ sᶜ ∪ t ∪ (g \ seen a A) := by
    rintro j ⟨Y,hy,hj⟩
    by_cases hj' : j ∈ u
    · exact Or.inr ⟨by_contra (fun hn => hj (mem_perp_hull.mp hy.1 _ ⟨hj',hn⟩)),
        Set.disjoint_right.mp (h.avoid ha hf hy.1 (hl hy)) hj⟩
    by_cases hm : j ∈ s
    · exact Or.inl (Or.inr ⟨⟨hm,hj'⟩,by_contra (fun hn =>
        hj (mem_perp_hull.mp hy.2 _ ⟨⟨hm,hj'⟩,hn⟩))⟩)
    exact Or.inl (Or.inl hm)
  have hd : 4 ≤ finrank F₃ W + v.ncard := by
    have := read_sum b Bg v
    have := read_le b Bg v
    have := h.four
    unfold W;omega
  have ht : v.ncard + t.ncard = 6 := by
    have he := Set.ncard_sdiff_add_ncard_of_subset (show t ⊆ s \ u from Set.inter_subset_left)
    rwa [show (s \ u) \ t = v from by unfold t v;grind,h.zeros] at he
  have hg : (g \ seen a A).ncard ≤ 2 := by
    have he := Set.ncard_sdiff_add_ncard_of_subset
      (show g ∩ seen a A ⊆ g from Set.inter_subset_left)
    rw [show g \ (g ∩ seen a A) = g \ seen a A from by grind] at he
    have := h.hit ha ha' hf
    have := h.meet.2.2
    omega
  have := h.caps.block h.formula.cycle hp hl hs
  have := Set.ncard_union_le (sᶜ ∪ t) (g \ seen a A)
  have := Set.ncard_union_le sᶜ t
  have := h.inside
  have : 5 ≤ t.ncard := h.used
  omega

theorem AtHex.square (h : AtHex a b c Z₀ i P s u T X) (hg : AtGroup a b c Z₀ i P s u T g) :
    omitOn a (byCols P) (u \ g) ≤ rectangle P (rPart X) := by
  intro A hA
  refine ⟨hA.1,?_⟩
  by_contra hn
  obtain ⟨_,he⟩ := h.edge hg hA hn
  exact he.impossible

section

open AtWord

structure AtHexThree (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (X : M F₃) (d e f g : Set I) : Prop
    extends AtHex a b c Z₀ i P s u T X where
  cover : Quads u d e f g
  first : AtGroup a b c Z₀ i P s u T d
  second : AtGroup a b c Z₀ i P s u T e
  third : AtGroup a b c Z₀ i P s u T f
  last : AtGroup a b c Z₀ i P s u T g
  sizes : 3 ≤ d.ncard ∧ 3 ≤ e.ncard ∧ 3 ≤ f.ncard

namespace AtHex

variable (h : AtHex a b c Z₀ i P s u T X)
include h

theorem three : ∃ d e f g, AtHexThree a b c Z₀ i P s u T X d e f g := by
  obtain ⟨d,e,f,g,hq,hd,he,hf,hg⟩ := h.four
  have hz : 5 ≤ (s \ u).ncard := by rw [h.zeros];decide
  have := (hd.few hz h.counts.1).1;have := (he.few hz h.counts.1).1
  have := (hf.few hz h.counts.1).1;have := (hg.few hz h.counts.1).1
  have := hq.total;have := h.thirteen
  by_cases H : d.ncard ≤ 2
  · exact ⟨_,_,_,_,h,hq.perm.1,he,hf,hg,hd,by omega⟩
  by_cases H' : e.ncard ≤ 2
  · exact ⟨_,_,_,_,h,hq.perm.2.1,hd,hf,hg,he,by omega⟩
  by_cases H'' : f.ncard ≤ 2
  · exact ⟨_,_,_,_,h,hq.perm.2.2,hd,he,hg,hf,by omega⟩
  exact ⟨_,_,_,_,h,hq,hd,he,hf,hg,by omega⟩

theorem one (hg : AtGroup a b c Z₀ i P s u T g) (hn : 3 ≤ g.ncard) :
    finrank F₃ (priv a P u g) = 1 := by
  have := h.zeros
  have := (hg.few (by omega) h.counts.1).2.2.1 hn
  have := h.counts.1
  have := priv_dim a P u g
  omega

theorem restricted (hg : AtGroup a b c Z₀ i P s u T g) :
    priv a P u g ≤ (rectangle P (rPart X)).map (words a u) := by
  rintro w ⟨⟨A,hA,rfl⟩,hw⟩
  exact ⟨A,h.square hg ⟨hA,mem_perp_hull.mpr fun j hj => on_iff.mp hw ⟨_,hj.1⟩ hj.2⟩,rfl⟩

theorem cost : readWidth a (rectangle P (rPart X)) u ≤ 3 := by
  have he : F₃ ∙ X ≤ rectangle P (rPart X) ⊓ perp (hull a u) :=
    (span_singleton_le_iff_mem _ _).mpr ⟨⟨h.mem,row_space _⟩,
      mem_perp_hull.mpr fun j hj => by_contra fun hn => (h.supp.le hn).2 hj⟩
  have hh := finrank_mono he
  rw [finrank_span_singleton (show X ≠ 0 by intro hX;have := h.rk;rw [hX,rank_zero] at this;omega)] at hh
  have hr := read_sum a (rectangle P (rPart X)) u
  rw [rect_dim h.plane,rPart_dim,h.rk] at hr
  omega

end AtHex

namespace AtHexThree

variable (h : AtHexThree a b c Z₀ i P s u T X d e f g)
include h

theorem rotate : AtHexThree a b c Z₀ i P s u T X e f d g :=
  ⟨h.toAtHex,⟨by have := h.cover.cover;grind,
    h.cover.tv,h.cover.st.symm,h.cover.tw,h.cover.sv.symm,h.cover.vw,h.cover.sw⟩,
    h.second,h.third,h.first,h.last,h.sizes.2.1,h.sizes.2.2,h.sizes.1⟩

theorem code_eq : (rectangle P (rPart X)).map (words a u) = triple a P u d e f := by
  have hd := triple_dim h.cover (h.one h.first h.sizes.1)
    (h.one h.second h.sizes.2.1) (h.one h.third h.sizes.2.2)
  exact (Submodule.eq_of_le_of_finrank_le (sup_le (sup_le (h.restricted h.first)
    (h.restricted h.second)) (h.restricted h.third)) (h.cost.trans hd.ge)).symm

theorem last_zero (hA : A ∈ rectangle P (rPart X)) : words a g A = 0 := by
  have hh : words a u A ∈ triple a P u d e f := h.code_eq.le ⟨_,hA,rfl⟩
  exact (keep_zero h.last.small).mp (triple_parts h.cover hh).2.2.2

theorem tiny : readWidth a (byCols P) g ≤ 1 := by
  have he : priv a P u g = ⊥ := by
    refine eq_bot_iff.mpr fun w hw => ?_
    have ht := h.code_eq.le (h.restricted h.last hw)
    exact (keep_in hw.2).symm.trans (triple_parts h.cover ht).2.2.2
  have hd := priv_dim a P u g
  rw [he,finrank_bot] at hd
  have := h.counts
  have := h.last.bounds
  omega

theorem witness :
    ∃ A ∈ rectangle P (rPart X), words a d A ≠ 0 ∧ seen a A ⊆ (s \ u) ∪ d ∧
      ∀ B ∈ rectangle P (rPart X), ∃ k : F₃, k • words a d A = words a d B := by
  have hd := h.one h.first h.sizes.1
  obtain ⟨w,hw,hw'⟩ := nonzero_of_dim hd.ge
  obtain ⟨A,hA,rfl⟩ := h.restricted h.first hw
  refine ⟨_,hA,fun he => hw' ((keep_in hw.2).symm.trans ((keep_zero h.first.small).mpr he)),?_,?_⟩
  · intro j hj
    exact or_iff_not_imp_right.mpr fun hn => ⟨h.outer.le (seen_active a hA.1 hj),
      fun hu => hj (on_iff.mp hw.2 ⟨_,hu⟩ hn)⟩
  intro B hB
  have hl := (triple_parts h.cover (h.code_eq.le ⟨_,hB,rfl⟩)).1
  have hspan := eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hw)
    ((finrank_span_singleton hw').trans hd.symm)
  obtain ⟨k,hk⟩ := mem_span_singleton.mp (hspan.ge hl)
  refine ⟨k,funext fun j => ?_⟩
  exact (congrFun hk ⟨_,h.first.small j.property⟩).trans (ite_eq_left j.property)

end AtHexThree

end

namespace AtBundle

def out (a b c : I → M F₃) (s : Set I) (A Y : M F₃) : M F₃ :=
  ∑ j ∈ s.toFinset, (trace (a j * A) * trace (b j * Y)) • c j

def emit (c : I → M F₃) (s : Set I) (w : s → F₃) : (s → F₃) →ₗ[F₃] M F₃ :=
  (synth c s).comp (scale w)

theorem apply (a b c : I → M F₃) (s : Set I) (A Y : M F₃) :
    emit c s (words a s A) (words b s Y) = out a b c s A Y := by
  rw [emit,LinearMap.comp_apply,synth,Fintype.linearCombination_apply,out]
  exact (sum_subtype (p := (· ∈ s)) s.toFinset (fun _ => Set.mem_toFinset)
    (fun j => (trace (a j * A) * trace (b j * Y)) • c j)).symm

theorem union (a b c : I → M F₃) (hd : Disjoint s t) (A Y : M F₃) :
    out a b c (s ∪ t) A Y = out a b c s A Y + out a b c t A Y := by
  rw [out,Set.toFinset_union,Finset.sum_union (Set.disjoint_toFinset.mpr hd)]
  rfl

theorem zero (ha : ∀ j ∈ s, j ∈ seen a A → j ∉ seen b Y) :
    out a b c s A Y = 0 := by
  refine sum_eq_zero fun j hj => ?_
  by_cases h : j ∈ seen a A
  · rw [show trace (b j * Y) = 0 from not_not.mp (ha j (Set.mem_toFinset.mp hj) h),
      mul_zero,zero_smul]
  rw [show trace (a j * A) = 0 from not_not.mp h,zero_mul,zero_smul]

def reduce (a b c : I → M F₃) (s : Set I) (S : Family F₃) (n : ℕ) : Prop :=
  ∃ t ⊆ s, t.ncard = n ∧ ∃ a' b' c' : I → M F₃, ∀ A ∈ S, ∀ Y : M F₃,
    out a b c s A Y = out a' b' c' t A Y

theorem full (a b c : I → M F₃) (s : Set I) (S : Family F₃) :
    reduce a b c s S s.ncard :=
  ⟨_,Set.Subset.refl _,rfl,_,_,_,fun _ _ _ => rfl⟩

theorem empty (h : ∀ A ∈ S, words a s A = 0) : reduce a b c s S 0 := by
  refine ⟨∅,Set.empty_subset _,Set.ncard_empty _,a,b,c,fun A hA Y => ?_⟩
  rw [← apply, h A hA]
  simp [emit,scale,out]

section

variable {n m : ℕ}

theorem reduce.add (hl : reduce a b c s S n) (hr : reduce a b c t S m) (hd : Disjoint s t) :
    reduce a b c (s ∪ t) S (n + m) := by
  obtain ⟨u,hu,hu',a₁,b₁,c₁,he⟩ := hl
  obtain ⟨v,hv,hv',a₂,b₂,c₂,hf⟩ := hr
  let combine (p q : I → M F₃) := fun j => if j ∈ u then p j else q j
  have hh := hd.mono hu hv
  refine ⟨u ∪ v,Set.union_subset_union hu hv,by rw [Set.ncard_union_eq hh,hu',hv'],
    combine a₁ a₂,combine b₁ b₂,combine c₁ c₂,fun A hA Y => ?_⟩
  rw [union _ _ _ hd,union _ _ _ hh,he _ hA,hf _ hA]
  congr 1
  · apply sum_congr rfl
    intro j hj
    simp only [combine,ite_eq_left (Set.mem_toFinset.mp hj)]
  apply sum_congr rfl
  intro j hj
  simp only [combine,ite_eq_right (Set.disjoint_right.mp hh (Set.mem_toFinset.mp hj))]

theorem reduce.bound (h : reduce a b c s S n) (hc : Cost I S m)
    (hf : Computes a b c s S) : m ≤ n := by
  obtain ⟨u,hu,hu',p,q,r,he⟩ := h
  rw [← hu']
  exact hc (show Computes p q r u S from fun _ hA =>
    gives_iff_out.mpr fun Y => ((hf hA).out Y).trans (he _ hA _))

theorem pure_factor (A : M F₃ →ₗ[F₃] M F₃) (hs : s.ncard = finrank F₃ A.range) :
    ∃ b c : I → M F₃, ∀ Y : M F₃, A Y = ∑ j ∈ s.toFinset, trace (b j * Y) • c j := by
  let B := (finBasis F₃ A.range).reindex
    (Fintype.equivFinOfCardEq ((Set.fintypeCard_eq_ncard s).trans hs)).symm
  let b₀ (j : s) := traceDual.symm ((B.coord j).comp A.rangeRestrict)
  let c₀ (j : s) := (B j).val
  let extend (p : s → M F₃) := fun i => if h : i ∈ s then p ⟨i,h⟩ else 0
  refine ⟨extend b₀,extend c₀,fun Y => ?_⟩
  rw [sum_subtype (F := inferInstanceAs (Fintype s)) (p := (· ∈ s)) s.toFinset
    (fun _ => Set.mem_toFinset) (fun j => trace (extend b₀ j * Y) • extend c₀ j)]
  have he := congrArg (A.range.subtype) (B.sum_repr (A.rangeRestrict Y))
  rw [map_sum] at he
  refine he.symm.trans (sum_congr rfl fun j _ => ?_)
  simp only [extend,dite_eq_left j.property,map_smul]
  change ((B.coord j).comp A.rangeRestrict) Y • c₀ j = (traceDual (b₀ j)) Y • c₀ j
  unfold b₀;rw [LinearEquiv.apply_symm_apply]

end

def step (a b c : I → M F₃) (s : Set I) (A : M F₃) : M F₃ →ₗ[F₃] M F₃ :=
  (emit c s (words a s A)).comp (words b s)

theorem split (hs : words a s A ≠ 0) : ∃ j ∈ s, j ∈ seen a A := by
  by_contra! hh
  exact hs (funext fun j => not_not.mp (hh _ j.property))

theorem factor (hs : words a s A ≠ 0)
    (h : ∀ B ∈ S, ∃ k : F₃, k • words a s A = words a s B)
    (ht : finrank F₃ (step a b c s A).range ≤ s.ncard) :
    reduce a b c s S (finrank F₃ (step a b c s A).range) := by
  obtain ⟨j,hj,hj'⟩ := split hs
  obtain ⟨t,ht,ht'⟩ := Set.exists_subset_card_eq ht
  obtain ⟨b',c',he⟩ := pure_factor (step a b c s A) ht'
  let a' := fun _ : I => (trace (a j * A))⁻¹ • a j
  refine ⟨t,ht,ht',a',b',c',fun B hB Y => ?_⟩
  obtain ⟨k,hk⟩ := h B hB
  have hh : trace (a' j * B) = k := by
    have hu : k * trace (a j * A) = trace (a j * B) := congrFun hk ⟨_,hj⟩
    rw [show a' j = _ from rfl,Matrix.smul_mul,trace_smul,smul_eq_mul,← hu,mul_comm k,
      ← mul_assoc,inv_mul_cancel₀ (show trace (a j * A) ≠ 0 from hj'),one_mul]
  have hv : out a b c s B Y = k • step a b c s A Y := by
    rw [← apply,← hk]
    simp only [step,LinearMap.comp_apply,emit,scale,LinearMap.mulLeft_apply,smul_mul_assoc,map_smul]
  rw [hv,he,Finset.smul_sum,out]
  exact sum_congr rfl fun i _ => by rw [smul_smul,show trace (a' i * B) = k from hh]

theorem budget (h : ∀ Y ∈ W, out a b c s A Y = 0) :
    finrank F₃ (step a b c s A).range + readWidth b W s ≤ width b s := by
  have hh : W.map (words b s) ≤ (words b s).range ⊓ (emit c s (words a s A)).ker := by
    rintro _ ⟨Y,hy,rfl⟩
    exact ⟨⟨Y,rfl⟩,LinearMap.mem_ker.mpr ((apply a b c s A Y).trans (h Y hy))⟩
  have hd := dim_map (emit c s (words a s A)) (words b s).range
  rw [← LinearMap.range_comp,read_rank] at hd
  exact (Nat.add_le_add_left (finrank_mono hh) _).trans hd.le

end AtBundle

section

open AtBundle

namespace AtHex

variable (h : AtHex a b c Z₀ i P s u T X)
include h

theorem unused (hy : Y ∈ byCols (normal (rPart X))) : Y ∈ perp (hull b (s \ u)) := by
  rwa [h.right,perp_rows]

theorem cut (ha : A ∈ rectangle P (rPart X)) (hs : seen a A ⊆ (s \ u) ∪ g)
    (hu : g ⊆ u) (hy : Y ∈ byCols (normal (rPart X))) : out a b c g A Y = 0 := by
  have he : A * Y = out a b c ((s \ u) ∪ g) A Y := (h.formula.gives hs).out Y
  have hh : A * Y = 0 := perp_cols_mul (by rw [perp_cols,normal_normal];exact ha.2) hy
  have hv : out a b c (s \ u) A Y = 0 := AtBundle.zero
    fun j hj _ hv => hv (mem_perp_hull.mp (h.unused hy) _ hj)
  rw [hh,AtBundle.union _ _ _ (Set.disjoint_sdiff_left.mono_right hu),hv,zero_add] at he
  exact he.symm

theorem drop (hg : AtGroup a b c Z₀ i P s u T g) (ha : A ∈ byCols P)
    (hs : seen a A ⊆ (s \ u) ∪ g) (hw : words a g A ≠ 0) : width b g < g.ncard := by
  obtain ⟨j,hj,hj'⟩ := AtBundle.split hw
  obtain ⟨_,_,_,_,_,Z,hZ,hz⟩ := hg.covered
  have hh : seen c Z ∩ seen a A ⊆ g := fun k hk =>
    (hs hk.2).resolve_left (fun hn => hn.2 (h.scope.ge ⟨hn.1,Z,h.pencil hZ,hk.1⟩))
  exact h.formula.cycle.cycle.inter_relation hh ⟨hz hj,hj'⟩
    (perp_cols_mul (h.annihilator hZ) ha)

end AtHex

namespace AtHexThree

variable (h : AtHexThree a b c Z₀ i P s u T X d e f g)
include h

theorem balance :
    ∃ n, reduce a b c d (rectangle P (rPart X)) n ∧
      n + readWidth b (byCols (normal (rPart X))) d < d.ncard := by
  obtain ⟨A,hA,hA',hs,ha⟩ := h.witness
  have hh := AtBundle.budget (W := byCols (normal (rPart X)))
    (fun Y hy => h.cut hA hs h.first.small hy)
  have he := hh.trans_lt (h.drop h.first hA.1 hs hA')
  exact ⟨_,AtBundle.factor hA' ha (by omega),he⟩

end AtHexThree

theorem AtHexThree.sum_limit (h : AtHexThree a b c Z₀ i P s u T X d e f g) :
    let U := byCols (normal (rPart X))
    readWidth b U d + readWidth b U e + readWidth b U f + readWidth b U g ≤ 5 := by
  obtain ⟨l,hl,hl'⟩ := h.balance
  obtain ⟨m,hm,hm'⟩ := h.rotate.balance
  obtain ⟨n,hn,hn'⟩ := h.rotate.rotate.balance
  have hh := ((hl.add hm h.cover.st).add hn
    (Disjoint.union_left h.cover.sv h.cover.tv)).add
    (AtBundle.empty (fun _ hx => h.last_zero hx))
    (Disjoint.union_left (Disjoint.union_left h.cover.sw h.cover.tw) h.cover.vw)
  rw [h.cover.cover] at hh
  have ht := (AtBundle.full a b c (s \ u) _).add hh Set.disjoint_sdiff_left
  rw [Set.sdiff_union_of_subset h.sub,h.zeros] at ht
  have := ht.bound (square_lb I h.plane ((rPart_dim _).trans h.rk)) (h.computes.restrict inf_le_left)
  have := read_le b (byCols (normal (rPart X))) g
  have := h.thirteen
  have := h.cover.total
  dsimp only
  omega

end

namespace AtBundle

def covers (a b c : I → M F₃) (s : Set I) (S W : Family F₃) (n : ℕ) : Prop :=
  ∃ R : Family F₃, finrank F₃ R ≤ n ∧ ∀ A ∈ S, ∀ Y ∈ W, out a b c s A Y ∈ R

theorem covers.add {n m : ℕ} (hl : covers a b c s S W n) (hr : covers a b c t S W m)
    (hd : Disjoint s t) : covers a b c (s ∪ t) S W (n+m) := by
  obtain ⟨L,hL,he⟩ := hl
  obtain ⟨R,hR,hf⟩ := hr
  refine ⟨L ⊔ R,by have := finrank_sup_add_finrank_inf_eq L R;omega,fun A hA Y hY => ?_⟩
  rw [union _ _ _ hd]
  exact Submodule.mem_sup.mpr ⟨_,he A hA Y hY,_,hf A hA Y hY,rfl⟩

theorem extra {D E : Space F₃ s} (hd : D ≤ E) (he : finrank F₃ E ≤ finrank F₃ D + 1) :
    ∃ w : s → F₃, E ≤ D ⊔ F₃ ∙ w := by
  by_cases hl : E ≤ D
  · exact ⟨0,hl.trans le_sup_left⟩
  obtain ⟨w,hw,hw'⟩ := Set.not_subset.mp hl
  have hh : D ⊔ F₃ ∙ w ≤ E := sup_le hd ((span_singleton_le_iff_mem _ _).mpr hw)
  have := finrank_lt_finrank_of_lt (show D < D ⊔ F₃ ∙ w from lt_of_le_not_ge le_sup_left
    (fun h => hw' (h (Submodule.mem_sup_right (mem_span_singleton_self _)))))
  exact ⟨w,(Submodule.eq_of_le_of_finrank_le hh (by omega)).ge⟩

theorem span_bound (hA : A ∈ S) (h : ∀ Y ∈ W, out a b c s A Y = 0)
    (hn : readWidth a S s ≤ finrank F₃ (F₃ ∙ words a s A) + 1) :
    covers a b c s S W (readWidth b W s) := by
  obtain ⟨w,hw⟩ := extra (show F₃ ∙ words a s A ≤ S.map (words a s) from
    (span_singleton_le_iff_mem _ _).mpr ⟨_,hA,rfl⟩) hn
  refine ⟨(W.map (words b s)).map (emit c s w),finrank_map_le _ _,fun B hB Y hY => ?_⟩
  obtain ⟨v,hv,z,hz,he⟩ := Submodule.mem_sup.mp (hw ⟨_,hB,rfl⟩)
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp hv
  obtain ⟨e,rfl⟩ := mem_span_singleton.mp hz
  have h₀ := (apply _ _ _ _ _ _).trans (h Y hY)
  rw [← apply,← he]
  have hm := smul_mem ((W.map (words b s)).map (emit c s w)) e
    (show emit c s w (words b s Y) ∈ (W.map (words b s)).map (emit c s w) from ⟨_,⟨Y,hY,rfl⟩,rfl⟩)
  simp only [emit,LinearMap.comp_apply,scale,LinearMap.mulLeft_apply,add_mul,smul_mul_assoc,map_add,
    map_smul] at h₀ hm ⊢
  rwa [h₀,smul_zero,zero_add]

end AtBundle

section

open AtBundle

namespace AtHexThree

variable (h : AtHexThree a b c Z₀ i P s u T X d e f g)
include h

theorem large_cover :
    let U := byCols (normal (rPart X))
    covers a b c d (byCols P) U (readWidth b U d) := by
  obtain ⟨A,hA,hA',hs,_⟩ := h.witness
  refine span_bound hA.1 (fun _ hy => h.cut hA hs h.first.small hy) ?_
  rw [finrank_span_singleton hA']
  exact (h.first.few (by have := h.zeros;omega) h.counts.1).2.1

theorem all_cover : ∃ R : Family F₃, finrank F₃ R ≤ 5 ∧
    ∀ A ∈ byCols P, ∀ Y ∈ byCols (normal (rPart X)), A * Y ∈ R := by
  let U := byCols (normal (rPart X))
  have hg : covers a b c g (byCols P) U (readWidth b U g) := by
    refine span_bound (zero_mem _) (fun _ _ => ?_) (by have := h.tiny;omega)
    simp [AtBundle.out]
  have hh := ((h.large_cover.add h.rotate.large_cover h.cover.st).add h.rotate.rotate.large_cover
    (Disjoint.union_left h.cover.sv h.cover.tv)).add hg
    (Disjoint.union_left (Disjoint.union_left h.cover.sw h.cover.tw) h.cover.vw)
  rw [h.cover.cover] at hh
  obtain ⟨R,hR,he⟩ := hh
  refine ⟨_,hR.trans h.sum_limit,fun A hA Y hy => ?_⟩
  have ht : A * Y = AtBundle.out a b c s A Y := (h.computes hA).out _
  have hf : AtBundle.out a b c (s \ u) A Y = 0 := AtBundle.zero
    fun _ hj _ hv => hv (mem_perp_hull.mp (h.unused hy) _ hj)
  rw [← Set.sdiff_union_of_subset h.sub,AtBundle.union _ _ _ Set.disjoint_sdiff_left,hf,zero_add] at ht
  rw [ht]
  exact he A hA Y hy

theorem impossible : False := by
  obtain ⟨R,hR,hh⟩ := h.all_cover
  obtain ⟨w,hw,hw'⟩ := nonzero_of_dim (normal_line ((rPart_dim _).trans h.rk)).ge
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hw'
  have he : byCols P ≤ R := by
    refine cols_le_iff.mpr fun p hp q => ?_
    have hl := hh _ (dy_cols hp (Pi.single j (1 : F₃))) _ (dy_cols hw q)
    rw [dy,dy,vecMulVec_mul_vecMulVec,single_dotProduct,one_mul,vecMulVec_smul] at hl
    have := smul_mem R (w j)⁻¹ hl
    rwa [inv_smul_smul₀ (show w j ≠ 0 from hj)] at this
  have := finrank_mono he;have := h.six;omega

end AtHexThree

theorem AtAxis.fewer (h : AtAxis a b c Z₀ i P s u T) : (s \ u).ncard ≤ 5 := by
  by_contra! hbig
  have hh := h.possibilities (by omega)
  have he : (s \ u).ncard = 6 := by omega
  obtain ⟨X,hx,hr,hw,hs⟩ := h.six_zeros he
  obtain ⟨_,_,_,_,ht⟩ := (show AtHex a b c Z₀ i P s u T X from ⟨h,he,hx,hr,hw,hs⟩).three
  exact ht.impossible

end

namespace AtFrame

variable (h : AtFrame a b c Z₀ i P s u)
include h

theorem inner : hull a sᶜ = perp (byCols P) := by
  rw [← h.seen_eq,h.formula.cycle.cycle.right_at_min (by rw [h.weight,h.rank]),
    perp_cols,h.normal_eq]

theorem inner_free : width a sᶜ = sᶜ.ncard := by
  rw [width,h.inner,perp_cols,rows_dim,h.line,h.inside]

theorem inner_in (ht : sᶜ ⊆ t) :
    width a t = readWidth a (byCols P) t + 3 := by
  have hh := hull_mono a ht
  rw [h.inner] at hh
  rw [← Splice.read_defect,inf_eq_right.mpr hh,perp_cols,rows_dim,h.line]

theorem add_inner (t : Set I) :
    width a (sᶜ ∪ t) = readWidth a (byCols P) t + 3 := by
  have hh : byCols P ⊓ perp (hull a (sᶜ ∪ t)) = byCols P ⊓ perp (hull a t) := by
    refine le_antisymm (inf_le_inf_left _ (perp_anti (hull_mono _ Set.subset_union_right))) ?_
    rintro X ⟨hx,hy⟩
    refine ⟨hx,mem_perp_hull.mpr fun k hk => hk.elim (fun hs => ?_) (mem_perp_hull.mp hy _)⟩
    exact mem_perp.mp (h.inner.le (mem_hull a hs)) _ hx
  have h₁ := read_sum a (byCols P) (sᶜ ∪ t)
  rw [hh] at h₁
  rw [h.inner_in Set.subset_union_left]
  have := read_sum a (byCols P) t
  omega

theorem deficiency (ht : t ⊆ s) (hv : v ⊆ sᶜ ∪ t) :
    readWidth a (byCols P) t + v.ncard ≤ width a v + t.ncard := by
  have hh := width_drop a hv
  rw [h.add_inner t,Set.ncard_union_eq (show Disjoint sᶜ t from Set.disjoint_left.mpr (fun _ hn hp => hn (ht hp))),h.inside] at hh
  omega

theorem both_sides :
    active b (perp (hull b u)) ⊆ sᶜ ∪ (s \ u) := by
  exact (perp_scope _ _).trans (by have := h.sub;grind)

end AtFrame

namespace AtCaps

theorem dyad_width (h : AtCaps I) (hf : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hx : X.rank = 1) :
    let t := seen a X
    (t.ncard = 3 ∧ width b t = 3 ∧ width c t = 3) ∨
    (t.ncard = 5 ∧ width b t = 4 ∧ width c t = 4) ∨
    (t.ncard = 7 ∧ width b t = 5 ∧ width c t = 5) ∨
    (9 ≤ t.ncard ∧ 6 ≤ width b t ∧ 6 ≤ width c t) := by
  have H := hf.gives (Set.Subset.refl (seen a X))
  have := h.side hf.cycle hn ((rPart_dim _).trans hx) H.right_space
  have := h.third hf.cycle.cycle hn ((cPart_dim _).trans hx) H.left_space
  have := h.dyad hf hn hx
  have := hf.five_width hn hx
  have := hf.factor_rank X
  have := H.c_width;have := H.b_width
  dsimp only;unfold wt at *
  omega

theorem apart_atoms (h : AtCaps I) (hf : Formula a b c) (ha : Apart F₃ X Y)
    (hx : X.rank = 1) (hw : wt a X = 3) (hy : Y.rank = 1) (hu : wt a Y = 3) :
    Disjoint (seen a X) (seen a Y) := by
  refine Set.disjoint_left.mpr fun i hi hj => ?_
  have he := (Near.atom_columns hf hx hw hi).symm.trans (Near.atom_columns hf hy hu hj)
  have hl : F₃ ∙ X ⊔ F₃ ∙ Y ≤ byCols (cPart X) := by
    refine sup_le ((span_singleton_le_iff_mem _ _).mpr (columns _)) ?_
    rw [he]
    exact (span_singleton_le_iff_mem _ _).mpr (columns _)
  have := (h.pencil hf ((cPart_dim X).trans hx) hl ha.dim.ge
    (ha.seen_union ha.dim (mem_sup_left (mem_span_singleton_self X))
      (mem_sup_right (mem_span_singleton_self Y)) a).symm).1
  have := Set.ncard_union_le (seen a X) (seen a Y)
  unfold wt at hw hu;omega

end AtCaps

namespace AtFrame

theorem no_pair_three (h : AtFrame a b c Z₀ i P s u)
    (ha : Apart F₃ X Y) (hx : X.rank = 1) (hw : wt b X = 3)
    (hy : Y.rank = 1) (hu : wt b Y = 3) : False := by
  have hh := h.caps.apart_atoms h.formula.cycle ha hx hw hy hu
  by_cases hi : i ∈ seen b X
  · have := h.missed _ ha.ne (Set.disjoint_left.mp hh hi);omega
  have := h.missed _ ha.1 hi;omega

end AtFrame

structure AtZeroPair (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) : Prop extends AtAxis a b c Z₀ i P s u T where
  dim : finrank F₃ (perp (hull b u)) = 2

namespace AtZeroPair

variable (h : AtZeroPair a b c Z₀ i P s u T)
include h

theorem eight : (active b (perp (hull b u))).ncard ≤ 8 := by
  have := (Set.ncard_mono h.both_sides).trans (Set.ncard_union_le _ _)
  have := h.fewer;have := h.inside;omega

theorem each (hy : Y ∈ perp (hull b u)) (hr : Y.rank = 1) :
    wt b Y = 3 ∨ (wt b Y = 5 ∧ (s \ u).ncard = 5 ∧ readWidth a (byCols P) (s \ u) = 4) := by
  have hw : wt b Y ≤ 8 := (Set.ncard_mono (seen_active b hy)).trans h.eight
  have := h.deficiency Set.sdiff_subset ((seen_active b hy).trans h.both_sides)
  have := h.caps.dyad_width h.formula.cycle h.length hr
  have := h.fewer
  have := h.useful (Set.Subset.refl _)
  have := h.dim
  unfold wt at *
  omega

theorem pair :
    ∃ Y ∈ perp (hull b u), ∃ Z ∈ perp (hull b u), Y.rank = 1 ∧ Z.rank = 1 ∧
      Apart F₃ Y Z ∧ wt b Y = 3 ∧ wt b Z = 5 := by
  obtain ⟨P,Q,hp,hq,hl⟩ := AtCaps.small_square h.formula.cycle h.eight
  obtain ⟨Y,hy,Z,hz,hr,hr',ha⟩ := h.caps.split h.formula.cycle hp hq hl h.dim
    (Set.Subset.refl _) (by have := h.eight;omega)
  have hw := h.each hy hr;have hv := h.each hz hr'
  by_cases hh : wt b Y = 3
  · exact ⟨_,hy,_,hz,hr,hr',ha,hh,(hv.resolve_left (h.no_pair_three ha hr hh hr')).1⟩
  have ht := (hw.resolve_left hh).1
  refine ⟨_,hz,_,hy,hr',hr,ha.symm,?_,ht⟩
  by_contra hn
  have he := h.caps.union_five h.formula.cycle h.length ha hr hr' ht (hv.resolve_left hn).1
  rw [ha.seen_union h.dim hy hz] at he
  have := h.eight
  omega

theorem five : (s \ u).ncard = 5 ∧ readWidth a (byCols P) (s \ u) = 4 := by
  obtain ⟨_,_,_,hz,_,hr,_,_,hw⟩ := h.pair
  exact ((h.each hz hr).resolve_left (by omega)).2

end AtZeroPair

theorem AtAxis.four_zeros (h : AtAxis a b c Z₀ i P s u T) (hz : (s \ u).ncard ≤ 4) :
    finrank F₃ (perp (hull b u)) ≤ 1 := by
  by_contra! hbig
  have hm := h.private_two
  have := (show AtZeroPair a b c Z₀ i P s u T from ⟨h,by omega⟩).five
  omega

section

local notation "K₀" => perp (hull b u)
local notation "F₀" => (s \ u)
local notation "D₀" => sᶜ
local notation "I₀" => (seen b X)
local notation "O₀" => (Sg \ seen b X)
local notation "W₀" => perp (hull c (seen b X))
local notation "E₀" => normal (rPart X)

structure AtQuart (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (g : Set I) (X : M F₃) : Prop
    extends AtGroup a b c Z₀ i P s u T g where
  dim : finrank F₃ (perp (hull b (u \ g))) = 4
  short_rank : X.rank = 1
  on_group : seen b X ⊆ s \ (u \ g)

theorem AtGroup.quart (h : AtGroup a b c Z₀ i P s u T g) (hd : finrank F₃ Bg = 4) :
    ∃ X, AtQuart a b c Z₀ i P s u T g X := by
  obtain ⟨Q,hq,hl⟩ := h.local_line
  have he : Sgᶜ = D₀ ∪ (u \ g) := by grind
  have ho : 1 ≤ finrank F₃ (perp (hull b (Sgᶜ))) := by
    rw [he]
    have := dim_perp_hull b (sᶜ ∪ (u \ g))
    have := width_union b sᶜ (u \ g);have := dim_perp_hull b (u \ g)
    have := width_le b sᶜ;have := h.inside;omega
  obtain ⟨X,hx,hx'⟩ := nonzero_of_dim ho
  have hr := rank_le_rows (hl hx)
  have := rank_nonzero hx'
  refine ⟨X,h,hd,by omega,?_⟩
  exact fun j hj => by_contra fun hn => hj (mem_perp_hull.mp hx _ hn)

namespace AtQuart

variable (h : AtQuart a b c Z₀ i P s u T g X)
include h

theorem here : X ∈ Bg :=
  mem_perp_hull.mpr fun _ hj => by_contra fun he => (h.on_group he).2 hj

theorem outer_seen : I₀ ⊆ s := h.on_group.trans Set.sdiff_subset

theorem low : 5 ≤ wt b X :=
  h.missed _ (by intro he;have := h.short_rank;rw [he,rank_zero] at this;omega)
    (fun hi => h.pin (h.outer_seen hi))

theorem zeros : (F₀).ncard ≤ 5 := h.fewer

theorem scope4 : active b Bg ⊆ D₀ ∪ Sg :=
  (perp_scope _ _).trans (by have := h.sub;grind)

theorem thirteen : (D₀ ∪ Sg).ncard ≤ 13 := by
  have := h.zone
  have := Set.ncard_union_le D₀ Sg
  have := h.inside
  omega

end AtQuart

end

namespace AtQuart

variable (h : AtQuart a b c Z₀ i P s u T g X)
include h

theorem left : leftDirs Bg = ⊤ := by
  apply eq_top_of_finrank_eq
  have hh := Submodule.finrank_le (leftDirs Bg)
  by_contra hn
  rw [dimV] at hn hh
  obtain ⟨Q,hq,hl⟩ := AtCaps.in_plane (show finrank F₃ (leftDirs Bg) ≤ 2 by omega)
  have := (h.caps.block h.formula.cycle hq (left_min.mp hl) h.scope4).2.1 h.dim.ge
  have := h.thirteen;omega

theorem right : rightDirs Bg = ⊤ := by
  apply eq_top_of_finrank_eq
  have hh := Submodule.finrank_le (rightDirs Bg)
  by_contra hn
  rw [dimV] at hn hh
  obtain ⟨Q,hq,hl⟩ := AtCaps.in_plane (show finrank F₃ (rightDirs Bg) ≤ 2 by omega)
  have := (h.caps.block' h.formula.cycle hq (right_min.mp hl) h.scope4).2.1 h.dim.ge
  have := h.thirteen;omega

theorem a_width : 6 ≤ readWidth a (byCols P) Sg := h.middle h.dim.ge

theorem c_large : byCols P ≤ hull c Sg := by
  have hh := h.computes.supported_rect h.plane Sg
  rw [Set.sdiff_sdiff_cancel_left (Set.sdiff_subset.trans h.sub),h.right] at hh
  exact (le_inf le_rfl (fun Y _ => rPart_le.mp le_top)).trans hh

theorem c_width : 7 ≤ width c Sg := by
  have hg : g.ncard > 0 := by
    by_contra! hh
    have := h.zone
    have := h.zeros
    have := read_le a (byCols P) Sg
    have := h.a_width
    omega
  obtain ⟨j,hj⟩ := Set.nonempty_of_ncard_ne_zero hg.ne'
  have ht := finrank_lt_finrank_of_lt (show byCols P < hull c Sg from
    lt_of_le_not_ge h.c_large (fun he =>
      (h.on_zero (h.out hj)).mpr (he (mem_hull c ⟨h.out hj,fun h => h.2 hj⟩)) (h.small hj)))
  rw [h.six] at ht
  exact ht

theorem a_seen : readWidth a (byCols P) (seen b X) + 1 ≤ width a (seen b X) := by
  obtain ⟨p,hp,hp0⟩ := nonzero_of_dim ((cPart_dim _).trans h.short_rank).ge
  obtain ⟨q,hq,hq0⟩ := nonzero_of_dim h.line.ge
  have hl := (h.formula.cycle.gives (Set.Subset.refl (seen b X))).left_space
  have hh : F₃ ∙ dy p q ≤ hull a (seen b X) ⊓ perp (byCols P) := by
    rw [perp_cols];exact (span_singleton_le_iff_mem _ _).mpr ⟨hl (dy_cols hp q),dy_rows hq p⟩
  have ht := finrank_mono hh
  rw [finrank_span_singleton (dy_ne hp0 hq0)] at ht
  have := Splice.read_defect a (byCols P) (seen b X)
  omega

theorem small : (seen b X).ncard ≤ 9 := by
  by_contra! hbig
  have he := Set.eq_of_subset_of_ncard_le h.on_group (h.zone.2.trans hbig)
  have hc := h.formula.cycle.factor_rank X
  have := h.a_seen
  unfold wt at hc
  rw [he] at hc this
  have := h.zone.2;have := h.short_rank;have := h.c_width;have := h.a_width
  omega

theorem choices :
    ((seen b X).ncard = 5 ∧ width c (seen b X) = 4 ∧ width a (seen b X) = 4 ∧ (Sg \ seen b X).ncard ≤ 5) ∨
    ((seen b X).ncard = 7 ∧ width c (seen b X) = 5 ∧ width a (seen b X) = 5 ∧ (Sg \ seen b X).ncard ≤ 3) ∨
    ((seen b X).ncard = 9 ∧ width c (seen b X) = 6 ∧ width a (seen b X) = 6 ∧ (Sg \ seen b X).ncard ≤ 1) := by
  have := h.caps.dyad_width h.formula.cycle h.length h.short_rank
  have := h.formula.cycle.factor_rank X
  have := h.short_rank
  have := h.low
  have := h.small
  have := h.zone
  have := Set.ncard_sdiff_add_ncard_of_subset h.on_group
  unfold wt at *
  omega

theorem killed : X * Z₀ = 0 :=
  h.formula.cycle.product_disjoint h.outer_seen h.seen_eq.le

theorem base : Z₀ ∈ (perp (hull c (seen b X))) :=
  mem_perp_hull.mpr fun _ hj => by_contra fun hh => h.seen_eq.le hh (h.outer_seen hj)

theorem line_x : finrank F₃ (rPart X) = 1 := (rPart_dim _).trans h.short_rank

theorem c_seen : byRows (rPart X) ≤ hull c (seen b X) :=
  (h.formula.cycle.gives (Set.Subset.refl (seen b X))).right_space

theorem plane_x : finrank F₃ (normal (rPart X)) = 2 := plane_normal h.line_x

theorem w_sub : (perp (hull c (seen b X))) ≤ byCols (normal (rPart X)) := by rw [← perp_rows];exact perp_anti h.c_seen

theorem w_dim : finrank F₃ (perp (hull c (seen b X))) + width c (seen b X) = 9 := by have := h.choices;rw [add_comm];exact dim_perp_hull _ _

theorem killed_zone : active c (rectangle (normal (rPart X)) (normal P)) ⊆ Sgᶜ := by
  obtain ⟨A,hA,hA0,he,_⟩ := h.covered
  have ha : Apart F₃ A Z₀ :=
    ⟨hA0,fun hy => h.away ((span_singleton_le_iff_mem _ _).mpr hA hy)⟩
  have hz : Z₀ ∈ byRows (normal P) := by rw [h.normal_eq];exact row_space _
  have hh : active c (F₃ ∙ A ⊔ F₃ ∙ Z₀) ⊆ Sgᶜ := by
    refine (active_join c _ _).trans ?_
    rw [active_line,active_line,h.seen_eq]
    rw [mask_seen] at he
    grind
  have hl : F₃ ∙ A ⊔ F₃ ∙ Z₀ ≤ byCols (normal (rPart X)) := fun _ hY =>
    at_zero_cols (h.formula.cycle.product_disjoint h.on_group ((seen_active _ hY).trans hh))
  have hs : F₃ ∙ A ⊔ F₃ ∙ Z₀ ≤ rectangle (normal (rPart X)) (normal P) := le_inf hl (sup_le ((span_singleton_le_iff_mem _ _).mpr (h.pencil hA))
    ((span_singleton_le_iff_mem _ _).mpr hz))
  rw [← Submodule.eq_of_le_of_finrank_eq hs (by rw [ha.dim,rect_dim h.plane_x,h.line])]
  exact hh

theorem span_x : Bg ⊓ perp (hull b sᶜ) = F₃ ∙ X := by
  have hh : Bg ⊓ perp (hull b sᶜ) ≤ perp (hull b Sgᶜ) := by
    rintro Y ⟨hy,hz⟩
    refine mem_perp_hull.mpr fun k hk => ?_
    by_cases he : k ∈ s
    · exact mem_perp_hull.mp hy _ (by_contra fun hn => hk ⟨he,hn⟩)
    exact mem_perp_hull.mp hz _ he
  apply Eq.symm; apply Submodule.eq_of_le_of_finrank_le
  · apply (span_singleton_le_iff_mem _ _).mpr
    exact ⟨h.here,mem_perp_hull.mpr fun k hk => by_contra fun hn => hk (h.outer_seen hn)⟩
  rw [finrank_span_singleton (show X ≠ 0 from by intro he;have := h.short_rank;rw [he,rank_zero] at this;omega)]
  exact (finrank_mono hh).trans (h.no_pair h.dim.ge)

theorem read_all : (Bg).map (words b sᶜ) = ⊤ := by
  have hh := read_sum b Bg sᶜ
  rw [h.span_x,finrank_span_singleton (show X ≠ 0 from by
    intro he;have := h.short_rank;rw [he,rank_zero] at this;omega),h.dim] at hh
  apply eq_top_of_finrank_eq
  rw [finrank_pi,Set.fintypeCard_eq_ncard,h.inside]
  unfold readWidth at hh
  omega

end AtQuart

structure AtPort (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (g : Set I) (X : M F₃) (j : I) (Y : M F₃) : Prop
    extends AtQuart a b c Z₀ i P s u T g X where
  inside_j : j ∈ sᶜ
  local_y : Y ∈ (perp (hull b (u \ g)))
  single : seen b Y ∩ sᶜ = {j}
  answer : Y * Z₀ = a j

theorem AtQuart.port (h : AtQuart a b c Z₀ i P s u T g X) (hj : j ∈ sᶜ) :
    ∃ Y, AtPort a b c Z₀ i P s u T g X j Y := by
  have hn : trace (c j * Z₀) ≠ 0 := h.seen_eq.ge hj
  let w : ↥sᶜ → F₃ := fun k => if k.val = j then (trace (c j * Z₀))⁻¹ else 0
  obtain ⟨Y,hy,hw⟩ : w ∈ (Bg).map (words b sᶜ) := by rw [h.read_all];trivial
  have hr (k : I) (hk : k ∈ sᶜ) : trace (b k * Y) =
      if k = j then (trace (c j * Z₀))⁻¹ else 0 := congrFun hw ⟨_,hk⟩
  have hz : seen b Y ∩ sᶜ = {j} := by
    refine Set.Subset.antisymm (fun k hk => ?_) (Set.singleton_subset_iff.mpr ⟨?_,hj⟩)
    · exact by_contra fun he => hk.1 ((hr _ hk.2).trans (ite_eq_right he))
    exact show trace (b j * Y) ≠ 0 by rw [hr j hj,ite_eq_left rfl];exact inv_ne_zero hn
  refine ⟨_,h,hj,hy,hz,?_⟩
  rw [h.formula.cycle.output,Finset.sum_eq_single j,hr _ hj,ite_eq_left rfl,inv_mul_cancel₀ hn,one_smul]
  · intro k _ hne
    by_cases hc : k ∈ sᶜ
    · rw [hr _ hc,ite_eq_right hne,zero_mul,zero_smul]
    have ht : trace (c k * Z₀) = 0 := by_contra fun hh => hc (h.seen_eq.le hh)
    rw [ht,mul_zero,zero_smul]
  simp

namespace AtPort

variable (h : AtPort a b c Z₀ i P s u T g X j Y)
include h

omit h [Fintype I] in
theorem ker_eq (Y : M F₃) : Y.mulVecLin.ker = normal (rPart Y) := by
  ext p
  constructor
  · intro hp
    have hh : Y * dy p (Pi.single 0 1) = 0 := by
      rw [dy,mul_vecMulVec,show Y *ᵥ p = 0 from hp,zero_vecMulVec]
    exact (dy_cols_iff (by simp : (Pi.single 0 (1 : F₃) : V F₃) ≠ 0)).mp (at_zero_cols hh)
  intro hp
  exact funext fun i => (dotProduct_comm _ _).trans (hp _ (mem_rows.mp (row_space Y) i))

theorem atom_line : finrank F₃ (cPart (a j)) = 1 := by
  have := rank_nonzero (h.formula.live22 h.length j)
  have := rank_mul_le_right Y Z₀
  rw [h.answer,h.rank] at this
  rw [cPart_dim];omega

theorem maps : (normal (rPart X)).map Y.mulVecLin ≤ cPart (a j) := by
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨q,hq,hq0⟩ := nonzero_of_dim h.line.ge
  have hz : dy p q ∈ rectangle (normal (rPart X)) (normal P) := ⟨dy_cols hp _,dy_rows hq _⟩
  have hs : seen b Y ∩ Sgᶜ ⊆ {j} := by
    have := (seen_active b h.local_y).trans h.scope4;have := h.single;grind
  have hm := hull_mono a hs (h.formula.cycle.inter_product (Set.Subset.refl _)
    ((seen_active _ hz).trans h.killed_zone))
  have hl : hull a {j} ≤ byCols (cPart (a j)) :=
    hull_le.mpr (by rintro _ rfl;exact columns _)
  have ht := hl hm
  rw [dy,mul_vecMulVec] at ht
  exact (dy_cols_iff hq0).mp ht

theorem coaxis : finrank F₃ ((normal (rPart X)) ⊓ normal (rPart Y) : Lines F₃) = 1 := by
  have hh := dim_map Y.mulVecLin (normal (rPart X))
  rw [ker_eq,h.plane_x] at hh
  have := (finrank_mono h.maps).trans h.atom_line.le
  have ht : (normal (rPart X)) ⊓ normal (rPart Y) < (normal (rPart X)) := by
    refine lt_of_le_not_ge inf_le_left fun he => h.formula.live22 h.length j ?_
    rw [← h.answer]
    exact perp_cols_mul (by rw [perp_cols,normal_normal];exact row_space _)
      (cols_sub (he.trans inf_le_right) (h.w_sub h.base))
  have hn := finrank_lt_finrank_of_lt ht
  rw [h.plane_x] at hn
  apply le_antisymm (Nat.le_of_lt_succ hn)
  exact Nat.le_of_add_le_add_left (hh.symm.le.trans (Nat.add_le_add_right this _))

def coreLine (X Y : M F₃) : Lines F₃ := (normal (rPart X)) ⊓ normal (rPart Y)

def send (W : Family F₃) (Y : M F₃) : Family F₃ := W.map (LinearMap.mulLeft F₃ Y)

def rate (W : Family F₃) (Y : M F₃) : ℕ := finrank F₃ (send W Y) - 1

theorem line_dim : finrank F₃ (coreLine X Y) = 1 := h.coaxis

theorem got : a j ∈ send (perp (hull c (seen b X))) Y := ⟨_,h.base,h.answer⟩

theorem span : send (perp (hull c (seen b X))) Y ≤ byCols (cPart (a j)) := by
  rintro _ ⟨Z,hz,rfl⟩
  apply cPart_le.mp
  rintro _ ⟨p,rfl⟩
  rw [LinearMap.mulLeft_apply,mulVecLin_apply,← mulVec_mulVec]
  exact h.maps ⟨_,column_value (h.w_sub hz) p,rfl⟩

theorem quota : finrank F₃ (send (perp (hull c (seen b X))) Y) = 1 + rate (perp (hull c (seen b X))) Y ∧ rate (perp (hull c (seen b X))) Y ≤ 2 := by
  have he := finrank_mono ((span_singleton_le_iff_mem _ _).mpr h.got)
  rw [finrank_span_singleton (h.formula.live22 h.length _)] at he
  have ht := finrank_mono h.span
  rw [cols_dim,h.atom_line] at ht
  unfold rate;omega

theorem remaining : send (perp (hull c (seen b X))) Y ≤ hull a (sᶜ ∪ (Sg \ seen b X)) := by
  rintro _ ⟨Z,hz,rfl⟩
  have hs : seen c Z ⊆ (seen b X)ᶜ := fun _ h hh => h (mem_perp_hull.mp hz _ hh)
  exact hull_mono _ (show (sᶜ ∪ Sg) ∩ (seen b X)ᶜ ⊆ sᶜ ∪ (Sg \ seen b X) by grind)
    (h.formula.cycle.inter_product ((seen_active b h.local_y).trans h.scope4) hs)

theorem loss : rate (perp (hull c (seen b X))) Y + 1 + finrank F₃ ((perp (hull c (seen b X))) ⊓ byCols (coreLine X Y) : Family F₃)
    = finrank F₃ (perp (hull c (seen b X))) := by
  have he : (perp (hull c (seen b X))) ⊓ byCols (coreLine X Y) = (perp (hull c (seen b X))) ⊓ (LinearMap.mulLeft F₃ Y).ker := by
    refine le_antisymm ?_ ?_
    · rintro Z ⟨hz,hz'⟩
      exact ⟨hz,perp_cols_mul (by rw [perp_cols,normal_normal];exact row_space _)
        (cols_sub (show coreLine X Y ≤ normal (rPart Y) from inf_le_right) hz')⟩
    rintro Z ⟨hz,hz'⟩
    exact ⟨hz,cPart_le.mp (le_inf (cPart_le.mpr (h.w_sub hz)) (cPart_le.mpr (at_zero_cols
      (show Y * Z = 0 from hz'))))⟩
  rw [he,add_comm _ 1,← h.quota.1]
  exact dim_map _ _

omit h [Fintype I] in
theorem line_disjoint (hp : finrank F₃ P = 1) (hq : finrank F₃ Q = 1) (hne : P ≠ Q) :
    Disjoint (byCols P) (byCols Q) := by
  exact apart_columns (apart_lines hp hq hne)

theorem same (h' : AtPort a b c Z₀ i P s u T g X k Z)
    (he : coreLine X Y = coreLine X Z) : rate (perp (hull c (seen b X))) Y = rate (perp (hull c (seen b X))) Z := by
  have hh := h.loss
  rw [he] at hh
  have := h'.loss
  omega

theorem different (h' : AtPort a b c Z₀ i P s u T g X k Z)
    (hne : coreLine X Y ≠ coreLine X Z) :
    finrank F₃ (perp (hull c (seen b X))) ≤ rate (perp (hull c (seen b X))) Y + rate (perp (hull c (seen b X))) Z + 2 := by
  let V := (perp (hull c (seen b X))) ⊓ byCols (coreLine X Y)
  let U := (perp (hull c (seen b X))) ⊓ byCols (coreLine X Z)
  have he : Disjoint V U :=
    (line_disjoint h.line_dim h'.line_dim hne).mono inf_le_right inf_le_right
  have hh := finrank_sup_add_finrank_inf_eq V U
  rw [he.eq_bot,finrank_bot] at hh
  have := finrank_mono (show V ⊔ U ≤ (perp (hull c (seen b X))) from sup_le inf_le_left inf_le_left)
  have := h.loss;have := h'.loss
  unfold U V at *;omega

theorem physical (he : rate (perp (hull c (seen b X))) Y + 4 ≤ finrank F₃ (perp (hull c (seen b X)))) :
    hull c (seen b X) ≤ byRows (normal (coreLine X Y)) := by
  have ht : byCols (coreLine X Y) ≤ (perp (hull c (seen b X))) := by
    refine le_trans (eq_of_le_of_finrank_le (show (perp (hull c (seen b X))) ⊓ byCols (coreLine X Y) ≤
      byCols (coreLine X Y) from inf_le_right) ?_).ge inf_le_left
    rw [cols_dim,h.line_dim];have := h.loss;omega
  rw [← perp_cols]
  simpa only [perp_perp] using perp_anti ht

end AtPort

end

end Lemmata.MatmulRank23.Ternary
