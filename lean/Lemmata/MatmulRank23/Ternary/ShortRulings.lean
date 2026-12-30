module

public import Lemmata.MatmulRank23.Ternary.BlockNineteen
public import Lemmata.MatmulRank23.Ternary.PhysicalPlanes

/-!
# The 12-position ruling and the bound of 21 terms
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

section

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {X Y Z : M K}
    {S T L : Family K} {P Q : Lines K} {p q r : V K}
    {s t u : Set I} {i j : I}
variable {a b c : I → M F₃} {P Q : Lines F₃} {X Y Z : M F₃} {S T : Family F₃}
variable {D E G H v w : Set I} {x y z p q r : V F₃} {L R : Lines F₃} {k l : I}

/-- If a block used just 18 positions, the analysis of its two relations
would give five independent tests supported on single column lines.
The cases of five and six remaining positions both lead to contradictions. -/
theorem Formula.block_nineteen (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank F₃ P = 2) (ha : active a (byCols P) ⊆ s) : 19 ≤ s.ncard := by
  have he := h.block_support hn hp (Set.Subset.refl _)
  have := Set.ncard_mono ha
  by_contra! hsmall
  exact (Splice.always_five (show Side.Frame a b c P (active a (byCols P)) from
    ⟨h,hn,hp,rfl,by omega⟩)).impossible

namespace Residual

/-- At most three labels can have rows in one fixed line. The complementary
block already requires nineteen of the at most twenty-two positions. -/
theorem row_cap (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank F₃ P = 1) (hs : hull a s ≤ byRows P) : s.ncard ≤ 3 := by
    have hu : active a (byCols (normal P)) ⊆ sᶜ := by
      rw [← perp_rows]
      exact (active_mono _ (perp_anti hs)).trans (perp_scope _ _)
    have := h.block_nineteen hn (plane_normal hp) hu
    have := ncard_parts s
    omega

theorem col_cap (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank F₃ P = 1) (hs : hull a s ≤ byCols P) : s.ncard ≤ 3 := by
  apply row_cap h.flip hn hp
  exact hull_le.mpr fun i hi => (mem_rows.mpr (mem_cols.mp (hs (mem_hull _ hi))))

theorem dyad (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hx : X.rank = 1) :
    wt a X = 3 ∨ (5 ≤ wt a X ∧ 4 ≤ width b (seen a X) ∧ 4 ≤ width c (seen a X)) := by
  have := h.factor_rank X
  have := h.weight X
  by_cases hw : wt a X = 3
  · exact Or.inl hw
  have hh := h.gives (Set.Subset.refl (seen a X))
  have hb : 4 ≤ width b (seen a X) := by
    by_contra! hsmall
    have := row_cap h.cycle hn ((rPart_dim _).trans hx)
      (Submodule.eq_of_le_of_finrank_le hh.right_space (by
        rw [rows_dim,rPart_dim,hx];exact Nat.le_of_lt_succ hsmall)).ge
    unfold wt at *;omega
  have hc : 4 ≤ width c (seen a X) := by
    by_contra! hsmall
    have := col_cap h.cycle.cycle hn ((cPart_dim _).trans hx)
      (Submodule.eq_of_le_of_finrank_le hh.left_space (by
        rw [cols_dim,cPart_dim,hx];exact Nat.le_of_lt_succ hsmall)).ge
    unfold wt at *;omega
  exact Or.inr ⟨by omega,hb,hc⟩

end Residual

namespace Border

abbrev live (c : I → M F₃) (P : Lines F₃) (s : Set I) :=
  s ∩ active c (perp (byCols P))

abbrev part (a : I → M F₃) (P : Lines F₃) (i : I) := cell a (byCols P) i

theorem many_nine (h : Border a b c s P) :
    9 ≤ (live c P s).ncard := by
  let t := live c P s
  have hl : hull c (s \ t) ≤ byCols P := by
    refine hull_le.mpr fun i hi => ?_
    have he := inactive.mp (show i ∉ active c (perp (byCols P)) from fun hg => hi.2 ⟨hi.1,hg⟩)
    rwa [perp_perp] at he
  have := Residual.col_cap h.formula.cycle.cycle h.count h.line hl
  have := Set.ncard_sdiff_add_ncard_of_subset (show t ⊆ s from Set.inter_subset_left)
  have := h.size
  change 9 ≤ t.ncard;omega

theorem cap_four (h : Border a b c s P) (hi : i ∈ s) :
    (part a P i).ncard ≤ 4 := by
  have he : 2 ≤ finrank F₃ (cut a (byCols P) i) := by
    have := dim_cut a (byCols P) (h.scope.ge hi)
    rw [cols_dim,h.line] at this
    unfold cut;omega
  have hh := h.formula.panel_pencil_cols h.count h.line cut_le he (.refl _)
  have hs : active a (cut a (byCols P) i) ⊆ active a (byCols P) := active_mono _ cut_le
  have := Set.ncard_sdiff_add_ncard_of_subset hs
  have h₀ : (active a (byCols P)).ncard = 12 := by rw [h.scope,h.size]
  unfold part cell;omega

theorem lower (h : Border a b c s P) (hi : i ∈ live c P s) :
    3 ≤ (part a P i).ncard := by
  have hl : LeastSupport a (byCols P) := by
    intro a' b' c' h'
    rw [h.scope,h.size]
    exact h'.ruling_support h.count h.line (.refl _)
  have hh : 1 ≤ readWidth c (perp (byCols P)) (part a P i) :=
    Nat.pos_of_ne_zero fun hn => (read_zero _ _ _).mp hn (in_cell (h.scope.ge hi.1)) hi.2
  exact (Nat.add_le_add (le_refl 2) hh).trans (hl.cell_bound h.formula (cols_sends le_rfl)
    h.scope (by rw [h.width_b,h.excess,h.size]) (h.scope.ge hi.1) hh)

theorem three_parts (h : Border a b c s P) :
    ∃ i ∈ live c P s, ∃ j ∈ live c P s, ∃ k ∈ live c P s,
      j ∉ part a P i ∧ k ∉ part a P i ∧ k ∉ part a P j := by
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero
    (show (live c P s).ncard ≠ 0 by have := h.many_nine;omega)
  obtain ⟨j,hj,hij⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (show (part a P i).ncard < (live c P s).ncard by
      have := h.cap_four hi.1;have := h.many_nine;omega)
  obtain ⟨k,hk,hk'⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (show (part a P i ∪ part a P j).ncard < (live c P s).ncard by
      have := h.cap_four hi.1;have := h.cap_four hj.1;have := h.many_nine
      have := Set.ncard_union_le (part a P i) (part a P j);omega)
  exact ⟨i,hi,j,hj,k,hk,hij,fun h => hk' (.inl h),fun h => hk' (.inr h)⟩

theorem two_large (h : Border a b c s P)
    (hi : i ∈ live c P s) (_hj : j ∈ live c P s) (hk : k ∈ live c P s)
    (hij : j ∉ part a P i) (hik : k ∉ part a P i) (hjk : k ∉ part a P j)
    (hi' : 4 ≤ (part a P i).ncard) (hj' : 4 ≤ (part a P j).ncard) : False := by
  have hd : finrank F₃ (byCols P) = 3 := by rw [cols_dim,h.line]
  obtain ⟨X,hX,hx,hxi,hxj⟩ := pair_hidden a _ hd
    (show i ≠ j from fun he => hij (he ▸ in_cell (h.scope.ge hi.1)))
  have he : part a P i ∪ part a P j ⊆ s \ seen a X := by
    rw [← h.scope];exact Set.union_subset (avoids_cell hX hxi) (avoids_cell hX hxj)
  have ht := Set.ncard_mono he
  rw [Set.ncard_union_eq (distinct_cells hij)] at ht
  have hs := Set.ncard_sdiff_add_ncard_of_subset ((seen_active a hX).trans h.scope.le)
  have h₀ := h.size
  have hr := pure_cols h.line le_rfl _ hX hx
  have hw : wt a X = 3 := by
    have := Residual.dyad h.formula h.count hr
    unfold wt part at *;omega
  have hkx : k ∉ seen a X := by
    intro hn
    have hc := (h.formula.left_at_min (X := X) (by rw [hr,hw])).le (mem_hull c hn)
    rw [Submodule.eq_of_le_of_finrank_eq (cPart_le.mpr hX)
      ((cPart_dim _).trans (hr.trans h.line.symm))] at hc
    exact inactive.mpr (by rw [perp_perp];exact hc) hk.2
  have hu : part a P k ⊆ s \ seen a X := by rw [← h.scope];exact avoids_cell hX hkx
  have hm := Set.ncard_mono (Set.union_subset he hu)
  rw [Set.ncard_union_eq (Disjoint.union_left (distinct_cells hik) (distinct_cells hjk)),
    Set.ncard_union_eq (distinct_cells hij)] at hm
  have := h.lower hk
  unfold wt part at *;omega

end Border

theorem Border.no_pair_local (h : Border a b c s P)
    (hQ : finrank F₃ Q = 2) (hb : hull b sᶜ ≤ byCols Q)
    (hl : perp (hull c s) ≤ byCols Q) : False := by
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := h.three_parts
  have h₁ := h.one_low hQ hb hl hi hj hij
  have h₂ := h.one_low hQ hb hl hi hk hik
  have h₃ := h.one_low hQ hb hl hj hk hjk
  have h₄ := h.two_large hi hj hk hij hik hjk
  have hki : i ∉ part a P k := fun he => hik ((cell_eq he).le (in_cell (h.scope.ge hk.1)))
  have hkj : j ∉ part a P k := fun he => hjk ((cell_eq he).le (in_cell (h.scope.ge hk.1)))
  have hji : i ∉ part a P j := fun he => hij ((cell_eq he).le (in_cell (h.scope.ge hj.1)))
  have h₅ := h.two_large hi hk hj hik hij hkj
  have h₆ := h.two_large hj hk hi hjk hji hki
  by_cases hi₃ : (part a P i).ncard ≤ 3
  · exact h₆ (by_contra fun hn => h₁ hi₃ (by unfold part at *;omega))
      (by_contra fun hn => h₂ hi₃ (by unfold part at *;omega))
  by_cases hj₃ : (part a P j).ncard ≤ 3
  · exact h₅ (by omega) (by_contra fun hn => h₃ hj₃ (by unfold part at *;omega))
  exact h₄ (by omega) (by omega)

/-- Split the three supported directions according to their joint column span. -/
theorem Border.split_block (h : Border a b c s P) : WideBlock a b c sᶜ (normal P) (perp (hull c s)) ∨
    ∃ Q, NarrowBlock c a b sᶜ Q (normal P) (perp (hull c s)) := by
  by_cases hw : finrank F₃ (leftDirs (perp (hull c s))) = 3
  · exact Or.inl ⟨h.formula,h.count,h.plane,h.inside,h.triple,hw,perp_scope _ _,h.sizes⟩
  let Q := leftDirs (perp (hull c s))
  have hq : perp (hull c s) ≤ byCols Q := left_min.mp le_rfl
  have ht := le_inf hq h.row_block
  have hd : 3 ≤ 2 * finrank F₃ Q := by
    have hu : turn (perp (hull c s)) ≤ rectangle (normal P) Q :=
      le_inf (flip_subset h.row_block) (by rw [← turn_cols];exact flip_subset hq)
    have hh := (finrank_mono hu).trans (rect_upper h.plane Q)
    rwa [turn_dim,h.triple] at hh
  have hQ : finrank F₃ Q = 2 := by
    have he := h.interior.left_dim
    have := width_le_dim b sᶜ
    unfold Q at *
    omega
  have hm := square_hyperplane_lb I hQ h.plane (le_inf hq h.row_block) h.triple
  have hv := hm.output h.interior (cols_sends hq)
  rw [cols_dim,hQ] at hv
  have hp : byCols Q ≤ hull b sᶜ := h.interior.left_dirs
  have he : byCols Q < hull b sᶜ :=
    lt_of_le_not_ge hp (fun hh => h.no_pair_local hQ hh hq)
  have hi := finrank_lt_finrank_of_lt he
  rw [cols_dim,hQ] at hi
  change 3 * 2 < width b sᶜ at hi
  have := h.sizes
  exact Or.inr ⟨Q,h.formula.cycle.cycle,h.count,h.plane,hQ,ht,h.triple,
    perp_scope _ _,by omega,by omega⟩

theorem Border.local_narrow (h : Border a b c s P)
    (hc : ∀ X ∈ perp (hull c s), X.rank = 1 → 5 ≤ wt c X) :
    ∃ Q, NarrowBlock c a b sᶜ Q (normal P) (perp (hull c s)) := by
  refine h.split_block.resolve_left fun hw => ?_
  obtain ⟨Z,hZ,hz,hw⟩ := hw.light
  have := hc Z hZ hz
  omega

/-- A weight-three dyad would put three terms in one ruling, leaving
at most eighteen terms for the complementary block. -/
theorem Formula.no_three_short (h : Formula a b c) (hn : Fintype.card I ≤ 21) :
    ¬ Attains a 3 := by
  rintro ⟨X,hx,hw⟩
  have hr := h.right_at_min (X := X) (by rw [hw,hx])
  have := h.cycle.block_nineteen (by omega) (plane_normal ((rPart_dim X).trans hx))
    (s := (seen a X)ᶜ) (by rw [← perp_rows,← hr];exact perp_scope _ _)
  have := ncard_parts (seen a X)
  unfold wt at hw
  omega

/-- At most 21 terms leave only nine outside a ruling of length twelve.
Without any weight-three dyad the opposite tests require ten. -/
theorem Formula.ruling_support13 (h : Formula a b c) (hn : Fintype.card I ≤ 21)
    (hp : finrank F₃ P = 1) (ha : active a (byCols P) ⊆ s) : 13 ≤ s.ncard := by
  by_contra! hsmall
  let t := active a (byCols P)
  have he : Fintype.card I ≤ 22 := by omega
  have H : Border a b c t P :=
    ⟨⟨h,hp,rfl⟩,he,le_antisymm ((Set.ncard_mono ha).trans (by omega))
      (h.ruling_support he hp (Set.Subset.refl _))⟩
  obtain ⟨Q,hQ⟩ := H.local_narrow (fun X _ hx =>
    ((Residual.dyad h.cycle.cycle he hx).resolve_left
      (fun hw => h.cycle.cycle.no_three_short hn ⟨X,hx,hw⟩)).1)
  have := H.size
  have := hQ.size
  have := ncard_parts t
  omega

theorem Formula.ruling_support13' (h : Formula a b c) (hn : Fintype.card I ≤ 21)
    (hp : finrank F₃ P = 1) (ha : active a (byRows P) ⊆ s) : 13 ≤ s.ncard := by
  apply h.flip.ruling_support13 hn hp
  rwa [← turn_rows,flip_active]

theorem Formula.physical13 (h : Formula a b c) (hn : Fintype.card I ≤ 21)
    (hp : finrank F₃ P = 2) (ha : hull a s ≤ byCols P) : 13 ≤ sᶜ.ncard := by
  apply h.ruling_support13' hn (normal_line hp)
  rw [← perp_cols]
  exact (active_mono _ (perp_anti ha)).trans (perp_scope _ _)

theorem Formula.physical13' (h : Formula a b c) (hn : Fintype.card I ≤ 21)
    (hp : finrank F₃ P = 2) (ha : hull a s ≤ byRows P) : 13 ≤ sᶜ.ncard := by
  apply h.ruling_support13 hn (normal_line hp)
  rw [← perp_rows]
  exact (active_mono _ (perp_anti ha)).trans (perp_scope _ _)

theorem Formula.square_hyperplane_support (h : Formula a b c) (hn : Fintype.card I ≤ 21)
    (hp : finrank F₃ P = 2) (hq : finrank F₃ Q = 2) (hl : S ≤ rectangle P Q)
    (hd : finrank F₃ S = 3) (ha : active a S ⊆ s) : 11 ≤ s.ncard := by
  let t := active a S
  have hc := h.computes (Set.Subset.refl t)
  have he := square_hyperplane_lb I hp hq hl hd
  have ht := he hc
  have hh := he.joint hc (.refl _) (hl.trans inf_le_left) (hl.trans inf_le_right)
  have hr : rightDirs S ≤ Q := right_min.mpr (hl.trans inf_le_right)
  have hv : leftDirs S ≤ P := left_min.mpr (hl.trans inf_le_left)
  have h₁ : 2 ≤ finrank F₃ (rightDirs S) := by
    have := rect_bound hp (hl.trans inf_le_left)
    omega
  have h₂ : 2 ≤ finrank F₃ (leftDirs S) := by
    have h' : turn S ≤ rectangle Q (leftDirs S) := le_inf (flip_subset (hl.trans inf_le_right))
      (by rw [← turn_cols];exact flip_subset (left_min.mp le_rfl))
    have hu := (finrank_mono h').trans (rect_upper hq _)
    rw [turn_dim,hd] at hu
    change 3 ≤ 2 * finrank F₃ (leftDirs S) at hu
    omega
  have hb : byRows Q ≤ hull b t := by
    rw [← Submodule.eq_of_le_of_finrank_le hr (hq.le.trans h₁)]
    exact hc.right_dirs
  have hw : byCols P ≤ hull c t := by
    rw [← Submodule.eq_of_le_of_finrank_le hv (hp.le.trans h₂)]
    exact hc.left_dirs
  have := ncard_parts t
  have hd₁ : 7 ≤ width b t := by
    by_contra! hsmall
    have heq := (Submodule.eq_of_le_of_finrank_le hb (by rw [rows_dim,hq];exact Nat.le_of_lt_succ hsmall)).ge
    have := h.cycle.physical13' hn hq heq
    omega
  have hd₂ : 7 ≤ width c t := by
    by_contra! hsmall
    have heq := (Submodule.eq_of_le_of_finrank_le hw (by rw [cols_dim,hp];exact Nat.le_of_lt_succ hsmall)).ge
    have := h.cycle.cycle.physical13 hn hp heq
    omega
  have hts : t.ncard ≤ s.ncard := Set.ncard_mono ha
  omega

theorem Formula.three_support10 (h : Formula a b c) (hn : Fintype.card I ≤ 21)
    (hp : finrank F₃ P = 2) (hl : S ≤ byCols P) (hd : 3 ≤ finrank F₃ S)
    (ha : active a S ⊆ s) : 10 ≤ s.ncard := by
  have hc := h.computes ha
  have he := three_lb I hp hl hd
  have ht := he hc
  by_contra! hsmall
  have hh := he.output hc (cols_sends hl)
  let L := leftDirs S
  have hv : S ≤ byCols L := left_min.mp le_rfl
  have hL : finrank F₃ L ≤ 2 := by
    have he : L ≤ P := left_min.mpr hl
    exact (finrank_mono he).trans hp.le
  have hm := finrank_mono hv
  rw [cols_dim] at hm
  change finrank F₃ S ≤ 3 * finrank F₃ L at hm
  by_cases hu : finrank F₃ L = 1
  · have hs := Submodule.eq_of_le_of_finrank_le hv (by rw [cols_dim,hu]; exact hd)
    have := h.ruling_support13 hn hu (hs ▸ ha)
    omega
  have hL' : finrank F₃ L = 2 := by omega
  rw [cols_dim,hp] at hh
  have hv' : byCols L ≤ hull c s := hc.left_dirs
  have heq := (Submodule.eq_of_le_of_finrank_le hv' (by
    rw [cols_dim,hL'];change width c s ≤ 6;omega)).ge
  have := h.cycle.cycle.physical13 hn hL' heq
  have := ncard_parts s
  omega

theorem Formula.three_support10' (h : Formula a b c) (hn : Fintype.card I ≤ 21)
    (hp : finrank F₃ P = 2) (hl : S ≤ byRows P) (hd : 3 ≤ finrank F₃ S)
    (ha : active a S ⊆ s) : 10 ≤ s.ncard := by
  apply h.flip.three_support10 hn hp (S := turn S)
  · exact flip_subset hl
  · rwa [turn_dim]
  rwa [flip_active]

theorem Formula.four_support13 (h : Formula a b c) (hn : Fintype.card I ≤ 21)
    (hp : finrank F₃ P = 2) (hl : S ≤ byCols P) (hd : 4 ≤ finrank F₃ S)
    (ha : active a S ⊆ s) : 13 ≤ s.ncard := by
  by_cases hr : finrank F₃ (rightDirs S) = 3
  · have hc := h.computes ha
    have he := wide_four_lb I hp hl hd hr
    have ht := he hc
    have hh := he.output hc (cols_sends hl)
    rw [cols_dim,hp] at hh
    by_contra! hsmall
    have hu := hc.has_plane hp hl hd
    have heq := Submodule.eq_of_le_of_finrank_le hu (by
      rw [cols_dim,hp];change width c s ≤ 6;omega)
    have := h.cycle.cycle.physical13 hn hp heq.ge
    have := ncard_parts s
    omega
  have he := rect_bound hp hl
  have ht := (rightDirs S).finrank_le
  rw [dimV] at ht
  have hQ : finrank F₃ (rightDirs S) = 2 := by omega
  exact h.square_support (by omega) hp hQ ((rect_full hp hl (by omega) hQ).symm ▸ ha)

theorem Formula.four_support13' (h : Formula a b c) (hn : Fintype.card I ≤ 21)
    (hp : finrank F₃ P = 2) (hl : S ≤ byRows P) (hd : 4 ≤ finrank F₃ S)
    (ha : active a S ⊆ s) : 13 ≤ s.ncard := by
  apply h.flip.four_support13 hn hp (S := turn S)
  · exact flip_subset hl
  · rwa [turn_dim]
  rwa [flip_active]

/-- An eight-position pencil, with the complementary indices named s. -/
structure Eight (a b c : I → M F₃) [Fintype I] (s : Set I) (p : V F₃) (Q : Lines F₃) : Prop where
  formula : Formula a b c
  count : Fintype.card I ≤ 21
  nonzero : p ≠ 0
  line : finrank F₃ Q = 1
  size : sᶜ.ncard = 8
  scope : active c (rectangle Q (normal (F₃ ∙ p))) = sᶜ

namespace Eight

theorem plane (h : Eight a b c s p Q) : finrank F₃ (normal (F₃ ∙ p)) = 2 :=
  plane_normal (finrank_span_singleton h.nonzero)

theorem pencil_dim (h : Eight a b c s p Q) :
    finrank F₃ (rectangle Q (normal (F₃ ∙ p))) = 2 := pencil_dim_rows h.line h.plane

theorem interior (h : Eight a b c s p Q) :
    Computes c a b sᶜ (rectangle Q (normal (F₃ ∙ p))) := h.formula.cycle.cycle.computes h.scope.le

theorem inside_left (h : Eight a b c s p Q) : byCols Q ≤ hull b sᶜ := by
  obtain ⟨q,hq,hq0⟩ := nonzero_of_dim (A := Q) (by rw [h.line];decide)
  obtain ⟨r,hr,hr0⟩ := nonzero_of_dim (A := normal (F₃ ∙ p)) (by rw [h.plane];decide)
  have he := (h.interior (dy_rect hq hr)).left_space
  rw [cPart_dy hr0] at he
  rwa [Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hq)
    ((finrank_span_singleton hq0).trans h.line.symm)] at he

theorem inside_right (h : Eight a b c s p Q) : byRows (normal (F₃ ∙ p)) ≤ hull a sᶜ := by
  obtain ⟨q,hq,hq0⟩ := nonzero_of_dim (A := Q) (by rw [h.line];decide)
  refine rows_le_iff.mpr fun r hr v => ?_
  have he := (h.interior (dy_rect hq hr)).right_space
  rw [rPart_dy hq0] at he
  exact rows_ray.mp he v

theorem inside_ranks (h : Eight a b c s p Q) :
    width b sᶜ = 5 ∧ hull a sᶜ = byRows (normal (F₃ ∙ p)) := by
  have hP := h.plane
  have hQ := h.line
  have hn := h.count
  have hm := h.size
  have he := (pencil_cost_rows I hQ hP).joint h.interior h.scope.ge inf_le_left inf_le_right
  have hh : 5 ≤ width b sᶜ := by
    by_contra! hsmall
    have hl : byRows Q ≤ hull (flipList b) sᶜ := by
      rw [turn_hull,← turn_cols]; exact flip_subset h.inside_left
    have := h.formula.cycle.flip.four_cut (by omega) hQ hl (by rw [flip_width]; omega)
    rw [compl_compl] at this
    have := ncard_parts s
    omega
  have ht := plane_width' hP h.inside_right
  refine ⟨by omega,(Submodule.eq_of_le_of_finrank_le h.inside_right ?_).symm⟩
  rw [rows_dim,hP]
  change width a sᶜ ≤ 6
  omega

theorem exterior_size (h : Eight a b c s p Q) :
    active a (byCols (F₃ ∙ p)) = s ∧ s.ncard = 13 := by
  have he : active a (byCols (F₃ ∙ p)) ⊆ s := by
    have hh := perp_scope a sᶜ
    rwa [h.inside_ranks.2,perp_rows,normal_normal,compl_compl] at hh
  have hh := h.formula.ruling_support13 h.count (finrank_span_singleton h.nonzero)
    (Set.Subset.refl _)
  have := Set.ncard_mono he
  have := ncard_parts s
  have := h.size
  have := h.count
  exact ⟨Set.eq_of_subset_of_ncard_le he (by omega),by omega⟩

theorem visible (h : Eight a b c s p Q) (hi : i ∈ s) : a i *ᵥ p ≠ 0 :=
  fun hz => hidden_line hz (h.exterior_size.1.ge hi)

theorem member_weight (h : Eight a b c s p Q)
    (hX : X ∈ rectangle Q (normal (F₃ ∙ p))) (hx : X ≠ 0) :
    wt c X = 5 ∨ wt c X = 7 ∨ wt c X = 8 := by
  have hr := pure_cols h.line inf_le_left X hX hx
  have hs := h.formula.cycle.cycle.small_twenty_one h.count hr
  have : wt c X ≠ 3 := fun he => h.formula.cycle.cycle.no_three_short h.count ⟨X,hr,he⟩
  have he : wt c X ≤ 8 := (Set.ncard_mono ((seen_active c hX).trans h.scope.le)).trans h.size.le
  omega

theorem weight_sum (h : Eight a b c s p Q)
    (hX : X ∈ rectangle Q (normal (F₃ ∙ p))) (hY : Y ∈ rectangle Q (normal (F₃ ∙ p)))
    (hxy : Apart F₃ X Y) : wt c X + wt c Y + wt c (X+Y) + wt c (X-Y) = 24 := by
  rw [four_weights,hxy.seen_union h.pencil_dim hX hY,h.scope,h.size]

theorem one_seven (h : Eight a b c s p Q) :
    ∃ X ∈ rectangle Q (normal (F₃ ∙ p)), wt c X = 7 := by
  obtain ⟨X,hX,Y,hY,hxy⟩ := some_pair h.pencil_dim.ge
  by_contra! hsmall
  have hx := h.member_weight hX hxy.1
  have hy := h.member_weight hY hxy.ne
  have hu := h.member_weight (add_mem hX hY) hxy.plus.ne
  have hv := h.member_weight (sub_mem hX hY) hxy.minus.ne
  have hs := h.weight_sum hX hY hxy
  have := hsmall X hX
  have := hsmall Y hY
  have := hsmall _ (add_mem hX hY)
  have := hsmall _ (sub_mem hX hY)
  omega

theorem two_sevens (h : Eight a b c s p Q) :
    ∃ X ∈ rectangle Q (normal (F₃ ∙ p)), ∃ Y ∈ rectangle Q (normal (F₃ ∙ p)),
      Apart F₃ X Y ∧ wt c X = 7 ∧ wt c Y = 7 := by
  obtain ⟨X,hX,hx⟩ := h.one_seven
  have hx0 : X ≠ 0 := by intro he;simp [he,wt,seen] at hx
  obtain ⟨Y,hY,hxy⟩ := pair_inside h.pencil_dim.ge hX hx0
  have hs := h.weight_sum hX hY hxy
  have hy := h.member_weight hY hxy.ne
  have hu := h.member_weight (add_mem hX hY) hxy.plus.ne
  have hv := h.member_weight (sub_mem hX hY) hxy.minus.ne
  have he : wt c Y = 7 ∨ wt c (X+Y) = 7 ∨ wt c (X-Y) = 7 := by omega
  refine ⟨X,hX,?_⟩
  rcases he with he|he|he
  · exact ⟨Y,hY,hxy,hx,he⟩
  · exact ⟨_,add_mem hX hY,hxy.plus,hx,he⟩
  exact ⟨_,sub_mem hX hY,hxy.minus,hx,he⟩

end Eight

end

end

end Lemmata.MatmulRank23.Ternary
