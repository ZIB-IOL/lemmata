module

public import Lemmata.MatmulRank23.Ternary.HighWeights
public import Lemmata.MatmulRank23.Ternary.PhysicalSpaces2

/-!
# Exclusion of minimum weights nine and ten
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary.High

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {S T : Family F₃}
    {X Y : M F₃} {s t : Set I} {i j : I}

section

variable {P Q : Lines F₃}

/-- Two independent dyads, with either incidence allowed. -/
def HasPair (S : Family F₃) : Prop :=
  ∃ X ∈ S, ∃ Y ∈ S, Apart F₃ X Y ∧ X.rank = 1 ∧ Y.rank = 1

omit [Fintype I] in
theorem rank_two (hl : S ≤ byCols P) (hp : finrank F₃ P = 2)
    (hx : X ∈ S) (hx0 : X ≠ 0) (hx1 : X.rank ≠ 1) : X.rank = 2 := by
  have := rank_nonzero hx0
  have := rank_le_cols (hl hx)
  omega

variable (I) in
theorem square_pencil (hp : finrank F₃ P = 2) (hq : finrank F₃ Q = 2)
    (hl : S ≤ rectangle P Q) (hd : finrank F₃ S = 2) (hp' : ¬ HasPair S) :
    Cost I S 9 := by
  apply nonsecant_cost I hp hq hl hd
  intro X hx hr Y hy hr'
  by_contra hn
  exact hp' ⟨X,hx,Y,hy,⟨by rintro rfl;simp at hr,hn⟩,hr,hr'⟩

end

section

variable {P Q : Lines F₃} {Z : M F₃}

omit [Fintype I] in
theorem width_join (h : finrank F₃ S = 6) (hx : S ≤ hull a s) (hy : S ≤ hull a t) :
    width a (s ∪ t) + 6 ≤ width a s + width a t := by
  have he := finrank_mono (le_inf hx hy)
  rw [h] at he
  rw [width,hull,Set.image_union,span_union]
  exact (Nat.add_le_add_left he _).trans (finrank_sup_add_finrank_inf_eq _ _).le

theorem side_cap (hn : Fintype.card I ≤ 22) (h : MinBound a b c 9)
    (hp : finrank F₃ P = 2) (ha : byCols P ≤ hull a s) :
    6 ≤ width a s ∧ (9 ≤ s.ncard → 7 ≤ width a s) ∧ (11 ≤ s.ncard → 8 ≤ width a s) := by
  have he := h.fst.plane card3 hp ha
  have hv : width a s = 6 → 14 ≤ sᶜ.ncard := by
    intro hw
    exact h.physical_fourteen' hn hp
      (Submodule.eq_of_le_of_finrank_eq ha (by rw [cols_dim,hp];exact hw.symm)).ge
  have := ncard_parts s
  omega

theorem side_cap' (hn : Fintype.card I ≤ 22) (h : MinBound a b c 9)
    (hp : finrank F₃ P = 2) (ha : byRows P ≤ hull a s) :
    6 ≤ width a s ∧ (9 ≤ s.ncard → 7 ≤ width a s) ∧ (11 ≤ s.ncard → 8 ≤ width a s) := by
  have ht := side_cap hn h.flip hp (s := s) (by rw [turn_hull];exact flip_subset ha)
  rwa [flip_width] at ht

omit [Fintype I] in
theorem sum_rank_ne (hs : ¬ Pure S) (hx : X ∈ S) (hy : Y ∈ S) (hd : finrank F₃ S = 2)
    (hxy : Apart F₃ X Y) (hrx : X.rank = 1) (hry : Y.rank = 1) : (X + Y).rank ≠ 1 := by
  intro he
  apply hs
  rw [← hxy.basis hd hx hy]
  rcases dyad_sum hrx hry he with ⟨P,hP,h₁,h₂⟩ | ⟨Q,hQ,h₁,h₂⟩
  · exact pure_cols hP (sup_le ((span_singleton_le_iff_mem _ _).mpr h₁)
      ((span_singleton_le_iff_mem _ _).mpr h₂))
  exact pure_rows hQ (sup_le ((span_singleton_le_iff_mem _ _).mpr h₁)
    ((span_singleton_le_iff_mem _ _).mpr h₂))

omit [Fintype I] in
theorem split_ranks (hs : ¬ Pure S) (hx : X ∈ S) (hy : Y ∈ S) (hd : finrank F₃ S = 2)
    (hxy : Apart F₃ X Y) (hrx : X.rank = 1) (hry : Y.rank = 1) :
    (X + Y).rank = 2 ∧ (X - Y).rank = 2 := by
  have hl := dim_join (cPart X) (cPart Y)
  rw [cPart_dim,cPart_dim,hrx,hry] at hl
  have hx' := cols_sub (show cPart X ≤ cPart X ⊔ cPart Y from le_sup_left) (columns X)
  have hy' := cols_sub (show cPart Y ≤ cPart X ⊔ cPart Y from le_sup_right) (columns Y)
  have := (rank_le_cols (add_mem hx' hy')).trans hl
  have := (rank_le_cols (sub_mem hx' hy')).trans hl
  have := rank_nonzero hxy.add_nonzero
  have := rank_nonzero hxy.sub_nonzero
  have := sum_rank_ne hs hx hy hd hxy hrx hry
  have hxy' : Apart F₃ X (-Y) := ⟨hxy.1,fun h => hxy.2 (by simpa using neg_mem h)⟩
  have hny : (-Y).rank = 1 := by
    have := rank_nonzero hxy'.ne
    have hh := rank_le_cols (neg_mem (columns Y))
    rw [cPart_dim,hry] at hh
    omega
  have hh := sum_rank_ne hs hx (neg_mem hy) hd hxy' hrx hny
  rw [← sub_eq_add_neg] at hh
  omega

omit [Fintype I] in
theorem pair_square (hx : X ∈ S) (hy : Y ∈ S) (hd : finrank F₃ S = 2)
    (hxy : Apart F₃ X Y) (hrx : X.rank = 1) (hry : Y.rank = 1)
    (hz : Z ∈ S) (hrz : Z.rank = 2) : S ≤ rectangle (cPart Z) (rPart Z) := by
  have hp := dim_join (cPart X) (cPart Y)
  have hq := dim_join (rPart X) (rPart Y)
  rw [cPart_dim,cPart_dim,hrx,hry] at hp
  rw [rPart_dim,rPart_dim,hrx,hry] at hq
  have he : S ≤ rectangle (cPart X ⊔ cPart Y) (rPart X ⊔ rPart Y) := by
    rw [← hxy.basis hd hx hy]
    exact sup_le ((span_singleton_le_iff_mem _ _).mpr
      ⟨cols_sub le_sup_left (columns X),rows_sub le_sup_left (row_space X)⟩)
       ((span_singleton_le_iff_mem _ _).mpr
      ⟨cols_sub le_sup_right (columns Y),rows_sub le_sup_right (row_space Y)⟩)
  rwa [Submodule.eq_of_le_of_finrank_le (cPart_le.mpr (he hz).1) (by rw [cPart_dim,hrz];exact hp),
    Submodule.eq_of_le_of_finrank_le (rPart_le.mpr (he hz).2) (by rw [rPart_dim,hrz];exact hq)]

omit [Fintype I] in
theorem pm_union (a : I → M F₃) (X Y : M F₃) :
    seen a (X + Y) ∪ seen a (X - Y) = seen a X ∪ seen a Y := by
  ext i
  simp only [Set.mem_union,seen,Set.mem_ofPred_eq,Matrix.mul_add,trace_add,Matrix.mul_sub,trace_sub]
  exact (by decide : ∀ u v : F₃, u+v ≠ 0 ∨ u-v ≠ 0 ↔ u ≠ 0 ∨ v ≠ 0) _ _

theorem reaches_plane (h : Formula a b c) (hp : finrank F₃ P = 2)
    (hq : finrank F₃ Q = 2) (hx : X ∈ rectangle P Q) (hr : X.rank = 2)
    (hs : seen a X ⊆ s) : byCols P ≤ hull c s ∧ byRows Q ≤ hull b s := by
  have he := h.gives hs
  rw [← Submodule.eq_of_le_of_finrank_eq (cPart_le.mpr hx.1) ((cPart_dim _).trans (hr.trans hp.symm)),
    ← Submodule.eq_of_le_of_finrank_eq (rPart_le.mpr hx.2) ((rPart_dim _).trans (hr.trans hq.symm))]
  exact ⟨he.left_space,he.right_space⟩

theorem pair_union (hn : Fintype.card I ≤ 22) (h : MinBound a b c 9)
    (hp : finrank F₃ P = 2) (hq : finrank F₃ Q = 2)
    (hx : X ∈ rectangle P Q) (hy : Y ∈ rectangle P Q)
    (hrx : X.rank = 2) (hry : Y.rank = 2)
    (hw : wt a X + wt a Y + 18 ≤ 3 * (seen a X ∪ seen a Y).ncard) :
    12 ≤ (seen a X ∪ seen a Y).ncard := by
  obtain ⟨hcx,hbx⟩ := reaches_plane h.formula hp hq hx hrx (.refl _)
  obtain ⟨hcy,hby⟩ := reaches_plane h.formula hp hq hy hry (.refl _)
  have := width_join (by rw [cols_dim,hp]) hcx hcy
  have := width_join (by rw [rows_dim,hq]) hbx hby
  have := side_cap hn h.cycle.cycle hp (hcx.trans (hull_mono c (Set.subset_union_left (t := seen a Y))))
  have := side_cap' hn h.cycle hq (hbx.trans (hull_mono b (Set.subset_union_left (t := seen a Y))))
  have := h.formula.factor_rank X
  have := h.formula.factor_rank Y
  omega

theorem pair_size (hn : Fintype.card I ≤ 22) (h : MinBound a b c 9)
    (hd : finrank F₃ S = 2) (hh : HasPair S) : 12 ≤ (active a S).ncard := by
  by_cases hs : Pure S
  · have := (h.fst.counts card3 hs (Set.Subset.refl _)).2.1 hd
    omega
  obtain ⟨X,hx,Y,hy,hxy,hrx,hry⟩ := hh
  obtain ⟨hu,hv⟩ := split_ranks hs hx hy hd hxy hrx hry
  have ht := pair_square hx hy hd hxy hrx hry (add_mem hx hy) hu
  rw [← hxy.seen_union hd hx hy,← pm_union]
  apply pair_union hn h ((cPart_dim _).trans hu) ((rPart_dim _).trans hu)
    (ht (add_mem hx hy)) (ht (sub_mem hx hy)) hu hv
  rw [pm_union]
  have := h.fst X hrx
  have := h.fst Y hry
  have := four_weights a X Y
  omega

end

section

variable {P Q : Lines F₃}

theorem square_size (hn : Fintype.card I ≤ 22) (h : MinBound a b c 9)
    (hp : finrank F₃ P = 2) (hq : finrank F₃ Q = 2) (hl : S ≤ rectangle P Q)
    (hc : Cost I S 9) (hx : X ∈ S) (hr : X.rank = 2) :
    13 ≤ (active a S).ncard := by
  obtain ⟨hlc,hlb⟩ := reaches_plane h.formula hp hq (hl hx) hr (seen_active a hx)
  have he := hc.joint (h.formula.computes (.refl _)) (.refl _)
    (hl.trans inf_le_left) (hl.trans inf_le_right)
  have := side_cap hn h.cycle.cycle hp hlc
  have := side_cap' hn h.cycle hq hlb
  omega

theorem square_line_size (hn : Fintype.card I ≤ 22) (h : MinBound a b c 9)
    (hp : finrank F₃ P = 2) (hq : finrank F₃ Q = 2) (hl : S ≤ rectangle P Q)
    (hd : finrank F₃ S = 2) : 12 ≤ (active a S).ncard := by
  by_cases hh : HasPair S
  · exact pair_size hn h hd hh
  have hk := square_pencil I hp hq hl hd hh
  obtain ⟨X,hx,Y,hy,hxy⟩ := some_pair hd.ge
  by_cases hr : X.rank = 1
  · exact (by decide : 12 ≤ 13).trans (square_size hn h hp hq hl hk hy
      (rank_two (hl.trans inf_le_left) hp hy hxy.ne (fun he => hh ⟨X,hx,Y,hy,hxy,hr,he⟩)))
  exact (by decide : 12 ≤ 13).trans (square_size hn h hp hq hl hk hx
    (rank_two (hl.trans inf_le_left) hp hx hxy.1 hr))

theorem square_long_line (hn : Fintype.card I ≤ 22) (h : MinBound a b c 9)
    (hp : finrank F₃ P = 2) (hq : finrank F₃ Q = 2) (hl : S ≤ rectangle P Q)
    (hd : finrank F₃ S = 3) :
    ∃ T ≤ S, finrank F₃ T = 2 ∧ 13 ≤ (active a T).ncard := by
  obtain ⟨X,hx,Y,hy,u,v,p,x,hpx,hu,hv,hu',hv'⟩ := corner_values hp hq hl hd
  have hr : X.rank = 2 := by
    have := rank_le_cols (hl hx).1
    have ht := finrank_mono (show F₃ ∙ p ⊔ F₃ ∙ x ≤ cPart X from
      sup_le ((span_singleton_le_iff_mem _ _).mpr ⟨u,hu⟩)
        ((span_singleton_le_iff_mem _ _).mpr ⟨v,hv⟩))
    rw [hpx.dim,cPart_dim] at ht
    omega
  have hxy : Apart F₃ X Y := by
    refine ⟨fun h => by rw [h,rank_zero] at hr;contradiction,fun he => ?_⟩
    obtain ⟨d,rfl⟩ := mem_span_singleton.mp he
    rw [smul_mulVec,hu] at hu'
    have h0 := (smul_eq_zero.mp hu').resolve_right hpx.1
    exact hpx.1 (by simpa [h0] using hv'.symm)
  let T := F₃ ∙ X ⊔ F₃ ∙ Y
  have ht : T ≤ S := sup_le ((span_singleton_le_iff_mem _ _).mpr hx)
    ((span_singleton_le_iff_mem _ _).mpr hy)
  have hx' : X ∈ T := mem_sup_left (mem_span_singleton_self _)
  have hy' : Y ∈ T := mem_sup_right (mem_span_singleton_self _)
  refine ⟨T,ht,hxy.dim,square_size hn h hp hq (ht.trans hl) ?_ hx' hr⟩
  intro a b c s hc
  have := corner_relations (hc hx') (hc hy') hu hu' hv' hpx.1
  have := (hc hx').c_width
  have := synth_dim c s
  omega

/-- A ternary plane with every line using at least twelve positions and
one line using thirteen cannot itself fit on thirteen positions. -/
theorem long_plane (hd : finrank F₃ S = 3)
    (hs : ∀ T ≤ S, finrank F₃ T = 2 → 12 ≤ (active a T).ncard)
    (ht : T ≤ S) (ht' : finrank F₃ T = 2) (ht'' : 13 ≤ (active a T).ncard) :
    14 ≤ (active a S).ncard := by
  let s := active a S
  have hc : 13 ≤ s.ncard := ht''.trans (Set.ncard_mono (active_mono a ht))
  by_contra! hsmall
  change s.ncard < 14 at hsmall
  have he : active a T = s := Set.eq_of_subset_of_ncard_le (active_mono a ht) (by omega)
  obtain ⟨X,hx,hx'⟩ := outside (A := S) (B := T) (by omega)
  obtain ⟨Z,hz,hz'⟩ := separator hx'
  let g : Option s → Dual F₃ S
    | none => (pairing Z).domRestrict S
    | some i => (pairing (a i.val)).domRestrict S
  have hg (i : Option s) : ∃ v, g i v ≠ 0 := by
    cases i with
    | none => exact ⟨⟨X,hx⟩,show trace (Z * X) ≠ 0 by rwa [trace_mul_comm]⟩
    | some i =>
      obtain ⟨Y,hy,hyi⟩ := i.property
      exact ⟨⟨Y,hy⟩,hyi⟩
  have hne (i : s) : ¬ ∀ v, g none v = 0 → g (some i) v = 0 := by
    intro hh
    obtain ⟨Y,hy,hyi⟩ := (show i.val ∈ active a T by rw [he];exact i.property)
    exact hyi (hh ⟨Y,ht hy⟩ (mem_perp.mp hz _ hy))
  obtain ⟨i,j,hij,hh⟩ := collision hd (by rw [Fintype.card_option,Set.fintypeCard_eq_ncard];omega) g hg
  cases i with
  | none =>
    cases j with
    | none => exact hij rfl
    | some j => exact hne _ (fun v => (hh v).mp)
  | some i =>
    cases j with
    | none => exact hne _ (fun v => (hh v).mpr)
    | some j =>
      have hn : j.val ∉ active a (cut a S i.val) := by
        rintro ⟨Y,hy,hj⟩
        exact hj ((hh ⟨Y,hy.1⟩).mp hy.2)
      have := cut_twice i.property j.property (fun e => hij (congrArg some (Subtype.ext e))) hn
      have := cut_exact i.property
      have := hs (cut a S i.val) inf_le_left (by omega)
      unfold s at *
      omega

theorem square_plane (hn : Fintype.card I ≤ 22) (h : MinBound a b c 9)
    (hp : finrank F₃ P = 2) (hq : finrank F₃ Q = 2) (hl : S ≤ rectangle P Q)
    (hd : finrank F₃ S = 3) : 14 ≤ (active a S).ncard := by
  obtain ⟨T,ht,ht',ht''⟩ := square_long_line hn h hp hq hl hd
  exact long_plane hd (fun _ hl' => square_line_size hn h hp hq (hl'.trans hl)) ht ht' ht''

end

section

variable {P : Lines F₃}

omit [Fintype I] in
theorem projected_width (hi : i ∈ s) (h : trace (c i * X) ≠ 0) :
    width (along (c i) X ∘ c) (s \ {i}) + 1 = width c s := by
  refine le_antisymm ?_ (along_width _ _ _ _ (by intro he;apply h;simp [he]))
  apply finrank_lt_finrank_of_lt
  apply lt_of_le_not_ge
  · apply hull_le.mpr
    intro j hj
    rw [Function.comp_apply,along_apply]
    exact sub_mem (mem_hull c hj.1) (smul_mem _ _ (mem_hull _ hi))
  have hl : hull (along (c i) X ∘ c) (s \ {i}) ≤ (pairing X).ker := by
    refine hull_le.mpr fun j _ => ?_
    have h' : trace (X * c i) ≠ 0 := by rwa [trace_mul_comm]
    change trace (X * along (c i) X (c j)) = 0
    rw [along_apply,Matrix.mul_sub,trace_sub,Matrix.mul_smul,trace_smul,smul_eq_mul,
      div_mul_cancel₀ _ h',sub_self]
  intro he
  exact h ((trace_mul_comm _ _).trans (hl (he (mem_hull _ hi))))

/-- Project to the true output space along excess labels. On every
subset, at most the number of deleted indices is lost from the width. -/
theorem project_widths (h : Computes a b c s S) :
    ∃ (t : Set I) (c' : I → M F₃), t ⊆ s ∧ Computes a b c' t S ∧
      hull c' t ≤ byCols (leftDirs S) ∧
      t.ncard + width c s = s.ncard + 3 * finrank F₃ (leftDirs S) ∧
      ∀ u ⊆ s, width c u + t.ncard ≤ width c' (u ∩ t) + s.ncard := by
  induction s using WellFounded.induction (measure (fun t : Set I => t.ncard)).wf generalizing c with
  | h s ih =>
    by_cases he : hull c s ≤ byCols (leftDirs S)
    · refine ⟨s,c,.refl _,h,he,?_,?_⟩
      · rw [width,le_antisymm he h.left_dirs,cols_dim]
      intro u hu
      rw [Set.inter_eq_self_of_subset_left hu]
    rw [hull_le] at he
    push Not at he
    obtain ⟨i,hi,hci⟩ := he
    obtain ⟨Z,hz,hiZ⟩ := separator hci
    have hs := delete_size hi
    have hw := projected_width hi hiZ
    obtain ⟨t,c',ht,h',hc,hsize,hu⟩ := ih (s \ {i}) (show (s \ {i}).ncard < s.ncard by omega)
      (h.move (cols_sends (left_min.mp le_rfl)) hz hiZ)
    refine ⟨t,c',ht.trans Set.sdiff_subset,h',hc,by omega,?_⟩
    intro u hus
    have he := hu (u \ {i}) (fun _ hj => ⟨hus hj.1,hj.2⟩)
    have hm : (u \ {i}) ∩ t = u ∩ t := Set.Subset.antisymm
      (fun _ hj => ⟨hj.1.1,hj.2⟩) (fun _ hj => ⟨⟨hj.1,(ht hj.2).2⟩,hj.2⟩)
    rw [hm] at he
    have := along_width c u i Z (by intro h0;exact hci (h0 ▸ zero_mem _))
    omega

/-- At weights nine and ten, a six-dimensional span on one side
forces the test on the other positions to be unique up to scaling.
Indeed a second independent test gives a non-dyad in the pencil.
Its true row space would occupy the whole span, violating the
physical capacity of eight positions. -/
theorem remaining_width (hn : Fintype.card I ≤ 22) (h : MinBound c a b 9)
    (hx : X.rank = 1) (hw : wt c X ≤ 10) (ha : width a (seen c X) = 6) :
    width c (seen c X)ᶜ = 8 := by
  let T := perp (hull c (seen c X)ᶜ)
  have ht : active c T ⊆ seen c X := (perp_scope c _).trans (compl_compl _).le
  have hh : Pure T := by
    intro Y hy hy'
    have hl := (h.formula.gives ((seen_active c hy).trans ht)).right_space
    have hu := finrank_mono hl
    rw [rows_dim,rPart_dim,← width,ha] at hu
    by_contra he
    have := rank_nonzero hy'
    have hr : finrank F₃ (rPart Y) = 2 := (rPart_dim _).trans (by omega)
    have heq := Submodule.eq_of_le_of_finrank_eq hl (by rw [rows_dim,hr,← width,ha])
    have := h.cycle.physical_fourteen hn hr heq.ge
    have := h.fst X hx
    have := ncard_parts (seen c X)
    unfold wt at *
    omega
  have hxt : X ∈ T := mem_perp_hull.mpr fun _ hi => not_not.mp hi
  have hx0 : X ≠ 0 := by intro h;rw [h,rank_zero] at hx;contradiction
  have : 1 ≤ finrank F₃ T :=
    (finrank_span_singleton hx0).ge.trans (finrank_mono ((span_singleton_le_iff_mem _ _).mpr hxt))
  have he : width c (seen c X)ᶜ + finrank F₃ T = 9 := dim_perp_hull _ _
  by_contra hbad
  obtain ⟨Y,hy,hxy⟩ := pair_inside (by omega : 2 ≤ finrank F₃ T) hxt hx0
  have hu := sup_le ((span_singleton_le_iff_mem _ _).mpr hxt) ((span_singleton_le_iff_mem _ _).mpr hy)
  have := (h.fst.counts card3 (fun _ hz => hh _ (hu hz)) ((active_mono _ hu).trans ht)).2.1 hxy.dim
  unfold wt at hw
  omega

end

/-- The remaining triple after projecting away the two extra short
labels. The retained dyads are still heavy on at most eleven positions. -/
structure Frame (a b c : I → M F₃) (s : Set I) (S : Family F₃) : Prop where
  dim : finrank F₃ S = 3
  short : finrank F₃ (leftDirs S) = 2
  long : finrank F₃ (rightDirs S) = 3
  size : s.ncard ≤ 11
  computes : Computes a b c s S
  labels : hull c s ≤ byCols (leftDirs S)
  dyad : ∀ X ∈ S, X.rank = 1 → 7 ≤ (seen a X ∩ s).ncard ∧ 4 ≤ width c (seen a X ∩ s)
  pair : ∀ T ≤ S, finrank F₃ T = 2 → HasPair T → (s \ active a T).ncard ≤ 1

section

variable {P : Lines F₃}

theorem projected_frame (hn : Fintype.card I ≤ 22) (h : MinBound a b c 9)
    (hp : finrank F₃ P = 2) (hl : S ≤ byCols P) (hd : finrank F₃ S = 3)
    (ha : active a S ⊆ s) (hm : s.ncard ≤ 13) (hw : width c s = 8) :
    ∃ (t : Set I) (c' : I → M F₃), Frame a b c' t S := by
  have hr : finrank F₃ (rightDirs S) = 3 := by
    by_contra he
    have := rect_bound hp hl
    have ht := (rightDirs S).finrank_le
    rw [dimV] at ht
    have := (square_plane hn h hp (by omega : finrank F₃ (rightDirs S) = 2)
      (le_inf hl (right_min.mp le_rfl)) hd).trans (Set.ncard_mono ha)
    omega
  have hu : finrank F₃ (leftDirs S) = 2 := by
    have hf : finrank F₃ (leftDirs S) ≤ 2 := (finrank_mono (left_min.mpr hl)).trans hp.le
    have h₁ : S ≤ byCols (leftDirs S) := left_min.mp le_rfl
    have h₂ := finrank_mono h₁
    rw [cols_dim] at h₂
    rw [hd] at h₂
    by_contra he
    have hu := lt_of_le_of_ne hf he
    have hc : finrank F₃ (leftDirs S) = 1 := le_antisymm (Nat.le_of_lt_succ hu)
      (Nat.le_of_mul_le_mul_left (show 3 * 1 ≤ 3 * finrank F₃ (leftDirs S) from h₂) (by decide))
    have heq := Submodule.eq_of_le_of_finrank_eq h₁ (by rw [cols_dim,hc,hd])
    have := h.ruling_fourteen hn hc (s := s) (heq ▸ ha)
    omega
  obtain ⟨t,c',ht,hc,hc',hsize,hdrop⟩ := project_widths (h.formula.computes ha)
  refine ⟨t,c',hd,hu,hr,by omega,hc,hc',?_,?_⟩
  · intro X hx hrx
    have hs := (seen_active a hx).trans ha
    have := hdrop _ hs
    have := h.fst X hrx
    have := (h.nine_width hn hrx).2
    have := Set.ncard_mono (Set.union_subset hs ht)
    have := Set.ncard_inter_add_ncard_union (seen a X) t
    unfold wt at *
    omega
  intro T hl hd hp
  have := pair_size hn h hd hp
  have hs := (active_mono a hl).trans ha
  have hv := Set.ncard_sdiff_add_ncard_of_subset hs
  have := Set.ncard_mono (show t \ active a T ⊆ s \ active a T from fun _ hi => ⟨ht hi.1,hi.2⟩)
  omega

theorem short_frame (hn : Fintype.card I ≤ 22) (h : MinBound c a b 9)
    (hx : X.rank = 1) (hw : wt c X ≤ 10) (ha : width a (seen c X) = 6) :
    ∃ (s : Set I) (c' : I → M F₃) (S : Family F₃), Frame a b c' s S := by
  let S := perp (hull a (seen c X))
  have hl := (h.formula.gives (Set.Subset.refl (seen c X))).right_space
  have hs : S ≤ byCols (normal (rPart X)) := perp_hull_le_cols hl
  have hd : finrank F₃ S = 3 := by
    have : width a (seen c X) + finrank F₃ S = 9 := dim_perp_hull _ _
    omega
  have hm := ncard_parts (seen c X)
  obtain ⟨t,c',ht⟩ := projected_frame hn h.cycle (plane_normal ((rPart_dim _).trans hx)) hs hd
    (perp_scope a _) (by have := h.fst X hx;unfold wt at *;omega) (remaining_width hn h hx hw ha)
  exact ⟨t,c',S,ht⟩

end

variable {P : Lines F₃} {x y u v p q : V F₃}

def rowEval (u : V F₃) : M F₃ →ₗ[F₃] V F₃ where
  toFun X := u ᵥ* X
  map_add' X Y := vecMul_add X Y u
  map_smul' t X := vecMul_smul u t X

omit [Fintype I] in
theorem axis_detector (hp : p ∈ P) (hp0 : p ≠ 0) (hd : finrank F₃ P = 2) :
    ∃ u : V F₃, ∀ v ∈ P, u ⬝ᵥ v = 0 ↔ v ∈ F₃ ∙ p := by
  obtain ⟨q,hq,hpq⟩ := pair_inside hd.ge hp hp0
  obtain ⟨u,hqu,hpu⟩ := hpq.symm.dual_first
  refine ⟨u,fun v hv => ⟨?_,?_⟩⟩
  · obtain ⟨d,e,rfl⟩ := hpq.expand hd hp hq hv
    rw [dotProduct_comm,add_dotProduct,smul_dotProduct,smul_dotProduct,hpu,hqu,smul_zero,zero_add,
      smul_eq_mul,mul_one]
    rintro rfl
    simpa using smul_mem (F₃ ∙ p) d (mem_span_singleton_self p)
  intro h
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp h
  rw [dotProduct_comm,smul_dotProduct,hpu,smul_zero]

omit [Fintype I] in
theorem row_kernel (hu : ∀ v ∈ P, u ⬝ᵥ v = 0 ↔ v ∈ F₃ ∙ p)
    (hx : X ∈ byCols P) : u ᵥ* X = 0 ↔ X ∈ byCols (F₃ ∙ p) := by
  rw [mem_cols,funext_iff]
  exact forall_congr' fun i => hu _ (mem_cols.mp hx i)

omit [Fintype I] in
theorem through_axis (hl : S ≤ byCols P) (hp : p ∈ P) (hp0 : p ≠ 0)
    (hd : finrank F₃ P = 2) (hs : finrank F₃ S = 3) :
    ∃ L : Lines F₃, finrank F₃ L = finrank F₃ (S ⊓ byCols (F₃ ∙ p) : Family F₃) ∧
      ∀ x ∈ L, S.map (evalColumn x) ≤ F₃ ∙ p := by
  obtain ⟨u,hu⟩ := axis_detector hp hp0 hd
  have he : S ⊓ (rowEval u).ker = S ⊓ byCols (F₃ ∙ p) := by
    ext X
    exact and_congr_right (fun hx => row_kernel hu (hl hx))
  refine ⟨normal (S.map (rowEval u)),?_,?_⟩
  · have hh := dim_map (rowEval u) S
    rw [he,hs] at hh
    have := normal_dim (S.map (rowEval u))
    omega
  rintro x hx _ ⟨X,hx',rfl⟩
  have hc : X *ᵥ x ∈ P := cPart_le.mpr (hl hx') ⟨x,rfl⟩
  apply (hu _ hc).mp
  rw [dotProduct_mulVec,dotProduct_comm]
  exact normal_mem.mp hx _ ⟨X,hx',rfl⟩

def HasBasis (S : Family F₃) : Prop :=
  ∃ X ∈ S, ∃ Y ∈ S, ∃ Z ∈ S, X.rank = 1 ∧ Y.rank = 1 ∧ Z.rank = 1 ∧
    F₃ ∙ X ⊔ F₃ ∙ Y ⊔ F₃ ∙ Z = S

omit [Fintype I] in
theorem HasPair.le (hd : finrank F₃ T = 2) (ht : HasPair T)
    (hh : ∀ X ∈ T, X.rank = 1 → X ∈ S) : T ≤ S := by
  obtain ⟨X,hx,Y,hy,hxy,hrx,hry⟩ := ht
  rw [← hxy.basis hd hx hy]
  exact sup_le ((span_singleton_le_iff_mem _ _).mpr (hh X hx hrx))
    ((span_singleton_le_iff_mem _ _).mpr (hh Y hy hry))

omit [Fintype I] in
theorem outer_dyad (hd : finrank F₃ S = 3) (ht : T ≤ S)
    (hp : finrank F₃ T = 2) (hh : HasPair T) (hb : ¬ HasBasis S)
    (hx : X ∈ S) (hr : X.rank = 1) : X ∈ T := by
  by_contra he
  obtain ⟨Y,hy,Z,hz,hyz,hry,hrz⟩ := hh
  refine hb ⟨Y,ht hy,Z,ht hz,X,hx,hry,hrz,hr,?_⟩
  rw [hyz.basis hp hy hz]
  exact Submodule.eq_of_le_of_finrank_eq (sup_le ht ((span_singleton_le_iff_mem _ _).mpr hx))
    (by rw [dim_extend he,hp,hd])

end

/-!
## Triples of full row width on at most eleven positions

The following argument is used both in the weight-nine case and in
the cuts through a ruling. Over an algebraic closure, a triple in a
block always contains a dyad. If there is no dyad over the base field,
descending its support gives two rational dimensions with full row
width. This forces at least twelve terms. On a shorter support,
a rational dyad gives a dyadic basis by examining the column maps.
-/

namespace WideTriple

noncomputable section

section

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {s t : Set I} {P Q L R : Lines K}
    {S T U : Family K} {X Y Z D E : M K} {x y z p q r : V K} {i j : I}

def rowMap (S : Family K) (q : V K) : S →ₗ[K] V K where
  toFun X := q ᵥ* X.val
  map_add' _ _ := Matrix.vecMul_add _ _ _
  map_smul' _ _ := Matrix.vecMul_smul _ _ _

omit [Fintype I] in
theorem orth_row (hx : cPart X = P) (he : q ᵥ* X = 0) : q ∈ normal P := by
  rw [← hx]
  refine normal_mem.mpr ?_
  rintro _ ⟨v,rfl⟩
  rw [mulVecLin_apply,dotProduct_mulVec,he,zero_dotProduct]

omit [Fintype I] in
theorem row_nonzero (hp : finrank K P = 2) (hl : S ≤ byCols P)
    (hn : ∀ X ∈ S, X.rank ≠ 1) (hq : q ∉ normal P)
    (hx : X ∈ S) (hx0 : X ≠ 0) : q ᵥ* X ≠ 0 := by
  have he : cPart X = P := Submodule.eq_of_le_of_finrank_le (cPart_le.mpr (hl hx)) (by
    rw [cPart_dim,hp]
    have := rank_nonzero hx0
    have := hn _ hx
    omega)
  exact fun h0 => hq (orth_row he h0)

omit [Fintype I] in
theorem row_full (hp : finrank K P = 2) (hl : S ≤ byCols P)
    (hd : finrank K S = 3) (hn : ∀ X ∈ S, X.rank ≠ 1) (hq : q ∉ normal P) :
    Function.Surjective (rowMap S q) := by
  rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hd.trans dimV.symm),
    ← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  exact fun X he => Subtype.ext (by_contra fun hx => row_nonzero hp hl hn hq X.property hx he)

omit [Fintype I] in
theorem closed [IsAlgClosed K] (hp : finrank K P = 2) (hl : S ≤ byCols P)
    (hd : finrank K S = 3) : ∃ X ∈ S, X.rank = 1 := by
  by_contra! hn
  obtain ⟨q,_,hq⟩ := outside (A := ⊤) (B := normal P)
    (by rw [normal_line hp,finrank_top,dimV];decide)
  obtain ⟨r,_,hr⟩ := outside (A := ⊤) (B := normal P ⊔ K ∙ q)
    (by rw [dim_extend hq,normal_line hp,finrank_top,dimV];decide)
  obtain ⟨f,hf⟩ := LinearMap.exists_rightInverse_of_surjective (rowMap S q)
    (LinearMap.range_eq_top.mpr (row_full hp hl hd hn hq))
  obtain ⟨u,hu⟩ := Module.End.exists_eigenvalue ((rowMap S r).comp f)
  obtain ⟨v,hv⟩ := hu.exists_hasEigenvector
  have he : q ᵥ* (f v).val = v := DFunLike.congr_fun hf v
  have hh : r ᵥ* (f v).val = u • v := hv.apply_eq_smul
  have hx : (f v).val ≠ 0 := by
    intro h0
    exact hv.2 (by rw [← he,h0,Matrix.vecMul_zero])
  have hw : r - u • q ∉ normal P := by
    intro hb
    apply hr
    exact mem_sup.mpr ⟨_,hb,_,smul_mem _ u (mem_span_singleton_self _),sub_add_cancel _ _⟩
  apply row_nonzero hp hl hn hw (f v).property hx
  rw [Matrix.sub_vecMul,Matrix.smul_vecMul,hh,he,sub_self]

omit [Fintype I] in
theorem rank_up {E : Type} [Field E] (f : K →+* E) (X : M K) :
    X.rank ≤ (up f X).rank := by
  have he : grow f (cPart X) ≤ cPart (up f X) := by
    refine (grow_le f).mpr ?_
    rintro _ ⟨v,rfl⟩
    refine ⟨upVec f v,?_⟩
    ext i
    simp [upVec,up,mulVec,dotProduct,map_sum]
  have hh := finrank_mono he
  rwa [grow_dim,cPart_dim,cPart_dim] at hh

omit [Fintype I] in
theorem square_lost (hp : finrank K P = 2) (hl : S ≤ byCols P)
    (hd : finrank K S = 3) (hn : ∀ X ∈ S, X.rank ≠ 1)
    (hy : y ≠ 0) : 2 ≤ finrank K (S.map (evalColumn y)) := by
  by_contra! hsmall
  have hh := normal_dim (S.map (evalColumn y))
  obtain ⟨q,hq,hq'⟩ := outside (A := normal (S.map (evalColumn y))) (B := normal P)
    (by rw [normal_line hp];omega)
  obtain ⟨v,hv⟩ := dual_vector hy
  obtain ⟨X,hX⟩ := row_full hp hl hd hn hq' v
  have he : q ⬝ᵥ X.val *ᵥ y = 0 := normal_mem.mp hq _ ⟨X.val,X.property,rfl⟩
  rw [dotProduct_mulVec,show q ᵥ* X.val = v from hX,dotProduct_comm,hv] at he
  exact one_ne_zero he

omit [Fintype I] in
theorem wide (hp : finrank K P = 2) (hl : S ≤ byCols P)
    (hd : finrank K S = 3) (hn : ∀ X ∈ S, X.rank ≠ 1) (ht : T ≤ S)
    (ht' : 2 ≤ finrank K T) : finrank K (rightDirs T) = 3 := by
  have hh := normal_dim (rightDirs T)
  by_contra hsmall
  obtain ⟨y,hy,hy'⟩ := nonzero_of_dim (A := normal (rightDirs T)) (by by_contra! h0; have he := Nat.eq_zero_of_le_zero h0;rw [he,add_zero] at hh; contradiction)
  have he : T ≤ S ⊓ (evalColumn y).ker := by
    refine le_inf ht ?_
    intro X hx
    apply LinearMap.mem_ker.mpr
    ext i
    exact (dotProduct_comm _ _).trans (normal_mem.mp hy _
      (mem_rows.mp ((right_min.mp le_rfl) hx) i))
  have := finrank_mono he
  have := square_lost hp hl hd hn hy'
  have := dim_map (evalColumn y) S
  omega

omit [Fintype I] in
theorem spread_two {E : Type} [Field E] (f : K →+* E)
    (hn : ∀ X ∈ T, X.rank ≠ 1) {Z : M E} (hz : Z ∈ spread f T) (hr : Z.rank = 1) :
    2 ≤ finrank K T := by
  have hnz : Z ≠ 0 := by intro h0;rw [h0,rank_zero] at hr;contradiction
  have he := finrank_mono ((span_singleton_le_iff_mem _ _).mpr hz)
  rw [finrank_span_singleton hnz,spread_dim] at he
  obtain ⟨X,hx,hx'⟩ := nonzero_of_dim he
  by_contra! hsmall
  have hh := Submodule.eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr hz)
    (by rw [spread_dim,finrank_span_singleton hnz];omega)
  have ht := cPart_le.mpr (show up f X ∈ byCols (cPart Z) from
    ((span_singleton_le_iff_mem _ _).mpr (cPart_le.mp le_rfl)) (hh.ge (in_spread f hx)))
  have hv := finrank_mono ht
  rw [cPart_dim,cPart_dim,hr] at hv
  have := rank_up f X
  have := rank_nonzero hx'
  have := hn _ hx
  omega

variable (I) in
/-- Over the closure a dyad exists. Its support carries at least two
rational dimensions and hence the full varying side. -/
theorem no_dyad_cost (hp : finrank K P = 2) (hl : S ≤ byCols P)
    (hd : finrank K S = 3) (hn : ∀ X ∈ S, X.rank ≠ 1) : Cost I S 12 := by
  intro a b c s h
  let f := extension K
  have hc : spread f S ≤ byCols (grow f P) := by
    rw [← spread_cols];exact spread_mono _ hl
  obtain ⟨Z,hz,hr⟩ := closed ((grow_dim f _).trans hp) hc ((spread_dim f _).trans hd)
  let t := seen (upList f a) Z
  let T := S ⊓ confined a t
  have he : Z ∈ spread f T := by
    rw [show T = _ from rfl,spread_inf,confined,spread_ann,← up_hull]
    exact ⟨hz,mem_confined.mpr (Set.Subset.refl t)⟩
  have ht := spread_two f (T := T) (fun _ hx => hn _ hx.1) he hr
  have hv : Computes a b c (s ∩ t) T := by
    intro X hx
    apply (h hx.1).shrink Set.inter_subset_left
    exact Set.inter_subset_inter_right _ (mem_confined.mp hx.2)
  have hw := hv.right_full (wide hp hl hd hn inf_le_left ht)
  obtain ⟨X,hx,hx0⟩ := nonzero_of_dim (A := T) (by omega)
  have rx : X.rank = 2 := by
    have := rank_nonzero hx0
    have := hn _ hx.1
    have := rank_le_cols (hl hx.1)
    omega
  have hh := plane_width ((cPart_dim _).trans rx) (hv hx).left_space
  have hv' := ((h.extend f hz).shrink (show s ∩ t ⊆ s from Set.inter_subset_left) (.refl _))
  have hd' := hv'.factor_rank Set.inter_subset_right
  rw [hr,up_width,up_width] at hd'
  have := Set.ncard_mono (show s ∩ t ⊆ s from Set.inter_subset_left)
  omega

end

structure Small (I : Type) [Fintype I] (S : Family F₃) (P : Lines F₃) : Prop where
  short : finrank F₃ P = 2
  block : S ≤ byCols P
  dim : finrank F₃ S = 3
  long : finrank F₃ (rightDirs S) = 3
  low : ¬ Cost I S 12

namespace Small

variable {I : Type} [Fintype I] {S T : Family F₃} {P Q : Lines F₃}
    {X Y : M F₃} {x y u v p q : V F₃} (h : Small I S Q)
include h

theorem cost (ht : T ≤ S) (hl : T ≤ byRows P) (hp : finrank F₃ P = 2)
    (hd : finrank F₃ T = 2) : HasPair T := by
  by_contra hn
  have hc := square_pencil I h.short hp
    (le_inf (ht.trans h.block) hl) hd hn
  have := hc.cut ht hl
  rw [h.long,hp] at this
  apply h.low
  exact fun _ _ _ _ hv => by have := this hv;omega

theorem row_small (ht : T ≤ S) (hl : T ≤ byRows P) (hp : finrank F₃ P = 1) :
    finrank F₃ T ≤ 1 := by
  have hc : Cost I T (3 * finrank F₃ T) := fun _ _ _ _ hh => hh.on_row_ruling hp hl
  have := hc.cut ht hl
  rw [h.long,hp] at this
  by_contra! hlarge
  apply h.low
  exact fun _ _ _ _ hv => by have := this hv;omega

theorem col_nonzero (hx : x ≠ 0) : 1 ≤ finrank F₃ (S.map (evalColumn x)) := by
  apply Nat.pos_of_ne_zero
  intro h0
  have hsub : S ≤ (evalColumn x).ker := map_le_iff_le_comap.mp (Submodule.finrank_eq_zero.mp h0).le
  rw [evalColumn_ker] at hsub
  have he := finrank_mono (right_min.mpr hsub)
  rw [h.long,plane_normal (finrank_span_singleton hx)] at he
  omega

theorem col_pencil (hx : x ≠ 0) (hr : finrank F₃ (S.map (evalColumn x)) ≤ 1) :
    finrank F₃ (S ⊓ (evalColumn x).ker : Family F₃) = 2 ∧ HasPair (S ⊓ (evalColumn x).ker) := by
  have := h.col_nonzero hx
  have ht := dim_map (evalColumn x) S
  rw [h.dim] at ht
  have hd : finrank F₃ (S ⊓ (evalColumn x).ker : Family F₃) = 2 := by omega
  refine ⟨hd,h.cost inf_le_left ?_ (plane_normal (finrank_span_singleton hx)) hd⟩
  rw [← evalColumn_ker];exact inf_le_right

theorem col_rank_two (ht : T ≤ S) (hd : finrank F₃ T = 2)
    (hx : x ≠ 0) (hl : T ≤ (evalColumn x).ker) : rightDirs T = normal (F₃ ∙ x) := by
  rw [evalColumn_ker] at hl
  have hp := plane_normal (finrank_span_singleton hx)
  apply Submodule.eq_of_le_of_finrank_le (right_min.mpr hl)
  have := rect_bound h.short (ht.trans h.block)
  by_contra! he
  rw [hp] at he
  have hr : finrank F₃ (rightDirs T) = 1 := by omega
  have := h.row_small ht (right_min.mp le_rfl) hr
  omega

theorem dyad_axis (hp : p ≠ 0) (hq : q ≠ 0) (hx : dy p q ∈ S) :
    ∃ L : Lines F₃, 1 ≤ finrank F₃ L ∧ finrank F₃ L =
      finrank F₃ (S ⊓ byCols (F₃ ∙ p) : Family F₃) ∧
      ∀ x ∈ L, S.map (evalColumn x) ≤ F₃ ∙ p := by
  have hh : dy p q ∈ byCols Q := h.block hx
  obtain ⟨L,hl,he⟩ := through_axis h.block ((dy_cols_iff hq).mp hh) hp h.short h.dim
  have hu : dy p q ∈ S ⊓ byCols (F₃ ∙ p) := ⟨hx,dy_cols (mem_span_singleton_self _) _⟩
  refine ⟨L,?_,hl,he⟩
  rw [hl,← finrank_span_singleton (K := F₃) (dy_ne hp hq)]
  exact finrank_mono ((span_singleton_le_iff_mem _ _).mpr hu)

theorem one_dyad (hx : X ∈ S) (hr : X.rank = 1) :
    ∃ T ≤ S, finrank F₃ T = 2 ∧ HasPair T ∧ finrank F₃ (rightDirs T) = 2 := by
  obtain ⟨p,q,hp,hq,rfl⟩ := as_dy hr
  obtain ⟨L,hL,_,he⟩ := h.dyad_axis hp hq hx
  obtain ⟨x,hx,hx0⟩ := nonzero_of_dim hL
  obtain ⟨hd,hp'⟩ := h.col_pencil hx0 ((finrank_mono (he _ hx)).trans (dim_line_le p))
  refine ⟨_,inf_le_left,hd,hp',?_⟩
  rw [h.col_rank_two inf_le_left hd hx0 inf_le_right,plane_normal (finrank_span_singleton hx0)]

theorem one_axis (ht : T ≤ S) (hd : finrank F₃ T = 2)
    (hdys : ∀ X ∈ S, X.rank = 1 → X ∈ T) (hr : finrank F₃ (rightDirs T) = 2)
    (hx : X ∈ S) (hrx : X.rank = 1) :
    finrank F₃ (S ⊓ byCols (cPart X) : Family F₃) = 1 ∧
      ∀ x ∈ normal (rightDirs T), S.map (evalColumn x) ≤ cPart X := by
  obtain ⟨p,q,hp,hq,rfl⟩ := as_dy hrx
  rw [cPart_dy hq]
  obtain ⟨L,hL,hL',he⟩ := h.dyad_axis hp hq hx
  have hl : L ≤ normal (rightDirs T) := by
    intro x hxl
    by_cases h0 : x = 0
    · exact h0 ▸ zero_mem _
    obtain ⟨hd',hh⟩ := h.col_pencil h0 ((finrank_mono (he _ hxl)).trans (dim_line_le p))
    have ht' := hh.le hd' (S := T) (fun X hX => hdys X hX.1)
    have ht'' := (Submodule.eq_of_le_of_finrank_eq ht' (hd'.trans hd.symm)).ge.trans inf_le_right
    rw [h.col_rank_two ht hd h0 ht'',normal_normal]
    exact mem_span_singleton_self _
  have hn := normal_line hr
  have eq := Submodule.eq_of_le_of_finrank_le hl (hn.le.trans hL)
  rw [← hL',← eq]
  exact ⟨(congrArg (fun U : Lines F₃ => finrank F₃ U) eq).trans hn,he⟩

/-- At full width a single dyad forces a dyadic basis. If the dyads
only spanned a pencil then each short dyad direction would have to
be the image of the same line of long vectors. That would make the
whole pencil use a single short direction, again impossible. -/
theorem dyadic (hx : X ∈ S) (hr : X.rank = 1) : HasBasis S := by
  by_contra hh
  obtain ⟨T,ht,hd,hd',hl⟩ := h.one_dyad hx hr
  have hdys (Y) (hy : Y ∈ S) (hry : Y.rank = 1) := outer_dyad h.dim ht hd hd' hh hy hry
  obtain ⟨x,hx',hx0⟩ := nonzero_of_dim (A := normal (rightDirs T)) (by rw [normal_line hl];decide)
  obtain ⟨hw,hp⟩ := h.one_axis ht hd hdys hl hx hr
  have he (Y) (hy : Y ∈ S) (hry : Y.rank = 1) : S.map (evalColumn x) = cPart Y :=
    Submodule.eq_of_le_of_finrank_le ((h.one_axis ht hd hdys hl hy hry).2 x hx')
      (by rw [cPart_dim,hry];exact h.col_nonzero hx0)
  have hc : T ≤ byCols (cPart X) := by
    refine hd'.le hd fun Y hy hry => cPart_le.mp ?_
    rw [← he Y (ht hy) hry]
    exact hp x hx'
  have := finrank_mono (le_inf ht hc)
  omega

end Small

variable {I : Type} [Fintype I] {S : Family F₃} {P : Lines F₃}

variable (I) in
theorem basis (hp : finrank F₃ P = 2) (hl : S ≤ byCols P)
    (hd : finrank F₃ S = 3) (hr : finrank F₃ (rightDirs S) = 3)
    (hc : ¬ Cost I S 12) : High.HasBasis S := by
  obtain ⟨X,hx,hx'⟩ : ∃ X ∈ S, X.rank = 1 := by
    by_contra! hn
    exact hc (no_dyad_cost _ hp hl hd hn)
  exact Small.dyadic (I := I) (Q := P) ⟨hp,hl,hd,hr,hc⟩ hx hx'

end

end WideTriple

theorem Frame.basis {I : Type} [Fintype I] {a b c : I → M F₃}
    {s : Set I} {S : Family F₃} (h : Frame a b c s S) : HasBasis S := by
  apply WideTriple.basis I h.short (left_min.mp le_rfl) h.dim h.long
  intro hc
  have := hc h.computes
  have := h.size
  omega

noncomputable section

section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {S T : Family F₃}
    {X Y : M F₃} {s t : Set I} {i j : I}

/-- A column of the selected long flattening split into true and
residual coordinates. -/
abbrev Product := M F₃ × M F₃
abbrev ProductSpace := Submodule F₃ Product

abbrev outputs (w : I → Product) := fun i => (w i).1
abbrev residues (w : I → Product) := fun i => (w i).2
abbrev products (w : I → Product) (s : Set I) := span F₃ (w '' s)
abbrev score (w : I → Product) (s : Set I) := finrank F₃ (products w s)

def Supplies (w : I → Product) (s : Set I) : Prop :=
  ∀ X : M F₃, (X,0) ∈ products w s

section

variable {w : I → Product} {z : Product} {U : ProductSpace}

omit [Fintype I] in
theorem in_products (w : I → Product) (hi : i ∈ s) : w i ∈ products w s :=
  subset_span (Set.mem_image_of_mem _ hi)

omit [Fintype I] in
theorem products_le : products w s ≤ U ↔ ∀ i ∈ s, w i ∈ U := by
  rw [products,span_le,Set.image_subset_iff]
  rfl

omit [Fintype I] in
theorem products_mono (w : I → Product) (hst : s ⊆ t) : products w s ≤ products w t :=
  products_le.mpr fun _ hi => in_products w (hst hi)

omit [Fintype I] in
theorem score_mono (w : I → Product) (hst : s ⊆ t) : score w s ≤ score w t :=
  finrank_mono (products_mono w hst)

omit [Fintype I] in
theorem score_union (w : I → Product) (s t : Set I) :
    score w (s ∪ t) ≤ score w s + score w t := by
  rw [score,products,Set.image_union,span_union]
  exact dim_join _ _

omit [Fintype I] in
theorem score_two {u : Set I} (h : ∀ i ∈ s, w i ≠ 0 → i ∈ t ∨ i ∈ u) :
    score w s ≤ score w t + score w u := by
  refine le_trans (finrank_mono (show products w s ≤ products w (t ∪ u) from ?_))
    (score_union _ _ _)
  apply products_le.mpr
  intro i hi
  by_cases he : w i = 0
  · rw [he];exact zero_mem _
  exact in_products _ (h i hi he)

omit [Fintype I] in
theorem score_one (h : ∀ i ∈ s, w i ∈ F₃ ∙ z) : score w s ≤ 1 :=
  (finrank_mono (products_le.mpr h)).trans (dim_line_le z)

omit [Fintype I] in
theorem score_zero (h : ∀ i ∈ s, w i = 0) : score w s = 0 := by
  have he : products w s ≤ ⊥ := products_le.mpr fun i hi => h i hi
  rw [score,eq_bot_iff.mpr he,finrank_bot]

omit [Fintype I] in
theorem score_prop (h : ∀ i ∈ s, w i ≠ 0 → ∀ j ∈ s, w j ≠ 0 → w j ∈ F₃ ∙ w i) :
    score w s ≤ 1 := by
  by_cases hz : ∀ i ∈ s, w i = 0
  · rw [score_zero hz];decide
  push Not at hz
  obtain ⟨i,hi,hi'⟩ := hz
  refine score_one (z := w i) fun j hj => ?_
  by_cases hj' : w j = 0
  · rw [hj'];exact zero_mem _
  exact h i hi hi' j hj hj'

theorem score_le (w : I → Product) (s : Set I) : score w s ≤ s.ncard := by
  have : Fintype ↥(w '' s) := Fintype.ofFinite _
  have h := finrank_span_le_card (R := F₃) (w '' s)
  rw [← Set.ncard_eq_toFinset_card'] at h
  exact h.trans Set.ncard_image_le

omit [Fintype I] in
theorem res_map (w : I → Product) (s : Set I) :
    (products w s).map (LinearMap.snd F₃ _ _) = hull (residues w) s := by
  rw [products,map_span,Set.image_image]
  rfl

omit [Fintype I] in
theorem score_lower (h : ∀ X ∈ S, (X,0) ∈ products w s) :
    finrank F₃ S + width (residues w) s ≤ score w s := by
  let f : Product →ₗ[F₃] M F₃ := LinearMap.snd _ _ _
  have he : S.prod ⊥ ≤ products w s ⊓ f.ker := by
    rintro ⟨X,Y⟩ ⟨hx,hy⟩
    change Y = 0 at hy
    subst Y
    exact ⟨h X hx,rfl⟩
  have hh := finrank_mono he
  rw [prod_dim,finrank_bot,add_zero] at hh
  have hm := dim_map f (products w s)
  unfold f at hm
  rw [res_map,add_comm] at hm
  exact (Nat.add_le_add_right hh _).trans hm.le

omit [Fintype I] in
theorem Supplies.lower (h : Supplies w s) :
    9 + width (residues w) s ≤ score w s := by
  have ht := score_lower (S := ⊤) (fun X _ => h X)
  rwa [finrank_top,dimM] at ht

theorem Supplies.narrow (h : Supplies w s) (hs : s.ncard ≤ 11) :
    width (residues w) s ≤ 2 := by
  have := h.lower
  have := score_le w s
  omega

theorem Supplies.uses (h : Supplies w s) (hs : s.ncard ≤ 11)
    (hr : 2 ≤ width (residues w) s) (hi : i ∈ s) : w i ≠ 0 := by
  intro h0
  have hl : products w s ≤ products w (s \ {i}) := by
    refine products_le.mpr fun j hj => ?_
    by_cases hji : j = i
    · rw [hji,h0];exact zero_mem _
    exact in_products w ⟨hj,hji⟩
  have := h.lower.trans ((finrank_mono hl).trans (score_le w _))
  have := delete_size hi
  omega

end

section

variable {w : I → Product} {P : Lines F₃}

abbrev RowMap := V F₃ →ₗ[F₃] V F₃

def onRows (f : RowMap) : M F₃ →ₗ[F₃] M F₃ where
  toFun X := Matrix.of fun j => f (X j)
  map_add' X Y := Matrix.ext fun i j => congrFun (map_add f (X i) (Y i)) j
  map_smul' t X := Matrix.ext fun i j => congrFun (map_smul f t (X i)) j

theorem onRows_ker (f : RowMap) : (onRows f).ker = byRows f.ker := by
  ext X
  rw [LinearMap.mem_ker,mem_rows]
  exact ⟨fun h i => congrArg (fun Z : M F₃ => Z i) h,
    fun h => Matrix.ext fun i j => congrFun (LinearMap.mem_ker.mp (h i)) j⟩

abbrev onBoth (f : RowMap) : Product →ₗ[F₃] Product :=
  (onRows f).prodMap (onRows f)

omit [Fintype I] in
theorem map_both (w : I → Product) (s : Set I) (f : RowMap) :
    (products w s).map (onBoth f) = products (onBoth f ∘ w) s := by
  rw [products,map_span,Set.image_image]
  rfl

omit [Fintype I] in
theorem map_residues (w : I → Product) (s : Set I) (f : RowMap) :
    (hull (residues w) s).map (onRows f) = hull (residues (onBoth f ∘ w)) s := by
  rw [hull,map_span,Set.image_image]
  rfl

omit [Fintype I] in
theorem Supplies.lift_rank (h : Supplies w s) (f : RowMap) :
    finrank F₃ (onRows f).range + width (residues (onBoth f ∘ w)) s ≤
      score (onBoth f ∘ w) s := by
  refine score_lower ?_
  rintro _ ⟨X,rfl⟩
  rw [← map_both]
  exact ⟨(X,0),h X,Prod.ext rfl (map_zero (onRows f))⟩

omit [Fintype I] in
theorem Supplies.project_line (h : Supplies w s) (hx : X ∈ hull (residues w) s)
    (hr : X.rank = 1) (hs : width (residues w) s ≤ 2) :
    ∃ f : RowMap, f.ker = rPart X ∧
      6 + width (residues (onBoth f ∘ w)) s ≤ score (onBoth f ∘ w) s ∧
      width (residues (onBoth f ∘ w)) s ≤ 1 := by
  obtain ⟨P,hP⟩ := (rPart X).exists_isCompl
  let f := P.projection (rPart X) hP.symm
  have hf : f.ker = rPart X := ker_projection hP.symm
  have he := (onRows f).finrank_range_add_finrank_ker
  rw [dimM,onRows_ker,hf,rows_dim,rPart_dim,hr] at he
  refine ⟨f,hf,?_,?_⟩
  · rw [← show finrank F₃ (onRows f).range = 6 by omega]
    exact h.lift_rank f
  have ht := dim_map (onRows f) (hull (residues w) s)
  rw [map_residues,onRows_ker,hf] at ht
  have hu := finrank_mono ((span_singleton_le_iff_mem _ _).mpr
    (show X ∈ hull (residues w) s ⊓ byRows (rPart X) from ⟨hx,row_space X⟩))
  rw [finrank_span_singleton (by intro h0;rw [h0,rank_zero] at hr;contradiction : X ≠ 0)] at hu
  unfold width at *
  omega

omit [Fintype I] in
theorem projected_kernel (h : X ∈ hull (residues w) s) (h0 : X ≠ 0)
    (hs : width (residues w) s ≤ 2) (f : RowMap) (he : onRows f X = 0)
    (hn : width (residues (onBoth f ∘ w)) s = 1)
    (hy : Y ∈ hull (residues w) s) (hy0 : onRows f Y = 0) : Y ∈ F₃ ∙ X := by
  have ht := dim_map (onRows f) (hull (residues w) s)
  rw [map_residues] at ht
  have hl := (span_singleton_le_iff_mem _ _).mpr
    (show X ∈ hull (residues w) s ⊓ (onRows f).ker from ⟨h,he⟩)
  have heq := Submodule.eq_of_le_of_finrank_le hl (by
    rw [finrank_span_singleton h0]
    unfold width at *
    omega)
  exact heq.ge ⟨hy,hy0⟩

end

variable {P : Lines F₃} {x y u v p q : V F₃}

def pointValues (a : I → M F₃) (D : Axis → M F₃) (i : I) : V F₃ :=
  fun j => trace (a i * D j)

def reads (f : Axis → V F₃) (g : V F₃) (C : M F₃) : M F₃ :=
  Matrix.of fun j => g j • (f j ᵥ* C)

def axes (f : Axis → V F₃) (D : Axis → M F₃) : M F₃ :=
  Matrix.of fun j => f j ᵥ* D j

theorem collect (hc : Computes a b c s S) {D : Axis → M F₃} (hd : ∀ j, D j ∈ S)
    (f : Axis → V F₃) (Y : M F₃) :
    ∑ i ∈ s.toFinset, trace (b i * Y) • reads f (pointValues a D i) (c i) = axes f D * Y := by
  ext j k
  rw [Matrix.sum_apply]
  change ∑ i ∈ s.toFinset, trace (b i * Y) • (trace (a i * D j) • (f j ᵥ* c i) k) =
    ((f j ᵥ* D j) ᵥ* Y) k
  rw [vecMul_vecMul,(hc (hd j)).out,vecMul_sum,Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [vecMul_smul,Pi.smul_apply,smul_smul,mul_comm]

omit [Fintype I] in
theorem right_inverse (he : X.rank = 3) (Y : M F₃) : ∃ Z : M F₃, X * Z = Y := by
  have hc : cPart X = ⊤ := Submodule.eq_of_le_of_finrank_eq le_top
    (by rw [cPart_dim,he,finrank_top,dimV])
  change Y ∈ (LinearMap.mulLeft F₃ X).range
  rw [image_left,hc]
  exact mem_cols.mpr (fun _ => mem_top)

theorem supplies_axes (hc : Computes a b c s S) {D : Axis → M F₃} (hd : ∀ j, D j ∈ S)
    (f k : Axis → V F₃) (A : M F₃) (he : (axes f D).rank = 3)
    (ha : axes k D = A * axes f D) {w : I → Product}
    (hw : ∀ i, w i = (reads f (pointValues a D i) (c i),
      reads k (pointValues a D i) (c i) - A * reads f (pointValues a D i) (c i))) :
    Supplies w s := by
  intro X
  obtain ⟨Y,hy⟩ := right_inverse he X
  have hm : (∑ i ∈ s.toFinset, trace (b i * Y) • w i) ∈ products w s :=
    sum_mem fun i hi => smul_mem _ _ (in_products _ (Set.mem_toFinset.mp hi))
  have eq : ∑ i ∈ s.toFinset, trace (b i * Y) • w i = (X,0) := by
    apply Prod.ext
    · simp only [Prod.fst_sum,Prod.smul_fst,hw,collect hc hd,hy]
    simp only [Prod.snd_sum,Prod.smul_snd,hw,smul_sub,← Matrix.mul_smul,Finset.sum_sub_distrib,
      ← Matrix.mul_sum,collect hc hd,ha,Matrix.mul_assoc,sub_self]
  rwa [eq] at hm

end

variable {I : Type} {a b c : I → M F₃} {S T : Family F₃}
    {X Y : M F₃} {s t : Set I} {i j : I}
variable {w : I → Product} {z : Product}

def strand (w : I → Product) (s : Set I) (R : M F₃) : Set I :=
  {i ∈ s | (w i).2 ∈ F₃ ∙ R}

theorem distinct_sign (h : X ≠ 0) : X ≠ -X := by
  intro he
  apply h
  ext i j
  exact (by decide : ∀ r : F₃, r = -r → r = 0) _ (congrArg (fun Z : M F₃ => Z i j) he)

theorem signs_cover (hx : X ∈ S) (hx0 : X ≠ 0) :
    2 ≤ ∑ R : S, if R ≠ 0 ∧ X ∈ F₃ ∙ R.val then 1 else 0 := by
  let a : S := ⟨X,hx⟩
  have ha : a ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
  have he : a ≠ -a := fun h => distinct_sign hx0 (congrArg Subtype.val h)
  have hn : X ∈ F₃ ∙ (-a).val := mem_span_singleton.mpr ⟨-1,by simp [a]⟩
  have hp : X ∈ F₃ ∙ a.val := mem_span_singleton_self _
  have := sum_le_sum_of_subset_of_nonneg (subset_univ ({a,-a} : Finset S))
    (f := fun R : S => if R ≠ 0 ∧ X ∈ F₃ ∙ R.val then 1 else 0) (fun _ _ _ => Nat.zero_le _)
  simpa only [sum_insert (show a ∉ ({-a} : Finset S) by simpa),sum_singleton,
    ite_eq_left (show a ≠ 0 ∧ X ∈ F₃ ∙ a.val from ⟨ha,hp⟩),
    ite_eq_left (show -a ≠ 0 ∧ X ∈ F₃ ∙ (-a).val from ⟨neg_ne_zero.mpr ha,hn⟩)] using this

theorem basis_in (B : Set Product) [Fintype B] (hb : LinearIndependent F₃ (Subtype.val : B → Product))
    (p : B → Prop) [DecidablePred p] (h : ∀ z : B, p z → z.val ∈ products w s) :
    ∑ z : B, (if p z then 1 else 0 : ℕ) ≤ score w s := by
  let b : {z : B // p z} → B := Subtype.val
  have hi := hb.comp b Subtype.val_injective
  rw [← card_filter,← Fintype.card_subtype,← finrank_span_eq_card hi]
  apply finrank_mono
  apply span_le.mpr
  rintro _ ⟨z,rfl⟩
  exact h z.val z.property

/-- Count a basis twice, once for each nonzero representative of its
residue direction. This avoids choosing projective representatives. -/
theorem strand_sum (hr : hull (residues w) s ≤ S)
    (hz : ∀ i ∈ s, w i ≠ 0 → (w i).2 ≠ 0) :
    2 * score w s ≤ ∑ R : S, if R ≠ 0 then score w (strand w s R.val) else 0 := by
  obtain ⟨B,hB,he,hind⟩ := exists_linearIndependent F₃ (w '' s)
  let : Fintype B := (Set.toFinite B).fintype
  let p (z : B) (R : S) := R ≠ 0 ∧ z.val.2 ∈ F₃ ∙ R.val
  have hz' (z : B) : 2 ≤ ∑ R : S, if p z R then 1 else 0 := by
    refine signs_cover ?_ ?_
    · obtain ⟨i,hi,hei⟩ := hB z.property
      rw [← hei]
      exact hr (mem_hull (residues w) hi)
    obtain ⟨i,hi,hei⟩ := hB z.property
    rw [← hei]
    exact hz i hi (by rw [hei];exact hind.ne_zero z)
  have he' : Set.range (Subtype.val : B → Product) = B := by ext; simp
  have hb := finrank_span_eq_card hind
  rw [he',he] at hb
  have hu := Finset.sum_le_sum (s := univ) (fun z _ => hz' z)
  rw [sum_const,card_univ,smul_eq_mul,mul_comm,← hb,sum_comm] at hu
  refine hu.trans (sum_le_sum ?_)
  intro R _
  split_ifs with hR
  · apply basis_in B hind (fun z => p z R)
    intro z h
    obtain ⟨i,hi,hei⟩ := hB z.property
    rw [← hei]
    exact in_products _ ⟨hi,hei.symm ▸ h.2⟩
  simp [p,hR]

def rowAt (j : Axis) : M F₃ →ₗ[F₃] V F₃ where
  toFun X := X j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem row_zero_count (h : finrank F₃ S ≤ 2) (j : Axis) (hz : ∃ X ∈ S, X j ≠ 0) :
    ∑ R : S, (if R ≠ 0 ∧ R.val j = 0 then 1 else 0 : ℕ) ≤ 2 := by
  obtain ⟨X,hx,hx'⟩ := hz
  have hh : S ⊓ (rowAt j).ker < S := lt_of_le_not_ge inf_le_left (fun h => hx' (h hx).2)
  have := finrank_lt_finrank_of_lt hh
  have hr := ray_count S (T := S ⊓ (rowAt j).ker) (by omega)
  refine le_trans (sum_le_sum fun R _ => ?_) hr
  split_ifs with h₁ h₂
  · exact le_rfl
  · exact (h₂ ⟨h₁.1,R.property,h₁.2⟩).elim
  all_goals omega

theorem strand_seven (hr : hull (residues w) s ≤ S) (hd : finrank F₃ S ≤ 2)
    (hz : ∀ i ∈ s, w i ≠ 0 → (w i).2 ≠ 0) (hn : ∀ j, ∃ X ∈ S, X j ≠ 0)
    (hb : ∀ R ∈ S, R ≠ 0 → score w (strand w s R) ≤
      1 + ∑ j : Axis, if R j = 0 then 1 else 0) :
    score w s ≤ 7 := by
  have hh : ∑ R : S, (if R ≠ 0 then score w (strand w s R.val) else 0) ≤
      ∑ R : S, ((if R ≠ 0 then 1 else 0) + ∑ j : Axis, if R ≠ 0 ∧ R.val j = 0 then 1 else 0) := by
    refine sum_le_sum fun R _ => ?_
    by_cases h : R ≠ 0
    · simpa [h] using hb R R.property (fun e => h (Subtype.ext e))
    simp [h]
  rw [sum_add_distrib,nz_sum,sum_comm] at hh
  have ht := sum_le_sum (s := univ) (fun j _ => row_zero_count hd j (hn j))
  rw [sum_const,card_univ,show Fintype.card Axis = 3 from Fintype.card_fin _, smul_eq_mul] at ht
  have := strand_sum hr hz
  have : 3 ^ finrank F₃ S ≤ 3 ^ 2 := Nat.pow_le_pow_right (by decide) hd
  omega

end

theorem scale_on_ray {R : M F₃} {z z' : Product}
    (hz : z.2 ≠ 0) (hr : z.2 ∈ F₃ ∙ R) (hr' : z'.2 ∈ F₃ ∙ R) :
    ∃ t : F₃, t • z.2 = z'.2 := by
  obtain ⟨d,hd⟩ := mem_span_singleton.mp hr
  obtain ⟨e,he⟩ := mem_span_singleton.mp hr'
  have hd0 : d ≠ 0 := by intro h;apply hz;rw [← hd,h,zero_smul]
  exact ⟨e*d⁻¹,by rw [← hd,mul_smul,inv_smul_smul₀ hd0,he]⟩

noncomputable section

section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {S T : Family F₃}
    {X Y : M F₃} {s t : Set I} {i j : I}

section

variable {D : Axis → M F₃} {E : Axis → V F₃} {p q r : V F₃}

structure Triad (S : Family F₃) (D : Axis → M F₃) (E : Axis → V F₃) : Prop where
  full : span F₃ (Set.range D) = S
  dy : ∀ j, (D j).rank = 1
  columns : ∀ j, D j ∈ byCols (F₃ ∙ E j)

omit [Fintype I] in
theorem HasBasis.triad (h : HasBasis S) : ∃ D E, Triad S D E := by
  obtain ⟨X,_,Y,_,Z,_,hrx,hry,hrz,hs⟩ := h
  obtain ⟨p,x,_,_,rfl⟩ := as_dy hrx
  obtain ⟨q,y,_,_,rfl⟩ := as_dy hry
  obtain ⟨r,z,_,_,rfl⟩ := as_dy hrz
  let D : Axis → M F₃ := ![dy p x,dy q y,dy r z]
  refine ⟨D,![p,q,r],?_,?_,?_⟩
  · have he : Set.range D = {dy p x,dy q y,dy r z} := by
      ext Z
      simp [Axis,D,or_comm,or_assoc]
    rw [he,span_insert,span_insert,← sup_assoc]
    exact hs
  · intro j
    fin_cases j
    · exact hrx
    · exact hry
    · exact hrz
  intro j
  fin_cases j <;> exact dy_cols (mem_span_singleton_self _) _

namespace Triad

variable (h : Triad S D E)
include h

theorem mem (j : Axis) : D j ∈ S := by
  rw [← h.full]
  exact subset_span ⟨j,rfl⟩

theorem le {T : Family F₃} (ht : ∀ j, D j ∈ T) : S ≤ T := by
  rw [← h.full,span_le,Set.range_subset_iff]
  exact ht

theorem parts (j : Axis) : cPart (D j) = F₃ ∙ E j :=
  Submodule.eq_of_le_of_finrank_le (cPart_le.mpr (h.columns j))
    (by rw [cPart_dim,h.dy];exact dim_line_le _)

theorem nonzero (j : Axis) : E j ≠ 0 := by
  intro h0
  have hh := cPart_dim (D j)
  rw [h.parts,h0,h.dy,span_zero_singleton] at hh
  simp at hh

theorem short (j : Axis) : E j ∈ leftDirs S := by
  have hl : D j ∈ byCols (leftDirs S) := (left_min.mp le_rfl) (h.mem j)
  have he := cPart_le.mpr hl
  rw [h.parts] at he
  exact he (mem_span_singleton_self _)

theorem apart (hd : finrank F₃ S = 3) {j k : Axis} (he : j ≠ k) : Apart F₃ (D j) (D k) := by
  have hh : LinearIndependent F₃ D := by
    rw [linearIndependent_iff_card_eq_finrank_span]
    change Fintype.card Axis = finrank F₃ (span F₃ (Set.range D))
    rw [h.full,hd];rfl
  refine ⟨hh.ne_zero j,fun hx => hh.notMem_span_image (s := {j}) (x := k) (fun h => he h.symm) ?_⟩
  rwa [Set.image_singleton]

theorem replace (G : Axis → V F₃) (hg : ∀ j, E j ∈ F₃ ∙ G j) : Triad S D G :=
  ⟨h.full,h.dy,fun j => cols_sub ((span_singleton_le_iff_mem _ _).mpr (hg j)) (h.columns j)⟩

theorem rotate : Triad S (fun j => D (j+1)) (fun j => E (j+1)) := by
  refine ⟨?_,fun j => h.dy _,fun j => h.columns _⟩
  have he : Set.range (fun j => D (j+1)) = Set.range D := by
    ext X
    exact ⟨fun ⟨j,hj⟩ => ⟨_,hj⟩,fun ⟨j,hj⟩ => ⟨j-1,by simpa using hj⟩⟩
  rw [he,h.full]

theorem repeated (hd : finrank F₃ (leftDirs S) = 2) (he : E 1 ∈ F₃ ∙ E 0) :
    ∃ D p q, Triad S D ![p,p,q] ∧ Apart F₃ p q := by
  refine ⟨D,E 0,E 2,h.replace _ ?_,h.nonzero 0,?_⟩
  · intro j
    fin_cases j
    · exact mem_span_singleton_self _
    · exact he
    · exact mem_span_singleton_self _
  intro hf
  have ht := h.replace (fun _ => E 0) (by
    intro j
    fin_cases j
    · exact mem_span_singleton_self _
    · exact he
    · exact hf)
  have := (finrank_mono (left_min.mpr (ht.le ht.columns))).trans (dim_line_le (E 0))
  omega

end Triad

theorem scale_span {d : F₃} (hd : d ≠ 0) (p : V F₃) : p ∈ F₃ ∙ (d • p) :=
  mem_span_singleton.mpr ⟨d⁻¹,inv_smul_smul₀ hd _⟩

theorem Triad.normal (h : Triad S D E) (hd : finrank F₃ (leftDirs S) = 2) :
    (∃ D p q, Triad S D ![p,p,q] ∧ Apart F₃ p q) ∨
    (∃ D p q, Triad S D ![p,q,-(p+q)] ∧ Apart F₃ p q) := by
  by_cases h₁ : E 1 ∈ F₃ ∙ E 0
  · exact Or.inl (h.repeated hd h₁)
  by_cases h₂ : E 2 ∈ F₃ ∙ E 1
  · exact Or.inl (h.rotate.repeated hd h₂)
  by_cases h₀ : E 0 ∈ F₃ ∙ E 2
  · exact Or.inl (h.rotate.rotate.repeated hd h₀)
  have he : Apart F₃ (E 0) (E 1) := ⟨h.nonzero 0,h₁⟩
  obtain ⟨r,t,heq⟩ := he.expand hd (h.short 0) (h.short 1) (h.short 2)
  have hr : r ≠ 0 := by
    intro hr
    exact h₂ (mem_span_singleton.mpr ⟨t,by simpa [hr] using heq.symm⟩)
  have ht : t ≠ 0 := by
    intro ht
    have hu : Apart F₃ (E 2) (E 0) := ⟨h.nonzero 2,h₀⟩
    exact hu.symm.2 (mem_span_singleton.mpr ⟨r,by simpa [ht] using heq.symm⟩)
  refine Or.inr ⟨D,(-r) • E 0,(-t) • E 1,h.replace _ ?_,
    (he.symm.rescale (neg_ne_zero.mpr hr)).symm.rescale (neg_ne_zero.mpr ht)⟩
  intro j
  fin_cases j
  · exact scale_span (neg_ne_zero.mpr hr) _
  · exact scale_span (neg_ne_zero.mpr ht) _
  change E 2 ∈ F₃ ∙ (-((-r) • E 0 + (-t) • E 1))
  rw [neg_smul,neg_smul,← neg_add,neg_neg,← heq]
  exact mem_span_singleton_self _

end

section

variable {D : Axis → M F₃} {E f k : Axis → V F₃} {p q r u v : V F₃} {P : Lines F₃}

def diagonalPoint (f k : Axis → V F₃) (g : V F₃) (C : M F₃) : Product :=
  (reads f g C,reads k g C)

def diagList (a c : I → M F₃) (D : Axis → M F₃) (f k : Axis → V F₃) : I → Product :=
  fun i => diagonalPoint f k (pointValues a D i) (c i)

namespace Triad

variable (h : Triad S D E)
include h

theorem dyad (j : Axis) : ∃ q : V F₃, D j = Lemmata.MatmulRank23.Ternary.dy (E j) q := by
  have he := h.columns j
  rw [← fan_image] at he
  obtain ⟨q,hq⟩ := he
  exact ⟨q,hq.symm⟩

theorem long_rows (hs : finrank F₃ (rightDirs S) = 3)
    (hf : ∀ j, f j ⬝ᵥ E j ≠ 0) : (axes f D).rank = 3 := by
  have hl : rightDirs S ≤ rPart (axes f D) := by
    refine right_min.mpr (h.le fun j => ?_)
    obtain ⟨q,hq⟩ := h.dyad j
    rw [hq]
    have he := mem_rows.mp (row_space (axes f D)) j
    change f j ᵥ* D j ∈ _ at he
    rw [hq,Lemmata.MatmulRank23.Ternary.dy,vecMul_vecMulVec] at he
    exact dy_rows ((Submodule.smul_mem_iff _ (hf j)).mp he) _
  have := finrank_mono hl
  have ht := (rPart (axes f D)).finrank_le
  rw [dimV,rPart_dim] at ht
  rw [hs,rPart_dim] at this
  omega

theorem kill_rows (hk : ∀ j, k j ⬝ᵥ E j = 0) : axes k D = 0 := by
  ext j l
  obtain ⟨q,hq⟩ := h.dyad j
  change (k j ᵥ* D j) l = 0
  rw [hq,Lemmata.MatmulRank23.Ternary.dy,vecMul_vecMulVec,hk,zero_smul]
  rfl

theorem supplies (hh : Frame a b c s S) (hf : ∀ j, f j ⬝ᵥ E j ≠ 0)
    (hk : ∀ j, k j ⬝ᵥ E j = 0) : Supplies (diagList a c D f k) s := by
  refine supplies_axes hh.computes h.mem f k 0 (h.long_rows hh.long hf)
    (by rw [Matrix.zero_mul];exact h.kill_rows hk) ?_
  intro i
  rw [Matrix.zero_mul,sub_zero]
  rfl

omit [Fintype I] in
theorem one_kernel (hd : finrank F₃ (leftDirs S) = 2) (j : Axis)
    (h₁ : v ⬝ᵥ E j = 0) (h₂ : ∃ i, v ⬝ᵥ E i ≠ 0) :
    ∀ x ∈ leftDirs S, v ⬝ᵥ x = 0 ↔ x ∈ F₃ ∙ E j := by
  obtain ⟨i,hi⟩ := h₂
  have ha : Apart F₃ (E j) (E i) := by
    refine ⟨h.nonzero _,fun he => hi ?_⟩
    obtain ⟨t,ht⟩ := mem_span_singleton.mp he
    rw [← ht,dotProduct_smul,h₁,smul_zero]
  intro x hx
  constructor
  · obtain ⟨r,t,rfl⟩ := ha.expand hd (h.short _) (h.short _) hx
    rw [dotProduct_add,dotProduct_smul,dotProduct_smul,h₁,smul_zero,zero_add]
    intro he
    rw [(smul_eq_zero.mp he).resolve_right hi,zero_smul,add_zero]
    exact smul_mem _ _ (mem_span_singleton_self _)
  intro he
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp he
  rw [dotProduct_smul,h₁,smul_zero]

theorem residue_active (hh : Frame a b c s S) (f : Axis → V F₃) (j : Axis)
    (h₁ : k j ⬝ᵥ E j = 0) (h₂ : ∃ i, k j ⬝ᵥ E i ≠ 0) :
    ∃ R ∈ hull (residues (diagList a c D f k)) s, R j ≠ 0 := by
  by_contra! hno
  have hk := h.one_kernel hh.short j h₁ h₂
  have hl : hull c (seen a (D j) ∩ s) ≤ byCols (F₃ ∙ E j) := by
    refine hull_le.mpr fun i hi => (row_kernel hk (hh.labels (mem_hull c hi.2))).mp ?_
    have he := hno _ (mem_hull (residues (diagList a c D f k)) hi.2)
    change trace (a i * D j) • (k j ᵥ* c i) = 0 at he
    exact (smul_eq_zero.mp he).resolve_left hi.1
  have he := finrank_mono hl
  rw [cols_dim,finrank_span_singleton (h.nonzero j)] at he
  exact (by decide : ¬ 4 ≤ 3 * 1) ((hh.dyad _ (h.mem j) (h.dy j)).2.trans he)

theorem inactive_pair (hh : Frame a b c s S) {j l : Axis} (hjl : j ≠ l) :
    {i ∈ s | pointValues a D i j = 0 ∧ pointValues a D i l = 0}.ncard ≤ 1 := by
  have hap := h.apart hh.dim hjl
  let T := F₃ ∙ D j ⊔ F₃ ∙ D l
  have ht : T ≤ S := sup_le ((span_singleton_le_iff_mem _ _).mpr (h.mem j))
    ((span_singleton_le_iff_mem _ _).mpr (h.mem l))
  have hj : D j ∈ T := mem_sup_left (mem_span_singleton_self _)
  have hl : D l ∈ T := mem_sup_right (mem_span_singleton_self _)
  have he := hh.pair T ht hap.dim ⟨_,hj,_,hl,hap,h.dy _,h.dy _⟩
  rw [← hap.seen_union hap.dim hj hl] at he
  refine (Set.ncard_mono ?_).trans he
  exact fun _ hi => ⟨hi.1,fun h => h.elim (fun h => h hi.2.1) (fun h => h hi.2.2)⟩

end Triad

end

section

variable {v : V F₃} {w : I → Product} {g : I → V F₃} {z : Product} {l : Axis}

theorem axis_cases (l j : Axis) : j = l ∨ j = l + 1 ∨ j = l + 2 := by decide +revert
theorem next_next (l : Axis) : l + 1 + 1 = l + 2 := by decide +revert
theorem next_last (l : Axis) : l + 1 + 2 = l := by decide +revert
theorem last_next (l : Axis) : l + 2 + 1 = l := by decide +revert
theorem last_last (l : Axis) : l + 2 + 2 = l + 1 := by decide +revert
theorem next_diff (l : Axis) : l + 1 ≠ l := by decide +revert
theorem last_diff (l : Axis) : l + 2 ≠ l := by decide +revert
theorem next_last_diff (l : Axis) : l + 1 ≠ l + 2 := by decide +revert

theorem row_ext (h : X l = Y l) (h₁ : X (l+1) = Y (l+1))
    (h₂ : X (l+2) = Y (l+2)) : X = Y := by
  ext j k
  rcases axis_cases l j with rfl | rfl | rfl
  · exact congrFun h k
  · exact congrFun h₁ k
  exact congrFun h₂ k

def Mixed (v : V F₃) := ∃ j : Axis, v (j+1) ≠ 0 ∧ v (j+2) ≠ 0
def mixedSet (g : I → V F₃) (s : Set I) := {i ∈ s | Mixed (g i)}

/-- In cyclic order the true read in each row is the next residue
read. The three reads sum to zero. -/
def Pattern (v : V F₃) (z : Product) : Prop :=
  ∃ F : Axis → V F₃, (∀ j, F j + F (j+1) + F (j+2) = 0) ∧
    (∀ j, z.1 j = v j • F (j+1)) ∧ ∀ j, z.2 j = v j • F j

structure Round (w : I → Product) (g : I → V F₃) (s : Set I) : Prop where
  pattern : ∀ i ∈ s, Pattern (g i) (w i)
  rare : ∀ j k, j ≠ k → {i ∈ s | g i j = 0 ∧ g i k = 0}.ncard ≤ 1

theorem Mixed.partners (h : Mixed v) (he : v l = 0) : v (l+1) ≠ 0 ∧ v (l+2) ≠ 0 := by
  obtain ⟨j,h₁,h₂⟩ := h
  rcases axis_cases l j with rfl | rfl | rfl
  · exact ⟨h₁,h₂⟩
  · rw [next_last] at h₂;contradiction
  rw [last_next] at h₁;contradiction

theorem Pattern.nonzero (h : Pattern v z) (hm : Mixed v) (hz : z ≠ 0) : z.2 ≠ 0 := by
  obtain ⟨F,hs,hd,hr⟩ := h
  obtain ⟨l,h₁,h₂⟩ := hm
  intro h0
  have he (j) (hj : v j ≠ 0) : F j = 0 := by
    have hh := hr j
    rw [h0] at hh
    exact (smul_eq_zero.mp hh.symm).resolve_left hj
  have ha := he _ h₁
  have hb := he _ h₂
  have hc := hs l
  rw [ha,hb,add_zero,add_zero] at hc
  have ht (j) : F j = 0 := by
    rcases axis_cases l j with rfl|rfl|rfl
    · exact hc
    · exact ha
    exact hb
  apply hz
  refine Prod.ext (Matrix.ext ?_) h0
  intro j k
  rw [hd,ht,smul_zero]
  rfl

theorem Pattern.project (h : Pattern v z) (f : RowMap) : Pattern v (onBoth f z) := by
  obtain ⟨F,hs,hd,hr⟩ := h
  refine ⟨f ∘ F,?_,?_,?_⟩
  · intro j
    simp only [Function.comp_apply,← map_add,hs,map_zero]
  · intro j
    change f (z.1 j) = _
    rw [hd,map_smul];rfl
  intro j
  change f (z.2 j) = _
  rw [hr,map_smul];rfl

omit [Fintype I] in
theorem Round.project (h : Round w g s) (f : RowMap) : Round (onBoth f ∘ w) g s :=
  ⟨fun i hi => (h.pattern i hi).project _,h.rare⟩

theorem Round.split (h : Round w g s) : score w s ≤ score w (mixedSet g s) + 3 := by
  let miss (j k : Axis) := {i ∈ s | g i j = 0 ∧ g i k = 0}
  have hl : s ⊆ mixedSet g s ∪ miss 0 1 ∪ miss 1 2 ∪ miss 2 0 := by
    intro i hi
    by_cases h₀ : g i 0 = 0
    · by_cases h₁ : g i 1 = 0
      · exact Or.inl (Or.inl (Or.inr ⟨hi,h₀,h₁⟩))
      by_cases h₂ : g i 2 = 0
      · exact Or.inr ⟨hi,h₂,h₀⟩
      exact Or.inl (Or.inl (Or.inl ⟨hi,0,h₁,h₂⟩))
    by_cases h₁ : g i 1 = 0
    · by_cases h₂ : g i 2 = 0
      · exact Or.inl (Or.inr ⟨hi,h₁,h₂⟩)
      exact Or.inl (Or.inl (Or.inl ⟨hi,1,h₂,h₀⟩))
    exact Or.inl (Or.inl (Or.inl ⟨hi,2,h₀,h₁⟩))
  have hm (j k : Axis) (hj : j ≠ k) : score w (miss j k) ≤ 1 :=
    (score_le _ _).trans (h.rare _ _ hj)
  have := hm 0 1 (by decide)
  have := hm 1 2 (by decide)
  have := hm 2 0 (by decide)
  have := score_union w (mixedSet g s) (miss 0 1)
  have := score_union w (mixedSet g s ∪ miss 0 1) (miss 1 2)
  have := (score_mono w hl).trans (score_union _ _ _)
  omega

end

section

variable {x y v : V F₃} {w : I → Product} {g : I → V F₃} {z z' : Product}
  {l : Axis} {R : M F₃}

theorem scalar_apply {r : F₃} (hr : r ≠ 0) (x : V F₃) : r • r • x = x := by
  rw [smul_smul,Scalar.square hr,one_smul]

theorem unique_sign {a b c d : F₃} (hx : x ≠ 0) (hy : y ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (h : x + a • y + b • v = 0) (h' : x + c • y + d • v = 0) : a = c := by
  by_cases he : b = d
  · rw [he] at h
    exact smul_left_injective F₃ hy (add_left_cancel (add_right_cancel (h.trans h'.symm)))
  by_contra hn
  rw [Scalar.opposite ha hc hn,Scalar.opposite hb hd he,neg_smul,neg_smul] at h
  have hh : x + x = 0 := by
    calc
      _ = x + -(c • y) + -(d • v) + (x + c • y + d • v) := by abel
      _ = 0 := by rw [h,h',zero_add]
  exact hx (funext fun j => (by decide : ∀ r : F₃, r + r = 0 → r = 0) _ (congrFun hh j))

theorem Pattern.at_row (h : Pattern v z) (hj : z.2 l ≠ 0) : v l ≠ 0 := by
  obtain ⟨_,_,_,hr⟩ := h
  exact fun h0 => hj (by rw [hr,h0,zero_smul])

theorem Pattern.dense (h : Pattern v z) (he : ∀ j, z.2 j ≠ 0) (l : Axis) :
    z.1 l = (v l * v (l+1)) • z.2 (l+1) ∧
    z.2 l + (v l * v (l+1)) • z.2 (l+1) + (v l * v (l+2)) • z.2 (l+2) = 0 := by
  have hv (j) := h.at_row (he j)
  obtain ⟨F,hs,hd,hr⟩ := h
  constructor
  · rw [hd,hr,← smul_smul,scalar_apply (hv _)]
  rw [hr,hr,hr,← smul_smul,← smul_smul,scalar_apply (hv _),scalar_apply (hv _),
    ← smul_add,← smul_add,hs,smul_zero]

theorem Pattern.dense_lift (h : Pattern x z) (h' : Pattern y z') (he : ∀ j, z.2 j ≠ 0)
    (he' : ∀ j, z'.2 j ≠ 0) {t : F₃} (ht : t • z.2 = z'.2) :
    z' ∈ F₃ ∙ z := by
  have hx (j) := h.at_row (he j)
  have hy (j) := h'.at_row (he' j)
  refine mem_span_singleton.mpr ⟨t,Prod.ext (Matrix.ext ?_) ht⟩
  intro l k
  obtain ⟨h₁,h₂⟩ := h.dense he l
  obtain ⟨h₁',h₂'⟩ := h'.dense he' l
  have ha (j) : t • z.2 j = z'.2 j := congrArg (fun Z : M F₃ => Z j) ht
  have hh := congrArg (t • ·) h₂
  rw [smul_add,smul_add,smul_zero,smul_comm t,smul_comm t,ha,ha,ha] at hh
  have hm := unique_sign (he' _) (he' _) (mul_ne_zero (hx _) (hx _))
    (mul_ne_zero (hx _) (hx _)) (mul_ne_zero (hy _) (hy _)) (mul_ne_zero (hy _) (hy _)) hh h₂'
  change (t • z.1 l) k = z'.1 l k
  rw [h₁,h₁',hm,smul_comm t,ha]

theorem row_nonzero (h : z.2 ∈ F₃ ∙ R) (hz : z.2 ≠ 0) (hr : R l ≠ 0) : z.2 l ≠ 0 := by
  obtain ⟨t,ht⟩ := mem_span_singleton.mp h
  have ht0 : t ≠ 0 := by intro h;apply hz;rw [← ht,h,zero_smul]
  rw [← ht]
  exact smul_ne_zero ht0 hr

theorem row_zero (h : z.2 ∈ F₃ ∙ R) (hr : R l = 0) : z.2 l = 0 := by
  obtain ⟨t,ht⟩ := mem_span_singleton.mp h
  rw [← ht]
  change t • R l = 0
  rw [hr,smul_zero]

omit [Fintype I] in
theorem Round.full_score (h : Round w g s) (hr : ∀ j, R j ≠ 0) :
    score w (strand w (mixedSet g s) R) ≤ 1 := by
  apply score_prop
  intro i hi h₁ j hj h₂
  have hp := h.pattern i hi.1.1
  have hq := h.pattern j hj.1.1
  have hi' := hp.nonzero hi.1.2 h₁
  have hj' := hq.nonzero hj.1.2 h₂
  obtain ⟨t,ht⟩ := scale_on_ray hi' hi.2 hj.2
  exact hp.dense_lift hq (fun j => row_nonzero hi.2 hi' (hr j))
    (fun j => row_nonzero hj.2 hj' (hr j)) ht

end

section

variable {v : V F₃} {w : I → Product} {g : I → V F₃} {z : Product}
  {l : Axis} {R : M F₃}

def triRows (l : Axis) (x y z : V F₃) : M F₃ :=
  Matrix.of fun j => if j = l then x else if j = l+1 then y else z

theorem at_first (l : Axis) (x y z : V F₃) : triRows l x y z l = x := by
  change (if l = l then x else if _ then _ else _) = _
  rw [ite_eq_left rfl]

theorem at_second (l : Axis) (x y z : V F₃) : triRows l x y z (l+1) = y := by
  change (if l+1 = l then x else if _ then _ else _) = _
  rw [ite_eq_right (next_diff _),ite_eq_left rfl]

theorem at_third (l : Axis) (x y z : V F₃) : triRows l x y z (l+2) = z := by
  change (if l+2 = l then x else if _ then _ else _) = _
  rw [ite_eq_right (last_diff _),ite_eq_right (next_last_diff l).symm]

def lift0 (l : Axis) (R : M F₃) : Product := (triRows l 0 0 (-R (l+2)),R)
def lift1 (l : Axis) (R : M F₃) : Product := (triRows l 0 (R (l+2)) (-R (l+1)),0)
def lift2 (l : Axis) (R : M F₃) : Product := (triRows l (R (l+1)) 0 0,0)

theorem row_add (X Y : M F₃) (i : Axis) : (X + Y) i = X i + Y i := rfl
theorem row_scale (t : F₃) (X : M F₃) (i : Axis) : (t • X) i = t • X i := rfl

theorem Pattern.lift_eq (h : Pattern v z) (h₁ : v (l+1) ≠ 0) (h₂ : v (l+2) ≠ 0)
    {t : F₃} (hr : t • R = z.2) :
    z = t • lift0 l R + ((v (l+1) * v (l+2)) * t) • lift1 l R +
      ((v l * v (l+1)) * t) • lift2 l R := by
  obtain ⟨F,hs,hd,hf⟩ := h
  have he (j) (hj : v j ≠ 0) : F j = v j • t • R j := by
    have hh : t • R j = z.2 j := congrArg (fun Z : M F₃ => Z j) hr
    rw [hh,hf,scalar_apply hj]
  have hl : F l = -(F (l+1) + F (l+2)) := eq_neg_of_add_eq_zero_left
    (by rw [← add_assoc,hs])
  refine Prod.ext ?_ ?_
  · change z.1 = t • triRows _ _ _ _ + _ • triRows _ _ _ _ + _ • triRows _ _ _ _
    apply row_ext (l := l)
    · rw [row_add,row_add,row_scale,row_scale,row_scale,at_first,at_first,at_first,smul_zero,smul_zero,zero_add,zero_add,hd,he _ h₁,
        smul_smul,smul_smul]
    · rw [row_add,row_add,row_scale,row_scale,row_scale,at_second,at_second,at_second,smul_zero,smul_zero,zero_add,add_zero,hd,next_next,
        he _ h₂,smul_smul,smul_smul]
    rw [row_add,row_add,row_scale,row_scale,row_scale,at_third,at_third,at_third,smul_zero,add_zero,hd,last_next,hl,he _ h₁,he _ h₂,
      smul_neg,smul_add,scalar_apply h₂,smul_smul,smul_smul,mul_comm (v (l+2)),
      neg_add,add_comm,smul_neg,smul_neg]
  simp [lift0,lift1,lift2,hr]

theorem Pattern.low_rank (h : Pattern v z) (hz : z.2 l = 0) (hv : v l ≠ 0) :
    z.2.rank ≤ 1 := by
  obtain ⟨F,hs,_,hr⟩ := h
  have he := hs l
  have hl := (smul_eq_zero.mp ((hr l).symm.trans hz)).resolve_left hv
  rw [hl,zero_add] at he
  have ht : z.2 ∈ byRows (F₃ ∙ F (l+1)) := by
    refine mem_rows.mpr fun j => ?_
    rcases axis_cases l j with rfl|rfl|rfl
    · rw [hz];exact zero_mem _
    · rw [hr];exact smul_mem _ _ (mem_span_singleton_self _)
    rw [hr,eq_neg_of_add_eq_zero_right he]
    exact smul_mem _ _ (neg_mem (mem_span_singleton_self _))
  exact (rank_le_rows ht).trans (dim_line_le _)

omit [Fintype I] in
theorem score_pair (h : ∀ i ∈ s, w i ≠ 0 → Pattern (g i) (w i) ∧ Mixed (g i) ∧
    g i l = 0 ∧ (w i).2 ∈ F₃ ∙ R) : score w s ≤ 2 := by
  let L : ProductSpace := F₃ ∙ lift0 l R ⊔ F₃ ∙ lift1 l R
  have hl : products w s ≤ L := by
    refine products_le.mpr fun i hi => ?_
    by_cases h0 : w i = 0
    · rw [h0];exact zero_mem _
    obtain ⟨hp,hm,hz,hr⟩ := h i hi h0
    obtain ⟨h₁,h₂⟩ := hm.partners hz
    obtain ⟨t,ht⟩ := mem_span_singleton.mp hr
    rw [hp.lift_eq h₁ h₂ ht,hz,zero_mul,zero_mul,zero_smul,add_zero]
    exact add_mem (mem_sup_left (smul_mem _ _ (mem_span_singleton_self _)))
      (mem_sup_right (smul_mem _ _ (mem_span_singleton_self _)))
  exact (finrank_mono hl).trans ((dim_join _ _).trans
    (Nat.add_le_add (dim_line_le _) (dim_line_le _)))

omit [Fintype I] in
theorem score_triple (h : ∀ i ∈ s, w i ≠ 0 → Pattern (g i) (w i) ∧
    g i (l+1) ≠ 0 ∧ g i (l+2) ≠ 0 ∧ (w i).2 ∈ F₃ ∙ R) : score w s ≤ 3 := by
  let L : ProductSpace := F₃ ∙ lift0 l R ⊔ F₃ ∙ lift1 l R ⊔ F₃ ∙ lift2 l R
  have hl : products w s ≤ L := by
    refine products_le.mpr fun i hi => ?_
    by_cases hz : w i = 0
    · rw [hz];exact zero_mem _
    obtain ⟨hp,h₁,h₂,hr⟩ := h i hi hz
    obtain ⟨t,ht⟩ := mem_span_singleton.mp hr
    rw [hp.lift_eq h₁ h₂ ht]
    exact add_mem (mem_sup_left (add_mem (mem_sup_left (smul_mem _ _ (mem_span_singleton_self _)))
      (mem_sup_right (smul_mem _ _ (mem_span_singleton_self _)))))
      (mem_sup_right (smul_mem _ _ (mem_span_singleton_self _)))
  exact (finrank_mono hl).trans ((dim_join _ _).trans
    (Nat.add_le_add ((dim_join _ _).trans (Nat.add_le_add (dim_line_le _) (dim_line_le _)))
    (dim_line_le _)))

end

variable {v : V F₃} {w : I → Product} {g : I → V F₃}
    {z : Product} {l : Axis} {R : M F₃}

theorem rank_on_ray (h : X ∈ F₃ ∙ R) (hx : X ≠ 0) : R.rank ≤ X.rank := by
  obtain ⟨t,ht⟩ := mem_span_singleton.mp h
  have ht0 : t ≠ 0 := by intro h;apply hx;rw [← ht,h,zero_smul]
  have hl : R ∈ byCols (cPart X) := by
    rw [← Submodule.smul_mem_iff _ ht0,ht]
    exact columns _
  exact (rank_le_cols hl).trans (cPart_dim _).le

theorem Pattern.at_most_two (hp : Pattern v z) (hz : z.2 ≠ 0)
    (ht : z.2 ∈ F₃ ∙ R) (hr : 2 ≤ R.rank) (hl : R l = 0) : v l = 0 := by
  by_contra he
  have := hr.trans ((rank_on_ray ht hz).trans (hp.low_rank (row_zero ht hl) he))
  contradiction

theorem Pattern.solo (hp : Pattern v z) (hz : z.2 ≠ 0)
    (ht : z.2 ∈ F₃ ∙ R) (h₁ : R (l+1) = 0) (h₂ : R (l+2) = 0) :
    v (l+1) = 0 ∨ v (l+2) = 0 := by
  by_contra! h
  have hr₁ := row_zero ht h₁
  have hr₂ := row_zero ht h₂
  obtain ⟨F,hs,_,hr⟩ := hp
  have ha := (smul_eq_zero.mp ((hr _).symm.trans hr₁)).resolve_left h.1
  have hb := (smul_eq_zero.mp ((hr _).symm.trans hr₂)).resolve_left h.2
  have hc := hs l
  rw [ha,hb,add_zero,add_zero] at hc
  exact hz (row_ext (l := l) (by rw [hr,hc,smul_zero];rfl) hr₁ hr₂)

def Rich (w : I → Product) (s : Set I) :=
  ∀ l, ∃ X ∈ hull (residues w) s, X l ≠ 0

def silent (g : I → V F₃) (s : Set I) (l : Axis) := {i ∈ mixedSet g s | g i l = 0}

theorem narrow_line (hd : finrank F₃ S ≤ 1) (hx : X ∈ S) (hx0 : X ≠ 0) :
    S ≤ F₃ ∙ X :=
  (Submodule.eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr hx)
    (by rw [finrank_span_singleton hx0];exact hd)).ge

omit [Fintype I] in
theorem narrow_at (hd : width (residues w) s ≤ 2) (hr : Rich w s) (l : Axis) :
    finrank F₃ (hull (residues w) s ⊓ (rowAt l).ker : Family F₃) ≤ 1 := by
  obtain ⟨X,hx,hx'⟩ := hr l
  have ht : hull (residues w) s ⊓ (rowAt l).ker < hull (residues w) s :=
    lt_of_le_not_ge inf_le_left (fun h => hx' (h hx).2)
  have := finrank_lt_finrank_of_lt ht
  unfold width at hd
  omega

namespace Round

variable (h : Round w g s)
include h

omit [Fintype I]

theorem silent_two (hd : width (residues w) s ≤ 2) (hr : Rich w s) (l : Axis) :
    score w (silent g s l) ≤ 2 := by
  by_cases he : ∀ i ∈ silent g s l, w i = 0
  · rw [score_zero he];decide
  push Not at he
  obtain ⟨i,hi,hi'⟩ := he
  have ht (i) (hi : i ∈ silent g s l) :
      (w i).2 ∈ hull (residues w) s ⊓ (rowAt l).ker := by
    refine ⟨mem_hull (residues w) hi.1.1,?_⟩
    obtain ⟨_,_,_,hr⟩ := h.pattern i hi.1.1
    change (w i).2 l = 0
    rw [hr,hi.2,zero_smul]
  have hl := narrow_line (narrow_at hd hr l) (ht i hi) ((h.pattern i hi.1.1).nonzero hi.1.2 hi')
  exact score_pair (g := g) (l := l) (R := (w i).2) fun j hj _ =>
    ⟨h.pattern j hj.1.1,hj.1.2,hj.2,hl (ht _ hj)⟩

theorem without_low (hd : width (residues w) s ≤ 2) (hr : Rich w s)
    (hn : ∀ R ∈ hull (residues w) s, R ≠ 0 → 2 ≤ R.rank) :
    score w (mixedSet g s) ≤ 7 := by
  have hl := hull_mono (residues w) (show mixedSet g s ⊆ s from fun _ hi => hi.1)
  apply strand_seven hl hd (fun _ hi => (h.pattern _ hi.1).nonzero hi.2) hr
  intro R hR hR0
  by_cases he : ∀ j, R j ≠ 0
  · exact (h.full_score he).trans (Nat.le_add_right _ _)
  push Not at he
  obtain ⟨l,hl⟩ := he
  have ht : score w (strand w (mixedSet g s) R) ≤ 2 := by
    refine score_pair (g := g) (l := l) (R := R) fun i hi hi' => ?_
    have hp := h.pattern i hi.1.1
    exact ⟨hp,hi.1.2,hp.at_most_two (hp.nonzero hi.1.2 hi') hi.2 (hn R hR hR0) hl,hi.2⟩
  have hh : 1 ≤ ∑ j : Axis, if R j = 0 then 1 else 0 := by
    have := single_le_sum (f := fun j => (if R j = 0 then 1 else 0 : ℕ))
      (fun _ _ => Nat.zero_le _) (mem_univ l)
    simpa [hl] using this
  omega

theorem twin (h₁ : R (l+1) ≠ 0) (h₂ : R (l+2) ≠ 0) :
    score w (strand w (mixedSet g s) R) ≤ 3 := by
  refine score_triple (g := g) (l := l) (R := R) fun i hi hi' => ?_
  have hp := h.pattern i hi.1.1
  have hn := hp.nonzero hi.1.2 hi'
  exact ⟨hp,hp.at_row (row_nonzero hi.2 hn h₁),hp.at_row (row_nonzero hi.2 hn h₂),hi.2⟩

end Round

end

section

variable {I : Type} [inst : Fintype I] {a b c : I → M F₃} {S T : Family F₃}
    {X Y : M F₃} {s t : Set I} {i j : I}
variable {w : I → Product} {g : I → V F₃}
    {l : Axis} {R : M F₃}

def CanMiss (w : I → Product) (g : I → V F₃) (s : Set I) (l : Axis) :=
  ∃ i ∈ mixedSet g s, w i ≠ 0 ∧ g i l = 0

def Misses (w : I → Product) (g : I → V F₃) (s : Set I) (l : Axis) :=
  ∀ i ∈ mixedSet g s, w i ≠ 0 → g i (l+1) = 0 ∨ g i (l+2) = 0

namespace Round

variable (h : Round w g s)
include h

omit [Fintype I]

theorem some_mixed (ht : 1 ≤ score w (mixedSet g s)) :
    ∃ R ∈ hull (residues w) s, R ≠ 0 := by
  by_contra! hno
  have he : ∀ i ∈ mixedSet g s, w i = 0 := by
    intro i hi
    by_contra he
    exact (h.pattern _ hi.1).nonzero hi.2 he (hno _ (mem_hull (residues w) hi.1))
  rw [score_zero he] at ht
  omega

theorem single_row (ht : 4 ≤ score w (mixedSet g s)) (hr : hull (residues w) s ≤ F₃ ∙ R)
    (hr0 : R ≠ 0) : ∃ l : Axis, Misses w g s l := by
  have hx : mixedSet g s ⊆ strand w (mixedSet g s) R := by
    intro i hi
    exact ⟨hi,hr (mem_hull (residues w) hi.1)⟩
  have hh (l : Axis) (h₁ : R (l+1) ≠ 0) : R (l+2) = 0 := by
    by_contra h₂
    exact (by decide : ¬ 4 ≤ 3) (ht.trans ((score_mono w hx).trans (h.twin h₁ h₂)))
  obtain ⟨l,hl⟩ : ∃ l : Axis, R l ≠ 0 := by
    by_contra! hn
    exact hr0 (Matrix.ext fun i j => congrFun (hn i) j)
  have h₁ := hh (l+2) (by rwa [last_next])
  rw [last_last] at h₁
  have h₂ : R (l+2) = 0 := by
    by_contra he
    exact hl (by simpa only [next_last] using hh (l+1) (by rwa [next_next]))
  refine ⟨l,fun i hi hi' => ?_⟩
  have hp := h.pattern i hi.1
  exact hp.solo (hp.nonzero hi.2 hi') (hx hi).2 h₁ h₂

theorem narrow_mixed (ht : 4 ≤ score w (mixedSet g s)) (hd : width (residues w) s ≤ 1) :
    score w (mixedSet g s) ≤ 4 ∧ ∃ l, Misses w g s l ∧
      CanMiss w g s (l+1) ∧ CanMiss w g s (l+2) := by
  obtain ⟨R,hr,hr0⟩ := h.some_mixed (by omega)
  have hl := narrow_line hd hr hr0
  obtain ⟨l,hm⟩ := h.single_row ht hl hr0
  have he (j) : score w (silent g s j) ≤ 2 :=
    score_pair (g := g) (l := j) (R := R) (fun _ hi _ =>
      ⟨h.pattern _ hi.1.1,hi.1.2,hi.2,hl (mem_hull (residues w) hi.1.1)⟩)
  have hh := score_two (w := w) (s := mixedSet g s) (t := silent g s (l+1))
    (u := silent g s (l+2)) (fun i hi hi' =>
      (hm i hi hi').imp (fun h => ⟨hi,h⟩) (fun h => ⟨hi,h⟩))
  have hs (j) (h' : ¬ CanMiss w g s j) : score w (silent g s j) = 0 :=
    score_zero fun i hi => by_contra fun he => h' ⟨i,hi.1,he,hi.2⟩
  have := he (l+1)
  have := he (l+2)
  exact ⟨by omega,l,hm,by by_contra h;have := hs (l+1) h;omega,
    by by_contra h;have := hs (l+2) h;omega⟩

include inst

theorem two_dimensions (ht : 9 + width (residues w) s ≤ score w s)
    (hd : width (residues w) s ≤ 2) :
    width (residues w) s = 2 ∧ 8 ≤ score w (mixedSet g s) := by
  have := h.split
  by_cases hn : width (residues w) s ≤ 1
  · have := (h.narrow_mixed (by omega) hn).1
    omega
  omega

theorem one_dimension (ht : 6 + width (residues w) s ≤ score w s)
    (hd : width (residues w) s ≤ 1) :
    width (residues w) s = 1 ∧ ∃ l, Misses w g s l ∧
      CanMiss w g s (l+1) ∧ CanMiss w g s (l+2) := by
  have := h.split
  obtain ⟨R,hr,hr0⟩ := h.some_mixed (by omega)
  have hh : 1 ≤ width (residues w) s := (finrank_span_singleton hr0).ge.trans
    (finrank_mono ((span_singleton_le_iff_mem _ _).mpr hr))
  exact ⟨by omega,(h.narrow_mixed (by omega) hd).2⟩

end Round

end

variable {I : Type} [Fintype I] {a b c : I → M F₃} {S T : Family F₃}
    {X Y : M F₃} {s t : Set I} {i j : I}

section

variable {w : I → Product} {g : I → V F₃}
    {l : Axis} {R : M F₃}

namespace Round

variable (h : Round w g s)
include h

omit [Fintype I] in
theorem missed_row (hr : Rich w s) (hd : width (residues w) s ≤ 2)
    (hx : R ∈ hull (residues w) s) (hx0 : R ≠ 0) {f : RowMap}
    (hf : onRows f R = 0) (hm : CanMiss (onBoth f ∘ w) g s l) :
    R l ≠ 0 := by
  intro hl
  obtain ⟨i,hi,hi',he⟩ := hm
  have hh : R ∈ hull (residues w) s ⊓ (rowAt l).ker := ⟨hx,hl⟩
  have hz : (w i).2 ∈ hull (residues w) s ⊓ (rowAt l).ker := by
    refine ⟨mem_hull (residues w) hi.1,?_⟩
    obtain ⟨_,_,_,hc⟩ := h.pattern i hi.1
    change (w i).2 l = 0
    rw [hc,he,zero_smul]
  obtain ⟨t,ht⟩ := mem_span_singleton.mp (narrow_line (narrow_at hd hr l) hh hx0 hz)
  apply ((h.project f).pattern i hi.1).nonzero hi.2 hi'
  change onRows f (w i).2 = 0
  rw [← ht,map_smul,hf,smul_zero]

theorem rank_one (hr : Rich w s) (hd : width (residues w) s ≤ 2)
    (hs : Supplies w s) (hx : R ∈ hull (residues w) s) (hR : R.rank = 1) :
    score w (mixedSet g s) ≤ 7 := by
  obtain ⟨f,hf,hf',hd'⟩ := hs.project_line hx hR hd
  have hm := h.project f
  obtain ⟨ht,l,hl,h₁,h₂⟩ := hm.one_dimension hf' hd'
  have hx0 : R ≠ 0 := by intro h;rw [h,rank_zero] at hR;contradiction
  have he : onRows f R = 0 := by
    rw [← LinearMap.mem_ker,onRows_ker,hf]
    exact row_space _
  have hr₁ := h.missed_row hr hd hx hx0 he h₁
  have hr₂ := h.missed_row hr hd hx hx0 he h₂
  have hh : score w (mixedSet g s) ≤ score w (strand w (mixedSet g s) R) +
      score w (silent g s (l+1) ∪ silent g s (l+2)) := by
    refine score_two fun i hi _ => ?_
    by_cases hz : (onBoth f ∘ w) i = 0
    · exact Or.inl ⟨hi,projected_kernel hx hx0 hd f he ht (mem_hull (residues w) hi.1)
        (congrArg Prod.snd hz)⟩
    exact Or.inr ((hl i hi hz).imp (fun h => ⟨hi,h⟩) (fun h => ⟨hi,h⟩))
  exact hh.trans (Nat.add_le_add (h.twin hr₁ hr₂) ((score_union _ _ _).trans
    (Nat.add_le_add (h.silent_two hd hr (l+1)) (h.silent_two hd hr (l+2)))))

theorem impossible (hr : Rich w s) (hs : Supplies w s) (hn : s.ncard ≤ 11) : False := by
  have hd := hs.narrow hn
  have ht := (h.two_dimensions hs.lower hd).2
  by_cases he : ∃ R ∈ hull (residues w) s, R.rank = 1
  · obtain ⟨R,hx,hR⟩ := he
    have := h.rank_one hr hd hs hx hR
    omega
  push Not at he
  have := h.without_low hd hr (fun R hx hx0 => by
    have := rank_nonzero hx0
    have := he R hx
    omega)
  omega

end Round

end

section

variable {x y : V F₃} {g : I → V F₃}

def off (v : V F₃) : Prop := v 0 ≠ 0 ∨ v 1 ≠ 0
abbrev zeroPair (u v : F₃) (w : V F₃) : Prop := u * w 0 + v * w 1 = 0

def lane (g : I → V F₃) (s : Set I) (u v : F₃) : Set I :=
  {i ∈ s | zeroPair u v (g i)}

def countHit (u v : F₃) (x : V F₃) : ℕ := if zeroPair u v x then 1 else 0

theorem hit_total (hx : off x) :
    countHit 1 0 x + countHit 0 1 x + countHit 1 1 x + countHit 1 (-1) x = 1 := by
  unfold off at hx
  simpa only [countHit,zeroPair] using
    (by decide : ∀ a b : F₃, (a ≠ 0 ∨ b ≠ 0) →
      (if 1*a + 0*b = 0 then 1 else 0 : ℕ) + (if 0*a + 1*b = 0 then 1 else 0) +
      (if 1*a + 1*b = 0 then 1 else 0) + (if 1*a + (-1)*b = 0 then 1 else 0) = 1) _ _ hx

theorem cover_lanes (g : I → V F₃) (s : Set I) :
    s.ncard ≤ (lane g s 1 0).ncard + (lane g s 0 1).ncard +
      (lane g s 1 1).ncard + (lane g s 1 (-1)).ncard := by
  have he : s ⊆ lane g s 1 0 ∪ lane g s 0 1 ∪ lane g s 1 1 ∪ lane g s 1 (-1) := by
    intro i hi
    simp only [Set.mem_union,lane,Set.mem_ofPred_eq,hi,true_and,zeroPair]
    exact (by decide : ∀ a b : F₃, ((1*a + 0*b = 0 ∨ 0*a + 1*b = 0) ∨
      1*a + 1*b = 0) ∨ 1*a + (-1)*b = 0) _ _
  refine (Set.ncard_mono he).trans ((Set.ncard_union_le _ _).trans (Nat.add_le_add_right ?_ _))
  exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _)

end

section

variable {D : Axis → M F₃} {p q : V F₃} {g : I → V F₃} {u v : F₃}

def offSet (g : I → V F₃) (s : Set I) := {i ∈ s | off (g i)}

structure Duo (w : I → Product) (g B : I → V F₃) (s : Set I) : Prop where
  size : s.ncard ≤ 11
  supplies : Supplies w s
  output : ∀ i, (w i).1 2 = g i 2 • B i
  row0 : ∀ i, (w i).2 0 = g i 0 • B i
  row1 : ∀ i, (w i).2 1 = g i 1 • B i
  visible : ∀ i ∈ s, B i = 0 → g i 2 ≠ 0 → (w i).2 = 0 → w i = 0
  exc : (s \ offSet g s).ncard ≤ 1
  weight : ∀ u v : F₃, (u ≠ 0 ∨ v ≠ 0) → (lane g s u v).ncard ≤ 4
  pair : ∀ u v : F₃, (u ≠ 0 ∨ v ≠ 0) → {i ∈ lane g s u v | g i 2 = 0}.ncard ≤ 1

variable (h : Frame a b c s S) (ht : Triad S D ![p,p,q]) (hp : Apart F₃ p q)
include h ht hp

theorem duo_test (hu : u ≠ 0 ∨ v ≠ 0) :
    ∃ X ∈ S, X.rank = 1 ∧ Apart F₃ X (D 2) ∧
      ∀ i, i ∉ seen a X ↔ zeroPair u v (pointValues a D i) := by
  let X := u • D 0 + v • D 1
  have hx : X ∈ S := add_mem (smul_mem _ _ (ht.mem _)) (smul_mem _ _ (ht.mem _))
  have hl : X ∈ byCols (F₃ ∙ p) :=
    add_mem (smul_mem _ _ (ht.columns 0)) (smul_mem _ _ (ht.columns 1))
  have hx0 : X ≠ 0 := by
    intro he
    have := (ht.apart h.dim (by decide : (0 : Axis) ≠ 1)).cancel _ _ he
    exact hu.elim (fun h => h this.1) (fun h => h this.2)
  have hr := rank_nonzero hx0
  have he := (rank_le_cols hl).trans (dim_line_le p)
  refine ⟨X,hx,by omega,⟨hx0,?_⟩,?_⟩
  · intro hm
    have hh := (span_singleton_le_iff_mem _ _).mpr hl hm
    have hc := cPart_le.mpr hh
    rw [ht.parts] at hc
    exact hp.2 (hc (mem_span_singleton_self _))
  intro i
  rw [seen,Set.mem_ofPred_eq,not_not]
  unfold X
  rw [Matrix.mul_add,trace_add,Matrix.mul_smul,Matrix.mul_smul,trace_smul,trace_smul]
  rfl

theorem duo_data : ∃ w g B, Duo w g B s := by
  obtain ⟨u,hup,huq⟩ := hp.dual_first
  obtain ⟨v,hvq,hvp⟩ := hp.symm.dual_first
  rw [dotProduct_comm] at hup huq hvq hvp
  let f : Axis → V F₃ := ![u,u,v]
  let k : Axis → V F₃ := ![v,v,u]
  let w := diagList a c D f k
  let g := pointValues a D
  let B (i : I) := v ᵥ* c i
  have hf (j : Axis) : f j ⬝ᵥ ![p,p,q] j ≠ 0 := by
    fin_cases j <;> simp [f,hup,hvq]
  have hk (j : Axis) : k j ⬝ᵥ ![p,p,q] j = 0 := by
    fin_cases j <;> simp [k,hvp,huq]
  refine ⟨w,g,B,h.size,ht.supplies h hf hk,fun _ => rfl,fun _ => rfl,fun _ => rfl,
    ?_,?_,?_,?_⟩
  · intro i _ hB hg hr
    have hu : u ᵥ* c i = 0 :=
      (smul_eq_zero.mp (show g i 2 • (u ᵥ* c i) = 0 from congrArg (fun Z : M F₃ => Z 2) hr)).resolve_left hg
    refine Prod.ext (Matrix.ext ?_) hr
    intro j l
    change (g i j • (f j ᵥ* c i)) l = 0
    change v ᵥ* c i = 0 at hB
    fin_cases j <;> simp [f,hu,hB]
  · refine (Set.ncard_mono ?_).trans (ht.inactive_pair h (by decide : (0 : Axis) ≠ 1))
    intro i hi
    have he : ¬ off (g i) := fun he => hi.2 ⟨hi.1,he⟩
    unfold off at he
    push Not at he
    exact ⟨hi.1,he⟩
  · intro u v hu
    obtain ⟨X,hx,hr,_,he⟩ := duo_test h ht hp hu
    have hh := Set.ncard_sdiff_add_ncard_of_subset (show seen a X ∩ s ⊆ s from Set.inter_subset_right)
    have hm : lane g s u v ⊆ s \ (seen a X ∩ s) :=
      fun i hi => ⟨hi.1,fun h => ((he i).mpr hi.2) h.1⟩
    have := Set.ncard_mono hm
    have := (h.dyad _ hx hr).1
    have := h.size
    omega
  intro u v hu
  obtain ⟨X,hx,hr,hxy,he⟩ := duo_test h ht hp hu
  let T := F₃ ∙ X ⊔ F₃ ∙ D 2
  have hl : T ≤ S := sup_le ((span_singleton_le_iff_mem _ _).mpr hx)
    ((span_singleton_le_iff_mem _ _).mpr (ht.mem 2))
  have hx' : X ∈ T := mem_sup_left (mem_span_singleton_self _)
  have hy : D 2 ∈ T := mem_sup_right (mem_span_singleton_self _)
  have hw := h.pair T hl hxy.dim ⟨_,hx',_,hy,hxy,hr,ht.dy 2⟩
  rw [← hxy.seen_union hxy.dim hx' hy] at hw
  refine (Set.ncard_mono ?_).trans hw
  exact fun i hi => ⟨hi.1.1,fun h => h.elim ((he i).mpr hi.1.2) (fun h => h hi.2)⟩

end

section

variable {w : I → Product} {g B : I → V F₃} {P : Lines F₃}

omit [Fintype I] in
theorem Supplies.full_row (h : Supplies w s) (j : Axis) (hp : ∀ i ∈ s, (w i).1 j ∈ P) :
    3 ≤ finrank F₃ P := by
  let f := (rowAt j).comp (LinearMap.fst F₃ (M F₃) (M F₃))
  have hl : products w s ≤ P.comap f := products_le.mpr hp
  have he : (⊤ : Lines F₃) ≤ P := by
    intro x _
    let X : M F₃ := Matrix.of fun _ => x
    exact hl (h X)
  exact (by rw [finrank_top,dimV] : 3 ≤ finrank F₃ (⊤ : Lines F₃)).trans (finrank_mono he)

namespace Duo

variable (h : Duo w g B s)
include h

omit [Fintype I] in
theorem full (hp : ∀ i ∈ s, B i ∈ P) : 3 ≤ finrank F₃ P := by
  refine h.supplies.full_row 2 fun i hi => ?_
  rw [h.output]
  exact smul_mem _ _ (hp i hi)

theorem spread (hp : ∀ i ∈ offSet g s, B i ∈ P) : 2 ≤ finrank F₃ P := by
  let E := B '' (s \ offSet g s)
  have he : finrank F₃ (span F₃ E) ≤ 1 := by
    have := finrank_span_le_card (R := F₃) E
    rw [← Set.ncard_eq_toFinset_card'] at this
    exact this.trans ((Set.ncard_image_le (f := B) (s := s \ offSet g s)).trans h.exc)
  have ht : 3 ≤ finrank F₃ (P ⊔ span F₃ E : Lines F₃) := by
    refine h.full (fun i hi => ?_)
    by_cases hz : i ∈ offSet g s
    · exact mem_sup_left (hp _ hz)
    exact mem_sup_right (subset_span (Set.mem_image_of_mem B ⟨hi,hz⟩))
  have := ht.trans (dim_join P (span F₃ E))
  omega

theorem picks : ∃ i ∈ offSet g s, ∃ j ∈ offSet g s, Apart F₃ (B i) (B j) := by
  obtain ⟨i,hi,hi'⟩ : ∃ i ∈ offSet g s, B i ≠ 0 := by
    by_contra! hno
    have hh := h.spread (P := ⊥) hno
    rw [finrank_bot] at hh
    omega
  refine ⟨i,hi,?_⟩
  by_contra! hno
  have hh := (h.spread (P := F₃ ∙ B i) (fun j hj => by
    by_contra he;exact hno j hj ⟨hi',he⟩)).trans (dim_line_le (B i))
  omega

variable (hi : i ∈ offSet g s) (hj : j ∈ offSet g s) (hb : Apart F₃ (B i) (B j))
include hi hj hb

omit [Fintype I] in
theorem cancel {d e : F₃} (hu : (d • (w i).2 + e • (w j).2) 0 = 0)
    (hv : (d • (w i).2 + e • (w j).2) 1 = 0) : d = 0 ∧ e = 0 := by
  change d • (w i).2 0 + e • (w j).2 0 = 0 at hu
  change d • (w i).2 1 + e • (w j).2 1 = 0 at hv
  rw [h.row0,h.row0,smul_smul,smul_smul] at hu
  rw [h.row1,h.row1,smul_smul,smul_smul] at hv
  obtain ⟨hd,he⟩ := hb.cancel _ _ hu
  obtain ⟨hd',he'⟩ := hb.cancel _ _ hv
  exact ⟨hi.2.elim (fun h => (mul_eq_zero.mp hd).resolve_right h)
    (fun h => (mul_eq_zero.mp hd').resolve_right h),hj.2.elim
    (fun h => (mul_eq_zero.mp he).resolve_right h)
    (fun h => (mul_eq_zero.mp he').resolve_right h)⟩

omit [Fintype I] in
theorem apart : Apart F₃ (w i).2 (w j).2 := by
  have hc (d e : F₃) (he : d • (w i).2 + e • (w j).2 = 0) := h.cancel hi hj hb
    (d := d) (e := e) (by rw [he];rfl) (by rw [he];rfl)
  constructor
  · intro he
    exact one_ne_zero (hc 1 0 (by rw [he,smul_zero,zero_smul,zero_add])).1
  intro he
  obtain ⟨d,hd⟩ := mem_span_singleton.mp he
  exact one_ne_zero (hc (-d) 1 (by rw [neg_smul,hd,one_smul,neg_add_cancel])).2

theorem width_two : width (residues w) s = 2 := by
  have hl := sup_le ((span_singleton_le_iff_mem _ _).mpr (mem_hull (residues w) hi.1))
    ((span_singleton_le_iff_mem _ _).mpr (mem_hull (residues w) hj.1))
  exact le_antisymm (h.supplies.narrow h.size) ((h.apart hi hj hb).dim.ge.trans (finrank_mono hl))

theorem express {k : I} (hk : k ∈ s) :
    ∃ d e : F₃, (w k).2 = d • (w i).2 + e • (w j).2 :=
  (h.apart hi hj hb).expand (A := hull (residues w) s) (h.width_two hi hj hb)
    (mem_hull _ hi.1) (mem_hull _ hj.1) (mem_hull _ hk)

/-- The two independent output rows already distinguish every residue.
The linear combination of rows cutting out a pencil direction kills
both coefficients unless that direction passes through one of the
two chosen evaluations. -/
theorem lane_zero {u v : F₃} (hi' : ¬ zeroPair u v (g i)) (hj' : ¬ zeroPair u v (g j))
    {k : I} (hk : k ∈ offSet g s) (h0 : zeroPair u v (g k)) : g k 2 = 0 := by
  obtain ⟨d,e,hd⟩ := h.express hi hj hb hk.1
  let L (M : M F₃) := u • M 0 + v • M 1
  have he (l) : L (w l).2 = (u * g l 0 + v * g l 1) • B l := by
    simp only [L,h.row0,h.row1,smul_smul,add_smul]
  have hc : L (w k).2 = d • L (w i).2 + e • L (w j).2 := by
    rw [hd];unfold L
    change u • (d • (w i).2 0 + e • (w j).2 0) +
      v • (d • (w i).2 1 + e • (w j).2 1) = _
    simp only [smul_add,smul_smul]
    rw [mul_comm u d,mul_comm u e,mul_comm v d,mul_comm v e,add_add_add_comm]
  unfold zeroPair at h0
  rw [he,he,he,h0,zero_smul,smul_smul,smul_smul] at hc
  obtain ⟨h₁,h₂⟩ := hb.cancel _ _ hc.symm
  have hd0 := (mul_eq_zero.mp h₁).resolve_right hi'
  have he0 := (mul_eq_zero.mp h₂).resolve_right hj'
  rw [hd0,he0,zero_smul,zero_smul,zero_add] at hd
  have hn := h.supplies.uses h.size (h.width_two hi hj hb).ge hk.1
  by_contra ht
  apply hn
  refine h.visible _ hk.1 ?_ ht hd
  rcases hk.2 with hg | hg
  · exact (smul_eq_zero.mp ((h.row0 k).symm.trans (congrArg (fun Z : M F₃ => Z 0) hd))).resolve_left hg
  exact (smul_eq_zero.mp ((h.row1 k).symm.trans (congrArg (fun Z : M F₃ => Z 1) hd))).resolve_left hg

/-- Each of the four directions accounts for at most one position,
apart from at most two directions. Count the positions missed by both
dyads against the capacity of each of those two directions. -/
theorem lane_bound (u v : F₃) (hu : u ≠ 0 ∨ v ≠ 0) :
    (lane g (offSet g s) u v).ncard ≤
      1 + (3 - (s \ offSet g s).ncard) * countHit u v (g i) +
        (3 - (s \ offSet g s).ncard) * countHit u v (g j) := by
  have ht : s \ offSet g s ⊆ lane g s u v := by
    intro k hk
    have hn : ¬ off (g k) := fun h => hk.2 ⟨hk.1,h⟩
    unfold off at hn
    push Not at hn
    exact ⟨hk.1,by simp [zeroPair,hn.1,hn.2]⟩
  have hl : lane g (offSet g s) u v ⊆ lane g s u v \ (s \ offSet g s) :=
    fun _ hk => ⟨⟨hk.1.1,hk.2⟩,fun h => h.2 hk.1⟩
  have := Set.ncard_sdiff_add_ncard_of_subset ht
  have := Set.ncard_mono hl
  have := h.weight u v hu
  by_cases hx : zeroPair u v (g i)
  · have : countHit u v (g i) = 1 := ite_eq_left hx
    rw [this,mul_one];omega
  by_cases hy : zeroPair u v (g j)
  · have : countHit u v (g j) = 1 := ite_eq_left hy
    rw [this,mul_one];omega
  have hs : lane g (offSet g s) u v ⊆ {k ∈ lane g s u v | g k 2 = 0} :=
    fun _ hk => ⟨⟨hk.1.1,hk.2⟩,h.lane_zero hi hj hb hx hy hk.1 hk.2⟩
  have := (Set.ncard_mono hs).trans (h.pair u v hu)
  omega

omit i j hi hj hb in
theorem impossible : False := by
  obtain ⟨i,hi,j,hj,hb⟩ := h.picks
  have := h.width_two hi hj hb
  have := h.supplies.lower.trans (score_le w s)
  have := Set.ncard_sdiff_add_ncard_of_subset (show offSet g s ⊆ s from fun _ hi => hi.1)
  have := h.exc
  have := cover_lanes g (offSet g s)
  have := h.lane_bound hi hj hb 1 0 (by decide)
  have := h.lane_bound hi hj hb 0 1 (by decide)
  have := h.lane_bound hi hj hb 1 1 (by decide)
  have := h.lane_bound hi hj hb 1 (-1) (by decide)
  have hx := congrArg ((3 - (s \ offSet g s).ncard) * ·) (hit_total hi.2)
  have hy := congrArg ((3 - (s \ offSet g s).ncard) * ·) (hit_total hj.2)
  simp only [mul_add,mul_one] at hx hy
  omega

end Duo

theorem no_duo {D : Axis → M F₃} {p q : V F₃}
    (h : Frame a b c s S) (ht : Triad S D ![p,p,q]) (hp : Apart F₃ p q) : False := by
  obtain ⟨_,_,_,hh⟩ := duo_data h ht hp
  exact hh.impossible

end

variable {D : Axis → M F₃} {p q : V F₃}

/-- Normalize the three forms vanishing on distinct short directions
so that their sum is zero. -/
theorem no_distinct (h : Frame a b c s S) (ht : Triad S D ![p,q,-(p+q)])
    (hp : Apart F₃ p q) : False := by
  obtain ⟨u,hup,huq⟩ := hp.dual_first
  obtain ⟨v,hvq,hvp⟩ := hp.symm.dual_first
  rw [dotProduct_comm] at hup huq hvq hvp
  let k : Axis → V F₃ := ![v,-u,u-v]
  let f (j : Axis) := k (j+1)
  let w := diagList a c D f k
  let g := pointValues a D
  have hh (j : Axis) : k j + k (j+1) + k (j+2) = 0 := by
    fin_cases j <;> simp [k] <;> abel
  have hf (j : Axis) : f j ⬝ᵥ ![p,q,-(p+q)] j ≠ 0 := by
    fin_cases j <;> simp [f,k,dotProduct_neg,neg_dotProduct,sub_dotProduct,dotProduct_add,
      hup,huq,hvp,hvq]
  have hk (j : Axis) : k j ⬝ᵥ ![p,q,-(p+q)] j = 0 := by
    fin_cases j <;> simp [k,dotProduct_neg,neg_dotProduct,sub_dotProduct,dotProduct_add,
      hup,huq,hvp,hvq]
  have hr : Rich w s := by
    intro j
    refine ht.residue_active h f j (hk j) ⟨j+2,?_⟩
    simpa only [f,last_next] using hf (j+2)
  have he : Round w g s := by
    refine ⟨fun i _ => ⟨fun j => k j ᵥ* c i,?_,fun _ => rfl,fun _ => rfl⟩,
      fun _ _ he => ht.inactive_pair h he⟩
    intro j
    rw [← add_vecMul,← add_vecMul,hh,zero_vecMul]
  exact he.impossible hr (ht.supplies h hf hk) h.size

theorem Frame.impossible (h : Frame a b c s S) : False := by
  obtain ⟨D,E,ht⟩ := h.basis.triad
  rcases ht.normal h.short with ⟨D,p,q,ht,hp⟩ | ⟨D,p,q,ht,hp⟩
  · exact no_duo h ht hp
  exact no_distinct h ht hp

/-- A dyad supported on nine or ten positions would give a short
triple on at least one of its two opposite sides. -/
theorem seven_side (hn : Fintype.card I ≤ 22) (h : MinBound c a b 9)
    (hx : X.rank = 1) (hw : wt c X ≤ 10) : 7 ≤ width a (seen c X) := by
  by_contra! hsmall
  have := h.nine_width hn hx
  obtain ⟨_,_,_,hf⟩ := short_frame hn h hx hw (by omega)
  exact hf.impossible

theorem eleven (hn : Fintype.card I ≤ 22) (h : MinBound a b c 9) : Heavy a 11 := by
  intro X hx
  by_contra! hw
  have ht := seven_side hn h.flip (X := Xᵀ) (by rwa [rank_transpose])
    (by rw [wt_transpose];omega)
  rw [seen_transpose,flip_width] at ht
  have := seven_side hn h hx (by omega)
  have := h.formula.factor_rank X
  omega

theorem no_nine (hn : Fintype.card I ≤ 22) (h : MinBound a b c 9) : False :=
  no_eleven hn ⟨h.formula,eleven hn h,eleven hn h.cycle,eleven hn h.cycle.cycle⟩

end

end Lemmata.MatmulRank23.Ternary.High
