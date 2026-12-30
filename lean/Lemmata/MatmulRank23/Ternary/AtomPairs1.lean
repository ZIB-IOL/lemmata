module

public import Lemmata.MatmulRank23.Ternary.TwoGroups

/-!
# Pairing the groups at an atom (1 of 2)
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

theorem AtCaps.short_side (h : AtCaps I) (hf : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank F₃ P = 2) (hl : S ≤ (byCols P)) (hd : finrank F₃ S = 3)
    (hs : active a S ⊆ s) (hm : s.ncard ≤ 11)
    (hi : ∀ X ∈ S, X.rank = 1 → wt a X = 3 → i ∈ ((seen a X))) : width c s ≤ 7 := by
  by_contra! hbig
  obtain ⟨X,hx,hr,hw⟩ : ∃ X ∈ S, X.rank = 1 ∧ wt a X = 3 := by
    by_contra he
    have := h.heavy_twelve hf hn hp hl hd.ge hs (fun A hA hA' =>
      Residual.any_weight hf hn hA' (fun hh => he ⟨_,hA,hh⟩))
    omega
  have hc := (h.block hf hp hl (Set.Subset.refl _)).1 hd.ge
  have he := Set.eq_of_subset_of_ncard_le hs (hm.trans hc)
  refine AtTall.impossible (show AtTall a b c P s S X from
    ⟨h,hf,hn,hp,hl,hd,he,hm.antisymm (he ▸ hc),hbig,hx,hr,hw,?_⟩)
  intro Y hY ha
  exact Residual.any_weight hf hn ha.ne (fun hh =>
    Set.disjoint_left.mp (h.apart_atoms hf ha hr hw hh.1 hh.2) (hi X hx hr hw) (hi Y hY hh.1 hh.2))

theorem AtAxis.few (h : AtAxis a b c Z₀ i P s u T) : ((s \ u)).ncard ≤ 3 := by
  obtain ⟨d,e,f,g,hq,hd,he,hf,hg⟩ := h.four
  have := hq.total;have := h.outside;have := Set.ncard_sdiff_add_ncard_of_subset h.sub
  have := h.at_most_four
  have := hd.zone;have := he.zone;have := hf.zone;have := hg.zone
  have := hd.dichotomy;have := he.dichotomy;have := hf.dichotomy;have := hg.dichotomy
  omega

structure AtEight (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (g : Set I) : Prop
    extends AtGroup a b c Z₀ i P s u T g where
  size : ((s \ (u \ g))).ncard = 8

namespace AtEight

variable (h : AtEight a b c Z₀ i P s u T g)
include h

theorem private_dim : readWidth a (byCols P) ((u \ g)) = 5 := by have := h.dichotomy;have := h.size;omega

theorem three : finrank F₃ (perp (hull b (u \ g))) = 3 := by
  have hh := h.estimate;dsimp only at hh
  have := h.size;have := h.private_dim;have := h.zone;have := h.at_most_three;omega

theorem eleven : (((u \ g)ᶜ)).ncard = 11 := by rw [h.with_atom,h.size]

theorem rest : ((u \ g)).ncard = 11 := by
  have := Set.ncard_sdiff_add_ncard_of_subset (show ((u \ g)) ⊆ s from Set.sdiff_subset.trans h.sub)
  have := h.size;have := h.outside;omega

theorem hits (Y : M F₃) (hr : Y.rank = 1) (hw : wt b Y = 3) : i ∈ seen b Y :=
  (show AtStar a b c Z₀ i P s u Y from ⟨h.toAtFrame,hr,hw⟩).hits

theorem short_a (hq : finrank F₃ ((leftDirs (perp (hull b (u \ g))))) ≤ 2) : width a (((u \ g)ᶜ)) ≤ 7 := by
  obtain ⟨L,hL,hl⟩ := AtCaps.in_plane hq
  exact h.caps.short_side h.formula.cycle h.length hL (left_min.mp hl) h.three
    (perp_scope b ((u \ g))) h.eleven.le (fun Y _ => h.hits Y)

theorem short_c (hq : finrank F₃ ((rightDirs (perp (hull b (u \ g))))) ≤ 2) : width c (((u \ g)ᶜ)) ≤ 7 := by
  obtain ⟨L,hL,hl⟩ := AtCaps.in_plane hq
  rw [← flip_width]
  exact h.caps.short_side h.formula.cycle.flip h.length hL
    (show turn (perp (hull b (u \ g))) ≤ byCols L from flip_subset (right_min.mp hl)) ((turn_dim _).trans h.three)
    ((flip_active _ _).le.trans (perp_scope _ _)) h.eleven.le (by
      intro A _ hr hw
      have hh := h.hits Aᵀ ((rank_transpose _).trans hr)
      rw [← wt_transpose b,transpose_transpose] at hh
      have hi := hh hw
      rwa [← seen_transpose b,transpose_transpose] at hi)

theorem left_two : 2 ≤ finrank F₃ ((leftDirs (perp (hull b (u \ g))))) := by
  by_contra hsmall
  have hh := finrank_mono (show (perp (hull b (u \ g))) ≤ byCols ((leftDirs (perp (hull b (u \ g))))) from left_min.mp le_rfl)
  rw [h.three,cols_dim] at hh
  have he : finrank F₃ ((leftDirs (perp (hull b (u \ g))))) = 1 := le_antisymm (Nat.le_of_lt_succ (lt_of_not_ge hsmall)) (Nat.le_of_mul_le_mul_left hh (show 0 < 3 by decide))
  obtain ⟨L,hl,hl'⟩ := AtCaps.in_plane (show finrank F₃ ((leftDirs (perp (hull b (u \ g))))) ≤ 2 by omega)
  obtain ⟨A,hA,h₁,h₂⟩ : ∃ A ∈ (perp (hull b (u \ g))), A.rank = 1 ∧ wt b A = 3 := by
    by_contra hn
    have := h.caps.heavy_twelve h.formula.cycle h.length hl (left_min.mp hl')
      h.three.ge (perp_scope b ((u \ g))) (fun Y hY hY' =>
        Residual.any_weight h.formula.cycle h.length hY' (fun hr => hn ⟨_,hY,hr⟩))
    have := h.eleven;omega
  obtain ⟨k,hk,hk'⟩ := Set.not_subset.mp (show ¬ (((u \ g)ᶜ)) ⊆ seen b A from fun hs => by
    have := Set.ncard_mono hs;have := h.eleven;unfold wt at *;omega)
  let V := (perp (hull b (u \ g))) ⊓ perp (hull b {k})
  have hs : active b V ⊆ (((u \ g)ᶜ)) \ {k} :=
    Set.subset_inter ((active_mono _ inf_le_left).trans (perp_scope _ _))
      ((active_mono _ inf_le_right).trans (perp_scope _ _))
  have hd : 2 ≤ finrank F₃ V := by
    have := read_sum b (perp (hull b (u \ g))) {k};have := h.three
    have := (read_le b (perp (hull b (u \ g))) {k}).trans (Set.ncard_singleton _).le
    unfold V;omega
  have hv : A ∈ V := ⟨hA,mem_perp_hull.mpr fun _ h => by rw [Set.mem_singleton_iff.mp h];exact by_contra hk'⟩
  have := (h.caps.pencil h.formula.cycle he (inf_le_left.trans (left_min.mp le_rfl))
    hd rfl).2.2 _ hv h₂
  have hu := Set.ncard_mono hs
  rw [Set.ncard_sdiff_singleton_of_mem hk,h.eleven] at hu;unfold V at hu;omega

theorem left : ((leftDirs (perp (hull b (u \ g))))) = ⊤ := by
  apply eq_top_of_finrank_eq
  have hh := Submodule.finrank_le ((leftDirs (perp (hull b (u \ g)))))
  by_contra hn
  rw [dimV] at hn hh
  have hp : finrank F₃ ((leftDirs (perp (hull b (u \ g))))) = 2 := h.left_two.antisymm' (by omega)
  have he : byCols ((leftDirs (perp (hull b (u \ g))))) ⊔ ((perp (byCols P))) = hull a (((u \ g)ᶜ)) := by
    refine eq_of_le_of_finrank_le (sup_le (h.formula.cycle.computes (perp_scope b ((u \ g)))).left_dirs
      (h.inner ▸ hull_mono a (show ((sᶜ)) ⊆ (((u \ g)ᶜ)) from fun _ hk hu => hk (h.sub hu.1)))) ?_
    have hd := finrank_sup_add_finrank_inf_eq (byCols ((leftDirs (perp (hull b (u \ g)))))) ((perp (byCols P)))
    rw [perp_cols,← rectangle,rect_dim hp,cols_dim,hp,rows_dim,h.line] at hd
    rw [perp_cols,← width]
    have := h.short_a hp.le;omega
  have ht : active a (rectangle P (normal ((leftDirs (perp (hull b (u \ g))))))) ⊆ ((u \ g)) := by
    rw [active_confined,confined,← he]
    intro A hA
    have hu : A ∈ perp (byCols ((leftDirs (perp (hull b (u \ g)))))) := by rw [perp_cols];exact hA.2
    have hv : A ∈ perp ((perp (byCols P))) := by rw [perp_perp];exact hA.1
    refine mem_perp'.mpr ?_
    rintro _ hC
    obtain ⟨B,hB,C,hC₁,rfl⟩ := Submodule.mem_sup.mp hC
    rw [add_mul,trace_add,mem_perp'.mp hu B hB,mem_perp'.mp hv C hC₁,zero_add]
  have hr : AtRay a b c Z₀ i P s u (normal ((leftDirs (perp (hull b (u \ g)))))) (active a (rectangle P (normal ((leftDirs (perp (hull b (u \ g)))))))) :=
    ⟨h.toAtFrame,normal_line hp,rfl⟩
  have := hr.twelve.trans (Set.ncard_mono ht)
  rw [h.rest] at this;omega

theorem six_zone : readWidth a (byCols P) ((s \ (u \ g))) = 6 := by
  have hh := Near.columns_bound (t := ((u \ g))) h.formula h.plane h.outer.le
  change 2 * finrank F₃ ((leftDirs (perp (hull b (u \ g))))) ≤ _ at hh
  rw [h.left,finrank_top,dimV] at hh
  have := h.low;have := h.private_dim;omega

theorem full : width a (((u \ g)ᶜ)) = 9 := by
  have he : (((u \ g)ᶜ)) = ((sᶜ)) ∪ ((s \ (u \ g))) := by have := h.sub;grind
  rw [he,h.add_inner,h.six_zone]

theorem delete (hs : ((seen a X)) ⊆ ((s \ (u \ g)))) (hw : wt a X = 7) :
    2 ≤ finrank F₃ (perp (hull b (s \ seen a X))) := by
  have hu : ((seen a X)) ⊆ s := hs.trans Set.sdiff_subset
  have hl : ((u \ g)) ⊆ ((s \ seen a X)) := fun k hk => ⟨h.sub hk.1,fun hp => (hs hp).2 hk⟩
  have := Set.ncard_sdiff_add_ncard_of_subset hu
  have := width_drop b hl
  have := h.rest;have := h.outside
  have := dim_perp_hull b ((u \ g));have := h.three;have := dim_perp_hull b ((s \ seen a X))
  unfold wt at *;omega

theorem no_row (hr : AtRow a b c Z₀ i P s u T g X) : False := by
  have ha := h.caps.pencil h.formula.cycle.flip hr.line
    (show turn (perp (hull b (s \ seen a X))) ≤ byCols ((rightDirs (perp (hull b (s \ seen a X))))) from flip_subset (right_min.mp le_rfl))
    (by rw [turn_dim,hr.dim_w]) (flip_active b (perp (hull b (s \ seen a X))))
  have he := Set.eq_of_subset_of_ncard_le (AtRow.w_support (s := s) (a := a) (X := X) (b := b))
    (hr.ten.le.trans ha.1)
  have hv := (ha.2.1 (by rw [he,hr.ten])).2
  rw [he,flip_width] at hv
  have hd := width_drop a (show ((((sᶜ) ∪ seen a X))) ⊆ (((u \ g)ᶜ)) from fun k hk hu =>
    hk.elim (fun h₀ => h₀ (h.sub hu.1)) (fun h₀ => (hr.subset h₀).2 hu))
  rw [h.full,hr.ten,h.eleven,hv] at hd;omega

theorem rank_two : ∃ X ∈ (byCols P), X.rank = 2 ∧ ((seen a X)) = ((s \ (u \ g))) := by
  obtain ⟨X,hx,hx',hs,hw⟩ := h.private_word h.private_dim.le
  have hv : wt a X ≤ 8 := (Set.ncard_mono hs).trans h.size.le
  have hg := h.formula.weight X
  have := rank_nonzero hx'
  have hn : wt a X ≠ 7 := by
    intro he
    have hh := h.delete hs he
    by_cases hr : X.rank = 2
    · have := h.seven_private hx hr he hs;omega
    exact h.no_row ⟨h.toAtGroup,hx,by omega,he,hs,hh⟩
  have hr : X.rank = 2 := by
    by_contra ht
    have := h.caps.dyad h.formula h.length (show X.rank = 1 by omega)
    omega
  exact ⟨X,hx,hr,Set.eq_of_subset_of_ncard_le hs (h.size.le.trans (show 8 ≤ wt a X by omega))⟩

theorem c_large : (byCols P) ≤ hull c ((s \ (u \ g))) := by
  obtain ⟨X,hx,hr,he⟩ := h.rank_two
  have hh := (h.formula.gives he.le).left_space
  rwa [eq_of_le_of_finrank_le (cPart_le.mpr hx) (by rw [cPart_dim,hr,h.plane])] at hh

theorem seven : 7 ≤ width c ((s \ (u \ g))) := by
  have hn : g.ncard ≠ 0 := by have := h.zone;have := h.size;have := AtAxis.few h.toAtAxis;omega
  obtain ⟨j,hj⟩ := Set.nonempty_of_ncard_ne_zero hn
  have ht := finrank_lt_finrank_of_lt (show (byCols P) < hull c ((s \ (u \ g))) from
    lt_of_le_not_ge h.c_large (fun he =>
      (h.on_zero (h.out hj)).mpr (he (mem_hull c ⟨h.out hj,fun h => h.2 hj⟩)) (h.small hj)))
  rw [h.six] at ht
  exact ht

theorem right : ((rightDirs (perp (hull b (u \ g))))) = ⊤ := by
  have hd : Z₀ ∈ perp (hull c ((s \ (u \ g)))) :=
    mem_perp_hull.mpr fun k hk => by_contra fun hp => h.seen_eq.le hp hk.1
  have ht : hull c ((s \ (u \ g))) < hull c (((u \ g)ᶜ)) := by
    refine lt_of_le_not_ge (hull_mono c (fun _ hl => hl.2)) fun he => ?_
    have hi : i ∈ (((u \ g)ᶜ)) := fun hk => h.pin (h.sub hk.1)
    exact h.seen_eq.ge h.pin (mem_perp'.mp hd _ (he (mem_hull c hi)))
  apply eq_top_of_finrank_eq
  have hh := Submodule.finrank_le ((rightDirs (perp (hull b (u \ g)))))
  by_contra hn
  rw [dimV] at hn hh
  have hw : width c ((s \ (u \ g))) < width c (((u \ g)ᶜ)) := finrank_lt_finrank_of_lt ht
  have := h.seven;have := h.short_c (by omega);omega

theorem parameters :
    finrank F₃ (perp (hull b u)) = 1 ∧ finrank F₃ ((relations a c (byCols P) T s)) + ((s \ u)).ncard = 11 ∧
      readWidth a (byCols P) g + ((s \ u)).ncard = 6 ∧ 2 ≤ ((s \ u)).ncard := by
  have := h.bounds;have := h.ceiling;have := h.at_most_one
  have := h.private_dim;have := h.six_zone
  have := AtGroup.combined (a := a) (P := P) (s := s) (u := u) (g := g)
  have := h.twice;omega

theorem zeros : readWidth a (byCols P) ((s \ u)) = ((s \ u)).ncard := by
  have hh := read_union a (byCols P) g ((s \ u))
  rw [show g ∪ ((s \ u)) = ((s \ (u \ g))) from by have := h.out;grind,h.six_zone] at hh
  have := h.parameters;have := read_le a (byCols P) ((s \ u));omega

theorem atom : ∃ B, AtStar a b c Z₀ i P s u B := by
  obtain ⟨B,hB,hb⟩ := nonzero_of_dim h.parameters.1.ge
  have he := Near.columns_bound (t := u) h.formula h.plane h.outer.le
  have hr : B.rank = 1 := by
    have hh := rank_le_cols (show B ∈ byCols (Near.dirs (perp (hull b u))) from left_min.mp le_rfl hB)
    have := rank_nonzero hb;have := AtAxis.few h.toAtAxis;have := h.zeros;omega
  have hh := h.deficiency Set.sdiff_subset ((seen_active b hB).trans h.both_sides)
  rw [h.zeros] at hh
  have := h.caps.dyad_width h.formula.cycle h.length hr;dsimp only at this
  have hv := Set.ncard_mono ((seen_active b hB).trans h.both_sides)
  have := Set.ncard_union_le ((sᶜ)) ((s \ u));have := h.inside;have := AtAxis.few h.toAtAxis
  exact ⟨B,h.toAtFrame,hr,by unfold wt;omega⟩

end AtEight

structure AtMate (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (g : Set I) (B : M F₃) : Prop
    extends AtEight a b c Z₀ i P s u T g where
  star : AtStar a b c Z₀ i P s u B

namespace AtMate

variable (h : AtMate a b c Z₀ i P s u T g B)
include h

theorem in_f (hk : k ∈ s) (hb : k ∈ seen b B) : k ∈ ((s \ u)) :=
  ⟨hk,fun hu => hb (mem_perp_hull.mp h.star.confined _ hu)⟩

theorem main : (((s \ (u \ g)) \ seen b B)) = g ∪ (((s \ u) \ seen b B)) := by
  have hh (k : I) (hk : k ∈ g) : k ∉ seen b B := fun he => (h.in_f (h.out hk) he).2 (h.small hk)
  have := h.out;grind

omit [Fintype I] h in
theorem pair : ((seen b B ∩ (s \ u))) ⊆ ((s \ (u \ g))) :=
  fun _ hk => ⟨hk.2.1,fun hp => hk.2.2 hp.1⟩

theorem six : (((s \ (u \ g)) \ seen b B)).ncard = 6 := by
  have he : (((s \ (u \ g)) \ seen b B)) = ((s \ (u \ g))) \ ((seen b B ∩ (s \ u))) := by ext k;exact ⟨fun hk => ⟨hk.1,fun ht => hk.2 ht.1⟩,
    fun hk => ⟨hk.1,fun ht => hk.2 ⟨ht,h.in_f hk.1.1 ht⟩⟩⟩
  have hh := Set.ncard_sdiff_add_ncard_of_subset (pair (s := s) (u := u) (b := b) (B := B) (g := g))
  rw [← he,h.size,h.star.pair] at hh;omega

theorem nine : (((sᶜ) ∪ ((s \ (u \ g)) \ seen b B))).ncard = 9 := by
  rw [Set.ncard_union_eq (show Disjoint sᶜ ((s \ (u \ g)) \ seen b B) from Set.disjoint_left.mpr fun _ hl hh => hl hh.1.1),h.six,h.inside]

theorem four : readWidth a (byCols P) (((s \ (u \ g)) \ seen b B)) = 4 := by
  have hw := read_union a (byCols P) (((s \ (u \ g)) \ seen b B)) ((seen b B ∩ (s \ u)))
  have he : (((s \ (u \ g)) \ seen b B)) ∪ ((seen b B ∩ (s \ u))) = ((s \ (u \ g))) := by
    refine Set.Subset.antisymm (Set.union_subset Set.sdiff_subset pair) fun k hk =>
      or_iff_not_imp_left.mpr fun hn => ?_
    have hb : k ∈ seen b B := by_contra fun hp => hn ⟨hk,hp⟩
    exact ⟨hb,h.in_f hk.1 hb⟩
  rw [he,h.six_zone] at hw
  have hh := read_union a (byCols P) g (((s \ u) \ seen b B))
  rw [← h.main] at hh
  have := h.star.pair;have := read_le a (byCols P) ((seen b B ∩ (s \ u)))
  have := read_le a (byCols P) (((s \ u) \ seen b B));have := h.parameters
  have := Set.ncard_sdiff_add_ncard_of_subset (show ((seen b B ∩ (s \ u))) ⊆ ((s \ u)) from Set.inter_subset_right)
  have he' : ((s \ u)) \ ((seen b B ∩ (s \ u))) = (((s \ u) \ seen b B)) := by grind
  rw [he'] at this;omega

theorem dim : finrank F₃ ((byCols P ⊓ perp (hull a ((s \ (u \ g)) \ seen b B)) : Family F₃)) = 2 := by
  have hh := read_sum a (byCols P) (((s \ (u \ g)) \ seen b B))
  rw [h.four,h.toAtFrame.six] at hh;omega

theorem together (ha : A ∈ ((byCols P ⊓ perp (hull a ((s \ (u \ g)) \ seen b B)) : Family F₃))) (hc : C ∈ (perp (hull b (u \ g)))) :
    seen a A ∩ seen b C ⊆ seen b B := by
  rintro k ⟨hl,hm⟩
  have hs : k ∈ ((s \ (u \ g))) := ⟨h.outer.le (seen_active a ha.1 hl),fun hr => hm (mem_perp_hull.mp hc _ hr)⟩
  exact by_contra fun hn => hl (mem_perp_hull.mp ha.2 _ ⟨hs,hn⟩)

theorem product (ha : A ∈ ((byCols P ⊓ perp (hull a ((s \ (u \ g)) \ seen b B)) : Family F₃))) (hc : C ∈ (perp (hull b (u \ g)))) : A * C ∈ byRows (rPart B) :=
  h.star.c_rows.le (hull_mono c (h.together ha hc)
    (h.formula.inter_product (Set.Subset.refl _) (Set.Subset.refl _)))

theorem spread (hc : C ∈ (perp (hull b (u \ g)))) (hy : Y ∈ ((byCols (normal (rPart B))))) (ha : A ∈ ((byRows (rightDirs (byCols P ⊓ perp (hull a ((s \ (u \ g)) \ seen b B))))))) : A * C * Y = 0 := by
  have hh : ((rightDirs (byCols P ⊓ perp (hull a ((s \ (u \ g)) \ seen b B))))) ≤ normal (cPart (C * Y)) := by
    refine right_min.mpr fun D hD => ?_
    have he : D * (C * Y) = 0 := by
      rw [← mul_assoc]
      exact perp_cols_mul (show D * C ∈ perp ((byCols (normal (rPart B)))) from
        by rw [perp_cols,normal_normal];exact h.product hD hc) hy
    refine rPart_le.mp fun q hq => normal_mem.mpr fun p hp => ?_
    rw [dotProduct_comm]
    exact normal_mem.mp (cPart_le.mpr (at_zero_cols he) hp) q hq
  rw [mul_assoc]
  exact perp_cols_mul (show A ∈ perp (byCols (cPart (C * Y))) from
    by rw [perp_cols];exact rows_sub hh ha) (columns _)

omit [Fintype I] h in
theorem reading {a : I → M F₃} (hw : 9 ≤ width a t) (S : Family F₃) :
    readWidth a S t = finrank F₃ S := by
  have hh := dim_perp_hull a t
  have hz : perp (hull a t) = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have he := read_sum a S t;rw [hz,inf_bot_eq,finrank_bot,add_zero] at he;exact he

theorem line : finrank F₃ ((rightDirs (byCols P ⊓ perp (hull a ((s \ (u \ g)) \ seen b B))))) = 1 := by
  have ht := (h.formula.cycle.computes (Set.Subset.refl (active b (perp (hull b (u \ g)))))).left_dim
  rw [h.left,finrank_top,dimV] at ht
  have hc := (h.formula.cycle.computes (Set.Subset.refl (active b (perp (hull b (u \ g)))))).right_dim
  rw [h.right,finrank_top,dimV] at hc
  have hh := AtRead.triple h.formula.cycle (W := ((byCols (normal (rPart B))))) (T := ((byRows (rightDirs (byCols P ⊓ perp (hull a ((s \ (u \ g)) \ seen b B)))))))
    (fun _ hl => hl.1.1) (Set.Subset.refl (active b (perp (hull b (u \ g))))) (by
      intro C hC Y hY A hA
      rw [trace_mul_cycle,h.spread hC hY hA,trace_zero])
  rw [reading hc,reading ht,cols_dim,rows_dim,plane_normal ((rPart_dim _).trans h.star.rank_y)] at hh
  have hw := (Set.ncard_mono (perp_scope b ((u \ g)))).trans h.eleven.le
  have hl := finrank_mono (show ((byCols P ⊓ perp (hull a ((s \ (u \ g)) \ seen b B)) : Family F₃)) ≤ ((byRows (rightDirs (byCols P ⊓ perp (hull a ((s \ (u \ g)) \ seen b B)))))) from right_min.mp le_rfl)
  rw [h.dim,rows_dim] at hl
  generalize he : finrank F₃ (rightDirs ((byCols P ⊓ perp (hull a ((s \ (u \ g)) \ seen b B))) : Family F₃)) = n at *
  by_cases hn : n ≤ 1
  · interval_cases n <;> omega
  have := Nat.mul_le_mul_left 3 (show 2 ≤ n by omega);omega

theorem exact_pencil : rectangle P ((rightDirs (byCols P ⊓ perp (hull a ((s \ (u \ g)) \ seen b B))))) = ((byCols P ⊓ perp (hull a ((s \ (u \ g)) \ seen b B)) : Family F₃)) := by
  refine (eq_of_le_of_finrank_eq (le_inf inf_le_left (right_min.mp le_rfl)) ?_).symm
  rw [h.dim,rect_dim h.plane,h.line]

theorem lower : 2 ≤ finrank F₃ ((perp (hull b (u \ g)) ⊓ byCols (normal (rightDirs (byCols P ⊓ perp (hull a ((s \ (u \ g)) \ seen b B))))) : Family F₃)) := by
  obtain ⟨q,hq,he⟩ := line_shape h.line
  obtain ⟨p,hp,hp'⟩ := nonzero_of_dim (A := P) (by rw [h.plane];decide)
  have hl : (perp (hull b (u \ g))).map (alongRow q) ≤ rPart B := by
    rintro _ ⟨C,hC,rfl⟩
    have ha : dy p q ∈ ((byCols P ⊓ perp (hull a ((s \ (u \ g)) \ seen b B)) : Family F₃)) := by
      rw [← h.exact_pencil,he]
      exact ⟨dy_cols hp _,dy_rows (mem_span_singleton_self _) _⟩
    have hh := h.product ha hC
    rw [dy,vecMulVec_mul] at hh
    exact (dy_rows_iff hp').mp hh
  have hk : (perp (hull b (u \ g))) ⊓ (alongRow q).ker ≤ ((perp (hull b (u \ g)) ⊓ byCols (normal (rightDirs (byCols P ⊓ perp (hull a ((s \ (u \ g)) \ seen b B))))) : Family F₃)) := by
    rintro C ⟨hC,hC'⟩
    refine ⟨hC,?_⟩
    change C ∈ byCols ((normal (rightDirs (byCols P ⊓ perp (hull a ((s \ (u \ g)) \ seen b B))))))
    rw [he]
    intro k z hz
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp hz
    rw [dotProduct_comm,smul_dotProduct]
    exact (congrArg (fun x : F₃ => r • x) (congrFun (show q ᵥ* C = 0 from hC') k)).trans (smul_zero _)
  have hh := finrank_mono hl
  rw [rPart_dim,h.star.rank_y] at hh
  have := dim_map (alongRow q) (perp (hull b (u \ g)))
  have := h.three;have := finrank_mono hk;omega

theorem on_pair (hk : k ∈ ((seen b B ∩ (s \ u)))) : k ∈ active a ((byCols P ⊓ perp (hull a ((s \ (u \ g)) \ seen b B)) : Family F₃)) := by
  have hh := read_drop a (byCols P) ((s \ (u \ g))) (((s \ (u \ g)) \ seen b B))
  rw [h.six_zone,h.four,show ((s \ (u \ g))) \ (((s \ (u \ g)) \ seen b B)) = ((seen b B ∩ (s \ u))) by
    ext k;constructor
    · intro hl
      have hb : k ∈ seen b B := by_contra fun hp => hl.2 ⟨hl.1,hp⟩
      exact ⟨hb,h.in_f hl.1.1 hb⟩
    · exact fun hl => ⟨pair hl,fun hn => hn.2 hl.1⟩] at hh
  by_contra hn
  have he := read_union a ((byCols P ⊓ perp (hull a ((s \ (u \ g)) \ seen b B)) : Family F₃)) (((seen b B ∩ (s \ u))) \ {k}) {k}
  rw [Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hk),
    (read_zero _ _ _).mpr (Set.singleton_subset_iff.mpr hn)] at he
  have hu := read_le a ((byCols P ⊓ perp (hull a ((s \ (u \ g)) \ seen b B)) : Family F₃)) (((seen b B ∩ (s \ u))) \ {k})
  rw [Set.ncard_sdiff_singleton_of_mem hk,h.star.pair] at hu;omega

theorem misses (hC : C ∈ ((perp (hull b (u \ g)) ⊓ byCols (normal (rightDirs (byCols P ⊓ perp (hull a ((s \ (u \ g)) \ seen b B))))) : Family F₃))) (hk : k ∈ ((seen b B ∩ (s \ u)))) : k ∉ seen b C := by
  obtain ⟨A,hA,hk'⟩ := h.on_pair hk
  have he : A * C = 0 := perp_cols_mul (show A ∈ perp (byCols ((normal (rightDirs (byCols P ⊓ perp (hull a ((s \ (u \ g)) \ seen b B))))))) from by
    rw [perp_cols,normal_normal];exact (h.exact_pencil.ge hA).2) hC.2
  have hw : width c (seen b B) = (seen b B).ncard := by
    rw [width,h.star.c_rows,rows_dim,rPart_dim,h.star.rank_y,← wt,h.star.weight_y]
  exact fun hc => (h.formula.inter_relation (h.together hA hC.1) ⟨hk',hc⟩ he).ne hw

theorem scope_w : active b ((perp (hull b (u \ g)) ⊓ byCols (normal (rightDirs (byCols P ⊓ perp (hull a ((s \ (u \ g)) \ seen b B))))) : Family F₃)) ⊆ (((sᶜ) ∪ ((s \ (u \ g)) \ seen b B))) := by
  rintro k ⟨Y,hY,hk⟩
  by_cases hs : k ∈ s
  · exact .inr ⟨⟨hs,fun hn => hk (mem_perp_hull.mp hY.1 _ hn)⟩,fun hb =>
      h.misses hY ⟨hb,h.in_f hs hb⟩ hk⟩
  exact .inl hs

theorem dim_w : finrank F₃ ((perp (hull b (u \ g)) ⊓ byCols (normal (rightDirs (byCols P ⊓ perp (hull a ((s \ (u \ g)) \ seen b B))))) : Family F₃)) = 2 := by
  have := (h.caps.block h.formula.cycle (plane_normal h.line)
    (show ((perp (hull b (u \ g)) ⊓ byCols (normal (rightDirs (byCols P ⊓ perp (hull a ((s \ (u \ g)) \ seen b B))))) : Family F₃)) ≤ byCols ((normal (rightDirs (byCols P ⊓ perp (hull a ((s \ (u \ g)) \ seen b B)))))) from inf_le_right) h.scope_w).1
  have := h.nine;have := h.lower;omega

theorem heavy_w : ∀ Y ∈ ((perp (hull b (u \ g)) ⊓ byCols (normal (rightDirs (byCols P ⊓ perp (hull a ((s \ (u \ g)) \ seen b B))))) : Family F₃)), Y ≠ 0 → 5 ≤ wt b Y := by
  intro Y hY hn
  refine Residual.any_weight h.formula.cycle h.length hn ?_
  rintro ⟨hr,hw⟩
  have hz : AtStar a b c Z₀ i P s u Y := ⟨h.toAtFrame,hr,hw⟩
  have he : F₃ ∙ Y = (perp (hull b u)) := eq_of_le_of_finrank_eq
    ((span_singleton_le_iff_mem _ _).mpr hz.confined) ((finrank_span_singleton hn).trans h.parameters.1.symm)
  obtain ⟨k,hk⟩ := Set.nonempty_of_ncard_ne_zero (show ((seen b B ∩ (s \ u))).ncard ≠ 0 by rw [h.star.pair];decide)
  exact h.misses (show B ∈ ((perp (hull b (u \ g)) ⊓ byCols (normal (rightDirs (byCols P ⊓ perp (hull a ((s \ (u \ g)) \ seen b B))))) : Family F₃)) from ((span_singleton_le_iff_mem _ _).mpr hY) (he.ge h.star.confined)) hk hk.1

theorem support : active b ((perp (hull b (u \ g)) ⊓ byCols (normal (rightDirs (byCols P ⊓ perp (hull a ((s \ (u \ g)) \ seen b B))))) : Family F₃)) = (((sᶜ) ∪ ((s \ (u \ g)) \ seen b B))) :=
  Set.eq_of_subset_of_ncard_le h.scope_w (h.nine.le.trans
    (h.caps.heavy_nine h.formula.cycle h.length h.dim_w (Set.Subset.refl _) h.heavy_w))

theorem split : ∃ U ∈ ((perp (hull b (u \ g)) ⊓ byCols (normal (rightDirs (byCols P ⊓ perp (hull a ((s \ (u \ g)) \ seen b B))))) : Family F₃)), ∃ V ∈ ((perp (hull b (u \ g)) ⊓ byCols (normal (rightDirs (byCols P ⊓ perp (hull a ((s \ (u \ g)) \ seen b B))))) : Family F₃)), U.rank = 1 ∧ V.rank = 1 ∧ Apart F₃ U V :=
  h.caps.split_nine h.formula.cycle (plane_normal h.line) inf_le_right h.dim_w h.support h.nine

end AtMate

namespace AtCaps

theorem short_cols (h : AtCaps I) (hf : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hx : X.rank = 1) (hy : Y.rank = 1) (hw : wt a X ≤ 5) (hv : wt a Y ≤ 5)
    (ha : Apart F₃ X Y) : cPart X ≠ cPart Y := by
  intro he
  have hl := sup_le ((span_singleton_le_iff_mem _ _).mpr (columns X))
    ((span_singleton_le_iff_mem _ _).mpr (show Y ∈ (byCols (cPart X)) by rw [he];exact columns _))
  have hh := h.pencil hf ((cPart_dim _).trans hx) hl ha.dim.ge
    (ha.seen_union ha.dim (mem_sup_left (mem_span_singleton_self _))
      (mem_sup_right (mem_span_singleton_self _)) a).symm
  have hi := Set.ncard_union_le ((seen a X)) (seen a Y)
  unfold wt at hw hv
  have hd := (hh.2.1 (by omega)).1
  have hm := finrank_mono (le_inf (hf.gives (Set.Subset.refl ((seen a X)))).left_space
    (show (byCols (cPart X)) ≤ hull c (seen a Y) from by rw [he];exact (hf.gives (Set.Subset.refl _)).left_space))
  rw [cols_dim,cPart_dim,hx] at hm
  have hj := finrank_sup_add_finrank_inf_eq (hull c ((seen a X))) (hull c (seen a Y))
  rw [← hull_union_eq,← width,hd,← width,← width] at hj
  have hhx := h.dyad_width hf hn hx;have hhy := h.dyad_width hf hn hy
  dsimp only at hhx hhy;omega

theorem short_rows (h : AtCaps I) (hf : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hx : X.rank = 1) (hy : Y.rank = 1) (hw : wt a X ≤ 5) (hv : wt a Y ≤ 5)
    (ha : Apart F₃ X Y) : rPart X ≠ rPart Y := by
  have ht := h.short_cols hf.flip hn ((rank_transpose _).trans hx) ((rank_transpose _).trans hy)
    ((wt_transpose _ _).le.trans hw) ((wt_transpose _ _).le.trans hv) (by
      refine ⟨by simpa using ha.1,fun hp => ?_⟩
      obtain ⟨r,hr⟩ := mem_span_singleton.mp hp
      exact ha.2 (mem_span_singleton.mpr ⟨r,by simpa using congrArg Matrix.transpose hr⟩))
  have he (A : M F₃) : cPart Aᵀ = rPart A := eq_of_le_of_finrank_eq
    (cPart_le.mpr (flip_cols.mpr (row_space _))) (by rw [cPart_dim,rPart_dim,rank_transpose])
  rwa [he X,he Y] at ht

end AtCaps

namespace AtGroup

variable (h : AtGroup a b c Z₀ i P s u T g)
include h

theorem no_loss (ht : g ⊆ t) (hk : k ∈ g) (ha : k ∈ active b (perp (hull b (u \ g)))) :
    readWidth a (byCols P) t ≤ readWidth a (byCols P) (t \ {k}) := by
  obtain ⟨Y,hY,hy⟩ := ha
  obtain ⟨_,_,_,_,_,Z,hZ,hz⟩ := h.covered
  have hh : (byCols P) ⊓ perp (hull a (t \ {k})) ≤ (byCols P) ⊓ perp (hull a t) := by
    rintro A ⟨hA,hA'⟩
    refine ⟨hA,mem_perp_hull.mpr fun l hl => ?_⟩
    by_cases hn : l = k
    · subst l
      have hs : seen c Z ∩ seen a A ⊆ g ∪ ((u \ g)) := by
        rw [Set.union_sdiff_cancel h.small]
        exact fun _ hh => h.scope.ge ⟨h.outer.le (seen_active a hA hh.2),Z,h.pencil hZ,hh.1⟩
      have he := mem_perp'.mp (h.annihilator hZ) _ (cols_sends le_rfl hA Y)
      rw [h.formula,Finset.sum_eq_single k] at he
      · exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (hz hk))).resolve_right hy
      · intro l _ hl
        by_contra hn
        obtain ⟨ht',hz'⟩ := mul_ne_zero_iff.mp hn
        obtain ⟨ha',hb'⟩ := mul_ne_zero_iff.mp ht'
        exact (hs (show l ∈ seen c Z ∩ seen a A from ⟨hz',ha'⟩)).elim
          (fun hg => ha' (mem_perp_hull.mp hA' l ⟨ht hg,hl⟩)) (fun hr => hb' (mem_perp_hull.mp hY _ hr))
      · simp
    exact mem_perp_hull.mp hA' l ⟨hl,hn⟩
  have := finrank_mono hh;have := read_sum a (byCols P) t;have := read_sum a (byCols P) (t \ {k});omega

theorem short (hx : X.rank = 1) (hs : seen b X ⊆ ((sᶜ)) ∪ t)
    (ht : t ⊆ s) (hr : t.ncard ≤ readWidth a (byCols P) t + 2)
    (ht' : g ⊆ t) (hk : k ∈ g) (ha : k ∈ active b (perp (hull b (u \ g)))) (hn : k ∉ seen b X) :
    wt b X ≤ 5 := by
  have hl : seen b X ⊆ ((sᶜ)) ∪ (t \ {k}) := fun l hl => (hs hl).imp_right fun hh =>
    ⟨hh,fun he => hn (Set.mem_singleton_iff.mp he ▸ hl)⟩
  have hh := h.deficiency (Set.sdiff_subset.trans ht) hl
  have hm := h.no_loss ht' hk ha
  have := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr (ht' hk))
  rw [Set.ncard_singleton] at this
  have hd := h.caps.dyad_width h.formula.cycle h.length hx;dsimp only at hd
  have hw := h.formula.cycle.factor_rank X;rw [hx] at hw;unfold wt at hw
  unfold wt;omega

end AtGroup

/-- A split pencil supported on a group of five, one zero and the atom. -/
structure AtSpot (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (g : Set I) (j : I) (X Y : M F₃) : Prop
    extends AtGroup a b c Z₀ i P s u T g where
  extra : j ∈ ((s \ u))
  size_g : g.ncard = 5
  rank_g : readWidth a (byCols P) g = 3
  rank_more : readWidth a (byCols P) (insert j g) = 4
  apart : Apart F₃ X Y
  x_dyad : X.rank = 1
  y_dyad : Y.rank = 1
  support : seen b X ∪ seen b Y = (((sᶜ) ∪ insert j g))
  hits : j ∈ seen b X

namespace AtSpot

variable (h : AtSpot a b c Z₀ i P s u T g j X Y)
include h

theorem size : (((sᶜ) ∪ insert j g)).ncard = 9 := by
  have hh : insert j g ⊆ s := Set.insert_subset h.extra.1 h.out
  rw [Set.ncard_union_eq (show Disjoint ((sᶜ)) (insert j g) from
    Set.disjoint_left.mpr fun _ hl hv => hl (hh hv)),h.inside,
    Set.ncard_insert_of_notMem (fun hj => h.extra.2 (h.small hj)),h.size_g]

theorem different : rPart X ≠ rPart Y := by
  intro he
  have hl := sup_le ((span_singleton_le_iff_mem _ _).mpr (row_space X))
    ((span_singleton_le_iff_mem _ _).mpr (show Y ∈ byRows (rPart X) by rw [he];exact row_space _))
  have hs := h.apart.seen_union h.apart.dim (mem_sup_left (mem_span_singleton_self _))
    (mem_sup_right (mem_span_singleton_self _)) b
  rw [h.support] at hs
  have := h.caps.pencil' h.formula.cycle ((rPart_dim _).trans h.x_dyad) hl h.apart.dim.ge hs.ge
  have := h.size;omega

theorem single (hv : seen b A ⊆ (((sᶜ) ∪ insert j g))) (hj : j ∈ seen b A) :
    c j ∈ byRows (rPart A) := by
  have hr := read_drop a (byCols P) (insert j g) g
  rw [h.rank_more,h.rank_g,show insert j g \ g = {j} by have hn : j ∉ g := fun hj => h.extra.2 (h.small hj);grind] at hr
  have hh : j ∈ active a ((byCols P) ⊓ perp (hull a g)) := by
    by_contra hn
    have := (read_zero _ _ _).mpr (Set.singleton_subset_iff.mpr hn)
    omega
  obtain ⟨U,hU,hu⟩ := hh
  rw [← perp_perp (byRows (rPart A))]
  refine mem_perp.mpr fun Z hZ => ?_
  have he := h.formula U A Z
  rw [mul_assoc,perp_cols_mul (show A ∈ perp (byCols (normal (rPart A))) from by
    rw [perp_cols,normal_normal];exact row_space _) (by rwa [perp_rows] at hZ),mul_zero,trace_zero,
    Finset.sum_eq_single_of_mem j (Finset.mem_univ _)] at he
  · exact (mul_eq_zero.mp he.symm).resolve_left (mul_ne_zero hu hj)
  intro k _ hkj
  by_contra hn
  obtain ⟨hp,_⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hp
  have hk := (hv hb).resolve_left (not_not.mpr (h.outer.le (seen_active a hU.1 ha)))
  exact ha (mem_perp_hull.mp hU.2 _ (hk.resolve_left hkj))

theorem mark : c j ∈ byRows (rPart X) := h.single (Set.subset_union_left.trans h.support.le) h.hits

theorem misses : j ∉ seen b Y := fun hj => h.formula.cycle.cycle.live22 h.length j
  (different_rulings h.x_dyad h.y_dyad h.different h.mark
    (h.single (Set.subset_union_right.trans h.support.le) hj))

theorem reach : ((rectangle P (rPart Y))) ≤ hull c g := by
  have hh := h.computes.supported_rect h.plane g
  have hy : Y ∈ perp (hull b (s \ g)) := by
    refine mem_perp_hull.mpr fun k hk => by_contra fun hn => ?_
    have hl := (h.support.le (.inr hn)).resolve_left (not_not.mpr hk.1)
    exact hk.2 (hl.resolve_left fun he => h.misses (he ▸ hn))
  exact (inf_le_inf_left _ (rows_sub (rPart_le.mpr ((right_min.mp le_rfl) hy)))).trans hh

theorem three_c (hz : g ⊆ seen c Z) (hZ : Z ∈ ((perp (byCols P)))) :
    3 ≤ readWidth c (((perp (byRows (rPart X))) ⊔ F₃ ∙ Z : Family F₃)) g := by
  obtain ⟨k,hk⟩ := Set.nonempty_of_ncard_ne_zero (show g.ncard ≠ 0 by rw [h.size_g];decide)
  let H := hull c g ⊓ perp ((perp (byRows (rPart X))))
  have hh : Disjoint ((rectangle P (rPart Y))) H := by
    refine Submodule.disjoint_def.mpr fun C hC hC' => ?_
    have he := hC'.2
    rw [perp_perp] at he
    exact different_rulings h.x_dyad h.y_dyad h.different he hC.2
  have hd : ((rectangle P (rPart Y))) ⊔ (hull c g ⊓ perp (((perp (byRows (rPart X))) ⊔ F₃ ∙ Z : Family F₃))) < hull c g := by
    refine lt_of_le_not_ge (sup_le h.reach inf_le_left) fun he => ?_
    obtain ⟨U,hU,V,hV,hu⟩ := Submodule.mem_sup.mp (he (mem_hull c hk))
    apply hz hk
    rw [← hu,add_mul,trace_add,mem_perp'.mp hZ _ hU.1,mem_perp.mp hV.2 _
      (mem_sup_right (mem_span_singleton_self _)),zero_add]
  have hv := finrank_lt_finrank_of_lt hd
  rw [← width] at hv
  have hw := finrank_sup_add_finrank_inf_eq ((rectangle P (rPart Y))) (hull c g ⊓ perp (((perp (byRows (rPart X))) ⊔ F₃ ∙ Z : Family F₃)))
  rw [(hh.mono_right (inf_le_inf_left _ (perp_anti le_sup_left))).eq_bot,finrank_bot,rect_dim h.plane,rPart_dim,h.y_dyad] at hw
  have := Splice.read_defect c (((perp (byRows (rPart X))) ⊔ F₃ ∙ Z : Family F₃)) g;omega

theorem hole : ∃ k ∈ g, k ∉ seen b X := by
  obtain ⟨_,_,_,_,_,Z,hZ,hz⟩ := h.covered
  by_contra! hfull
  have hn : j ∉ active c (((perp (byRows (rPart X))) ⊔ F₃ ∙ Z : Family F₃)) := by
    rintro ⟨U,hU,hu⟩
    obtain ⟨V,hV,D,hD,rfl⟩ := Submodule.mem_sup.mp hU
    have hh := ((span_singleton_le_iff_mem _ _).mpr (h.annihilator hZ)) hD
    exact hu (by rw [mul_add,trace_add,mem_perp'.mp hV _ h.mark,
      mem_perp'.mp hh _ ((h.on_zero h.extra.1).mp h.extra.2),zero_add])
  have hs : active b (F₃ ∙ X) ∩ active c (((perp (byRows (rPart X))) ⊔ F₃ ∙ Z : Family F₃)) ∩ active a (byCols P) ⊆ g := by
    rw [active_line]
    rintro k ⟨⟨hx,hc⟩,ha⟩
    have hh := (h.support.le (.inl hx)).resolve_left (not_not.mpr (h.outer.le ha))
    exact hh.resolve_left fun he => hn (he ▸ hc)
  have he := AtRead.triple h.formula.cycle hs (by rw [active_line];exact hfull) (by
    intro U hU V hV A hA
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp hU
    obtain ⟨M,hM,D,hD,rfl⟩ := Submodule.mem_sup.mp hV
    have hh := ((span_singleton_le_iff_mem _ _).mpr (h.annihilator hZ)) hD
    rw [trace_mul_cycle,Matrix.mul_smul,Matrix.smul_mul,trace_smul,mul_add,trace_add,
      mem_perp'.mp hh _ (cols_sends le_rfl hA X),mem_perp'.mp hM _
        (show A * X ∈ byRows (rPart X) by
          rw [← flip_cols,transpose_mul];exact cols_sends le_rfl (flip_cols.mpr (row_space _)) _),
      zero_add,smul_zero])
  have := h.three_c hz (h.annihilator hZ);have := h.rank_g;have := h.size_g;omega

theorem five_bound : wt b X ≤ 5 := by
  obtain ⟨k,hk,hk'⟩ := h.hole
  have hh : Y ∈ (perp (hull b (u \ g))) := by
    refine mem_perp_hull.mpr fun l hl => by_contra fun hn => ?_
    have ht := (h.support.le (.inr hn)).resolve_left (not_not.mpr (h.sub hl.1))
    exact hl.2 (ht.resolve_left fun he => h.misses (he ▸ hn))
  have ha := (h.support.ge (show k ∈ (((sᶜ) ∪ insert j g)) from .inr (Set.mem_insert_of_mem _ hk))).resolve_left hk'
  refine h.short h.x_dyad (Set.subset_union_left.trans h.support.le) (Set.insert_subset h.extra.1 h.out) ?_
    (Set.subset_insert _ _) hk ⟨Y,hh,ha⟩ hk'
  rw [Set.ncard_insert_of_notMem (fun hj => h.extra.2 (h.small hj)),h.size_g,h.rank_more]

theorem touches : ∃ k ∈ g, k ∈ seen b X := by
  by_contra! hno
  have hh : seen b X ⊆ ((sᶜ)) ∪ {j} := fun k hk =>
    (h.support.le (.inl hk)).imp_right fun hl => hl.resolve_right fun hg => hno k hg hk
  have hw : wt b X = 3 := by
    have := (Set.ncard_mono hh).trans (Set.ncard_union_le _ _)
    rw [h.inside,Set.ncard_singleton] at this
    have := h.caps.dyad h.formula.cycle h.length h.x_dyad;unfold wt at *;omega
  have he : AtStar a b c Z₀ i P s u X := ⟨h.toAtFrame,h.x_dyad,hw⟩
  have hv := Set.ncard_mono (show seen b X ∩ ((s \ u)) ⊆ {j} from
    fun k hk => (hh hk.1).resolve_left (not_not.mpr hk.2.1))
  rw [he.pair,Set.ncard_singleton] at hv;omega

theorem unique (h' : AtSpot a b c Z₀ i P s u T d j A C) (hd : Disjoint g d) : False := by
  obtain ⟨k,hk,hk'⟩ := h.touches
  have hn : k ∉ seen b A := by
    intro ht
    have hl := (h'.support.le (.inl ht)).resolve_left (not_not.mpr (h.out hk))
    exact Set.disjoint_left.mp hd hk (hl.resolve_left fun he => h.extra.2 (he ▸ h.small hk))
  have ha := apart_by_index h'.apart.1 hk' hn
  have he := h.caps.short_rows h.formula.cycle h.length h.x_dyad h'.x_dyad h.five_bound h'.five_bound ha
  exact h.formula.cycle.cycle.live22 h.length j (different_rulings h.x_dyad h'.x_dyad he h.mark h'.mark)

end AtSpot

namespace AtMate

variable (h : AtMate a b c Z₀ i P s u T g B)
include h

theorem extra (hf : ((s \ u)).ncard = 3) : ∃ j, (((s \ u) \ seen b B)) = {j} := by
  apply Set.ncard_eq_one.mp
  have hh := Set.ncard_sdiff_add_ncard_of_subset (show ((seen b B ∩ (s \ u))) ⊆ ((s \ u)) from Set.inter_subset_right)
  rw [h.star.pair,hf,show ((s \ u)) \ ((seen b B ∩ (s \ u))) = (((s \ u) \ seen b B)) by grind] at hh;omega

theorem spot (hf : ((s \ u)).ncard = 3) (hj : (((s \ u) \ seen b B)) = {j}) :
    ∃ X Y, AtSpot a b c Z₀ i P s u T g j X Y := by
  have hl : j ∈ ((s \ u)) := (hj.ge (Set.mem_singleton j)).1
  have he : (((s \ (u \ g)) \ seen b B)) = insert j g := by rw [h.main,hj,Set.union_comm,Set.singleton_union]
  have hg : g.ncard = 5 := by have := h.size;have := h.zone;omega
  have ha : readWidth a (byCols P) g = 3 := by have := h.parameters;omega
  have hu : readWidth a (byCols P) (insert j g) = 4 := he ▸ h.four
  obtain ⟨X,hx,Y,hy,hr,hr',hxy⟩ := h.split
  have hs := (hxy.seen_union h.dim_w hx hy b).trans h.support
  rw [he] at hs
  rcases hs.ge (show j ∈ (((sᶜ) ∪ insert j g)) from .inr (Set.mem_insert j g)) with h₁ | h₂
  · exact ⟨X,Y,h.toAtGroup,hl,hg,ha,hu,hxy,hr,hr',hs,h₁⟩
  exact ⟨Y,X,h.toAtGroup,hl,hg,ha,hu,hxy.symm,hr',hr,(Set.union_comm _ _).trans hs,h₂⟩

theorem at_two : ((s \ u)).ncard = 2 := by
  have := AtAxis.few h.toAtAxis;have := h.parameters
  by_contra hn
  have hf : ((s \ u)).ncard = 3 := by omega
  obtain ⟨j,hj⟩ := h.extra hf
  have hl {d e : Set I} (hd : AtGroup a b c Z₀ i P s u T d) (he : AtGroup a b c Z₀ i P s u T e)
      (hp : Disjoint d e) : d.ncard + e.ncard ≤ 8 := by
    have := hd.zone;have := he.zone;have := hd.dichotomy;have := he.dichotomy
    by_contra! hbig
    obtain ⟨X,Y,hx⟩ := (show AtMate a b c Z₀ i P s u T d B from ⟨⟨hd,by omega⟩,h.star⟩).spot hf hj
    obtain ⟨U,V,hu⟩ := (show AtMate a b c Z₀ i P s u T e B from ⟨⟨he,by omega⟩,h.star⟩).spot hf hj
    exact hx.unique hu hp
  obtain ⟨d,e,f,w,hq,hd,he,hf',hw⟩ := h.toAtAxis.four
  have := hl hd he hq.st;have := hl hd hf' hq.sv;have := hl hd hw hq.sw
  have := hl he hf' hq.tv;have := hl he hw hq.tw;have := hl hf' hw hq.vw
  have := hd.zone;have := he.zone;have := hf'.zone;have := hw.zone
  have := hd.dichotomy;have := he.dichotomy;have := hf'.dichotomy;have := hw.dichotomy
  have := hq.total;have := h.outside;have := Set.ncard_sdiff_add_ncard_of_subset h.sub
  omega

theorem all_pair : ((s \ u)) ⊆ seen b B := by
  have he := Set.eq_of_subset_of_ncard_le (show ((seen b B ∩ (s \ u))) ⊆ ((s \ u)) from Set.inter_subset_right)
    (h.at_two.le.trans h.star.pair.ge)
  exact he.ge.trans Set.inter_subset_left

theorem clear : (((s \ (u \ g)) \ seen b B)) = g := by rw [h.main,Set.sdiff_eq_empty.mpr h.all_pair,Set.union_empty]

theorem big : g.ncard = 6 := h.clear ▸ h.six

theorem only (hd : AtGroup a b c Z₀ i P s u T d) (ho : Disjoint g d) : d.ncard ≤ 4 := by
  by_contra! hbig
  have := hd.zone;have := h.at_two;have := hd.dichotomy
  obtain ⟨A,hA,h₂,he⟩ := (show AtEight a b c Z₀ i P s u T d from ⟨hd,by omega⟩).rank_two
  have hh : ((perp (hull b (u \ g)) ⊓ byCols (normal (rightDirs (byCols P ⊓ perp (hull a ((s \ (u \ g)) \ seen b B))))) : Family F₃)) ≤ byCols (normal (rPart A)) := by
    intro Y hY
    refine at_zero_cols (h.formula.product_disjoint he.le ?_)
    have hl := (seen_active b hY).trans h.scope_w
    rw [h.clear] at hl
    intro k hk hk'
    exact hk'.2 ⟨h.small ((hl hk).resolve_left (not_not.mpr hk'.1)),
      Set.disjoint_left.mp ho ((hl hk).resolve_left (not_not.mpr hk'.1))⟩
  have := (h.caps.pencil h.formula.cycle (normal_line ((rPart_dim _).trans h₂)) hh h.dim_w.ge h.support).1
  have := h.nine;omega

theorem others : ∃ d e f, Quads u g d e f ∧ AtGroup a b c Z₀ i P s u T d ∧
    AtGroup a b c Z₀ i P s u T e ∧ AtGroup a b c Z₀ i P s u T f := by
  obtain ⟨X,hx,hn,hg⟩ := h.word
  exact quad_from h.two h.union hx hn hg (AtGroup a b c Z₀ i P s u T)
    fun Z hz hn => ⟨h.toAtAxis,Z,hz,hn,rfl⟩

end AtMate

structure AtNeighbor (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (g : Set I) (B : M F₃) (d : Set I) : Prop
    extends AtMate a b c Z₀ i P s u T g B where
  other : AtGroup a b c Z₀ i P s u T d
  different : Disjoint g d
  four_d : d.ncard = 4

namespace AtNeighbor

variable (h : AtNeighbor a b c Z₀ i P s u T g B d)
include h

theorem numbers : ((s \ (u \ d))).ncard = 6 ∧ (((u \ d)ᶜ)).ncard = 9 ∧ readWidth a (byCols P) ((u \ d)) = 6 ∧
    finrank F₃ ((relations a c (byCols P) T s)) = 9 := by
  have := h.at_two;have := h.four_d;have := h.other.zone;have := h.other.with_atom
  have := h.parameters;have := read_sum a (byCols P) ((u \ d));have := h.toAtFrame.six
  have := h.other.no_seven;omega

theorem low_d : readWidth a (byCols P) ((s \ (u \ d))) ≤ 5 := by have := h.numbers;have := h.other.low;omega

theorem two_d : finrank F₃ ((perp (hull b (u \ d)))) = 2 := by
  have hh := h.other.estimate;dsimp only at hh
  have := h.numbers;have := h.other.zone
  by_contra hn
  have ht := (h.caps.full h.formula.cycle (S := ((perp (hull b (u \ d))))) (by omega) (perp_scope b ((u \ d))) (by omega)).2
  rw [show (((u \ d)ᶜ)) = ((sᶜ)) ∪ ((s \ (u \ d))) by have := h.sub;grind,h.add_inner] at ht
  have := h.low_d;omega

theorem rank_d : readWidth a (byCols P) d = 3 := by
  have hh : ((s \ (u \ d))) ∩ u = d := by have := h.other.small;have := h.sub;grind
  have he := h.other.reduced (show ((s \ (u \ d))) ⊆ s from Set.sdiff_subset) hh.le
  rw [hh,focus,Set.sdiff_sdiff_cancel_left (Set.sdiff_subset.trans h.sub),h.two_d] at he
  have := h.numbers;have := h.other.bounds;omega

theorem split_d :
    ∃ U ∈ ((perp (hull b (u \ d)))), ∃ V ∈ ((perp (hull b (u \ d)))), U.rank = 1 ∧ V.rank = 1 ∧ Apart F₃ U V := by
  have hh : (active b ((perp (hull b (u \ d))))).ncard ≤ 9 := (Set.ncard_mono (perp_scope _ _)).trans h.numbers.2.1.le
  by_cases he : (active b ((perp (hull b (u \ d))))).ncard = 9
  · have hl := (h.formula.cycle.computes (perp_scope b ((u \ d)))).left_dim
    rw [show (((u \ d)ᶜ)) = ((sᶜ)) ∪ ((s \ (u \ d))) by have := h.sub;grind,h.add_inner] at hl
    have := h.low_d
    obtain ⟨Q,hq,hQ⟩ := AtCaps.in_plane (show finrank F₃ (leftDirs ((perp (hull b (u \ d))))) ≤ 2 by omega)
    exact h.caps.split_nine h.formula.cycle hq (left_min.mp hQ) h.two_d rfl he
  obtain ⟨P,Q,hp,hq,hv⟩ := AtCaps.small_square h.formula.cycle (S := ((perp (hull b (u \ d))))) (by omega)
  exact h.caps.split h.formula.cycle hp hq hv h.two_d (Set.Subset.refl _) (by omega)

theorem dyad : ∃ U ∈ ((perp (hull b (u \ d)))), U.rank = 1 ∧ rPart U ≠ rPart B := by
  obtain ⟨X,hx,Y,hy,hr,hr',ha⟩ := h.split_d
  by_contra! hno
  have hl := sup_le ((span_singleton_le_iff_mem _ _).mpr
    (show X ∈ byRows (rPart B) by rw [← hno X hx hr];exact row_space _))
    ((span_singleton_le_iff_mem _ _).mpr
    (show Y ∈ byRows (rPart B) by rw [← hno Y hy hr'];exact row_space _))
  have hs := ha.seen_union ha.dim (mem_sup_left (mem_span_singleton_self _))
    (mem_sup_right (mem_span_singleton_self _)) b
  have := h.caps.pencil' h.formula.cycle ((rPart_dim _).trans h.star.rank_y) hl ha.dim.ge
    (hs.ge.trans ((ha.seen_union h.two_d hx hy b).le.trans (perp_scope _ _)))
  have := h.numbers;omega

theorem short_d (he : ((seen a X)) = ((s \ (u \ g)))) :
    ∃ Y, Y.rank = 1 ∧ wt b Y ≤ 5 ∧ X * Y = 0 ∧ seen b Y ⊆ ((sᶜ)) ∪ d ∧ ∃ k ∈ d, k ∈ seen b Y := by
  obtain ⟨Y,hY,hr,hd⟩ := h.dyad
  have hh : ((seen a X)) ∩ seen b Y ⊆ ((s \ u)) := by
    rintro k ⟨ha,hb⟩
    refine ⟨(he.le ha).1,fun hu => ?_⟩
    have hg : k ∈ g := by_contra fun hn => (he.le ha).2 ⟨hu,hn⟩
    exact hb (mem_perp_hull.mp hY _ ⟨hu,Set.disjoint_left.mp h.different hg⟩)
  have hz : X * Y = 0 := by
    refine different_rulings hr h.star.rank_y hd ?_ (h.star.c_rows.le
      (hull_mono c (hh.trans h.all_pair) (h.formula.inter_product (Set.Subset.refl _) (Set.Subset.refl _))))
    rw [← flip_cols,transpose_mul];exact cols_sends le_rfl (flip_cols.mpr (row_space _)) _
  have hv : seen b Y ⊆ ((sᶜ)) ∪ d := by
    intro k hk
    refine or_iff_not_imp_left.mpr fun hn => ?_
    have hs : k ∈ s := by_contra hn
    by_contra hn'
    have hF : k ∈ ((s \ u)) := ⟨hs,fun hu => hk (mem_perp_hull.mp hY _ ⟨hu,hn'⟩)⟩
    have hw : width c (seen b B) = (seen b B).ncard := by
      rw [width,h.star.c_rows,rows_dim,rPart_dim,h.star.rank_y,← wt,h.star.weight_y]
    exact (h.formula.inter_relation (hh.trans h.all_pair) ⟨he.ge (AtMate.pair ⟨h.all_pair hF,hF⟩),hk⟩ hz).ne hw
  have hw : wt b Y ≤ 5 := by
    have := h.deficiency h.other.out hv
    have := h.four_d;have := h.rank_d
    have hh := h.caps.dyad_width h.formula.cycle h.length hr;dsimp only at hh
    have hf := h.formula.cycle.factor_rank Y
    rw [hr] at hf;unfold wt at *;omega
  refine ⟨Y,hr,hw,hz,hv,?_⟩
  by_contra! hno
  have hu : seen b Y ⊆ ((sᶜ)) := fun k hk => (hv hk).resolve_right (fun hl => hno k hl hk)
  have := (Set.ncard_mono hu).trans h.inside.le
  have ht := h.caps.dyad h.formula.cycle h.length hr
  have he' : AtStar a b c Z₀ i P s u Y := ⟨h.toAtFrame,hr,by unfold wt at *;omega⟩
  have := Set.ncard_mono (show seen b Y ∩ ((s \ u)) ⊆ ∅ from fun _ hk => (hu hk.1 hk.2.1).elim)
  rw [he'.pair,Set.ncard_empty] at this;omega

end AtNeighbor

theorem AtNeighbor.unique (h : AtNeighbor a b c Z₀ i P s u T g B d)
    (h' : AtNeighbor a b c Z₀ i P s u T g B e) (hd : Disjoint d e) : False := by
  obtain ⟨X,_,hr,he⟩ := h.rank_two
  obtain ⟨Y,hy,hw,hY,_,k,hk,hk'⟩ := h.short_d he
  obtain ⟨Z,hz,hv,hZ,hs,_⟩ := h'.short_d he
  have ha := apart_by_index (Y := Z) (by intro h;rw [h,rank_zero] at hz;omega)
    hk' (fun hh => Set.disjoint_left.mp hd hk ((hs hh).resolve_left (not_not.mpr (h.other.out hk))))
  have hh {V : M F₃} (hv : V.rank = 1) (hV : X * V = 0) : cPart V = normal (rPart X) :=
    eq_of_le_of_finrank_eq (cPart_le.mpr (at_zero_cols hV))
      (by rw [cPart_dim,hv,normal_line ((rPart_dim _).trans hr)])
  exact h.caps.short_cols h.formula.cycle h.length hy hz hw hv ha ((hh hy hY).trans (hh hz hZ).symm)

theorem AtMate.impossible (h : AtMate a b c Z₀ i P s u T g B) : False := by
  obtain ⟨d,e,f,hq,hd,he,hf⟩ := h.others
  have hl {d e : Set I} (hd : AtGroup a b c Z₀ i P s u T d) (he : AtGroup a b c Z₀ i P s u T e)
      (hs : Disjoint g d) (ht : Disjoint g e) (hw : Disjoint d e) : d.ncard + e.ncard ≤ 7 := by
    have := h.only hd hs;have := h.only he ht
    by_contra! hbig
    exact (show AtNeighbor a b c Z₀ i P s u T g B d from ⟨h,hd,hs,by omega⟩).unique
      ⟨h,he,ht,by omega⟩ hw
  have := hl hd he hq.st hq.sv hq.tv
  have := hl hd hf hq.st hq.sw hq.tw
  have := hl he hf hq.sv hq.sw hq.vw
  have := hq.total;have := Set.ncard_sdiff_add_ncard_of_subset h.sub
  have := h.big;have := h.outside;have := h.at_two;omega

theorem AtEight.impossible (h : AtEight a b c Z₀ i P s u T g) : False := by
  obtain ⟨B,hb⟩ := h.atom
  exact AtMate.impossible ⟨h,hb⟩

theorem AtGroup.no_private (h : AtGroup a b c Z₀ i P s u T g) :
    readWidth a (byCols P) ((u \ g)) = 6 := by
  have := read_sum a (byCols P) ((u \ g));have := h.six
  by_contra hn
  exact AtEight.impossible ⟨h,h.no_seven (by omega)⟩

namespace AtGroup

variable (h : AtGroup a b c Z₀ i P s u T g)
include h

theorem small_zone : ((s \ (u \ g))).ncard ≤ 6 := h.dichotomy.resolve_right (by have := h.no_private;omega)

theorem a_group : readWidth a (byCols P) g + 6 ≤ finrank F₃ ((relations a c (byCols P) T s)) := by
  have hh := h.bounds.2;rw [h.no_private] at hh;exact hh

theorem side_cap : readWidth a (byCols P) ((s \ (u \ g))) ≤ 5 := by have := h.low;have := h.no_private;omega

theorem at_most_two : finrank F₃ (perp (hull b (u \ g))) ≤ 2 := by
  by_contra! hbig
  have hm : (((u \ g)ᶜ)).ncard ≤ 10 := by have := h.with_atom;have := h.small_zone;omega
  have ht := (h.caps.full h.formula.cycle hbig (perp_scope b ((u \ g))) hm).2
  rw [show (((u \ g)ᶜ)) = ((sᶜ)) ∪ ((s \ (u \ g))) by have := h.sub;grind,h.add_inner] at ht
  have := h.side_cap;omega

theorem need_four (hh : 2 ≤ finrank F₃ (perp (hull b (u \ g)))) : 4 ≤ readWidth a (byCols P) ((s \ (u \ g))) := by
  have hc := Near.columns_bound (t := ((u \ g))) h.formula h.plane h.outer.le
  change 2 * finrank F₃ ((leftDirs (perp (hull b (u \ g))))) ≤ _ at hc
  by_contra! hsmall
  have hp : finrank F₃ ((leftDirs (perp (hull b (u \ g))))) = 1 := by
    have hu := finrank_mono (show (perp (hull b (u \ g))) ≤ byCols ((leftDirs (perp (hull b (u \ g))))) from left_min.mp le_rfl)
    rw [cols_dim] at hu
    by_cases hz : finrank F₃ ((leftDirs (perp (hull b (u \ g))))) = 0
    · rw [hz] at hu;omega
    omega
  have := (h.caps.pencil h.formula.cycle hp (left_min.mp le_rfl) hh rfl).1.trans
    (Set.ncard_mono (perp_scope b ((u \ g))))
  have := h.with_atom;have := h.small_zone;omega

theorem size_six (hm : ((s \ (u \ g))).ncard = 6) : finrank F₃ (perp (hull b (u \ g))) = 2 := by
  have hh := h.estimate;dsimp only at hh
  have := h.no_private;have := h.zone;have := h.at_most_two;omega

theorem no_six_low (hk : finrank F₃ ((relations a c (byCols P) T s)) ≤ 9) : g.ncard ≤ 5 := by
  by_contra! hbig
  have hh := h.small_zone;have := h.zone
  have := h.need_four (h.size_six (by omega)).ge
  have := AtGroup.combined (a := a) (P := P) (s := s) (u := u) (g := g)
  have := h.a_group;omega

theorem heavy_b (hf : ((s \ u)).ncard ≤ 1) (Y : M F₃) (hn : Y ≠ 0) : 5 ≤ wt b Y := by
  refine Residual.any_weight h.formula.cycle h.length hn ?_
  rintro ⟨hr,hw⟩
  have he : AtStar a b c Z₀ i P s u Y := ⟨h.toAtFrame,hr,hw⟩
  have := (Set.ncard_mono (show seen b Y ∩ ((s \ u)) ⊆ ((s \ u)) from Set.inter_subset_right)).trans hf
  rw [he.pair] at this;omega

theorem six_full (hf : ((s \ u)).ncard ≤ 1) (hm : ((s \ (u \ g))).ncard = 6) : active b (perp (hull b (u \ g))) = (((u \ g)ᶜ)) := by
  have hv := h.caps.heavy_nine h.formula.cycle h.length (h.size_six hm) (Set.Subset.refl _)
    (fun Y _ => h.heavy_b hf Y)
  exact Set.eq_of_subset_of_ncard_le (perp_scope b ((u \ g))) (by rw [h.with_atom,hm];exact hv)

theorem six_pair (hf : ((s \ u)).ncard ≤ 1) (hm : ((s \ (u \ g))).ncard = 6) :
    ∃ U ∈ (perp (hull b (u \ g))), ∃ V ∈ (perp (hull b (u \ g))), U.rank = 1 ∧ V.rank = 1 ∧ Apart F₃ U V := by
  have hl := (h.formula.cycle.computes (perp_scope b ((u \ g)))).left_dim
  rw [show (((u \ g)ᶜ)) = ((sᶜ)) ∪ ((s \ (u \ g))) by have := h.sub;grind,h.add_inner] at hl
  have := h.side_cap
  obtain ⟨Q,hq,hQ⟩ := AtCaps.in_plane (show finrank F₃ ((leftDirs (perp (hull b (u \ g))))) ≤ 2 by omega)
  exact h.caps.split_nine h.formula.cycle hq (left_min.mp hQ) (h.size_six hm)
    (h.six_full hf hm) (by rw [h.with_atom,hm])

theorem spot (hf : ((s \ u)) = {j}) (hk : finrank F₃ ((relations a c (byCols P) T s)) ≤ 9) (hg : g.ncard = 5) :
    ∃ X Y, AtSpot a b c Z₀ i P s u T g j X Y := by
  have hm : ((s \ (u \ g))).ncard = 6 := by rw [h.zone.1,hf,Set.ncard_singleton,hg]
  have hv : ((s \ u)).ncard ≤ 1 := by rw [hf,Set.ncard_singleton]
  have he : ((s \ (u \ g))) = insert j g := by ext k;have := Set.ext_iff.mp hf k;have := h.out;grind
  have hj : j ∈ ((s \ u)) := hf.ge (Set.mem_singleton j)
  have hr := h.need_four (h.size_six hm).ge
  have := h.a_group
  have := AtGroup.combined (a := a) (P := P) (s := s) (u := u) (g := g)
  have h₃ : readWidth a (byCols P) g = 3 := by omega
  have h₄ : readWidth a (byCols P) (insert j g) = 4 := by rw [← he];omega
  obtain ⟨X,hx,Y,hy,h₁,h₂,ha⟩ := h.six_pair hv hm
  have hs := (ha.seen_union (h.size_six hm) hx hy b).trans (h.six_full hv hm)
  rw [show (((u \ g)ᶜ)) = (((sᶜ) ∪ insert j g)) by have := h.sub;grind] at hs
  rcases hs.ge (show j ∈ (((sᶜ) ∪ insert j g)) from .inr (Set.mem_insert j g)) with hp|hp
  · exact ⟨X,Y,h,hj,hg,h₃,h₄,ha,h₁,h₂,hs,hp⟩
  exact ⟨Y,X,h,hj,hg,h₃,h₄,ha.symm,h₂,h₁,(Set.union_comm _ _).trans hs,hp⟩

end AtGroup

namespace AtAxis

variable (h : AtAxis a b c Z₀ i P s u T)
include h

theorem one_or_none : ((s \ u)).ncard ≤ 1 := by
  obtain ⟨d,e,f,g,hq,hd,he,hf,hg⟩ := h.four
  have := hq.total;have := h.outside;have := Set.ncard_sdiff_add_ncard_of_subset h.sub
  have := hd.zone;have := he.zone;have := hf.zone;have := hg.zone
  have := hd.small_zone;have := he.small_zone;have := hf.small_zone;have := hg.small_zone
  omega

theorem none : ((s \ u)) = ∅ := by
  by_contra hn
  have hh := h.one_or_none
  obtain ⟨j,hj⟩ := Set.ncard_eq_one.mp (show ((s \ u)).ncard = 1 by
    have := (Set.ncard_pos (Set.toFinite _)).mpr (Set.nonempty_iff_ne_empty.mpr hn);omega)
  have hk : finrank F₃ ((relations a c (byCols P) T s)) ≤ 9 := by
    have ht := h.twice;have hc := h.ceiling;rw [hj,Set.ncard_singleton] at ht hc;omega
  have hl {d e : Set I} (hd : AtGroup a b c Z₀ i P s u T d) (he : AtGroup a b c Z₀ i P s u T e)
      (hp : Disjoint d e) : d.ncard + e.ncard ≤ 9 := by
    have := hd.no_six_low hk;have := he.no_six_low hk
    by_contra! hbig
    obtain ⟨X,Y,hx⟩ := hd.spot hj hk (by omega)
    obtain ⟨U,V,hu⟩ := he.spot hj hk (by omega)
    exact hx.unique hu hp
  obtain ⟨d,e,f,w,hq,hd,he,hf,hw⟩ := h.four
  have := hl hd he hq.st;have := hl hd hf hq.sv;have := hl hd hw hq.sw
  have := hl he hf hq.tv;have := hl he hw hq.tw;have := hl hf hw hq.vw
  have := hq.total;have := h.outside
  have hs := Set.ncard_sdiff_add_ncard_of_subset h.sub
  rw [hj,Set.ncard_singleton] at hs;omega

theorem all : u = s := Set.Subset.antisymm h.sub (Set.sdiff_eq_empty.mp h.none)

theorem nine : 9 ≤ finrank F₃ ((relations a c (byCols P) T s)) := by
  obtain ⟨X,hx,hx',hh⟩ := h.best
  have hg : AtGroup a b c Z₀ i P s u T (u \ seen (maskList c s) X) := ⟨h,X,hx,hx',rfl⟩
  have hu : u.ncard = 19 := h.all ▸ h.outside
  have := (h.reads hg.out).2.2.1 (by omega)
  have := hg.a_group;omega

end AtAxis

namespace Ax

variable {v w : I → F₃}

theorem shift (hf : Formula a b c) (hj : v j ≠ 0)
    (ht : ∀ k, w k • c j = v k • c k) :
    Formula (fun k => if k = j then ∑ l, w l • a l else a k)
      (fun k => if k = j then (v j)⁻¹ • b j else b k - v k • ((v j)⁻¹ • b j)) c := by
  intro X Y Z
  let V := trace (((v j)⁻¹ • b j) * Y)
  let m := fun k => trace (a k * X) * (v k * V) * trace (c k * Z)
  have he : trace ((∑ l, w l • a l) * X) * V * trace (c j * Z) = ∑ k, m k := by
    rw [Matrix.sum_mul,trace_sum,Finset.sum_mul,Finset.sum_mul]
    refine sum_congr rfl fun k _ => ?_
    have hk := congrArg (fun D => trace (D * Z)) (ht k)
    simp only [smul_mul_assoc,trace_smul,smul_eq_mul] at hk ⊢
    unfold m
    linear_combination trace (a k * X) * V * hk
  rw [hf]
  symm
  calc
    _ = ∑ k, ((trace (a k * X) * trace (b k * Y) * trace (c k * Z) - m k) +
        if k = j then ∑ l, m l else 0) := by
      refine sum_congr rfl fun k _ => ?_
      by_cases h : k = j
      · subst k
        simp only [ite_true,← he]
        unfold m V
        simp [trace_smul,← mul_assoc,hj]
      simp only [h,ite_false,sub_mul,trace_sub,smul_mul_assoc,trace_smul,smul_eq_mul]
      unfold m V
      simp only [smul_mul_assoc,trace_smul,smul_eq_mul]
      ring
    _ = _ := by simp [sum_add_distrib,sum_sub_distrib]

def Physical (a c : I → M F₃) (P : Lines F₃) (v : I → F₃) (B : M F₃) : Prop :=
  ∀ X ∈ byCols P, X * B = ∑ k, (trace (a k * X) * v k) • c k

theorem apart (h : AtFrame a b c Z₀ i P s u)
    (hv : Physical a c P v 0) (hs : Function.support v ⊆ s) (hn : v ≠ 0) :
    2 ≤ width c (Function.support v) := by
  obtain ⟨j,hj⟩ := Set.nonempty_iff_ne_empty.mpr (mt Function.support_eq_empty_iff.mp hn)
  have hc := h.formula.cycle.cycle.live22 h.length j
  by_contra! hsmall
  have he : F₃ ∙ c j = hull c (Function.support v) := by
    refine eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr (mem_hull c hj)) ?_
    rw [finrank_span_singleton hc];unfold width at *;omega
  have hh : ∀ k, v k • c k ∈ F₃ ∙ c j := by
    intro k
    by_cases hk : v k = 0
    · simp [hk]
    rw [he];exact smul_mem _ _ (mem_hull c (show k ∈ Function.support v from hk))
  choose w hw using fun k => mem_span_singleton.mp (hh k)
  have hm := shift h.formula (Function.mem_support.mp hj) hw
  have ha : ∑ l, w l • a l ∈ perp (byCols P) := by
    refine mem_perp.mpr fun X hX => (smul_eq_zero.mp (show
        trace ((∑ l, w l • a l) * X) • c j = 0 from ?_)).resolve_right hc
    rw [Matrix.sum_mul,trace_sum,Finset.sum_smul,← Matrix.mul_zero X,hv X hX]
    refine sum_congr rfl fun k _ => ?_
    rw [smul_mul_assoc,trace_smul,smul_eq_mul,mul_comm,mul_smul,hw,mul_smul]
  have hr := Residual.row_cap hm h.length h.line (s := insert j sᶜ) (by
    rw [← perp_cols]
    apply hull_le.mpr
    intro k hk
    split
    · exact ha
    next hn =>
      rw [← h.inner]; exact mem_hull a ((Set.mem_insert_iff.mp hk).resolve_left hn))
  rw [Set.ncard_insert_of_notMem (not_not.mpr (hs hj)),h.inside] at hr
  omega

def pad (t : Set I) : (t → F₃) →ₗ[F₃] (I → F₃) where
  toFun w j := if h : j ∈ t then w ⟨j,h⟩ else 0
  map_add' _ _ := funext fun _ => by simp;split <;> simp
  map_smul' _ _ := funext fun _ => by simp

omit [Fintype I] in
theorem pad_on (w : t → F₃) (hj : j ∈ t) : pad t w j = w ⟨_,hj⟩ := dite_eq_left hj

omit [Fintype I] in
theorem pad_inj (t : Set I) : Function.Injective (pad t) := by
  intro v w h
  exact funext fun j => (pad_on v j.property).symm.trans ((congrFun h _).trans (pad_on w j.property))

def dep (a c : I → M F₃) (P : Lines F₃) (T : Family F₃) (t : Set I) : Space F₃ I :=
  (ann (relations a c (byCols P) T t)).map (pad t)

theorem dep_dim (a c : I → M F₃) (P : Lines F₃) (T : Family F₃) (t : Set I) :
    finrank F₃ (relations a c (byCols P) T t) + finrank F₃ (Ax.dep a c P T t) = t.ncard := by
  rw [dep,dim_inj _ _ (pad_inj t),ann_dim,Set.fintypeCard_eq_ncard]

theorem supported (hv : v ∈ (Ax.dep a c P T t)) : (Function.support v) ⊆ t := by
  obtain ⟨w,_,rfl⟩ := hv
  intro j hj
  exact by_contra fun hn => hj (dite_eq_right hn)

theorem dot (ht : (Function.support v) ⊆ t) (X Z : M F₃) :
    (fun j : t => v j.val) ⬝ᵥ scale (words c t Z) (words a t X) =
    trace ((∑ k, (trace (a k * X) * v k) • c k) * Z) := by
  rw [Matrix.sum_mul,trace_sum,dotProduct]
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
  · intro j hj
    have hz : v j = 0 := by_contra fun hn => hj ⟨⟨j,ht hn⟩,rfl⟩
    simp [hz]
  intro j
  change v j.val * (trace (c j.val * Z) * trace (a j.val * X)) = _
  rw [smul_mul_assoc,trace_smul,smul_eq_mul];ring

theorem mem_dep : v ∈ (Ax.dep a c P T t) ↔ (Function.support v) ⊆ t ∧
    ∀ X ∈ byCols P, ∀ Z ∈ T, trace ((∑ k, (trace (a k * X) * v k) • c k) * Z) = 0 := by
  constructor
  · intro hv
    have hs := supported hv
    refine ⟨hs,fun X hX Z hZ => ?_⟩
    rw [← dot hs]
    obtain ⟨w,hw,rfl⟩ := hv
    rw [show (fun j : t => pad t w j.val) = w from funext fun j => pad_on w j.property]
    exact mem_ann.mp hw _ (raw_sub a c _ _ hZ ⟨_,⟨X,hX,rfl⟩,rfl⟩)
  rintro ⟨ht,hh⟩
  let w : t → F₃ := fun j => v j.val
  have he : relations a c (byCols P) T t ≤ (dotDual w).ker := by
    refine iSup_le fun Z => iSup_le fun hZ => ?_
    rintro _ ⟨_,⟨X,hX,rfl⟩,rfl⟩
    exact (dot (a := a) (c := c) ht X Z).trans (hh X hX Z hZ)
  refine ⟨w,mem_ann.mpr (fun _ hw => he hw),?_⟩
  funext j
  by_cases hj : j ∈ t
  · exact pad_on _ hj
  exact (show pad t w j = 0 from dite_eq_right hj).trans (by
    exact Eq.symm (by_contra fun hn => hj (ht hn)))

theorem dep_mono (a c : I → M F₃) (P : Lines F₃) (T : Family F₃) (ht : t ⊆ s) :
    (Ax.dep a c P T t) ≤ (Ax.dep a c P T s) :=
  fun _ hv => mem_dep.mpr ⟨(supported hv).trans ht,(mem_dep.mp hv).2⟩

theorem Physical.depends (hv : Physical a c P v B) (ht : (Function.support v) ⊆ t) (hp : T ≤ byRows (normal P)) :
    v ∈ (Ax.dep a c P T t) := by
  rw [← perp_cols] at hp
  refine mem_dep.mpr ⟨ht,fun X hX Z hZ => ?_⟩
  rw [← hv X hX]
  exact mem_perp'.mp (hp hZ) _ (cols_sends le_rfl hX B)

theorem local_dim (h : AtGroup a b c Z₀ i P s u T g) (ht : t ⊆ g) :
    readWidth a (byCols P) t + finrank F₃ (Ax.dep a c P T t) = t.ncard := by
  rw [← h.project ht,dep_dim]

namespace Physical

theorem zero (a c : I → M F₃) (P : Lines F₃) : Physical a c P 0 0 := by
  intro X _;simp

theorem add (hv : Physical a c P v A) (hw : Physical a c P w B) :
    Physical a c P (v+w) (A+B) := by
  intro X hX;rw [mul_add,hv X hX,hw X hX]
  simp only [Pi.add_apply,mul_add,add_smul,sum_add_distrib]

theorem sub (hv : Physical a c P v A) (hw : Physical a c P w B) :
    Physical a c P (v-w) (A-B) := by
  intro X hX;rw [mul_sub,hv X hX,hw X hX]
  simp only [Pi.sub_apply,mul_sub,sub_smul,sum_sub_distrib]

theorem smul (hv : Physical a c P v A) (r : F₃) : Physical a c P (r • v) (r • A) := by
  intro X hX;rw [mul_smul_comm,hv X hX,Finset.smul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Pi.smul_apply,smul_eq_mul,smul_smul,mul_left_comm]

theorem budget (hv : Physical a c P v 0) : (readWidth a (byCols P) (Function.support v)) + (width c (Function.support v)) ≤ (Function.support v).ncard := by
  let f := fun j : (Function.support v) => v j.val
  have hh : finrank F₃ (((byCols P).map (words a (Function.support v))).map (scale f)) +
      finrank F₃ (words c (Function.support v)).range ≤ Fintype.card (Function.support v) := by
    refine code_orth ?_
    rintro _ ⟨_,⟨X,hX,rfl⟩,rfl⟩ _ ⟨Z,rfl⟩
    rw [scale,LinearMap.mulLeft_apply,mul_comm,dot_move]
    have he := dot (a := a) (c := c) (Set.Subset.refl (Function.support v)) X Z
    rw [← hv X hX,Matrix.mul_zero,Matrix.zero_mul,trace_zero,scale,LinearMap.mulLeft_apply] at he
    rw [mul_comm]
    exact he
  rw [dim_inj _ _ (scale_inj (v := f) fun j => j.property),read_rank,Set.fintypeCard_eq_ncard] at hh
  exact hh

end Physical

def image (a c : I → M F₃) (P : Lines F₃) (t : Set I) : Family F₃ where
  carrier := {B | ∃ v, Function.support v ⊆ t ∧ Physical a c P v B}
  zero_mem' := ⟨0,by simp,Physical.zero _ _ _⟩
  add_mem' := by
    rintro A B ⟨v,hv,hA⟩ ⟨w,hw,hB⟩
    exact ⟨v+w,(Function.support_add v w).trans (Set.union_subset hv hw),hA.add hB⟩
  smul_mem' := by
    rintro r A ⟨v,hv,hA⟩
    refine ⟨r • v,fun i hi => hv (by change v i ≠ 0;intro he;exact hi (by simp [he])),hA.smul r⟩

theorem Physical.lies (hv : Physical a c P v B) (ht : (Function.support v) ⊆ t)
    (hx : X ∈ byCols P) : X * B ∈ hull c t := by
  rw [hv X hx]
  apply Submodule.sum_mem
  intro k _
  by_cases hk : v k = 0
  · simp [hk]
  exact smul_mem _ _ (mem_hull c (ht hk))

theorem reach (hp : finrank F₃ P = 2) (hs : S ≤ image a c P t) :
    rectangle P (rightDirs S) ≤ hull c t := by
  apply rect_le hp
  intro p hp'
  have he : rightDirs S ≤ (hull c t).comap (fan p) := by
    refine iSup_le fun B => ?_
    rintro _ ⟨q,rfl⟩
    obtain ⟨v,hv,hB⟩ := hs B.property
    have hh := hB.lies hv (dy_cols hp' q)
    rw [dy,vecMulVec_mul] at hh
    exact hh
  exact fun q hq => he hq

theorem columns (hp : finrank F₃ P = 2) (hs : S ≤ image a c P t) :
    2 * finrank F₃ (leftDirs S) ≤ readWidth a (byCols P) t := by
  have he : byCols P ⊓ perp (hull a t) ≤ rectangle P (normal (leftDirs S)) := by
    intro X hX
    refine ⟨hX.1,Near.rows_of_zero ?_⟩
    intro B hB
    obtain ⟨v,hv,hh⟩ := hs hB
    rw [hh X hX.1]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : v k = 0
    · simp [hk]
    rw [mem_perp_hull.mp hX.2 k (hv hk),zero_mul,zero_smul]
  have hh := read_sum a (byCols P) t
  rw [cols_dim,hp] at hh
  have hh' := finrank_mono he
  rw [rect_dim hp] at hh'
  let Q := leftDirs S
  have heq : finrank F₃ Q + finrank F₃ (normal Q) = 3 := normal_dim Q
  change _ ≤ 2 * finrank F₃ (normal Q) at hh'
  change 2 * finrank F₃ Q ≤ _;omega

theorem right (h : AtAxis a b c Z₀ i P s u T) (ht : t ⊆ s) (hn : t.Nonempty)
    (hs : S ≤ (Ax.image a c P t)) : 2 * finrank F₃ (rightDirs S) + 1 ≤ width c t := by
  obtain ⟨j,hj⟩ := hn
  have he : c j ∉ rectangle P (rightDirs S) := by
    intro he
    have hh := h.total
    rw [h.all] at hh
    exact inactive.mpr (show c j ∈ perp (byRows (normal P)) by
      rw [← perp_cols,perp_perp];exact he.1) (hh.ge (Or.inr (ht hj)))
  have hh := finrank_mono (sup_le (reach h.plane hs)
    ((span_singleton_le_iff_mem _ _).mpr (mem_hull c hj)))
  rw [dim_extend he,rect_dim h.plane] at hh
  exact hh

theorem wide (h : AtAxis a b c Z₀ i P s u T) (ht : t ⊆ s)
    (hb : B ∈ (Ax.image a c P t)) (hn : B ≠ 0) : 3 ≤ width c t := by
  obtain ⟨v,hv,hB⟩ := hb
  have hr : 1 ≤ finrank F₃ (rightDirs (Ax.image a c P t)) := by
    have he := finrank_mono (show rPart B ≤ rightDirs (Ax.image a c P t) from
      rPart_le.mpr ((right_min.mp le_rfl) ⟨v,hv,hB⟩))
    rw [rPart_dim] at he
    exact (rank_nonzero hn).trans_le he
  have ht' : t.Nonempty := by
    by_contra hn'
    have hh := columns h.plane (le_refl (Ax.image a c P t))
    have he := finrank_mono (show cPart B ≤ leftDirs (Ax.image a c P t) from
      cPart_le.mpr ((left_min.mp le_rfl) ⟨v,hv,hB⟩))
    rw [cPart_dim] at he
    have := rank_nonzero hn
    have := read_le a (byCols P) t
    have hz : t.ncard = 0 := by rw [Set.not_nonempty_iff_eq_empty.mp hn',Set.ncard_empty]
    omega
  have := right h ht ht' (le_refl (Ax.image a c P t));omega

theorem Physical.detect (hv : Physical a c P v B) (ht : (Function.support v) ⊆ t) (hc : width c t = t.ncard)
    (hx : X ∈ byCols P) (he : X * B = 0) : Disjoint (seen a X) (Function.support v) := by
  have hh : (words c t).range = ⊤ := by
    refine eq_top_of_finrank_eq ?_
    rw [read_rank,hc,finrank_fintype_fun_eq_card,Set.fintypeCard_eq_ncard]
  refine Set.disjoint_left.mpr fun k hk hk' => ?_
  let j : t := ⟨k,ht hk'⟩
  obtain ⟨Z,hZ⟩ := show Pi.single j (1 : F₃) ∈ (words c t).range by rw [hh];exact mem_top
  have h₀ := dot (a := a) (c := c) ht X Z
  rw [← hv X hx,he,Matrix.zero_mul,trace_zero,scale,LinearMap.mulLeft_apply,mul_comm,
    ← dot_move,hZ,dotProduct_single_one] at h₀
  exact mul_ne_zero hk hk' h₀

theorem limit (h : AtAxis a b c Z₀ i P s u T) (ht : g ⊆ s)
    (hd : g.ncard = 5) (ha : readWidth a (byCols P) g = 3) : finrank F₃ (Ax.image a c P g) ≤ 1 := by
  have hl := columns h.plane (le_refl (Ax.image a c P g))
  have he : finrank F₃ (leftDirs (Ax.image a c P g)) = 1 ∨ finrank F₃ (leftDirs (Ax.image a c P g)) = 0 := by omega
  by_contra! hbig
  have hh : 2 ≤ finrank F₃ (rightDirs (Ax.image a c P g)) := by
    have hu := finrank_mono (show (Ax.image a c P g) ≤ rectangle (leftDirs (Ax.image a c P g)) (rightDirs (Ax.image a c P g)) from
      le_inf (left_min.mp le_rfl) (right_min.mp le_rfl))
    have hh := finrank_mono (show (Ax.image a c P g) ≤ byCols (leftDirs (Ax.image a c P g)) from left_min.mp le_rfl)
    rw [cols_dim] at hh
    obtain ⟨p,hp,hp'⟩ := nonzero_of_dim (A := (leftDirs (Ax.image a c P g))) (Nat.pos_of_mul_pos_left (lt_trans Nat.one_pos (hbig.trans_le hh)))
    have hq := eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr hp)
      (by rw [finrank_span_singleton hp'];omega)
    rw [← hq,ray_rectangle _ hp',dim_inj _ _ (dy_inj hp')] at hu
    exact hbig.trans_le hu
  have hu := right h ht (Set.nonempty_of_ncard_ne_zero (by omega)) (le_refl (Ax.image a c P g))
  have hc : width c g = g.ncard := by have := width_le c g;omega
  obtain ⟨X,hX,hx⟩ := outside (A := (rectangle P (normal (leftDirs (Ax.image a c P g))))) (B := byCols P ⊓ perp (hull a g)) (by
    have hv := read_sum a (byCols P) g
    rw [ha,h.six] at hv
    let L := (leftDirs (Ax.image a c P g))
    change finrank F₃ _ < finrank F₃ (rectangle P (normal L))
    rw [rect_dim h.plane]
    have hdim : finrank F₃ L + finrank F₃ (normal L) = 3 := normal_dim L
    change 2 * finrank F₃ L ≤ _ at hl
    omega)
  obtain ⟨k,hk,hk'⟩ : ∃ k ∈ g, k ∈ seen a X := by
    by_contra! hn
    exact hx ⟨hX.1,mem_perp_hull.mpr fun k hk => not_not.mp (hn k hk)⟩
  have hm : (Ax.image a c P g) ≤ image a c P (g \ {k}) := by
    intro B hB
    have hh : X * B = 0 := Panel.rows_zero hX.2 (by
      rw [normal_normal];exact (left_min.mp le_rfl) hB)
    obtain ⟨v,hv,hB'⟩ := hB
    refine ⟨v,fun j hj => ⟨hv hj,?_⟩,hB'⟩
    rintro rfl;exact Set.disjoint_left.mp (hB'.detect hv hc hX.1 hh) hk' hj
  have := delete_size hk
  have := right h (Set.sdiff_subset.trans ht) (Set.nonempty_of_ncard_ne_zero (by omega)) hm
  have := width_le c (g \ {k})
  omega

def input (b : I → M F₃) (s : Set I) := (pad s).comp (words b s)

omit [Fintype I] in
theorem input_on (b : I → M F₃) (B : M F₃) (hj : j ∈ s) :
    input b s B j = trace (b j * B) := pad_on _ hj

omit [Fintype I] in
theorem input_scope (b : I → M F₃) (s : Set I) (B : M F₃) :
    Function.support (input b s B) = s ∩ seen b B := by
  ext j
  by_cases hj : j ∈ s
  · rw [Function.mem_support,input_on b _ hj]
    exact ⟨fun h => ⟨hj,h⟩,fun h => h.2⟩
  exact iff_of_false (fun he => he (dite_eq_right hj)) (fun he => hj he.1)

theorem actual (h : AtFrame a b c Z₀ i P s u) (B : M F₃) :
    Physical a c P (input b s B) B := by
  intro X hx
  rw [h.formula.output]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ s
  · rw [input_on b _ hj]
  have he : trace (a j * X) = 0 := not_not.mp (fun hn => hj (h.outer.le (seen_active a hx hn)))
  simp [he]

theorem actual_dep (h : AtAxis a b c Z₀ i P s u T) : (input b s).range ≤ (Ax.dep a c P T s) := by
  rintro _ ⟨B,rfl⟩
  exact (actual h.toAtFrame B).depends (by rw [input_scope];exact Set.inter_subset_left) h.pencil

theorem actual_dim (h : AtFrame a b c Z₀ i P s u) : finrank F₃ (input b s).range = 9 := by
  rw [input,LinearMap.range_comp,dim_inj _ _ (pad_inj s),read_rank,h.wide]

theorem actual_local (h : AtAxis a b c Z₀ i P s u T) (hb : B ∈ (perp (hull b (u \ g)))) :
    input b s B ∈ (Ax.dep a c P T g) := by
  refine (actual h.toAtFrame B).depends ?_ h.pencil
  rw [input_scope]
  exact fun j hj => by_contra fun hn => hj.2 (mem_perp_hull.mp hb j ⟨h.all.ge hj.1,hn⟩)

end Ax

namespace AtGroup

variable (h : AtGroup a b c Z₀ i P s u T g)
include h

open Ax

variable {v : I → F₃}

theorem big_input (hd : g.ncard = 5) : ∃ B ∈ (perp (hull b (u \ g))), B ≠ 0 := by
  apply nonzero_of_dim
  have hh := h.estimate;dsimp only at hh
  have := h.no_private;omega

theorem rigid (hd : g.ncard = 5) (hv : Physical a c P v 0) (ht : (Function.support v) ⊆ g) :
    v = 0 := by
  by_contra hn
  have hp := ht.trans h.out
  have hh := Ax.apart h.toAtFrame hv hp hn
  have := (Set.ncard_pos).mpr (Set.nonempty_iff_ne_empty.mpr (mt Function.support_eq_empty_iff.mp hn))
  have hr := h.reads hp
  have := hr.1 this
  have := hv.budget
  have := Set.ncard_mono ht
  have hc : (width c (Function.support v)) ≤ 2 := by omega
  have he : (Ax.dep a c P T (Function.support v)) = (Ax.dep a c P T g) := by
    refine eq_of_le_of_finrank_le (dep_mono _ _ _ _ ht) ?_
    have := local_dim h ht
    have := local_dim h (Set.Subset.refl _)
    have := (h.reads h.out).2.2.1 hd.ge
    omega
  obtain ⟨B,hB,hb⟩ := h.big_input hd
  have hm := actual_local h.toAtAxis hB
  rw [← he] at hm
  have hu : B ∈ image a c P (Function.support v) := ⟨_,supported hm,actual h.toAtFrame B⟩
  have := wide h.toAtAxis hp hu hb
  omega

theorem obstruction (hd : g.ncard = 5) (ha : readWidth a (byCols P) g ≤ 3) :
    ∃ v ∈ (Ax.dep a c P T g), ∀ B, ¬ Physical a c P v B := by
  obtain ⟨B,hB,hb⟩ := h.big_input hd
  have hm := actual_local h.toAtAxis hB
  have he : finrank F₃ (Ax.image a c P g) ≤ 1 :=
    Ax.limit h.toAtAxis h.out hd (le_antisymm ha ((h.reads h.out).2.2.1 hd.ge))
  have hi : B ∈ (Ax.image a c P g) := ⟨_,supported hm,actual h.toAtFrame B⟩
  have hh : F₃ ∙ B = (Ax.image a c P g) := eq_of_le_of_finrank_le
    ((span_singleton_le_iff_mem _ _).mpr hi) (by rw [finrank_span_singleton hb];exact he)
  obtain ⟨v,hv,hv'⟩ := outside (A := (Ax.dep a c P T g)) (B := F₃ ∙ input b s B) (by
    have := local_dim h (Set.Subset.refl _)
    by_cases hz : input b s B = 0
    · rw [hz,span_zero_singleton,finrank_bot];omega
    rw [finrank_span_singleton hz];omega)
  refine ⟨v,hv,fun A hA => ?_⟩
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp (hh.ge ⟨_,supported hv,hA⟩)
  have hv₀ := hA.sub ((actual h.toAtFrame B).smul r)
  rw [sub_self] at hv₀
  have hv₁ := h.rigid hd hv₀ (supported (sub_mem hv (smul_mem _ r hm)))
  exact hv' (mem_span_singleton.mpr ⟨r,(sub_eq_zero.mp hv₁).symm⟩)

end AtGroup

namespace AtAxis

variable (h : AtAxis a b c Z₀ i P s u T)
include h

open Ax

variable {v w : I → F₃}

theorem dep_small : finrank F₃ (Ax.dep a c P T s) ≤ 10 := by
  have := dep_dim a c P T s
  have := h.nine;have := h.outside;omega

theorem span_of_extra (hv : v ∈ (Ax.dep a c P T s)) (hn : v ∉ (input b s).range) (hw : w ∈ (Ax.dep a c P T s)) :
    ∃ B, ∃ r : F₃, input b s B + r • v = w := by
  rw [span_dim (actual_dep h) (by rw [actual_dim h.toAtFrame];exact h.dep_small) hv hn] at hw
  obtain ⟨_,⟨B,rfl⟩,_,hr,he⟩ := mem_sup.mp hw
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hr
  exact ⟨B,r,he⟩

theorem physical_mem (hv : Physical a c P v A) (ht : (Function.support v) ⊆ s) : v ∈ (input b s).range := by
  by_contra hn
  have hv' := hv.depends ht h.pencil
  have hk : finrank F₃ ((relations a c (byCols P) T s)) ≤ 9 := by
    have := dep_dim a c P T s
    have hh := finrank_mono (sup_le (actual_dep h) ((span_singleton_le_iff_mem _ _).mpr hv'))
    rw [dim_extend hn,actual_dim h.toAtFrame] at hh
    have := h.outside;omega
  obtain ⟨X,hx,hx',hh⟩ := h.best
  have hg : AtGroup a b c Z₀ i P s u T (u \ seen (maskList c s) X) := ⟨h,X,hx,hx',rfl⟩
  have hu : u.ncard = 19 := h.all ▸ h.outside
  obtain ⟨w,hw,he⟩ := hg.obstruction (by have := hg.no_six_low hk;omega) (by have := hg.a_group;omega)
  obtain ⟨B,r,rfl⟩ := h.span_of_extra hv' hn (dep_mono a c P T hg.out hw)
  exact he _ ((actual h.toAtFrame B).add (hv.smul r))

theorem physical_eq (hv : Physical a c P v A) (ht : (Function.support v) ⊆ s) : v = input b s A := by
  obtain ⟨B,rfl⟩ := h.physical_mem hv ht
  have he := hv.sub (actual h.toAtFrame B)
  rw [sub_self] at he
  have hm : A-B ∈ image a c P ∅ := ⟨0,by simp,he⟩
  have hn : A-B = 0 := by
    by_contra hn
    have := wide h (Set.empty_subset _) hm hn
    have hh := width_le c ∅;rw [Set.ncard_empty] at hh;omega
  rw [sub_eq_zero.mp hn]

end AtAxis

namespace Ax

variable {v w : I → F₃}

def Tracks (a c : I → M F₃) (P : Lines F₃) (v : I → F₃) (Z : M F₃) : Prop :=
  ∃ X ∈ byCols P, ∀ j, trace (a j * X) = trace (c j * Z) * v j

def parameters (a c : I → M F₃) (P : Lines F₃) (T : Family F₃) (s : Set I) : Space F₃ I where
  carrier := {v | Function.support v ⊆ s ∧ ∀ Z ∈ T, Tracks a c P v Z}
  zero_mem' := ⟨by simp,fun _ _ => ⟨0,zero_mem _,by simp⟩⟩
  add_mem' := by
    rintro v w ⟨hv,hv'⟩ ⟨hw,hw'⟩
    refine ⟨(Function.support_add v w).trans (Set.union_subset hv hw),fun Z hz => ?_⟩
    obtain ⟨A,hA,hA'⟩ := hv' Z hz
    obtain ⟨B,hB,hB'⟩ := hw' Z hz
    exact ⟨A+B,add_mem hA hB,fun j => by rw [Pi.add_apply,mul_add,trace_add,hA',hB',mul_add]⟩
  smul_mem' := by
    rintro r v ⟨hv,hv'⟩
    refine ⟨fun i hi => hv (by change v i ≠ 0;intro he;exact hi (by simp [he])),fun Z hz => ?_⟩
    obtain ⟨A,hA,hA'⟩ := hv' Z hz
    exact ⟨r • A,smul_mem _ _ hA,fun j => by
      rw [Pi.smul_apply,mul_smul_comm,trace_smul,hA',smul_eq_mul,smul_eq_mul,mul_left_comm]⟩

theorem tracks_pair (h : AtAxis a b c Z₀ i P s u T)
    (hz : Z ∈ T) (hy : Y ∈ T) (hzy : Apart F₃ Z Y) (ht : (Function.support v) ⊆ s)
    (he : Tracks a c P v Z) (hf : Tracks a c P v Y) : v ∈ parameters a c P T s := by
  refine ⟨ht,fun U hu => ?_⟩
  rw [← hzy.basis h.two hz hy] at hu
  obtain ⟨_,hr,_,ht,rfl⟩ := mem_sup.mp hu
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hr
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp ht
  obtain ⟨A,ha,ha'⟩ := he
  obtain ⟨B,hb,hb'⟩ := hf
  refine ⟨r • A + t • B,add_mem (smul_mem _ _ ha) (smul_mem _ _ hb),fun j => ?_⟩
  simp only [mul_add,mul_smul_comm,trace_add,trace_smul,smul_eq_mul,ha',hb']
  ring

end Ax

namespace AtAxis

variable (h : AtAxis a b c Z₀ i P s u T)
include h

section

open Ax

def undo : (I → F₃) →ₗ[F₃] M F₃ :=
  ((readout a).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h.formula.detect)).choose

theorem undo_read (A : M F₃) : h.undo (readout a A) = A :=
  DFunLike.congr_fun ((readout a).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr h.formula.detect)).choose_spec A

def chart : M F₃ →ₗ[F₃] ((Ax.parameters a c P T s) →ₗ[F₃] M F₃) where
  toFun Z := h.undo.comp ((scale (readout c Z)).comp (Ax.parameters a c P T s).subtype)
  map_add' X Y := by
    apply LinearMap.ext
    intro w
    change h.undo (readout c (X + Y) * w.val) =
      h.undo (readout c X * w.val) + h.undo (readout c Y * w.val)
    rw [map_add,add_mul,map_add]
  map_smul' r X := by
    apply LinearMap.ext
    intro w
    change h.undo (readout c (r • X) * w.val) = r • h.undo (readout c X * w.val)
    rw [map_smul,smul_mul_assoc,map_smul]

theorem chart_eq (v : (Ax.parameters a c P T s)) (he : ∀ j, trace (a j * A) = trace (c j * Z) * v.val j) :
    (h.chart Z) v = A := by
  change h.undo (readout c Z * v.val) = A
  rw [← show readout a A = readout c Z * v.val from funext he,h.undo_read]

theorem chart_read (hz : Z ∈ T) (v : (Ax.parameters a c P T s)) :
    (h.chart Z) v ∈ byCols P ∧ ∀ j, trace (a j * (h.chart Z) v) = trace (c j * Z) * v.val j := by
  obtain ⟨A,hA,hA'⟩ := v.property.2 Z hz
  rw [h.chart_eq v hA']
  exact ⟨hA,hA'⟩

theorem chart_pair (hz : Z ∈ T) (hy : Y ∈ T) (hzy : Apart F₃ Z Y)
    (ha : A ∈ byCols P) (hb : B ∈ byCols P)
    (he : ∀ j ∈ s, trace (c j * Y) * trace (a j * A) = trace (c j * Z) * trace (a j * B)) :
    ∃ v : (Ax.parameters a c P T s), (h.chart Z) v = A ∧ (h.chart Y) v = B := by
  have hh := hzy.seen_union h.two hz hy (maskList c s)
  rw [h.union,h.all,mask_seen,mask_seen] at hh
  have hs : ∀ j, ∃ t : F₃, (t ≠ 0 → j ∈ s) ∧ trace (a j * A) = trace (c j * Z) * t ∧
      trace (a j * B) = trace (c j * Y) * t := by
    intro j
    by_cases hj : j ∈ s
    · have h₀ := he j hj
      rcases hh.ge hj with hj'|hj'
      · have hk : trace (c j * Z) ≠ 0 := hj'.2
        refine ⟨trace (a j * A) / trace (c j * Z),fun _ => hj,?_,?_⟩
        · rw [mul_div_cancel₀ _ hk]
        rw [← mul_div_assoc,eq_div_iff hk,mul_comm,h₀]
      have hk : trace (c j * Y) ≠ 0 := hj'.2
      refine ⟨trace (a j * B) / trace (c j * Y),fun _ => hj,?_,?_⟩
      · rw [← mul_div_assoc,eq_div_iff hk,mul_comm,h₀]
      rw [mul_div_cancel₀ _ hk]
    refine ⟨0,fun h => (h rfl).elim,?_,?_⟩
    · rw [mul_zero];exact not_not.mp fun hk => hj (h.outer.le (seen_active a ha hk))
    rw [mul_zero];exact not_not.mp fun hk => hj (h.outer.le (seen_active a hb hk))
  choose v hv using hs
  have hv' := tracks_pair h hz hy hzy (v := v) (fun j => (hv j).1)
    ⟨A,ha,fun j => (hv j).2.1⟩ ⟨B,hb,fun j => (hv j).2.2⟩
  exact ⟨⟨v,hv'⟩,h.chart_eq _ (fun j => (hv j).2.1),h.chart_eq _ (fun j => (hv j).2.2)⟩

theorem chart_size : 12 ≤ finrank F₃ ((relations a c (byCols P) T s)) + finrank F₃ (Ax.parameters a c P T s) := by
  obtain ⟨Z,hz,Y,hy,hzy⟩ := some_pair h.two.ge
  let f (U : M F₃) := ((scale (words c s U)).comp (words a s)).domRestrict (byCols P)
  let r := (f Y).coprod (-(f Z))
  have hr : r.range ≤ ((relations a c (byCols P) T s)) := by
    rintro _ ⟨⟨A,B⟩,rfl⟩
    change f Y A + -f Z B ∈ _
    exact add_mem (raw_sub a c _ s hy ⟨_,⟨A.val,A.property,rfl⟩,rfl⟩)
      (neg_mem (raw_sub a c _ s hz ⟨_,⟨B.val,B.property,rfl⟩,rfl⟩))
  let p := ((h.chart Z).codRestrict (byCols P) fun v => (h.chart_read hz v).1).prod
    ((h.chart Y).codRestrict (byCols P) fun v => (h.chart_read hy v).1)
  have he : r.ker ≤ p.range := by
    rintro ⟨A,B⟩ hu
    have hh := sub_eq_zero.mp (show f Y A - f Z B = 0 by
      rw [sub_eq_add_neg];exact hu)
    obtain ⟨v,hv,hv'⟩ := h.chart_pair hz hy hzy A.property B.property
      (fun j hj => congrFun hh ⟨j,hj⟩)
    exact ⟨v,Prod.ext (Subtype.ext hv) (Subtype.ext hv')⟩
  have hh := r.finrank_range_add_finrank_ker
  rw [Module.finrank_prod,h.six] at hh
  exact hh.ge.trans (Nat.add_le_add (finrank_mono hr) ((finrank_mono he).trans p.finrank_range_le))

theorem chart_seen (hz : Z ∈ T) (v : (Ax.parameters a c P T s)) :
    seen a ((h.chart Z) v) = (Function.support v.val) ∩ seen c Z := by
  ext j
  change trace (a j * (h.chart Z) v) ≠ 0 ↔ v.val j ≠ 0 ∧ trace (c j * Z) ≠ 0
  rw [(h.chart_read hz v).2 j,mul_ne_zero_iff,and_comm]

theorem chart_inj (hz : Z ∈ T) (hz' : Z ≠ 0) : Function.Injective (h.chart Z) := by
  let g := ((u \ seen (maskList c s) Z))
  have hg : AtGroup a b c Z₀ i P s u T g := ⟨h,Z,hz,hz',rfl⟩
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  have hh : Function.support v.val ⊆ g := by
    intro j hj
    refine ⟨h.all.ge (v.property.1 hj),fun hk => ?_⟩
    rw [mask_seen] at hk
    have hu := (h.chart_seen hz v).ge ⟨hj,hk.2⟩
    rw [hv] at hu
    exact hu (by simp)
  have he : (((byCols P) ⊓ perp (hull a (u \ g)) : Family F₃)) = ⊥ := by
    have hc := read_sum a (byCols P) (u \ g)
    rw [hg.no_private,h.six] at hc
    exact Submodule.finrank_eq_zero.mp (by omega)
  obtain ⟨_,_,_,_,_,Y,hy,hy'⟩ := hg.covered
  have hf : (h.chart Y) v ∈ (((byCols P) ⊓ perp (hull a (u \ g)) : Family F₃)) := by
    refine ⟨(h.chart_read hy v).1,mem_perp_hull.mpr fun j hj => ?_⟩
    exact not_not.mp fun hk => hj.2 (hh ((h.chart_seen hy v).le hk).1)
  rw [he] at hf
  have hv' : (h.chart Y) v = 0 := hf
  refine Subtype.ext (funext fun j => not_not.mp fun hj => ?_)
  have hu := (h.chart_seen hy v).ge ⟨hj,hy' (hh hj)⟩
  rw [hv'] at hu
  exact hu (by simp)

theorem chart_rank (hz : Z ∈ T) (hz' : Z ≠ 0) :
    finrank F₃ (h.chart Z).range = finrank F₃ (Ax.parameters a c P T s) :=
  LinearMap.finrank_range_of_inj (h.chart_inj hz hz')

end

theorem private_zero (hz : Z ∈ T) (hz' : Z ≠ 0) (hx : X ∈ byCols P)
    (he : Disjoint (seen a X) (seen c Z)) : X = 0 := by
  let g := ((u \ seen (maskList c s) Z))
  have hg : AtGroup a b c Z₀ i P s u T g := ⟨h,Z,hz,hz',rfl⟩
  have hh : (((byCols P) ⊓ perp (hull a (u \ g)) : Family F₃)) = ⊥ := by
    have hc := read_sum a (byCols P) (u \ g)
    rw [hg.no_private,h.six] at hc
    exact Submodule.finrank_eq_zero.mp (by omega)
  have hl : X ∈ (((byCols P) ⊓ perp (hull a (u \ g)) : Family F₃)) := by
    refine ⟨hx,mem_perp_hull.mpr fun j hj => ?_⟩
    exact not_not.mp fun hk => hj.2 ⟨hj.1,fun ht =>
      Set.disjoint_left.mp he hk ((mask_seen c s Z).le ht).2⟩
  rw [hh] at hl;exact hl

theorem two_extra (hx : X ∈ byCols P) (hn : X ≠ 0) :
    3 * X.rank + 2 ≤ width c ((seen a X)) := by
  have hh := h.formula.gives (Set.Subset.refl ((seen a X)))
  have ha : T ⊔ perp (hull c ((seen a X))) ≤ perp (byCols (cPart X)) := by
    refine sup_le (h.annihilator.trans (perp_anti (cols_sub (cPart_le.mpr hx)))) ?_
    exact perp_anti hh.left_space
  have he : T ⊓ perp (hull c ((seen a X))) = ⊥ := by
    refine eq_bot_iff.mpr fun Z hZ => show Z = 0 from by_contra ?_
    intro hz
    exact hn (h.private_zero hZ.1 hz hx (Set.disjoint_left.mpr fun j hj hk =>
      hk (mem_perp_hull.mp hZ.2 j hj)))
  have hb := finrank_sup_add_finrank_inf_eq T (perp (hull c ((seen a X))))
  rw [he,finrank_bot,h.two] at hb
  have hc := perp_dim (byCols (cPart X))
  rw [cols_dim,cPart_dim] at hc
  have := finrank_mono ha;have := dim_perp_hull c ((seen a X));omega

theorem weights (hx : X ∈ byCols P) (hn : X ≠ 0) :
    (wt a X = 7 ∧ X.rank = 1) ∨ 9 ≤ wt a X := by
  have hr := rank_nonzero hn
  have := h.six_weight hx hn
  have hl := rank_le_cols hx
  rw [h.plane] at hl
  by_cases ho : X.rank = 1
  · have hh := h.caps.dyad_width h.formula h.length ho
    dsimp only at hh;unfold wt at *;omega
  have hr : X.rank = 2 := by omega
  by_cases ht : 9 ≤ wt a X
  · exact .inr ht
  have := h.two_extra hx hn
  have := h.formula.factor_rank X
  have he : byRows (rPart X) = hull b ((seen a X)) := by
    refine eq_of_le_of_finrank_le (h.formula.gives (Set.Subset.refl ((seen a X)))).right_space ?_
    rw [rows_dim,rPart_dim];change width b ((seen a X)) ≤ _;omega
  have := h.caps.physical h.formula.cycle ((rPart_dim X).trans hr) he.ge
  have := width_le c ((seen a X));omega

theorem seven_pair (hx : X ∈ byCols P) (hn : X ≠ 0) (hw : wt a X ≤ 8)
    (hj : j ∈ ((seen a X))) (hk : k ∈ ((seen a X))) (hjk : j ≠ k) : Apart F₃ (b k) (b j) := by
  obtain ⟨hw',hr⟩ := (h.weights hx hn).resolve_right (by omega)
  refine ⟨h.formula.cycle.live22 h.length k,?_⟩
  intro hh
  obtain ⟨d,hd⟩ := mem_span_singleton.mp hh
  let v := trace (a j * X) / trace (a k * X)
  let a' := fun l => if l = j then a j - v • a k else a l
  have he : seen a' X = ((seen a X)) \ {j} := by
    ext l
    by_cases hlj : l = j
    · simp [seen,a',v,hlj,Matrix.sub_mul,div_mul_cancel₀ _ (show trace (a k * X) ≠ 0 from hk)]
    simp [seen,a',hlj]
  have hv := h.caps.dyad_width (h.formula.pair_move hjk hd.symm v) h.length hr
  dsimp only at hv
  have : (seen a' X).ncard = 6 := by
    rw [he,Set.ncard_sdiff_singleton_of_mem hj]
    unfold wt at hw'
    omega
  unfold a' at this;omega

theorem short_hit (hx : X ∈ byCols P) (hn : X ≠ 0) (hw : wt a X ≤ 8)
    (hz : Z ∈ T) (hz' : Z ≠ 0) : 3 ≤ (((seen a X)) ∩ seen c Z).ncard := by
  obtain ⟨j,hj,hzj⟩ := Set.not_disjoint_iff.mp (fun he => hn (h.private_zero hz hz' hx he))
  have he : Z * X = 0 := Panel.rows_zero (h.pencil hz) (by rwa [normal_normal])
  have hh := h.formula.cycle.cycle.inter_relation (Set.inter_comm _ _).le ⟨hzj,hj⟩ he
  have hl := finrank_mono ((span_singleton_le_iff_mem _ _).mpr
    (mem_hull b (show j ∈ ((seen a X)) ∩ seen c Z from ⟨hj,hzj⟩)))
  rw [finrank_span_singleton (h.formula.cycle.live22 h.length j)] at hl
  unfold width at hh
  by_contra! hsmall
  obtain ⟨k,l,hkl,hp⟩ := Set.ncard_eq_two.mp (show (((seen a X)) ∩ seen c Z).ncard = 2 by omega)
  have hk := hp.ge (show k ∈ ({k,l} : Set I) by simp)
  have hl := hp.ge (show l ∈ ({k,l} : Set I) by simp)
  have hm := finrank_mono (sup_le ((span_singleton_le_iff_mem _ _).mpr (mem_hull b hl))
    ((span_singleton_le_iff_mem _ _).mpr (mem_hull b hk)))
  rw [(h.seven_pair hx hn hw hk.1 hl.1 hkl).dim] at hm
  omega

end AtAxis

structure AxFive (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (d : Set I) : Prop
    extends AtGroup a b c Z₀ i P s u T d where
  five : d.ncard = 5
  low_k : finrank F₃ (relations a c (byCols P) T s) = 9

structure AxLow (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (d e f g : Set I) : Prop
    extends AtAxis a b c Z₀ i P s u T where
  part : Quads u d e f g
  first : AxFive a b c Z₀ i P s u T d
  second : AxFive a b c Z₀ i P s u T e
  third : AxFive a b c Z₀ i P s u T f
  last : AtGroup a b c Z₀ i P s u T g
  last_four : g.ncard = 4

theorem AtAxis.low_cases (h : AtAxis a b c Z₀ i P s u T) (hk : finrank F₃ ((relations a c (byCols P) T s)) = 9) :
    ∃ d e f g, AxLow a b c Z₀ i P s u T d e f g := by
  obtain ⟨d,e,f,g,hq,hd,he,hf,hg⟩ := h.four
  have := hd.no_six_low hk.le
  have := he.no_six_low hk.le
  have := hf.no_six_low hk.le
  have := hg.no_six_low hk.le
  have := hq.total;have : u.ncard = 19 := h.all ▸ h.outside
  by_cases h₁ : d.ncard = 4
  · exact ⟨_,_,_,_,h,hq.perm.1,⟨he,by omega,hk⟩,⟨hf,by omega,hk⟩,⟨hg,by omega,hk⟩,hd,h₁⟩
  by_cases h₂ : e.ncard = 4
  · exact ⟨_,_,_,_,h,hq.perm.2.1,⟨hd,by omega,hk⟩,⟨hf,by omega,hk⟩,⟨hg,by omega,hk⟩,he,h₂⟩
  by_cases h₃ : f.ncard = 4
  · exact ⟨_,_,_,_,h,hq.perm.2.2,⟨hd,by omega,hk⟩,⟨he,by omega,hk⟩,⟨hg,by omega,hk⟩,hf,h₃⟩
  exact ⟨_,_,_,_,h,hq,⟨hd,by omega,hk⟩,⟨he,by omega,hk⟩,⟨hf,by omega,hk⟩,hg,by omega⟩

namespace AxLow

theorem swap (h : AxLow a b c Z₀ i P s u T d e f g) : AxLow a b c Z₀ i P s u T e d f g :=
  ⟨h.toAtAxis,⟨by rw [Set.union_comm e d,h.part.cover],h.part.st.symm,h.part.tv,h.part.tw,
    h.part.sv,h.part.sw,h.part.vw⟩,h.second,h.first,h.third,h.last,h.last_four⟩

theorem turn (h : AxLow a b c Z₀ i P s u T d e f g) : AxLow a b c Z₀ i P s u T e f d g :=
  ⟨h.toAtAxis,⟨by have := h.part.cover;grind,h.part.tv,h.part.st.symm,h.part.tw,
    h.part.sv.symm,h.part.vw,h.part.sw⟩,h.second,h.third,h.first,h.last,h.last_four⟩

end AxLow

namespace AxFive

variable (h : AxFive a b c Z₀ i P s u T d)
include h

theorem three : readWidth a (byCols P) d = 3 := by
  have := (h.reads h.out).2.2.1 h.five.ge;have := h.a_group;have := h.low_k;omega

theorem half : finrank F₃ ((omitOn a (byCols P) d)) = 3 := by
  have hh := read_sum a (byCols P) d
  rw [h.six,h.three] at hh
  unfold omitOn;omega

theorem local_two : finrank F₃ (Ax.dep a c P T d) = 2 := by
  have := Ax.local_dim h.toAtGroup (Set.Subset.refl _);have := h.five;have := h.three;omega

theorem on_chart (hz : Z ∈ T) (hz' : Z ≠ 0) (he : d = ((u \ seen (maskList c s) Z))) :
    (h.chart Z).range = ((omitOn a (byCols P) d)) := by
  refine eq_of_le_of_finrank_le ?_ ?_
  · rintro _ ⟨v,rfl⟩
    refine ⟨(h.chart_read hz v).1,mem_perp_hull.mpr fun j hj => ?_⟩
    exact not_not.mp fun hk => (he.le hj).2 ((mask_seen c s Z).ge
      ⟨h.out hj,((h.chart_seen hz v).le hk).2⟩)
  rw [h.chart_rank hz hz',h.half]
  have := h.chart_size;have := h.low_k;omega

theorem dim_j : finrank F₃ (Ax.parameters a c P T s) = 3 := by
  obtain ⟨Z,hz,hz',he⟩ := h.word
  rw [← h.chart_rank hz hz',h.on_chart hz hz' he,h.half]

theorem common (he : AxFive a b c Z₀ i P s u T e) (hde : Disjoint d e)
    (hy : Y ∈ T) : (h.chart Y).range ≤ (((omitOn a (byCols P) d) ⊔ (omitOn a (byCols P) e) : Family F₃)) := by
  obtain ⟨A,ha,ha',hd⟩ := h.word
  obtain ⟨B,hb,hb',he'⟩ := he.word
  have hh : Apart F₃ A B := by
    refine ⟨ha',fun ht => ?_⟩
    obtain ⟨k,hk⟩ := Set.nonempty_of_ncard_ne_zero (show d.ncard ≠ 0 by rw [h.five];decide)
    have hw := hd.le hk
    exact Set.disjoint_left.mp hde hk (he'.ge ⟨hw.1,fun hl => hw.2
      ((active_line _ _).le (seen_active _ ht hl))⟩)
  rw [← hh.basis h.two ha hb] at hy
  obtain ⟨_,hr,_,ht,rfl⟩ := mem_sup.mp hy
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hr
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp ht
  rintro _ ⟨v,rfl⟩
  rw [map_add,map_smul,map_smul,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply]
  exact Submodule.add_mem_sup
    (smul_mem _ _ ((h.on_chart ha ha' hd).le ⟨v,rfl⟩))
    (smul_mem _ _ ((he.on_chart hb hb' he').le ⟨v,rfl⟩))

theorem inside_common (he : AxFive a b c Z₀ i P s u T e) (hde : Disjoint d e)
    (hf : AxFive a b c Z₀ i P s u T f) : ((omitOn a (byCols P) f)) ≤ (((omitOn a (byCols P) d) ⊔ (omitOn a (byCols P) e) : Family F₃)) := by
  obtain ⟨Z,hz,hn,ht⟩ := hf.word
  rw [← hf.on_chart hz hn ht]
  exact h.common he hde hz

theorem meet (he : AxFive a b c Z₀ i P s u T e) (hde : Disjoint d e) :
    finrank F₃ (((omitOn a (byCols P) d) ⊓ (omitOn a (byCols P) e) : Family F₃)) ≤ 1 := by
  by_contra! hlarge
  obtain ⟨X,hx,Y,hy,hxy⟩ := some_pair hlarge
  have hh (A : M F₃) (ha : A ∈ (((omitOn a (byCols P) d) ⊓ (omitOn a (byCols P) e) : Family F₃))) (hn : A ≠ 0) : 7 ≤ wt a A := by
    have := h.weights ha.1.1 hn;omega
  have := hh X hx hxy.1
  have := hh Y hy hxy.ne
  have := hh _ (add_mem hx hy) hxy.add_nonzero
  have := hh _ (sub_mem hx hy) hxy.sub_nonzero
  have hv : seen a X ∪ seen a Y ⊆ s \ (d ∪ e) := by
    have hl := h.shortened d
    have hr := h.shortened e
    have := (seen_active a hx.1).trans hl;have := (seen_active a hx.2).trans hr
    have := (seen_active a hy.1).trans hl;have := (seen_active a hy.2).trans hr
    grind
  have := Set.ncard_mono hv
  have := Set.ncard_sdiff_add_ncard_of_subset (Set.union_subset h.out he.out)
  have := Set.ncard_union_eq hde;have := h.outside;have := h.five;have := he.five
  have := four_weights a X Y;omega

theorem joint (he : AxFive a b c Z₀ i P s u T e) (hde : Disjoint d e) :
    5 ≤ finrank F₃ (((omitOn a (byCols P) d) ⊔ (omitOn a (byCols P) e) : Family F₃)) := by
  have := h.meet he hde;have := finrank_sup_add_finrank_inf_eq ((omitOn a (byCols P) d)) ((omitOn a (byCols P) e))
  have := h.half;have := he.half;omega

theorem line_left : finrank F₃ ((leftDirs (perp (hull b (u \ d))))) = 1 := by
  have hh := Near.columns_bound (t := (u \ d)) h.formula h.plane h.outer.le
  rw [h.all,Set.sdiff_sdiff_cancel_left h.out,h.three] at hh
  rw [← h.all] at hh
  obtain ⟨B,hB,hb⟩ := h.big_input h.five
  have he := finrank_mono (show cPart B ≤ ((leftDirs (perp (hull b (u \ d))))) from cPart_le.mpr ((left_min.mp le_rfl) hB))
  rw [cPart_dim] at he
  have := rank_nonzero hb
  change 2 * finrank F₃ ((leftDirs (perp (hull b (u \ d))))) ≤ _ at hh;omega

theorem kills : ((omitOn a (byCols P) d)) ≤ rectangle P (normal ((leftDirs (perp (hull b (u \ d)))))) := by
  intro X hx
  refine ⟨hx.1,Near.rows_of_zero fun B hB => ?_⟩
  have he := Ax.actual_local h.toAtAxis hB
  have hf := Ax.actual h.toAtFrame B X hx.1
  rw [hf]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : Ax.input b s B j = 0
  · simp [hj]
  rw [mem_perp_hull.mp hx.2 _ (Ax.supported he hj),zero_mul,zero_smul]

theorem different (he : AxFive a b c Z₀ i P s u T e) (hde : Disjoint d e) :
    ((leftDirs (perp (hull b (u \ d))))) ≠ ((leftDirs (perp (hull b (u \ e))))) := by
  intro hh
  have hh' := he.kills
  rw [← hh] at hh'
  have hu := finrank_mono (sup_le h.kills hh')
  rw [rect_dim h.plane,plane_normal h.line_left] at hu
  have := h.joint he hde;omega

theorem span_two (he : AxFive a b c Z₀ i P s u T e) (hde : Disjoint d e) :
    finrank F₃ (((leftDirs (perp (hull b (u \ d))))) ⊔ ((leftDirs (perp (hull b (u \ e))))) : Lines F₃) = 2 := by
  have hh := finrank_sup_add_finrank_inf_eq ((leftDirs (perp (hull b (u \ d))))) ((leftDirs (perp (hull b (u \ e)))))
  rw [h.line_left,he.line_left] at hh
  by_contra hn
  have hs : ((leftDirs (perp (hull b (u \ d))))) ⊓ ((leftDirs (perp (hull b (u \ e))))) = ((leftDirs (perp (hull b (u \ d))))) :=
    eq_of_le_of_finrank_le inf_le_left (by rw [h.line_left];exact Nat.pos_of_ne_zero fun hz => hn (by rw [hz,add_zero] at hh;exact hh))
  exact h.different he hde (eq_of_le_of_finrank_le (inf_eq_left.mp hs)
    (by rw [h.line_left,he.line_left]))

end AxFive

namespace Ax

variable {v w : I → F₃}

omit [Fintype I] in
theorem rows_both (h : X ∈ byRows (normal P)) (h' : X ∈ byRows (normal Q)) :
    X ∈ byRows (normal (P ⊔ Q)) := by
  apply mem_rows.mpr
  intro i
  refine normal_mem.mpr fun w hw => ?_
  obtain ⟨p,hp,q,hq,rfl⟩ := mem_sup.mp hw
  rw [dotProduct_add,normal_mem.mp (mem_rows.mp h i) p hp,
    normal_mem.mp (mem_rows.mp h' i) q hq,add_zero]

omit [Fintype I] in
theorem blocks_both (h : X ∈ byRows (normal P)) (h' : X ∈ byRows (normal Q))
    (hr : finrank F₃ (P ⊔ Q : Lines F₃) = 2) (hn : X ≠ 0) :
    X.rank = 1 ∧ ∀ B, X * B = 0 → B ∈ byCols (P ⊔ Q) := by
  have hh := rows_both h h'
  have hl := rank_le_rows hh
  rw [normal_line hr] at hl
  have hx : X.rank = 1 := by have := rank_nonzero hn;omega
  refine ⟨hx,fun B hb => ?_⟩
  have he : rPart X = normal (P ⊔ Q) :=
    eq_of_le_of_finrank_le (rPart_le.mpr hh) (by rw [rPart_dim,hx,normal_line hr])
  have := at_zero_cols hb
  rwa [he,normal_normal] at this

end Ax

namespace AtGroup

variable (h : AtGroup a b c Z₀ i P s u T g)
include h

theorem v_test (v : (Ax.parameters a c P T s)) (hv : v ≠ 0) :
    ∃ X ∈ byCols P, X ≠ 0 ∧ seen a X = (Function.support v.val) \ g := by
  obtain ⟨Z,hz,hn,he,_⟩ := h.covered
  refine ⟨_,(h.chart_read hz v).1,fun hh => hv (h.chart_inj hz hn
    (hh.trans (map_zero _).symm)),?_⟩
  rw [h.chart_seen hz v]
  have hs : (Function.support v.val) ⊆ s := v.property.1
  rw [mask_seen,h.all] at he
  exact Set.Subset.antisymm (fun j hj => ⟨hj.1,(he.le ⟨hs hj.1,hj.2⟩).2⟩)
    (fun j hj => ⟨hj.1,(he.ge ⟨hs hj.1,hj.2⟩).2⟩)

theorem pair_numbers (hd : AtGroup a b c Z₀ i P s u T d)
    (he : AtGroup a b c Z₀ i P s u T e) (hde : Disjoint d e)
    (v : (Ax.parameters a c P T s)) (hv : v ≠ 0) (hh : (Function.support v.val) \ g = (d ∩ (Function.support v.val)) ∪ (e ∩ (Function.support v.val))) :
    ((d ∩ (Function.support v.val)).ncard + (e ∩ (Function.support v.val)).ncard = 7 ∧
     3 ≤ (d ∩ (Function.support v.val)).ncard ∧ 3 ≤ (e ∩ (Function.support v.val)).ncard) ∨
     9 ≤ (d ∩ (Function.support v.val)).ncard + (e ∩ (Function.support v.val)).ncard := by
  obtain ⟨X,hx,hx',hs⟩ := h.v_test v hv
  rw [hh] at hs
  have ht : wt a X = (d ∩ (Function.support v.val)).ncard + (e ∩ (Function.support v.val)).ncard := by
    rw [wt,hs,Set.ncard_union_eq (hde.mono Set.inter_subset_left Set.inter_subset_left)]
  rcases h.weights hx hx' with h₀|h₀
  · have hl {f : Set I} (hb : AtGroup a b c Z₀ i P s u T f) : 3 ≤ (((seen a X)) \ f).ncard := by
      obtain ⟨Z,hz,hz',hh,_⟩ := hb.covered
      have hw := (seen_active a hx).trans h.outer.le
      rw [mask_seen,h.all] at hh
      rw [show seen a X \ f = seen a X ∩ seen c Z from Set.Subset.antisymm
        (fun j hj => ⟨hj.1,(hh.ge ⟨hw hj.1,hj.2⟩).2⟩) (fun j hj => ⟨hj.1,(hh.le ⟨hw hj.1,hj.2⟩).2⟩)]
      exact h.short_hit hx hx' (by omega) hz hz'
    have hm := Set.disjoint_left.mp hde
    have hu := hl hd
    have hw := hl he
    rw [show ((seen a X)) \ d = e ∩ (Function.support v.val) by grind] at hu
    rw [show ((seen a X)) \ e = d ∩ (Function.support v.val) by grind] at hw
    exact .inl ⟨by omega,hw,hu⟩
  exact .inr (h₀.trans_eq ht)

end AtGroup

namespace AxLow

section

variable (h : AxLow a b c Z₀ i P s u T d e f g)
include h

theorem body (v : (Ax.parameters a c P T s)) (hv : v ≠ 0) (he : Disjoint e (Function.support v.val)) :
    f ⊆ (Function.support v.val) ∧ g ⊆ (Function.support v.val) := by
  have hc : (Function.support v.val) ⊆ d ∪ f ∪ g := by
    intro j hj
    have := h.part.cover.ge (h.all.ge (v.property.1 hj))
    have := Set.disjoint_right.mp he hj
    grind
  have := h.part.st;have := h.part.sv;have := h.part.sw;have := h.part.vw
  have h₁ := h.first.pair_numbers h.third.toAtGroup h.last h.part.vw v hv (by grind)
  have h₂ := h.third.pair_numbers h.first.toAtGroup h.last h.part.sw v hv (by grind)
  have h₃ := h.last.pair_numbers h.first.toAtGroup h.third.toAtGroup h.part.sv v hv (by grind)
  have := Set.ncard_mono (Set.inter_subset_left (s := d) (t := (Function.support v.val)))
  have := Set.ncard_mono (Set.inter_subset_left (s := f) (t := (Function.support v.val)))
  have := Set.ncard_mono (Set.inter_subset_left (s := g) (t := (Function.support v.val)))
  have := h.first.five;have := h.third.five;have := h.last_four
  exact ⟨Set.inter_eq_left.mp (Set.eq_of_subset_of_ncard_le Set.inter_subset_left (by omega)),
    Set.inter_eq_left.mp (Set.eq_of_subset_of_ncard_le Set.inter_subset_left (by omega))⟩

theorem full_support (hx : X ∈ (((omitOn a (byCols P) d) ⊓ (omitOn a (byCols P) e) : Family F₃))) (hn : X ≠ 0) : ((seen a X)) = f ∪ g := by
  obtain ⟨Z,hz,hz',h₀⟩ := h.first.word
  obtain ⟨v,hv⟩ := (h.first.on_chart hz hz' h₀).ge hx.1
  have hv' : v ≠ 0 := by intro he;rw [he,map_zero] at hv;exact hn hv.symm
  have hx' : ((seen a X)) = (Function.support v.val) \ d := by
    rw [← hv,h.chart_seen hz v,h₀,mask_seen,h.all]
    have hs : (Function.support v.val) ⊆ s := v.property.1
    grind
  have hw := (seen_active a hx.2).trans (h.shortened _)
  have ht := h.body v hv' (by
    exact Set.disjoint_left.mpr fun j hj hk => (hw (hx'.ge
      ⟨hk,Set.disjoint_right.mp h.part.st hj⟩)).2 hj)
  have := h.part.cover;have := h.all
  have := h.part.sv;have := h.part.sw
  grind

end

theorem same (h : AxLow a b c Z₀ i P s u T d e f g) : (((omitOn a (byCols P) e)) ⊔ ((omitOn a (byCols P) f)) : Family F₃) = (((omitOn a (byCols P) d) ⊔ (omitOn a (byCols P) e) : Family F₃)) :=
  le_antisymm (sup_le le_sup_right (h.first.inside_common h.second h.part.st h.third))
    (sup_le (h.second.inside_common h.third h.part.tv h.first) le_sup_left)

theorem basic (_h : AxLow a b c Z₀ i P s u T d e f g) : (((omitOn a (byCols P) d) ⊔ (omitOn a (byCols P) e) : Family F₃)) ≤ byCols P :=
  sup_le inf_le_left inf_le_left

theorem join_or (h : AxLow a b c Z₀ i P s u T d e f g) :
    finrank F₃ (((omitOn a (byCols P) d) ⊔ (omitOn a (byCols P) e) : Family F₃)) = 5 ∨ (((omitOn a (byCols P) d) ⊔ (omitOn a (byCols P) e) : Family F₃)) = byCols P := by
  have := finrank_mono h.basic
  have := h.six
  have := h.first.joint h.second h.part.st
  by_cases hn : finrank F₃ (((omitOn a (byCols P) d) ⊔ (omitOn a (byCols P) e) : Family F₃)) = 5
  · exact .inl hn
  exact .inr (eq_of_le_of_finrank_le h.basic (by omega))

theorem cover_cols (h : AxLow a b c Z₀ i P s u T d e f g) : ((rectangle P (normal (leftDirs (perp (hull b (u \ d)))))) ⊔ (rectangle P (normal (leftDirs (perp (hull b (u \ e)))))) : Family F₃) = byCols P := by
  have hu : (rectangle P (normal (leftDirs (perp (hull b (u \ d)))))) ⊓ (rectangle P (normal (leftDirs (perp (hull b (u \ e)))))) ≤ rectangle P (normal (((leftDirs (perp (hull b (u \ d))))) ⊔ ((leftDirs (perp (hull b (u \ e))))))) :=
    fun _ hx => ⟨hx.1.1,Ax.rows_both hx.1.2 hx.2.2⟩
  have he := finrank_mono hu
  rw [rect_dim h.plane,normal_line (h.first.span_two h.second h.part.st)] at he
  have hh := finrank_sup_add_finrank_inf_eq (rectangle P (normal (leftDirs (perp (hull b (u \ d)))))) (rectangle P (normal (leftDirs (perp (hull b (u \ e))))))
  rw [rect_dim h.plane,rect_dim h.plane,plane_normal h.first.line_left,
    plane_normal h.second.line_left] at hh
  exact eq_of_le_of_finrank_le (sup_le inf_le_left inf_le_left) (by rw [h.six];omega)

end AxLow

structure AxFold (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (d e f g : Set I) : Prop
    extends AxLow a b c Z₀ i P s u T d e f g where
  joint_dim : finrank F₃ (((omitOn a (byCols P) d) ⊔ (omitOn a (byCols P) e) : Family F₃)) = 5

structure AxFlat (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (d e f g : Set I) : Prop
    extends AxFold a b c Z₀ i P s u T d e f g where
  full : (((omitOn a (byCols P) d) ⊔ (omitOn a (byCols P) e) ⊔ rectangle P (normal (leftDirs (perp (hull b (u \ d))))) : Family F₃)) = byCols P

namespace AxFold

variable (h : AxFold a b c Z₀ i P s u T d e f g)
include h

theorem swap : AxFold a b c Z₀ i P s u T e d f g :=
  ⟨h.toAxLow.swap,by rw [sup_comm,h.joint_dim]⟩

theorem turn : AxFold a b c Z₀ i P s u T e f d g :=
  ⟨h.toAxLow.turn,by rw [h.same,h.joint_dim]⟩

theorem meet_one : finrank F₃ (((omitOn a (byCols P) d) ⊓ (omitOn a (byCols P) e) : Family F₃)) = 1 := by
  have hh := finrank_sup_add_finrank_inf_eq ((omitOn a (byCols P) d)) ((omitOn a (byCols P) e))
  rw [h.joint_dim,h.first.half,h.second.half] at hh
  omega

theorem whole (hn : ¬ AxFlat a b c Z₀ i P s u T d e f g) : (rectangle P (normal (leftDirs (perp (hull b (u \ d)))))) ≤ (((omitOn a (byCols P) d) ⊔ (omitOn a (byCols P) e) : Family F₃)) := by
  by_contra ht
  have hh : (((omitOn a (byCols P) d) ⊔ (omitOn a (byCols P) e) : Family F₃)) < (((omitOn a (byCols P) d) ⊔ (omitOn a (byCols P) e) ⊔ rectangle P (normal (leftDirs (perp (hull b (u \ d))))) : Family F₃)) := lt_of_le_not_ge le_sup_left (fun hl => ht (le_sup_right.trans hl))
  have := finrank_lt_finrank_of_lt hh
  exact hn ⟨h,eq_of_le_of_finrank_le (sup_le h.basic inf_le_left) (by
    rw [h.six];have := h.joint_dim;omega)⟩

theorem either : AxFlat a b c Z₀ i P s u T d e f g ∨ AxFlat a b c Z₀ i P s u T e d f g := by
  by_contra! hh
  have he := h.swap.whole hh.2
  rw [sup_comm] at he
  have hl := sup_le (h.whole hh.1) he
  rw [h.cover_cols] at hl
  have := finrank_mono hl;have := h.joint_dim;have := h.six;omega

theorem choose : ∃ d e f, AxFlat a b c Z₀ i P s u T d e f g ∧ AxFlat a b c Z₀ i P s u T e d f g := by
  by_cases hd : AxFlat a b c Z₀ i P s u T d e f g
  · rcases h.turn.either with he|hf
    · exact ⟨d,e,f,hd,h.swap,by rw [sup_comm (omitOn a (byCols P) e) (omitOn a (byCols P) d),← h.same];exact he.full⟩
    exact ⟨d,f,e,⟨h.turn.turn.swap,by rw [sup_comm ((omitOn a (byCols P) d)) ((omitOn a (byCols P) f)),h.turn.same,h.same,hd.full]⟩,
      h.turn.turn,by rw [h.turn.same,sup_comm ((omitOn a (byCols P) e)) ((omitOn a (byCols P) f))];exact hf.full⟩
  have he := h.either.resolve_left hd
  refine ⟨e,f,d,⟨h.turn,by rw [h.same,sup_comm ((omitOn a (byCols P) d)) ((omitOn a (byCols P) e))];exact he.full⟩,?_⟩
  rcases h.turn.turn.either with hf|hd'
  · exact ⟨h.turn.swap,by rw [sup_comm (omitOn a (byCols P) f) (omitOn a (byCols P) e),← h.turn.same];exact hf.full⟩
  exact (hd ⟨h,by rw [← h.same,← h.turn.same,sup_comm (omitOn a (byCols P) f) (omitOn a (byCols P) d)];exact hd'.full⟩).elim

end AxFold

namespace AxFive

variable (h : AxFive a b c Z₀ i P s u T d)
include h

open Ax

theorem elsewhere (he : e ⊆ s) (hde : Disjoint d e) :
    ∃ Z ∈ T, Z ≠ 0 ∧ e ⊆ seen c Z ∧ d ⊆ (seen c Z)ᶜ := by
  obtain ⟨Z,hz,hn,hh,hd,_⟩ := h.covered
  rw [h.all,mask_seen] at hh
  exact ⟨Z,hz,hn,fun k hk => (hh.ge ⟨he hk,Set.disjoint_right.mp hde hk⟩).2,hd⟩

theorem pair_input (he : AxFive a b c Z₀ i P s u T e) (hde : Disjoint d e) :
    finrank F₃ (perp (hull b (u \ (d ∪ e)))) ≤ 3 := by
  let L := perp (hull b (u \ (d ∪ e)))
  let R := dep a c P T (d ∪ e)
  have hc : finrank F₃ R ≤ 4 := by
    obtain ⟨X,hx,_,hx',hx''⟩ := h.elsewhere he.out hde
    obtain ⟨Y,hy,_,hy',_⟩ := he.elsewhere h.out hde.symm
    have hh := FiveOuter.rank_pair a c (byCols P) Set.subset_union_left hy hy' hx
      Set.subset_union_right hx' hx''
    rw [h.three,he.three] at hh
    have hd := dep_dim a c P T (d ∪ e)
    rw [Set.ncard_union_eq hde,h.five,he.five] at hd
    unfold R;omega
  have hl : L.map (input b s) ≤ R := by
    rintro _ ⟨B,hB,rfl⟩
    exact actual_local h.toAtAxis hB
  have hi : Function.Injective (input b s) := by
    apply LinearMap.ker_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    have hh := (input b s).finrank_range_add_finrank_ker
    rw [actual_dim h.toAtFrame,dimM] at hh;omega
  obtain ⟨v,hv,hv'⟩ := h.obstruction h.five h.three.le
  have hn : v ∉ L.map (input b s) := by
    rintro ⟨B,_,rfl⟩
    exact hv' _ (actual h.toAtFrame _)
  have hh := finrank_mono (sup_le hl ((span_singleton_le_iff_mem _ _).mpr
    (dep_mono a c P T Set.subset_union_left hv)))
  rw [dim_extend hn,dim_inj _ _ hi] at hh
  change finrank F₃ L ≤ 3;omega

end AxFive

namespace AxFold

variable (h : AxFold a b c Z₀ i P s u T d e f g)
include h

theorem first_read : readWidth a ((omitOn a (byCols P) e)) d = 2 := by
  have hh := read_sum a ((omitOn a (byCols P) e)) d
  have he : ((omitOn a (byCols P) e)) ⊓ perp (hull a d) = (((omitOn a (byCols P) d) ⊓ (omitOn a (byCols P) e) : Family F₃)) := by
    exact le_antisymm (fun _ hx => ⟨⟨hx.1.1,hx.2⟩,hx.1⟩) (fun _ hx => ⟨hx.2,hx.1.2⟩)
  rw [h.second.half,he,h.meet_one] at hh
  omega

theorem there : ∃ X ∈ (((omitOn a (byCols P) e)) ⊓ ((omitOn a (byCols P) f)) : Family F₃), X ≠ 0 ∧ seen a X = d ∪ g := by
  obtain ⟨X,hx,hx'⟩ := nonzero_of_dim h.turn.meet_one.ge
  exact ⟨X,hx,hx',h.turn.full_support hx hx'⟩

theorem b_small : width b g ≤ 3 := by
  obtain ⟨X,hx,_,hs⟩ := h.there
  obtain ⟨Z,hz,_,he,_,_⟩ := h.first.covered
  rw [mask_seen,h.all] at he
  have hh : seen c Z ∩ seen a X = g := by
    rw [hs,Set.inter_comm,← Set.inter_eq_left.mpr (Set.union_subset h.first.out h.last.out),
      Set.inter_assoc,he]
    have := h.part.sw;have := h.last.out;grind
  obtain ⟨j,hj⟩ := Set.nonempty_of_ncard_ne_zero (show g.ncard ≠ 0 by rw [h.last_four];decide)
  have := h.formula.cycle.cycle.inter_relation hh.le (hh.ge hj)
    (Panel.rows_zero (h.pencil hz) (by rw [normal_normal];exact hx.1.1))
  have := h.last_four;omega

theorem b_read : 3 ≤ readWidth b (perp (hull b g)) d := by
  have hh := read_sum b (perp (hull b g)) d
  have he : perp (hull b g) ⊓ perp (hull b d) ≤ perp (hull b (u \ (e ∪ f))) := by
    intro B hB
    refine mem_perp_hull.mpr fun j hj => ?_
    have : j ∈ d ∪ g := by have := h.part.cover;grind
    exact this.elim (mem_perp_hull.mp hB.2 _) (mem_perp_hull.mp hB.1 _)
  have := (finrank_mono he).trans (h.second.pair_input h.third h.part.tv)
  have := dim_perp_hull b g;have := h.b_small;omega

end AxFold

namespace Ax

variable {v w : I → F₃}

def action (a c : I → M F₃) (v : I → F₃) : M F₃ →ₗ[F₃] M F₃ where
  toFun X := ∑ k, (trace (a k * X) * v k) • c k
  map_add' X Y := by simp only [mul_add,trace_add,add_mul,add_smul,sum_add_distrib]
  map_smul' r X := by
    simp only [mul_smul_comm,trace_smul,smul_eq_mul,mul_assoc,RingHom.id_apply,
      Finset.smul_sum,smul_smul]

theorem action_add (a c : I → M F₃) (v w : I → F₃) :
    action a c (v+w) = action a c v + action a c w := by
  apply LinearMap.ext
  intro X;simp [action,mul_add,add_smul,sum_add_distrib]

theorem action_smul (a c : I → M F₃) (r : F₃) (v : I → F₃) :
    action a c (r • v) = r • action a c v := by
  apply LinearMap.ext
  intro X
  simp only [action,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,smul_eq_mul,
    LinearMap.smul_apply,Finset.smul_sum,smul_smul]
  exact sum_congr rfl fun k _ => by rw [mul_left_comm]

theorem action_zero (c : I → M F₃) (ht : (Function.support v) ⊆ t) (hx : X ∈ perp (hull a t)) :
    action a c v X = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : v k = 0
  · simp [hk]
  rw [mem_perp_hull.mp hx _ (ht hk),zero_mul,zero_smul]

omit [Fintype I] in
theorem split_cols (hx : X ∈ byCols (P ⊔ Q)) : X ∈ byCols P ⊔ byCols Q := by
  choose p hp q hq he using fun i => mem_sup.mp (mem_cols.mp hx i)
  let A : M F₃ := of (fun i j => p j i)
  let B : M F₃ := of (fun i j => q j i)
  exact mem_sup.mpr ⟨A,mem_cols.mpr hp,B,mem_cols.mpr hq,
    Matrix.ext fun i j => congrFun (he j) i⟩

omit [Fintype I] in
theorem low_block (hp : finrank F₃ P = 2) (hq : finrank F₃ Q ≤ 1) (hn : B ≠ 0)
    (hu : ∀ X ∈ byCols P, X * B ∈ byCols Q) : False := by
  obtain ⟨p,hp',hp₀⟩ := outside (hq.trans_lt (by rw [hp];decide))
  have hz : ∀ v, v ᵥ* B = 0 := by
    intro v
    have hh := hu _ (dy_cols hp' v)
    rw [dy,vecMulVec_mul] at hh
    exact by_contra fun hn => hp₀ ((dy_cols_iff hn).mp hh)
  exact hn (Matrix.ext fun i j => by simpa using congrFun (hz (Pi.single i 1)) j)

omit [Fintype I] in
theorem no_kernel (hp : finrank F₃ P = 2) (hd : 5 ≤ finrank F₃ S) (hs : S ≤ byCols P)
    (hb : ∀ X ∈ S, X * B = 0) : B = 0 := by
  by_contra hn
  have hh : S ≤ rectangle P (normal (cPart B)) :=
    fun X hx => ⟨hs hx,by
      have hy : X ∈ byRows (normal (cPart B)) := by
        apply mem_rows.mpr
        intro j;apply normal_mem.mpr;intro p hp
        have h₀ : X *ᵥ p = 0 := mul_zero_columns.mp (hb X hx) hp
        exact congrFun h₀ j
      exact hy⟩
  have he := finrank_mono hh
  rw [rect_dim hp] at he
  have hu := normal_dim (cPart B)
  rw [cPart_dim] at hu
  have := rank_nonzero hn;omega

end Ax

namespace AxFive

variable (h : AxFive a b c Z₀ i P s u T d)
include h

open Ax

variable {v : I → F₃}

theorem correct (hv : v ∈ (Ax.dep a c P T s)) : ∃ B, ∀ X ∈ ((omitOn a (byCols P) d)), action a c v X = X * B := by
  obtain ⟨w,hw,hw'⟩ := h.obstruction h.five h.three.le
  have hn : w ∉ (input b s).range := by
    rintro ⟨B,rfl⟩
    exact hw' _ (actual h.toAtFrame B)
  obtain ⟨B,r,rfl⟩ := h.span_of_extra (dep_mono _ _ _ _ h.out hw) hn hv
  refine ⟨B,fun X hx => ?_⟩
  rw [action_add,action_smul,LinearMap.add_apply,LinearMap.smul_apply,
    action_zero c (supported hw) hx.2,smul_zero,add_zero]
  exact (actual h.toAtFrame B X hx.1).symm

end AxFive

namespace AxFold

variable (h : AxFold a b c Z₀ i P s u T d e f g)
include h

open Ax

section

variable {v : I → F₃}

theorem exact_local (hv : v ∈ (Ax.dep a c P T d)) : ∃ B ∈ byCols ((leftDirs (perp (hull b (u \ d))))), ∀ X ∈ (((omitOn a (byCols P) d) ⊔ (omitOn a (byCols P) e) : Family F₃)), action a c v X = X * B := by
  obtain ⟨A,hA⟩ := h.second.correct (dep_mono _ _ _ _ h.first.out hv)
  obtain ⟨Y,hY,hy⟩ := nonzero_of_dim h.meet_one.ge
  have hh : Y * A = 0 := (hA Y hY.2).symm.trans (action_zero c (supported hv) hY.1.2)
  have he := (blocks_both (h.first.kills hY.1).2 (h.second.kills hY.2).2
    (h.first.span_two h.second h.part.st) hy).2 A hh
  obtain ⟨B,hB,C,hC,rfl⟩ := mem_sup.mp (split_cols he)
  refine ⟨B,hB,fun X hX => ?_⟩
  obtain ⟨U,hu,V,hv',rfl⟩ := mem_sup.mp hX
  rw [map_add,action_zero c (supported hv) hu.2,hA V hv',add_mul,mul_add,
    Panel.rows_zero (h.first.kills hu).2 (show B ∈ byCols (normal (normal ((leftDirs (perp (hull b (u \ d))))))) by rwa [normal_normal]),
    Panel.rows_zero (h.second.kills hv').2 (show C ∈ byCols (normal (normal ((leftDirs (perp (hull b (u \ e))))))) by rwa [normal_normal]),
    add_zero]

end

theorem affine :
    ∃ Z ∈ T, d ⊆ seen c Z ∧ (perp (hull b g)).map (words b d) = ann (rawWord a c ((omitOn a (byCols P) e)) d Z) := by
  obtain ⟨Z,hz,_,hd,hf⟩ := h.third.elsewhere h.first.out h.part.sv.symm
  refine ⟨Z,hz,hd,eq_of_le_of_finrank_le ?_ ?_⟩
  · rintro _ ⟨B,hB,rfl⟩
    apply mem_ann.mpr
    rintro _ ⟨_,⟨A,hA,rfl⟩,rfl⟩
    rw [scale,LinearMap.mulLeft_apply]
    have hu : seen a A ∩ seen b B ∩ seen c Z ⊆ d := by
      rintro j ⟨⟨ha,hb⟩,hc⟩
      have ht := (seen_active a hA).trans (h.shortened e) ha
      have hh := h.part.cover.ge (h.all.ge ht.1)
      have hg := (seen_active b hB).trans (perp_scope b g) hb
      exact ((hh.resolve_right hg).resolve_right (fun hj => hf hj hc)).resolve_right ht.2
    have hh := h.formula A B Z
    rw [mem_perp'.mp (h.annihilator hz) _ (cols_sends le_rfl hA.1 B)] at hh
    refine Eq.trans ?_ hh.symm
    rw [dotProduct]
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
    · intro j hj
      by_contra ht
      exact hj ⟨⟨j,hu ⟨⟨left_ne_zero_of_mul (left_ne_zero_of_mul ht),
        right_ne_zero_of_mul (left_ne_zero_of_mul ht)⟩,right_ne_zero_of_mul ht⟩⟩,rfl⟩
    intro j
    change trace (b j.val * B) * (trace (c j.val * Z) * trace (a j.val * A)) = _
    ring
  have hh := ann_dim (rawWord a c ((omitOn a (byCols P) e)) d Z)
  rw [raw_size a _ hd,h.first_read,Set.fintypeCard_eq_ncard,h.first.five] at hh
  exact le_trans (show _ ≤ 3 by omega) h.b_read

end AxFold

namespace Ax

variable {v w : I → F₃}

section

variable {N U : Space F₃ I} {x y : I → F₃}

theorem extend_small (N : Space F₃ I) (x : I → F₃) :
    finrank F₃ (N ⊔ F₃ ∙ x : Space F₃ I) ≤ finrank F₃ N + 1 := by
  by_cases hx : x ∈ N
  · rw [sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr hx)];omega
  rw [dim_extend hx]

theorem quadratic (hN : N ≤ U) (hd : finrank F₃ N = 2)
    (hu : finrank F₃ U < Fintype.card I - 1) (hx : x ∈ N) (hn : ∀ i, x i ≠ 0) :
    ∃ w ∈ ann U, w ≠ 0 ∧ ∀ y ∈ N, (x⁻¹ * y) * w ∈ ann N := by
  have hc : x⁻¹ * x = 1 := funext fun i => inv_mul_cancel₀ (hn i)
  have he : x ≠ 0 := by
    intro hz
    obtain ⟨i⟩ : Nonempty I := Fintype.card_pos_iff.mp (by omega)
    exact hn i (congrFun hz i)
  obtain ⟨y,hy,hy'⟩ := outside (A := N) (B := F₃ ∙ x)
    (by rw [finrank_span_singleton he,hd];decide)
  let W : Space F₃ I := U ⊔ F₃ ∙ (x⁻¹ * y * y)
  obtain ⟨w,hw,hw'⟩ := nonzero_of_dim (A := ann W) (by
    have := ann_dim W;unfold W at *;have := extend_small U (x⁻¹ * y * y);omega)
  have hs : N = F₃ ∙ x ⊔ F₃ ∙ y := span_dim
    ((span_singleton_le_iff_mem _ _).mpr hx) (by rw [finrank_span_singleton he,hd]) hy hy'
  refine ⟨w,mem_ann.mpr (fun z hz => mem_ann.mp hw z ((show U ≤ W from le_sup_left) hz)),hw',
    fun s hs' => mem_ann.mpr fun t ht => ?_⟩
  rw [dot_move]
  apply mem_ann.mp hw
  rw [hs] at hs' ht
  obtain ⟨_,ha,_,hb,rfl⟩ := mem_sup.mp hs'
  obtain ⟨_,hc',_,hd',rfl⟩ := mem_sup.mp ht
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp ha
  obtain ⟨b,rfl⟩ := mem_span_singleton.mp hb
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp hc'
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp hd'
  have hyx : x⁻¹ * y * x = y := by rw [mul_right_comm,hc,one_mul]
  simp only [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,hc,one_mul,hyx]
  have hxw : x ∈ W := (show U ≤ W from le_sup_left) (hN hx)
  have hyw : y ∈ W := (show U ≤ W from le_sup_left) (hN hy)
  have hzw : x⁻¹ * y * y ∈ W := (show F₃ ∙ (x⁻¹ * y * y) ≤ W from le_sup_right) (mem_span_singleton_self _)
  repeat' first | apply add_mem | apply smul_mem | assumption

end

theorem compare (hf : Formula a b c) (hd : d ⊆ seen c Z) (hx : d ⊆ seen a X)
    (ht : seen a X ∩ seen b B ⊆ d) (w : d → F₃)
    (he : words b d B = ((words c d Z * words a d X)⁻¹ * (words c d Z * words a d Y)) * w) :
    action a c (pad d w) Y = X * B := by
  rw [hf.output]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ d
  · have hh := congrFun he ⟨j,hj⟩
    change trace (b j * B) = (trace (c j * Z) * trace (a j * X))⁻¹ *
      (trace (c j * Z) * trace (a j * Y)) * w ⟨j,hj⟩ at hh
    have hc : trace (c j * Z) ≠ 0 := hd hj
    have ha : trace (a j * X) ≠ 0 := hx hj
    rw [pad_on _ hj,hh]
    congr 1
    rw [← mul_assoc,← mul_assoc,_root_.mul_inv_rev,← mul_assoc,← mul_assoc,mul_inv_cancel₀ ha,one_mul,
      inv_mul_cancel₀ hc,one_mul]
  have hz : pad d w j = 0 := dite_eq_right hj
  rw [hz,mul_zero,zero_smul]
  by_cases h : trace (b j * B) = 0
  · rw [h,mul_zero,zero_smul]
  rw [show trace (a j * X) = 0 from not_not.mp fun hn => hj (ht ⟨hn,h⟩),
    zero_mul,zero_smul]

end Ax

namespace AxFold

variable (h : AxFold a b c Z₀ i P s u T d e f g)
include h

open Ax

theorem narrow : ∃ v ∈ (Ax.dep a c P T d), v ≠ 0 ∧ ∃ L : Lines F₃, finrank F₃ L ≤ 1 ∧
    ∀ A ∈ ((omitOn a (byCols P) e)), action a c v A ∈ byCols L := by
  obtain ⟨X,hx,hx',hs⟩ := h.there
  have hd : d ⊆ seen a X := by rw [hs];exact Set.subset_union_left
  obtain ⟨Z,hz,hd',hb⟩ := h.affine
  have hr : rawWord a c ((omitOn a (byCols P) e)) d Z ≤ relations a c (byCols P) T d :=
    (Submodule.map_mono (Submodule.map_mono inf_le_left)).trans (raw_sub _ _ _ _ hz)
  obtain ⟨w,hw,hw',he⟩ := quadratic hr (by rw [raw_size a _ hd',h.first_read])
    (by rw [h.first.project (Set.Subset.refl _),h.first.three,Set.fintypeCard_eq_ncard,h.first.five];decide)
    (x := words c d Z * words a d X) ⟨_,⟨X,hx.1,rfl⟩,rfl⟩
    (fun j => mul_ne_zero (hd' j.property) (hd j.property))
  have hl := (blocks_both (h.second.kills hx.1).2 (h.third.kills hx.2).2
    (h.second.span_two h.third h.part.tv) hx').1
  refine ⟨pad d w,⟨w,hw,rfl⟩,fun hh => hw' (pad_inj d (hh.trans (map_zero _).symm)),
    cPart X,by rw [cPart_dim,hl],fun A hA => ?_⟩
  have hh := he (words c d Z * words a d A) ⟨_,⟨A,hA,rfl⟩,rfl⟩
  rw [← hb] at hh
  obtain ⟨B,hB,hB'⟩ := hh
  have ht : seen a X ∩ seen b B ⊆ d := by
    rw [hs]
    exact fun j hj => hj.1.resolve_right (fun hk => hj.2 (mem_perp_hull.mp hB _ hk))
  rw [Ax.compare h.formula hd' hd ht w hB']
  exact cols_sends le_rfl (cPart_le.mp le_rfl) _

end AxFold

namespace AxFlat

variable (h : AxFlat a b c Z₀ i P s u T d e f g)
include h

open Ax

theorem vanishes : ∃ v ∈ (Ax.dep a c P T d), v ≠ 0 ∧ ∀ A ∈ (((omitOn a (byCols P) d) ⊔ (omitOn a (byCols P) e) : Family F₃)), action a c v A = 0 := by
  obtain ⟨v,hv,hv',L,hl,hh⟩ := h.narrow
  obtain ⟨B,hB,he⟩ := h.exact_local hv
  have hn : B = 0 := by
    by_contra hb
    refine low_block h.plane hl hb (fun X hX => ?_)
    rw [← h.full] at hX
    obtain ⟨_,hu,Y,hy,rfl⟩ := mem_sup.mp hX
    obtain ⟨A,hA,C,hC,rfl⟩ := mem_sup.mp hu
    have hz : Y * B = 0 := Panel.rows_zero hy.2 (by rw [normal_normal];exact hB)
    rw [add_mul,hz,add_zero,← he _ (Submodule.add_mem_sup hA hC),map_add,
      action_zero c (supported hv) hA.2,zero_add]
    exact hh C hC
  exact ⟨v,hv,hv',fun A hA => by rw [he A hA,hn,Matrix.mul_zero]⟩

end AxFlat

namespace AxFold

variable (h : AxFold a b c Z₀ i P s u T d e f g)
include h

open Ax

theorem conflict (hd : AxFlat a b c Z₀ i P s u T d e f g)
    (he : AxFlat a b c Z₀ i P s u T e d f g) : False := by
  obtain ⟨v,hv,hv',h₀⟩ := hd.vanishes
  obtain ⟨w,hw,hw',h₁⟩ := he.vanishes
  rw [sup_comm] at h₁
  have hn : v ∉ (input b s).range := by
    rintro ⟨B,rfl⟩
    have hb : B = 0 := no_kernel h.plane h.joint_dim.ge h.basic (fun X hx =>
      (actual h.toAtFrame B X (h.basic hx)).trans (h₀ X hx))
    exact hv' (by rw [hb,map_zero])
  obtain ⟨B,r,hr⟩ := h.span_of_extra (dep_mono _ _ _ _ h.first.out hv) hn
    (dep_mono _ _ _ _ h.second.out hw)
  have hb : B = 0 := by
    refine no_kernel h.plane h.joint_dim.ge h.basic fun X hx => ?_
    have he := h₁ X hx
    rw [← hr,action_add,action_smul,LinearMap.add_apply,LinearMap.smul_apply,h₀ X hx,
      smul_zero,add_zero] at he
    exact (actual h.toAtFrame B X (h.basic hx)).trans he
  rw [hb,map_zero,zero_add] at hr
  have hh : w ∈ (Ax.dep a c P T d) := hr ▸ smul_mem _ r hv
  obtain ⟨j,hj⟩ := Set.nonempty_iff_ne_empty.mpr (mt Function.support_eq_empty_iff.mp hw')
  exact Set.disjoint_left.mp h.part.st (supported hh hj) (supported hw hj)

theorem impossible : False := by
  obtain ⟨_,_,_,hd,he⟩ := h.choose
  exact hd.toAxFold.conflict hd he

end AxFold

end

end Lemmata.MatmulRank23.Ternary
