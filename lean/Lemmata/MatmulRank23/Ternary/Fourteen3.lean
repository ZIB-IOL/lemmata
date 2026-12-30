module

public import Lemmata.MatmulRank23.Ternary.Fourteen2

/-!
# The second cut through a ruling (3 of 3)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary.Cq

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

namespace Four

variable {I : Type} [Fintype I] {a b c : I → M F₃} {s : Set I} {P : Lines F₃}
    {S : Family F₃} (h : Four a b c s P S) {i j k l o : I}
    {X Y Z D E : M F₃} {x y z p q r u v w : V F₃} {t d e f g : Set I} {L R Q : Lines F₃}
    {T U : Family F₃}

section

include h

theorem cost : Cost I S 12 := wide_four_lb I h.plane h.block h.dim.ge h.long

theorem full : width b s = 9 := h.computes.right_full h.long

theorem tight : width c s + 6 = s.ncard := by
  have hh := h.cost.output h.computes (cols_sends h.block)
  rw [cols_dim,h.plane] at hh
  rcases h.stages with hn|⟨hn,hu⟩
  · have := h.lower (by omega) h.true_left
    omega
  have := seven hu h.count h.formula.cycle.cycle h.plane h.true_left (by omega)
  omega

theorem inside_low : width a sᶜ ≤ 5 := by
  have he : S ≤ perp (hull a sᶜ) := fun X hX => mem_perp_hull.mpr
    (fun _ hi => not_ne_iff.mp (fun hn => hi (h.scope.le ⟨X,hX,hn⟩)))
  have ht := finrank_mono he
  rw [h.dim] at ht
  have := dim_perp_hull a sᶜ
  omega

theorem no_ruling (hl : finrank F₃ L = 1) (hs : byCols L ≤ S) : False := by
  have hv : hull a sᶜ ≤ byRows (normal L) := by
    rw [← perp_cols]
    exact hull_le.mpr fun _ hi => inactive.mp fun hx =>
      hi (h.scope.le (active_mono _ hs hx))
  have := h.inside_low
  have := h.count
  have := Near.twenty_two h.formula
  have := ncard_parts s
  rcases h.stages with hn|⟨hn,hu⟩
  · have hh := (Ray.of_physical h.caps h.count h.formula (plane_normal hl) hv (by omega)).inside
    rw [compl_compl] at hh
    omega
  have hh : width a sᶜ = 6 := by
    rw [width,(hu.eight h.formula (plane_normal hl) hv (by omega)).1,rows_dim,plane_normal hl]
  omega

theorem short (ht : T ≤ S) (ht' : finrank F₃ T = 3) : leftDirs T = P := by
  have hh := left_min.mpr (ht.trans h.block)
  have he : T ≤ byCols (leftDirs T) := left_min.mp le_rfl
  have hm := finrank_mono he
  rw [cols_dim,ht'] at hm
  refine Submodule.eq_of_le_of_finrank_le hh ?_
  rw [h.plane]
  by_contra! hsmall
  have hd : finrank F₃ (leftDirs T) = 1 := le_antisymm (Nat.le_of_lt_succ hsmall) (Nat.le_of_mul_le_mul_left hm (by decide : 0 < 3))
  exact h.no_ruling hd ((Submodule.eq_of_le_of_finrank_eq he
    (by rw [ht',cols_dim,hd])).ge.trans ht)

theorem triple (ht : T ≤ S) (ht' : finrank F₃ T = 3) (ha : active a T ⊆ t) :
    t.ncard + 3 ≥ s.ncard := by
  rcases h.stages with hn|⟨hn,hu⟩
  · have := h.caps.triple10 h.formula h.plane (ht.trans h.block) ht'.ge ha
    omega
  have := hu.triple11 h.formula h.plane (ht.trans h.block) ht'.ge ha
  omega

theorem cap (hi : i ∈ s) : (cell a S i).ncard ≤ 3 := by
  have hd : finrank F₃ (cut a S i) = 3 := by
    have := dim_cut a S (h.scope.ge hi)
    have := h.dim
    unfold cut;omega
  have hh := h.triple cut_le hd (.refl _)
  have := Set.ncard_sdiff_add_ncard_of_subset (active_mono a (cut_le (a := a) (i := i) (S := S)))
  rw [h.scope] at this
  rw [cell,h.scope]
  omega

theorem low_triple (ht : T ≤ S) (ht' : finrank F₃ T = 3)
    (hs : (active a T).ncard < s.ncard) : ¬ Cost I T 12 := by
  intro hc
  have he := h.formula.computes (Set.Subset.refl (active a T))
  have hl := he.left_dirs
  rw [h.short ht ht'] at hl
  have hv := hc.output he (cols_sends (ht.trans h.block))
  rw [cols_dim,h.plane] at hv
  have hh := h.triple ht ht' (.refl _)
  have := h.length
  have := h.lower (by omega) hl
  rcases h.stages with hn|⟨hn,hu⟩
  · omega
  have := seven hu h.count h.formula.cycle.cycle h.plane hl (by omega)
  omega

theorem basis (hi : i ∈ s) : High.HasBasis (cut a S i) := by
  have hd : finrank F₃ (cut a S i) = 3 := by
    have := dim_cut a S (h.scope.ge hi)
    have := h.dim
    unfold cut;omega
  have hl : cut a S i ≤ byCols P := cut_le.trans h.block
  by_cases hr : finrank F₃ (rightDirs (cut a S i)) = 3
  · apply High.WideTriple.basis I h.plane hl hd hr
    apply h.low_triple cut_le hd
    exact Set.ncard_lt_ncard ⟨(active_mono _ cut_le).trans h.scope.le,
      fun he => (in_cell (h.scope.ge hi)).2 (he hi)⟩
  have hh := (rightDirs (cut a S i)).finrank_le
  rw [dimV] at hh
  have := rect_bound h.plane hl
  exact Triple.face_basis h.plane (show finrank F₃ (rightDirs (cut a S i)) = 2 by omega)
    (le_inf hl (right_min.mp le_rfl)) hd

end

structure Pack (S : Family F₃) (D : Set (M F₃)) : Prop where
  inside : ∀ X ∈ D, X ∈ S ∧ X.rank = 1
  diff : ∀ X ∈ D, ∀ Y ∈ D, Y ∈ F₃ ∙ X → Y = X

omit [Fintype I] in
theorem Pack.push {D : Set (M F₃)} (hd : Pack S D) (hx : X ∈ S) (hr : X.rank = 1)
    (ht : ∀ Y ∈ D, X ∉ F₃ ∙ Y) : Pack S (insert X D) := by
  refine ⟨?_,?_⟩
  · rintro Y (rfl|hy)
    · exact ⟨hx,hr⟩
    exact hd.inside Y hy
  rintro Y (rfl|hy) Z (rfl|hz) hzy
  · rfl
  · exact False.elim (Apart.symm (show Apart F₃ Z Y from
      ⟨by intro h0; have hh := (hd.inside _ hz).2;rw [h0,rank_zero] at hh;contradiction,
        ht _ hz⟩) |>.2 hzy)
  · exact False.elim (ht _ hy hzy)
  exact hd.diff Y hy Z hz hzy

omit [Fintype I] in
theorem Pack.single (hx : X ∈ S) (hr : X.rank = 1) : Pack S {X} :=
  ⟨by rintro _ rfl;exact ⟨hx,hr⟩,by rintro _ rfl _ rfl _;rfl⟩

omit [Fintype I] in
theorem Pack.triple (hd : finrank F₃ S = 3) (hb : High.HasBasis S) :
    ∃ D, Pack S D ∧ D.ncard = 3 := by
  obtain ⟨X,hx,Y,hy,Z,hz,hrx,hry,hrz,he⟩ := hb
  have hh : Z ∉ F₃ ∙ X ⊔ F₃ ∙ Y := by
    intro hn
    rw [← he,sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr hn)] at hd
    have := finrank_sup_add_finrank_inf_eq (F₃ ∙ X) (F₃ ∙ Y)
    have := dim_line_le (K := F₃) X
    have := dim_line_le (K := F₃) Y
    omega
  have hxy : Y ∉ F₃ ∙ X := by
    intro hn
    rw [← he,sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr hn)] at hd
    have := finrank_sup_add_finrank_inf_eq (F₃ ∙ X) (F₃ ∙ Z)
    have := dim_line_le (K := F₃) X
    have := dim_line_le (K := F₃) Z
    omega
  have hp := (Pack.single hx hrx).push hy hry (by rintro _ rfl; exact hxy)
  refine ⟨_,hp.push hz hrz ?_,?_⟩
  · rintro W (rfl|hw) h
    · exact hh (mem_sup_right h)
    rw [show W = X from hw] at h; exact hh (mem_sup_left h)
  · rw [Set.ncard_insert_of_notMem,Set.ncard_pair]
    · exact fun he => hxy (he ▸ mem_span_singleton_self _)
    rintro (he|he)
    · exact hh (mem_sup_right (he ▸ mem_span_singleton_self _))
    exact hh (mem_sup_left ((show Z = X from he) ▸ mem_span_singleton_self _))

omit [Fintype I] in
theorem Pack.point (hl : S ≤ byCols P) (hp : finrank F₃ P = 2)
    {D : Set (M F₃)} (hd : Pack S D) (hn : 5 ≤ D.ncard) :
    ∃ x ∈ P, x ≠ 0 ∧ 2 ≤ finrank F₃ (fiber S x) := by
  by_contra! hsmall
  have he (X : D) : ∃ x ∈ cPart X.val, x ≠ 0 :=
    nonzero_of_dim (A := cPart X.val) (by rw [cPart_dim,(hd.inside _ X.property).2];decide)
  choose x hx hx0 using he
  have hh (X : D) : x X ∈ P := cPart_le.mpr (hl (hd.inside _ X.property).1) (hx X)
  let f : F₃ˣ × D → P := fun z => ⟨(z.1 : F₃) • x z.2,smul_mem _ _ (hh z.2)⟩
  have hu (X : D) : cPart X.val = F₃ ∙ x X := by
    refine (Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr (hx X)) ?_).symm
    rw [finrank_span_singleton (hx0 X),cPart_dim,(hd.inside _ X.property).2]
  have hv : Function.Injective f := by
    rintro ⟨u,X⟩ ⟨v,Y⟩ he
    have hh' : (u : F₃) • x X = (v : F₃) • x Y := congrArg Subtype.val he
    have ht : Y = X := by
      have ha : x Y ∈ F₃ ∙ x X := (Submodule.smul_mem_iff _ v.ne_zero).mp (by
        rw [← hh'];exact smul_mem _ _ (mem_span_singleton_self _))
      have hY : Y.val ∈ sectionAt S (x X) :=
        ⟨(hd.inside _ Y.property).1,cPart_le.mp (by rw [hu Y];exact (span_singleton_le_iff_mem _ _).mpr ha)⟩
      have hX : X.val ∈ sectionAt S (x X) :=
        ⟨(hd.inside _ X.property).1,cPart_le.mp (hu X).le⟩
      have hX0 : X.val ≠ 0 := by
        intro h0
        have := (hd.inside _ X.property).2;rw [h0,rank_zero] at this;contradiction
      have hg := Submodule.eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr hX)
        (by rw [fiber_dim _ (hx0 X),finrank_span_singleton hX0];
            exact Nat.le_of_lt_succ (hsmall _ (hh X) (hx0 X)))
      exact Subtype.ext (hd.diff _ X.property _ Y.property (hg.ge hY))
    subst Y
    have : u = v := Units.ext (smul_left_injective F₃ (hx0 X) hh')
    subst v;rfl
  have hr := Fintype.card_le_of_injective f hv
  rw [Fintype.card_prod,Fintype.card_units,Set.fintypeCard_eq_ncard,
    Module.card_eq_pow_finrank (K := F₃) (V := P),hp,show Fintype.card F₃ = 3 by decide] at hr
  omega

omit [Fintype I] in
theorem dyad_at (hb : High.HasBasis T) (hi : i ∈ active a T) :
    ∃ X ∈ T, X.rank = 1 ∧ i ∈ seen a X := by
  obtain ⟨X,hx,Y,hy,Z,hz,hrx,hry,hrz,he⟩ := hb
  by_contra! hnone
  have hh (W) (hw : W ∈ T) (hr : W.rank = 1) :
      F₃ ∙ W ≤ (pairing (a i)).ker :=
    (span_singleton_le_iff_mem _ _).mpr (not_ne_iff.mp (hnone W hw hr))
  obtain ⟨U,hu,hUi⟩ := hi
  exact hUi ((sup_le (sup_le (hh X hx hrx) (hh Y hy hry)) (hh Z hz hrz)) (he.ge hu))

include h

theorem all_dyads (hi : i ∈ s) : ∃ X ∈ S, X.rank = 1 ∧ i ∈ seen a X := by
  obtain ⟨j,hj,hj'⟩ := Set.not_subset.mp (show ¬ s ⊆ cell a S i from fun he =>
    by have := Set.ncard_mono he;have := h.cap hi;have := h.length;omega)
  have he : i ∈ active a (cut a S j) := by
    by_contra hn
    exact hj' ((cell_eq (show i ∈ cell a S j from ⟨h.scope.ge hi,hn⟩)).le (in_cell (h.scope.ge hj)))
  obtain ⟨X,hx,hr,hxi⟩ := dyad_at (h.basis hj) he
  exact ⟨X,hx.1,hr,hxi⟩

theorem twice : ∃ i ∈ s, ∃ X ∈ S, ∃ Y ∈ S, X.rank = 1 ∧ Y.rank = 1 ∧
    i ∈ seen a X ∧ i ∈ seen a Y ∧ Y ∉ F₃ ∙ X := by
  obtain ⟨i,hi,hi'⟩ : ∃ i ∈ s, c i ∉ byCols P := by
    by_contra! hn
    have := Cp.physical9' h.count h.formula.cycle.cycle h.plane
      (hull_le.mpr hn)
    have := h.length
    omega
  obtain ⟨X,hx,hr,hxi⟩ := h.all_dyads hi
  have hh : ¬ seen a X ⊆ cell a S i := by
    intro ht
    have hw : width c (seen a X) ≤ 3 := (width_le _ _).trans ((Set.ncard_mono ht).trans (h.cap hi))
    have he := (h.formula.gives (X := X) (Set.Subset.refl _)).left_space
    have hu := Submodule.eq_of_le_of_finrank_le he (by rw [cols_dim,cPart_dim,hr];exact hw)
    exact hi' (cols_sub (cPart_le.mpr (h.block hx)) (hu.ge (mem_hull c hxi)))
  obtain ⟨j,hj,hj'⟩ := Set.not_subset.mp hh
  have hv : j ∈ active a (cut a S i) :=
    by_contra fun hn => hj' ⟨seen_active a hx hj,hn⟩
  obtain ⟨Y,hy,hr',hyj⟩ := dyad_at (h.basis hi) hv
  refine ⟨j,h.scope.le (seen_active a hx hj),X,hx,Y,hy.1,hr,hr',hj,hyj,?_⟩
  intro hn
  obtain ⟨v,rfl⟩ := mem_span_singleton.mp hn
  have hv' : v ≠ 0 := by intro h0;rw [h0,zero_smul,rank_zero] at hr';contradiction
  exact hxi (by
    have hh : trace (a i * (v • X)) = 0 := hy.2
    rw [Matrix.mul_smul,trace_smul] at hh
    exact (smul_eq_zero.mp hh).resolve_left hv')

theorem fiber_small (hx : x ≠ 0) : finrank F₃ (fiber S x) ≤ 2 := by
  by_contra! hlarge
  have he := Submodule.eq_of_le_of_finrank_le
    (show sectionAt S x ≤ byCols (F₃ ∙ x) from inf_le_right)
    (by rw [cols_dim,finrank_span_singleton hx,fiber_dim _ hx];exact hlarge)
  exact h.no_ruling (finrank_span_singleton hx) (he.ge.trans inf_le_left)

theorem fiber_plane : ∃ x ∈ P, x ≠ 0 ∧ finrank F₃ (fiber S x) = 2 := by
  obtain ⟨i,hi,X,hx,Y,hy,hrx,hry,hxi,hyi,hneq⟩ := h.twice
  have hd : finrank F₃ (cut a S i) = 3 := by
    have := dim_cut a S (h.scope.ge hi)
    have := h.dim
    unfold cut;omega
  obtain ⟨D,hP,hD⟩ := Pack.triple hd (h.basis hi)
  have he : Pack S D := ⟨fun _ hZ => ⟨(hP.inside _ hZ).1.1,(hP.inside _ hZ).2⟩,hP.diff⟩
  have hm (W : M F₃) (hwi : i ∈ seen a W) (Z : M F₃) (hZ : Z ∈ D) : W ∉ F₃ ∙ Z :=
    fun ht => hwi (((span_singleton_le_iff_mem _ _).mpr (hP.inside _ hZ).1) ht).2
  have hv := (he.push hx hrx (hm X hxi)).push hy hry (by
    rintro Z (rfl|hz)
    · exact hneq
    exact hm _ hyi Z hz)
  have hs : (insert Y (insert X D)).ncard = 5 := by
    rw [Set.ncard_insert_of_notMem,Set.ncard_insert_of_notMem,hD]
    · exact fun hz => hm _ hxi _ hz (mem_span_singleton_self _)
    · rintro (he'|hz)
      · exact hneq (he' ▸ mem_span_singleton_self _)
      exact hm _ hyi _ hz (mem_span_singleton_self _)
  obtain ⟨x,hx,hx0,hx'⟩ := Pack.point h.block h.plane hv hs.ge
  exact ⟨_,hx,hx0,le_antisymm (h.fiber_small hx0) hx'⟩

theorem span (ht : ∀ X ∈ S, X.rank = 1 → X ∈ T) : S ≤ T := by
  obtain ⟨i,hi⟩ := (Set.ncard_pos (s := s)).mp (by have := h.length;omega)
  have he : cut a S i ≤ T := by
    obtain ⟨X,hx,Y,hy,Z,hz,hrx,hry,hrz,he⟩ := h.basis hi
    rw [← he]
    exact sup_le (sup_le ((span_singleton_le_iff_mem _ _).mpr (ht X hx.1 hrx))
      ((span_singleton_le_iff_mem _ _).mpr (ht Y hy.1 hry)))
        ((span_singleton_le_iff_mem _ _).mpr (ht Z hz.1 hrz))
  obtain ⟨X,hx,hr,hxi⟩ := h.all_dyads hi
  have hh : X ∉ cut a S i := fun hx' => hxi hx'.2
  have hv := Submodule.eq_of_le_of_finrank_eq
    (sup_le cut_le ((span_singleton_le_iff_mem _ _).mpr hx))
    (show finrank F₃ (cut a S i ⊔ F₃ ∙ X : Family F₃) = finrank F₃ S from by
      rw [dim_extend hh];exact dim_cut a S (h.scope.ge hi))
  exact hv.ge.trans (sup_le he ((span_singleton_le_iff_mem _ _).mpr (ht X hx hr)))

theorem dyad_out (ht : ¬ S ≤ T) : ∃ x ∈ P, ∃ q, x ≠ 0 ∧ q ≠ 0 ∧ dy x q ∈ S ∧ dy x q ∉ T := by
  by_contra! hnone
  apply ht
  apply h.span
  intro X hx hr
  obtain ⟨x,q,hx0,hq0,rfl⟩ := as_dy hr
  exact hnone _ ((dy_cols_iff hq0).mp (h.block hx)) _ hx0 hq0 hx

theorem outside_fiber (hQ : finrank F₃ (fiber S x) = 2) (hx0 : x ≠ 0) :
    ∃ y ∈ P, ∃ p, Apart F₃ x y ∧ dy y p ∈ S ∧ p ∉ fiber S x := by
  obtain ⟨y,hy,p,hy0,_,he,hp⟩ := h.dyad_out (T := byRows (fiber S x)) (by
    intro ht
    have := finrank_mono (right_min.mpr ht)
    rw [h.long,hQ] at this
    omega)
  have hp' : p ∉ fiber S x := fun hn => hp (dy_rows hn _)
  refine ⟨_,hy,_,⟨hx0,?_⟩,he,hp'⟩
  intro hn
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hn
  have hr : r ≠ 0 := fun h0 => hy0 (by rw [h0,zero_smul])
  rw [dy,smul_vecMulVec] at he
  exact hp' ((Submodule.smul_mem_iff S hr).mp he)

end Four

section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z D E F : M F₃}
    {S T H G : Family F₃} {P Q L R : Lines F₃} {p q r x y z u v w : V F₃}
    {s t d e f : Set I} {i j k l : I}

structure Frame (P : Lines F₃) (x y r p q : V F₃) : Prop where
  left : x ∈ P
  right : y ∈ P
  apart : Apart F₃ x y
  first : Apart F₃ r p
  last : q ∉ F₃ ∙ r ⊔ F₃ ∙ p

structure Central (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (S : Family F₃)
    (x y r p q : V F₃) : Prop extends Four a b c s P S, Frame P x y r p q where
  one : dy x r ∈ S
  two : dy y r ∈ S
  side : dy x p ∈ S
  other : dy y q ∈ S

structure Attached (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (S : Family F₃)
    (x y r p q : V F₃) : Prop extends Four a b c s P S, Frame P x y r p q where
  one : dy x r ∈ S
  two : dy y p ∈ S
  three : dy (x+y) (r+p) ∈ S
  side : dy x q ∈ S
  unique : ∀ z ∈ P, Apart F₃ x z → finrank F₃ (fiber S z) ≤ 1

omit [Fintype I] in
theorem independent_change (ha : Apart F₃ x y) {d e : F₃} (hd : d ≠ 0) (he : e ≠ 0) :
    Apart F₃ (d • x) (e • y) := by
  refine ⟨smul_ne_zero hd ha.1,fun hz => ha.2 ?_⟩
  apply (Submodule.smul_mem_iff _ he).mp
  exact ((span_singleton_le_iff_mem _ _).mpr (smul_mem _ d (mem_span_singleton_self x))) hz

omit [Fintype I] in
theorem scaled_fiber {d : F₃} (hd : d ≠ 0) : fiber S (d • x) = fiber S x := by
  ext p
  change vecMulVec (d • x) p ∈ S ↔ vecMulVec x p ∈ S
  rw [smul_vecMulVec]
  exact Submodule.smul_mem_iff _ hd

end

namespace Four

variable {I : Type} [Fintype I] {a b c : I → M F₃} {s : Set I} {P : Lines F₃}
    {S : Family F₃} (h : Four a b c s P S) {i j k l o : I}
    {X Y Z D E : M F₃} {x y z p q r u v w : V F₃} {t d e f g : Set I} {L R Q : Lines F₃}
    {T U : Family F₃}
include h

theorem join (hxy : Apart F₃ x y) (hx : finrank F₃ (fiber S x) = 2)
    (hy : finrank F₃ (fiber S y) = 2) :
    S = sectionAt S x ⊔ sectionAt S y := by
  apply (Submodule.eq_of_le_of_finrank_eq (sup_le inf_le_left inf_le_left) _).symm
  have he : sectionAt S x ⊓ sectionAt S y = ⊥ := by
    refine eq_bot_iff.mpr (le_trans ?_ (ray_disjoint (fiber S y) hxy.2).le)
    rw [fiber_image]
    exact inf_le_inf_right _ inf_le_right
  have hh := finrank_sup_add_finrank_inf_eq (sectionAt S x) (sectionAt S y)
  rw [fiber_dim _ hxy.1,fiber_dim _ hxy.ne,hx,hy,he,finrank_bot] at hh
  rw [h.dim]
  omega

theorem fibers_span (hxy : Apart F₃ x y) (hx : finrank F₃ (fiber S x) = 2)
    (hy : finrank F₃ (fiber S y) = 2) : ¬ fiber S y ≤ fiber S x := by
  intro hn
  have he : S ≤ byRows (fiber S x) := by
    conv => lhs; rw [h.join hxy hx hy,← fiber_image,← fiber_image]
    refine sup_le ?_ ?_
    · rintro _ ⟨z,hz,rfl⟩
      exact dy_rows hz _
    rintro _ ⟨z,hz,rfl⟩
    exact dy_rows (hn hz) _
  have := finrank_mono (right_min.mpr he)
  rw [h.long,hx] at this
  omega

theorem central (hxp : x ∈ P) (hyp : y ∈ P) (hxy : Apart F₃ x y)
    (hx : finrank F₃ (fiber S x) = 2) (hy : finrank F₃ (fiber S y) = 2) :
    ∃ r p q, Central a b c s P S x y r p q := by
  have hh := dim_inter (fiber S x) (fiber S y)
  rw [dimV,hx,hy] at hh
  obtain ⟨r,hr,hr0⟩ := nonzero_of_dim (A := fiber S x ⊓ fiber S y) (by omega)
  obtain ⟨p,hp,hpr⟩ := pair_inside hx.ge hr.1 hr0
  obtain ⟨q,hq,hq'⟩ := Set.not_subset.mp (h.fibers_span hxy hx hy)
  refine ⟨r,p,q,h,⟨hxp,hyp,hxy,hpr,?_⟩,hr.1,hr.2,hp,hq⟩
  rw [hpr.basis hx hr.1 hp]
  exact hq'

theorem independent_secant
    (hx : x ∈ P) (hx0 : x ≠ 0) (hx' : finrank F₃ (fiber S x) = 2)
    (hy : y ∈ P) (ha : Apart F₃ x y) (hp : dy y p ∈ S) (hp' : p ∉ fiber S x)
    (hn : ∀ z ∈ P, Apart F₃ x z → finrank F₃ (fiber S z) ≤ 1) :
    ∃ (d e : F₃) (w : V F₃), d ≠ 0 ∧ e ≠ 0 ∧ dy (d • x + e • y) w ∈ S ∧
      w ∉ F₃ ∙ p ∧ w ∉ fiber S x := by
  let T := sectionAt S x ⊔ F₃ ∙ dy y p
  have ht : ¬ S ≤ T := by
    intro ht
    have hu := finrank_mono ht
    have hg := finrank_sup_add_finrank_inf_eq (sectionAt S x) (F₃ ∙ dy y p)
    have hh := dim_line_le (K := F₃) (dy y p)
    rw [fiber_dim _ hx0,hx'] at hg
    unfold T at hu
    rw [h.dim] at hu
    omega
  obtain ⟨z,hz,w,hz0,hw0,hw,ht'⟩ := h.dyad_out ht
  obtain ⟨d,e,rfl⟩ := ha.expand h.plane hx hy hz
  have he : e ≠ 0 := by
    rintro rfl
    apply ht'
    exact mem_sup_left (show dy _ _ ∈ sectionAt S x from
      ⟨hw,dy_cols (by rw [zero_smul,add_zero];exact smul_mem _ _ (mem_span_singleton_self _)) _⟩)
  have hp0 : p ≠ 0 := fun h0 => hp' (h0 ▸ zero_mem _)
  have hl : fiber S y = F₃ ∙ p := (Submodule.eq_of_le_of_finrank_le
    ((span_singleton_le_iff_mem p (fiber S y)).mpr hp)
    (by rw [finrank_span_singleton hp0];exact hn y hy ha)).symm
  have hv : w ∉ fiber S y := by
    intro hh
    apply ht'
    have hh' : e • dy y w ∈ S := smul_mem _ _ (show dy y w ∈ S from hh)
    rw [dy,add_vecMulVec,smul_vecMulVec,smul_vecMulVec] at hw ⊢
    have hg : d • dy x w ∈ S := by simpa using sub_mem hw hh'
    refine add_mem (mem_sup_left (show d • dy x w ∈ sectionAt S x from
      ⟨hg,smul_mem _ _ (dy_cols (mem_span_singleton_self _) _)⟩)) (mem_sup_right (smul_mem _ _ ?_))
    obtain ⟨l,h⟩ := mem_span_singleton.mp (hl.le hh)
    rw [← h,vecMulVec_smul]
    exact smul_mem _ _ (mem_span_singleton_self _)
  refine ⟨d,e,w,?_,he,hw,fun hh => hv (hl.ge hh),?_⟩
  · intro hd
    apply hv
    rw [hd,zero_smul,zero_add,dy,smul_vecMulVec] at hw
    exact (smul_mem_iff S he).mp hw
  intro hh
  apply hv
  rw [dy,add_vecMulVec,smul_vecMulVec,smul_vecMulVec] at hw
  exact (smul_mem_iff S he).mp (by simpa using sub_mem hw (smul_mem S d hh))

theorem attached (hx : x ∈ P) (hx0 : x ≠ 0) (hx' : finrank F₃ (fiber S x) = 2)
    (hn : ∀ z ∈ P, Apart F₃ x z → finrank F₃ (fiber S z) ≤ 1) :
    ∃ x y r p q, Attached a b c s P S x y r p q := by
  obtain ⟨y,hy,p,ha,hp,hp'⟩ := h.outside_fiber hx' hx0
  obtain ⟨d,e,w,hd,he,hw,hwp,hw'⟩ :=
    h.independent_secant hx hx0 hx' hy ha hp hp' hn
  have ht := Submodule.eq_top_of_finrank_eq (show finrank F₃ (fiber S x ⊔ F₃ ∙ p : Lines F₃)
      = finrank F₃ (V F₃) by rw [dim_extend hp',hx',dimV])
  obtain ⟨r,hr,v,hv,rfl⟩ := mem_sup.mp (ht.ge (mem_top (x := w)))
  have hr0 : r ≠ 0 := by intro h0;exact hwp (by rwa [h0,zero_add])
  have hv0 : v ∉ fiber S x := fun he => hw' (add_mem hr he)
  have hrp : Apart F₃ r v := ⟨hr0,fun he =>
    hv0 (((span_singleton_le_iff_mem _ _).mpr hr) he)⟩
  obtain ⟨q,hq,hqr⟩ := pair_inside hx'.ge hr hr0
  have hq' : q ∉ F₃ ∙ r ⊔ F₃ ∙ v := by
    intro hh
    have hu := Submodule.eq_of_le_of_finrank_eq (show fiber S x ≤ F₃ ∙ r ⊔ F₃ ∙ v from by
      rw [← hqr.basis hx' hr hq]
      exact sup_le le_sup_left ((span_singleton_le_iff_mem _ _).mpr hh)) (hx'.trans hrp.dim.symm)
    exact hv0 (hu.ge (mem_sup_right (mem_span_singleton_self _)))
  refine ⟨d • x,e • y,r,v,q,h,⟨smul_mem _ _ hx,smul_mem _ _ hy,independent_change ha hd he,
    hrp,hq'⟩,?_,?_,hw,?_,?_⟩
  · rw [dy,smul_vecMulVec]
    exact smul_mem _ _ (show dy x r ∈ S from hr)
  · obtain ⟨l,rfl⟩ := mem_span_singleton.mp hv
    rw [dy,smul_vecMulVec,vecMulVec_smul]
    exact smul_mem _ _ (smul_mem _ _ hp)
  · rw [dy,smul_vecMulVec]
    exact smul_mem _ _ (show dy x q ∈ S from hq)
  · intro z hz hdz
    apply hn z hz
    refine ⟨hx0,fun hh => hdz.2 ?_⟩
    exact ((span_singleton_le_iff_mem _ _).mpr
      ((smul_mem_iff _ hd).mp (mem_span_singleton_self (d • x)))) hh

theorem cases : (∃ x y r p q, Central a b c s P S x y r p q) ∨
    (∃ x y r p q, Attached a b c s P S x y r p q) := by
  obtain ⟨x,hx,hx0,hx'⟩ := h.fiber_plane
  by_cases hn : ∀ z ∈ P, Apart F₃ x z → finrank F₃ (fiber S z) ≤ 1
  · exact Or.inr (h.attached hx hx0 hx' hn)
  push Not at hn
  obtain ⟨y,hy,ha,hy'⟩ := hn
  exact Or.inl ⟨x,y,h.central hx hy ha hx' (le_antisymm (h.fiber_small ha.ne) hy')⟩

end Four

section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z D E F : M F₃}
    {S T H G : Family F₃} {P Q L R : Lines F₃} {p q r x y z u v w : V F₃}
    {s t d e f : Set I} {i j k l : I}

/-- Output tests killing the true space and confined to a prescribed part
of the exterior. -/
abbrev localTests (c : I → M F₃) (P : Lines F₃) (s t : Set I) :=
  perp (byCols P) ⊓ perp (hull c (s \ t))

abbrev localDim (c : I → M F₃) (P : Lines F₃) (s t : Set I) :=
  readWidth c (localTests c P s t) t

section

open Ray

omit [Fintype I] in
theorem local_sum (c : I → M F₃) (P : Lines F₃) (ht : t ⊆ s) :
    localDim c P s t + extras c P (s \ t) = extras c P s := by
  have he : localTests c P s t ⊓ perp (hull c t) = localTests c P s ∅ := by
    rw [localTests,localTests,Set.sdiff_empty]
    refine le_antisymm ?_ ?_
    · exact fun Y hy => ⟨hy.1.1,mem_perp_hull.mpr fun i hi =>
        by_cases (fun hm => mem_perp_hull.mp hy.2 i hm)
          (fun hm => mem_perp_hull.mp hy.1.2 i ⟨hi,hm⟩)⟩
    exact fun _ hy => ⟨⟨hy.1,perp_anti (hull_mono c Set.sdiff_subset) hy.2⟩,
      perp_anti (hull_mono c ht) hy.2⟩
  have hh := read_sum c (localTests c P s t) t
  rw [he] at hh
  have := read_sum c (perp (byCols P)) (s \ t)
  have := read_sum c (perp (byCols P)) s
  unfold localDim extras localTests at *
  rw [Set.sdiff_empty] at hh
  omega

omit [Fintype I] in
theorem local_split (c : I → M F₃) (P : Lines F₃) (ht : t ⊆ s) (hd : d ⊆ t) :
    readWidth c (localTests c P s t) d + localDim c P s (t \ d) = localDim c P s t := by
  have he : localTests c P s t ⊓ perp (hull c d) = localTests c P s (t \ d) := by
    refine le_antisymm ?_ ?_
    · exact fun Y hy => ⟨hy.1.1,mem_perp_hull.mpr fun i hi => by_cases
        (fun hm => mem_perp_hull.mp hy.2 i hm)
        (fun hm => mem_perp_hull.mp hy.1.2 i ⟨hi.1,fun he => hi.2 ⟨he,hm⟩⟩)⟩
    exact fun _ hy => ⟨⟨hy.1,perp_anti (hull_mono c (Set.sdiff_subset_sdiff_right
      Set.sdiff_subset)) hy.2⟩,perp_anti (hull_mono c (show d ⊆ s \ (t \ d) from
      fun _ hh => ⟨ht (hd hh),fun he => he.2 hh⟩)) hy.2⟩
  have hh := read_sum c (localTests c P s t) d
  rw [he] at hh
  have := local_sum c P ht
  have := local_sum c P (Set.sdiff_subset.trans ht : t \ d ⊆ s)
  have := read_sum c (perp (byCols P)) (s \ t)
  have := read_sum c (perp (byCols P)) (s \ (t \ d))
  unfold extras localTests at *;omega

end

omit [Fintype I] in
theorem local_add (c : I → M F₃) (P : Lines F₃)
    (ht : t ⊆ s) (hd : d ⊆ s) (h : Disjoint t d) :
    localDim c P s t + localDim c P s d ≤ localDim c P s (t ∪ d) := by
  have he := read_submod c (perp (byCols P)) (s \ t) (s \ d)
  have he' : (s \ t) ∪ (s \ d) = s := by
    refine Set.Subset.antisymm (Set.union_subset Set.sdiff_subset Set.sdiff_subset) ?_
    intro i hi
    by_cases hit : i ∈ t
    · exact Or.inr ⟨hi,Set.disjoint_left.mp h hit⟩
    exact Or.inl ⟨hi,hit⟩
  have he'' : (s \ t) ∩ (s \ d) = s \ (t ∪ d) := by ext; simp;tauto
  rw [he',he''] at he
  have := local_sum c P ht
  have := local_sum c P hd
  have := local_sum c P (Set.union_subset ht hd)
  unfold Ray.extras at *;omega

omit [Fintype I] in
theorem local_pair (c : I → M F₃) (P : Lines F₃) (ht : t ⊆ s) (d : Set I) :
    localDim c P s (t ∩ d) + localDim c P s (t \ d) ≤ localDim c P s t := by
  have := local_add c P (Set.inter_subset_left.trans ht : t ∩ d ⊆ s)
    (Set.sdiff_subset.trans ht : t \ d ⊆ s)
    (Set.disjoint_left.mpr fun _ hi he => he.2 hi.2)
  rwa [Set.inter_union_sdiff] at this

/-- All restrictions by a projective evaluation cell preserve the
confined output test space on t. -/
def Balanced (a c : I → M F₃) (P : Lines F₃) (S : Family F₃) (s t : Set I) :=
  ∀ i, localDim c P s t = localDim c P s (t ∩ cell a S i) + localDim c P s (t \ cell a S i)

omit [Fintype I] in
theorem Balanced.join (ht : t ⊆ s) (hd : d ⊆ s) (he : Disjoint t d)
    (h : Balanced a c P S s t) (h' : Balanced a c P S s d)
    (hh : localDim c P s (t ∪ d) = localDim c P s t + localDim c P s d) :
    Balanced a c P S s (t ∪ d) := by
  intro i
  let G := cell a S i
  have h₁ := local_add c P (Set.inter_subset_left.trans ht : t ∩ G ⊆ s)
    (Set.inter_subset_left.trans hd : d ∩ G ⊆ s)
    (he.mono Set.inter_subset_left Set.inter_subset_left)
  have h₂ := local_add c P (Set.sdiff_subset.trans ht : t \ G ⊆ s)
    (Set.sdiff_subset.trans hd : d \ G ⊆ s)
    (he.mono Set.sdiff_subset Set.sdiff_subset)
  have := local_pair c P (Set.union_subset ht hd) G
  have := h i
  have := h' i
  rw [← Set.union_inter_distrib_right] at h₁
  rw [← Set.union_sdiff_distrib] at h₂
  unfold G at *;omega

end

namespace Four

variable {I : Type} [Fintype I] {a b c : I → M F₃} {s : Set I} {P : Lines F₃}
    {S : Family F₃} (h : Four a b c s P S) {i j k l o : I}
    {X Y Z D E : M F₃} {x y z p q r u v w : V F₃} {t d e f g : Set I} {L R Q : Lines F₃}
    {T U : Family F₃}

section

include h

theorem cost_part (_ht : t ⊆ s) (_hd : d ⊆ t) (hx : X ∈ S)
    (hu : d ⊆ seen a X) (hw : (t \ d) ∩ seen a X ⊆ e) :
    readWidth b (perp (hull b e)) d + readWidth c (localTests c P s t) d ≤ d.ncard := by
  have he : seen a X \ (seen a X \ d) = d := Set.sdiff_sdiff_cancel_left hu
  have hh := h.formula.read_orth hx (cols_sends h.block)
    (Set.Subset.refl _) (t := seen a X \ d)
    (by rw [he];exact hu) (show localTests c P s t ≤ perp (byCols P) from inf_le_left)
    (B := perp (hull b e)) (by
      intro Y hy Z hz i hi
      by_cases hm : i ∈ t
      · rw [mem_perp_hull.mp hy i (hw ⟨⟨hm,hi.2⟩,hi.1⟩),zero_mul]
      rw [mem_perp_hull.mp hz.2 i ⟨h.scope.le (seen_active a hx hi.1),hm⟩,mul_zero])
  rwa [he] at hh

theorem cost_visible (ht : t ⊆ s) (hd : d ⊆ t) (hx : X ∈ S)
    (hu : d ⊆ seen a X) (hw : t ∩ seen a X ⊆ d) :
    width b d + readWidth c (localTests c P s t) d ≤ d.ncard := by
  have hh := h.cost_part ht hd hx hu (e := ∅) (by
    rintro j ⟨hj,hj'⟩
    exact False.elim (hj.2 (hw ⟨hj.1,hj'⟩)))
  have he : perp (hull b ∅) = ⊤ := by
    exact top_unique fun _ _ => mem_perp_hull.mpr (by simp)
  rwa [he,read_top] at hh

theorem cost_local (ht : t ⊆ s) (hx : X ∈ S) (hu : t ⊆ seen a X) :
    width b t + localDim c P s t ≤ t.ncard :=
  h.cost_visible ht (.refl _) hx hu Set.inter_subset_left

theorem cost_dual (ht : t ⊆ s) (hd : d ⊆ t) (hx : X ∈ S) (hu : d ⊆ seen a X) :
    width b t + readWidth c (localTests c P s t) d ≤ d.ncard + width b (t \ d) := by
  have hh := h.cost_part ht hd hx hu (e := t \ d) Set.inter_subset_left
  have he := read_drop b ⊤ t (t \ d)
  rw [read_top,top_inf_eq,Set.sdiff_sdiff_cancel_left hd,read_top] at he
  omega

theorem erase (ht : t ⊆ s) (hx : X ∈ S) (hu : t ⊆ seen a X)
    (he : width b t + localDim c P s t = t.ncard) (hy : Y ∈ S) :
    width b (t ∩ seen a Y) + localDim c P s (t ∩ seen a Y) = (t ∩ seen a Y).ncard ∧
    width b (t \ seen a Y) + localDim c P s (t \ seen a Y) = (t \ seen a Y).ncard ∧
    localDim c P s t =
      localDim c P s (t ∩ seen a Y) + localDim c P s (t \ seen a Y) := by
  let d := t ∩ seen a Y
  have hd : d ⊆ t := Set.inter_subset_left
  have h₁ := h.cost_visible ht hd hy Set.inter_subset_right (.refl _)
  have h₂ := h.cost_local (Set.sdiff_subset.trans ht : t \ d ⊆ s) hx
    (Set.sdiff_subset.trans hu)
  have h₃ := h.cost_dual ht (Set.sdiff_subset : t \ d ⊆ t) hx (Set.sdiff_subset.trans hu)
  have h₄ := width_union b d (t \ d)
  rw [Set.union_sdiff_cancel hd] at h₄
  have h₅ := local_split c P ht hd
  have h₆ := local_split c P ht (Set.sdiff_subset : t \ d ⊆ t)
  rw [Set.sdiff_sdiff_cancel_left hd] at h₃ h₆
  have h₇ := Set.ncard_sdiff_add_ncard_of_subset hd
  have h₈ := local_add c P (hd.trans ht) (Set.sdiff_subset.trans ht : t \ d ⊆ s)
    (Set.disjoint_left.mpr fun _ hi hz => hz.2 hi)
  rw [Set.union_sdiff_cancel hd] at h₈
  rw [← show t \ d = t \ seen a Y by unfold d;ext;simp]
  unfold d at *;omega

end

omit h [Fintype I] in
theorem empty (c : I → M F₃) (P : Lines F₃) (s : Set I) :
    localDim c P s ∅ = 0 := (read_zero _ _ _).mpr (Set.empty_subset _)

omit h [Fintype I] in
theorem unbalanced (hn : ¬ Balanced a c P S s t) (ht : t ⊆ active a S) :
    ∃ Y ∈ S, (t ∩ seen a Y).Nonempty ∧ (t \ seen a Y).Nonempty := by
  obtain ⟨i,hi⟩ := not_forall.mp hn
  obtain ⟨j,hj,hj'⟩ : (t ∩ cell a S i).Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty] at he
    apply hi
    have hv := Set.inter_union_sdiff (s := t) (t := cell a S i)
    rw [he,Set.empty_union] at hv
    rw [he,empty,zero_add,hv]
  obtain ⟨k,hk,hk'⟩ := Set.not_subset.mp (show ¬ t ⊆ cell a S i from fun he =>
    hi (by rw [Set.inter_eq_self_of_subset_left he,Set.sdiff_eq_empty.mpr he,empty,add_zero]))
  obtain ⟨Y,hY,hYk⟩ := (show k ∈ active a (cut a S i) from
    by_contra fun hh => hk' ⟨ht hk,hh⟩)
  exact ⟨Y,hY.1,⟨k,hk,hYk⟩,j,hj,fun he => hj'.2 ⟨Y,hY,he⟩⟩

section

include h

theorem balanced (ht : t ⊆ s) (hx : X ∈ S) (hu : t ⊆ seen a X)
    (he : width b t + localDim c P s t = t.ncard) : Balanced a c P S s t := by
  induction t using WellFounded.induction (measure (fun t : Set I => t.ncard)).wf with
  | h t ih =>
    by_contra hn
    obtain ⟨Y,hY,hy,hy'⟩ := unbalanced hn (ht.trans h.scope.ge)
    obtain ⟨h₁,h₂,h₃⟩ := h.erase ht hx hu he hY
    have := (Set.ncard_pos (s := _)).mpr hy
    have := (Set.ncard_pos (s := _)).mpr hy'
    have hh := Set.ncard_sdiff_add_ncard_of_subset (Set.inter_subset_left : t ∩ seen a Y ⊆ t)
    rw [show t \ (t ∩ seen a Y) = t \ seen a Y by ext;simp] at hh
    have hv := ih (t ∩ seen a Y) (by change (t ∩ seen a Y).ncard < t.ncard;omega)
      (Set.inter_subset_left.trans ht) (Set.inter_subset_left.trans hu) h₁
    have hw := ih (t \ seen a Y) (by change (t \ seen a Y).ncard < t.ncard;omega)
      (Set.sdiff_subset.trans ht) (Set.sdiff_subset.trans hu) h₂
    exact hn (Set.inter_union_sdiff (s := t) (t := seen a Y) ▸
      Balanced.join (Set.inter_subset_left.trans ht) (Set.sdiff_subset.trans ht)
        (Set.disjoint_left.mpr fun _ hi hz => hz.2 hi.2) hv hw (by
          rw [Set.inter_union_sdiff];exact h₃))

end

open Ray

include h

theorem sub (i : I) : cell a S i ⊆ s := cell_sub_active.trans h.scope.le

theorem excess : extras c P s + 6 = width c s := by
  have hh : extras c P s + 3 * finrank F₃ P = width c s := exteriorTests_dim h.true_left
  rwa [h.plane] at hh

omit h [Fintype I] in
theorem total (c : I → M F₃) (P : Lines F₃) (s : Set I) :
    localDim c P s s = extras c P s := by
  have he := local_sum c P (Set.Subset.refl s)
  have hv : extras c P ∅ = 0 := (read_zero _ _ _).mpr (Set.empty_subset _)
  rw [Set.sdiff_self,hv,add_zero] at he
  exact he

theorem amount (hs : Balanced a c P S s s) (i : I) :
    localDim c P s (cell a S i) = extras c P (cell a S i) := by
  have he := hs i
  rw [total,Set.inter_eq_self_of_subset_right (h.sub i)] at he
  have hh := local_sum c P (Set.sdiff_subset : s \ cell a S i ⊆ s)
  rw [Set.sdiff_sdiff_cancel_left (h.sub i)] at hh
  omega

theorem mark (hs : Balanced a c P S s s) (hi : i ∈ s)
    (hi' : i ∈ active c (perp (byCols P))) :
    (cell a S i).ncard = 3 ∧ localDim c P s (cell a S i) = 1 ∧ width b (cell a S i) = 2 := by
  obtain ⟨X,hx,hxi⟩ := h.scope.ge hi
  have hh := h.cost_local (h.sub i) hx (cell_seen hx hxi)
  have he : localDim c P s (cell a S i) ≠ 0 := by
    rw [h.amount hs]
    exact fun he => (read_zero _ _ _).mp he (in_cell (h.scope.ge hi)) hi'
  have hb : 1 ≤ width b (cell a S i) := by
    rw [← finrank_span_singleton (K := F₃) (h.least.nonzero h.formula (h.scope.ge hi))]
    exact finrank_mono ((span_singleton_le_iff_mem _ _).mpr
      (mem_hull b (in_cell (h.scope.ge hi))))
  have := h.cap hi
  have := h.least.cell_pair h.formula (i := i) (.refl _) (by omega)
  omega

omit h in
theorem physical (_h : Four a b c s P S) (he : extras c P t = 0) : hull c t ≤ byCols P := by
  rw [← perp_perp (byCols P)]
  exact hull_le.mpr fun _ hi => inactive.mp ((read_zero _ _ _).mp he hi)

theorem enough (_ht : t ⊆ s) (he : 10 ≤ t.ncard) : ∃ i ∈ t, i ∈ active c (perp (byCols P)) := by
  by_contra! hnone
  have hh : extras c P t = 0 := (read_zero _ _ _).mpr hnone
  have := Cp.physical9' h.count h.formula.cycle.cycle h.plane (h.physical hh)
  omega

theorem marks (hs : Balanced a c P S s s) :
    ∃ i ∈ s, ∃ j ∈ s, j ∉ cell a S i ∧ (cell a S i).ncard = 3 ∧ (cell a S j).ncard = 3 ∧
      hull c ((s \ cell a S i) \ cell a S j) ≤ byCols P := by
  have := h.length
  obtain ⟨i,hi,hi'⟩ := h.enough (Set.Subset.refl _) (by omega)
  obtain ⟨hi₀,hi₁,_⟩ := h.mark hs hi hi'
  have := Set.ncard_sdiff_add_ncard_of_subset (h.sub i)
  obtain ⟨j,hj,hj'⟩ := h.enough (Set.sdiff_subset : s \ cell a S i ⊆ s) (by omega)
  obtain ⟨hj₀,hj₁,_⟩ := h.mark hs hj.1 hj'
  have hd : Disjoint (cell a S i) (cell a S j) := by
    refine Set.disjoint_left.mpr fun k hk hk' => hj.2 ?_
    rw [cell_eq hk,← cell_eq hk']
    exact in_cell (h.scope.ge hj.1)
  have := local_add c P (h.sub i) (h.sub j) hd
  have := local_sum c P (Set.union_subset (h.sub i) (h.sub j))
  have := h.tight
  have := h.excess
  refine ⟨i,hi,j,hj.1,hj.2,hi₀,hj₀,h.physical ?_⟩
  rw [Set.sdiff_sdiff]
  omega

theorem thirteen_no_split (hs : Balanced a c P S s s) : s.ncard ≠ 13 := by
  intro hn
  have := h.length
  obtain ⟨i,hi,hi'⟩ := h.enough (.refl _) (by omega)
  obtain ⟨hi₀,hi₁,_⟩ := h.mark hs hi hi'
  have := Set.ncard_sdiff_add_ncard_of_subset (h.sub i)
  have := local_sum c P (h.sub i)
  have := h.excess
  have := h.tight
  have := Cp.physical9' h.count h.formula.cycle.cycle h.plane
    (h.physical (t:=s\cell a S i) (by omega))
  omega

end Four

namespace Attached

variable {I : Type} [Fintype I] {a b c : I → M F₃} {s : Set I} {P : Lines F₃}
    {S : Family F₃} {x y r p q : V F₃} (h : Attached a b c s P S x y r p q) {i j k l o : I}
    {X Y Z D E : M F₃} {z u v w : V F₃} {t d e f g : Set I} {L R Q : Lines F₃}
    {T U : Family F₃}

omit [Fintype I] in
theorem complete (hxy : Apart F₃ x y) : Apart F₃ x (x+y) ∧ Apart F₃ x (x-y) :=
  ⟨by rw [add_comm];exact hxy.symm.sum,
    ⟨hxy.1,fun hz => hxy.2 (by simpa using sub_mem (mem_span_singleton_self x) hz)⟩⟩

section

include h

theorem fourth : dy (x-y) (r-p) ∈ S := by
  have he := eq_neg_of_add_eq_zero_right (four_vertices_total x y r p)
  rw [he];exact neg_mem (add_mem (add_mem h.one h.two) h.three)

theorem unique_dyad (hz : z ∈ P) (ha : Apart F₃ x z) (hu : u ≠ 0)
    (hy : dy z u ∈ S) {d : F₃} (hd : d ≠ 0) (hh : dy (d • z) v ∈ S) :
    dy (d • z) v ∈ F₃ ∙ dy z u := by
  have he := Submodule.eq_of_le_of_finrank_le
    ((span_singleton_le_iff_mem u (fiber S z)).mpr hy)
    (by rw [finrank_span_singleton hu];exact h.unique z hz ha)
  have hv : v ∈ fiber S z := by rw [← scaled_fiber hd];exact hh
  obtain ⟨l,rfl⟩ := mem_span_singleton.mp (he.ge hv)
  rw [dy,dy,smul_vecMulVec,vecMulVec_smul]
  exact smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self _))

end

omit [Fintype I] in
theorem ternary : ∀ d e : F₃, d = 0 ∨ e = 0 ∨ d = e ∨ d = -e := by decide

section

include h

theorem dyads (hX : X ∈ S) (hr : X.rank = 1) :
    X ∈ sectionAt S x ∨ X ∈ F₃ ∙ dy y p ∨ X ∈ F₃ ∙ dy (x+y) (r+p) ∨ X ∈ F₃ ∙ dy (x-y) (r-p) := by
  obtain ⟨z,w,hz,hw,rfl⟩ := as_dy hr
  obtain ⟨d,e,rfl⟩ := h.apart.expand h.plane h.left h.right ((dy_cols_iff hw).mp (h.block hX))
  by_cases he : e = 0
  · rw [he,zero_smul,add_zero] at hX ⊢
    exact Or.inl ⟨hX,dy_cols (smul_mem _ _ (mem_span_singleton_self _)) _⟩
  right
  rcases ternary d e with h0|h0|h0|h0
  · rw [h0,zero_smul,zero_add] at hX ⊢
    exact Or.inl (h.unique_dyad h.right h.apart h.first.ne h.two he hX)
  · contradiction
  · rw [h0,← smul_add] at hX ⊢
    exact Or.inr (Or.inl (h.unique_dyad (add_mem h.left h.right)
      (complete h.apart).1 (complete h.first).1.ne h.three he hX))
  rw [h0,show (-e) • x + e • y = (-e) • (x-y) by rw [smul_sub,neg_smul,neg_smul,sub_neg_eq_add]]
    at hX ⊢
  exact Or.inr (Or.inr (h.unique_dyad (sub_mem h.left h.right)
    (complete h.apart).2 (complete h.first).2.ne h.fourth (neg_ne_zero.mpr he) hX))

end

def misses (v : F₃) : ℕ := if v = 0 then 1 else 0

omit [Fintype I] in
theorem visible_dim (a : I → M F₃) (i : I) (hX : X ∈ T) :
    finrank F₃ (cut a T i) + 1 ≤ finrank F₃ T + misses (trace (a i * X)) := by
  by_cases hh : trace (a i * X) = 0
  · rw [misses,ite_eq_left hh];exact Nat.add_le_add_right (finrank_mono cut_le) _
  rw [misses,ite_eq_right hh,add_zero]
  exact (dim_cut a T ⟨X,hX,hh⟩).le

omit [Fintype I] in
theorem line_dim (a : I → M F₃) (i : I) (X : M F₃) :
    finrank F₃ (cut a (F₃ ∙ X) i) ≤ misses (trace (a i * X)) := by
  have := visible_dim a i (mem_span_singleton_self X)
  have := dim_line_le (K := F₃) X
  omega

section

include h

theorem cover (hi : i ∈ s) :
    cut a S i ≤ cut a (sectionAt S x) i ⊔ cut a (F₃ ∙ dy y p) i ⊔
      cut a (F₃ ∙ dy (x+y) (r+p)) i ⊔ cut a (F₃ ∙ dy (x-y) (r-p)) i := by
  have hh (X) (hx : X ∈ cut a S i) (hr : X.rank = 1) : F₃ ∙ X ≤
      cut a (sectionAt S x) i ⊔ cut a (F₃ ∙ dy y p) i ⊔
      cut a (F₃ ∙ dy (x+y) (r+p)) i ⊔ cut a (F₃ ∙ dy (x-y) (r-p)) i := by
    apply (span_singleton_le_iff_mem _ _).mpr
    rcases h.dyads hx.1 hr with hh|hh|hh|hh
    · exact mem_sup_left (mem_sup_left (mem_sup_left ⟨hh,hx.2⟩))
    · exact mem_sup_left (mem_sup_left (mem_sup_right ⟨hh,hx.2⟩))
    · exact mem_sup_left (mem_sup_right ⟨hh,hx.2⟩)
    exact mem_sup_right ⟨hh,hx.2⟩
  obtain ⟨X,hx,Y,hy,Z,hz,hrx,hry,hrz,he⟩ := h.toFour.basis hi
  rw [← he]
  exact sup_le (sup_le (hh X hx hrx) (hh Y hy hry)) (hh Z hz hrz)

end

omit [Fintype I] in
theorem sup_four (U T S W : Family F₃) :
    finrank F₃ (U ⊔ T ⊔ S ⊔ W : Family F₃) ≤
      finrank F₃ U + finrank F₃ T + finrank F₃ S + finrank F₃ W := by
  have := finrank_sup_add_finrank_inf_eq U T
  have := finrank_sup_add_finrank_inf_eq (U ⊔ T) S
  have := finrank_sup_add_finrank_inf_eq (U ⊔ T ⊔ S) W
  omega

section

include h

theorem count_missed (hi : i ∈ s) (hX : X ∈ sectionAt S x) :
    2 ≤ misses (trace (a i * X)) + misses (trace (a i * dy y p)) +
      misses (trace (a i * dy (x+y) (r+p))) + misses (trace (a i * dy (x-y) (r-p))) := by
  have hd := dim_cut a S (h.scope.ge hi)
  rw [h.dim] at hd
  have he := (finrank_mono (h.cover hi)).trans (sup_four _ _ _ _)
  have := visible_dim a i hX
  have := line_dim a i (dy y p)
  have := line_dim a i (dy (x+y) (r+p))
  have := line_dim a i (dy (x-y) (r-p))
  have := fiber_dim S h.apart.1
  have := h.toFour.fiber_small h.apart.1
  unfold cut at *
  omega

theorem edge (hi : i ∈ s) :
    2 ≤ misses (trace (a i * dy x r)) + misses (trace (a i * dy y p)) +
      misses (trace (a i * dy (x+y) (r+p))) + misses (trace (a i * dy (x-y) (r-p))) :=
  h.count_missed hi ⟨h.one,dy_cols (mem_span_singleton_self _) _⟩

end

omit [Fintype I] in
theorem scalars : ∀ a b c d : F₃, a + b + c + d = 0 →
    2 ≤ misses a + misses b + misses c + misses d →
    (a + b = 0 ∧ a + c = 0 ∧ a + d = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨
    (a + b ≠ 0 ∧ a + c ≠ 0 ∧ a + d = 0) ∨
    (a + b ≠ 0 ∧ a + c = 0 ∧ a + d ≠ 0) ∨
    (a + b = 0 ∧ a + c ≠ 0 ∧ a + d ≠ 0) := by decide

section

include h

theorem signs (hi : i ∈ s) :
    let X := dy x r
    let Y := dy y p
    let Z := dy (x+y) (r+p)
    let W := dy (x-y) (r-p)
    (i ∉ seen a (X+Y) ∧ i ∉ seen a (X+Z) ∧ i ∉ seen a (X+W) ∧
      i ∉ seen a X ∧ i ∉ seen a Y ∧ i ∉ seen a Z ∧ i ∉ seen a W) ∨
    (i ∈ seen a (X+Y) ∧ i ∈ seen a (X+Z) ∧ i ∉ seen a (X+W)) ∨
    (i ∈ seen a (X+Y) ∧ i ∉ seen a (X+Z) ∧ i ∈ seen a (X+W)) ∨
    (i ∉ seen a (X+Y) ∧ i ∈ seen a (X+Z) ∧ i ∈ seen a (X+W)) := by
  have he := congrArg (fun Z => trace (a i * Z)) (four_vertices_total x y r p)
  simp only [Matrix.mul_add,trace_add,Matrix.mul_zero,trace_zero] at he
  simpa only [seen,Set.mem_ofPred_eq,Matrix.mul_add,trace_add,not_ne_iff]
    using scalars _ _ _ _ he (h.edge hi)

end

omit [Fintype I] in
theorem vertical (hx : x ≠ 0) (hr : Apart F₃ r q) :
    Apart F₃ (dy x r) (dy x q) := by
  refine ⟨dy_ne hx hr.1,fun hz => hr.2 ?_⟩
  obtain ⟨d,hd⟩ := mem_span_singleton.mp hz
  exact mem_span_singleton.mpr ⟨d,dy_inj hx (by rwa [dy,vecMulVec_smul])⟩

include h

theorem axis : F₃ ∙ dy x r ⊔ F₃ ∙ dy x q = sectionAt S x := by
  have ha := vertical h.apart.1 (show Apart F₃ r q from
    ⟨h.first.1,fun hz => h.last (mem_sup_left hz)⟩)
  apply Submodule.eq_of_le_of_finrank_le
  · exact sup_le ((span_singleton_le_iff_mem _ _).mpr
      ⟨h.one,dy_cols (mem_span_singleton_self _) _⟩)
      ((span_singleton_le_iff_mem _ _).mpr ⟨h.side,dy_cols (mem_span_singleton_self _) _⟩)
  rw [ha.dim,fiber_dim _ h.apart.1]
  exact h.toFour.fiber_small h.apart.1

theorem pure (hi : i ∈ s)
    (hx : i ∉ seen a (dy x r)) (hy : i ∉ seen a (dy y p))
    (hz : i ∉ seen a (dy (x+y) (r+p))) (hw : i ∉ seen a (dy (x-y) (r-p))) :
    i ∈ seen a (dy x q) := by
  by_contra hd
  have hh (X) (hk : i ∉ seen a X) : F₃ ∙ X ≤ (pairing (a i)).ker :=
    (span_singleton_le_iff_mem _ _).mpr (not_ne_iff.mp hk)
  obtain ⟨X,hX,hr,hxi⟩ := h.toFour.all_dyads hi
  apply hxi
  rcases h.dyads hX hr with hu|hu|hu|hu
  · exact sup_le (hh _ hx) (hh _ hd) (h.axis.ge hu)
  · exact hh _ hy hu
  · exact hh _ hz hu
  exact hh _ hw hu

end Attached

section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z D E F : M F₃}
    {S T H G : Family F₃} {P Q L R : Lines F₃} {p q r x y z u v w : V F₃}
    {s t d e f : Set I} {i j k l : I}

/-- Three supports covering every point precisely twice. -/
structure Cover {I : Type} (t d e f : Set I) : Prop where
  de : d ∪ e = t
  df : d ∪ f = t
  ef : e ∪ f = t
  zero : Disjoint d (e ∩ f)

namespace Cover

variable (h : Cover t d e f)
include h

omit [Fintype I] in
theorem turn : Cover t e f d :=
  ⟨h.ef,(Set.union_comm ..).trans h.de,(Set.union_comm ..).trans h.df,
    Set.disjoint_left.mpr fun _ hi hz => Set.disjoint_left.mp h.zero hz.2 ⟨hi,hz.1⟩⟩

omit [Fintype I] in
theorem parts : d ∪ e ∩ f = t := by rw [Set.union_inter_distrib_left,h.de,h.df,Set.inter_self]

omit [Fintype I] in
theorem rest : t \ d = e ∩ f := by
  conv => lhs;rw [← h.parts]
  exact Set.union_sdiff_cancel_left h.zero.le_bot

omit [Fintype I] in
theorem drop : e \ d = t \ d := by
  conv => rhs;rw [← h.de]
  simp

theorem size : d.ncard + e.ncard + f.ncard = 2 * t.ncard := by
  have hh := Set.ncard_union_add_ncard_inter e f
  have hg := Set.ncard_union_eq h.zero
  rw [h.parts] at hg
  rw [h.ef] at hh
  omega

omit [Fintype I] in
theorem count (a : I → M F₃) (S : Family F₃) :
    2 * readWidth a S t ≤ readWidth a S d + readWidth a S e + readWidth a S f := by
  have hh := read_submod a S e f
  have hg := read_union a S d (e ∩ f)
  rw [h.parts] at hg
  rw [h.ef] at hh
  omega

end Cover

/-- Three rank-two tests and one test covering the remainder. -/
structure ThreeCuts (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (S : Family F₃)
    (t : Set I) (X Y Z D : M F₃) : Prop extends Four a b c s P S,
      Cover t (seen a X) (seen a Y) (seen a Z) where
  one : X ∈ S
  two : Y ∈ S
  three : Z ∈ S
  rank : X.rank = 2
  rank' : Y.rank = 2
  rank'' : Z.rank = 2
  side : D ∈ S
  pure : s \ t ⊆ seen a D
  shared : ∃ Q : Lines F₃, finrank F₃ Q = 2 ∧ X ∈ byRows Q ∧ Y ∈ byRows Q ∧ Z ∈ byRows Q

omit [Fintype I] in
theorem Cover.decompose (tx : d ⊆ s) (ty : e ⊆ s) (tz : f ⊆ s)
    (hh : ∀ i ∈ s, (i ∉ d ∧ i ∉ e ∧ i ∉ f ∧ i ∈ t) ∨ (i ∈ d ∧ i ∈ e ∧ i ∉ f) ∨
      (i ∈ d ∧ i ∉ e ∧ i ∈ f) ∨ (i ∉ d ∧ i ∈ e ∧ i ∈ f)) :
    Cover (d ∪ e) d e f ∧ s \ (d ∪ e) ⊆ t := by
  refine ⟨⟨rfl,?_,?_,?_⟩,?_⟩
  · ext i
    by_cases hi : i ∈ s
    · have := hh i hi;simp only [Set.mem_union];tauto
    exact iff_of_false (fun h => hi (Set.union_subset tx tz h)) (fun h => hi (Set.union_subset tx ty h))
  · ext i
    by_cases hi : i ∈ s
    · have := hh i hi;simp only [Set.mem_union];tauto
    exact iff_of_false (fun h => hi (Set.union_subset ty tz h)) (fun h => hi (Set.union_subset tx ty h))
  · refine Set.disjoint_left.mpr fun i hi ⟨hi',hi''⟩ => ?_
    have := hh i (tx hi);tauto
  rintro i ⟨hi,hi'⟩
  have := hh i hi;simp only [Set.mem_union] at hi';tauto

theorem Attached.three_cuts (h : Attached a b c s P S x y r p q) :
    ∃ t X Y Z D, ThreeCuts a b c s P S t X Y Z D := by
  let X := dy x r + dy y p
  let Y := dy x r + dy (x+y) (r+p)
  let Z := dy x r + dy (x-y) (r-p)
  have hx : X ∈ S := add_mem h.one h.two
  have hy : Y ∈ S := add_mem h.one h.three
  have hz : Z ∈ S := add_mem h.one h.fourth
  have tx := (seen_active a hx).trans h.scope.le
  have ty := (seen_active a hy).trans h.scope.le
  have tz := (seen_active a hz).trans h.scope.le
  have hh (i : I) (hi : i ∈ s) :
      (i ∉ seen a X ∧ i ∉ seen a Y ∧ i ∉ seen a Z ∧ i ∈ seen a (dy x q)) ∨
      (i ∈ seen a X ∧ i ∈ seen a Y ∧ i ∉ seen a Z) ∨
      (i ∈ seen a X ∧ i ∉ seen a Y ∧ i ∈ seen a Z) ∨
      (i ∉ seen a X ∧ i ∈ seen a Y ∧ i ∈ seen a Z) := by
    rcases h.signs hi with ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩|hh
    · exact Or.inl ⟨h₁,h₂,h₃,h.pure hi h₄ h₅ h₆ h₇⟩
    exact Or.inr hh
  obtain ⟨hc,hu⟩ := Cover.decompose tx ty tz hh
  have hr : r ∈ F₃ ∙ r ⊔ F₃ ∙ p := mem_sup_left (mem_span_singleton_self _)
  have hp : p ∈ F₃ ∙ r ⊔ F₃ ∙ p := mem_sup_right (mem_span_singleton_self _)
  exact ⟨seen a X ∪ seen a Y,X,Y,Z,dy x q,h.toFour,hc,hx,hy,hz,
    pair_dyads_rank h.apart h.first,pair_dyads_rank h.apart.vertex_plus h.first.vertex_plus,
    pair_dyads_rank h.apart.vertex_minus h.first.vertex_minus,h.side,hu,
    ⟨_,h.first.dim,add_mem (dy_rows hr _) (dy_rows hp _),
      add_mem (dy_rows hr _) (dy_rows (add_mem hr hp) _),
      add_mem (dy_rows hr _) (dy_rows (sub_mem hr hp) _)⟩⟩

end

namespace ThreeCuts

variable {I : Type} [Fintype I] {a b c : I → M F₃} {s : Set I} {P : Lines F₃}
    {S : Family F₃} {t : Set I} {X Y Z D : M F₃} (h : ThreeCuts a b c s P S t X Y Z D) {i j k l o : I}
    {E : M F₃} {x y z p q r u v w : V F₃} {d e f g : Set I} {L R Q : Lines F₃}
    {T U : Family F₃}

section

open Ray

include h

theorem turn : ThreeCuts a b c s P S t Y Z X D :=
  ⟨h.toFour,h.toCover.turn,h.two,h.three,h.one,h.rank',h.rank'',h.rank,h.side,h.pure, by
    obtain ⟨Q,hq,hx,hy,hz⟩ := h.shared
    exact ⟨Q,hq,hy,hz,hx⟩⟩

theorem sub : t ⊆ s := by
  rw [← h.de]
  exact Set.union_subset ((seen_active a h.one).trans h.scope.le)
    ((seen_active a h.two).trans h.scope.le)

theorem sub' : seen a X ⊆ t :=
  Set.subset_union_left.trans h.de.le

theorem excess (he : seen a X ⊆ d) : extras c P d + 6 = width c d := by
  have hc := (h.formula.gives he).left_space
  have hh := Submodule.eq_of_le_of_finrank_eq (cPart_le.mpr (h.block h.one))
    (by rw [cPart_dim,h.rank,h.plane])
  rw [hh] at hc
  have he := Panel.read_extra c (byCols P) d
  rwa [inf_eq_right.mpr hc,cols_dim,h.plane] at he

end

include h

theorem extra_rows (hq : finrank F₃ Q = 2) (hx : X ∈ byRows Q) (he : seen a X ⊆ d) :
    readWidth b (perp (byRows Q)) d + 6 = width b d := by
  have hc := (h.formula.gives he).right_space
  have hh := Submodule.eq_of_le_of_finrank_eq (rPart_le.mpr hx)
    (by rw [rPart_dim,h.rank,hq])
  rw [hh] at hc
  have he := Panel.read_extra b (byRows Q) d
  rwa [inf_eq_right.mpr hc,rows_dim,hq] at he

theorem rows :
    2 * width b t + 6 ≤ width b (seen a X) + width b (seen a Y) + width b (seen a Z) := by
  obtain ⟨Q,hq,hx,hy,hz⟩ := h.shared
  have := h.toCover.count b (perp (byRows Q))
  have := h.extra_rows hq hx h.sub'
  have := h.extra_rows hq hx (.refl _)
  have := h.turn.extra_rows hq hy (.refl _)
  have := h.turn.turn.extra_rows hq hz (.refl _)
  omega

theorem columns :
    2 * width c t + 6 ≤ width c (seen a X) + width c (seen a Y) + width c (seen a Z) := by
  have := h.toCover.count c (perp (byCols P))
  have := h.excess h.sub'
  have := h.excess (.refl _)
  have := h.turn.excess (.refl _)
  have := h.turn.turn.excess (.refl _)
  unfold Ray.extras at *
  omega

theorem total : width b t + width c t = t.ncard + 3 ∧
    width b t + width b (s \ t) = 9 ∧
    width b (s \ t) + localDim c P s (s \ t) = (s \ t).ncard ∧
    width b (seen a X) + width c (seen a X) = (seen a X).ncard + 6 ∧
    2 * width c t + 6 = width c (seen a X) + width c (seen a Y) + width c (seen a Z) := by
  have he := width_union b t (s \ t)
  rw [Set.union_sdiff_cancel h.sub] at he
  have ht := local_sum c P (Set.sdiff_subset : s \ t ⊆ s)
  rw [Set.sdiff_sdiff_cancel_left h.sub] at ht
  have hi := h.toFour.cost_local Set.sdiff_subset h.side h.pure
  have h₁ := h.formula.factor_rank X
  have h₂ := h.formula.factor_rank Y
  have h₃ := h.formula.factor_rank Z
  rw [h.rank,wt] at h₁
  rw [h.rank',wt] at h₂
  rw [h.rank'',wt] at h₃
  have := h.toCover.size
  have := h.rows
  have := h.columns
  have := h.toFour.tight
  have := h.toFour.excess
  have := h.toFour.full
  have := h.excess h.sub'
  have := Set.ncard_sdiff_add_ncard_of_subset h.sub
  omega

end ThreeCuts

section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z D E F : M F₃}
    {S T H G : Family F₃} {P Q L R : Lines F₃} {p q r x y z u v w : V F₃}
    {s t d e f : Set I} {i j k l : I}

open Ray

def Separated (c : I → M F₃) (P : Lines F₃) (s t : Set I) :=
  extras c P t + extras c P (s \ t) = extras c P s

namespace Separated

omit [Fintype I] in
theorem part (ht : t ⊆ s) (h : Separated c P s t) :
    localDim c P s t = extras c P t := by
  have := local_sum c P ht
  unfold Separated at h
  omega

omit [Fintype I] in
theorem side (ht : t ⊆ s) (h : Separated c P s t) : Separated c P s (s \ t) := by
  rw [Separated,Set.sdiff_sdiff_cancel_left ht,add_comm]
  exact h

omit [Fintype I] in
theorem split (ht : t ⊆ s) (h : Separated c P s t) :
    localDim c P s s = localDim c P s t + localDim c P s (s \ t) := by
  rw [Four.total,h.part ht,(h.side ht).part Set.sdiff_subset]
  exact h.symm

omit [Fintype I] in
theorem refine (h : Separated c P s t) (ht : t ⊆ s) (hd : d ⊆ t) :
    extras c P (s \ d) = extras c P (t \ d) + extras c P (s \ t) := by
  have hh := read_union c (perp (byCols P)) (t \ d) (s \ t)
  have he := read_submod c (perp (byCols P)) t (s \ d)
  rw [show (t \ d) ∪ (s \ t) = s \ d by grind] at hh
  rw [show t ∪ (s \ d) = s by grind, show t ∩ (s \ d) = t \ d by grind] at he
  unfold Separated at h
  unfold extras at *
  omega

omit [Fintype I] in
theorem trans (ht : t ⊆ s) (hd : d ⊆ t) (h : Separated c P s t) (h' : Separated c P t d) :
    Separated c P s d := by
  rw [Separated,h.refine ht hd,← add_assoc,show extras c P d + extras c P (t \ d) = _ from h']
  exact h

omit [Fintype I] in
theorem join (ht : t ⊆ s) (h : Separated c P s t)
    (h₁ : Balanced a c P S s t) (h₂ : Balanced a c P S s (s \ t)) :
    Balanced a c P S s s := by
  have he := Balanced.join ht Set.sdiff_subset
    (Set.disjoint_left.mpr fun _ hi hz => hz.2 hi) h₁ h₂
    (by rw [Set.union_sdiff_cancel ht];exact h.split ht)
  rwa [Set.union_sdiff_cancel ht] at he

end Separated

end

namespace ThreeCuts

variable {I : Type} [Fintype I] {a b c : I → M F₃} {s : Set I} {P : Lines F₃}
    {S : Family F₃} {t : Set I} {X Y Z D : M F₃} (h : ThreeCuts a b c s P S t X Y Z D) {i j k l o : I}
    {E : M F₃} {x y z p q r u v w : V F₃} {d e f g : Set I} {L R Q : Lines F₃}
    {T U : Family F₃}

open Ray

include h

theorem pure_sep : Separated c P s t := by
  have hh := h.toFour.cost_dual (Set.Subset.refl _) Set.sdiff_subset h.side h.pure
  have he : perp (hull c ∅) = ⊤ := top_unique fun _ _ => mem_perp_hull.mpr (by simp)
  rw [Set.sdiff_sdiff_cancel_left h.sub,localTests,Set.sdiff_self,he,inf_top_eq,h.toFour.full] at hh
  have hg := read_union c (perp (byCols P)) t (s \ t)
  rw [Set.union_sdiff_cancel h.sub] at hg
  have := h.toFour.excess
  have := h.toFour.tight
  have := h.total
  have := h.excess h.sub'
  have := Set.ncard_sdiff_add_ncard_of_subset h.sub
  unfold Separated extras at *
  omega

theorem cut_sep : Separated c P t (seen a X) := by
  have hh := read_submod c (perp (byCols P)) (seen a Y) (seen a Z)
  rw [h.ef,← h.toCover.rest] at hh
  have he := read_union c (perp (byCols P)) (seen a X) (t \ seen a X)
  rw [Set.union_sdiff_cancel h.sub'] at he
  have := h.total.2.2.2.2
  have := h.excess h.sub'
  have := h.excess (.refl _)
  have := h.turn.excess (.refl _)
  have := h.turn.turn.excess (.refl _)
  unfold Separated extras at *
  omega

theorem exact_cut : width b (seen a X) + localDim c P s (seen a X) = (seen a X).ncard := by
  rw [(h.pure_sep.trans h.sub h.sub' h.cut_sep).part (h.sub'.trans h.sub)]
  have := h.total.2.2.2.1
  have := h.excess (.refl _)
  omega

end ThreeCuts

section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z D E F : M F₃}
    {S T H G : Family F₃} {P Q L R : Lines F₃} {p q r x y z u v w : V F₃}
    {s t d e f : Set I} {i j k l : I}

omit [Fintype I] in
theorem Separated.extend (ht : t ⊆ s) (hd : d ⊆ t) (h : Separated c P s t)
    (h' : Separated c P t d) (h₁ : Balanced a c P S s d) (h₂ : Balanced a c P S s (t \ d)) :
    Balanced a c P S s t := by
  have he := Balanced.join (hd.trans ht) (Set.sdiff_subset.trans ht)
    (Set.disjoint_left.mpr fun _ hi hz => hz.2 hi) h₁ h₂ (by
      rw [Set.union_sdiff_cancel hd,h.part ht,(h.trans ht hd h').part (hd.trans ht),
        (h.trans ht Set.sdiff_subset (h'.side hd)).part (Set.sdiff_subset.trans ht)]
      exact h'.symm)
  rwa [Set.union_sdiff_cancel hd] at he

theorem ThreeCuts.balanced (h : ThreeCuts a b c s P S t X Y Z D) :
    Balanced a c P S s s := by
  refine h.pure_sep.join h.sub ?_
    (h.toFour.balanced Set.sdiff_subset h.side h.pure h.total.2.2.1)
  refine h.pure_sep.extend h.sub h.sub' h.cut_sep
    (h.toFour.balanced (h.sub'.trans h.sub) h.one (.refl _) h.exact_cut) ?_
  rw [← h.toCover.drop]
  have ht := h.turn.sub'.trans h.sub
  have he := (h.toFour.erase ht h.two (.refl _) h.turn.exact_cut h.one).2.1
  exact h.toFour.balanced (Set.sdiff_subset.trans ht) h.two Set.sdiff_subset he

theorem Attached.balanced (h : Attached a b c s P S x y r p q) :
    Balanced a c P S s s := by
  obtain ⟨t,X,Y,Z,D,ht⟩ := h.three_cuts
  exact ht.balanced

theorem Attached.fourteen (h : Attached a b c s P S x y r p q) :
    s.ncard = 14 := by
  have := h.toFour.thirteen_no_split h.balanced
  have := h.toFour.length
  omega

end

section

variable {X Y Z D E F : M F₃} {P Q L R : Lines F₃}
    {p q r x y z u v w : V F₃} {i j k l : Axis}

namespace Frame

variable (h : Frame P x y r p q)
include h

theorem second : Apart F₃ r q :=
  ⟨h.first.1,fun hz => h.last (mem_sup_left hz)⟩

theorem swap : Frame P y x r q p := by
  refine ⟨h.right,h.left,h.apart.symm,h.second,fun hp => h.last ?_⟩
  have he := Submodule.eq_of_le_of_finrank_eq
    (sup_le le_sup_left ((span_singleton_le_iff_mem _ _).mpr hp) :
      F₃ ∙ r ⊔ F₃ ∙ p ≤ F₃ ∙ r ⊔ F₃ ∙ q) (h.first.dim.trans h.second.dim.symm)
  exact he.ge (mem_sup_right (mem_span_singleton_self _))

theorem common : ((F₃ ∙ r ⊔ F₃ ∙ p) ⊓ (F₃ ∙ r ⊔ F₃ ∙ q) : Lines F₃) = F₃ ∙ r := by
  apply (Submodule.eq_of_le_of_finrank_eq (le_inf le_sup_left le_sup_left) _).symm
  have he := finrank_sup_add_finrank_inf_eq (F₃ ∙ r ⊔ F₃ ∙ p) (F₃ ∙ r ⊔ F₃ ∙ q)
  rw [← sup_assoc,sup_eq_left.mpr le_sup_left,dim_extend h.last,h.first.dim,h.second.dim] at he
  rw [finrank_span_singleton h.first.1]
  omega

end Frame

namespace Central

abbrev center (x y r : V F₃) := F₃ ∙ dy x r ⊔ F₃ ∙ dy y r

theorem horizontal (ha : Apart F₃ x y) (hr : r ≠ 0) : Apart F₃ (dy x r) (dy y r) := by
  refine ⟨dy_ne ha.1 hr,fun hz => ha.2 ?_⟩
  obtain ⟨d,hd⟩ := mem_span_singleton.mp hz
  have he := congrArg Matrix.transpose hd
  rw [dy,dy,transpose_smul,transpose_vecMulVec,transpose_vecMulVec] at he
  exact mem_span_singleton.mpr ⟨d,dy_inj hr (by rw [dy,dy,vecMulVec_smul];exact he)⟩

end Central

end

namespace Central

variable {I : Type} [Fintype I] {a b c : I → M F₃} {s : Set I} {P : Lines F₃}
    {S : Family F₃} {x y r p q : V F₃} (h : Central a b c s P S x y r p q) {i j k l o : I}
    {X Y Z D E : M F₃} {z u v w : V F₃} {t d e f g : Set I} {L R Q : Lines F₃}
    {T U : Family F₃}
include h

theorem swap : Central a b c s P S y x r q p :=
  ⟨h.toFour,h.toFrame.swap,h.two,h.one,h.other,h.side⟩

theorem middle : center x y r ≤ S :=
  sup_le ((span_singleton_le_iff_mem _ _).mpr h.one) ((span_singleton_le_iff_mem _ _).mpr h.two)

theorem mid_dim : finrank F₃ (center x y r) = 2 := (horizontal h.apart h.first.1).dim

omit h [Fintype I] in
theorem row_mem : center x y r ≤ byRows (F₃ ∙ r) :=
  sup_le ((span_singleton_le_iff_mem _ _).mpr (dy_rows (mem_span_singleton_self _) _))
    ((span_singleton_le_iff_mem _ _).mpr (dy_rows (mem_span_singleton_self _) _))

theorem fiber_eq : F₃ ∙ r ⊔ F₃ ∙ p = fiber S x :=
  Submodule.eq_of_le_of_finrank_le
    (sup_le ((span_singleton_le_iff_mem _ _).mpr h.one)
      ((span_singleton_le_iff_mem _ _).mpr h.side))
    (by rw [h.first.dim];exact h.toFour.fiber_small h.apart.1)

theorem side_dim : finrank F₃ (sectionAt S x) = 2 := by
  rw [fiber_dim _ h.apart.1,← h.fiber_eq,h.first.dim]

theorem whole : S = sectionAt S x ⊔ sectionAt S y :=
  h.toFour.join h.apart (h.fiber_eq ▸ h.first.dim) (h.swap.fiber_eq ▸ h.swap.first.dim)

omit h [Fintype I] in
theorem active_sup (a : I → M F₃) (S T : Family F₃) :
    active a (S ⊔ T) = active a S ∪ active a T := by
  refine Set.Subset.antisymm ?_
    (Set.union_subset (active_mono _ le_sup_left) (active_mono _ le_sup_right))
  rintro i ⟨X,hx,hi⟩
  obtain ⟨Y,hy,Z,hz,rfl⟩ := mem_sup.mp hx
  by_cases hh : i ∈ seen a Y
  · exact Or.inl ⟨Y,hy,hh⟩
  refine Or.inr ⟨Z,hz,fun hz => hi ?_⟩
  rw [Matrix.mul_add,trace_add,hz,add_zero]
  exact not_ne_iff.mp hh

theorem outer : s = active a (sectionAt S x) ∪ active a (sectionAt S y) := by
  conv => lhs;rw [← h.scope,h.whole]
  exact active_sup _ _ _

theorem fiber_in {d e : F₃} (hd : d ≠ 0) (hz : dy (d • x + e • y) z ∈ S) :
    z ∈ fiber S x := by
  rw [h.whole,← fiber_image,← fiber_image] at hz
  obtain ⟨_,⟨u,hu,rfl⟩,_,⟨v,_,rfl⟩,he⟩ := mem_sup.mp hz
  change dy x u + dy y v = _ at he
  have he' : dy y (v - e • z) + dy x u = dy x (d • z) := by
    unfold dy at he ⊢
    rw [add_vecMulVec,smul_vecMulVec,smul_vecMulVec] at he
    rw [vecMulVec_sub,vecMulVec_smul,vecMulVec_smul]
    linear_combination (norm := abel) he
  have hh := (dy_cancel h.apart he').2
  exact (smul_mem_iff _ hd).mp (hh ▸ hu)

theorem dyads (hX : X ∈ S) (hr : X.rank = 1) :
    X ∈ sectionAt S x ∨ X ∈ sectionAt S y ∨ X ∈ center x y r := by
  obtain ⟨z,w,hz,hw,rfl⟩ := as_dy hr
  obtain ⟨d,e,rfl⟩ := h.apart.expand h.plane h.left h.right ((dy_cols_iff hw).mp (h.block hX))
  by_cases he : e = 0
  · rw [he,zero_smul,add_zero] at hX ⊢
    exact Or.inl ⟨hX,dy_cols (smul_mem _ _ (mem_span_singleton_self _)) _⟩
  right
  by_cases hd : d = 0
  · rw [hd,zero_smul,zero_add] at hX ⊢
    exact Or.inl ⟨hX,dy_cols (smul_mem _ _ (mem_span_singleton_self _)) _⟩
  right
  have hh : w ∈ F₃ ∙ r := h.toFrame.common.le
    ⟨h.fiber_eq.ge (h.fiber_in hd hX),h.swap.fiber_eq.ge (h.swap.fiber_in he
      (by rw [add_comm];exact hX))⟩
  obtain ⟨l,rfl⟩ := mem_span_singleton.mp hh
  rw [dy,vecMulVec_smul,add_vecMulVec,smul_vecMulVec,smul_vecMulVec]
  exact smul_mem _ _ (add_mem (mem_sup_left (smul_mem _ _ (mem_span_singleton_self _)))
    (mem_sup_right (smul_mem _ _ (mem_span_singleton_self _))))

theorem outer_active : active a (sectionAt S x) = seen a (dy x r) ∪ seen a (dy x p) :=
  ((Attached.vertical h.apart.1 h.first).seen_union h.side_dim
    ⟨h.one,dy_cols (mem_span_singleton_self _) _⟩ ⟨h.side,dy_cols (mem_span_singleton_self _) _⟩ _).symm

theorem central_active : active a (center x y r) = seen a (dy x r) ∪ seen a (dy y r) :=
  ((horizontal h.apart h.first.1).seen_union h.mid_dim
    (mem_sup_left (mem_span_singleton_self _)) (mem_sup_right (mem_span_singleton_self _)) _).symm

theorem axis_cut (hi : i ∈ active a (sectionAt S x)) (hx : i ∉ seen a (dy x r)) :
    cut a (sectionAt S x) i = F₃ ∙ dy x r := by
  apply (Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr
    (show dy x r ∈ cut a (sectionAt S x) i from
      ⟨⟨h.one,dy_cols (mem_span_singleton_self _) _⟩,not_ne_iff.mp hx⟩)) _).symm
  have hh := dim_cut a _ hi
  rw [h.side_dim] at hh
  rw [finrank_span_singleton (dy_ne h.apart.1 h.first.1)]
  unfold cut
  omega

theorem mid_cut (hi : i ∈ active a (center x y r)) (hx : i ∉ seen a (dy x r)) :
    cut a (center x y r) i = F₃ ∙ dy x r := by
  apply (Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr
    (show dy x r ∈ cut a (center x y r) i from
      ⟨mem_sup_left (mem_span_singleton_self _),not_ne_iff.mp hx⟩)) _).symm
  have hh := dim_cut a _ hi
  rw [h.mid_dim] at hh
  rw [finrank_span_singleton (dy_ne h.apart.1 h.first.1)]
  unfold cut
  omega

theorem cover (hi : i ∈ s)
    (hx : cut a (sectionAt S x) i ≤ T) (hy : cut a (sectionAt S y) i ≤ T)
    (hz : cut a (center x y r) i ≤ T) : 3 ≤ finrank F₃ T := by
  have hh (X) (hX : X ∈ cut a S i) (hr : X.rank = 1) : F₃ ∙ X ≤ T := by
    apply (span_singleton_le_iff_mem _ _).mpr
    rcases h.dyads hX.1 hr with he|he|he
    · exact hx ⟨he,hX.2⟩
    · exact hy ⟨he,hX.2⟩
    exact hz ⟨he,hX.2⟩
  have he : cut a S i ≤ T := by
    obtain ⟨X,hx,Y,hy,Z,hz,hrx,hry,hrz,he⟩ := h.toFour.basis hi
    rw [← he]
    exact sup_le (sup_le (hh X hx hrx) (hh Y hy hry)) (hh Z hz hrz)
  have := finrank_mono he
  have := dim_cut a S (h.scope.ge hi)
  have := h.dim
  unfold cut at *
  omega

theorem lone (hi : i ∈ active a (sectionAt S x)) (hx : i ∉ seen a (dy x r)) :
    i ∉ active a (sectionAt S y) := by
  intro hi'
  have hs : i ∈ s := h.outer.ge (Or.inl hi)
  by_cases hy : i ∈ seen a (dy y r)
  · have hh := h.cover hs (T := cut a (sectionAt S x) i ⊔ cut a (sectionAt S y) i)
      le_sup_left le_sup_right (by
        rw [h.mid_cut (h.central_active.ge (Or.inr hy)) hx,← h.axis_cut hi hx]
        exact le_sup_left)
    have he := finrank_sup_add_finrank_inf_eq (cut a (sectionAt S x) i) (cut a (sectionAt S y) i)
    have hd := dim_cut a _ hi'
    have hdx := dim_cut a _ hi
    rw [h.swap.side_dim] at hd
    rw [h.side_dim] at hdx
    unfold cut at *
    omega
  have hh := h.cover hs (T := center x y r)
    (by rw [h.axis_cut hi hx];exact le_sup_left)
    (by rw [h.swap.axis_cut hi' hy];exact le_sup_right) cut_le
  rw [h.mid_dim] at hh
  omega

end Central

section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z D E F : M F₃}
    {S T H G : Family F₃} {P Q L R : Lines F₃} {p q r x y z u v w : V F₃}
    {s t d e f : Set I} {i j k l : I}

namespace Central

abbrev belt (a : I → M F₃) (x y r : V F₃) := seen a (dy x r) ∪ seen a (dy y r)

abbrev leg (a : I → M F₃) (x r p : V F₃) := seen a (dy x p) \ seen a (dy x r)

abbrev axial (a : I → M F₃) (x y r : V F₃) := belt a x y r \ seen a (dy y r)

abbrev mixed (a : I → M F₃) (x y r : V F₃) := belt a x y r \ seen a (dy (x-y) r)

omit [Fintype I] in
theorem seen_neg (a : I → M F₃) (x r : V F₃) :
    seen a (dy (-x) r) = seen a (dy x r) := by
  ext i;simp [seen,dy,neg_vecMulVec]

omit [Fintype I] in
theorem belt_swap (a : I → M F₃) (x y r : V F₃) :
    belt a y x r = belt a x y r := Set.union_comm _ _

omit [Fintype I] in
theorem belt_neg (a : I → M F₃) (x y r : V F₃) :
    belt a x (-y) r = belt a x y r := by rw [belt,seen_neg]

omit [Fintype I] in
theorem mixed_swap (a : I → M F₃) (x y r : V F₃) :
    mixed a y x r = mixed a x y r := by
  rw [mixed,belt_swap,← neg_sub x y,seen_neg]

omit [Fintype I] in
theorem mixed_neg_swap (a : I → M F₃) (x y r : V F₃) :
    mixed a y (-x) r = mixed a x (-y) r := by
  rw [mixed,mixed,belt_neg,belt_swap,belt_neg,sub_neg_eq_add,sub_neg_eq_add,add_comm]

omit [Fintype I] in
theorem axial_seen (a : I → M F₃) (x y r : V F₃) :
    axial a x y r = seen a (dy x r) \ seen a (dy y r) := Set.union_sdiff_right

theorem negate (h : Central a b c s P S x y r p q) : Central a b c s P S x (-y) r p q := by
  refine ⟨h.toFour,⟨h.left,neg_mem h.right,⟨h.apart.1,fun hz => h.apart.2
    (by simpa using neg_mem hz)⟩,h.first,h.last⟩,h.one,?_,h.side,?_⟩
  · rw [dy,neg_vecMulVec];exact neg_mem h.two
  rw [dy,neg_vecMulVec];exact neg_mem h.other

omit [Fintype I] in
theorem mixed_mem :
    i ∈ mixed a x y r ↔ trace (a i * dy x r) ≠ 0 ∧ trace (a i * dy x r) = trace (a i * dy y r) := by
  simp only [mixed,belt,seen,Set.mem_sdiff,Set.mem_union,Set.mem_ofPred_eq,dy,
    sub_vecMulVec,Matrix.mul_sub,trace_sub,not_ne_iff,sub_eq_zero]
  grind

omit [Fintype I] in
theorem mixed_neg_mem :
    i ∈ mixed a x (-y) r ↔ trace (a i * dy x r) ≠ 0 ∧ trace (a i * dy x r) = -trace (a i * dy y r) := by
  rw [mixed_mem,show dy (-y) r = -dy y r by rw [dy,dy,neg_vecMulVec],Matrix.mul_neg,trace_neg]

omit [Fintype I] in
theorem pair : mixed a x y r ∪ mixed a x (-y) r = seen a (dy x r) ∩ seen a (dy y r) := by
  ext i
  rw [Set.mem_union,mixed_neg_mem,mixed_mem]
  simp only [Set.mem_inter_iff,seen,Set.mem_ofPred_eq]
  exact (show ∀ x y : F₃, (x ≠ 0 ∧ x = y) ∨ (x ≠ 0 ∧ x = -y) ↔ x ≠ 0 ∧ y ≠ 0 by decide) _ _

omit [Fintype I] in
theorem diff : Disjoint (mixed a x y r) (mixed a x (-y) r) := by
  refine Set.disjoint_left.mpr fun i hi hi' => ?_
  exact (show ∀ x y : F₃, x ≠ 0 ∧ x = y → x ≠ 0 ∧ x = -y → False by decide)
    _ _ (mixed_mem.mp hi) (mixed_neg_mem.mp hi')

omit [Fintype I] in
theorem cover_seen :
    axial a x y r ∪ (mixed a x y r ∪ mixed a x (-y) r) = seen a (dy x r) := by
  rw [pair,axial_seen];grind

omit [Fintype I] in
theorem cover_belt :
    axial a x y r ∪ axial a y x r ∪ (mixed a x y r ∪ mixed a x (-y) r) = belt a x y r := by
  rw [pair,axial_seen,axial_seen,belt];grind

end Central

end

namespace Central

variable {I : Type} [Fintype I] {a b c : I → M F₃} {s : Set I} {P : Lines F₃}
    {S : Family F₃} {x y r p q : V F₃} (h : Central a b c s P S x y r p q) {i j k l o : I}
    {X Y Z D E : M F₃} {z u v w : V F₃} {t d e f g : Set I} {L R Q : Lines F₃}
    {T U : Family F₃}

section

include h

theorem leg_off (hi : i ∈ leg a x r p) : i ∉ active a (sectionAt S y) :=
  h.lone (h.outer_active.ge (Or.inr hi.1)) hi.2

theorem belt_sub : belt a x y r ⊆ s :=
  h.central_active.ge.trans ((active_mono _ h.middle).trans h.scope.le)

theorem leg_sub : leg a x r p ⊆ s :=
  fun _ hi => h.outer.ge (Or.inl (h.outer_active.ge (Or.inr hi.1)))

theorem leg_diff : Disjoint (leg a x r p) (leg a y r q) :=
  Set.disjoint_left.mpr fun _ hi hi' => h.leg_off hi (h.swap.outer_active.ge (Or.inr hi'.1))

theorem leg_belt : Disjoint (leg a x r p) (belt a x y r) :=
  Set.disjoint_left.mpr fun _ hi hh => hh.elim hi.2
    (fun hm => h.leg_off hi (h.swap.outer_active.ge (Or.inl hm)))

theorem legs : s \ belt a x y r = leg a x r p ∪ leg a y r q := by
  have ha := h.leg_belt
  have hb := h.swap.leg_belt
  rw [belt_swap] at hb
  refine Set.Subset.antisymm ?_
    (Set.union_subset (fun _ hi => ⟨h.leg_sub hi,Set.disjoint_left.mp ha hi⟩)
      fun _ hi => ⟨h.swap.leg_sub hi,Set.disjoint_left.mp hb hi⟩)
  rw [h.outer,h.outer_active,h.swap.outer_active,belt,leg,leg]
  grind

theorem leg_cover : s \ active a (sectionAt S y) = axial a x y r ∪ leg a x r p := by
  refine Set.Subset.antisymm ?_ (Set.union_subset ?_
    (fun _ hi => ⟨h.leg_sub hi,h.leg_off hi⟩))
  · rw [h.outer,h.outer_active,h.swap.outer_active,axial_seen,leg];grind
  intro i hi
  refine ⟨h.belt_sub hi.1,fun hz => ?_⟩
  have ht := (axial_seen a x y r).le hi
  exact h.swap.lone hz hi.2 (h.outer_active.ge (Or.inl ht.1))

end

section

open Ray

abbrev tangent (r : V F₃) := perp (byRows (F₃ ∙ r))

include h

theorem row : byRows (F₃ ∙ r) ≤ hull b (belt a x y r) := by
  have hh := (h.formula.gives (Set.subset_union_left :
    seen a (dy x r) ⊆ belt a x y r)).right_space
  rwa [rPart_dy h.apart.1] at hh

theorem column : byCols (F₃ ∙ x) ≤ hull c (belt a x y r) := by
  have hh := (h.formula.gives (Set.subset_union_left :
    seen a (dy x r) ⊆ belt a x y r)).left_space
  rwa [cPart_dy h.first.1] at hh

theorem columns : byCols P ≤ hull c (belt a x y r) := by
  rw [← h.apart.basis h.plane h.left h.right,cols_sup]
  exact sup_le h.column (by rw [← belt_swap];exact h.swap.column)

theorem b_rank :
    readWidth b (tangent r) (belt a x y r) + 3 = width b (belt a x y r) := by
  have he := Panel.read_extra b (byRows (F₃ ∙ r)) (belt a x y r)
  rwa [inf_eq_right.mpr h.row,rows_dim,finrank_span_singleton h.first.1] at he

theorem c_rank :
    extras c P (belt a x y r) + 6 = width c (belt a x y r) := by
  have he := Panel.read_extra c (byCols P) (belt a x y r)
  rwa [inf_eq_right.mpr h.columns,cols_dim,h.plane] at he

theorem middle_cost : width c (belt a x y r) + readWidth b (tangent r) (belt a x y r) ≤
    (belt a x y r).ncard := by
  have hh := h.formula.flip.active_read (rows_sends (row_mem (x := x) (y := y) (r := r)))
  rw [flip_active,flip_width,← turn_rows,← turn_perp,turn_read,h.central_active] at hh
  exact hh

theorem leg_dual : width b s + extras c P (leg a x r p) ≤
    (leg a x r p).ncard + width b (s \ leg a x r p) := by
  have hh := h.toFour.cost_dual (Set.Subset.refl _) h.leg_sub h.side Set.sdiff_subset
  have he : perp (hull c ∅) = ⊤ := top_unique fun _ _ => mem_perp_hull.mpr (by simp)
  rwa [localTests,Set.sdiff_self,he,inf_top_eq] at hh

theorem leg_visible :
    width b (leg a x r p) + readWidth c (localTests c P s (s \ belt a x y r)) (leg a x r p) ≤
      (leg a x r p).ncard := by
  apply h.toFour.cost_visible Set.sdiff_subset (by rw [h.legs];exact Set.subset_union_left)
    h.side Set.sdiff_subset
  rintro i ⟨hi,hi'⟩
  exact ⟨hi',fun hz => hi.2 (Or.inl hz)⟩

theorem leg_bound :
    width b (leg a x r p) + width b (leg a y r q) + localDim c P s (s \ belt a x y r) ≤
      (s \ belt a x y r).ncard := by
  have hh := h.swap.leg_visible
  rw [belt_swap] at hh
  have hg := read_union c (localTests c P s (s \ belt a x y r)) (leg a x r p) (leg a y r q)
  rw [← h.legs] at hg
  have he := Set.ncard_union_eq h.leg_diff
  rw [← h.legs] at he
  have := h.leg_visible
  unfold localDim
  omega

theorem equality :
    width c (belt a x y r) + readWidth b (tangent r) (belt a x y r) = (belt a x y r).ncard ∧
    width b (belt a x y r) + width b (leg a x r p) + width b (leg a y r q) = 9 ∧
    width b (leg a x r p) + width b (leg a y r q) + localDim c P s (s \ belt a x y r) =
      (s \ belt a x y r).ncard := by
  have hh := width_union b (belt a x y r) (s \ belt a x y r)
  rw [Set.union_sdiff_cancel h.belt_sub,h.toFour.full] at hh
  have hg := width_union b (leg a x r p) (leg a y r q)
  rw [← h.legs] at hg
  have he := local_sum c P (Set.sdiff_subset : s \ belt a x y r ⊆ s)
  rw [Set.sdiff_sdiff_cancel_left h.belt_sub] at he
  have := h.leg_bound
  have := h.b_rank
  have := h.c_rank
  have := h.toFour.tight
  have := h.toFour.excess
  have := Set.ncard_sdiff_add_ncard_of_subset h.belt_sub
  have := h.middle_cost
  omega

theorem except : s \ leg a x r p = belt a x y r ∪ leg a y r q := by
  refine Set.Subset.antisymm ?_ (Set.union_subset
    (fun _ hi => ⟨h.belt_sub hi,Set.disjoint_right.mp h.leg_belt hi⟩)
    (fun _ hi => ⟨h.swap.leg_sub hi,Set.disjoint_right.mp h.leg_diff hi⟩))
  rintro i ⟨hi,hi'⟩
  exact or_iff_not_imp_left.mpr fun hn => (h.legs.le ⟨hi,hn⟩).resolve_left hi'

theorem leg_limit :
    width b (leg a x r p) + extras c P (leg a x r p) ≤ (leg a x r p).ncard := by
  have hh := h.leg_dual
  rw [h.toFour.full,h.except] at hh
  have := width_union b (belt a x y r) (leg a y r q)
  have := h.equality.2.1
  omega

theorem leg_sum :
    extras c P (leg a x r p) + extras c P (leg a y r q) = localDim c P s (s \ belt a x y r) ∧
    width b (leg a x r p) + extras c P (leg a x r p) = (leg a x r p).ncard := by
  have hh := read_subspace c (s \ belt a x y r)
    (inf_le_left (a := perp (byCols P)) (b := perp (hull c (s \ (s \ belt a x y r)))))
  have he := read_union c (perp (byCols P)) (leg a x r p) (leg a y r q)
  have hi := Set.ncard_union_eq h.leg_diff
  rw [← h.legs] at he hi
  have := h.leg_limit
  have := h.swap.leg_limit
  have := h.equality.2.2
  unfold extras localDim localTests at *
  omega

theorem leg_sep : Separated c P s (leg a x r p) := by
  have hh := local_sum c P (Set.sdiff_subset : s \ belt a x y r ⊆ s)
  rw [Set.sdiff_sdiff_cancel_left h.belt_sub] at hh
  have he := read_union c (perp (byCols P)) (belt a x y r) (leg a y r q)
  rw [← h.except] at he
  have hi := read_union c (perp (byCols P)) (leg a x r p) (s \ leg a x r p)
  rw [Set.union_sdiff_cancel h.leg_sub] at hi
  have := h.leg_sum.1
  unfold Separated extras at *
  omega

theorem belt_sep : Separated c P s (belt a x y r) := by
  have hh := local_sum c P (Set.sdiff_subset : s \ belt a x y r ⊆ s)
  rw [Set.sdiff_sdiff_cancel_left h.belt_sub] at hh
  have he := read_union c (perp (byCols P)) (leg a x r p) (leg a y r q)
  rw [← h.legs] at he
  have hi := read_union c (perp (byCols P)) (belt a x y r) (s \ belt a x y r)
  rw [Set.union_sdiff_cancel h.belt_sub] at hi
  have := h.leg_sum.1
  unfold Separated extras at *
  omega

end

section

include h

theorem leg_balanced : Balanced a c P S s (leg a x r p) :=
  h.toFour.balanced h.leg_sub h.side Set.sdiff_subset
    (by rw [h.leg_sep.part h.leg_sub];exact h.leg_sum.2)

theorem legs_balanced : Balanced a c P S s (s \ belt a x y r) := by
  rw [h.legs]
  exact Balanced.join h.leg_sub h.swap.leg_sub h.leg_diff h.leg_balanced h.swap.leg_balanced
    (by rw [← h.legs,h.leg_sep.part h.leg_sub,h.swap.leg_sep.part h.swap.leg_sub,h.leg_sum.1])

theorem reduce (hs : Balanced a c P S s (belt a x y r)) :
    Balanced a c P S s s :=
  h.belt_sep.join h.belt_sub hs h.legs_balanced

end

omit [Fintype I] in
theorem diagonal_rank (ha : Apart F₃ x y) (hr : Apart F₃ r q) {d e : F₃} (hd : d ≠ 0) :
    (d • (dy x r + dy y q) + e • dy y r).rank = 2 := by
  have ht : Apart F₃ y (d • x + e • y) := by
    refine ⟨ha.ne,fun hz => ha.symm.2 ((smul_mem_iff _ hd).mp ?_)⟩
    simpa using sub_mem hz (smul_mem _ e (mem_span_singleton_self y))
  have hs : Apart F₃ r (d • q) :=
    ⟨hr.1,fun hz => hr.2 ((smul_mem_iff _ hd).mp hz)⟩
  have he : d • (dy x r + dy y q) + e • dy y r =
      dy (d • x + e • y) r + dy y (d • q) := by
    unfold dy
    rw [add_vecMulVec,smul_vecMulVec,smul_vecMulVec,vecMulVec_smul,smul_add]
    abel
  rw [he,pair_dyads_rank ht.symm hs]

omit [Fintype I] in
theorem diagonal_apart (ha : Apart F₃ x y) (hr : Apart F₃ r q) :
    Apart F₃ (dy x r + dy y q) (dy y r) := by
  have hh := pair_dyads_rank ha hr
  refine ⟨fun h0 => by rw [h0,rank_zero] at hh;contradiction,fun hz => ?_⟩
  obtain ⟨d,hd⟩ := mem_span_singleton.mp hz
  have ht := diagonal_rank ha hr (e := 0) (d := d) (by
    intro h0
    exact dy_ne ha.ne hr.1 (by rw [← hd,h0,zero_smul]))
  rw [hd,zero_smul,add_zero,dy_rank ha.ne hr.1] at ht
  contradiction

omit [Fintype I] in
theorem diagonal_dyad (ha : Apart F₃ x y) (hr : Apart F₃ r q)
    (hx : X ∈ F₃ ∙ (dy x r + dy y q) ⊔ F₃ ∙ dy y r) (hrx : X.rank = 1) :
    F₃ ∙ X = F₃ ∙ dy y r := by
  have hh := diagonal_apart ha hr
  obtain ⟨d,e,rfl⟩ := hh.expand hh.dim (mem_sup_left (mem_span_singleton_self _))
    (mem_sup_right (mem_span_singleton_self _)) hx
  by_cases hd : d = 0
  · rw [hd,zero_smul,zero_add] at hrx ⊢
    have he : e ≠ 0 := by intro h0;rw [h0,zero_smul,rank_zero] at hrx;contradiction
    exact span_singleton_smul_eq (isUnit_iff_ne_zero.mpr he) _
  rw [diagonal_rank ha hr hd] at hrx;contradiction

open Ray

include h

theorem apart_leg : 11 ≤ (s \ (leg a x r p)).ncard := by
  have hh := diagonal_apart h.apart h.swap.first
  have hr : r ∈ F₃ ∙ r ⊔ F₃ ∙ q := mem_sup_left (mem_span_singleton_self _)
  have hq : q ∈ F₃ ∙ r ⊔ F₃ ∙ q := mem_sup_right (mem_span_singleton_self _)
  apply nonsecant11 h.caps h.formula h.count h.plane h.swap.first.dim _ hh.dim
  · intro X hX hrx Y hY hry
    rw [diagonal_dyad h.apart h.swap.first hX hrx,← diagonal_dyad h.apart h.swap.first hY hry]
    exact mem_span_singleton_self _
  · rw [← hh.seen_union hh.dim (mem_sup_left (mem_span_singleton_self _))
        (mem_sup_right (mem_span_singleton_self _))]
    intro i hi
    have hg : i ∈ seen a (dy x r) ∨ i ∈ active a (sectionAt S y) := by
      rw [h.swap.outer_active]
      rcases hi with hi|hi
      · simp only [seen,Set.mem_ofPred_eq,Matrix.mul_add,trace_add] at *
        grind
      exact Or.inr (Or.inl hi)
    exact ⟨h.outer.ge (hg.imp_left fun ht => h.outer_active.ge (Or.inl ht)),fun ht =>
      hg.elim ht.2 (h.leg_off ht)⟩
  exact sup_le ((span_singleton_le_iff_mem _ _).mpr ⟨h.block (add_mem h.one h.other),
    add_mem (dy_rows hr _) (dy_rows hq _)⟩)
    ((span_singleton_le_iff_mem _ _).mpr ⟨h.block h.two,dy_rows hr _⟩)

theorem leg_bound_card : (leg a x r p).ncard + 11 ≤ s.ncard := by
  have := h.apart_leg
  have := Set.ncard_sdiff_add_ncard_of_subset h.leg_sub
  omega

theorem side_count :
    (axial a x y r).ncard + (leg a x r p).ncard + (active a (sectionAt S y)).ncard = s.ncard := by
  have he : Disjoint (axial a x y r) (leg a x r p) := Set.disjoint_left.mpr
    (fun _ hi hj => Set.disjoint_left.mp h.leg_belt hj hi.1)
  rw [← Set.ncard_union_eq he,← h.leg_cover]
  exact Set.ncard_sdiff_add_ncard_of_subset (h.outer.ge.trans' Set.subset_union_right)

theorem narrow_side (hn : s.ncard = 13) : (axial a x y r).ncard + (leg a x r p).ncard ≤ 5 := by
  have := h.formula.panel_pencil_cols h.count (finrank_span_singleton h.apart.ne)
    (S := sectionAt S y) inf_le_right h.swap.side_dim.ge (.refl _)
  have := h.side_count
  omega

theorem wide_side (hn : s.ncard = 14) : (axial a x y r).ncard + (leg a x r p).ncard ≤ 4 := by
  obtain ⟨_,hu⟩ := h.stages.resolve_left (by omega)
  have := (hu.pencil10 h.formula (finrank_span_singleton h.apart.ne)
    (S := sectionAt S y) inf_le_right h.swap.side_dim.ge rfl).1
  have := h.side_count
  omega

theorem leg_counts : (belt a x y r).ncard + (leg a x r p).ncard + (leg a y r q).ncard = s.ncard := by
  have he := Set.ncard_sdiff_add_ncard_of_subset h.belt_sub
  rw [h.legs,Set.ncard_union_eq h.leg_diff] at he
  omega

theorem wide_sum (hn : s.ncard = 14) : width b (leg a x r p) + width b (leg a y r q) ≤ 3 := by
  obtain ⟨_,hu⟩ := h.stages.resolve_left (by omega)
  have he := hu.pencil10 (S := turn (center x y r)) h.formula.flip (finrank_span_singleton h.first.1)
    (by rw [← turn_rows];exact flip_subset (row_mem (x := x) (y := y)))
    (by rw [turn_dim,h.mid_dim]) rfl
  rw [flip_active,flip_width,flip_width,h.central_active] at he
  change 10 ≤ (belt a x y r).ncard ∧ ((belt a x y r).ncard = 10 → width b (belt a x y r) = 6 ∧ width c (belt a x y r) = 7) at he
  have := h.leg_counts
  have := h.leg_sum.2
  have := h.swap.leg_sum.2
  have := h.equality.2.1
  omega

omit h [Fintype I] in
theorem seen_sub (hX : X ∈ center x y r) : seen a X ⊆ belt a x y r := by
  have hh := seen_active a hX
  intro i hi
  by_contra hn
  obtain ⟨Y,hY,hi'⟩ := hh hi
  have hk : center x y r ≤ (pairing (a i)).ker :=
    sup_le ((span_singleton_le_iff_mem _ _).mpr (not_ne_iff.mp (fun h => hn (Or.inl h))))
      ((span_singleton_le_iff_mem _ _).mpr (not_ne_iff.mp (fun h => hn (Or.inr h))))
  exact hi' (hk hY)

structure Piece (b c : I → M F₃) (r : V F₃) (d t : Set I) : Prop where
  sub : t ⊆ d
  size : width c t + readWidth b (tangent r) t = t.ncard
  left : width c d = width c t + width c (d \ t)
  right : readWidth b (tangent r) d = readWidth b (tangent r) t + readWidth b (tangent r) (d \ t)

theorem piece (hX : X ∈ center x y r) (hY : Y ∈ center x y r)
    (ht : (belt a x y r) \ seen a Y ⊆ seen a X) :
    Piece b c r (belt a x y r) ((belt a x y r) \ seen a Y) := by
  have hh := h.formula.flip.split_count (rows_sends (row_mem (x := x) (y := y) (r := r)))
    ((flip_active a _).trans h.central_active)
    ((flip_active a _).trans (active_ray a Y))
    (flip_subset ((span_singleton_le_iff_mem _ _).mpr hY))
    (by rw [flip_width,← turn_rows,← turn_perp,turn_read];exact h.equality.1)
    (turn_mem.mpr (by rw [transpose_transpose];exact hX) : Xᵀ ∈ turn (center x y r))
    (by rw [seen_transpose];exact ht)
  simp only [flip_width,← turn_rows,← turn_perp,turn_read] at hh
  refine ⟨Set.sdiff_subset,hh.1,?_,?_⟩
  · rw [Set.sdiff_sdiff_cancel_left (seen_sub hY)]
    exact hh.2.2.1
  rw [Set.sdiff_sdiff_cancel_left (seen_sub hY)]
  exact hh.2.2.2

omit h [Fintype I] in
theorem mem_left : (dy x r) ∈ center x y r := mem_sup_left (mem_span_singleton_self _)

omit h [Fintype I] in
theorem mem_right : (dy y r) ∈ center x y r := mem_sup_right (mem_span_singleton_self _)

theorem piece_x : Piece b c r (belt a x y r) (axial a x y r) :=
  h.piece mem_left mem_right ((axial_seen a x y r).le.trans Set.sdiff_subset)

theorem piece_z : Piece b c r (belt a x y r) (mixed a x y r) :=
  h.piece mem_left (by rw [dy,sub_vecMulVec];exact sub_mem mem_left mem_right)
    (fun _ hi => (mixed_mem.mp hi).1)

theorem piece_y : Piece b c r (belt a x y r) (axial a y x r) := by
  rw [← belt_swap]
  exact h.swap.piece_x

theorem piece_w : Piece b c r (belt a x y r) (mixed a x (-y) r) := by
  simpa only [belt_neg] using h.negate.piece_z

theorem normal_of_zero (hX : Z * (dy x r) = 0) (hY : Z * (dy y r) = 0) : Z ∈ (perp (byCols P)) := by
  have h₁ (u : V F₃) (hu : Z * dy u r = 0) : Z *ᵥ u = 0 := by
    rw [dy,mul_vecMulVec] at hu
    exact by_contra fun hn => dy_ne hn h.first.1 hu
  rw [perp_cols]
  intro i v hv
  obtain ⟨d,e,rfl⟩ := h.apart.expand h.plane h.left h.right hv
  rw [dotProduct_add,dotProduct_smul,dotProduct_smul,show Z i ⬝ᵥ x = 0 from
    congrFun (h₁ _ hX) i,show Z i ⬝ᵥ y = 0 from congrFun (h₁ _ hY) i,smul_zero,smul_zero,add_zero]

theorem omitted (hY : Y ∈ center x y r) (ht : ∀ i ∈ t, i ∉ seen a Y)
    (hz : Z ∈ perp (hull c ((belt a x y r) \ t))) : Z * Y = 0 :=
  h.formula.cycle.cycle.product_disjoint (s := ((belt a x y r) \ t)ᶜ)
    (fun _ hi he => hi (mem_perp_hull.mp hz _ he))
    (fun _ hi => not_not.mpr ⟨seen_sub hY hi,fun he => ht _ he hi⟩)

theorem cross_read (hY : Y ∈ center x y r)
    (hz : Z ∈ perp (hull c ((belt a x y r) \ t))) : Z * Y ∈ hull b t := by
  have hv := h.formula.cycle.cycle.inter_product (X := Z) (.refl _) (seen_sub (a := a) hY)
  refine hull_mono _ ?_ hv
  exact fun _ hi => by_contra fun ht => hi.1 (mem_perp_hull.mp hz _ ⟨hi.2,ht⟩)

theorem local_belt (ht : t ⊆ (belt a x y r)) : localDim c P s t = localDim c P (belt a x y r) t := by
  have he := read_union c (perp (byCols P)) ((belt a x y r) \ t) (s \ (belt a x y r))
  rw [show ((belt a x y r) \ t) ∪ (s \ (belt a x y r)) = s \ t from by have := h.belt_sub;grind] at he
  have hh := local_sum c P ht
  have hg := local_sum c P (ht.trans h.belt_sub)
  have hv := h.belt_sep
  have hk : localTests c P s t ≤ localTests c P (belt a x y r) t :=
    inf_le_inf le_rfl (perp_anti (hull_mono c (Set.sdiff_subset_sdiff_left h.belt_sub)))
  have := read_subspace c t hk
  unfold Separated extras localDim at *
  omega

theorem piece_cost (hp : Piece b c r (belt a x y r) t) (ht : t ⊆ seen a (dy x r))
    (hk : ∀ Z ∈ perp (hull c ((belt a x y r) \ t)), Z * (dy x r) = 0 → Z * (dy y r) = 0) :
    width b t + localDim c P s t = t.ncard := by
  have he := h.toFour.cost_local (hp.sub.trans h.belt_sub) h.one ht
  rw [h.local_belt hp.sub] at he ⊢
  let U := perp (hull c ((belt a x y r) \ t))
  let f := LinearMap.mulRight F₃ (dy x r)
  have hh : U.map f ≤ hull b t ⊓ byRows (F₃ ∙ r) := by
    rintro _ ⟨Z,hz,rfl⟩
    refine ⟨h.cross_read mem_left hz,?_⟩
    change Z * dy x r ∈ _
    rw [dy,mul_vecMulVec]
    exact dy_rows (mem_span_singleton_self _) _
  have hg : U ⊓ f.ker ≤ (perp (byCols P)) ⊓ U :=
    fun Z hZ => ⟨h.normal_of_zero hZ.2 (hk _ hZ.1 hZ.2),hZ.1⟩
  have h₁ := finrank_mono hh
  have h₂ := finrank_mono hg
  have h₃ := dim_map f U
  have h₄ := read_sum c (perp (byCols P)) ((belt a x y r) \ t)
  have h₅ := dim_perp_hull c ((belt a x y r) \ t)
  have h₆ := perp_dim (byCols P)
  rw [cols_dim,h.plane] at h₆
  have := local_sum c P hp.sub
  have := hp.left
  have := hp.size
  have := Panel.read_extra b (byRows (F₃ ∙ r)) t
  have := h.c_rank
  unfold U at *
  unfold tangent extras at *
  omega

theorem price_x : width b (axial a x y r) + localDim c P s (axial a x y r) = (axial a x y r).ncard :=
  h.piece_cost h.piece_x ((axial_seen a x y r).le.trans Set.sdiff_subset)
    (fun _ hz _ => h.omitted mem_right (fun _ hi => hi.2) hz)

theorem price_z : width b (mixed a x y r) + localDim c P s (mixed a x y r) = (mixed a x y r).ncard := by
  apply h.piece_cost h.piece_z (fun _ hi => (mixed_mem.mp hi).1)
  intro Z hz he
  have hh := h.omitted (show dy (x-y) r ∈ center x y r from
    by rw [dy,sub_vecMulVec];exact sub_mem mem_left mem_right) (fun _ hi => hi.2) hz
  rw [dy,sub_vecMulVec,Matrix.mul_sub,sub_eq_zero] at hh
  exact hh.symm.trans he

theorem bal_x : Balanced a c P S s (axial a x y r) :=
  h.toFour.balanced (h.piece_x.sub.trans h.belt_sub) h.one
    ((axial_seen a x y r).le.trans Set.sdiff_subset) h.price_x

theorem bal_z : Balanced a c P S s (mixed a x y r) :=
  h.toFour.balanced (h.piece_z.sub.trans h.belt_sub) h.one
    (fun _ hi => (mixed_mem.mp hi).1) h.price_z

omit h [Fintype I] in
theorem apart_xy : Disjoint (axial a x y r) (axial a y x r) := by
  rw [axial_seen,axial_seen];exact Set.disjoint_left.mpr fun _ hi hj => hi.2 hj.1

omit h [Fintype I] in
theorem apart_zw : Disjoint ((axial a x y r) ∪ (axial a y x r)) ((mixed a x y r) ∪ (mixed a x (-y) r)) := by
  rw [pair]
  exact Set.disjoint_left.mpr fun _ hi hj => hi.elim (fun h => h.2 hj.2) fun h => h.2 hj.1

theorem local_all (he : localDim c P s (belt a x y r) = localDim c P s (axial a x y r) + localDim c P s (axial a y x r) +
    (localDim c P s (mixed a x y r) + localDim c P s (mixed a x (-y) r))) : Balanced a c P S s s := by
  have hx := h.piece_x.sub.trans h.belt_sub
  have hy := h.piece_y.sub.trans h.belt_sub
  have hz := h.piece_z.sub.trans h.belt_sub
  have hw := h.piece_w.sub.trans h.belt_sub
  have h₁ := local_add c P hx hy apart_xy
  have h₂ := local_add c P hz hw diff
  have h₃ := local_add c P (Set.union_subset hx hy) (Set.union_subset hz hw) apart_zw
  have hg : (axial a x y r) ∪ (axial a y x r) ∪ ((mixed a x y r) ∪ (mixed a x (-y) r)) = (belt a x y r) := cover_belt
  rw [hg] at h₃
  apply h.reduce
  rw [← hg]
  exact Balanced.join (Set.union_subset hx hy) (Set.union_subset hz hw) apart_zw
    (Balanced.join hx hy apart_xy h.bal_x h.swap.bal_x (by omega))
    (Balanced.join hz hw diff h.bal_z h.negate.bal_z (by omega)) (by rw [hg];omega)

theorem separate (he : extras c P (axial a x y r) + extras c P (axial a y x r) +
    (extras c P (mixed a x y r) + extras c P (mixed a x (-y) r)) ≤ extras c P (belt a x y r)) : Balanced a c P S s s := by
  have hh (t d : Set I) := read_union c (perp (byCols P)) t d
  have hv := local_sum c P h.piece_x.sub
  have f (t d e g : Set I) (ht : t ⊆ (belt a x y r)) (hf : (belt a x y r) ⊆ t ∪ d ∪ (e ∪ g)) :
      extras c P (belt a x y r) ≤ localDim c P s t + extras c P d + (extras c P e + extras c P g) := by
    have := read_mono c (perp (byCols P)) (show (belt a x y r) \ t ⊆ d ∪ (e ∪ g) from by grind)
    have := hh d (e ∪ g)
    have := hh e g
    rw [h.local_belt ht]
    have := local_sum c P ht
    unfold extras at *
    omega
  have hg : (belt a x y r) ⊆ (axial a x y r) ∪ (axial a y x r) ∪ ((mixed a x y r) ∪ (mixed a x (-y) r)) := cover_belt.ge
  have := f _ _ _ _ h.piece_x.sub hg
  have := f _ (axial a x y r) (mixed a x y r) (mixed a x (-y) r) h.piece_y.sub (by grind)
  have := f _ (mixed a x (-y) r) (axial a x y r) (axial a y x r) h.piece_z.sub (by grind)
  have := f _ (mixed a x y r) (axial a x y r) (axial a y x r) h.piece_w.sub (by grind)
  have hl (t : Set I) : localDim c P s t ≤ extras c P t := read_subspace c _ inf_le_left
  have := hl (axial a x y r)
  have := hl (axial a y x r)
  have := hl (mixed a x y r)
  have := hl (mixed a x (-y) r)
  have := hh (axial a x y r) (axial a y x r)
  have := hh (mixed a x y r) (mixed a x (-y) r)
  have hg' := hh ((axial a x y r) ∪ (axial a y x r)) ((mixed a x y r) ∪ (mixed a x (-y) r))
  rw [cover_belt] at hg'
  apply h.local_all
  rw [h.belt_sep.part h.belt_sub]
  unfold extras at *
  omega

omit h [Fintype I] in
theorem Piece.disjoint (hp : Piece b c r d t) :
    Disjoint (hull c t) (hull c (d \ t)) := by
  rw [disjoint_iff,← Submodule.finrank_eq_zero]
  have hh := finrank_sup_add_finrank_inf_eq (hull c t) (hull c (d \ t))
  rw [← hull_union_eq,Set.union_sdiff_cancel hp.sub] at hh
  have := hp.left
  unfold width at this
  omega

omit h [Fintype I] in
theorem Piece.drop (hp : Piece b c r d t) (he : e ⊆ d)
    (hx : X ∈ hull c e) (hX : X ∈ hull c (d \ t)) : X ∈ hull c (e \ t) := by
  have hh : e ⊆ t ∪ (e \ t) := by grind
  have hv := hull_mono c hh hx
  rw [hull_union_eq] at hv
  obtain ⟨Y,hy,Z,hz,rfl⟩ := mem_sup.mp hv
  have ht : Y ∈ hull c (d \ t) := by
    simpa using sub_mem hX (hull_mono c (Set.sdiff_subset_sdiff_left he) hz)
  rw [Submodule.disjoint_def.mp hp.disjoint _ hy ht,zero_add]
  exact hz

omit h [Fintype I] in
theorem Piece.away (hp : Piece b c r d t) (he : e ⊆ d) (hd : Disjoint t e) :
    Disjoint (hull c t) (hull c e) :=
  hp.disjoint.mono_right (hull_mono c (show e ⊆ d \ t from fun _ hi => ⟨he hi,Set.disjoint_right.mp hd hi⟩))

theorem clean (hY : X ∈ hull c ((belt a x y r) \ (axial a y x r))) (hZ : X ∈ hull c ((belt a x y r) \ (mixed a x y r)))
    (hW : X ∈ hull c ((belt a x y r) \ (mixed a x (-y) r))) : X ∈ hull c (axial a x y r) := by
  have hh := h.piece_z.drop Set.sdiff_subset hY hZ
  have hv := h.piece_w.drop (Set.sdiff_subset.trans Set.sdiff_subset) hh hW
  have hg : (belt a x y r) ⊆ (axial a x y r) ∪ (axial a y x r) ∪ ((mixed a x y r) ∪ (mixed a x (-y) r)) := cover_belt.ge
  exact hull_mono c (by grind) hv

theorem seen_dy (u v : V F₃) : dy u v ∈ hull c (seen a (dy u r)) := by
  have hh := (h.formula.gives (Set.Subset.refl (seen a (dy u r)))).left_space
  rw [cPart_dy h.first.1] at hh
  exact hh (dy_cols (mem_span_singleton_self _) _)

theorem away_y (v : V F₃) : dy x v ∈ hull c ((belt a x y r) \ (axial a y x r)) := by
  apply hull_mono c _ (h.seen_dy x v)
  exact fun _ hi => ⟨Or.inl hi,fun he => he.2 hi⟩

theorem away_z (v : V F₃) : dy x v - dy y v ∈ hull c ((belt a x y r) \ (mixed a x y r)) := by
  rw [dy,dy,← sub_vecMulVec]
  apply hull_mono c _ (h.seen_dy (x-y) v)
  exact fun _ hi => ⟨seen_sub (show dy (x-y) r ∈ center x y r from
    by rw [dy,sub_vecMulVec];exact sub_mem mem_left mem_right) hi,fun he => he.2 hi⟩

theorem away_w (v : V F₃) : dy x v + dy y v ∈ hull c ((belt a x y r) \ (mixed a x (-y) r)) := by
  simpa only [dy,neg_vecMulVec,sub_neg_eq_add,belt_neg] using h.negate.away_z v

theorem along_x (hv : dy y v ∈ hull c (axial a y x r)) : dy x v ∈ hull c (axial a x y r) := by
  have hh : (axial a y x r) ⊆ (belt a x y r) \ (mixed a x y r) := fun _ hi =>
    ⟨h.piece_y.sub hi,fun he => hi.2 (mixed_mem.mp he).1⟩
  have he : (axial a y x r) ⊆ (belt a x y r) \ (mixed a x (-y) r) := fun _ hi =>
    ⟨h.piece_y.sub hi,fun he => hi.2 (mixed_neg_mem.mp he).1⟩
  exact h.clean (h.away_y v) (by simpa using add_mem (h.away_z v) (hull_mono c hh hv))
    (by simpa using sub_mem (h.away_w v) (hull_mono c he hv))

theorem common : fiber (hull c (axial a x y r)) x = fiber (hull c (axial a y x r)) y :=
  le_antisymm (fun _ hv => h.swap.along_x hv) fun _ hv => h.along_x hv

theorem diagonal_z (hv : dy y v ∈ hull c (mixed a x y r)) :
    dy (x - y) v ∈ hull c (axial a x y r) := by
  have hh : (mixed a x y r) ⊆ (belt a x y r) \ (axial a y x r) := fun _ hi =>
    ⟨h.piece_z.sub hi,fun he => he.2 (mixed_mem.mp hi).1⟩
  have he : (mixed a x y r) ⊆ (belt a x y r) \ (mixed a x (-y) r) := fun _ hi =>
    ⟨h.piece_z.sub hi,Set.disjoint_left.mp diff hi⟩
  rw [dy,sub_vecMulVec]
  refine h.clean (sub_mem (h.away_y v) (hull_mono c hh hv)) (h.away_z v) ?_
  have hw : dy x v ∈ hull c ((belt a x y r) \ (mixed a x (-y) r)) := by
    simpa using sub_mem (h.away_w v) (hull_mono c he hv)
  exact sub_mem hw (hull_mono c he hv)

theorem diagonal_w (hv : dy y v ∈ hull c (mixed a x (-y) r)) :
    dy (x + y) v ∈ hull c (axial a x y r) := by
  have hh := h.negate.diagonal_z (v := v) (by rw [dy,neg_vecMulVec];exact neg_mem hv)
  simpa only [axial,belt_neg,seen_neg,sub_neg_eq_add] using hh

abbrev slot (c : I → M F₃) (x : V F₃) (t : Set I) := finrank F₃ (fiber (hull c t) x)
abbrev coreSize (c : I → M F₃) (P : Lines F₃) (t : Set I) :=
  finrank F₃ (hull c t ⊓ byCols P : Family F₃)

omit h [Fintype I] in
theorem insert_dim {E : Type} [AddCommGroup E] [Module F₃ E] [FiniteDimensional F₃ E]
    {M N : Submodule F₃ E} {L : Lines F₃} {f : V F₃ →ₗ[F₃] E}
    (hm : M ≤ N) (hf : L.map f ≤ N) (hk : ∀ u ∈ L, f u ∈ M → u = 0) :
    finrank F₃ M + finrank F₃ L ≤ finrank F₃ N := by
  have he : L ⊓ f.ker = ⊥ := (Submodule.eq_bot_iff _).mpr fun _ hu =>
    hk _ hu.1 (by rw [LinearMap.mem_ker.mp hu.2];exact zero_mem _)
  have hg : M ⊓ L.map f = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr ?_
    rintro _ ⟨hu,u,hu',rfl⟩
    rw [hk u hu' hu,map_zero]
  have hh := finrank_sup_add_finrank_inf_eq M (L.map f)
  have hi := dim_map f L
  rw [hg,finrank_bot] at hh
  rw [he,finrank_bot] at hi
  have := finrank_mono (sup_le hm hf)
  omega

omit h [Fintype I] in
theorem zero_right (ha : Apart F₃ x y) (hu : dy y u ∈ (byCols (F₃ ∙ x))) : u = 0 := by
  have he : dy y u = 0 := by
    have hh := dy_cols (mem_span_singleton_self y) u
    ext i j
    exact congrFun (ha.both (hu j) (hh j)) i
  exact by_contra fun hn => dy_ne ha.ne hn he

theorem slot_sum (t : Set I) : slot c x t + slot c y t ≤ coreSize c P t := by
  rw [slot,← fiber_dim _ h.apart.1]
  apply insert_dim (f := fan y)
  · exact fun _ hh => ⟨hh.1,mem_cols.mpr (fun j => ((span_singleton_le_iff_mem _ _).mpr h.left) (hh.2 j))⟩
  · rintro _ ⟨u,hu,rfl⟩
    exact ⟨hu,dy_cols h.right _⟩
  exact fun _ _ he => zero_right h.apart he.2

theorem k_eq : (slot c x (axial a x y r)) = (slot c y (axial a y x r)) := by rw [slot,h.common]

theorem axis_projection : (slot c x (axial a x y r)) + (slot c y (mixed a x y r)) + (slot c y (mixed a x (-y) r)) ≤ coreSize c P (axial a x y r) := by
  let L := fiber (hull c (mixed a x y r)) y
  let T := sectionAt (hull c (axial a x y r)) x
  let U := T ⊔ L.map (fan (x-y))
  have hm : U ≤ hull c (axial a x y r) ⊓ (byCols P) := by
    refine sup_le ?_ ?_
    · exact fun _ hh => ⟨hh.1,mem_cols.mpr (fun j => ((span_singleton_le_iff_mem _ _).mpr h.left) (hh.2 j))⟩
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨h.diagonal_z hu,dy_cols (sub_mem h.left h.right) _⟩
  have hh : (slot c x (axial a x y r)) + (slot c y (mixed a x y r)) ≤ finrank F₃ U := by
    rw [slot,← fiber_dim _ h.apart.1]
    apply insert_dim (f := fan (x-y)) le_sup_left le_sup_right
    intro u _ hu
    change dy (x-y) u ∈ T at hu
    rw [dy,sub_vecMulVec] at hu
    apply zero_right h.apart
    simpa using sub_mem (dy_cols (mem_span_singleton_self x) u) hu.2
  refine (Nat.add_le_add_right hh _).trans (insert_dim (f := fan (x+y)) hm ?_ ?_)
  · rintro _ ⟨u,hu,rfl⟩
    exact ⟨h.diagonal_w hu,dy_cols (add_mem h.left h.right) _⟩
  intro u hu hi
  obtain ⟨X,hx,_,⟨v,hv,rfl⟩,he⟩ := mem_sup.mp hi
  change X + dy (x-y) v = dy (x+y) u at he
  rw [dy,dy,add_vecMulVec,sub_vecMulVec] at he
  have ht : u + v = 0 := by
    apply zero_right h.apart
    rw [dy,vecMulVec_add,show vecMulVec y u + vecMulVec y v =
      X + dy x v - dy x u from by
        unfold dy
        rw [show X = _ from eq_sub_of_add_eq he]
        abel]
    exact sub_mem (add_mem hx.2 (dy_cols (mem_span_singleton_self _) _))
      (dy_cols (mem_span_singleton_self _) _)
  have hv' : dy y u ∈ hull c (mixed a x y r) := by
    rw [eq_neg_of_add_eq_zero_left ht,dy,vecMulVec_neg]
    exact neg_mem hv
  have he := Submodule.disjoint_def.mp (h.piece_z.away h.piece_w.sub diff) _ hv' hu
  exact by_contra fun hn => dy_ne h.apart.ne hn he

omit h [Fintype I] in
theorem Piece.add (hp : Piece b c r d t) (he : e ⊆ d) (hd : Disjoint t e) :
    width c (t ∪ e) = width c t + width c e := by
  have hh := finrank_sup_add_finrank_inf_eq (hull c t) (hull c e)
  rw [(hp.away he hd).eq_bot,finrank_bot,add_zero,← hull_union_eq] at hh
  exact hh

omit h [Fintype I] in
theorem deep : Disjoint (axial a x y r) ((axial a y x r) ∪ ((mixed a x y r) ∪ (mixed a x (-y) r))) := by
  rw [Set.disjoint_union_right]
  exact ⟨apart_xy,apart_zw.mono_left Set.subset_union_left⟩

theorem c_all :
    width c (axial a x y r) + width c (axial a y x r) + (width c (mixed a x y r) + width c (mixed a x (-y) r)) = width c (belt a x y r) := by
  have hh := h.piece_x.add (Set.union_subset h.piece_y.sub
    (Set.union_subset h.piece_z.sub h.piece_w.sub)) deep
  rw [← Set.union_assoc,cover_belt,h.piece_y.add (Set.union_subset h.piece_z.sub h.piece_w.sub)
    (apart_zw.mono_left Set.subset_union_right),h.piece_z.add h.piece_w.sub diff] at hh
  omega

theorem second_projection : (slot c x (axial a x y r)) + (slot c x (mixed a x y r)) + (slot c x (mixed a x (-y) r)) ≤ coreSize c P (axial a y x r) := by
  have hh := h.swap.axis_projection
  rwa [mixed_swap,mixed_neg_swap,← h.k_eq] at hh

theorem criterion (hk : 3 ≤ (slot c x (axial a x y r)) + (slot c x (mixed a x y r)) + (slot c x (mixed a x (-y) r)) + (slot c y (mixed a x y r)) + (slot c y (mixed a x (-y) r))) :
    Balanced a c P S s s := by
  have hv (t) : extras c P t + coreSize c P t = width c t :=
    Panel.read_extra c (byCols P) t
  have := hv (axial a x y r)
  have := hv (axial a y x r)
  have := hv (mixed a x y r)
  have := hv (mixed a x (-y) r)
  have := h.axis_projection
  have := h.second_projection
  have := h.slot_sum (mixed a x y r)
  have := h.slot_sum (mixed a x (-y) r)
  have := h.c_rank
  have := h.c_all
  apply h.separate
  omega

abbrev localSpace (b : I → M F₃) (s : Set I) (r : V F₃) (t : Set I) :=
  tangent r ⊓ perp (hull b (s \ t))

abbrev lineSpace (b : I → M F₃) (s : Set I) (r p : V F₃) (t : Set I) :=
  localSpace b s r t ⊓ tangent p

abbrev load (b : I → M F₃) (s : Set I) (r p : V F₃) (t : Set I) :=
  finrank F₃ ((localSpace b s r t).map (High.rowEval p))

abbrev spent (b : I → M F₃) (s : Set I) (r p : V F₃) (t : Set I) :=
  finrank F₃ (lineSpace b s r p t)

omit h [Fintype I] in
theorem tangent_iff : X ∈ tangent r ↔ r ᵥ* X = 0 := by
  refine ⟨?_,rows_perp_of_mul⟩
  rw [tangent,perp_rows]
  intro hx
  ext i
  exact (dotProduct_comm _ _).trans (normal_mem.mp (hx i) _ (mem_span_singleton_self _))

omit h [Fintype I] in
theorem load_sum (b : I → M F₃) (s : Set I) (r p : V F₃) (t : Set I) :
    load b s r p t + spent b s r p t = finrank F₃ (localSpace b s r t) := by
  have he : (High.rowEval p).ker = tangent p := by
    ext X
    exact tangent_iff.symm
  have hh := dim_map (High.rowEval p) (localSpace b s r t)
  rw [he] at hh
  exact hh

theorem unused (hz : Z ∈ perp (hull b s)) : Z = 0 := by
  have hh := dim_perp_hull b s
  rw [h.toFour.full] at hh
  rw [Submodule.finrank_eq_zero.mp (show finrank F₃ (perp (hull b s)) = 0 from by omega)] at hz
  exact hz

omit h [Fintype I] in
theorem space_le (hd : t ⊆ d) : localSpace b s r t ≤ localSpace b s r d :=
  inf_le_inf le_rfl (perp_anti (hull_mono b (Set.sdiff_subset_sdiff_right hd)))

theorem disjoint_space (hd : Disjoint t d) :
    localSpace b s r t ⊓ localSpace b s r d = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun X hX => h.unused (mem_perp_hull.mpr fun i hi => ?_)
  by_cases ht : i ∈ t
  · exact mem_perp_hull.mp hX.2.2 i ⟨hi,Set.disjoint_left.mp hd ht⟩
  exact mem_perp_hull.mp hX.1.2 i ⟨hi,ht⟩

theorem spend (hd : Disjoint t d) :
    spent b s r p t + spent b s r p d ≤ spent b s r p (t ∪ d) := by
  have he : lineSpace b s r p t ⊓ lineSpace b s r p d = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf inf_le_left inf_le_left).trans (h.disjoint_space hd).le)
  have ht : lineSpace b s r p t ⊔ lineSpace b s r p d ≤ lineSpace b s r p (t ∪ d) :=
    sup_le (inf_le_inf (space_le Set.subset_union_left) le_rfl)
      (inf_le_inf (space_le Set.subset_union_right) le_rfl)
  have hh := finrank_sup_add_finrank_inf_eq (lineSpace b s r p t) (lineSpace b s r p d)
  rw [he,finrank_bot,add_zero] at hh
  exact hh.ge.trans (finrank_mono ht)

theorem spend_le : spent b s r p t ≤ 3 := by
  have hh : lineSpace b s r p t ≤ perp (byRows (F₃ ∙ r ⊔ F₃ ∙ p)) := by
    intro X hx
    rw [rows_sup]
    refine mem_perp.mpr fun Y hY => ?_
    obtain ⟨A,hA,B,hB,rfl⟩ := mem_sup.mp hY
    rw [Matrix.mul_add,trace_add,mem_perp.mp hx.1.1 _ hA,mem_perp.mp hx.2 _ hB,zero_add]
  have hg := perp_dim (byRows (F₃ ∙ r ⊔ F₃ ∙ p))
  rw [rows_dim,h.first.dim] at hg
  exact (finrank_mono hh).trans (by omega)

theorem spent_all :
    spent b s r p (axial a x y r) + spent b s r p (axial a y x r) + (spent b s r p (mixed a x y r) + spent b s r p (mixed a x (-y) r)) +
      (spent b s r p (leg a x r p) + spent b s r p (leg a y r q)) ≤ 3 := by
  have hh := h.spend (apart_zw (a := a) (x := x) (y := y) (r := r))
  rw [cover_belt] at hh
  refine (add_le_add (le_trans (add_le_add (h.spend apart_xy) (h.spend diff)) hh)
    (h.spend h.leg_diff)).trans ?_
  rw [← h.legs]
  exact (h.spend (Set.disjoint_left.mpr fun _ hi hj => hj.2 hi)).trans h.spend_le

theorem full_six : readWidth b (tangent r) s = 6 := by
  have hh := Panel.read_extra b (byRows (F₃ ∙ r)) s
  rw [h.toFour.full,inf_eq_right.mpr (h.row.trans (hull_mono b h.belt_sub)),
    rows_dim,finrank_span_singleton h.first.1] at hh
  unfold tangent
  omega

theorem space_rank (t : Set I) :
    finrank F₃ (localSpace b s r t) + readWidth b (tangent r) (s \ t) = 6 := by
  have hh := perp_dim (byRows (F₃ ∙ r))
  rw [rows_dim,finrank_span_singleton h.first.1] at hh
  have he := read_sum b (tangent r) (s \ t)
  unfold localSpace tangent at *
  omega

theorem space_limit (ht : t ⊆ s) : finrank F₃ (localSpace b s r t) ≤ readWidth b (tangent r) t := by
  have he := read_union b (tangent r) t (s \ t)
  rw [Set.union_sdiff_cancel ht,h.full_six] at he
  have := h.space_rank t
  omega

theorem leg_rank : finrank F₃ (localSpace b s r (leg a x r p)) = width b (leg a x r p) := by
  apply le_antisymm ((h.space_limit h.leg_sub).trans
    ((read_subspace _ _ le_top).trans (read_top _ _).le))
  have hh := h.space_rank (leg a x r p)
  rw [h.except] at hh
  have := read_union b (tangent r) (belt a x y r) (leg a y r q)
  have := (read_subspace b (leg a y r q) (le_top : (tangent r) ≤ ⊤)).trans (read_top _ _).le
  have := h.b_rank
  have := h.equality.2.1
  omega

theorem piece_rank (hp : Piece b c r (belt a x y r) t) :
    finrank F₃ (localSpace b s r t) = readWidth b (tangent r) t := by
  apply le_antisymm (h.space_limit (hp.sub.trans h.belt_sub))
  have hh := h.space_rank t
  rw [show s \ t = ((belt a x y r) \ t) ∪ ((leg a x r p) ∪ (leg a y r q)) from by
    rw [← h.legs];have := h.belt_sub;have := hp.sub;grind] at hh
  have := read_union b (tangent r) ((belt a x y r) \ t) ((leg a x r p) ∪ (leg a y r q))
  have := read_union b (tangent r) (leg a x r p) (leg a y r q)
  have := (read_subspace b (leg a x r p) (le_top : (tangent r) ≤ ⊤)).trans (read_top _ _).le
  have := (read_subspace b (leg a y r q) (le_top : (tangent r) ≤ ⊤)).trans (read_top _ _).le
  have := hp.right
  have := h.b_rank
  have := h.equality.2.1
  omega

omit h in
theorem m_all : (axial a x y r).ncard + (axial a y x r).ncard + ((mixed a x y r).ncard + (mixed a x (-y) r).ncard) = (belt a x y r).ncard := by
  rw [← Set.ncard_union_eq apart_xy,← Set.ncard_union_eq diff,← Set.ncard_union_eq apart_zw,
    cover_belt]

theorem reads_all :
    readWidth b (tangent r) (axial a x y r) + readWidth b (tangent r) (axial a y x r) + (readWidth b (tangent r) (mixed a x y r) + readWidth b (tangent r) (mixed a x (-y) r)) + (width b (leg a x r p) + width b (leg a y r q)) = 6 := by
  have := h.piece_x.size
  have := h.piece_y.size
  have := h.piece_z.size
  have := h.piece_w.size
  have := h.c_all
  have := m_all (a := a) (x := x) (y := y) (r := r)
  have := h.equality.1
  have := h.equality.2.1
  have := h.b_rank
  omega

theorem load_read (hp : Piece b c r (belt a x y r) t) : load b s r p t + spent b s r p t = readWidth b (tangent r) t :=
  (load_sum _ _ _ _ _).trans (h.piece_rank hp)

theorem load_all : 3 ≤ load b s r p (axial a x y r) + load b s r p (axial a y x r) + (load b s r p (mixed a x y r) + load b s r p (mixed a x (-y) r)) + (load b s r p (leg a x r p) + load b s r p (leg a y r q)) := by
  have := h.load_read h.piece_x
  have := h.load_read h.piece_y
  have := h.load_read h.piece_z
  have := h.load_read h.piece_w
  have := (load_sum _ _ _ p _).trans h.leg_rank
  have := (load_sum _ _ _ p _).trans h.swap.leg_rank
  have := h.reads_all
  have := h.spent_all
  omega

theorem supported (hZ : Z ∈ localSpace b s r t) : dy x p * Z ∈ hull c t := by
  apply hull_mono c _ (h.formula.inter_product (X := dy x p) (Y := Z) (.refl _) (.refl _))
  exact fun _ hi => by_contra fun ht =>
    hi.2 (mem_perp_hull.mp hZ.2 _ ⟨h.scope.le ⟨_,h.side,hi.1⟩,ht⟩)

theorem load_le (t : Set I) : load b s r p t ≤ slot c x t := by
  apply finrank_mono
  rintro _ ⟨Z,hZ,rfl⟩
  have hh := h.supported hZ
  rw [dy,vecMulVec_mul] at hh
  exact hh

theorem load_zero (ht : ∀ i ∈ t, i ∉ active a (sectionAt S x)) : load b s r p t = 0 := by
  apply Submodule.finrank_eq_zero.mpr
  refine (Submodule.eq_bot_iff _).mpr ?_
  rintro _ ⟨Z,hZ,rfl⟩
  have he := h.formula.product_disjoint (X := dy x p) (Y := Z) (s := s \ t)
    (fun i hi => ⟨h.scope.le ⟨_,h.side,hi⟩,fun hi' => ht i hi' (h.outer_active.ge (Or.inr hi))⟩)
    (fun i hi he => hi (mem_perp_hull.mp hZ.2 i he))
  rw [dy,vecMulVec_mul] at he
  exact by_contra fun hn => dy_ne h.apart.1 hn he

theorem axis_off (hi : i ∈ (axial a y x r)) : i ∉ active a (sectionAt S x) := by
  have hv := (axial_seen a y x r).le hi
  exact fun hz => h.lone hz hv.2 (h.swap.outer_active.ge (Or.inl hv.1))

theorem load_side : 3 ≤ load b s r p (axial a x y r) + load b s r p (mixed a x y r) + load b s r p (mixed a x (-y) r) + load b s r p (leg a x r p) := by
  have hh := h.load_all
  rw [h.load_zero (fun _ hi => h.axis_off hi),h.load_zero (fun _ hi => h.swap.leg_off hi)] at hh
  omega

theorem supply : 3 ≤ width b (leg a x r p) + min (slot c x (axial a x y r)) (readWidth b (tangent r) (axial a x y r)) + ((slot c x (mixed a x y r)) + (slot c x (mixed a x (-y) r))) := by
  have := h.load_side
  have := h.load_le (axial a x y r)
  have := h.load_le (mixed a x y r)
  have := h.load_le (mixed a x (-y) r)
  have := h.load_read h.piece_x
  have := (load_sum _ _ _ p _).trans h.leg_rank
  omega

theorem supply' : 3 ≤ width b (leg a y r q) + min (slot c x (axial a x y r)) (readWidth b (tangent r) (axial a y x r)) + ((slot c y (mixed a x y r)) + (slot c y (mixed a x (-y) r))) := by
  have hh := h.swap.supply
  rwa [mixed_swap,mixed_neg_swap,← h.k_eq] at hh

omit h [Fintype I] in
theorem core_le (c : I → M F₃) (P : Lines F₃) (t : Set I) : coreSize c P t ≤ width c t :=
  finrank_mono inf_le_left

theorem slot_x : (slot c x (axial a x y r)) + (slot c y (mixed a x y r)) + (slot c y (mixed a x (-y) r)) ≤ width c (axial a x y r) := h.axis_projection.trans (core_le _ _ _)

theorem slot_y : (slot c x (axial a x y r)) + (slot c x (mixed a x y r)) + (slot c x (mixed a x (-y) r)) ≤ width c (axial a y x r) := h.second_projection.trans (core_le _ _ _)

theorem balanced (hn : s.ncard = 14) : Balanced a c P S s s := by
  have := h.slot_x
  have := h.slot_y
  have := h.supply
  have := h.supply'
  have := h.piece_x.size
  have := h.piece_y.size
  have := h.wide_sum hn
  have := h.wide_side hn
  have := h.swap.wide_side hn
  have := h.leg_sum.2
  have := h.swap.leg_sum.2
  exact h.criterion (by omega)

end Central

section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z D E F : M F₃}
    {S T H G : Family F₃} {P Q L R : Lines F₃} {p q r x y z u v w : V F₃}
    {s t d e f : Set I} {i j k l : I}

/-- Four independent tests with support fourteen force two distinct triple
cells. The eight remaining short labels lie in the true block. -/
theorem two_marks (hc : CqCaps I) (hn : Fintype.card I ≤ 22) (h : Formula a b c)
    (hp : finrank F₃ P = 2) (hl : S ≤ byCols P) (hd : finrank F₃ S = 4)
    (hs : active a S = s) (ht : s.ncard = 14) :
    ∃ i ∈ s, ∃ j ∈ s, j ∉ cell a S i ∧
      (cell a S i).ncard = 3 ∧ (cell a S j).ncard = 3 ∧
      hull c ((s \ cell a S i) \ cell a S j) ≤ byCols P := by
  have hh := Four.fourteen hc hn h hp hl hd hs ht
  apply hh.marks
  rcases hh.cases with ⟨_,_,_,_,_,he⟩|⟨_,_,_,_,_,he⟩
  · exact he.balanced ht
  exact he.balanced

end

namespace Central

variable {I : Type} [Fintype I] {a b c : I → M F₃} {s : Set I} {P : Lines F₃}
    {S : Family F₃} {x y r p q : V F₃} (h : Central a b c s P S x y r p q) {i j k l o : I}
    {X Y Z D E : M F₃} {z u v w : V F₃} {t d e f g : Set I} {L R Q : Lines F₃}
    {T U : Family F₃}

open Ray

section

variable (hn : s.ncard = 13)
include h hn

theorem one_extra : extras c P s = 1 := by
  have := h.toFour.tight
  have := h.toFour.excess
  omega

theorem no_separation (ht : t ⊆ s) (hb : Balanced a c P S s t) :
    localDim c P s t = 0 := by
  by_contra he
  have hh := local_sum c P ht
  rw [h.one_extra hn] at hh
  have hd : extras c P (s \ t) = 0 := by omega
  have hz : localDim c P s (s \ t) = 0 :=
    Nat.eq_zero_of_le_zero ((read_subspace _ _ inf_le_left).trans hd.le)
  have hg : Balanced a c P S s (s \ t) := by
    intro i
    have := local_pair c P (Set.sdiff_subset : s \ t ⊆ s) (cell a S i)
    omega
  have ha := Balanced.join ht Set.sdiff_subset
    (Set.disjoint_left.mpr fun _ hi hj => hj.2 hi) hb hg (by
      rw [Set.union_sdiff_cancel ht,Four.total,h.one_extra hn];omega)
  rw [Set.union_sdiff_cancel ht] at ha
  exact h.toFour.thirteen_no_split ha hn

theorem leg_free : extras c P (leg a x r p) = 0 := by
  rw [← h.leg_sep.part h.leg_sub]
  exact h.no_separation hn h.leg_sub h.leg_balanced

theorem belt_one : extras c P (belt a x y r) = 1 := by
  have hh := local_sum c P (Set.sdiff_subset : s \ (belt a x y r) ⊆ s)
  rw [Set.sdiff_sdiff_cancel_left h.belt_sub,h.one_extra hn,← h.leg_sum.1,
    h.leg_free hn,h.swap.leg_free hn] at hh
  omega

theorem belt_width : width c (belt a x y r) = 7 := by rw [← h.c_rank,h.belt_one hn]

theorem leg_width : width b (leg a x r p) = (leg a x r p).ncard := by rw [← h.leg_sum.2,h.leg_free hn,add_zero]

theorem leg_two : (leg a x r p).ncard ≤ 2 := by have := h.leg_bound_card; omega

theorem free_x : width b (axial a x y r) = (axial a x y r).ncard := by
  rw [← h.price_x,h.no_separation hn (h.piece_x.sub.trans h.belt_sub) h.bal_x,add_zero]

theorem free_z : width b (mixed a x y r) = (mixed a x y r).ncard := by
  rw [← h.price_z,h.no_separation hn (h.piece_z.sub.trans h.belt_sub) h.bal_z,add_zero]

theorem free_w : width b (mixed a x (-y) r) = (mixed a x (-y) r).ncard := h.negate.free_z hn

theorem quota : (slot c x (axial a x y r)) + (slot c x (mixed a x y r)) + (slot c x (mixed a x (-y) r)) + (slot c y (mixed a x y r)) + (slot c y (mixed a x (-y) r)) ≤ 2 :=
  Nat.le_of_not_gt (fun hg => h.toFour.thirteen_no_split (h.criterion hg) hn)

omit h hn [Fintype I] in
theorem zero_pair (ht : extras c P t = 0) (hd : extras c P d = 0) :
    extras c P (t ∪ d) = 0 := by
  have := read_union c (perp (byCols P)) t d
  unfold extras at *
  omega

omit hn in
theorem suppress (ht : width b t = t.ncard) (hd : extras c P d = 0)
    (hx : X ∈ (byCols P)) (hs : seen a X = d ∪ t) : extras c P t = 0 := by
  apply (read_zero _ _ _).mpr
  rintro i hi ⟨Z,hZ,hz⟩
  have he : seen c Z ∩ seen a X ⊆ t := by
    rw [hs]
    exact fun j hj => hj.2.resolve_left fun hh => (read_zero _ _ _).mp hd hh ⟨_,hZ,hj.1⟩
  have := h.formula.cycle.cycle.inter_relation he
    (i := i) ⟨hz,hs.ge (Or.inr hi)⟩ (perp_cols_mul hZ hx)
  omega

omit h hn [Fintype I] in
theorem off_w :
    seen a (dy (x + y) r) = (axial a x y r) ∪ (axial a y x r) ∪ (mixed a x y r) := by
  have hh : seen a (dy (x+y) r) ⊆ (belt a x y r) := by
    apply seen_sub
    rw [dy,add_vecMulVec]
    exact add_mem mem_left mem_right
  have hg : (belt a x y r) ⊆ (axial a x y r) ∪ (axial a y x r) ∪ ((mixed a x y r) ∪ (mixed a x (-y) r)) := cover_belt.ge
  have he : Disjoint ((axial a x y r) ∪ (axial a y x r) ∪ (mixed a x y r)) (mixed a x (-y) r) :=
    Set.disjoint_union_left.mpr ⟨apart_zw.mono_right Set.subset_union_right,diff⟩
  have hm : (mixed a x (-y) r) = (belt a x y r) \ seen a (dy (x + y) r) := by
    rw [mixed,sub_neg_eq_add,belt_neg]
  have hl : (axial a x y r) ∪ (axial a y x r) ∪ (mixed a x y r) ⊆ (belt a x y r) := by
    rw [← cover_belt]
    exact Set.union_subset_union_right _ Set.subset_union_left
  rw [Set.disjoint_left] at he
  grind

omit h hn [Fintype I] in
theorem off_z : seen a (dy (x - y) r) = (axial a x y r) ∪ (axial a y x r) ∪ (mixed a x (-y) r) := by
  have he := off_w (a := a) (x := x) (y := -y) (r := r)
  rw [← sub_eq_add_neg,axial,axial,belt_neg,seen_neg,belt_swap a x (-y) r,belt_neg] at he
  rw [axial,axial,belt_swap a x y r]
  exact he

theorem over_x (hz : extras c P (mixed a x y r) = 0) (hw : extras c P (mixed a x (-y) r) = 0) :
    extras c P (axial a x y r) = 0 :=
  h.suppress (h.free_x hn) (zero_pair hz hw) (dy_cols h.left r)
    (by rw [Set.union_comm];exact cover_seen.symm)

theorem over_z (hx : extras c P (axial a x y r) = 0) (hy : extras c P (axial a y x r) = 0) :
    extras c P (mixed a x y r) = 0 :=
  h.suppress (h.free_z hn) (zero_pair hx hy) (dy_cols (add_mem h.left h.right) r) off_w

theorem flags_xy : 1 ≤ extras c P (axial a x y r) + extras c P (axial a y x r) := by
  by_contra! hsmall
  have hx : extras c P (axial a x y r) = 0 := by omega
  have hy : extras c P (axial a y x r) = 0 := by omega
  have hz := h.over_z hn hx hy
  have hw := h.suppress (h.free_w hn) (zero_pair hx hy)
    (dy_cols (sub_mem h.left h.right) r) off_z
  have he := zero_pair (zero_pair hx hy) (zero_pair hz hw)
  rw [cover_belt,h.belt_one hn] at he
  contradiction

theorem flags_zw : 1 ≤ extras c P (mixed a x y r) + extras c P (mixed a x (-y) r) := by
  by_contra! hsmall
  have hz : extras c P (mixed a x y r) = 0 := by omega
  have hw : extras c P (mixed a x (-y) r) = 0 := by omega
  have hx := h.over_x hn hz hw
  have hy := h.swap.over_x hn
  rw [mixed_swap,mixed_neg_swap] at hy
  have := hy hz hw
  have := h.flags_xy hn
  omega

theorem flags_xz : 1 ≤ extras c P (axial a x y r) + extras c P (mixed a x y r) := by
  by_contra! hsmall
  have hw := h.suppress (h.free_w hn) (zero_pair (t := (axial a x y r)) (d := (mixed a x y r))
    (c := c) (P := P) (by omega) (by omega)) (dy_cols h.left r)
    (by rw [Set.union_assoc];exact cover_seen.symm)
  have := h.flags_zw hn
  omega

end

section

include h

theorem row_zero (hr : r ᵥ* X = 0) (hp : p ᵥ* X = 0) (hq : q ᵥ* X = 0) : X = 0 := by
  have hh : F₃ ∙ r ⊔ F₃ ∙ p ⊔ F₃ ∙ q = (⊤ : Lines F₃) :=
    Submodule.eq_of_le_of_finrank_eq le_top
      (by rw [dim_extend h.last,h.first.dim,finrank_top,dimV])
  have hg : F₃ ∙ r ⊔ F₃ ∙ p ⊔ F₃ ∙ q ≤ X.vecMulLinear.ker :=
    sup_le (sup_le ((span_singleton_le_iff_mem _ _).mpr hr)
      ((span_singleton_le_iff_mem _ _).mpr hp)) ((span_singleton_le_iff_mem _ _).mpr hq)
  rw [hh] at hg
  ext i j
  have he : Pi.single i 1 ᵥ* X = 0 := hg mem_top
  rw [single_one_vecMul] at he
  exact congrFun he j

theorem pair_rank (t : Set I) : finrank F₃ (localSpace b s r t) ≤
    load b s r p t + load b s r q t := by
  have hh : lineSpace b s r p t ⊓ (High.rowEval q).ker = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr ?_
    exact fun _ hx => h.row_zero (tangent_iff.mp hx.1.1.1) (tangent_iff.mp hx.1.2) hx.2
  have he := dim_map (High.rowEval q) (lineSpace b s r p t)
  rw [hh,finrank_bot,add_zero] at he
  have hv := finrank_mono (map_mono (show lineSpace b s r p t ≤ localSpace b s r t
    from inf_le_left) (f := High.rowEval q))
  have := load_sum b s r p t
  unfold load spent at *
  omega

theorem x_rank : readWidth b (tangent r) (axial a x y r) ≤ (slot c x (axial a x y r)) := by
  have hh := h.pair_rank (axial a x y r)
  rw [h.piece_rank h.piece_x,h.swap.load_zero (fun _ hi => h.swap.axis_off hi),add_zero] at hh
  exact hh.trans (h.load_le _)

theorem z_rank : readWidth b (tangent r) (mixed a x y r) ≤ (slot c x (mixed a x y r)) + (slot c y (mixed a x y r)) := by
  rw [← h.piece_rank h.piece_z]
  exact (h.pair_rank _).trans (add_le_add (h.load_le _) (h.swap.load_le _))

theorem w_rank : readWidth b (tangent r) (mixed a x (-y) r) ≤ (slot c x (mixed a x (-y) r)) + (slot c y (mixed a x (-y) r)) := by
  rw [← h.piece_rank h.piece_w]
  exact (h.pair_rank _).trans (add_le_add (h.load_le _) (h.swap.load_le _))

theorem still (he : readWidth b (tangent r) t = 0) : t.ncard ≤ 3 := by
  apply Residual.row_cap h.formula.cycle h.count
    (finrank_span_singleton h.first.1)
  have hh := Panel.read_extra b (byRows (F₃ ∙ r)) t
  rw [he,zero_add] at hh
  exact (Submodule.eq_of_le_of_finrank_eq inf_le_left hh).ge.trans inf_le_right

theorem two_still (ht : readWidth b (tangent r) t = 0) (hd : readWidth b (tangent r) d = 0) (he : Disjoint t d) :
    t.ncard + d.ncard ≤ 3 := by
  rw [← Set.ncard_union_eq he]
  exact h.still (Nat.eq_zero_of_le_zero (by simpa [ht,hd] using read_union b (tangent r) t d))

end

variable (hn : s.ncard = 13)
include h hn

theorem flags_xw : 1 ≤ extras c P (axial a x y r) + extras c P (mixed a x (-y) r) := by
  simpa only [axial,belt_neg,seen_neg] using h.negate.flags_xz hn

theorem flags_yz : 1 ≤ extras c P (axial a y x r) + extras c P (mixed a x y r) := by
  simpa only [mixed_swap] using h.swap.flags_xz hn

theorem flags_yw : 1 ≤ extras c P (axial a y x r) + extras c P (mixed a x (-y) r) := by
  simpa only [mixed_neg_swap] using h.swap.flags_xw hn

theorem toll : 3 ≤ extras c P (axial a x y r) + extras c P (axial a y x r) + extras c P (mixed a x y r) + extras c P (mixed a x (-y) r) := by
  have := h.flags_xy hn
  have := h.flags_zw hn
  have := h.flags_xz hn
  have := h.flags_xw hn
  have := h.flags_yz hn
  have := h.flags_yw hn
  omega

omit h hn [Fintype I] in
theorem exact_core (c : I → M F₃) (P : Lines F₃) (t : Set I) :
    extras c P t + coreSize c P t = width c t := Panel.read_extra c (byCols P) t

omit hn in
theorem cost_x : (slot c x (axial a x y r)) + (slot c y (mixed a x y r)) + (slot c y (mixed a x (-y) r)) + extras c P (axial a x y r) ≤ width c (axial a x y r) := by
  have := h.axis_projection
  have := exact_core c P (axial a x y r)
  omega

omit hn in
theorem cost_y : (slot c x (axial a x y r)) + (slot c x (mixed a x y r)) + (slot c x (mixed a x (-y) r)) + extras c P (axial a y x r) ≤ width c (axial a y x r) := by
  have := h.second_projection
  have := exact_core c P (axial a y x r)
  omega

omit hn in
theorem cost_z : (slot c x (mixed a x y r)) + (slot c y (mixed a x y r)) + extras c P (mixed a x y r) ≤ width c (mixed a x y r) := by
  have := h.slot_sum (mixed a x y r)
  have := exact_core c P (mixed a x y r)
  omega

omit hn in
theorem cost_w : (slot c x (mixed a x (-y) r)) + (slot c y (mixed a x (-y) r)) + extras c P (mixed a x (-y) r) ≤ width c (mixed a x (-y) r) := by
  have := h.slot_sum (mixed a x (-y) r)
  have := exact_core c P (mixed a x (-y) r)
  omega

theorem widths : width c (axial a x y r) + width c (axial a y x r) + (width c (mixed a x y r) + width c (mixed a x (-y) r)) = 7 := h.c_all.trans (h.belt_width hn)

theorem exact_widths (he : 2 ≤ (slot c x (axial a x y r)) + (slot c x (mixed a x y r)) + (slot c x (mixed a x (-y) r)) + (slot c y (mixed a x y r)) + (slot c y (mixed a x (-y) r))) :
    (slot c x (axial a x y r)) + (slot c y (mixed a x y r)) + (slot c y (mixed a x (-y) r)) + extras c P (axial a x y r) = width c (axial a x y r) ∧ (slot c x (axial a x y r)) + (slot c x (mixed a x y r)) + (slot c x (mixed a x (-y) r)) + extras c P (axial a y x r) = width c (axial a y x r) ∧
    (slot c x (mixed a x y r)) + (slot c y (mixed a x y r)) + extras c P (mixed a x y r) = width c (mixed a x y r) ∧ (slot c x (mixed a x (-y) r)) + (slot c y (mixed a x (-y) r)) + extras c P (mixed a x (-y) r) = width c (mixed a x (-y) r) ∧ extras c P (axial a x y r) + extras c P (axial a y x r) + extras c P (mixed a x y r) + extras c P (mixed a x (-y) r) = 3 := by
  have := h.cost_x
  have := h.cost_y
  have := h.cost_z
  have := h.cost_w
  have := h.toll hn
  have := h.widths hn
  omega

theorem budget : 3 ≤ (leg a x r p).ncard + readWidth b (tangent r) (axial a x y r) + ((slot c x (mixed a x y r)) + (slot c x (mixed a x (-y) r))) ∧ 3 ≤ (leg a x r p).ncard + (slot c x (axial a x y r)) + ((slot c x (mixed a x y r)) + (slot c x (mixed a x (-y) r))) := by
  have := h.supply
  have := h.leg_width hn
  omega

theorem budget' : 3 ≤ (leg a y r q).ncard + readWidth b (tangent r) (axial a y x r) + ((slot c y (mixed a x y r)) + (slot c y (mixed a x (-y) r))) ∧ 3 ≤ (leg a y r q).ncard + (slot c x (axial a x y r)) + ((slot c y (mixed a x y r)) + (slot c y (mixed a x (-y) r))) := by
  have := h.supply'
  have := h.swap.leg_width hn
  omega

theorem x_budget : width c (axial a x y r) ≤ 2 + ((slot c x (mixed a x y r)) + (slot c x (mixed a x (-y) r))) := by
  have := h.narrow_side hn
  have := h.piece_x.size
  have := (h.budget hn).1
  omega

theorem y_budget : width c (axial a y x r) ≤ 2 + ((slot c y (mixed a x y r)) + (slot c y (mixed a x (-y) r))) := by
  have := h.swap.narrow_side hn
  have := h.piece_y.size
  have := (h.budget' hn).1
  omega

theorem k_one : (slot c x (axial a x y r)) ≤ 1 := by
  have := h.cost_x
  have := h.cost_y
  have := h.x_budget hn
  have := h.y_budget hn
  have := h.flags_xy hn
  omega

theorem zero_data (hk : (slot c x (axial a x y r)) = 0) :
    (leg a x r p).ncard = 2 ∧ (leg a y r q).ncard = 2 ∧ (slot c x (mixed a x y r)) + (slot c x (mixed a x (-y) r)) = 1 ∧ (slot c y (mixed a x y r)) + (slot c y (mixed a x (-y) r)) = 1 ∧
    (axial a x y r).ncard + (axial a y x r).ncard = 3 ∧ extras c P (mixed a x y r) = 1 ∧ extras c P (mixed a x (-y) r) = 1 ∧
    width c (mixed a x y r) = (slot c x (mixed a x y r)) + (slot c y (mixed a x y r)) + 1 ∧ width c (mixed a x (-y) r) = (slot c x (mixed a x (-y) r)) + (slot c y (mixed a x (-y) r)) + 1 := by
  have hh := h.quota hn
  have := h.leg_two hn
  have := h.swap.leg_two hn
  have := h.budget hn
  have := h.budget' hn
  have hx : readWidth b (tangent r) (axial a x y r) = 0 := by have := h.x_rank;omega
  have hy : readWidth b (tangent r) (axial a y x r) = 0 := by have := h.swap.x_rank;have := h.k_eq;omega
  have := h.two_still hx hy apart_xy
  have := h.piece_x.size
  have := h.piece_y.size
  have := h.flags_xy hn
  have := h.flags_xz hn
  have := h.flags_xw hn
  have := h.flags_yz hn
  have := h.flags_yw hn
  have := h.exact_widths hn (by omega)
  omega

theorem zero_active (hk : (slot c x (axial a x y r)) = 0) : 1 ≤ readWidth b (tangent r) (mixed a x y r) := by
  have hh := h.zero_data hn hk
  have hx : readWidth b (tangent r) (axial a x y r) = 0 := by have := h.x_rank;omega
  have hy : readWidth b (tangent r) (axial a y x r) = 0 := by have := h.swap.x_rank;have := h.k_eq;omega
  have he := read_union b (tangent r) (axial a x y r) (axial a y x r)
  by_contra! hsmall
  have hv := h.two_still (show readWidth b (tangent r) ((axial a x y r) ∪ (axial a y x r)) = 0 from by omega)
    (Nat.lt_one_iff.mp hsmall) (apart_zw.mono_right Set.subset_union_left)
  rw [Set.ncard_union_eq apart_xy] at hv
  have := h.piece_z.size
  omega

theorem zero (hk : (slot c x (axial a x y r)) = 0) :
    (leg a x r p).ncard = 2 ∧ (leg a y r q).ncard = 2 ∧ (mixed a x y r).ncard = 3 ∧ (mixed a x (-y) r).ncard = 3 ∧
      width c (mixed a x y r) = 2 ∧ width c (mixed a x (-y) r) = 2 ∧ (slot c x (mixed a x y r)) + (slot c y (mixed a x y r)) = 1 ∧ (slot c x (mixed a x (-y) r)) + (slot c y (mixed a x (-y) r)) = 1 := by
  have hh := h.zero_data hn hk
  have hh' := h.negate.zero_active hn
  rw [axial,belt_neg,seen_neg] at hh'
  have := hh' hk
  have := h.zero_active hn hk
  have := h.z_rank
  have := h.w_rank
  have := h.piece_z.size
  have := h.piece_w.size
  omega

theorem no_extra (hk : (slot c x (axial a x y r)) = 1) (hu : (slot c x (mixed a x y r)) + (slot c x (mixed a x (-y) r)) + (slot c y (mixed a x y r)) + (slot c y (mixed a x (-y) r)) = 0) :
    (leg a x r p).ncard = 2 ∧ (leg a y r q).ncard = 2 ∧ (axial a x y r).ncard = 3 ∧ (axial a y x r).ncard = 3 ∧ width c (axial a x y r) = 2 ∧ width c (axial a y x r) = 2 := by
  have hz : readWidth b (tangent r) (mixed a x y r) = 0 := by have := h.z_rank;omega
  have hw : readWidth b (tangent r) (mixed a x (-y) r) = 0 := by have := h.w_rank;omega
  have := h.two_still hz hw diff
  have := h.piece_z.size
  have := h.piece_w.size
  have := h.x_budget hn
  have := h.y_budget hn
  have := h.widths hn
  have := h.budget hn
  have := h.budget' hn
  have := h.leg_two hn
  have := h.swap.leg_two hn
  have := h.piece_x.size
  have := h.piece_y.size
  have := h.narrow_side hn
  have := h.swap.narrow_side hn
  omega

theorem extra (hk : (slot c x (axial a x y r)) = 1) (hm : (slot c x (mixed a x y r)) = 1) :
    (slot c x (mixed a x (-y) r)) = 0 ∧ (slot c y (mixed a x y r)) = 0 ∧ (slot c y (mixed a x (-y) r)) = 0 ∧ width c (axial a x y r) = 2 ∧ width c (axial a y x r) = 2 ∧ width c (mixed a x y r) = 2 ∧ width c (mixed a x (-y) r) = 1 ∧
    extras c P (axial a x y r) = 1 ∧ extras c P (axial a y x r) = 0 ∧ extras c P (mixed a x y r) = 1 ∧ extras c P (mixed a x (-y) r) = 1 := by
  have := h.quota hn
  have := h.exact_widths hn (by omega)
  have := h.y_budget hn
  have := h.flags_xy hn
  have := h.flags_yz hn
  have := h.flags_yw hn
  omega

theorem side_sizes (hk : (slot c x (axial a x y r)) = 1) (hm : (slot c x (mixed a x y r)) = 1) :
    (axial a y x r).ncard = 3 ∧ (leg a y r q).ncard = 2 ∧ (mixed a x (-y) r).ncard = 1 ∧ 1 ≤ (leg a x r p).ncard ∧
    (leg a x r p).ncard + readWidth b (tangent r) (axial a x y r) + readWidth b (tangent r) (mixed a x y r) = 3 := by
  have := h.extra hn hk hm
  have := h.piece_y.size
  have := h.piece_w.size
  have := h.budget' hn
  have := h.swap.leg_two hn
  have := h.swap.narrow_side hn
  have := h.x_rank
  have := h.z_rank
  have := h.w_rank
  have := h.leg_width hn
  have := h.swap.leg_width hn
  have := h.reads_all
  omega

omit h hn in
theorem seen_size :
    (seen a (dy x r)).ncard + (axial a y x r).ncard = (belt a x y r).ncard := by
  rw [axial,belt_swap,add_comm]
  exact Set.ncard_sdiff_add_ncard_of_subset Set.subset_union_left

omit hn in
theorem six_impossible (hf : Bound I) (hx : u ≠ 0) (he : (seen a (dy u r)).ncard = 6) :
    False := by
  have hh := hf.dyad h.count h.formula (dy_rank hx h.first.1)
  unfold wt at hh
  have := hh (by omega)
  omega

theorem has_extra (hf : Bound I) : (slot c x (axial a x y r)) = 1 ∧ (slot c x (mixed a x y r)) + (slot c x (mixed a x (-y) r)) + (slot c y (mixed a x y r)) + (slot c y (mixed a x (-y) r)) = 1 := by
  have ht := h.leg_counts
  have hk : (slot c x (axial a x y r)) = 1 := by
    have := h.k_one hn
    by_contra he
    have hh := h.zero hn (by omega)
    have hv : x + y ≠ 0 := by
      intro hz
      exact h.apart.2 (by rw [eq_neg_of_add_eq_zero_right hz];exact neg_mem (mem_span_singleton_self _))
    apply h.six_impossible hf hv
    have := m_all (a := a) (x := x) (y := y) (r := r)
    rw [off_w,Set.ncard_union_eq (apart_zw.mono_right Set.subset_union_left),
      Set.ncard_union_eq apart_xy]
    omega
  refine ⟨hk,?_⟩
  have := h.quota hn
  by_contra he
  have := h.no_extra hn hk (by omega)
  have := seen_size (a := a) (x := x) (y := y) (r := r)
  exact h.six_impossible hf h.apart.1 (by omega)

theorem sizes_bound (hf : Bound I) (hk : (slot c x (axial a x y r)) = 1) (hm : (slot c x (mixed a x y r)) = 1) :
    (axial a x y r).ncard = 3 ∧ (axial a y x r).ncard = 3 ∧ (mixed a x y r).ncard = 3 ∧ (mixed a x (-y) r).ncard = 1 ∧
    (leg a x r p).ncard = 1 ∧ (leg a y r q).ncard = 2 := by
  have := h.extra hn hk hm
  have := h.side_sizes hn hk hm
  have hc : (leg a x r p).ncard ≠ 2 := by
    intro he
    have := h.leg_counts
    have := seen_size (a := a) (x := x) (y := y) (r := r)
    exact h.six_impossible hf h.apart.1 (by omega)
  have := h.leg_two hn
  have := h.piece_x.size
  have := h.piece_z.size
  have := h.x_rank
  have := h.z_rank
  omega

theorem leg_inside : hull c (leg a x r p) ≤ (byCols (F₃ ∙ x)) := by
  have hh := h.pair_rank (leg a x r p)
  rw [h.leg_rank,h.leg_width hn,h.swap.load_zero (fun _ hi => h.leg_off hi),add_zero] at hh
  have he := hh.trans (h.load_le _)
  rw [slot,← fiber_dim _ h.apart.1] at he
  exact (Submodule.eq_of_le_of_finrank_le
    (inf_le_left (a := hull c (leg a x r p)) (b := (byCols (F₃ ∙ x)))) ((width_le _ _).trans he)).ge.trans inf_le_right

omit hn in
theorem secondary (ht : slot c x t = 1) (hw : width c t = 2) :
    finrank F₃ (hull c t ⊔ (byCols (F₃ ∙ x)) : Family F₃) = 4 := by
  have hh := finrank_sup_add_finrank_inf_eq (hull c t) (byCols (F₃ ∙ x))
  rw [← width,hw,cols_dim,finrank_span_singleton h.apart.1] at hh
  rw [slot,← fiber_dim _ h.apart.1] at ht
  unfold sectionAt at ht
  omega

omit hn in
theorem small_extension (hf : Bound I)
    (hu : (byCols (F₃ ∙ x)) ≤ U) (hu' : finrank F₃ U = 4) (ht : hull c t ≤ U) : t.ncard ≤ 5 := by
  apply hf.col h.count h.formula.cycle.cycle (finrank_span_singleton h.apart.1)
  have he := Panel.read_extra c (byCols (F₃ ∙ x)) t
  have hh := finrank_sup_add_finrank_inf_eq (hull c t) (byCols (F₃ ∙ x))
  rw [cols_dim,finrank_span_singleton h.apart.1,← width] at hh
  have := finrank_mono (sup_le ht hu)
  omega

theorem clear_z (hf : Bound I) (hk : (slot c x (axial a x y r)) = 1) (hm : (slot c x (mixed a x y r)) = 1) (hi : i ∈ (mixed a x y r)) :
    c i ∉ (byCols (F₃ ∙ x)) := by
  intro hi'
  let U := hull c (axial a y x r) ⊔ (byCols (F₃ ∙ y))
  have hx := h.extra hn hk hm
  have he : finrank F₃ U = 4 := h.swap.secondary (h.k_eq.symm.trans hk) (by omega)
  obtain ⟨v,hv,hv'⟩ := at_iff.mp
    (show c i ∈ sectionAt (hull c (mixed a x y r)) x from ⟨mem_hull c hi,hi'⟩)
  have hv : dy x v ∈ hull c (mixed a y x r) := by rw [mixed_swap];exact hv
  have hh : c i ∈ U := by
    have hg := h.swap.diagonal_z hv
    rw [dy,sub_vecMulVec] at hg
    rw [← hv']
    simpa using sub_mem (show dy y v ∈ U from mem_sup_right
      (dy_cols (mem_span_singleton_self _) _)) (show vecMulVec y v - vecMulVec x v ∈ U from
        mem_sup_left hg)
  have ha : hull c (insert i ((axial a y x r) ∪ (leg a y r q))) ≤ U := by
    apply hull_le.mpr
    rintro j (rfl | (hj | hj))
    · exact hh
    · exact mem_sup_left (mem_hull _ hj)
    exact mem_sup_right (h.swap.leg_inside hn (mem_hull _ hj))
  have hl := h.swap.small_extension hf le_sup_right he ha
  have hd : Disjoint (axial a y x r) (leg a y r q) := Set.disjoint_left.mpr
    fun _ hj hj' => Set.disjoint_left.mp h.swap.leg_belt hj' hj.1
  have hi'' : i ∉ (axial a y x r) ∪ (leg a y r q) := by
    rintro (he'|he')
    · exact he'.2 (mixed_mem.mp hi).1
    have := h.swap.leg_belt
    rw [belt_swap] at this
    exact Set.disjoint_left.mp this he' (h.piece_z.sub hi)
  rw [Set.ncard_insert_of_notMem hi'',Set.ncard_union_eq hd] at hl
  have := h.side_sizes hn hk hm
  omega

theorem meets (hf : Bound I) (hk : (slot c x (axial a x y r)) = 1) (hm : (slot c x (mixed a x y r)) = 1)
    (hx : X ∈ sectionAt S x) (hx' : X ≠ 0) : ∃ i ∈ (mixed a x y r), i ∈ seen a X := by
  have ht := h.extra hn hk hm
  have hs := h.sizes_bound hn hf hk hm
  have hz : load b s r p (mixed a x y r) ≠ 0 := by
    have := h.load_side
    have := h.load_read h.piece_x
    have := h.load_read h.piece_w
    have := h.piece_x.size
    have := h.piece_w.size
    have := (load_sum _ _ _ p _).trans h.leg_rank
    have := h.leg_width hn
    omega
  by_contra! hmiss
  have ha : Apart F₃ (dy x r) X := by
    refine ⟨dy_ne h.apart.1 h.first.1,fun he => ?_⟩
    obtain ⟨i,hi⟩ := (Set.ncard_pos (s := (mixed a x y r))).mp (show 0 < (mixed a x y r).ncard from by omega)
    obtain ⟨d,rfl⟩ := mem_span_singleton.mp he
    apply hmiss i hi
    have hd : d ≠ 0 := by intro h0;apply hx';rw [h0,zero_smul]
    change trace (a i * (d • (dy x r))) ≠ 0
    rw [Matrix.mul_smul,trace_smul,smul_eq_mul]
    exact mul_ne_zero hd (mixed_mem.mp hi).1
  apply hz
  apply Submodule.finrank_eq_zero.mpr
  refine (Submodule.eq_bot_iff _).mpr ?_
  rintro _ ⟨Z,hZ,rfl⟩
  have hh : X * Z = 0 := h.formula.product_disjoint (s := s \ (mixed a x y r))
    (fun i hi => ⟨h.scope.le ⟨_,hx.1,hi⟩,fun ht => hmiss i ht hi⟩)
    (fun i hi he => hi (mem_perp_hull.mp hZ.2 i he))
  have h₀ : dy x r * Z = 0 := thin_row hZ.1 _
  have hg : sectionAt S x ≤ (LinearMap.mulRight F₃ Z).ker := by
    rw [← ha.basis h.side_dim ⟨h.one,dy_cols (mem_span_singleton_self _) _⟩ hx]
    exact sup_le ((span_singleton_le_iff_mem _ _).mpr h₀)
      ((span_singleton_le_iff_mem _ _).mpr hh)
  have he : dy x p * Z = 0 := hg ⟨h.side,dy_cols (mem_span_singleton_self _) _⟩
  rw [dy,vecMulVec_mul] at he
  exact by_contra fun hn => dy_ne h.apart.1 hn he

theorem side_eight (hf : Bound I) (hk : (slot c x (axial a x y r)) = 1) (hm : (slot c x (mixed a x y r)) = 1) :
    (active a (sectionAt S x)).ncard = 8 := by
  have := h.swap.side_count
  have := h.sizes_bound hn hf hk hm
  omega

theorem extra_site (hf : Bound I) (hk : (slot c x (axial a x y r)) = 1) (hm : (slot c x (mixed a x y r)) = 1) :
    ∃ i ∈ active a (sectionAt S x), c i ∉ hull c (mixed a x y r) ⊔ (byCols (F₃ ∙ x)) := by
  by_contra! he
  have hh := h.secondary hm (h.extra hn hk hm).2.2.2.2.2.1
  have := h.small_extension hf le_sup_right hh (hull_le.mpr he)
  rw [h.side_eight hn hf hk hm] at this
  omega

theorem price (hf : Bound I) (hk : (slot c x (axial a x y r)) = 1) (hm : (slot c x (mixed a x y r)) = 1)
    (hi : c i ∉ hull c (mixed a x y r) ⊔ (byCols (F₃ ∙ x))) (hx : X ∈ sectionAt S x) (hx' : X ≠ 0) :
    5 + 2 * (if trace (a i * X) ≠ 0 then 1 else 0) ≤ wt a X := by
  obtain ⟨j,hj,hj'⟩ := h.meets hn hf hk hm hx hx'
  have hg := h.clear_z hn hf hk hm hj
  have hr := pure_cols (finrank_span_singleton h.apart.1) le_rfl _ hx.2 hx'
  have hw : (byCols (F₃ ∙ x)) ≤ hull c (seen a X) := by
    have hh := (h.formula.gives (Set.Subset.refl (seen a X))).left_space
    have he := Submodule.eq_of_le_of_finrank_eq (cPart_le.mpr hx.2)
      ((cPart_dim _).trans (hr.trans (finrank_span_singleton h.apart.1).symm))
    rwa [he] at hh
  have he : 3 < width c (seen a X) := by
    have hh := Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_not_ge hw (fun ht => hg (ht (mem_hull c hj'))))
    rwa [cols_dim,finrank_span_singleton h.apart.1] at hh
  by_cases hh : 7 ≤ wt a X
  · split <;> omega
  have := hf.dyad h.count h.formula hr (by omega)
  split
  · next hi' =>
    let U := hull c (mixed a x y r) ⊔ (byCols (F₃ ∙ x))
    have ht : 3 < finrank F₃ (hull c (seen a X) ⊓ U : Family F₃) := by
      have hh := Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_not_ge (le_inf hw (le_sup_right : (byCols (F₃ ∙ x)) ≤ U))
          (fun ht => hg (ht ⟨mem_hull c hj',mem_sup_left (mem_hull c hj)⟩)))
      rwa [cols_dim,finrank_span_singleton h.apart.1] at hh
    have hv := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge
      (inf_le_left (a := hull c (seen a X)) (b := U)) (fun ht => hi (ht (mem_hull c hi')).2))
    unfold width at *
    omega
  omega

omit h hn in
theorem too_much (hd : finrank F₃ T = 2) (ha : (active a T).ncard = 8)
    (hi : i ∈ active a T)
    (hg : ∀ X ∈ T, X ≠ 0 → 5 + 2 * (if trace (a i * X) ≠ 0 then 1 else 0) ≤ wt a X) :
    False := by
  have hh : ∑ X : T, ((if X ≠ 0 then 1 else 0 : ℕ) * 5 +
      2 * (if trace (a i * X.val) ≠ 0 then 1 else 0)) ≤ ∑ X : T, wt a X.val := by
    apply Finset.sum_le_sum
    intro X _
    by_cases hz : X = 0
    · simp [hz]
    rw [ite_eq_left hz,one_mul]
    exact hg X X.property fun he => hz (Subtype.ext he)
  have hc : Fintype.card F₃ = 3 := by decide
  rw [sum_add_distrib,← sum_mul,sum_boole,Nat.cast_id,← Fintype.card_subtype,
    Fintype.card_subtype_compl (fun X => X = 0),Fintype.card_subtype_eq,
    Module.card_eq_pow_finrank (K := F₃),hc,hd,← Finset.mul_sum] at hh
  have ht := term_sum hc a T i
  have hv := total_weight hc a T
  rw [hd,ite_eq_left hi] at ht
  rw [hd,ha] at hv
  have hk : 3 * ∑ X : T, (if trace (a i * X.val) ≠ 0 then 1 else 0 : ℕ) = 18 := by
    convert ht using 1
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by congr 1
  have hw : 3 * ∑ X : T, wt a X.val = 144 := hv
  omega

theorem impossible (hf : Bound I) (hk : (slot c x (axial a x y r)) = 1) (hm : (slot c x (mixed a x y r)) = 1) : False := by
  obtain ⟨_,hi,he⟩ := h.extra_site hn hf hk hm
  exact too_much h.side_dim (h.side_eight hn hf hk hm) hi
    (fun _ hx hx' => h.price hn hf hk hm he hx hx')

theorem left_extra (hf : Bound I) (hk : (slot c x (axial a x y r)) = 1) (hm : (slot c x (mixed a x y r)) + (slot c x (mixed a x (-y) r)) = 1) : False := by
  by_cases he : (slot c x (mixed a x y r)) = 1
  · exact h.impossible hn hf hk he
  apply h.negate.impossible hn hf _ (by omega)
  simpa only [axial,belt_neg,seen_neg] using hk

theorem excluded (hf : Bound I) : False := by
  obtain ⟨hk,hh⟩ := h.has_extra hn hf
  by_cases he : (slot c x (mixed a x y r)) + (slot c x (mixed a x (-y) r)) = 1
  · exact h.left_extra hn hf hk he
  apply h.swap.left_extra hn hf (h.k_eq.symm.trans hk)
  rw [mixed_swap,mixed_neg_swap]
  omega

end Central

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z D E F : M F₃}
    {S T H G : Family F₃} {P Q L R : Lines F₃} {p q r x y z u v w : V F₃}
    {s t d e f : Set I} {i j k l : I}

namespace Bound

theorem four (hf : Bound I) (hu : CpCaps I) (hn : Fintype.card I ≤ 22) (h : Formula a b c)
    (hp : finrank F₃ P = 2) (hl : S ≤ byCols P) (hd : 4 ≤ finrank F₃ S)
    (ha : active a S ⊆ s) : 14 ≤ s.ncard := by
  by_contra! hsmall
  have ht := hu.four13 h hp hl hd ha
  have hs : s.ncard = 13 := by omega
  have he : finrank F₃ S = 4 := by
    by_contra he
    have := hf h hp hl (by omega) ha
    omega
  have hh := Four.thirteen h hn hu hp hl he ha hs.le
  rcases hh.cases with ⟨_,_,_,_,_,hg⟩|⟨_,_,_,_,_,hg⟩
  · exact hg.excluded hs hf
  have := hg.fourteen
  omega

theorem wide (hf : Bound I) (hu : CpCaps I) (hn : Fintype.card I ≤ 22) : Wide I := by
  intro a b c P s h hp hs ha
  let S := perp (byCols P) ⊓ perp (hull a s)
  have he : S ≤ byRows (normal P) := by unfold S;rw [perp_cols];exact inf_le_left
  have hh := read_sum a (perp (byCols P)) s
  rw [show finrank F₃ (perp (byCols P)) = 6 by rw [perp_cols,rows_dim,plane_normal hp]] at hh
  have hd : 4 ≤ finrank F₃ S := by unfold S;omega
  have hv := hf.four hu hn h.flip (plane_normal hp) (flip_subset he)
    (by rwa [turn_dim]) (s := sᶜ) (by
      rw [flip_active]
      exact (active_mono _ inf_le_right).trans (perp_scope _ _))
  have := ncard_parts s
  omega

theorem middle (hf : Bound I) (hu : CpCaps I) (hn : Fintype.card I ≤ 22) : CqMiddle I :=
  of_wide hu hn hf (hf.wide hu hn)

end Bound

end

end Lemmata.MatmulRank23.Ternary.Cq
