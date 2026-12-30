module

public import Lemmata.MatmulRank23.Ternary.FiveExterior2

/-!
# Existence of a test confined to one group
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z : M F₃}
    {S T : Family F₃} {P Q L : Lines F₃} {p x z q y r : V F₃}
    {s t w u v : Set I} {i j k l e : I}

open Hyper High
open FiveOuter

variable {d e f g : Set I}

namespace FiveFrame

theorem word_rank (H : FiveFrame a b c s P S T u)
    (hz : Z ∈ T) (hz0 : Z ≠ 0) (hg : g ⊆ u \ seen (maskList c s) Z) :
    finrank F₃ (relations a c S T g) = readWidth a S g ∧
    readWidth a S g + readWidth a S (seen (maskList c s) Z)
      ≤ finrank F₃ (relations a c S T s) :=
  group_rank a S H.two H.total hz hz0 hg

end FiveFrame

namespace FiveGroup

theorem full_rank (H : FiveGroup a b c s P S T u g) :
    readWidth a S g + 5 ≤ finrank F₃ (relations a c S T s) := by
  obtain ⟨Z,hz,hz0,he⟩ := H.word
  have hh := (H.toFiveFrame.word_rank hz hz0 he.le).2
  rwa [H.free _ hz hz0] at hh

end FiveGroup

theorem FiveCrowd.full (H : FiveCrowd a b c s P S T u) :
    finrank F₃ (relations a c S T s) = 8 := by
  obtain ⟨g,hg,hg'⟩ := H.high
  exact le_antisymm (H.toFiveOuter.order H.pencil) ((Nat.add_le_add_right hg' 5).trans hg.full_rank)

theorem FiveGroup.lift (H : FiveGroup a b c s P S T u g) (ht : t ⊆ g) :
    finrank F₃ (focus b s t) + readWidth a S t = t.ncard := by
  obtain ⟨Z,hz,hz0,he⟩ := H.word
  have hh := (H.toFiveFrame.word_rank hz hz0 (ht.trans he.le)).1
  have hl := H.toFiveOuter.lower H.pencil (ht.trans H.out)
  rw [H.toFiveCrowd.full,hh] at hl
  have hu := H.toFiveOuter.upper H.pencil (ht.trans H.out)
  rw [hh] at hu
  omega

namespace FiveOuter

theorem detects (H : FiveOuter a b c s P S) (hx : X ∈ S)
    (hy : Y ∈ focus b s t) (ha : i ∈ seen a X) (hb : i ∈ seen b Y)
    (hc : i ∈ seen c Z) (hz : seen c Z ∩ t ⊆ {i}) : X * Y ≠ 0 := by
  intro hn
  have he := H.formula X Y Z
  rw [hn,Matrix.zero_mul,trace_zero,Finset.sum_eq_single i] at he
  · exact mul_ne_zero (mul_ne_zero ha hb) hc he.symm
  · intro j _ hj
    by_cases h : j ∈ seen a X
    · by_cases h' : j ∈ seen b Y
      · have ht : j ∈ t := by_contra fun ht =>
          h' (mem_perp_hull.mp hy j ⟨H.scope ⟨X,hx,h⟩,ht⟩)
        rw [show trace (c j * Z) = 0 from by_contra fun hZ => hj (hz ⟨hZ,ht⟩),mul_zero]
      rw [show trace (b j * Y) = 0 from not_not.mp h',mul_zero,zero_mul]
    rw [show trace (a j * X) = 0 from not_not.mp h,zero_mul,zero_mul]
  simp

theorem area_five (H : FiveOuter a b c s P S) (hh : Shape P S) (_hts : t ⊆ s)
    (hq : finrank F₃ Q = 1) (ht : focus b s t ≤ byCols Q)
    (hZ : Z ∈ perp (byCols P)) (hz : t ⊆ seen c Z) (ht' : t.ncard = 5)
    (hd : finrank F₃ (focus b s t) = 2) : readWidth a S t ≤ 2 := by
  have hm : rectangle P (rightDirs (focus b s t)) < hull c t := by
    refine lt_of_le_not_ge (H.shape_area hh hq ht) fun h => ?_
    obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show t.ncard ≠ 0 by omega)
    exact hz hi (mem_perp'.mp hZ _ (h (mem_hull c hi)).1)
  have he := finrank_lt_finrank_of_lt hm
  rw [rect_dim H.plane] at he
  have hfull : width c t = t.ncard := by
    have := width_le c t
    have hcol : finrank F₃ (focus b s t) ≤ finrank F₃ (rightDirs (focus b s t) : Lines F₃) := column_ruling_dim hq ht
    rw [hd] at hcol; have := (Nat.mul_le_mul_left 2 hcol).trans_lt he; unfold width at *;omega
  have hv : S ⊓ rectangle P (normal Q) ≤ omitOn a S t := by
    rintro X ⟨hx,hX⟩
    refine ⟨hx,mem_perp_hull.mpr fun i hi => by_contra fun ha => ?_⟩
    have hb : i ∈ active b (focus b s t) := by
      by_contra hn
      let g := t \ {i}
      have hg := delete_size hi
      have hl : focus b s t ≤ focus b s g := by
        intro Y hy
        refine mem_perp_hull.mpr fun j hj => by_contra fun hY => ?_
        have hj' : j ∈ t := by_contra fun hn => hY (mem_perp_hull.mp hy _ ⟨hj.1,hn⟩)
        exact hj.2 ⟨hj',fun he => hn (he ▸ (show j ∈ active b (focus b s t) from ⟨Y,hy,hY⟩))⟩
      have hl' : focus b s g ≤ focus b s t :=
        perp_anti (hull_mono b (Set.sdiff_subset_sdiff (.refl _) Set.sdiff_subset))
      have := finrank_mono hl
      have := H.area_count hh hq (hl'.trans ht) hZ (Set.sdiff_subset.trans hz)
        (by unfold g;omega)
      unfold g at *;omega
    obtain ⟨Y,hy,hb⟩ := hb
    have hw : width c (t \ {i}) < width c t := by
      have := width_le c (t \ {i})
      have := delete_size hi;omega
    obtain ⟨U,hu,hU⟩ := Five.unit_input _ hw
    exact H.detects hx hy ha hb hu hU (normal_product (ht hy) hX.2)
  have := finrank_mono hv
  have hj := finrank_sup_add_finrank_inf_eq S (rectangle P (normal Q))
  rw [shape_span hh hq,cols_dim,H.plane,rect_dim H.plane,plane_normal hq,H.dim] at hj
  have he : readWidth a S t + finrank F₃ (omitOn a S t) = 5 := (read_sum a S t).trans H.dim
  omega

end FiveOuter

namespace FiveGroup

theorem wide (H : FiveGroup a b c s P S T u g) (ht : t ⊆ g) (ht' : 4 ≤ t.ncard) :
    readWidth a S t = 3 := by
  have hh := H.lift ht
  have := H.full_rank
  have := H.toFiveCrowd.full
  have := read_mono a S ht
  by_contra hn
  obtain ⟨Z,hZ,hz⟩ := H.covers
  have := H.toFiveOuter.axis_count H.shape (ht.trans H.out)
    (by omega) (by omega) hZ (ht.trans hz) ht'
  omega

theorem bottom (H : FiveGroup a b c s P S T u g) (ht : 5 ≤ g.ncard) :
    ∃ Q : Lines F₃, finrank F₃ Q = 1 ∧ omitOn a S g = rectangle P Q := by
  let L := omitOn a S g
  let R := rightDirs L
  have hl : L ≤ byCols P := inf_le_left.trans H.block
  have hr := right_min.mp (le_refl R)
  have he : readWidth a S g + finrank F₃ L = 5 := (read_sum a S g).trans H.dim
  have hw := H.wide (.refl _) (by omega)
  have hn : finrank F₃ R + finrank F₃ (normal R) = 3 := normal_dim R
  have hf := H.toFiveOuter.focus_cols g
  have hm := finrank_mono hf
  rw [cols_dim] at hm
  change finrank F₃ (focus b s g) ≤ 3 * finrank F₃ (normal R) at hm
  have hh := H.lift (.refl _)
  have hc : finrank F₃ L ≤ 2 * finrank F₃ R := rect_bound H.plane hl
  have hR : finrank F₃ R = 1 := by
    by_contra hno
    have hQ : finrank F₃ (normal R) = 1 := by omega
    obtain ⟨Z,hZ,hz⟩ := H.covers
    have := H.toFiveOuter.area_count H.shape hQ hf hZ hz (by omega)
    have := H.toFiveOuter.area_five H.shape H.out hQ hf hZ hz (by omega) (by omega)
    omega
  exact ⟨R,hR,Submodule.eq_of_le_of_finrank_eq (le_inf hl hr)
    (show finrank F₃ L = finrank F₃ (rectangle P R) by rw [rect_dim H.plane,hR];omega)⟩

end FiveGroup

namespace FiveCrowd

theorem row8 (H : FiveCrowd a b c s P S T u) {T' : Family F₃} (hl : T' ≤ S)
    (hd : finrank F₃ T' = 2) (hq : finrank F₃ Q = 1) (hw : T' ≤ byRows Q)
    (ha : active a T' = t) :
    width c t = 8 ∧ width b t + 5 ≤ t.ncard := by
  let V := turn T'
  have hv : V ≤ byCols Q := flip_subset hw
  have hc := (H.formula.computes ha.le).flip
  have hu := column_ruling_dim hq hv
  have ha' : byCols (rightDirs V) ≤ hull c t := by
    have hh := flip_subset hc.right_dirs
    rw [turn_rows,turn_hull,turn_twice] at hh
    exact hh
  have hp : rightDirs V ≤ P := right_min.mpr (by
    rw [← turn_cols];exact flip_subset (hl.trans H.block))
  have hp' : P = rightDirs V :=
    (Submodule.eq_of_le_of_finrank_le hp (H.plane.le.trans
      (hd.ge.trans ((turn_dim T').ge.trans hu)))).symm
  rw [← hp'] at ha'
  have hf : readWidth c (perp (byCols P)) t + 3 * finrank F₃ P =
      width c t := exteriorTests_dim ha'
  rw [H.plane] at hf
  have hh := H.extras hl (by omega)
  rw [ha] at hh
  have ht : t ⊆ s := ha.ge.trans ((active_mono _ hl).trans H.scope)
  have := read_mono c (perp (byCols P)) ht
  have := H.toFiveOuter.two
  have he := H.formula.flip.active_read (cols_sends hv)
  unfold V at he
  rw [flip_active,ha,flip_width] at he
  have hm := read_sum (flipList b) (perp (byCols Q)) t
  have hpq := perp_dim (byCols Q); rw [cols_dim,hq] at hpq
  have hh' := finrank_mono (inf_le_right (a := perp (byCols Q)) (b := perp (hull (flipList b) t)))
  have hb := dim_perp_hull (flipList b) t
  rw [flip_width] at hb
  omega

end FiveCrowd

namespace FiveGroup

theorem maximal (H : FiveGroup a b c s P S T u g) (ht : 5 ≤ g.ncard)
    (htg : g ⊆ t) (hts : t ⊆ s) (hk : finrank F₃ (relations a c S T t) ≤ 3) : t = g := by
  obtain ⟨Z,hz,hz0,he⟩ := H.word
  obtain ⟨h₂,Y,hy,_,h₁⟩ := group_cover H.two H.total hz hz0 he.le
  have h₃ := H.wide (.refl _) (by omega)
  apply Set.Subset.antisymm _ htg
  intro i hi
  rw [he,mask_seen,H.toFiveCrowd.all]
  refine ⟨hts hi,fun hh => ?_⟩
  have h₄ := rank_pair a c S htg hy h₁ hz (Set.singleton_subset_iff.mpr hi)
    (Set.singleton_subset_iff.mpr hh.2) h₂
  have hv := (read_zero a S {i}).mp (by omega) (Set.mem_singleton i)
  exact hv ((H.toFiveOuter.shape_full H.shape).ge (hts hi))

theorem tight (H : FiveGroup a b c s P S T u g) (hg : 5 ≤ g.ncard) :
    active a (omitOn a S g) = s \ g ∧
    width c (s \ g) = 8 ∧ width b (s \ g) + 5 = (s \ g).ncard ∧ g.ncard ≤ 7 := by
  obtain ⟨Q,hq,hL⟩ := H.bottom hg
  let L := omitOn a S g
  let t := active a L
  have hd : finrank F₃ L = 2 := by unfold L;rw [hL,rect_dim H.plane,hq]
  have hw : L ≤ byRows Q := hL.le.trans inf_le_right
  have hv := H.caps.pencil' H.formula hq hw hd.ge (.refl _)
  have hc := H.toFiveCrowd.row8 (show L ≤ S from inf_le_left) hd hq hw (t := t) rfl
  have ht : t ⊆ s \ g := H.toFiveOuter.on_subset _
  have hs : t ⊆ s := ht.trans Set.sdiff_subset
  have ht' : g ⊆ s \ t := fun i hi => ⟨H.out hi,fun ht' => (ht ht').2 hi⟩
  have hh := H.toFiveOuter.upper H.pencil (show s \ t ⊆ s from Set.sdiff_subset)
  unfold focus at hh
  rw [Set.sdiff_sdiff_cancel_left hs] at hh
  have := dim_perp_hull b t
  have := Set.ncard_sdiff_add_ncard_of_subset hs
  have := H.size
  have hm := H.maximal hg ht' Set.sdiff_subset (by omega)
  have he : s \ g = t := by rw [← hm,Set.sdiff_sdiff_cancel_left hs]
  rw [he]
  have h₁ := H.lift (.refl _)
  unfold focus at h₁
  rw [he] at h₁
  have := H.wide (.refl _) (by omega)
  change 10 ≤ t.ncard at hv
  have hvv := Set.ncard_sdiff_add_ncard_of_subset H.out
  rw [he] at hvv
  refine ⟨rfl,hc.1,?_,?_⟩ <;>
  omega

end FiveGroup

theorem FiveGroup.unique (H : FiveGroup a b c s P S T u g)
    (he : FiveGroup a b c s P S T u e) (ht : 5 ≤ g.ncard) (hd : Disjoint g e) : e.ncard ≤ 4 := by
  by_contra! hsmall
  obtain ⟨Q,hQ,hq⟩ := H.bottom ht
  obtain ⟨L,hL,hl⟩ := he.bottom hsmall
  exfalso
  have heq : Q ≠ L := by
      intro hq'
      rw [hq',← hl] at hq
      have hh := he.tight hsmall
      rw [← hq,(H.tight ht).1] at hh
      obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show g.ncard ≠ 0 by omega)
      have hi' : i ∈ s \ e := ⟨H.out hi,Set.disjoint_left.mp hd hi⟩
      exact (hh.1.ge hi').2 hi
  have hdim : finrank F₃ (Q ⊔ L : Lines F₃) = 2 := by
      have h : Q < Q ⊔ L := lt_of_le_not_ge le_sup_left (fun hn =>
        heq (Submodule.eq_of_le_of_finrank_eq (le_sup_right.trans hn) (hL.trans hQ.symm)).symm)
      have := finrank_lt_finrank_of_lt h
      have := dim_join Q L;omega
  exact (H.shape.no_square _ hdim (by
      refine rect_le H.plane fun p hp q hq' => ?_
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_sup.mp hq'
      rw [dy,vecMulVec_add]
      exact add_mem ((show rectangle P Q ≤ S from hq.ge.trans inf_le_left)
        (dy_rect hp hx)) ((show rectangle P L ≤ S from hl.ge.trans inf_le_left)
        (dy_rect hp hy)))).elim

/-- Group at infinity and bottom pencil. -/
structure FiveFinite (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (S T : Family F₃) (u g : Set I) (Q : Lines F₃) : Prop
    extends FiveGroup a b c s P S T u g where
  large : 5 ≤ g.ncard
  line : finrank F₃ Q = 1
  bottom_eq : omitOn a S g = rectangle P Q

/-- A finite group of four. -/
structure FiveFour (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (S T : Family F₃) (u g : Set I) (Q : Lines F₃) (d : Set I) : Prop
    extends FiveFinite a b c s P S T u g Q where
  packet : FiveGroup a b c s P S T u d
  four_size : d.ncard = 4
  apart : Disjoint g d

theorem FiveCrowd.finite (H : FiveCrowd a b c s P S T u) :
    ∃ g Q, FiveFinite a b c s P S T u g Q := by
  obtain ⟨d,e,f,g,hq,hd,he,hf,hg⟩ := H.four
  have hh {t} (ht : FiveGroup a b c s P S T u t) (h : 5 ≤ t.ncard) :
      ∃ g Q, FiveFinite a b c s P S T u g Q := by
    obtain ⟨Q,hQ,hq⟩ := ht.bottom h
    exact ⟨_,Q,ht,h,hQ,hq⟩
  have := hq.size
  rw [H.all,H.size] at this
  rcases (show 5 ≤ d.ncard ∨ 5 ≤ e.ncard ∨ 5 ≤ f.ncard ∨ 5 ≤ g.ncard by omega) with
    h|h|h|h
  · exact hh hd h
  · exact hh he h
  · exact hh hf h
  exact hh hg h

namespace FiveFinite

theorem scope_eq (H : FiveFinite a b c s P S T u g Q) :
    active a (rectangle P Q) = s \ g := by
  rw [← H.bottom_eq]
  exact (H.tight H.large).1

theorem pencil_dim (H : FiveFinite a b c s P S T u g Q) :
    finrank F₃ (rectangle P Q) = 2 := by rw [rect_dim H.plane,H.line]

theorem sub_pencil (H : FiveFinite a b c s P S T u g Q) : rectangle P Q ≤ S :=
  H.bottom_eq.ge.trans inf_le_left

theorem outside (H : FiveFinite a b c s P S T u g Q) :
    ∃ Z ∈ T, Z ≠ 0 ∧ s ∩ seen c Z = s \ g := by
  obtain ⟨Z,hz,hz0,he⟩ := H.word
  refine ⟨Z,hz,hz0,?_⟩
  rw [he,← mask_seen,← H.toFiveCrowd.all]
  rw [H.toFiveCrowd.all,Set.sdiff_sdiff_cancel_left
    (by rw [mask_seen];exact Set.inter_subset_left)]

end FiveFinite

namespace FiveFour

theorem finite_sub (H : FiveFour a b c s P S T u g Q d) : d ⊆ s \ g :=
  fun _ hi => ⟨H.packet.out hi,fun h => Set.disjoint_left.mp H.apart h hi⟩

theorem rank3 (H : FiveFour a b c s P S T u g Q d) : readWidth a S d = 3 :=
  H.packet.wide (.refl _) H.four_size.ge

theorem private_dim (H : FiveFour a b c s P S T u g Q d) :
    finrank F₃ (omitOn a S d) = 2 := by
  have he : readWidth a S d + finrank F₃ (omitOn a S d) = 5 := (read_sum _ _ _).trans H.dim
  rw [H.rank3] at he;omega

theorem one (H : FiveFour a b c s P S T u g Q d) : finrank F₃ (focus b s d) = 1 := by
  have := H.packet.lift (.refl _)
  rw [H.rank3,H.four_size] at this;omega

end FiveFour

namespace FiveFinite

theorem full (H : FiveFinite a b c s P S T u g Q) :
    readWidth a S (s \ g) = 5 := by
  have hh := H.complement
  rwa [H.toFiveCrowd.all] at hh

theorem short (H : FiveFinite a b c s P S T u g Q) (hZ : Z ∈ T)
    (hz : s ∩ seen c Z = s \ g) :
    rawWord a c S (s \ g) Z = ann (words b (s \ g)).range := by
  have he : rawWord a c S (s \ g) Z ≤ ann (words b (s \ g)).range := by
    rintro _ ⟨_,⟨X,hx,rfl⟩,rfl⟩
    refine mem_ann.mpr ?_
    rintro _ ⟨Y,rfl⟩
    rw [dotProduct_comm,scale,LinearMap.mulLeft_apply]
    convert (H.formula.inter_dot (show seen a X ∩ seen c Z ⊆ s \ g from
        (Set.inter_subset_inter ((seen_active a hx).trans H.scope) (Set.Subset.refl _)).trans hz.le) Y).trans
      (mem_perp'.mp (H.pencil hZ) _ (cols_sends H.block hx Y)) using 3
  refine Submodule.eq_of_le_of_finrank_le he ?_
  rw [raw_size a S (hz.ge.trans Set.inter_subset_right),H.full]
  have h₁ := ann_dim (words b (s \ g)).range
  rw [show finrank F₃ (words b (s \ g)).range = width b (s \ g) from read_rank _ _,
    Set.fintypeCard_eq_ncard] at h₁
  have := (H.tight H.large).2.2.1
  omega

theorem transfer (H : FiveFinite a b c s P S T u g Q) (hZ : Z ∈ T)
    (hz : s ∩ seen c Z = s \ g) (hd : Disjoint g d) (hY : Y ∈ T) (hy : s ∩ seen c Y = s \ d) :
    rawWord a c (rectangle P Q) (s \ g) Y ≤ rawWord a c (omitOn a S d) (s \ g) Z := by
  rintro _ ⟨_,⟨X,hx,rfl⟩,rfl⟩
  have hh : words c (s \ g) Y * words a (s \ g) X ∈ rawWord a c S (s \ g) Z := by
    rw [H.short hZ hz]
    refine mem_ann.mpr ?_
    rintro _ ⟨W,rfl⟩
    rw [dotProduct_comm,mul_comm]
    convert ((H.formula.computes H.scope_eq.le hx).words_dot W Y).trans
      (mem_perp'.mp (H.pencil hY) _ (cols_sends H.block (H.sub_pencil hx) W)) using 3
  obtain ⟨_,⟨U,hU,rfl⟩,he⟩ := hh
  have hu : U ∈ omitOn a S d := by
    refine ⟨hU,mem_perp_hull.mpr fun i hi => by_contra fun hn => ?_⟩
    have hs := H.scope ⟨U,hU,hn⟩
    have h : i ∉ g := fun h => Set.disjoint_left.mp hd h hi
    have h₀ : trace (c i * Y) = 0 := by_contra fun h' => (hy.le ⟨hs,h'⟩).2 hi
    have hp : trace (c i * Z) * trace (a i * U) = trace (c i * Y) * trace (a i * X) :=
      congrFun he ⟨_,hs,h⟩
    rw [h₀,zero_mul] at hp
    exact mul_ne_zero (hz.ge ⟨hs,h⟩).2 hn hp
  exact ⟨_,⟨U,hu,rfl⟩,he⟩

end FiveFinite

namespace FiveFour

theorem seq (H : FiveFour a b c s P S T u g Q d) :
    ∃ Z ∈ T, Z ≠ 0 ∧ s ∩ seen c Z = s \ d := by
  obtain ⟨Z,hz,hz0,he⟩ := H.packet.word
  refine ⟨Z,hz,hz0,?_⟩
  rw [he,H.toFiveCrowd.all,mask_seen,Set.sdiff_sdiff_cancel_left Set.inter_subset_left]

theorem inject (H : FiveFour a b c s P S T u g Q d) (_hY : Y ∈ T)
    (hy : s ∩ seen c Y = s \ d) (hx : X ∈ rectangle P Q)
    (he : words c (s \ g) Y * words a (s \ g) X = 0) : X = 0 := by
  have hh : X ∈ omitOn a S (s \ d) := by
    refine ⟨H.sub_pencil hx,mem_perp_hull.mpr fun i hi => by_contra fun hn => ?_⟩
    exact mul_ne_zero (hy.ge hi).2 hn (congrFun he ⟨_,H.scope_eq.le ⟨_,hx,hn⟩⟩)
  have he' : readWidth a S (s \ d) + finrank F₃ (omitOn a S (s \ d)) = 5 :=
    (read_sum _ _ _).trans H.dim
  have := H.packet.complement
  rw [H.toFiveCrowd.all] at this
  have hv := Submodule.finrank_eq_zero.mp
    (show finrank F₃ (omitOn a S (s \ d)) = 0 by omega)
  rw [hv] at hh
  exact hh

theorem onto (H : FiveFour a b c s P S T u g Q d) (hZ : Z ∈ T)
    (hz : s ∩ seen c Z = s \ g) (hY : Y ∈ T) (hy : s ∩ seen c Y = s \ d) :
    rawWord a c (rectangle P Q) (s \ g) Y = rawWord a c (omitOn a S d) (s \ g) Z := by
  refine Submodule.eq_of_le_of_finrank_le
    (H.toFiveFinite.transfer hZ hz H.apart hY hy) ?_
  have h₁ : finrank F₃ (rawWord a c (omitOn a S d) (s \ g) Z) ≤ 2 :=
    (finrank_map_le _ _).trans ((finrank_map_le _ _).trans H.private_dim.le)
  let f := (scale (words c (s \ g) Y)).comp (words a (s \ g))
  have hk : rectangle P Q ⊓ f.ker = ⊥ :=
    eq_bot_iff.mpr fun X hx => H.inject hY hy hx.1 hx.2
  have he := dim_map f (rectangle P Q)
  rw [hk,finrank_bot,add_zero,H.pencil_dim] at he
  unfold f at he;rw [Submodule.map_comp] at he
  exact h₁.trans he.ge

def Blind (a : I → M F₃) (P Q : Lines F₃) (d : Set I) :=
  ∃ X ∈ rectangle P Q, X ≠ 0 ∧ X ∈ perp (hull a d)

theorem propagate (H : FiveFour a b c s P S T u g Q d)
    (he : FiveFour a b c s P S T u g Q e) (h : Blind a P Q e) : Blind a P Q d := by
  obtain ⟨X,hx,hx0,hX⟩ := h
  obtain ⟨Y,hY,hy0,hy⟩ := he.seq
  obtain ⟨Z,hZ,hz0,hz⟩ := H.outside
  obtain ⟨D,hD,_,hd⟩ := H.seq
  have ha : Apart F₃ Y Z := by
    refine ⟨hy0,fun h => ?_⟩
    obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show e.ncard ≠ 0 by rw [he.four_size];decide)
    obtain ⟨v,rfl⟩ := mem_span_singleton.mp h
    have hu := (hz.ge (he.finite_sub hi)).2
    have hv : trace (c i * Y) = 0 := by_contra fun hn => (hy.le ⟨he.packet.out hi,hn⟩).2 hi
    exact hu (by rw [Matrix.mul_smul,trace_smul,hv,smul_zero])
  obtain ⟨v,w,rfl⟩ := ha.expand H.two hY hZ hD
  have hm := he.onto hZ hz hY hy
  have hv : X ∈ omitOn a S e := ⟨H.sub_pencil hx,hX⟩
  have hu : words c (s \ g) Z * words a (s \ g) X ∈ rawWord a c (rectangle P Q) (s \ g) Y :=
    hm.ge ⟨_,⟨X,hv,rfl⟩,rfl⟩
  obtain ⟨_,⟨U,hU,rfl⟩,hE⟩ := hu
  have hu' : U ≠ 0 := by
    intro hn
    rw [hn,map_zero,map_zero] at hE
    have hg : seen a X = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun i hi => ?_
      have hs := H.scope_eq.le ⟨X,hx,hi⟩
      exact mul_ne_zero (hz.ge hs).2 hi (congrFun hE.symm ⟨_,hs⟩)
    have := (H.min.any_five H.formula hx0).1
    rw [wt,hg,Set.ncard_empty] at this;omega
  let V := v • X + w • U
  have hV : V ∈ rectangle P Q := add_mem (smul_mem _ _ hx) (smul_mem _ _ hU)
  have heq : words c (s \ g) (v • Y + w • Z) * words a (s \ g) U =
      words c (s \ g) Z * words a (s \ g) V := by
    change words c (s \ g) Y * words a (s \ g) U = _ at hE
    unfold V
    rw [map_add,map_smul,map_smul,map_add,map_smul,map_smul,add_mul,mul_add,
      smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,hE]
  refine ⟨V,hV,fun h => hu' (H.inject hD hd hU ?_),mem_perp_hull.mpr ?_⟩
  · rw [heq,h,map_zero,mul_zero]
  intro i hi
  have hs := H.finite_sub hi
  have hh : words c (s \ g) (v • Y + w • Z) ⟨i,hs⟩ = 0 :=
    by_contra fun h => (hd.le ⟨hs.1,h⟩).2 hi
  apply (mul_eq_zero.mp ?_).resolve_left (hz.ge hs).2
  exact (congrFun heq.symm ⟨_,hs⟩).trans (mul_eq_zero_of_left hh _)

theorem common (H : FiveFour a b c s P S T u g Q d)
    (hpack : FiveFour a b c s P S T u g Q e) (h : Blind a P Q e) :
    ∃ Y ∈ omitOn a S (d ∪ e), Y ≠ 0 := by
  obtain ⟨X,hx,hx0,hX⟩ := h
  obtain ⟨Y,hY,_,hy⟩ := H.seq
  obtain ⟨Z,hZ,_,hz⟩ := H.outside
  have hh : words c (s \ g) Y * words a (s \ g) X ∈
      rawWord a c (omitOn a S d) (s \ g) Z := (H.onto hZ hz hY hy).le ⟨_,⟨X,hx,rfl⟩,rfl⟩
  obtain ⟨_,⟨U,hU,rfl⟩,he⟩ := hh
  refine ⟨U,⟨hU.1,mem_perp_hull.mpr ?_⟩,fun h => hx0 (H.inject hY hy hx ?_)⟩
  · intro i hi
    rcases hi with hi|hi
    · exact mem_perp_hull.mp hU.2 i hi
    have hs := hpack.finite_sub hi
    apply (mul_eq_zero.mp ?_).resolve_left (hz.ge hs).2
    exact (congrFun he ⟨_,hs⟩).trans (mul_eq_zero_of_right _ (mem_perp_hull.mp hX i hi))
  rw [← he,h,map_zero,map_zero]

theorem rank_low (H : FiveFour a b c s P S T u g Q d)
    (he : FiveFour a b c s P S T u g Q e) (h : Blind a P Q e) :
    readWidth a S (d ∪ e) ≤ 4 := by
  obtain ⟨U,hU,hU0⟩ := H.common he h
  have hh := finrank_mono ((span_singleton_le_iff_mem _ _).mpr hU)
  rw [finrank_span_singleton hU0] at hh
  have he' : readWidth a S (d ∪ e) + finrank F₃ (omitOn a S (d ∪ e)) = 5 :=
    (read_sum _ _ _).trans H.dim
  omega

theorem sees (H : FiveFour a b c s P S T u g Q d)
    (he : FiveFour a b c s P S T u g Q e) (hd : Disjoint d e)
    (h : Blind a P Q d) (hx : X ∈ rectangle P Q) (hx0 : X ≠ 0) (hX : X ∈ perp (hull a e)) :
    d ⊆ seen a X := by
  obtain ⟨U,hU,hU0,hu⟩ := h
  have hh : Apart F₃ U X := by
    refine ⟨hU0,fun h => ?_⟩
    obtain ⟨v,hv⟩ := mem_span_singleton.mp h
    have heq : X ∈ perp (hull a d) := hv ▸ smul_mem _ v hu
    have := H.four_size
    have := he.four_size
    have := H.size
    have := H.large
    have hs : seen a X ⊆ (s \ g) \ (d ∪ e) :=
      fun i hi => ⟨H.scope_eq.le ⟨_,hx,hi⟩,fun h => h.elim
        (fun h => hi (mem_perp_hull.mp heq i h)) (fun h => hi (mem_perp_hull.mp hX i h))⟩
    have hv := Set.ncard_sdiff_add_ncard_of_subset (Set.union_subset H.finite_sub he.finite_sub)
    rw [Set.ncard_union_eq hd] at hv
    have := Set.ncard_sdiff_add_ncard_of_subset H.out
    have := (H.min.any_five H.formula hx0).1.trans (Set.ncard_mono hs)
    omega
  intro i hi hn
  obtain ⟨V,hV,hv⟩ := H.scope_eq.ge (H.finite_sub hi)
  obtain ⟨v,w,rfl⟩ := hh.expand H.pencil_dim hU hx hV
  exact hv (by rw [Matrix.mul_add,trace_add,Matrix.mul_smul,Matrix.mul_smul,trace_smul,
    trace_smul,mem_perp_hull.mp hu _ hi,show trace (a i * X) = 0 from hn,
    smul_zero,smul_zero,add_zero])

end FiveFour

namespace FiveFinite

theorem add_rank (H : FiveFinite a b c s P S T u g Q) (hd : d ⊆ s \ g) :
    width b (s \ g) + readWidth a S d ≤ d.ncard + width b ((s \ g) \ d) := by
  obtain ⟨Z,hZ,_,hz⟩ := H.outside
  have hh := H.formula.projected_relations (cols_sends H.block) H.scope (H.pencil hZ)
    (hd.trans (hz.ge.trans Set.inter_subset_right))
    (show s ∩ seen c Z ⊆ d ∪ ((s \ g) \ d) by rw [hz];grind)
    (hd.trans Set.sdiff_subset)
  have he := dim_shortened b (s \ g) ((s \ g) \ d)
  rw [Set.sdiff_sdiff_cancel_left hd] at he
  unfold readWidth at *;omega

theorem subtract_rank (H : FiveFinite a b c s P S T u g Q) (_hd : d ⊆ s \ g) :
    width b ((s \ g) \ d) + 5 ≤ ((s \ g) \ d).ncard + readWidth a S d := by
  obtain ⟨Z,hZ,_,hz⟩ := H.outside
  have ht := H.toFiveOuter.on_subset d
  let t := (s \ g) \ d
  have he : s \ d ∩ seen c Z = t := by unfold t;rw [← hz];grind
  have hh := H.formula.projected_relations
    (cols_sends (show omitOn a S d ≤ byCols P from inf_le_left.trans H.block)) ht (H.pencil hZ)
    (he.ge.trans Set.inter_subset_right)
    (show s \ d ∩ seen c Z ⊆ t ∪ ∅ by rw [he,Set.union_empty])
    (he.ge.trans Set.inter_subset_left)
  have he' : perp (hull b ∅) = ⊤ := by simp [hull,perp]
  rw [he',read_top] at hh
  have := H.full
  have h₀ : readWidth a S (s \ g) ≤ readWidth a (omitOn a S d) t + readWidth a S d :=
    read_drop _ _ _ _
  unfold t at *;omega

end FiveFinite

theorem FiveFour.visible (H : FiveFour a b c s P S T u g Q d)
    (he : FiveFour a b c s P S T u g Q e) (h : FiveFour.Blind a P Q e)
    (hd : Disjoint d e) :
    3 ≤ readWidth b (perp (hull b ((s \ g) \ (d ∪ e)))) d := by
  have hh := H.rank_low he h
  have ht := H.add_rank he.finite_sub
  have hu := H.subtract_rank (Set.union_subset H.finite_sub he.finite_sub)
  have hm := (H.tight H.large).2.2.1
  have hv := Set.ncard_sdiff_add_ncard_of_subset (Set.union_subset H.finite_sub he.finite_sub)
  rw [Set.ncard_union_eq hd] at hv
  have h₁ := H.four_size
  have h₂ := he.four_size
  have h₃ := he.rank3
  have heq : ((s \ g) \ e) \ ((s \ g) \ (d ∪ e)) = d := by
    have := H.finite_sub
    have := Set.disjoint_left.mp hd
    grind
  have h₄ := dim_shortened b ((s \ g) \ e) ((s \ g) \ (d ∪ e))
  rw [heq] at h₄
  unfold readWidth;omega

namespace FiveOuter

omit [Fintype I] in
theorem output_span (h : Shape P S) (hy : Y ≠ 0)
    (hl : ∀ X ∈ S, X * Y ∈ byCols L) : P ≤ L := by
  obtain ⟨i,j,hij⟩ : ∃ i j, Y i j ≠ 0 := by
    by_contra! h
    exact hy (Matrix.ext h)
  let v := Yᵀ j
  have hv : v ≠ 0 := fun h => hij (congrFun h i)
  intro x hx
  have ho : dy x (Pi.single i (1:F₃)) ∈ byCols P := dy_cols hx _
  rw [← shape_span h (finrank_span_singleton hv)] at ho
  obtain ⟨X,hX,U,hU,he⟩ := mem_sup.mp ho
  have heq : (Y i j) • x = (X * Y)ᵀ j := by
    funext k
    have hu : (U * Y) k j = 0 := (mem_rows.mp hU.2 k) _ (mem_span_singleton_self v)
    have hh := congrArg (fun A : M F₃ => (A * Y) k j) he
    simp only [Matrix.add_mul,Matrix.add_apply,hu,add_zero,dy,vecMulVec_mul,single_one_vecMul,
      vecMulVec_apply] at hh
    exact (mul_comm _ _).trans hh.symm
  exact (L.smul_mem_iff hij).mp (heq.symm ▸ (mem_cols.mp (hl X hX) j))

theorem extra_two (H : FiveOuter a b c s P S) (hh : Shape P S)
    (hl : finrank F₃ L = 1) (hd : 1 ≤ finrank F₃ (focus b s d)) (hZ : Z ∈ perp (byCols P))
    (hL : L ≤ P) (hi : i ∈ d) (hi' : i ∈ seen c Z) :
    2 ≤ readWidth c (perp (byCols L)) d := by
  obtain ⟨Y,hy,hy0⟩ := nonzero_of_dim hd
  obtain ⟨X,hx,hX⟩ : ∃ X ∈ S, X * Y ∉ byCols L := by
    by_contra! hn
    have := finrank_mono (output_span hh hy0 hn)
    rw [H.plane,hl] at this;omega
  have hm : X * Y ∈ hull c d := Panel.supported_output H.formula (fun i hi =>
    by_contra fun hn => hi.2 (mem_perp_hull.mp hy _ ⟨H.scope ⟨_,hx,hi.1⟩,hn⟩))
  have hs : byCols L ⊔ F₃ ∙ (X * Y) < byCols L ⊔ hull c d := by
    refine lt_of_le_not_ge (sup_le le_sup_left
      ((span_singleton_le_iff_mem _ _).mpr (mem_sup_right hm))) ?_
    intro h
    have h₀ : byCols L ⊔ F₃ ∙ (X * Y) ≤ byCols P :=
      sup_le (cols_sub hL) ((span_singleton_le_iff_mem _ _).mpr (cols_sends H.block hx Y))
    exact hi' (mem_perp'.mp hZ _ (h₀ (h (mem_sup_right (mem_hull c hi)))))
  have he := finrank_lt_finrank_of_lt hs
  rw [dim_extend hX,cols_dim,hl] at he
  have h₁ := read_sum c (perp (byCols L)) d
  have h₂ : perp (byCols L) ⊓ perp (hull c d) ≤ perp (byCols L ⊔ hull c d) :=
    le_perp.mp (sup_le (le_perp.mp inf_le_left) (le_perp.mp inf_le_right))
  have := finrank_mono h₂
  have := perp_dim (byCols L ⊔ hull c d)
  have h₃ := perp_dim (byCols L);rw [cols_dim,hl] at h₃
  omega

end FiveOuter

theorem FiveFour.independent (H : FiveFour a b c s P S T u g Q d)
    (he : FiveFour a b c s P S T u g Q e) (hd : Disjoint d e) :
    ¬ FiveFour.Blind a P Q e := by
  intro h
  have hh := H.visible he h hd
  have h₀ := H.propagate he h
  obtain ⟨X,hx,hx0,hX⟩ := h
  have hr := H.sees he hd h₀ hx hx0 hX
  have hs : seen a X ⊆ (s \ g) \ e := fun _ hi =>
    ⟨H.scope_eq.le ⟨X,hx,hi⟩,fun h => hi (mem_perp_hull.mp hX _ h)⟩
  let v := (s \ g) \ (d ∪ e)
  have heq : ((s \ g) \ e) \ v = d := by
    have := H.finite_sub
    have := Set.disjoint_left.mp hd
    unfold v;grind
  have ht := H.formula.read_orth
    (mem_span_singleton_self X)
    (cols_sends ((span_singleton_le_iff_mem _ _).mpr (cPart_le.mp (le_refl (cPart X))))) hs
    (heq.le.trans hr) (le_refl (perp (byCols (cPart X)))) (B := perp (hull b v))
    (fun Y hY W _ i hi => by rw [mem_perp_hull.mp hY _ hi,zero_mul])
  rw [heq] at ht
  have hp := (cPart_dim X).trans (pure_rows H.line inf_le_right _ hx hx0)
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show d.ncard ≠ 0 by rw [H.four_size];decide)
  obtain ⟨Z,hZ,hz⟩ := H.outside
  have hh' := H.toFiveOuter.extra_two H.shape hp H.one.ge (H.pencil hZ)
    (cPart_le.mpr hx.1) hi (hz.2.ge (H.finite_sub hi)).2
  have := H.four_size
  unfold v at *;omega

namespace FiveFour

theorem transverse (H : FiveFour a b c s P S T u g Q d) (h : ¬ Blind a P Q d) :
    finrank F₃ (omitOn a S d ⊔ rectangle P Q : Family F₃) = 4 ∧
    rightDirs (omitOn a S d ⊔ rectangle P Q) = ⊤ := by
  let L := omitOn a S d ⊔ rectangle P Q
  have hh : omitOn a S d ⊓ rectangle P Q = ⊥ :=
    eq_bot_iff.mpr fun X hx => by_contra fun hn => h ⟨X,hx.2,hn,hx.1.2⟩
  have he := finrank_sup_add_finrank_inf_eq (omitOn a S d) (rectangle P Q)
  rw [H.private_dim,H.pencil_dim,hh,finrank_bot] at he
  have hv : finrank F₃ L = 4 := by unfold L;omega
  have hl : L ≤ S := sup_le inf_le_left H.sub_pencil
  refine ⟨hv,Submodule.eq_top_of_finrank_eq ?_⟩
  rw [H.shape.wide hl hv.ge,dimV]

theorem rank1 (H : FiveFour a b c s P S T u g Q d) (h : ¬ Blind a P Q d)
    (hy : Y ∈ focus b s d) (hy0 : Y ≠ 0) : Y.rank = 1 := by
  let L := omitOn a S d
  let R := rightDirs L
  have hw : L ≤ byRows R := right_min.mp le_rfl
  have hdim := H.private_dim
  have hr : 2 ≤ finrank F₃ R := by
    by_contra! hsmall
    have hc : finrank F₃ L ≤ 2 * finrank F₃ R := rect_bound H.plane (inf_le_left.trans H.block)
    change finrank F₃ L = 2 at hdim
    have hr : finrank F₃ R = 1 := by omega
    have hR : L ⊔ rectangle P Q ≤ byRows (R ⊔ Q) :=
      sup_le (hw.trans (rows_sub le_sup_left)) (inf_le_right.trans (rows_sub le_sup_right))
    have hu := right_min.mpr hR
    rw [show rightDirs (L ⊔ rectangle P Q) = ⊤ from (H.transverse h).2] at hu
    have := finrank_mono hu
    rw [finrank_top,dimV] at this
    have hj := dim_join R Q; rw [hr,H.line] at hj
    have hq := H.line
    omega
  have hh : Y.rank ≤ finrank F₃ (normal R) := rank_le_cols (H.toFiveOuter.focus_cols d hy)
  have := rank_nonzero hy0
  have he : finrank F₃ R + finrank F₃ (normal R) = 3 := normal_dim R
  omega

theorem vanish (H : FiveFour a b c s P S T u g Q d) (hy : Y ∈ focus b s d)
    (hx : X ∈ omitOn a S d) : X * Y = 0 := by
  have hh : X ∈ perp (byCols (normal (rightDirs (omitOn a S d)))) := by
    rw [perp_cols,normal_normal]
    exact right_min.mp le_rfl hx
  exact perp_cols_mul hh (H.toFiveOuter.focus_cols d hy)

theorem normalized (H : FiveFour a b c s P S T u g Q d) (h : ¬ Blind a P Q d)
    (hz : z ∈ Q) (hz0 : z ≠ 0) : ∃ x v : V F₃, z ⬝ᵥ x = 1 ∧ v ≠ 0 ∧ dy x v ∈ focus b s d := by
  obtain ⟨Y,hy,hy0⟩ := nonzero_of_dim H.one.ge
  obtain ⟨x,v,hx,hv,rfl⟩ := as_dy (H.rank1 h hy hy0)
  have he : z ⬝ᵥ x ≠ 0 := by
    intro hn
    have hh : rectangle P Q ≤ byRows (normal (F₃ ∙ x)) := by
      refine inf_le_right.trans (rows_sub ?_)
      rw [← Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hz)
        ((finrank_span_singleton hz0).trans H.line.symm)]
      refine (span_singleton_le_iff_mem _ _).mpr (normal_mem.mpr ?_)
      intro y hy
      obtain ⟨u,rfl⟩ := mem_span_singleton.mp hy
      rw [dotProduct_smul,hn,smul_zero]
    have hu : omitOn a S d ≤ byRows (normal (F₃ ∙ x)) := by
      have hh := (dy_cols_iff hv).mp (H.toFiveOuter.focus_cols d hy)
      have hl := cols_sub ((span_singleton_le_iff_mem _ _).mpr hh)
      rw [← perp_cols]
      exact (le_perp.mp ((show byCols (F₃ ∙ x) ≤ _ from hl).trans (by
        rw [← perp_rows];exact perp_anti (right_min.mp le_rfl))))
    have := finrank_mono (right_min.mpr (sup_le hu hh))
    rw [(H.transverse h).2,finrank_top,dimV,plane_normal (finrank_span_singleton hx)] at this
    omega
  let k := z ⬝ᵥ x
  refine ⟨k⁻¹ • x,k • v,?_,smul_ne_zero he hv,?_⟩
  · rw [dotProduct_smul,smul_eq_mul,inv_mul_cancel₀ he]
  have hxy : dy (k⁻¹ • x) (k • v) = dy x v := by
    ext i j
    rw [dy,dy,vecMulVec_apply,vecMulVec_apply,Pi.smul_apply,Pi.smul_apply,
      smul_eq_mul,smul_eq_mul,mul_mul_mul_comm,inv_mul_cancel₀ he,one_mul]
  rwa [hxy]

end FiveFour

structure FiveSlope (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (S T : Family F₃) (u g : Set I) (Q : Lines F₃) (d : Set I) (z x y : V F₃) : Prop
    extends FiveFour a b c s P S T u g Q d where
  z_mem : z ∈ Q
  factor : z ⬝ᵥ x = 1
  row : y ≠ 0
  input : dy x y ∈ focus b s d

theorem FiveFour.slope (H : FiveFour a b c s P S T u g Q d)
    (he : FiveFour a b c s P S T u g Q e) (hd : Disjoint d e)
    (hz : z ∈ Q) (hz0 : z ≠ 0) : ∃ x y, FiveSlope a b c s P S T u g Q d z x y := by
  obtain ⟨x,y,hx,hy,hxy⟩ := H.normalized (he.independent H hd.symm) hz hz0
  exact ⟨x,y,H,hz,hx,hy,hxy⟩

namespace FiveSlope

abbrev regular (b : I → M F₃) (d : Set I) (x y : V F₃) := d ∩ seen b (dy x y)

theorem z_ne (H : FiveSlope a b c s P S T u g Q d z x y) : z ≠ 0 := by
  intro hn
  have hh := H.factor
  rw [hn,zero_dotProduct] at hh
  exact zero_ne_one hh

theorem x_ne (H : FiveSlope a b c s P S T u g Q d z x y) : x ≠ 0 := by
  intro hn
  have hh := H.factor
  rw [hn,dotProduct_zero] at hh
  exact zero_ne_one hh

theorem row_product (H : FiveSlope a b c s P S T u g Q d z x y) (p : V F₃) :
    dy p z * dy x y = dy p y := by
  ext i j
  rw [dy,dy,dy,vecMulVec_mul,vecMul_vecMulVec,H.factor,one_smul]

theorem supported (H : FiveSlope a b c s P S T u g Q d z x y)
    (hi : i ∈ s) (hb : i ∈ seen b (dy x y)) : i ∈ regular b d x y :=
  ⟨by_contra fun hn => hb (mem_perp_hull.mp H.input _ ⟨hi,hn⟩),hb⟩

theorem spans (H : FiveSlope a b c s P S T u g Q d z x y)
    (hx : X ∈ omitOn a S (regular b d x y)) : X *ᵥ x = 0 := by
  have he : X * dy x y ∈ hull c ∅ := by
    refine Panel.supported_output H.formula (fun i hi => ?_)
    exact False.elim (hi.1 (mem_perp_hull.mp hx.2 _ (H.supported (H.scope ⟨X,hx.1,hi.1⟩) hi.2)))
  have he' : X * dy x y = 0 := by simpa [hull] using he
  rw [columns_killed] at he'
  rw [cPart_dy H.row] at he'
  exact he' (mem_span_singleton_self x)

theorem long (H : FiveSlope a b c s P S T u g Q d z x y) :
    3 ≤ (regular b d x y).ncard := by
  let t := regular b d x y
  have ht : t ⊆ d := Set.inter_subset_left
  have hf : focus b s d ≤ focus b s t := by
    have hh := H.input
    have h₀ : dy x y ≠ 0 := by
      intro h
      have := dy_rank H.x_ne H.row
      rw [h,rank_zero] at this
      contradiction
    rw [← Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hh)
      ((finrank_span_singleton h₀).trans H.one.symm)]
    refine (span_singleton_le_iff_mem _ _).mpr (mem_perp_hull.mpr ?_)
    intro i hi
    exact by_contra fun h => hi.2 (H.supported hi.1 h)
  have he := H.packet.lift ht
  have := finrank_mono hf
  have hr : 2 ≤ readWidth a S t := by
    by_contra! hsmall
    have := H.toFiveOuter.reduced (ht.trans H.packet.out) H.shape (Nat.le_of_lt_succ hsmall)
    have := dim_perp_hull b (s \ t)
    have := finrank_mono hf
    have := H.one
    unfold focus at *;omega
  have := H.one
  unfold t at *;omega

theorem relation (H : FiveSlope a b c s P S T u g Q d z x y)
    (hz : ∀ X ∈ S, trace (X * dy x y * Z) = 0) :
    words b d (dy x y) * words c d Z ∈ ann (S.map (words a d)) := by
  apply mem_ann.mpr
  rintro _ ⟨X,hx,rfl⟩
  have he := (H.computes hx).words_dot (dy x y) Z
  rw [hz X hx] at he
  rw [← he,dotProduct,dotProduct]
  let i : d → s := fun i => ⟨i.val,H.packet.out i.property⟩
  refine Fintype.sum_of_injective i (fun x y h => Subtype.ext (congrArg (fun z : s => z.val) h))
    _ _ ?_ ?_
  · intro j hj
    have hh : j.val ∉ d := fun hn => hj ⟨⟨j.val,hn⟩,rfl⟩
    rw [show words b s (dy x y) j = 0 from mem_perp_hull.mp H.input _ ⟨j.property,hh⟩,zero_mul]
  intro j
  change _ * _ * _ = trace (b j * dy x y) * (trace (a j * X) * trace (c j * Z))
  rw [mul_assoc,mul_comm (words c d Z j)]
  rfl

theorem equal (H : FiveSlope a b c s P S T u g Q d z x y) (hZ : Z ∈ T)
    (hz : d ⊆ seen c Z) (hY : ∀ X ∈ S, trace (X * dy x y * Y) = 0)
    (hi : i ∈ regular b d x y) (hj : j ∈ regular b d x y) :
    trace (c i * Z) * trace (c j * Y) = trace (c j * Z) * trace (c i * Y) := by
  let w := words b d (dy x y) * words c d Z
  have hw : w ∈ ann (S.map (words a d)) :=
    H.relation fun _ hx => mem_perp'.mp (H.pencil hZ) _ (cols_sends H.block hx _)
  have hn : w ≠ 0 := fun h => mul_ne_zero hi.2 (hz hi.1) (congrFun h ⟨_,hi.1⟩)
  have hd : finrank F₃ (ann (S.map (words a d))) = 1 := by
    have hh := ann_dim (S.map (words a d))
    rw [Set.fintypeCard_eq_ncard,H.four_size] at hh
    have := H.rank3
    unfold readWidth at *;omega
  have hu := H.relation hY
  rw [← Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hw)
    ((finrank_span_singleton hn).trans hd.symm)] at hu
  obtain ⟨v,hv⟩ := mem_span_singleton.mp hu
  have he (k) (hk : k ∈ regular b d x y) : trace (c k * Y) = v * trace (c k * Z) := by
    apply mul_left_cancel₀ hk.2
    rw [mul_left_comm]
    exact (congrFun hv ⟨_,hk.1⟩).symm
  rw [he i hi,he j hj];ring

theorem constant (H : FiveSlope a b c s P S T u g Q d z x y) (hZ : Z ∈ T)
    (hz : d ⊆ seen c Z) (hr : y ⬝ᵥ r = 0) :
    ∃ p : V F₃, ∀ i ∈ regular b d x y, c i *ᵥ r = trace (c i * Z) • p := by
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero
    (show (regular b d x y).ncard ≠ 0 from (Nat.ne_zero_of_lt H.long))
  refine ⟨(trace (c i * Z))⁻¹ • (c i *ᵥ r),fun j hj => ?_⟩
  funext k
  let e : V F₃ := Pi.single k 1
  have he := H.equal hZ hz (Y := dy r e) (fun X _ => by
    rw [Matrix.mul_assoc,dy,dy,vecMulVec_mul,vecMul_vecMulVec,hr,zero_smul,vecMulVec_zero,
      Matrix.mul_zero,trace_zero]) hi hj
  rw [dy,mul_vecMulVec,mul_vecMulVec,trace_vecMulVec,trace_vecMulVec] at he
  unfold e at he
  rw [dotProduct_single_one,dotProduct_single_one] at he
  apply mul_left_cancel₀ (hz hi.1)
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    mul_left_comm (trace (c i * Z)),mul_inv_cancel_left₀ (hz hi.1)]
  exact he

end FiveSlope

namespace FiveFinite

def shift (c : I → M F₃) (Y Z : M F₃) (r p q : V F₃) (i : I) :=
  c i *ᵥ r - trace (c i * Y) • p - trace (c i * Z) • q

/-- Subtract an arbitrary vector valued function of the two discarded output coordinates. -/
structure Shift (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (S T : Family F₃) (u g : Set I) (Q : Lines F₃) (r : V F₃) (C : I → V F₃) : Prop
    extends FiveFinite a b c s P S T u g Q where
  nonzero : r ≠ 0
  projected : ∃ Y ∈ T, ∃ Z ∈ T, ∃ p q, C = shift c Y Z r p q

end FiveFinite

section

open FiveFinite

variable {x' y' : V F₃}

theorem FiveSlope.shifted (H : FiveSlope a b c s P S T u g Q d z x y)
    (he : FiveSlope a b c s P S T u g Q e z x' y') (hd : Disjoint d e) :
    ∃ r C, Shift a b c s P S T u g Q r C ∧
      (∀ i ∈ regular b d x y, C i = 0) ∧ (∀ i ∈ regular b e x' y', C i = 0) := by
  obtain ⟨Y,hY,_,hy⟩ := he.seq
  obtain ⟨Z,hZ,_,hz⟩ := H.seq
  obtain ⟨r,hr,hr0⟩ := nonzero_of_dim (A := normal (F₃ ∙ y ⊔ F₃ ∙ y')) (by
    have := normal_dim (F₃ ∙ y ⊔ F₃ ∙ y')
    have := dim_join (F₃ ∙ y) (F₃ ∙ y')
    rw [finrank_span_singleton H.row,finrank_span_singleton he.row] at this
    omega)
  obtain ⟨p,hp⟩ := H.constant hY (fun i hi =>
    (hy.ge ⟨H.packet.out hi,Set.disjoint_left.mp hd hi⟩).2)
    ((dotProduct_comm _ _).trans (normal_mem.mp hr y (mem_sup_left (mem_span_singleton_self _))))
  obtain ⟨q,hq⟩ := he.constant hZ (fun i hi =>
    (hz.ge ⟨he.packet.out hi,Set.disjoint_left.mp hd.symm hi⟩).2)
    ((dotProduct_comm _ _).trans (normal_mem.mp hr y' (mem_sup_right (mem_span_singleton_self _))))
  refine ⟨r,shift c Y Z r p q,⟨H.toFiveFinite,hr0,Y,hY,Z,hZ,p,q,rfl⟩,?_,?_⟩
  · intro i hi
    have hn : trace (c i * Z) = 0 := by_contra fun h => (hz.le ⟨H.packet.out hi.1,h⟩).2 hi.1
    rw [shift,hp i hi,hn,zero_smul,sub_self,sub_zero]
  intro i hi
  have hn : trace (c i * Y) = 0 := by_contra fun h => (hy.le ⟨he.packet.out hi.1,h⟩).2 hi.1
  rw [shift,hq i hi,hn,zero_smul,sub_zero,sub_self]

namespace FiveFinite.Shift

variable {C : I → V F₃}

theorem pullback (H : Shift a b c s P S T u g Q r C) (v : V F₃) :
    ∃ Z : M F₃, (∀ i, trace (c i * Z) = C i ⬝ᵥ v) ∧
      ∀ X ∈ S, ∀ Y : M F₃, trace (X * Y * Z) = (X *ᵥ (Y *ᵥ r)) ⬝ᵥ v := by
  obtain ⟨A,hA,B,hB,p,q,rfl⟩ := H.projected
  refine ⟨dy r v - (p ⬝ᵥ v) • A - (q ⬝ᵥ v) • B,fun i => ?_,fun X hX Y => ?_⟩
  · rw [Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,trace_sub,trace_sub,
      trace_smul,trace_smul,dy,mul_vecMulVec,trace_vecMulVec,shift,sub_dotProduct,
      sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,
      smul_eq_mul,smul_eq_mul,mul_comm (p ⬝ᵥ v),mul_comm (q ⬝ᵥ v)]
  rw [Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,trace_sub,trace_sub,
    trace_smul,trace_smul,dy,mul_vecMulVec,trace_vecMulVec,
    mem_perp'.mp (H.pencil hA) _ (cols_sends H.block hX Y),
    mem_perp'.mp (H.pencil hB) _ (cols_sends H.block hX Y),
    smul_zero,smul_zero,sub_zero,sub_zero,mulVec_mulVec]

theorem eval (H : Shift a b c s P S T u g Q r C) (hX : X ∈ S) (Y : M F₃) (v : V F₃) :
    (X *ᵥ (Y *ᵥ r)) ⬝ᵥ v =
      ∑ i, trace (a i * X) * trace (b i * Y) * (C i ⬝ᵥ v) := by
  obtain ⟨U,hu,h⟩ := H.pullback v
  rw [← h _ hX,H.formula]
  simp_rw [hu]

theorem lifting (H : Shift a b c s P S T u g Q r C)
    (hZ : Z ∈ T) (hz : s ∩ seen c Z = s \ g) (hx : X ∈ rectangle P Q)
    {v : V F₃} (hv : v ᵥ* X = 0) : ∃ U ∈ S, ∀ i ∈ s \ g,
      trace (c i * Z) * trace (a i * U) = trace (a i * X) * (C i ⬝ᵥ v) := by
  obtain ⟨W,hw,h⟩ := H.pullback v
  have hh : words a (s \ g) X * words c (s \ g) W ∈ rawWord a c S (s \ g) Z := by
    rw [H.short hZ hz]
    refine mem_ann.mpr ?_
    rintro _ ⟨Y,rfl⟩
    rw [dotProduct_comm]
    convert ((H.formula.computes H.scope_eq.le hx).words_dot Y W).trans
      ((h X (H.sub_pencil hx) Y).trans ?_) using 3
    rw [dotProduct_comm,dotProduct_mulVec,hv,zero_dotProduct]
  obtain ⟨_,⟨U,hU,rfl⟩,he⟩ := hh
  refine ⟨U,hU,fun i hi => ?_⟩
  rw [← hw]
  exact congrFun he ⟨_,hi⟩

end FiveFinite.Shift

end

open FiveFinite FiveSlope

variable {x' y' z' x₁ x₂ y₁ y₂ : V F₃} {C : I → V F₃}

namespace FiveFinite.Shift

theorem at_point (H : Shift a b c s P S T u g Q r C) (hi : i ∈ s \ g) (hc : C i ≠ 0) :
    ∃ X ∈ rectangle P Q, ∃ v : V F₃, v ᵥ* X = 0 ∧ trace (a i * X) * (C i ⬝ᵥ v) ≠ 0 := by
  by_contra! h
  have hh (X) (hx : X ∈ rectangle P Q) (ha : i ∈ seen a X) :
      cPart X = F₃ ∙ C i := by
    have hu : C i ∈ cPart X := by
      rw [← normal_normal (cPart X),normal_mem]
      intro v hv
      have he : v ᵥ* X = 0 := by
        funext j
        rw [vecMul]
        exact normal_mem.mp hv _ (mem_cols.mp (cPart_le.mp le_rfl) j)
      exact (mul_eq_zero.mp (h X hx v he)).resolve_left ha
    have hr := pure_rows H.line inf_le_right _ hx (by
      intro h;exact ha (by rw [h,Matrix.mul_zero,trace_zero]))
    exact (Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hu)
      ((finrank_span_singleton hc).trans ((cPart_dim _).trans hr).symm)).symm
  obtain ⟨X,hx,ha⟩ := H.scope_eq.ge hi
  obtain ⟨Y,hy,hxy⟩ := pair_inside H.pencil_dim.ge hx (by
    intro h;exact ha (by rw [h,Matrix.mul_zero,trace_zero]))
  have h₁ : X ∈ byCols (F₃ ∙ C i) := cPart_le.mp (hh X hx ha).le
  have h₂ : Y ∈ byCols (F₃ ∙ C i) := by
    by_cases h : i ∈ seen a Y
    · exact cPart_le.mp (hh Y hy h).le
    have h' : i ∈ seen a (X + Y) := by
      intro hn
      rw [Matrix.mul_add,trace_add,show trace (a i * Y) = 0 from not_not.mp h,add_zero] at hn
      exact ha hn
    simpa using sub_mem (cPart_le.mp (hh _ (add_mem hx hy) h').le) h₁
  have hl : rectangle P Q ≤ byCols (F₃ ∙ C i) := by
    rw [← hxy.basis H.pencil_dim hx hy]
    exact sup_le ((span_singleton_le_iff_mem _ _).mpr h₁) ((span_singleton_le_iff_mem _ _).mpr h₂)
  obtain ⟨z,hz,hz0⟩ := nonzero_of_dim (A := Q) H.line.ge
  have := finrank_mono (show P ≤ F₃ ∙ C i from fun p hp =>
    (dy_cols_iff hz0).mp (hl (dy_rect hp hz)))
  rw [H.plane,finrank_span_singleton hc] at this;omega

theorem nonempty (H : Shift a b c s P S T u g Q r C) :
    ∃ i ∈ s \ g, C i ≠ 0 := by
  by_contra! h
  have hh (X) (hx : X ∈ rectangle P Q) (Y : M F₃) : X *ᵥ (Y *ᵥ r) = 0 := by
    refine zero_of_dot fun v => ?_
    rw [H.eval (H.sub_pencil hx)]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ seen a X
    · rw [h i (H.scope_eq.le ⟨X,hx,hi⟩),zero_dotProduct,mul_zero]
    rw [show trace (a i * X) = 0 from not_not.mp hi,zero_mul,zero_mul]
  obtain ⟨p,hp,hp0⟩ := nonzero_of_dim (A := P) (by rw [H.plane];decide)
  obtain ⟨q,hq,hq0⟩ := nonzero_of_dim H.line.ge
  obtain ⟨y,hy⟩ : ∃ y, y ⬝ᵥ r ≠ 0 := by
    by_contra! h
    exact H.nonzero (zero_of_dot fun v => (dotProduct_comm _ _).trans (h v))
  obtain ⟨x,hx⟩ : ∃ x, q ⬝ᵥ x ≠ 0 := by
    by_contra! h
    exact hq0 (zero_of_dot h)
  have hv := hh _ (dy_rect hp hq) (dy x y)
  rw [mulVec_mulVec,dy,dy,vecMulVec_mul,vecMul_vecMulVec] at hv
  obtain ⟨j,hj⟩ : ∃ j, p j ≠ 0 := by
    by_contra! h
    exact hp0 (funext h)
  have he := congrFun hv j
  rw [mulVec,dotProduct] at he
  unfold dotProduct at hx hy
  simp [vecMulVec_apply,dotProduct,mul_assoc,← Finset.mul_sum,mul_ne_zero hj
    (mul_ne_zero hx hy)] at he

end FiveFinite.Shift

namespace FiveSlope

theorem allowed (H : FiveSlope a b c s P S T u g Q d z x y) :
    omitOn a S d ≤ byRows (normal (F₃ ∙ x)) := by
  intro X hx
  have he := columns_killed.mp (H.vanish H.input hx)
  rw [cPart_dy H.row] at he
  have hw : X *ᵥ x = 0 := he (mem_span_singleton_self _)
  exact zero_at_vector hw

theorem no_overlap (H : FiveSlope a b c s P S T u g Q d z x y)
    (he : FiveSlope a b c s P S T u g Q e z x' y') (hd : Disjoint d e)
    (hx : X ∈ omitOn a S d) (hx' : X ∈ omitOn a S e) : X = 0 := by
  obtain ⟨Y,hY,_,hy⟩ := H.seq
  obtain ⟨Z,hZ,_,hz⟩ := H.outside
  have hu : words c (s \ g) Z * words a (s \ g) X ∈ rawWord a c (rectangle P Q) (s \ g) Y :=
    (H.onto hZ hz hY hy).ge ⟨_,⟨X,hx,rfl⟩,rfl⟩
  obtain ⟨_,⟨U,hU,rfl⟩,hh⟩ := hu
  have hn : U = 0 := by
    by_contra hn
    refine H.independent he.toFiveFour hd ⟨U,hU,hn,mem_perp_hull.mpr ?_⟩
    intro i hi
    have hh' : i ∈ seen c Y := (hy.ge ⟨he.packet.out hi,Set.disjoint_left.mp hd.symm hi⟩).2
    exact (mul_eq_zero.mp ((congrFun hh ⟨_,he.finite_sub hi⟩).trans
      (mul_eq_zero_of_right _ (mem_perp_hull.mp hx'.2 _ hi)))).resolve_left hh'
  rw [hn,map_zero,map_zero] at hh
  have h₀ : X ∈ omitOn a S (s \ g) := by
    refine ⟨hx.1,mem_perp_hull.mpr fun i hi => ?_⟩
    exact (mul_eq_zero.mp (congrFun hh.symm ⟨_,hi⟩)).resolve_left (hz.ge hi).2
  have h₁ : readWidth a S (s \ g) + finrank F₃ (omitOn a S (s \ g)) = 5 :=
    (read_sum _ _ _).trans H.dim
  rw [H.toFiveFinite.full] at h₁
  rw [Submodule.finrank_eq_zero.mp
    (show finrank F₃ (omitOn a S (s \ g)) = 0 by omega)] at h₀
  exact h₀

theorem catches (H : FiveSlope a b c s P S T u g Q d z x y)
    (he : FiveSlope a b c s P S T u g Q e z x' y') (hd : Disjoint d e)
    (hX : X ∈ omitOn a S d) (he' : X ∈ omitOn a S (regular b e x' y')) : X = 0 := by
  obtain ⟨Y,hY,_,hy⟩ := H.seq
  obtain ⟨Z,hZ,_,hz⟩ := H.outside
  have hu : words c (s \ g) Z * words a (s \ g) X ∈ rawWord a c (rectangle P Q) (s \ g) Y :=
    (H.onto hZ hz hY hy).ge ⟨_,⟨X,hX,rfl⟩,rfl⟩
  obtain ⟨_,⟨U,hU,rfl⟩,hh⟩ := hu
  have hk : U *ᵥ x' = 0 := by
    refine he.spans ⟨H.sub_pencil hU,mem_perp_hull.mpr ?_⟩
    intro i hi
    have hh' : i ∈ seen c Y := (hy.ge ⟨he.packet.out hi.1,Set.disjoint_left.mp hd.symm hi.1⟩).2
    exact (mul_eq_zero.mp ((congrFun hh ⟨_,he.finite_sub hi.1⟩).trans
      (mul_eq_zero_of_right _ (mem_perp_hull.mp he'.2 _ hi)))).resolve_left hh'
  have hn : U = 0 := by
    ext i j
    have hi : U i ∈ F₃ ∙ z := by
      rw [Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr H.z_mem)
        ((finrank_span_singleton H.z_ne).trans H.line.symm)]
      exact mem_rows.mp hU.2 _
    obtain ⟨v,hv⟩ := mem_span_singleton.mp hi
    have hw : U i ⬝ᵥ x' = 0 := congrFun hk i
    rw [← hv,smul_dotProduct,he.factor,smul_eq_mul,mul_one] at hw
    rw [hw,zero_smul] at hv
    exact congrFun hv.symm j
  rw [hn,map_zero,map_zero] at hh
  refine H.no_overlap he hd hX ⟨hX.1,mem_perp_hull.mpr fun i hi => ?_⟩
  exact (mul_eq_zero.mp (congrFun hh.symm ⟨_,he.finite_sub hi⟩)).resolve_left (hz.ge
    (he.finite_sub hi)).2

end FiveSlope

structure FiveMatch (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (S T : Family F₃) (u g : Set I) (Q : Lines F₃) (d e : Set I)
    (z x y x' y' r : V F₃) (C : I → V F₃) : Prop
    extends Shift a b c s P S T u g Q r C where
  left : FiveSlope a b c s P S T u g Q d z x y
  right : FiveSlope a b c s P S T u g Q e z x' y'
  away : Disjoint d e
  zeros : ∀ i ∈ regular b d x y, C i = 0
  zeros' : ∀ i ∈ regular b e x' y', C i = 0

namespace FiveMatch

theorem turn (H : FiveMatch a b c s P S T u g Q d e z x y x' y' r C) :
    FiveMatch a b c s P S T u g Q e d z x' y' x y r C :=
  ⟨H.toShift,H.right,H.left,H.away.symm,H.zeros',H.zeros⟩

abbrev core (a b : I → M F₃) (S : Family F₃) (d e : Set I) (x y x' y' : V F₃) :=
  omitOn a S (regular b d x y ∪ regular b e x' y')

theorem spot (H : FiveMatch a b c s P S T u g Q d e z x y x' y' r C)
    (hx : X ∈ core a b S d e x y x' y') (hx0 : X ≠ 0) :
    ∃ i ∈ d, i ∈ seen a X ∧ i ∉ regular b d x y := by
  by_contra! h
  have hl := perp_anti (hull_mono a (Set.subset_union_left (s := regular b d x y)
    (t := regular b e x' y')))
  exact hx0 (H.left.catches H.right H.away ⟨hx.1,mem_perp_hull.mpr fun i hi =>
    by_contra fun hn => hn (mem_perp_hull.mp (hl hx.2) i (h i hi hn))⟩
    ⟨hx.1,perp_anti (hull_mono a Set.subset_union_right) hx.2⟩)

theorem transformed (H : FiveMatch a b c s P S T u g Q d e z x y x' y' r C)
    (hZ : Z ∈ T) (hz : s ∩ seen c Z = s \ g) (hx : X ∈ rectangle P Q)
    {v : V F₃} (hv : v ᵥ* X = 0) : ∃ U ∈ core a b S d e x y x' y', ∀ i ∈ s \ g,
      trace (c i * Z) * trace (a i * U) = trace (a i * X) * (C i ⬝ᵥ v) := by
  obtain ⟨U,hU,hu⟩ := H.lifting hZ hz hx hv
  refine ⟨U,⟨hU,mem_perp_hull.mpr ?_⟩,hu⟩
  intro i hi
  have hh : i ∈ s \ g := hi.elim (fun h => H.left.finite_sub h.1)
    (fun h => H.right.finite_sub h.1)
  have he := hu i hh
  rw [hi.elim (H.zeros i) (H.zeros' i),zero_dotProduct,mul_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (hz.ge hh).2

theorem present (H : FiveMatch a b c s P S T u g Q d e z x y x' y' r C)
    (hi : i ∈ s \ g) (hC : C i ≠ 0) :
    i ∈ active a (core a b S d e x y x' y') := by
  obtain ⟨Z,hZ,_,hz⟩ := H.outside
  obtain ⟨X,hx,v,hv,h⟩ := H.at_point hi hC
  obtain ⟨U,hU,hu⟩ := H.transformed hZ hz hx hv
  exact ⟨U,hU,fun hn => h ((hu i hi).symm.trans (mul_eq_zero_of_right _ hn))⟩

theorem hole (H : FiveMatch a b c s P S T u g Q d e z x y x' y' r C) :
    ∃ i ∈ d, d = insert i (regular b d x y) ∧ C i ≠ 0 ∧
      ∀ X ∈ core a b S d e x y x' y', trace (a i * X) = 0 → X = 0 := by
  obtain ⟨j,hj,hC⟩ := H.nonempty
  obtain ⟨Z,hZ,_,hz⟩ := H.outside
  obtain ⟨X,hx,v,hv,h⟩ := H.at_point hj hC
  obtain ⟨U,hU,hu⟩ := H.transformed hZ hz hx hv
  have hU0 : U ≠ 0 := by
    intro hn
    have := hu j hj
    rw [hn,Matrix.mul_zero,trace_zero,mul_zero] at this
    exact h this.symm
  obtain ⟨i,hi,hiU,hi'⟩ := H.spot hU hU0
  have he : d = insert i (regular b d x y) := by
    refine (Set.eq_of_subset_of_ncard_le (Set.insert_subset hi Set.inter_subset_left) ?_).symm
    rw [Set.ncard_insert_of_notMem hi',H.left.four_size]
    have := H.left.long
    omega
  refine ⟨i,hi,he,fun hn => ?_,fun V hV hv => ?_⟩
  · have hh := hu i (H.left.finite_sub hi)
    rw [hn,zero_dotProduct,mul_zero] at hh
    exact mul_ne_zero (hz.ge (H.left.finite_sub hi)).2 hiU hh
  by_contra hn
  obtain ⟨k,hk,hk',hkk⟩ := H.spot hV hn
  rw [he] at hk
  exact hk' ((hk.resolve_right hkk : k = i) ▸ hv)

end FiveMatch

section

open FiveMatch

structure FiveCore (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (S T : Family F₃) (u g : Set I) (Q : Lines F₃) (d e : Set I)
    (z x y x' y' r : V F₃) (C : I → V F₃) (W : M F₃) : Prop
    extends FiveMatch a b c s P S T u g Q d e z x y x' y' r C where
  member : W ∈ core a b S d e x y x' y'
  nonzero_W : W ≠ 0

variable {W : M F₃}

theorem FiveMatch.exists_core (H : FiveMatch a b c s P S T u g Q d e z x y x' y' r C) :
    ∃ W, FiveCore a b c s P S T u g Q d e z x y x' y' r C W := by
  obtain ⟨i,hi,hC⟩ := H.nonempty
  obtain ⟨X,hx,h⟩ := H.present hi hC
  exact ⟨X,H,hx,fun hX => h (by rw [hX,Matrix.mul_zero,trace_zero])⟩

namespace FiveCore

theorem swap (H : FiveCore a b c s P S T u g Q d e z x y x' y' r C W) :
    FiveCore a b c s P S T u g Q e d z x' y' x y r C W := by
  refine ⟨H.turn,?_,H.nonzero_W⟩
  rw [core,Set.union_comm]
  exact H.member

theorem vacant (H : FiveCore a b c s P S T u g Q d e z x y x' y' r C W) :
    W *ᵥ x = 0 := H.left.spans ⟨H.member.1,perp_anti (hull_mono a Set.subset_union_left) H.member.2⟩

theorem single (H : FiveCore a b c s P S T u g Q d e z x y x' y' r C W)
    (hX : X ∈ core a b S d e x y x' y') : X ∈ F₃ ∙ W := by
  obtain ⟨i,_,_,_,hi⟩ := H.hole
  have hw : trace (a i * W) ≠ 0 := fun h => H.nonzero_W (hi _ H.member h)
  let v := trace (a i * X) / trace (a i * W)
  have he : X - v • W = 0 := hi _ (sub_mem hX (smul_mem _ _ H.member)) (by
    rw [Matrix.mul_sub,trace_sub,Matrix.mul_smul,trace_smul,smul_eq_mul,div_mul_cancel₀ _ hw,
      sub_self])
  exact mem_span_singleton.mpr ⟨v,(sub_eq_zero.mp he).symm⟩

theorem detect (H : FiveCore a b c s P S T u g Q d e z x y x' y' r C W)
    (hi : i ∈ s \ g) : i ∈ seen a W ↔ C i ≠ 0 := by
  constructor
  · intro hn h
    obtain ⟨j,hj,hC⟩ := H.nonempty
    obtain ⟨Z,hZ,_,hz⟩ := H.outside
    obtain ⟨X,hx,v,hv,hv'⟩ := H.at_point hj hC
    obtain ⟨U,hU,hu⟩ := H.transformed hZ hz hx hv
    obtain ⟨w,rfl⟩ := mem_span_singleton.mp (H.single hU)
    have hh := hu i hi
    rw [h,zero_dotProduct,mul_zero,Matrix.mul_smul,trace_smul,smul_eq_mul] at hh
    have hw := (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (hz.ge hi).2)).resolve_right hn
    have hh := hu j hj
    rw [hw,zero_smul,Matrix.mul_zero,trace_zero,mul_zero] at hh
    exact hv' hh.symm
  intro hn h
  obtain ⟨X,hX,hx⟩ := H.present hi hn
  obtain ⟨w,rfl⟩ := mem_span_singleton.mp (H.single hX)
  exact hx (by rw [Matrix.mul_smul,trace_smul,h,smul_zero])

theorem regular_three (H : FiveCore a b c s P S T u g Q d e z x y x' y' r C W) :
    (regular b d x y).ncard = 3 := by
  obtain ⟨i,hi,he,hC,_⟩ := H.hole
  have hi' : i ∉ regular b d x y := fun h => hC (H.zeros _ h)
  have hh := H.left.four_size
  rw [he,Set.ncard_insert_of_notMem hi'] at hh;omega

end FiveCore

end

section

variable {D W : M F₃} {α β γ : F₃}

structure FiveStep (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (S T : Family F₃) (u g : Set I) (Q : Lines F₃) (d : Set I)
    (D Z : M F₃) : Prop extends FiveFour a b c s P S T u g Q d where
  D_mem : D ∈ T
  Z_mem : Z ∈ T
  horiz : s ∩ seen c D = s \ d
  vert : s ∩ seen c Z = s \ g

theorem FiveFour.step (H : FiveFour a b c s P S T u g Q d) :
    ∃ D Z, FiveStep a b c s P S T u g Q d D Z := by
  obtain ⟨D,hD,_,hd⟩ := H.seq
  obtain ⟨Z,hZ,_,hz⟩ := H.outside
  exact ⟨D,Z,H,hD,hZ,hd,hz⟩

namespace FiveStep

def Constant (c : I → M F₃) (D Z : M F₃) (e : Set I) (α : F₃) : Prop :=
  ∀ i ∈ e, trace (c i * D) = α * trace (c i * Z)

theorem zero (H : FiveStep a b c s P S T u g Q d D Z) : Constant c D Z d 0 := by
  intro i hi
  rw [zero_mul]
  exact by_contra fun hn => (H.horiz.le ⟨H.packet.out hi,hn⟩).2 hi

theorem axes (H : FiveStep a b c s P S T u g Q d D Z) : Apart F₃ D Z := by
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show g.ncard ≠ 0 from Nat.ne_zero_of_lt H.large)
  have ho : i ∈ seen c D := (H.horiz.ge ⟨H.out hi,Set.disjoint_left.mp H.apart hi⟩).2
  obtain ⟨j,hj⟩ := Set.nonempty_of_ncard_ne_zero
    (show d.ncard ≠ 0 by rw [H.four_size];decide)
  have hz : j ∈ seen c Z := (H.vert.ge (H.finite_sub hj)).2
  exact (apart_by_index (X := D) (Y := Z)
    (fun h => hz (by rw [h,Matrix.mul_zero,trace_zero])) ho (fun hn =>
      (H.vert.le ⟨H.out hi,hn⟩).2 hi))

theorem coefficient (H : FiveStep a b c s P S T u g Q d D Z)
    (he : FiveFour a b c s P S T u g Q e) :
    ∃ α, Constant c D Z e α := by
  obtain ⟨Y,hY,hy0,hy⟩ := he.seq
  have ha : Apart F₃ Y Z := by
    refine ⟨hy0,fun h => ?_⟩
    obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show e.ncard ≠ 0 by rw [he.four_size];decide)
    obtain ⟨v,rfl⟩ := mem_span_singleton.mp h
    have hu := (H.vert.ge (he.finite_sub hi)).2
    have hv : trace (c i * Y) = 0 := by_contra fun hn => (hy.le ⟨he.packet.out hi,hn⟩).2 hi
    exact hu (by rw [Matrix.mul_smul,trace_smul,hv,smul_zero])
  obtain ⟨v,w,hh⟩ := ha.expand H.two hY H.Z_mem H.D_mem
  refine ⟨w,fun i hi => ?_⟩
  have hv : trace (c i * Y) = 0 := by_contra fun hn => (hy.le ⟨he.packet.out hi,hn⟩).2 hi
  rw [hh,Matrix.mul_add,trace_add,Matrix.mul_smul,trace_smul,Matrix.mul_smul,trace_smul,
    hv,smul_zero,zero_add,smul_eq_mul]

theorem nonzero (H : FiveStep a b c s P S T u g Q d D Z)
    (he : FiveFour a b c s P S T u g Q e) (hde : Disjoint d e)
    (hα : Constant c D Z e α) : α ≠ 0 := by
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show e.ncard ≠ 0 by rw [he.four_size];decide)
  intro hn
  exact (H.horiz.ge ⟨he.packet.out hi,Set.disjoint_left.mp hde.symm hi⟩).2 (by rw [hα _ hi,hn,zero_mul])

theorem upto (H : FiveStep a b c s P S T u g Q d D Z)
    (hx : X ∈ omitOn a S d) :
    ∃ Y ∈ rectangle P Q, ∀ e ⊆ s \ g, ∀ α, Constant c D Z e α → X - α • Y ∈ omitOn a S e := by
  have hu : words c (s \ g) Z * words a (s \ g) X ∈ rawWord a c (rectangle P Q) (s \ g) D :=
    (H.onto H.Z_mem H.vert H.D_mem H.horiz).ge ⟨_,⟨X,hx,rfl⟩,rfl⟩
  obtain ⟨_,⟨Y,hY,rfl⟩,hh⟩ := hu
  refine ⟨Y,hY,fun e he α hα => ⟨sub_mem hx.1 (smul_mem _ _ (H.sub_pencil hY)),
    mem_perp_hull.mpr ?_⟩⟩
  intro i hi
  have hh' : trace (c i * D) * trace (a i * Y) = trace (c i * Z) * trace (a i * X) :=
    congrFun hh ⟨_,he hi⟩
  rw [hα _ hi,mul_comm α,mul_assoc] at hh'
  rw [Matrix.mul_sub,trace_sub,Matrix.mul_smul,trace_smul,smul_eq_mul,
    mul_left_cancel₀ (H.vert.ge (he hi)).2 hh',sub_self]

theorem distinct (H : FiveStep a b c s P S T u g Q d D Z)
    (he : FiveSlope a b c s P S T u g Q e z x y)
    (hf : FiveSlope a b c s P S T u g Q f z x' y')
    (hef : Disjoint e f) (hα : Constant c D Z e α) (hβ : Constant c D Z f β) :
    α ≠ β := by
  intro hn
  subst β
  obtain ⟨Y,hY,hY0⟩ := nonzero_of_dim (A := omitOn a S d) (by rw [H.private_dim];decide)
  obtain ⟨X,hX,hx⟩ := H.upto hY
  have hh := he.no_overlap hf hef (hx e he.finite_sub α hα) (hx f hf.finite_sub α hβ)
  have hxy := (sub_eq_zero.mp hh)
  have h' : Y ∈ rectangle P Q := hxy.symm ▸ smul_mem _ α hX
  by_cases hd : Disjoint e d
  · exact he.independent H.toFiveFour hd ⟨Y,h',hY0,hY.2⟩
  rw [Set.not_disjoint_iff] at hd
  obtain ⟨i,hi,hi'⟩ := hd
  have hv := hα i hi
  rw [H.zero i hi',zero_mul] at hv
  have hn := (mul_eq_zero.mp hv.symm).resolve_right (H.vert.ge (he.finite_sub hi)).2
  exact hY0 (by rw [hxy,hn,zero_smul])

end FiveStep

end

section

open FiveStep

variable {D W : M F₃} {α β γ : F₃} {v₁ v₂ : V F₃}

namespace FiveSlope

theorem row_mul (H : FiveSlope a b c s P S T u g Q d z x y)
    (hx : X ∈ rectangle P Q) (h : z ⬝ᵥ x' = 1) : X *ᵥ x = X *ᵥ x' := by
  funext i
  have hi : X i ∈ F₃ ∙ z := by
    rw [Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr H.z_mem)
      ((finrank_span_singleton H.z_ne).trans H.line.symm)]
    exact mem_rows.mp hx.2 _
  obtain ⟨v,hv⟩ := mem_span_singleton.mp hi
  rw [mulVec,mulVec,← hv,smul_dotProduct,smul_dotProduct,H.factor,h]

theorem kills (H : FiveSlope a b c s P S T u g Q d z x y) (hx : X ∈ omitOn a S d) :
    X *ᵥ x = 0 := mulVec_normal (H.allowed hx)

end FiveSlope

namespace FiveStep

theorem vanish (_H : FiveStep a b c s P S T u g Q d D Z)
    (h : FiveSlope a b c s P S T u g Q d z x y)
    (he : FiveSlope a b c s P S T u g Q e z x' y')
    (_hα : Constant c D Z e α) (_hx : X ∈ omitOn a S d)
    (hY : Y ∈ rectangle P Q) (hu : X - α • Y ∈ omitOn a S e) :
    X *ᵥ x' = α • (Y *ᵥ x) := by
  have hh := he.kills hu
  rw [sub_mulVec,smul_mulVec,← h.row_mul hY he.factor] at hh
  exact sub_eq_zero.mp hh

theorem detect (H : FiveStep a b c s P S T u g Q d D Z)
    (he : FiveFour a b c s P S T u g Q e) (hde : Disjoint d e)
    (hw : ∀ X ∈ omitOn a S d, X *ᵥ p = 0) (hv : ∀ X ∈ rectangle P Q, X *ᵥ p = 0) : p = 0 := by
  by_contra hp
  have hl : omitOn a S d ⊔ rectangle P Q ≤ byRows (normal (F₃ ∙ p)) :=
    sup_le (fun _ hx => zero_at_vector (hw _ hx)) (fun _ hx => zero_at_vector (hv _ hx))
  have := finrank_mono (right_min.mpr hl)
  rw [(H.transverse (he.independent H.toFiveFour hde.symm)).2,
    finrank_top,dimV,plane_normal (finrank_span_singleton hp)] at this
  omega

theorem affine (H : FiveStep a b c s P S T u g Q d D Z)
    (h : FiveSlope a b c s P S T u g Q d z x y)
    (he : FiveSlope a b c s P S T u g Q e z x' y')
    (hf : FiveSlope a b c s P S T u g Q f z x₁ y₁)
    (hde : Disjoint d e) (hα : Constant c D Z e α) (hβ : Constant c D Z f β) :
    α • x₁ = α • x + β • (x' - x) := by
  apply sub_eq_zero.mp
  apply H.detect he.toFiveFour hde
  · intro X hX
    obtain ⟨Y,hY,hv⟩ := H.upto hX
    rw [mulVec_sub,mulVec_add,mulVec_smul,mulVec_smul,mulVec_smul,mulVec_sub,h.kills hX,
      H.vanish h he hα hX hY (hv e he.finite_sub _ hα),
      H.vanish h hf hβ hX hY (hv f hf.finite_sub _ hβ),
      sub_zero,smul_zero,zero_add,smul_comm,sub_self]
  intro X hX
  rw [mulVec_sub,mulVec_add,mulVec_smul,mulVec_smul,mulVec_smul,mulVec_sub,
    ← h.row_mul hX he.factor,← h.row_mul hX hf.factor,sub_self,smul_zero,add_zero,sub_self]

end FiveStep

namespace FiveSlope

theorem neutral (H : FiveSlope a b c s P S T u g Q d z x y)
    (ht : (regular b d x y).ncard = 3) (hx : X ∈ S) (hx' : X *ᵥ x = 0) :
    X ∈ omitOn a S (regular b d x y) := by
  let t := regular b d x y
  have hs : t ⊆ d := Set.inter_subset_left
  have hv : dy x y ∈ focus b s t :=
    mem_perp_hull.mpr fun i hi => by_contra fun h => hi.2 (H.supported hi.1 h)
  have hc : rectangle P (F₃ ∙ y) ≤ hull c t := by
    refine rect_le H.plane fun p hp q hq => ?_
    obtain ⟨v,rfl⟩ := mem_span_singleton.mp hq
    have hu : dy p y ∈ hull c t := by
      rw [← H.row_product]
      exact Panel.supported_output H.formula (fun i hi =>
        H.supported (H.scope ⟨_,H.sub_pencil (dy_rect hp H.z_mem),hi.1⟩) hi.2)
    rw [dy,vecMulVec_smul]
    exact smul_mem _ _ hu
  obtain ⟨Z,hZ,hz⟩ := H.packet.covers
  refine ⟨hx,mem_perp_hull.mpr fun i hi => by_contra fun hn => ?_⟩
  have hh : rectangle P (F₃ ∙ y) < hull c t := by
    refine lt_of_le_not_ge hc fun h => ?_
    exact hz (hs hi) (mem_perp'.mp hZ _ (h (mem_hull c hi)).1)
  have hw : width c (t \ {i}) < width c t := by
    have := finrank_lt_finrank_of_lt hh
    rw [rect_dim H.plane,finrank_span_singleton H.row] at this
    have := width_le c (t \ {i})
    have := delete_size (show i ∈ t from hi)
    change t.ncard = 3 at ht
    unfold width at *;omega
  obtain ⟨Y,hy,hY⟩ := Five.unit_input _ hw
  exact H.toFiveOuter.detects hx hv hn hi.2 hy hY (by rw [dy,mul_vecMulVec,hx',zero_vecMulVec])

theorem triple (H : FiveSlope a b c s P S T u g Q d z x y)
    (he : FiveSlope a b c s P S T u g Q e z x' y') (hd : Disjoint d e) :
    (regular b d x y).ncard = 3 := by
  obtain ⟨r,C,hc,hd',he'⟩ := H.shifted he hd
  have hm : FiveMatch a b c s P S T u g Q d e z x y x' y' r C :=
    ⟨hc,H,he,hd,hd',he'⟩
  obtain ⟨_,hw⟩ := hm.exists_core
  exact hw.regular_three

end FiveSlope

theorem FiveCore.extra (H : FiveCore a b c s P S T u g Q d e z x y x' y' r C W)
    (hf : FiveSlope a b c s P S T u g Q f z x₁ y₁) (hdf : Disjoint d f) :
    ∀ i ∈ regular b f x₁ y₁, C i = 0 := by
  obtain ⟨D,Z,h⟩ := H.left.step
  obtain ⟨α,hα⟩ := h.coefficient H.right.toFiveFour
  obtain ⟨β,hβ⟩ := h.coefficient hf.toFiveFour
  have he := h.affine H.left H.right hf H.away hα hβ
  have hh := congrArg (fun v => W *ᵥ v) he
  rw [mulVec_add,mulVec_smul,mulVec_smul,mulVec_smul,mulVec_sub,H.vacant,H.swap.vacant,
    sub_zero,smul_zero,smul_zero,zero_add] at hh
  have hv := (smul_eq_zero.mp hh).resolve_left (h.nonzero H.right.toFiveFour H.away hα)
  have hu := hf.neutral (hf.triple H.left hdf.symm) H.member.1 hv
  intro i hi
  exact by_contra fun hn => ((H.detect (hf.finite_sub hi.1)).mpr hn)
    (mem_perp_hull.mp hu.2 _ hi)

end

section

variable {D W : M F₃}

namespace FiveCore

def response (a c : I → M F₃) (W Z : M F₃) (z : V F₃) (C : I → V F₃)
    (i : I) : V F₃ →ₗ[F₃] V F₃ :=
  ((pairing (a i)).comp (rowFan z)).smulRight
    ((trace (c i * Z) * trace (a i * W))⁻¹ • C i)

omit [Fintype I] in
theorem response_apply (p : V F₃) :
    response a c W Z z C i p =
      trace (a i * dy p z) • ((trace (c i * Z) * trace (a i * W))⁻¹ • C i) := by
  rw [response,LinearMap.smulRight_apply,LinearMap.comp_apply,rowFan_apply]
  rfl

omit [Fintype I] in
theorem scalar (hp : finrank F₃ P = 2) {F : V F₃ →ₗ[F₃] V F₃}
    (h : ∀ p ∈ P, F p ∈ F₃ ∙ p) : ∃ t : F₃, ∀ p ∈ P, F p = t • p := by
  obtain ⟨p,hp',q,hq,hpq⟩ := some_pair hp.ge
  obtain ⟨a,ha⟩ := mem_span_singleton.mp (h p hp')
  obtain ⟨b,hb⟩ := mem_span_singleton.mp (h q hq)
  obtain ⟨t,ht⟩ := mem_span_singleton.mp (h (p + q) (add_mem hp' hq))
  have he := hpq.cancel (t-a) (t-b) (by
    rw [sub_smul,sub_smul,ha,hb,sub_add_sub_comm,← smul_add,← map_add,ht,sub_self])
  refine ⟨t,fun z hz => ?_⟩
  obtain ⟨u,v,rfl⟩ := hpq.expand hp hp' hq hz
  rw [map_add,map_smul,map_smul,← ha,← hb,← sub_eq_zero.mp he.1,← sub_eq_zero.mp he.2,
    smul_add,smul_comm u,smul_comm v]

theorem same (H : FiveCore a b c s P S T u g Q d e z x y x' y' r C W)
    (hZ : Z ∈ T) (hz : s ∩ seen c Z = s \ g) (hp : p ∈ P)
    {v : V F₃} (hv : v ⬝ᵥ p = 0) : ∃ t : F₃, ∀ i ∈ s \ g, C i ≠ 0 →
    response a c W Z z C i p ⬝ᵥ v = t := by
  have hv' : v ᵥ* dy p z = 0 := by rw [dy,vecMul_vecMulVec,hv,zero_smul]
  obtain ⟨X,hX,hh⟩ := H.transformed hZ hz (dy_rect hp H.left.z_mem) hv'
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp (H.single hX)
  refine ⟨t,fun i hi hn => ?_⟩
  have he := hh i hi
  rw [Matrix.mul_smul,trace_smul,smul_eq_mul] at he
  have hx : trace (a i * W) ≠ 0 := (H.detect hi).mpr hn
  have h₀ := mul_ne_zero (show trace (c i * Z) ≠ 0 from (hz.ge hi).2) hx
  rw [response_apply,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,
    mul_left_comm,← he,mul_left_comm (trace (c i * Z)),mul_left_comm _ t,
    inv_mul_cancel₀ h₀,mul_one]

theorem compare (H : FiveCore a b c s P S T u g Q d e z x y x' y' r C W)
    (hZ : Z ∈ T) (hz : s ∩ seen c Z = s \ g)
    (hi : i ∈ s \ g) (hi' : C i ≠ 0) (hj : j ∈ s \ g) (hj' : C j ≠ 0) :
    ∃ t : F₃, ∀ p ∈ P, response a c W Z z C i p - response a c W Z z C j p = t • p := by
  refine scalar H.plane (F := response a c W Z z C i - response a c W Z z C j) ?_
  intro p hp
  rw [← normal_normal (F₃ ∙ p)]
  refine normal_mem.mpr fun v hv => ?_
  obtain ⟨t,ht⟩ := H.same hZ hz hp (normal_mem.mp hv p (mem_span_singleton_self _))
  rw [LinearMap.sub_apply,sub_dotProduct,ht i hi hi',ht j hj hj',sub_self]

theorem rescales (H : FiveCore a b c s P S T u g Q d e z x y x' y' r C W)
    (hz : s ∩ seen c Z = s \ g) (hi : i ∈ s \ g) (p : V F₃) :
    (trace (c i * Z) * trace (a i * W)) • response a c W Z z C i p =
      trace (a i * dy p z) • C i := by
  rw [response_apply]
  by_cases hn : C i = 0
  · rw [hn,smul_zero,smul_zero,smul_zero]
  have h₀ := mul_ne_zero (show trace (c i * Z) ≠ 0 from (hz.ge hi).2) ((H.detect hi).mpr hn)
  rw [smul_comm (trace (c i * Z) * trace (a i * W)),smul_smul (trace (c i * Z) * trace (a i * W)),mul_inv_cancel₀ h₀,one_smul]

theorem varies (H : FiveCore a b c s P S T u g Q d e z x y x' y' r C W)
    (hZ : Z ∈ T) (hz : s ∩ seen c Z = s \ g) (hp : p ∈ P) (hp0 : p ≠ 0) (v : V F₃) :
    ∃ i ∈ s \ g, C i ≠ 0 ∧ response a c W Z z C i p ≠ v := by
  by_contra! h
  have he (i) : trace (a i * dy p z) • C i = (trace (c i * Z) * trace (a i * W)) • v := by
    by_cases hi : i ∈ s \ g
    · by_cases hc : C i = 0
      · have hv : trace (a i * W) = 0 := by_contra fun hn => (H.detect hi).mp hn hc
        rw [hc,smul_zero,hv,mul_zero,zero_smul]
      rw [← h i hi hc]
      exact (H.rescales hz hi p).symm
    have hu : trace (a i * dy p z) = 0 := by_contra fun hn =>
      hi (H.scope_eq.le ⟨_,dy_rect hp H.left.z_mem,hn⟩)
    have hv : trace (c i * Z) * trace (a i * W) = 0 := by
      by_contra hn
      have hh := mul_ne_zero_iff.mp hn
      exact hi (hz.le ⟨H.scope ⟨W,H.member.1,hh.2⟩,hh.1⟩)
    rw [hu,hv,zero_smul,zero_smul]
  obtain ⟨q,hq⟩ : ∃ q, q ⬝ᵥ r ≠ 0 := by
    by_contra! h
    exact H.nonzero (zero_of_dot fun v => (dotProduct_comm _ _).trans (h v))
  let Y := dy x q
  have hu : (dy p z) *ᵥ (Y *ᵥ r) = 0 := by
    refine zero_of_dot fun w => ?_
    have hw := H.formula W Y Z
    rw [mem_perp'.mp (H.pencil hZ) _ (cols_sends H.block H.member.1 Y)] at hw
    rw [H.eval (H.sub_pencil (dy_rect hp H.left.z_mem))]
    refine Eq.trans ?_ (show (∑ i, trace (a i * W) * trace (b i * Y) * trace (c i * Z)) *
        (v ⬝ᵥ w) = 0 by rw [← hw,zero_mul])
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hh := congrArg (· ⬝ᵥ w) (he i)
    simp only [smul_dotProduct,smul_eq_mul] at hh
    linear_combination trace (b i * Y) * hh
  unfold Y at hu
  rw [mulVec_mulVec,dy,dy,vecMulVec_mul,vecMul_vecMulVec,H.left.factor,one_smul,vecMulVec_mulVec] at hu
  have hn : MulOpposite.op (q ⬝ᵥ r) ≠ 0 := fun h =>
    hq (congrArg MulOpposite.unop h)
  exact smul_ne_zero hn hp0 hu

theorem dichotomy (H : FiveCore a b c s P S T u g Q d e z x y x' y' r C W)
    (hZ : Z ∈ T) (hz : s ∩ seen c Z = s \ g) (hi : i ∈ s \ g) (hi' : C i ≠ 0) :
    ∃ p ∈ P, Apart F₃ (C i) p ∧ (∃ j ∈ s \ g, C j ≠ 0 ∧ C j ∈ F₃ ∙ p)
      ∧ ∀ j ∈ s \ g, C j ≠ 0 → C j ∈ F₃ ∙ C i ∨ C j ∈ F₃ ∙ p := by
  let F := response a c W Z z C
  have hc (j) (v) : F j v ∈ F₃ ∙ C j := by
    rw [show F j v = _ from response_apply v]
    exact smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self _))
  have hl : P.map (F i) ≤ F₃ ∙ C i := by
    rintro _ ⟨_,_,rfl⟩
    exact hc i _
  have hm := finrank_mono hl
  rw [finrank_span_singleton hi'] at hm
  have hh := dim_map (F i) P
  rw [H.plane] at hh
  obtain ⟨p,hp,hp0⟩ := nonzero_of_dim (A := P ⊓ (F i).ker) (by omega)
  have he : F i p = 0 := hp.2
  obtain ⟨j,hj,hj',hj₀⟩ := H.varies hZ hz hp.1 hp0 0
  have h₀ (k) (hk : k ∈ s \ g) (hk' : C k ≠ 0) (hn : F k p ≠ 0) : C k ∈ F₃ ∙ p := by
    obtain ⟨t,ht⟩ := H.compare hZ hz hk hk' hi hi'
    have hv : F k p = t • p := (sub_zero _).symm.trans ((congrArg (F k p - ·) he.symm).trans
      (ht p hp.1))
    have hu : F₃ ∙ F k p ≤ F₃ ∙ C k := (span_singleton_le_iff_mem _ _).mpr (hc k _)
    have h₁ := Submodule.eq_of_le_of_finrank_eq hu
      ((finrank_span_singleton hn).trans (finrank_span_singleton hk').symm)
    rw [← span_singleton_le_iff_mem,← h₁,hv]
    exact (span_singleton_le_iff_mem _ _).mpr (smul_mem _ _ (mem_span_singleton_self _))
  have hm : Apart F₃ (C i) p := by
    refine ⟨hi',fun h => ?_⟩
    have hu : F₃ ∙ C j ≤ F₃ ∙ C i := (span_singleton_le_iff_mem _ _).mpr
      ((span_singleton_le_iff_mem _ _).mpr h (h₀ j hj hj' hj₀))
    obtain ⟨t,ht⟩ := H.compare hZ hz hj hj' hi hi'
    have ht0 : t ≠ 0 := by
      intro hn
      have hh := ht p hp.1
      change F j p - F i p = _ at hh
      rw [he,sub_zero,hn,zero_smul] at hh
      exact hj₀ hh
    have heq : P ≤ F₃ ∙ C i := by
      intro w hw
      apply ((F₃ ∙ C i).smul_mem_iff ht0).mp
      rw [← ht _ hw]
      exact sub_mem (hu (hc j _)) (hc i _)
    have := finrank_mono heq
    rw [H.plane,finrank_span_singleton hi'] at this;omega
  refine ⟨p,hp.1,hm,⟨j,hj,hj',h₀ _ hj hj' hj₀⟩,fun k hk hk' => ?_⟩
  by_cases hn : F k p = 0
  · left
    obtain ⟨t,ht⟩ := H.compare hZ hz hk hk' hi hi'
    have hh := ht p hp.1
    change F k p - F i p = _ at hh
    rw [hn,he,sub_zero] at hh
    have ht0 := (smul_eq_zero.mp hh.symm).resolve_right hp0
    obtain ⟨X,hX,v,_,h⟩ := H.at_point hi hi'
    obtain ⟨p',hp',hp'0⟩ : ∃ p' ∈ P, F i p' ≠ 0 := by
      by_contra! hsmall
      have hu : rectangle P Q ≤ perp (hull a {i}) := by
        refine rect_le H.plane fun w hw l hl => ?_
        have hq : Q = F₃ ∙ z := (Submodule.eq_of_le_of_finrank_eq
          ((span_singleton_le_iff_mem _ _).mpr H.left.z_mem)
          ((finrank_span_singleton H.left.z_ne).trans H.line.symm)).symm
        rw [hq] at hl
        obtain ⟨a,rfl⟩ := mem_span_singleton.mp hl
        rw [dy,vecMulVec_smul]
        refine smul_mem _ _ (mem_perp_hull.mpr ?_)
        rintro _ rfl
        have h₁ := H.rescales hz hi w
        rw [show response _ _ _ _ _ _ _ w = 0 from hsmall w hw,smul_zero] at h₁
        exact (smul_eq_zero.mp h₁.symm).resolve_right hi'
      exact h (mul_eq_zero_of_left (mem_perp_hull.mp (hu hX) _ (Set.mem_singleton _)) _)
    have heq : F k p' = F i p' := sub_eq_zero.mp ((ht _ hp').trans (by rw [ht0,zero_smul]))
    have hu : F₃ ∙ F k p' ≤ F₃ ∙ C k := (span_singleton_le_iff_mem _ _).mpr (hc k _)
    rw [← span_singleton_le_iff_mem,← Submodule.eq_of_le_of_finrank_eq hu
      ((finrank_span_singleton (heq ▸ hp'0)).trans (finrank_span_singleton hk').symm),heq]
    exact (span_singleton_le_iff_mem _ _).mpr (hc i _)
  exact Or.inr (h₀ k hk hk' hn)

end FiveCore

end

section

open FiveCore FiveStep

variable {W D : M F₃} {α β : F₃}

structure FiveGrid (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (S T : Family F₃) (u g : Set I) (Q : Lines F₃) (d e f : Set I)
    (z x y x' y' x₁ y₁ r : V F₃) (C : I → V F₃) (W D Z : M F₃)
    (α β : F₃) (i j k : I) : Prop
    extends FiveCore a b c s P S T u g Q d e z x y x' y' r C W where
  grid : Quads u g d e f
  third : FiveSlope a b c s P S T u g Q f z x₁ y₁
  motion : FiveStep a b c s P S T u g Q d D Z
  alpha : Constant c D Z e α
  beta : Constant c D Z f β
  id : i ∈ d
  je : j ∈ e
  kf : k ∈ f
  ci : C i ≠ 0
  cj : C j ≠ 0
  ck : C k ≠ 0

theorem FiveFinite.grid5 (H : FiveFinite a b c s P S T u g Q) (hg : g.ncard = 5) :
    ∃ d e f z x y x' y' x₁ y₁ r C W D Z α β i j k,
      FiveGrid a b c s P S T u g Q d e f z x y x' y' x₁ y₁ r C W D Z α β i j k := by
  obtain ⟨X,hx,hx0,he⟩ := H.word
  obtain ⟨d,e,f,hq,hd,he',hf⟩ := quad_from H.two H.total hx hx0 he
    (FiveGroup a b c s P S T u) fun Z hz hn => ⟨H.toFiveCrowd,Z,hz,hn,rfl⟩
  have := H.unique hd H.large hq.st
  have := H.unique he' H.large hq.sv
  have := H.unique hf H.large hq.sw
  have hv := hq.size
  rw [H.toFiveCrowd.all,H.size] at hv
  have h₁ : FiveFour a b c s P S T u g Q d := ⟨H,hd,by omega,hq.st⟩
  have h₂ : FiveFour a b c s P S T u g Q e := ⟨H,he',by omega,hq.sv⟩
  have h₃ : FiveFour a b c s P S T u g Q f := ⟨H,hf,by omega,hq.sw⟩
  obtain ⟨z,hz,hz0⟩ := nonzero_of_dim H.line.ge
  obtain ⟨x,y,h₁'⟩ := h₁.slope h₂ hq.tv hz hz0
  obtain ⟨x',y',h₂'⟩ := h₂.slope h₁ hq.tv.symm hz hz0
  obtain ⟨x₁,y₁,h₃'⟩ := h₃.slope h₁ hq.tw.symm hz hz0
  obtain ⟨D,Z,hm⟩ := h₁.step
  obtain ⟨α,hα⟩ := hm.coefficient h₂
  obtain ⟨β,hβ⟩ := hm.coefficient h₃
  obtain ⟨r,C,hc,hd',he''⟩ := h₁'.shifted h₂' hq.tv
  have hl : FiveMatch a b c s P S T u g Q d e z x y x' y' r C :=
    ⟨hc,h₁',h₂',hq.tv,hd',he''⟩
  obtain ⟨W,hw⟩ := hl.exists_core
  obtain ⟨i,hi,_,hi',_⟩ := hl.hole
  obtain ⟨j,hj,_,hj',_⟩ := hl.turn.hole
  obtain ⟨k,hk,hk'⟩ : ∃ k ∈ f, C k ≠ 0 := by
    by_contra! h
    refine hw.nonzero_W (h₃'.catches h₁' hq.tw.symm
      ⟨hw.member.1,mem_perp_hull.mpr ?_⟩ ⟨hw.member.1,
        perp_anti (hull_mono a Set.subset_union_left) hw.member.2⟩)
    exact fun k hk => by_contra fun hn => (hw.detect (h₃.finite_sub hk)).mp hn (h _ hk)
  exact ⟨d,e,f,z,x,y,x',y',x₁,y₁,r,C,W,D,Z,α,β,i,j,k,hw,hq,h₃',hm,hα,hβ,hi,hj,hk,
    hi',hj',hk'⟩

namespace FiveGrid

section

variable (H : FiveGrid a b c s P S T u g Q d e f z x y x' y' x₁ y₁ r C W D Z α β i j k)
include H

theorem finite_i : i ∈ s \ g := H.left.finite_sub H.id
theorem finite_j : j ∈ s \ g := H.right.finite_sub H.je
theorem finite_k : k ∈ s \ g := H.third.finite_sub H.kf

theorem spots (hl : l ∈ s \ g) (hc : C l ≠ 0) : l = i ∨ l = j ∨ l = k := by
  have hh {a' : I → M F₃} {v} {x₀ y₀ : V F₃}
      (hv : FiveSlope a' b c s P S T u g Q v z x₀ y₀)
      (ht : (regular b v x₀ y₀).ncard = 3)
      (h₀ : ∀ i ∈ regular b v x₀ y₀, C i = 0)
      {j : I} (hj : j ∈ v) (hw : C j ≠ 0) (hl : l ∈ v) : l = j := by
    have hu : v = insert j (regular b v x₀ y₀) := by
      refine (Set.eq_of_subset_of_ncard_le (Set.insert_subset hj Set.inter_subset_left) ?_).symm
      rw [Set.ncard_insert_of_notMem (fun hn => hw (h₀ _ hn)),ht,hv.four_size]
    rw [hu] at hl
    exact hl.resolve_right (fun h => hc (h₀ _ h))
  have hs := H.grid.cover.ge (H.toFiveCrowd.all.ge hl.1)
  rcases hs with ((h|h)|h)|h
  · exact False.elim (hl.2 h)
  · exact Or.inl (hh H.left H.regular_three H.zeros H.id H.ci h)
  · exact Or.inr (Or.inl (hh H.right H.swap.regular_three H.zeros' H.je H.cj h))
  exact Or.inr (Or.inr (hh H.third (H.third.triple H.left H.grid.tw.symm)
    (H.extra H.third H.grid.tw) H.kf H.ck h))

theorem alpha_beta : α ≠ 0 ∧ β ≠ 0 ∧ α + β = 0 := by
  have ha := H.motion.nonzero H.right.toFiveFour H.away H.alpha
  have hb := H.motion.nonzero H.third.toFiveFour H.grid.tw H.beta
  have hd := H.motion.distinct H.right H.third H.grid.vw H.alpha H.beta
  exact ⟨ha,hb,(by decide : ∀ a b : F₃, a ≠ 0 → b ≠ 0 → a ≠ b → a + b = 0) α β ha hb hd⟩

end

def residue (c : I → M F₃) (Z : M F₃) (C : I → V F₃) (i : I) := (trace (c i * Z))⁻¹ • C i

variable (H : FiveGrid a b c s P S T u g Q d e f z x y x' y' x₁ y₁ r C W D Z α β i j k)
include H

theorem lives {L : Lines F₃} (hl : l ∈ s \ g) :
    residue c Z C l ∈ L ↔ C l ∈ L :=
  L.smul_mem_iff (inv_ne_zero (H.motion.vert.ge hl).2)

theorem present (hl : l ∈ s \ g) (hc : C l ≠ 0) : residue c Z C l ≠ 0 :=
  smul_ne_zero (inv_ne_zero (H.motion.vert.ge hl).2) hc

theorem no_sum : residue c Z C i + residue c Z C j + residue c Z C k ≠ 0 := by
  obtain ⟨p,_,hp,⟨l,hl,hl',hl''⟩,hh⟩ := H.dichotomy H.motion.Z_mem H.motion.vert
    H.finite_i H.ci
  let A := F₃ ∙ C i
  let B := F₃ ∙ p
  have ha : residue c Z C i ∈ A := (H.lives H.finite_i).mpr (mem_span_singleton_self _)
  have hn : residue c Z C l ∉ A :=
    fun h => hl' (hp.both ((H.lives hl).mp h) hl'')
  have hv : residue c Z C j ∈ A ∨ residue c Z C j ∈ B :=
    (hh j H.finite_j H.cj).imp (H.lives H.finite_j).mpr (H.lives H.finite_j).mpr
  have hw : residue c Z C k ∈ A ∨ residue c Z C k ∈ B :=
    (hh k H.finite_k H.ck).imp (H.lives H.finite_k).mpr (H.lives H.finite_k).mpr
  intro he
  rcases hv with hv|hv
  · have hm : residue c Z C k ∈ A := by
      rw [eq_neg_of_add_eq_zero_right he];exact neg_mem (add_mem ha hv)
    rcases H.spots hl hl' with rfl|rfl|rfl
    · exact hn ha
    · exact hn hv
    · exact hn hm
  rcases hw with hw|hw
  · have hm : residue c Z C j ∈ A := by
      rw [add_right_comm] at he
      rw [eq_neg_of_add_eq_zero_right he];exact neg_mem (add_mem ha hw)
    exact H.present H.finite_j H.cj (hp.both hm hv)
  have hm : residue c Z C i ∈ B := by
    rw [add_assoc] at he
    rw [eq_neg_of_add_eq_zero_left he];exact neg_mem (add_mem hv hw)
  exact H.present H.finite_i H.ci (hp.both ha hm)

end FiveGrid

namespace FiveStep

theorem included (H : FiveStep a b c s P S T u g Q d D Z)
    (he : FiveFour a b c s P S T u g Q e) (hα : Constant c D Z e α)
    (hde : Disjoint d e) :
    omitOn a S e ≤ omitOn a S d ⊔ rectangle P Q := by
  let L := omitOn a S d ⊔ rectangle P Q
  have h₁ : ∀ X ∈ omitOn a S d, ∃ Y ∈ rectangle P Q, X - α • Y ∈ omitOn a S e := by
    intro X hx
    obtain ⟨Y,hY,hv⟩ := H.upto hx
    exact ⟨Y,hY,hv e he.finite_sub _ hα⟩
  have hh : L ≤ omitOn a S e ⊔ rectangle P Q := by
    refine sup_le ?_ le_sup_right
    intro X hx
    obtain ⟨Y,hY,hu⟩ := h₁ X hx
    exact mem_sup.mpr ⟨_,hu,_,smul_mem _ _ hY,sub_add_cancel _ _⟩
  have h₂ := (H.transverse (he.independent H.toFiveFour hde.symm)).1
  have h₃ := (he.transverse (H.independent he hde)).1
  exact le_sup_left.trans (Submodule.eq_of_le_of_finrank_eq hh (h₂.trans h₃.symm)).ge

end FiveStep

namespace FiveCore

theorem outside_plane (H : FiveCore a b c s P S T u g Q d e z x y x' y' r C W) :
    W ∉ omitOn a S d ⊔ rectangle P Q := by
  intro hn
  obtain ⟨X,hX,Y,hY,h⟩ := mem_sup.mp hn
  have hv := H.vacant
  rw [← h,add_mulVec,H.left.kills hX,zero_add] at hv
  have hy : Y = 0 := by
    ext i j
    have hi : Y i ∈ F₃ ∙ z := by
      rw [Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr H.left.z_mem)
        ((finrank_span_singleton H.left.z_ne).trans H.line.symm)]
      exact mem_rows.mp hY.2 _
    obtain ⟨v,hv'⟩ := mem_span_singleton.mp hi
    have hw : Y i ⬝ᵥ x = 0 := congrFun hv i
    rw [← hv',smul_dotProduct,H.left.factor,smul_eq_mul,mul_one] at hw
    rw [hw,zero_smul] at hv'
    exact congrFun hv'.symm j
  rw [hy,add_zero] at h
  exact H.nonzero_W (H.left.catches H.right H.away (h ▸ hX)
    ⟨H.member.1,perp_anti (hull_mono a Set.subset_union_right) H.member.2⟩)

theorem function_exists (H : FiveCore a b c s P S T u g Q d e z x y x' y' r C W) :
    ∃ B ∈ perp (omitOn a S d ⊔ rectangle P Q), trace (B * W) = 1 := by
  obtain ⟨Y,hY,h⟩ := separator H.outside_plane
  refine ⟨_,smul_mem _ (trace (W * Y))⁻¹ hY,?_⟩
  rw [Matrix.smul_mul,trace_smul,trace_mul_comm Y W,smul_eq_mul,inv_mul_cancel₀ h]

end FiveCore

namespace FiveOuter

theorem representative {B : M F₃} (ht : t ⊆ s) (hB : B ∈ perp (omitOn a S t))
    (hz : t ⊆ seen c Z) :
    ∃ v : s → F₃, (∀ i : s, i.val ∉ t → v i = 0) ∧
      ∀ X ∈ S, v ⬝ᵥ (words c s Z * words a s X) = trace (B * X) := by
  have hh : perp (omitOn a S t) ≤ perp S ⊔ hull a t := by
    rw [← perp_perp (perp S ⊔ hull a t)]
    apply perp_anti
    exact le_inf ((perp_anti (le_sup_left (a := perp S))).trans (perp_perp _).le)
      (perp_anti le_sup_right)
  obtain ⟨Y,hY,V,hV,rfl⟩ := mem_sup.mp (hh hB)
  obtain ⟨w,hw,h₀⟩ := synth_with_support ht hV
  let v := w * (words c s Z)⁻¹
  have he : v * words c s Z = w := by
    funext i
    rw [show v = w * (words c s Z)⁻¹ from rfl,Pi.mul_apply,Pi.mul_apply,Pi.inv_apply]
    by_cases hi : i.val ∈ t
    · rw [mul_assoc,inv_mul_cancel₀ (show words c s Z i ≠ 0 from hz hi),mul_one]
    rw [h₀ i hi,zero_mul,zero_mul]
  refine ⟨v,fun i hi => by rw [show v = w * (words c s Z)⁻¹ from rfl,Pi.mul_apply,h₀ i hi,zero_mul],?_⟩
  intro X hx
  rw [← dot_move,mul_comm _ v,he,Matrix.add_mul,trace_add,mem_perp.mp hY X hx,zero_add,← hw]
  simp only [Fintype.linearCombination_apply,Matrix.sum_mul,trace_sum,Matrix.smul_mul,
    trace_smul,smul_eq_mul]
  rfl

theorem single_coefficient {B : M F₃} {v : s → F₃} (hi : i ∈ s)
    (hx : W ∈ S) (hw : trace (B * W) = 1)
    (h₀ : ∀ i : s, i.val ∉ t → v i = 0)
    (he : ∀ X ∈ S, v ⬝ᵥ (words c s Z * words a s X) = trace (B * X))
    (h₁ : ∀ j ∈ t, j ∈ seen a W → j = i) :
    (trace (c i * Z) * trace (a i * W)) * v ⟨i,hi⟩ = 1 := by
  rw [← hw,← he _ hx,dotProduct,Fintype.sum_eq_single (⟨i,hi⟩ : s)]
  · exact mul_comm _ _
  intro j hj
  by_cases h : j.val ∈ t
  · have hh : words a s W j = 0 := by_contra fun hn => hj (Subtype.ext (h₁ _ h hn))
    rw [Pi.mul_apply,hh,mul_zero,mul_zero]
  rw [h₀ j h,zero_mul]

theorem tilted {B : M F₃} {v : s → F₃} (hα : Constant c D Z t α)
    (h₀ : ∀ i : s, i.val ∉ t → v i = 0)
    (he : ∀ X ∈ S, v ⬝ᵥ (words c s Z * words a s X) = trace (B * X))
    (hx : X ∈ S) : v ⬝ᵥ (words c s D * words a s X) = α * trace (B * X) := by
  rw [← he _ hx,dotProduct,dotProduct,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i.val ∈ t
  · rw [Pi.mul_apply,Pi.mul_apply,show words c s D i = α * words c s Z i from hα _ h]
    ring
  rw [h₀ i h,zero_mul,zero_mul,mul_zero]

end FiveOuter

namespace FiveStep

theorem recover (H : FiveStep a b c s P S T u g Q d D Z)
    {v : s → F₃}
    (hd : ∀ X ∈ S, v ⬝ᵥ (words c s D * words a s X) = 0)
    (hz : ∀ X ∈ S, v ⬝ᵥ (words c s Z * words a s X) = 0) : ∃ Y, words b s Y = v := by
  have hh : v ∈ ann (relations a c S T s) := by
    refine mem_ann.mpr ?_
    have ht : relations a c S T s ≤ (dotProductBilin F₃ F₃ v).ker := by
      refine iSup_le fun Y => iSup_le fun hy => ?_
      obtain ⟨α,β,rfl⟩ := H.axes.expand H.two H.D_mem H.Z_mem hy
      rintro _ ⟨_,⟨X,hx,rfl⟩,rfl⟩
      change v ⬝ᵥ (words c s (α • D + β • Z) * words a s X) = 0
      rw [map_add,map_smul,map_smul,add_mul,smul_mul_assoc,smul_mul_assoc,
        dotProduct_add,dotProduct_smul,dotProduct_smul,hd X hx,hz X hx,smul_zero,smul_zero,add_zero]
    exact fun _ h => ht h
  have he : relations a c S T s = ann (words b s).range := by
    refine Submodule.eq_of_le_of_finrank_eq (H.kernel H.pencil) ?_
    have hv := ann_dim (words b s).range
    rw [show finrank F₃ (words b s).range = width b s from read_rank _ _,
      H.toFiveOuter.wide,Set.fintypeCard_eq_ncard,H.size] at hv
    rw [H.toFiveCrowd.full];omega
  rw [he,ann_ann] at hh
  exact hh

end FiveStep

namespace FiveGrid

def selected (b c a : I → M F₃) (W Z Y : M F₃) (i : I) :=
  (trace (c i * Z) * trace (a i * W)) * trace (b i * Y) = 1

section

variable (H : FiveGrid a b c s P S T u g Q d e f z x y x' y' x₁ y₁ r C W D Z α β i j k)
include H

theorem select :
    ∃ Y, Y ∈ perp (hull b g) ∧ selected b c a W Z Y i ∧ selected b c a W Z Y j ∧
        selected b c a W Z Y k := by
  obtain ⟨B,hB,h⟩ := H.function_exists
  have h₁ : B ∈ perp (omitOn a S d) := perp_anti le_sup_left hB
  have h₂ : B ∈ perp (omitOn a S e) := perp_anti
    (H.motion.included H.right.toFiveFour H.alpha H.away) hB
  have h₃ : B ∈ perp (omitOn a S f) := perp_anti
    (H.motion.included H.third.toFiveFour H.beta H.grid.tw) hB
  have hz : s \ g ⊆ seen c Z := H.motion.vert.ge.trans Set.inter_subset_right
  obtain ⟨v,hv,hv'⟩ := representative H.left.packet.out h₁ (H.left.finite_sub.trans hz)
  obtain ⟨w,hw,hw'⟩ := representative H.right.packet.out h₂ (H.right.finite_sub.trans hz)
  obtain ⟨t,ht,ht'⟩ := representative H.third.packet.out h₃ (H.third.finite_sub.trans hz)
  have he (X) (hx : X ∈ S) :
      (v+w+t) ⬝ᵥ (words c s D * words a s X) = 0 := by
    rw [add_dotProduct,add_dotProduct,tilted H.motion.zero hv hv' hx,
      tilted H.alpha hw hw' hx,tilted H.beta ht ht' hx,zero_mul,zero_add,← add_mul,
      H.alpha_beta.2.2,zero_mul]
  have he' (X) (hx : X ∈ S) :
      (v+w+t) ⬝ᵥ (words c s Z * words a s X) = 0 := by
    rw [add_dotProduct,add_dotProduct,hv' X hx,hw' X hx,ht' X hx]
    exact (by decide : ∀ a : F₃, a + a + a = 0) _
  obtain ⟨Y,hY⟩ := H.motion.recover he he'
  have hu (l) (hl : l ∈ s) :
      trace (b l * Y) = v ⟨l,hl⟩ + w ⟨l,hl⟩ + t ⟨l,hl⟩ := congrFun hY ⟨_,hl⟩
  have hc {l} (hl : l ∈ s \ g) (hx : l ∈ seen a W) := H.spots hl ((H.detect hl).mp hx)
  refine ⟨Y,mem_perp_hull.mpr ?_,?_,?_,?_⟩
  · intro l hl
    have hs := H.out hl
    rw [hu l hs,hv _ (Set.disjoint_left.mp H.grid.st hl),hw _ (Set.disjoint_left.mp H.grid.sv hl),
      ht _ (Set.disjoint_left.mp H.grid.sw hl),zero_add,zero_add]
  · rw [selected,hu i H.finite_i.1,hw _ (Set.disjoint_left.mp H.grid.tv H.id),
      ht _ (Set.disjoint_left.mp H.grid.tw H.id),add_zero,add_zero]
    refine single_coefficient H.finite_i.1 H.member.1 h hv hv' ?_
    intro l hl h'
    rcases hc (H.left.finite_sub hl) h' with hh|rfl|rfl
    · exact hh
    · exact False.elim (Set.disjoint_left.mp H.grid.tv hl H.je)
    · exact False.elim (Set.disjoint_left.mp H.grid.tw hl H.kf)
  · rw [selected,hu j H.finite_j.1,hv _ (Set.disjoint_left.mp H.grid.tv.symm H.je),
      ht _ (Set.disjoint_left.mp H.grid.vw H.je),zero_add,add_zero]
    refine single_coefficient H.finite_j.1 H.member.1 h hw hw' ?_
    intro l hl h'
    rcases hc (H.right.finite_sub hl) h' with rfl|hh|rfl
    · exact False.elim (Set.disjoint_left.mp H.grid.tv H.id hl)
    · exact hh
    · exact False.elim (Set.disjoint_left.mp H.grid.vw hl H.kf)
  rw [selected,hu k H.finite_k.1,hv _ (Set.disjoint_left.mp H.grid.tw.symm H.kf),
    hw _ (Set.disjoint_left.mp H.grid.vw.symm H.kf),zero_add,zero_add]
  refine single_coefficient H.finite_k.1 H.member.1 h ht ht' ?_
  intro l hl h'
  rcases hc (H.third.finite_sub hl) h' with rfl|rfl|hh
  · exact False.elim (Set.disjoint_left.mp H.grid.tw H.id hl)
  · exact False.elim (Set.disjoint_left.mp H.grid.vw H.je hl)
  exact hh

end

def bill (a b : I → M F₃) (C : I → V F₃) (X Y : M F₃) (i : I) :=
  (trace (a i * X) * trace (b i * Y)) • C i

omit [Fintype I] in
theorem bill_w (h : selected b c a W Z Y i) :
    bill a b C W Y i = residue c Z C i := by
  have hn : trace (c i * Z) ≠ 0 := by
    intro hn
    simp [selected,hn] at h
  have he : trace (a i * W) * trace (b i * Y) = (trace (c i * Z))⁻¹ := by
    apply mul_left_cancel₀ hn
    rw [mul_inv_cancel₀ hn,← mul_assoc]
    exact h
  rw [bill,residue,he]

omit [Fintype I] in
theorem bill_bottom (h : selected b c a W Z Y i) :
    bill a b C (dy p z) Y i = response a c W Z z C i p := by
  have hn : trace (c i * Z) * trace (a i * W) ≠ 0 := by
    intro hn
    rw [selected,hn,zero_mul] at h
    exact zero_ne_one h
  have he : trace (b i * Y) = (trace (c i * Z) * trace (a i * W))⁻¹ := by
    apply mul_left_cancel₀ hn
    rw [mul_inv_cancel₀ hn]
    exact h
  rw [bill,response_apply,he,smul_smul]

omit [Fintype I] in
theorem bill_other (h : selected b c a W Z Y i)
    (hu : trace (a i * X) = α * trace (a i * dy p z)) :
    bill a b C X Y i = α • response a c W Z z C i p := by
  rw [← bill_bottom h,bill,bill,hu,mul_assoc,smul_smul]

variable (H : FiveGrid a b c s P S T u g Q d e f z x y x' y' x₁ y₁ r C W D Z α β i j k)
include H

theorem calc3 (hx : X ∈ S) (hy : Y ∈ perp (hull b g)) :
    X *ᵥ (Y *ᵥ r) = bill a b C X Y i + bill a b C X Y j + bill a b C X Y k := by
  have he : X *ᵥ (Y *ᵥ r) = ∑ l, bill a b C X Y l := by
    apply sub_eq_zero.mp
    refine zero_of_dot fun v => ?_
    rw [sub_dotProduct,H.eval hx]
    simp only [dotProduct,Finset.sum_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [bill,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
    ring
  have hij : i ≠ j := by
    intro heq
    exact Set.disjoint_left.mp H.grid.tv H.id (heq.symm ▸ H.je)
  have hik : i ≠ k := by
    intro heq
    exact Set.disjoint_left.mp H.grid.tw H.id (heq.symm ▸ H.kf)
  have hjk : j ≠ k := by
    intro heq
    exact Set.disjoint_left.mp H.grid.vw H.je (heq.symm ▸ H.kf)
  rw [he,← Finset.sum_subset (Finset.subset_univ ({i,j,k} : Finset I)) (by
    intro l _ hl
    by_cases h : l ∈ seen a X
    · by_cases hg : l ∈ g
      · rw [bill,mem_perp_hull.mp hy _ hg,mul_zero,zero_smul]
      have h₀ : C l = 0 := by_contra fun hn => hl (by
        simpa only [Finset.mem_insert,Finset.mem_singleton] using H.spots ⟨H.scope ⟨X,hx,h⟩,hg⟩ hn)
      rw [bill,h₀,smul_zero]
    rw [bill,show trace (a l * X) = 0 from not_not.mp h,zero_mul,zero_smul])]
  simp [hij,hik,hjk,add_assoc]

theorem sums :
    ∃ u₁ u₂ : F₃, ∀ p ∈ P,
      response a c W Z z C i p + response a c W Z z C j p + response a c W Z z C k p = u₁ • p ∧
      α • response a c W Z z C j p + β • response a c W Z z C k p = u₂ • p := by
  obtain ⟨v,hv⟩ := H.compare H.motion.Z_mem H.motion.vert H.finite_i H.ci H.finite_k H.ck
  obtain ⟨w,hw⟩ := H.compare H.motion.Z_mem H.motion.vert H.finite_j H.cj H.finite_k H.ck
  refine ⟨v+w,α*w,fun p hp => ?_⟩
  let R := response a c W Z z C
  have he : R k p + R k p + R k p = 0 := by
    funext l
    exact (by decide : ∀ t : F₃, t+t+t=0) _
  constructor
  · rw [add_smul,← hv _ hp,← hw _ hp]
    exact sub_eq_zero.mp (by
      change R i p + R j p + R k p - (R i p - R k p + (R j p - R k p)) = 0
      rw [← he];abel)
  rw [← smul_smul,← hw _ hp,smul_sub,eq_neg_of_add_eq_zero_right H.alpha_beta.2.2,neg_smul,sub_eq_add_neg]

theorem represent {X : M F₃} (hx : X ∈ rectangle P Q) : ∃ p ∈ P, X = dy p z := by
  have hh : X = dy (X *ᵥ x) z := by
    ext i j
    have hi : X i ∈ F₃ ∙ z := by
      rw [Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr H.left.z_mem)
        ((finrank_span_singleton H.left.z_ne).trans H.line.symm)]
      exact mem_rows.mp hx.2 _
    obtain ⟨v,hv⟩ := mem_span_singleton.mp hi
    rw [dy,vecMulVec_apply,mulVec,← hv,smul_dotProduct,H.left.factor,smul_eq_mul,mul_one]
    rfl
  refine ⟨X *ᵥ x,?_,hh⟩
  exact (dy_cols_iff H.left.z_ne).mp (hh ▸ hx.1)

theorem read_row (p : V F₃) : dy p z *ᵥ x = p := by
  funext l
  rw [dy,mulVec]
  change ((p l) • z) ⬝ᵥ x = _
  rw [smul_dotProduct,H.left.factor,smul_eq_mul,mul_one]

theorem impossible : False := by
  obtain ⟨Y,hy,hi,hj,hk⟩ := H.select
  obtain ⟨v,w,hh⟩ := H.sums
  let L : V F₃ := v • x + (w / α) • (x' - x)
  have he : Y *ᵥ r = L := by
    refine sub_eq_zero.mp (H.motion.detect H.right.toFiveFour H.away ?_ ?_)
    · intro X hX
      obtain ⟨U,hU,h⟩ := H.motion.upto hX
      obtain ⟨p,hp,rfl⟩ := H.represent hU
      have hu := H.motion.vanish H.left H.right H.alpha hX hU
        (h e H.right.finite_sub _ H.alpha)
      rw [H.read_row] at hu
      have h₀ : trace (a i * X) = 0 * trace (a i * dy p z) := by
        rw [zero_mul];exact mem_perp_hull.mp hX.2 _ H.id
      have h₁ := mem_perp_hull.mp (h e H.right.finite_sub _ H.alpha).2 _ H.je
      have h₂ := mem_perp_hull.mp (h f H.third.finite_sub _ H.beta).2 _ H.kf
      rw [Matrix.mul_sub,trace_sub,Matrix.mul_smul,trace_smul,smul_eq_mul,sub_eq_zero] at h₁ h₂
      rw [mulVec_sub,H.calc3 hX.1 hy,bill_other hi h₀,bill_other hj h₁,bill_other hk h₂,
        zero_smul,zero_add,(hh p hp).2]
      unfold L
      rw [mulVec_add,mulVec_smul,mulVec_smul,mulVec_sub,H.left.kills hX,hu,sub_zero,
        smul_zero,zero_add,smul_smul,div_mul_cancel₀ _ H.alpha_beta.1,sub_self]
    intro X hX
    obtain ⟨p,hp,rfl⟩ := H.represent hX
    rw [mulVec_sub,H.calc3 (H.sub_pencil hX) hy,bill_bottom hi,bill_bottom hj,bill_bottom hk,
      (hh p hp).1]
    unfold L
    rw [mulVec_add,mulVec_smul,mulVec_smul,mulVec_sub,← H.left.row_mul hX H.right.factor,
      sub_self,smul_zero,add_zero,H.read_row,sub_self]
  have hw := H.calc3 H.member.1 hy
  rw [bill_w hi,bill_w hj,bill_w hk,he] at hw
  refine H.no_sum (hw.symm.trans ?_)
  unfold L
  rw [mulVec_add,mulVec_smul,mulVec_smul,mulVec_sub,H.vacant,H.swap.vacant,sub_zero,
    smul_zero,smul_zero,zero_add]

end FiveGrid

end

namespace FiveFinite

omit [Fintype I] in
theorem rows_send (hy : Y ∈ byRows L) (X : M F₃) : X * Y ∈ byRows L := by
  apply mem_rows.mpr
  intro i
  have ht : Yᵀ ∈ byCols L := mem_cols.mpr (by rw [transpose_transpose];exact mem_rows.mp hy)
  have := mem_cols.mp (cols_sends le_rfl ht Xᵀ) i
  rw [← transpose_mul,transpose_transpose] at this
  exact this

omit [Fintype I] in
theorem into (hy : Y ∈ byRows (normal L)) (hx : x ∈ L) : Y *ᵥ x = 0 := by
  ext i
  exact normal_mem.mp (mem_rows.mp hy i) _ hx

omit [Fintype I] in
theorem image_ge (hh : Shape P S) (hp : p ≠ 0) : 2 ≤ finrank F₃ (S.map (evalColumn p)) := by
  by_contra! hsmall
  have hl : S ⊓ (evalColumn p).ker ≤ byRows (normal (F₃ ∙ p)) :=
    fun X hx => zero_at_vector hx.2
  have := dim_map (evalColumn p) S
  have := hh.dim
  have := finrank_mono (right_min.mpr hl)
  rw [hh.wide inf_le_left (by omega),plane_normal (finrank_span_singleton hp)] at this
  omega

end FiveFinite

theorem FiveCrowd.impossible (H : FiveCrowd a b c s P S T u) : False := by
  obtain ⟨g,Q,D⟩ := H.finite
  have hm : g.ncard = 5 := by
    refine le_antisymm ?_ D.large
    by_contra! hsmall
    obtain ⟨t,ht,ht'⟩ := Set.exists_subset_card_eq hsmall
    have := D.lift ht
    have := D.wide ht (by omega)
    exact H.no_six ht'.le (by omega)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,he⟩ := D.grid5 hm
  exact he.impossible

theorem FiveFrame.has_private (H : FiveFrame a b c s P S T u)
    (hh : Shape P S) : ∃ Z ∈ T, Z ≠ 0 ∧ 1 ≤ finrank F₃ (omitOn a S (seen (maskList c s) Z)) := by
  by_contra! hsmall
  exact FiveCrowd.impossible ⟨H,hh,fun Z hz hZ => by
    have := hsmall Z hz hZ
    have := read_sum a S (seen (maskList c s) Z)
    have := H.dim;unfold omitOn at *;omega⟩

end

end Lemmata.MatmulRank23.Ternary
