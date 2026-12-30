module

public import Lemmata.MatmulRank23.Ternary.FiveContradiction3

/-!
# The quotient by a direction of rank two (4 of 4)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z : M F₃}
    {S T H : Family F₃} {P Q L : Lines F₃} {p x z q y r : V F₃}
    {s t w u v D E F G : Set I} {i j k l e : I}

/-- Contribution of a set of positions to the matrix output. -/
def fyBlend (a b c : I → M F₃) (t : Set I) : M F₃ →ₗ[F₃] M F₃ →ₗ[F₃] M F₃ :=
  LinearMap.mk₂ F₃ (fun X Y => synth c t (words a t X * words b t Y))
    (by intros;rw [map_add,add_mul,map_add]) (by intros;rw [map_smul,smul_mul_assoc,map_smul])
    (by intros;rw [map_add,mul_add,map_add]) (by intros;rw [map_smul,mul_smul_comm,map_smul])

namespace fyBlend

theorem form (a b c : I → M F₃) (t : Set I) (X Y : M F₃) :
    fyBlend a b c t X Y = ∑ i ∈ t.toFinset, (trace (a i * X) * trace (b i * Y)) • c i := by
  change synth c t (words a t X * words b t Y) = _
  rw [Fintype.linearCombination_apply]
  exact (sum_subtype (p := (· ∈ t)) t.toFinset (fun i => Set.mem_toFinset)
    (fun i => (trace (a i * X) * trace (b i * Y)) • c i)).symm

theorem inside (a b c : I → M F₃) (t : Set I) (X Y : M F₃) :
    fyBlend a b c t X Y ∈ hull c t := by
  rw [← sum_image]
  exact ⟨words a t X * words b t Y,rfl⟩

theorem vanish (hy : Y ∈ perp (hull b t)) (X : M F₃) : fyBlend a b c t X Y = 0 := by
  rw [form]
  exact Finset.sum_eq_zero fun _ hi => by
    rw [mem_perp_hull.mp hy _ (Set.mem_toFinset.mp hi),mul_zero,zero_smul]

theorem restrict (ht : t ⊆ s) (he : s ∩ seen a X ∩ seen b Y ⊆ t) :
    fyBlend a b c s X Y = fyBlend a b c t X Y := by
  rw [form,form]
  refine (Finset.sum_subset (Set.toFinset_subset_toFinset.mpr ht) ?_).symm
  intro i hi hin
  have hh : trace (a i * X) * trace (b i * Y) = 0 := by
    by_contra hn
    obtain ⟨hx,hy⟩ := not_or.mp (mt mul_eq_zero.mpr hn)
    exact hin (Set.mem_toFinset.mpr (he ⟨⟨Set.mem_toFinset.mp hi,hx⟩,hy⟩))
  rw [hh,zero_smul]

theorem singleton (hi : i ∈ t) (he : t ∩ seen a X ∩ seen b Y ⊆ {i}) :
    fyBlend a b c t X Y = (trace (a i * X) * trace (b i * Y)) • c i := by
  rw [restrict (Set.singleton_subset_iff.mpr hi) he,form];simp

theorem lower (ht : t ⊆ seen a X) :
    width b t + width c t ≤ finrank F₃ (fyBlend a b c t X).range + t.ncard := by
  let V := (words b t).range.map (scale (words a t X))
  have hd : finrank F₃ V = width b t := by
    unfold V
    rw [dim_inj _ _ (scale_inj (v := words a t X) (fun i => ht i.property))]
    rw [LinearMap.range_eq_map];exact read_top b t
  have he : V.map (synth c t) ≤ (fyBlend a b c t X).range := by
    rintro _ ⟨_,⟨_,⟨Y,rfl⟩,rfl⟩,rfl⟩
    exact ⟨Y,rfl⟩
  have hh := Nat.add_le_add (finrank_mono he)
    (finrank_mono (inf_le_right : V ⊓ (synth c t).ker ≤ (synth c t).ker))
  rw [dim_map,hd] at hh
  have := synth_dim c t;omega

end fyBlend

section

open Hyper High FiveOuter

/-- An input in the second slot supported on one selected coordinate in w. -/
structure FyPin (b c : I → M F₃) (w : Set I) (i : I) (B : M F₃) : Prop where
  inside : i ∈ w
  chosen : i ∈ seen b B
  focus : B ∈ FiveOuter.focus b w {i}
  axis : (c i).rank = 1
  agree : rPart (c i) = rPart B

section

open Hyper High FiveOuter

variable {g d f g' w' : Set I} {R A B Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W : M F₃}

namespace FyTrip

variable (h : FyTrip a b c s P S T u g w J)
include h

theorem isolated (hi : i ∈ s \ u) : ∃ B ∈ focus b w {i}, i ∈ seen b B := by
  have hw := h.decompose.ge (.inr hi)
  have hg : g ⊆ w \ {i} := fun j hj =>
    ⟨h.decompose.ge (.inl hj),fun he => hi.2 (h.sub_g ((show j = i from he) ▸ hj))⟩
  have hh := h.slack hg Set.sdiff_subset
  rw [Set.ncard_sdiff_singleton_of_mem hw,h.twelve] at hh
  have hd := dim_perp_hull b (w \ {i})
  obtain ⟨B,hB,hB0⟩ := nonzero_of_dim (A := focus b w {i}) (by unfold focus;omega)
  refine ⟨B,hB,fun hn => ?_⟩
  have hu : B ∈ perp (hull b w) := by
    refine mem_perp_hull.mpr fun j hj => ?_
    by_cases he : j = i
    · exact he.symm ▸ hn
    exact mem_perp_hull.mp hB _ ⟨hj,he⟩
  have he := dim_perp_hull b w
  have := h.long
  exact hB0 ((Submodule.finrank_eq_zero.mp (by omega : finrank F₃ (perp (hull b w)) = 0)).le hu)

theorem blend (hx : X ∈ S) (Y : M F₃) :
    X * Y = fyBlend a b c (s \ w) X Y + fyBlend a b c w X Y := by
  rw [(h.computes hx).out,fyBlend.form,fyBlend.form,
    ← Finset.sum_union]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext i;simp only [Finset.mem_union,Set.mem_toFinset,Set.mem_sdiff]
    have := h.sub_w;grind
  simp only [Finset.disjoint_left,Set.mem_toFinset,Set.mem_sdiff];grind

theorem blend_focus (hx : X ∈ S) (hy : Y ∈ focus b w t) (ht : t ⊆ w) :
    X * Y = fyBlend a b c (s \ w) X Y + fyBlend a b c t X Y := by
  rw [h.blend hx,fyBlend.restrict ht (show w ∩ seen a X ∩ seen b Y ⊆ t from
    fun _ hi => by_contra fun hn => hi.2 (mem_perp_hull.mp hy _ ⟨hi.1.1,hn⟩))]

end FyTrip

open Hyper High FiveOuter

variable {g d f g' w' : Set I} {R A B Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W : M F₃}

namespace FyAxes

variable (h : FyAxes a b c s P S T u g w J X Y Z)
include h

theorem pin_at (hi : i ∈ s \ u) (hx : i ∈ seen a X) :
    ∃ B, FyPin b c w i B := by
  have hw := h.decompose.ge (.inr hi)
  obtain ⟨B,hb,hb'⟩ := h.isolated hi
  have hp : i ∈ fyPure a X Y Z := by
    refine ⟨hx,fun hj => hi.2 (h.sub_g ?_)⟩
    rcases hj with hj|hj
    · exact h.mixed_sub ⟨hx,hj⟩
    exact h.rotate.rotate.mixed_sub ⟨hj,hx⟩
  have hk := h.pure_focus (fy_focus_mono (Set.singleton_subset_iff.mpr hp) hb)
  have hr : B.rank = 1 := Nat.le_antisymm
    ((rank_le_cols hk).trans (normal_line h.rotate.pair_long).le)
    (rank_nonzero (fun hn => hb' (by rw [hn,mul_zero,trace_zero])))
  have he := Formula.single_test h.formula (show seen a X ∩ seen b B ⊆ {i} from
    fun _ hj => by_contra fun hn => hj.2 (mem_perp_hull.mp hb _ ⟨h.confined_w h.hx hj.1,hn⟩))
  have hh : c i ∈ byRows (rPart B) :=
    (Submodule.smul_mem_iff _ (mul_ne_zero hx hb')).mp (he ▸ FiveFinite.rows_send (row_space B) X)
  have hl := rPart_le.mpr hh
  have hm := finrank_mono hl;rw [rPart_dim,rPart_dim,hr] at hm
  have hu := rank_nonzero (h.formula.cycle.cycle.live22 h.count i)
  exact ⟨B,hw,hb',hb,by omega,Submodule.eq_of_le_of_finrank_eq hl
    (by rw [rPart_dim,rPart_dim,hr];omega)⟩

theorem pin (hi : i ∈ s \ u) : ∃ B, FyPin b c w i B := by
  rcases h.cover.ge (h.decompose.ge (.inr hi)) with (hx|hy)|hz
  · exact h.pin_at hi hx
  · exact h.rotate.pin_at hi hy
  exact h.rotate.rotate.pin_at hi hz

end FyAxes

end

section

variable {U J : Family F₃} {A B C : M F₃}

namespace FyPin

variable (hp : FyPin b c w i B)
include hp

omit [Fintype I]

theorem live : B ≠ 0 := fun hn => hp.chosen (by rw [hn,mul_zero,trace_zero])

theorem line : finrank F₃ (rPart (c i)) = 1 := (rPart_dim _).trans hp.axis

theorem read_unique (hi : j ∈ w) (hj : j ∈ seen b B) : j = i :=
  by_contra fun hn => hj (mem_perp_hull.mp hp.focus _ ⟨hi,hn⟩)

theorem true_row (A : M F₃) : A * B ∈ byRows (rPart (c i)) := by
  rw [hp.agree]
  exact FiveFinite.rows_send (row_space B) A

end FyPin

structure FyFive (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (S T : Family F₃) (u g w : Set I) (J : Family F₃) (X Y Z : M F₃) : Prop
    extends FyAxes a b c s P S T u g w J X Y Z where
  cost : finrank F₃ (relations a c S T s) = 5

open Hyper High FiveOuter

variable {g d f g' w' : Set I} {R Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}

namespace FyFive

variable (h : FyFive a b c s P S T u g w J X Y Z)
include h

theorem zeros : (s \ u).ncard = 5 := h.low_zeros h.cost

theorem two_left : finrank F₃ (omitOn a S g) = 2 := (h.low_lane h.cost).2.1

theorem pin_eq (hp : FyPin b c w i B) (ha : A ∈ S) :
    A * B = fyBlend a b c (s \ w) A B + (trace (a i * A) * trace (b i * B)) • c i := by
  rw [h.blend ha,fyBlend.singleton hp.inside (fun _ hj => hp.read_unique hj.1.1 hj.2)]

theorem pin_row (hp : FyPin b c w i B) (ha : A ∈ S) :
    fyBlend a b c (s \ w) A B ∈ byRows (rPart (c i)) := by
  rw [eq_sub_of_add_eq (h.pin_eq hp ha).symm]
  exact sub_mem (hp.true_row A) (smul_mem _ _ (row_space _))

theorem pin_live (hp : FyPin b c w i B) :
    ∃ A ∈ S, fyBlend a b c (s \ w) A B ≠ 0 := by
  by_contra! hbad
  have hh : P ≤ cPart (c i) := output_span h.shape hp.live (fun A hA => by
    rw [h.pin_eq hp hA,hbad A hA,zero_add];exact smul_mem _ _ (columns _))
  have hd := finrank_mono hh;rw [h.plane,cPart_dim,hp.axis] at hd;omega

end FyFive

end

section

variable {g d f g' w' : Set I} {R Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}

namespace FyFive

variable (h : FyFive a b c s P S T u g w J X Y Z)
include h

theorem free_dim : finrank F₃ (focus b w (s \ u)) = 5 := by
  have he : w \ (s \ u) = g := by
    have := h.sub_g;rw [h.decompose];grind
  unfold focus;rw [he]
  have := dim_perp_hull b g;have := h.q_width;have := h.length;have := h.twelve;have := h.zeros
  omega

theorem outer_extension (B : M F₃) :
    ∃ B' ∈ focus b w (s \ u), words b (s \ w) B' = words b (s \ w) B := by
  let V := focus b w (s \ u)
  have he : V ⊓ perp (hull b (s \ w)) ≤ focus b s (s \ u) := by
    refine fun A hA => mem_perp_hull.mpr fun i hi => ?_
    by_cases hw : i ∈ w
    · exact mem_perp_hull.mp hA.1 _ ⟨hw,hi.2⟩
    exact mem_perp_hull.mp hA.2 _ ⟨hi.1,hw⟩
  have hh : V.map (words b (s \ w)) = (words b (s \ w)).range := by
    rw [LinearMap.range_eq_map]
    refine Submodule.eq_of_le_of_finrank_le (map_mono le_top) ?_
    change readWidth b ⊤ (s \ w) ≤ readWidth b V (s \ w)
    rw [read_top,h.outer_width]
    have := read_sum b V (s \ w);have := finrank_mono he;have := h.zone.silent_focus
    have hd : finrank F₃ V = 5 := h.free_dim
    omega
  exact hh.ge ⟨B,rfl⟩

theorem projected_free (hl : hull c (s \ u) ≤ byRows L) :
    focus b w (s \ u) ≤ byRows L := by
  intro B hB
  have hh (A : M F₃) (hA : A ∈ J) : A * B ∈ byRows L := hl
    (Panel.supported_output h.formula fun _ hi => by_contra fun hn =>
      hi.2 (mem_perp_hull.mp hB _ ⟨h.confined_w hA hi.1,hn⟩))
  have hd : normal (rightDirs J) = ⊥ := by
    rw [h.long.1]
    have hv := normal_dim (⊤ : Lines F₃);rw [finrank_top,dimV] at hv
    exact Submodule.finrank_eq_zero.mp (Nat.add_left_cancel hv)
  refine mem_rows.mpr fun i => ?_
  rw [← normal_normal L]
  exact normal_mem.mpr fun x hx => congrFun
    (show B *ᵥ x = 0 from hd.le (fy_rows_test hx hh)) i

theorem spans (hl : hull c (s \ u) ≤ byRows L) : L = ⊤ := by
  obtain ⟨A,hA,hA0⟩ := nonzero_of_dim (A := omitOn a S g) (by rw [h.two_left];decide)
  have hh (B : M F₃) : A * B ∈ byRows L := by
    obtain ⟨B',hb,hb'⟩ := h.outer_extension B
    have hd : A * (B-B') ∈ byRows L := by
      refine hl (Panel.supported_output h.formula fun i hi => by_contra fun hn => ?_)
      have hs := (h.shape_full h.shape).le (seen_active a hA.1 hi.1)
      have hr : i ∈ s \ w := ⟨hs,fun hw =>
        hi.1 (mem_perp_hull.mp hA.2 _ ((h.decompose.le hw).resolve_right hn))⟩
      exact hi.2 (by rw [Matrix.mul_sub,trace_sub,sub_eq_zero];exact (congrFun hb' ⟨i,hr⟩).symm)
    rw [Matrix.mul_sub] at hd
    simpa using add_mem hd (FiveFinite.rows_send (h.projected_free hl hb) A)
  obtain ⟨x,hx⟩ : ∃ x, A *ᵥ x ≠ 0 := by
    by_contra! hbad
    refine hA0 (Matrix.ext fun i j => ?_)
    simpa [mulVec] using congrFun (hbad (Pi.single j (1:F₃))) i
  refine eq_top_iff.mpr fun q _ => (dy_rows_iff hx).mp ?_
  have he := hh (dy x q)
  rw [dy,mul_vecMulVec] at he;exact he

end FyFive

end

structure FyBasis (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (S T : Family F₃) (u g w : Set I) (J : Family F₃) (X Y Z : M F₃)
    (i j k : I) (B C D : M F₃) : Prop
    extends FyFive a b c s P S T u g w J X Y Z where
  si : i ∈ s \ u
  sj : j ∈ s \ u
  sk : k ∈ s \ u
  bi : FyPin b c w i B
  bj : FyPin b c w j C
  bk : FyPin b c w k D
  rows : rPart (c i) ⊔ rPart (c j) ⊔ rPart (c k) = ⊤

open Hyper High FiveOuter

variable {g d f g' w' : Set I} {R Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}

namespace FyFive

variable (h : FyFive a b c s P S T u g w J X Y Z)
include h

theorem add_axis (hl : L ≠ ⊤) :
    ∃ i ∈ s \ u, ∃ B, FyPin b c w i B ∧ finrank F₃ (L ⊔ rPart (c i) : Lines F₃) = finrank F₃ L + 1 := by
  obtain ⟨i,hi,he⟩ : ∃ i ∈ s \ u, c i ∉ byRows L := by
    by_contra! hbad
    exact hl (h.spans (hull_le.mpr hbad))
  obtain ⟨B,hb⟩ := h.pin hi
  have hh := finrank_lt_finrank_of_lt (lt_of_le_not_ge le_sup_left
    (show ¬ L ⊔ rPart (c i) ≤ L from fun hn => he (rPart_le.mp (le_sup_right.trans hn))))
  have hd := dim_join L (rPart (c i));rw [hb.line] at hd
  exact ⟨i,hi,B,hb,Nat.le_antisymm hd hh⟩

theorem choose : ∃ i j k B C D, FyBasis a b c s P S T u g w J X Y Z i j k B C D := by
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show (s \ u).ncard ≠ 0 by rw [h.zeros];decide)
  obtain ⟨B,hb⟩ := h.pin hi
  obtain ⟨j,hj,C,hc,he⟩ := h.add_axis (L := rPart (c i)) (by
    intro ht;have hh := hb.line;rw [ht,finrank_top,dimV] at hh;omega)
  rw [hb.line] at he
  obtain ⟨k,hk,D,hd,he'⟩ := h.add_axis (L := rPart (c i) ⊔ rPart (c j)) (by
    intro ht;rw [ht,finrank_top,dimV] at he;omega)
  refine ⟨_,_,_,_,_,_,h,hi,hj,hk,hb,hc,hd,Submodule.eq_of_le_of_finrank_eq le_top ?_⟩
  rw [he',he,finrank_top,dimV]

end FyFive

open Hyper High FiveOuter

variable {g d f g' w' : Set I} {R Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}

namespace FyBasis

variable (h : FyBasis a b c s P S T u g w J X Y Z i j k B C D')
include h

theorem next : FyBasis a b c s P S T u g w J X Y Z j k i C D' B :=
  ⟨h.toFyFive,h.sj,h.sk,h.si,h.bj,h.bk,h.bi,by rw [sup_comm _ (rPart (c i)),← sup_assoc,h.rows]⟩

theorem flip : FyBasis a b c s P S T u g w J X Y Z j i k C B D' :=
  ⟨h.toFyFive,h.sj,h.si,h.sk,h.bj,h.bi,h.bk,by rw [sup_comm (rPart (c j)),h.rows]⟩

theorem gap : Disjoint (rPart (c i)) (rPart (c j) ⊔ rPart (c k)) := by
  apply disjoint_iff.mpr
  rw [← Submodule.finrank_eq_zero]
  have hh := finrank_sup_add_finrank_inf_eq (rPart (c i)) (rPart (c j) ⊔ rPart (c k))
  rw [← sup_assoc,h.rows,finrank_top,dimV,h.bi.line] at hh
  have hd := dim_join (rPart (c j)) (rPart (c k));rw [h.bj.line,h.bk.line] at hd
  omega

theorem independent (ha : A ∈ byRows (rPart (c i)))
    (hb : A ∈ byRows (rPart (c j) ⊔ rPart (c k))) : A = 0 := by
  exact Matrix.ext fun i _ => congrFun
    (Submodule.disjoint_def.mp h.gap _ (mem_rows.mp ha i) (mem_rows.mp hb i)) _

end FyBasis

end

def fyImage (a b c : I → M F₃) (t : Set I) (S : Family F₃) (B : M F₃) :=
  S.map ((fyBlend a b c t).flip B)

section

open Hyper High FiveOuter

section

variable {g d f g' w' : Set I} {R Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}

namespace FyFive

variable (h : FyFive a b c s P S T u g w J X Y Z)
include h

theorem image_nonzero (hp : FyPin b c w i B) : 1 ≤ finrank F₃ (fyImage a b c (s \ w) S B) := by
  obtain ⟨A,ha,ha'⟩ := h.pin_live hp
  have hm : fyBlend a b c (s \ w) A B ∈ fyImage a b c (s \ w) S B := ⟨A,ha,rfl⟩
  have he := finrank_mono ((span_singleton_le_iff_mem _ _).mpr hm)
  rwa [finrank_span_singleton ha'] at he

theorem image_rows (hp : FyPin b c w i B) :
    fyImage a b c (s \ w) S B ≤ byRows (rPart (c i)) := by
  intro R hr
  obtain ⟨A,ha,he⟩ := Submodule.mem_map.mp hr
  rw [← he,LinearMap.flip_apply]
  exact h.pin_row hp ha

theorem image_physical (hp : FyPin b c w i B) (hi : i ∈ s \ u) :
    fyImage a b c (s \ w) S B ≤ hull c (s \ w) ⊓ byCols P := by
  intro R hr
  obtain ⟨A,ha,he⟩ := Submodule.mem_map.mp hr
  rw [← he,LinearMap.flip_apply]
  refine ⟨fyBlend.inside _ _ _ _ A B,?_⟩
  change fyBlend a b c (s \ w) A B ∈ byCols P
  rw [eq_sub_of_add_eq (h.pin_eq hp ha).symm]
  exact sub_mem (cols_sends h.block ha B) (smul_mem _ _ (h.zone.silent (mem_hull c hi)))

theorem physical_width :
    finrank F₃ (hull c (s \ w) ⊓ byCols P : Family F₃) < width c (s \ w) := by
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show (s \ w).ncard ≠ 0 by rw [h.outer_size];decide)
  exact finrank_lt_finrank_of_lt (lt_of_le_not_ge inf_le_left
    (fun hn => h.zone.exterior (h.out_sub hi) (hn (mem_hull c hi)).2))

end FyFive

open Hyper High FiveOuter

variable {g d f g' w' : Set I} {R Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}

namespace FyBasis

variable (h : FyBasis a b c s P S T u g w J X Y Z i j k B C D')
include h

theorem direct :
    Disjoint (fyImage a b c (s \ w) S B)
      (fyImage a b c (s \ w) S C ⊔ fyImage a b c (s \ w) S D') := by
  have he := sup_le ((h.image_rows h.bj).trans (rows_sub (le_sup_left (b := rPart (c k)))))
    ((h.image_rows h.bk).trans (rows_sub le_sup_right))
  exact Submodule.disjoint_def.mpr fun _ ha hb => h.independent (h.image_rows h.bi ha) (he hb)

theorem sizes :
    let r (B : M F₃) := finrank F₃ (fyImage a b c (s \ w) S B)
    4 ≤ width c (s \ w) ∧ r B + r C + r D' ≤ 4 := by
  let V := fyImage a b c (s \ w) S
  have hh := finrank_sup_add_finrank_inf_eq (V B) (V C ⊔ V D')
  have hd := finrank_sup_add_finrank_inf_eq (V C) (V D')
  have he : Disjoint (V C) (V D') := h.next.direct.mono_right le_sup_left
  rw [show V B ⊓ (V C ⊔ V D') = ⊥ from h.direct.eq_bot,finrank_bot] at hh
  rw [he.eq_bot,finrank_bot] at hd
  have hu := finrank_mono (sup_le (h.image_physical h.bi h.si)
    (sup_le (h.image_physical h.bj h.sj) (h.image_physical h.bk h.sk)))
  have := h.physical_width;have := width_le c (s \ w);have := h.outer_size
  have := h.image_nonzero h.bi;have := h.image_nonzero h.bj;have := h.image_nonzero h.bk
  unfold V at *;dsimp;omega

end FyBasis

end

variable {g d f g' w' : Set I} {R A B Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W : M F₃}

namespace FyTrip

variable (h : FyTrip a b c s P S T u g w J)
include h

theorem outer_diag (ht : t ⊆ s \ w) (hn : t.ncard = 3) (hb : width b t = 2) :
    width c t = 3 := by
  obtain ⟨U,hu,hd,h₀,A,hA,hA0,hA'⟩ := h.outer_pencil
  have hh : active (flipList c) (turn U) = sᶜ ∪ s \ w := (flip_active _ _).trans h₀
  have hd' := (turn_dim _).trans hd
  have hl : LeastSupport (flipList c) (turn U) := by
    intro a' b' c' h'
    rw [hh,h.ten]
    exact (h.caps.pencil h' (normal_line h.plane) (flip_subset hu) hd'.ge rfl).1
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show t.ncard ≠ 0 by omega)
  have he : seen (flipList c) Aᵀ = sᶜ := (seen_transpose _ _).trans hA'
  have ha := dim_cut _ _ (hh.ge (Or.inr (ht hi)))
  rw [hd'] at ha
  have hc : F₃ ∙ Aᵀ = cut (flipList c) (turn U) i := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact (span_singleton_le_iff_mem _ _).mpr
        ⟨turn_mem.mpr (by rwa [transpose_transpose]),not_not.mp (fun hn => he.le hn (ht hi).1)⟩
    rw [finrank_span_singleton (fun hn => hA0 (transpose_eq_zero.mp hn))];exact (Nat.succ.inj ha).symm
  have ht' : t ⊆ cell (flipList c) (turn U) i := by
    rw [cell,← hc,active_line,he,hh]
    exact fun _ hj => ⟨.inr (ht hj),fun hn => hn (ht hj).1⟩
  rw [← flip_width]
  exact FiveSwap.three hl h.formula.cycle.cycle.flip ht' hn ((flip_width _ _).trans hb)

end FyTrip

open Hyper High FiveOuter

variable {g d f g' w' : Set I} {R Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}

namespace FyBasis

variable (h : FyBasis a b c s P S T u g w J X Y Z i j k B C D')
include h

theorem private_rank (ha : A ∈ omitOn a S g) (ha0 : A ≠ 0) :
    2 ≤ finrank F₃ (fyBlend a b c (s \ w) A).range := by
  let R := s \ w
  let t := R ∩ seen a A
  have ht : t ⊆ R := Set.inter_subset_left
  have hs : t.Nonempty := by
    obtain ⟨i,hi,hu⟩ := h.zone.hits_u ha.1 ha0
    exact ⟨i,⟨h.sub hu,fun hw => hi (mem_perp_hull.mp ha.2 _
      ((h.decompose.le hw).resolve_right (fun hs => hs.2 hu)))⟩,hi⟩
  have he : fyBlend a b c R A = fyBlend a b c t A := by
    apply LinearMap.ext
    intro B
    exact fyBlend.restrict ht Set.inter_subset_left
  rw [he]
  have hl := fyBlend.lower (c := c) (b := b) (show t ⊆ seen a A from Set.inter_subset_right)
  have hr := h.sizes.1
  by_cases hh : t = R
  · rw [hh,h.outer_width,h.outer_size] at hl
    rw [hh];unfold R at *;omega
  have hd : readWidth a S (R \ t) = 1 := by
    have hu := fy_read_lost ha.1 (show R \ t ⊆ R \ seen a A by unfold t;grind)
      (show (R ∩ seen a A).Nonempty from hs)
    rw [h.outer_rank] at hu
    have hp : (R \ t).Nonempty := Set.sdiff_nonempty.mpr (fun hn => hh (Set.Subset.antisymm ht hn))
    have := (h.zone.limits (show R \ t ⊆ s from Set.sdiff_subset.trans Set.sdiff_subset)).1
      ((Set.ncard_pos (s := R \ t)).mpr hp)
    omega
  have hm := (h.zone.limits (show R \ t ⊆ s from Set.sdiff_subset.trans Set.sdiff_subset)).2.1
  have hw := h.split_outer ht;rw [hd] at hw
  have hs := Set.ncard_sdiff_add_ncard_of_subset ht
  have := h.outer_size;have := width_drop c ht
  have hv := h.outer_diag ht
  unfold R at *;omega

end FyBasis

end

def fyClass (b : I → M F₃) (t : Set I) (B : M F₃) := perp (hull b t) ⊔ F₃ ∙ B

def fyRest (b : I → M F₃) (t : Set I) (C D : M F₃) := fyClass b t C ⊔ F₃ ∙ D

section

open Hyper High FiveOuter

variable {g d f g' w' : Set I} {R Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}

namespace FyFive

variable (h : FyFive a b c s P S T u g w J X Y Z)
include h

theorem out_class (hp : FyPin b c w i B) : B ∉ perp (hull b (s \ w)) := by
  obtain ⟨A,hA,hA'⟩ := h.pin_live hp
  exact fun hn => hA' (fyBlend.vanish hn A)

theorem class_dim (hp : FyPin b c w i B) :
    finrank F₃ (fyClass b (s \ w) B) = 7 := by
  rw [fyClass,dim_extend (h.out_class hp)]
  have := dim_perp_hull b (s \ w);have := h.outer_width;omega

end FyFive

section

open Hyper High FiveOuter

variable {g d f g' w' : Set I} {R Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}

namespace FyBasis

variable (h : FyBasis a b c s P S T u g w J X Y Z i j k B C D')
include h

theorem rest_row (he : E' ∈ fyRest b (s \ w) C D') (ha : A ∈ S) :
    fyBlend a b c (s \ w) A E' ∈ byRows (rPart (c j) ⊔ rPart (c k)) := by
  obtain ⟨U,hu,D,hD,rfl⟩ := mem_sup.mp he
  obtain ⟨V,hv,L,hL,rfl⟩ := mem_sup.mp hu
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp hD
  obtain ⟨e,rfl⟩ := mem_span_singleton.mp hL
  rw [map_add,map_add,map_smul,map_smul,fyBlend.vanish hv A,zero_add]
  exact add_mem (smul_mem _ _ (rows_sub le_sup_left (h.pin_row h.bj ha)))
    (smul_mem _ _ (rows_sub le_sup_right (h.pin_row h.bk ha)))

theorem out_rest : B ∉ fyRest b (s \ w) C D' := by
  obtain ⟨A,hA,hA'⟩ := h.pin_live h.bi
  exact fun hn => hA' (h.independent (h.pin_row h.bi hA) (h.rest_row hn hA))

theorem rest_dim : finrank F₃ (fyRest b (s \ w) C D') = 8 := by
  have hd : D' ∉ fyClass b (s \ w) C := fun hm =>
    h.next.next.out_rest (by rw [fyRest,fyClass,sup_assoc,sup_comm (F₃ ∙ B),← sup_assoc]
                             exact mem_sup_left hm)
  rw [fyRest,dim_extend hd,h.class_dim h.bj]

theorem complete : fyRest b (s \ w) C D' ⊔ F₃ ∙ B = ⊤ := by
  refine Submodule.eq_of_le_of_finrank_eq le_top ?_
  rw [dim_extend h.out_rest,h.rest_dim,finrank_top,dimM]

theorem off_rest (he : ∀ A ∈ S, fyBlend a b c (s \ w) A E' ∈ byRows (rPart (c j) ⊔ rPart (c k))) :
    E' ∈ fyRest b (s \ w) C D' := by
  obtain ⟨V,hV,D,hD,rfl⟩ := mem_sup.mp
    (h.complete.ge (show E' ∈ (⊤ : Family F₃) from trivial))
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp hD
  by_cases hd : d = 0
  · simpa [hd] using hV
  obtain ⟨A,hA,hA'⟩ := h.pin_live h.bi
  have hh := he _ hA;rw [map_add,map_smul] at hh
  have hm := sub_mem hh (h.rest_row hV hA)
  rw [add_sub_cancel_left] at hm
  exact (hA' (h.independent (h.pin_row h.bi hA) ((Submodule.smul_mem_iff _ hd).mp hm))).elim

end FyBasis

end

namespace FyBasis

variable (h : FyBasis a b c s P S T u g w J X Y Z i j k B C D')
include h

theorem line_kernel (hb : finrank F₃ (fyImage a b c (s \ w) S B) = 1) :
    ∃ A ∈ S, fyClass b (s \ w) B = (fyBlend a b c (s \ w) A).ker := by
  let V := omitOn a S g
  let L := (fyBlend a b c (s \ w)).flip B
  have he : finrank F₃ (V.map L) ≤ 1 :=
    (finrank_mono (map_mono inf_le_left : V.map L ≤ S.map L)).trans hb.le
  have hm := dim_map L V
  have hv : finrank F₃ V = 2 := h.two_left
  obtain ⟨A,hA,hA0⟩ := nonzero_of_dim (A := V ⊓ L.ker) (by omega)
  have hh : B ∈ (fyBlend a b c (s \ w) A).ker := LinearMap.mem_ker.mpr
    (by rw [← LinearMap.flip_apply];exact hA.2)
  refine ⟨A,hA.1.1,Submodule.eq_of_le_of_finrank_le
    (sup_le (fun Y hy => LinearMap.mem_ker.mpr (fyBlend.vanish hy A))
      ((span_singleton_le_iff_mem _ _).mpr hh)) ?_⟩
  have hd := (fyBlend a b c (s \ w) A).finrank_range_add_finrank_ker
  rw [dimM] at hd
  rw [h.class_dim h.bi]
  have := h.private_rank hA.1 hA0;omega

theorem dichotomy (hb : finrank F₃ (fyImage a b c (s \ w) S B) = 1)
    (hp : FyPin b c w l E') :
    E' ∈ fyClass b (s \ w) B ∨ E' ∈ fyRest b (s \ w) C D' := by
  obtain ⟨A,hA,he⟩ := h.line_kernel hb
  refine or_iff_not_imp_left.mpr fun hn => ?_
  have h₀ : B ∈ fyClass b (s \ w) B := mem_sup_right (mem_span_singleton_self _)
  have hd := LinearMap.mem_ker.mp (he.le h₀)
  have hm : fyBlend a b c (s \ w) A E' ∈ byRows (rPart (c j) ⊔ rPart (c k)) := by
    obtain ⟨V,hV,D,hD,he'⟩ := mem_sup.mp
      (h.complete.ge (show E' ∈ (⊤ : Family F₃) from trivial))
    obtain ⟨d,rfl⟩ := mem_span_singleton.mp hD
    rw [← he',map_add,map_smul,hd,smul_zero,add_zero]
    exact h.rest_row hV hA
  have hl := rPart_le.mpr (h.pin_row hp hA)
  have hr := rank_nonzero (fun he' => hn (he.ge (LinearMap.mem_ker.mpr he')))
  have ht := Submodule.eq_of_le_of_finrank_le hl (by rw [hp.line,rPart_dim];exact hr)
  exact h.off_rest fun W hW =>
    rows_sub (ht.ge.trans (rPart_le.mpr hm)) (h.pin_row hp hW)

theorem both_rest (he : E' ∈ fyRest b (s \ w) C D')
    (hf : E' ∈ fyRest b (s \ w) B D') : E' ∈ fyClass b (s \ w) D' := by
  rw [fyRest,fyClass,sup_assoc,sup_comm (F₃ ∙ C),← sup_assoc] at he
  obtain ⟨V,hV,D,hD,rfl⟩ := mem_sup.mp he
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp hD
  by_cases hd : d = 0
  · simpa [hd,fyClass] using hV
  have hu : V ∈ fyRest b (s \ w) B D' := by
    rw [fyRest,fyClass,sup_assoc,sup_comm (F₃ ∙ B),← sup_assoc]
    exact mem_sup_left hV
  have hm := sub_mem hf hu;rw [add_sub_cancel_left] at hm
  exact (h.flip.out_rest ((Submodule.smul_mem_iff _ hd).mp hm)).elim

end FyBasis

namespace FyFive

variable (h : FyFive a b c s P S T u g w J X Y Z)
include h

omit h [Fintype I] in
theorem pair_of_class (hp : FyPin b c w i B) (hq : FyPin b c w j C)
    (hne : j ≠ i) (hc : C ∈ fyClass b (s \ w) B) :
    ∃ V ∈ focus b s {j,i}, j ∈ seen b V := by
  obtain ⟨V,hV,D,hD,he⟩ := mem_sup.mp hc
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp hD
  have he' : V = C - d • B := eq_sub_of_add_eq he
  refine ⟨V,mem_perp_hull.mpr fun k hk => ?_,?_⟩
  · by_cases hw : k ∈ w
    · have h₁ := mem_perp_hull.mp hp.focus k ⟨hw,fun hn => hk.2 (.inr hn)⟩
      have h₂ := mem_perp_hull.mp hq.focus k ⟨hw,fun hn => hk.2 (.inl hn)⟩
      rw [he',Matrix.mul_sub,trace_sub,Matrix.mul_smul,trace_smul,h₁,h₂,smul_zero,sub_zero]
    exact mem_perp_hull.mp hV k ⟨hk.1,hw⟩
  have h₁ := mem_perp_hull.mp hp.focus j ⟨hq.inside,hne⟩
  intro hn
  rw [he',Matrix.mul_sub,trace_sub,Matrix.mul_smul,trace_smul,h₁,smul_zero,sub_zero] at hn
  exact hq.chosen hn

theorem two_pairs (ht : t ⊆ s) (hi : i ∈ t) (hj : j ∈ t)
    (hk : k ∈ s \ t) (hl : l ∈ s \ t) (hkl : k ≠ l)
    (hk' : ∃ V ∈ focus b s {k,i}, k ∈ seen b V)
    (hl' : ∃ V ∈ focus b s {l,j}, l ∈ seen b V) : False := by
  obtain ⟨A,hA,hA'⟩ := hk'
  obtain ⟨B,hB,hB'⟩ := hl'
  have ha : finrank F₃ (F₃ ∙ A) = 1 :=
    finrank_span_singleton (fun hn => hA' (by rw [hn,mul_zero,trace_zero]))
  have hb : finrank F₃ (F₃ ∙ B) = 1 :=
    finrank_span_singleton (fun hn => hB' (by rw [hn,mul_zero,trace_zero]))
  have hki : k ≠ i := fun he => hk.2 (he.symm ▸ hi)
  have hlj : l ≠ j := fun he => hl.2 (he.symm ▸ hj)
  by_cases hn : i = j
  · subst j
    have hu : ({k,l,i} : Set I) ⊆ s := by have := ht hi;grind
    have hh := h.three_drop h.shape hu
      ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_pair hlj]))
    have hm : Apart F₃ A B := by
      refine ⟨fun hn => hA' (by rw [hn,mul_zero,trace_zero]),fun h' => ?_⟩
      have hl' := (active_line b A).le (seen_active b h' hB')
      exact hl' (mem_perp_hull.mp hA _ ⟨hl.1,by grind⟩)
    have hv : F₃ ∙ A ⊔ F₃ ∙ B ≤ focus b s {k,l,i} :=
      sup_le ((span_singleton_le_iff_mem _ _).mpr (fy_focus_mono (by grind) hA))
        ((span_singleton_le_iff_mem _ _).mpr (fy_focus_mono (by grind) hB))
    have := finrank_mono hv;have := hm.dim;omega
  exact h.no_disjoint_pairs h.shape (t := {k,i}) (by have := ht hi;grind)
    (Set.ncard_pair hki) (ha.ge.trans (finrank_mono ((span_singleton_le_iff_mem _ _).mpr hA)))
    (u := {l,j}) (by have := ht hj;grind) (Set.ncard_pair hlj)
    (hb.ge.trans (finrank_mono ((span_singleton_le_iff_mem _ _).mpr hB)))
    (Set.disjoint_left.mpr (by grind))

end FyFive

namespace FyBasis

variable (h : FyBasis a b c s P S T u g w J X Y Z i j k B C D')
include h

theorem assignment (hb : finrank F₃ (fyImage a b c (s \ w) S B) = 1)
    (hc : finrank F₃ (fyImage a b c (s \ w) S C) = 1)
    (hl : l ∈ (s \ u) \ {i,j,k}) :
    ∃ r ∈ ({i,j,k} : Set I), ∃ V ∈ focus b s {l,r}, l ∈ seen b V := by
  obtain ⟨E,hE⟩ := h.pin hl.1
  rcases h.dichotomy hb hE with he|he
  · exact ⟨i,.inl rfl,FyFive.pair_of_class h.bi hE (by grind) he⟩
  rcases h.flip.dichotomy hc hE with he'|he'
  · exact ⟨j,.inr (.inl rfl),FyFive.pair_of_class h.bj hE (by grind) he'⟩
  exact ⟨k,.inr (.inr rfl),FyFive.pair_of_class h.bk hE (by grind) (h.both_rest he he')⟩

theorem two_lines (hb : finrank F₃ (fyImage a b c (s \ w) S B) = 1)
    (hc : finrank F₃ (fyImage a b c (s \ w) S C) = 1) : False := by
  have hh : ({i,j,k} : Set I) ⊆ s \ u := by have := h.si;have := h.sj;have := h.sk;grind
  have hn := Set.ncard_sdiff_add_ncard_of_subset hh
  have := Set.ncard_insert_le i ({j,k} : Set I)
  have := Set.ncard_insert_le j ({k} : Set I)
  have := Set.ncard_singleton k;have := h.zeros
  obtain ⟨l,hl,e,he,hle⟩ := Set.one_lt_ncard_iff_nontrivial.mp
    (show 1 < ((s \ u) \ {i,j,k}).ncard by omega)
  obtain ⟨r,hr,hV⟩ := h.assignment hb hc hl
  obtain ⟨q,hq,hW⟩ := h.assignment hb hc he
  exact h.two_pairs (hh.trans Set.sdiff_subset) hr hq ⟨hl.1.1,hl.2⟩ ⟨he.1.1,he.2⟩ hle hV hW

theorem impossible : False := by
  have hu : finrank F₃ (fyImage a b c (s \ w) S B) +
      finrank F₃ (fyImage a b c (s \ w) S C) + finrank F₃ (fyImage a b c (s \ w) S D') ≤ 4 :=
    h.sizes.2
  have := h.image_nonzero h.bi;have := h.image_nonzero h.bj;have := h.image_nonzero h.bk
  by_cases hb : finrank F₃ (fyImage a b c (s \ w) S B) = 1
  · by_cases hc : finrank F₃ (fyImage a b c (s \ w) S C) = 1
    · exact h.two_lines hb hc
    exact h.next.next.two_lines (by omega) hb
  exact h.next.two_lines (by omega) (by omega)

end FyBasis

end

theorem fy_adjoin (hu : H ≤ S) (hd : finrank F₃ S = finrank F₃ H + 1)
    (hx : X ∈ S) (hn : X ∉ H) : H ⊔ F₃ ∙ X = S :=
  Submodule.eq_of_le_of_finrank_eq (sup_le hu ((span_singleton_le_iff_mem _ _).mpr hx))
    ((dim_extend hn).trans hd.symm)

theorem fy_slice_codim {E : Type} [AddCommGroup E] [Module F₃ E] [FiniteDimensional F₃ E]
    {f : M F₃ →ₗ[F₃] E} {U V : Submodule F₃ E}
    (hs : S.map f ≤ U) (hu : V ≤ U) (hd : finrank F₃ U ≤ finrank F₃ V + 1) :
    finrank F₃ S ≤ finrank F₃ (S ⊓ V.comap f : Family F₃) + 1 := by
  have he := finrank_sup_add_finrank_inf_eq (S.map f) V
  have hh := finrank_mono (sup_le hs hu)
  rw [Submodule.map_inf_eq_map_inf_comap] at he
  have hr := dim_map f (S ⊓ V.comap f)
  have hk : f.ker ≤ V.comap f := fun A hA => by
    rw [Submodule.mem_comap,LinearMap.mem_ker.mp hA];exact zero_mem _
  rw [inf_assoc,inf_eq_right.mpr hk] at hr
  have := dim_map f S;omega

def fyMaps (S : Family F₃) (Q L : Lines F₃) : Family F₃ :=
  S ⊓ ⨅ p : Q, L.comap (evalColumn p.val)

theorem fyMaps_mem : X ∈ fyMaps S Q L ↔ X ∈ S ∧ ∀ p ∈ Q, X *ᵥ p ∈ L := by
  rw [fyMaps,Submodule.mem_inf,Submodule.mem_iInf]
  exact and_congr_right fun _ => ⟨fun hf p hp => hf ⟨p,hp⟩,fun hf p => hf p.val p.property⟩

theorem fyMaps_prod (hx : X ∈ S) (hy : cPart Y = Q) :
    X ∈ fyMaps S Q L ↔ X * Y ∈ byCols L := by
  rw [fyMaps_mem,and_iff_right hx,← cPart_le,← hy]
  constructor
  · rintro hh _ ⟨p,rfl⟩
    rw [mulVecLin_apply,← mulVec_mulVec]
    exact hh _ ⟨p,rfl⟩
  rintro hh _ ⟨p,rfl⟩
  rw [mulVecLin_apply,mulVec_mulVec]
  exact hh ⟨p,rfl⟩

theorem fyMaps_line (hq : finrank F₃ Q = 1) (hp : p ∈ Q) (hp0 : p ≠ 0) :
    fyMaps S Q L = S ⊓ L.comap (evalColumn p) := by
  ext X
  rw [fyMaps_mem,Submodule.mem_inf]
  refine and_congr_right fun _ => ⟨fun hh => hh _ hp,fun hh q hq' => ?_⟩
  have he := Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hp)
    ((finrank_span_singleton hp0).trans hq.symm)
  obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp (he.ge hq')
  rw [mulVec_smul]
  exact smul_mem _ _ hh

theorem fyBlend.dot (a b c : I → M F₃) (t : Set I) (A B C : M F₃) :
    words b t B ⬝ᵥ (words c t C * words a t A) = trace (fyBlend a b c t A B * C) := by
  rw [fyBlend.form,Matrix.sum_mul,trace_sum]
  let g i := trace (b i * B) * (trace (c i * C) * trace (a i * A))
  have he : words b t B ⬝ᵥ (words c t C * words a t A) = ∑ i ∈ t.toFinset, g i :=
    (sum_subtype (p := (· ∈ t)) t.toFinset (fun i => Set.mem_toFinset) g).symm
  rw [he]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mul,trace_smul,smul_eq_mul];unfold g;ring

theorem fyBlend.union (a b c : I → M F₃) (A B : M F₃) (hd : Disjoint s t)
    (he : u = s ∪ t) : fyBlend a b c u A B = fyBlend a b c s A B + fyBlend a b c t A B := by
  rw [fyBlend.form,fyBlend.form,fyBlend.form,← Finset.sum_union]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i;simp only [Finset.mem_union,Set.mem_toFinset];rw [he];rfl
  simp only [Finset.disjoint_left,Set.mem_toFinset];exact Set.disjoint_left.mp hd

def fyNeutral (a b c : I → M F₃) (t : Set I) (P : Lines F₃) (S : Family F₃) : Family F₃ :=
  ⨅ A : S, (byCols P).comap (fyBlend a b c t A.val)

theorem fyNeutral_mem :
    Y ∈ fyNeutral a b c t P S ↔ ∀ X ∈ S, fyBlend a b c t X Y ∈ byCols P := by
  rw [fyNeutral,Submodule.mem_iInf]
  exact ⟨fun h X hX => h ⟨X,hX⟩,fun h X => h _ X.property⟩

theorem fyNeutral_mono (ht : T ≤ S) : fyNeutral a b c t P S ≤ fyNeutral a b c t P T :=
  fun _ h => fyNeutral_mem.mpr fun _ hX => fyNeutral_mem.mp h _ (ht hX)

theorem fyNeutral_zero : perp (hull b t) ≤ fyNeutral a b c t P S :=
  fun _ hy => fyNeutral_mem.mpr fun X _ => by rw [fyBlend.vanish hy X];exact zero_mem _

def fyTest (a b c : I → M F₃) (t : Set I) (P : Lines F₃) (S : Family F₃)
    (B : M F₃) : Family F₃ := S ⊓ (byCols P).comap ((fyBlend a b c t).flip B)

theorem fy_rows_intro (h : ∀ p ∈ normal L, X *ᵥ p = 0) : X ∈ byRows L := by
  refine mem_rows.mpr fun i => ?_
  rw [← normal_normal L]
  exact normal_mem.mpr fun p hp => congrFun (h p hp) i

theorem fy_axis_cross (hd : Disjoint P Q) (hx : X ∈ byCols P)
    (hy : X ∈ byRows L ⊔ byCols Q) : X ∈ byRows L := by
  refine fy_rows_intro fun p hp => ?_
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_sup.mp hy
  refine Submodule.disjoint_def.mp hd _ (cPart_le.mpr hx ⟨p,rfl⟩) ?_
  rw [← hAB,add_mulVec,fy_on_rows hp hA,zero_add]
  exact cPart_le.mpr hB ⟨p,rfl⟩

theorem fy_reduce (hl : T ⊓ byCols P ≤ byRows L)
    (hq : Q ≤ P) (hx : X ∈ byCols P) (hy : X ∈ T ⊔ byCols Q) :
    X ∈ byRows L ⊔ byCols Q := by
  obtain ⟨A,hA,B,hB,he⟩ := mem_sup.mp hy
  have ha : A ∈ byCols P := by simpa [← he] using sub_mem hx (cols_sub hq hB)
  exact mem_sup.mpr ⟨_,hl ⟨hA,ha⟩,_,hB,he⟩

theorem fy_force (hf : Formula a b c) (hi : i ∈ seen a X ∩ seen b Y)
    (ht : ∀ j ∈ seen a X ∩ seen b Y, j ≠ i → c j ∈ S) (hx : X * Y ∈ S) : c i ∈ S := by
  by_contra hn
  obtain ⟨Z,hZ,hz⟩ := separator hn
  have he := hf X Y Z
  rw [mem_perp'.mp hZ _ hx,Finset.sum_eq_single_of_mem i (mem_univ i)] at he
  · exact mul_ne_zero (mul_ne_zero hi.1 hi.2) hz he.symm
  intro j _ hj
  by_cases hh : trace (a j * X) * trace (b j * Y) = 0
  · rw [hh,zero_mul]
  have hv : j ∈ seen a X ∩ seen b Y := not_or.mp (mt mul_eq_zero.mpr hh)
  rw [mem_perp'.mp hZ _ (ht _ hv hj),mul_zero]

omit [Fintype I] in
theorem fy_pure_flip (a : I → M F₃) (X Y Z : M F₃) :
    fyPure a X Y Z = fyPure a X Z Y := by rw [fyPure,fyPure,Set.union_comm]

section

open Hyper High FiveOuter

variable {g d f g' w' : Set I} {R Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W A B C D' E' : M F₃}

namespace FyAxes

variable (h : FyAxes a b c s P S T u g w J X Y Z)
include h

local notation "Kx" => normal (rPart Y ⊔ rPart Z)
local notation "Ky" => normal (rPart Z ⊔ rPart X)
local notation "Kz" => normal (rPart X ⊔ rPart Y)
local notation "Vx" => focus b w (fyPure a X Y Z)
local notation "Vy" => focus b w (fyPure a Y Z X)
local notation "Vz" => focus b w (fyPure a Z X Y)
local notation "Hx" => rightDirs Vx
local notation "Hy" => rightDirs Vy
local notation "Hz" => rightDirs Vz
local notation "Ox" => hull c (fyPure a X Y Z)
local notation "Oy" => hull c (fyPure a Y Z X)
local notation "Dx" => fyMaps S Kx (cPart X)
local notation "Dy" => fyMaps S Ky (cPart Y)
local notation "Dz" => fyMaps S Kz (cPart Z)
local notation "φ" => fyBlend a b c (s \ w)
local notation "N₀" => fyNeutral a b c (s \ w) P
local notation "H₀" => fyTest a b c (s \ w) P S
local notation "L₀" => (hull c (s \ w) ⊓ byCols P : Family F₃)
local notation "Lx" => (L₀ ⊓ byRows Hx : Family F₃)
local notation "Ly" => (L₀ ⊓ byRows Hy : Family F₃)
local notation "Vx'" => (Vx ⊔ perp (hull b (s \ w)) : Family F₃)
local notation "R₀" => hull c (s \ w)

theorem cost_seven : finrank F₃ (relations a c S T s) = 7 := by
  have := h.zone.product;have := h.cost_eq;have := h.not_six
  by_contra hn
  have h₅ : FyFive a b c s P S T u g w J X Y Z := ⟨h,by omega⟩
  obtain ⟨_,_,_,_,_,_,hh⟩ := h₅.choose
  exact hh.impossible

theorem rank_g : readWidth a S g = 5 := by have := h.cost_eq;have := h.cost_seven;omega

theorem few : (s \ u).ncard ≤ 2 := h.zone.silent_sizes.1 h.cost_seven.ge

theorem five : wt a X = 5 := by have := h.if_long;have := h.few;omega

theorem mix_size : (fyMix a X Y Z).ncard = 1 ∧
    fyMix a X Y Z = seen a X ∩ seen a Y := by
  have hh := (h.fives_pure h.five h.rotate.five).2
  have hm := Set.ncard_mono (show fyMix a X Y Z ⊆ seen a X ∩ seen a Y from Set.sdiff_subset)
  have := h.rotate.rotate.missed;have := h.rotate.rotate.five
  have := h.pure_three;have := h.rotate.pure_three
  exact ⟨by omega,Set.eq_of_subset_of_ncard_le Set.sdiff_subset (by omega)⟩

theorem triple : (fyPure a X Y Z).ncard = 3 := by
  have := h.rotate.rotate.missed;have := h.rotate.rotate.five;have := h.mix_size
  have := h.pure_three;have := h.rotate.pure_three;omega

theorem inside_mix (hi : i ∈ seen a X ∩ seen a Y) : i ∉ seen a Z :=
  (h.mix_size.2.ge hi).2

theorem pair_once : (seen a X ∩ seen a Y).ncard = 1 := h.mix_size.2 ▸ h.mix_size.1

theorem hit : (fyPure a X Y Z ∩ g).Nonempty := h.pure_hits h.triple

theorem c_axis : finrank F₃ (cPart X) = 1 := (cPart_dim _).trans h.rx

theorem c_inside : cPart X ≤ P := cPart_le.mpr (h.block_J h.hx)

theorem c_width : width c (seen a X) = 4 := (h.formula.five_width h.count h.rx h.five).2

theorem c_w : byCols P ≤ hull c w := by
  have hh := (h.formula.computes h.exact.le).left_dirs
  rwa [h.long_left] at hh

theorem c_common : width c (seen a X) = 4 ∧ byCols (cPart X) ≤ hull c (seen a X) :=
  ⟨h.c_width,(h.formula.gives (Set.Subset.refl _)).left_space⟩

theorem focus_dim (ht : t ⊆ w) :
    finrank F₃ (focus b w t) + readWidth a J (g ∩ t) = t.ncard := by
  have hg : g \ (w \ t) = g ∩ t := by
    have hh : g ⊆ w := Set.subset_union_left.trans h.decompose.ge
    grind
  have he := h.widths (Set.sdiff_subset : w \ t ⊆ w)
  rw [hg] at he
  have := Set.ncard_sdiff_add_ncard_of_subset ht
  have := dim_perp_hull b (w \ t);have := h.twelve
  unfold focus;omega

theorem axis_line : finrank F₃ Kx = 1 := normal_line h.rotate.pair_long

theorem input_dim : finrank F₃ Vx = 2 := by
  have hh := h.balance h.rotate.xy (Set.Subset.refl _)
  have he : w \ fyPure a X Y Z = active a (triPencil Y Z) := by
    rw [h.pure_eq,Set.sdiff_sdiff_cancel_left ((active_mono a h.rotate.xy).trans h.exact.le)]
  have hw : (active a (triPencil Y Z)).ncard = 9 := by
    rw [h.rotate.pair_scope]
    have := h.pair_size;have := h.triple;omega
  have hd := dim_perp_hull b (w \ fyPure a X Y Z)
  rw [h.rotate.apart.dim] at hh
  have hv := h.pure_dim
  unfold focus at *
  rw [he] at hv hd ⊢
  unfold triPencil at *;omega

theorem axis_rank (hb : B ∈ Vx) (hb0 : B ≠ 0) : B.rank = 1 :=
  pure_cols h.axis_line h.pure_focus _ hb hb0

theorem axis_eq (hb : B ∈ Vx) (hb0 : B ≠ 0) : cPart B = Kx :=
  Submodule.eq_of_le_of_finrank_eq (cPart_le.mpr (h.pure_focus hb))
    (by rw [cPart_dim,h.axis_rank hb hb0,h.axis_line])

theorem row_plane : finrank F₃ Hx = 2 := by
  refine Nat.le_antisymm ?_ (h.input_dim.ge.trans (column_ruling_dim h.axis_line h.pure_focus))
  obtain ⟨B,hb,C,hc,ha⟩ := some_pair h.input_dim.ge
  have hh : Vx ≤ byRows (rPart B ⊔ rPart C) := by
    rw [← ha.basis h.input_dim hb hc]
    exact sup_le ((span_singleton_le_iff_mem _ _).mpr (rPart_le.mp le_sup_left))
      ((span_singleton_le_iff_mem _ _).mpr (rPart_le.mp le_sup_right))
  have hd := (finrank_mono (right_min.mpr hh)).trans (dim_join _ _)
  rw [rPart_dim,rPart_dim,h.axis_rank hb ha.1,h.axis_rank hc ha.ne] at hd
  exact hd

theorem axis_acts (hb : B ∈ Vx) : Y * B = 0 ∧ Z * B = 0 := by
  constructor
  · exact h.formula.product_disjoint (Set.Subset.refl (seen a Y)) (fun i hi hy =>
      hi (mem_perp_hull.mp hb i ⟨h.confined_w h.hy hy,fun hp => hp.2 (.inl hy)⟩))
  exact h.formula.product_disjoint (Set.Subset.refl (seen a Z)) (fun i hi hz =>
    hi (mem_perp_hull.mp hb i ⟨h.confined_w h.hz hz,fun hp => hp.2 (.inr hz)⟩))

theorem basis_zero (hx : X * B = 0) (hy : Y * B = 0) (hz : Z * B = 0) : B = 0 := by
  have hh : J ≤ byRows (normal (cPart B)) := by
    refine fun A hA => ?_
    have he : A * B = 0 := by
      obtain ⟨d,e,f,rfl⟩ := h.expand hA
      rw [Matrix.add_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,
        hx,hy,hz,smul_zero,smul_zero,smul_zero,add_zero,add_zero]
    have hl := FyArray.reverse (cPart_le.mpr (fy_zero_cols he))
    rw [normal_normal] at hl;exact rPart_le.mp hl
  have he := finrank_mono (right_min.mpr hh)
  rw [h.long.1,finrank_top,dimV] at he
  have hd := normal_dim (cPart B)
  rw [cPart_dim] at hd
  change 3 ≤ finrank F₃ (normal (cPart B)) at he
  exact by_contra fun hn => by have := rank_nonzero hn;omega

theorem axis_image (hb : B ∈ Vx) :
    X * B ∈ Ox ⊓ rectangle (cPart X) Hx := by
  refine ⟨Panel.supported_output h.formula ?_,cols_sends le_rfl (columns _) _,
    FiveFinite.rows_send ((right_min.mp (le_refl Hx)) hb) _⟩
  exact fun _ hi => by_contra fun hn =>
    hi.2 (mem_perp_hull.mp hb _ ⟨h.confined_w h.hx hi.1,hn⟩)

theorem true_image : (Vx).map (LinearMap.mulLeft F₃ X) = rectangle (cPart X) Hx := by
  let L := LinearMap.mulLeft F₃ X
  have hh : Vx ⊓ L.ker = ⊥ := by
    refine eq_bot_iff.mpr fun B hb => ?_
    obtain ⟨hy,hz⟩ := h.axis_acts hb.1
    exact h.basis_zero hb.2 hy hz
  have hd := dim_map L Vx
  rw [hh,finrank_bot,h.input_dim,add_zero] at hd
  refine Submodule.eq_of_le_of_finrank_eq ?_
    (hd.trans (pencil_dim_rows h.c_axis h.row_plane).symm)
  rintro _ ⟨B,hb,rfl⟩
  exact (h.axis_image hb).2

theorem physical_le : rectangle (cPart X) Hx ≤ Ox := by
  rw [← h.true_image]
  rintro _ ⟨B,hb,rfl⟩
  exact (h.axis_image hb).1

theorem physical_eq : Ox ⊓ byCols P = rectangle (cPart X) Hx ∧ width c (fyPure a X Y Z) = 3 := by
  obtain ⟨i,hi,hg⟩ := h.hit
  have hh : Ox ⊓ byCols P < Ox :=
    lt_of_le_not_ge inf_le_left (fun hn => h.zone.exterior (h.sub_g hg) (hn (mem_hull c hi)).2)
  have he := finrank_lt_finrank_of_lt hh
  have hl : rectangle (cPart X) Hx ≤ Ox ⊓ byCols P :=
    le_inf h.physical_le (inf_le_left.trans (cols_sub h.c_inside))
  have hd := pencil_dim_rows h.c_axis h.row_plane
  have := finrank_mono hl;have := width_le c (fyPure a X Y Z);have := h.triple
  rw [← width] at he
  exact ⟨(Submodule.eq_of_le_of_finrank_eq hl (by omega)).symm,by omega⟩

theorem axis_anchor (hi : i ∈ seen a X ∩ g) :
    byCols (cPart X) ⊔ F₃ ∙ (c i) = hull c (seen a X) := by
  refine fy_adjoin h.c_common.2 (by rw [← width,h.c_width,cols_dim,h.c_axis]) (mem_hull c hi.1)
    (fun hn => h.zone.exterior (h.sub_g hi.2) (cols_sub h.c_inside hn))

theorem axis_span : Ox ⊔ byCols (cPart X) = hull c (seen a X) := by
  obtain ⟨i,hi,hg⟩ := h.hit
  refine le_antisymm (sup_le (hull_mono c Set.sdiff_subset) h.c_common.2) ?_
  rw [← h.axis_anchor ⟨hi.1,hg⟩]
  exact sup_le le_sup_right ((span_singleton_le_iff_mem _ _).mpr (mem_sup_left (mem_hull c hi)))

theorem pair_label (hi : i ∈ seen a X ∩ seen a Y) : c i ∈ Ox ⊔ byCols (cPart X) := by
  rw [h.axis_span];exact mem_hull c hi.1

theorem frozen_outer : Disjoint Vx (perp (hull b (s \ w))) := by
  refine Submodule.disjoint_def.mpr fun B hb hB => ?_
  apply (h.zone.frozen (h.sub_J h.hx) h.rx h.five).le
  refine mem_perp_hull.mpr fun i hi => ?_
  by_cases hw : i ∈ w
  · exact mem_perp_hull.mp hb i ⟨hw,fun hj => hi.2 hj.1⟩
  exact mem_perp_hull.mp hB i ⟨hi.1,hw⟩

theorem outer_input_dim : finrank F₃ (Vx ⊔ perp (hull b (s \ w)) : Family F₃) = 8 := by
  have hh := finrank_sup_add_finrank_inf_eq Vx (perp (hull b (s \ w)))
  rw [h.frozen_outer.eq_bot,finrank_bot,h.input_dim] at hh
  have := dim_perp_hull b (s \ w);have := h.outer_width;omega

theorem paired : ∃ B ∈ Vx, ∃ C ∈ Vy, B ≠ 0 ∧ C ≠ 0 ∧ B - C ∈ perp (hull b (s \ w)) := by
  let V := Vy ⊔ perp (hull b (s \ w))
  have hd : finrank F₃ V = 8 := h.rotate.outer_input_dim
  have hh := finrank_sup_add_finrank_inf_eq Vx V
  have he := finrank_mono (show Vx ⊔ V ≤ ⊤ from le_top)
  rw [finrank_top,dimM] at he
  rw [h.input_dim] at hh
  obtain ⟨B,hB,hB0⟩ := nonzero_of_dim (A := Vx ⊓ V) (by omega)
  obtain ⟨C,hC,D,hD,rfl⟩ := mem_sup.mp hB.2
  refine ⟨_,hB.1,C,hC,hB0,?_,by rwa [add_sub_cancel_left]⟩
  rintro rfl
  exact hB0 (Submodule.disjoint_def.mp h.frozen_outer _ hB.1 (by simpa using hD))

theorem axis_criterion (ha : A ∈ S) (hb : B ∈ Vx) (hb0 : B ≠ 0) :
    A ∈ Dx ↔ A * B ∈ byCols (cPart X) :=
  fyMaps_prod ha (h.axis_eq hb hb0)

theorem input_exists : ∃ B ∈ Vx, B ≠ 0 :=
  nonzero_of_dim (A := Vx) (by rw [h.input_dim];decide)

theorem domain_sub : J ≤ Dx := by
  obtain ⟨B,hB,hB0⟩ := h.input_exists
  intro A hA
  rw [h.axis_criterion (h.sub_J hA) hB hB0]
  obtain ⟨d,e,f,rfl⟩ := h.expand hA
  obtain ⟨hy,hz⟩ := h.axis_acts hB
  rw [Matrix.add_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,
    hy,hz,smul_zero,smul_zero,add_zero,add_zero]
  exact smul_mem _ _ (cols_sends le_rfl (columns _) _)

theorem domain_dim : finrank F₃ Dx = 4 := by
  obtain ⟨p,hp,hp0⟩ := nonzero_of_dim (A := Kx) h.axis_line.ge
  have hh : S.map (evalColumn p) ≤ P := by
    rintro _ ⟨A,hA,rfl⟩
    exact cPart_le.mpr (h.block hA) ⟨p,rfl⟩
  have hd := fy_slice_codim hh h.c_inside (by rw [h.plane,h.c_axis])
  rw [← fyMaps_line h.axis_line hp hp0] at hd
  have he : Dx < S := by
    refine lt_of_le_not_ge inf_le_left fun hn => ?_
    have hl := finrank_mono (show S.map (evalColumn p) ≤ cPart X from by
      rintro _ ⟨A,hA,rfl⟩
      exact (fyMaps_mem.mp (hn hA)).2 _ hp)
    rw [h.c_axis] at hl
    have := FiveFinite.image_ge h.shape hp0;omega
  have := finrank_lt_finrank_of_lt he
  have := h.dim;omega

theorem domain_not (hd : Dx ≠ Dy) (ha : A ∈ Dx) (ha' : A ∉ J) :
    A ∉ Dy := by
  intro hn
  have hd' := fy_adjoin h.domain_sub (by rw [h.domain_dim,h.three]) ha ha'
  have he := fy_adjoin h.rotate.domain_sub
    (by rw [h.rotate.domain_dim,h.three]) hn ha'
  exact hd (hd'.symm.trans he)

theorem domain_point : ∃ A ∈ Dx, A ∉ J := by
  by_contra! hbad
  have hh : Dx ≤ J := hbad
  have := finrank_mono hh;have := h.domain_dim;have := h.three;omega

theorem pivot_line :
    ∃ p ∈ Kx, X *ᵥ p ≠ 0 ∧ Y *ᵥ p = 0 ∧ Z *ᵥ p = 0 := by
  obtain ⟨p,hx,hy,hz⟩ := h.pivot
  refine ⟨p,?_,hx,hy,hz⟩
  have hh : rPart Y ⊔ rPart Z ≤ normal (F₃ ∙ p) :=
    sup_le (rPart_le.mpr (rows_of_kill hy)) (rPart_le.mpr (rows_of_kill hz))
  have he := FyArray.reverse hh
  rw [normal_normal] at he;exact he (mem_span_singleton_self _)

theorem pivot_scalar (ha : A ∈ Dx) (hp : p ∈ Kx) (hx : X *ᵥ p ≠ 0) :
    ∃ d : F₃, d • X *ᵥ p = A *ᵥ p := by
  have he : F₃ ∙ (X *ᵥ p) = cPart X := Submodule.eq_of_le_of_finrank_eq
    ((span_singleton_le_iff_mem _ _).mpr ⟨p,rfl⟩)
    ((finrank_span_singleton hx).trans h.c_axis.symm)
  obtain ⟨d,hd⟩ := mem_span_singleton.mp (he.ge ((fyMaps_mem.mp ha).2 _ hp))
  exact ⟨d,hd⟩

theorem domains_join (ha : A ∈ Dx) (ha' : A ∈ Dy) (ha'' : A ∈ Dz) : A ∈ J := by
  obtain ⟨p,hp,hxp,hyp,hzp⟩ := h.pivot_line
  obtain ⟨q,hq,hyq,hzq,hxq⟩ := h.rotate.pivot_line
  obtain ⟨r,hr,hzr,hxr,hyr⟩ := h.rotate.rotate.pivot_line
  have h₁ : Apart F₃ p q := by
    refine ⟨fun hn => hxp (by rw [hn,mulVec_zero]),fun hn => hyq ?_⟩
    obtain ⟨d,rfl⟩ := mem_span_singleton.mp hn
    rw [mulVec_smul,hyp,smul_zero]
  have h₂ : r ∉ F₃ ∙ p ⊔ F₃ ∙ q := by
    intro hn
    have hz : F₃ ∙ p ⊔ F₃ ∙ q ≤ Z.mulVecLin.ker :=
      sup_le ((span_singleton_le_iff_mem _ _).mpr hzp)
        ((span_singleton_le_iff_mem _ _).mpr hzq)
    exact hzr (hz hn)
  have he : F₃ ∙ p ⊔ F₃ ∙ q ⊔ F₃ ∙ r = ⊤ :=
    Submodule.eq_of_le_of_finrank_eq le_top
      (by rw [dim_extend h₂,h₁.dim,finrank_top,dimV])
  obtain ⟨d,hd⟩ := h.pivot_scalar ha hp hxp
  obtain ⟨e,he'⟩ := h.rotate.pivot_scalar ha' hq hyq
  obtain ⟨f,hf⟩ := h.rotate.rotate.pivot_scalar ha'' hr hzr
  let B := d • X + e • Y + f • Z
  have hh : F₃ ∙ p ⊔ F₃ ∙ q ⊔ F₃ ∙ r ≤ (A-B).mulVecLin.ker := by
    refine sup_le (sup_le ((span_singleton_le_iff_mem _ _).mpr ?_)
      ((span_singleton_le_iff_mem _ _).mpr ?_)) ((span_singleton_le_iff_mem _ _).mpr ?_)
    all_goals rw [LinearMap.mem_ker,mulVecLin_apply,Matrix.sub_mulVec]
    all_goals simp only [B,add_mulVec,smul_mulVec,hyp,hzp,hzq,hxq,hxr,hyr,smul_zero,zero_add,add_zero,
      hd,he',hf,sub_self]
  rw [he] at hh
  have hu : A - B = 0 := by
    refine Matrix.ext fun i j => ?_
    have h₀ : (A-B) *ᵥ Pi.single j (1:F₃) = 0 := hh trivial
    simpa [mulVec] using congrFun h₀ i
  rw [sub_eq_zero.mp hu]
  exact add_mem (add_mem (smul_mem _ _ h.hx) (smul_mem _ _ h.hy)) (smul_mem _ _ h.hz)

theorem different : Dx ≠ Dy ∨ Dx ≠ Dz := by
  obtain ⟨A,hA,hA'⟩ := h.domain_point
  exact or_iff_not_imp_left.mpr fun hn he =>
    hA' (h.domains_join hA ((not_not.mp hn).le hA) (he.le hA))

theorem part_w (ha : A ∈ S) (B : M F₃) : φ A B ∈ hull c w := by
  rw [eq_sub_of_add_eq (h.blend ha B).symm]
  exact sub_mem (h.c_w (cols_sends h.block ha B)) (fyBlend.inside _ _ _ _ _ _)

theorem part_g (ha : A ∈ S) (he : φ A B ∈ byCols P) :
    fyBlend a b c g A B ∈ byCols P := by
  have hh : fyBlend a b c w A B ∈ byCols P := by
    rw [eq_sub_of_add_eq' (h.blend ha B).symm]
    exact sub_mem (cols_sends h.block ha B) he
  have hd : Disjoint g (s \ u) := Set.disjoint_left.mpr fun _ hi hj => hj.2 (h.sub_g hi)
  rw [fyBlend.union a b c A B hd h.decompose] at hh
  simpa using sub_mem hh (h.zone.silent (fyBlend.inside a b c (s \ u) A B))

theorem test_dim (B : M F₃) : 4 ≤ finrank F₃ (H₀ B) := by
  have hl : S.map ((φ).flip B) ≤ hull c w := by
    intro D hD
    obtain ⟨A,hA,he⟩ := Submodule.mem_map.mp hD
    rw [← he,LinearMap.flip_apply];exact h.part_w hA _
  have hh := fy_slice_codim hl h.c_w (by rw [← width,h.width_c,cols_dim,h.plane])
  rw [h.dim] at hh
  exact Nat.le_of_succ_le_succ hh

theorem neutral_count (hu : U ≤ S) :
    finrank F₃ (N₀ U) + finrank F₃ U ≤ 12 := by
  obtain ⟨W,hW,hg⟩ := h.covers
  have hi := scale_inj (v := words c g W) (fun i => hg i.property)
  have he : readWidth b (N₀ U) g + readWidth a U g ≤ g.ncard := by
    unfold readWidth
    rw [← dim_inj (U.map (words a g)) _ hi,← Set.fintypeCard_eq_ncard]
    apply code_orth
    rintro _ ⟨B,hB,rfl⟩ _ ⟨_,⟨A,hA,rfl⟩,rfl⟩
    change words b g B ⬝ᵥ (words c g W * words a g A) = 0
    rw [fyBlend.dot]
    exact mem_perp'.mp hW _ (h.part_g (hu hA) (fyNeutral_mem.mp hB _ hA))
  have hk : (S ⊓ perp (hull a g) : Family F₃) = ⊥ := by
    have := read_sum a S g;have := h.rank_g;have := h.dim
    exact Submodule.finrank_eq_zero.mp (by omega)
  have ht := read_sum a U g
  rw [eq_bot_iff.mpr ((inf_le_inf_right (perp (hull a g)) hu).trans hk.le),finrank_bot] at ht
  have hm := read_sum b (N₀ U) g
  have hd := finrank_mono (inf_le_right : N₀ U ⊓ perp (hull b g) ≤ perp (hull b g))
  have := dim_perp_hull b g;have := h.q_width;omega

theorem neutral_dim : finrank F₃ (N₀ S) ≤ 7 := by
  have := h.neutral_count (le_refl S);have := h.dim;omega

theorem neutral_domain : finrank F₃ (N₀ Dx) ≤ 8 := by
  have := h.neutral_count (show Dx ≤ S from inf_le_left);have := h.domain_dim;omega

theorem nonphysical : ∃ B ∈ Vx, ∃ A ∈ S, φ A B ∉ byCols P := by
  by_contra! hbad
  have hl : Vx' ≤ N₀ S := sup_le (fun _ hb => fyNeutral_mem.mpr (hbad _ hb)) fyNeutral_zero
  have := finrank_mono hl;have := h.neutral_dim;have := h.outer_input_dim;omega

theorem out_rank : 2 ≤ readWidth c T (s \ w) := by
  by_contra! hsmall
  obtain ⟨d,v,hl,hd⟩ := h.zone.same_q h.out_sub (by omega)
  have he : d ≠ g := by
    obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show (s \ w).ncard ≠ 0 by rw [h.outer_size];decide)
    exact fun hn => Set.disjoint_left.mp h.outer_disjoint (hn.le (hd hi)) hi
  have hh : d = s \ w := by
    refine Set.Subset.antisymm (fun i hi => ⟨h.sub (hl.sub_g hi),fun hw => ?_⟩) hd
    exact Set.disjoint_left.mp (h.disjoint hl he)
      ((h.decompose.le hw).resolve_right (fun hs => hs.2 (hl.sub_g hi))) hi
  have hv : s \ v = g := by
    have := h.sub;have := h.sub_g;have := h.decompose
    rw [hl.decompose,hh];grind
  obtain ⟨W,hW,_,he,_⟩ := hl.outer
  rw [mask_seen,hv] at he
  have := h.on_word (h.pencil hW) he;have := h.rank_g;have := h.q_width;omega

theorem physical_bound : finrank F₃ L₀ ≤ 3 := by
  have he := read_sum c (perp L₀) (s \ w)
  rw [inf_eq_right.mpr (perp_anti (inf_le_left : L₀ ≤ hull c (s \ w)))] at he
  have := read_subspace c (s \ w) (h.pencil.trans (perp_anti (inf_le_right : L₀ ≤ byCols P)))
  have := h.out_rank;have := perp_dim L₀;have := dim_perp_hull c (s \ w)
  have := width_le c (s \ w);have := h.outer_size;omega

theorem part_input (ha : A ∈ S) (hb : B ∈ Vx) : A * B - φ A B ∈ Ox := by
  rw [h.blend_focus ha hb h.pure_sub,add_sub_cancel_left]
  exact fyBlend.inside _ _ _ _ _ _

theorem part_rect (ha : A ∈ S) (hb : B ∈ Vx) (he : φ A B ∈ byCols P) :
    A * B - φ A B ∈ rectangle (cPart X) Hx :=
  h.physical_eq.1.le ⟨h.part_input ha hb,sub_mem (cols_sends h.block ha B) he⟩

theorem part_inside (ha : A ∈ S) (hb : B ∈ Vx) (he : φ A B ∈ byCols P) : φ A B ∈ Lx := by
  refine ⟨⟨fyBlend.inside _ _ _ _ _ _,he⟩,?_⟩
  have hh := FiveFinite.rows_send ((right_min.mp (le_refl Hx)) hb) A
  simpa using sub_mem hh (h.part_rect ha hb he).2

theorem criterion (ha : A ∈ S) (hb : B ∈ Vx) (hb0 : B ≠ 0) (he : φ A B ∈ byCols P) :
    φ A B ∈ byCols (cPart X) ↔ A ∈ Dx := by
  rw [h.axis_criterion ha hb hb0]
  have hh := (h.part_rect ha hb he).1
  exact ⟨fun hm => by simpa using add_mem hh hm,fun hm => by simpa using sub_mem hm hh⟩

omit h in
theorem part_same {B C : M F₃} (he : B - C ∈ perp (hull b (s \ w))) (A : M F₃) :
    φ A B = φ A C := by
  have hh := fyBlend.vanish (a := a) (c := c) he A
  rwa [map_sub,sub_eq_zero] at hh

theorem c_apart : Disjoint (cPart X) (cPart Y) :=
  apart_lines h.c_axis h.rotate.c_axis h.separate

theorem test_rows (hl : U ⊓ byCols P ≤ byRows L)
    (ht : ∀ A ∈ S, A * B ∈ U ⊔ byCols (cPart X)) :
    B ∈ byRows L := by
  refine fy_rows_intro fun p hp => by_contra fun hn => ?_
  have hB : B * dy p p ≠ 0 := by
    rw [dy,mul_vecMulVec]
    exact dy_ne hn (fun h => hn (by rw [h,mulVec_zero]))
  have he : P ≤ cPart X := by
    refine output_span h.shape hB fun A hA => ?_
    have hh := fy_reduce hl h.c_inside (cols_sends h.block hA B) (ht A hA)
    obtain ⟨C,hC,D,hD,he⟩ := mem_sup.mp hh
    rw [← Matrix.mul_assoc,← he,Matrix.add_mul,dy,mul_vecMulVec,fy_on_rows hp hC,zero_vecMulVec,
      zero_add]
    exact cols_sends le_rfl hD _
  have hd := finrank_mono he;rw [h.plane,h.c_axis] at hd;omega

theorem limit_row (hl : U ⊓ byCols P ≤ byRows L)
    (hr : R₀ ≤ U) (ho : Ox ≤ U ⊔ byCols (cPart X)) : Hx ≤ L := by
  refine right_min.mpr fun B hB => h.test_rows hl fun A hA => ?_
  have hm := ho (h.part_input hA hB)
  have he : φ A B ∈ U := hr (fyBlend.inside _ _ _ _ _ _)
  simpa using add_mem hm (mem_sup_left he)

theorem hull_in (hr : R₀ ≤ U) (hp : rectangle P Hx ≤ U) : Ox ≤ U := by
  obtain ⟨B,hB,A,hA,hM⟩ := h.nonphysical
  let W := A * B - φ A B
  have hh : W ∈ Ox := h.part_input hA hB
  have hn : W ∉ Ox ⊓ byCols P := by
    intro he
    exact hM (by simpa [W] using sub_mem (cols_sends h.block hA B) he.2)
  have hd : finrank F₃ Ox = finrank F₃ (Ox ⊓ byCols P : Family F₃) + 1 := by
    rw [h.physical_eq.1,← width,h.physical_eq.2,pencil_dim_rows h.c_axis h.row_plane]
  have hw : W ∈ U := sub_mem (hp ⟨cols_sends h.block hA B,
    FiveFinite.rows_send ((right_min.mp (le_refl Hx)) hB) _⟩) (hr (fyBlend.inside _ _ _ _ _ _))
  rw [← fy_adjoin inf_le_left hd hh hn]
  exact sup_le (le_trans (show Ox ⊓ byCols P ≤ rectangle P Hx from
    fun _ hu => ⟨hu.2,(h.physical_eq.1.le hu).2⟩) hp)
    ((span_singleton_le_iff_mem _ _).mpr hw)

theorem other_mix (hl : U ⊓ byCols P ≤ byRows L) (hr : R₀ ≤ U)
    (ht : ¬ Hx ≤ L) (hi : i ∈ seen a X ∩ g) : c i ∉ U ⊔ byCols (cPart X) := by
  intro hn
  apply ht
  refine h.limit_row hl hr ((hull_mono c Set.sdiff_subset).trans ?_)
  rw [← h.axis_anchor hi]
  exact sup_le le_sup_right ((span_singleton_le_iff_mem _ _).mpr hn)

theorem only_g (ha : A ∈ S) (hi : i ∈ g) (ht : seen a A ∩ seen b B ⊆ {i}) :
    A * B = 0 ∧ i ∉ seen a A ∩ seen b B := by
  have hh : i ∉ seen a A ∩ seen b B := by
    intro hn
    exact h.zone.exterior (h.sub_g hi) (fy_force h.formula hn
      (fun _ hj hn' => (hn' (ht hj)).elim) (cols_sends h.block ha B))
  refine ⟨h.formula.product_disjoint (Set.Subset.refl (seen a A)) ?_,hh⟩
  intro j hj hj'
  have he : j = i := ht ⟨hj',hj⟩
  exact hh (he ▸ (show j ∈ seen a A ∩ seen b B from ⟨hj',hj⟩))

theorem mixed_word (hi : i ∈ seen a X ∩ seen a Y)
    (hj : j ∈ fyPure a X Y Z ∩ g) (hk : k ∈ fyPure a Y Z X ∩ g) :
    ∃ B ∈ focus b w {i,j,k}, i ∈ seen b B ∧ k ∈ seen b B ∧ Z * B = 0 := by
  let t : Set I := {i,j,k}
  have hw : t ⊆ w := by
    have := h.confined_w h.hx hi.1;have := h.pure_sub hj.1;have := h.rotate.pure_sub hk.1
    unfold t;grind
  have hv : t ⊆ (seen a Z)ᶜ := by
    have := h.inside_mix hi
    unfold t;unfold fyPure at hj hk;grind
  have hn : t.ncard = 3 := by
    have hjk : j ≠ k := fun he => hj.1.2 (.inl (he.symm ▸ hk.1.1))
    have hi' : i ∉ ({j,k} : Set I) := by
      rintro (rfl|he)
      · exact hj.1.2 (.inl hi.2)
      exact hk.1.2 (.inr ((show i = k from he) ▸ hi.1))
    unfold t;rw [Set.ncard_insert_of_notMem hi',Set.ncard_pair hjk]
  have hz : Z ∈ J ⊓ perp (hull a (g ∩ t)) :=
    ⟨h.hz,mem_perp_hull.mpr fun _ hr => not_not.mp (hv hr.2)⟩
  have hd := finrank_mono ((span_singleton_le_iff_mem _ _).mpr hz)
  rw [finrank_span_singleton h.rotate.rotate.x0] at hd
  have := read_sum a J (g ∩ t);have := h.focus_dim hw;have := h.three
  obtain ⟨B,hB,hB0⟩ := nonzero_of_dim (A := focus b w t) (by omega)
  have he : w ∩ seen b B ⊆ t :=
    fun _ hr => by_contra fun hp => hr.2 (mem_perp_hull.mp hB _ ⟨hr.1,hp⟩)
  have hz' : Z * B = 0 := h.formula.product_disjoint (Set.Subset.refl (seen a Z))
    (fun _ hb hz => hv (he ⟨h.confined_w h.hz hz,hb⟩) hz)
  have hx : seen a X ∩ seen b B ⊆ ({i,j} : Set I) := by
    intro l hl
    have ht := he ⟨h.confined_w h.hx hl.1,hl.2⟩
    unfold t at ht;unfold fyPure at hk;grind
  have hy : seen a Y ∩ seen b B ⊆ ({i,k} : Set I) := by
    intro l hl
    have ht := he ⟨h.confined_w h.hy hl.1,hl.2⟩
    unfold t at ht;unfold fyPure at hj;grind
  have hb : i ∈ seen b B := by
    by_contra hbad
    exact hB0 (h.basis_zero (h.only_g (h.sub_J h.hx) hj.2 (by grind)).1
      (h.only_g (h.sub_J h.hy) hk.2 (by grind)).1 hz')
  refine ⟨B,hB,hb,?_,hz'⟩
  by_contra hbad
  exact (h.only_g (h.sub_J h.hy) (h.mixed_sub hi)
    (show seen a Y ∩ seen b B ⊆ {i} by grind)).2 ⟨hi.2,hb⟩

theorem axis_independent : ¬ Ky ≤ Kx := by
  intro hn
  obtain ⟨p,hp,hx,hy,_⟩ := h.pivot_line
  obtain ⟨q,hq,hq',_⟩ := h.rotate.pivot_line
  have hp0 : p ≠ 0 := fun he => hx (by rw [he,mulVec_zero])
  have he := Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hp)
    ((finrank_span_singleton hp0).trans h.axis_line.symm)
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp (he.ge (hn hq))
  exact hq' (by rw [mulVec_smul,hy,smul_zero])

theorem two_axes (hb : Z * B = 0) : cPart B ≤ Kx ⊔ Ky := by
  have h₁ : Kx ≤ normal (rPart Z) := FyArray.reverse le_sup_right
  have h₂ : Ky ≤ normal (rPart Z) := FyArray.reverse le_sup_left
  have hh := finrank_lt_finrank_of_lt
    (lt_of_le_not_ge le_sup_left (show ¬ Kx ⊔ Ky ≤ Kx from fun hn =>
      h.axis_independent (le_sup_right.trans hn)))
  have he : Kx ⊔ Ky = normal (rPart Z) := Submodule.eq_of_le_of_finrank_le
    (sup_le h₁ h₂) (by
      rw [plane_normal ((rPart_dim _).trans h.rz)]
      rw [h.axis_line] at hh
      exact hh)
  rw [he];exact cPart_le.mpr (fy_zero_cols hb)

theorem two_maps (hb : Z * B = 0) (ha : A ∈ Dx) (ha' : A ∈ fyMaps S Ky (cPart X)) :
    A * B ∈ byCols (cPart X) := by
  refine (fyMaps_prod ha.1 rfl).mp (fyMaps_mem.mpr ⟨ha.1,fun p hp => ?_⟩)
  obtain ⟨q,hq,r,hr,rfl⟩ := mem_sup.mp (h.two_axes hb hp)
  rw [mulVec_add]
  exact add_mem ((fyMaps_mem.mp ha).2 _ hq) ((fyMaps_mem.mp ha').2 _ hr)

theorem mixed_hidden (hl : U ⊓ byCols P ≤ byRows Hx) (hr : R₀ ≤ U)
    (hp : rectangle P Hx ≤ U) (hn : Hy ≠ Hx)
    (hi : i ∈ seen a X ∩ seen a Y) (hj : j ∈ fyPure a X Y Z ∩ g)
    (hk : k ∈ fyPure a Y Z X ∩ g) (hb : B ∈ focus b w {i,j,k}) (hi' : i ∈ seen b B) :
    c k ∉ U ⊔ byCols (cPart X) := by
  let V := U ⊔ byCols (cPart X)
  have hj' : c j ∈ U := h.hull_in hr hp (mem_hull c hj.1)
  have hh : c i ∈ V := sup_le_sup_right (h.hull_in hr hp) _ (h.pair_label hi)
  have ht : ({i,j,k} : Set I) ⊆ w := by
    intro l hl
    rcases Set.mem_insert_iff.mp hl with rfl|hl
    · exact h.confined_w h.hx hi.1
    rcases Set.mem_insert_iff.mp hl with rfl|hl
    · exact h.pure_sub hj.1
    exact (show l = k from hl).symm ▸ h.rotate.pure_sub hk.1
  intro hbad
  have hv : hull c {i,j,k} ≤ V := by
    refine hull_le.mpr fun l hl => ?_
    have hj'' : c j ∈ V := mem_sup_left hj'
    rcases Set.mem_insert_iff.mp hl with rfl|hl
    · exact hh
    rcases Set.mem_insert_iff.mp hl with rfl|hl
    · exact hj''
    exact (show l = k from hl).symm ▸ hbad
  have hrows : B ∈ byRows Hx := by
    refine h.test_rows hl fun A hA => ?_
    rw [h.blend_focus hA hb ht]
    exact add_mem (mem_sup_left (hr (fyBlend.inside _ _ _ _ _ _))) (hv (fyBlend.inside _ _ _ _ _ _))
  have hm : X * B ∈ U := hp ⟨cols_sends h.block_J h.hx _,FiveFinite.rows_send hrows _⟩
  have hu : c i ∈ U := by
    refine fy_force h.formula ⟨hi.1,hi'⟩ (fun l he hne => ?_) hm
    have hv : l ∈ ({i,j,k} : Set I) := by_contra fun hh =>
      he.2 (mem_perp_hull.mp hb l ⟨h.confined_w h.hx he.1,hh⟩)
    rcases Set.mem_insert_iff.mp ((Set.mem_insert_iff.mp hv).resolve_left hne) with he'|he'
    · exact he'.symm ▸ hj'
    exact (hk.1.2 (.inr ((show l = k from he') ▸ he.1))).elim
  exact h.rotate.other_mix hl hr
    (fun hle => hn (Submodule.eq_of_le_of_finrank_eq hle (h.rotate.row_plane.trans h.row_plane.symm)))
    ⟨hi.2,h.mixed_sub hi⟩ (mem_sup_left hu)

theorem missed_pure (hl : U ⊓ byCols P ≤ byRows Hx) (hr : R₀ ≤ U)
    (hp : rectangle P Hx ≤ U) (hn : Hy ≠ Hx)
    (ha : A ∈ Dx) (ha' : A ∈ fyMaps S Ky (cPart X)) (hk : k ∈ fyPure a Y Z X ∩ g) :
    k ∉ seen a A := by
  obtain ⟨i,hit⟩ := Set.ncard_eq_one.mp h.pair_once
  have hi := hit.ge (Set.mem_singleton i)
  obtain ⟨j,hj⟩ := h.hit
  obtain ⟨B,hB,hi',hk',hz⟩ := h.mixed_word hi hj hk
  intro hbad
  apply h.mixed_hidden hl hr hp hn hi hj hk hB hi'
  refine fy_force h.formula ⟨hbad,hk'⟩ (fun l he hne => ?_) (mem_sup_right (h.two_maps hz ha ha'))
  by_cases hw : l ∈ w
  · have hs : l ∈ ({i,j,k} : Set I) :=
      by_contra fun hn => he.2 (mem_perp_hull.mp hB _ ⟨hw,hn⟩)
    rcases Set.mem_insert_iff.mp hs with rfl|hs
    · exact sup_le_sup_right (h.hull_in hr hp) _ (h.pair_label hi)
    have hlj := (Set.mem_insert_iff.mp hs).resolve_right (show l ∉ ({k} : Set I) from hne)
    exact hlj.symm ▸ mem_sup_left (h.hull_in hr hp (mem_hull c hj.1))
  have hs := (h.shape_full h.shape).le (seen_active a ha.1 he.1)
  exact mem_sup_left (hr (mem_hull c ⟨hs,hw⟩))

theorem pure_silent (ha : A ∈ S) (hmiss : ∀ k ∈ fyPure a X Y Z ∩ g, k ∉ seen a A)
    (hb : B ∈ Vx) : φ A B ∈ byCols P := by
  have ht : fyPure a X Y Z ∩ seen a A ∩ seen b B ⊆ fyPure a X Y Z ∩ (s \ u) := by
    intro k hk
    refine ⟨hk.1.1,(h.decompose.le (h.pure_sub hk.1.1)).resolve_left ?_⟩
    exact fun hg => hmiss k ⟨hk.1.1,hg⟩ hk.1.2
  rw [eq_sub_of_add_eq (h.blend_focus ha hb h.pure_sub).symm,fyBlend.restrict Set.inter_subset_left ht]
  exact sub_mem (cols_sends h.block ha B)
    (h.zone.silent (hull_mono c Set.inter_subset_right (fyBlend.inside _ _ _ _ _ _)))

theorem outside_rows (hn : Hx ≠ L) (hd : finrank F₃ L = 2) :
    ∃ B ∈ Vx, ∃ p ∈ normal L, B *ᵥ p ≠ 0 := by
  by_contra! hbad
  exact hn (Submodule.eq_of_le_of_finrank_eq
    (right_min.mpr fun _ hb => fy_rows_intro (hbad _ hb)) (h.row_plane.trans hd.symm))

theorem mapped_pure (hl : U ⊓ byCols P ≤ byRows Hx) (hr : R₀ ≤ U)
    (hp : rectangle P Hx ≤ U) (hn : Hy ≠ Hx)
    (ha : A ∈ Dx) (ha' : A ∈ fyMaps S Ky (cPart X)) : A ∈ Dy := by
  obtain ⟨B,hB,p,hp',hp0⟩ := h.rotate.outside_rows hn h.row_plane
  have hm := h.rotate.pure_silent ha.1 (fun _ hk => h.missed_pure hl hr hp hn ha ha' hk) hB
  have hb : B *ᵥ p ∈ Ky := cPart_le.mpr (h.rotate.pure_focus hB) ⟨p,rfl⟩
  have hc : φ A B ∈ byRows Hx := hl ⟨hr (fyBlend.inside _ _ _ _ _ _),hm⟩
  have hh : (A * B - φ A B) *ᵥ p ∈ cPart Y :=
    cPart_le.mpr (h.rotate.part_rect ha.1 hB hm).1 ⟨p,rfl⟩
  rw [sub_mulVec,fy_on_rows hp' hc,sub_zero,← mulVec_mulVec] at hh
  rw [fyMaps_line h.rotate.axis_line hb hp0]
  exact ⟨ha.1,hh⟩

theorem tilted_point : ∃ A ∈ Dx, A ∉ J ∧ A ∈ fyMaps S Ky (cPart X) := by
  obtain ⟨p,hp,hyp,_⟩ := h.rotate.pivot_line
  have hp0 : p ≠ 0 := fun he => hyp (by rw [he,mulVec_zero])
  have hh : (Dx).map (evalColumn p) ≤ P := by
    rintro _ ⟨A,hA,rfl⟩
    exact cPart_le.mpr (h.block hA.1) ⟨p,rfl⟩
  have hd := fy_slice_codim hh h.c_inside (by rw [h.plane,h.c_axis])
  rw [← fyMaps_line h.rotate.axis_line hp hp0,h.domain_dim] at hd
  by_contra! hbad
  have hu : fyMaps Dx Ky (cPart X) ≤ J := by
    intro A hA
    obtain ⟨ha,hb⟩ := fyMaps_mem.mp hA
    exact by_contra fun hn => hbad A ha hn (fyMaps_mem.mpr ⟨ha.1,hb⟩)
  have he := Submodule.eq_of_le_of_finrank_le hu (by rw [h.three];omega)
  have hy := (fyMaps_mem.mp (he.ge h.hy)).2 _ hp
  exact hyp (Submodule.disjoint_def.mp h.c_apart _ hy ⟨p,rfl⟩)

theorem tilted (hl : U ⊓ byCols P ≤ byRows L) (hr : R₀ ≤ U)
    (hp : rectangle P L ≤ U) (hx : Hx = L) (hn : Hy ≠ L) : Dx = Dy := by
  subst L
  obtain ⟨A,ha,hAJ,ha'⟩ := h.tilted_point
  exact by_contra fun hd => h.domain_not hd ha hAJ (h.mapped_pure hl hr hp hn ha ha')

theorem tilted_other (hl : U ⊓ byCols P ≤ byRows L) (hr : R₀ ≤ U)
    (hp : rectangle P L ≤ U) (hx : Hx = L) (hn : Hz ≠ L) : Dx = Dz := by
  have hh := h.rotate.rotate.swap.tilted hl hr hp
  rw [fy_pure_flip a X Z Y,fy_pure_flip a Z Y X,sup_comm (rPart Z) (rPart Y),
    sup_comm (rPart Y) (rPart X)] at hh
  exact hh hx hn

theorem pair_in (hl : U ⊓ byCols P ≤ byRows L) (hr : R₀ ≤ U)
    (hp : rectangle P L ≤ U) (hx : Hx = L) (hy : Hy = L)
    (hi : i ∈ seen a X ∩ seen a Y) : c i ∈ U := by
  have hh := h.swap.pair_label (show i ∈ seen a Y ∩ seen a X from ⟨hi.2,hi.1⟩)
  rw [fy_pure_flip a Y X Z] at hh
  obtain ⟨A,hA,B,hB,he⟩ := mem_sup.mp (h.pair_label hi)
  have hm := h.hull_in hr (hx.symm ▸ hp) hA
  have hn := sup_le_sup_right (h.rotate.hull_in hr (hy.symm ▸ hp)) _ hh
  have hv : B ∈ U ⊔ byCols (cPart Y) :=
    by simpa [← he] using sub_mem hn (mem_sup_left hm)
  have hw := cols_sub h.c_inside hB
  have hb := fy_axis_cross h.c_apart hB (fy_reduce hl h.rotate.c_inside hw hv)
  exact he ▸ add_mem hm (hp ⟨hw,hb⟩)

theorem equal_rows_false (hl : U ⊓ byCols P ≤ byRows Hx) (hr : R₀ ≤ U)
    (hp : rectangle P Hx ≤ U) (hy : Hy = Hx) (hz : Hz = Hx) : False := by
  have hh : hull c (seen a X) ≤ U := by
    refine hull_le.mpr fun i hi => ?_
    by_cases hj : i ∈ seen a Y ∪ seen a Z
    · rcases hj with hj|hj
      · exact h.pair_in hl hr hp rfl hy ⟨hi,hj⟩
      exact h.rotate.rotate.pair_in hl hr hp hz rfl ⟨hj,hi⟩
    exact h.hull_in hr hp (mem_hull c ⟨hi,hj⟩)
  have he : byCols (cPart X) ≤ rectangle (cPart X) Hx :=
    fun _ hA => ⟨hA,hl ⟨hh (h.c_common.2 hA),cols_sub h.c_inside hA⟩⟩
  have hd := finrank_mono he
  rw [cols_dim,h.c_axis,pencil_dim_rows h.c_axis h.row_plane] at hd
  omega

theorem single_row_false (hl : U ⊓ byCols P ≤ byRows Hx) (hr : R₀ ≤ U)
    (hp : rectangle P Hx ≤ U) : False := by
  by_cases hy : Hy = Hx
  · by_cases hz : Hz = Hx
    · exact h.equal_rows_false hl hr hp hy hz
    have he := h.tilted_other hl hr hp rfl hz
    have hf := h.rotate.tilted hl hr hp hy hz
    exact (h.different.resolve_right (not_not.mpr he)) (he.trans hf.symm)
  have he := h.tilted hl hr hp rfl hy
  have hn := h.different.resolve_left (not_not.mpr he)
  by_cases hz : Hz = Hx
  · exact hn (he.trans (h.rotate.rotate.tilted_other hl hr hp hz hy).symm)
  exact hn (h.tilted_other hl hr hp rfl hz)

theorem physical_not : ¬ L₀ ≤ byRows Hx := by
  intro hn
  refine h.single_row_false (U := R₀ ⊔ rectangle P Hx) ?_ le_sup_left le_sup_right
  intro A hA
  obtain ⟨B,hB,C,hC,he⟩ := mem_sup.mp hA.1
  have hh : B ∈ byCols P := by simpa [← he] using sub_mem hA.2 hC.1
  exact he ▸ add_mem (hn ⟨hB,hh⟩) hC.2

theorem physical_two : finrank F₃ Lx ≤ 2 := by
  have hm := finrank_lt_finrank_of_lt (lt_of_le_not_ge
    (inf_le_left : Lx ≤ L₀) (fun he => h.physical_not (he.trans inf_le_right)))
  have := h.physical_bound;omega

theorem out_domain : ∃ A ∈ S, A ∉ Dx := by
  by_contra! hbad
  have hh : S ≤ Dx := hbad
  have := finrank_mono hh;have := h.domain_dim;have := h.dim;omega

theorem regular_test (hb : B ∉ N₀ Dx) :
    ∃ A ∈ S, A ∉ Dx ∧ φ A B ∈ byCols P := by
  by_contra! hn
  have hl : H₀ B ≤ Dx := fun A hA => by_contra fun hd => hn A hA.1 hd hA.2
  have he := Submodule.eq_of_le_of_finrank_le hl (h.domain_dim.le.trans (h.test_dim B))
  exact hb (fyNeutral_mem.mpr fun _ hA => (he.ge hA).2)

theorem regular_word (ha : A ∈ S) (hb : B ∈ Vx) (hn : B ∉ N₀ Dx) :
    A * B ∈ Lx ⊔ byCols (cPart X) := by
  obtain ⟨C,hC,hC',hm⟩ := h.regular_test hn
  have hh : C * B ∈ Lx ⊔ byCols (cPart X) := by
    simpa using add_mem (mem_sup_left (h.part_inside hC hb hm))
      (mem_sup_right (h.part_rect hC hb hm).1)
  have he := fy_adjoin (H := Dx) (S := S) inf_le_left (by rw [h.dim,h.domain_dim]) hC hC'
  obtain ⟨D,hD,E,hE,rfl⟩ := mem_sup.mp (he.ge ha)
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp hE
  rw [Matrix.add_mul,Matrix.smul_mul]
  have hb0 : B ≠ 0 := fun h0 => hn (h0 ▸ zero_mem _)
  exact add_mem (mem_sup_right ((h.axis_criterion hD.1 hb hb0).mp hD)) (smul_mem _ _ hh)

theorem regular_all (hr : ¬ Vx ≤ N₀ Dx) (ha : A ∈ S) (hb : B ∈ Vx) :
    A * B ∈ Lx ⊔ byCols (cPart X) := by
  by_cases hn : B ∈ N₀ Dx
  · have hh : ∃ C ∈ Vx, C ∉ N₀ Dx := by
      by_contra! hbad;exact hr hbad
    obtain ⟨C,hC,hC'⟩ := hh
    have hu : B + C ∉ N₀ Dx := fun hu => hC' (by simpa using sub_mem hu hn)
    have he := h.regular_word ha (add_mem hb hC) hu
    rw [Matrix.mul_add] at he
    simpa using sub_mem he (h.regular_word ha hC hC')
  exact h.regular_word ha hb hn

theorem regular (hr : ¬ Vx ≤ N₀ Dx) :
    finrank F₃ Lx = 2 ∧ Lx ⊓ byCols (cPart X) = ⊥ := by
  obtain ⟨A,hA,hA'⟩ := h.out_domain
  let L := LinearMap.mulLeft F₃ A
  let W := (Vx).map L
  let U := byCols (cPart X)
  have hh : ∀ B ∈ Vx, L B ∈ U → B = 0 :=
    fun B hB hm => by_contra fun hn => hA' ((h.axis_criterion hA hB hn).mpr hm)
  have hk : Vx ⊓ L.ker = ⊥ := by
    refine eq_bot_iff.mpr fun B hb => hh B hb.1 ?_
    rw [LinearMap.mem_ker.mp hb.2];exact zero_mem _
  have hw : W ⊓ U = ⊥ := by
    refine eq_bot_iff.mpr fun C hc => ?_
    obtain ⟨B,hB,rfl⟩ := hc.1
    rw [hh B hB hc.2,map_zero];exact zero_mem _
  have hl : W ≤ Lx ⊔ U := by
    rintro _ ⟨B,hB,rfl⟩
    exact h.regular_all hr hA hB
  have hw' : finrank F₃ W = 2 := by
    have hd := dim_map L Vx
    rw [hk,finrank_bot,h.input_dim,add_zero] at hd
    exact hd
  have hd := finrank_sup_add_finrank_inf_eq W U
  rw [hw,finrank_bot,hw'] at hd
  have := finrank_mono (sup_le hl le_sup_right)
  have := finrank_sup_add_finrank_inf_eq Lx U
  have := h.physical_two
  exact ⟨by omega,Submodule.finrank_eq_zero.mp (by change finrank F₃ (Lx ⊓ U : Family F₃) = 0;omega)⟩

theorem physical_escape : ¬ Lx ≤ byCols (cPart X) := by
  obtain ⟨A,hA,hA'⟩ := h.out_domain
  have hl : (Vx).map (φ A) ≤ hull c w := by
    rintro _ ⟨B,hB,rfl⟩
    exact h.part_w hA _
  have hh := fy_slice_codim hl h.c_w (by rw [← width,h.width_c,cols_dim,h.plane])
  rw [h.input_dim] at hh
  obtain ⟨B,hB,hB0⟩ := nonzero_of_dim (A := Vx ⊓ (byCols P).comap (φ A)) (by omega)
  have he : φ A B ∈ byCols P := hB.2
  exact fun hn => hA' ((h.criterion hA hB.1 hB0 he).mp (hn (h.part_inside hA hB.1 he)))

theorem physical_short : finrank F₃ (Lx ⊓ byCols (cPart X) : Family F₃) ≤ 1 := by
  have hh := finrank_lt_finrank_of_lt (lt_of_le_not_ge
    (inf_le_left : Lx ⊓ byCols (cPart X) ≤ Lx)
    (fun he => h.physical_escape (he.trans inf_le_right)))
  have := h.physical_two;omega

theorem physical_hit (hn : Vx ≤ N₀ Dx) (ha : A ∈ Dx) (hb : B ∈ Vx) :
    φ A B ∈ Lx ⊓ byCols (cPart X) := by
  have he := fyNeutral_mem.mp (hn hb) _ ha
  refine ⟨h.part_inside ha.1 hb he,?_⟩
  by_cases hb0 : B = 0
  · rw [hb0,map_zero];exact zero_mem _
  exact (h.criterion ha.1 hb hb0 he).mpr ha

theorem physical_zero (hn : Vx ≤ N₀ Dx) (ha : A ∈ Dx) :
    ∃ B ∈ Vx, B ≠ 0 ∧ φ A B = 0 := by
  have hl : (Vx).map (φ A) ≤ Lx ⊓ byCols (cPart X) := by
    rintro _ ⟨B,hB,rfl⟩
    exact h.physical_hit hn ha hB
  have := (finrank_mono hl).trans h.physical_short
  have := dim_map (φ A) Vx;have := h.input_dim
  obtain ⟨B,hB,hB0⟩ := nonzero_of_dim (A := Vx ⊓ (φ A).ker) (by omega)
  exact ⟨B,hB.1,hB0,hB.2⟩

theorem physical_some_y (hd : Dx ≠ Dy) (ha : A ∈ Dx) (hA : A ∉ J) :
    ∃ B ∈ Vx, φ A B ≠ 0 := by
  obtain ⟨B,hB,C,hC,hB0,hC0,he⟩ := h.paired
  refine ⟨B,hB,fun hn => ?_⟩
  rw [part_same he A] at hn
  have hm : φ A C ∈ byCols P := hn ▸ zero_mem _
  exact h.domain_not hd ha hA
    ((h.rotate.criterion ha.1 hC hC0 hm).mp (hn ▸ zero_mem _))

theorem physical_some (ha : A ∈ Dx) (hA : A ∉ J) :
    ∃ B ∈ Vx, φ A B ≠ 0 := by
  rcases h.different with hd|hd
  · exact h.physical_some_y hd ha hA
  have hh := h.rotate.rotate.swap.physical_some_y (A := A)
  rw [fy_pure_flip a X Z Y,sup_comm (rPart Z) (rPart Y),
    sup_comm (rPart Y) (rPart X)] at hh
  exact hh hd ha hA

theorem missed_one (hi : i ∈ fyPure a X Y Z) :
    ∃ A ∈ Dx, A ∉ J ∧ i ∉ seen a A := by
  by_contra! hbad
  have hh : cut a Dx i ≤ J := fun _ hA => by_contra fun hn => hbad _ hA.1 hn hA.2
  have hd : finrank F₃ (cut a Dx i) = 3 := by
    have := dim_cut a Dx (seen_active a (h.domain_sub h.hx) hi.1)
    rw [h.domain_dim] at this
    unfold cut;omega
  have he := Submodule.eq_of_le_of_finrank_eq hh (hd.trans h.three.symm)
  exact hi.1 (he.ge h.hx).2

theorem pair_input (hi : i ∈ fyPure a X Y Z ∩ g) (hj : j ∈ fyPure a X Y Z) (hne : i ≠ j) :
    ∃ B ∈ focus b w {i,j}, j ∈ seen b B := by
  have ht : ({i,j} : Set I) ⊆ fyPure a X Y Z := by
    rintro k (rfl|hk)
    · exact hi.1
    exact (show k = j from hk).symm ▸ hj
  have hh : triPencil Y Z ≤ J ⊓ perp (hull a (g ∩ {i,j})) := by
    intro A hA
    refine ⟨h.rotate.xy hA,mem_perp_hull.mpr fun k hk => ?_⟩
    exact not_not.mp fun hn => (h.pure_eq.le (ht hk.2)).2 (seen_active a hA hn)
  have he := h.focus_dim (ht.trans h.pure_sub)
  rw [Set.ncard_pair hne] at he
  have hd := finrank_mono hh;rw [h.rotate.apart.dim] at hd
  have := read_sum a J (g ∩ {i,j});have := h.three
  obtain ⟨B,hB,hB0⟩ := nonzero_of_dim (A := focus b w {i,j}) (by omega)
  refine ⟨B,hB,fun hn => ?_⟩
  have hx : seen a X ∩ seen b B ⊆ {i} := by
    intro k hk
    have hm : k ∈ ({i,j} : Set I) := by_contra fun hh =>
      hk.2 (mem_perp_hull.mp hB _ ⟨h.confined_w h.hx hk.1,hh⟩)
    exact (Set.mem_insert_iff.mp hm).resolve_right (fun hk' => hk.2 ((show k = j from hk').symm ▸ hn))
  obtain ⟨hy,hz⟩ := h.axis_acts (fy_focus_mono ht hB)
  exact hB0 (h.basis_zero (h.only_g (h.sub_J h.hx) hi.2 hx).1 hy hz)

theorem missed_pair (hn : Vx ≤ N₀ Dx) (ha : A ∈ Dx)
    (hi : i ∈ fyPure a X Y Z ∩ g) (hj : j ∈ fyPure a X Y Z ∩ g)
    (hm : i ∉ seen a A) : j ∉ seen a A := by
  intro hbad
  obtain ⟨B,hB,hB'⟩ := h.pair_input hi hj.1 (fun he => hm (he.symm ▸ hbad))
  have ht : ({i,j} : Set I) ⊆ fyPure a X Y Z := by
    rintro k (rfl|hk)
    · exact hi.1
    exact (show k = j from hk).symm ▸ hj.1
  have he := fyNeutral_mem.mp (hn (fy_focus_mono ht hB)) _ ha
  have hh : fyBlend a b c {i,j} A B ∈ byCols P := by
    rw [eq_sub_of_add_eq' (h.blend_focus ha.1 hB (ht.trans h.pure_sub)).symm]
    exact sub_mem (cols_sends h.block ha.1 B) he
  have hv : ({i,j} : Set I) ∩ seen a A ∩ seen b B ⊆ {j} :=
    fun k hk => (Set.mem_insert_iff.mp hk.1.1).resolve_left (fun h => hm (h ▸ hk.1.2))
  rw [fyBlend.singleton (Set.mem_insert_of_mem _ (Set.mem_singleton j)) hv] at hh
  exact h.zone.exterior (h.sub_g hj.2) ((Submodule.smul_mem_iff _ (mul_ne_zero hbad hB')).mp hh)

theorem missed_product (ha : A ∈ S) (hm : ∀ i ∈ fyPure a X Y Z, i ∉ seen a A)
    (hb : B ∈ Vx) : φ A B = A * B := by
  have ht : fyPure a X Y Z ∩ seen a A ∩ seen b B ⊆ ∅ := by
    intro i hi;exact (hm _ hi.1.1 hi.1.2).elim
  rw [h.blend_focus ha hb h.pure_sub,
    fyBlend.restrict (Set.empty_subset _) ht]
  simp [fyBlend.form]

theorem silent_exists (hn : Vx ≤ N₀ Dx) : (fyPure a X Y Z ∩ (s \ u)).Nonempty := by
  by_contra hbad
  have hg : fyPure a X Y Z ⊆ g :=
    fun k hk => (h.decompose.le (h.pure_sub hk)).resolve_right fun hu => hbad ⟨k,hk,hu⟩
  obtain ⟨i,hi⟩ := h.hit
  obtain ⟨A,hA,hA',hi'⟩ := h.missed_one hi.1
  have hm {B : M F₃} := h.missed_product (B := B) hA.1 (fun _ hj => h.missed_pair hn hA hi ⟨hj,hg hj⟩ hi')
  obtain ⟨B,hB,hB0,hB'⟩ := h.physical_zero hn hA
  obtain ⟨C,hC,hC'⟩ := h.physical_some hA hA'
  rw [hm hB,columns_killed,h.axis_eq hB hB0] at hB'
  exact hC' ((hm hC).trans (columns_killed.mpr ((cPart_le.mpr (h.pure_focus hC)).trans hB')))

theorem nonregular_neutral (hn : Vx ≤ N₀ Dx) : N₀ Dx = Vx' :=
  (Submodule.eq_of_le_of_finrank_le (sup_le hn fyNeutral_zero)
    (h.neutral_domain.trans h.outer_input_dim.ge)).symm

theorem neutral_match (hn : Vx ≤ N₀ Dx) (hb : B ∈ N₀ Dx) :
    ∃ C ∈ Vx, ∀ A : M F₃, φ A B = φ A C := by
  rw [h.nonregular_neutral hn] at hb
  obtain ⟨C,hC,D,hD,rfl⟩ := mem_sup.mp hb
  exact ⟨C,hC,fun A => by rw [map_add,fyBlend.vanish hD A,add_zero]⟩

theorem nonregular_apart (hn : Vx ≤ N₀ Dx) (hm : Vy ≤ N₀ Dy) : Dx ≠ Dy := by
  intro hd
  obtain ⟨A,hA,hA'⟩ := h.domain_point
  obtain ⟨B,hB,hB'⟩ := h.physical_some hA hA'
  obtain ⟨C,hC,he⟩ := h.rotate.neutral_match hm (B := B) (hd ▸ hn hB)
  have hc := (h.rotate.physical_hit hm (hd.le hA) hC).2
  rw [← he A] at hc
  exact hB' (Submodule.disjoint_def.mp (apart_columns h.c_apart) _
    (h.physical_hit hn hA hB).2 hc)

theorem narrow_pin (hn : Vx ≤ N₀ Dx) :
    ∃ B ∈ Vx, B ≠ 0 ∧ B ∈ N₀ S ∧ ∃ L : Lines F₃, finrank F₃ L = 1 ∧
      ∀ A ∈ S, φ A B ∈ rectangle P L := by
  obtain ⟨i,hi,hu⟩ := h.silent_exists hn
  obtain ⟨B,hB⟩ := h.pin hu
  have hh : ∀ A ∈ S, φ A B ∈ rectangle P (rPart (c i)) := by
    intro A hA
    have he := h.blend hA B
    rw [fyBlend.singleton hB.inside (fun _ hj => hB.read_unique hj.1.1 hj.2)] at he
    rw [eq_sub_of_add_eq he.symm]
    exact sub_mem (show A * B ∈ rectangle P (rPart (c i)) from
      ⟨cols_sends h.block hA B,hB.true_row A⟩)
      (smul_mem _ _ ⟨h.zone.silent (mem_hull c hu),row_space _⟩)
  exact ⟨B,fy_focus_mono (Set.singleton_subset_iff.mpr hi) hB.focus,
    fun he => hB.chosen (by rw [he,mul_zero,trace_zero]),
    fyNeutral_mem.mpr fun _ hA => (hh _ hA).1,_,(rPart_dim _).trans hB.axis,hh⟩

theorem neutral_wide (hn : Vx ≤ N₀ Dx) (hm : Vy ≤ N₀ Dy)
    (hb : B ∈ Vx) (hb0 : B ≠ 0) (hh : B ∈ N₀ S) :
    2 ≤ finrank F₃ (fyImage a b c (s \ w) S B) := by
  obtain ⟨A,hA,hA'⟩ := h.domain_point
  obtain ⟨E,hE,hE'⟩ := h.out_domain
  have hE0 : φ E B ∉ byCols (cPart X) :=
    fun hu => hE' ((h.criterion hE hb hb0 (fyNeutral_mem.mp hh _ hE)).mp hu)
  obtain ⟨C,hC,he⟩ := h.rotate.neutral_match hm (fyNeutral_mono inf_le_left hh)
  have hc : C ≠ 0 := by
    intro hu
    apply hE0
    rw [he E,hu,map_zero];exact zero_mem _
  have ha : φ A B ≠ 0 := by
    intro hu
    rw [he A] at hu
    exact h.domain_not (h.nonregular_apart hn hm) hA hA'
      ((h.rotate.criterion hA.1 hC hc (hu ▸ zero_mem _)).mp (hu ▸ zero_mem _))
  have hd : Apart F₃ (φ A B) (φ E B) :=
    ⟨ha,fun hu => hE0 (((span_singleton_le_iff_mem _ _).mpr (h.physical_hit hn hA hb).2) hu)⟩
  have hl : F₃ ∙ (φ A B) ⊔ F₃ ∙ (φ E B) ≤ fyImage a b c (s \ w) S B :=
    sup_le ((span_singleton_le_iff_mem _ _).mpr ⟨A,hA.1,rfl⟩)
      ((span_singleton_le_iff_mem _ _).mpr ⟨E,hE,rfl⟩)
  exact hd.dim.ge.trans (finrank_mono hl)

theorem nonregular_line (hn : Vx ≤ N₀ Dx) (hm : Vy ≤ N₀ Dy) :
    ∃ L : Lines F₃, finrank F₃ L = 1 ∧ rectangle P L ≤ L₀ := by
  obtain ⟨B,hB,hB0,hB',L,hL,himg⟩ := h.narrow_pin hn
  have hu : fyImage a b c (s \ w) S B ≤ rectangle P L := by
    intro D hD
    obtain ⟨A,hA,hAD⟩ := Submodule.mem_map.mp hD
    rw [← hAD,LinearMap.flip_apply]
    exact himg _ hA
  have he := Submodule.eq_of_le_of_finrank_le hu (by
    rw [rect_dim h.plane,hL]
    exact h.neutral_wide hn hm hB hB0 hB')
  refine ⟨L,hL,fun D hD => ?_⟩
  obtain ⟨A,hA,hAD⟩ := Submodule.mem_map.mp (he.ge hD)
  rw [← hAD,LinearMap.flip_apply] at hD ⊢
  exact ⟨fyBlend.inside _ _ _ _ A B,hD.1⟩

theorem no_physical_line (hr : ¬ Vx ≤ N₀ Dx) (hL : finrank F₃ L = 1)
    (hu : rectangle P L ≤ L₀) : False := by
  obtain ⟨hd,hk⟩ := h.regular hr
  have he := finrank_sup_add_finrank_inf_eq (rectangle P L) Lx
  have hh := finrank_mono (sup_le hu (inf_le_left : Lx ≤ L₀))
  rw [rect_dim h.plane,hL] at he
  have := h.physical_bound
  obtain ⟨B,hB,hB0⟩ := nonzero_of_dim (A := rectangle P L ⊓ Lx) (by omega)
  have hc : rPart B = L := Submodule.eq_of_le_of_finrank_le (rPart_le.mpr hB.1.2)
    (by rw [hL,rPart_dim];exact rank_nonzero hB0)
  have hl : L ≤ Hx := hc ▸ rPart_le.mpr hB.2.2
  obtain ⟨p,hp,hp0⟩ := nonzero_of_dim (A := cPart X) h.c_axis.ge
  obtain ⟨q,hq,hq0⟩ := nonzero_of_dim (A := L) hL.ge
  exact dy_ne hp0 hq0 (hk.le (show dy p q ∈ Lx ⊓ byCols (cPart X) from
    ⟨⟨hu ⟨dy_cols (h.c_inside hp) _,dy_rows hq _⟩,dy_rows (hl hq) _⟩,dy_cols hp _⟩))

theorem third_regular (hn : Vx ≤ N₀ Dx) (hm : Vy ≤ N₀ Dy) : ¬ Vz ≤ N₀ Dz := by
  intro hk
  obtain ⟨i,hi,hu⟩ := h.silent_exists hn
  obtain ⟨j,hj,hv⟩ := h.rotate.silent_exists hm
  obtain ⟨k,hk,hw⟩ := h.rotate.rotate.silent_exists hk
  have hh : i ∉ ({j,k} : Set I) := by
    rintro (rfl|he)
    · exact hi.2 (.inl hj.1)
    exact hi.2 (.inr ((show i = k from he).symm ▸ hk.1))
  have he : j ≠ k := fun he => hj.2 (.inl (he.symm ▸ hk.1))
  have ht : ({i,j,k} : Set I) ⊆ s \ u := by
    rintro l (rfl|rfl|hl)
    · exact hu
    · exact hv
    exact (show l = k from hl).symm ▸ hw
  have hd := (Set.ncard_mono ht).trans h.few
  rw [Set.ncard_insert_of_notMem hh,Set.ncard_pair he] at hd
  omega

theorem regular_pair : (¬ Vx ≤ N₀ Dx) ∨ (¬ Vy ≤ N₀ Dy) := by
  by_contra! hbad
  obtain ⟨L,hL,hu⟩ := h.nonregular_line hbad.1 hbad.2
  exact h.rotate.rotate.no_physical_line (h.third_regular hbad.1 hbad.2) hL hu

theorem axis_exit (hy : ∀ i ∈ seen a X ∩ seen a Y, c i ∈ Ox)
    (hz : ∀ i ∈ seen a X ∩ seen a Z, c i ∈ Ox) : False := by
  have he : hull c (seen a X) ≤ Ox := by
    refine hull_le.mpr fun i hi => ?_
    by_cases hj : i ∈ seen a Y ∪ seen a Z
    · exact hj.elim (fun h => hy i ⟨hi,h⟩) (fun h => hz i ⟨hi,h⟩)
    exact mem_hull c ⟨hi,hj⟩
  have hh := finrank_mono he
  rw [← width,← width,h.c_width,h.physical_eq.2] at hh
  omega

theorem axis_input_bound (hy : ∀ i ∈ seen a X ∩ seen a Y, c i ∈ Ox)
    (hu : U ≤ perp (hull b (seen a Z))) :
    finrank F₃ (U.map (LinearMap.mulLeft F₃ X)) ≤ 2 := by
  have hl : U.map (LinearMap.mulLeft F₃ X) ≤ rectangle (cPart X) Hx := by
    rintro _ ⟨B,hB,rfl⟩
    refine h.physical_eq.1.le ⟨?_,cols_sends h.block_J h.hx _⟩
    have hh : hull c (seen a X ∩ seen b B) ≤ Ox := by
      refine hull_le.mpr fun i hi => ?_
      by_cases hj : i ∈ seen a Y
      · exact hy i ⟨hi.1,hj⟩
      exact mem_hull c ⟨hi.1,fun hn => hi.2 (mem_perp_hull.mp (hu hB) i (hn.resolve_left hj))⟩
    exact hh (Panel.supported_output h.formula (Set.Subset.refl _))
  exact (finrank_mono hl).trans (pencil_dim_rows h.c_axis h.row_plane).le

theorem pair_exit (hy : ∀ i ∈ seen a X ∩ seen a Y, c i ∈ Ox)
    (hx : ∀ i ∈ seen a Y ∩ seen a X, c i ∈ Oy) : False := by
  let W := perp (hull b (seen a Z))
  let L := LinearMap.mulLeft F₃ X
  let N := LinearMap.mulLeft F₃ Y
  let U := W ⊓ L.ker
  have hu : U ⊓ N.ker = ⊥ := by
    refine eq_bot_iff.mpr fun B hB => h.basis_zero hB.1.2 hB.2 ?_
    exact h.formula.product_disjoint (Set.Subset.refl (seen a Z))
      fun _ hi hz => hi (mem_perp_hull.mp hB.1.1 _ hz)
  have he : finrank F₃ W = 5 := by
    have hd := dim_perp_hull b (seen a Z)
    rw [(h.formula.five_width h.count h.rz h.rotate.rotate.five).1] at hd
    unfold W;omega
  have hv : finrank F₃ (W.map L) ≤ 2 := h.axis_input_bound hy le_rfl
  have hw : finrank F₃ (U.map N) ≤ 2 := by
    apply h.swap.axis_input_bound _ (inf_le_left : U ≤ W)
    rwa [fy_pure_flip a Y X Z]
  have hd := dim_map N U
  rw [hu,finrank_bot] at hd
  have hh : finrank F₃ (W.map L) + finrank F₃ U = finrank F₃ W := dim_map L W
  omega

theorem target_witness (hd : Dx ≠ Dy) (hy : ¬ Vy ≤ N₀ Dy) :
    ∃ B ∈ Vx, ∃ C ∈ Vy, ∃ A ∈ Dy, φ A B = φ A C ∧ φ A B ∉ byCols P := by
  obtain ⟨B,hB,C,hC,hB0,hC0,he⟩ := h.paired
  have ht : ∃ A ∈ Dy, A ∉ Dx := by
    by_contra! hbad
    exact hd (Submodule.eq_of_le_of_finrank_eq (show Dy ≤ Dx from hbad)
      (h.rotate.domain_dim.trans h.domain_dim.symm)).symm
  obtain ⟨A,hA,hA'⟩ := ht
  have hh := part_same he A (a := a) (c := c)
  refine ⟨B,hB,C,hC,A,hA,hh,fun hn => ?_⟩
  have hm := hn;rw [hh] at hm
  have hc : φ A C ∈ Ly ⊓ byCols (cPart Y) :=
    ⟨h.rotate.part_inside hA.1 hC hm,(h.rotate.criterion hA.1 hC hC0 hm).mpr hA⟩
  have hh' : φ A C = 0 := (h.rotate.regular hy).2.le hc
  exact hA' ((h.criterion hA.1 hB hB0 hn).mp ((hh.trans hh') ▸ zero_mem _))

theorem axis_adjoin (ha : A ∈ Dx) (hb : B ∈ Vx) (hn : φ A B ∉ byCols P) :
    byCols (cPart X) ⊔ F₃ ∙ (φ A B) = hull c (seen a X) := by
  have hb0 : B ≠ 0 := by
    intro he;apply hn;rw [he,map_zero];exact zero_mem _
  have hx := (h.axis_criterion ha.1 hb hb0).mp ha
  have hh := hull_mono c (Set.sdiff_subset : fyPure a X Y Z ⊆ seen a X) (h.part_input ha.1 hb)
  refine fy_adjoin h.c_common.2 (by rw [← width,h.c_width,cols_dim,h.c_axis]) ?_
    (fun hu => hn (cols_sub h.c_inside hu))
  simpa using sub_mem (h.c_common.2 hx) hh

theorem axis_reduce (hc : C ∈ Ox ⊔ byCols (cPart X))
    (hh : C ∈ Ox ⊔ (rectangle P Hx ⊔ byCols (cPart Y))) : C ∈ Ox := by
  obtain ⟨D,hD,E,hE,rfl⟩ := mem_sup.mp hc
  have he : E ∈ Ox ⊔ (rectangle P Hx ⊔ byCols (cPart Y)) :=
    by simpa using sub_mem hh (mem_sup_left hD)
  obtain ⟨M,hM,N,hN,rfl⟩ := mem_sup.mp he
  obtain ⟨V,hV,W,hW,rfl⟩ := mem_sup.mp hN
  have h₁ := cols_sub h.c_inside hE
  have h₂ := cols_sub h.rotate.c_inside hW
  have hm : M ∈ byCols P := by simpa using sub_mem h₁ (add_mem hV.1 h₂)
  have hr := (h.physical_eq.1.le ⟨hM,hm⟩).2
  have hu : M + (V + W) ∈ byRows Hx ⊔ byCols (cPart Y) :=
    add_mem (mem_sup_left hr) (add_mem (mem_sup_left hV.2) (mem_sup_right hW))
  exact add_mem hD (h.physical_le ⟨hE,fy_axis_cross h.c_apart hE hu⟩)

theorem no_arrow (hd : Dx ≠ Dy) (hy : ¬ Vy ≤ N₀ Dy) :
    ∀ i ∈ seen a X ∩ seen a Y, c i ∈ Ox := by
  obtain ⟨B,hB,C,hC,A,hA,he,hn⟩ := h.target_witness hd hy
  intro i hi
  refine h.axis_reduce (h.pair_label hi) ?_
  have hh := h.rotate.axis_adjoin hA hC (he ▸ hn)
  rw [← he] at hh
  have hl : hull c (seen a Y) ≤ Ox ⊔ (rectangle P Hx ⊔ byCols (cPart Y)) := by
    rw [← hh]
    refine sup_le (le_sup_right.trans le_sup_right) ((span_singleton_le_iff_mem _ _).mpr ?_)
    have hv : A * B ∈ rectangle P Hx :=
      ⟨cols_sends h.block hA.1 B,FiveFinite.rows_send ((right_min.mp (le_refl Hx)) hB) _⟩
    simpa using sub_mem (mem_sup_right (mem_sup_left hv)) (mem_sup_left (h.part_input hA.1 hB))
  exact hl (mem_hull c hi.2)

theorem no_arrow_reverse (hd : Dy ≠ Dx) (hx : ¬ Vx ≤ N₀ Dx) :
    ∀ i ∈ seen a Y ∩ seen a X, c i ∈ Oy := by
  have hh := h.swap.no_arrow
  rw [fy_pure_flip a Y X Z,fy_pure_flip a X Z Y,sup_comm (rPart X) (rPart Z),
    sup_comm (rPart Z) (rPart Y)] at hh
  exact hh hd hx

theorem same_regular (hx : ¬ Vx ≤ N₀ Dx) (hy : ¬ Vy ≤ N₀ Dy) : Dx = Dy :=
  by_contra fun hd => h.pair_exit (h.no_arrow hd hy) (h.no_arrow_reverse (Ne.symm hd) hx)

theorem two_regular_false (hy : ¬ Vy ≤ N₀ Dy) (hz : ¬ Vz ≤ N₀ Dz) : False := by
  have he := h.rotate.same_regular hy hz
  have hd : Dx ≠ Dy := fun hh =>
    (h.different.resolve_left (not_not.mpr hh)) (hh.trans he)
  exact h.axis_exit (h.no_arrow hd hy) (h.rotate.rotate.no_arrow_reverse (he ▸ hd) hz)

theorem impossible : False := by
  rcases h.regular_pair with hx|hy
  · rcases h.rotate.regular_pair with hy|hz
    · exact h.rotate.rotate.two_regular_false hx hy
    exact h.rotate.two_regular_false hz hx
  rcases h.rotate.rotate.regular_pair with hz|hx
  · exact h.two_regular_false hy hz
  exact h.rotate.rotate.two_regular_false hx hy

end FyAxes

end

theorem FyZone.impossible (h : FyZone a b c s P S T u) : False := by
  obtain ⟨g,w,J,ht⟩ := h.triple
  obtain ⟨X,Y,Z,hx⟩ := ht.basis_three
  exact hx.impossible

theorem Uniform.no_five (hu : Uniform I 5) (H : AtCaps I) (hf : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hz : Z.rank = 1) : wt c Z ≠ 5 := by
  intro hw
  obtain ⟨s,P,S,T,u,h,hh⟩ := hu.shaped_frame H hf hn hz hw
  exact (show FyZone a b c s P S T u from ⟨h,hh⟩).impossible

end

end Lemmata.MatmulRank23.Ternary
