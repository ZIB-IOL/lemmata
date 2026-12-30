module

public import Lemmata.MatmulRank23.Ternary.AtomPairs1

/-!
# Pairing the groups at an atom (2 of 2)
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

namespace AxLow

variable (h : AxLow a b c Z₀ i P s u T d e f g)
include h

theorem whole : (((omitOn a (byCols P) d) ⊔ (omitOn a (byCols P) e) : Family F₃)) = byCols P :=
  h.join_or.resolve_left (fun hf => AxFold.impossible ⟨h,hf⟩)

theorem transverse : (((omitOn a (byCols P) d) ⊓ (omitOn a (byCols P) e) : Family F₃)) = ⊥ := by
  have hh := finrank_sup_add_finrank_inf_eq ((omitOn a (byCols P) d)) ((omitOn a (byCols P) e))
  rw [h.whole,h.six,h.first.half,h.second.half] at hh
  exact Submodule.finrank_eq_zero.mp (by omega)

theorem independent (hz : Z ∈ T) (hy : Y ∈ T) (hzy : Apart F₃ Z Y) :
    ((h.chart Z).range ⊔ (h.chart Y).range : Family F₃) = byCols P := by
  have he {W : M F₃} (hw : W ∈ T) : (h.chart W).range ≤ byCols P := by
    rintro _ ⟨v,rfl⟩
    exact (h.chart_read hw v).1
  have hl {W : M F₃} (hw : W ∈ T) : (h.chart W).range ≤ (h.chart Z).range ⊔ (h.chart Y).range := by
    rw [← hzy.basis h.two hz hy] at hw
    obtain ⟨_,hr,_,ht,rfl⟩ := mem_sup.mp hw
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp hr
    obtain ⟨t,rfl⟩ := mem_span_singleton.mp ht
    rintro _ ⟨v,rfl⟩
    rw [map_add,map_smul,map_smul,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply]
    exact Submodule.add_mem_sup (smul_mem _ _ ⟨v,rfl⟩) (smul_mem _ _ ⟨v,rfl⟩)
  obtain ⟨A,ha,ha',hd⟩ := h.first.word
  obtain ⟨B,hb,hb',he'⟩ := h.second.word
  exact le_antisymm (sup_le (he hz) (he hy)) (by
    rw [← h.whole,← h.first.on_chart ha ha' hd,← h.second.on_chart hb hb' he']
    exact sup_le (hl ha) (hl hb))

end AxLow

namespace Ax

variable {v w : I → F₃}
variable {J : Type} [AddCommGroup J] [Module F₃ J]

def col (F : J →ₗ[F₃] M F₃) : V F₃ →ₗ[F₃] (J →ₗ[F₃] V F₃) where
  toFun p := (evalColumn p).comp F
  map_add' p q := LinearMap.ext fun t => mulVec_add (F t) p q
  map_smul' r p := LinearMap.ext fun t => mulVec_smul (F t) r p

omit [Fintype I] in
theorem col_apply (F : J →ₗ[F₃] M F₃) (p : V F₃) (x : J) :
    col F p x = (F x) *ᵥ p := rfl

omit [Fintype I] in
theorem col_zero (F : J →ₗ[F₃] M F₃) :
    F.range ≤ byRows (normal (col F).ker) := by
  rintro _ ⟨x,rfl⟩
  refine mem_rows.mpr fun j => normal_mem.mpr fun p hp => ?_
  have hh : col F p = 0 := hp
  exact congrFun (DFunLike.congr_fun hh x) j

omit [Fintype I] in
theorem col_kill (F : J →ₗ[F₃] M F₃) (h : F.range ≤ byRows (normal P)) :
    P ≤ (col F).ker := by
  intro p hp
  refine LinearMap.mem_ker.mpr (LinearMap.ext fun x => ?_)
  exact funext fun j => normal_mem.mp (mem_rows.mp (h ⟨x,rfl⟩) j) p hp

end Ax

namespace AxFive

variable (h : AxFive a b c Z₀ i P s u T d)
include h

open Ax

theorem col_ker (hz : Z ∈ T) (hz' : Z ≠ 0) (hd : d = ((u \ seen (maskList c s) Z))) :
    ((Ax.col (h.chart Z)).ker) = ((leftDirs (perp (hull b (u \ d))))) := by
  have hh := col_zero (h.chart Z)
  rw [h.on_chart hz hz' hd] at hh
  have hl : ((omitOn a (byCols P) d)) ≤ rectangle P (normal ((Ax.col (h.chart Z)).ker)) := le_inf inf_le_left hh
  have hu := finrank_mono hl
  rw [rect_dim h.plane,h.half] at hu
  have he := normal_dim ((Ax.col (h.chart Z)).ker)
  refine (eq_of_le_of_finrank_le (col_kill (h.chart Z) (by
    rw [h.on_chart hz hz' hd];exact h.kills.trans inf_le_right)) ?_).symm
  rw [h.line_left];omega

theorem col_dim (hz : Z ∈ T) (hz' : Z ≠ 0) (hd : d = ((u \ seen (maskList c s) Z))) : finrank F₃ ((Ax.col (h.chart Z)).range) = 2 := by
  have hh := (Ax.col (h.chart Z)).finrank_range_add_finrank_ker
  rw [h.col_ker hz hz' hd,h.line_left,dimV] at hh
  omega

theorem apart_z (hde : Disjoint d e)
    (hz : Z ≠ 0) (hd : d = ((u \ seen (maskList c s) Z))) (he' : e = u \ seen (maskList c s) Y) : Apart F₃ Z Y := by
  refine ⟨hz,fun ht => ?_⟩
  obtain ⟨l,hl⟩ := Set.nonempty_of_ncard_ne_zero (show d.ncard ≠ 0 by rw [h.five];decide)
  have hw := hd.le hl
  exact Set.disjoint_left.mp hde hl (he'.ge ⟨hw.1,fun hy => hw.2
    ((active_line _ _).le (seen_active _ ht hy))⟩)

end AxFive

namespace AxLow

variable (h : AxLow a b c Z₀ i P s u T d e f g)
include h

open Ax

section

variable {v : I → F₃}

theorem cross (hz : Z ∈ T) (hz' : Z ≠ 0) (he : e = ((u \ seen (maskList c s) Z)))
    (hy : Y ∈ T) (hy' : Y ≠ 0) (hf : f = u \ seen (maskList c s) Y)
    (hh : ∀ X ∈ ((omitOn a (byCols P) e)), action a c v X = X * B) (hh' : ∀ X ∈ ((omitOn a (byCols P) f)), action a c v X = X * C)
    (hv : (Function.support v) ⊆ d) (p : V F₃) : (Ax.col (h.chart Z)) (B *ᵥ p) ∈ ((Ax.col (h.chart Y)).range) := by
  obtain ⟨X,hx,hx',hd⟩ := h.first.word
  have ha := h.second.apart_z h.part.tv hz' he hf
  have hw := hx
  rw [← ha.basis h.two hz hy] at hx
  obtain ⟨_,hr,_,ht,h₀⟩ := mem_sup.mp hx
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hr
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp ht
  have hr : r ≠ 0 := by
    intro hr
    rw [hr,zero_smul,zero_add] at h₀
    exact (h.third.apart_z h.part.sv.symm hy' hf hd).2 (mem_span_singleton.mpr ⟨t,h₀⟩)
  have heq : r • (Ax.col (h.chart Z)) (B *ᵥ p) + t • (Ax.col (h.chart Y)) (C *ᵥ p) = 0 := by
    apply LinearMap.ext
    intro z
    have hu := action_zero c hv ((h.first.on_chart hw hx' hd).le ⟨z,rfl⟩).2
    rw [← h₀,map_add,map_smul,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.smul_apply,map_add,map_smul,map_smul,
      hh _ ((h.second.on_chart hz hz' he).le ⟨z,rfl⟩),
      hh' _ ((h.third.on_chart hy hy' hf).le ⟨z,rfl⟩)] at hu
    change r • ((h.chart Z) z *ᵥ B *ᵥ p) + t • ((h.chart Y) z *ᵥ C *ᵥ p) = 0
    rw [mulVec_mulVec,mulVec_mulVec,← smul_mulVec,← smul_mulVec,← add_mulVec,hu,zero_mulVec]
  have hx₀ : r • (Ax.col (h.chart Z)) (B *ᵥ p) ∈ ((Ax.col (h.chart Y)).range) := by
    rw [eq_neg_of_add_eq_zero_left heq]
    exact neg_mem (smul_mem _ _ ⟨_,rfl⟩)
  exact (smul_mem_iff _ hr).mp hx₀

end

theorem col_inter (hz : Z ∈ T) (hz' : Z ≠ 0) (he : e = ((u \ seen (maskList c s) Z)))
    (hy : Y ∈ T) (hy' : Y ≠ 0) (hf : f = u \ seen (maskList c s) Y) :
    ((leftDirs (perp (hull b (u \ d))))).map (Ax.col (h.chart Z)) ≤ ((Ax.col (h.chart Z)).range) ⊓ ((Ax.col (h.chart Y)).range) := by
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨B,hB,hb⟩ := h.first.big_input h.first.five
  have hh' : cPart B = ((leftDirs (perp (hull b (u \ d))))) := by
    refine eq_of_le_of_finrank_le (cPart_le.mpr ((left_min.mp le_rfl) hB)) ?_
    rw [h.first.line_left,cPart_dim];exact rank_nonzero hb
  obtain ⟨q,hq⟩ := hh'.ge hp
  refine ⟨⟨p,rfl⟩,?_⟩
  rw [← hq]
  exact h.cross (B := B) (C := B) hz hz' he hy hy' hf
    (fun X hX => (actual h.toAtFrame B X hX.1).symm)
    (fun X hX => (actual h.toAtFrame B X hX.1).symm)
    (supported (actual_local h.toAtAxis hB)) q

theorem col_shared (hz : Z ∈ T) (hz' : Z ≠ 0) (he : e = ((u \ seen (maskList c s) Z)))
    (hy : Y ∈ T) (hy' : Y ≠ 0) (hf : f = u \ seen (maskList c s) Y) :
    ((Ax.col (h.chart Z)).range) = ((Ax.col (h.chart Y)).range) := by
  by_contra hn
  have hlt : ((Ax.col (h.chart Z)).range) ⊓ ((Ax.col (h.chart Y)).range) < ((Ax.col (h.chart Z)).range) := lt_of_le_not_ge inf_le_left (fun hl =>
    hn (eq_of_le_of_finrank_le (hl.trans inf_le_right)
      (by rw [h.second.col_dim hz hz' he,h.third.col_dim hy hy' hf])))
  have heq : ((leftDirs (perp (hull b (u \ d))))).map (Ax.col (h.chart Z)) = ((Ax.col (h.chart Z)).range) ⊓ ((Ax.col (h.chart Y)).range) := by
    refine eq_of_le_of_finrank_le (h.col_inter hz hz' he hy hy' hf) ?_
    have hh := finrank_lt_finrank_of_lt hlt
    rw [h.second.col_dim hz hz' he] at hh
    have hu : ((leftDirs (perp (hull b (u \ d))))).map (Ax.col (h.chart Z)) ≠ ⊥ := by
      intro hq
      have hl : leftDirs (perp (hull b (u \ d))) ≤ (col (h.chart Z)).ker := by
        intro p hp
        have ht := hq.le (show col (h.chart Z) p ∈ (leftDirs (perp (hull b (u \ d)))).map (col (h.chart Z)) from ⟨p,hp,rfl⟩)
        exact ht
      rw [h.second.col_ker hz hz' he] at hl
      exact h.first.different h.second h.part.st
        (eq_of_le_of_finrank_le hl (by rw [h.first.line_left,h.second.line_left]))
    have := mt Submodule.finrank_eq_zero.mp hu
    omega
  obtain ⟨v,hv,hn'⟩ := h.first.obstruction h.first.five h.first.three.le
  have hw := dep_mono _ _ _ _ h.first.out hv
  obtain ⟨B,hB⟩ := h.second.correct hw
  obtain ⟨C,hC⟩ := h.third.correct hw
  have hu : B ∈ byCols (((leftDirs (perp (hull b (u \ d))))) ⊔ ((leftDirs (perp (hull b (u \ e)))))) := by
    refine mem_cols.mpr fun j => ?_
    have hr := h.cross hz hz' he hy hy' hf hB hC (supported hv) (Pi.single j 1)
    rw [mulVec_single_one] at hr
    obtain ⟨p,hp,hp'⟩ := heq.ge (show (Ax.col (h.chart Z)) (Bᵀ j) ∈ ((Ax.col (h.chart Z)).range) ⊓ ((Ax.col (h.chart Y)).range) from ⟨⟨_,rfl⟩,hr⟩)
    have hk : Bᵀ j - p ∈ ((Ax.col (h.chart Z)).ker) := LinearMap.mem_ker.mpr (by rw [map_sub,hp',sub_self])
    rw [h.second.col_ker hz hz' he] at hk
    exact mem_sup.mpr ⟨_,hp,_,hk,by abel⟩
  obtain ⟨U,hu,V,hv',rfl⟩ := mem_sup.mp (split_cols hu)
  apply hn' U
  intro X hx
  rw [← h.whole] at hx
  obtain ⟨A,hA,B,hB',rfl⟩ := mem_sup.mp hx
  change _ = action a c v _
  rw [map_add,action_zero c (supported hv) hA.2,hB _ hB',add_mul,mul_add,
    Panel.rows_zero (h.first.kills hA).2 (show U ∈ byCols (normal (normal ((leftDirs (perp (hull b (u \ d))))))) by rwa [normal_normal]),
    Panel.rows_zero (h.second.kills hB').2 (show V ∈ byCols (normal (normal ((leftDirs (perp (hull b (u \ e))))))) by rwa [normal_normal]),
    add_zero]

section

variable {R S : (Ax.parameters a c P T s) →ₗ[F₃] V F₃}

theorem mixed (hz : Z ∈ T) (hz' : Z ≠ 0) (he : e = ((u \ seen (maskList c s) Z)))
    (hy : Y ∈ T) (hy' : Y ≠ 0) (hf : f = u \ seen (maskList c s) Y)
    (L : Lines F₃) (hL : finrank F₃ L = 1) (N : Submodule F₃ (Ax.parameters a c P T s))
    (hn : ∀ F ∈ ((Ax.col (h.chart Z)).range), ∀ v ∈ N, F v ∈ L) : finrank F₃ N ≤ 1 := by
  have hh {X : M F₃} (hx : ((Ax.col (h.chart X)).range) = ((Ax.col (h.chart Z)).range)) : N.map ((h.chart X)) ≤ byCols L := by
    rintro _ ⟨v,hv,rfl⟩
    refine mem_cols.mpr fun j => ?_
    have ht := hn _ (hx.le ⟨Pi.single j 1,rfl⟩) v hv
    rwa [Ax.col_apply,mulVec_single_one] at ht
  have heq : N.map (h.chart Z) ⊓ N.map (h.chart Y) = ⊥ := by
    apply eq_bot_iff.mpr
    rw [← h.turn.transverse,← h.second.on_chart hz hz' he,← h.third.on_chart hy hy' hf]
    exact inf_le_inf (by rintro _ ⟨v,_,rfl⟩;exact ⟨v,rfl⟩) (by rintro _ ⟨v,_,rfl⟩;exact ⟨v,rfl⟩)
  have hc := finrank_mono (sup_le (hh (X := Z) rfl) (hh (h.col_shared hz hz' he hy hy' hf).symm))
  rw [cols_dim,hL] at hc
  have hd := finrank_sup_add_finrank_inf_eq (N.map (h.chart Z)) (N.map (h.chart Y))
  rw [heq,finrank_bot,dim_inj _ _ (h.chart_inj hz hz'),dim_inj _ _ (h.chart_inj hy hy')] at hd
  omega

theorem col_top (hz : Z ∈ T) (hr : R ∈ ((Ax.col (h.chart Z)).range)) : R.range ≤ P := by
  obtain ⟨p,rfl⟩ := hr
  rintro _ ⟨v,rfl⟩
  exact column_value (h.chart_read hz v).1 p

end

variable {R : (Ax.parameters a c P T s) →ₗ[F₃] V F₃}

theorem big_col (hz : Z ∈ T) (hz' : Z ≠ 0) (he : e = ((u \ seen (maskList c s) Z)))
    (hr : R ∈ ((Ax.col (h.chart Z)).range)) (hn : R ≠ 0) : R.range = P := by
  obtain ⟨Y,hy,hy',hf⟩ := h.third.word
  have hd := h.second.col_dim hz hz' he
  obtain ⟨S,hs,hrs⟩ := pair_inside hd.ge hr hn
  by_contra ht
  have hl : finrank F₃ R.range = 1 := by
    have hh := finrank_lt_finrank_of_lt (lt_of_le_of_ne (h.col_top hz hr) ht)
    rw [h.plane] at hh
    have he : finrank F₃ R.range ≠ 0 := by
      intro hq
      exact hn (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hq))
    omega
  let N := R.range.comap S
  have hu : finrank F₃ N ≤ 1 := by
    refine h.mixed hz hz' he hy hy' hf _ hl N ?_
    intro F hF v hv
    rw [← hrs.basis hd hr hs] at hF
    obtain ⟨_,hx,_,hy,rfl⟩ := mem_sup.mp hF
    obtain ⟨x,rfl⟩ := mem_span_singleton.mp hx
    obtain ⟨y,rfl⟩ := mem_span_singleton.mp hy
    exact add_mem (smul_mem R.range x (show R v ∈ R.range from ⟨v,rfl⟩)) (smul_mem _ y (show S v ∈ R.range from hv))
  have hk : S.ker ≤ N := fun v hv =>
    mem_comap.mpr ((LinearMap.mem_ker.mp hv).symm ▸ zero_mem R.range)
  have hc := dim_map S N
  rw [inf_eq_right.mpr hk,show N.map S = S.range ⊓ R.range from map_comap_eq _ _] at hc
  have hs' := S.finrank_range_add_finrank_ker
  rw [h.first.dim_j] at hs'
  have hv := finrank_mono (sup_le (h.col_top hz hs) (h.col_top hz hr))
  rw [h.plane] at hv
  have := finrank_sup_add_finrank_inf_eq S.range R.range
  omega

end AxLow

structure AxSite (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (d e f g : Set I) (Z : M F₃) (t : Set I) : Prop
    extends AxLow a b c Z₀ i P s u T d e f g where
  mem : Z ∈ T
  nz : Z ≠ 0
  side : e = ((u \ seen (maskList c s) Z))
  out_t : t ⊆ s
  spans : (((omitOn a (byCols P) e) ⊔ (omitOn a (byCols P) t) : Family F₃)) = byCols P
  hits : t ⊆ seen c Z
  dim : readWidth a (byCols P) t + finrank F₃ (Ax.dep a c P T t) = t.ncard

theorem AxLow.site (h : AxLow a b c Z₀ i P s u T d e f g)
    (hw : AtGroup a b c Z₀ i P s u T D) (hed : Disjoint e D) (hs : t ⊆ D) :
    ∃ Z, AxSite a b c Z₀ i P s u T d e f g Z t := by
  obtain ⟨Z,hz,hn,he⟩ := h.second.word
  obtain ⟨Y,hy,hy',hd⟩ := hw.word
  have ha := h.second.apart_z hed hn he hd
  have ht := hs.trans hw.out
  refine ⟨Z,h,hz,hn,he,ht,?_,?_,Ax.local_dim hw hs⟩
  · refine le_antisymm (sup_le inf_le_left inf_le_left) ?_
    have hl : (h.chart Y).range ≤ (((omitOn a (byCols P) t))) := by
      rintro _ ⟨v,rfl⟩
      refine ⟨(h.chart_read hy v).1,mem_perp_hull.mpr fun j hj => ?_⟩
      exact not_not.mp fun hk => (hd.le (hs hj)).2 ((mask_seen c s Y).ge
        ⟨ht hj,((h.chart_seen hy v).le hk).2⟩)
    refine (h.independent hz hy ha).ge.trans ?_
    exact sup_le_sup (h.second.on_chart hz hn he).le hl
  intro j hj
  apply by_contra
  intro hh
  exact Set.disjoint_right.mp hed (hs hj)
    (he.ge ⟨hw.small (hs hj),fun hk => hh ((mask_seen c s Z).le hk).2⟩)

namespace AxSite

open Ax

variable (h : AxSite a b c Z₀ i P s u T d e f g Z t)
variable {v w : I → F₃} {ν μ : (Ax.parameters a c P T s)} {R : (Ax.parameters a c P T s) →ₗ[F₃] V F₃}
include h

theorem land (hv : v ∈ (Ax.dep a c P T t)) (p : V F₃) : ((Ax.col ((Ax.action a c v).comp (h.chart Z)))) p ∈ ((Ax.col (h.chart Z)).range) := by
  obtain ⟨B,hB⟩ := h.second.correct (dep_mono _ _ _ _ h.out_t hv)
  refine ⟨B *ᵥ p,LinearMap.ext fun ν => ?_⟩
  rw [Ax.col_apply,Ax.col_apply,LinearMap.comp_apply,mulVec_mulVec,
    hB _ ((h.second.on_chart h.mem h.nz h.side).le ⟨ν,rfl⟩)]

theorem full_col (hr : R ∈ ((Ax.col (h.chart Z)).range)) (hn : R ≠ 0) : R.range = P :=
  h.big_col h.mem h.nz h.side hr hn

theorem col_two : finrank F₃ ((Ax.col (h.chart Z)).range) = 2 := h.second.col_dim h.mem h.nz h.side

theorem live (hv : v ∈ (Ax.dep a c P T t)) (hn : v ≠ 0) : ∃ p, ((Ax.col ((Ax.action a c v).comp (h.chart Z)))) p ≠ 0 := by
  by_contra! hh
  have he : Physical a c P v 0 := by
    intro X hx
    change X * 0 = action a c v X
    rw [← h.spans] at hx
    obtain ⟨A,hA,B,hB,rfl⟩ := mem_sup.mp hx
    rw [Matrix.mul_zero,map_add,action_zero c (supported hv) hB.2,add_zero]
    obtain ⟨ν,rfl⟩ := (h.second.on_chart h.mem h.nz h.side).ge hA
    symm
    ext j k
    have ht := DFunLike.congr_fun (hh (Pi.single k 1)) ν
    rw [Ax.col_apply,LinearMap.comp_apply,mulVec_single_one] at ht
    exact congrFun ht j
  have := h.physical_eq he ((supported hv).trans h.out_t)
  rw [map_zero] at this
  exact hn this

theorem at_two (hv : v ∈ (Ax.dep a c P T t)) (hn : v ≠ 0) : 2 ≤ readWidth a (byCols P) t := by
  obtain ⟨p,hp⟩ := h.live hv hn
  have hr : (((Ax.col ((Ax.action a c v).comp (h.chart Z)))) p).range = P := h.full_col (h.land hv p) hp
  let l := (evalColumn p).comp (action a c v)
  have he : P ≤ (byCols P).map l := by
    refine hr.ge.trans ?_
    rintro _ ⟨ν,rfl⟩
    exact ⟨_,(h.chart_read h.mem ν).1,rfl⟩
  have hk : (((omitOn a (byCols P) t))) ≤ byCols P ⊓ l.ker := by
    intro X hx
    exact ⟨hx.1,LinearMap.mem_ker.mpr (by
      unfold l;rw [LinearMap.comp_apply,action_zero c (supported hv) hx.2,map_zero])⟩
  have := finrank_mono he;have := finrank_mono hk
  have := h.plane;have := dim_map l (byCols P);have := read_sum a (byCols P) t
  unfold omitOn at *;omega

theorem detect (hr : R ∈ ((Ax.col (h.chart Z)).range)) (hn : R ≠ 0) (hν : ν ≠ 0) (hz : R ν = 0)
    {F : (Ax.parameters a c P T s) →ₗ[F₃] V F₃} (hf : F ∈ ((Ax.col (h.chart Z)).range)) (he : F ν = 0) : F ∈ F₃ ∙ R := by
  by_contra ht
  have hh : Apart F₃ R F := ⟨hn,ht⟩
  have ha (p : V F₃) : (h.chart Z) ν *ᵥ p = 0 := by
    have hu : (Ax.col (h.chart Z)) p ∈ ((Ax.col (h.chart Z)).range) := ⟨p,rfl⟩
    rw [← hh.basis h.col_two hr hf] at hu
    obtain ⟨_,ha,_,hb,he'⟩ := mem_sup.mp hu
    obtain ⟨a,rfl⟩ := mem_span_singleton.mp ha
    obtain ⟨b,rfl⟩ := mem_span_singleton.mp hb
    rw [← Ax.col_apply,← he',LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
      hz,he,smul_zero,smul_zero,add_zero]
  have hx : (h.chart Z) ν = 0 := by
    ext j k
    simpa using congrFun (ha (Pi.single k 1)) j
  exact hν (h.chart_inj h.mem h.nz (hx.trans (map_zero _).symm))

theorem pencil_col (hs : readWidth a (byCols P) t ≤ 2) (hv : v ∈ (Ax.dep a c P T t)) (hn : v ≠ 0) :
    ∃ R ∈ ((Ax.col (h.chart Z)).range), R ≠ 0 ∧ ∀ w ∈ (Ax.dep a c P T t), ∀ p : V F₃, Ax.col ((action a c w).comp (h.chart Z)) p ∈ F₃ ∙ R := by
  have hd := read_sum a ((omitOn a (byCols P) e)) t
  rw [h.second.half] at hd
  have he := read_subspace a t (show ((omitOn a (byCols P) e)) ≤ byCols P from inf_le_left)
  obtain ⟨X,hx,hx'⟩ := nonzero_of_dim (A := ((omitOn a (byCols P) e)) ⊓ perp (hull a t)) (by omega)
  obtain ⟨ν,rfl⟩ := (h.second.on_chart h.mem h.nz h.side).ge hx.1
  have hν : ν ≠ 0 := by intro hh;rw [hh,map_zero] at hx';exact hx' rfl
  have hu (w) (hw : w ∈ (Ax.dep a c P T t)) (p : V F₃) : Ax.col ((action a c w).comp (h.chart Z)) p ν = 0 := by
    rw [Ax.col_apply,LinearMap.comp_apply,action_zero c (supported hw) hx.2,zero_mulVec]
  obtain ⟨p,hp⟩ := h.live hv hn
  exact ⟨_,h.land hv p,hp,fun w hw q =>
    h.detect (h.land hv p) hp hν (hu _ hv p) (h.land hw q) (hu _ hw q)⟩

end AxSite

namespace Ax

def response (a c : I → M F₃) (X : M F₃) : (I → F₃) →ₗ[F₃] M F₃ where
  toFun v := action a c v X
  map_add' v w := by rw [action_add];rfl
  map_smul' r v := by rw [action_smul];rfl

theorem response_mem {v : I → F₃} (ht : (Function.support v) ⊆ t) (a c : I → M F₃) (X : M F₃) :
    response a c X v ∈ hull c t := by
  apply Submodule.sum_mem
  intro k _
  by_cases hk : v k = 0
  · simp [hk]
  exact smul_mem _ _ (mem_hull c (ht hk))

end Ax

namespace AxSite

open Ax

variable (h : AxSite a b c Z₀ i P s u T d e f g Z t)
variable {v w : I → F₃} {ν μ : (Ax.parameters a c P T s)} {R : (Ax.parameters a c P T s) →ₗ[F₃] V F₃}
include h

theorem rank_at
    (hu : ∀ v ∈ (Ax.dep a c P T t), ∀ p : V F₃, ((Ax.col ((Ax.action a c v).comp (h.chart Z)))) p ∈ F₃ ∙ R) (hn : R ν ≠ 0) :
    (Ax.dep a c P T t).map (response a c ((h.chart Z) ν)) ≤ byCols (F₃ ∙ R ν) ⊓ hull c t ∧
    finrank F₃ ((Ax.dep a c P T t).map (response a c ((h.chart Z) ν))) = finrank F₃ (Ax.dep a c P T t) := by
  let f := response a c ((h.chart Z) ν)
  have he (v) (hv : v ∈ (Ax.dep a c P T t)) (p : V F₃) : f v *ᵥ p ∈ F₃ ∙ R ν := by
    obtain ⟨r,hr⟩ := mem_span_singleton.mp (hu v hv p)
    exact mem_span_singleton.mpr ⟨r,DFunLike.congr_fun hr ν⟩
  constructor
  · rintro _ ⟨v,hv,rfl⟩
    refine ⟨mem_cols.mpr fun j => ?_,response_mem (supported hv) _ _ _⟩
    have hm := he v hv (Pi.single j 1);rw [mulVec_single_one] at hm;exact hm
  have hh : (Ax.dep a c P T t) ⊓ f.ker = ⊥ := by
    refine eq_bot_iff.mpr fun v hv => show v = 0 from by_contra fun hn' => ?_
    obtain ⟨p,hp⟩ := h.live hv.1 hn'
    obtain ⟨r,hr'⟩ := mem_span_singleton.mp (hu v hv.1 p)
    have hc : r • R ν = 0 := by
      have hh := DFunLike.congr_fun hr' ν
      change r • R ν = f v *ᵥ p at hh
      rw [LinearMap.mem_ker.mp hv.2,zero_mulVec] at hh
      exact hh
    rw [(smul_eq_zero.mp hc).resolve_right hn,zero_smul] at hr'
    exact hp hr'.symm
  have := dim_map f (Ax.dep a c P T t)
  rwa [hh,finrank_bot,add_zero] at this

theorem all_small (hs : readWidth a (byCols P) t ≤ 2) : t.ncard ≤ 3 := by
  by_contra! hbig
  obtain ⟨v,hv,hv'⟩ := nonzero_of_dim (A := (Ax.dep a c P T t)) (by have := h.dim;omega)
  obtain ⟨R,hr,hr',hu⟩ := h.pencil_col hs hv hv'
  obtain ⟨p,hp,q,hq,hpq⟩ := some_pair h.plane.ge
  obtain ⟨ν,rfl⟩ := (h.full_col hr hr').ge hp
  obtain ⟨μ,rfl⟩ := (h.full_col hr hr').ge hq
  let A := (Ax.dep a c P T t).map (response a c ((h.chart Z) ν))
  let B := (Ax.dep a c P T t).map (response a c ((h.chart Z) μ))
  obtain ⟨ha,ha'⟩ := h.rank_at hu hpq.1
  obtain ⟨hb,hb'⟩ := h.rank_at hu hpq.ne
  have ha₀ : A ≤ byCols P := (ha.trans inf_le_left).trans
    (cols_sub ((span_singleton_le_iff_mem _ _).mpr hp))
  have hb₀ : B ≤ byCols P := (hb.trans inf_le_left).trans
    (cols_sub ((span_singleton_le_iff_mem _ _).mpr hq))
  have hd : Disjoint A B := (AtPort.line_disjoint (finrank_span_singleton hpq.1)
    (finrank_span_singleton hpq.ne) (fun he => hpq.2 (he.ge (mem_span_singleton_self _)))).mono
    (ha.trans inf_le_left) (hb.trans inf_le_left)
  have he := finrank_sup_add_finrank_inf_eq A B
  rw [hd.eq_bot,finrank_bot,add_zero,ha',hb'] at he
  obtain ⟨j,hj⟩ := Set.nonempty_of_ncard_ne_zero (show t.ncard ≠ 0 by omega)
  have hc : c j ∉ A ⊔ B := fun hh =>
    h.hits hj (mem_perp'.mp (h.annihilator h.mem) _ ((sup_le ha₀ hb₀) hh))
  have hw := finrank_mono (sup_le (sup_le (ha.trans inf_le_right) (hb.trans inf_le_right))
    ((span_singleton_le_iff_mem _ _).mpr (mem_hull c hj)))
  rw [dim_extend hc] at hw
  have := width_le c t;have := h.dim;unfold width at *;omega

theorem small_two (hs : t.ncard ≤ 2) : readWidth a (byCols P) t = t.ncard := by
  refine le_antisymm (read_le _ _ _) ?_
  by_contra! hsmall
  obtain ⟨v,hv,hv'⟩ := nonzero_of_dim (A := (Ax.dep a c P T t)) (by have := h.dim;omega)
  have := h.at_two hv hv';omega

end AxSite

namespace AxLow

variable (h : AxLow a b c Z₀ i P s u T d e f g)
include h

open Ax

section

variable {v : I → F₃}

theorem distinct (ht : t ⊆ d) (hs : t.ncard ≤ 2) : readWidth a (byCols P) t = t.ncard := by
  obtain ⟨_,h'⟩ := h.site h.first.toAtGroup h.part.st.symm ht
  exact h'.small_two hs

theorem any_four (ht : t ⊆ d) (hs : 4 ≤ t.ncard) : readWidth a (byCols P) t = 3 := by
  obtain ⟨_,h'⟩ := h.site h.first.toAtGroup h.part.st.symm ht
  refine le_antisymm ((read_mono a _ ht).trans h.first.three.le) ?_
  by_contra! hh
  have := h'.all_small (by omega);omega

theorem last_three : readWidth a (byCols P) g = 3 := by
  obtain ⟨_,h'⟩ := h.site h.last h.part.tw (Set.Subset.refl _)
  have := h.last.a_group;have := h.first.low_k
  have := h.last_four
  by_contra hn
  have := h'.all_small (by omega);omega

theorem local_three (hv : v ∈ (Ax.dep a c P T d)) (hn : v ≠ 0) : 3 ≤ (Function.support v).ncard := by
  have ht := supported hv
  have hu : v ∈ (Ax.dep a c P T (Function.support v)) := mem_dep.mpr ⟨Set.Subset.refl _,(mem_dep.mp hv).2⟩
  have he := local_dim h.first.toAtGroup ht
  by_contra! hh
  rw [h.distinct ht (by omega)] at he
  have hx := Submodule.finrank_eq_zero.mp (show finrank F₃ (Ax.dep a c P T (Function.support v)) = 0 by omega)
  rw [hx] at hu
  exact hn hu

end

section

variable {v w : I → F₃}

theorem can_read (hj : j ∈ d) : ∃ v ∈ (Ax.dep a c P T d), v j ≠ 0 := by
  by_contra! hh
  have ht : (Ax.dep a c P T d) ≤ dep a c P T (d \ {j}) := by
    intro w hw
    refine mem_dep.mpr ⟨fun k hk => ⟨supported hw hk,?_⟩,(mem_dep.mp hw).2⟩
    rintro rfl
    exact hk (hh _ hw)
  have he := local_dim h.first.toAtGroup (show d \ {j} ⊆ d from Set.sdiff_subset)
  have := delete_size hj;have := h.first.five
  rw [h.any_four Set.sdiff_subset (by omega)] at he
  have := finrank_mono ht;have := h.first.local_two;omega

theorem covers (hv : v ∈ (Ax.dep a c P T d)) (hw : w ∈ (Ax.dep a c P T d)) (ha : Apart F₃ v w) (hj : j ∈ d) :
    v j ≠ 0 ∨ w j ≠ 0 := by
  obtain ⟨x,hx,hx'⟩ := h.can_read hj
  rw [← ha.basis h.first.local_two hv hw] at hx
  obtain ⟨_,hr,_,ht,rfl⟩ := mem_sup.mp hx
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hr
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp ht
  by_contra! hh
  exact hx' (by simp [hh.1,hh.2])

theorem long_word (hv : v ∈ (Ax.dep a c P T d)) (hw : w ∈ (Ax.dep a c P T d)) (ha : Apart F₃ v w) :
    4 ≤ (Function.support v).ncard ∨ 4 ≤ (Function.support (v+w)).ncard ∨ 4 ≤ (Function.support (v-w)).ncard := by
  let S := d \ (Function.support v)
  let L := d \ Function.support (v+w)
  let N := d \ Function.support (v-w)
  have hs : Disjoint S L ∧ Disjoint S N ∧ Disjoint L N := by
    have hc : ∀ a b : F₃, a ≠ 0 ∨ b ≠ 0 →
        (¬a ≠ 0 → ¬a+b ≠ 0 → False) ∧ (¬a ≠ 0 → ¬a-b ≠ 0 → False) ∧
        (¬a+b ≠ 0 → ¬a-b ≠ 0 → False) := by decide
    refine ⟨Set.disjoint_left.mpr fun j h₁ h₂ =>
      (hc _ _ (h.covers hv hw ha h₁.1)).1 h₁.2 h₂.2,
      Set.disjoint_left.mpr fun j h₁ h₂ =>
      (hc _ _ (h.covers hv hw ha h₁.1)).2.1 h₁.2 h₂.2,
      Set.disjoint_left.mpr fun j h₁ h₂ =>
      (hc _ _ (h.covers hv hw ha h₁.1)).2.2 h₁.2 h₂.2⟩
  have hh := Set.ncard_mono (show S ∪ L ∪ N ⊆ d by
    exact Set.union_subset (Set.union_subset Set.sdiff_subset Set.sdiff_subset) Set.sdiff_subset)
  rw [Set.ncard_union_eq (hs.2.1.union_left hs.2.2),Set.ncard_union_eq hs.1] at hh
  have := Set.ncard_sdiff_add_ncard_of_subset (supported hv)
  have := Set.ncard_sdiff_add_ncard_of_subset (supported (add_mem hv hw))
  have := Set.ncard_sdiff_add_ncard_of_subset (supported (sub_mem hv hw))
  have := h.first.five
  unfold S L N at hh;omega

end

theorem extra : ∃ v ∈ (Ax.dep a c P T d), v ∉ (input b s).range ∧ 4 ≤ (Function.support v).ncard := by
  obtain ⟨B,hB,hb⟩ := h.first.big_input h.first.five
  let w := input b s B
  have hw : w ∈ (Ax.dep a c P T d) := actual_local h.toAtAxis hB
  have h₀ : w ∈ (input b s).range := ⟨B,rfl⟩
  have hw' : w ≠ 0 := by
    intro he
    have hh := actual h.toAtFrame B
    change Physical a c P w B at hh
    rw [he] at hh
    exact hb (no_kernel h.plane (by rw [h.six];decide) le_rfl (fun X hX => by
      rw [hh X hX];simp))
  obtain ⟨v,hv,hv'⟩ := h.first.obstruction h.first.five h.first.three.le
  have hn : v ∉ (input b s).range := by
    rintro ⟨A,rfl⟩;exact hv' _ (actual h.toAtFrame A)
  have ha : Apart F₃ w v := ⟨hw',fun hh => hn (((span_singleton_le_iff_mem _ _).mpr h₀) hh)⟩
  rcases h.long_word hv hw ha.symm with hh|hh|hh
  · exact ⟨v,hv,hn,hh⟩
  · exact ⟨v+w,add_mem hv hw,fun he => hn (by simpa using sub_mem he h₀),hh⟩
  exact ⟨v-w,sub_mem hv hw,fun he => hn (by simpa using add_mem he h₀),hh⟩

end AxLow

namespace Ax

variable {v w : I → F₃}

def Answers (a c : I → M F₃) (P : Lines F₃) (v : I → F₃) (q p : V F₃) : Prop :=
  ∀ X ∈ byCols P, ((Ax.action a c v)) X *ᵥ q = X *ᵥ p

def images (a c : I → M F₃) (P : Lines F₃) (v : I → F₃) : Lines F₃ where
  carrier := {q | ∃ p, Answers a c P v q p}
  zero_mem' := ⟨0,fun _ _ => by simp⟩
  add_mem' := by
    rintro q r ⟨p,hp⟩ ⟨t,ht⟩
    exact ⟨p+t,fun X hX => by rw [mulVec_add,mulVec_add,hp X hX,ht X hX]⟩
  smul_mem' := by
    rintro r q ⟨p,hp⟩
    exact ⟨r • p,fun X hX => by rw [mulVec_smul,mulVec_smul,hp X hX]⟩

def good (a c : I → M F₃) (P : Lines F₃) (T : Family F₃) (s : Set I) : Lines F₃ :=
  ⨅ v ∈ (Ax.dep a c P T s), images a c P v

theorem mem_good : q ∈ (Ax.good a c P T s) ↔ ∀ v ∈ (Ax.dep a c P T s), ∃ p, Answers a c P v q p := by
  simp only [good,Submodule.mem_iInf];rfl

theorem of_top (hv : (Ax.images a c P v) = ⊤) : ∃ B, Physical a c P v B := by
  have hh (j : Axis) : ∃ p, Answers a c P v (Pi.single j 1) p :=
    show Pi.single j (1 : F₃) ∈ (Ax.images a c P v) by rw [hv];exact mem_top
  choose p hp using hh
  let B : M F₃ := of (fun i j => p j i)
  refine ⟨B,fun X hx => ?_⟩
  change X * B = ((Ax.action a c v)) X
  ext j k
  have he := hp k X hx
  rw [mulVec_single_one] at he
  exact (congrFun he j).symm

def silent (a c : I → M F₃) (P : Lines F₃) (q : V F₃) : Space F₃ I where
  carrier := {v | ∀ X ∈ byCols P, action a c v X *ᵥ q = 0}
  zero_mem' := fun X _ => by simp [action]
  add_mem' := fun {v w} hv hw X hx => by
    rw [action_add,LinearMap.add_apply,add_mulVec,hv X hx,hw X hx,add_zero]
  smul_mem' := fun r v hv X hx => by
    rw [action_smul,LinearMap.smul_apply,smul_mulVec,hv X hx,smul_zero]

end Ax

namespace AxLow

variable (h : AxLow a b c Z₀ i P s u T d e f g)
include h

open Ax

variable {v : I → F₃}

theorem narrow_good : finrank F₃ (Ax.good a c P T s) ≤ 2 := by
  obtain ⟨v,hv,hn,_⟩ := h.extra
  have hh : (Ax.good a c P T s) ≤ images a c P v := fun _ hq =>
    mem_good.mp hq v (dep_mono a c P T h.first.out hv)
  have he : (Ax.good a c P T s) ≠ ⊤ := by
    intro ht
    obtain ⟨B,hB⟩ := of_top (top_unique (ht.ge.trans hh))
    exact hn (h.physical_mem hB ((supported hv).trans h.first.out))
  have := finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr he)
  rw [finrank_top,dimV] at this;omega

theorem good_of_silent (hv : v ∈ (Ax.dep a c P T s)) (hn : v ∉ (input b s).range)
    (hh : v ∈ (Ax.silent a c P q)) : q ∈ (Ax.good a c P T s) := by
  refine mem_good.mpr fun w hw => ?_
  obtain ⟨B,r,rfl⟩ := h.span_of_extra hv hn hw
  refine ⟨B *ᵥ q,fun X hx => ?_⟩
  rw [action_add,action_smul,LinearMap.add_apply,LinearMap.smul_apply,add_mulVec,smul_mulVec,
    hh X hx,smul_zero,add_zero,mulVec_mulVec,
    show action a c (input b s B) X = X * B from (actual h.toAtFrame B X hx).symm]

theorem found : ∃ q ∈ (Ax.good a c P T s), q ≠ 0 ∧ ∃ v ∈ ((Ax.dep a c P T d ⊓ Ax.silent a c P q : Space F₃ I)), 4 ≤ (Function.support v).ncard := by
  obtain ⟨v,hv,hn,hs⟩ := h.extra
  obtain ⟨Z,hz,hn',he⟩ := h.second.word
  obtain ⟨B,hB⟩ := h.second.correct (dep_mono a c P T h.first.out hv)
  have hl : ((Ax.col ((Ax.action a c v).comp (h.chart Z)))).range ≤ ((Ax.col (h.chart Z)).range) := by
    rintro _ ⟨p,rfl⟩
    refine ⟨B *ᵥ p,LinearMap.ext fun ν => ?_⟩
    rw [Ax.col_apply,Ax.col_apply,LinearMap.comp_apply,mulVec_mulVec,
      hB _ ((h.second.on_chart hz hn' he).le ⟨ν,rfl⟩)]
  obtain ⟨q,hq,hq'⟩ := nonzero_of_dim (A := ((Ax.col ((Ax.action a c v).comp (h.chart Z)))).ker) (by
    have := ((Ax.col ((Ax.action a c v).comp (h.chart Z)))).finrank_range_add_finrank_ker
    rw [dimV] at this
    have := finrank_mono hl;have := h.second.col_dim hz hn' he;omega)
  have hh : v ∈ (Ax.silent a c P q) := by
    intro X hx
    rw [← h.whole] at hx
    obtain ⟨A,hA,U,hU,rfl⟩ := mem_sup.mp hx
    obtain ⟨ν,rfl⟩ := (h.second.on_chart hz hn' he).ge hU
    rw [map_add,action_zero c (supported hv) hA.2,zero_add]
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp hq) ν
  exact ⟨q,h.good_of_silent (dep_mono a c P T h.first.out hv) hn hh,hq',v,⟨hv,hh⟩,hs⟩

end AxLow

namespace AxFive

variable (h : AxFive a b c Z₀ i P s u T d)
include h

open Ax

variable {v : I → F₃}

theorem answers (hq : q ∈ (Ax.good a c P T s)) (hv : v ∈ (Ax.dep a c P T d)) : ∃ p ∈ ((leftDirs (perp (hull b (u \ d))))), Answers a c P v q p := by
  obtain ⟨p,hp⟩ := mem_good.mp hq _ (dep_mono a c P T h.out hv)
  obtain ⟨Z,hz,hn,he⟩ := h.word
  refine ⟨p,?_,hp⟩
  rw [← h.col_ker hz hn he]
  refine LinearMap.mem_ker.mpr (LinearMap.ext fun ν => ?_)
  have hh := (h.on_chart hz hn he).le (show (h.chart Z) ν ∈ (h.chart Z).range from ⟨ν,rfl⟩)
  rw [Ax.col_apply,← hp _ hh.1,action_zero c (supported hv) hh.2,zero_mulVec];rfl

theorem some_silent (hq : q ∈ (Ax.good a c P T s)) : ∃ v ∈ ((Ax.dep a c P T d ⊓ Ax.silent a c P q : Space F₃ I)), v ≠ 0 := by
  obtain ⟨v,hv,w,hw,ha⟩ := some_pair h.local_two.ge
  obtain ⟨p,hp,hp'⟩ := h.answers hq hv
  obtain ⟨r,hr,hr'⟩ := h.answers hq hw
  by_cases hn : p = 0
  · exact ⟨v,⟨hv,fun X hx => by rw [hp' X hx,hn,mulVec_zero]⟩,ha.1⟩
  have he : F₃ ∙ p = ((leftDirs (perp (hull b (u \ d))))) := eq_of_le_of_finrank_le
    ((span_singleton_le_iff_mem _ _).mpr hp) (by rw [finrank_span_singleton hn,h.line_left])
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp (he.ge hr)
  refine ⟨w + (-t) • v,⟨add_mem hw (smul_mem _ _ hv),?_⟩,?_⟩
  · intro X hx
    rw [action_add,action_smul,LinearMap.add_apply,LinearMap.smul_apply,add_mulVec,smul_mulVec,
      hp' X hx,hr' X hx,mulVec_smul,neg_smul,add_neg_cancel]
  intro ht
  rw [neg_smul,← sub_eq_add_neg] at ht
  exact ha.2 (mem_span_singleton.mpr ⟨t,(sub_eq_zero.mp ht).symm⟩)

end AxFive

namespace Ax

variable {v w : I → F₃}

def normalized (c : I → M F₃) (Z : M F₃) (q : V F₃) (j : I) : V F₃ :=
  trace (c j * Z) • (c j *ᵥ q)

theorem scalar_sum (hv : v ∈ (Ax.dep a c P T t)) (hz : Z ∈ T) (hx : X ∈ byCols P) :
    ∑ j, (trace (a j * X) * v j * trace (c j * Z)) = 0 := by
  have hh := (mem_dep.mp hv).2 X hx Z hz
  simpa only [Matrix.sum_mul,trace_sum,smul_mul_assoc,trace_smul,smul_eq_mul] using hh

theorem normalized_sum (hv : v ∈ (Ax.dep a c P T t)) (hz : Z ∈ T) (ht : t ⊆ seen c Z)
    (hx : X ∈ byCols P) (p q : V F₃) :
    ((Ax.action a c v)) X *ᵥ q = ∑ j, (trace (a j * X) * v j * trace (c j * Z)) • ((Ax.normalized c Z q) j - p) := by
  simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,scalar_sum hv hz hx,zero_smul,sub_zero]
  change (∑ j, (trace (a j * X) * v j) • c j) *ᵥ q = _
  rw [Matrix.sum_mulVec]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : v j = 0
  · simp [hj]
  rw [smul_mulVec,normalized,smul_smul,mul_assoc _ (trace (c j * Z)),
    Scalar.square (ht (supported hv hj)),mul_one]

theorem normalized_coord (hv : v ∈ (Ax.dep a c P T t)) (hz : Z ∈ T) (ht : t ⊆ seen c Z)
    (hx : X ∈ byCols P) (q : V F₃) (l : Axis) :
    (((Ax.action a c v)) X *ᵥ q) l = trace (action a c (((fun j ↦ Ax.normalized c Z q j l)) * v) X * Z) := by
  rw [normalized_sum hv hz ht hx 0,Finset.sum_apply]
  simp only [action,LinearMap.coe_mk,AddHom.coe_mk,Matrix.sum_mul,trace_sum,
    smul_mul_assoc,trace_smul,smul_eq_mul,Pi.mul_apply,sub_zero,Pi.smul_apply]
  exact sum_congr rfl fun _ _ => by ring

end Ax

namespace AxFive

variable (h : AxFive a b c Z₀ i P s u T d)
include h

open Ax

variable {v : I → F₃}

theorem one_test (hz : Z ∈ T) (ht : d ⊆ seen c Z) (hv : (Function.support v) ⊆ d)
    (hu : ∀ X ∈ byCols P, trace (((Ax.action a c v)) X * Z) = 0) : v ∈ (Ax.dep a c P T d) := by
  have he : rawWord a c (byCols P) d Z = relations a c (byCols P) T d :=
    eq_of_le_of_finrank_le (raw_sub _ _ _ _ hz)
      (by rw [h.project (Set.Subset.refl _),raw_size a _ ht])
  refine ⟨fun j => v j.val,?_,?_⟩
  · rw [← he]
    apply mem_ann.mpr
    rintro _ ⟨_,⟨X,hx,rfl⟩,rfl⟩
    exact (Ax.dot (a := a) (c := c) hv X Z).trans (hu X hx)
  funext j
  by_cases hj : j ∈ d
  · exact pad_on _ hj
  exact (show pad d (fun i => v i.val) j = 0 from dite_eq_right hj).trans
    (not_not.mp (fun hn => hj (hv hn))).symm

theorem scalar_word (hz : Z ∈ T) (ht : d ⊆ seen c Z) (hv : v ∈ ((Ax.dep a c P T d ⊓ Ax.silent a c P q : Space F₃ I))) (l : Axis) :
    ((fun j ↦ Ax.normalized c Z q j l)) * v ∈ (Ax.dep a c P T d) := by
  refine h.one_test hz ht (fun j hj => supported hv.1 (right_ne_zero_of_mul hj)) ?_
  intro X hx
  rw [← normalized_coord hv.1 hz ht hx q l,hv.2 X hx];rfl

end AxFive

namespace AxLow

variable (h : AxLow a b c Z₀ i P s u T d e f g)
include h

open Ax

section

variable {v w : I → F₃}

theorem smaller (hv : v ∈ (Ax.dep a c P T d)) (hn : v ≠ 0) (hs : (Function.support v) ≠ d)
    (hw : w ∈ (Ax.dep a c P T d)) (ht : (Function.support w) ⊆ (Function.support v)) : w ∈ F₃ ∙ v := by
  by_contra hh
  refine hs (Set.Subset.antisymm (supported hv) fun j hj => ?_)
  exact (h.covers hv hw ⟨hn,hh⟩ hj).elim id (fun hn => ht hn)

theorem constant_on (hz : Z ∈ T) (ht : d ⊆ seen c Z) (hv : v ∈ ((Ax.dep a c P T d ⊓ Ax.silent a c P q : Space F₃ I)))
    (hn : v ≠ 0) (hs : (Function.support v) ≠ d) : ∃ p, ∀ j ∈ (Function.support v), (Ax.normalized c Z q) j = p := by
  have hh (l : Axis) : ((fun j ↦ Ax.normalized c Z q j l)) * v ∈ F₃ ∙ v :=
    h.smaller hv.1 hn hs (h.first.scalar_word hz ht hv l) (fun _ hj => right_ne_zero_of_mul hj)
  choose p hp using fun l => mem_span_singleton.mp (hh l)
  refine ⟨p,fun j hj => funext fun l => ?_⟩
  exact mul_right_cancel₀ (Function.mem_support.mp hj) (congrFun (hp l) j).symm

theorem zero_on (hq : q ∈ (Ax.good a c P T s)) (hv : v ∈ (Ax.dep a c P T d)) (hh : ∀ X ∈ byCols P, ((Ax.action a c v)) X *ᵥ q ∈ F₃ ∙ p) :
    v ∈ (Ax.silent a c P q) := by
  obtain ⟨r,_,hr⟩ := h.first.answers hq hv
  have ht : r = 0 := by
    by_contra hn
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
    have hu : P ≤ F₃ ∙ p := by
      intro y hy
      have hx := hh _ (dy_cols hy (Pi.single j 1))
      rw [hr _ (dy_cols hy _),dy,vecMulVec_mulVec,single_dotProduct,one_mul] at hx
      exact (smul_mem_iff _ (show r j ≠ 0 from hj)).mp (by simpa using hx)
    have hs := finrank_mono hu
    by_cases hz : p = 0
    · rw [h.plane,hz,span_zero_singleton,finrank_bot] at hs;omega
    rw [h.plane,finrank_span_singleton hz] at hs;omega
  intro X hx;rw [hr X hx,ht,mulVec_zero]

omit h in
theorem only (hz : Z ∈ T) (ht : d ⊆ seen c Z) (hv : v ∈ (Ax.dep a c P T d))
    (hh : ∀ k ∈ (Function.support v), k ≠ j → (Ax.normalized c Z q) k = p)
    (hx : X ∈ byCols P) :
    ((Ax.action a c v)) X *ᵥ q = ((fun j ↦ trace (a j * X) * v j * trace (c j * Z))) j • ((Ax.normalized c Z q) j - p) := by
  rw [normalized_sum hv hz ht hx p]
  refine Fintype.sum_eq_single j fun k hkj => ?_
  by_cases hk : v k = 0
  · simp [hk]
  rw [hh k hk hkj,sub_self,smul_zero]

theorem almost (hz : Z ∈ T) (ht : d ⊆ seen c Z) (hq : q ∈ (Ax.good a c P T s))
    (hs : t ⊆ d) (hc : 4 ≤ t.ncard) (ht' : ∀ j ∈ t, (Ax.normalized c Z q) j = p) :
    ∀ j ∈ d, (Ax.normalized c Z q) j = p := by
  intro j hj
  by_cases hj' : j ∈ t
  · exact ht' _ hj'
  have he : d \ {j} = t := by
    refine (Set.eq_of_subset_of_ncard_le (fun k hk =>
      show k ∈ d \ {j} from ⟨hs hk,by rintro rfl;exact hj' hk⟩) ?_).symm
    have := delete_size hj;have := h.first.five;omega
  obtain ⟨v,hv,hv'⟩ := h.can_read hj
  have hh {X : M F₃} (hx : X ∈ byCols P) :
      ((Ax.action a c v)) X *ᵥ q = ((fun j ↦ trace (a j * X) * v j * trace (c j * Z))) j • ((Ax.normalized c Z q) j - p) :=
    AxLow.only hz ht hv (fun k hk hn => ht' k (he.le ⟨supported hv hk,hn⟩)) hx
  have hv₀ := h.zero_on hq hv (p := (Ax.normalized c Z q) j - p) (fun X hX =>
    by rw [hh hX];exact smul_mem _ _ (mem_span_singleton_self _))
  obtain ⟨X,hX,hx⟩ := h.outer.ge (h.first.out hj)
  have := smul_eq_zero.mp ((hh hX).symm.trans (hv₀ X hX))
  exact sub_eq_zero.mp (this.resolve_left (mul_ne_zero (mul_ne_zero hx hv') (ht hj)))

theorem values_line (hz : Z ∈ T) (ht : d ⊆ seen c Z) (hv : v ∈ ((Ax.dep a c P T d ⊓ Ax.silent a c P q : Space F₃ I)))
    (hs : (Function.support v) = d) : ∃ p r : V F₃, ∀ j ∈ d, (Ax.normalized c Z q) j - p ∈ F₃ ∙ r := by
  obtain ⟨j,hj⟩ := Set.nonempty_of_ncard_ne_zero (show d.ncard ≠ 0 by rw [h.first.five];decide)
  have hn : v ≠ 0 := Function.ne_iff.mpr ⟨j,hs.ge hj⟩
  obtain ⟨w,hw,ha⟩ := pair_inside h.first.local_two.ge hv.1 hn
  have hh (l : Axis) : ∃ x y : F₃, x • v + y • w = ((fun j ↦ Ax.normalized c Z q j l)) * v := by
    have hu := h.first.scalar_word hz ht hv l
    rw [← ha.basis h.first.local_two hv.1 hw] at hu
    obtain ⟨_,hx,_,hy,he⟩ := mem_sup.mp hu
    obtain ⟨x,rfl⟩ := mem_span_singleton.mp hx
    obtain ⟨y,rfl⟩ := mem_span_singleton.mp hy
    exact ⟨x,y,he⟩
  choose p r hpr using hh
  refine ⟨p,r,fun j hj => mem_span_singleton.mpr ⟨w j / v j,funext fun l => ?_⟩⟩
  have hh' : p l * v j + r l * w j = (Ax.normalized c Z q) j l * v j := congrFun (hpr l) j
  change w j / v j * r l = (Ax.normalized c Z q) j l - p l
  rw [div_mul_eq_mul_div,div_eq_iff (show v j ≠ 0 from hs.ge hj)]
  linear_combination hh'

theorem all_quiet (hz : Z ∈ T) (ht : d ⊆ seen c Z) (hq : q ∈ (Ax.good a c P T s))
    (hv : v ∈ ((Ax.dep a c P T d ⊓ Ax.silent a c P q : Space F₃ I))) (hs : (Function.support v) = d) : (Ax.dep a c P T d) ≤ (Ax.silent a c P q) := by
  obtain ⟨p,r,hr⟩ := h.values_line hz ht hv hs
  intro w hw
  refine h.zero_on hq hw (p := r) fun X hx => ?_
  rw [normalized_sum hw hz ht hx p]
  apply Submodule.sum_mem
  intro j _
  by_cases hj : w j = 0
  · simp [hj]
  exact smul_mem _ _ (hr j (supported hw hj))

end

variable {v : I → F₃}

theorem long_constant (hz : Z ∈ T) (ht : d ⊆ seen c Z) (hq : q ∈ (Ax.good a c P T s))
    (hv : v ∈ ((Ax.dep a c P T d ⊓ Ax.silent a c P q : Space F₃ I))) (hc : 4 ≤ (Function.support v).ncard) : ∃ p, ∀ j ∈ d, (Ax.normalized c Z q) j = p := by
  have hn : v ≠ 0 := by intro he;rw [he] at hc;simp at hc
  by_cases hs : (Function.support v) = d
  case neg =>
    obtain ⟨p,hp⟩ := h.constant_on hz ht hv hn hs
    exact ⟨p,h.almost hz ht hq (supported hv.1) hc hp⟩
  have hu := h.all_quiet hz ht hq hv hs
  obtain ⟨j,hj⟩ := Set.nonempty_of_ncard_ne_zero (show d.ncard ≠ 0 by rw [h.first.five];decide)
  refine ⟨(Ax.normalized c Z q) j,fun k hk => funext fun l => ?_⟩
  let w := fun r : F₃ => ((fun j ↦ Ax.normalized c Z q j l)) * v - r • v
  have hw (r : F₃) : w r ∈ (Ax.dep a c P T d) := sub_mem (h.first.scalar_word hz ht hv l) (smul_mem _ _ hv.1)
  have he (r : F₃) (m : I) : w r m = ((Ax.normalized c Z q) m l - r) * v m := by rw [sub_mul];rfl
  let r := (Ax.normalized c Z q) j l
  by_contra ht'
  have hn' : w r ≠ 0 := Function.ne_iff.mpr ⟨k,by rw [he];exact mul_ne_zero (sub_ne_zero.mpr ht') (hs.ge hk)⟩
  have hj' : j ∉ Function.support (w r) := by
    rw [Function.mem_support,he];simp [r]
  obtain ⟨p,hp⟩ := h.constant_on hz ht ⟨hw _,hu (hw _)⟩ hn'
    (fun hh => hj' (hh.ge hj))
  have hd : p l ≠ r := by
    obtain ⟨m,hm⟩ := Set.nonempty_iff_ne_empty.mpr (mt Function.support_eq_empty_iff.mp hn')
    intro hh
    exact hm (by rw [he,hp m hm,hh,sub_self,zero_mul])
  have hn'' : w (p l) ≠ 0 := Function.ne_iff.mpr ⟨j,by rw [he];exact mul_ne_zero (sub_ne_zero.mpr hd.symm) (hs.ge hj)⟩
  have hm : Disjoint (Function.support (w r)) (Function.support (w (p l))) := by
    exact Set.disjoint_left.mpr fun k hk hk' => hk' (by rw [he,hp k hk,sub_self,zero_mul])
  have hh := Set.ncard_mono (Set.union_subset (supported (hw r)) (supported (hw (p l))))
  rw [Set.ncard_union_eq hm,h.first.five] at hh
  have := h.local_three (hw _) hn';have := h.local_three (hw _) hn'';omega

end AxLow

namespace Ax

def Constant (c : I → M F₃) (T : Family F₃) (d t : Set I) (q : V F₃) : Prop :=
  ∀ Z ∈ T, d ⊆ seen c Z → ∃ p, ∀ j ∈ t, normalized c Z q j = p

omit [Fintype I] in
theorem Constant.add (hp : Constant c T d t p) (hq : Constant c T d t q) :
    Constant c T d t (p+q) := by
  intro Z hz ht
  obtain ⟨x,hx⟩ := hp Z hz ht
  obtain ⟨y,hy⟩ := hq Z hz ht
  refine ⟨x+y,fun j hj => ?_⟩
  rw [← hx _ hj,← hy _ hj]
  simp [normalized,mulVec_add,smul_add]

omit [Fintype I] in
theorem Constant.smul (hp : Constant c T d t p) (r : F₃) :
    Constant c T d t (r • p) := by
  intro Z hz ht
  obtain ⟨x,hx⟩ := hp Z hz ht
  refine ⟨r • x,fun j hj => ?_⟩
  rw [← hx _ hj,normalized,mulVec_smul,smul_comm];rfl

omit [Fintype I] in
theorem Constant.subset (hp : Constant c T d u p) (ht : t ⊆ u) : Constant c T d t p := by
  intro Z hz hd
  obtain ⟨x,hx⟩ := hp Z hz hd
  exact ⟨x,fun _ hj => hx _ (ht hj)⟩

end Ax

namespace AxLow

open Ax

variable (h : AxLow a b c Z₀ i P s u T d e f g)
include h

theorem fixed : ∃ q ∈ (Ax.good a c P T s), q ≠ 0 ∧ Ax.Constant c T d d q := by
  obtain ⟨q,hq,hq',_,hv,hw⟩ := h.found
  exact ⟨q,hq,hq',fun Z hz ht => h.long_constant hz ht hq hv hw⟩

theorem triple_constant (hq : q ∈ (Ax.good a c P T s)) :
    ∃ t ⊆ d, 3 ≤ t.ncard ∧ Ax.Constant c T d t q := by
  obtain ⟨v,hv,hn⟩ := h.first.some_silent hq
  have hc := h.local_three hv.1 hn
  have hs := supported hv.1
  refine ⟨_,hs,hc,fun Z hz ht => ?_⟩
  by_cases hh : (Function.support v) = d
  · rw [hh]
    exact h.long_constant hz ht hq hv (by rw [hh,h.first.five];decide)
  exact h.constant_on hz ht hv hn hh

end AxLow

namespace Ax

variable {v w : I → F₃}

def moment (J : Space F₃ I) : (I → F₃) →ₗ[F₃] Dual F₃ J :=
  J.subtype.dualMap.comp dotDual.toLinearMap

def square (J : Space F₃ I) (c : I → M F₃) (Z : M F₃) : (I → F₃) →ₗ[F₃] Dual F₃ J :=
  (moment J).comp (scale (readout c Z * readout c Z))

theorem moment_apply (J : Space F₃ I) (v : I → F₃) (ν : J) :
    moment J v ν = ∑ j, v j * ν.val j := rfl

theorem square_on (J : Space F₃ I) (hv : (Function.support v) ⊆ seen c Z) :
    square J c Z v = moment J v := by
  refine congrArg (moment J) (show (readout c Z * readout c Z) * v = v from ?_)
  funext j
  change trace (c j * Z) * trace (c j * Z) * v j = v j
  by_cases hj : v j = 0
  · rw [hj,mul_zero]
  rw [Scalar.square (hv hj),one_mul]

theorem square_off (J : Space F₃ I) (hv : (Function.support v) ⊆ (seen c Z)ᶜ) : square J c Z v = 0 := by
  have he : (readout c Z * readout c Z) * v = 0 := by
    funext j
    change trace (c j * Z) * trace (c j * Z) * v j = 0
    by_cases hj : v j = 0
    · rw [hj,mul_zero]
    rw [show trace (c j * Z) = 0 from not_not.mp (hv hj),zero_mul,zero_mul]
  exact (congrArg (moment J) he).trans (map_zero _)

theorem square_zero (h : AtAxis a b c Z₀ i P s u T) (hz : Z ∈ T) (hv : v ∈ (Ax.dep a c P T s)) :
    (Ax.square (Ax.parameters a c P T s) c) Z v = 0 := by
  apply LinearMap.ext
  intro ν
  obtain ⟨hh,he⟩ := h.chart_read hz ν
  refine Eq.trans ?_ (scalar_sum hv hz hh)
  change ∑ j, trace (c j * Z) * trace (c j * Z) * v j * ν.val j = _
  exact sum_congr rfl fun j _ => by rw [he];ring

end Ax

namespace AxLow

variable (h : AxLow a b c Z₀ i P s u T d e f g)
include h

open Ax

section

variable {v : I → F₃}

theorem dual_size : finrank F₃ ((Dual F₃ (Ax.parameters a c P T s))) = 3 :=
  Subspace.dual_finrank_eq.trans h.first.dim_j

theorem diagonal (X Y : M F₃) (hx : X ∈ T) (hy : Y ∈ T)
    (ν : (Ax.parameters a c P T s)) (v : I → F₃) :
    trace (((Ax.action a c v)) (((h.chart X)) ν) * Y) = trace (((Ax.action a c v)) ((h.chart Y) ν) * X) := by
  simp only [action,LinearMap.coe_mk,AddHom.coe_mk,Matrix.sum_mul,trace_sum,
    smul_mul_assoc,trace_smul,smul_eq_mul,(h.chart_read hx ν).2,(h.chart_read hy ν).2]
  exact sum_congr rfl fun _ _ => by ring

theorem sufficient (hx : X ∈ T) (hy : Y ∈ T) (hz : Z ∈ T)
    (hx₀ : X ≠ 0) (hy₀ : Y ≠ 0) (hd : d = u \ seen (maskList c s) X)
    (he : e = u \ seen (maskList c s) Y) (hf : f = ((u \ seen (maskList c s) Z))) (hv : (Function.support v) ⊆ s)
    (hx' : (Ax.square (Ax.parameters a c P T s) c) X v = 0) (hy' : (Ax.square (Ax.parameters a c P T s) c) Y v = 0) (hz' : (Ax.square (Ax.parameters a c P T s) c) Z v = 0) : v ∈ (Ax.dep a c P T s) := by
  have ha := h.first.apart_z h.part.st hx₀ hd he
  have hh {D : M F₃} (hm : D ∈ T) (hh : (Ax.square (Ax.parameters a c P T s) c) D v = 0) (ν : (Ax.parameters a c P T s)) :
      trace (((Ax.action a c v)) (h.chart D ν) * D) = 0 := by
    refine Eq.trans ?_ (DFunLike.congr_fun hh ν)
    simp only [action,LinearMap.coe_mk,AddHom.coe_mk,Matrix.sum_mul,trace_sum,smul_mul_assoc,
      trace_smul,smul_eq_mul,(h.chart_read hm ν).2]
    change _ = ∑ j, trace (c j * D) * trace (c j * D) * v j * ν.val j
    exact sum_congr rfl fun _ _ => by ring
  have hz₀ := hz
  rw [← ha.basis h.two hx hy] at hz
  obtain ⟨_,hr,_,ht,hz₁⟩ := mem_sup.mp hz
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hr
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp ht
  have hr : r ≠ 0 := by
    intro hn;rw [hn,zero_smul,zero_add] at hz₁
    exact (h.second.apart_z h.part.tv hy₀ he hf).2 (mem_span_singleton.mpr ⟨t,hz₁⟩)
  have ht : t ≠ 0 := by
    intro hn;rw [hn,zero_smul,add_zero] at hz₁
    exact (h.first.apart_z h.part.sv hx₀ hd hf).2 (mem_span_singleton.mpr ⟨r,hz₁⟩)
  have hxy (ν : (Ax.parameters a c P T s)) : trace (((Ax.action a c v)) (((h.chart X)) ν) * Y) = 0 := by
    have hu := hh hz₀ hz' ν
    rw [← hz₁] at hu
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,add_mul,mul_add,
      smul_mul_assoc,mul_smul_comm,trace_add,trace_smul,smul_eq_mul,
      hh hx hx' ν,hh hy hy' ν,h.diagonal Y X hy hx] at hu
    have hf' : ∀ a b c : F₃, a ≠ 0 → b ≠ 0 →
        (a * (a * 0) + a * (b * c)) + (b * (a * c) + b * (b * 0)) = 0 → c = 0 := by decide
    exact hf' r t _ hr ht hu
  refine mem_dep.mpr ⟨hv,fun A hA D hD => ?_⟩
  rw [← h.independent hx hy ha] at hA
  obtain ⟨_,⟨ν,rfl⟩,_,⟨μ,rfl⟩,rfl⟩ := mem_sup.mp hA
  rw [← ha.basis h.two hx hy] at hD
  obtain ⟨_,hr,_,ht,rfl⟩ := mem_sup.mp hD
  obtain ⟨r₁,rfl⟩ := mem_span_singleton.mp hr
  obtain ⟨r₂,rfl⟩ := mem_span_singleton.mp ht
  change trace (((Ax.action a c v)) (h.chart X ν + h.chart Y μ) * (r₁ • X + r₂ • Y)) = 0
  simp only [map_add,add_mul,mul_add,mul_smul_comm,trace_add,trace_smul,smul_eq_mul,hh hx hx',hh hy hy',
    h.diagonal Y X hy hx,hxy,mul_zero,add_zero]

end

variable {v w m n : I → F₃}

theorem first_square (hx : d = u \ seen (maskList c s) X)
    (hv : (Function.support v) ⊆ d) (hw : (Function.support w) ⊆ e) (hm : Function.support m ⊆ f) (hn : Function.support n ⊆ g)
    (he : (Ax.moment (Ax.parameters a c P T s)) w = (Ax.moment (Ax.parameters a c P T s)) n) (hf : (Ax.moment (Ax.parameters a c P T s)) m = (Ax.moment (Ax.parameters a c P T s)) n) : (Ax.square (Ax.parameters a c P T s) c) X (v+w+m+n) = 0 := by
  have ha : d = s \ (s ∩ seen c X) := by rwa [mask_seen,h.all] at hx
  have hl : (Function.support v) ⊆ (seen c X)ᶜ := fun j hj hh => (ha.le (hv hj)).2 ⟨h.first.out (hv hj),hh⟩
  have hu {t : Set I} (ht : t ⊆ s) (hd : Disjoint d t) : t ⊆ seen c X := by
    intro j hj
    exact by_contra fun hh => Set.disjoint_right.mp hd hj (ha.ge ⟨ht hj,fun hu => hh hu.2⟩)
  rw [map_add,map_add,map_add,square_off _ hl,square_on _ (hw.trans (hu h.second.out h.part.st)),
    square_on _ (hm.trans (hu h.third.out h.part.sv)),square_on _ (hn.trans (hu h.last.out h.part.sw)),
    he,hf,zero_add]
  apply LinearMap.ext
  intro ν
  exact (show ∀ x : F₃, x+x+x = 0 by decide) _

theorem join (hv : (Function.support v) ⊆ d) (hw : (Function.support w) ⊆ e) (hm : Function.support m ⊆ f)
    (hn : Function.support n ⊆ g) (hd : (Ax.moment (Ax.parameters a c P T s)) v = (Ax.moment (Ax.parameters a c P T s)) n)
    (he : (Ax.moment (Ax.parameters a c P T s)) w = (Ax.moment (Ax.parameters a c P T s)) n) (hf : (Ax.moment (Ax.parameters a c P T s)) m = (Ax.moment (Ax.parameters a c P T s)) n) : v+w+m+n ∈ (Ax.dep a c P T s) := by
  obtain ⟨X,hx,hx',ht⟩ := h.first.word
  obtain ⟨Y,hy,hy',hu⟩ := h.second.word
  obtain ⟨Z,hz,_,hz'⟩ := h.third.word
  have hvw := (Function.support_add v w).trans (Set.union_subset (hv.trans h.first.out)
    (hw.trans h.second.out))
  have hvwm := (Function.support_add (v+w) m).trans (Set.union_subset hvw (hm.trans h.third.out))
  refine h.sufficient hx hy hz hx' hy' ht hu hz'
    ((Function.support_add (v+w+m) n).trans (Set.union_subset hvwm (hn.trans h.last.out)))
    (h.first_square ht hv hw hm hn he hf) ?_ ?_
  · rw [show v+w+m+n = w+m+v+n by ac_rfl]
    exact h.turn.first_square hu hw hm hv hn hf hd
  rw [show v+w+m+n = m+v+w+n by ac_rfl]
  exact h.turn.turn.first_square hz' hm hv hw hn hd he

end AxLow

namespace Ax

variable {v w : I → F₃}

def momentSpan (J : Space F₃ I) (t : Set I) := (pad t).range.map (moment J)

omit [Fintype I] in
theorem padded : v ∈ (pad t).range ↔ (Function.support v) ⊆ t := by
  constructor
  · rintro ⟨w,rfl⟩
    exact fun j hj => by_contra fun hn => hj (dite_eq_right hn)
  intro ht
  refine ⟨fun i => v i.val,funext fun j => ?_⟩
  by_cases hj : j ∈ t
  · exact pad_on _ hj
  exact (show pad t (fun i => v i.val) j = 0 from dite_eq_right hj).trans
    (not_not.mp (fun hn => hj (ht hn))).symm

theorem mem_moment {J : Space F₃ I} {m : Dual F₃ J} :
    m ∈ momentSpan J t ↔ ∃ v, Function.support v ⊆ t ∧ moment J v = m := by
  simp only [momentSpan,Submodule.mem_map,padded]

theorem dim_moment (J : Space F₃ I) (t : Set I) :
    finrank F₃ (momentSpan J t) + finrank F₃ ((pad t).range ⊓ (moment J).ker : Space F₃ I) =
    t.ncard := by
  rw [momentSpan,dim_map,LinearMap.finrank_range_of_inj (pad_inj t),
    finrank_fintype_fun_eq_card,Set.fintypeCard_eq_ncard]

end Ax

namespace AxLow

variable (h : AxLow a b c Z₀ i P s u T d e f g)
include h

open Ax

section

variable {v : I → F₃}

theorem square_away (hm : (Ax.moment (Ax.parameters a c P T s)) v = 0) (hx : d = u \ seen (maskList c s) X)
    (ht : (Function.support v) ⊆ s) (hd : Disjoint d (Function.support v)) : (Ax.square (Ax.parameters a c P T s) c) X v = 0 := by
  rw [mask_seen,h.all] at hx
  refine (square_on _ (show (Function.support v) ⊆ seen c X from ?_)).trans hm
  intro j hj
  exact by_contra fun hh => Set.disjoint_right.mp hd hj (hx.ge ⟨ht hj,fun he => hh he.2⟩)

theorem moment_lower (ht : t ⊆ d ∨ t ⊆ g) :
    readWidth a (byCols P) t ≤ finrank F₃ (Ax.momentSpan (Ax.parameters a c P T s) t) := by
  have hs : t ⊆ s := ht.elim (fun h₀ => h₀.trans h.first.out) (fun h₀ => h₀.trans h.last.out)
  have he : (pad t).range ⊓ (Ax.moment (Ax.parameters a c P T s)).ker ≤ (Ax.dep a c P T t) := by
    intro v hv
    have hu := padded.mp hv.1
    have hh := hu.trans hs
    have hm := LinearMap.mem_ker.mp hv.2
    obtain ⟨X,hx,hx',hd⟩ := h.first.word
    obtain ⟨Y,hy,hy',he⟩ := h.second.word
    obtain ⟨Z,hz,_,hf⟩ := h.third.word
    have hv' : v ∈ (Ax.dep a c P T s) := by
      refine h.sufficient hx hy hz hx' hy' hd he hf hh ?_ ?_ ?_
      · rcases ht with ht|ht
        · exact square_off _ (fun j hj he => (hd.le (ht (hu hj))).2 ((mask_seen c s X).ge ⟨hh hj,he⟩))
        exact h.square_away hm hd hh (h.part.sw.mono_right (hu.trans ht))
      · exact h.turn.square_away hm he hh (ht.elim
          (fun ht => h.part.st.symm.mono_right (hu.trans ht))
          (fun ht => h.part.tw.mono_right (hu.trans ht)))
      exact h.turn.turn.square_away hm hf hh (ht.elim
        (fun ht => h.part.sv.symm.mono_right (hu.trans ht))
        (fun ht => h.part.vw.mono_right (hu.trans ht)))
    exact mem_dep.mpr ⟨hu,(mem_dep.mp hv').2⟩
  have hd : readWidth a (byCols P) t + finrank F₃ (Ax.dep a c P T t) = t.ncard :=
    ht.elim (local_dim h.first.toAtGroup) (local_dim h.last)
  have := dim_moment (Ax.parameters a c P T s) t
  have := finrank_mono he;omega

end

section

variable {v : I → F₃} {ρ : ((Dual F₃ (Ax.parameters a c P T s)))}

theorem shared_all (hz : Z ∈ T) (hx : X ∈ T) (hx' : X ≠ 0)
    (he : e = u \ seen (maskList c s) X) : ((Ax.col (h.chart Z)).range) ≤ ((Ax.col (h.chart X)).range) := by
  obtain ⟨Y,hy,hy',hf⟩ := h.third.word
  have ha := h.second.apart_z h.part.tv hx' he hf
  rw [← ha.basis h.two hx hy] at hz
  obtain ⟨_,hr,_,ht,rfl⟩ := mem_sup.mp hz
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hr
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp ht
  rintro _ ⟨q,rfl⟩
  have hs : (Ax.col (h.chart Y)) q ∈ ((Ax.col (h.chart X)).range) := (h.col_shared hx hx' he hy hy' hf).ge ⟨q,rfl⟩
  have hh : col (h.chart (r • X + t • Y)) q = r • col (h.chart X) q + t • (Ax.col (h.chart Y)) q := by
    apply LinearMap.ext
    intro ν
    simp only [Ax.col_apply,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      add_mulVec,smul_mulVec]
  rw [hh]
  exact add_mem (smul_mem _ _ ⟨q,rfl⟩) (smul_mem _ _ hs)

theorem no_line (hz : Z ∈ T) (hq : q ∈ (Ax.good a c P T s)) (hv : v ∈ (Ax.dep a c P T s)) (hr : ρ ≠ 0)
    (hh : ∀ ν, ((Ax.action a c v) (h.chart Z ν) *ᵥ q) = ρ ν • x) : x = 0 := by
  by_contra hn
  obtain ⟨p,hp⟩ := mem_good.mp hq v hv
  have he (ν : (Ax.parameters a c P T s)) : (Ax.col (h.chart Z)) p ν = ρ ν • x :=
    (hp _ (h.chart_read hz ν).1).symm.trans (hh ν)
  have ht : (Ax.col (h.chart Z)) p ≠ 0 := by
    intro ht
    apply hr
    apply LinearMap.ext
    intro ν
    exact (smul_eq_zero.mp ((he ν).symm.trans (DFunLike.congr_fun ht ν))).resolve_right hn
  have hu : ((Ax.col (h.chart Z)) p).range ≤ F₃ ∙ x := by
    rintro _ ⟨ν,rfl⟩
    exact mem_span_singleton.mpr ⟨_,(he ν).symm⟩
  obtain ⟨X,hx,hx',he⟩ := h.second.word
  have := finrank_mono hu
  rw [h.big_col hx hx' he (h.shared_all hz hx hx' he ⟨p,rfl⟩) ht,
    h.plane,finrank_span_singleton hn] at this
  omega

end

section

variable {v w m n : I → F₃} {ρ : ((Dual F₃ (Ax.parameters a c P T s)))}

theorem by_moment (hz : Z ∈ T) (hv : (Function.support v) ⊆ t) (hx : ∀ j ∈ t, (Ax.normalized c Z q) j = x)
    (ν : (Ax.parameters a c P T s)) : ((Ax.action a c v) (h.chart Z ν) *ᵥ q) = (Ax.moment (Ax.parameters a c P T s)) v ν • x := by
  simp only [action,LinearMap.coe_mk,AddHom.coe_mk,(h.chart_read hz ν).2,
    Matrix.sum_mulVec,smul_mulVec,moment_apply,Finset.sum_smul]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : v j = 0
  · rw [hj,mul_zero,zero_mul,zero_smul,zero_smul]
  rw [← hx _ (hv hj),normalized,smul_smul]
  congr 1
  ring

theorem moment_value (hz : Z ∈ T) (hv : (Function.support v) ⊆ d) (hw : Function.support w ⊆ E)
    (hm : Function.support m ⊆ G) (hn : Function.support n ⊆ g)
    (hx : ((∀ j ∈ d, Ax.normalized c Z q j = x))) (hy : ((∀ j ∈ E, Ax.normalized c Z q j = y))) (ht : ((∀ j ∈ G, Ax.normalized c Z q j = z))) (hg : ((∀ j ∈ g, Ax.normalized c Z q j = 0)))
    (hd : (Ax.moment (Ax.parameters a c P T s)) v = ρ) (he : (Ax.moment (Ax.parameters a c P T s)) w = ρ) (hf : (Ax.moment (Ax.parameters a c P T s)) m = ρ)
    (ν : (Ax.parameters a c P T s)) : ((Ax.action a c (v+w+m+n)) (h.chart Z ν) *ᵥ q) = ρ ν • (x+y+z) := by
  simp only [action_add,LinearMap.add_apply,add_mulVec,h.by_moment hz hv hx ν,
    h.by_moment hz hw hy ν,h.by_moment hz hm ht ν,h.by_moment hz hn hg ν,hd,he,hf,
    smul_zero,add_zero,smul_add]

theorem complete_moment (ht : t = d ∨ t = g) (ρ : ((Dual F₃ (Ax.parameters a c P T s)))) : ∃ v, (Function.support v) ⊆ t ∧ (Ax.moment (Ax.parameters a c P T s)) v = ρ := by
  have he : (Ax.momentSpan (Ax.parameters a c P T s) t) = ⊤ := by
    refine eq_top_of_finrank_eq ?_
    have hh := finrank_le (Ax.momentSpan (Ax.parameters a c P T s) t)
    have hu := h.moment_lower (ht.imp Eq.le Eq.le)
    have hl : readWidth a (byCols P) t = 3 :=
      ht.elim (fun h₀ => h₀.symm ▸ h.first.three) (fun h₀ => h₀.symm ▸ h.last_three)
    rw [h.dual_size] at hh ⊢
    omega
  exact mem_moment.mp (he.ge mem_top)

theorem triple_plane (ht : t ⊆ d) (hc : 3 ≤ t.ncard) : 2 ≤ finrank F₃ (Ax.momentSpan (Ax.parameters a c P T s) t) :=
  ((h.reads (ht.trans h.first.out)).2.1 hc).trans (h.moment_lower (.inl ht))

end

section

variable {v w m n : I → F₃}

theorem balance (hz : Z ∈ T) (hq : q ∈ (Ax.good a c P T s))
    (he : E ⊆ e) (hf : G ⊆ f) (he' : 3 ≤ E.ncard) (hf' : 3 ≤ G.ncard)
    (hx : ((∀ j ∈ d, Ax.normalized c Z q j = x))) (hy : ((∀ j ∈ E, Ax.normalized c Z q j = y))) (ht : ((∀ j ∈ G, Ax.normalized c Z q j = z))) (hg : ((∀ j ∈ g, Ax.normalized c Z q j = 0))) : x+y+z = 0 := by
  have hn : (Ax.momentSpan (Ax.parameters a c P T s) E) ⊓ (Ax.momentSpan (Ax.parameters a c P T s) G) ≠ ⊥ := by
    intro hn
    have hu := finrank_sup_add_finrank_inf_eq (Ax.momentSpan (Ax.parameters a c P T s) E) (Ax.momentSpan (Ax.parameters a c P T s) G)
    rw [hn,finrank_bot] at hu
    have hl := finrank_le ((Ax.momentSpan (Ax.parameters a c P T s) E) ⊔ (Ax.momentSpan (Ax.parameters a c P T s) G) : Submodule F₃ ((Dual F₃ (Ax.parameters a c P T s))))
    rw [h.dual_size] at hl
    have := h.turn.triple_plane he he'
    have := h.turn.turn.triple_plane hf hf'
    omega
  obtain ⟨ρ,hρ,hr⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨v,hv,hd⟩ := h.complete_moment (.inl rfl) ρ
  obtain ⟨w,hw,heq⟩ := mem_moment.mp hρ.1
  obtain ⟨m,hm,hfq⟩ := mem_moment.mp hρ.2
  obtain ⟨n,hng,hnq⟩ := h.complete_moment (.inr rfl) ρ
  exact h.no_line hz hq
    (h.join hv (hw.trans he) (hm.trans hf) hng (hd.trans hnq.symm) (heq.trans hnq.symm)
      (hfq.trans hnq.symm)) hr (h.moment_value hz hv hw hm hng hx hy ht hg hd heq hfq)

theorem one_moment (hj : j ∈ d) : ∃ v, (Function.support v) ⊆ {j} ∧ (Ax.moment (Ax.parameters a c P T s)) v ≠ 0 := by
  have hu := h.moment_lower (.inl (Set.singleton_subset_iff.mpr hj))
  rw [h.distinct (Set.singleton_subset_iff.mpr hj) (by simp),Set.ncard_singleton] at hu
  obtain ⟨ρ,hρ,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt Submodule.finrank_eq_zero.mpr (Nat.ne_of_gt hu))
  obtain ⟨v,hv,rfl⟩ := mem_moment.mp hρ
  exact ⟨_,hv,hn⟩

end

theorem extend_constant (hz : Z ∈ T) (hq : q ∈ (Ax.good a c P T s))
    (he : E ⊆ e) (hf : G ⊆ f) (he' : 3 ≤ E.ncard) (hf' : 3 ≤ G.ncard)
    (hx : ((∀ j ∈ d, Ax.normalized c Z q j = x))) (hy : ((∀ j ∈ E, Ax.normalized c Z q j = y))) (ht : ((∀ j ∈ G, Ax.normalized c Z q j = z))) (hg : ((∀ j ∈ g, Ax.normalized c Z q j = 0)))
    (hs : (Ax.momentSpan (Ax.parameters a c P T s) E) ⊔ (Ax.momentSpan (Ax.parameters a c P T s) G) = ⊤) : ∀ j ∈ e, (Ax.normalized c Z q) j = y := by
  intro j hj
  obtain ⟨l,hl,hr⟩ := h.turn.one_moment hj
  obtain ⟨σ,hσ,ρ,hρ,hh⟩ := mem_sup.mp (hs.ge (show (Ax.moment (Ax.parameters a c P T s)) l ∈ ⊤ from mem_top))
  obtain ⟨v,hv,hd⟩ := h.complete_moment (.inl rfl) ρ
  obtain ⟨w,hw,heq⟩ := mem_moment.mp (Submodule.neg_mem _ hσ)
  obtain ⟨m,hm,hfq⟩ := mem_moment.mp hρ
  obtain ⟨n,hng,hnq⟩ := h.complete_moment (.inr rfl) ρ
  have hw' : Function.support (l+w) ⊆ e := (Function.support_add l w).trans (Set.union_subset
    (hl.trans (Set.singleton_subset_iff.mpr hj)) (hw.trans he))
  have hlw : (Ax.moment (Ax.parameters a c P T s)) (l+w) = ρ := by rw [map_add,← hh,heq];abel
  have hu := h.join hv hw' (hm.trans hf) hng (hd.trans hnq.symm) (hlw.trans hnq.symm)
    (hfq.trans hnq.symm)
  have hc := h.balance hz hq he hf he' hf' hx hy ht hg
  have hl' : ∀ k ∈ ({j} : Set I), (Ax.normalized c Z q) k = (Ax.normalized c Z q) j := fun _ hk => congrArg (Ax.normalized c Z q) hk
  apply sub_eq_zero.mp
  apply h.no_line hz hq hu hr
  intro ν
  simp only [action_add,LinearMap.add_apply,add_mulVec,h.by_moment hz hv hx ν,
    h.by_moment hz hw hy ν,h.by_moment hz hl hl' ν,h.by_moment hz hm ht ν,
    h.by_moment hz hng hg ν,hd,heq,hfq,smul_zero,add_zero,← hh,LinearMap.neg_apply,
    LinearMap.add_apply,neg_smul,add_smul,smul_sub]
  rw [show z = -(x+y) from eq_neg_of_add_eq_zero_right hc,smul_neg,smul_add]
  abel

section

variable {v : I → F₃}

theorem piece (hv : v ∈ (Ax.dep a c P T s)) : (Ax.moment (Ax.parameters a c P T s)) (d.indicator v) = (Ax.moment (Ax.parameters a c P T s)) v := by
  obtain ⟨X,hx,_,hd⟩ := h.first.word
  rw [h.all,mask_seen] at hd
  have ht : Function.support (v - d.indicator v) ⊆ seen c X := by
    intro j hj
    by_cases hj' : j ∈ d
    · exact False.elim (hj (by rw [Pi.sub_apply,Set.indicator_of_mem hj',sub_self]))
    have hl : j ∈ s := supported hv (show v j ≠ 0 from fun hh => hj
      (by rw [Pi.sub_apply,Set.indicator_of_notMem hj',hh,sub_self]))
    exact by_contra fun hn => hj' (hd.ge ⟨hl,fun he => hn he.2⟩)
  have he : Function.support (d.indicator v) ⊆ (seen c X)ᶜ := by
    intro j hj hh
    exact (hd.le (Set.support_indicator_subset hj)).2 ⟨h.first.out (Set.support_indicator_subset hj),hh⟩
  have hm := square_on (Ax.parameters a c P T s) ht
  rw [map_sub,square_zero h.toAtAxis hx hv,square_off _ he,sub_self,map_sub] at hm
  exact (sub_eq_zero.mp hm.symm).symm

theorem pieces (hv : v ∈ (Ax.dep a c P T s)) :
    d.indicator v + e.indicator v + f.indicator v + g.indicator v = v := by
  have h₁ := Set.disjoint_union_left.mpr ⟨h.part.sv,h.part.tv⟩
  have h₂ := Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr ⟨h.part.sw,h.part.tw⟩,h.part.vw⟩
  have hh : (d ∪ e ∪ f ∪ g).indicator v = v :=
    Set.indicator_eq_self.mpr (by rw [h.part.cover,h.all];exact supported hv)
  rw [Set.indicator_union_of_disjoint h₂,Set.indicator_union_of_disjoint h₁,
    Set.indicator_union_of_disjoint h.part.st] at hh
  exact hh

theorem vanishes (hz : Z ∈ T) (hq : q ∈ (Ax.good a c P T s)) (hx : ((∀ j ∈ d, Ax.normalized c Z q j = x)))
    (hy : ∀ j ∈ e, (Ax.normalized c Z q) j = y) (ht : ∀ j ∈ f, (Ax.normalized c Z q) j = z) (hg : ((∀ j ∈ g, Ax.normalized c Z q j = 0)))
    (hv : v ∈ (Ax.dep a c P T s)) (ν : (Ax.parameters a c P T s)) : ((Ax.action a c v) (h.chart Z ν) *ᵥ q) = 0 := by
  have hc := h.balance hz hq (Set.Subset.refl e) (Set.Subset.refl f)
    (by rw [h.second.five];decide) (by rw [h.third.five];decide) hx hy ht hg
  rw [← h.pieces hv]
  rw [h.moment_value hz Set.support_indicator_subset Set.support_indicator_subset
    Set.support_indicator_subset Set.support_indicator_subset hx hy ht hg (h.piece hv)
    (h.turn.piece hv) (h.turn.turn.piece hv) ν,hc,smul_zero]

end

theorem not_all (hz : Z ∈ T) (hz' : Z ≠ 0) (hq : q ∈ (Ax.good a c P T s)) (hn : q ≠ 0) (hx : ((∀ j ∈ d, Ax.normalized c Z q j = x)))
    (hy : ∀ j ∈ e, (Ax.normalized c Z q) j = y) (ht : ∀ j ∈ f, (Ax.normalized c Z q) j = z) (hg : ((∀ j ∈ g, Ax.normalized c Z q j = 0))) : False := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  have hm : (h.chart Z).range ≠ ⊥ := by
    intro he
    have := h.chart_rank hz hz'
    rw [he,finrank_bot,h.first.dim_j] at this
    omega
  obtain ⟨_,⟨ν,rfl⟩,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm
  apply hne
  apply Matrix.mulVec_injective
  funext p
  let B := vecMulVec p (Pi.single j (q j)⁻¹)
  have he := h.vanishes hz hq hx hy ht hg (actual_dep h.toAtAxis ⟨B,rfl⟩) ν
  have hb : h.chart Z ν * B = action a c (input b s B) (h.chart Z ν) :=
    actual h.toAtFrame B _ (h.chart_read hz ν).1
  rw [← hb,← mulVec_mulVec,
    show B *ᵥ q = p by unfold B;rw [vecMulVec_mulVec,single_dotProduct,inv_mul_cancel₀ hj,
      MulOpposite.op_one,one_smul]] at he
  rw [zero_mulVec]
  exact he

theorem proper_plane (hz : Z ∈ T) (hz' : Z ≠ 0) (hq : q ∈ (Ax.good a c P T s)) (hn : q ≠ 0)
    (he : E ⊆ e) (hf : G ⊆ f) (he' : 3 ≤ E.ncard) (hf' : 3 ≤ G.ncard)
    (hx : ((∀ j ∈ d, Ax.normalized c Z q j = x))) (hy : ((∀ j ∈ E, Ax.normalized c Z q j = y))) (ht : ((∀ j ∈ G, Ax.normalized c Z q j = z))) (hg : ((∀ j ∈ g, Ax.normalized c Z q j = 0))) : (Ax.momentSpan (Ax.parameters a c P T s) E) ⊔ (Ax.momentSpan (Ax.parameters a c P T s) G) ≠ ⊤ := by
  intro hs
  have heq := h.extend_constant hz hq he hf he' hf' hx hy ht hg hs
  rw [sup_comm] at hs
  have hfq := h.swap.turn.extend_constant hz hq hf he hf' he' hx ht hy hg hs
  exact h.not_all hz hz' hq hn hx heq hfq hg

theorem same_plane (hq : q ∈ (Ax.good a c P T s)) (hn : q ≠ 0)
    (he : E ⊆ e) (hf : G ⊆ f) (he' : 3 ≤ E.ncard) (hf' : 3 ≤ G.ncard)
    (hx : Constant c T d d q) (hy : Constant c T e E q) (ht : Constant c T f G q) :
    finrank F₃ (Ax.momentSpan (Ax.parameters a c P T s) E) = 2 ∧ (Ax.momentSpan (Ax.parameters a c P T s) E) = (Ax.momentSpan (Ax.parameters a c P T s) G) := by
  obtain ⟨Z,hz,hz',hh,hg,_⟩ := h.last.covered
  rw [h.all,mask_seen] at hh
  have ha {D : Set I} (hu : D ⊆ s) (hv : Disjoint D g) : D ⊆ seen c Z :=
    fun j hj => (hh.ge ⟨hu hj,Set.disjoint_left.mp hv hj⟩).2
  obtain ⟨x,hx⟩ := hx Z hz (ha h.first.out h.part.sw)
  obtain ⟨y,hy⟩ := hy Z hz (ha h.second.out h.part.tw)
  obtain ⟨z,ht⟩ := ht Z hz (ha h.third.out h.part.vw)
  have hg' : ((∀ j ∈ g, Ax.normalized c Z q j = 0)) := by
    intro j hj
    rw [normalized,show trace (c j * Z) = 0 from not_not.mp (hg hj),zero_smul]
  have hl := finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr
    (h.proper_plane hz hz' hq hn he hf he' hf' hx hy ht hg'))
  rw [finrank_top,h.dual_size] at hl
  have hw := h.turn.triple_plane he he'
  have hu := h.turn.turn.triple_plane hf hf'
  have ha : (Ax.momentSpan (Ax.parameters a c P T s) E) = (Ax.momentSpan (Ax.parameters a c P T s) E) ⊔ (Ax.momentSpan (Ax.parameters a c P T s) G) := eq_of_le_of_finrank_le le_sup_left (by omega)
  have hb : (Ax.momentSpan (Ax.parameters a c P T s) G) = (Ax.momentSpan (Ax.parameters a c P T s) E) ⊔ (Ax.momentSpan (Ax.parameters a c P T s) G) := eq_of_le_of_finrank_le le_sup_right (by omega)
  exact ⟨le_antisymm (by rw [ha];omega) hw,ha.trans hb.symm⟩

theorem unique_group (hq : q ∈ (Ax.good a c P T s)) (hn : q ≠ 0)
    (hx : Constant c T d d q) (hy : Constant c T e e q) : False := by
  obtain ⟨G,hG,hG',ht⟩ := h.turn.turn.triple_constant hq
  have hh := (h.same_plane hq hn (Set.Subset.refl e) hG (by rw [h.second.five];decide) hG' hx hy ht).1
  have := h.turn.moment_lower (.inl (Set.Subset.refl e))
  rw [h.second.three,hh] at this
  omega

theorem transfer (hp : p ∈ (Ax.good a c P T s)) (hp' : p ≠ 0) (hd : Constant c T d d p)
    (hq : q ∈ (Ax.good a c P T s)) (hf : G ⊆ f) (ht : Constant c T f G p) : Constant c T f G q := by
  obtain ⟨r,hr,hr',hh⟩ := h.turn.turn.fixed
  have ha : Apart F₃ r p := by
    refine ⟨hr',fun hu => ?_⟩
    obtain ⟨t,rfl⟩ := mem_span_singleton.mp hu
    exact h.swap.turn.unique_group hp hp' hd (hh.smul t)
  have he : F₃ ∙ r ⊔ F₃ ∙ p = (Ax.good a c P T s) := by
    refine eq_of_le_of_finrank_le (sup_le ((span_singleton_le_iff_mem _ _).mpr hr)
      ((span_singleton_le_iff_mem _ _).mpr hp)) ?_
    rw [ha.dim]
    exact h.narrow_good
  obtain ⟨_,hx,_,hy,rfl⟩ := mem_sup.mp (he.ge hq)
  obtain ⟨x,rfl⟩ := mem_span_singleton.mp hx
  obtain ⟨y,rfl⟩ := mem_span_singleton.mp hy
  exact ((hh.subset hf).smul x).add (ht.smul y)

theorem three_triples : ∃ D ⊆ d, ∃ E ⊆ e, ∃ G ⊆ f,
    3 ≤ D.ncard ∧ 3 ≤ E.ncard ∧ 3 ≤ G.ncard ∧ finrank F₃ (Ax.momentSpan (Ax.parameters a c P T s) D) = 2 ∧ (Ax.momentSpan (Ax.parameters a c P T s) D) = (Ax.momentSpan (Ax.parameters a c P T s) E) ∧ (Ax.momentSpan (Ax.parameters a c P T s) D) = (Ax.momentSpan (Ax.parameters a c P T s) G) := by
  obtain ⟨p,hp,hp',hp''⟩ := h.fixed
  obtain ⟨q,hq,hq',hq''⟩ := h.turn.fixed
  obtain ⟨G,hG,hG',ht⟩ := h.turn.turn.triple_constant hp
  obtain ⟨E,hE,hE',hy⟩ := h.turn.triple_constant hp
  obtain ⟨D,hD,hD',hx⟩ := h.triple_constant hq
  have he := h.same_plane hp hp' hE hG hE' hG' hp'' hy ht
  have hd := h.swap.same_plane hq hq' hD hG hD' hG' hq'' hx
    (h.transfer hp hp' hp'' hq hG ht)
  exact ⟨D,hD,E,hE,G,hG,hD',hE',hG',hd.1,hd.2.trans he.2.symm,hd.2⟩

end AxLow

namespace Ax

variable {v w : I → F₃}

theorem missing {J : Space F₃ I} {ν : J} (hν : ν ∈ (momentSpan J t).dualCoannihilator) :
    Disjoint (Function.support ν.val) t := by
  refine Set.disjoint_left.mpr fun j hj ht => hj ?_
  have hu : Function.support (Pi.single j (1 : F₃)) ⊆ t :=
    fun k hk => by_contra fun hn => hk (Pi.single_eq_of_ne (show k ≠ j from fun he => hn (he.symm ▸ ht)) _)
  have he := (Submodule.mem_dualCoannihilator ν).mp hν _
    (mem_moment.mpr ⟨_,hu,rfl⟩)
  simpa only [moment_apply,Pi.single_apply,ite_mul,zero_mul,one_mul,sum_ite_eq',
    mem_univ,ite_true] using he

end Ax

namespace AxLow

variable (h : AxLow a b c Z₀ i P s u T d e f g)
include h

open Ax

theorem impossible : False := by
  obtain ⟨D,hD,E,hE,G,hG,hd,he,hf,hm,hDE,hDG⟩ := h.three_triples
  have hn : (Ax.momentSpan (Ax.parameters a c P T s) D).dualCoannihilator ≠ ⊥ := by
    intro hn
    have := Subspace.finrank_add_finrank_dualCoannihilator_eq (Ax.momentSpan (Ax.parameters a c P T s) D)
    rw [hm,hn,finrank_bot,h.first.dim_j] at this
    omega
  obtain ⟨ν,hν,hν'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have h₁ := missing hν
  have h₂ := missing (show ν ∈ (Ax.momentSpan (Ax.parameters a c P T s) E).dualCoannihilator by rwa [← hDE])
  have h₃ := missing (show ν ∈ (Ax.momentSpan (Ax.parameters a c P T s) G).dualCoannihilator by rwa [← hDG])
  obtain ⟨Z,hz,hz',_,hg,_⟩ := h.last.covered
  have hs : seen a ((h.chart Z) ν) ⊆ (d \ D) ∪ (e \ E) ∪ (f \ G) := by
    rw [h.chart_seen hz ν]
    rintro j ⟨hj,hj'⟩
    rcases h.part.cover.ge (h.all.ge (ν.property.1 hj)) with ((h₀|h₀)|h₀)|h₀
    · exact .inl (.inl ⟨h₀,Set.disjoint_left.mp h₁ hj⟩)
    · exact .inl (.inr ⟨h₀,Set.disjoint_left.mp h₂ hj⟩)
    · exact .inr ⟨h₀,Set.disjoint_left.mp h₃ hj⟩
    exact False.elim (hg h₀ hj')
  have hw : 7 ≤ wt a ((h.chart Z) ν) := by
    have ht := h.weights (h.chart_read hz ν).1
      (show (h.chart Z) ν ≠ 0 from fun hh => hν' (h.chart_inj hz hz' (hh.trans (map_zero _).symm)))
    rcases ht with ht|ht
    · exact ht.1.ge
    omega
  have := hw.trans (Set.ncard_le_ncard hs)
  have := Set.ncard_union_le ((d \ D) ∪ (e \ E)) (f \ G)
  have := Set.ncard_union_le (d \ D) (e \ E)
  have := Set.ncard_sdiff_add_ncard_of_subset hD
  have := Set.ncard_sdiff_add_ncard_of_subset hE
  have := Set.ncard_sdiff_add_ncard_of_subset hG
  have := h.first.five;have := h.second.five;have := h.third.five
  omega

end AxLow

namespace AtAxis

variable (h : AtAxis a b c Z₀ i P s u T)
include h

theorem ten : finrank F₃ (relations a c (byCols P) T s) = 10 := by
  have hh := h.order (show T ≤ perp (byCols P) by rw [perp_cols];exact h.pencil)
  by_contra hn
  have := h.nine
  obtain ⟨_,_,_,_,hl⟩ := h.low_cases (by omega)
  exact hl.impossible

open Ax

variable {v : I → F₃}

theorem input_inj : Function.Injective (Ax.input b s) := by
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.finrank_eq_zero.mp
  have := (Ax.input b s).finrank_range_add_finrank_ker
  rw [actual_dim h.toAtFrame,show finrank F₃ (M F₃) = 9 by
    unfold M;rw [finrank_matrix,finrank_self];decide] at this
  omega

theorem input_all : (Ax.input b s).range = (Ax.dep a c P T s) := by
  refine eq_of_le_of_finrank_le (actual_dep h) ?_
  rw [actual_dim h.toAtFrame]
  have := dep_dim a c P T s
  rw [h.ten,h.outside] at this
  omega

theorem input_at (ht : t ⊆ s) : ((perp (hull b (u \ t)))).map (Ax.input b s) = (Ax.dep a c P T t) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨B,hB,rfl⟩
    exact actual_local h hB
  intro v hv
  obtain ⟨B,rfl⟩ := h.input_all.ge (dep_mono a c P T ht hv)
  have he := supported hv
  rw [input_scope] at he
  refine ⟨B,mem_perp_hull.mpr ?_,rfl⟩
  exact fun j hj => not_not.mp fun hn => hj.2 (he ⟨h.sub hj.1,hn⟩)

theorem input_dim (ht : t ⊆ s) : finrank F₃ ((perp (hull b (u \ t)))) = finrank F₃ (Ax.dep a c P T t) := by
  rw [← h.input_at ht,dim_inj _ _ h.input_inj]

end AtAxis

namespace AtGroup

variable (h : AtGroup a b c Z₀ i P s u T g)
include h

section

open Ax

theorem zone_all : (s \ (u \ g)) = g := by rw [h.all,Set.sdiff_sdiff_cancel_left h.out]

theorem cut_dim (ht : t ⊆ g) : ((readWidth a (byCols P) t)) + finrank F₃ ((perp (hull b (u \ t)))) = t.ncard := by
  rw [h.input_dim (ht.trans h.out)]
  exact local_dim h ht

theorem order_four : ((readWidth a (byCols P) g)) ≤ 4 := by have := h.ten;have := h.a_group;omega

theorem size_cap : g.ncard ≤ 6 := h.zone_all ▸ h.small_zone

theorem site_small (ht : t ⊆ g) : (u \ t)ᶜ.ncard = 3 + t.ncard := by
  rw [h.all]
  have := h.inside
  have := ncard_parts s
  have := ncard_parts (s \ t)
  have := Set.ncard_sdiff_add_ncard_of_subset (ht.trans h.out)
  omega

theorem cut_two (ht : t ⊆ g) (hc : 2 ≤ finrank F₃ ((perp (hull b (u \ t))))) : t.ncard = 6 ∧ t = g := by
  have he := h.cut_dim ht
  have hm := (Set.ncard_mono ht).trans h.size_cap
  have hu := Near.columns_bound (t := (u \ t)) h.formula h.plane h.outer.le
  change 2 * finrank F₃ (leftDirs ((perp (hull b (u \ t))))) ≤ _ at hu
  rw [h.all,Set.sdiff_sdiff_cancel_left (ht.trans h.out)] at hu
  have hl : 2 ≤ finrank F₃ (leftDirs ((perp (hull b (u \ t))))) := by
    apply Nat.le_of_not_gt
    intro hsmall
    have hh := finrank_mono (show ((perp (hull b (u \ t)))) ≤ byCols (leftDirs ((perp (hull b (u \ t))))) from left_min.mp le_rfl)
    rw [cols_dim] at hh
    have := (h.caps.pencil h.formula.cycle (show finrank F₃ (leftDirs ((perp (hull b (u \ t))))) = 1 by exact Nat.le_antisymm (Nat.le_of_lt_succ hsmall) (Nat.pos_of_ne_zero (fun he => by rw [he] at hh;omega)))
      (left_min.mp le_rfl) hc rfl).1.trans (Set.ncard_mono (perp_scope b (u \ t)))
    rw [h.site_small ht] at this
    omega
  rw [← h.all] at hu
  have := h.size_cap
  exact ⟨by omega,Set.eq_of_subset_of_ncard_le ht (by omega)⟩

theorem on_group (hb : B ∈ (perp (hull b (u \ g)))) : ((s ∩ seen b B)) ⊆ g :=
  (input_scope b s B).ge.trans (supported (actual_local h.toAtAxis hb))

theorem site_in (_hb : B ∈ (perp (hull b (u \ g)))) : B ∈ perp (hull b (u \ ((s ∩ seen b B)))) :=
  mem_perp_hull.mpr fun _ hj => not_not.mp fun hn => hj.2 ⟨h.sub hj.1,hn⟩

theorem site_exists (hb : B ∈ (perp (hull b (u \ g)))) (hn : B ≠ 0) : 1 ≤ finrank F₃ (perp (hull b (u \ ((s ∩ seen b B))))) :=
  (finrank_span_singleton hn).ge.trans (finrank_mono ((span_singleton_le_iff_mem _ _).mpr (h.site_in hb)))

theorem site_lower (hb : B ∈ (perp (hull b (u \ g)))) (hn : B ≠ 0) :
    2 * B.rank + 1 ≤ ((s ∩ seen b B)).ncard := by
  have hh : B ∈ image a c P ((s ∩ seen b B)) :=
    ⟨_,(input_scope b s B).le,actual h.toAtFrame B⟩
  have hl := Ax.columns h.plane ((span_singleton_le_iff_mem _ _).mpr hh)
  have he := finrank_mono (cPart_le.mpr ((left_min.mp le_rfl)
    (show B ∈ F₃ ∙ B from mem_span_singleton_self _)))
  rw [cPart_dim] at he
  have := h.cut_dim (h.on_group hb)
  have := h.site_exists hb hn
  omega

theorem split_six (hm : g.ncard = 6) :
    ∃ B ∈ (perp (hull b (u \ g))), ∃ C ∈ (perp (hull b (u \ g))), B.rank = 1 ∧ C.rank = 1 ∧ Apart F₃ B C := by
  have hh : ((active b (perp (hull b (u \ g))))).ncard ≤ 9 := (Set.ncard_mono (perp_scope _ _)).trans
    (by rw [h.site_small (Set.Subset.refl _),hm])
  have hd := h.size_six (by rwa [h.zone_all])
  by_cases he : ((active b (perp (hull b (u \ g))))).ncard = 9
  · have hl := Near.columns_bound (t := (u \ g)) h.formula h.plane h.outer.le
    change 2 * finrank F₃ ((leftDirs (perp (hull b (u \ g))))) ≤ _ at hl
    rw [h.zone_all] at hl
    have := h.order_four
    obtain ⟨Q,hq,hQ⟩ := AtCaps.in_plane (show finrank F₃ ((leftDirs (perp (hull b (u \ g))))) ≤ 2 by omega)
    exact h.caps.split_nine h.formula.cycle hq (left_min.mp hQ) hd rfl he
  obtain ⟨P,Q,hp,hq,hv⟩ := AtCaps.small_square h.formula.cycle (S := (perp (hull b (u \ g)))) (by omega)
  exact h.caps.split h.formula.cycle hp hq hv hd (Set.Subset.refl _) (by omega)

end

theorem second_dyad (hm : g.ncard = 6) (_hb : B ∈ (perp (hull b (u \ g)))) (hn : B ≠ 0) :
    ∃ C ∈ (perp (hull b (u \ g))), C.rank = 1 ∧ Apart F₃ B C := by
  obtain ⟨X,hx,Y,hy,hr,hr',ha⟩ := h.split_six hm
  by_cases hu : X ∈ F₃ ∙ B
  · refine ⟨Y,hy,hr',hn,?_⟩
    have hh := eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr hu)
      (by rw [finrank_span_singleton hn,finrank_span_singleton ha.1])
    exact fun hv => ha.2 (hh.ge hv)
  exact ⟨X,hx,hr,hn,hu⟩

theorem site_five (hb : B ∈ (perp (hull b (u \ g)))) (hr : B.rank = 1) : ((s ∩ seen b B)).ncard ≤ 5 := by
  by_contra! hbig
  have hn : B ≠ 0 := by intro he;rw [he,rank_zero] at hr;omega
  have hl := Set.ncard_mono (h.on_group hb)
  have := h.size_cap
  have hm : g.ncard = 6 := by omega
  obtain ⟨C,hc,hc',ha⟩ := h.second_dyad hm hb hn
  have ht : ((active b (perp (hull b (u \ g))))).ncard ≤ 9 := (Set.ncard_mono (perp_scope _ _)).trans
    (by rw [h.site_small (Set.Subset.refl _),hm])
  have hd := h.size_six (by rwa [h.zone_all])
  have hnp := h.caps.no_pure h.formula.cycle hd ht ha hb hc
  obtain ⟨hp,hq⟩ := split_ranks hnp hb hc hd ha hr hc'
  have hu := h.site_lower hc ha.ne
  have hv := h.site_lower (add_mem hb hc) ha.add_nonzero
  have hw := h.site_lower (sub_mem hb hc) ha.sub_nonzero
  have hh := four_weights (maskList b s) B C
  simp only [wt,mask_seen] at hh
  have := Set.ncard_mono (Set.union_subset (h.on_group hb) (h.on_group hc))
  omega

theorem site_circuit (hb : B ∈ (perp (hull b (u \ g)))) (hr : B.rank = 1) :
    readWidth a (byCols P) ((s ∩ seen b B)) + 1 = ((s ∩ seen b B)).ncard := by
  have hn : B ≠ 0 := by intro he;rw [he,rank_zero] at hr;omega
  have := h.site_exists hb hn
  have := h.cut_dim (h.on_group hb)
  have := h.site_five hb hr
  have := h.cut_two (h.on_group hb)
  omega

theorem site_weight (hb : B ∈ (perp (hull b (u \ g)))) (hr : B.rank = 1) :
    wt b B = 5 ∧ width c (seen b B) = 4 ∧ width a (seen b B) = 4 := by
  have hn : B ≠ 0 := by intro he;rw [he,rank_zero] at hr;omega
  have hs : seen b B ⊆ sᶜ ∪ ((s ∩ seen b B)) := fun _ h => or_iff_not_imp_left.mpr fun hh => ⟨not_not.mp hh,h⟩
  have hm := h.deficiency Set.inter_subset_left hs
  have hc := h.site_circuit hb hr
  have hd := h.caps.dyad_width h.formula.cycle h.length hr
  dsimp only at hd
  have hu : 5 ≤ wt b B := by
    by_cases hi : i ∈ seen b B
    · have hh := h.site_lower hb hn
      have hh' := Set.ncard_mono (show insert i ((s ∩ seen b B)) ⊆ seen b B from
        Set.insert_subset hi Set.inter_subset_right)
      rw [Set.ncard_insert_of_notMem (fun hj => h.pin hj.1)] at hh'
      unfold wt;omega
    exact h.missed _ hn hi
  have := h.formula.cycle.factor_rank B
  unfold wt at *
  omega

theorem site_size (hb : B ∈ (perp (hull b (u \ g)))) (hr : B.rank = 1) :
    ((s ∩ seen b B)).ncard = 3 ∧ ((sᶜ ∩ seen b B)).ncard = 2 ∨ ((s ∩ seen b B)).ncard = 4 ∧ ((sᶜ ∩ seen b B)).ncard = 1 := by
  have hn : B ≠ 0 := by intro he;rw [he,rank_zero] at hr;omega
  have hh : ((s ∩ seen b B)) ∪ ((sᶜ ∩ seen b B)) = seen b B := by grind
  have hd : Disjoint ((s ∩ seen b B)) ((sᶜ ∩ seen b B)) := Set.disjoint_left.mpr fun j hj hj' => hj'.1 hj.1
  obtain ⟨hw,_,ha⟩ := h.site_weight hb hr
  have ht := Set.ncard_union_eq hd
  rw [hh] at ht
  have hl := h.site_lower hb hn
  obtain ⟨p,hp,hp'⟩ := nonzero_of_dim ((cPart_dim B).trans hr).ge
  obtain ⟨q,hq,hq'⟩ := nonzero_of_dim h.line.ge
  have h₁ : dy p q ∈ hull a (seen b B) :=
    (h.formula.cycle.gives (Set.Subset.refl _)).left_space (dy_cols hp _)
  have h₂ : dy p q ∈ hull a sᶜ := by rw [h.inner,perp_cols];exact dy_rows hq _
  have hi := finrank_mono ((span_singleton_le_iff_mem _ _).mpr
    (show dy p q ∈ hull a sᶜ ⊓ hull a (seen b B) from ⟨h₂,h₁⟩))
  rw [finrank_span_singleton (dy_ne hp' hq')] at hi
  have hh := finrank_sup_add_finrank_inf_eq (hull a sᶜ) (hull a (seen b B))
  rw [← hull_union_eq,← width,show sᶜ ∪ seen b B = sᶜ ∪ ((s ∩ seen b B)) by grind,h.add_inner,
    h.inner,perp_cols,rows_dim,h.line,← width,ha] at hh
  have := h.site_circuit hb hr
  rw [h.inner,perp_cols] at hi
  unfold wt at hw
  omega

end AtGroup

structure Ax.Short (b : I → M F₃) (s : Set I) (B : M F₃) : Prop where
  rank : B.rank = 1
  weight : wt b B = 5
  hit : 1 ≤ ((sᶜ ∩ seen b B)).ncard
  miss : ((sᶜ ∩ seen b B)).ncard ≤ 2

theorem AtGroup.dyad_short (h : AtGroup a b c Z₀ i P s u T g) (hb : B ∈ (perp (hull b (u \ g))))
    (hr : B.rank = 1) : (Ax.Short b s B) := by
  have := h.site_size hb hr
  exact ⟨hr,(h.site_weight hb hr).1,by omega,by omega⟩

namespace Ax.Short

omit [Fintype I] in
theorem ne (hb : (Ax.Short b s B)) : B ≠ 0 := by
  intro he
  have := hb.rank
  rw [he,rank_zero] at this
  omega

omit [Fintype I] in
theorem left (hb : (Ax.Short b s B)) : finrank F₃ (cPart B) = 1 := (cPart_dim _).trans hb.rank

omit [Fintype I] in
theorem right (hb : (Ax.Short b s B)) : finrank F₃ (rPart B) = 1 := (rPart_dim _).trans hb.rank

end Ax.Short

namespace AtFrame

variable (h : AtFrame a b c Z₀ i P s u)
include h

theorem product_hit (hj : j ∈ ((sᶜ ∩ seen b B))) : B * Z₀ ≠ 0 := by
  intro he
  have hh := h.formula.cycle.inter_relation (Set.inter_subset_right (s := seen b B)
    (t := seen c Z₀)) ⟨hj.2,h.seen_eq.ge hj.1⟩ he
  rw [width,h.formula.cycle.cycle.right_at_min (by rw [h.rank,h.weight]),rows_dim,
    rPart_dim,h.rank,h.seen_eq,h.inside] at hh
  omega

theorem hits_nonzero (hb : (Ax.Short b s B)) : B * Z₀ ≠ 0 := by
  obtain ⟨_,hj⟩ := (Set.ncard_pos (Set.toFinite _)).mp hb.hit
  exact h.product_hit hj

theorem short_cols (hb : (Ax.Short b s B)) (hc : (Ax.Short b s C)) (ha : Apart F₃ B C) : cPart B ≠ cPart C :=
  h.caps.short_cols h.formula.cycle h.length hb.rank hc.rank hb.weight.le hc.weight.le ha

theorem short_rows (hb : (Ax.Short b s B)) (hc : (Ax.Short b s C)) (ha : Apart F₃ B C) : rPart B ≠ rPart C :=
  h.caps.short_rows h.formula.cycle h.length hb.rank hc.rank hb.weight.le hc.weight.le ha

theorem short_join (hb : (Ax.Short b s B)) (hc : (Ax.Short b s C)) (ha : Apart F₃ B C) :
    9 ≤ (seen b B ∪ seen b C).ncard :=
  h.caps.union_five h.formula.cycle h.length ha hb.rank hc.rank hb.weight hc.weight

theorem hit_apart (hb : (Ax.Short b s B)) (hc : (Ax.Short b s C)) (ha : Apart F₃ B C) :
    Apart F₃ (B * Z₀) (C * Z₀) := by
  refine ⟨h.hits_nonzero hb,fun hh => ?_⟩
  have hd := AtPort.line_disjoint hb.left hc.left (h.short_cols hb hc ha)
  have he : C * Z₀ ∈ byCols (cPart B) ⊓ byCols (cPart C) :=
    ⟨(span_singleton_le_iff_mem _ _).mpr (cols_sends le_rfl (columns B) Z₀) hh,
      cols_sends le_rfl (columns C) Z₀⟩
  exact h.hits_nonzero hc (hd.le_bot he)

theorem through_plane (hb : (Ax.Short b s B)) (hc : (Ax.Short b s C)) (ha : Apart F₃ B C)
    (hl : finrank F₃ L = 2) (hB : B ∈ byCols L) (hC : C ∈ byCols L)
    (hA : A ∈ byCols L) : ((sᶜ ∩ seen b A)) ⊆ ((sᶜ ∩ seen b B ∪ sᶜ ∩ seen b C)) := by
  have hr {X : M F₃} (hx : X ∈ byCols L) : X * Z₀ ∈ rectangle L (normal P) :=
    ⟨cols_sends le_rfl hx _,flip_cols.mp (by
      rw [transpose_mul,h.normal_eq];exact cols_sends le_rfl (flip_cols.mpr (row_space _)) _)⟩
  have hd : finrank F₃ (rectangle L (normal P)) = 2 := by rw [rect_dim hl,h.line]
  have hs := (h.hit_apart hb hc ha).basis hd (hr hB) (hr hC)
  obtain ⟨_,hx,_,hy,he⟩ := mem_sup.mp (hs.ge (hr hA))
  obtain ⟨x,rfl⟩ := mem_span_singleton.mp hx
  obtain ⟨y,rfl⟩ := mem_span_singleton.mp hy
  intro j hj
  by_contra hn
  have he' : (A - (x • B + y • C)) * Z₀ = 0 := by
    rw [Matrix.sub_mul,add_mul,smul_mul_assoc,smul_mul_assoc,he,sub_self]
  apply h.product_hit (j := j) (B := A - (x • B + y • C)) _ he'
  refine ⟨hj.1,?_⟩
  have h₁ : trace (b j * B) = 0 := not_not.mp fun hm => hn (.inl ⟨hj.1,hm⟩)
  have h₂ : trace (b j * C) = 0 := not_not.mp fun hm => hn (.inr ⟨hj.1,hm⟩)
  change trace _ ≠ 0
  rw [Matrix.mul_sub,trace_sub,mul_add,trace_add,mul_smul_comm,mul_smul_comm,trace_smul,
    trace_smul,h₁,h₂,smul_zero,smul_zero,add_zero,sub_zero]
  exact hj.2

theorem two_hit (hb : (Ax.Short b s B)) (hc : (Ax.Short b s C)) (ha : Apart F₃ B C) : 2 ≤ ((sᶜ ∩ seen b B ∪ sᶜ ∩ seen b C)).ncard := by
  have hh {X : M F₃} (ht : ((sᶜ ∩ seen b X)) ⊆ ((sᶜ ∩ seen b B ∪ sᶜ ∩ seen b C))) : X * Z₀ ∈ hull a ((sᶜ ∩ seen b B ∪ sᶜ ∩ seen b C)) := by
    rw [Set.inter_comm] at ht
    exact hull_mono a ht (h.formula.cycle.inter_product (Set.Subset.refl _) h.seen_eq.le)
  have := finrank_mono (sup_le ((span_singleton_le_iff_mem _ _).mpr
    (hh (X := B) Set.subset_union_left))
    ((span_singleton_le_iff_mem _ _).mpr (hh (X := C) Set.subset_union_right)))
  rw [(h.hit_apart hb hc ha).dim] at this
  exact this.trans (width_le a _)

theorem one_common (hb : (Ax.Short b s B)) (hc : (Ax.Short b s C)) (ha : Apart F₃ B C) : (((sᶜ ∩ seen b B)) ∩ ((sᶜ ∩ seen b C))).ncard ≤ 1 := by
  have hw := hb.weight
  have hv := hc.weight
  unfold wt at *
  have := h.short_join hb hc ha
  have := Set.ncard_union_add_ncard_inter (seen b B) (seen b C)
  have := Set.ncard_mono (show ((sᶜ ∩ seen b B)) ∩ ((sᶜ ∩ seen b C)) ⊆ seen b B ∩ seen b C by grind)
  omega

theorem distinct_hits (hb : (Ax.Short b s B)) (hc : (Ax.Short b s C)) (ha : Apart F₃ B C) : ((sᶜ ∩ seen b B)) ≠ ((sᶜ ∩ seen b C)) := by
  intro he
  have hh := h.one_common hb hc ha
  have hu := h.two_hit hb hc ha
  rw [he,Set.inter_self] at hh
  rw [he,Set.union_self] at hu
  omega

theorem three_cost (hb : (Ax.Short b s B)) (hc : (Ax.Short b s C)) (hd : (Ax.Short b s A)) (ha : Apart F₃ B C)
    (hu : Apart F₃ B A) (hv : Apart F₃ C A)
    (hl : finrank F₃ L = 2) (hB : B ∈ byCols L) (hC : C ∈ byCols L) (hA : A ∈ byCols L) :
    (((sᶜ ∩ seen b A)) ∩ ((sᶜ ∩ seen b B))) ∪ (((sᶜ ∩ seen b A)) ∩ ((sᶜ ∩ seen b C))) = ((sᶜ ∩ seen b A)) ∧ ((sᶜ ∩ seen b B)) ∪ ((sᶜ ∩ seen b A)) = ((sᶜ ∩ seen b B ∪ sᶜ ∩ seen b C)) ∧ ((sᶜ ∩ seen b C)) ∪ ((sᶜ ∩ seen b A)) = ((sᶜ ∩ seen b B ∪ sᶜ ∩ seen b C)) := by
  have := h.through_plane hb hc ha hl hB hC hA
  have := h.through_plane hb hd hu hl hB hA hC
  have := h.through_plane hc hd hv hl hC hA hB
  grind

theorem three_hits (hb : (Ax.Short b s B)) (hc : (Ax.Short b s C)) (hd : (Ax.Short b s A)) (ha : Apart F₃ B C)
    (hu : Apart F₃ B A) (hv : Apart F₃ C A)
    (hl : finrank F₃ L = 2) (hB : B ∈ byCols L) (hC : C ∈ byCols L) (hA : A ∈ byCols L) :
    (((sᶜ ∩ seen b B ∪ sᶜ ∩ seen b C)).ncard = 3 ∧ ((sᶜ ∩ seen b B)).ncard + ((sᶜ ∩ seen b C)).ncard + ((sᶜ ∩ seen b A)).ncard = 6) ∨
    (((sᶜ ∩ seen b B ∪ sᶜ ∩ seen b C)).ncard = 2 ∧ ((sᶜ ∩ seen b B)).ncard + ((sᶜ ∩ seen b C)).ncard + ((sᶜ ∩ seen b A)).ncard = 4) := by
  obtain ⟨he,h₁,h₂⟩ := h.three_cost hb hc hd ha hu hv hl hB hC hA
  have hh := Set.ncard_union_le (((sᶜ ∩ seen b A)) ∩ ((sᶜ ∩ seen b B))) (((sᶜ ∩ seen b A)) ∩ ((sᶜ ∩ seen b C)))
  rw [he] at hh
  have hb' := Set.ncard_union_add_ncard_inter ((sᶜ ∩ seen b A)) ((sᶜ ∩ seen b B))
  have hc' := Set.ncard_union_add_ncard_inter ((sᶜ ∩ seen b A)) ((sᶜ ∩ seen b C))
  rw [Set.union_comm,h₁] at hb'
  rw [Set.union_comm,h₂] at hc'
  have := h.two_hit hb hc ha
  have := hb.miss;have := hc.miss;have := hd.miss
  have := Set.ncard_union_add_ncard_inter ((sᶜ ∩ seen b B)) ((sᶜ ∩ seen b C))
  have := h.one_common hb hc ha
  have := h.one_common hd hb hu.symm
  have := h.one_common hd hc hv.symm
  omega

theorem four_hits (hb : (Ax.Short b s B)) (hc : (Ax.Short b s C)) (hd : (Ax.Short b s A)) (hx : (Ax.Short b s X)) (ha : Apart F₃ B C)
    (hu : Apart F₃ B A) (hv : Apart F₃ C A)
    (h₁ : Apart F₃ B X) (h₂ : Apart F₃ C X) (h₃ : Apart F₃ A X)
    (hl : finrank F₃ L = 2) (hB : B ∈ byCols L) (hC : C ∈ byCols L) (hA : A ∈ byCols L)
    (hX : X ∈ byCols L) : False := by
  have he := h.three_hits hb hc hd ha hu hv hl hB hC hA
  have hf := h.three_hits hb hc hx ha h₁ h₂ hl hB hC hX
  have hg := h.three_hits hb hd hx hu h₁ h₃ hl hB hA hX
  have hh := h.three_hits hc hd hx hv h₂ h₃ hl hC hA hX
  obtain ⟨_,he₁,he₂⟩ := h.three_cost hb hc hd ha hu hv hl hB hC hA
  rw [he₁] at hg
  rw [he₂] at hh
  have ht := h.through_plane hb hc ha hl hB hC hX
  have hs := h.through_plane hd hx h₃ hl hA hX hB
  have hu' := h.through_plane hd hx h₃ hl hA hX hC
  have hv' : (((sᶜ ∩ seen b X)) ∩ ((sᶜ ∩ seen b B))) ∪ (((sᶜ ∩ seen b X)) ∩ ((sᶜ ∩ seen b C))) = ((sᶜ ∩ seen b X)) := by grind

  have hk : (((sᶜ ∩ seen b B)) ∩ ((sᶜ ∩ seen b C)) ∩ ((sᶜ ∩ seen b A))).ncard = 0 := by
    have hu₀ := Set.ncard_union_add_ncard_inter (((sᶜ ∩ seen b A)) ∩ ((sᶜ ∩ seen b B))) (((sᶜ ∩ seen b A)) ∩ ((sᶜ ∩ seen b C)))
    rw [show (((sᶜ ∩ seen b A)) ∩ ((sᶜ ∩ seen b B))) ∪ (((sᶜ ∩ seen b A)) ∩ ((sᶜ ∩ seen b C))) = ((sᶜ ∩ seen b A)) by grind,
      show (((sᶜ ∩ seen b A)) ∩ ((sᶜ ∩ seen b B))) ∩ (((sᶜ ∩ seen b A)) ∩ ((sᶜ ∩ seen b C))) = ((sᶜ ∩ seen b B)) ∩ ((sᶜ ∩ seen b C)) ∩ ((sᶜ ∩ seen b A)) by grind] at hu₀
    have := h.one_common hd hb hu.symm
    have := h.one_common hd hc hv.symm
    have := hb.miss;have := hc.miss
    omega
  have ho : ((sᶜ ∩ seen b B)) ∩ ((sᶜ ∩ seen b C)) ⊆ ((sᶜ ∩ seen b X)) := by
    have := (Set.ncard_eq_zero (Set.toFinite _)).mp hk
    intro j hj
    exact (hs hj.1).resolve_left fun he => this.le ⟨hj,he⟩
  have hq : (((sᶜ ∩ seen b X)) ∩ ((sᶜ ∩ seen b B))) ∩ (((sᶜ ∩ seen b X)) ∩ ((sᶜ ∩ seen b C))) = ((sᶜ ∩ seen b B)) ∩ ((sᶜ ∩ seen b C)) := by grind
  have hI := Set.ncard_union_add_ncard_inter (((sᶜ ∩ seen b X)) ∩ ((sᶜ ∩ seen b B))) (((sᶜ ∩ seen b X)) ∩ ((sᶜ ∩ seen b C)))
  rw [hv',hq] at hI
  have := h.one_common hx hb h₁.symm
  have := h.one_common hx hc h₂.symm
  have := Set.ncard_union_add_ncard_inter ((sᶜ ∩ seen b B)) ((sᶜ ∩ seen b C))
  have := hb.miss;have := hc.miss;have := hd.miss;have := hx.miss
  omega

end AtFrame

namespace AtGroup

variable (h : AtGroup a b c Z₀ i P s u T g)
include h

theorem split_hits (hb : B ∈ (perp (hull b (u \ g)))) (hc : C ∈ (perp (hull b (u \ g))))
    (hr : B.rank = 1) (hs : C.rank = 1) (ha : Apart F₃ B C) :
    ((sᶜ ∩ seen b B ∪ sᶜ ∩ seen b C)) = sᶜ ∧ ((s ∩ seen b B)) ∪ ((s ∩ seen b C)) = g ∧ g.ncard = 6 := by
  have hh := h.short_join (h.dyad_short hb hr) (h.dyad_short hc hs) ha
  have he : seen b B ∪ seen b C ⊆ ((sᶜ ∩ seen b B ∪ sᶜ ∩ seen b C)) ∪ (((s ∩ seen b B)) ∪ ((s ∩ seen b C))) := by grind
  have hu := (hh.trans (Set.ncard_mono he)).trans (Set.ncard_union_le _ _)
  have hl : ((sᶜ ∩ seen b B ∪ sᶜ ∩ seen b C)) ⊆ sᶜ := Set.union_subset Set.inter_subset_left Set.inter_subset_left
  have ht := Set.union_subset (h.on_group hb) (h.on_group hc)
  have := Set.ncard_mono hl;have := Set.ncard_mono ht
  have := h.size_cap;have := h.inside
  exact ⟨Set.eq_of_subset_of_ncard_le hl (by omega),Set.eq_of_subset_of_ncard_le ht (by omega),by omega⟩

theorem has_triple (hb : B ∈ (perp (hull b (u \ g)))) (hc : C ∈ (perp (hull b (u \ g))))
    (hr : B.rank = 1) (hs : C.rank = 1) (ha : Apart F₃ B C) :
    ((s ∩ seen b B)).ncard = 3 ∨ ((s ∩ seen b C)).ncard = 3 := by
  have ht := Set.ncard_union_le ((sᶜ ∩ seen b B)) ((sᶜ ∩ seen b C))
  rw [(h.split_hits hb hc hr hs ha).1,h.inside] at ht
  have := h.site_size hb hr
  have := h.site_size hc hs
  omega

theorem triple_pair (hb : B ∈ (perp (hull b (u \ g)))) (hc : C ∈ (perp (hull b (u \ g))))
    (hr : B.rank = 1) (hs : C.rank = 1) (ha : Apart F₃ B C)
    (hd : (Ax.Short b s A)) (hu : Apart F₃ B A) (hv : Apart F₃ C A)
    (hl : finrank F₃ L = 2) (hB : B ∈ byCols L) (hC : C ∈ byCols L) (hA : A ∈ byCols L) :
    ((sᶜ ∩ seen b B)).ncard = 2 ∧ ((sᶜ ∩ seen b C)).ncard = 2 ∧ ((sᶜ ∩ seen b A)).ncard = 2 := by
  have hp := h.dyad_short hb hr
  have hq := h.dyad_short hc hs
  have hh := h.three_hits hp hq hd ha hu hv hl hB hC hA
  rw [(h.split_hits hb hc hr hs ha).1,h.inside] at hh
  have := hp.miss;have := hq.miss;have := hd.miss
  omega

theorem large_four (hm : 5 ≤ g.ncard) : ((readWidth a (byCols P) g)) = 4 := by
  have ht := h.cut_dim (Set.Subset.refl _)
  have := h.order_four
  by_cases hh : 2 ≤ finrank F₃ (perp (hull b (u \ g)))
  · have hl := h.need_four hh
    rw [h.zone_all] at hl
    omega
  omega

theorem chart_sub (hz : Z ∈ T) (hg : g = ((u \ seen (maskList c s) Z))) : (h.chart Z).range ≤ ((omitOn a (byCols P) g)) := by
  rintro _ ⟨v,rfl⟩
  refine ⟨(h.chart_read hz v).1,mem_perp_hull.mpr fun j hj => ?_⟩
  exact not_not.mp fun hk => (hg.le hj).2 ((mask_seen c s Z).ge
    ⟨h.out hj,((h.chart_seen hz v).le hk).2⟩)

theorem large_dim (hm : 5 ≤ g.ncard) : finrank F₃ ((omitOn a (byCols P) g)) = 2 := by
  have hh := read_sum a (byCols P) g
  rw [h.six,h.large_four hm] at hh
  unfold omitOn
  omega

theorem large_chart (hm : 5 ≤ g.ncard) (hz : Z ∈ T) (hz' : Z ≠ 0) (hg : g = ((u \ seen (maskList c s) Z))) :
    (h.chart Z).range = ((omitOn a (byCols P) g)) := by
  refine eq_of_le_of_finrank_le (h.chart_sub hz hg) ?_
  rw [h.chart_rank hz hz',h.large_dim hm]
  have := h.chart_size;have := h.ten;omega

end AtGroup

theorem AtAxis.two_j (h : AtAxis a b c Z₀ i P s u T) : finrank F₃ (Ax.parameters a c P T s) = 2 := by
  obtain ⟨Z,hz,hz',hh⟩ := h.best
  have ht : AtGroup a b c Z₀ i P s u T ((u \ seen (maskList c s) Z)) := ⟨h,_,hz,hz',rfl⟩
  have : u.ncard = 19 := h.all ▸ h.outside
  have hm : 5 ≤ ((u \ seen (maskList c s) Z)).ncard := by omega
  rw [← h.chart_rank hz hz',ht.large_chart hm hz hz' rfl,ht.large_dim hm]

namespace AtAxis

variable (h : AtAxis a b c Z₀ i P s u T)
include h

def charts : Family F₃ := ⨆ X : T, (h.chart X.val).range

theorem chart_le (hz : Z ∈ T) : ((h.chart Z).range) ≤ (h.charts) := le_iSup_of_le (⟨Z,hz⟩ : T) le_rfl

theorem charts_le : (h.charts) ≤ byCols P := by
  apply iSup_le
  rintro X _ ⟨ν,rfl⟩
  exact (h.chart_read X.property ν).1

theorem two_charts (hz : Z ∈ T) (hy : Y ∈ T) (ha : Apart F₃ Z Y) :
    ((h.chart Z).range) ⊔ ((h.chart Y).range) = (h.charts) := by
  refine le_antisymm (sup_le (h.chart_le hz) (h.chart_le hy)) ?_
  apply iSup_le
  rintro ⟨X,hx⟩ _ ⟨ν,rfl⟩
  rw [← ha.basis h.two hz hy] at hx
  obtain ⟨_,hr,_,ht,rfl⟩ := mem_sup.mp hx
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hr
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp ht
  change h.chart (r • Z + t • Y) ν ∈ ((h.chart Z).range) ⊔ ((h.chart Y).range)
  rw [map_add,map_smul,map_smul,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply]
  exact mem_sup.mpr ⟨_,smul_mem _ r (show (h.chart Z) ν ∈ ((h.chart Z).range) from ⟨ν,rfl⟩),
    _,smul_mem _ t (show (h.chart Y) ν ∈ ((h.chart Y).range) from ⟨ν,rfl⟩),rfl⟩

theorem chart_two (hz : Z ∈ T) (hz' : Z ≠ 0) : finrank F₃ ((h.chart Z).range) = 2 :=
  (h.chart_rank hz hz').trans h.two_j

theorem charts_upper : finrank F₃ (h.charts) ≤ 4 := by
  obtain ⟨X,hx,Y,hy,ha⟩ := some_pair h.two.ge
  rw [← h.two_charts hx hy ha]
  exact (dim_join _ _).trans (by rw [h.chart_two hx ha.1,h.chart_two hy ha.ne])

end AtAxis

namespace AtGroup

variable (h : AtGroup a b c Z₀ i P s u T g)
include h

theorem large_omit : 2 ≤ finrank F₃ (omitOn a (h.charts) g) := by
  obtain ⟨Z,hz,hz',hg⟩ := h.word
  have he : ((h.chart Z).range) ≤ omitOn a (h.charts) g := le_inf (h.chart_le hz) ((h.chart_sub hz hg).trans inf_le_right)
  exact (h.chart_two hz hz').ge.trans (finrank_mono he)

theorem chart_seen_all (hl : finrank F₃ (h.charts) ≤ 3) (hx : X ∈ (h.charts))
    (ht : (g ∩ seen a X).Nonempty) : g ∩ seen a X = ((g ∩ active a h.charts)) := by
  obtain ⟨j,hj,hj'⟩ := ht
  have hn : X ∉ omitOn a (h.charts) g := fun hu => hj' (mem_perp_hull.mp hu.2 j hj)
  have he : omitOn a (h.charts) g ⊔ F₃ ∙ X = (h.charts) := by
    refine eq_of_le_of_finrank_le (sup_le inf_le_left ((span_singleton_le_iff_mem _ _).mpr hx)) ?_
    rw [dim_extend hn]
    have := h.large_omit
    omega
  refine Set.Subset.antisymm (Set.inter_subset_inter_right _ (seen_active a hx)) ?_
  rintro k ⟨hk,Y,hy,hy'⟩
  obtain ⟨U,hu,_,hr,rfl⟩ := mem_sup.mp (he.ge hy)
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hr
  refine ⟨hk,fun hz => hy' ?_⟩
  change trace (a k * X) = 0 at hz
  rw [mul_add,mul_smul_comm,trace_add,trace_smul,mem_perp_hull.mp hu.2 k hk,hz,smul_zero,add_zero]

end AtGroup

structure AxPack (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (d e f g : Set I) : Prop
    extends AtAxis a b c Z₀ i P s u T where
  part : Quads u d e f g
  first : AtGroup a b c Z₀ i P s u T d
  second : AtGroup a b c Z₀ i P s u T e
  third : AtGroup a b c Z₀ i P s u T f
  last : AtGroup a b c Z₀ i P s u T g

theorem AtAxis.pack (h : AtAxis a b c Z₀ i P s u T) : ∃ d e f g, AxPack a b c Z₀ i P s u T d e f g := by
  obtain ⟨_,_,_,_,hq,hd,he,hf,hg⟩ := h.four
  exact ⟨_,_,_,_,h,hq,hd,he,hf,hg⟩

namespace AxPack

variable (h : AxPack a b c Z₀ i P s u T d e f g)
include h

theorem roll : AxPack a b c Z₀ i P s u T e f g d :=
  ⟨h.toAtAxis,h.part.perm.1,h.second,h.third,h.last,h.first⟩

theorem swap : AxPack a b c Z₀ i P s u T e d f g :=
  ⟨h.toAtAxis,⟨by rw [Set.union_comm e d,h.part.cover],h.part.st.symm,h.part.tv,h.part.tw,
    h.part.sv,h.part.sw,h.part.vw⟩,h.second,h.first,h.third,h.last⟩

theorem switch : AxPack a b c Z₀ i P s u T d f e g :=
  h.roll.swap.roll.roll.roll

theorem flip : AxPack a b c Z₀ i P s u T d e g f :=
  ⟨h.toAtAxis,h.part.perm.2.2,h.first,h.second,h.last,h.third⟩

theorem total : d.ncard + e.ncard + f.ncard + g.ncard = 19 := by
  rw [h.part.total,h.all,h.outside]

theorem off_first : u \ (d ∪ e) = f ∪ g := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := h.part
  grind

theorem off_last : u \ (f ∪ g) = d ∪ e := h.roll.roll.off_first

theorem two_only (hl : finrank F₃ (h.charts) ≤ 3) : ∃ X ∈ (h.charts), X ≠ 0 ∧ seen a X = ((d ∩ active a h.charts)) ∪ ((e ∩ active a h.charts)) := by
  obtain ⟨Y,hy,hy',hf⟩ := h.third.word
  obtain ⟨Z,hz,hz',hg⟩ := h.last.word
  have hn : ((h.chart Y).range) ⊓ ((h.chart Z).range) ≠ ⊥ := by
    intro hn
    have hh := finrank_sup_add_finrank_inf_eq ((h.chart Y).range) ((h.chart Z).range)
    rw [hn,finrank_bot,h.chart_two hy hy',h.chart_two hz hz'] at hh
    have := finrank_mono (sup_le (h.chart_le hy) (h.chart_le hz))
    omega
  obtain ⟨X,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have hX := h.chart_le hy hx.1
  have hu : seen a X ⊆ d ∪ e := by
    rw [← h.off_last]
    intro j hj
    refine ⟨h.all.ge (h.outer.le (seen_active a (h.charts_le hX) hj)),?_⟩
    rintro (hj'|hj')
    · exact hj (mem_perp_hull.mp (h.third.chart_sub hy hf hx.1).2 _ hj')
    exact hj (mem_perp_hull.mp (h.last.chart_sub hz hg hx.2).2 _ hj')
  have hw : 7 ≤ wt a X := by
    rcases h.weights (h.charts_le hX) hx' with ht|ht
    · exact ht.1.ge
    omega
  unfold wt at hw
  have ht {r t : Set I} (hv : seen a X ⊆ r ∪ t) (hm : t.ncard ≤ 6) : (r ∩ seen a X).Nonempty := by
    by_contra ht
    have := Set.ncard_mono (show seen a X ⊆ t from
      fun _ hh => (hv hh).resolve_left (fun hj => ht ⟨_,hj,hh⟩))
    omega
  have hd := h.first.chart_seen_all hl hX (ht hu h.second.size_cap)
  have he := h.second.chart_seen_all hl hX (ht (hu.trans (Set.union_comm _ _).le) h.first.size_cap)
  refine ⟨X,hX,hx',?_⟩
  rw [← hd,← he,← Set.union_inter_distrib_right,Set.inter_eq_self_of_subset_right hu]

theorem first_lower (hl : finrank F₃ (h.charts) ≤ 3) : 3 ≤ ((d ∩ active a h.charts)).ncard ∧
    (((d ∩ active a h.charts)).ncard + ((e ∩ active a h.charts)).ncard = 7 ∨ 9 ≤ ((d ∩ active a h.charts)).ncard + ((e ∩ active a h.charts)).ncard) := by
  obtain ⟨X,hx,hx',he⟩ := h.two_only hl
  have hw : wt a X = ((d ∩ active a h.charts)).ncard + ((e ∩ active a h.charts)).ncard := by
    rw [wt,he,Set.ncard_union_eq (h.part.st.mono Set.inter_subset_left Set.inter_subset_left)]
  have hx'' := h.charts_le hx
  have hu := (Set.ncard_mono (show ((e ∩ active a h.charts)) ⊆ e from Set.inter_subset_left)).trans h.second.size_cap
  rcases h.weights hx'' hx' with ht|ht
  · obtain ⟨Z,hz,hz',_,hg,_⟩ := h.second.covered
    have hh := h.short_hit hx'' hx' (by omega) hz hz'
    have hm : seen a X ∩ seen c Z ⊆ ((d ∩ active a h.charts)) := fun j hj => (he.le hj.1).resolve_right
      fun ht => hg ht.1 hj.2
    exact ⟨hh.trans (Set.ncard_mono hm),.inl (by omega)⟩
  omega

theorem cross_apart (hB : B ∈ ((perp (hull b (u \ d))))) (hC : C ∈ perp (hull b (u \ e))) (hb : B ≠ 0)
    (hc : C ≠ 0) : Apart F₃ B C := by
  refine ⟨hb,fun hh => ?_⟩
  have hC' : C ∈ ((perp (hull b (u \ d)))) := (span_singleton_le_iff_mem _ _).mpr hB hh
  have he : Function.support (Ax.input b s C) ⊆ ∅ := by
    rw [Ax.input_scope]
    exact fun _ hj => (Set.disjoint_left.mp h.part.st (h.first.on_group hC' hj)
      (h.second.on_group hC hj)).elim
  exact hc (h.input_inj ((show Ax.input b s C = 0 from
    funext fun _ => not_not.mp fun hj => he hj).trans (map_zero _).symm))

theorem kill_first (hx : X ∈ byCols P) (hh : ((seen a X)) ⊆ f ∪ g) : ((perp (hull b (u \ d)))) ≤ byCols (X.mulVecLin.ker) := by
  intro B hB
  apply cPart_le.mp
  apply mul_zero_columns.mp
  apply h.formula.product_disjoint (Set.Subset.refl _)
  intro j hj hj'
  have hu := h.first.on_group hB ⟨h.outer.le (seen_active a hx hj'),hj⟩
  exact Set.disjoint_left.mp (h.part.sv.union_right h.part.sw) hu (hh hj')

theorem pair_kernel (hl : finrank F₃ (h.charts) ≤ 3) :
    ∃ L : Lines F₃, finrank F₃ L = 2 ∧ ((perp (hull b (u \ d)))) ≤ byCols L ∧ (perp (hull b (u \ e))) ≤ byCols L := by
  obtain ⟨X,hx,hx',he⟩ := h.roll.roll.two_only hl
  have hh : ((seen a X)) ⊆ f ∪ g := he.le.trans (Set.union_subset_union Set.inter_subset_left Set.inter_subset_left)
  have := rank_kernel X
  have := rank_nonzero hx'
  obtain ⟨L,hl,hL⟩ := AtCaps.in_plane (show finrank F₃ (X.mulVecLin.ker) ≤ 2 by omega)
  exact ⟨_,hl,(h.kill_first (h.charts_le hx) hh).trans (cols_sub hL),
    (h.swap.kill_first (h.charts_le hx) hh).trans (cols_sub hL)⟩

theorem two_sixes (hl : finrank F₃ (h.charts) ≤ 3) (hd : d.ncard = 6) (he : e.ncard = 6) : False := by
  obtain ⟨L,hL,h₁,h₂⟩ := h.pair_kernel hl
  obtain ⟨B,hB,C,hC,hb,hc,ha⟩ := h.first.split_six hd
  obtain ⟨A,hA,X,hX,hu,hv,ht⟩ := h.second.split_six he
  exact h.four_hits (h.first.dyad_short hB hb) (h.first.dyad_short hC hc)
    (h.second.dyad_short hA hu) (h.second.dyad_short hX hv) ha
    (h.cross_apart hB hA ha.1 ht.1) (h.cross_apart hC hA ha.ne ht.1)
    (h.cross_apart hB hX ha.1 ht.ne) (h.cross_apart hC hX ha.ne ht.ne) ht
    hL (h₁ hB) (h₁ hC) (h₂ hA) (h₂ hX)

theorem first_cap : ((d ∩ active a h.charts)).ncard ≤ d.ncard ∧ d.ncard ≤ 6 :=
  ⟨Set.ncard_mono Set.inter_subset_left,h.first.size_cap⟩

theorem no_three (hl : finrank F₃ (h.charts) ≤ 3) : 4 ≤ ((d ∩ active a h.charts)).ncard := by
  have := h.first_lower hl
  have := h.switch.first_lower hl
  have := h.flip.switch.first_lower hl
  have := h.roll.first_lower hl
  have := h.roll.switch.first_lower hl
  have := h.roll.roll.first_lower hl
  have := h.roll.first_cap
  have := h.roll.roll.first_cap
  have := h.roll.roll.roll.first_cap
  have he : ¬ (e.ncard = 6 ∧ f.ncard = 6) := fun h₀ => h.roll.two_sixes hl h₀.1 h₀.2
  have hf : ¬ (e.ncard = 6 ∧ g.ncard = 6) := fun h₀ => h.roll.switch.two_sixes hl h₀.1 h₀.2
  have hg : ¬ (f.ncard = 6 ∧ g.ncard = 6) := fun h₀ => h.roll.roll.two_sixes hl h₀.1 h₀.2
  omega

theorem full_count (hl : finrank F₃ (h.charts) ≤ 3) :
    (d.ncard = 4 ∨ d.ncard = 5) ∧ ((d ∩ active a h.charts)).ncard = d.ncard := by
  have := h.first_cap.1
  have := h.roll.first_cap.1
  have := h.roll.roll.first_cap.1
  have := h.roll.roll.roll.first_cap.1
  have := h.no_three hl
  have := h.roll.no_three hl
  have := h.roll.roll.no_three hl
  have := h.roll.roll.roll.no_three hl
  have := (h.first_lower hl).2
  have := (h.switch.first_lower hl).2
  have := (h.flip.switch.first_lower hl).2
  have := (h.roll.first_lower hl).2
  have := (h.roll.switch.first_lower hl).2
  have := (h.roll.roll.first_lower hl).2
  have := h.total
  omega

theorem pair_width (hd : d.ncard = 5) (he : e.ncard = 5) : 7 ≤ width b (f ∪ g) := by
  obtain ⟨X,hx,_,hx',hn,Y,hy,hy'⟩ := h.first.covered
  rw [mask_seen] at hx'
  have hu : e ⊆ seen c X := fun j hj =>
    (hx'.ge ⟨h.second.small hj,Set.disjoint_right.mp h.part.st hj⟩).2
  have hh := rank_pair a c (byCols P) (Set.subset_union_left (t := e)) hy hy' hx
    Set.subset_union_right hu hn
  rw [h.first.large_four hd.ge,h.second.large_four he.ge] at hh
  have hv := Ax.dep_dim a c P T (d ∪ e)
  rw [← h.input_dim (Set.union_subset h.first.out h.second.out),h.off_first,
    Set.ncard_union_eq h.part.st,hd,he] at hv
  have := dim_perp_hull b (f ∪ g)
  omega

theorem pair_low (hd : d.ncard = 5) (he : e.ncard = 5) (hx : X ∈ byCols P)
    (ht : ((seen a X)) ⊆ f ∪ g) : X.rank ≤ 1 := by
  have h₁ := h.first.cut_dim (Set.Subset.refl _)
  have h₂ := h.second.cut_dim (Set.Subset.refl _)
  rw [h.first.large_four hd.ge,hd] at h₁
  rw [h.second.large_four he.ge,he] at h₂
  obtain ⟨B,hB,hb⟩ := nonzero_of_dim (A := ((perp (hull b (u \ d))))) (by omega)
  obtain ⟨C,hC,hc⟩ := nonzero_of_dim (A := (perp (hull b (u \ e)))) (by omega)
  have hu := h.kill_first hx ht hB
  have hv := h.swap.kill_first hx ht hC
  have hh := (cPart_dim B).ge.trans (finrank_mono (cPart_le.mpr hu))
  have hh' := (cPart_dim C).ge.trans (finrank_mono (cPart_le.mpr hv))
  have := rank_nonzero hb;have := rank_nonzero hc
  have := rank_kernel X
  by_contra! hbig
  have hr : B.rank = 1 := by omega
  have hs : C.rank = 1 := by omega
  exact h.short_cols (h.first.dyad_short hB hr) (h.second.dyad_short hC hs)
    (h.cross_apart hB hC hb hc)
    ((eq_of_le_of_finrank_le (cPart_le.mpr hu) (by rw [cPart_dim];omega)).trans
      (eq_of_le_of_finrank_le (cPart_le.mpr hv) (by rw [cPart_dim];omega)).symm)

theorem no_pair (hl : finrank F₃ (h.charts) ≤ 3) (hd : d.ncard = 5) (he : e.ncard = 5) : False := by
  obtain ⟨X,hx,hx',hh⟩ := h.roll.roll.two_only hl
  have hf : ((f ∩ active a h.charts)) = f := Set.eq_of_subset_of_ncard_le Set.inter_subset_left
    (h.roll.roll.full_count hl).2.ge
  have hg : ((g ∩ active a h.charts)) = g := Set.eq_of_subset_of_ncard_le Set.inter_subset_left
    (h.roll.roll.roll.full_count hl).2.ge
  rw [hf,hg] at hh
  have hr := Nat.le_antisymm (h.pair_low hd he (h.charts_le hx) hh.le) (rank_nonzero hx')
  have hw : wt a X = 9 := by
    rw [wt,hh,Set.ncard_union_eq h.part.vw]
    have := h.total;omega
  have hu := h.caps.dyad_width h.formula h.length hr
  dsimp only at hu
  have ht := h.formula.factor_rank X
  have hm := hh.symm ▸ h.pair_width hd he
  unfold wt at *
  omega

theorem independent : finrank F₃ (h.charts) = 4 := by
  have := h.charts_upper
  by_contra hn
  have hl : finrank F₃ (h.charts) ≤ 3 := by omega
  have := (h.full_count hl).1
  have := (h.roll.full_count hl).1
  have := (h.roll.roll.full_count hl).1
  have := (h.roll.roll.roll.full_count hl).1
  have := h.total
  by_cases hd : d.ncard = 5
  · by_cases he : e.ncard = 5
    · exact h.no_pair hl hd he
    exact h.switch.no_pair hl hd (by omega)
  exact h.roll.no_pair hl (by omega) (by omega)

end AxPack

end

end Lemmata.MatmulRank23.Ternary
