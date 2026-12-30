module

public import Lemmata.MatmulRank23.Ternary.PrivateAtoms2

/-!
# Constraints on tests supported on the groups (1 of 2)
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

section

variable {Z₀ : M F₃} {d e f g : Set I} {A B C : M F₃} {W : Family F₃}

/- Sg denotes the group together with the zero positions. -/
local notation "Sg" => s \ (u \ g)
/- Vx denotes the pencil orthogonal to the two row and column constraints. -/
local notation "Vx" => rectangle (normal (rPart X)) (normal (cPart Z₀))

structure AtSolo (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (g : Set I) (X Z : M F₃) : Prop
    extends AtGroup a b c Z₀ i P s u T g where
  inside_x : X ∈ (byCols P)
  dyad : X.rank = 1
  five : wt a X = 5
  subset : (seen a X) ⊆ (s \ (u \ g))
  dim : readWidth a (byCols P) (u \ g) = 5
  probe : Z ∈ T
  proj : seen (maskList c s) Z = (u \ g)

namespace AtSolo

variable (h : AtSolo a b c Z₀ i P s u T g X Z)
include h

theorem col : (byCols (cPart X)) ≤ (byCols P) := cols_sub (cPart_le.mpr h.inside_x)

theorem contains : (byCols (cPart X)) ≤ hull c (seen a X) :=
  (h.formula.gives (Set.Subset.refl _)).left_space

theorem small_s : (Sg).ncard ≤ 8 := by
  have hh := h.estimate
  have := h.at_most_three;have := h.zone;have := h.dim
  dsimp only at hh;omega

theorem short : (Sg \ seen a X).ncard ≤ 3 := by
  have := Set.ncard_sdiff_add_ncard_of_subset h.subset
  have := h.small_s;have := h.five;unfold wt at *;omega

theorem fourteen : (s \ seen a X).ncard = 14 := by
  have hh := Set.ncard_sdiff_add_ncard_of_subset (h.subset.trans Set.sdiff_subset)
  have := h.outside;have := h.five;unfold wt at *;omega

theorem west : (u \ g) ⊆ (s \ seen a X) :=
  fun _ hl => ⟨h.sub hl.1,fun hp => (h.subset hp).2 hl⟩

theorem z_seen : s ∩ seen c Z = (u \ g) := (mask_seen _ _ _).symm.trans h.proj

theorem z_in : Z ∈ (perp (hull c (seen a X))) :=
  mem_perp_hull.mpr fun _ hl => by_contra fun hp => (h.subset hl).2 (h.z_seen.le ⟨(h.subset hl).1,hp⟩)

theorem w_dim : finrank F₃ (perp (hull c (seen a X))) = 5 := by
  have := dim_perp_hull c (seen a X)
  have := (h.formula.five_width h.length h.dyad h.five).2
  omega

theorem h_line : finrank F₃ (cPart X) = 1 := (cPart_dim _).trans h.dyad

theorem on_g : ∃ l ∈ (seen a X), l ∈ g := by
  by_contra! hh
  have ht : (seen a X) ⊆ (s \ u) := fun l hl => ⟨(h.subset hl).1,fun hu => (h.subset hl).2 ⟨hu,hh l hl⟩⟩
  have := (Set.ncard_mono ht).trans h.at_most_four
  have := h.five;unfold wt at *;omega

theorem w_on : (perp (hull c (seen a X))) ≤ perp (byCols (cPart X)) := perp_anti h.contains

theorem narrow : finrank F₃ ((perp (hull c (seen a X))) ⊓ perp (byCols P) : Family F₃) ≤ 2 := by
  have he : ((perp (hull c (seen a X))) ⊓ perp (byCols P) : Family F₃) < perp (byCols P) := by
    refine lt_of_le_not_ge inf_le_right fun hs => ?_
    obtain ⟨l,hl,hg⟩ := h.on_g
    obtain ⟨_,_,_,_,_,A,ha,ha'⟩ := h.covered
    exact ha' hg (mem_perp_hull.mp (hs (h.annihilator ha)).1 _ hl)
  have := finrank_lt_finrank_of_lt he
  have := perp_dim (byCols P);have := h.six;omega

theorem point : ∃ p ∈ P, p ∉ cPart X := by
  apply IsConcreteLE.exists_of_lt
  exact lt_of_le_not_ge (cPart_le.mpr h.inside_x) (by
    intro he
    have := finrank_mono he;rw [h.plane,h.h_line] at this;omega)

theorem split (hp : p ∈ P) (hp' : p ∉ cPart X) : cPart X ⊔ F₃ ∙ p = P := by
  refine eq_of_le_of_finrank_eq (sup_le (cPart_le.mpr h.inside_x)
    ((span_singleton_le_iff_mem _ _).mpr hp)) ?_
  rw [dim_extend hp',h.h_line,h.plane]

theorem push (hp : p ∈ P) (hp' : p ∉ cPart X) (x : V F₃) : ∃ A ∈ (perp (hull c (seen a X))), A *ᵥ p = x := by
  have hh : (perp (hull c (seen a X))) ⊓ (evalColumn p).ker ≤ (perp (hull c (seen a X))) ⊓ perp (byCols P) := by
    rintro A ⟨ha,hz⟩
    refine ⟨ha,?_⟩
    rw [perp_cols]
    apply mem_rows.mpr
    intro l
    have hl := sup_le (mul_zero_columns.mp (perp_cols_mul (h.w_on ha) (columns X)))
      ((span_singleton_le_iff_mem _ _).mpr (show p ∈ A.mulVecLin.ker from hz))
    rw [h.split hp hp'] at hl
    exact fun q hq => congrFun (show A *ᵥ q = 0 from hl hq) l
  have he : (perp (hull c (seen a X))).map (evalColumn p) = ⊤ := by
    apply eq_top_of_finrank_eq
    have := (finrank_mono hh).trans h.narrow
    have := dim_map (evalColumn p) (perp (hull c (seen a X)))
    have := Submodule.finrank_le ((perp (hull c (seen a X))).map (evalColumn p))
    have := h.w_dim;rw [dimV] at *;omega
  exact show x ∈ (perp (hull c (seen a X))).map (evalColumn p) from he.ge (Submodule.mem_top)

theorem within : active a (byCols P) ∩ active c (perp (hull c (seen a X))) ⊆ (s \ seen a X) :=
  Set.inter_subset_inter h.outer.le (perp_scope _ _)

theorem detects (he : ∀ A ∈ (byCols P), ∀ B ∈ (perp (hull c (seen a X))), trace (A * Y * B) = 0) : Y = 0 := by
  obtain ⟨p,hp,hp'⟩ := h.point
  ext l m
  obtain ⟨B,hB,hb⟩ := h.push hp hp' (Pi.single m 1)
  have ht := he _ (dy_cols hp (Pi.single l 1)) B hB
  rw [trace_mul_cycle,dy,mul_vecMulVec,hb,trace_mul_comm] at ht
  simpa [trace,Pi.single_apply,ite_mul,mul_ite, Matrix.mul_apply,vecMulVec] using ht

theorem wide_set : width b (s \ seen a X) = 9 := by
  have hh : perp (hull b (s \ seen a X)) = ⊥ := by
    refine eq_bot_iff.mpr fun Y hY => h.detects ?_
    intro A hA B hB
    rw [trace_mul_cycle]
    refine mem_perp'.mp hY _ (hull_mono b ?_
      (h.formula.cycle.cycle.inter_product (seen_active c hB) (seen_active a hA)))
    rw [Set.inter_comm];exact h.within
  have := dim_perp_hull b (s \ seen a X);rw [hh,finrank_bot] at this;omega

omit h in
theorem prod_dot (hh : Formula a b c) (ht : seen a A ∩ seen c B ⊆ t) (he : ∀ Y : M F₃, trace (A * Y * B) = 0) :
    words c t B * words a t A ∈ ann (words b t).range := by
  refine mem_ann.mpr ?_
  rintro _ ⟨V,rfl⟩
  rw [dotProduct_comm,hh.inter_dot ht]
  exact he V

theorem base (ht' : t = (s \ seen a X)) : rawWord a c (byCols P) t Z = ann (words b t).range := by
  have ht : rawWord a c (byCols P) t Z ≤ ann (words b t).range := by
    rintro _ ⟨_,⟨A,hA,rfl⟩,rfl⟩
    rw [scale,LinearMap.mulLeft_apply]
    apply prod_dot h.formula
      ((Set.inter_subset_inter (seen_active a hA) (seen_active c h.z_in)).trans (h.within.trans ht'.ge))
    exact fun Y => mem_perp'.mp (h.annihilator h.probe) _ (cols_sends le_rfl hA Y)
  apply eq_of_le_of_finrank_le ht
  have hh := finrank_map_le (pull (h.west.trans ht'.ge)) (rawWord a c (byCols P) t Z)
  rw [pull_raw,raw_size _ _ (h.z_seen.ge.trans Set.inter_subset_right),h.dim] at hh
  have he := ann_dim (words b t).range
  rw [Set.fintypeCard_eq_ncard,show finrank F₃ (words b t).range = width b t from read_rank _ _,
    ht',h.fourteen,h.wide_set] at he
  subst t; omega

theorem full_aux (ht : t = (s \ seen a X)) : relations a c (byCols P) (perp (hull c (seen a X))) t = ⊤ := by
  let R := relations a c (byCols P) (perp (hull c (seen a X))) t
  have ha : ann (words b t).range ≤ R := by rw [← h.base ht];exact raw_sub _ _ _ _ h.z_in
  have he : (words b t).range ⊓ ann R = ⊥ := by
    refine eq_bot_iff.mpr ?_
    rintro _ ⟨⟨Y,rfl⟩,hY⟩
    have hh : Y = 0 := by
      refine h.detects fun A hA B hB => ?_
      rw [← h.formula.inter_dot ((Set.inter_subset_inter (seen_active a hA) (seen_active c hB)).trans
        (h.within.trans ht.ge))]
      exact mem_ann.mp hY _ (raw_sub a c _ t hB ⟨_,⟨_,hA,rfl⟩,rfl⟩)
    rw [hh,map_zero];exact zero_mem _
  have hs : ann R ≤ (words b t).range := by
    rw [← ann_ann (words b t).range]
    exact fun w hw => mem_ann.mpr fun z hz => mem_ann.mp hw _ (ha hz)
  rw [inf_eq_right.mpr hs] at he
  have := ann_dim R
  rw [he,finrank_bot] at this
  change R = ⊤
  apply eq_top_of_finrank_eq
  rw [finrank_pi];omega

theorem full (ht : t ⊆ (s \ seen a X)) : relations a c (byCols P) (perp (hull c (seen a X))) t = ⊤ := by
  rw [← pull_relations ht,h.full_aux rfl,Submodule.map_top,LinearMap.range_eq_top]
  intro f
  refine ⟨fun k => if h : k.val ∈ t then f ⟨k.val,h⟩ else 0,?_⟩
  ext j
  simp [pull,j.property]

theorem lift {U : M F₃} (hA : A ∈ (byCols (cPart X))) (hu : U ∈ (perp (hull c (seen a X)))) :
    ∃ B ∈ (byCols P), words c (s \ seen a X) Z * words a (s \ seen a X) B = words c (s \ seen a X) U * words a (s \ seen a X) A := by
  have hh (t : Set I) (ht : t = (s \ seen a X)) : words c t U * words a t A ∈ rawWord a c (byCols P) t Z := by
    rw [h.base ht]
    exact prod_dot h.formula
      ((Set.inter_subset_inter (seen_active a (h.col hA)) (seen_active c hu)).trans (h.within.trans ht.ge))
      (fun Y => mem_perp'.mp (h.w_on hu) _ (cols_sends le_rfl hA Y))
  obtain ⟨_,⟨B,hB,rfl⟩,he⟩ := hh _ rfl
  exact ⟨_,hB,he⟩

def supply (a c : I → M F₃) (P : Lines F₃) (t : Set I) (W : Family F₃) (Z A : M F₃) : Family F₃ :=
  (byCols P) ⊓ (rawWord c a W t A).comap ((scale (words c t Z)).comp (words a t))

omit h [Fintype I] in
theorem extract (hb : B ∈ (supply a c P (s \ seen a X) (perp (hull c (seen a X))) Z A)) :
    ∃ U ∈ (perp (hull c (seen a X))), words c (s \ seen a X) Z * words a (s \ seen a X) B = words c (s \ seen a X) U * words a (s \ seen a X) A := by
  obtain ⟨_,⟨U,hu,rfl⟩,he⟩ := hb.2
  exact ⟨_,hu,he.symm.trans (mul_comm _ _)⟩

omit h [Fintype I] in
theorem supply_le : (supply a c P (s \ seen a X) (perp (hull c (seen a X))) Z A) ≤ (byCols P) := inf_le_left

omit h [Fintype I] in
theorem supply_mem {U : M F₃} (hb : B ∈ (byCols P)) (hu : U ∈ (perp (hull c (seen a X))))
    (he : words c (s \ seen a X) Z * words a (s \ seen a X) B = words c (s \ seen a X) U * words a (s \ seen a X) A) : B ∈ (supply a c P (s \ seen a X) (perp (hull c (seen a X))) Z A) :=
  ⟨hb,_,⟨U,hu,rfl⟩,(mul_comm _ _).trans he.symm⟩

theorem own (ha : A ∈ (byCols (cPart X))) : A ∈ (supply a c P (s \ seen a X) (perp (hull c (seen a X))) Z A) := supply_mem (h.col ha) h.z_in rfl

theorem alongside (A : M F₃) : X ∈ (supply a c P (s \ seen a X) (perp (hull c (seen a X))) Z A) := by
  apply supply_mem h.inside_x (zero_mem _)
  rw [map_zero,zero_mul]
  funext l
  exact mul_eq_zero_of_right _ (not_not.mp l.property.2)

theorem swap (ha : A ∈ (byCols (cPart X))) {U : M F₃} (hu : U ∈ (perp (hull c (seen a X)))) :
    ∃ B ∈ (supply a c P (s \ seen a X) (perp (hull c (seen a X))) Z A), words c (s \ seen a X) Z * words a (s \ seen a X) B = words c (s \ seen a X) U * words a (s \ seen a X) A := by
  obtain ⟨B,hB,he⟩ := h.lift ha hu
  exact ⟨_,supply_mem hB hu he,he⟩

section

variable {U V : M F₃}

theorem small_error : finrank F₃ (hull b (Sg \ seen a X)) ≤ 3 := (width_le _ _).trans h.short

theorem error (hb : B ∈ (byCols P)) (hc : C ∈ (byCols P)) (hu : U ∈ (perp (hull c (seen a X)))) (hv : V ∈ (perp (hull c (seen a X))))
    (he : words c (s \ seen a X) Z * words a (s \ seen a X) B = words c (s \ seen a X) U * words a (s \ seen a X) A)
    (he' : words c (s \ seen a X) Z * words a (s \ seen a X) C = words c (s \ seen a X) V * words a (s \ seen a X) A) :
    V * B - U * C ∈ (hull b (Sg \ seen a X)) := by
  rw [h.formula.cycle.cycle.output V B,h.formula.cycle.cycle.output U C,← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ ?_
  intro l _
  rw [← sub_smul]
  by_cases ho : l ∈ (Sg \ seen a X)
  · exact smul_mem _ _ (mem_hull b ho)
  have heq : trace (c l * V) * trace (a l * B) = trace (c l * U) * trace (a l * C) := by
    by_cases hl : l ∈ s
    · by_cases hx : l ∈ (seen a X)
      · rw [mem_perp_hull.mp hu _ hx,mem_perp_hull.mp hv _ hx,zero_mul,zero_mul]
      have ht : l ∈ (u \ g) := by_contra fun hp => ho ⟨⟨hl,hp⟩,hx⟩
      apply mul_left_cancel₀ (show trace (c l * Z) ≠ 0 from (h.z_seen.ge ht).2)
      have e := congrFun he ⟨l,hl,hx⟩
      have e' := congrFun he' ⟨l,hl,hx⟩
      change trace (c l * Z) * trace (a l * B) = trace (c l * U) * trace (a l * A) at e
      change trace (c l * Z) * trace (a l * C) = trace (c l * V) * trace (a l * A) at e'
      rw [mul_left_comm,e,mul_left_comm (trace (c l * Z)),e',mul_left_comm]
    have hn (D : M F₃) (hd : D ∈ (byCols P)) : trace (a l * D) = 0 := by_contra fun hp =>
      hl (h.outer.le (seen_active a hd hp))
    rw [hn _ hb,hn _ hc,mul_zero,mul_zero]
  rw [heq,sub_self,zero_smul];exact zero_mem _

theorem range_error (ha : A ∈ (byCols (cPart X))) (hb : B ∈ (supply a c P (s \ seen a X) (perp (hull c (seen a X))) Z A)) :
    ∃ U ∈ (perp (hull c (seen a X))), ∀ V ∈ (perp (hull c (seen a X))), ∃ C ∈ (supply a c P (s \ seen a X) (perp (hull c (seen a X))) Z A), V * B - U * C ∈ (hull b (Sg \ seen a X)) := by
  obtain ⟨U,hu,he⟩ := extract hb
  refine ⟨U,hu,fun V hv => ?_⟩
  obtain ⟨C,hc,he'⟩ := h.swap ha hv
  exact ⟨_,hc,h.error hb.1 hc.1 hu hv he he'⟩

end

theorem decompose (hp : p ∈ P) (hp' : p ∉ cPart X) (hb : B ∈ (byCols P)) :
    ∃ D ∈ (byCols (cPart X)), ∃ q, B = D + dy p q := by
  rw [← h.split hp hp',cols_sup] at hb
  obtain ⟨D,hD,E,hE,rfl⟩ := Submodule.mem_sup.mp hb
  have hh : E ∈ rectangle (F₃ ∙ p) ⊤ := ⟨hE,mem_rows.mpr fun _ => trivial⟩
  rw [ray_rectangle _ (show p ≠ 0 from fun he => hp' (he.symm ▸ zero_mem _))] at hh
  obtain ⟨q,_,rfl⟩ := hh
  exact ⟨_,hD,q,rfl⟩

theorem separate (hW : (byCols (cPart X)) ≤ W) (hw : W ≤ (byCols P)) (hb : B ∈ (byCols P)) (hb' : B ∉ W) :
    ∃ q, B *ᵥ q ∉ cPart X ∧ ∀ C ∈ W, C *ᵥ q ∈ cPart X := by
  obtain ⟨p,hp,hp'⟩ := h.point
  obtain ⟨D,hD,y,rfl⟩ := h.decompose hp hp' hb
  let L' := W.comap (fan p)
  have hy : y ∉ L' := fun hh => hb' (add_mem (hW hD) hh)
  obtain ⟨q,hq,hq'⟩ : ∃ q ∈ normal L', y ⬝ᵥ q ≠ 0 := by
    by_contra! hh
    exact hy ((normal_normal L').le (normal_mem.mpr hh))
  refine ⟨q,?_,?_⟩
  · rw [add_mulVec,dy,vecMulVec_mulVec]
    intro he
    have hh := sub_mem he (column_value hD q)
    rw [add_sub_cancel_left] at hh
    have ht : (y ⬝ᵥ q) • p ∈ cPart X := by simpa using hh
    exact hp' ((smul_mem_iff _ hq').mp ht)
  intro C hc
  obtain ⟨E,hE,z,rfl⟩ := h.decompose hp hp' (hw hc)
  have hz : z ∈ L' := by
    have ht := sub_mem hc (hW hE)
    rw [add_sub_cancel_left] at ht;exact ht
  rw [add_mulVec,dy,vecMulVec_mulVec,dotProduct_comm z q,normal_mem.mp hq _ hz,
    MulOpposite.op_zero,zero_smul,add_zero]
  exact column_value hE q

theorem kill {U : M F₃} (hu : U ∈ (perp (hull c (seen a X)))) (hx : x ∈ cPart X) : U *ᵥ x = 0 :=
  mul_zero_columns.mp (perp_cols_mul (h.w_on hu) (columns X)) hx

theorem single {U : M F₃} (hu : U ∈ (perp (hull c (seen a X)))) : finrank F₃ (P.map U.mulVecLin) ≤ 1 := by
  have hh : cPart X ≤ P ⊓ U.mulVecLin.ker :=
    le_inf (cPart_le.mpr h.inside_x) (fun _ hx => h.kill hu hx)
  have := finrank_mono hh;have hd := dim_map U.mulVecLin P;rw [h.plane] at hd;rw [h.h_line] at this
  omega

theorem two_error (ha : A ∈ (byCols (cPart X))) (hb : B ∈ (supply a c P (s \ seen a X) (perp (hull c (seen a X))) Z A)) (hp : B *ᵥ p ∉ cPart X) (W : Family F₃)
    (hw : ∀ U ∈ (perp (hull c (seen a X))), ∀ V ∈ (perp (hull c (seen a X))), ∀ C ∈ (supply a c P (s \ seen a X) (perp (hull c (seen a X))) Z A), V * B - U * C ∈ (hull b (Sg \ seen a X)) → V * B - U * C ∈ W) :
    2 ≤ finrank F₃ (W.map (evalColumn p)) := by
  obtain ⟨U,hu,hU⟩ := h.range_error ha hb
  have he : W.map (evalColumn p) ⊔ P.map U.mulVecLin = ⊤ := by
    refine top_unique fun x _ => ?_
    obtain ⟨V,hv,hx⟩ := h.push (column_value (supply_le hb) p) hp x
    obtain ⟨C,hc,hmem⟩ := hU V hv
    refine Submodule.mem_sup.mpr ⟨_,⟨_,hw _ hu _ hv _ hc hmem,rfl⟩,
      _,⟨_,column_value (supply_le hc) p,rfl⟩,?_⟩
    change (V * B - U * C) *ᵥ p + U *ᵥ (C *ᵥ p) = x
    rw [sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,sub_add_cancel,hx]
  have hh := dim_join (W.map (evalColumn p)) (P.map U.mulVecLin)
  rw [he,finrank_top,dimV] at hh
  have ht := hh.trans (Nat.add_le_add (le_refl _) (h.single hu))
  omega

theorem same (ha : A ∈ (byCols (cPart X))) (hb : B ∈ (byCols (cPart X))) (hh : ¬ (supply a c P (s \ seen a X) (perp (hull c (seen a X))) Z A) ≤ (byCols (cPart X))) : (supply a c P (s \ seen a X) (perp (hull c (seen a X))) Z B) ≤ (byCols (cPart X)) ⊔ (supply a c P (s \ seen a X) (perp (hull c (seen a X))) Z A) := by
  by_contra ht
  obtain ⟨D,hd,hD⟩ := IsConcreteLE.not_le_iff_exists.mp ht
  obtain ⟨q,hq,hq'⟩ := h.separate le_sup_left (sup_le h.col supply_le) (supply_le hd) hD
  have he := h.two_error hb hd hq (hull b (Sg \ seen a X)) (by intros;assumption)
  obtain ⟨E,he,hE⟩ := IsConcreteLE.not_le_iff_exists.mp hh
  obtain ⟨p,hp,_⟩ := h.separate le_rfl h.col (supply_le he) hE
  have hk := h.two_error ha he hp ((hull b (Sg \ seen a X)) ⊓ (evalColumn q).ker) (by
    intro U hu V hv C hc hmem
    refine ⟨hmem,?_⟩
    change (V * E - U * C) *ᵥ q = 0
    rw [sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,h.kill hv (hq' _ (mem_sup_right he)),
      h.kill hu (hq' _ (mem_sup_right hc)),sub_zero])
  have := hk.trans (finrank_map_le _ _)
  have := dim_map (evalColumn q) (hull b (Sg \ seen a X))
  have := h.small_error;omega

theorem ten : 10 ≤ ((s \ seen a X) ∩ active a (byCols (cPart X))).ncard := by
  have hc : hull a (active a (byCols (cPart X)))ᶜ ≤ byRows (normal (cPart X)) := by
    rw [← perp_cols]
    exact hull_le.mpr fun _ hj => inactive.mp hj
  have := h.caps.physical h.formula (plane_normal h.h_line) hc
  have he : (s \ seen a X) \ active a (byCols (cPart X)) ⊆ (active a (byCols (cPart X)))ᶜ := Set.inter_subset_right
  have hd : sᶜ ⊆ (active a (byCols (cPart X)))ᶜ := fun _ h' hh => h' (h.outer.le (active_mono _ h.col hh))
  have hs : Disjoint sᶜ ((s \ seen a X) \ active a (byCols (cPart X))) := Set.disjoint_left.mpr fun _ h' hh => h' hh.1.1
  have hh := Set.ncard_mono (Set.union_subset hd he)
  rw [Set.ncard_union_eq hs,h.inside] at hh
  have ht := Set.ncard_sdiff_add_ncard_of_subset (show ((s \ seen a X) ∩ active a (byCols (cPart X))) ⊆ (s \ seen a X) from Set.inter_subset_left)
  rw [show (s \ seen a X) \ ((s \ seen a X) ∩ active a (byCols (cPart X))) = (s \ seen a X) \ active a (byCols (cPart X)) by grind,h.fourteen] at ht
  omega

theorem live (ho : j ∈ (s \ seen a X)) : j ∈ active c (perp (hull c (seen a X))) := by
  by_contra hn
  have ht : relations a c (byCols P) (perp (hull c (seen a X))) {j} ≤ ⊥ := by
    refine iSup_le fun U => iSup_le fun hu => ?_
    rintro _ ⟨_,⟨B,hB,rfl⟩,rfl⟩
    change words c {j} U * words a {j} B = 0
    funext l
    have hl : l.val = j := l.property
    exact mul_eq_zero_of_left (not_not.mp (show l.val ∉ seen c U from
      fun ha => hn (hl ▸ seen_active c hu ha))) _
  have := finrank_mono ht
  rw [h.full (Set.singleton_subset_iff.mpr ho),finrank_top,finrank_pi,
    Set.fintypeCard_eq_ncard,Set.ncard_singleton,finrank_bot] at this
  omega

theorem west_all : ((s \ seen a X) ∩ active a (byCols (cPart X))) ⊆ (u \ g) := by
  rintro j ⟨ho,A,ha,hA⟩
  obtain ⟨U,hu,hU⟩ := h.live ho
  obtain ⟨B,_,he⟩ := h.lift ha hu
  exact h.z_seen.le ⟨ho.1,left_ne_zero_of_mul (fun hh => mul_ne_zero hU hA
    ((congrFun he ⟨j,ho⟩).symm.trans hh))⟩

omit [Fintype I] h in
theorem supported {A : M F₃} (ha : A ∈ (byCols (cPart X))) : (s \ seen a X) ∩ seen a A ⊆ ((s \ seen a X) ∩ active a (byCols (cPart X))) :=
  Set.inter_subset_inter_right _ (seen_active a ha)

theorem z_live (ht : t ⊆ ((s \ seen a X) ∩ active a (byCols (cPart X)))) : t ⊆ seen c Z :=
  ht.trans (h.west_all.trans (h.z_seen.ge.trans Set.inter_subset_right))

theorem line_in (ht : t ⊆ ((s \ seen a X) ∩ active a (byCols (cPart X)))) (hj : t.Nonempty) :
    F₃ ∙ words c t Z ≤ (perp (hull c (seen a X))).map (words c t) ∧ finrank F₃ (F₃ ∙ words c t Z) = 1 := by
  obtain ⟨j,hj⟩ := hj
  exact ⟨(span_singleton_le_iff_mem _ _).mpr ⟨_,h.z_in,rfl⟩,
    finrank_span_singleton (fun he => h.z_live ht hj (congrFun he ⟨j,hj⟩))⟩

theorem read_one (ht : t ⊆ ((s \ seen a X) ∩ active a (byCols (cPart X)))) (hh : readWidth c (perp (hull c (seen a X))) t ≤ 1) :
    t.ncard ≤ readWidth a (byCols P) t := by
  rcases t.eq_empty_or_nonempty with rfl|hj
  · simp
  obtain ⟨hl,hd⟩ := h.line_in ht hj
  have he := eq_of_le_of_finrank_le hl (by rw [hd];exact hh)
  have hv : relations a c (byCols P) (perp (hull c (seen a X))) t ≤ rawWord a c (byCols P) t Z := by
    refine iSup_le fun U => iSup_le fun hu => ?_
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨r,hr⟩ := mem_span_singleton.mp (he.ge ⟨U,hu,rfl⟩)
    rw [scale,LinearMap.mulLeft_apply,← hr,smul_mul_assoc]
    exact smul_mem _ _ ⟨_,hw,rfl⟩
  have := finrank_mono hv
  rw [h.full (ht.trans Set.inter_subset_left),finrank_top,finrank_pi,
    Set.fintypeCard_eq_ncard,raw_size _ _ (h.z_live ht)] at this
  exact this

theorem l_in (ht : t ⊆ ((s \ seen a X) ∩ active a (byCols (cPart X)))) (hu : A ∈ (perp (hull c (seen a X)))) :
    rawWord a c (byCols (cPart X)) t A ≤ rawWord a c (byCols P) t Z := by
  rintro _ ⟨_,⟨B,hb,rfl⟩,rfl⟩
  obtain ⟨C,hc,he⟩ := h.lift hb hu
  exact ⟨_,⟨C,hc,rfl⟩,funext fun k => congrFun he ⟨_,(ht k.property).1⟩⟩

theorem read_two (ht : t ⊆ ((s \ seen a X) ∩ active a (byCols (cPart X)))) (hj : t.Nonempty) (hh : readWidth c (perp (hull c (seen a X))) t ≤ 2) :
    t.ncard + readWidth a (byCols (cPart X)) t ≤ readWidth a (byCols P) t + readWidth a (byCols P) t := by
  by_cases hn : readWidth c (perp (hull c (seen a X))) t ≤ 1
  · exact Nat.add_le_add (h.read_one ht hn) (read_subspace _ _ h.col)
  obtain ⟨hl,hd⟩ := h.line_in ht hj
  obtain ⟨_,⟨U,hu,rfl⟩,hne⟩ := IsConcreteLE.exists_of_lt (lt_of_le_not_ge hl (by
    intro he;exact hn ((finrank_mono he).trans hd.le)))
  have he : F₃ ∙ words c t Z ⊔ F₃ ∙ words c t U = (perp (hull c (seen a X))).map (words c t) := by
    refine eq_of_le_of_finrank_le (sup_le hl ((span_singleton_le_iff_mem _ _).mpr ⟨_,hu,rfl⟩)) ?_
    rw [dim_extend hne,hd];exact hh
  have hv : relations a c (byCols P) (perp (hull c (seen a X))) t ≤ rawWord a c (byCols P) t Z ⊔ rawWord a c (byCols P) t U := by
    refine iSup_le fun V => iSup_le fun hv => ?_
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨x,hx,y,hy,hs⟩ := Submodule.mem_sup.mp (he.ge ⟨V,hv,rfl⟩)
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp hx
    obtain ⟨s',rfl⟩ := mem_span_singleton.mp hy
    rw [scale,LinearMap.mulLeft_apply,← hs,add_mul,smul_mul_assoc,smul_mul_assoc]
    exact Submodule.mem_sup.mpr ⟨_,smul_mem _ _ ⟨_,hw,rfl⟩,_,smul_mem _ _ ⟨_,hw,rfl⟩,rfl⟩
  have hh := finrank_mono hv
  rw [h.full (ht.trans Set.inter_subset_left),finrank_top,finrank_pi,
    Set.fintypeCard_eq_ncard] at hh
  have hm := AtWord.enlarge (scale (words c t U)) (Submodule.map_mono h.col) (h.l_in ht hu)
  rw [raw_size _ _ (h.z_live ht)] at hm
  exact (Nat.add_le_add hh le_rfl).trans hm

theorem three : 3 ≤ readWidth c (perp (hull c (seen a X))) ((s \ seen a X) ∩ active a (byCols (cPart X))) := by
  have ht := Set.nonempty_of_ncard_ne_zero (show ((s \ seen a X) ∩ active a (byCols (cPart X))).ncard ≠ 0 by have := h.ten;omega)
  by_contra! hh
  have hl := h.read_two (Set.Subset.refl _) ht (by omega)
  have hc := (read_mono a (byCols P) h.west_all).trans h.dim.le
  obtain ⟨j,hj⟩ := ht
  have hb : readWidth a (byCols (cPart X)) ((s \ seen a X) ∩ active a (byCols (cPart X))) ≠ 0 := fun he => (read_zero _ _ _).mp he hj hj.2
  have := h.ten;omega

theorem l_dim : finrank F₃ (byCols (cPart X)) = 3 := by rw [cols_dim,h.h_line]

theorem x_ne : X ≠ 0 := by intro he;have := h.dyad;rw [he,rank_zero] at this;omega

omit [Fintype I] h in
theorem x_off (ht : t ⊆ (s \ seen a X)) : X ∈ perp (hull a t) :=
  mem_perp_hull.mpr fun _ hl => not_not.mp (ht hl).2

theorem x_cut (ht : t ⊆ (s \ seen a X)) (hr : 5 ≤ readWidth a (byCols P) t) :
    (byCols P) ⊓ perp (hull a t) ≤ F₃ ∙ X := by
  refine (eq_of_le_of_finrank_le
    ((span_singleton_le_iff_mem X (byCols P ⊓ perp (hull a t))).mpr ⟨h.inside_x,x_off ht⟩) ?_).ge
  rw [finrank_span_singleton h.x_ne]
  have := read_sum a (byCols P) t;have := h.six;omega

theorem many (ht : t ⊆ ((s \ seen a X) ∩ active a (byCols (cPart X)))) (hg : 5 ≤ t.ncard) : 2 ≤ readWidth c (perp (hull c (seen a X))) t := by
  by_contra! hh
  have hc := h.x_cut (ht.trans Set.inter_subset_left) (hg.trans (h.read_one ht (by omega)))
  have ht' : (perp (hull c (seen a X))) ⊓ perp (hull c t) ≤ (perp (hull c (seen a X))) ⊓ perp (hull c ((s \ seen a X) ∩ active a (byCols (cPart X)))) := by
    rintro U ⟨hu,hu'⟩
    refine ⟨hu,mem_perp_hull.mpr ?_⟩
    intro l hl
    obtain ⟨A,hA,ha⟩ := hl.2
    obtain ⟨B,hB,he⟩ := h.lift hA hu
    have hm : B ∈ F₃ ∙ X := by
      refine hc ⟨hB,mem_perp_hull.mpr fun k hk => ?_⟩
      have hh := congrFun he ⟨k,(ht hk).1⟩
      exact (mul_eq_zero.mp (hh.trans (mul_eq_zero_of_left (mem_perp_hull.mp hu' _ hk) _))).resolve_left
        (h.z_live ht hk)
    have ho := (span_singleton_le_iff_mem _ _).mpr (x_off (t := (s \ seen a X)) le_rfl) hm
    exact (mul_eq_zero.mp ((congrFun he ⟨_,hl.1⟩).symm.trans
      (mul_eq_zero_of_right _ (mem_perp_hull.mp ho _ hl.1)))).resolve_right ha
  have := finrank_mono ht'
  have := read_sum c (perp (hull c (seen a X))) ((s \ seen a X) ∩ active a (byCols (cPart X)));have := read_sum c (perp (hull c (seen a X))) t;have := h.three;omega

theorem dispersed (ha : A ∈ (byCols (cPart X))) (hne : A ∉ F₃ ∙ X) : 5 ≤ ((s \ seen a X) ∩ seen a A).ncard := by
  have hh : Apart F₃ X A := ⟨h.x_ne,hne⟩
  have hl := sup_le ((span_singleton_le_iff_mem _ _).mpr (columns _))
    ((span_singleton_le_iff_mem _ _).mpr ha)
  have hs : active a (F₃ ∙ X ⊔ F₃ ∙ A) ⊆ (seen a X) ∪ ((s \ seen a X) ∩ seen a A) := by
    refine (active_join _ _ _).trans ?_
    rw [active_line,active_line]
    exact Set.union_subset Set.subset_union_left fun k hk =>
      or_iff_not_imp_left.mpr fun hn => ⟨⟨h.outer.le (seen_active a (h.col ha) hk),hn⟩,hk⟩
  have := (h.caps.pencil h.formula h.h_line hl hh.dim.ge rfl).1.trans
    ((Set.ncard_mono hs).trans (Set.ncard_union_le _ _))
  have := h.five;unfold wt at *;omega

theorem supply_grows (ha : A ∈ (byCols (cPart X))) :
    readWidth c (perp (hull c (seen a X))) ((s \ seen a X) ∩ seen a A) + 1 ≤ finrank F₃ (supply a c P (s \ seen a X) (perp (hull c (seen a X))) Z A) := by
  have hh : rawWord c a (perp (hull c (seen a X))) ((s \ seen a X) ∩ seen a A) A ≤ rawWord a c (supply a c P (s \ seen a X) (perp (hull c (seen a X))) Z A) ((s \ seen a X) ∩ seen a A) Z := by
    rintro _ ⟨_,⟨U,hu,rfl⟩,rfl⟩
    obtain ⟨B,hb,he⟩ := h.swap ha hu
    refine ⟨_,⟨B,hb,rfl⟩,funext fun l => ?_⟩
    exact (congrFun he ⟨_,l.property.1⟩).trans (mul_comm _ _)
  have ht := finrank_mono hh
  rw [raw_size _ _ Set.inter_subset_right,raw_size _ _ (h.z_live (supported ha))] at ht
  have he : F₃ ∙ X ≤ (supply a c P (s \ seen a X) (perp (hull c (seen a X))) Z A) ⊓ perp (hull a ((s \ seen a X) ∩ seen a A)) :=
    (span_singleton_le_iff_mem _ _).mpr ⟨h.alongside A,x_off Set.inter_subset_left⟩
  have hu := finrank_mono he
  rw [finrank_span_singleton h.x_ne] at hu
  exact (Nat.add_le_add ht hu).trans (read_sum _ _ _).le

theorem slice_grows (ha : A ∈ (byCols (cPart X))) (hn : (((s \ seen a X) ∩ active a (byCols (cPart X))) \ seen a A).Nonempty) :
    readWidth c (perp (hull c (seen a X))) ((s \ seen a X) ∩ seen a A) + 2 ≤ finrank F₃ ((byCols (cPart X) ⊔ supply a c P (s \ seen a X) (perp (hull c (seen a X))) Z A) : Family F₃) := by
  obtain ⟨l,⟨ho,B,hb,hl⟩,hne⟩ := hn
  have hh : (supply a c P (s \ seen a X) (perp (hull c (seen a X))) Z A) < ((byCols (cPart X) ⊔ supply a c P (s \ seen a X) (perp (hull c (seen a X))) Z A) : Family F₃) := by
    refine lt_of_le_not_ge le_sup_right fun he => ?_
    obtain ⟨U,hu,hU⟩ := extract (he (mem_sup_left hb))
    have ht := congrFun hU ⟨l,ho⟩
    exact mul_ne_zero (h.z_live (Set.Subset.refl _) ⟨ho,B,hb,hl⟩) hl
      (ht.trans (mul_eq_zero_of_right _ (not_not.mp hne)))
  have := finrank_lt_finrank_of_lt hh;have := h.supply_grows ha;omega

theorem slice_extra (ha : A ∈ (byCols (cPart X))) (hne : A ∉ F₃ ∙ X) (hn : (((s \ seen a X) ∩ active a (byCols (cPart X))) \ seen a A).Nonempty) :
    ¬ (supply a c P (s \ seen a X) (perp (hull c (seen a X))) Z A) ≤ (byCols (cPart X)) := by
  intro hh
  have ht := h.slice_grows ha hn
  rw [sup_eq_left.mpr hh,h.l_dim] at ht
  have := h.many (supported ha) (h.dispersed ha hne)
  omega

theorem miss_slice (ha : A ∈ (byCols (cPart X))) (hne : A ∉ F₃ ∙ X) :
    readWidth a (byCols (cPart X) ⊔ supply a c P (s \ seen a X) (perp (hull c (seen a X))) Z A) (((s \ seen a X) ∩ active a (byCols (cPart X))) \ seen a A) ≤ 1 := by
  have ht : (supply a c P (s \ seen a X) (perp (hull c (seen a X))) Z A) ≤ (byCols (cPart X) ⊔ supply a c P (s \ seen a X) (perp (hull c (seen a X))) Z A) ⊓ perp (hull a (((s \ seen a X) ∩ active a (byCols (cPart X))) \ seen a A)) := by
    intro B hb
    obtain ⟨U,hu,hU⟩ := extract hb
    refine ⟨mem_sup_right hb,mem_perp_hull.mpr ?_⟩
    intro l hl
    have hh := congrFun hU ⟨_,hl.1.1⟩
    exact (mul_eq_zero.mp (hh.trans (mul_eq_zero_of_right _ (not_not.mp hl.2)))).resolve_left
      (h.z_live (Set.Subset.refl _) hl.1)
  have he : F₃ ∙ X ⊔ F₃ ∙ A ≤ (byCols (cPart X)) ⊓ (supply a c P (s \ seen a X) (perp (hull c (seen a X))) Z A) :=
    sup_le ((span_singleton_le_iff_mem _ _).mpr ⟨columns X,h.alongside A⟩)
      ((span_singleton_le_iff_mem _ _).mpr ⟨ha,h.own ha⟩)
  have hh := finrank_mono he
  rw [(show Apart F₃ X A from ⟨h.x_ne,hne⟩).dim] at hh
  have := finrank_mono ht
  have := finrank_sup_add_finrank_inf_eq (byCols (cPart X)) (supply a c P (s \ seen a X) (perp (hull c (seen a X))) Z A)
  have := read_sum a (byCols (cPart X) ⊔ supply a c P (s \ seen a X) (perp (hull c (seen a X))) Z A) (((s \ seen a X) ∩ active a (byCols (cPart X))) \ seen a A)
  have := h.l_dim;omega

theorem slice_rank (ha : A ∈ (byCols (cPart X))) (hne : A ∉ F₃ ∙ X) (hn : (((s \ seen a X) ∩ active a (byCols (cPart X))) \ seen a A).Nonempty) :
    readWidth c (perp (hull c (seen a X))) (((s \ seen a X) ∩ active a (byCols (cPart X))) \ seen a A) ≤ 1 := by
  have hh : relations c a (perp (hull c (seen a X))) (byCols (cPart X)) (((s \ seen a X) ∩ active a (byCols (cPart X))) \ seen a A) ≤ rawWord a c (byCols (cPart X) ⊔ supply a c P (s \ seen a X) (perp (hull c (seen a X))) Z A) (((s \ seen a X) ∩ active a (byCols (cPart X))) \ seen a A) Z := by
    refine iSup_le fun B => iSup_le fun hb => ?_
    rintro _ ⟨_,⟨U,hu,rfl⟩,rfl⟩
    obtain ⟨C,hc,he⟩ := h.swap hb hu
    refine ⟨_,⟨C,h.same ha hb (h.slice_extra ha hne hn) hc,rfl⟩,funext fun l => ?_⟩
    exact (congrFun he ⟨_,l.property.1.1⟩).trans (mul_comm _ _)
  have he := (AtRead.rel_lower c a (perp (hull c (seen a X))) (byCols (cPart X))
    (show (((s \ seen a X) ∩ active a (byCols (cPart X))) \ seen a A) ⊆ active a (byCols (cPart X)) from fun _ ht => ht.1.2)).trans (finrank_mono hh)
  rw [raw_size _ _ (h.z_live Set.sdiff_subset)] at he
  exact he.trans (h.miss_slice ha hne)

theorem slice_size (ha : A ∈ (byCols (cPart X))) (hne : A ∉ F₃ ∙ X) (hn : (((s \ seen a X) ∩ active a (byCols (cPart X))) \ seen a A).Nonempty) :
    (((s \ seen a X) ∩ active a (byCols (cPart X))) \ seen a A).ncard + finrank F₃ ((byCols (cPart X) ⊔ supply a c P (s \ seen a X) (perp (hull c (seen a X))) Z A) : Family F₃) ≤ 7 := by
  have ht := h.read_one Set.sdiff_subset (h.slice_rank ha hne hn)
  have hv : ((byCols (cPart X) ⊔ supply a c P (s \ seen a X) (perp (hull c (seen a X))) Z A) : Family F₃) ≤ (byCols P) := sup_le h.col supply_le
  have := finrank_mono (inf_le_inf_right (perp (hull a (((s \ seen a X) ∩ active a (byCols (cPart X))) \ seen a A))) hv)
  have := read_sum a (byCols (cPart X) ⊔ supply a c P (s \ seen a X) (perp (hull c (seen a X))) Z A) (((s \ seen a X) ∩ active a (byCols (cPart X))) \ seen a A)
  have := read_sum a (byCols P) (((s \ seen a X) ∩ active a (byCols (cPart X))) \ seen a A)
  have := h.six;have := h.miss_slice ha hne
  omega

theorem maximal (ha : A ∈ (byCols (cPart X))) (hne : A ∉ F₃ ∙ X) (hn : (((s \ seen a X) ∩ active a (byCols (cPart X))) \ seen a A).Nonempty) (hb : B ∈ (byCols (cPart X))) :
    (((s \ seen a X) ∩ active a (byCols (cPart X))) \ seen a A).ncard + finrank F₃ ((byCols (cPart X)) ⊔ (supply a c P (s \ seen a X) (perp (hull c (seen a X))) Z B) : Family F₃) ≤ 7 :=
  (Nat.add_le_add (le_refl _) (finrank_mono (sup_le le_sup_left (h.same ha hb
    (h.slice_extra ha hne hn))))).trans (h.slice_size ha hne hn)

def group (a : I → M F₃) (s : Set I) (X : M F₃) (t : Set I) : Prop :=
  ∃ A ∈ (byCols (cPart X)), A ∉ F₃ ∙ X ∧ t = (((s \ seen a X) ∩ active a (byCols (cPart X))) \ seen a A)

theorem quad_solo : ∃ d e f w, Quads ((s \ seen a X) ∩ active a (byCols (cPart X))) d e f w ∧ group a s X d ∧ group a s X e ∧
    group a s X f ∧ group a s X w := by
  apply quad_outside h.l_dim (columns X) h.x_ne Set.inter_subset_right
    (Set.disjoint_left.mpr fun _ hi => hi.1.2) (group a s X)
  exact fun Y hy hn => ⟨Y,hy,hn,rfl⟩

theorem slice_bound (ht : group a s X t) : t.ncard ≤ 2 := by
  obtain ⟨A,ha,hne,rfl⟩ := ht
  by_contra! hbig
  have hn := Set.nonempty_of_ncard_ne_zero (show (((s \ seen a X) ∩ active a (byCols (cPart X))) \ seen a A).ncard ≠ 0 by omega)
  have hl (v : Set I) (hv : group a s X v) :
      v.ncard ≤ 3 ∧ (0 < v.ncard → readWidth c (perp (hull c (seen a X))) (((s \ seen a X) ∩ active a (byCols (cPart X))) \ v) ≤ 2) := by
    obtain ⟨B,hb,hb',rfl⟩ := hv
    have hh := h.maximal ha hne hn hb
    by_cases hz : (((s \ seen a X) ∩ active a (byCols (cPart X))) \ seen a B).ncard = 0
    · omega
    have := h.slice_grows hb (Set.nonempty_of_ncard_ne_zero hz)
    have := read_mono c (perp (hull c (seen a X))) (show ((s \ seen a X) ∩ active a (byCols (cPart X))) \ (((s \ seen a X) ∩ active a (byCols (cPart X))) \ seen a B) ⊆ (s \ seen a X) ∩ seen a B from
      fun _ h' => ⟨h'.1.1,by_contra fun hp => h'.2 ⟨h'.1,hp⟩⟩)
    have := h.many (supported hb) (h.dispersed hb hb')
    have := h.slice_size hb hb' (Set.nonempty_of_ncard_ne_zero hz)
    omega
  obtain ⟨v,hv,hv',he⟩ := at_read_select h.three
  have hm (w : Set I) (hw : group a s X w) (hpos : 0 < w.ncard) : (w \ (((s \ seen a X) ∩ active a (byCols (cPart X))) \ v)).ncard ≥ 1 := by
    by_contra! hmiss
    have ht : v ⊆ ((s \ seen a X) ∩ active a (byCols (cPart X))) \ w := by
      intro i hi
      refine ⟨hv hi,fun hh => ?_⟩
      have := Set.ncard_mono (show {i} ⊆ w \ (((s \ seen a X) ∩ active a (byCols (cPart X))) \ v) from
        Set.singleton_subset_iff.mpr ⟨hh,fun hn => hn.2 hi⟩)
      rw [Set.ncard_singleton] at this;omega
    have := (read_mono c (perp (hull c (seen a X))) ht).trans ((hl w hw).2 hpos);omega
  obtain ⟨d,e,f,w,hq,hd,he,hf,hw⟩ := h.quad_solo
  have := hq.total;have := h.ten
  have := (hl _ hd).1;have := (hl _ he).1;have := (hl _ hf).1;have := (hl _ hw).1
  have hh := hq.minus (((s \ seen a X) ∩ active a (byCols (cPart X))) \ v)
  rw [Set.sdiff_sdiff_cancel_left hv,hv'] at hh
  have := hm _ hd (by omega);have := hm _ he (by omega);have := hm _ hf (by omega);have := hm _ hw (by omega);omega

theorem impossible : False := by
  obtain ⟨_,_,_,_,hq,hd,he,hf,hw⟩ := h.quad_solo
  have := hq.total;have := h.ten
  have := h.slice_bound hd;have := h.slice_bound he;have := h.slice_bound hf
  have := h.slice_bound hw;omega

end AtSolo

theorem AtGroup.private_five (h : AtGroup a b c Z₀ i P s u T g)
    (hx : X ∈ (byCols P)) (hw : wt a X = 5) (hs : (seen a X) ⊆ Sg) :
    readWidth a (byCols P) (u \ g) = 4 := by
  have hn : X ≠ 0 := by
    obtain ⟨l,hl⟩ := Set.nonempty_of_ncard_ne_zero (show (seen a X).ncard ≠ 0 by unfold wt at hw;omega)
    exact fun he => hl (by rw [he,mul_zero,trace_zero])
  have hr : X.rank = 1 := by
    have := rank_nonzero hn;have := h.formula.weight X;omega
  have hh : F₃ ∙ X ≤ (byCols P) ⊓ perp (hull a (u \ g)) :=
    (span_singleton_le_iff_mem _ _).mpr ⟨hx,mem_perp_hull.mpr
      fun _ hl => by_contra fun hp => (hs hp).2 hl⟩
  have ht := finrank_mono hh;rw [finrank_span_singleton hn] at ht
  have := read_sum a (byCols P) (u \ g);have := h.six;have := h.sizes
  by_contra he
  obtain ⟨Z,hZ,_,hz,_⟩ := h.covered
  exact AtSolo.impossible (show AtSolo a b c Z₀ i P s u T g X Z from ⟨h,hx,hr,hw,hs,by omega,hZ,hz⟩)

namespace AtFrame

variable (h : AtFrame a b c Z₀ i P s u)
include h

theorem b_atom : hull b sᶜ = byCols (cPart Z₀) := by
  rw [← h.seen_eq]
  exact h.formula.cycle.cycle.left_at_min (by rw [h.weight,h.rank])

theorem line_z : finrank F₃ (cPart Z₀) = 1 := (cPart_dim _).trans h.rank

theorem atom_rectangle : rectangle (cPart Z₀) (normal P) = F₃ ∙ Z₀ := by
  have hn : Z₀ ≠ 0 := by intro hz;have := h.rank;rw [hz,rank_zero] at this;omega
  symm
  refine eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr
    ⟨columns Z₀,by rw [h.normal_eq];exact row_space _⟩) ?_
  rw [line_rect h.line_z,h.line,finrank_span_singleton hn]

end AtFrame

/-- On the opposite side of one group the annihilator is already
in the physical block. Multiplying by its defining pencil test lands
in two disjoint column spaces. -/
theorem AtGroup.restrict (h : AtGroup a b c Z₀ i P s u T g) :
    perp (hull a (u \ g)) ≤ byCols P := by
  obtain ⟨Z,hZ,hz,he,_⟩ := h.covered
  have hr := pure_rows h.line h.pencil Z hZ hz
  have hh : rPart Z = normal P :=
    eq_of_le_of_finrank_eq (rPart_le.mpr (h.pencil hZ)) (by rw [rPart_dim,h.line,hr])
  have hc : cPart Z ≠ cPart Z₀ := by
    intro hn
    have ha : Apart F₃ Z Z₀ := ⟨hz,fun ht => h.away (((span_singleton_le_iff_mem _ _).mpr hZ) ht)⟩
    exact ha.symm.2 (h.atom_rectangle.le ⟨hn ▸ columns Z,h.pencil hZ⟩)
  have hd := AtPort.line_disjoint ((cPart_dim _).trans hr) h.line_z hc
  intro A hA
  have hB : Z * A ∈ hull b sᶜ := by
    refine hull_mono _ ?_ (h.formula.cycle.cycle.inter_product (Set.Subset.refl (seen c Z)) (Set.Subset.refl (seen a A)))
    rintro l ⟨hl,hl'⟩ hs
    exact hl' (mem_perp_hull.mp hA _ (he.le ((mask_seen _ _ _).ge ⟨hs,hl⟩)))
  have ha := at_zero_cols (show Z * A = 0 from hd.eq_bot.le
    ⟨cols_sends le_rfl (columns Z) A,h.b_atom.le hB⟩)
  rwa [hh,normal_normal] at ha

structure AtSevenWide (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (g : Set I) (X : M F₃) : Prop
    extends AtGroup a b c Z₀ i P s u T g where
  inside_x : X ∈ (byCols P)
  rank_x : X.rank = 2
  seven : wt a X = 7
  subset : (seen a X) ⊆ (s \ (u \ g))

namespace AtSevenWide

variable (h : AtSevenWide a b c Z₀ i P s u T g X)
include h

theorem h_in : (seen a X) ⊆ s := h.subset.trans Set.sdiff_subset

theorem twelve : (s \ seen a X).ncard = 12 := by
  have hh := Set.ncard_sdiff_add_ncard_of_subset h.h_in
  have := h.outside;have := h.seven;unfold wt at *;omega

theorem line_x : finrank F₃ (normal (rPart X)) = 1 := normal_line ((rPart_dim _).trans h.rank_x)

theorem plane_z : finrank F₃ (normal (cPart Z₀)) = 2 := plane_normal ((cPart_dim _).trans h.rank)

theorem c_large : (byCols P) ≤ hull c (seen a X) := by
  rw [← eq_of_le_of_finrank_eq (cPart_le.mpr h.inside_x)
    (((cPart_dim _).trans h.rank_x).trans h.plane.symm)]
  exact (h.formula.gives (Set.Subset.refl _)).left_space

theorem c_free : width c (seen a X) = 7 := by
  have ht : (byCols P) < hull c (seen a X) := by
    refine lt_of_le_not_ge h.c_large fun he => ?_
    have ht : (seen a X) ⊆ (s \ u) := fun k hk =>
      ⟨h.h_in hk,(h.on_zero (h.h_in hk)).mpr (he (mem_hull c hk))⟩
    have := (Set.ncard_mono ht).trans h.at_most_four
    have := h.seven;unfold wt at *;omega
  have hh := finrank_lt_finrank_of_lt ht
  rw [← width,h.six] at hh
  exact ((width_le _ _).trans h.seven.le).antisymm hh

theorem b_full : hull b (seen a X) = byRows (rPart X) := by
  refine (eq_of_le_of_finrank_le (h.formula.gives (Set.Subset.refl _)).right_space ?_).symm
  rw [← width,rows_dim,rPart_dim,h.rank_x]
  have := h.formula.factor_rank X;have := h.rank_x;have := h.seven;have := h.c_free;omega

theorem restrict : perp (hull a (s \ seen a X)) ≤ byCols P := by
  refine (perp_anti (hull_mono a ?_)).trans h.toAtGroup.restrict
  exact fun _ hl => ⟨h.sub hl.1,fun hs => (h.subset hs).2 hl⟩

theorem west_width : 8 ≤ width a (s \ seen a X) := by
  by_contra! hsmall
  have hd := dim_perp_hull a (s \ seen a X)
  obtain ⟨U,hu,V,hv,hUV⟩ := some_pair (A := perp (hull a (s \ seen a X))) (by omega)
  have hs := sup_le ((span_singleton_le_iff_mem _ _).mpr hu) ((span_singleton_le_iff_mem _ _).mpr hv)
  have hc : active a (F₃ ∙ U ⊔ F₃ ∙ V) ⊆ (seen a X) := by
    have hh := (active_mono a (hs.trans h.restrict)).trans h.outer.le
    have he := (active_mono a hs).trans (perp_scope _ _)
    exact fun _ hl => by_contra fun hp => he hl ⟨hh hl,hp⟩
  have := h.caps.heavy_nine h.formula h.length hUV.dim hc (fun A hA => h.heavy A (h.restrict (hs hA)))
  have := h.seven;unfold wt at *;omega

theorem dim_v : finrank F₃ Vx = 2 := pencil_dim_rows h.line_x h.plane_z

theorem on_t : (active b Vx) ⊆ (s \ seen a X) := by
  have hh : Vx ≤ perp (hull b (seen a X)) := by rw [h.b_full,perp_rows];exact inf_le_left
  have ht : Vx ≤ perp (hull b sᶜ) := by rw [h.b_atom,perp_cols];exact inf_le_right
  have hs := (active_mono _ ht).trans (perp_scope _ _)
  rw [compl_compl] at hs
  exact fun _ hl => ⟨hs hl,((active_mono _ hh).trans (perp_scope _ _)) hl⟩

theorem ten_le : 10 ≤ (active b Vx).ncard :=
  (h.caps.pencil h.formula.cycle h.line_x inf_le_left h.dim_v.ge rfl).1

theorem c_bound : width c (active b Vx) ≤ 7 := by
  have hh := AtRead.triple h.formula.cycle (S := Vx) (W := ⊤) (T := perp (byCols (normal (rPart X))))
    (Set.inter_subset_left.trans Set.inter_subset_left) (Set.Subset.refl _)
    (fun Y hY M _ Z hZ => by
      rw [trace_mul_cycle,perp_cols_mul hZ hY.1,zero_mul,trace_zero])
  rw [read_top] at hh
  have ht := Splice.read_defect a (perp (byCols (normal (rPart X)))) (active b Vx)
  rw [perp_perp] at ht
  have hs := finrank_mono (show hull a (active b Vx) ⊓ byCols (normal (rPart X)) ≤ byCols (normal (rPart X)) from inf_le_right)
  rw [cols_dim,h.line_x] at hs
  have := width_drop a h.on_t
  have := h.twelve;have := h.west_width;omega

theorem true_c : byRows (normal (cPart Z₀)) ≤ hull c (active b Vx) := by
  refine rows_le_iff.mpr ?_
  intro p hp q
  obtain ⟨x,hx,hx'⟩ := nonzero_of_dim h.line_x.ge
  exact (h.formula.cycle.gives (seen_active b (show dy x p ∈ Vx from ⟨dy_cols hx p,dy_rows hp x⟩))).right_space
    (by rw [rPart_dy hx'];exact dy_rows (mem_span_singleton_self _) q)

theorem dim_mate : 2 ≤ finrank F₃ (perp (hull c (active b Vx))) :=
  by have := dim_perp_hull c (active b Vx);have := h.c_bound;omega

theorem mate_in : perp (hull c (active b Vx)) ≤ byCols (cPart Z₀) := by
  have hh := perp_anti h.true_c
  rwa [perp_rows,normal_normal] at hh

theorem home : Z₀ ∈ perp (hull c (active b Vx)) :=
  mem_perp_hull.mpr fun _ hl => by_contra fun hp => h.seen_eq.le hp (h.on_t hl).1

theorem size_mate : 12 ≤ (active c (perp (hull c (active b Vx)))).ncard := by
  let v := active c (perp (hull c (active b Vx)))
  have ht := (h.caps.pencil h.formula.cycle.cycle h.line_z h.mate_in h.dim_mate
    (rfl : _ = v)).2.2 _ h.home h.weight
  by_contra! hsmall
  have hn : v.ncard = 11 := ht.1.antisymm' (by exact Nat.le_of_lt_succ hsmall)
  have hh := ht.2 hn
  have hs : sᶜ ⊆ v := h.seen_eq.ge.trans (seen_active c h.home)
  have hl : perp (hull b v) ≤ byRows (normal (cPart Z₀)) := by
    rw [← perp_cols,← h.b_atom];exact perp_anti (hull_mono b hs)
  have hd := dim_perp_hull b v;rw [hh] at hd
  have := h.caps.heavy_twelve' h.formula.cycle h.length h.plane_z hl (by omega)
    (perp_scope _ _) (fun X hX hn => h.missed X hn fun hi =>
      hi (mem_perp_hull.mp hX _ (hs h.pin)))
  have := h.length;have := ncard_parts v;omega

theorem ten : (active b Vx).ncard = 10 := by
  have := h.size_mate.trans (Set.ncard_mono (perp_scope c (active b Vx)))
  have := h.ten_le;have := ncard_parts (active b Vx);have := h.length;omega

theorem active_mate : active c (perp (hull c (active b Vx))) = (active b Vx)ᶜ :=
  Set.eq_of_subset_of_ncard_le (perp_scope _ _) ((by
    have := h.ten;have := ncard_parts (active b Vx);have := h.length;omega : (active b Vx)ᶜ.ncard ≤ 12).trans h.size_mate)

theorem ranks : width a (active b Vx) = 6 ∧ width c (active b Vx) = 7 :=
  (h.caps.pencil h.formula.cycle h.line_x inf_le_left h.dim_v.ge rfl).2.1 h.ten

theorem mate : ∃ Z ∈ byCols (cPart Z₀), Apart F₃ Z₀ Z ∧ s ∩ seen c Z = (seen a X) ∪ ((s \ seen a X) \ active b Vx) := by
  obtain ⟨Z,hZ,ha⟩ := pair_inside h.dim_mate h.home
    (by intro he;have := h.rank;rw [he,rank_zero] at this;omega)
  have he := dim_perp_hull c (active b Vx)
  have := h.ranks
  have hh := ha.seen_union (by omega) h.home hZ c
  rw [h.active_mate,h.seen_eq] at hh
  refine ⟨_,h.mate_in hZ,ha,Set.Subset.antisymm ?_ ?_⟩
  · intro l hl
    exact or_iff_not_imp_left.mpr fun hn => ⟨⟨hl.1,hn⟩,hh.le (.inr hl.2)⟩
  rintro l (hl|hl)
  · exact ⟨h.h_in hl,(hh.ge (fun ht => (h.on_t ht).2 hl)).resolve_left fun ht => ht (h.h_in hl)⟩
  exact ⟨hl.1.1,(hh.ge hl.2).resolve_left fun ht => ht hl.1.1⟩

theorem others : (sᶜ ∪ ((s \ seen a X) \ active b Vx)) = (seen a X)ᶜ \ (active b Vx) := by
  have hh := h.on_t
  have ht := h.h_in
  ext l
  exact ⟨fun hl => hl.elim (fun hs => ⟨fun hi => hs (ht hi),fun hi => hs (hh hi).1⟩)
    (fun hs => ⟨hs.1.2,hs.2⟩),fun hl => or_iff_not_imp_left.mpr fun hs =>
      ⟨⟨not_not.mp hs,hl.1⟩,hl.2⟩⟩

theorem used : active b (byCols (normal (rPart X))) = (seen a X)ᶜ := by
  have hs : active b (byCols (normal (rPart X))) ⊆ (seen a X)ᶜ := by rw [← perp_rows,← h.b_full];exact perp_scope _ _
  refine Set.Subset.antisymm hs fun l hl => by_contra fun hn => ?_
  have he : hull b (insert l (seen a X)) ≤ (byRows (rPart X)) := by
    refine hull_le.mpr ?_
    rintro _ (rfl|hi)
    · have hh := inactive.mp hn
      rwa [perp_cols,normal_normal] at hh
    exact h.b_full.le (mem_hull b hi)
  have := h.caps.physical h.formula.cycle ((rPart_dim _).trans h.rank_x) he
  rw [Set.ncard_insert_of_notMem hl] at this;have := h.seven;unfold wt at *;omega

theorem width_w {d : Set I} (hd : (byCols (normal (rPart X))) ≤ hull a d) :
    readWidth a (byRows (rPart X)) d + 3 = width a d := by
  have hh := Splice.read_defect a (byRows (rPart X)) d
  rwa [perp_rows,inf_eq_right.mpr hd,cols_dim,h.line_x,Nat.mul_one] at hh

theorem any_y (hY : Y ∈ Vx) (hy : Y ≠ 0) : Y.rank = 1 ∧ (byCols (normal (rPart X))) ≤ hull a (seen b Y) := by
  have hh := rank_le_cols hY.1
  rw [h.line_x] at hh
  have := rank_nonzero hy
  have he := eq_of_le_of_finrank_eq (cPart_le.mpr hY.1) (by rw [cPart_dim,h.line_x];omega)
  exact ⟨by omega,by rw [← he];exact (h.formula.cycle.gives (Set.Subset.refl _)).left_space⟩

theorem w_rank : readWidth a (byRows (rPart X)) (active b Vx) = 3 := by
  obtain ⟨Y,hy,hz⟩ := nonzero_of_dim (A := Vx) (by rw [h.dim_v];decide)
  have := h.width_w ((h.any_y hy hz).2.trans (hull_mono a (seen_active b hy)))
  have := h.ranks;omega

theorem into (hw : W ≤ (byCols (normal (rPart X)))) (ht : active b W ⊆ d) :
    relations a b (byRows (rPart X)) W d ≤ ann (words c d).range := by
  rw [AtRead.swap]
  apply h.formula.cycle.inter_ann hw _ (Set.inter_subset_left.trans ht)
  rw [perp_cols,normal_normal]

theorem cost (hw : W ≤ (byCols (normal (rPart X)))) (ht : active b W ⊆ d) :
    finrank F₃ (relations a b (byRows (rPart X)) W d) + width c d ≤ d.ncard := by
  exact AtRead.cost (h.into hw ht)

theorem pencil_cost : finrank F₃ (relations a b (byRows (rPart X)) Vx (active b Vx)) ≤ 3 := by
  have := h.cost (show Vx ≤ (byCols (normal (rPart X))) from inf_le_left) (Set.Subset.refl _)
  have := h.ranks;have := h.ten;omega

theorem total_cost : finrank F₃ (relations a b (byRows (rPart X)) (byCols (normal (rPart X))) ((seen a X)ᶜ)) ≤ 6 := by
  have := h.cost le_rfl h.used.le
  have := ((h.formula.cycle.computes h.used.le).ruling_width h.line_x).2.1
  have := ncard_parts (seen a X);have := h.length;have := h.seven;unfold wt at *;omega

end AtSevenWide

end

variable {Z₀ : M F₃} {d e f g : Set I} {A B C : M F₃} {W : Family F₃}

/- Vx denotes the pencil orthogonal to the two row and column constraints. -/
local notation "Vx" => rectangle (normal (rPart X)) (normal (cPart Z₀))

namespace AtRead

theorem on_cut (a b : I → M F₃) (S T W : Family F₃) (ht : t ⊆ s)
    (hw : W ≤ T) (hk : t ⊆ (active b W)ᶜ) :
    finrank F₃ (relations a b S T t) + finrank F₃ (relations a b S W (s \ t)) ≤
      finrank F₃ (relations a b S T s) := by
  let f := pull ht
  have hh : relations a b S W s ≤ relations a b S T s ⊓ f.ker := by
    refine iSup_le fun Y => iSup_le fun hy => le_inf (raw_sub _ _ _ _ (hw hy)) ?_
    rintro _ ⟨_,⟨A,hA,rfl⟩,rfl⟩
    refine LinearMap.mem_ker.mpr (funext fun l => ?_)
    exact mul_eq_zero_of_left (by_contra fun hp => hk l.property (seen_active b hy hp)) _
  have := finrank_map_le (pull (show s \ t ⊆ s from Set.sdiff_subset)) (relations a b S W s)
  rw [pull_relations] at this
  have hd := dim_map (pull ht) (relations a b S T s)
  rw [pull_relations] at hd
  exact (Nat.add_le_add_left (this.trans (finrank_mono hh)) _).trans hd.le

end AtRead

namespace AtSevenWide

variable (h : AtSevenWide a b c Z₀ i P s u T g X)
include h

theorem t_sub : (active b Vx) ⊆ ((seen a X)ᶜ) := fun _ hl => (h.on_t hl).2

theorem prod_ceiling : finrank F₃ (relations a b (byRows (rPart X)) (byCols (normal (rPart X))) (active b Vx)) ≤ 4 := by
  let L := (byRows (rPart X)) ⊓ perp (hull a (active b Vx))
  have he : (active b Vx) ⊆ (active a L)ᶜ := fun _ hl hh =>
    perp_scope a (active b Vx) ((active_mono a (show L ≤ perp (hull a (active b Vx)) from inf_le_right)) hh) hl
  have hh := AtRead.on_cut b a (byCols (normal (rPart X))) (byRows (rPart X)) L h.t_sub inf_le_left he
  rw [AtRead.swap,AtRead.swap b a (byCols (normal (rPart X))) L,AtRead.swap b a (byCols (normal (rPart X))) (byRows (rPart X))] at hh
  have ht := AtRead.rel_lower (t := ((seen a X)ᶜ) \ (active b Vx)) a b L (byCols (normal (rPart X))) (Set.sdiff_subset.trans h.used.ge)
  have hl := read_drop a (byRows (rPart X)) ((seen a X)ᶜ) (active b Vx)
  have hr := Splice.read_defect a (byRows (rPart X)) ((seen a X)ᶜ)
  have hd := finrank_mono (show hull a ((seen a X)ᶜ) ⊓ perp (byRows (rPart X)) ≤ perp (byRows (rPart X)) from inf_le_right)
  rw [perp_rows,cols_dim,h.line_x] at hd
  rw [perp_rows] at hr
  have := h.west_width.trans (width_mono a (show (s \ seen a X) ⊆ ((seen a X)ᶜ) from fun _ hv => hv.2))
  have := h.total_cost;have := h.w_rank
  unfold L at *
  omega

theorem lift_prod (he : 3 ≤ readWidth a (byRows (rPart X)) (sᶜ ∪ ((s \ seen a X) \ active b Vx))) : finrank F₃ (relations a b (byRows (rPart X)) (byCols (normal (rPart X))) ((seen a X)ᶜ)) = 6 := by
  have hv : Vx ≤ (byCols (normal (rPart X))) := inf_le_left
  have h' : (sᶜ ∪ ((s \ seen a X) \ active b Vx)) ⊆ ((seen a X)ᶜ) := h.others.le.trans Set.sdiff_subset
  have hh := AtRead.on_cut a b (byRows (rPart X)) (byCols (normal (rPart X))) Vx h' hv (h.others.le.trans fun _ hl => hl.2)
  rw [show ((seen a X)ᶜ) \ (sᶜ ∪ ((s \ seen a X) \ active b Vx)) = (active b Vx) by rw [h.others,Set.sdiff_sdiff_cancel_left h.t_sub]] at hh
  have := AtRead.rel_lower a b (byRows (rPart X)) Vx (Set.Subset.refl _)
  have := AtRead.rel_lower a b (byRows (rPart X)) (byCols (normal (rPart X))) (h'.trans h.used.ge)
  have := h.total_cost;have := h.w_rank;omega

end AtSevenWide

structure AtSevenCell (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (g : Set I) (X : M F₃) (d : Set I) : Prop
    extends AtSevenWide a b c Z₀ i P s u T g X where
  target : 3 ≤ readWidth a (byRows (rPart X)) (sᶜ ∪ ((s \ seen a X) \ active b (rectangle (normal (rPart X)) (normal (cPart Z₀)))))
  pole : ∃ Y ∈ (rectangle (normal (rPart X)) (normal (cPart Z₀))), Y ≠ 0 ∧ d = (active b (rectangle (normal (rPart X)) (normal (cPart Z₀)))) \ seen b Y

namespace AtSevenWide

variable (h : AtSevenWide a b c Z₀ i P s u T g X)
include h

theorem cells (ht : 3 ≤ readWidth a (byRows (rPart X)) (sᶜ ∪ ((s \ seen a X) \ active b Vx))) :
    ∃ d e f v, Quads (active b Vx) d e f v ∧ AtSevenCell a b c Z₀ i P s u T g X d ∧
      AtSevenCell a b c Z₀ i P s u T g X e ∧ AtSevenCell a b c Z₀ i P s u T g X f ∧
      AtSevenCell a b c Z₀ i P s u T g X v := by
  obtain ⟨A,hA,B,hB,hAB⟩ := some_pair h.dim_v.ge
  exact ⟨_,_,_,_,quad b A B (hAB.seen_union h.dim_v hA hB b),
    ⟨h,ht,A,hA,hAB.1,rfl⟩,⟨h,ht,B,hB,hAB.ne,rfl⟩,
    ⟨h,ht,_,add_mem hA hB,hAB.add_nonzero,rfl⟩,⟨h,ht,_,sub_mem hA hB,hAB.sub_nonzero,rfl⟩⟩

end AtSevenWide

namespace AtSevenCell

variable (h : AtSevenCell a b c Z₀ i P s u T g X d)
include h

theorem inside_d : d ⊆ (active b Vx) := by obtain ⟨_,_,_,he⟩ := h.pole;exact he.le.trans Set.sdiff_subset

theorem group_rank : readWidth a (byRows (rPart X)) d + readWidth a (byRows (rPart X)) ((active b Vx) \ d) ≤ 3 := by
  obtain ⟨A,hA,hA',rfl⟩ := h.pole
  obtain ⟨B,hB,hAB⟩ := pair_inside h.dim_v.ge hA hA'
  have hu := hAB.seen_union h.dim_v hA hB b
  rw [Set.sdiff_sdiff_cancel_left (seen_active b hA)]
  exact (rank_pair a b (byRows (rPart X)) Set.sdiff_subset hB
    (fun _ hl => (hu.ge hl.1).resolve_left hl.2) hA (seen_active b hA)
      (Set.Subset.refl _) (fun _ hl => hl.2)).trans h.pencil_cost

theorem through : (byCols (normal (rPart X))) ≤ hull a ((active b Vx) \ d) := by
  obtain ⟨Y,hY,hy,rfl⟩ := h.pole
  rw [Set.sdiff_sdiff_cancel_left (seen_active b hY)]
  exact (h.any_y hY hy).2

theorem size_options :
    (d.ncard = 5 ∧ width a ((active b Vx) \ d) = 4) ∨ (d.ncard = 3 ∧ width a ((active b Vx) \ d) = 5) ∨
    (d.ncard ≤ 1 ∧ width a ((active b Vx) \ d) = 6) := by
  have hh := Set.ncard_sdiff_add_ncard_of_subset h.inside_d
  rw [h.ten] at hh
  have hd := width_mono a (show ((active b Vx) \ d) ⊆ (active b Vx) from Set.sdiff_subset)
  rw [h.ranks.1] at hd
  obtain ⟨Y,hY,hy,rfl⟩ := h.pole
  rw [Set.sdiff_sdiff_cancel_left (seen_active b hY)] at hh hd ⊢
  have ht := h.caps.dyad_width h.formula.cycle h.length (h.any_y hY hy).1
  have := h.missed Y hy (fun hi => h.pin (h.on_t (seen_active b hY hi)).1)
  unfold wt at *;dsimp only at ht;omega

theorem rank_exact : readWidth a (byRows (rPart X)) d + width a ((active b Vx) \ d) = 6 := by
  have ht := read_union a (byRows (rPart X)) ((active b Vx) \ d) d
  rw [Set.sdiff_union_of_subset h.inside_d,h.w_rank] at ht
  have := h.width_w h.through
  have := h.group_rank;omega

theorem larger (he : e ⊆ d) :
    (6 ≤ ((active b Vx) \ d).ncard + e.ncard → 5 ≤ width a ((active b Vx) \ d) + readWidth a (byRows (rPart X)) e) ∧
    (8 ≤ ((active b Vx) \ d).ncard + e.ncard → 6 ≤ width a ((active b Vx) \ d) + readWidth a (byRows (rPart X)) e) := by
  have hu := h.through.trans (hull_mono a (Set.subset_union_left (t := e)))
  have ht := h.caps.third h.formula h.length h.line_x hu
  rw [Set.ncard_union_eq (Set.disjoint_left.mpr fun _ hl he' => hl.2 (he he'))] at ht
  have := read_union a (byRows (rPart X)) ((active b Vx) \ d) e
  have := h.width_w h.through
  have := h.width_w hu
  omega

theorem above (he : e ⊆ d) (he' : e.Nonempty) : 1 ≤ readWidth a (byRows (rPart X)) e ∨ d.ncard ≤ 1 := by
  have := h.larger he;have := h.size_options;have := he'.ncard_pos
  have := Set.ncard_sdiff_add_ncard_of_subset h.inside_d;have := h.ten;omega

theorem cut_cost (hd : 2 ≤ d.ncard) (hY : Y ∈ (byCols (normal (rPart X)))) (hp : (d \ seen b Y).Nonempty)
    (hm : (d ∩ seen b Y).Nonempty) : readWidth a (byRows (rPart X)) d < finrank F₃ (relations a b (byRows (rPart X)) (byCols (normal (rPart X))) d) := by
  let e := d \ seen b Y
  let f := d \ e
  have he : e ⊆ d := Set.sdiff_subset
  have hf : f ⊆ d := Set.sdiff_subset
  have hfe : f = d ∩ seen b Y := by ext;unfold f e;grind
  have hh := AtRead.on_cut a b (byRows (rPart X)) (byCols (normal (rPart X))) (F₃ ∙ Y) he ((span_singleton_le_iff_mem _ _).mpr hY)
    (by rw [active_line];exact fun _ hl => hl.2)
  have := AtRead.rel_lower a b (byRows (rPart X)) (byCols (normal (rPart X))) (he.trans (h.inside_d.trans (h.t_sub.trans h.used.ge)))
  have ht := AtRead.rel_lower a b (byRows (rPart X)) (F₃ ∙ Y) (show f ⊆ active b (F₃ ∙ Y) by
    rw [hfe,active_line];exact Set.inter_subset_right)
  have := h.larger he;have := h.larger hf
  have := h.above he hp;have := h.above hf (by rw [hfe];exact hm)
  have := Set.ncard_sdiff_add_ncard_of_subset h.inside_d;have := h.ten
  have := h.size_options;have := h.rank_exact
  have heq : f.ncard + e.ncard = d.ncard := Set.ncard_sdiff_add_ncard_of_subset he
  unfold f at *;omega

theorem same (hd : 2 ≤ d.ncard) (hl : finrank F₃ (relations a b (byRows (rPart X)) (byCols (normal (rPart X))) d) ≤ readWidth a (byRows (rPart X)) d) :
    readWidth b (byCols (normal (rPart X))) d ≤ 1 := by
  obtain ⟨j,hj⟩ := Set.nonempty_of_ncard_ne_zero (show d.ncard ≠ 0 by omega)
  let W := (byCols (normal (rPart X))) ⊓ perp (hull b {j})
  have hv : readWidth b W (d \ {j}) = 0 := by
    refine (read_zero _ _ _).mpr ?_
    rintro k hk ⟨Y,hY,hy⟩
    exact (h.cut_cost hd hY.1 ⟨j,hj,fun hh => hh (mem_perp_hull.mp hY.2 _ rfl)⟩ ⟨k,hk.1,hy⟩).not_ge hl
  have := read_drop b (byCols (normal (rPart X))) d {j}
  have := (read_le b (byCols (normal (rPart X))) {j}).trans (Set.ncard_singleton _).le
  unfold W at hv;omega

theorem focus_in (hd : 2 ≤ d.ncard) (hl : finrank F₃ (relations a b (byRows (rPart X)) (byCols (normal (rPart X))) d) ≤ readWidth a (byRows (rPart X)) d) :
    ∃ Q : Lines F₃, finrank F₃ Q = 1 ∧ (focus c ((seen a X)ᶜ) d) ≤ byCols Q := by
  let V := (byCols (normal (rPart X))) ⊓ perp (hull b d)
  have he : active b V ⊆ ((seen a X)ᶜ) \ d :=
    Set.subset_inter ((active_mono _ inf_le_left).trans h.used.le)
      ((active_mono _ inf_le_right).trans (perp_scope _ _))
  have hd' : 2 ≤ finrank F₃ V := by
    have hh := read_sum b (byCols (normal (rPart X))) d
    rw [cols_dim,h.line_x] at hh
    have := h.same hd hl
    unfold V;omega
  have hr : 2 ≤ finrank F₃ (rightDirs V) := by
    have hi : V ≤ rectangle (normal (rPart X)) (rightDirs V) := le_inf inf_le_left (right_min.mp le_rfl)
    have hu := hd'.trans (finrank_mono hi)
    rw [line_rect h.line_x] at hu
    exact hu
  have hh := perp_anti (h.formula.cycle.computes he).right_dirs
  rw [perp_rows] at hh
  have hn := normal_dim (rightDirs V)
  have hf := h.lift_prod h.target
  have hv := AtRead.lower (h.into le_rfl h.used.le) (h.inside_d.trans h.t_sub)
  have := ncard_parts (seen a X);have := h.seven;have := h.length;have := Near.twenty_two h.formula
  have := h.size_options;have := h.rank_exact
  have hu : 2 ≤ finrank F₃ (focus c ((seen a X)ᶜ) d) := by unfold wt at *;omega
  have hp := hu.trans (finrank_mono hh)
  rw [cols_dim] at hp
  exact ⟨normal (rightDirs V),by have hn' : finrank F₃ (normal (rightDirs V)) ≤ 1 := Nat.le_of_add_le_add_left ((Nat.add_le_add_right hr _).trans hn.le)
                                 omega,hh⟩

theorem extra (hd : 2 ≤ d.ncard) : readWidth a (byRows (rPart X)) d < finrank F₃ (relations a b (byRows (rPart X)) (byCols (normal (rPart X))) d) := by
  by_contra! hl
  obtain ⟨Q,hq,hw⟩ := h.focus_in hd hl
  have hh := AtRead.lower (h.into le_rfl h.used.le) (h.inside_d.trans h.t_sub)
  have ht := ncard_parts (seen a X);have hs := h.seven;unfold wt at hs
  have := h.length;have := h.lift_prod h.target
  have := h.size_options;have := h.rank_exact
  have hl' : 2 ≤ finrank F₃ (focus c ((seen a X)ᶜ) d) := by omega
  have hb : active c (focus c ((seen a X)ᶜ) d) ⊆ (seen a X) ∪ d := by
    have hu := focus_scope c ((seen a X)ᶜ) d
    rwa [compl_compl] at hu
  have hu := (Set.ncard_mono hb).trans (Set.ncard_union_le (seen a X) d)
  have hr : finrank F₃ (focus c ((seen a X)ᶜ) d) ≤ 2 := by
    by_contra! hn
    have he := eq_of_le_of_finrank_le hw (by rw [cols_dim,hq];omega)
    have hz : hull c (active c (focus c ((seen a X)ᶜ) d))ᶜ ≤ byRows (normal Q) := by
      rw [← perp_cols,← he];exact hull_le.mpr fun _ hj => inactive.mp hj
    have := h.caps.physical h.formula.cycle.cycle (plane_normal hq) hz
    have := ncard_parts (active c (focus c ((seen a X)ᶜ) d));have := Near.twenty_two h.formula;omega
  have hc := h.caps.pencil h.formula.cycle.cycle hq hw hl' rfl
  have ht' : (active c (focus c ((seen a X)ᶜ) d)).ncard = 10 := by omega
  have h₀ := (hc.2.1 ht').1
  have he := Set.eq_of_subset_of_ncard_le hb ((Set.ncard_union_le (seen a X) d).trans (by omega))
  rw [he] at h₀
  have h₁ := eq_of_le_of_finrank_le (hull_mono b (Set.subset_union_left (s := (seen a X)) (t := d)))
    (by rw [h.b_full,rows_dim,rPart_dim,h.rank_x];exact h₀.le)
  have h₂ := h.caps.physical h.formula.cycle ((rPart_dim _).trans h.rank_x) (h₁.symm.trans h.b_full).le
  rw [he] at ht';omega

theorem separate (hd : d ⊆ t) (ht : t ⊆ (active b Vx)) :
    finrank F₃ (relations a b (byRows (rPart X)) (byCols (normal (rPart X))) d) + finrank F₃ (relations a b (byRows (rPart X)) (byCols (normal (rPart X))) (t \ d)) ≤
      finrank F₃ (relations a b (byRows (rPart X)) (byCols (normal (rPart X))) t) := by
  let L := (byRows (rPart X)) ⊓ perp (hull a d)
  have he : L.map (words a ((active b Vx) \ d)) = (byRows (rPart X)).map (words a ((active b Vx) \ d)) := by
    refine eq_of_le_of_finrank_le (Submodule.map_mono inf_le_left) ?_
    have hl := read_drop a (byRows (rPart X)) (active b Vx) d
    have := h.group_rank;have := h.w_rank
    change readWidth a (byRows (rPart X)) ((active b Vx) \ d) ≤ readWidth a L ((active b Vx) \ d)
    unfold L;omega
  have hp : relations a b L (byCols (normal (rPart X))) ((active b Vx) \ d) = relations a b (byRows (rPart X)) (byCols (normal (rPart X))) ((active b Vx) \ d) := by
    simp only [relations,rawWord,he]
  have hs : t \ d ⊆ ((active b Vx) \ d) := Set.sdiff_subset_sdiff ht (Set.Subset.refl _)
  have hk : d ⊆ (active a L)ᶜ := fun _ h' ha =>
    perp_scope a d ((active_mono a (show L ≤ perp (hull a d) from inf_le_right)) ha) h'
  have hu := AtRead.on_cut b a (byCols (normal (rPart X))) (byRows (rPart X)) L hd inf_le_left hk
  rw [AtRead.swap,AtRead.swap b a (byCols (normal (rPart X))) L,AtRead.swap b a (byCols (normal (rPart X))) (byRows (rPart X)) t,← pull_relations hs,hp,pull_relations] at hu
  exact hu

theorem lower : d.ncard ≤ 2 * finrank F₃ (relations a b (byRows (rPart X)) (byCols (normal (rPart X))) d) + 1 ∧
    (2 ≤ d.ncard → d.ncard + 1 ≤ 2 * finrank F₃ (relations a b (byRows (rPart X)) (byCols (normal (rPart X))) d)) := by
  by_cases hd : 2 ≤ d.ncard
  · have := h.extra hd;have := h.size_options;have := h.rank_exact;omega
  omega

end AtSevenCell

namespace AtSevenWide

variable (h : AtSevenWide a b c Z₀ i P s u T g X)
include h

theorem outer_rank : readWidth a (byRows (rPart X)) (sᶜ ∪ ((s \ seen a X) \ active b Vx)) ≤ 2 := by
  by_contra! hlarge
  obtain ⟨d,e,f,v,hq,hd,he,hf,hv⟩ := h.cells hlarge
  have hh : e ⊆ (active b Vx) \ d := fun _ hl => ⟨he.inside_d hl,Set.disjoint_left.mp hq.st.symm hl⟩
  have ht : f ⊆ ((active b Vx) \ d) \ e := fun _ hl =>
    ⟨⟨hf.inside_d hl,Set.disjoint_left.mp hq.sv.symm hl⟩,Set.disjoint_left.mp hq.tv.symm hl⟩
  have hu : v ⊆ (((active b Vx) \ d) \ e) \ f := fun _ hl =>
    ⟨⟨⟨hv.inside_d hl,Set.disjoint_left.mp hq.sw.symm hl⟩,Set.disjoint_left.mp hq.tw.symm hl⟩,
      Set.disjoint_left.mp hq.vw.symm hl⟩
  have h₁ := hd.separate hd.inside_d (Set.Subset.refl _)
  have h₂ := he.separate hh Set.sdiff_subset
  have h₃ := hf.separate ht (Set.sdiff_subset.trans Set.sdiff_subset)
  have h₄ := hv.separate hu (Set.sdiff_subset.trans (Set.sdiff_subset.trans Set.sdiff_subset))
  have := h.prod_ceiling
  have := h.ten;have := hq.total
  have := hd.lower;have := he.lower;have := hf.lower;have := hv.lower
  have := hd.size_options;have := he.size_options;have := hf.size_options;have := hv.size_options
  omega

theorem misses : (rectangle P (rPart X)) ≤ perp (hull a (sᶜ ∪ ((s \ seen a X) \ active b Vx))) := by
  have hh : (byRows (rPart X)) ⊓ perp (hull a (sᶜ ∪ ((s \ seen a X) \ active b Vx))) ≤ (byRows (rPart X)) ⊓ perp (hull a sᶜ) :=
    inf_le_inf_left _ (perp_anti (hull_mono _ Set.subset_union_left))
  rw [h.inner,perp_perp,inf_comm (byRows (rPart X)) (byCols P)] at hh
  have he := eq_of_le_of_finrank_le (show _ ≤ (rectangle P (rPart X)) from hh) (by
    rw [rect_dim h.plane,rPart_dim,h.rank_x]
    have ht := read_sum a (byRows (rPart X)) (sᶜ ∪ ((s \ seen a X) \ active b Vx))
    rw [rows_dim,rPart_dim,h.rank_x] at ht
    have := h.outer_rank;omega)
  exact he.ge.trans inf_le_right

end AtSevenWide

structure AtSevenRay (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (g : Set I) (X Z : M F₃) (L : Lines F₃) : Prop
    extends AtSevenWide a b c Z₀ i P s u T g X where
  z_col : Z ∈ byCols (cPart Z₀)
  z_out : Z ∉ perp (byCols P)
  z_seen : s ∩ seen c Z = (seen a X) ∪ ((s \ seen a X) \ active b (rectangle (normal (rPart X)) (normal (cPart Z₀))))
  l_dim : finrank F₃ L = 1
  l_in : L ≤ P
  z_on : Z ∈ perp (byCols L)

theorem AtSevenWide.ray (h : AtSevenWide a b c Z₀ i P s u T g X) :
    ∃ Z L, AtSevenRay a b c Z₀ i P s u T g X Z L := by
  obtain ⟨Z,hZ,ha,he⟩ := h.mate
  have hn : Z ∉ perp (byCols P) := by
    intro ht
    rw [perp_cols] at ht
    exact ha.2 (h.atom_rectangle.le ⟨hZ,ht⟩)
  have hl := rank_le_cols hZ
  rw [h.line_z] at hl
  have hm := finrank_sup_add_finrank_inf_eq P (normal (rPart Z))
  have hd := normal_dim (rPart Z)
  rw [rPart_dim] at hd
  have ht := Submodule.finrank_le (P ⊔ normal (rPart Z))
  rw [dimV] at ht
  obtain ⟨p,hp,hp0⟩ := nonzero_of_dim (A := P ⊓ normal (rPart Z)) (by have := h.plane;omega)
  refine ⟨Z,F₃ ∙ p,h,hZ,hn,he,finrank_span_singleton hp0,
    (span_singleton_le_iff_mem _ _).mpr hp.1,?_⟩
  have hv := perp_anti (cols_sub ((span_singleton_le_iff_mem _ _).mpr hp.2))
  rw [perp_cols,normal_normal] at hv
  exact hv (row_space _)

namespace AtSevenRay

variable (h : AtSevenRay a b c Z₀ i P s u T g X Z L)
include h

theorem h_live : (seen a X) ⊆ seen c Z := fun _ hl => (h.z_seen.ge (Or.inl hl)).2

theorem hits_only (ha : A ∈ (rectangle P (rPart X))) : seen a A ∩ seen c Z ⊆ (seen a X) := by
  rintro l ⟨hl,hl'⟩
  have ht := h.z_seen.le ⟨h.outer.le (seen_active a ha.1 hl),hl'⟩
  exact ht.resolve_right fun ho => hl (mem_perp_hull.mp (h.misses ha) _ (Or.inr ho))

theorem v_sub : (rectangle L (rPart X)) ≤ (rectangle P (rPart X)) := inf_le_inf_right _ (cols_sub h.l_in)

theorem rel : rawWord a c (rectangle L (rPart X)) (seen a X) Z ≤ (ann (words b (seen a X)).range) := by
  refine le_trans (raw_sub _ _ _ _ (mem_span_singleton_self Z))
    (h.formula.inter_ann (P := L) inf_le_left ((span_singleton_le_iff_mem _ _).mpr h.z_on) ?_)
  rw [active_line]
  rintro l ⟨⟨A,ha,hl⟩,hl'⟩
  exact h.hits_only (h.v_sub ha) ⟨hl,hl'⟩

theorem one_rel : finrank F₃ (ann (words b (seen a X)).range) = 1 := by
  have hh := ann_dim (words b (seen a X)).range
  rw [show finrank F₃ (words b (seen a X)).range = width b (seen a X) from read_rank _ _,
    width,h.b_full,rows_dim,rPart_dim,h.rank_x,Set.fintypeCard_eq_ncard] at hh
  have := h.seven;unfold wt at *;omega

theorem null_a : ∃ A ∈ (rectangle L (rPart X)), A ≠ 0 ∧ A ∈ perp (hull a (seen a X)) := by
  have hh := finrank_mono h.rel
  rw [raw_size a (rectangle L (rPart X)) h.h_live,h.one_rel] at hh
  have ht := read_sum a (rectangle L (rPart X)) (seen a X)
  rw [pencil_dim_rows h.l_dim ((rPart_dim _).trans h.rank_x)] at ht
  obtain ⟨A,hA,hA'⟩ := nonzero_of_dim (A := (rectangle L (rPart X)) ⊓ perp (hull a (seen a X))) (by omega)
  exact ⟨_,hA.1,hA',hA.2⟩

omit [Fintype I] h in
theorem some_y (hY : Y ∈ (perp (hull b (s \ seen a X)))) : s ∩ seen b Y ⊆ (seen a X) := by
  rintro l ⟨hl,hl'⟩
  exact by_contra fun hn => hl' (mem_perp_hull.mp hY _ ⟨hl,hn⟩)

theorem new_test : ∃ B ∈ (rectangle P (rPart X)), Z * B ≠ 0 ∧ ∀ Y ∈ (perp (hull b (s \ seen a X))), B * Y = 0 := by
  obtain ⟨A,hA,hA',ha⟩ := h.null_a
  have hh : ∀ Y ∈ (perp (hull b (s \ seen a X))), A * Y = 0 := by
    intro Y hy
    refine h.formula.product_disjoint (Set.Subset.refl _) ?_
    intro k hk hk'
    have hm := h.outer.le (seen_active a (h.v_sub hA).1 hk')
    exact hk' (mem_perp_hull.mp ha _ (some_y hy ⟨hm,hk⟩))
  obtain ⟨q,hq,hq'⟩ : ∃ q ∈ P, Z *ᵥ q ≠ 0 := by
    by_contra! hzero
    apply h.z_out
    rw [perp_cols]
    exact mem_rows.mpr fun k p hp => congrFun (hzero p hp) k
  obtain ⟨p,hp,hp'⟩ := nonzero_of_dim (A := rPart A) (by rw [rPart_dim];exact rank_nonzero hA')
  refine ⟨dy q p,⟨dy_cols hq _,dy_rows (rPart_le.mpr hA.2 hp) _⟩,?_,?_⟩
  · rw [dy,mul_vecMulVec]
    exact dy_ne hq' hp'
  intro Y hy
  exact perp_cols_mul (P := normal (rPart A)) (by
    rw [perp_cols,normal_normal];exact dy_rows hp _) (at_zero_cols (hh _ hy))

theorem off_h : ∃ B ∈ hull b ((seen a X) \ active b (perp (hull b (s \ seen a X)))), B ≠ 0 ∧ B ∈ byCols (cPart Z₀) := by
  obtain ⟨A,ha,hA,hm⟩ := h.new_test
  refine ⟨Z * A,?_,hA,cols_sends le_rfl h.z_col A⟩
  refine hull_mono _ ?_ (h.formula.cycle.cycle.inter_product (Set.Subset.refl _) (Set.Subset.refl _))
  rintro l ⟨hl,hl'⟩
  refine ⟨h.hits_only ha ⟨hl',hl⟩,?_⟩
  rintro ⟨Y,hy,hy'⟩
  have hh := h.formula.inter_relation
    ((Set.inter_subset_inter (seen_active a ha.1) (Set.Subset.refl _)).trans
      ((Set.inter_subset_inter_left _ h.outer.le).trans (some_y hy))) ⟨hl',hy'⟩ (hm Y hy)
  have := h.c_free;have := h.seven;unfold wt at *;omega

theorem two_unused : 2 ≤ ((seen a X) \ active b (perp (hull b (s \ seen a X)))).ncard := by
  by_contra! hsmall
  obtain ⟨B,hB,hb,hb'⟩ := h.off_h
  have he := eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr hB)
    (by rw [finrank_span_singleton hb];exact (width_le _ _).trans (by omega))
  have hk : hull b (sᶜ ∪ ((seen a X) \ active b (perp (hull b (s \ seen a X))))) ≤ byCols (cPart Z₀) := by
    have hu : hull b ((seen a X) \ active b (perp (hull b (s \ seen a X)))) ≤ byCols (cPart Z₀) := by
      rw [← he];exact (span_singleton_le_iff_mem _ _).mpr hb'
    exact hull_le.mpr fun _ hl => hl.elim (fun h' => h.b_atom.le (mem_hull b h'))
      (fun h' => hu (mem_hull b h'))
  have hh := Residual.col_cap h.formula.cycle h.length h.line_z hk
  have hd : Disjoint sᶜ ((seen a X) \ active b (perp (hull b (s \ seen a X)))) := Set.disjoint_left.mpr fun _ hl hl' => hl (h.h_in hl'.1)
  rw [Set.ncard_union_eq hd,h.inside] at hh
  have hv := width_le b ((seen a X) \ active b (perp (hull b (s \ seen a X))))
  rw [width,← he,finrank_span_singleton hb] at hv
  omega

theorem eight : (active b (perp (hull b (s \ seen a X)))).ncard ≤ 8 := by
  have he : active b (perp (hull b (s \ seen a X))) ⊆ sᶜ ∪ ((seen a X) \ ((seen a X) \ active b (perp (hull b (s \ seen a X))))) := by
    rintro l hl
    have hh := perp_scope b (s \ seen a X) hl
    exact or_iff_not_imp_left.mpr fun hs => ⟨by_contra fun hp => hh ⟨not_not.mp hs,hp⟩,fun h => h.2 hl⟩
  have := (Set.ncard_mono he).trans (Set.ncard_union_le _ _)
  have := Set.ncard_sdiff_add_ncard_of_subset (show ((seen a X) \ active b (perp (hull b (s \ seen a X)))) ⊆ (seen a X) from Set.sdiff_subset)
  have := h.two_unused;have := h.seven;have := h.inside;unfold wt at *;omega

theorem generator : ∃ C ∈ T, F₃ ∙ (words c (seen a X) C * words a (seen a X) X) = (ann (words b (seen a X)).range) := by
  obtain ⟨l,hl,hg⟩ : ∃ l ∈ (seen a X), l ∈ g := by
    by_contra! hmiss
    have hu : (seen a X) ⊆ (s \ u) := fun l hl => ⟨h.h_in hl,fun hh => (h.subset hl).2 ⟨hh,hmiss l hl⟩⟩
    have := (Set.ncard_mono hu).trans h.at_most_four
    have := h.seven;unfold wt at *;omega
  obtain ⟨_,_,_,_,_,C,hC,hc⟩ := h.covered
  have hn : words c (seen a X) C * words a (seen a X) X ≠ 0 :=
    fun ht => (mul_ne_zero (hc hg) hl) (congrFun ht ⟨l,hl⟩)
  refine ⟨C,hC,eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr ?_) ?_⟩
  case refine_2 => rw [finrank_span_singleton hn,h.one_rel]
  apply mem_ann.mpr
  rintro _ ⟨Y,rfl⟩
  rw [dotProduct_comm,h.formula.inter_dot Set.inter_subset_left]
  exact mem_perp'.mp (h.annihilator hC) _ (cols_sends le_rfl h.inside_x Y)

theorem no_dark (hA : A ∈ (rectangle L (rPart X))) (hj : j ∈ (seen a X)) (hu : j ∉ u) : j ∉ seen a A := by
  obtain ⟨C,hC,he⟩ := h.generator
  have hh : words c (seen a X) Z * words a (seen a X) A ∈ (ann (words b (seen a X)).range) := h.rel ⟨_,⟨_,hA,rfl⟩,rfl⟩
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (he.ge hh)
  have ht : r * (trace (c j * C) * trace (a j * X)) = trace (c j * Z) * trace (a j * A) :=
    congrFun hr ⟨j,hj⟩
  rw [mem_perp'.mp (h.annihilator hC) _ ((h.on_zero (h.h_in hj)).mp hu),zero_mul,mul_zero] at ht
  exact fun ha => mul_ne_zero (h.h_live hj) ha ht.symm

theorem misses_zero (hy : Y ∈ (perp (hull b (s \ seen a X)))) (hY : Y ∈ (perp (hull b u))) : Y = 0 := by
  have hh (A : M F₃) (hA : A ∈ (rectangle L (rPart X))) : A * Y = 0 := by
    refine h.formula.product_disjoint (Set.Subset.refl _) ?_
    intro l hl ha
    have hu := some_y hy ⟨h.outer.le (seen_active a (h.v_sub hA).1 ha),hl⟩
    exact h.no_dark hA hu (fun hp => hl (mem_perp_hull.mp hY _ hp)) ha
  have hs : Y ∈ (byCols (normal (rPart X))) := by
    obtain ⟨p,hp,hp'⟩ := nonzero_of_dim h.l_dim.ge
    have hc : ∀ q ∈ rPart X, q ᵥ* Y = 0 := by
      intro q hq
      have he := hh (dy p q) ⟨dy_cols hp _,dy_rows hq _⟩
      rw [dy,vecMulVec_mul] at he
      exact by_contra fun hn => dy_ne hp' hn he
    apply mem_cols.mpr
    intro k q hq
    rw [dotProduct_comm];exact congrFun (hc q hq) k
  have ha : Y ∈ perp (hull b s) := by
    refine mem_perp_hull.mpr fun l hl => by_contra fun ht => ?_
    exact h.used.le (seen_active b hs ht) (some_y hy ⟨hl,ht⟩)
  have he : perp (hull b s) = ⊥ := Submodule.finrank_eq_zero.mp
    (by have := dim_perp_hull b s;have := h.wide;omega)
  exact he.le ha

theorem heavy_w : ∀ Y ∈ (perp (hull b (s \ seen a X))), Y ≠ 0 → 5 ≤ wt b Y := by
  intro Y hy hn
  refine Residual.any_weight h.formula.cycle h.length hn ?_
  rintro ⟨hr,hw⟩
  have he : AtStar a b c Z₀ i P s u Y := ⟨h.toAtFrame,hr,hw⟩
  exact hn (h.misses_zero hy he.confined)

end AtSevenRay

theorem AtSevenWide.one (h : AtSevenWide a b c Z₀ i P s u T g X) :
    finrank F₃ (perp (hull b (s \ seen a X))) ≤ 1 := by
  by_contra! hlarge
  obtain ⟨Z,L,hr⟩ := h.ray
  obtain ⟨A,hA,B,hB,hAB⟩ := some_pair hlarge
  have hs := sup_le ((span_singleton_le_iff_mem _ _).mpr hA) ((span_singleton_le_iff_mem _ _).mpr hB)
  have := h.caps.heavy_nine h.formula.cycle h.length hAB.dim (active_mono b hs)
    (fun Y hY => hr.heavy_w Y (hs hY))
  have := hr.eight;omega

theorem AtGroup.seven_private (h : AtGroup a b c Z₀ i P s u T g) (hx : X ∈ (byCols P))
    (hr : X.rank = 2) (hw : wt a X = 7) (hs : (seen a X) ⊆ (s \ (u \ g))) :
    finrank F₃ (perp (hull b (s \ seen a X))) ≤ 1 :=
  AtSevenWide.one ⟨h,hx,hr,hw,hs⟩

end

end Lemmata.MatmulRank23.Ternary
